module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_22633.Behrend
import Papers.arxiv_2503_22633.Matmul1AB
import Papers.arxiv_2503_22633.SkewHash

/-!
# Skew-Symmetric Tensor Asymptotic Separation and Non-Monotonicity of `Δ`

This module formalizes Example 4.7 and Theorem 1.6 from `arXiv:2503.22633`:
- `maxrank3_skewTensor3`: `maxrank (e_1 ∧ e_2 ∧ e_3) = 2`;
- `not_restrictsTo3_skewTensor3_mm113`: `e_1 ∧ e_2 ∧ e_3` does not restrict to `M_{1,1,3}`;
- `example_asymp_restrict_skew3` (Example 4.7): `M_{1,1,3} ≲ e_1 ∧ e_2 ∧ e_3`, while
  `Δ(M_{1,1,3}) ⊈ Δ(e_1 ∧ e_2 ∧ e_3)`;
- `theorem_moment_polytope_not_asymptotic_restriction_monotone` (Theorem 1.6): asymptotic
  restriction `S ≲ T` does not imply moment polytope inclusion `Δ(S) ⊆ Δ(T)` (both in equal-dim
  form using `U_4 ≲ M_2` and padded form via `M_{1,1,3} ≲ e_1 ∧ e_2 ∧ e_3`).
-/

public section

namespace Papers.arxiv_2503_22633

/-! ### Maxrank and Non-Inclusion for `e₁ ∧ e₂ ∧ e₃` (First Part of Example 4.7) -/

private theorem det_sliceComb1_skewTensor3 (β : Fin 3 → ℂ) :
    (sliceComb1 skewTensor3 β).det = 0 := by
  rw [Matrix.det_fin_three]
  simp only [sliceComb1_apply, skewTensor3_apply, Fin.sum_univ_three]
  norm_num
  ring

private theorem rank_sliceComb1_skewTensor3_le (β : Fin 3 → ℂ) :
    (sliceComb1 skewTensor3 β).rank ≤ 2 := by
  have hdet : (sliceComb1 skewTensor3 β).det = 0 := det_sliceComb1_skewTensor3 β
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hker_ne : LinearMap.ker (sliceComb1 skewTensor3 β).mulVecLin ≠ ⊥ := by
    intro hbot
    apply hv_ne
    have hv_mem : v ∈ LinearMap.ker (sliceComb1 skewTensor3 β).mulVecLin := by
      simpa [LinearMap.mem_ker] using hv_zero
    rw [hbot] at hv_mem
    exact hv_mem
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (sliceComb1 skewTensor3 β).mulVecLin) := by
    by_contra h0
    have hker0 : Module.finrank ℂ (LinearMap.ker (sliceComb1 skewTensor3 β).mulVecLin) = 0 := by
      omega
    exact hker_ne (Submodule.finrank_eq_zero.mp hker0)
  have hdim := LinearMap.finrank_range_add_finrank_ker (sliceComb1 skewTensor3 β).mulVecLin
  rw [Module.finrank_fin_fun] at hdim
  change (sliceComb1 skewTensor3 β).rank +
    Module.finrank ℂ (LinearMap.ker (sliceComb1 skewTensor3 β).mulVecLin) = 3 at hdim
  omega

/-- The maxrank of `e₁ ∧ e₂ ∧ e₃` equals `2`. -/
theorem maxrank3_skewTensor3 : maxrank3 skewTensor3 = 2 := by
  let S : Set ℕ := {r : ℕ | ∃ β : Fin 3 → ℂ, (sliceComb1 skewTensor3 β).rank = r}
  have hbd : ∀ r ∈ S, r ≤ 2 := by
    rintro r ⟨β, rfl⟩
    exact rank_sliceComb1_skewTensor3_le β
  have hmem2 : 2 ∈ S := by
    refine ⟨![0, 0, 1], ?_⟩
    let A := sliceComb1 skewTensor3 ![0, 0, 1]
    have hA_eq : A = Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, sliceComb1_apply, skewTensor3_apply, Fin.sum_univ_three]
    have hsub_rk : 2 ≤ A.rank := by
      let rowFun : Fin 2 → Fin 3 := ![0, 1]
      have hlin : LinearIndependent ℂ (fun i : Fin 2 => A.mulVec (Pi.single (rowFun i) 1)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc0 := congr_fun hc 0
        have hc1 := congr_fun hc 1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fin.sum_univ_two] at hc0 hc1
        rw [hA_eq] at hc0 hc1
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, rowFun, Fin.sum_univ_three,
          Pi.single_apply] at hc0 hc1
        norm_num at hc0 hc1
        intro i
        fin_cases i
        · exact hc1
        · exact hc0
      have hsub_le : Submodule.span ℂ (Set.range (fun i : Fin 2 =>
          A.mulVec (Pi.single (rowFun i) 1))) ≤ LinearMap.range A.mulVecLin := by
        rw [Submodule.span_le]
        rintro y ⟨i, rfl⟩
        exact ⟨Pi.single (rowFun i) 1, rfl⟩
      have hspan_rk : Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : Fin 2 =>
          A.mulVec (Pi.single (rowFun i) 1)))) = 2 := by
        rw [finrank_span_eq_card hlin, Fintype.card_fin]
      calc
        2 = Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : Fin 2 =>
            A.mulVec (Pi.single (rowFun i) 1)))) := hspan_rk.symm
        _ ≤ Module.finrank ℂ (LinearMap.range A.mulVecLin) := Submodule.finrank_mono hsub_le
        _ = A.rank := rfl
    exact le_antisymm (rank_sliceComb1_skewTensor3_le _) hsub_rk
  exact le_antisymm (csSup_le ⟨2, hmem2⟩ hbd) (le_csSup ⟨2, hbd⟩ hmem2)

private theorem sliceComb1_map3 {a b c a' b' c' : ℕ}
    (A : Matrix (Fin a') (Fin a) ℂ) (B : Matrix (Fin b') (Fin b) ℂ)
    (C : Matrix (Fin c') (Fin c) ℂ) (T : Tensor3 a b c) (γ : Fin a' → ℂ) :
    sliceComb1 (map3 A B C T) γ =
      B * sliceComb1 T (fun i => ∑ a0 : Fin a', γ a0 * A a0 i) * Matrix.transpose C := by
  ext j' k'
  simp only [sliceComb1_apply, map3_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hrhs :
      (∑ x : Fin c, (∑ x_1 : Fin b, B j' x_1 * ∑ i : Fin a, (∑ a0 : Fin a', γ a0 * A a0 i) *
        T i x_1 x) * C k' x) =
      ∑ a0 : Fin a', γ a0 * ∑ i : Fin a, ∑ x_1 : Fin b, ∑ x : Fin c,
        A a0 i * B j' x_1 * C k' x * T i x_1 x := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext x; arg 2; ext x_1; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x_1; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun x_1 _ =>
        Finset.sum_congr rfl fun x _ => by ring
  rw [hrhs]

private theorem rank_sliceComb1_mm113 :
    (sliceComb1 (matmulTensor3 1 1 3) (fun _ => (1 : ℂ))).rank = 3 := by
  let M := sliceComb1 (matmulTensor3 1 1 3) (fun _ => (1 : ℂ))
  have hM_le : M.rank ≤ 3 := by
    simpa [Matrix.rank] using Matrix.rank_le_card_height M
  have hM_ge : 3 ≤ M.rank := by
    let eR : Fin 3 → Fin (1 * 3) := fun t => ⟨t.1, by omega⟩
    let eC : Fin 3 → Fin (3 * 1) := fun t => ⟨t.1, by omega⟩
    have hfin0 : (0 : Fin (1 * 1)) = finProdFinEquiv (0, 0) := rfl
    have hfinj : ∀ j : Fin 3, eR j = finProdFinEquiv (0, j) := fun j => by
      apply Fin.ext; simp [eR, finProdFinEquiv]
    have hfink : ∀ k : Fin 3, eC k = finProdFinEquiv (k, 0) := fun k => by
      apply Fin.ext; simp [eC, finProdFinEquiv]
    have hM_eq : ∀ j k : Fin 3, M (eR j) (eC k) = if j = k then (1 : ℂ) else 0 := fun j k => by
      simp only [M, sliceComb1_apply, one_mul]
      rw [Finset.sum_eq_single (0 : Fin (1 * 1))
        (fun x _ hx => absurd (Fin.ext (by omega)) hx) (fun h => absurd (Finset.mem_univ _) h)]
      rw [hfin0, hfinj j, hfink k, matmulTensor3_apply]
      simp only [Equiv.symm_apply_apply, true_and, and_true]
    have hlin : LinearIndependent ℂ (fun i : Fin 3 => M.mulVec (Pi.single (eC i) (1 : ℂ))) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hci := congr_fun hc (eR i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.mulVec, dotProduct] at hci
      have hcol : ∀ t : Fin 3,
          (∑ x : Fin (3 * 1), M (eR i) x * (Pi.single (eC t) (1 : ℂ) : Fin (3 * 1) → ℂ) x) =
          if i = t then (1 : ℂ) else 0 := fun t => by
        rw [Finset.sum_eq_single (eC t)]
        · simp [hM_eq i t]
        · intro x _ hx; simp [hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hcol] at hci
      simpa using hci
    have hsub_le : Submodule.span ℂ (Set.range (fun i : Fin 3 =>
        M.mulVec (Pi.single (eC i) (1 : ℂ)))) ≤ LinearMap.range M.mulVecLin := by
      rw [Submodule.span_le]
      rintro y ⟨i, rfl⟩
      exact ⟨Pi.single (eC i) (1 : ℂ), rfl⟩
    have hspan_rk : Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : Fin 3 =>
        M.mulVec (Pi.single (eC i) (1 : ℂ))))) = 3 := by
      rw [finrank_span_eq_card hlin, Fintype.card_fin]
    calc
      3 = Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : Fin 3 =>
          M.mulVec (Pi.single (eC i) (1 : ℂ))))) := hspan_rk.symm
      _ ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin) := Submodule.finrank_mono hsub_le
      _ = M.rank := rfl
  exact le_antisymm hM_le hM_ge

/-- `e₁ ∧ e₂ ∧ e₃` does not restrict to `M_{1,1,3}`. -/
theorem not_restrictsTo3_skewTensor3_mm113 :
    ¬ RestrictsTo3 skewTensor3 (matmulTensor3 1 1 3) := by
  rintro ⟨A, B, C, hmap⟩
  have hsl := congrArg (fun T => sliceComb1 T (fun _ => (1 : ℂ))) hmap
  rw [sliceComb1_map3] at hsl
  have hrk_le :
      (B * sliceComb1 skewTensor3 (fun i => ∑ a0 : Fin (1 * 1), 1 * A a0 i) *
        Matrix.transpose C).rank ≤ 2 := by
    calc
      (B * sliceComb1 skewTensor3 (fun i => ∑ a0 : Fin (1 * 1), 1 * A a0 i) *
          Matrix.transpose C).rank
          ≤ (B * sliceComb1 skewTensor3 (fun i => ∑ a0 : Fin (1 * 1), 1 * A a0 i)).rank :=
            Matrix.rank_mul_le_left _ _
      _ ≤ (sliceComb1 skewTensor3 (fun i => ∑ a0 : Fin (1 * 1), 1 * A a0 i)).rank :=
            Matrix.rank_mul_le_right _ _
      _ ≤ 2 := rank_sliceComb1_skewTensor3_le _
  rw [hsl, rank_sliceComb1_mm113] at hrk_le
  omega

/-- `Δ(M_{1,1,3}) ⊈ Δ(e₁ ∧ e₂ ∧ e₃)` (zero-padded to `3 × 3 × 3`). -/
theorem not_momentPolytope_mm113_sub_skewTensor3 :
    ¬ (padPoint3 3 3 3 '' momentPolytope3 (matmulTensor3 1 1 3) ⊆
      momentPolytope3 skewTensor3) := by
  have hcor := corollary_mm_ab1_point_inclusion (a := 1) (b := 3)
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) skewTensor3
  intro hsub
  have hdeg := hcor.2.1.mpr hsub
  have hres := hcor.1.mpr hdeg
  exact not_restrictsTo3_skewTensor3_mm113 hres

/-! ### Second Part of Example 4.7 and Theorem 1.6 -/

private theorem restrictsTo3_unit3_mm113 :
    RestrictsTo3 (unitTensor3 3) (matmulTensor3 1 1 3) := by
  let A : Matrix (Fin (1 * 1)) (Fin 3) ℂ := Matrix.of fun _ _ => 1
  let B : Matrix (Fin (1 * 3)) (Fin 3) ℂ :=
    Matrix.of fun jk y => if (finProdFinEquiv.symm jk).2 = y then 1 else 0
  let C : Matrix (Fin (3 * 1)) (Fin 3) ℂ :=
    Matrix.of fun ki z => if (finProdFinEquiv.symm ki).1 = z then 1 else 0
  refine ⟨A, B, C, ?_⟩
  ext ij jk ki
  simp only [map3_apply, unitTensor3_apply, matmulTensor3_apply, A, B, C, Matrix.of_apply]
  let j0 := (finProdFinEquiv.symm jk).2
  let k0 := (finProdFinEquiv.symm ki).1
  have hfin1_ij : (finProdFinEquiv.symm ij).2 = 0 := Subsingleton.elim _ _
  have hfin1_ij' : (finProdFinEquiv.symm ij).1 = 0 := Subsingleton.elim _ _
  have hfin1_jk : (finProdFinEquiv.symm jk).1 = 0 := Subsingleton.elim _ _
  have hfin1_ki : (finProdFinEquiv.symm ki).2 = 0 := Subsingleton.elim _ _
  have hsum :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        1 * (if j0 = b then (1 : ℂ) else 0) * (if k0 = c then (1 : ℂ) else 0) *
          (if a = b ∧ b = c then (1 : ℂ) else 0)) =
      if j0 = k0 then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single j0]
    · rw [Finset.sum_eq_single j0]
      · rw [Finset.sum_eq_single k0]
        · by_cases hjk : j0 = k0 <;> simp [hjk]
        · intro c _ hc; simp [hc.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hb; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hb.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hjb : j0 = b
      · subst hjb; simp [ha]
      · simp [hjb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsum, hfin1_ij, hfin1_ij', hfin1_jk, hfin1_ki]
  simp [j0, k0]

/-- `M_{1,1,3} ≲ e₁ ∧ e₂ ∧ e₃` via `U_3 ≲ e₁ ∧ e₂ ∧ e₃` and `M_{1,1,3} ≤ U_3`. -/
theorem asympLe3_mm113_skewTensor3 : AsympLe3 (matmulTensor3 1 1 3) skewTensor3 := by
  rcases asympLe3_unit3_skewTensor3 with ⟨f, hf_lim, hf_res⟩
  refine ⟨f, hf_lim, fun n => ?_⟩
  exact (hf_res n).trans (restrictsTo3_kronPow3 restrictsTo3_unit3_mm113 n)

/-- Example 4.7 (`arXiv:2503.22633`): `M_{1,1,3} ≲ e₁ ∧ e₂ ∧ e₃`, whereas
`Δ(M_{1,1,3}) ⊈ Δ(e₁ ∧ e₂ ∧ e₃)` (and `maxrank (e₁ ∧ e₂ ∧ e₃) = 2`). -/
theorem example_asymp_restrict_skew3 :
    AsympLe3 (matmulTensor3 1 1 3) skewTensor3 ∧
    ¬ (padPoint3 3 3 3 '' momentPolytope3 (matmulTensor3 1 1 3) ⊆
      momentPolytope3 skewTensor3) :=
  ⟨asympLe3_mm113_skewTensor3, not_momentPolytope_mm113_sub_skewTensor3⟩

/-- Theorem 1.6 (`arXiv:2503.22633`): There exist 3-tensors `S, T` such that `S ≲ T`
while `Δ(S) ⊈ Δ(T)`. Witnessed both by equal-dimension `S = U_4, T = M_2` in
`ℂ^4 ⊗ ℂ^4 ⊗ ℂ^4` (Example 4.3) and by padded `M_{1,1,3}` vs `e₁ ∧ e₂ ∧ e₃` (Example 4.7). -/
theorem theorem_moment_polytope_not_asymptotic_restriction_monotone :
    (∃ (a b c : ℕ) (S T : Tensor3 a b c),
      AsympLe3 S T ∧ ¬ (momentPolytope3 S ⊆ momentPolytope3 T)) ∧
    (AsympLe3 (matmulTensor3 1 1 3) skewTensor3 ∧
      ¬ (padPoint3 3 3 3 '' momentPolytope3 (matmulTensor3 1 1 3) ⊆
        momentPolytope3 skewTensor3)) := by
  refine ⟨⟨4, 4, 4, unitTensor3 (2 * 2), matmulTensorSq 2, ?_, ?_⟩, example_asymp_restrict_skew3⟩
  · exact (example_asymp_restrict_matmul 2).1
  · exact (example_asymp_restrict_matmul 2).2 (by omega)

end Papers.arxiv_2503_22633
