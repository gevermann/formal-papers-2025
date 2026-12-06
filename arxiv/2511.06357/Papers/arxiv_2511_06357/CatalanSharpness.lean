module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, "Explicit
   Baker--Campbell--Hausdorff Radii in Special Banach--Malcev Algebras of Shifts",
   arXiv:2511.06357, https://arxiv.org/abs/2511.06357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06357.ShiftAlgebra
public import Papers.arxiv_2511_06357.CatalanBCH
public import Papers.arxiv_2511_06357.GoodTreesAndSignObstructions

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Sharpness of the Catalan Majorant for the Bilinear Shift Convolution

Formalization of the sharp repaired Propositions A.3 and A.6 for the bilinear Catalan majorant in
Appendix A.3 (`main.tex:1013–1235`) of Nassim Athmouni, *Explicit
Baker–Campbell–Hausdorff Radii in Special Banach–Malcev Algebras of Shifts* (`arXiv:2511.06357v1`),
under standard Lean axioms (companion module to
`Papers.arxiv_2511_06357.GoodTreesAndSignObstructions`, which is re-exported publicly):

- Associative shift convolution `shiftMul` on `ShiftSpace (fun n ↦ α ^ n) hw` (`0 < α`) satisfies
  `‖u ⋆ v‖ ≤ 1 * ‖u‖ * ‖v‖` (`shiftMulCLM`), with exact norm multiplicativity and additivity on
  nonnegative sequences.
- Exact arborescent monomial identity `‖evalTreeOp (shiftMul α hα) x y T w‖ = ‖x‖^n_x ‖y‖^n_y` on
  nonnegative sequences, saturating `(catalan k : ℝ) * t ^ (k + 1)` and
  `(catalan k : ℝ) * (‖x‖ + ‖y‖) ^ (k + 1)` for `x = (t / α) • S^1`, `y = (t / α ^ M) • S^M`.
- Lower bound and divergence of `∑' k, ‖bchBilinearHomogeneous (shiftMul α hα) α_coeff x y (k + 1)‖`
  whenever `0 < c ≤ α_coeff t w` and `1 / 4 < ‖x‖ + ‖y‖`.

## Main declarations

- `Papers.arxiv_2511_06357.shiftMul`, `Papers.arxiv_2511_06357.shiftMulCLM`,
  `Papers.arxiv_2511_06357.norm_shiftMul_le`,
  `Papers.arxiv_2511_06357.norm_shiftMul_of_nonneg`,
  `Papers.arxiv_2511_06357.norm_add_of_nonneg`
- `Papers.arxiv_2511_06357.norm_evalTreeOp_shiftMul_of_nonneg`,
  `Papers.arxiv_2511_06357.norm_evalTreeOp_shiftMul_generators`,
  `Papers.arxiv_2511_06357.sum_norm_evalTreeOp_shiftMul_eq_catalan`
- `Papers.arxiv_2511_06357.bchBilinearHomogeneous`,
  `Papers.arxiv_2511_06357.le_norm_bchBilinearHomogeneous_shiftMul`,
  `Papers.arxiv_2511_06357.norm_bchBilinearHomogeneous_shiftMul_const`,
  `Papers.arxiv_2511_06357.not_summable_norm_bchBilinearHomogeneous_of_gt_quarter`,
  `Papers.arxiv_2511_06357.not_summable_shiftMul_generators_of_two_mul_gt_quarter`
-/

public noncomputable section

open SequenceSpace
open scoped BigOperators

namespace Papers.arxiv_2511_06357

/-! ### Sharp repaired Propositions A.3 and A.6 for the bilinear Catalan majorant -/

section BilinearCatalanSharpness

private lemma summable_shiftMul_output (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n}
    (u v : ShiftSpace (fun n ↦ α ^ n) hw) :
    Summable fun k : ℕ ↦ α ^ k * ‖∑ ij ∈ Finset.antidiagonal k, u ij.1 * v ij.2‖ := by
  let f : ℕ → ℝ := fun m ↦ α ^ m * u m
  let g : ℕ → ℝ := fun n ↦ α ^ n * v n
  have hf : Summable fun m : ℕ ↦ ‖f m‖ :=
    (SequenceSpace.WeightedLp.summable_mul_norm_one u).congr fun m ↦ by
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hα.le m)]
  have hg : Summable fun n : ℕ ↦ ‖g n‖ :=
    (SequenceSpace.WeightedLp.summable_mul_norm_one v).congr fun n ↦ by
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hα.le n)]
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).congr fun k ↦ ?_
  rw [← Real.norm_of_nonneg (pow_nonneg hα.le k), ← norm_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]; dsimp only [f, g]; ring

/-- Associative shift convolution product `(u ⋆ v)_k = ∑_{i + j = k} u_i v_j` (`S^m ⋆ S^n =
S^(m + n)`) on `ShiftSpace (fun n ↦ α ^ n) hw` (`0 < α`). -/
@[nolint defsWithUnderscore]
def shiftMul (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n}
    (u v : ShiftSpace (fun n ↦ α ^ n) hw) : ShiftSpace (fun n ↦ α ^ n) hw :=
  SequenceSpace.WeightedLp.ofSummableOne
    (fun k : ℕ ↦ ∑ ij ∈ Finset.antidiagonal k, u ij.1 * v ij.2)
    (summable_shiftMul_output α hα u v)

/-- Coordinate formula `(shiftMul α hα u v) k = ∑ ij ∈ Finset.antidiagonal k, u ij.1 * v ij.2`. -/
@[simp, grind =]
theorem shiftMul_apply (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n}
    (u v : ShiftSpace (fun n ↦ α ^ n) hw) (k : ℕ) :
    shiftMul α hα u v k = ∑ ij ∈ Finset.antidiagonal k, u ij.1 * v ij.2 := by rfl

/-- On shift generators, `S^m ⋆ S^n = S^(m + n)`. -/
theorem shiftMul_shiftGen (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n} (m n : ℕ) :
    shiftMul α hα (shiftGen (fun k ↦ α ^ k) hw m) (shiftGen (fun k ↦ α ^ k) hw n) =
      shiftGen (fun k ↦ α ^ k) hw (m + n) := by
  ext k
  rw [shiftMul_apply, shiftGen_apply]
  by_cases hk : k = m + n
  · subst hk
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
      Finset.sum_eq_single (m, n)]
    · simp [shiftGen_apply]
    · intro ij _ hne
      rw [shiftGen_apply, shiftGen_apply]
      by_cases hi : ij.1 = m
      · have hj : ij.2 ≠ n := fun hj ↦ hne (Prod.ext hi hj)
        simp [hi, hj]
      · simp [hi]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [shiftGen_apply, shiftGen_apply]
    by_cases hi : ij.1 = m
    · have hj : ij.2 ≠ n := fun hj ↦ hk (by rw [← Finset.mem_antidiagonal.mp hij, hi, hj])
      simp [hi, hj]
    · simp [hi]

/-- Norm submultiplicativity `‖shiftMul α hα u v‖ ≤ 1 * ‖u‖ * ‖v‖` (`B = 1`). -/
theorem norm_shiftMul_le (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n}
    (u v : ShiftSpace (fun n ↦ α ^ n) hw) :
    ‖shiftMul α hα u v‖ ≤ 1 * ‖u‖ * ‖v‖ := by
  rw [one_mul, SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one,
    SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one,
    SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one]
  let fu : ℕ → ℝ := fun m ↦ α ^ m * ‖u m‖
  let fv : ℕ → ℝ := fun n ↦ α ^ n * ‖v n‖
  have hfu : Summable fun m : ℕ ↦ ‖fu m‖ :=
    (SequenceSpace.WeightedLp.summable_mul_norm_one u).congr fun m ↦
      (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hα.le m) (norm_nonneg _))).symm
  have hfv : Summable fun n : ℕ ↦ ‖fv n‖ :=
    (SequenceSpace.WeightedLp.summable_mul_norm_one v).congr fun n ↦
      (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hα.le n) (norm_nonneg _))).symm
  have hdom : Summable fun k : ℕ ↦ ∑ ij ∈ Finset.antidiagonal k, fu ij.1 * fv ij.2 :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hfu hfv).congr fun k ↦
      Real.norm_of_nonneg (Finset.sum_nonneg fun ij _ ↦
        mul_nonneg (mul_nonneg (pow_nonneg hα.le _) (norm_nonneg _))
          (mul_nonneg (pow_nonneg hα.le _) (norm_nonneg _)))
  refine (Summable.tsum_le_tsum (fun k ↦ ?_)
    (SequenceSpace.WeightedLp.summable_mul_norm_one (shiftMul α hα u v)) hdom).trans
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfu hfv).symm.le
  rw [shiftMul_apply]
  calc α ^ k * ‖∑ ij ∈ Finset.antidiagonal k, u ij.1 * v ij.2‖
      ≤ α ^ k * ∑ ij ∈ Finset.antidiagonal k, ‖u ij.1 * v ij.2‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hα.le k)
    _ = ∑ ij ∈ Finset.antidiagonal k, fu ij.1 * fv ij.2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        rw [← Finset.mem_antidiagonal.mp hij, pow_add, norm_mul]; dsimp only [fu, fv]; ring

/-- Continuous bilinear map realizing `shiftMul α hα`. -/
@[nolint defsWithUnderscore]
def shiftMulCLM (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n} :
    ShiftSpace (fun n ↦ α ^ n) hw →L[ℝ]
      ShiftSpace (fun n ↦ α ^ n) hw →L[ℝ] ShiftSpace (fun n ↦ α ^ n) hw :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ shiftMul α hα u v
          map_add' := fun v₁ v₂ ↦ by
            ext k; simp only [shiftMul_apply, SequenceSpace.WeightedLp.add_apply, mul_add,
              Finset.sum_add_distrib]
          map_smul' := fun r v ↦ by
            ext k; simp only [shiftMul_apply, SequenceSpace.WeightedLp.smul_apply, smul_eq_mul,
              RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        ext k; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, shiftMul_apply,
          SequenceSpace.WeightedLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by
        ext k; simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          shiftMul_apply, SequenceSpace.WeightedLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    1 fun u v ↦ norm_shiftMul_le α hα u v

/-- Evaluation formula for `shiftMulCLM`. -/
@[simp, grind =]
theorem shiftMulCLM_apply (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n}
    (u v : ShiftSpace (fun n ↦ α ^ n) hw) :
    shiftMulCLM α hα u v = shiftMul α hα u v := by rfl

/-- Nonnegativity of `(shiftMul α hα u v) k` for nonnegative sequences `u, v`. -/
theorem shiftMul_nonneg (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n}
    {u v : ShiftSpace (fun n ↦ α ^ n) hw} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) (k : ℕ) :
    0 ≤ shiftMul α hα u v k := by
  rw [shiftMul_apply]; exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hu ij.1) (hv ij.2)

/-- Exact norm multiplicativity `‖shiftMul α hα u v‖ = ‖u‖ * ‖v‖` on nonnegative shift sequences. -/
theorem norm_shiftMul_of_nonneg (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n}
    {u v : ShiftSpace (fun n ↦ α ^ n) hw} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) :
    ‖shiftMul α hα u v‖ = ‖u‖ * ‖v‖ := by
  rw [SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one,
    SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one,
    SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one]
  let fu : ℕ → ℝ := fun m ↦ α ^ m * u m
  let fv : ℕ → ℝ := fun n ↦ α ^ n * v n
  have hfu_eq : ∀ m : ℕ, α ^ m * ‖u m‖ = fu m := fun m ↦ by rw [Real.norm_of_nonneg (hu m)]
  have hfv_eq : ∀ n : ℕ, α ^ n * ‖v n‖ = fv n := fun n ↦ by rw [Real.norm_of_nonneg (hv n)]
  have hfu : Summable fun m : ℕ ↦ ‖fu m‖ :=
    (SequenceSpace.WeightedLp.summable_mul_norm_one u).congr fun m ↦ by
      rw [hfu_eq, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hα.le m) (hu m))]
  have hfv : Summable fun n : ℕ ↦ ‖fv n‖ :=
    (SequenceSpace.WeightedLp.summable_mul_norm_one v).congr fun n ↦ by
      rw [hfv_eq, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hα.le n) (hv n))]
  simp_rw [hfu_eq, hfv_eq]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfu hfv]
  refine tsum_congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (shiftMul_nonneg α hα hu hv k), shiftMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]; dsimp only [fu, fv]; ring

/-- Exact norm additivity `‖u + v‖ = ‖u‖ + ‖v‖` on nonnegative shift sequences. -/
theorem norm_add_of_nonneg {w : ℕ → ℝ} {hw : ∀ n : ℕ, 0 < w n}
    {u v : ShiftSpace w hw} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) :
    ‖u + v‖ = ‖u‖ + ‖v‖ := by
  rw [SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one,
    SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one,
    SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one,
    ← (SequenceSpace.WeightedLp.summable_mul_norm_one u).tsum_add
      (SequenceSpace.WeightedLp.summable_mul_norm_one v)]
  refine tsum_congr fun k ↦ ?_
  rw [SequenceSpace.WeightedLp.add_apply, Real.norm_of_nonneg (add_nonneg (hu k) (hv k)),
    Real.norm_of_nonneg (hu k), Real.norm_of_nonneg (hv k), mul_add]

private lemma norm_sum_of_nonneg {ι : Type*} (s : Finset ι) {w : ℕ → ℝ} {hw : ∀ n : ℕ, 0 < w n}
    (F : ι → ShiftSpace w hw) (hF : ∀ i ∈ s, ∀ k, 0 ≤ F i k) :
    ‖∑ i ∈ s, F i‖ = ∑ i ∈ s, ‖F i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs0 : ∀ k, 0 ≤ (∑ i ∈ s, F i) k := fun k ↦ by
      rw [SequenceSpace.WeightedLp.sum_apply]
      exact Finset.sum_nonneg fun i hi ↦ hF i (Finset.mem_insert_of_mem hi) k
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      norm_add_of_nonneg (hF a (Finset.mem_insert_self a s)) hs0,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

/-- Exact arborescent monomial identity for `shiftMul` on nonnegative shift sequences. -/
theorem norm_evalTreeOp_shiftMul_of_nonneg (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n}
    {x y : ShiftSpace (fun n ↦ α ^ n) hw} (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (T : BinaryTree Unit) (w : Fin T.numLeaves → Bool) :
    (∀ k, 0 ≤ evalTreeOp (shiftMul α hα) x y T w k) ∧
      ‖evalTreeOp (shiftMul α hα) x y T w‖ = ‖x‖ ^ countX w * ‖y‖ ^ countY w := by
  rw [← prod_ite_eq_pow_countX_mul_pow_countY]
  induction T with
  | nil =>
    have hfin : (Finset.univ : Finset (Fin (BinaryTree.nil (α := Unit)).numLeaves)) =
        {nilLeafIdx} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext; have hi : i.1 < 1 := i.2; rw [nilLeafIdx_val]; omega
    rw [evalTreeOp_nil, hfin, Finset.prod_singleton]
    cases w nilLeafIdx <;> exact ⟨by assumption, by simp⟩
  | node u l r ihl ihr =>
    cases u
    obtain ⟨hl_nn, hl_norm⟩ := ihl (leftLabeling w)
    obtain ⟨hr_nn, hr_norm⟩ := ihr (rightLabeling w)
    rw [evalTreeOp_node]
    refine ⟨shiftMul_nonneg α hα hl_nn hr_nn, ?_⟩
    have hsplit := Fin.prod_univ_add (fun i ↦ if w i then ‖y‖ else ‖x‖)
    simp_rw [← leftLabeling_apply, ← rightLabeling_apply] at hsplit
    rw [norm_shiftMul_of_nonneg α hα hl_nn hr_nn, hl_norm, hr_norm, ← hsplit]
    rfl

private lemma smul_shiftGen_nonneg {α r : ℝ} {hw : ∀ n : ℕ, 0 < α ^ n} (hr : 0 ≤ r) (m k : ℕ) :
    0 ≤ (r • shiftGen (fun n ↦ α ^ n) hw m) k := by
  rw [SequenceSpace.WeightedLp.smul_apply, smul_eq_mul, shiftGen_apply]; split_ifs <;> positivity

/-- Step 2–3 of **repaired Proposition A.3 (`main.tex:1070–1102`)**: for `x = (t / α) • S^1` and
`y = (t / α ^ M) • S^M` (`0 < α`, `0 ≤ t`), `‖x‖ = t`, `‖y‖ = t`, and every tree `T` has
nonnegative coordinates and norm `t ^ T.numLeaves`. -/
theorem norm_evalTreeOp_shiftMul_generators (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n}
    (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let S := shiftGen (fun n ↦ α ^ n) hw
    let x := (t / α) • S 1
    let y := (t / α ^ M) • S M
    ‖x‖ = t ∧ ‖y‖ = t ∧
      ∀ (T : BinaryTree Unit) (w : Fin T.numLeaves → Bool),
        (∀ k, 0 ≤ evalTreeOp (shiftMul α hα) x y T w k) ∧
          ‖evalTreeOp (shiftMul α hα) x y T w‖ = t ^ T.numLeaves := by
  intro S x y
  have hx_norm : ‖x‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht hα.le), norm_shiftGen, pow_one,
      div_mul_cancel₀ _ hα.ne']
  have hy_norm : ‖y‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht (pow_pos hα M).le), norm_shiftGen,
      div_mul_cancel₀ _ (pow_pos hα M).ne']
  have hx_nn : ∀ m, 0 ≤ x m := smul_shiftGen_nonneg (div_nonneg ht hα.le) 1
  have hy_nn : ∀ m, 0 ≤ y m := smul_shiftGen_nonneg (div_nonneg ht (pow_pos hα M).le) M
  refine ⟨hx_norm, hy_norm, fun T w ↦ ?_⟩
  obtain ⟨hnn, hnorm⟩ := norm_evalTreeOp_shiftMul_of_nonneg α hα hx_nn hy_nn T w
  refine ⟨hnn, ?_⟩
  rwa [hx_norm, hy_norm, ← pow_add, countX_add_countY] at hnorm

/-- **Repaired Proposition A.3 (`main.tex:1017–1039`)**: for
`x = (t / α) • S^1` and `y = (t / α ^ M) • S^M` (`0 < α`, `0 ≤ t`), the `n`-leaf tree norm sum
equals `(catalan k : ℝ) * t ^ (k + 1)` for a single labeling per tree and
`(catalan k : ℝ) * (‖x‖ + ‖y‖) ^ (k + 1)` summed over all `{x, y}` labelings. -/
theorem sum_norm_evalTreeOp_shiftMul_eq_catalan (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n}
    (M : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (w_T : (T : BinaryTree Unit) → Fin T.numLeaves → Bool) :
    let S := shiftGen (fun n ↦ α ^ n) hw
    let x := (t / α) • S 1
    let y := (t / α ^ M) • S M
    (∑ T ∈ BinaryTree.treesOfNumNodesEq k,
        ‖evalTreeOp (shiftMul α hα) x y T (w_T T)‖) = (catalan k : ℝ) * t ^ (k + 1) ∧
      (∑ T ∈ BinaryTree.treesOfNumNodesEq k,
          ∑ w : Fin T.numLeaves → Bool, ‖evalTreeOp (shiftMul α hα) x y T w‖) =
        (catalan k : ℝ) * (‖x‖ + ‖y‖) ^ (k + 1) := by
  intro S x y
  obtain ⟨_, _, hgen⟩ := norm_evalTreeOp_shiftMul_generators α hα M ht (hw := hw)
  have hx_nn := smul_shiftGen_nonneg (hw := hw) (div_nonneg ht hα.le) 1
  have hy_nn := smul_shiftGen_nonneg (hw := hw) (div_nonneg ht (pow_pos hα M).le) M
  refine ⟨?_, ?_⟩
  · calc (∑ T ∈ BinaryTree.treesOfNumNodesEq k, ‖evalTreeOp (shiftMul α hα) x y T (w_T T)‖)
        = ∑ _T ∈ BinaryTree.treesOfNumNodesEq k, t ^ (k + 1) := Finset.sum_congr rfl fun T hT ↦ by
            rw [(hgen T (w_T T)).2, BinaryTree.numLeaves_eq_numNodes_succ,
              BinaryTree.mem_treesOfNumNodesEq.mp hT]
      _ = (catalan k : ℝ) * t ^ (k + 1) := by
          rw [Finset.sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul]
  · calc (∑ T ∈ BinaryTree.treesOfNumNodesEq k,
            ∑ w : Fin T.numLeaves → Bool, ‖evalTreeOp (shiftMul α hα) x y T w‖)
        = ∑ _T ∈ BinaryTree.treesOfNumNodesEq k, (‖x‖ + ‖y‖) ^ (k + 1) :=
          Finset.sum_congr rfl fun T hT ↦ by
            rw [Finset.sum_congr rfl fun w _ ↦
              (norm_evalTreeOp_shiftMul_of_nonneg α hα hx_nn hy_nn T w).2,
              sum_pow_countX_mul_pow_countY, BinaryTree.numLeaves_eq_numNodes_succ,
              BinaryTree.mem_treesOfNumNodesEq.mp hT]
      _ = (catalan k : ℝ) * (‖x‖ + ‖y‖) ^ (k + 1) := by
          rw [Finset.sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul]

/-- Homogeneous degree-`n` bilinear tree expansion `Z_pos n` associated to `op` and `α_coeff`. -/
@[nolint defsWithUnderscore]
def bchBilinearHomogeneous {M : Type*} [AddCommMonoid M] [Module ℝ M] (op : M → M → M)
    (α_coeff : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ) (x y : M) : ℕ → M
  | 0 => 0
  | k + 1 =>
      ∑ t ∈ BinaryTree.treesOfNumNodesEq k,
        ∑ w : Fin t.numLeaves → Bool, α_coeff t w • evalTreeOp op x y t w

/-- Degree-`0` bilinear homogeneous component vanishes. -/
@[simp, grind =]
theorem bchBilinearHomogeneous_zero {M : Type*} [AddCommMonoid M] [Module ℝ M] (op : M → M → M)
    (α_coeff : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ) (x y : M) :
    bchBilinearHomogeneous op α_coeff x y 0 = 0 := by rfl

/-- Degree-`(k + 1)` bilinear homogeneous component formula. -/
@[simp, grind =]
theorem bchBilinearHomogeneous_succ {M : Type*} [AddCommMonoid M] [Module ℝ M] (op : M → M → M)
    (α_coeff : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ) (x y : M) (k : ℕ) :
    bchBilinearHomogeneous op α_coeff x y (k + 1) =
      ∑ t ∈ BinaryTree.treesOfNumNodesEq k,
        ∑ w : Fin t.numLeaves → Bool, α_coeff t w • evalTreeOp op x y t w := by rfl

private lemma norm_bchBilinearHomogeneous_shiftMul_eq_sum (α : ℝ) (hα : 0 < α)
    {hw : ∀ n : ℕ, 0 < α ^ n} {x y : ShiftSpace (fun n ↦ α ^ n) hw}
    (hx : ∀ m, 0 ≤ x m) (hy : ∀ m, 0 ≤ y m)
    {α_coeff : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hα_nn : ∀ t w, 0 ≤ α_coeff t w) (k : ℕ) :
    ‖bchBilinearHomogeneous (shiftMul α hα) α_coeff x y (k + 1)‖ =
      ∑ t ∈ BinaryTree.treesOfNumNodesEq k,
        ∑ w : Fin t.numLeaves → Bool, α_coeff t w * (‖x‖ ^ countX w * ‖y‖ ^ countY w) := by
  have hterm_nn : ∀ (t : BinaryTree Unit) (w : Fin t.numLeaves → Bool) (m : ℕ),
      0 ≤ (α_coeff t w • evalTreeOp (shiftMul α hα) x y t w) m := fun t w m ↦ by
    rw [SequenceSpace.WeightedLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hα_nn t w) ((norm_evalTreeOp_shiftMul_of_nonneg α hα hx hy t w).1 m)
  rw [bchBilinearHomogeneous_succ, norm_sum_of_nonneg _ _ (fun t _ m ↦ by
    rw [SequenceSpace.WeightedLp.sum_apply]; exact Finset.sum_nonneg fun w _ ↦ hterm_nn t w m)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [norm_sum_of_nonneg _ _ (fun w _ ↦ hterm_nn t w)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (hα_nn t w),
    (norm_evalTreeOp_shiftMul_of_nonneg α hα hx hy t w).2]

/-- **Repaired Proposition A.6 lower bound**: when
`∀ t w, c ≤ α_coeff t w` (`0 ≤ c`) and `x, y` have nonnegative coordinates,
`c * catalan k * (‖x‖ + ‖y‖) ^ (k + 1) ≤
‖bchBilinearHomogeneous (shiftMul α hα) α_coeff x y (k + 1)‖`. -/
theorem le_norm_bchBilinearHomogeneous_shiftMul (α : ℝ) (hα : 0 < α) {hw : ∀ n : ℕ, 0 < α ^ n}
    {x y : ShiftSpace (fun n ↦ α ^ n) hw} (hx : ∀ m, 0 ≤ x m) (hy : ∀ m, 0 ≤ y m)
    {c : ℝ} (hc : 0 ≤ c) {α_coeff : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hα_coeff : ∀ t w, c ≤ α_coeff t w) (k : ℕ) :
    c * (catalan k : ℝ) * (‖x‖ + ‖y‖) ^ (k + 1) ≤
      ‖bchBilinearHomogeneous (shiftMul α hα) α_coeff x y (k + 1)‖ := by
  rw [norm_bchBilinearHomogeneous_shiftMul_eq_sum α hα hx hy (fun t w ↦ hc.trans (hα_coeff t w)) k]
  calc c * (catalan k : ℝ) * (‖x‖ + ‖y‖) ^ (k + 1)
      = ∑ _t ∈ BinaryTree.treesOfNumNodesEq k, c * (‖x‖ + ‖y‖) ^ (k + 1) := by
        rw [Finset.sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul]; ring
    _ ≤ ∑ t ∈ BinaryTree.treesOfNumNodesEq k,
          ∑ w : Fin t.numLeaves → Bool, α_coeff t w * (‖x‖ ^ countX w * ‖y‖ ^ countY w) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hleaves : t.numLeaves = k + 1 := by
          rw [BinaryTree.numLeaves_eq_numNodes_succ, BinaryTree.mem_treesOfNumNodesEq.mp ht]
        rw [← hleaves, ← sum_pow_countX_mul_pow_countY, Finset.mul_sum]
        exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hα_coeff t w) (by positivity)

/-- Exact saturation of Step 2 of Theorem 3.2 when `α_coeff ≡ K` (`0 ≤ K`) on nonnegative shift
sequences: `‖bchBilinearHomogeneous (shiftMul α hα) (fun _ _ ↦ K) x y (k + 1)‖ =
K * catalan k * (‖x‖ + ‖y‖) ^ (k + 1)`. -/
theorem norm_bchBilinearHomogeneous_shiftMul_const (α : ℝ) (hα : 0 < α)
    {hw : ∀ n : ℕ, 0 < α ^ n} {x y : ShiftSpace (fun n ↦ α ^ n) hw}
    (hx : ∀ m, 0 ≤ x m) (hy : ∀ m, 0 ≤ y m) {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    ‖bchBilinearHomogeneous (shiftMul α hα) (fun _ _ ↦ K) x y (k + 1)‖ =
      K * (catalan k : ℝ) * (‖x‖ + ‖y‖) ^ (k + 1) := by
  rw [norm_bchBilinearHomogeneous_shiftMul_eq_sum α hα hx hy (fun _ _ ↦ hK) k]
  calc (∑ t ∈ BinaryTree.treesOfNumNodesEq k,
          ∑ w : Fin t.numLeaves → Bool, K * (‖x‖ ^ countX w * ‖y‖ ^ countY w))
      = ∑ _t ∈ BinaryTree.treesOfNumNodesEq k, K * (‖x‖ + ‖y‖) ^ (k + 1) :=
        Finset.sum_congr rfl fun t ht ↦ by
          rw [← Finset.mul_sum, sum_pow_countX_mul_pow_countY,
            BinaryTree.numLeaves_eq_numNodes_succ, BinaryTree.mem_treesOfNumNodesEq.mp ht]
    _ = K * (catalan k : ℝ) * (‖x‖ + ‖y‖) ^ (k + 1) := by
        rw [Finset.sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul]; ring

/-- **Repaired Proposition A.6 divergence (`main.tex:1156–1160`)**: if `0 < c`,
`∀ t w, c ≤ α_coeff t w`, and `x, y ∈ ShiftSpace (fun n ↦ α ^ n) hw` have nonnegative coordinates
with `1 / 4 < ‖x‖ + ‖y‖`, then `∑' k, ‖bchBilinearHomogeneous (shiftMul α hα) α_coeff x y (k + 1)‖`
diverges. -/
theorem not_summable_norm_bchBilinearHomogeneous_of_gt_quarter (α : ℝ) (hα : 0 < α)
    {hw : ∀ n : ℕ, 0 < α ^ n} {x y : ShiftSpace (fun n ↦ α ^ n) hw}
    (hx : ∀ m, 0 ≤ x m) (hy : ∀ m, 0 ≤ y m) {c : ℝ} (hc : 0 < c)
    {α_coeff : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hα_coeff : ∀ t w, c ≤ α_coeff t w) (hgt : 1 / 4 < ‖x‖ + ‖y‖) :
    ¬ Summable fun k : ℕ ↦ ‖bchBilinearHomogeneous (shiftMul α hα) α_coeff x y (k + 1)‖ := by
  intro hsum
  set s := ‖x‖ + ‖y‖
  have hs_pos : 0 < s := by linarith
  have hcomp : Summable fun k : ℕ ↦ c * (catalan k : ℝ) * s ^ (k + 1) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (le_norm_bchBilinearHomogeneous_shiftMul α hα hx hy hc.le hα_coeff) hsum
  refine not_summable_catalan_mul_pow_of_gt_quarter hgt
    ((hcomp.mul_left (c * s)⁻¹).congr fun k ↦ ?_)
  rw [pow_succ]; field_simp [hc.ne', hs_pos.ne']

/-- Explicit generator witness `(x, y) = ((t / α) • S^1, (t / α ^ M) • S^M)` for **repaired
Proposition A.6**: whenever `1 / 4 < 2 * t`, `‖x‖ = t`, `‖y‖ = t`, `‖x‖ + ‖y‖ = 2 * t > 1 / 4`,
`‖Z_pos (k + 1)‖ ≥ c * catalan k * (2 * t) ^ (k + 1)`, and `∑' k, ‖Z_pos (k + 1)‖` diverges. -/
theorem not_summable_shiftMul_generators_of_two_mul_gt_quarter (α : ℝ) (hα : 0 < α)
    {hw : ∀ n : ℕ, 0 < α ^ n} (M : ℕ) {t c : ℝ} (hc : 0 < c)
    {α_coeff : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hα_coeff : ∀ t w, c ≤ α_coeff t w) (ht_gt : 1 / 4 < 2 * t) :
    let S := shiftGen (fun n ↦ α ^ n) hw
    let x := (t / α) • S 1
    let y := (t / α ^ M) • S M
    ‖x‖ = t ∧ ‖y‖ = t ∧
      (∀ k : ℕ, c * (catalan k : ℝ) * (2 * t) ^ (k + 1) ≤
        ‖bchBilinearHomogeneous (shiftMul α hα) α_coeff x y (k + 1)‖) ∧
      ¬ Summable fun k : ℕ ↦ ‖bchBilinearHomogeneous (shiftMul α hα) α_coeff x y (k + 1)‖ := by
  intro S x y
  have ht : 0 < t := by linarith
  obtain ⟨hx_norm, hy_norm, _⟩ := norm_evalTreeOp_shiftMul_generators α hα M ht.le (hw := hw)
  have hx_nn : ∀ m, 0 ≤ x m := smul_shiftGen_nonneg (hw := hw) (div_nonneg ht.le hα.le) 1
  have hy_nn : ∀ m, 0 ≤ y m :=
    smul_shiftGen_nonneg (hw := hw) (div_nonneg ht.le (pow_pos hα M).le) M
  have hsum_norm : ‖x‖ + ‖y‖ = 2 * t := by linarith
  refine ⟨hx_norm, hy_norm, fun k ↦ ?_, ?_⟩
  · have hle := le_norm_bchBilinearHomogeneous_shiftMul α hα hx_nn hy_nn hc.le hα_coeff k
    rwa [hsum_norm] at hle
  · exact not_summable_norm_bchBilinearHomogeneous_of_gt_quarter α hα hx_nn hy_nn hc hα_coeff
      (hsum_norm ▸ ht_gt)

end BilinearCatalanSharpness

end Papers.arxiv_2511_06357
