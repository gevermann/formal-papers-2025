module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Zhuorui Li, "Solving exact
   and noisy rank-one tensor completion with semidefinite programming", arXiv:2511.06062,
   https://arxiv.org/abs/2511.06062v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06062.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Linear-Algebraic Unique Recovery and Quadratic Rank-One Characterization

This module formalizes the logarithmic-magnitude and $\mathbb{F}_2$ sign linear systems, the
matrix-rank characterization of unique recovery for exact rank-one tensor completion, mode-slice
coverage and unique-solution equivalences, the quadratic square characterization of rank-one
tensors, and the $2 \times 2 \times 2$ linear recovery example in Cifuentes and Li, *Solving exact
and noisy rank-one tensor completion with semidefinite programming* (`arXiv:2511.06062v1`).

## Main declarations

* `Papers.arxiv_2511_06062.mulVec_indicatorMatrixReal_log_abs`,
  `Papers.arxiv_2511_06062.mulVec_indicatorMatrixF2_signF2`: log-magnitude and $\mathbb{F}_2$
  sign linear systems.
* `Papers.arxiv_2511_06062.rank_indicatorMatrixF2_le`,
  `Papers.arxiv_2511_06062.rank_indicatorMatrixF2_univ`,
  `Papers.arxiv_2511_06062.rank_indicatorMatrixF2_le_rank_indicatorMatrixReal`,
  `Papers.arxiv_2511_06062.satisfiesUniqueRecovery_iff_rank_indicatorMatrixF2`:
  rank bounds and $\mathrm{rank}(V_\Omega^{\mathbb{F}_2}) = n - d + 1$ characterization.
* `Papers.arxiv_2511_06062.coversAllModes_of_satisfiesUniqueRecovery`,
  `Papers.arxiv_2511_06062.exists_ne_exactCompletion_sq_eq_of_not_satisfiesUniqueRecovery`,
  `Papers.arxiv_2511_06062.existsUnique_exactCompletion_iff_satisfiesUniqueRecovery`:
  mode-slice coverage and equivalence with uniqueness of a feasible exact completion.
* `Papers.arxiv_2511_06062.isRankAtMostOneTensor_iff_forall_isSquare`,
  `Papers.arxiv_2511_06062.isRankOneTensor_iff_forall_isSquare`:
  quadratic $2 \times 2$ square characterization of rank-at-most-one and rank-one tensors.
* `Papers.arxiv_2511_06062.tensorTriple`, `Papers.arxiv_2511_06062.example1Mask`,
  `Papers.arxiv_2511_06062.satisfiesUniqueRecovery_example1Mask`,
  `Papers.arxiv_2511_06062.exactCompletion_example1_values`:
  the $2 \times 2 \times 2$ four-observation mask of rank $4$ and recovery of unobserved entries.

## Source correspondence

* Section 2,
  Proposition `\label{prop:rank_uniqueness}`, and Example `\label{example_linear_system}`.
* Section 4.1 (`\label{section:sdp-e}`, quadratic square characterization of rank-one tensors).

## Formalization notes

None.
-/
public section
namespace Papers.arxiv_2511_06062
open Matrix
open scoped BigOperators
/-! ### 1. Logarithmic-magnitude and $\mathbb{F}_2$ sign linear systems -/

/-- On nonzero real numbers, `signF2` is a homomorphism from multiplicative reals to `ZMod 2`. -/
theorem signF2_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    signF2 (a * b) = signF2 a + signF2 b := by
  rcases lt_trichotomy a 0 with ha' | rfl | ha' <;> [skip; exact absurd rfl ha; skip] <;>
    rcases lt_trichotomy b 0 with hb' | rfl | hb'
  · rw [signF2_of_neg ha', signF2_of_neg hb',
      signF2_of_pos (mul_pos_of_neg_of_neg ha' hb')]; decide
  · exact absurd rfl hb
  · rw [signF2_of_neg ha', signF2_of_pos hb', signF2_of_neg (mul_neg_of_neg_of_pos ha' hb'),
      add_zero]
  · rw [signF2_of_pos ha', signF2_of_neg hb', signF2_of_neg (mul_neg_of_pos_of_neg ha' hb'),
      zero_add]
  · exact absurd rfl hb
  · rw [signF2_of_pos ha', signF2_of_pos hb', signF2_of_pos (mul_pos ha' hb'), add_zero]

/-- On a finite product of nonzero reals, `signF2` equals the sum of the factor signs. -/
theorem signF2_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i ≠ 0) :
    signF2 (∏ i ∈ s, f i) = ∑ i ∈ s, signF2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      signF2_mul (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

/-- Two nonzero real numbers with equal absolute values and equal `signF2` values are equal. -/
theorem eq_of_abs_eq_of_signF2_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (habs : |a| = |b|)
    (hsgn : signF2 a = signF2 b) : a = b := by
  rcases lt_trichotomy a 0 with ha' | rfl | ha' <;> [skip; exact absurd rfl ha; skip] <;>
    rcases lt_trichotomy b 0 with hb' | rfl | hb'
  · rw [abs_of_neg ha', abs_of_neg hb'] at habs; linarith
  · exact absurd rfl hb
  · rw [signF2_of_neg ha', signF2_of_pos hb'] at hsgn; exact absurd hsgn one_ne_zero
  · rw [signF2_of_pos ha', signF2_of_neg hb'] at hsgn; exact absurd hsgn.symm one_ne_zero
  · exact absurd rfl hb
  · rwa [abs_of_pos ha', abs_of_pos hb'] at habs

section Grid
variable {d : ℕ} {n : Fin d → ℕ}

private lemma mulVec_indicator_eq_sum {R : Type*} [Semiring R] {Ω : Finset (TensorGrid n)}
    {M : Matrix Ω (ModeCoord n) R}
    (hM : ∀ (α : Ω) (c : ModeCoord n), M α c = if α.1 c.1 = c.2 then 1 else 0)
    (v : ModeCoord n → R) (α : Ω) : M.mulVec v α = ∑ k : Fin d, v ⟨k, α.1 k⟩ := by
  simp only [Matrix.mulVec, dotProduct, hM, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Multiplying `indicatorMatrixReal Ω` by `y` sums the mode coordinates of `α ∈ Ω`. -/
@[simp] theorem mulVec_indicatorMatrixReal_apply (Ω : Finset (TensorGrid n))
    (y : ModeCoord n → ℝ) (α : Ω) :
    (indicatorMatrixReal Ω).mulVec y α = ∑ k : Fin d, y ⟨k, α.1 k⟩ :=
  mulVec_indicator_eq_sum (indicatorMatrixReal_apply Ω) y α

/-- Multiplying `indicatorMatrixF2 Ω` by `z` sums the mode coordinates of `α ∈ Ω`. -/
@[simp] theorem mulVec_indicatorMatrixF2_apply (Ω : Finset (TensorGrid n))
    (z : ModeCoord n → ZMod 2) (α : Ω) :
    (indicatorMatrixF2 Ω).mulVec z α = ∑ k : Fin d, z ⟨k, α.1 k⟩ :=
  mulVec_indicator_eq_sum (indicatorMatrixF2_apply Ω) z α

/-- For mode vectors `u` with nonzero entries, `indicatorMatrixReal Ω` maps `log |u k j|` at
`α ∈ Ω` to `log |Matrix.outerProd u α.1|`. -/
theorem mulVec_indicatorMatrixReal_log_abs (Ω : Finset (TensorGrid n))
    {u : (k : Fin d) → Fin (n k) → ℝ} (hu : ∀ k j, u k j ≠ 0) (α : Ω) :
    (indicatorMatrixReal Ω).mulVec (fun c ↦ Real.log |u c.1 c.2|) α =
      Real.log |Matrix.outerProd u α.1| := by
  rw [mulVec_indicatorMatrixReal_apply, Matrix.outerProd_apply, Finset.abs_prod,
    Real.log_prod fun k _ ↦ abs_ne_zero.mpr (hu k (α.1 k))]

/-- For mode vectors `u` with nonzero entries, `indicatorMatrixF2 Ω` maps `signF2 (u k j)` at
`α ∈ Ω` to `signF2 (Matrix.outerProd u α.1)`. -/
theorem mulVec_indicatorMatrixF2_signF2 (Ω : Finset (TensorGrid n))
    {u : (k : Fin d) → Fin (n k) → ℝ} (hu : ∀ k j, u k j ≠ 0) (α : Ω) :
    (indicatorMatrixF2 Ω).mulVec (fun c ↦ signF2 (u c.1 c.2)) α =
      signF2 (Matrix.outerProd u α.1) := by
  rw [mulVec_indicatorMatrixF2_apply, Matrix.outerProd_apply,
    signF2_prod Finset.univ (fun k ↦ u k (α.1 k)) fun k _ ↦ hu k (α.1 k)]

/-! ### 2. Scaling kernels, rank characterization of unique recovery, and mode coverage -/

private lemma sum_mode_update_sub {R : Type*} [AddCommGroup R] [DecidableEq (Fin d)]
    (z : ModeCoord n → R) (β : TensorGrid n) (k₀ : Fin d) (j : Fin (n k₀)) :
    (∑ k : Fin d, z ⟨k, Function.update β k₀ j k⟩) - ∑ k : Fin d, z ⟨k, β k⟩ =
      z ⟨k₀, j⟩ - z ⟨k₀, β k₀⟩ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase _ (fun k ↦ z ⟨k, β k⟩) (Finset.mem_univ k₀), Function.update_self,
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)],
    add_sub_add_right_eq_sub]

private lemma prod_update_mode {R : Type*} [CommMonoid R] [DecidableEq (Fin d)]
    (f : (k : Fin d) → Fin (n k) → R) (β : TensorGrid n) (k₀ : Fin d) (j : Fin (n k₀)) :
    (∏ k : Fin d, f k (Function.update β k₀ j k)) =
      f k₀ j * ∏ k ∈ Finset.univ.erase k₀, f k (β k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), Function.update_self,
    Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]

private def scalingKer (R : Type*) [CommRing R] (hn : ∀ k : Fin d, 0 < n k) :
    Submodule R (ModeCoord n → R) where
  carrier := {z | (∀ k j, z ⟨k, j⟩ = z ⟨k, ⟨0, hn k⟩⟩) ∧ ∑ k : Fin d, z ⟨k, ⟨0, hn k⟩⟩ = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
  add_mem' {x y} hx hy := ⟨fun k j ↦ by simp [hx.1 k j, hy.1 k j],
    by simp [Finset.sum_add_distrib, hx.2, hy.2]⟩
  smul_mem' c {x} hx := ⟨fun k j ↦ by simp [hx.1 k j], by simp [← Finset.mul_sum, hx.2]⟩

private lemma sum_mode_eq_zero_of_mem_scalingKer {R : Type*} [CommRing R]
    {hn : ∀ k : Fin d, 0 < n k} {z : ModeCoord n → R} (hz : z ∈ scalingKer R hn)
    (β : TensorGrid n) : ∑ k : Fin d, z ⟨k, β k⟩ = 0 :=
  (Finset.sum_congr rfl fun k _ ↦ hz.1 k (β k)).trans hz.2

private lemma scalingKer_le_ker {R : Type*} [CommRing R] (hn : ∀ k : Fin d, 0 < n k)
    {Ω : Finset (TensorGrid n)} {M : Matrix Ω (ModeCoord n) R}
    (hM : ∀ (α : Ω) (c : ModeCoord n), M α c = if α.1 c.1 = c.2 then 1 else 0) :
    scalingKer R hn ≤ LinearMap.ker M.mulVecLin := fun z hz ↦ by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact funext fun α ↦
    (mulVec_indicator_eq_sum hM z α).trans (sum_mode_eq_zero_of_mem_scalingKer hz α.1)

private lemma finrank_scalingKer (R : Type*) [Field R] (hd : 0 < d) (hn : ∀ k : Fin d, 0 < n k) :
    Module.finrank R (scalingKer R hn) = d - 1 := by
  let φ : (Fin d → R) →ₗ[R] R :=
    { toFun := fun c ↦ ∑ k : Fin d, c k, map_add' := fun _ _ ↦ Finset.sum_add_distrib,
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  let e : scalingKer R hn ≃ₗ[R] LinearMap.ker φ :=
    { toFun := fun z ↦ ⟨fun k ↦ z.1 ⟨k, ⟨0, hn k⟩⟩, z.2.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, invFun := fun c ↦ ⟨fun x ↦ c.1 x.1, ⟨fun _ _ ↦ rfl, c.2⟩⟩,
      left_inv := fun z ↦ by ext ⟨k, j⟩; exact (z.2.1 k j).symm, right_inv := fun _ ↦ rfl }
  have hsurj : Function.Surjective φ := fun r ↦ ⟨Pi.single ⟨0, hd⟩ r, by simp [φ]⟩
  have hsum := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← e.finrank_eq] at hsum; omega

private lemma d_le_totalDim (hn : ∀ k : Fin d, 0 < n k) : d ≤ totalDim n := by
  rw [totalDim_def]; calc d = ∑ _k : Fin d, 1 := by simp
    _ ≤ ∑ k : Fin d, n k := Finset.sum_le_sum fun k _ ↦ hn k
private lemma rank_add_finrank_ker {R : Type*} [Field R] {Ω : Finset (TensorGrid n)}
    (M : Matrix Ω (ModeCoord n) R) :
    M.rank + Module.finrank R (LinearMap.ker M.mulVecLin) = totalDim n := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rwa [Module.finrank_fintype_fun_eq_card, card_modeCoord] at h
private lemma rank_indicator_le {R : Type*} [Field R] (hd : 0 < d) (hn : ∀ k : Fin d, 0 < n k)
    {Ω : Finset (TensorGrid n)} {M : Matrix Ω (ModeCoord n) R}
    (hM : ∀ (α : Ω) (c : ModeCoord n), M α c = if α.1 c.1 = c.2 then 1 else 0) :
    M.rank ≤ totalDim n - d + 1 := by
  have hle := (finrank_scalingKer R hd hn).symm.trans_le
    (Submodule.finrank_mono (scalingKer_le_ker hn hM))
  have hsum := rank_add_finrank_ker M; have hd_le := d_le_totalDim hn; omega
private lemma ker_eq_scalingKer_of_rank_eq {R : Type*} [Field R] (hd : 0 < d)
    (hn : ∀ k : Fin d, 0 < n k) {Ω : Finset (TensorGrid n)} {M : Matrix Ω (ModeCoord n) R}
    (hM : ∀ (α : Ω) (c : ModeCoord n), M α c = if α.1 c.1 = c.2 then 1 else 0)
    (hrank : M.rank = totalDim n - d + 1) : LinearMap.ker M.mulVecLin = scalingKer R hn := by
  refine (Submodule.eq_of_le_of_finrank_eq (scalingKer_le_ker hn hM) ?_).symm
  have hsum := rank_add_finrank_ker M; have hd_le := d_le_totalDim hn
  rw [finrank_scalingKer R hd hn]; omega
/-- For any observation mask `Ω`, `indicatorMatrixF2 Ω` has rank at most `totalDim n - d + 1`. -/
theorem rank_indicatorMatrixF2_le (hd : 0 < d) (hn : ∀ k : Fin d, 0 < n k)
    (Ω : Finset (TensorGrid n)) : (indicatorMatrixF2 Ω).rank ≤ totalDim n - d + 1 :=
  rank_indicator_le hd hn (indicatorMatrixF2_apply Ω)
/-- For any mask `Ω`, `indicatorMatrixReal Ω` has rank at most `totalDim n - d + 1`. -/
theorem rank_indicatorMatrixReal_le (hd : 0 < d) (hn : ∀ k : Fin d, 0 < n k)
    (Ω : Finset (TensorGrid n)) : (indicatorMatrixReal Ω).rank ≤ totalDim n - d + 1 :=
  rank_indicator_le hd hn (indicatorMatrixReal_apply Ω)
/-- Over the full tensor grid `Finset.univ`, `indicatorMatrixF2 Finset.univ` has exact rank
`totalDim n - d + 1`. -/
theorem rank_indicatorMatrixF2_univ (hd : 0 < d) (hn : ∀ k : Fin d, 0 < n k) :
    (indicatorMatrixF2 (Finset.univ : Finset (TensorGrid n))).rank = totalDim n - d + 1 := by
  have hker : LinearMap.ker (indicatorMatrixF2 (Finset.univ : Finset (TensorGrid n))).mulVecLin =
      scalingKer (ZMod 2) hn := by
    refine le_antisymm (fun z hz ↦ ?_) (scalingKer_le_ker hn (indicatorMatrixF2_apply _))
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
    have hsum : ∀ β : TensorGrid n, ∑ k : Fin d, z ⟨k, β k⟩ = 0 := fun β ↦ by
      simpa using congr_fun hz ⟨β, Finset.mem_univ β⟩
    let β₀ : TensorGrid n := fun k ↦ ⟨0, hn k⟩
    refine ⟨fun k₀ j ↦ ?_, hsum β₀⟩; classical
    have hsub := sum_mode_update_sub z β₀ k₀ j
    rw [hsum (Function.update β₀ k₀ j), hsum β₀, sub_self] at hsub
    exact sub_eq_zero.mp hsub.symm
  have hsum := rank_add_finrank_ker (indicatorMatrixF2 (Finset.univ : Finset (TensorGrid n)))
  rw [hker, finrank_scalingKer (ZMod 2) hd hn] at hsum; have hd_le := d_le_totalDim hn; omega
private lemma exists_row_submatrix_linearIndependent {K m p : Type*} [Field K] [Finite m]
    [Fintype p] (B : Matrix m p K) :
    ∃ r_idx : Fin B.rank → m, LinearIndependent K (B.submatrix r_idx id).row := by
  classical
  cases nonempty_fintype m
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range B.row)
  have : Finite s := (Set.finite_range B.row).subset hs_sub
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = B.rank := by
    rw [B.rank_eq_finrank_span_row, ← hs_span,
      linearIndependent_iff_card_eq_finrank_span.mp hs_li, Set.finrank, Subtype.range_coe]
  let e : Fin B.rank ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose f hf using fun x : s ↦ hs_sub x.2
  have hrow : (B.submatrix (fun i ↦ f (e i)) id).row = fun i ↦ (e i : p → K) :=
    funext fun i ↦ funext fun j ↦ congr_fun (hf (e i)) j
  exact ⟨fun i ↦ f (e i), hrow ▸ hs_li.comp e e.injective⟩
/-- For any observation mask `Ω`, the rank of `indicatorMatrixF2 Ω` over `ZMod 2` does not exceed
the rank of `indicatorMatrixReal Ω` over `ℝ`. -/
theorem rank_indicatorMatrixF2_le_rank_indicatorMatrixReal (Ω : Finset (TensorGrid n)) :
    (indicatorMatrixF2 Ω).rank ≤ (indicatorMatrixReal Ω).rank := by
  let A : Matrix Ω (ModeCoord n) ℤ := Matrix.of fun α c ↦ if α.1 c.1 = c.2 then 1 else 0
  have hF2 : A.map (Int.castRingHom (ZMod 2)) = indicatorMatrixF2 Ω := by ext; simp [A]
  have hReal : A.map (Int.castRingHom ℝ) = indicatorMatrixReal Ω := by ext; simp [A]
  set B := indicatorMatrixF2 Ω; set r := B.rank
  obtain ⟨r_idx, hr_li⟩ := exists_row_submatrix_linearIndependent B
  let B₁ : Matrix (Fin r) (ModeCoord n) (ZMod 2) := B.submatrix r_idx id
  have hB₁T_rank : B₁ᵀ.rank = r := by
    rw [Matrix.rank_transpose]; simpa using LinearIndependent.rank_matrix hr_li
  obtain ⟨c_idx₀, hc_li₀⟩ := exists_row_submatrix_linearIndependent B₁ᵀ
  let e : Fin r ≃ Fin B₁ᵀ.rank := finCongr hB₁T_rank.symm
  let c_idx : Fin r → ModeCoord n := c_idx₀ ∘ e
  let M_F2 : Matrix (Fin r) (Fin r) (ZMod 2) := B.submatrix r_idx c_idx
  have hM_F2_li : LinearIndependent (ZMod 2) M_F2ᵀ.row := hc_li₀.comp e e.injective
  have hM_F2_rank : M_F2.rank = r := by
    rw [← Matrix.rank_transpose]; simpa using LinearIndependent.rank_matrix hM_F2_li
  have hdet_F2 : M_F2.det ≠ 0 := fun hdet ↦ by
    have hrange : LinearMap.range M_F2.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [Module.finrank_pi, Fintype.card_fin]; exact hM_F2_rank)
    have hinj := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp hrange)
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hinj (by simpa using hv_zero))
  let M_Z : Matrix (Fin r) (Fin r) ℤ := A.submatrix r_idx c_idx
  have hdet_Z : M_Z.det ≠ 0 := fun h0 ↦ hdet_F2 <| by
    have hm : (Int.castRingHom (ZMod 2)).mapMatrix M_Z = M_F2 := by
      rw [RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hF2]
    rw [← hm, ← RingHom.map_det, h0, map_zero]
  let M_R : Matrix (Fin r) (Fin r) ℝ := (indicatorMatrixReal Ω).submatrix r_idx c_idx
  have hdet_R : M_R.det ≠ 0 := by
    have hm : (Int.castRingHom ℝ).mapMatrix M_Z = M_R := by
      rw [RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hReal]
    rw [← hm, ← RingHom.map_det]; exact Int.cast_ne_zero.mpr hdet_Z
  exact (show M_R.rank = r by simpa using Matrix.rank_of_det_ne_zero hdet_R).symm.trans_le
    (Matrix.rank_submatrix_le _ r_idx c_idx)
private lemma coversAllModes_of_rank_indicatorMatrixF2_eq (hd : 0 < d) (hn : ∀ k : Fin d, 0 < n k)
    {Ω : Finset (TensorGrid n)} (hrank : (indicatorMatrixF2 Ω).rank = totalDim n - d + 1) :
    CoversAllModes Ω := by
  rw [coversAllModes_iff]; intro k₀ v₀; by_contra hnot; push Not at hnot
  have hker_eq := ker_eq_scalingKer_of_rank_eq hd hn (indicatorMatrixF2_apply Ω) hrank
  classical
  let e : ModeCoord n → ZMod 2 := Pi.single ⟨k₀, v₀⟩ 1
  have he_ker : e ∈ scalingKer (ZMod 2) hn := by
    rw [← hker_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply]; funext α
    rw [mulVec_indicatorMatrixF2_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Pi.single_eq_of_ne (fun h_eq ↦ ?_) 1
    have hk : k = k₀ := congr_arg Sigma.fst h_eq; subst hk
    exact hnot α.1 α.2 (eq_of_heq (Sigma.mk.inj h_eq).2)
  have he_sum : ∑ k : Fin d, e ⟨k, ⟨0, hn k⟩⟩ = 1 := by
    rw [Finset.sum_eq_single k₀ (fun k _ hk_ne ↦ Pi.single_eq_of_ne
      (fun h ↦ hk_ne (congr_arg Sigma.fst h)) 1) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    exact (he_ker.1 k₀ v₀).symm.trans (by simp [e])
  exact one_ne_zero (he_sum.symm.trans he_ker.2)
private def signFactor (z : ModeCoord n → ZMod 2) (k : Fin d) (j : Fin (n k)) : ℝ :=
  if z ⟨k, j⟩ = 0 then 1 else -1
private lemma outerProd_signFactor_eq (z : ModeCoord n → ZMod 2) (β : TensorGrid n) :
    Matrix.outerProd (signFactor z) β = if (∑ k : Fin d, z ⟨k, β k⟩) = 0 then 1 else -1 := by
  rw [Matrix.outerProd_apply]
  suffices ∀ s : Finset (Fin d),
      (∏ k ∈ s, signFactor z k (β k)) = if (∑ k ∈ s, z ⟨k, β k⟩) = 0 then 1 else -1 from
    this Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]; simp only [signFactor]
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h2 (z ⟨a, β a⟩) with h1 | h1 <;> rcases h2 (∑ k ∈ s, z ⟨k, β k⟩) with h3 | h3 <;>
      simp [h1, h3, h11]
private lemma outerProd_signFactor_sq (z : ModeCoord n → ZMod 2) (β : TensorGrid n) :
    Matrix.outerProd (signFactor z) β ^ 2 = 1 := by
  rw [outerProd_signFactor_eq]; split_ifs <;> norm_num
private lemma exists_outerProd_signFactor_eq_neg_one {hn : ∀ k : Fin d, 0 < n k}
    {z : ModeCoord n → ZMod 2} (hz : z ∉ scalingKer (ZMod 2) hn) :
    ∃ β : TensorGrid n, Matrix.outerProd (signFactor z) β = -1 := by
  let β₀ : TensorGrid n := fun k ↦ ⟨0, hn k⟩
  by_cases hsum0 : (∑ k : Fin d, z ⟨k, ⟨0, hn k⟩⟩) = 0
  · have hnot_const : ¬ ∀ k j, z ⟨k, j⟩ = z ⟨k, ⟨0, hn k⟩⟩ := fun hc ↦ hz ⟨hc, hsum0⟩
    push Not at hnot_const; obtain ⟨k₀, j₀, hkj⟩ := hnot_const; classical
    refine ⟨Function.update β₀ k₀ j₀, ?_⟩; rw [outerProd_signFactor_eq]
    have hsum_ne : (∑ k : Fin d, z ⟨k, Function.update β₀ k₀ j₀ k⟩) ≠ 0 := fun hupd ↦ by
      have hsub := sum_mode_update_sub z β₀ k₀ j₀
      rw [hupd, hsum0, sub_self] at hsub; exact hkj (sub_eq_zero.mp hsub.symm)
    simp [hsum_ne]
  · exact ⟨β₀, by rw [outerProd_signFactor_eq]; simp [β₀, hsum0]⟩
private lemma mode_ne_zero_of_coversAllModes {Ω : Finset (TensorGrid n)} (hcov : CoversAllModes Ω)
    {T_hat : Ω → ℝ} (hT_hat : ∀ α : Ω, T_hat α ≠ 0) {u : (k : Fin d) → Fin (n k) → ℝ}
    (hobs : ∀ α : Ω, Matrix.outerProd u α.1 = T_hat α) : ∀ k j, u k j ≠ 0 := fun k j ↦ by
  obtain ⟨α, hα, rfl⟩ := coversAllModes_iff.mp hcov k j
  have hprod : (∏ m : Fin d, u m (α m)) ≠ 0 := by
    rw [← Matrix.outerProd_apply, hobs ⟨α, hα⟩]; exact hT_hat ⟨α, hα⟩
  exact Finset.prod_ne_zero_iff.mp hprod k (Finset.mem_univ k)
private lemma exists_sign_flip_of_rank_lt (hd : 0 < d) (hn : ∀ k : Fin d, 0 < n k)
    {Ω : Finset (TensorGrid n)} (hlt : (indicatorMatrixF2 Ω).rank < totalDim n - d + 1)
    {T_hat : Ω → ℝ} {u : (k : Fin d) → Fin (n k) → ℝ} (hu : ∀ k j, u k j ≠ 0)
    (hobs : ∀ α : Ω, Matrix.outerProd u α.1 = T_hat α) :
    ∃ T' : TensorGrid n → ℝ, IsExactCompletion Ω T_hat T' ∧ T' ≠ Matrix.outerProd u ∧
      ∀ β : TensorGrid n, T' β ^ 2 = Matrix.outerProd u β ^ 2 := by
  have hsum := rank_add_finrank_ker (indicatorMatrixF2 Ω); have hd_le := d_le_totalDim hn
  have hfin_lt : Module.finrank (ZMod 2) (scalingKer (ZMod 2) hn) <
      Module.finrank (ZMod 2) (LinearMap.ker (indicatorMatrixF2 Ω).mulVecLin) := by
    rw [finrank_scalingKer (ZMod 2) hd hn]; omega
  obtain ⟨z, hz_ker, hz_not⟩ : ∃ z ∈ LinearMap.ker (indicatorMatrixF2 Ω).mulVecLin,
      z ∉ scalingKer (ZMod 2) hn := by
    by_contra h; push Not at h; exact not_le_of_gt hfin_lt (Submodule.finrank_mono h)
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz_ker
  let u' : (k : Fin d) → Fin (n k) → ℝ := fun k j ↦ signFactor z k j * u k j
  let T' : TensorGrid n → ℝ := Matrix.outerProd u'
  have hT'_mul : ∀ β, T' β = Matrix.outerProd (signFactor z) β * Matrix.outerProd u β :=
    fun β ↦ by simp [T', u', Matrix.outerProd_apply, Finset.prod_mul_distrib]
  have hT'_sq : ∀ β, T' β ^ 2 = Matrix.outerProd u β ^ 2 := fun β ↦ by
    rw [hT'_mul β, mul_pow, outerProd_signFactor_sq, one_mul]
  obtain ⟨β, hβ_neg⟩ := exists_outerProd_signFactor_eq_neg_one hz_not
  have hTβ_ne : Matrix.outerProd u β ≠ 0 :=
    Matrix.outerProd_apply u β ▸ Finset.prod_ne_zero_iff.mpr fun k _ ↦ hu k (β k)
  refine ⟨T', ?_, fun h_eq ↦ ?_, hT'_sq⟩
  · rw [isExactCompletion_iff, isRankOneTensor_iff]
    refine ⟨⟨fun h0 ↦ hTβ_ne ?_, ⟨u', rfl⟩⟩, fun α ↦ ?_⟩
    · have hsq := hT'_sq β
      simp only [congr_fun h0 β, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hsq
      exact sq_eq_zero_iff.mp hsq.symm
    · have hz_α : (∑ k : Fin d, z ⟨k, α.1 k⟩) = 0 := by simpa using congr_fun hz_ker α
      rw [hT'_mul α.1, outerProd_signFactor_eq]; simp only [hz_α, ↓reduceIte, one_mul]
      exact hobs α
  · have hval := congr_fun h_eq β; rw [hT'_mul β, hβ_neg, neg_one_mul] at hval
    exact hTβ_ne (by linarith)

/-- An observation mask `Ω` satisfies unique recovery for exact rank-one tensor completion if and
only if `indicatorMatrixF2 Ω` has rank `totalDim n - d + 1` over `ZMod 2`. -/
theorem satisfiesUniqueRecovery_iff_rank_indicatorMatrixF2 (hd : 0 < d)
    (hn : ∀ k : Fin d, 0 < n k) (Ω : Finset (TensorGrid n)) :
    SatisfiesUniqueRecovery Ω ↔ (indicatorMatrixF2 Ω).rank = totalDim n - d + 1 := by
  constructor
  · intro hUR; by_contra hne
    have hlt := lt_of_le_of_ne (rank_indicatorMatrixF2_le hd hn Ω) hne
    let u₀ : (k : Fin d) → Fin (n k) → ℝ := fun _ _ ↦ 1
    let T_hat : Ω → ℝ := fun _ ↦ 1
    have hu₀_comp : IsExactCompletion Ω T_hat (Matrix.outerProd u₀) := by
      rw [isExactCompletion_iff, isRankOneTensor_iff]
      refine ⟨⟨fun h0 ↦ ?_, ⟨u₀, rfl⟩⟩, fun _ ↦ by simp [u₀, T_hat]⟩
      have h1 := congr_fun h0 (fun k ↦ ⟨0, hn k⟩); simp [u₀] at h1
    obtain ⟨T', hT'_comp, hT'_ne, _⟩ := exists_sign_flip_of_rank_lt hd hn hlt
      (T_hat := T_hat) (u := u₀) (fun _ _ ↦ one_ne_zero) (fun _ ↦ by simp [u₀, T_hat])
    exact hT'_ne (satisfiesUniqueRecovery_iff.mp hUR T_hat (fun _ ↦ one_ne_zero) T'
      (Matrix.outerProd u₀) hT'_comp hu₀_comp)
  · intro hrank; rw [satisfiesUniqueRecovery_iff]; intro T_hat hT_hat T₁ T₂ hT₁ hT₂
    have hcov := coversAllModes_of_rank_indicatorMatrixF2_eq hd hn hrank
    have hrank_R : (indicatorMatrixReal Ω).rank = totalDim n - d + 1 :=
      le_antisymm (rank_indicatorMatrixReal_le hd hn Ω)
        (hrank ▸ rank_indicatorMatrixF2_le_rank_indicatorMatrixReal Ω)
    have hker_F2 := ker_eq_scalingKer_of_rank_eq hd hn (indicatorMatrixF2_apply Ω) hrank
    have hker_R := ker_eq_scalingKer_of_rank_eq hd hn (indicatorMatrixReal_apply Ω) hrank_R
    rw [isExactCompletion_iff, isRankOneTensor_iff] at hT₁ hT₂
    obtain ⟨⟨_, ⟨u₁, rfl⟩⟩, hobs₁⟩ := hT₁; obtain ⟨⟨_, ⟨u₂, rfl⟩⟩, hobs₂⟩ := hT₂
    have hu₁ := mode_ne_zero_of_coversAllModes hcov hT_hat hobs₁
    have hu₂ := mode_ne_zero_of_coversAllModes hcov hT_hat hobs₂
    have hy_diff : (fun c : ModeCoord n ↦ Real.log |u₁ c.1 c.2|) -
        (fun c ↦ Real.log |u₂ c.1 c.2|) ∈ scalingKer ℝ hn := by
      rw [← hker_R, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact funext fun α ↦ by
        simp only [Matrix.mulVecLin_apply, mulVec_indicatorMatrixReal_log_abs Ω hu₁ α,
          mulVec_indicatorMatrixReal_log_abs Ω hu₂ α, hobs₁ α, hobs₂ α]
    have hz_diff : (fun c : ModeCoord n ↦ signF2 (u₁ c.1 c.2)) -
        (fun c ↦ signF2 (u₂ c.1 c.2)) ∈ scalingKer (ZMod 2) hn := by
      rw [← hker_F2, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact funext fun α ↦ by
        simp only [Matrix.mulVecLin_apply, mulVec_indicatorMatrixF2_signF2 Ω hu₁ α,
          mulVec_indicatorMatrixF2_signF2 Ω hu₂ α, hobs₁ α, hobs₂ α]
    funext β
    have hT₁_ne : Matrix.outerProd u₁ β ≠ 0 :=
      Matrix.outerProd_apply u₁ β ▸ Finset.prod_ne_zero_iff.mpr fun k _ ↦ hu₁ k (β k)
    have hT₂_ne : Matrix.outerProd u₂ β ≠ 0 :=
      Matrix.outerProd_apply u₂ β ▸ Finset.prod_ne_zero_iff.mpr fun k _ ↦ hu₂ k (β k)
    have hlog_eq : Real.log |Matrix.outerProd u₁ β| = Real.log |Matrix.outerProd u₂ β| := by
      have h0 := sum_mode_eq_zero_of_mem_scalingKer hy_diff β
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, sub_eq_zero] at h0
      simpa only [Matrix.outerProd_apply, Finset.abs_prod,
        Real.log_prod fun k _ ↦ abs_ne_zero.mpr (hu₁ k (β k)),
        Real.log_prod fun k _ ↦ abs_ne_zero.mpr (hu₂ k (β k))] using h0
    have hsgn_eq : signF2 (Matrix.outerProd u₁ β) = signF2 (Matrix.outerProd u₂ β) := by
      have h0 := sum_mode_eq_zero_of_mem_scalingKer hz_diff β
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, sub_eq_zero] at h0
      simpa only [Matrix.outerProd_apply, signF2_prod Finset.univ _ fun k _ ↦ hu₁ k (β k),
        signF2_prod Finset.univ _ fun k _ ↦ hu₂ k (β k)] using h0
    exact eq_of_abs_eq_of_signF2_eq hT₁_ne hT₂_ne
      (Real.log_injOn_pos (abs_pos.mpr hT₁_ne) (abs_pos.mpr hT₂_ne) hlog_eq) hsgn_eq

/-- Every observation mask `Ω` satisfying unique recovery covers every mode coordinate slice. -/
theorem coversAllModes_of_satisfiesUniqueRecovery (hn : ∀ k : Fin d, 0 < n k)
    {Ω : Finset (TensorGrid n)} (hΩ : SatisfiesUniqueRecovery Ω) : CoversAllModes Ω := by
  rw [coversAllModes_iff]; intro k v
  have hrank := (satisfiesUniqueRecovery_iff_rank_indicatorMatrixF2 k.pos hn Ω).mp hΩ
  exact coversAllModes_iff.mp (coversAllModes_of_rank_indicatorMatrixF2_eq k.pos hn hrank) k v

/-- When `Ω` covers all mode slices, `T_hat` has nonzero entries, `T` is an exact completion,
and unique recovery fails, sign-flipping `T` yields `T' ≠ T` with `T' β ^ 2 = T β ^ 2`. -/
theorem exists_ne_exactCompletion_sq_eq_of_not_satisfiesUniqueRecovery (hd : 0 < d)
    (hn : ∀ k : Fin d, 0 < n k) {Ω : Finset (TensorGrid n)} (hcov : CoversAllModes Ω)
    {T_hat : Ω → ℝ} (hT_hat : ∀ α : Ω, T_hat α ≠ 0) {T : TensorGrid n → ℝ}
    (hT : IsExactCompletion Ω T_hat T) (hnot : ¬ SatisfiesUniqueRecovery Ω) :
    ∃ T' : TensorGrid n → ℝ,
      IsExactCompletion Ω T_hat T' ∧ T' ≠ T ∧ ∀ β : TensorGrid n, T' β ^ 2 = T β ^ 2 := by
  have hlt : (indicatorMatrixF2 Ω).rank < totalDim n - d + 1 :=
    lt_of_le_of_ne (rank_indicatorMatrixF2_le hd hn Ω) fun hrank ↦
      hnot ((satisfiesUniqueRecovery_iff_rank_indicatorMatrixF2 hd hn Ω).mpr hrank)
  rw [isExactCompletion_iff, isRankOneTensor_iff] at hT
  obtain ⟨⟨_, ⟨u, rfl⟩⟩, hobs⟩ := hT
  exact exists_sign_flip_of_rank_lt hd hn hlt (mode_ne_zero_of_coversAllModes hcov hT_hat hobs)
    hobs

/-- Given nonzero observations `T_hat` on `Ω` admitting at least one exact rank-one completion,
the exact completion is unique if and only if `Ω` satisfies unique recovery. -/
theorem existsUnique_exactCompletion_iff_satisfiesUniqueRecovery (hd : 0 < d)
    (hn : ∀ k : Fin d, 0 < n k) {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ}
    (hT_hat : ∀ α : Ω, T_hat α ≠ 0) (hfeas : ∃ T, IsExactCompletion Ω T_hat T) :
    (∃! T : TensorGrid n → ℝ, IsExactCompletion Ω T_hat T) ↔ SatisfiesUniqueRecovery Ω := by
  constructor
  · rintro ⟨T, hT, hT_uniq⟩
    have hcov : CoversAllModes Ω := by
      rw [coversAllModes_iff]; intro k₀ v₀; by_contra hnot; push Not at hnot
      have hT_copy := hT; rw [isExactCompletion_iff, isRankOneTensor_iff] at hT_copy
      obtain ⟨⟨hT_ne, ⟨u, hTu⟩⟩, hobs⟩ := hT_copy
      obtain ⟨β_ne, hβ_ne⟩ : ∃ β_ne : TensorGrid n, Matrix.outerProd u β_ne ≠ 0 := by
        by_contra hall; push Not at hall; exact hT_ne (hTu.trans (funext hall))
      classical
      let c : ℝ := if u k₀ v₀ = 0 then 1 else 2 * u k₀ v₀
      have hc_ne0 : c ≠ 0 := by
        simp only [c]; split_ifs with h0 <;> [exact one_ne_zero; exact mul_ne_zero two_ne_zero h0]
      have hc_ne_u : c ≠ u k₀ v₀ := by
        simp only [c]; split_ifs with h0
        · exact h0 ▸ one_ne_zero
        · exact fun h ↦ h0 (by linarith)
      let u' : (k : Fin d) → Fin (n k) → ℝ := Function.update u k₀ (Function.update (u k₀) v₀ c)
      let β₁ : TensorGrid n := Function.update β_ne k₀ v₀
      have hprod_erase : (∏ k ∈ Finset.univ.erase k₀, u k (β_ne k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦
          Finset.prod_ne_zero_iff.mp (Matrix.outerProd_apply u β_ne ▸ hβ_ne) k (Finset.mem_univ k)
      have hT'_β₁ : Matrix.outerProd u' β₁ = c * ∏ k ∈ Finset.univ.erase k₀, u k (β_ne k) := by
        rw [Matrix.outerProd_apply, prod_update_mode]; simp only [u', Function.update_self]
        exact congr_arg _ (Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
      have hT_β₁ : T β₁ = u k₀ v₀ * ∏ k ∈ Finset.univ.erase k₀, u k (β_ne k) := by
        rw [hTu, Matrix.outerProd_apply, prod_update_mode]
      have hT'_comp : IsExactCompletion Ω T_hat (Matrix.outerProd u') := by
        rw [isExactCompletion_iff, isRankOneTensor_iff]
        refine ⟨⟨fun h0 ↦ mul_ne_zero hc_ne0 hprod_erase
          (hT'_β₁.symm.trans (congr_fun h0 β₁)), ⟨u', rfl⟩⟩, fun α ↦ ?_⟩
        rw [← hobs α, hTu, Matrix.outerProd_apply, Matrix.outerProd_apply]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rcases eq_or_ne k k₀ with rfl | hk
        · simp [u', Function.update_of_ne (hnot α.1 α.2)]
        · simp [u', hk]
      have hval := congr_fun (hT_uniq (Matrix.outerProd u') hT'_comp) β₁
      exact hc_ne_u (mul_right_cancel₀ hprod_erase (hT'_β₁.symm.trans (hval.trans hT_β₁)))
    by_contra hnot_UR
    obtain ⟨T', hT'_comp, hT'_ne, _⟩ :=
      exists_ne_exactCompletion_sq_eq_of_not_satisfiesUniqueRecovery hd hn hcov hT_hat hT hnot_UR
    exact hT'_ne (hT_uniq T' hT'_comp)
  · intro hUR; obtain ⟨T, hT⟩ := hfeas
    exact ⟨T, hT, fun T' hT' ↦ satisfiesUniqueRecovery_iff.mp hUR T_hat hT_hat T' T hT' hT⟩

/-! ### 3. Quadratic square characterization of rank-one tensors -/

/-- In every mode `k`, the opposite pairs `(α₁ k, α₂ k)` and `(α₃ k, α₄ k)` of a square coincide
up to swapping order. -/
theorem IsSquare.coord_eq_or_eq {α₁ α₂ α₃ α₄ : TensorGrid n} (hsq : IsSquare α₁ α₂ α₃ α₄)
    (k : Fin d) : (α₁ k = α₃ k ∧ α₂ k = α₄ k) ∨ (α₁ k = α₄ k ∧ α₂ k = α₃ k) := by
  rw [isSquare_iff] at hsq; have hmax := hsq.2.1 k; have hmin := hsq.2.2 k
  rcases le_total (α₁ k) (α₂ k) with h12 | h21 <;> rcases le_total (α₃ k) (α₄ k) with h34 | h43
  · rw [max_eq_right h12, max_eq_right h34] at hmax; rw [min_eq_left h12, min_eq_left h34] at hmin
    exact Or.inl ⟨hmin, hmax⟩
  · rw [max_eq_right h12, max_eq_left h43] at hmax; rw [min_eq_left h12, min_eq_right h43] at hmin
    exact Or.inr ⟨hmin, hmax⟩
  · rw [max_eq_left h21, max_eq_right h34] at hmax; rw [min_eq_right h21, min_eq_left h34] at hmin
    exact Or.inr ⟨hmax, hmin⟩
  · rw [max_eq_left h21, max_eq_left h43] at hmax; rw [min_eq_right h21, min_eq_right h43] at hmin
    exact Or.inl ⟨hmax, hmin⟩

/-- Every tensor `T` of rank at most one satisfies `T α₁ * T α₂ = T α₃ * T α₄` on every square
`{α₁, α₂ ; α₃, α₄}`. -/
theorem IsRankAtMostOneTensor.mul_eq_of_isSquare {T : TensorGrid n → ℝ}
    (hT : IsRankAtMostOneTensor T) {α₁ α₂ α₃ α₄ : TensorGrid n} (hsq : IsSquare α₁ α₂ α₃ α₄) :
    T α₁ * T α₂ = T α₃ * T α₄ := by
  obtain ⟨u, rfl⟩ := isRankAtMostOneTensor_iff.mp hT
  simp only [Matrix.outerProd_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rcases hsq.coord_eq_or_eq k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, mul_comm]

private lemma isSquare_update_pair [DecidableEq (Fin d)] {γ β : TensorGrid n} {k₀ k₁ : Fin d}
    (hk : k₀ ≠ k₁) (h₀ : β k₀ ≠ γ k₀) (h₁ : β k₁ ≠ γ k₁) :
    IsSquare γ β (Function.update γ k₀ (β k₀)) (Function.update β k₀ (γ k₀)) := by
  rw [isSquare_iff]; refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_false_eq_true, and_self, and_true, not_or]
    exact ⟨⟨fun h ↦ h₀ (congr_fun h k₀).symm, fun h ↦ h₀ (by simpa using (congr_fun h k₀).symm),
      fun h ↦ h₁ (by simpa [hk.symm] using (congr_fun h k₁).symm)⟩,
      ⟨fun h ↦ h₁ (by simpa [hk.symm] using congr_fun h k₁),
      fun h ↦ h₀ (by simpa using congr_fun h k₀)⟩, fun h ↦ h₀ (by simpa using congr_fun h k₀)⟩
  · rcases eq_or_ne k k₀ with rfl | hk' <;> simp [*, max_comm]
  · rcases eq_or_ne k k₀ with rfl | hk' <;> simp [*, min_comm]

private lemma pow_mul_eq_prod_update_of_forall_isSquare (hd : 0 < d) {T : TensorGrid n → ℝ}
    (hsq : ∀ α₁ α₂ α₃ α₄ : TensorGrid n, IsSquare α₁ α₂ α₃ α₄ → T α₁ * T α₂ = T α₃ * T α₄)
    {γ : TensorGrid n} (hγ : T γ ≠ 0) (β : TensorGrid n) :
    T γ ^ (d - 1) * T β = ∏ k : Fin d, T (Function.update γ k (β k)) := by
  suffices ∀ (S : Finset (Fin d)) (β : TensorGrid n), (∀ k ∉ S, β k = γ k) →
      T γ ^ (d - 1) * T β = ∏ k : Fin d, T (Function.update γ k (β k)) from
    this Finset.univ β fun k hk ↦ absurd (Finset.mem_univ k) hk
  intro S; classical
  induction S using Finset.induction_on with
  | empty =>
    intro β hS; obtain rfl : β = γ := funext fun k ↦ hS k (Finset.notMem_empty k)
    simp_rw [Function.update_eq_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_succ, Nat.sub_add_cancel hd]
  | @insert k₀ S hk₀ ih =>
    intro β hS
    by_cases h₀ : β k₀ = γ k₀
    · exact ih β fun k hk ↦ by
        rcases eq_or_ne k k₀ with rfl | hkeq
        · exact h₀
        · exact hS k fun hm ↦ (Finset.mem_insert.mp hm).elim hkeq hk
    · by_cases hall : ∀ k ∈ S, β k = γ k
      · have hother : ∀ k ≠ k₀, β k = γ k := fun k hk ↦ if hmem : k ∈ S then hall k hmem
          else hS k fun hm ↦ (Finset.mem_insert.mp hm).elim hk hmem
        have hβ_upd : Function.update γ k₀ (β k₀) = β := funext fun k ↦ by
          rcases eq_or_ne k k₀ with rfl | hk
          · exact Function.update_self _ _ _
          · rw [Function.update_of_ne hk, hother k hk]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), hβ_upd, Finset.prod_congr rfl
          fun k hk ↦ by rw [hother k (Finset.ne_of_mem_erase hk), Function.update_eq_self]]
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
          Fintype.card_fin, mul_comm]
      · push Not at hall; obtain ⟨k₁, hk₁_S, h₁⟩ := hall
        let α₄ : TensorGrid n := Function.update β k₀ (γ k₀)
        have h_ih := ih α₄ fun k hk ↦ by
          rcases eq_or_ne k k₀ with rfl | hkeq
          · simp [α₄]
          · simp [α₄, hkeq, hS k fun hm ↦ (Finset.mem_insert.mp hm).elim hkeq hk]
        have hsq_eq := hsq γ β (Function.update γ k₀ (β k₀)) α₄
          (isSquare_update_pair (fun heq ↦ hk₀ (heq ▸ hk₁_S)) h₀ h₁)
        rw [prod_update_mode (fun k j ↦ T (Function.update γ k j)) β k₀ (γ k₀),
          Function.update_eq_self] at h_ih
        have hmul_full := Finset.mul_prod_erase Finset.univ
          (fun k ↦ T (Function.update γ k (β k))) (Finset.mem_univ k₀)
        apply mul_left_cancel₀ hγ
        linear_combination (T γ ^ (d - 1)) * hsq_eq + T (Function.update γ k₀ (β k₀)) * h_ih +
          T γ * hmul_full

/-- For positive tensor order `0 < d`, a tensor `T : TensorGrid n → ℝ` has rank at most one if
and only if `T α₁ * T α₂ = T α₃ * T α₄` holds for every square `{α₁, α₂ ; α₃, α₄}`. -/
theorem isRankAtMostOneTensor_iff_forall_isSquare (hd : 0 < d) (T : TensorGrid n → ℝ) :
    IsRankAtMostOneTensor T ↔
      ∀ α₁ α₂ α₃ α₄ : TensorGrid n, IsSquare α₁ α₂ α₃ α₄ → T α₁ * T α₂ = T α₃ * T α₄ := by
  refine ⟨fun hT _ _ _ _ hsq ↦ hT.mul_eq_of_isSquare hsq,
    fun hsq ↦ isRankAtMostOneTensor_iff.mpr ?_⟩
  by_cases hT0 : T = 0
  · subst hT0; refine ⟨fun _ _ ↦ 0, funext fun β ↦ ?_⟩
    rw [Pi.zero_apply, Matrix.outerProd_apply]
    exact (Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) rfl).symm
  · obtain ⟨γ, hγ⟩ : ∃ γ : TensorGrid n, T γ ≠ 0 := by
      by_contra hall; push Not at hall; exact hT0 (funext hall)
    classical
    let u : (k : Fin d) → Fin (n k) → ℝ := fun k j ↦
      (if k = ⟨0, hd⟩ then (T γ ^ (d - 1))⁻¹ else 1) * T (Function.update γ k j)
    refine ⟨u, funext fun β ↦ ?_⟩
    simp only [Matrix.outerProd_apply, u, Finset.prod_mul_distrib,
      ← pow_mul_eq_prod_update_of_forall_isSquare hd hsq hγ β, Finset.prod_ite_eq',
      Finset.mem_univ, ↓reduceIte, inv_mul_cancel_left₀ (pow_ne_zero (d - 1) hγ)]

/-- For positive tensor order `0 < d`, a tensor `T : TensorGrid n → ℝ` has rank one if and only if
`T ≠ 0` and `T α₁ * T α₂ = T α₃ * T α₄` holds for every square `{α₁, α₂ ; α₃, α₄}`. -/
theorem isRankOneTensor_iff_forall_isSquare (hd : 0 < d) (T : TensorGrid n → ℝ) :
    IsRankOneTensor T ↔
      T ≠ 0 ∧ ∀ α₁ α₂ α₃ α₄ : TensorGrid n, IsSquare α₁ α₂ α₃ α₄ → T α₁ * T α₂ = T α₃ * T α₄ := by
  rw [isRankOneTensor_def, isRankAtMostOneTensor_iff_forall_isSquare hd]

end Grid

/-! ### 4. Three-mode index triples and the $2 \times 2 \times 2$ linear recovery example -/

/-- Three-mode grid index triple `(i, j, k) : TensorGrid n` for `n : Fin 3 → ℕ`. -/
def tensorTriple {n : Fin 3 → ℕ} (i : Fin (n 0)) (j : Fin (n 1)) (k : Fin (n 2)) : TensorGrid n :=
  Fin.cons i (Fin.cons j (Fin.cons k fun x : Fin 0 ↦ x.elim0))
/-- Mode-`0` coordinate of `tensorTriple i j k`. -/
@[simp] theorem tensorTriple_zero {n : Fin 3 → ℕ} (i : Fin (n 0)) (j : Fin (n 1))
    (k : Fin (n 2)) : tensorTriple i j k 0 = i := by rfl
/-- Mode-`1` coordinate of `tensorTriple i j k`. -/
@[simp] theorem tensorTriple_one {n : Fin 3 → ℕ} (i : Fin (n 0)) (j : Fin (n 1))
    (k : Fin (n 2)) : tensorTriple i j k 1 = j := by rfl
/-- Mode-`2` coordinate of `tensorTriple i j k`. -/
@[simp] theorem tensorTriple_two {n : Fin 3 → ℕ} (i : Fin (n 0)) (j : Fin (n 1))
    (k : Fin (n 2)) : tensorTriple i j k 2 = k := by rfl
/-- Eta-reconstruction of a three-mode index tuple via `tensorTriple`. -/
@[simp] theorem tensorTriple_eta {n : Fin 3 → ℕ} (α : TensorGrid n) :
    tensorTriple (α 0) (α 1) (α 2) = α := by funext m; fin_cases m <;> rfl
/-- Injectivity of `tensorTriple` in all three coordinates. -/
@[simp] theorem tensorTriple_inj {n : Fin 3 → ℕ} {i₁ i₂ : Fin (n 0)} {j₁ j₂ : Fin (n 1)}
    {k₁ k₂ : Fin (n 2)} :
    tensorTriple i₁ j₁ k₁ = tensorTriple i₂ j₂ k₂ ↔ i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ :=
  ⟨fun h ↦ ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1,
    by simpa using congr_fun h 2⟩, fun ⟨h1, h2, h3⟩ ↦ h1 ▸ h2 ▸ h3 ▸ rfl⟩

/-- Four-observation mask `{(0,0,0), (0,1,1), (1,0,1), (1,1,1)}` on `TensorGrid ![2, 2, 2]`. -/
def example1Mask : Finset (TensorGrid ![2, 2, 2]) :=
  {tensorTriple (0 : Fin 2) (0 : Fin 2) (0 : Fin 2),
   tensorTriple (0 : Fin 2) (1 : Fin 2) (1 : Fin 2),
   tensorTriple (1 : Fin 2) (0 : Fin 2) (1 : Fin 2),
   tensorTriple (1 : Fin 2) (1 : Fin 2) (1 : Fin 2)}
/-- Membership characterization for `example1Mask`. -/
@[simp] theorem mem_example1Mask_iff {α : TensorGrid ![2, 2, 2]} :
    α ∈ example1Mask ↔ α = tensorTriple (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) ∨
      α = tensorTriple (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) ∨
      α = tensorTriple (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) ∨
      α = tensorTriple (1 : Fin 2) (1 : Fin 2) (1 : Fin 2) := by simp [example1Mask]
/-- The binary indicator matrix of `example1Mask` on `![2, 2, 2]` has rank `4` over `ZMod 2`. -/
theorem rank_indicatorMatrixF2_example1Mask : (indicatorMatrixF2 example1Mask).rank = 4 := by
  have hdec : ∀ g : example1Mask → ZMod 2,
      (∀ c : ModeCoord ![2, 2, 2],
        (∑ α : example1Mask, g α * (if α.1 c.1 = c.2 then (1 : ZMod 2) else 0)) = 0) →
      ∀ α : example1Mask, g α = 0 := by decide
  have hli : LinearIndependent (ZMod 2) (indicatorMatrixF2 example1Mask).row := by
    rw [Fintype.linearIndependent_iff]; intro g hg α; refine hdec g (fun c ↦ ?_) α
    have hc := congr_fun hg c; simpa [Matrix.row_apply, Pi.smul_apply, smul_eq_mul] using hc
  rw [LinearIndependent.rank_matrix hli, Fintype.card_coe]; decide
/-- The four-observation mask `example1Mask` on `![2, 2, 2]` satisfies unique recovery. -/
theorem satisfiesUniqueRecovery_example1Mask : SatisfiesUniqueRecovery example1Mask := by
  have hn : ∀ k : Fin 3, 0 < (![2, 2, 2] : Fin 3 → ℕ) k := by decide
  rw [satisfiesUniqueRecovery_iff_rank_indicatorMatrixF2 (by decide) hn,
    rank_indicatorMatrixF2_example1Mask, totalDim_def, Fin.sum_univ_three]; rfl

/-- Observed values `(1, -4, -4, -8)` on `example1Mask` at `(0,0,0)`, `(0,1,1)`, `(1,0,1)`,
and `(1,1,1)`. -/
def example1Obs (α : example1Mask) : ℝ :=
  if α.1 = tensorTriple (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) then 1
  else if α.1 = tensorTriple (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) then -4
  else if α.1 = tensorTriple (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) then -4 else -8
/-- All observed entries of `example1Obs` on `example1Mask` are nonzero. -/
theorem example1Obs_ne_zero (α : example1Mask) : example1Obs α ≠ 0 := by
  simp only [example1Obs]; split_ifs <;> norm_num
/-- Rank-one $2 \times 2 \times 2$ tensor `![1, 2] ⊗ ![1, 2] ⊗ ![1, -2]` completing `example1Obs`
on `example1Mask`. -/
def example1Tensor : TensorGrid ![2, 2, 2] → ℝ :=
  Matrix.outerProd (Fin.cons ![(1 : ℝ), 2]
    (Fin.cons ![(1 : ℝ), 2] (Fin.cons ![(1 : ℝ), -2] fun x : Fin 0 ↦ x.elim0)))
private lemma example1Tensor_apply (i j k : Fin 2) :
    example1Tensor (tensorTriple i j k) =
      ![(1 : ℝ), 2] i * ![(1 : ℝ), 2] j * ![(1 : ℝ), -2] k := by
  rw [example1Tensor, Matrix.outerProd_apply, Fin.prod_univ_three]; rfl
/-- `example1Tensor` is an exact rank-one completion of `example1Obs` on `example1Mask`. -/
theorem isExactCompletion_example1Tensor :
    IsExactCompletion example1Mask example1Obs example1Tensor := by
  rw [isExactCompletion_iff, isRankOneTensor_iff]
  refine ⟨⟨fun h0 ↦ ?_, ⟨_, rfl⟩⟩, ?_⟩
  · have hval := congr_fun h0 (tensorTriple (0 : Fin 2) (0 : Fin 2) (0 : Fin 2))
    rw [example1Tensor_apply] at hval; norm_num at hval
  · rintro ⟨α, hα⟩
    rcases mem_example1Mask_iff.mp hα with rfl | rfl | rfl | rfl <;>
      · rw [example1Tensor_apply]; dsimp only [example1Obs]; split_ifs with h1 h2 h3 <;>
          first | (norm_num; done) | exact absurd h1 (by decide) |
            exact absurd h2 (by decide) | exact absurd h3 (by decide)
/-- `example1Obs` admits a unique exact rank-one completion on `example1Mask`. -/
theorem existsUnique_exactCompletion_example1 :
    ∃! T : TensorGrid ![2, 2, 2] → ℝ, IsExactCompletion example1Mask example1Obs T :=
  (existsUnique_exactCompletion_iff_satisfiesUniqueRecovery (by decide)
    (by decide : ∀ k : Fin 3, 0 < (![2, 2, 2] : Fin 3 → ℕ) k) example1Obs_ne_zero
    ⟨example1Tensor, isExactCompletion_example1Tensor⟩).mpr satisfiesUniqueRecovery_example1Mask
/-- Every exact rank-one completion `T` of `example1Obs` on `example1Mask` coincides with
`example1Tensor` and takes the unobserved values `T (0,1,0) = 2`, `T (1,0,0) = 2`,
`T (1,1,0) = 4`, and `T (0,0,1) = -2`. -/
theorem exactCompletion_example1_values {T : TensorGrid ![2, 2, 2] → ℝ}
    (hT : IsExactCompletion example1Mask example1Obs T) :
    T = example1Tensor ∧
      T (tensorTriple (0 : Fin 2) (1 : Fin 2) (0 : Fin 2)) = 2 ∧
      T (tensorTriple (1 : Fin 2) (0 : Fin 2) (0 : Fin 2)) = 2 ∧
      T (tensorTriple (1 : Fin 2) (1 : Fin 2) (0 : Fin 2)) = 4 ∧
      T (tensorTriple (0 : Fin 2) (0 : Fin 2) (1 : Fin 2)) = -2 := by
  obtain rfl : T = example1Tensor :=
    satisfiesUniqueRecovery_iff.mp satisfiesUniqueRecovery_example1Mask example1Obs
      example1Obs_ne_zero T example1Tensor hT isExactCompletion_example1Tensor
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> (rw [example1Tensor_apply]; norm_num)
end Papers.arxiv_2511_06062
