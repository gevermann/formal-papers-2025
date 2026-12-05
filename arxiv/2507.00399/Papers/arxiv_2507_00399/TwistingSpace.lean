module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Yutong Yan, "The predicable
   dance of random walk: local limit theorems on finitely-generated abelian groups",
   arXiv:2507.00399 (v1), https://arxiv.org/abs/2507.00399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2507_00399.AffineDimension

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.Localization.Integer
import TauCeti.Algebra.Module.Primitive

/-!
# Space-Twisting Automorphisms and Coordinate Alignment on $\mathbb{Z}^k$

This module formalizes the integer-matrix bottom-row realization theorems (with counterexamples and
sharp determinant / unimodularity hypotheses), codimension-one coordinate alignment, and inductive
"twisting space" automorphisms of $\mathbb{Z}^k$ from Evan Randles and Yutong Yan, *"The predicable
dance of random walk: local limit theorems on finitely-generated abelian groups"*,
`arXiv:2507.00399v1`.

## Main declarations

* `Papers.arxiv_2507_00399.not_exists_gl_int_bottomRow_two_zero_det_two`,
  `Papers.arxiv_2507_00399.not_exists_gl_int_bottomRow_two_zero`,
  `Papers.arxiv_2507_00399.not_exists_int_matrix_fin_one_bottomRow_neg_one_det_one`:
  counterexamples to literal $\mathrm{GL}_k(\mathbb{Z})$ membership when $\gcd > 1$ and positive
  determinant at $k = 1$ with negative entry.
* `Papers.arxiv_2507_00399.exists_int_matrix_bottomRow_natAbs_det_eq_gcd`,
  `Papers.arxiv_2507_00399.exists_int_matrix_bottomRow_det_eq_gcd`,
  `Papers.arxiv_2507_00399.exists_gl_int_bottomRow_of_gcd_eq_one`,
  `Papers.arxiv_2507_00399.exists_gl_int_bottomRow_det_one_of_gcd_eq_one`: integer-matrix and
  unimodular $\mathrm{GL}_k(\mathbb{Z})$ bottom-row realization theorems.
* `Papers.arxiv_2507_00399.exists_aut_bottomCoord_const_of_finrank_direction_le`,
  `Papers.arxiv_2507_00399.exists_aut_bottomCoord_const_of_finrank_direction_eq`: codimension-one
  coordinate alignment by an automorphism of $\mathbb{Z}^k$.
* `Papers.arxiv_2507_00399.projFirst`, `Papers.arxiv_2507_00399.projLast`,
  `Papers.arxiv_2507_00399.finSplitAddEquiv`,
  `Papers.arxiv_2507_00399.isIntSetOfDim_projFirst_of_projLast_eq`,
  `Papers.arxiv_2507_00399.exists_aut_projLast_const_of_isIntSetOfDim`,
  `Papers.arxiv_2507_00399.exists_split_addEquiv_of_isIntSetOfDim`: coordinate projections and
  inductive alignment of a $d$-dimensional subset $S \subseteq \mathbb{Z}^k$ into
  $\mathbb{Z}^d \times \{w\}$ with genuinely $d$-dimensional projection onto $\mathbb{Z}^d$.

## Source correspondence

* Lemma 4.9: `exists_aut_projLast_const_of_isIntSetOfDim`,
  `exists_split_addEquiv_of_isIntSetOfDim` (valid for all $0 \le d < k$, resp. $0 \le d \le k$).
* Lemma B.1: `not_exists_gl_int_bottomRow_two_zero_det_two`,
  `not_exists_gl_int_bottomRow_two_zero`,
  `not_exists_int_matrix_fin_one_bottomRow_neg_one_det_one`,
  `exists_int_matrix_bottomRow_natAbs_det_eq_gcd`, `exists_int_matrix_bottomRow_det_eq_gcd`,
  `exists_gl_int_bottomRow_of_gcd_eq_one`, `exists_gl_int_bottomRow_det_one_of_gcd_eq_one`.
* Lemma B.2: `exists_aut_bottomCoord_const_of_finrank_direction_le`,
  `exists_aut_bottomCoord_const_of_finrank_direction_eq`.

## Formalization Notes

* In `arXiv:2507.00399v1`, Lemma B.1 (`\label{isom_matrix}`, Appendix B, lines 1958–1962) states
  that for $k \ge 1$ and integers $a_1, \dots, a_k$ not all zero, there exists
  $M \in \mathrm{Gl}_k(\mathbb{Z})$ with bottom row $(a_1, \dots, a_k)$ and
  $\det M = \gcd(a_1, \dots, a_k)$. Under the standard definition of $\mathrm{GL}_k(\mathbb{Z})$ as
  invertible $k \times k$ integer matrices (`Matrix.GeneralLinearGroup (Fin k) ℤ`), every element
  has unit determinant $\pm 1$, so no such $M \in \mathrm{GL}_k(\mathbb{Z})$ exists when
  $\gcd(a_1, \dots, a_k) > 1$ (`not_exists_gl_int_bottomRow_two_zero_det_two`). The proof in
  Appendix B constructs a nonsingular integer matrix $M \in M_k(\mathbb{Z})$ (invertible over
  $\mathbb{Q}$ and $\mathbb{R}$), and Lemma B.2 deduces $M \in \mathrm{Aut}(\mathbb{Z}^k)$ only in
  the coprime case $\gcd(a_1, \dots, a_k) = 1$. In addition, at $k = 1$ with $a_1 < 0$ (for
  instance $a_1 = -1$), the unique $1 \times 1$ matrix with sole entry $a_1$ has
  $\det M = a_1 = -|a_1| < 0$ rather than $+\gcd(a_1)$
  (`not_exists_int_matrix_fin_one_bottomRow_neg_one_det_one`), because the sign-adjusting row in
  $M'$ requires a row distinct from the bottom row ($k \ge 2$). Both repaired forms are proved:
  $|\det M| = \gcd(a_1, \dots, a_k)$ and $M \in \mathrm{GL}_k(\mathbb{Z})$ (when $\gcd = 1$) for
  all $k \ge 1$, and $\det M = +\gcd(a_1, \dots, a_k)$ for all $k \ge 2$.
-/

public section

namespace Papers.arxiv_2507_00399

open scoped Matrix

/-! ### Appendix B, Lemma B.1: Counterexamples and bottom-row matrices -/

/-- Counterexample to literal `GL_k(ℤ)` membership when `gcd > 1`: on `k = 2` with bottom row
`![2, 0]` (which satisfies `gcd(2, 0) = 2`), no matrix in `GL_2(ℤ)` has bottom row `![2, 0]` and
determinant `2`, since every matrix in `GL_2(ℤ)` has unit determinant `±1`. -/
theorem not_exists_gl_int_bottomRow_two_zero_det_two :
    ¬ ∃ M : Matrix.GeneralLinearGroup (Fin 2) ℤ, M.1 1 = ![2, 0] ∧ M.1.det = 2 := by
  rintro ⟨M, -, hdet⟩
  have hunit : IsUnit M.1.det := (Matrix.GeneralLinearGroup.det M).isUnit
  rw [hdet, Int.isUnit_iff] at hunit
  omega

/-- Stronger obstruction for `a = ![2, 0]`: no matrix in `GL_2(ℤ)` can have bottom row `![2, 0]`,
regardless of its determinant, since row `1` is divisible by `2` and hence `2 ∣ det M`. -/
theorem not_exists_gl_int_bottomRow_two_zero :
    ¬ ∃ M : Matrix.GeneralLinearGroup (Fin 2) ℤ, M.1 1 = ![2, 0] := by
  rintro ⟨M, hrow⟩
  have hunit : IsUnit M.1.det := (Matrix.GeneralLinearGroup.det M).isUnit
  have hdet : M.1.det = M.1 0 0 * (M.1 1) 1 - M.1 0 1 * (M.1 1) 0 := Matrix.det_fin_two M.1
  rw [hrow] at hdet
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    zero_sub] at hdet
  rw [hdet, Int.isUnit_iff] at hunit
  omega

/-- Counterexample at `k = 1` with `a = ![-1]`: no `1 × 1` integer matrix with bottom row `![-1]`
can have positive determinant `+1 = gcd(-1)`, since its sole entry and determinant equal `-1`. -/
theorem not_exists_int_matrix_fin_one_bottomRow_neg_one_det_one :
    ¬ ∃ M : Matrix (Fin 1) (Fin 1) ℤ, M 0 = ![-1] ∧ M.det = 1 := by
  rintro ⟨M, hrow, hdet⟩
  rw [Matrix.det_fin_one, congrFun hrow 0] at hdet
  simp at hdet

/-- Helper constructing a unimodular integer matrix whose bottom row is a given primitive vector
`u : Fin k → ℤ`. -/
private theorem exists_unimodular_int_matrix_bottomRow_of_isPrimitive {k : ℕ} (hk : 0 < k)
    {u : Fin k → ℤ} (hu : TauCeti.IsPrimitive u) :
    ∃ U : Matrix (Fin k) (Fin k) ℤ,
      U ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = u ∧ IsUnit U.det := by
  obtain ⟨m, b₀, j₀, hbj₀⟩ := hu.exists_basis
  have hmk : m = k := by
    have hcard := Module.finrank_eq_card_basis b₀
    simpa using hcard.symm
  subst hmk
  classical
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hk zero_lt_one⟩
  let b : Module.Basis (Fin m) ℤ (Fin m → ℤ) := b₀.reindex (Equiv.swap j₀ lastIdx)
  have hblast : b lastIdx = u := by
    simp [b, hbj₀]
  let e := Pi.basisFun ℤ (Fin m)
  let U : Matrix (Fin m) (Fin m) ℤ := Matrix.transpose (e.toMatrix b)
  have hU_row : U lastIdx = u := by
    ext j
    simp [U, e, Matrix.transpose_apply, Module.Basis.toMatrix_apply, hblast]
  have hU_unit : IsUnit U.det := by
    rw [Matrix.det_transpose]
    exact Matrix.isUnit_det_of_right_inverse (e.toMatrix_mul_toMatrix_flip b)
  exact ⟨U, hU_row, hU_unit⟩

private theorem gcd_natAbs_eq_of_isPrimitive_zsmul {k : ℕ} {d : ℤ} {u a : Fin k → ℤ}
    (hu : TauCeti.IsPrimitive u) (ha : a = d • u) :
    d.natAbs = Finset.univ.gcd (fun i : Fin k ↦ (a i).natAbs) := by
  set g : ℕ := Finset.univ.gcd (fun i : Fin k ↦ (a i).natAbs)
  apply Nat.dvd_antisymm
  · refine Finset.dvd_gcd fun i _ ↦ ?_
    have hai : a i = d * u i := by simpa [zsmul_eq_mul] using congrFun ha i
    rw [hai, Int.natAbs_mul]
    exact dvd_mul_right d.natAbs (u i).natAbs
  · obtain ⟨f, hfu⟩ := TauCeti.isPrimitive_def.mp hu
    have hfa : f a = d := by rw [ha, map_smul, hfu, smul_eq_mul, mul_one]
    have hsum : a = ∑ i : Fin k, a i • Pi.single i (1 : ℤ) := by ext j; simp [Pi.single_apply]
    have hgdvd : (g : ℤ) ∣ d := by
      rw [← hfa]
      conv_rhs => rw [hsum, map_sum]
      refine Finset.dvd_sum fun i _ ↦ ?_
      rw [map_zsmul, zsmul_eq_mul]
      have hg_i : g ∣ (a i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
      exact dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr hg_i) _
    have hnat := Int.natAbs_dvd_natAbs.mpr hgdvd
    rwa [Int.natAbs_natCast] at hnat

private theorem diagonal_mul_apply_row {k : ℕ} [DecidableEq (Fin k)] (c : Fin k → ℤ)
    (A : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) :
    (Matrix.diagonal c * A) i j = c i * A i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp
  · intro m _ hm; simp [Matrix.diagonal_apply_ne _ hm.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

/-- For any `k ≥ 1` and nonzero `a : Fin k → ℤ`, there exists `M : Matrix (Fin k) (Fin k) ℤ` with
bottom row `a`, `|det M| = gcd_i |a_i|`, and invertible real cast `M.map (↑)`. -/
theorem exists_int_matrix_bottomRow_natAbs_det_eq_gcd {k : ℕ} (hk : 0 < k)
    {a : Fin k → ℤ} (ha : ∃ i, a i ≠ 0) :
    ∃ M : Matrix (Fin k) (Fin k) ℤ,
      M ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = a ∧
        M.det.natAbs = Finset.univ.gcd (fun i ↦ (a i).natAbs) ∧
        IsUnit (M.map (Int.cast : ℤ → ℝ)).det := by
  have ha_ne : a ≠ 0 := by obtain ⟨i, hi⟩ := ha; exact fun h ↦ hi (congrFun h i)
  obtain ⟨d, u, hd_pos, hu_prim, ha_eq⟩ := TauCeti.exists_eq_zsmul_isPrimitive ha_ne
  obtain ⟨U, hU_row, hU_unit⟩ := exists_unimodular_int_matrix_bottomRow_of_isPrimitive hk hu_prim
  have hd_eq_g := gcd_natAbs_eq_of_isPrimitive_zsmul hu_prim ha_eq
  classical
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  let D : Matrix (Fin k) (Fin k) ℤ := Matrix.diagonal (Function.update 1 lastIdx d)
  let M : Matrix (Fin k) (Fin k) ℤ := D * U
  have hM_row : M lastIdx = a := by
    ext j
    change (Matrix.diagonal (Function.update 1 lastIdx d) * U) lastIdx j = a j
    rw [diagonal_mul_apply_row, Function.update_self, congrFun hU_row j]
    simpa [zsmul_eq_mul] using (congrFun ha_eq j).symm
  have hD_det : D.det = d := by
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ lastIdx)]; simp
  have hM_det : M.det = d * U.det := by rw [Matrix.det_mul, hD_det]
  have hU_abs : U.det.natAbs = 1 := Int.natAbs_eq_iff.mpr (Int.isUnit_iff.mp hU_unit)
  have hM_abs : M.det.natAbs = Finset.univ.gcd (fun i ↦ (a i).natAbs) := by
    rw [hM_det, Int.natAbs_mul, hU_abs, mul_one, hd_eq_g]
  have hM_ne : M.det ≠ 0 := hM_det ▸ mul_ne_zero hd_pos.ne' hU_unit.ne_zero
  have hM_real : IsUnit (M.map (Int.cast : ℤ → ℝ)).det := by
    have hcast : (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) M).symm
    change IsUnit (M.map (Int.castRingHom ℝ)).det
    rw [hcast]
    exact Ne.isUnit (by exact_mod_cast hM_ne)
  exact ⟨M, hM_row, hM_abs, hM_real⟩

/-- For any `k ≥ 2` and nonzero `a : Fin k → ℤ`, there exists `M : Matrix (Fin k) (Fin k) ℤ` with
bottom row `a`, `det M = gcd_i |a_i| > 0`, and invertible real cast `M.map (↑)`. -/
theorem exists_int_matrix_bottomRow_det_eq_gcd {k : ℕ} (hk : 2 ≤ k)
    {a : Fin k → ℤ} (ha : ∃ i, a i ≠ 0) :
    ∃ M : Matrix (Fin k) (Fin k) ℤ,
      M ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = a ∧
        M.det = ((Finset.univ.gcd fun i ↦ (a i).natAbs : ℕ) : ℤ) ∧
        0 < M.det ∧
        IsUnit (M.map (Int.cast : ℤ → ℝ)).det := by
  obtain ⟨M₀, hrow₀, habs₀, hreal₀⟩ :=
    exists_int_matrix_bottomRow_natAbs_det_eq_gcd (by omega : 0 < k) ha
  set g : ℕ := Finset.univ.gcd (fun i : Fin k ↦ (a i).natAbs)
  have hg_pos : 0 < g := by
    obtain ⟨i, hi⟩ := ha
    refine Nat.pos_of_ne_zero fun hg0 ↦ hi ?_
    exact Int.natAbs_eq_zero.mp (Finset.gcd_eq_zero_iff.mp hg0 i (Finset.mem_univ i))
  rcases Int.natAbs_eq M₀.det with hpos | hneg
  · rw [habs₀] at hpos
    exact ⟨M₀, hrow₀, hpos, by omega, hreal₀⟩
  · rw [habs₀] at hneg
    classical
    let zeroIdx : Fin k := ⟨0, by omega⟩
    let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    have hne : lastIdx ≠ zeroIdx := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp [lastIdx, zeroIdx] at hval; omega
    let S : Matrix (Fin k) (Fin k) ℤ := Matrix.diagonal (Function.update 1 zeroIdx (-1))
    let M : Matrix (Fin k) (Fin k) ℤ := S * M₀
    have hS_det : S.det = -1 := by
      rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ zeroIdx)]; simp
    have hM_det : M.det = (g : ℤ) := by rw [Matrix.det_mul, hS_det, hneg]; ring
    have hM_row : M lastIdx = a := by
      ext j
      change (Matrix.diagonal (Function.update (1 : Fin k → ℤ) zeroIdx (-1)) * M₀) lastIdx j = a j
      rw [diagonal_mul_apply_row, Function.update_of_ne hne, Pi.one_apply, one_mul,
        congrFun hrow₀ j]
    have hM_real : IsUnit (M.map (Int.cast : ℤ → ℝ)).det := by
      have hcast : (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) :=
        (RingHom.map_det (Int.castRingHom ℝ) M).symm
      change IsUnit (M.map (Int.castRingHom ℝ)).det
      rw [hcast, hM_det]
      exact Ne.isUnit (by exact_mod_cast hg_pos.ne')
    exact ⟨M, hM_row, hM_det, by omega, hM_real⟩

/-- Coprime unimodular specialization valid for all `k ≥ 1`: when `gcd_i |a_i| = 1`, there exists
`M ∈ GL_k(ℤ)` whose bottom row is `a`. -/
theorem exists_gl_int_bottomRow_of_gcd_eq_one {k : ℕ} (hk : 0 < k) {a : Fin k → ℤ}
    (hgcd : Finset.univ.gcd (fun i ↦ (a i).natAbs) = 1) :
    ∃ M : Matrix.GeneralLinearGroup (Fin k) ℤ,
      M.1 ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = a := by
  have ha : ∃ i, a i ≠ 0 := by
    by_contra! hall
    have hg0 : Finset.univ.gcd (fun i : Fin k ↦ (a i).natAbs) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ ↦ by simp [hall i]
    omega
  obtain ⟨M, hrow, habs, -⟩ := exists_int_matrix_bottomRow_natAbs_det_eq_gcd hk ha
  rw [hgcd] at habs
  exact ⟨Matrix.GeneralLinearGroup.mk'' M (Int.isUnit_iff.mpr (Int.natAbs_eq_iff.mp habs)), hrow⟩

/-- Coprime unimodular specialization with positive determinant `+1` for `k ≥ 2`: when
`gcd_i |a_i| = 1`, there exists `M ∈ GL_k(ℤ)` with bottom row `a` and `det M = 1`. -/
theorem exists_gl_int_bottomRow_det_one_of_gcd_eq_one {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℤ}
    (hgcd : Finset.univ.gcd (fun i ↦ (a i).natAbs) = 1) :
    ∃ M : Matrix.GeneralLinearGroup (Fin k) ℤ,
      M.1 ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = a ∧ M.1.det = 1 := by
  have ha : ∃ i, a i ≠ 0 := by
    by_contra! hall
    have hg0 : Finset.univ.gcd (fun i : Fin k ↦ (a i).natAbs) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ ↦ by simp [hall i]
    omega
  obtain ⟨M, hrow, hdet, -, -⟩ := exists_int_matrix_bottomRow_det_eq_gcd hk ha
  rw [hgcd, Nat.cast_one] at hdet
  exact ⟨Matrix.GeneralLinearGroup.mk'' M (by simp [hdet]), hrow, hdet⟩

/-! ### Appendix B, Lemma B.2: Codimension-one coordinate alignment -/

/-- Rational embedding `ℤ^k → ℚ^k` used internally to construct integer covectors. -/
private def ratCastVec {k : ℕ} (z : Fin k → ℤ) : Fin k → ℚ :=
  fun i ↦ (z i : ℚ)

/-- If `S ⊆ ℤ^k` (`k ≥ 1`) lies inside an affine subspace of `ℝ^k` of dimension at most `k - 1`,
there exists an automorphism `Φ` of `ℤ^k` and an integer `w` such that the last coordinate of
`Φ x` equals `w` for all `x ∈ S`. -/
theorem exists_aut_bottomCoord_const_of_finrank_direction_le {k : ℕ} (hk : 0 < k)
    {S : Set (Fin k → ℤ)} {A : AffineSubspace ℝ (Fin k → ℝ)}
    (hSA : intCastVec '' S ⊆ (A : Set (Fin k → ℝ)))
    (hA : Module.finrank ℝ A.direction ≤ k - 1) :
    ∃ (Φ : (Fin k → ℤ) ≃+ (Fin k → ℤ)) (w : ℤ),
      ∀ x ∈ S, Φ x ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = w := by
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    set D : Set (Fin k → ℤ) := (· - x₀) '' S
    have hD_le : Submodule.span ℝ (intCastVec '' D) ≤ A.direction := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [intCastVec_sub]
      exact AffineSubspace.vsub_mem_direction
        (hSA (Set.mem_image_of_mem intCastVec hx))
        (hSA (Set.mem_image_of_mem intCastVec hx₀))
    have hdim_int : Module.finrank ℤ (Submodule.span ℤ D) ≤ k - 1 := by
      rw [← finrank_real_span_intCastVec_eq]
      exact (Submodule.finrank_mono hD_le).trans hA
    set V : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ (ratCastVec '' D)
    have hdim_rat : Module.finrank ℚ V < Module.finrank ℚ (Fin k → ℚ) := by
      have hV_eq : V = Submodule.span ℚ ((fun z : Fin k → ℤ ↦ fun i ↦ (z i : ℚ)) '' D) := rfl
      rw [hV_eq, finrank_field_span_intCast_eq ℚ D]
      have hfin_top : Module.finrank ℚ (Fin k → ℚ) = k := by simp
      omega
    have hV_ne_top : V ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hdim_rat
      exact lt_irrefl _ hdim_rat
    obtain ⟨v, hv⟩ : ∃ v, v ∉ V := by
      by_contra! hall
      exact hV_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨f, hfv, hfV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
    let q : Fin k → ℚ := fun i ↦ f (Pi.single i 1)
    have hfq (u : Fin k → ℚ) : f u = dotProduct q u := by
      have hu : u = ∑ i : Fin k, u i • Pi.single i (1 : ℚ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hu, map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, q]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    obtain ⟨⟨m, hm⟩, hmq⟩ :=
      IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
    choose a₀ ha₀ using fun i ↦ hmq i (Finset.mem_univ i)
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hm
    have ha₀_ne : a₀ ≠ 0 := by
      intro h0
      apply hfv
      rw [hfq]
      have hq0 : q = 0 := by
        ext i
        have hi : (a₀ i : ℚ) = (m : ℚ) * q i := by simpa using ha₀ i
        rw [h0, Pi.zero_apply, Int.cast_zero] at hi
        exact (mul_eq_zero.mp hi.symm).resolve_left hm0
      rw [hq0, zero_dotProduct]
    obtain ⟨d, a, hd_pos, ha_prim, ha₀_eq⟩ := TauCeti.exists_eq_zsmul_isPrimitive ha₀_ne
    have hgcd_a : Finset.univ.gcd (fun i : Fin k ↦ (a i).natAbs) = 1 :=
      (gcd_natAbs_eq_of_isPrimitive_zsmul ha_prim (one_smul ℤ a).symm).symm
    have north_D (z : Fin k → ℤ) (hz : z ∈ D) : dotProduct a z = 0 := by
      have hzV : ratCastVec z ∈ V := Submodule.subset_span ⟨z, hz, rfl⟩
      have hfz : f (ratCastVec z) = 0 := by
        have hm' := Submodule.mem_map_of_mem (f := f) hzV
        rwa [hfV, Submodule.mem_bot] at hm'
      rw [hfq] at hfz
      have ha₀_dot : ((dotProduct a₀ z : ℤ) : ℚ) = 0 := by
        have hscale : (fun i ↦ (a₀ i : ℚ)) = (m : ℚ) • q := by
          ext i
          simpa using ha₀ i
        calc ((dotProduct a₀ z : ℤ) : ℚ)
            = dotProduct (fun i ↦ (a₀ i : ℚ)) (ratCastVec z) := by
                simp [dotProduct, ratCastVec]
          _ = (m : ℚ) * dotProduct q (ratCastVec z) := by
                rw [hscale, smul_dotProduct, smul_eq_mul]
          _ = 0 := by rw [hfz, mul_zero]
      have ha₀_int : dotProduct a₀ z = 0 := by exact_mod_cast ha₀_dot
      rw [ha₀_eq, smul_dotProduct, zsmul_eq_mul] at ha₀_int
      exact (mul_eq_zero.mp ha₀_int).resolve_left hd_pos.ne'
    obtain ⟨M, hM_row⟩ := exists_gl_int_bottomRow_of_gcd_eq_one hk hgcd_a
    let Φ : (Fin k → ℤ) ≃+ (Fin k → ℤ) :=
      (Matrix.GeneralLinearGroup.toLin M).toLinearEquiv.toAddEquiv
    let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    have hΦ_last (z : Fin k → ℤ) : Φ z lastIdx = dotProduct a z := by
      change (M.1 *ᵥ z) lastIdx = dotProduct a z
      rw [Matrix.mulVec, hM_row]
    refine ⟨Φ, Φ x₀ lastIdx, fun x hx ↦ ?_⟩
    have hsub : Φ x lastIdx - Φ x₀ lastIdx = 0 := by
      have hmap : Φ x lastIdx - Φ x₀ lastIdx = Φ (x - x₀) lastIdx := by
        simp [map_sub]
      rw [hmap, hΦ_last, north_D (x - x₀) ⟨x, hx, rfl⟩]
    exact sub_eq_zero.mp hsub
  · refine ⟨AddEquiv.refl (Fin k → ℤ), 0, fun x hx ↦ ?_⟩
    exact False.elim (hS ⟨x, hx⟩)

/-- Codimension-one coordinate alignment for subsets contained in a `(k - 1)`-dimensional affine
subspace of `ℝ^k`. -/
theorem exists_aut_bottomCoord_const_of_finrank_direction_eq {k : ℕ} (hk : 0 < k)
    {S : Set (Fin k → ℤ)}
    (hS : ∃ A : AffineSubspace ℝ (Fin k → ℝ),
      intCastVec '' S ⊆ (A : Set (Fin k → ℝ)) ∧ Module.finrank ℝ A.direction = k - 1) :
    ∃ (Φ : (Fin k → ℤ) ≃+ (Fin k → ℤ)) (w : ℤ),
      ∀ x ∈ S, Φ x ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = w := by
  obtain ⟨A, hSA, hA⟩ := hS
  exact exists_aut_bottomCoord_const_of_finrank_direction_le hk hSA hA.le

/-! ### Coordinate projections and Lemma 4.9 -/

/-- Projection of `ℤ^k` onto its first `d` coordinates (`Fin d → ℤ`), for `d ≤ k`. -/
def projFirst {k d : ℕ} (hdk : d ≤ k) (x : Fin k → ℤ) : Fin d → ℤ :=
  fun i ↦ x (Fin.castLE hdk i)

theorem projFirst_def {k d : ℕ} (hdk : d ≤ k) (x : Fin k → ℤ) :
    projFirst hdk x = fun i ↦ x (Fin.castLE hdk i) := by
  rfl

@[simp, grind =]
theorem projFirst_apply {k d : ℕ} (hdk : d ≤ k) (x : Fin k → ℤ) (i : Fin d) :
    projFirst hdk x i = x (Fin.castLE hdk i) := by
  rfl

@[simp, grind =]
theorem projFirst_zero {k d : ℕ} (hdk : d ≤ k) :
    projFirst hdk (0 : Fin k → ℤ) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem projFirst_add {k d : ℕ} (hdk : d ≤ k) (x y : Fin k → ℤ) :
    projFirst hdk (x + y) = projFirst hdk x + projFirst hdk y := by
  ext i
  simp

@[simp, grind =]
theorem projFirst_neg {k d : ℕ} (hdk : d ≤ k) (x : Fin k → ℤ) :
    projFirst hdk (-x) = -projFirst hdk x := by
  ext i
  simp

@[simp, grind =]
theorem projFirst_sub {k d : ℕ} (hdk : d ≤ k) (x y : Fin k → ℤ) :
    projFirst hdk (x - y) = projFirst hdk x - projFirst hdk y := by
  ext i
  simp

/-- Projection of `ℤ^k` onto its last `k - d` coordinates (`Fin (k - d) → ℤ`), for `d ≤ k`. -/
def projLast {k d : ℕ} (hdk : d ≤ k) (x : Fin k → ℤ) : Fin (k - d) → ℤ :=
  fun j ↦ x ⟨d + j.1, by omega⟩

theorem projLast_def {k d : ℕ} (hdk : d ≤ k) (x : Fin k → ℤ) :
    projLast hdk x = fun j ↦ x ⟨d + j.1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem projLast_apply {k d : ℕ} (hdk : d ≤ k) (x : Fin k → ℤ) (j : Fin (k - d)) :
    projLast hdk x j = x ⟨d + j.1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem projLast_zero {k d : ℕ} (hdk : d ≤ k) :
    projLast hdk (0 : Fin k → ℤ) = 0 := by
  ext j
  simp

@[simp, grind =]
theorem projLast_add {k d : ℕ} (hdk : d ≤ k) (x y : Fin k → ℤ) :
    projLast hdk (x + y) = projLast hdk x + projLast hdk y := by
  ext j
  simp

@[simp, grind =]
theorem projLast_neg {k d : ℕ} (hdk : d ≤ k) (x : Fin k → ℤ) :
    projLast hdk (-x) = -projLast hdk x := by
  ext j
  simp

@[simp, grind =]
theorem projLast_sub {k d : ℕ} (hdk : d ≤ k) (x y : Fin k → ℤ) :
    projLast hdk (x - y) = projLast hdk x - projLast hdk y := by
  ext j
  simp

/-- Canonical additive group isomorphism `ℤ^k ≃+ ℤ^d × ℤ^{k - d}` splitting a vector into its
first `d` and last `k - d` coordinates, for `d ≤ k`. -/
def finSplitAddEquiv {k d : ℕ} (hdk : d ≤ k) :
    (Fin k → ℤ) ≃+ (Fin d → ℤ) × (Fin (k - d) → ℤ) where
  toFun x := (projFirst hdk x, projLast hdk x)
  invFun p i :=
    if hi : i.1 < d then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1 - d, by omega⟩
  left_inv x := by
    ext i
    dsimp
    split_ifs with hi
    · simp [projFirst, Fin.castLE]
    · simp only [projLast_apply]
      exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv := by
    rintro ⟨u, v⟩
    ext i
    · simp only [projFirst_apply, Fin.val_castLE]
      split_ifs with hi
      · rfl
      · exact False.elim (hi i.2)
    · simp only [projLast_apply]
      split_ifs with hi
      · omega
      · exact congrArg v (Fin.ext (by dsimp; omega))
  map_add' x y := by
    ext <;> simp

@[simp, grind =]
theorem finSplitAddEquiv_apply {k d : ℕ} (hdk : d ≤ k) (x : Fin k → ℤ) :
    finSplitAddEquiv hdk x = (projFirst hdk x, projLast hdk x) := by
  rfl

@[simp, grind =]
theorem finSplitAddEquiv_symm_apply_castLE {k d : ℕ} (hdk : d ≤ k)
    (p : (Fin d → ℤ) × (Fin (k - d) → ℤ)) (i : Fin d) :
    (finSplitAddEquiv hdk).symm p (Fin.castLE hdk i) = p.1 i := by
  change (if hi : i.1 < d then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - d, _⟩) = p.1 i
  split_ifs with hi
  · rfl
  · exact False.elim (hi i.2)

@[simp, grind =]
theorem finSplitAddEquiv_symm_apply_natAdd {k d : ℕ} (hdk : d ≤ k)
    (p : (Fin d → ℤ) × (Fin (k - d) → ℤ)) (j : Fin (k - d)) :
    (finSplitAddEquiv hdk).symm p ⟨d + j.1, by omega⟩ = p.2 j := by
  change (if hi : d + j.1 < d then p.1 ⟨d + j.1, hi⟩ else p.2 ⟨(d + j.1) - d, _⟩) = p.2 j
  split_ifs with hi
  · omega
  · exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- If `T ⊆ ℤ^k` is `d`-dimensional and `projLast hrk` is constant on `T`, then
`projFirst hrk '' T` is `d`-dimensional in `ℤ^r`. -/
theorem isIntSetOfDim_projFirst_of_projLast_eq {k r d : ℕ} (hrk : r ≤ k)
    {T : Set (Fin k → ℤ)} (hT : IsIntSetOfDim T d) {w : Fin (k - r) → ℤ}
    (hw : ∀ y ∈ T, projLast hrk y = w) :
    IsIntSetOfDim (projFirst hrk '' T) d := by
  obtain ⟨y₀, hy₀⟩ := hT.nonempty
  rw [isIntSetOfDim_iff_finrank_int_span_sub (Set.mem_image_of_mem (projFirst hrk) hy₀)]
  have hdimT := (isIntSetOfDim_iff_finrank_int_span_sub hy₀ d).mp hT
  let p₁ : (Fin k → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
    { toFun := projFirst hrk
      map_add' := projFirst_add hrk
      map_smul' := fun c x ↦ by ext i; simp }
  have himg : (· - projFirst hrk y₀) '' (projFirst hrk '' T) = p₁ '' ((· - y₀) '' T) := by
    ext u
    simp only [p₁, LinearMap.coe_mk, AddHom.coe_mk, Set.mem_image, exists_exists_and_eq_and,
      projFirst_sub]
  rw [himg, ← Submodule.map_span]
  set M : Submodule ℤ (Fin k → ℤ) := Submodule.span ℤ ((· - y₀) '' T)
  have hM_last : ∀ z ∈ M, projLast hrk z = 0 := by
    refine fun z hz ↦ Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨y, hy, rfl⟩
      rw [projLast_sub, hw y hy, hw y₀ hy₀, sub_self]
    · exact projLast_zero hrk
    · intro x y _ _ hx hy
      rw [projLast_add, hx, hy, add_zero]
    · intro c x _ hx
      have hc : projLast hrk (c • x) = c • projLast hrk x := by ext j; simp
      rw [hc, hx, smul_zero]
  have hinj : Function.Injective (p₁.domRestrict M) := by
    intro u v huv
    apply Subtype.ext
    apply (finSplitAddEquiv hrk).injective
    rw [finSplitAddEquiv_apply, finSplitAddEquiv_apply]
    refine Prod.ext huv ?_
    rw [hM_last u.1 u.2, hM_last v.1 v.2]
  have hrange : LinearMap.range (p₁.domRestrict M) = M.map p₁ := by
    ext u
    simp [M]
  calc Module.finrank ℤ (M.map p₁)
      = Module.finrank ℤ (LinearMap.range (p₁.domRestrict M)) := by rw [hrange]
    _ = Module.finrank ℤ M := (LinearEquiv.ofInjective (p₁.domRestrict M) hinj).finrank_eq.symm
    _ = d := hdimT

/-- Inductive helper for coordinate alignment across arbitrary codimension `m = k - d`. -/
private theorem exists_aut_projLast_const_aux :
    ∀ (m : ℕ) {k d : ℕ} (hdk : d ≤ k) (_ : k - d = m) {S : Set (Fin k → ℤ)},
      IsIntSetOfDim S d →
        ∃ (Φ : (Fin k → ℤ) ≃+ (Fin k → ℤ)) (w : Fin (k - d) → ℤ),
          ∀ x ∈ S, projLast hdk (Φ x) = w
  | 0, k, d, hdk, hm, S, _ => by
    refine ⟨AddEquiv.refl (Fin k → ℤ), 0, fun x _ ↦ ?_⟩
    ext j
    exact False.elim (by have := j.2; omega)
  | m + 1, k, d, hdk, hm, S, hS => by
    have hk : 0 < k := by omega
    have hk1 : k - 1 ≤ k := by omega
    have hdk1 : d ≤ k - 1 := by omega
    have hdim_dir : Module.finrank ℝ (affineSpan ℝ (intCastVec '' S)).direction ≤ k - 1 := by
      rw [direction_affineSpan]
      have hdim := ((isIntSetOfDim_iff_vectorSpan S d).mp hS).2
      omega
    obtain ⟨Φ₁, w_last, hw_last⟩ :=
      exists_aut_bottomCoord_const_of_finrank_direction_le hk
        (subset_affineSpan ℝ (intCastVec '' S)) hdim_dir
    have hS₁_dim : IsIntSetOfDim (projFirst hk1 '' (Φ₁ '' S)) d := by
      refine isIntSetOfDim_projFirst_of_projLast_eq hk1 ((isIntSetOfDim_aut_iff Φ₁ S d).mpr hS)
        (w := fun _ ↦ w_last) fun y hy ↦ ?_
      obtain ⟨x, hx, rfl⟩ := hy
      ext j
      have hj0 : k - 1 + j.1 = k - 1 := by omega
      have hidx : (⟨k - 1 + j.1, by omega⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ :=
        Fin.ext hj0
      rw [projLast_apply, hidx]
      exact hw_last x hx
    obtain ⟨Ψ, w', hw'⟩ :=
      exists_aut_projLast_const_aux m hdk1 (by omega : k - 1 - d = m) hS₁_dim
    let Φ₂ : (Fin k → ℤ) ≃+ (Fin k → ℤ) :=
      (finSplitAddEquiv hk1).trans
        ((Ψ.prodCongr (AddEquiv.refl (Fin (k - (k - 1)) → ℤ))).trans (finSplitAddEquiv hk1).symm)
    let w : Fin (k - d) → ℤ := fun j ↦
      if hj : j.1 < k - 1 - d then w' ⟨j.1, hj⟩ else w_last
    refine ⟨Φ₁.trans Φ₂, w, fun x hx ↦ ?_⟩
    ext j
    simp only [AddEquiv.trans_apply, projLast_apply]
    dsimp only [w]
    split_ifs with hj
    · have hlt : d + j.1 < k - 1 := by omega
      have hidx : (⟨d + j.1, by omega⟩ : Fin k) = Fin.castLE hk1 ⟨d + j.1, hlt⟩ := rfl
      rw [hidx]
      change (finSplitAddEquiv hk1).symm (Ψ (projFirst hk1 (Φ₁ x)), projLast hk1 (Φ₁ x))
        (Fin.castLE hk1 ⟨d + j.1, hlt⟩) = w' ⟨j.1, hj⟩
      rw [finSplitAddEquiv_symm_apply_castLE]
      have hy_mem : projFirst hk1 (Φ₁ x) ∈ projFirst hk1 '' (Φ₁ '' S) :=
        ⟨Φ₁ x, Set.mem_image_of_mem Φ₁ hx, rfl⟩
      exact congrFun (hw' _ hy_mem) ⟨j.1, hj⟩
    · have heq : d + j.1 = k - 1 := by omega
      let z0 : Fin (k - (k - 1)) := ⟨0, by omega⟩
      have hidx : (⟨d + j.1, by omega⟩ : Fin k) = ⟨(k - 1) + z0.1, by omega⟩ :=
        Fin.ext (by dsimp [z0]; omega)
      rw [hidx]
      change (finSplitAddEquiv hk1).symm (Ψ (projFirst hk1 (Φ₁ x)), projLast hk1 (Φ₁ x))
        ⟨(k - 1) + z0.1, by omega⟩ = w_last
      rw [finSplitAddEquiv_symm_apply_natAdd]
      dsimp only
      rw [projLast_apply]
      have hidx2 : (⟨k - 1 + z0.1, by omega⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ :=
        Fin.ext (by simp [z0])
      rw [hidx2]
      exact hw_last x hx

/-- Space-twisting automorphism theorem: for any `d`-dimensional subset `S ⊆ ℤ^k` with `d < k`,
there exists an automorphism `Φ` of `ℤ^k` and `w ∈ ℤ^{k - d}` such that `Φ` sends `S` into
`ℤ^d × {w}` and the projection of `Φ(S)` onto the first `d` coordinates is `d`-dimensional. -/
theorem exists_aut_projLast_const_of_isIntSetOfDim {k d : ℕ} {S : Set (Fin k → ℤ)}
    (hS : IsIntSetOfDim S d) (hdk : d < k) :
    ∃ (Φ : (Fin k → ℤ) ≃+ (Fin k → ℤ)) (w : Fin (k - d) → ℤ),
      (∀ x ∈ S, projLast hdk.le (Φ x) = w) ∧
        (finSplitAddEquiv hdk.le ∘ Φ) '' S ⊆ Set.univ ×ˢ {w} ∧
        IsIntSetOfDim (projFirst hdk.le '' (Φ '' S)) d := by
  obtain ⟨Φ, w, hw⟩ := exists_aut_projLast_const_aux (k - d) hdk.le rfl hS
  have hsub : (finSplitAddEquiv hdk.le ∘ Φ) '' S ⊆ Set.univ ×ˢ {w} := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨trivial, hw x hx⟩
  have hw_img : ∀ y ∈ Φ '' S, projLast hdk.le y = w := by
    rintro _ ⟨x, hx, rfl⟩
    exact hw x hx
  have hdim : IsIntSetOfDim (projFirst hdk.le '' (Φ '' S)) d :=
    isIntSetOfDim_projFirst_of_projLast_eq hdk.le ((isIntSetOfDim_aut_iff Φ S d).mpr hS) hw_img
  exact ⟨Φ, w, hw, hsub, hdim⟩

/-- Unified coordinate-splitting isomorphism for all `d ≤ k` (including `d = k`): given a
`d`-dimensional subset `S ⊆ ℤ^k`, there exists an additive isomorphism
`Ψ : ℤ^k ≃+ ℤ^d × ℤ^{k - d}` and `c₀ ∈ ℤ^{k - d}` such that `Ψ(S) ⊆ ℤ^d × {c₀}` and the
first-factor projection `Prod.fst '' (Ψ '' S)` is `d`-dimensional. -/
theorem exists_split_addEquiv_of_isIntSetOfDim {k d : ℕ} {S : Set (Fin k → ℤ)}
    (hS : IsIntSetOfDim S d) (hdk : d ≤ k) :
    ∃ (Ψ : (Fin k → ℤ) ≃+ (Fin d → ℤ) × (Fin (k - d) → ℤ)) (c₀ : Fin (k - d) → ℤ),
      Ψ '' S ⊆ Set.univ ×ˢ {c₀} ∧ IsIntSetOfDim (Prod.fst '' (Ψ '' S)) d := by
  obtain ⟨Φ, c₀, hc₀⟩ := exists_aut_projLast_const_aux (k - d) hdk rfl hS
  let Ψ : (Fin k → ℤ) ≃+ (Fin d → ℤ) × (Fin (k - d) → ℤ) := Φ.trans (finSplitAddEquiv hdk)
  have hsub : Ψ '' S ⊆ Set.univ ×ˢ {c₀} := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨trivial, hc₀ x hx⟩
  have hc₀_img : ∀ y ∈ Φ '' S, projLast hdk y = c₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hc₀ x hx
  refine ⟨Ψ, c₀, hsub, ?_⟩
  have hfst : Prod.fst '' (Ψ '' S) = projFirst hdk '' (Φ '' S) := by
    ext u
    simp [Ψ, Set.mem_image]
  rw [hfst]
  exact isIntSetOfDim_projFirst_of_projLast_eq hdk
    ((isIntSetOfDim_aut_iff Φ S d).mpr hS) hc₀_img

end Papers.arxiv_2507_00399
