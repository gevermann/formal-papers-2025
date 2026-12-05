module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung The Tran, "Raimi's theorem for
   manifolds with circle symmetry", arXiv:2512.08676, https://arxiv.org/abs/2512.08676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08676.CircleAction

/-!
# Euclidean Coordinate Splittings and Rotation Invariants

This module constructs the orthogonal coordinate splittings on `EuclideanSpace ℝ (Fin n)`
associated with the planar circle rotation action `planeRotation` from `CircleAction`: the
two-dimensional rotated plane projection `planeFirstTwo` ($2 \le n$), the rotation-invariant
complementary tail projection `planeTail`, the $L^2$ linear isometric equivalence `splitTwoEquiv`,
the initial `(n - 1)`-coordinate projection `planeInit` ($3 \le n$), and the quarter-turn witness
`planeRotation_quarter_turn_fin_three`.

## Main declarations

- `Papers.arxiv_2512_08676.planeFirstTwo`, `Papers.arxiv_2512_08676.planeFirstTwo_def`,
  `Papers.arxiv_2512_08676.planeFirstTwo_apply`,
  `Papers.arxiv_2512_08676.continuous_planeFirstTwo`,
  `Papers.arxiv_2512_08676.measurable_planeFirstTwo`,
  `Papers.arxiv_2512_08676.norm_sq_planeFirstTwo`,
  `Papers.arxiv_2512_08676.planeFirstTwo_eq_zero_iff`,
  `Papers.arxiv_2512_08676.planeFirstTwo_planeRotation`,
  `Papers.arxiv_2512_08676.norm_planeFirstTwo_planeRotation`: projection onto the rotated
  $(x_0, x_1)$-plane, continuity, measurability, vanishing criterion, and
  `circleSO2`-equivariance.
- `Papers.arxiv_2512_08676.planeTail`, `Papers.arxiv_2512_08676.planeTail_def`,
  `Papers.arxiv_2512_08676.planeTail_apply`, `Papers.arxiv_2512_08676.continuous_planeTail`,
  `Papers.arxiv_2512_08676.measurable_planeTail`,
  `Papers.arxiv_2512_08676.planeTail_planeRotation`: complementary projection onto coordinates
  `2, ..., n - 1` and its invariance under `planeRotation`.
- `Papers.arxiv_2512_08676.norm_sq_splitTwoEquiv`,
  `Papers.arxiv_2512_08676.splitTwoEquiv`, `Papers.arxiv_2512_08676.splitTwoEquiv_def`,
  `Papers.arxiv_2512_08676.splitTwoEquiv_fst`, `Papers.arxiv_2512_08676.splitTwoEquiv_snd`,
  `Papers.arxiv_2512_08676.splitTwoEquiv_symm_apply`,
  `Papers.arxiv_2512_08676.planeFirstTwo_splitTwoEquiv_symm`,
  `Papers.arxiv_2512_08676.planeTail_splitTwoEquiv_symm`,
  `Papers.arxiv_2512_08676.planeRotation_splitTwoEquiv_symm`,
  `Papers.arxiv_2512_08676.measurePreserving_splitTwoEquiv`,
  `Papers.arxiv_2512_08676.measurePreserving_splitTwoEquiv_symm`: $L^2$ linear isometric
  splitting separating the rotated $(x_0, x_1)$-plane from the fixed tail, with rotation
  equivariance and Lebesgue volume preservation.
- `Papers.arxiv_2512_08676.planeInit`, `Papers.arxiv_2512_08676.planeInit_def`,
  `Papers.arxiv_2512_08676.planeInit_apply`, `Papers.arxiv_2512_08676.continuous_planeInit`,
  `Papers.arxiv_2512_08676.measurable_planeInit`,
  `Papers.arxiv_2512_08676.planeInit_planeRotation`,
  `Papers.arxiv_2512_08676.norm_planeInit_planeRotation`,
  `Papers.arxiv_2512_08676.planeRotation_apply_last`,
  `Papers.arxiv_2512_08676.norm_sq_planeInit_add_sq_last`,
  `Papers.arxiv_2512_08676.planeFirstTwo_planeInit`,
  `Papers.arxiv_2512_08676.planeRotation_quarter_turn_fin_three`: projection onto the first
  `n - 1` coordinates for `3 ≤ n`, equivariance and norm invariance under `planeRotation`,
  invariance of the last coordinate, and quarter-turn benchmark on $\mathbb{R}^3$.

## Source correspondence

- `\label{definition-rotation}` (`Raimi_s_theorem__1_.tex`,
  Section 1): coordinate splittings $x' = (x_1, \dots, x_{n-1})$, $(x_1, x_2)$, and
  $x'' = (x_3, \dots, x_{n-1})$ compatible with the planar rotation
  $R_\theta(x_1, x_2, x'', x_n)$ on $\mathbb{R}^n$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08676

open MeasureTheory Set
open scoped ENNReal

section CoordinateSplittings

/-- Linear projection extracting the first two coordinates `(x_0, x_1)` of
`x : EuclideanSpace ℝ (Fin n)` (`2 ≤ n`). -/
def planeFirstTwo {n : ℕ} (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 fun i : Fin 2 ↦ x (Fin.castLE hn i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- Definitional characterization of `planeFirstTwo`. -/
theorem planeFirstTwo_def {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    planeFirstTwo hn x = WithLp.toLp 2 fun i : Fin 2 ↦ x (Fin.castLE hn i) := by
  rfl

/-- Coordinatewise evaluation of `planeFirstTwo hn x`. -/
@[simp, grind =]
theorem planeFirstTwo_apply {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin 2) :
    planeFirstTwo hn x i = x (Fin.castLE hn i) := by
  rfl

/-- Continuity of `planeFirstTwo hn`. -/
@[continuity, fun_prop]
theorem continuous_planeFirstTwo {n : ℕ} (hn : 2 ≤ n) : Continuous (planeFirstTwo hn) :=
  (planeFirstTwo hn).continuous_of_finiteDimensional

/-- Borel measurability of `planeFirstTwo hn`. -/
@[fun_prop]
theorem measurable_planeFirstTwo {n : ℕ} (hn : 2 ≤ n) : Measurable (planeFirstTwo hn) :=
  (continuous_planeFirstTwo hn).measurable

/-- Squared Euclidean norm of `planeFirstTwo hn x` in terms of coordinates `0` and `1`. -/
theorem norm_sq_planeFirstTwo {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖planeFirstTwo hn x‖ ^ 2 = x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 := by
  have hc0 : Fin.castLE hn 0 = ⟨0, by omega⟩ := by ext; simp
  have hc1 : Fin.castLE hn 1 = ⟨1, by omega⟩ := by ext; simp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [hc0, hc1, Real.norm_eq_abs, sq_abs]

/-- `planeFirstTwo hn x = 0` if and only if the first two coordinates of `x` vanish. -/
theorem planeFirstTwo_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)} :
    planeFirstTwo hn x = 0 ↔ x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ = 0 := by
  have hc0 : Fin.castLE hn 0 = ⟨0, by omega⟩ := by ext; simp
  have hc1 : Fin.castLE hn 1 = ⟨1, by omega⟩ := by ext; simp
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · simpa [hc0] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
  · simpa [hc1] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
  · ext i
    fin_cases i
    · simpa [hc0] using h0
    · simpa [hc1] using h1

/-- Equivariance of `planeFirstTwo` with respect to `planeRotation` and `circleSO2`. -/
@[simp, grind =]
theorem planeFirstTwo_planeRotation {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    planeFirstTwo hn (planeRotation hn θ x) =
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv (circleSO2 θ)
        (planeFirstTwo hn x) := by
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  ext i
  rw [planeFirstTwo_apply, planeRotation_def, planeRotationSO_apply,
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply_ofLp,
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply_ofLp, ← e.sum_comp,
    Fintype.sum_sum_type]
  have htail : ∑ k : Fin (n - 2),
      (Matrix.SpecialOrthogonalGroup.stabilizerEmb hn (circleSO2 θ) :
        Matrix (Fin n) (Fin n) ℝ)
        (Fin.castLE hn i) (e (Sum.inr k)) * x.ofLp (e (Sum.inr k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : 2 ≤ (e (Sum.inr k)).val := by simp [e]
    have hik : Fin.castLE hn i ≠ e (Sum.inr k) := fun heq ↦ by
      have := congrArg Fin.val heq
      simp [e] at this
      omega
    rw [Matrix.SpecialOrthogonalGroup.stabilizerEmb_apply_of_le_right hn _ _ hk]
    simp [hik]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hej : e (Sum.inl j) = Fin.castLE hn j := by ext; simp [e]
  rw [hej, Matrix.SpecialOrthogonalGroup.stabilizerEmb_castLE]
  rfl

/-- Norm invariance of `planeFirstTwo hn x` under `planeRotation hn θ`. -/
@[grind =]
theorem norm_planeFirstTwo_planeRotation {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖planeFirstTwo hn (planeRotation hn θ x)‖ = ‖planeFirstTwo hn x‖ := by
  rw [planeFirstTwo_planeRotation, LinearIsometryEquiv.norm_map]

/-- Linear projection extracting the complementary tail coordinates `(x_2, ..., x_{n-1})` in
`EuclideanSpace ℝ (Fin (n - 2))` for `2 ≤ n`. -/
def planeTail {n : ℕ} (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 2)) where
  toFun x := WithLp.toLp 2 fun i : Fin (n - 2) ↦
    x (Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd 2 i))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- Definitional characterization of `planeTail`. -/
theorem planeTail_def {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    planeTail hn x = WithLp.toLp 2 fun i : Fin (n - 2) ↦
      x (Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd 2 i)) := by
  rfl

/-- Coordinatewise evaluation of `planeTail hn x`. -/
@[simp, grind =]
theorem planeTail_apply {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin (n - 2)) :
    planeTail hn x i = x (Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd 2 i)) := by
  rfl

/-- Continuity of `planeTail hn`. -/
@[continuity, fun_prop]
theorem continuous_planeTail {n : ℕ} (hn : 2 ≤ n) : Continuous (planeTail hn) :=
  (planeTail hn).continuous_of_finiteDimensional

/-- Borel measurability of `planeTail hn`. -/
@[fun_prop]
theorem measurable_planeTail {n : ℕ} (hn : 2 ≤ n) : Measurable (planeTail hn) :=
  (continuous_planeTail hn).measurable

/-- `planeTail hn` is invariant under `planeRotation hn θ`. -/
@[simp, grind =]
theorem planeTail_planeRotation {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    planeTail hn (planeRotation hn θ x) = planeTail hn x := by
  ext i
  rw [planeTail_apply, planeTail_apply]
  exact planeRotation_apply_of_two_le hn θ x (by simp)

/-- Orthogonal norm-square identity decomposing `‖x‖ ^ 2` into `‖planeFirstTwo hn x‖ ^ 2`
and `‖planeTail hn x‖ ^ 2`. -/
theorem norm_sq_splitTwoEquiv {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ‖planeFirstTwo hn x‖ ^ 2 + ‖planeTail hn x‖ ^ 2 := by
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have hsum := Equiv.sum_comp e (fun j : Fin n ↦ ‖x j‖ ^ 2)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← hsum, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hei : e (Sum.inl i) = Fin.castLE hn i := by ext; simp [e]
    rw [hei, planeFirstTwo_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hei : e (Sum.inr i) = Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd 2 i) := by
      ext; simp [e]
    rw [hei, planeTail_apply]

/-- Linear isometric equivalence splitting `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) into its
rotated planar component `EuclideanSpace ℝ (Fin 2)` and its complementary tail
`EuclideanSpace ℝ (Fin (n - 2))` equipped with the $L^2$ product norm. -/
def splitTwoEquiv {n : ℕ} (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (n - 2))) where
  toFun x := WithLp.toLp 2 (planeFirstTwo hn x, planeTail hn x)
  invFun p := WithLp.toLp 2 fun j : Fin n ↦
    if hj : j.val < 2 then p.fst ⟨j.val, hj⟩ else p.snd ⟨j.val - 2, by omega⟩
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  left_inv x := by
    ext j
    change (if hj : j.val < 2 then planeFirstTwo hn x ⟨j.val, hj⟩
      else planeTail hn x ⟨j.val - 2, by omega⟩) = x j
    split_ifs with hj
    · rfl
    · rw [planeTail_apply]
      exact congrArg (x : Fin n → ℝ) (by ext; simp; omega)
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext i
    · change (if hj : (Fin.castLE hn i).val < 2 then p.fst ⟨(Fin.castLE hn i).val, hj⟩
        else p.snd ⟨(Fin.castLE hn i).val - 2, by omega⟩) = p.fst i
      split_ifs with hj
      · rfl
      · exact absurd i.isLt hj
    · change (if hj : (Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd 2 i)).val < 2 then
          p.fst ⟨(Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd 2 i)).val, hj⟩
        else
          p.snd ⟨(Fin.cast (Nat.add_sub_of_le hn) (Fin.natAdd 2 i)).val - 2, by omega⟩) =
        p.snd i
      split_ifs with hj
      · simp only [Fin.val_cast, Fin.val_natAdd] at hj
        omega
      · exact congrArg (p.snd : Fin (n - 2) → ℝ) (by ext; simp)
  norm_map' x := by
    change ‖WithLp.toLp 2 (planeFirstTwo hn x, planeTail hn x)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    exact (norm_sq_splitTwoEquiv hn x).symm

/-- Definitional characterization of `splitTwoEquiv`. -/
theorem splitTwoEquiv_def {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    splitTwoEquiv hn x = WithLp.toLp 2 (planeFirstTwo hn x, planeTail hn x) := by
  rfl

/-- First component of `splitTwoEquiv hn x` is `planeFirstTwo hn x`. -/
@[simp, grind =]
theorem splitTwoEquiv_fst {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    (splitTwoEquiv hn x).fst = planeFirstTwo hn x := by
  rfl

/-- Second component of `splitTwoEquiv hn x` is `planeTail hn x`. -/
@[simp, grind =]
theorem splitTwoEquiv_snd {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    (splitTwoEquiv hn x).snd = planeTail hn x := by
  rfl

/-- Coordinatewise formula for `(splitTwoEquiv hn).symm p`. -/
theorem splitTwoEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (n - 2)))) (j : Fin n) :
    (splitTwoEquiv hn).symm p j =
      if hj : j.val < 2 then p.fst ⟨j.val, hj⟩ else p.snd ⟨j.val - 2, by omega⟩ := by
  rfl

/-- Applying `planeFirstTwo hn` to `(splitTwoEquiv hn).symm p` recovers `p.fst`. -/
@[simp, grind =]
theorem planeFirstTwo_splitTwoEquiv_symm {n : ℕ} (hn : 2 ≤ n)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (n - 2)))) :
    planeFirstTwo hn ((splitTwoEquiv hn).symm p) = p.fst := by
  simpa only [splitTwoEquiv_fst] using
    congrArg WithLp.fst ((splitTwoEquiv hn).apply_symm_apply p)

/-- Applying `planeTail hn` to `(splitTwoEquiv hn).symm p` recovers `p.snd`. -/
@[simp, grind =]
theorem planeTail_splitTwoEquiv_symm {n : ℕ} (hn : 2 ≤ n)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (n - 2)))) :
    planeTail hn ((splitTwoEquiv hn).symm p) = p.snd := by
  simpa only [splitTwoEquiv_snd] using
    congrArg WithLp.snd ((splitTwoEquiv hn).apply_symm_apply p)

/-- Equivariance of `(splitTwoEquiv hn).symm` under `planeRotation hn θ`: `planeRotation`
acts on the `EuclideanSpace ℝ (Fin 2)` factor via `circleSO2 θ` and trivially on the tail
factor. -/
@[simp, grind =]
theorem planeRotation_splitTwoEquiv_symm {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ))
    (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin (n - 2))) :
    planeRotation hn θ ((splitTwoEquiv hn).symm (WithLp.toLp 2 (u, v))) =
      (splitTwoEquiv hn).symm (WithLp.toLp 2
        (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv (circleSO2 θ) u, v)) := by
  apply (splitTwoEquiv hn).injective
  apply WithLp.ofLp_injective 2
  ext i <;> simp

/-- `splitTwoEquiv hn` preserves Lebesgue volume. -/
theorem measurePreserving_splitTwoEquiv {n : ℕ} (hn : 2 ≤ n) :
    MeasurePreserving (splitTwoEquiv hn) volume volume :=
  (splitTwoEquiv hn).measurePreserving

/-- `(splitTwoEquiv hn).symm` preserves Lebesgue volume. -/
theorem measurePreserving_splitTwoEquiv_symm {n : ℕ} (hn : 2 ≤ n) :
    MeasurePreserving (splitTwoEquiv hn).symm volume volume :=
  (splitTwoEquiv hn).symm.measurePreserving

/-- Linear projection onto the first `n - 1` coordinates `x' = (x_0, ..., x_{n-2})` in
`EuclideanSpace ℝ (Fin (n - 1))` for `3 ≤ n`. -/
def planeInit {n : ℕ} (hn : 3 ≤ n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) where
  toFun x := WithLp.toLp 2 fun i : Fin (n - 1) ↦
    x (Fin.cast (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) hn)) i.castSucc)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- Definitional characterization of `planeInit`. -/
theorem planeInit_def {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    planeInit hn x = WithLp.toLp 2 fun i : Fin (n - 1) ↦
      x (Fin.cast (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) hn)) i.castSucc) := by
  rfl

/-- Coordinatewise evaluation of `planeInit hn x`. -/
@[simp, grind =]
theorem planeInit_apply {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin (n - 1)) :
    planeInit hn x i = x (Fin.castLE (Nat.sub_le n 1) i) := by
  rw [planeInit_def]
  exact congrArg (x : Fin n → ℝ) (by ext; simp)

/-- Continuity of `planeInit hn`. -/
@[continuity, fun_prop]
theorem continuous_planeInit {n : ℕ} (hn : 3 ≤ n) : Continuous (planeInit hn) :=
  (planeInit hn).continuous_of_finiteDimensional

/-- Borel measurability of `planeInit hn`. -/
@[fun_prop]
theorem measurable_planeInit {n : ℕ} (hn : 3 ≤ n) : Measurable (planeInit hn) :=
  (continuous_planeInit hn).measurable

/-- For `3 ≤ n`, `planeInit hn` intertwines `planeRotation` on `Fin n` and `Fin (n - 1)`. -/
@[simp, grind =]
theorem planeInit_planeRotation {n : ℕ} (hn : 3 ≤ n) {hn2 : 2 ≤ n}
    (θ : AddCircle (1 : ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    planeInit hn (planeRotation hn2 θ x) =
      planeRotation (Nat.le_sub_one_of_lt hn) θ (planeInit hn x) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ θ
  rw [QuotientAddGroup.mk'_apply]
  ext i
  rw [planeInit_apply, planeRotation_apply_coe hn2 t x (Fin.castLE (Nat.sub_le n 1) i),
    planeRotation_apply_coe (Nat.le_sub_one_of_lt hn) t (planeInit hn x) i]
  have h0 : planeInit hn x ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
    rw [planeInit_apply]; rfl
  have h1 : planeInit hn x ⟨1, by omega⟩ = x ⟨1, by omega⟩ := by
    rw [planeInit_apply]; rfl
  simp only [Fin.val_castLE, h0, h1, planeInit_apply]

/-- Norm invariance of `planeInit hn x` under `planeRotation` for `3 ≤ n`. -/
@[grind =]
theorem norm_planeInit_planeRotation {n : ℕ} (hn : 3 ≤ n) {hn2 : 2 ≤ n}
    (θ : AddCircle (1 : ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖planeInit hn (planeRotation hn2 θ x)‖ = ‖planeInit hn x‖ := by
  rw [planeInit_planeRotation hn θ x, LinearIsometryEquiv.norm_map]

/-- For `3 ≤ n`, the last coordinate `n - 1` of `EuclideanSpace ℝ (Fin n)` is fixed by
`planeRotation`. -/
@[simp, grind =]
theorem planeRotation_apply_last {n : ℕ} (hn : 3 ≤ n) {hn2 : 2 ≤ n}
    (θ : AddCircle (1 : ℝ)) (x : EuclideanSpace ℝ (Fin n)) {hlast : n - 1 < n} :
    planeRotation hn2 θ x ⟨n - 1, hlast⟩ = x ⟨n - 1, hlast⟩ :=
  planeRotation_apply_of_two_le hn2 θ x (Nat.le_sub_one_of_lt hn)

/-- Squared norm decomposition `‖x‖ ^ 2 = ‖planeInit hn x‖ ^ 2 + x (n - 1) ^ 2` for
`3 ≤ n`. -/
theorem norm_sq_planeInit_add_sq_last {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {hlast : n - 1 < n} :
    ‖x‖ ^ 2 = ‖planeInit hn x‖ ^ 2 + x ⟨n - 1, hlast⟩ ^ 2 := by
  let e : Fin (n - 1 + 1) ≃ Fin n :=
    finCongr (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) hn))
  have hsum : (∑ j : Fin n, ‖x j‖ ^ 2) =
      (∑ i : Fin (n - 1), ‖x (e i.castSucc)‖ ^ 2) + ‖x (e (Fin.last (n - 1)))‖ ^ 2 := by
    rw [← Equiv.sum_comp e (fun j : Fin n ↦ ‖x j‖ ^ 2), Fin.sum_univ_castSucc]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hsum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hei : e i.castSucc = Fin.castLE (Nat.sub_le n 1) i := by ext; simp [e]
    rw [hei, planeInit_apply]
  · have hel : e (Fin.last (n - 1)) = ⟨n - 1, hlast⟩ := by ext; simp [e]
    rw [hel, Real.norm_eq_abs, sq_abs]

/-- Extracting the first two coordinates of `planeInit hn x` agrees with `planeFirstTwo` on
`x`. -/
@[simp, grind =]
theorem planeFirstTwo_planeInit {n : ℕ} (hn : 3 ≤ n) {hn2 : 2 ≤ n}
    (x : EuclideanSpace ℝ (Fin n)) :
    planeFirstTwo (Nat.le_sub_one_of_lt hn) (planeInit hn x) = planeFirstTwo hn2 x := by
  ext i
  simp [planeInit_apply]

/-- Sanity benchmark on $\mathbb{R}^3$: a quarter-turn (`t = 1 / 4`) rotates `(1, 0, z)` to
`(0, 1, z)` in the $(x_0, x_1)$-plane while fixing the third coordinate `z`. -/
theorem planeRotation_quarter_turn_fin_three (z : ℝ) :
    planeRotation (by decide : 2 ≤ 3) ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
      (WithLp.toLp 2 ![1, 0, z]) = WithLp.toLp 2 ![0, 1, z] := by
  ext i
  have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  rw [planeRotation_apply_coe, harg]
  fin_cases i <;> simp

end CoordinateSplittings

end Papers.arxiv_2512_08676

end
