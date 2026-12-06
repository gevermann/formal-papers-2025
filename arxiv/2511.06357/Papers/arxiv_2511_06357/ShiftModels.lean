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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit Bracket Constants and Basic Weighted Shift Models

Formalization of the Appendix A.1 inequality, operator-norm model, exponential weights (including
Figure 5 and Example A.2), and polynomial weights of Section 4.1, Section 4.3, Appendix A.1, and
Appendix A.2 of Nassim Athmouni, *Explicit Baker–Campbell–Hausdorff Radii in Special Banach–Malcev
Algebras of Shifts* (`arXiv:2511.06357v1`), under standard Lean axioms:

1. **Appendix A.1 polynomial ratio inequality**: `polyWeight_ratio_le_one` (`≤ 1`) and
   `polyWeight_ratio_le_two_rpow` (`≤ 2 ^ p`) for `0 ≤ p`.
2. **Operator-norm / associative Banach algebra commutator model**: `‖⁅x, y⁆‖ ≤ 2 * ‖x‖ * ‖y‖` on
   `AltMalcev A`, BCH convergence for `‖x‖ + ‖y‖ < bchRadius K 2 = 1 / (8 * K)`, and sharp
   attainment `B = 2` on `EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)`.
3. **Exponential weights, Figure 5, and Example A.2**: `expWeight`, `stdStencil`, degree
   propagation `[S^m, S^n] = ε m n • S^(m + n)`, `shiftBracketConst ≤ 1` (`= 1` when attained),
   and an infinite-dimensional special Banach–Malcev realization of Example A.2 via `semidirectEps`.
4. **Polynomial weights**: `polyWeight p n = (1 + n) ^ p`, `shiftBracketConst ≤ 2 ^ p`, and
   `2 ^ (-(p + 2)) / K ≤ bchRadius K (2 ^ p)`.

## Main declarations

- `Papers.arxiv_2511_06357.polyWeight_ratio_le_one`,
  `Papers.arxiv_2511_06357.polyWeight_ratio_le_two_rpow`
- `Papers.arxiv_2511_06357.norm_altMalcev_lie_le_two`,
  `Papers.arxiv_2511_06357.bchRadius_two`,
  `Papers.arxiv_2511_06357.summable_norm_bchHomogeneous_altMalcev`,
  `Papers.arxiv_2511_06357.exists_opNorm_lie_eq_two`
- `Papers.arxiv_2511_06357.expWeight`, `Papers.arxiv_2511_06357.stdStencil`,
  `Papers.arxiv_2511_06357.shiftBracket_stdStencil_fig5`,
  `Papers.arxiv_2511_06357.shiftBracketConst_expWeight_le_one`,
  `Papers.arxiv_2511_06357.semidirectEps`,
  `Papers.arxiv_2511_06357.semidirectShiftNormedMalcevRing`,
  `Papers.arxiv_2511_06357.semidirectShiftNormedMalcevAlgebra`,
  `Papers.arxiv_2511_06357.isSpecialMalcev_semidirectShift`
- `Papers.arxiv_2511_06357.polyWeight`,
  `Papers.arxiv_2511_06357.shiftBracketConst_polyWeight_le_one`,
  `Papers.arxiv_2511_06357.shiftBracketConst_polyWeight_le`,
  `Papers.arxiv_2511_06357.bchRadius_polyWeight_ge`

## Source correspondence

- `main.tex` (`arXiv:2511.06357v1`), Section 4.1 (lines 468–503),
  Section 4.3 (lines 671–699), Appendix A.1 (Lemma A.1, lines 886–900), and
  Appendix A.2 (Example A.2 and Figure 5, lines 902–972).
-/

public noncomputable section

open Set SequenceSpace
open scoped BigOperators

namespace Papers.arxiv_2511_06357

/-! ### 1. Appendix A.1 polynomial ratio inequality -/

/-- Sharp polynomial weight ratio inequality: for all `m, n : ℕ` and `0 ≤ p`,
`(1 + m + n) ^ p / ((1 + m) ^ p * (1 + n) ^ p) ≤ 1`. -/
theorem polyWeight_ratio_le_one (m n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ((1 + (m : ℝ) + (n : ℝ)) ^ p) / (((1 + (m : ℝ)) ^ p) * ((1 + (n : ℝ)) ^ p)) ≤ 1 := by
  have hm : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  have hn : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  rw [div_le_one (by positivity), ← Real.mul_rpow hm.le hn.le]
  exact Real.rpow_le_rpow (by positivity)
    (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) n)]) hp

/-- Polynomial weight ratio bound `((1 + m + n) ^ p) / ((1 + m) ^ p * (1 + n) ^ p) ≤ 2 ^ p` for
all `m, n : ℕ` and `0 ≤ p`. -/
theorem polyWeight_ratio_le_two_rpow (m n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ((1 + (m : ℝ) + (n : ℝ)) ^ p) / (((1 + (m : ℝ)) ^ p) * ((1 + (n : ℝ)) ^ p)) ≤
      (2 : ℝ) ^ p :=
  (polyWeight_ratio_le_one m n hp).trans (Real.one_le_rpow (by norm_num) hp)

/-! ### 2. Operator-norm / associative Banach algebra commutator model -/

/-- Universal commutator norm bound `‖⁅x, y⁆‖ ≤ 2 * ‖x‖ * ‖y‖` in `AltMalcev A` for any
`NonUnitalNormedRing A`. -/
theorem norm_altMalcev_lie_le_two {A : Type*} [NonUnitalNormedRing A] (x y : AltMalcev A) :
    ‖⁅x, y⁆‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  rw [AltMalcev.lie_def, norm_altMalcev_of]
  calc ‖AltMalcev.toRing x * AltMalcev.toRing y - AltMalcev.toRing y * AltMalcev.toRing x‖
      ≤ ‖AltMalcev.toRing x * AltMalcev.toRing y‖ +
          ‖AltMalcev.toRing y * AltMalcev.toRing x‖ := norm_sub_le _ _
    _ ≤ ‖AltMalcev.toRing x‖ * ‖AltMalcev.toRing y‖ +
          ‖AltMalcev.toRing y‖ * ‖AltMalcev.toRing x‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖x‖ * ‖y‖ := by rw [norm_altMalcev_toRing, norm_altMalcev_toRing]; ring

/-- At bracket constant `B = 2`, the Catalan BCH convergence radius equals `1 / (8 * K)`. -/
theorem bchRadius_two (K : ℝ) : bchRadius K 2 = 1 / (8 * K) := by
  rw [bchRadius_apply]; ring

/-- Absolute BCH convergence on `AltMalcev A` for any `NonUnitalNormedRing A` over `ℝ` whenever
`‖x‖ + ‖y‖ < bchRadius K 2 = 1 / (8 * K)`. -/
theorem summable_norm_bchHomogeneous_altMalcev {A : Type*} [NonUnitalNormedRing A]
    [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {K : ℝ} (hK : 1 ≤ K)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ} (hα : ∀ t w, |α t w| ≤ K)
    {x y : AltMalcev A} (hxy : ‖x‖ + ‖y‖ < bchRadius K 2) :
    Summable fun k : ℕ ↦ ‖bchHomogeneous α x y (k + 1)‖ := by
  refine summable_norm_bchHomogeneous norm_altMalcev_lie_le_two hK hα ?_
  rw [bchRadius_two] at hxy
  have hKpos : 0 < K := by linarith
  have hlt : 2 * (‖x‖ + ‖y‖) < 2 * (1 / (8 * K)) := mul_lt_mul_of_pos_left hxy (by norm_num)
  have heq : 2 * (1 / (8 * K)) = 1 / (4 * K) := by field_simp [hKpos.ne']; ring
  exact heq ▸ hlt

/-- Sharp attainment of `B = 2` on `EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)`:
`u = diag(1, -1)` and rank-one shift `v = E_{0,1}` satisfy `‖u‖ = 1`, `‖v‖ = 1`, and
`‖⁅AltMalcev.of u, AltMalcev.of v⁆‖ = 2`. -/
theorem exists_opNorm_lie_eq_two :
    ∃ u v : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖⁅AltMalcev.of u, AltMalcev.of v⁆‖ = 2 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he1 : ‖e1‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have hsq : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ^ 2 = (w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2 :=
      fun w ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  let u : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj 0).smulRight e0 - (EuclideanSpace.proj 1).smulRight e1
  let v : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj 1).smulRight e0
  have hu_coord : ∀ w : EuclideanSpace ℝ (Fin 2),
      (u w).ofLp 0 = w.ofLp 0 ∧ (u w).ofLp 1 = -w.ofLp 1 := fun w ↦ by
    dsimp only [u, e0, e1]
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj,
      PiLp.proj_apply, EuclideanSpace.single, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, Fin.isValue]
    constructor <;> norm_num
  have hv_coord : ∀ w : EuclideanSpace ℝ (Fin 2),
      (v w).ofLp 0 = w.ofLp 1 ∧ (v w).ofLp 1 = 0 := fun w ↦ by
    dsimp only [v, e0]
    simp only [ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, PiLp.proj_apply,
      EuclideanSpace.single, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue]
    constructor <;> norm_num
  have hue0 : u e0 = e0 := by
    ext i; fin_cases i <;> dsimp
    · rw [(hu_coord e0).1]
    · rw [(hu_coord e0).2]; simp [e0, EuclideanSpace.single]
  have hue1 : u e1 = -e1 := by
    ext i; fin_cases i <;> dsimp
    · rw [(hu_coord e1).1]; simp [e1, EuclideanSpace.single]
    · rw [(hu_coord e1).2]
  have hve0 : v e0 = 0 := by
    ext i; fin_cases i <;> dsimp
    · rw [(hv_coord e0).1]; simp [e0, EuclideanSpace.single]
    · rw [(hv_coord e0).2]
  have hve1 : v e1 = e0 := by
    ext i; fin_cases i <;> dsimp
    · rw [(hv_coord e1).1]; simp [e0, e1, EuclideanSpace.single]
    · rw [(hv_coord e1).2]; simp [e0, EuclideanSpace.single]
  have hu_norm : ‖u‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound u zero_le_one fun w ↦ ?_) ?_
    · rw [one_mul]
      have h1 : ‖u w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [hsq (u w), hsq w, (hu_coord w).1, (hu_coord w).2]; ring
      nlinarith [norm_nonneg (u w), norm_nonneg w]
    · have hle := u.le_opNorm e0; rw [hue0, he0, mul_one] at hle; exact hle
  have hv_norm : ‖v‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound v zero_le_one fun w ↦ ?_) ?_
    · rw [one_mul]
      have h1 : ‖v w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [hsq (v w), hsq w, (hv_coord w).1, (hv_coord w).2]
        nlinarith [sq_nonneg (w.ofLp 0)]
      nlinarith [norm_nonneg (v w), norm_nonneg w]
    · have hle := v.le_opNorm e1; rw [hve1, he0, he1, mul_one] at hle; exact hle
  have hcomm : u * v - v * u = (2 : ℝ) • v := by
    ext w i
    have huw : u w = w.ofLp 0 • e0 - w.ofLp 1 • e1 := by
      ext j; fin_cases j <;> dsimp
      · rw [(hu_coord w).1]; simp [e0, e1, EuclideanSpace.single]
      · rw [(hu_coord w).2]; simp [e0, e1, EuclideanSpace.single]
    have hvw : v w = w.ofLp 1 • e0 := by
      ext j; fin_cases j <;> dsimp
      · rw [(hv_coord w).1]; simp [e0, EuclideanSpace.single]
      · rw [(hv_coord w).2]; simp [e0, EuclideanSpace.single]
    have hw : u (v w) - v (u w) = (2 : ℝ) • v w := by
      rw [hvw, huw, map_smul, hue0, map_sub, map_smul, map_smul, hve0, hve1]
      module
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i) hw
  refine ⟨u, v, hu_norm, hv_norm, ?_⟩
  rw [AltMalcev.lie_def, norm_altMalcev_of, AltMalcev.toRing_of, AltMalcev.toRing_of, hcomm,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hv_norm, mul_one]

/-! ### 3. Exponential weights, Figure 5 propagation, and Example A.2 -/

/-- Exponential shift weight `expWeight α n = α ^ n`. -/
@[nolint defsWithUnderscore]
def expWeight (α : ℝ) (n : ℕ) : ℝ := α ^ n

/-- Evaluation formula for `expWeight`. -/
@[simp, grind =]
theorem expWeight_apply (α : ℝ) (n : ℕ) : expWeight α n = α ^ n := by rfl

/-- Strict positivity of `expWeight α n` for `0 < α`. -/
theorem expWeight_pos {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 < expWeight α n := by
  rw [expWeight_apply]; exact pow_pos hα n

/-- Standard degree-additive shift stencil `stdStencil ε m n k = if k = m + n then ε m n else 0`. -/
@[nolint defsWithUnderscore]
def stdStencil (ε : ℕ → ℕ → ℝ) (m n k : ℕ) : ℝ :=
  if k = m + n then ε m n else 0

/-- Evaluation formula for `stdStencil`. -/
@[simp, grind =]
theorem stdStencil_apply (ε : ℕ → ℕ → ℝ) (m n k : ℕ) :
    stdStencil ε m n k = if k = m + n then ε m n else 0 := by rfl

/-- Summability of `k ↦ |stdStencil ε m n k| * w k` for any weight `w`. -/
theorem summable_stdStencil (w : ℕ → ℝ) (ε : ℕ → ℕ → ℝ) (m n : ℕ) :
    Summable fun k : ℕ ↦ |stdStencil ε m n k| * w k := by
  refine summable_of_ne_finset_zero (s := {m + n}) fun k hk ↦ ?_
  have hne : k ≠ m + n := Finset.notMem_singleton.mp hk
  simp [stdStencil_apply, hne]

/-- Exact local bracket ratio `|ε m n| * w (m + n) / (w m * w n)` for `stdStencil`. -/
theorem localBracketRatio_stdStencil (w : ℕ → ℝ) (ε : ℕ → ℕ → ℝ) (m n : ℕ) :
    localBracketRatio w (stdStencil ε) m n = |ε m n| * w (m + n) / (w m * w n) := by
  rw [localBracketRatio_apply, tsum_eq_single (m + n)]
  · simp [stdStencil_apply]
  · intro k hk; simp [stdStencil_apply, hk]

/-- Generator degree propagation `[S^m, S^n] = ε m n • S^(m + n)` for `stdStencil`. -/
theorem shiftBracket_stdStencil_shiftGen (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (ε : ℕ → ℕ → ℝ)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w (stdStencil ε) p.1 p.2))
    (m n : ℕ) :
    shiftBracket w hw (stdStencil ε) (summable_stdStencil w ε) hB
        (shiftGen w hw m) (shiftGen w hw n) =
      ε m n • shiftGen w hw (m + n) := by
  ext k
  rw [shiftBracket_shiftGen_apply, SequenceSpace.WeightedLp.smul_apply, smul_eq_mul,
    stdStencil_apply, shiftGen_apply]
  split_ifs <;> ring

/-- Multi-pair degree-target propagation diagram (Figure 5): `[S^1, S^2]` hits `S^3`, both
`[S^1, S^3]` and `[S^2, S^2]` land in `ℝ ∙ S^4`, and both `[S^2, S^3]` and `[S^1, S^4]` land in
`ℝ ∙ S^5`. -/
theorem shiftBracket_stdStencil_fig5 (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (ε : ℕ → ℕ → ℝ)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w (stdStencil ε) p.1 p.2)) :
    let br := shiftBracket w hw (stdStencil ε) (summable_stdStencil w ε) hB
    let S := shiftGen w hw
    br (S 1) (S 2) = ε 1 2 • S 3 ∧ br (S 1) (S 3) = ε 1 3 • S 4 ∧
      br (S 2) (S 2) = ε 2 2 • S 4 ∧ br (S 2) (S 3) = ε 2 3 • S 5 ∧
      br (S 1) (S 4) = ε 1 4 • S 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact shiftBracket_stdStencil_shiftGen w hw ε hB _ _

/-- For `expWeight α` (`0 < α`) and `stdStencil ε`, `localBracketRatio` simplifies to `|ε m n|`. -/
theorem localBracketRatio_expWeight_stdStencil {α : ℝ} (hα : 0 < α) (ε : ℕ → ℕ → ℝ) (m n : ℕ) :
    localBracketRatio (expWeight α) (stdStencil ε) m n = |ε m n| := by
  rw [localBracketRatio_stdStencil, expWeight_apply, expWeight_apply, expWeight_apply, pow_add]
  exact mul_div_cancel_right₀ (|ε m n|) (mul_pos (pow_pos hα m) (pow_pos hα n)).ne'

/-- Exponential-weight bracket constant estimate: for `0 < α` and `∀ m n, |ε m n| ≤ 1`,
`shiftBracketConst (expWeight α) (stdStencil ε) ≤ 1`. -/
theorem shiftBracketConst_expWeight_le_one {α : ℝ} (hα : 0 < α) {ε : ℕ → ℕ → ℝ}
    (hε : ∀ m n : ℕ, |ε m n| ≤ 1) :
    shiftBracketConst (expWeight α) (stdStencil ε) ≤ 1 :=
  (shiftBracketConst_le_of_forall fun m n ↦ by
    rw [localBracketRatio_expWeight_stdStencil hα]; exact hε m n).2

/-- Exact attainment `shiftBracketConst (expWeight α) (stdStencil ε) = 1` when `|ε m n| ≤ 1` and
`∃ m n, |ε m n| = 1`. -/
theorem shiftBracketConst_expWeight_eq_one {α : ℝ} (hα : 0 < α) {ε : ℕ → ℕ → ℝ}
    (hε : ∀ m n : ℕ, |ε m n| ≤ 1) (hatt : ∃ m n : ℕ, |ε m n| = 1) :
    shiftBracketConst (expWeight α) (stdStencil ε) = 1 := by
  have hbdd := (shiftBracketConst_le_of_forall (M := 1) fun m n ↦ by
    rw [localBracketRatio_expWeight_stdStencil hα]; exact hε m n).1
  refine le_antisymm (shiftBracketConst_expWeight_le_one hα hε) ?_
  rcases hatt with ⟨m, n, hmn⟩
  rw [shiftBracketConst_def]
  have hval : localBracketRatio (expWeight α) (stdStencil ε) m n = 1 := by
    rw [localBracketRatio_expWeight_stdStencil hα, hmn]
  exact hval ▸ le_ciSup hbdd (m, n)

/-- Semidirect normalized shift signs realizing Example A.2:
`semidirectEps m n = 1` for `(0, n)` (`n > 0`), `-1` for `(m, 0)` (`m > 0`), and `0` otherwise. -/
@[nolint defsWithUnderscore]
def semidirectEps (m n : ℕ) : ℝ :=
  if m = 0 ∧ 0 < n then 1 else if 0 < m ∧ n = 0 then -1 else 0

/-- Evaluation formula for `semidirectEps`. -/
@[simp, grind =]
theorem semidirectEps_apply (m n : ℕ) :
    semidirectEps m n = if m = 0 ∧ 0 < n then 1 else if 0 < m ∧ n = 0 then -1 else 0 := by rfl

/-- Uniform bound `|semidirectEps m n| ≤ 1`. -/
theorem abs_semidirectEps_le_one (m n : ℕ) : |semidirectEps m n| ≤ 1 := by
  rw [semidirectEps_apply]; split_ifs <;> norm_num

/-- Exact bracket constant `shiftBracketConst (expWeight α) (stdStencil semidirectEps) = 1`
(`0 < α`). -/
theorem shiftBracketConst_expWeight_semidirectEps {α : ℝ} (hα : 0 < α) :
    shiftBracketConst (expWeight α) (stdStencil semidirectEps) = 1 :=
  shiftBracketConst_expWeight_eq_one hα abs_semidirectEps_le_one ⟨0, 1, by simp⟩

/-- Skew-symmetry of `stdStencil semidirectEps`. -/
theorem stdStencil_semidirectEps_skew (m n k : ℕ) :
    stdStencil semidirectEps m n k = -stdStencil semidirectEps n m k := by
  rw [stdStencil_apply, stdStencil_apply, semidirectEps_apply, semidirectEps_apply, add_comm n m]
  split_ifs <;> norm_num <;> omega

/-- Coordinate formula for the semidirect shift bracket: `[x, y]_0 = 0` and
`[x, y]_k = x 0 * y k - y 0 * x k` for `k > 0`. -/
theorem shiftBracket_semidirectEps_apply {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦
      localBracketRatio w (stdStencil semidirectEps) p.1 p.2))
    (x y : ShiftSpace w hw) (k : ℕ) :
    shiftBracket w hw (stdStencil semidirectEps) (summable_stdStencil w semidirectEps) hB x y k =
      if k = 0 then 0 else x 0 * y k - y 0 * x k := by
  rw [shiftBracket_apply]
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte]
    have hzero : (fun p : ℕ × ℕ ↦ x p.1 * y p.2 * stdStencil semidirectEps p.1 p.2 0) = 0 := by
      ext ⟨m, n⟩; rw [Pi.zero_apply, stdStencil_apply, semidirectEps_apply]
      split_ifs <;> simp <;> omega
    rw [hzero]; exact tsum_zero
  · simp only [hk, ↓reduceIte]
    have hpos : 0 < k := Nat.pos_of_ne_zero hk
    have hsupp : ∀ p ∉ ({(0, k), (k, 0)} : Finset (ℕ × ℕ)),
        x p.1 * y p.2 * stdStencil semidirectEps p.1 p.2 k = 0 := by
      rintro ⟨m, n⟩ hp
      have h0k : ¬ (m = 0 ∧ n = k) := fun h ↦ hp (by simp [h.1, h.2])
      have hk0 : ¬ (m = k ∧ n = 0) := fun h ↦ hp (by simp [h.1, h.2])
      rw [stdStencil_apply, semidirectEps_apply]; split_ifs <;> simp <;> omega
    have hne : ((0 : ℕ), k) ≠ (k, 0) := fun h ↦ hk (Prod.mk.inj h).1.symm
    rw [tsum_eq_sum hsupp, Finset.sum_pair hne]
    simp [stdStencil_apply, semidirectEps_apply, hpos, hk]; ring

/-- Jacobi/Malcev identity on the span of shift generators for `stdStencil semidirectEps`. -/
theorem semidirect_malcev_span {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦
      localBracketRatio w (stdStencil semidirectEps) p.1 p.2))
    (x y z : ShiftSpace w hw)
    (_ : x ∈ Submodule.span ℝ (Set.range (shiftGen w hw)))
    (_ : y ∈ Submodule.span ℝ (Set.range (shiftGen w hw)))
    (_ : z ∈ Submodule.span ℝ (Set.range (shiftGen w hw))) :
    let hc := summable_stdStencil w semidirectEps
    shiftMalcevJacobian w hw (stdStencil semidirectEps) hc hB x y
        (shiftBracket w hw (stdStencil semidirectEps) hc hB x z) =
      shiftBracket w hw (stdStencil semidirectEps) hc hB
        (shiftMalcevJacobian w hw (stdStencil semidirectEps) hc hB x y z) x := by
  have hjac : ∀ a b d : ShiftSpace w hw,
      shiftMalcevJacobian w hw (stdStencil semidirectEps)
        (summable_stdStencil w semidirectEps) hB a b d = 0 := fun a b d ↦ by
    ext k
    rw [shiftMalcevJacobian_apply, SequenceSpace.WeightedLp.add_apply,
      SequenceSpace.WeightedLp.add_apply, SequenceSpace.WeightedLp.zero_apply]
    simp only [shiftBracket_semidirectEps_apply hw hB]; split_ifs <;> ring
  dsimp only
  rw [hjac, hjac]; ext k; simp [shiftBracket_apply]

/-- `NormedMalcevRing` structure on `ShiftSpace (expWeight α) (expWeight_pos hα)` realizing
Example A.2. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def semidirectShiftNormedMalcevRing {α : ℝ} (hα : 0 < α) :
    NormedMalcevRing (ShiftSpace (expWeight α) (expWeight_pos hα)) :=
  let hB := (shiftBracketConst_le_of_forall (M := 1) fun m n ↦ by
    rw [localBracketRatio_expWeight_stdStencil hα]; exact abs_semidirectEps_le_one m n).1
  shiftNormedMalcevRingOfSpan (expWeight α) (expWeight_pos hα) (stdStencil semidirectEps)
    stdStencil_semidirectEps_skew (summable_stdStencil (expWeight α) semidirectEps) hB
    (semidirect_malcev_span (expWeight_pos hα) hB)

/-- `NormedMalcevAlgebra ℝ` structure on `ShiftSpace (expWeight α) (expWeight_pos hα)` realizing
Example A.2. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def semidirectShiftNormedMalcevAlgebra {α : ℝ} (hα : 0 < α) :
    @NormedMalcevAlgebra ℝ _ (ShiftSpace (expWeight α) (expWeight_pos hα))
      (semidirectShiftNormedMalcevRing hα) :=
  let hB := (shiftBracketConst_le_of_forall (M := 1) fun m n ↦ by
    rw [localBracketRatio_expWeight_stdStencil hα]; exact abs_semidirectEps_le_one m n).1
  shiftNormedMalcevAlgebraOfSpan (expWeight α) (expWeight_pos hα) (stdStencil semidirectEps)
    stdStencil_semidirectEps_skew (summable_stdStencil (expWeight α) semidirectEps) hB
    (semidirect_malcev_span (expWeight_pos hα) hB)

private lemma isSpecialMalcev_of_semidirect {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → ℝ) (hc_skew : ∀ m n k : ℕ, c m n k = -c n m k)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (hmalcev : ∀ x y z : ShiftSpace w hw,
      x ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      y ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      z ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      shiftMalcevJacobian w hw c hc_sum hB x y (shiftBracket w hw c hc_sum hB x z) =
        shiftBracket w hw c hc_sum hB (shiftMalcevJacobian w hw c hc_sum hB x y z) x)
    (hlie : ∀ (x y : ShiftSpace w hw) (k : ℕ),
      shiftBracket w hw c hc_sum hB x y k = if k = 0 then 0 else x 0 * y k - y 0 * x k) :
    @IsSpecialMalcev ℝ (ShiftSpace w hw) _
      (shiftNormedMalcevRingOfSpan w hw c hc_skew hc_sum hB hmalcev).toMalcevRing
      (@NormedMalcevAlgebra.toMalcevAlgebra ℝ _ (ShiftSpace w hw)
        (shiftNormedMalcevRingOfSpan w hw c hc_skew hc_sum hB hmalcev)
        (shiftNormedMalcevAlgebraOfSpan w hw c hc_skew hc_sum hB hmalcev)) := by
  let _ := shiftNormedMalcevRingOfSpan w hw c hc_skew hc_sum hB hmalcev
  let _ := shiftNormedMalcevAlgebraOfSpan w hw c hc_skew hc_sum hB hmalcev
  have hadd : ∀ a b : ShiftSpace w hw, ∀ k, (a + b) k = a k + b k := fun _ _ _ ↦ rfl
  have hsub : ∀ a b : ShiftSpace w hw, ∀ m, (a - b) m = a m - b m := fun _ _ _ ↦ rfl
  have hsmul : ∀ (r : ℝ) (a : ShiftSpace w hw) (k : ℕ), (r • a) k = r * a k := fun _ _ _ ↦ rfl
  have hzero : ∀ k, (0 : ShiftSpace w hw) k = 0 := fun _ ↦ rfl
  have hbr : ∀ a b : ShiftSpace w hw, ∀ k,
      (⁅a, b⁆ : ShiftSpace w hw) k = if k = 0 then 0 else a 0 * b k - b 0 * a k := hlie
  let projPos : ShiftSpace w hw →ₗ[ℝ] ShiftSpace w hw :=
    LinearMap.id - (SequenceSpace.WeightedLp.evalCLM ℝ 0).toLinearMap.smulRight (shiftGen w hw 0)
  have hproj : ∀ (u : ShiftSpace w hw) (k : ℕ), projPos u k = if k = 0 then 0 else u k :=
      fun u k ↦ by
    change u k - u 0 * shiftGen w hw 0 k = if k = 0 then 0 else u k
    rw [shiftGen_apply]; by_cases hk : k = 0 <;> simp [hk]
  let rep : ShiftSpace w hw → Module.End ℝ (ℝ × ShiftSpace w hw) := fun x ↦
    LinearMap.inr ℝ ℝ (ShiftSpace w hw) ∘ₗ
      (x 0 • (projPos ∘ₗ LinearMap.snd ℝ ℝ (ShiftSpace w hw)) +
        (LinearMap.fst ℝ ℝ (ShiftSpace w hw)).smulRight (projPos x))
  let ι : MalcevHom ℝ (ShiftSpace w hw) (AltMalcev (Module.End ℝ (ℝ × ShiftSpace w hw))) :=
    { toFun := fun x ↦ AltMalcev.of (rep x)
      map_add' := fun x y ↦ by
        rw [← AltMalcev.of_add]
        apply congrArg AltMalcev.of
        apply LinearMap.ext; rintro ⟨s, u⟩; refine Prod.ext (by simp [rep]) ?_
        ext k
        change ((x + y) 0 • projPos u + s • projPos (x + y)) k =
          ((x 0 • projPos u + s • projPos x) + (y 0 • projPos u + s • projPos y)) k
        simp only [map_add, hadd, hsmul]; ring
      map_smul' := fun r x ↦ by
        rw [← AltMalcev.of_smul]
        apply congrArg AltMalcev.of
        apply LinearMap.ext; rintro ⟨s, u⟩; refine Prod.ext (by simp [rep]) ?_
        ext k
        change ((r • x) 0 • projPos u + s • projPos (r • x)) k =
          (r • (x 0 • projPos u + s • projPos x)) k
        simp only [map_smul, hadd, hsmul]; ring
      map_lie' := fun x y ↦ by
        rw [AltMalcev.lie_def, AltMalcev.toRing_of, AltMalcev.toRing_of]
        apply congrArg AltMalcev.of
        apply LinearMap.ext; rintro ⟨s, u⟩
        refine Prod.ext (by simp [rep]) ?_
        ext k
        have hLHS : ((rep ⁅x, y⁆) (s, u)).2 k =
            ⁅x, y⁆ 0 * projPos u k + s * projPos ⁅x, y⁆ k := by
          simp [rep, hadd, hsmul]
        have hRHS : ((rep x * rep y - rep y * rep x) (s, u)).2 k =
            x 0 * projPos (y 0 • projPos u + s • projPos y) k -
              y 0 * projPos (x 0 • projPos u + s • projPos x) k := by
          simp [rep, hadd, hsub, hsmul, map_add, map_smul]; ring
        rw [hLHS, hRHS]
        simp only [map_add, map_smul, hadd, hsmul, hproj, hbr]
        by_cases hk : k = 0 <;> simp [hk]; ring }
  refine IsSpecialMalcev.of_altMalcevEmbedding ι fun x y hxy ↦ ?_
  have hrep : rep x = rep y := congrArg AltMalcev.toRing hxy
  ext k
  by_cases hk : k = 0
  · subst hk
    have h1 := congrArg (fun T : Module.End ℝ (ℝ × ShiftSpace w hw) ↦
      (T (0, shiftGen w hw 1)).2 1) hrep
    have h1' : x 0 * projPos (shiftGen w hw 1) 1 + (0 : ℝ) * projPos x 1 =
        y 0 * projPos (shiftGen w hw 1) 1 + (0 : ℝ) * projPos y 1 := h1
    rw [hproj, hproj, shiftGen_apply] at h1'
    norm_num at h1'; exact h1'
  · have h2 := congrArg (fun T : Module.End ℝ (ℝ × ShiftSpace w hw) ↦ (T (1, 0)).2 k) hrep
    have h2' : x 0 * projPos 0 k + (1 : ℝ) * projPos x k =
        y 0 * projPos 0 k + (1 : ℝ) * projPos y k := h2
    simp only [map_zero, hzero, hproj, hk, ↓reduceIte, mul_zero, zero_add, one_mul] at h2'
    exact h2'

/-- Infinite-dimensional speciality of Example A.2: `ShiftSpace (expWeight α) (expWeight_pos hα)`
embeds injectively via a `MalcevHom` into
`AltMalcev (Module.End ℝ (ℝ × ShiftSpace (expWeight α) (expWeight_pos hα)))`. -/
theorem isSpecialMalcev_semidirectShift {α : ℝ} (hα : 0 < α) :
    @IsSpecialMalcev ℝ (ShiftSpace (expWeight α) (expWeight_pos hα)) _
      (semidirectShiftNormedMalcevRing hα).toMalcevRing
      (@NormedMalcevAlgebra.toMalcevAlgebra ℝ _ (ShiftSpace (expWeight α) (expWeight_pos hα))
        (semidirectShiftNormedMalcevRing hα) (semidirectShiftNormedMalcevAlgebra hα)) :=
  isSpecialMalcev_of_semidirect (expWeight_pos hα) (stdStencil semidirectEps)
    stdStencil_semidirectEps_skew (summable_stdStencil (expWeight α) semidirectEps) _ _
    (shiftBracket_semidirectEps_apply (expWeight_pos hα) _)

/-! ### 4. Polynomial weights -/

/-- Polynomial shift weight `polyWeight p n = (1 + n) ^ p`. -/
@[nolint defsWithUnderscore]
def polyWeight (p : ℝ) (n : ℕ) : ℝ := (1 + (n : ℝ)) ^ p

/-- Evaluation formula for `polyWeight`. -/
@[simp, grind =]
theorem polyWeight_apply (p : ℝ) (n : ℕ) : polyWeight p n = (1 + (n : ℝ)) ^ p := by rfl

/-- Strict positivity of `polyWeight p n` for every exponent `p : ℝ`. -/
theorem polyWeight_pos (p : ℝ) (n : ℕ) : 0 < polyWeight p n := by
  rw [polyWeight_apply]; exact Real.rpow_pos_of_pos (by positivity) p

/-- Sharp polynomial-weight bracket constant bound `shiftBracketConst ≤ 1` (`0 ≤ p`). -/
theorem shiftBracketConst_polyWeight_le_one {p : ℝ} (hp : 0 ≤ p) {ε : ℕ → ℕ → ℝ}
    (hε : ∀ m n : ℕ, |ε m n| ≤ 1) :
    shiftBracketConst (polyWeight p) (stdStencil ε) ≤ 1 := by
  refine (shiftBracketConst_le_of_forall fun m n ↦ ?_).2
  rw [localBracketRatio_stdStencil, polyWeight_apply, polyWeight_apply, polyWeight_apply,
    Nat.cast_add, ← add_assoc]
  calc |ε m n| * (1 + (m : ℝ) + (n : ℝ)) ^ p / ((1 + (m : ℝ)) ^ p * (1 + (n : ℝ)) ^ p)
      ≤ 1 * (1 + (m : ℝ) + (n : ℝ)) ^ p / ((1 + (m : ℝ)) ^ p * (1 + (n : ℝ)) ^ p) := by
        gcongr; exact hε m n
    _ ≤ 1 := by rw [one_mul]; exact polyWeight_ratio_le_one m n hp

/-- Polynomial-weight bracket constant bound `shiftBracketConst (polyWeight p) (stdStencil ε) ≤
2 ^ p` (`0 ≤ p`, `|ε m n| ≤ 1`). -/
theorem shiftBracketConst_polyWeight_le {p : ℝ} (hp : 0 ≤ p) {ε : ℕ → ℕ → ℝ}
    (hε : ∀ m n : ℕ, |ε m n| ≤ 1) :
    shiftBracketConst (polyWeight p) (stdStencil ε) ≤ (2 : ℝ) ^ p :=
  (shiftBracketConst_polyWeight_le_one hp hε).trans (Real.one_le_rpow (by norm_num) hp)

/-- Lower bound `2 ^ (-(p + 2)) / K ≤ bchRadius K (2 ^ p)`. -/
theorem two_rpow_neg_div_le_bchRadius (K p : ℝ) :
    (2 : ℝ) ^ (-(p + 2)) / K ≤ bchRadius K ((2 : ℝ) ^ p) := by
  rw [bchRadius_apply, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), add_comm p 2,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  rw [h22]; exact le_of_eq (by ring)

/-- Lower bound `2 ^ (-(p + 2)) / K ≤ bchRadius K (shiftBracketConst (polyWeight p) (stdStencil ε))`
when `0 < K`, `0 ≤ p`, `|ε m n| ≤ 1`, and `0 < shiftBracketConst`. -/
theorem bchRadius_polyWeight_ge {K p : ℝ} (hK : 0 < K) (hp : 0 ≤ p) {ε : ℕ → ℕ → ℝ}
    (hε : ∀ m n : ℕ, |ε m n| ≤ 1)
    (hBpos : 0 < shiftBracketConst (polyWeight p) (stdStencil ε)) :
    (2 : ℝ) ^ (-(p + 2)) / K ≤ bchRadius K (shiftBracketConst (polyWeight p) (stdStencil ε)) :=
  (two_rpow_neg_div_le_bchRadius K p).trans
    (bchRadius_le_bchRadius hK hBpos (shiftBracketConst_polyWeight_le hp hε))

end Papers.arxiv_2511_06357
