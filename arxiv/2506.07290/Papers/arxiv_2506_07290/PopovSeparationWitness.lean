module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Yat Tin Chow, Mahesh Sunkula,
   "Stochastic Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor",
   arXiv:2506.07290, https://arxiv.org/abs/2506.07290. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07290.PopovMovingAnchor
public import Papers.arxiv_2506_07290.SaddleOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Almost-Bilinear Saddle Operator and Strict Separation of Moving-Anchor Popov Variants

This module formalizes the planar almost-bilinear saddle operator $G_\varepsilon$ and the
multi-step separation witness distinguishing Moving-Anchor Popov Version 1 (last-iterate
direction), Moving-Anchor Popov Version 2 (extrapolator direction), and Fixed-Anchor Popov from
`arXiv:2506.07290v1` (Sections 5 and 6.2), using standard Lean axioms, and connects
`almostBilinearOp` directly to `saddleOperator (almostBilinearGame ε)` on `WithLp 2 (ℝ × ℝ)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2506_07290`:

- `almostBilinearOp`, `almostBilinearOp_def`, `almostBilinearOp_apply_zero`,
  `almostBilinearOp_apply_one`, `almostBilinearOp_zero_eq_neg_planarSkew`,
  `almostBilinearOp_eq_saddleOperator_almostBilinearGame`: planar almost-bilinear saddle operator
  and its identification with `saddleOperator (almostBilinearGame ε)`.
- `norm_almostBilinearOp`, `lipschitzWith_almostBilinearOp`,
  `isStronglyMonotoneOperatorOn_almostBilinearOp`, `isMonotoneOperatorOn_almostBilinearOp`,
  `almostBilinearOp_eq_zero_iff`: conformal norm scaling, Lipschitz continuity, strong
  monotonicity, and unique zero characterization.
- `movingAnchorPopov_anchor_one_sub_almostBilinearOp`,
  `movingAnchorPopov_anchor_one_ne_almostBilinearOp`,
  `movingAnchorPopov_iterate_two_ne_almostBilinearOp`,
  `almostBilinearOp_ten_separation_witness`: exact step-1 anchor separation, step-2 iterate
  separation, and concrete $\varepsilon = 10$ separation witness.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.07290v1`):

- Section 5, `\eqref{version_1}`–`\eqref{version_2}` (`\label{sec: MAP_section}`, lines 660–686)
  and Section 6.2 (`almostBilinearGame`, line 754).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07290

section SeparationWitness

private lemma convex_self_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (β : ℝ) (u : E) :
    β • u + (1 - β) • u = u := by
  rw [← add_smul, add_sub_cancel, one_smul]

/-- Planar almost-bilinear saddle operator $G_\varepsilon(x, y) = (\varepsilon x + y, -x +
\varepsilon y)$ associated with $f_\varepsilon(x, y) = \frac{\varepsilon}{2} x^2 + x y -
\frac{\varepsilon}{2} y^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def almostBilinearOp (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ε * z 0 + z 1, -z 0 + ε * z 1]

/-- Definitional unfolding of `almostBilinearOp`. -/
lemma almostBilinearOp_def (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    almostBilinearOp ε z = WithLp.toLp 2 ![ε * z 0 + z 1, -z 0 + ε * z 1] := rfl

@[simp] lemma almostBilinearOp_apply_zero (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    almostBilinearOp ε z 0 = ε * z 0 + z 1 := rfl

@[simp] lemma almostBilinearOp_apply_one (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    almostBilinearOp ε z 1 = -z 0 + ε * z 1 := rfl

/-- At $\varepsilon = 0$, `almostBilinearOp 0` is `-GameTheory.planarSkew`. -/
theorem almostBilinearOp_zero_eq_neg_planarSkew (z : EuclideanSpace ℝ (Fin 2)) :
    almostBilinearOp 0 z = -GameTheory.planarSkew z := by
  ext i
  fin_cases i
  · simp [GameTheory.planarSkew_apply_zero]
  · simp [GameTheory.planarSkew_apply_one]

/-- Identification of `almostBilinearOp ε` on `EuclideanSpace ℝ (Fin 2)` with the coordinates of
`saddleOperator (almostBilinearGame ε (H := ℝ))` on `WithLp 2 (ℝ × ℝ)`. -/
theorem almostBilinearOp_eq_saddleOperator_almostBilinearGame (ε : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    almostBilinearOp ε (WithLp.toLp 2 ![z.fst, z.snd]) =
      WithLp.toLp 2
        ![(saddleOperator (almostBilinearGame ε (H := ℝ)) z).fst,
          (saddleOperator (almostBilinearGame ε (H := ℝ)) z).snd] := by
  ext i
  fin_cases i
  · simp [saddleOperator_almostBilinearGame]
  · simp [saddleOperator_almostBilinearGame, sub_eq_neg_add]

private lemma almostBilinearOp_sub (ε : ℝ) (z w : EuclideanSpace ℝ (Fin 2)) :
    almostBilinearOp ε (z - w) = almostBilinearOp ε z - almostBilinearOp ε w := by
  ext i; fin_cases i <;> simp <;> ring

private lemma almostBilinearOp_smul (ε c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    almostBilinearOp ε (c • z) = c • almostBilinearOp ε z := by
  ext i; fin_cases i <;> simp <;> ring

private lemma norm_almostBilinearOp_sq (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖almostBilinearOp ε z‖ ^ 2 = (ε ^ 2 + 1) * ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Fin.isValue, almostBilinearOp_apply_zero, almostBilinearOp_apply_one]
  ring

/-- Conformal Euclidean norm scaling `‖almostBilinearOp ε z‖ = √(ε^2 + 1) * ‖z‖`. -/
theorem norm_almostBilinearOp (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖almostBilinearOp ε z‖ = Real.sqrt (ε ^ 2 + 1) * ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_almostBilinearOp_sq, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)]

/-- Global $\sqrt{\varepsilon^2 + 1}$-Lipschitz continuity of `almostBilinearOp ε`. -/
theorem lipschitzWith_almostBilinearOp (ε : ℝ) :
    LipschitzWith (Real.toNNReal (Real.sqrt (ε ^ 2 + 1))) (almostBilinearOp ε) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm,
    ← almostBilinearOp_sub, norm_almostBilinearOp]

/-- Global $\varepsilon$-strong monotonicity of `almostBilinearOp ε` on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem isStronglyMonotoneOperatorOn_almostBilinearOp (ε : ℝ) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ ε (almostBilinearOp ε) := by
  intro z _ w _
  rw [← almostBilinearOp_sub, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue,
    almostBilinearOp_apply_zero, almostBilinearOp_apply_one, PiLp.sub_apply]
  exact le_of_eq (by ring)

/-- For $\varepsilon \ge 0$, `almostBilinearOp ε` is monotone on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMonotoneOperatorOn_almostBilinearOp {ε : ℝ} (hε : 0 ≤ ε) :
    GameTheory.IsMonotoneOperatorOn Set.univ (almostBilinearOp ε) :=
  (isStronglyMonotoneOperatorOn_almostBilinearOp ε).isMonotoneOperatorOn hε

/-- For every $\varepsilon \in \mathbb{R}$, `almostBilinearOp ε` vanishes exclusively at the
origin. -/
@[simp] theorem almostBilinearOp_eq_zero_iff (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    almostBilinearOp ε z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_almostBilinearOp, mul_eq_zero, norm_eq_zero]
  have hpos : Real.sqrt (ε ^ 2 + 1) ≠ 0 := (Real.sqrt_pos_of_pos (by positivity)).ne'
  simp [hpos]

private lemma sub_smul_almostBilinearOp_eq_zero_iff (ε η : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    u - η • almostBilinearOp ε u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : (u - η • almostBilinearOp ε u) 0 = 0 := by rw [h]; rfl
  have h1 : (u - η • almostBilinearOp ε u) 1 = 0 := by rw [h]; rfl
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, almostBilinearOp_apply_zero,
    almostBilinearOp_apply_one] at h0 h1
  have hpos : 0 < (1 - η * ε) ^ 2 + η ^ 2 := by
    rcases eq_or_ne η 0 with rfl | hη
    · norm_num
    · positivity
  have hu0 : ((1 - η * ε) ^ 2 + η ^ 2) * u 0 = 0 := by
    linear_combination (1 - η * ε) * h0 + η * h1
  have hu1 : ((1 - η * ε) ^ 2 + η ^ 2) * u 1 = 0 := by
    linear_combination -η * h0 + (1 - η * ε) * h1
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp hu0).resolve_left hpos.ne'
  · exact (mul_eq_zero.mp hu1).resolve_left hpos.ne'

private lemma first_iterate_almostBilinearOp_ne_zero {ε : ℝ} (hε : 3 * ε ^ 2 ≠ 1) (η₀ : ℝ)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    u - η₀ • almostBilinearOp ε (u - η₀ • almostBilinearOp ε u) ≠ 0 := by
  intro h
  have h0 : (u - η₀ • almostBilinearOp ε (u - η₀ • almostBilinearOp ε u)) 0 = 0 := by rw [h]; rfl
  have h1 : (u - η₀ • almostBilinearOp ε (u - η₀ • almostBilinearOp ε u)) 1 = 0 := by rw [h]; rfl
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, almostBilinearOp_apply_zero,
    almostBilinearOp_apply_one] at h0 h1
  let A : ℝ := 1 - η₀ * ε + η₀ ^ 2 * (ε ^ 2 - 1)
  let B : ℝ := η₀ * (2 * η₀ * ε - 1)
  have hAB_pos : 0 < A ^ 2 + B ^ 2 := by
    by_contra hle
    have hA0 : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hB0 : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    rcases eq_or_ne η₀ 0 with rfl | hη₀
    · simp [A] at hA0
    · have h2 : 2 * η₀ * ε = 1 := by linarith [(mul_eq_zero.mp hB0).resolve_left hη₀]
      have h4η : 4 * η₀ ^ 2 = 3 := by
        have h4A : 4 * A = 3 + (2 * η₀ * ε - 1) * (2 * η₀ * ε - 1) - 4 * η₀ ^ 2 := by
          dsimp only [A]; ring
        rw [hA0, h2] at h4A; linarith
      apply hε
      calc 3 * ε ^ 2 = 4 * η₀ ^ 2 * ε ^ 2 := by rw [h4η]
        _ = (2 * η₀ * ε) ^ 2 := by ring
        _ = 1 := by rw [h2]; norm_num
  have hu0 : (A ^ 2 + B ^ 2) * u 0 = 0 := by
    dsimp only [A, B]
    linear_combination (1 - η₀ * ε + η₀ ^ 2 * (ε ^ 2 - 1)) * h0 - η₀ * (2 * η₀ * ε - 1) * h1
  have hu1 : (A ^ 2 + B ^ 2) * u 1 = 0 := by
    dsimp only [A, B]
    linear_combination η₀ * (2 * η₀ * ε - 1) * h0 + (1 - η₀ * ε + η₀ ^ 2 * (ε ^ 2 - 1)) * h1
  apply hu
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp hu0).resolve_left hAB_pos.ne'
  · exact (mul_eq_zero.mp hu1).resolve_left hAB_pos.ne'

/-- Exact step-1 anchor difference formula between Version 1 and Version 2 on `almostBilinearOp ε`
from canonical initialization $z^0 = \bar{z}^0 = \hat{z}^{-1} = z_0$:
$\bar{z}^1_{\mathrm{V1}} - \bar{z}^1_{\mathrm{V2}} = \gamma_1 \eta_0^2 G_\varepsilon^3(z_0)$. -/
theorem movingAnchorPopov_anchor_one_sub_almostBilinearOp (ε : ℝ) (β η γ : ℕ → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    movingAnchorPopovV1Anchor (almostBilinearOp ε) β η γ z₀ z₀ z₀ 1 -
        movingAnchorPopovV2Anchor (almostBilinearOp ε) β η γ z₀ z₀ z₀ 1 =
      (γ 1 * η 0 ^ 2) •
        almostBilinearOp ε (almostBilinearOp ε (almostBilinearOp ε z₀)) := by
  simp only [movingAnchorPopovV1Anchor_succ, movingAnchorPopovV2Anchor_succ,
    movingAnchorPopovV1Anchor_zero, movingAnchorPopovV2Anchor_zero,
    movingAnchorPopovV1Iterate_succ, movingAnchorPopovV1Iterate_zero,
    movingAnchorPopovV1Extrapolator_zero, movingAnchorPopovV2Extrapolator_zero,
    convex_self_smul]
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← almostBilinearOp_sub]
  have hdiff :
      z₀ - η 0 • almostBilinearOp ε (z₀ - η 0 • almostBilinearOp ε z₀) -
          (z₀ - η 0 • almostBilinearOp ε z₀) =
        (η 0 ^ 2) • almostBilinearOp ε (almostBilinearOp ε z₀) := by
    rw [almostBilinearOp_sub, almostBilinearOp_smul, smul_sub, smul_smul, ← sq]
    abel
  rw [hdiff, almostBilinearOp_smul, smul_smul]

/-- **Step-1 anchor separation on `almostBilinearOp ε`**: for any nonzero $\gamma_1, \eta_0$ and
nonzero initial point $z_0$, Version 1 and Version 2 produce strictly distinct anchors at $k = 1$,
and when $3 \varepsilon^2 \ne 1$ both also differ strictly from the fixed anchor $z_0$. -/
theorem movingAnchorPopov_anchor_one_ne_almostBilinearOp {ε : ℝ} (hε : 3 * ε ^ 2 ≠ 1)
    (β : ℕ → ℝ) {η γ : ℕ → ℝ} (hη₀ : η 0 ≠ 0) (hγ₁ : γ 1 ≠ 0)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ≠ 0) :
    movingAnchorPopovV1Anchor (almostBilinearOp ε) β η γ z₀ z₀ z₀ 1 ≠
        movingAnchorPopovV2Anchor (almostBilinearOp ε) β η γ z₀ z₀ z₀ 1 ∧
      movingAnchorPopovV1Anchor (almostBilinearOp ε) β η γ z₀ z₀ z₀ 1 ≠ z₀ ∧
      movingAnchorPopovV2Anchor (almostBilinearOp ε) β η γ z₀ z₀ z₀ 1 ≠ z₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hsub := sub_eq_zero.mpr heq
    rw [movingAnchorPopov_anchor_one_sub_almostBilinearOp, smul_eq_zero] at hsub
    rcases hsub with hscalar | hvec
    · exact mul_ne_zero hγ₁ (pow_ne_zero 2 hη₀) hscalar
    · rw [almostBilinearOp_eq_zero_iff, almostBilinearOp_eq_zero_iff,
        almostBilinearOp_eq_zero_iff] at hvec
      exact hz₀ hvec
  · intro heq
    simp only [movingAnchorPopovV1Anchor_succ, movingAnchorPopovV1Anchor_zero,
      movingAnchorPopovV1Iterate_succ, movingAnchorPopovV1Iterate_zero,
      movingAnchorPopovV1Extrapolator_zero, convex_self_smul, add_eq_left, smul_eq_zero,
      almostBilinearOp_eq_zero_iff] at heq
    exact first_iterate_almostBilinearOp_ne_zero hε (η 0) hz₀ (heq.resolve_left hγ₁)
  · intro heq
    simp only [movingAnchorPopovV2Anchor_succ, movingAnchorPopovV2Anchor_zero,
      movingAnchorPopovV2Extrapolator_zero, convex_self_smul, add_eq_left, smul_eq_zero,
      almostBilinearOp_eq_zero_iff] at heq
    exact hz₀ ((sub_smul_almostBilinearOp_eq_zero_iff ε (η 0) z₀).mp (heq.resolve_left hγ₁))

private lemma step_two_from_anchor_diff (ε β₁ η₁ : ℝ)
    (a b z₁ zHat₀ : EuclideanSpace ℝ (Fin 2)) :
    (β₁ • a + (1 - β₁) • z₁ -
        η₁ • almostBilinearOp ε (β₁ • a + (1 - β₁) • z₁ - η₁ • almostBilinearOp ε zHat₀)) -
      (β₁ • b + (1 - β₁) • z₁ -
        η₁ • almostBilinearOp ε (β₁ • b + (1 - β₁) • z₁ - η₁ • almostBilinearOp ε zHat₀)) =
      β₁ • ((a - b) - η₁ • almostBilinearOp ε (a - b)) := by
  have hG :
      almostBilinearOp ε (β₁ • a + (1 - β₁) • z₁ - η₁ • almostBilinearOp ε zHat₀) -
        almostBilinearOp ε (β₁ • b + (1 - β₁) • z₁ - η₁ • almostBilinearOp ε zHat₀) =
        β₁ • almostBilinearOp ε (a - b) := by
    rw [← almostBilinearOp_sub]
    have hinner :
        (β₁ • a + (1 - β₁) • z₁ - η₁ • almostBilinearOp ε zHat₀) -
          (β₁ • b + (1 - β₁) • z₁ - η₁ • almostBilinearOp ε zHat₀) = β₁ • (a - b) := by
      rw [smul_sub]
      abel
    rw [hinner, almostBilinearOp_smul]
  calc (β₁ • a + (1 - β₁) • z₁ -
          η₁ • almostBilinearOp ε (β₁ • a + (1 - β₁) • z₁ - η₁ • almostBilinearOp ε zHat₀)) -
        (β₁ • b + (1 - β₁) • z₁ -
          η₁ • almostBilinearOp ε (β₁ • b + (1 - β₁) • z₁ - η₁ • almostBilinearOp ε zHat₀))
      = (β₁ • a - β₁ • b) - η₁ • (β₁ • almostBilinearOp ε (a - b)) := by
          rw [← hG, smul_sub]
          abel
    _ = β₁ • ((a - b) - η₁ • almostBilinearOp ε (a - b)) := by
          rw [← smul_sub, smul_comm η₁ β₁, ← smul_sub]

/-- **Step-2 iterate separation on `almostBilinearOp ε`**: whenever $3 \varepsilon^2 \ne 1$,
$\beta_1 \ne 0$, $\eta_0 \ne 0$, $\gamma_1 \ne 0$, and $z_0 \ne 0$, Moving-Anchor Popov Version 1,
Moving-Anchor Popov Version 2, and Fixed-Anchor Popov produce pairwise distinct iterates at
$k = 2$ (for arbitrary $\eta_1 \in \mathbb{R}$). -/
theorem movingAnchorPopov_iterate_two_ne_almostBilinearOp {ε : ℝ} (hε : 3 * ε ^ 2 ≠ 1)
    {β η γ : ℕ → ℝ} (hβ₁ : β 1 ≠ 0) (hη₀ : η 0 ≠ 0) (hγ₁ : γ 1 ≠ 0)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ≠ 0) :
    movingAnchorPopovV1Iterate (almostBilinearOp ε) β η γ z₀ z₀ z₀ 2 ≠
        movingAnchorPopovV2Iterate (almostBilinearOp ε) β η γ z₀ z₀ z₀ 2 ∧
      movingAnchorPopovV1Iterate (almostBilinearOp ε) β η γ z₀ z₀ z₀ 2 ≠
        anchoredPopovIterate (almostBilinearOp ε) β η z₀ z₀ 2 ∧
      movingAnchorPopovV2Iterate (almostBilinearOp ε) β η γ z₀ z₀ z₀ 2 ≠
        anchoredPopovIterate (almostBilinearOp ε) β η z₀ z₀ 2 := by
  obtain ⟨hAnc12, hAnc10, hAnc20⟩ :=
    movingAnchorPopov_anchor_one_ne_almostBilinearOp hε β hη₀ hγ₁ hz₀
  have hHat0_1 :
      movingAnchorPopovV1Extrapolator (almostBilinearOp ε) β η γ z₀ z₀ z₀ 0 =
        anchoredPopovExtrapolator (almostBilinearOp ε) β η z₀ z₀ 0 := by
    rw [movingAnchorPopovV1Extrapolator_zero, anchoredPopovExtrapolator_zero, convex_self_smul]
  have hHat0_2 :
      movingAnchorPopovV2Extrapolator (almostBilinearOp ε) β η γ z₀ z₀ z₀ 0 =
        anchoredPopovExtrapolator (almostBilinearOp ε) β η z₀ z₀ 0 := by
    rw [movingAnchorPopovV2Extrapolator_zero, anchoredPopovExtrapolator_zero, convex_self_smul]
  have hIter1_1 :
      movingAnchorPopovV1Iterate (almostBilinearOp ε) β η γ z₀ z₀ z₀ 1 =
        anchoredPopovIterate (almostBilinearOp ε) β η z₀ z₀ 1 := by
    rw [movingAnchorPopovV1Iterate_succ, anchoredPopovIterate_succ, movingAnchorPopovV1Anchor_zero,
      movingAnchorPopovV1Iterate_zero, anchoredPopovIterate_zero, hHat0_1]
  have hIter1_2 :
      movingAnchorPopovV2Iterate (almostBilinearOp ε) β η γ z₀ z₀ z₀ 1 =
        anchoredPopovIterate (almostBilinearOp ε) β η z₀ z₀ 1 := by
    rw [movingAnchorPopovV2Iterate_succ, anchoredPopovIterate_succ, movingAnchorPopovV2Anchor_zero,
      movingAnchorPopovV2Iterate_zero, anchoredPopovIterate_zero, hHat0_2]
  have hInj : ∀ {a b : EuclideanSpace ℝ (Fin 2)}, a ≠ b →
      (β 1 • a + (1 - β 1) • anchoredPopovIterate (almostBilinearOp ε) β η z₀ z₀ 1 -
          η 1 • almostBilinearOp ε
            (β 1 • a + (1 - β 1) • anchoredPopovIterate (almostBilinearOp ε) β η z₀ z₀ 1 -
              η 1 • almostBilinearOp ε
                (anchoredPopovExtrapolator (almostBilinearOp ε) β η z₀ z₀ 0))) ≠
        (β 1 • b + (1 - β 1) • anchoredPopovIterate (almostBilinearOp ε) β η z₀ z₀ 1 -
          η 1 • almostBilinearOp ε
            (β 1 • b + (1 - β 1) • anchoredPopovIterate (almostBilinearOp ε) β η z₀ z₀ 1 -
              η 1 • almostBilinearOp ε
                (anchoredPopovExtrapolator (almostBilinearOp ε) β η z₀ z₀ 0))) := by
    intro a b hab heq
    have hsub := sub_eq_zero.mpr heq
    rw [step_two_from_anchor_diff, smul_eq_zero,
      sub_smul_almostBilinearOp_eq_zero_iff] at hsub
    exact hab (sub_eq_zero.mp (hsub.resolve_left hβ₁))
  refine ⟨?_, ?_, ?_⟩
  · rw [movingAnchorPopovV1Iterate_succ _ _ _ _ _ _ _ 1,
      movingAnchorPopovV2Iterate_succ _ _ _ _ _ _ _ 1,
      movingAnchorPopovV1Extrapolator_succ _ _ _ _ _ _ _ 0,
      movingAnchorPopovV2Extrapolator_succ _ _ _ _ _ _ _ 0,
      hIter1_1, hIter1_2, hHat0_1, hHat0_2]
    exact hInj hAnc12
  · rw [movingAnchorPopovV1Iterate_succ _ _ _ _ _ _ _ 1,
      anchoredPopovIterate_succ _ _ _ _ _ 1,
      movingAnchorPopovV1Extrapolator_succ _ _ _ _ _ _ _ 0,
      anchoredPopovExtrapolator_succ _ _ _ _ _ 0,
      hIter1_1, hHat0_1]
    exact hInj hAnc10
  · rw [movingAnchorPopovV2Iterate_succ _ _ _ _ _ _ _ 1,
      anchoredPopovIterate_succ _ _ _ _ _ 1,
      movingAnchorPopovV2Extrapolator_succ _ _ _ _ _ _ _ 0,
      anchoredPopovExtrapolator_succ _ _ _ _ _ 0,
      hIter1_2, hHat0_2]
    exact hInj hAnc20

/-- **Concrete separation witness on the $\varepsilon = 10$ almost-bilinear benchmark**: on
`EuclideanSpace ℝ (Fin 2)` with $G = \text{`almostBilinearOp 10`}$, initial point $z_0 = (1, 0)$,
standard Halpern anchor schedule $\beta_k = \frac{1}{k + 2}$, step size $\eta_k = \frac{1}{20}$,
and anchor step $\gamma_k = \frac{1}{10}$, both the ascending (`+γ`) and descending (`-γ`)
variants of Version 1 and Version 2 have strictly distinct anchors at $k = 1$ and strictly
distinct iterates at $k = 2$, and both differ strictly from Fixed-Anchor Popov. -/
theorem almostBilinearOp_ten_separation_witness :
    let G := almostBilinearOp 10
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let η : ℕ → ℝ := fun _ ↦ 1 / 20
    let γ : ℕ → ℝ := fun _ ↦ 1 / 10
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ 10 G ∧
      (movingAnchorPopovV1Anchor G β η γ z₀ z₀ z₀ 1 ≠
          movingAnchorPopovV2Anchor G β η γ z₀ z₀ z₀ 1 ∧
        movingAnchorPopovV1Iterate G β η γ z₀ z₀ z₀ 2 ≠
          movingAnchorPopovV2Iterate G β η γ z₀ z₀ z₀ 2 ∧
        movingAnchorPopovV1Iterate G β η γ z₀ z₀ z₀ 2 ≠ anchoredPopovIterate G β η z₀ z₀ 2 ∧
        movingAnchorPopovV2Iterate G β η γ z₀ z₀ z₀ 2 ≠ anchoredPopovIterate G β η z₀ z₀ 2) ∧
      (movingAnchorPopovV1Anchor G β η (-γ) z₀ z₀ z₀ 1 ≠
          movingAnchorPopovV2Anchor G β η (-γ) z₀ z₀ z₀ 1 ∧
        movingAnchorPopovV1Iterate G β η (-γ) z₀ z₀ z₀ 2 ≠
          movingAnchorPopovV2Iterate G β η (-γ) z₀ z₀ z₀ 2 ∧
        movingAnchorPopovV1Iterate G β η (-γ) z₀ z₀ z₀ 2 ≠ anchoredPopovIterate G β η z₀ z₀ 2 ∧
        movingAnchorPopovV2Iterate G β η (-γ) z₀ z₀ z₀ 2 ≠ anchoredPopovIterate G β η z₀ z₀ 2) := by
  intro G z₀ β η γ
  have hε : 3 * (10 : ℝ) ^ 2 ≠ 1 := by norm_num
  have hβ₁ : β 1 ≠ 0 := by norm_num [β]
  have hη₀ : η 0 ≠ 0 := by norm_num [η]
  have hγ₁ : γ 1 ≠ 0 := by norm_num [γ]
  have hnegγ₁ : (-γ) 1 ≠ 0 := by norm_num [γ]
  have hz₀ : z₀ ≠ 0 := by
    intro h
    have h0 : z₀ 0 = 0 := by rw [h]; rfl
    norm_num [z₀] at h0
  obtain ⟨hApos, _, _⟩ := movingAnchorPopov_anchor_one_ne_almostBilinearOp hε β hη₀ hγ₁ hz₀
  obtain ⟨hIpos12, hIpos1F, hIpos2F⟩ :=
    movingAnchorPopov_iterate_two_ne_almostBilinearOp hε hβ₁ hη₀ hγ₁ hz₀
  obtain ⟨hAneg, _, _⟩ := movingAnchorPopov_anchor_one_ne_almostBilinearOp hε β hη₀ hnegγ₁ hz₀
  obtain ⟨hIneg12, hIneg1F, hIneg2F⟩ :=
    movingAnchorPopov_iterate_two_ne_almostBilinearOp hε hβ₁ hη₀ hnegγ₁ hz₀
  exact ⟨isStronglyMonotoneOperatorOn_almostBilinearOp 10,
    ⟨hApos, hIpos12, hIpos1F, hIpos2F⟩, ⟨hAneg, hIneg12, hIneg1F, hIneg2F⟩⟩

end SeparationWitness

end Papers.arxiv_2506_07290

end
