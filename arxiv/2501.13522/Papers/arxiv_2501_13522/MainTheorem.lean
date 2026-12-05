module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Grebík, Christian Ikenmeyer,
   and Oleg Pikhurko, "Fractional divisibility of spheres with partially generic sets of
   rotations", arXiv:2501.13522v2, https://arxiv.org/abs/2501.13522v2 (also published in
   Fundamenta Mathematicae, 2026, https://doi.org/10.4064/fm250401-28-4). Original paper
   copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13522.CayleyZeroLocus
public import Papers.arxiv_2501_13522.Characterization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Main Upper Bounds on Genericity Thresholds and Corollary 1.1

This module formalizes Theorem 1.2 and Corollary 1.1 of Grebík, Ikenmeyer, and Pikhurko
(`arXiv:2501.13522v2`):

1. **General dimension ($d \ge 2$, $\ell = \lfloor r / 2 \rfloor$)**: representing the
   determinant of the shift Gram matrix `shiftGramMatrix` as a multivariate polynomial
   `shiftGramPoly` in the entries of the first $\ell$ rotations and proving invertibility at the
   constant prefix $(\gamma_{\ell+1}, \dots, \gamma_{\ell+1})$ via the $L^2(\mu)$-norm lower bound
   `(2 * ℓ + 2 - r) * ‖g‖ ≤ ‖L_n g‖`, we deduce that every $\lfloor r / 2 \rfloor$-section
   of $\mathcal{D}_{d,r}$ is both meagre and product Haar null.
2. **Planar case ($d = 2$, $\ell = 1$)**: representing the action of $\mathrm{SO}(2)$ on
   $\mathcal{H}_n$ ($n \ge 1$) in the circular cosine/sine basis, we prove that each degree-$n$
   non-invertibility locus in $\mathrm{SO}(2)^1$ is finite (at most $n$ elements), hence every
   $1$-section $\mathcal{D}_{2,r}(\gamma')$ is countable, meagre, and Haar null.
3. **Theorem 1.2 and Corollary 1.1**: combining both cases gives
   `ftop d r ≤ if d = 2 then 1 else r / 2` and `fmeas d r ≤ if d = 2 then 1 else r / 2` for all
   `2 ≤ d` and `2 ≤ r`, and section monotonicity yields that $\mathcal{D}_{d,r} \subseteq
   \mathrm{SO}(d)^r$ is both meagre and Haar null.

## Main declarations

- `Papers.arxiv_2501_13522.shiftGramPoly`: multivariate polynomial representing
  `(shiftGramMatrix hd (joinTuple hℓ (γ, γ')) n).det` in the matrix entries of `γ`.
- `Papers.arxiv_2501_13522.isMeagre_and_null_divisibilitySection_half`: meagerness and product
  Haar nullity of every $\lfloor r / 2 \rfloor$-section of $\mathcal{D}_{d,r}$ for $d, r \ge 2$.
- `Papers.arxiv_2501_13522.finite_not_bijective_harmonicShiftOp_fin_two`,
  `Papers.arxiv_2501_13522.countable_divisibilitySection_fin_two`,
  `Papers.arxiv_2501_13522.isMeagre_and_null_divisibilitySection_fin_two`: finiteness of each $Z_n$
  and countability, meagerness, and Haar nullity of each $1$-section $\mathcal{D}_{2,r}(\gamma')$
  in dimension $d = 2$.
- `Papers.arxiv_2501_13522.ftop_le`, `Papers.arxiv_2501_13522.fmeas_le`: Theorem 1.2, proving
  $f^{\mathrm{top}}(d, r), f^{\mathrm{Haar}}(d, r) \le \ell$.
- `Papers.arxiv_2501_13522.isMeagre_isFractionallyDivisible`,
  `Papers.arxiv_2501_13522.measure_isFractionallyDivisible_eq_zero`,
  `Papers.arxiv_2501_13522.isMeagre_and_null_isFractionallyDivisible`: Corollary 1.1, proving
  that $\mathcal{D}_{d,r}$ is meagre and null in $\mathrm{SO}(d)^r$.

## Source correspondence

- Section 1 (Theorem 1.2) & Section 3 (Proof of Theorem 1.2): `shiftGramPoly`,
  `isMeagre_and_null_divisibilitySection_half`, `ftop_le`, `fmeas_le`.
- Section 3 (Proof of Theorem 1.2, case $d = 2$): `finite_not_bijective_harmonicShiftOp_fin_two`,
  `countable_divisibilitySection_fin_two`, `isMeagre_and_null_divisibilitySection_fin_two`.
- Section 1 (Corollary 1.1): `isMeagre_isFractionallyDivisible`,
  `measure_isFractionallyDivisible_eq_zero`, `isMeagre_and_null_isFractionallyDivisible`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ENNReal Topology Matrix
open MeasureTheory Metric Set

namespace Papers.arxiv_2501_13522

open Matrix.SpecialOrthogonalGroup

/-! ### 1. Polynomial Representation of `shiftGramMatrix` and the $\lfloor r / 2 \rfloor$ Bound -/

section HalfTupleBound

private lemma inner_actSphere_eq_sum {d : ℕ}
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    ⟪(u : EuclideanSpace ℝ (Fin d)), (actSphere g v : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      ∑ a : Fin d, ∑ b : Fin d,
        ((u : EuclideanSpace ℝ (Fin d)).ofLp a * (v : EuclideanSpace ℝ (Fin d)).ofLp b) *
          (g : Matrix (Fin d) (Fin d) ℝ) a b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, coe_actSphere,
    toLinearIsometryEquiv_apply_ofLp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma eval_eval₂_mvPolynomial {σ : Type*} (x : σ → ℝ) (P : Polynomial ℝ)
    (q : MvPolynomial σ ℝ) :
    MvPolynomial.eval x (P.eval₂ MvPolynomial.C q) = P.eval (MvPolynomial.eval x q) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_pow]

private lemma soTupleEval_shiftGramSlotInnerPoly {d r ℓ : ℕ} (hd : 2 ≤ d) (hℓ : ℓ ≤ r)
    (γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (n : ℕ) (s : Fin r) (i j : Fin (sphericalHarmonicDim d n)) :
    soTupleEval
        (if hs : s.val < ℓ then
          ∑ a : Fin d, ∑ b : Fin d,
            MvPolynomial.C
                ((gegenbauerBasisVecs hd n i : EuclideanSpace ℝ (Fin d)).ofLp a *
                  (gegenbauerBasisVecs hd n j : EuclideanSpace ℝ (Fin d)).ofLp b) *
              MvPolynomial.X (⟨s.val, hs⟩, a, b)
        else
          MvPolynomial.C ⟪(gegenbauerBasisVecs hd n i : EuclideanSpace ℝ (Fin d)),
            (actSphere (γ' ⟨s.val - ℓ, by omega⟩) (gegenbauerBasisVecs hd n j) :
              EuclideanSpace ℝ (Fin d))⟫_ℝ) γ =
      ⟪(gegenbauerBasisVecs hd n i : EuclideanSpace ℝ (Fin d)),
        (actSphere (joinTuple hℓ (γ, γ') s) (gegenbauerBasisVecs hd n j) :
          EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  rw [soTupleEval_def]
  by_cases hs : s.val < ℓ
  · simp only [hs, ↓reduceDIte, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [joinTuple_apply_of_lt hℓ γ γ' hs, inner_actSphere_eq_sum]
  · simp only [hs, ↓reduceDIte, MvPolynomial.eval_C,
      joinTuple_apply_of_le hℓ γ γ' (Nat.le_of_not_lt hs)]

/-- Multivariate polynomial in `Fin ℓ × Fin d × Fin d` whose evaluation `soTupleEval` at
`γ : Fin ℓ → SO(d)` equals `(shiftGramMatrix hd (joinTuple hℓ (γ, γ')) n).det`. -/
def shiftGramPoly {d r ℓ : ℕ} (hd : 2 ≤ d) (hℓ : ℓ ≤ r)
    (γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ) :
    MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ :=
  (Matrix.of fun i j : Fin (sphericalHarmonicDim d n) ↦
    MvPolynomial.C (sphericalHarmonicDim d n : ℝ)⁻¹ *
      ∑ s : Fin r, (gegenbauerNormPoly d n).eval₂ MvPolynomial.C
        (if hs : s.val < ℓ then
          ∑ a : Fin d, ∑ b : Fin d,
            MvPolynomial.C
                ((gegenbauerBasisVecs hd n i : EuclideanSpace ℝ (Fin d)).ofLp a *
                  (gegenbauerBasisVecs hd n j : EuclideanSpace ℝ (Fin d)).ofLp b) *
              MvPolynomial.X (⟨s.val, hs⟩, a, b)
        else
          MvPolynomial.C ⟪(gegenbauerBasisVecs hd n i : EuclideanSpace ℝ (Fin d)),
            (actSphere (γ' ⟨s.val - ℓ, by omega⟩) (gegenbauerBasisVecs hd n j) :
              EuclideanSpace ℝ (Fin d))⟫_ℝ)).det

/-- Definitional unfolding of `shiftGramPoly`. -/
theorem shiftGramPoly_def {d r ℓ : ℕ} (hd : 2 ≤ d) (hℓ : ℓ ≤ r)
    (γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ) :
    shiftGramPoly hd hℓ γ' n =
      (Matrix.of fun i j : Fin (sphericalHarmonicDim d n) ↦
        MvPolynomial.C (sphericalHarmonicDim d n : ℝ)⁻¹ *
          ∑ s : Fin r, (gegenbauerNormPoly d n).eval₂ MvPolynomial.C
            (if hs : s.val < ℓ then
              ∑ a : Fin d, ∑ b : Fin d,
                MvPolynomial.C
                    ((gegenbauerBasisVecs hd n i : EuclideanSpace ℝ (Fin d)).ofLp a *
                      (gegenbauerBasisVecs hd n j : EuclideanSpace ℝ (Fin d)).ofLp b) *
                  MvPolynomial.X (⟨s.val, hs⟩, a, b)
            else
              MvPolynomial.C ⟪(gegenbauerBasisVecs hd n i : EuclideanSpace ℝ (Fin d)),
                (actSphere (γ' ⟨s.val - ℓ, by omega⟩) (gegenbauerBasisVecs hd n j) :
                  EuclideanSpace ℝ (Fin d))⟫_ℝ)).det := rfl

/-- Evaluating `shiftGramPoly hd hℓ γ' n` at `γ : Fin ℓ → SO(d)` yields
`(shiftGramMatrix hd (joinTuple hℓ (γ, γ')) n).det`. -/
@[simp, grind =]
theorem soTupleEval_shiftGramPoly {d r ℓ : ℕ} (hd : 2 ≤ d) (hℓ : ℓ ≤ r)
    (γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ) :
    soTupleEval (shiftGramPoly hd hℓ γ' n) γ =
      (shiftGramMatrix hd (joinTuple hℓ (γ, γ')) n).det := by
  rw [shiftGramPoly_def, soTupleEval_def, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, MvPolynomial.eval_C,
    map_sum, shiftGramMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [eval_eval₂_mvPolynomial]
  exact congrArg (gegenbauerNormPoly d n).eval
    (soTupleEval_shiftGramSlotInnerPoly hd hℓ γ γ' n s i j)

private lemma bijective_harmonicShiftOp_of_const_half {d r : ℕ} (hr : 2 ≤ r)
    (γ' : Fin (r - r / 2) → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ) :
    Function.Bijective (harmonicShiftOp d r
      (joinTuple (Nat.div_le_self r 2) (fun _ ↦ γ' ⟨0, by omega⟩, γ')) n) := by
  let hℓ : r / 2 ≤ r := Nat.div_le_self r 2
  let g₀ : Matrix.specialOrthogonalGroup (Fin d) ℝ := γ' ⟨0, by omega⟩
  let γ₀ : Fin (r / 2) → Matrix.specialOrthogonalGroup (Fin d) ℝ := fun _ ↦ g₀
  let Γ₀ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ := joinTuple hℓ (γ₀, γ')
  have hinj : Function.Injective (harmonicShiftOp d r Γ₀ n) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    let S₁ : Finset (Fin r) := Finset.univ.filter fun s : Fin r ↦ s.val ≤ r / 2
    let S₂ : Finset (Fin r) := Finset.univ.filter fun s : Fin r ↦ ¬ s.val ≤ r / 2
    let u : MeasureTheory.Lp ℝ 2 (sphereMeasure d) :=
      rotActLp g₀ (g : MeasureTheory.Lp ℝ 2 (sphereMeasure d))
    let R : MeasureTheory.Lp ℝ 2 (sphereMeasure d) :=
      ∑ s ∈ S₂, rotActLp (Γ₀ s) (g : MeasureTheory.Lp ℝ 2 (sphereMeasure d))
    have hcard_sum : S₁.card + S₂.card = r := by
      simpa only [S₁, S₂, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
          (fun s : Fin r ↦ s.val ≤ r / 2)
    have hS₁_card : S₁.card = r / 2 + 1 := by
      let f : Fin (r / 2 + 1) → Fin r := fun k ↦ ⟨k.val, by omega⟩
      have hcard := Finset.card_bij (fun k _ ↦ f k)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f]; omega⟩)
        (fun a _ b _ h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h))
        (fun s hs ↦ ⟨⟨s.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2⟩,
          Finset.mem_univ _, Fin.ext rfl⟩)
      simpa only [Finset.card_univ, Fintype.card_fin] using hcard.symm
    have hcoeff_pos : (0 : ℝ) < (S₁.card : ℝ) - (S₂.card : ℝ) := by
      have hnat : S₂.card < S₁.card := by omega
      exact sub_pos.mpr (Nat.cast_lt.mpr hnat)
    have hS₁_eq : ∀ s ∈ S₁, rotActLp (Γ₀ s) (g : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) = u :=
      fun s hs ↦ by
      have hsl : s.val ≤ r / 2 := (Finset.mem_filter.mp hs).2
      rcases lt_or_eq_of_le hsl with hlt | heq
      · simp [Γ₀, joinTuple_apply_of_lt hℓ γ₀ γ' hlt, γ₀, u]
      · have hge : r / 2 ≤ s.val := by omega
        have hidx : (⟨s.val - r / 2, by omega⟩ : Fin (r - r / 2)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [show Γ₀ s = g₀ from (joinTuple_apply_of_le hℓ γ₀ γ' hge).trans (congrArg γ' hidx)]
    have hsum0 : (S₁.card : ℝ) • u + R = 0 := by
      have h0 : (harmonicShiftOp d r Γ₀ n g : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) = 0 := by
        rw [LinearMap.mem_ker.mp hg, Submodule.coe_zero]
      rw [coe_harmonicShiftOp, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun s : Fin r ↦ s.val ≤ r / 2)] at h0
      change (∑ s ∈ S₁, rotActLp (Γ₀ s) (g : MeasureTheory.Lp ℝ 2 (sphereMeasure d))) + R = 0
        at h0
      rw [Finset.sum_congr rfl hS₁_eq, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ S₁.card u] at h0
      exact h0
    have hnorm_u : ‖u‖ = ‖(g : MeasureTheory.Lp ℝ 2 (sphereMeasure d))‖ :=
      (rotActLp g₀).norm_map _
    have hnorm_smul : ‖(S₁.card : ℝ) • u‖ =
        (S₁.card : ℝ) * ‖(g : MeasureTheory.Lp ℝ 2 (sphereMeasure d))‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), hnorm_u]
    have hnorm_R : ‖R‖ ≤ (S₂.card : ℝ) * ‖(g : MeasureTheory.Lp ℝ 2 (sphereMeasure d))‖ := by
      calc ‖R‖ ≤ ∑ s ∈ S₂, ‖rotActLp (Γ₀ s) (g : MeasureTheory.Lp ℝ 2 (sphereMeasure d))‖ :=
            norm_sum_le _ _
        _ = ∑ _s ∈ S₂, ‖(g : MeasureTheory.Lp ℝ 2 (sphereMeasure d))‖ :=
            Finset.sum_congr rfl fun s _ ↦ (rotActLp (Γ₀ s)).norm_map _
        _ = (S₂.card : ℝ) * ‖(g : MeasureTheory.Lp ℝ 2 (sphereMeasure d))‖ := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hR_eq : R = -((S₁.card : ℝ) • u) := eq_neg_of_add_eq_zero_right hsum0
    have hnorm_eq : (S₁.card : ℝ) * ‖(g : MeasureTheory.Lp ℝ 2 (sphereMeasure d))‖ = ‖R‖ := by
      rw [hR_eq, norm_neg, hnorm_smul]
    have hle0 : ((S₁.card : ℝ) - (S₂.card : ℝ)) *
        ‖(g : MeasureTheory.Lp ℝ 2 (sphereMeasure d))‖ ≤ 0 := by
      linarith [hnorm_R, hnorm_eq]
    have hg_norm0 : ‖(g : MeasureTheory.Lp ℝ 2 (sphereMeasure d))‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle0 hcoeff_pos) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp hg_norm0)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **General-dimension $\lfloor r / 2 \rfloor$-section bound**: for every `2 ≤ d`, `2 ≤ r`, and
fixed tail `γ' : Fin (r - r / 2) → SO(d)`, the section $\mathcal{D}_{d,r}(\gamma')$ is both meagre
and product Haar null in $\mathrm{SO}(d)^{\lfloor r / 2 \rfloor}$. -/
theorem isMeagre_and_null_divisibilitySection_half {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r)
    (γ' : Fin (r - r / 2) → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    IsMeagre (divisibilitySection d r (Nat.div_le_self r 2) γ') ∧
      productHaarProbMeasure d (r / 2) (divisibilitySection d r (Nat.div_le_self r 2) γ') = 0 := by
  let hℓ : r / 2 ≤ r := Nat.div_le_self r 2
  have hpiece : ∀ m : ℕ,
      IsMeagre {γ : Fin (r / 2) → Matrix.specialOrthogonalGroup (Fin d) ℝ |
          ¬ Function.Bijective (harmonicShiftOp d r (joinTuple hℓ (γ, γ')) (m + 1))} ∧
        productHaarProbMeasure d (r / 2)
          {γ : Fin (r / 2) → Matrix.specialOrthogonalGroup (Fin d) ℝ |
            ¬ Function.Bijective (harmonicShiftOp d r (joinTuple hℓ (γ, γ')) (m + 1))} = 0 := by
    intro m
    let P := shiftGramPoly hd hℓ γ' (m + 1)
    have hset : {γ : Fin (r / 2) → Matrix.specialOrthogonalGroup (Fin d) ℝ |
          ¬ Function.Bijective (harmonicShiftOp d r (joinTuple hℓ (γ, γ')) (m + 1))} =
        {γ | soTupleEval P γ = 0} := by
      ext γ
      simp only [Set.mem_ofPred_eq]
      dsimp only [P]
      rw [soTupleEval_shiftGramPoly]
      exact (det_shiftGramMatrix_eq_zero_iff hd (joinTuple hℓ (γ, γ')) (m + 1)).symm
    have hP : ∃ γ : Fin (r / 2) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        soTupleEval P γ ≠ 0 := by
      refine ⟨fun _ ↦ γ' ⟨0, by omega⟩, ?_⟩
      rw [soTupleEval_shiftGramPoly]
      exact mt (det_shiftGramMatrix_eq_zero_iff hd _ (m + 1)).mp
        (not_not.mpr (bijective_harmonicShiftOp_of_const_half hr γ' (m + 1)))
    have hres := isMeagre_and_haar_null_soTupleEval_eq_zero hP
    rw [hset, productHaarProbMeasure_def]
    exact ⟨hres.2.1, hres.2.2⟩
  have hcov : divisibilitySection d r hℓ γ' =
      ⋃ m : ℕ, {γ : Fin (r / 2) → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        ¬ Function.Bijective (harmonicShiftOp d r (joinTuple hℓ (γ, γ')) (m + 1))} := by
    ext γ
    simp only [mem_divisibilitySection_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      isFractionallyDivisible_iff_exists_not_bijective_harmonicShiftOp hd hr]
    exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩,
      fun ⟨m, h⟩ ↦ ⟨m + 1, Nat.succ_pos m, h⟩⟩
  rw [hcov]
  exact ⟨isMeagre_iUnion fun m ↦ (hpiece m).1,
    measure_iUnion_null fun m ↦ (hpiece m).2⟩

private theorem ftop_le_half {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) : ftop d r ≤ r / 2 :=
  ftop_le_of_forall_isMeagre (Nat.div_le_self r 2) fun γ' ↦
    (isMeagre_and_null_divisibilitySection_half hd hr γ').1

private theorem fmeas_le_half {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) : fmeas d r ≤ r / 2 :=
  fmeas_le_of_forall_measure_zero (Nat.div_le_self r 2) fun γ' ↦
    (isMeagre_and_null_divisibilitySection_half hd hr γ').2

end HalfTupleBound

/-! ### 2. Planar Case ($d = 2$): Finiteness of $Z_n$ and Countability of $1$-Sections -/

section PlanarCountableBound

private lemma actSphere_so2Rotation_circleSphereHomeomorph (φ : ℝ) (α : AddCircle (2 * Real.pi)) :
    actSphere (so2Rotation φ) (TauCeti.circleSphereHomeomorph α) =
      TauCeti.circleSphereHomeomorph (α + (φ : AddCircle (2 * Real.pi))) := by
  induction α using QuotientAddGroup.induction_on with | H θ =>
  rw [← QuotientAddGroup.mk_add]
  apply Subtype.ext; apply WithLp.ofLp_injective 2
  ext i
  rw [coe_actSphere, toLinearIsometryEquiv_apply_ofLp, TauCeti.circleSphereHomeomorph_coe,
    TauCeti.circleSphereHomeomorph_coe, Fin.sum_univ_two]
  fin_cases i
  · simp [so2Rotation_apply_zero_zero, so2Rotation_apply_zero_one, Real.cos_add]
    ring
  · simp [so2Rotation_apply_one_zero, so2Rotation_apply_one_one, Real.sin_add]
    ring

private lemma actSphere_so2Rotation_inv_circleSphereHomeomorph (φ : ℝ)
    (α : AddCircle (2 * Real.pi)) :
    actSphere (so2Rotation φ)⁻¹ (TauCeti.circleSphereHomeomorph α) =
      TauCeti.circleSphereHomeomorph (α - (φ : AddCircle (2 * Real.pi))) := by
  rw [← so2Rotation_neg, actSphere_so2Rotation_circleSphereHomeomorph, sub_eq_add_neg,
    QuotientAddGroup.mk_neg]

private lemma rotActFun_so2Rotation_circularCosHarmonic (φ : ℝ) (n : ℕ) :
    rotActFun (so2Rotation φ) (MvPolynomial.circularCosHarmonic n) =
      (Real.cos ((n : ℝ) * φ)) • (MvPolynomial.circularCosHarmonic n :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) +
        (Real.sin ((n : ℝ) * φ)) • (MvPolynomial.circularSinHarmonic n :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) := by
  ext u
  obtain ⟨α, rfl⟩ := TauCeti.circleSphereHomeomorph.surjective u
  induction α using QuotientAddGroup.induction_on with | H θ =>
  rw [rotActFun_apply, actSphere_so2Rotation_inv_circleSphereHomeomorph, ← QuotientAddGroup.mk_sub]
  change (MvPolynomial.circularCosHarmonic n)
      (TauCeti.circleSphereHomeomorph ((θ - φ : ℝ) : AddCircle (2 * Real.pi))) =
    Real.cos ((n : ℝ) * φ) *
        (MvPolynomial.circularCosHarmonic n)
          (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) +
      Real.sin ((n : ℝ) * φ) *
        (MvPolynomial.circularSinHarmonic n)
          (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)))
  rw [MvPolynomial.circularCosHarmonic_circleSphereHomeomorph,
    MvPolynomial.circularCosHarmonic_circleSphereHomeomorph,
    MvPolynomial.circularSinHarmonic_circleSphereHomeomorph,
    show (n : ℝ) * (θ - φ) = (n : ℝ) * θ - (n : ℝ) * φ by ring, Real.cos_sub]
  ring

private lemma rotActFun_so2Rotation_circularSinHarmonic (φ : ℝ) (n : ℕ) :
    rotActFun (so2Rotation φ) (MvPolynomial.circularSinHarmonic n) =
      (-Real.sin ((n : ℝ) * φ)) • (MvPolynomial.circularCosHarmonic n :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) +
        (Real.cos ((n : ℝ) * φ)) • (MvPolynomial.circularSinHarmonic n :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) := by
  ext u
  obtain ⟨α, rfl⟩ := TauCeti.circleSphereHomeomorph.surjective u
  induction α using QuotientAddGroup.induction_on with | H θ =>
  rw [rotActFun_apply, actSphere_so2Rotation_inv_circleSphereHomeomorph, ← QuotientAddGroup.mk_sub]
  change (MvPolynomial.circularSinHarmonic n)
      (TauCeti.circleSphereHomeomorph ((θ - φ : ℝ) : AddCircle (2 * Real.pi))) =
    (-Real.sin ((n : ℝ) * φ)) *
        (MvPolynomial.circularCosHarmonic n)
          (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) +
      Real.cos ((n : ℝ) * φ) *
        (MvPolynomial.circularSinHarmonic n)
          (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)))
  rw [MvPolynomial.circularSinHarmonic_circleSphereHomeomorph,
    MvPolynomial.circularCosHarmonic_circleSphereHomeomorph,
    MvPolynomial.circularSinHarmonic_circleSphereHomeomorph,
    show (n : ℝ) * (θ - φ) = (n : ℝ) * θ - (n : ℝ) * φ by ring, Real.sin_sub]
  ring

private def cosHarmonicLp (n : ℕ) : sphericalHarmonicLp 2 n :=
  ⟨ContinuousMap.toLp 2 (sphereMeasure 2) ℝ (MvPolynomial.circularCosHarmonic n),
    mem_sphericalHarmonicLp_iff.mpr
      ⟨_, MvPolynomial.circularCosHarmonic_mem_sphericalHarmonicSubmodule n, rfl⟩⟩

private def sinHarmonicLp (n : ℕ) : sphericalHarmonicLp 2 n :=
  ⟨ContinuousMap.toLp 2 (sphereMeasure 2) ℝ (MvPolynomial.circularSinHarmonic n),
    mem_sphericalHarmonicLp_iff.mpr
      ⟨_, MvPolynomial.circularSinHarmonic_mem_sphericalHarmonicSubmodule n, rfl⟩⟩

private lemma rotActLp_so2Rotation_cosHarmonicLp (φ : ℝ) (n : ℕ) :
    rotActLp (so2Rotation φ) (cosHarmonicLp n : MeasureTheory.Lp ℝ 2 (sphereMeasure 2)) =
      ((Real.cos ((n : ℝ) * φ) • cosHarmonicLp n + Real.sin ((n : ℝ) * φ) • sinHarmonicLp n :
          sphericalHarmonicLp 2 n) : MeasureTheory.Lp ℝ 2 (sphereMeasure 2)) := by
  change rotActLp (so2Rotation φ)
      (ContinuousMap.toLp 2 (sphereMeasure 2) ℝ (MvPolynomial.circularCosHarmonic n)) =
    Real.cos ((n : ℝ) * φ) •
        ContinuousMap.toLp 2 (sphereMeasure 2) ℝ (MvPolynomial.circularCosHarmonic n) +
      Real.sin ((n : ℝ) * φ) •
        ContinuousMap.toLp 2 (sphereMeasure 2) ℝ (MvPolynomial.circularSinHarmonic n)
  rw [rotActLp_continuousMapToLp, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext x
  exact congrFun (rotActFun_so2Rotation_circularCosHarmonic φ n) x

private lemma rotActLp_so2Rotation_sinHarmonicLp (φ : ℝ) (n : ℕ) :
    rotActLp (so2Rotation φ) (sinHarmonicLp n : MeasureTheory.Lp ℝ 2 (sphereMeasure 2)) =
      (((-Real.sin ((n : ℝ) * φ)) • cosHarmonicLp n + Real.cos ((n : ℝ) * φ) • sinHarmonicLp n :
          sphericalHarmonicLp 2 n) : MeasureTheory.Lp ℝ 2 (sphereMeasure 2)) := by
  change rotActLp (so2Rotation φ)
      (ContinuousMap.toLp 2 (sphereMeasure 2) ℝ (MvPolynomial.circularSinHarmonic n)) =
    (-Real.sin ((n : ℝ) * φ)) •
        ContinuousMap.toLp 2 (sphereMeasure 2) ℝ (MvPolynomial.circularCosHarmonic n) +
      Real.cos ((n : ℝ) * φ) •
        ContinuousMap.toLp 2 (sphereMeasure 2) ℝ (MvPolynomial.circularSinHarmonic n)
  rw [rotActLp_continuousMapToLp, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext x
  exact congrFun (rotActFun_so2Rotation_circularSinHarmonic φ n) x

private lemma eq_linear_comb_cos_sin_harmonicLp {n : ℕ} (w : sphericalHarmonicLp 2 n) :
    ∃ u v : ℝ, w = u • cosHarmonicLp n + v • sinHarmonicLp n := by
  rcases mem_sphericalHarmonicLp_iff.mp w.2 with ⟨Y, hY, hYw⟩
  obtain ⟨u, v, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_fin_two_iff.mp hY
  refine ⟨u, v, Subtype.ext ?_⟩
  rw [← hYw]
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, cosHarmonicLp, sinHarmonicLp]
  rw [map_add, map_smul, map_smul]

private lemma eq_zero_of_cos_sin_comb {n : ℕ} (hn : 1 ≤ n) {u v : ℝ}
    (h : u • cosHarmonicLp n + v • sinHarmonicLp n = 0) :
    u = 0 ∧ v = 0 := by
  have hcont : u • MvPolynomial.circularCosHarmonic n + v • MvPolynomial.circularSinHarmonic n =
      0 := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure 2)
    rw [map_add, map_smul, map_smul, map_zero]
    exact congrArg Subtype.val h
  have h0 := congrArg
    (fun f : C(_, ℝ) ↦ f (TauCeti.circleSphereHomeomorph ((0 : ℝ) : AddCircle (2 * Real.pi))))
    hcont
  have hpi := congrArg
    (fun f : C(_, ℝ) ↦
      f (TauCeti.circleSphereHomeomorph ((Real.pi / (2 * (n : ℝ)) : ℝ) : AddCircle (2 * Real.pi))))
    hcont
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ContinuousMap.zero_apply, MvPolynomial.circularCosHarmonic_circleSphereHomeomorph,
    MvPolynomial.circularSinHarmonic_circleSphereHomeomorph, mul_zero, Real.cos_zero,
    Real.sin_zero, mul_one, add_zero] at h0 hpi
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (n : ℝ) * (Real.pi / (2 * (n : ℝ))) = Real.pi / 2 by field_simp [hnr],
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, mul_one] at hpi
  exact ⟨h0, hpi⟩

private lemma harmonicShiftOp_fin_two_eq {r n : ℕ} (hr : 2 ≤ r)
    (γ : Fin 1 → Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (γ' : Fin (r - 1) → Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (φ : ℝ) (hφ : so2Rotation φ = γ 0)
    (ψ : Fin (r - 1) → ℝ) (hψ : ∀ s, so2Rotation (ψ s) = γ' s)
    (u v : ℝ) :
    let h1 : 1 ≤ r := by omega
    let a : ℝ := ∑ s : Fin (r - 1), Real.cos ((n : ℝ) * ψ s)
    let b : ℝ := ∑ s : Fin (r - 1), Real.sin ((n : ℝ) * ψ s)
    let A : ℝ := Real.cos ((n : ℝ) * φ) + a
    let B : ℝ := Real.sin ((n : ℝ) * φ) + b
    harmonicShiftOp 2 r (joinTuple h1 (γ, γ')) n (u • cosHarmonicLp n + v • sinHarmonicLp n) =
      (A * u - B * v) • cosHarmonicLp n + (B * u + A * v) • sinHarmonicLp n := by
  have h1 : 1 ≤ r := by omega
  let Γ := joinTuple h1 (γ, γ')
  let idx0 : Fin r := ⟨0, h1⟩
  have hterm : ∀ (θ : ℝ),
      (⟨rotActLp (so2Rotation θ) ((u • cosHarmonicLp n + v • sinHarmonicLp n :
          sphericalHarmonicLp 2 n) : MeasureTheory.Lp ℝ 2 (sphereMeasure 2)),
          rotActLp_mem_sphericalHarmonicLp (so2Rotation θ)
            (u • cosHarmonicLp n + v • sinHarmonicLp n).2⟩ : sphericalHarmonicLp 2 n) =
        (Real.cos ((n : ℝ) * θ) * u - Real.sin ((n : ℝ) * θ) * v) • cosHarmonicLp n +
          (Real.sin ((n : ℝ) * θ) * u + Real.cos ((n : ℝ) * θ) * v) • sinHarmonicLp n := fun θ ↦ by
    apply Subtype.ext
    dsimp only
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      map_add, map_smul, map_smul, rotActLp_so2Rotation_cosHarmonicLp,
      rotActLp_so2Rotation_sinHarmonicLp]
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
    module
  apply Subtype.ext
  rw [coe_harmonicShiftOp]
  change (∑ s : Fin r, rotActLp (Γ s)
      ((u • cosHarmonicLp n + v • sinHarmonicLp n : sphericalHarmonicLp 2 n) :
        MeasureTheory.Lp ℝ 2 (sphereMeasure 2))) = _
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)]
  have hhead : Γ idx0 = so2Rotation φ := by
    dsimp only [Γ, idx0]
    rw [joinTuple_apply_of_lt h1 γ γ' Nat.zero_lt_one]
    exact hφ.symm
  have htail_eq : ∑ s ∈ Finset.univ.erase idx0,
        rotActLp (Γ s) ((u • cosHarmonicLp n + v • sinHarmonicLp n :
          sphericalHarmonicLp 2 n) : MeasureTheory.Lp ℝ 2 (sphereMeasure 2)) =
      ∑ k : Fin (r - 1),
        rotActLp (so2Rotation (ψ k)) ((u • cosHarmonicLp n + v • sinHarmonicLp n :
          sphericalHarmonicLp 2 n) : MeasureTheory.Lp ℝ 2 (sphereMeasure 2)) := by
    refine Finset.sum_bij (fun s _ ↦ (⟨s.val - 1, by omega⟩ : Fin (r - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        have ha0 : a ≠ idx0 := (Finset.mem_erase.mp ha).1
        have hb0 : b ≠ idx0 := (Finset.mem_erase.mp hb).1
        have ha1 : 1 ≤ a.val := Nat.pos_of_ne_zero fun h0 ↦ ha0 (Fin.ext h0)
        have hb1 : 1 ≤ b.val := Nat.pos_of_ne_zero fun h0 ↦ hb0 (Fin.ext h0)
        ext
        have hv : a.val - 1 = b.val - 1 := congrArg Fin.val h
        omega)
      (fun k _ ↦ ⟨⟨k.val + 1, by omega⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; simp [idx0] at this, Finset.mem_univ _⟩,
        Fin.ext (by simp)⟩)
      (fun s hs ↦ by
        have hs0 : s ≠ idx0 := (Finset.mem_erase.mp hs).1
        have hs1 : 1 ≤ s.val := Nat.pos_of_ne_zero fun h0 ↦ hs0 (Fin.ext h0)
        dsimp [Γ]
        rw [joinTuple_apply_of_le h1 γ γ' hs1, hψ])
  rw [hhead, htail_eq]
  have hrot (θ : ℝ) :
      rotActLp (so2Rotation θ) ((u • cosHarmonicLp n + v • sinHarmonicLp n :
          sphericalHarmonicLp 2 n) : MeasureTheory.Lp ℝ 2 (sphereMeasure 2)) =
        ((Real.cos ((n : ℝ) * θ) * u - Real.sin ((n : ℝ) * θ) * v) • cosHarmonicLp n +
          (Real.sin ((n : ℝ) * θ) * u + Real.cos ((n : ℝ) * θ) * v) • sinHarmonicLp n :
            sphericalHarmonicLp 2 n) :=
    congrArg Subtype.val (hterm θ)
  rw [hrot φ]
  simp_rw [hrot]
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Finset.sum_add_distrib,
    ← Finset.sum_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  congr 1
  · congr 1
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  · congr 1
    simp only [← Finset.sum_mul]
    ring

private lemma so2Rotation_eq_of_coe_angle_eq {θ₁ θ₂ : ℝ}
    (h : (θ₁ : Real.Angle) = (θ₂ : Real.Angle)) :
    so2Rotation θ₁ = so2Rotation θ₂ := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have heq : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by linarith
  rw [heq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- **Planar finite-$Z_n$ property**: for `2 ≤ r`, `1 ≤ n`, and any fixed $(r - 1)$-tuple
`γ' : Fin (r - 1) → SO(2)`, the set of rotations `γ : Fin 1 → SO(2)` making `harmonicShiftOp`
non-invertible on $\mathcal{H}_n$ is finite (in fact of cardinality at most $n$). -/
theorem finite_not_bijective_harmonicShiftOp_fin_two {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (γ' : Fin (r - 1) → Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    {γ : Fin 1 → Matrix.specialOrthogonalGroup (Fin 2) ℝ |
      ¬ Function.Bijective (harmonicShiftOp 2 r
        (joinTuple (by omega : 1 ≤ r) (γ, γ')) n)}.Finite := by
  let h1 : 1 ≤ r := by omega
  let S : Set (Fin 1 → Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
    {γ | ¬ Function.Bijective (harmonicShiftOp 2 r (joinTuple h1 (γ, γ')) n)}
  rcases S.eq_empty_or_nonempty with hS | ⟨γ₀, hγ₀⟩
  · change S.Finite; rw [hS]; exact Set.finite_empty
  have hψ : ∀ s : Fin (r - 1), ∃ ψs : ℝ, so2Rotation ψs = γ' s := fun s ↦
    so2Rotation_surjective (γ' s)
  choose ψ hψ using hψ
  let a : ℝ := ∑ s : Fin (r - 1), Real.cos ((n : ℝ) * ψ s)
  let b : ℝ := ∑ s : Fin (r - 1), Real.sin ((n : ℝ) * ψ s)
  have hcos_sin : ∀ γ ∈ S, ∀ φ : ℝ, so2Rotation φ = γ 0 →
      Real.cos ((n : ℝ) * φ) = -a ∧ Real.sin ((n : ℝ) * φ) = -b := by
    intro γ hγ φ hφ
    let A : ℝ := Real.cos ((n : ℝ) * φ) + a
    let B : ℝ := Real.sin ((n : ℝ) * φ) + b
    have hAB0 : A = 0 ∧ B = 0 := by
      by_contra hne
      have hsq_pos : A ^ 2 + B ^ 2 ≠ 0 := fun h0 ↦ hne <| by
        have hA2 : A ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg B]) (sq_nonneg A)
        have hB2 : B ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg A]) (sq_nonneg B)
        exact ⟨sq_eq_zero_iff.mp hA2, sq_eq_zero_iff.mp hB2⟩
      apply hγ
      have hinj : Function.Injective (harmonicShiftOp 2 r (joinTuple h1 (γ, γ')) n) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro w hw
        obtain ⟨u, v, rfl⟩ := eq_linear_comb_cos_sin_harmonicLp w
        have hL := LinearMap.mem_ker.mp hw
        rw [harmonicShiftOp_fin_two_eq hr γ γ' φ hφ ψ hψ u v] at hL
        obtain ⟨h1eq, h2eq⟩ := eq_zero_of_cos_sin_comb hn hL
        have hu0 : u = 0 := by
          have hlin : (A ^ 2 + B ^ 2) * u = 0 := by linear_combination A * h1eq + B * h2eq
          exact (mul_eq_zero.mp hlin).resolve_left hsq_pos
        have hv0 : v = 0 := by
          have hlin : (A ^ 2 + B ^ 2) * v = 0 := by linear_combination -B * h1eq + A * h2eq
          exact (mul_eq_zero.mp hlin).resolve_left hsq_pos
        simp [hu0, hv0]
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    exact ⟨eq_neg_of_add_eq_zero_left hAB0.1, eq_neg_of_add_eq_zero_left hAB0.2⟩
  obtain ⟨φ₀, hφ₀⟩ := so2Rotation_surjective (γ₀ 0)
  obtain ⟨hcos₀, hsin₀⟩ := hcos_sin γ₀ hγ₀ φ₀ hφ₀
  refine (Set.finite_range fun k : Fin n ↦
      (fun _ : Fin 1 ↦ so2Rotation (φ₀ + ((k : ℕ) : ℝ) * (2 * Real.pi / (n : ℝ))))).subset ?_
  intro γ hγ
  obtain ⟨φ, hφ⟩ := so2Rotation_surjective (γ 0)
  obtain ⟨hcos, hsin⟩ := hcos_sin γ hγ φ hφ
  have hang : (((n : ℝ) * φ : ℝ) : Real.Angle) = (((n : ℝ) * φ₀ : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj (hcos.trans hcos₀.symm) (hsin.trans hsin₀.symm)
  rw [Real.Angle.natCast_mul_eq_nsmul, Real.Angle.natCast_mul_eq_nsmul] at hang
  obtain ⟨k, hk⟩ := (Real.Angle.nsmul_eq_iff (Nat.ne_of_gt hn)).mp hang
  refine ⟨k, funext fun i ↦ ?_⟩
  rw [Fin.eq_zero i, ← hφ]
  have hcoe : ((φ : ℝ) : Real.Angle) =
      ((φ₀ + ((k : ℕ) : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : Real.Angle) := by
    rw [hk, Real.Angle.coe_add, ← Real.Angle.natCast_mul_eq_nsmul]
  exact (so2Rotation_eq_of_coe_angle_eq hcoe).symm

/-- **Planar section countability**: for `2 ≤ r` and any fixed $(r - 1)$-tuple
`γ' : Fin (r - 1) → SO(2)`, the $1$-section $\mathcal{D}_{2,r}(\gamma')$ is countable in
$\mathrm{SO}(2)^1$. -/
theorem countable_divisibilitySection_fin_two {r : ℕ} (hr : 2 ≤ r)
    (γ' : Fin (r - 1) → Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (divisibilitySection 2 r (by omega : 1 ≤ r) γ').Countable := by
  let h1 : 1 ≤ r := by omega
  have hcov : divisibilitySection 2 r h1 γ' =
      ⋃ m : ℕ, {γ : Fin 1 → Matrix.specialOrthogonalGroup (Fin 2) ℝ |
        ¬ Function.Bijective (harmonicShiftOp 2 r (joinTuple h1 (γ, γ')) (m + 1))} := by
    ext γ
    simp only [mem_divisibilitySection_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      isFractionallyDivisible_iff_exists_not_bijective_harmonicShiftOp (by decide : 2 ≤ 2) hr]
    exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩,
      fun ⟨m, h⟩ ↦ ⟨m + 1, Nat.succ_pos m, h⟩⟩
  rw [hcov]
  exact Set.countable_iUnion fun m ↦
    (finite_not_bijective_harmonicShiftOp_fin_two hr (Nat.succ_pos m) γ').countable

private lemma isMeagre_of_countable_soProd {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ)
    {S : Set (Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)} (hS : S.Countable) :
    IsMeagre S := by
  have : PerfectSpace (Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
    perfectSpace_soProd hd hℓ
  have hsing : ∀ γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ, IsMeagre ({γ} : Set _) :=
    fun γ ↦ by
      refine (isNowhereDense_iff_forall_notMem_nhds.mpr fun x hx hnhds ↦ ?_).isMeagre
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [closure_singleton] at hnhds
      obtain ⟨z, hz, hzx⟩ := preperfect_iff_nhds.mp PerfectSpace.univ_preperfect x
        (Set.mem_univ x) {x} hnhds
      exact hzx hz.1
  rw [← Set.biUnion_of_singleton S]
  exact isMeagre_biUnion hS fun γ _ ↦ hsing γ

/-- **Planar $1$-section bound**: for every `2 ≤ r` and fixed tail `γ' : Fin (r - 1) → SO(2)`, the
$1$-section $\mathcal{D}_{2,r}(\gamma')$ is both meagre and Haar null in $\mathrm{SO}(2)^1$. -/
theorem isMeagre_and_null_divisibilitySection_fin_two {r : ℕ} (hr : 2 ≤ r)
    (γ' : Fin (r - 1) → Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    IsMeagre (divisibilitySection 2 r (by omega : 1 ≤ r) γ') ∧
      productHaarProbMeasure 2 1 (divisibilitySection 2 r (by omega : 1 ≤ r) γ') = 0 := by
  have hcnt := countable_divisibilitySection_fin_two hr γ'
  have : NullSingletonClass (productHaarProbMeasure 2 1) :=
    nullSingletonClass_productHaarProbMeasure (by decide : 2 ≤ 2) le_rfl
  exact ⟨isMeagre_of_countable_soProd (by decide : 2 ≤ 2) le_rfl hcnt, hcnt.measure_zero _⟩

end PlanarCountableBound

/-! ### 3. Theorem 1.2 and Corollary 1.1 -/

section MainTheorems

/-- Topological genericity threshold upper bound: for all integers `2 ≤ d` and `2 ≤ r`,
$f^{\mathrm{top}}(d, r) \le \ell$, where $\ell = 1$ if $d = 2$ and $\ell = \lfloor r/2 \rfloor$ if
$d \ge 3$. -/
theorem ftop_le {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    ftop d r ≤ if d = 2 then 1 else r / 2 := by
  split_ifs with h2
  · subst h2
    exact ftop_le_of_forall_isMeagre (by omega : 1 ≤ r) fun γ' ↦
      (isMeagre_and_null_divisibilitySection_fin_two hr γ').1
  · exact ftop_le_half hd hr

/-- Haar-measure genericity threshold upper bound: for all integers `2 ≤ d` and `2 ≤ r`,
$f^{\mathrm{Haar}}(d, r) \le \ell$, where $\ell = 1$ if $d = 2$ and $\ell = \lfloor r/2 \rfloor$ if
$d \ge 3$. -/
theorem fmeas_le {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    fmeas d r ≤ if d = 2 then 1 else r / 2 := by
  split_ifs with h2
  · subst h2
    exact fmeas_le_of_forall_measure_zero (by omega : 1 ≤ r) fun γ' ↦
      (isMeagre_and_null_divisibilitySection_fin_two hr γ').2
  · exact fmeas_le_half hd hr

/-- Baire meagerness of $\mathcal{D}_{d,r}$: for every `2 ≤ d` and `2 ≤ r`, the set of
fractionally dividing $r$-tuples is meagre in $\mathrm{SO}(d)^r$. -/
theorem isMeagre_isFractionallyDivisible {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    IsMeagre {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
      IsFractionallyDivisible d r γ} := by
  let hℓ : r / 2 ≤ r := Nat.div_le_self r 2
  let γ₃ : Fin (r - r) → Matrix.specialOrthogonalGroup (Fin d) ℝ :=
    fun i ↦ absurd i.isLt (by omega)
  have hsec := isMeagre_divisibilitySection_mono hd hr hℓ le_rfl
    (fun γ' ↦ (isMeagre_and_null_divisibilitySection_half hd hr γ').1) γ₃
  have heq : divisibilitySection d r le_rfl γ₃ =
      {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        IsFractionallyDivisible d r γ} := by
    ext γ
    have hj : joinTuple (le_refl r) (γ, γ₃) = γ :=
      funext fun i ↦ joinTuple_apply_of_lt le_rfl γ γ₃ i.isLt
    simp [hj]
  rwa [← heq]

/-- Haar nullity of $\mathcal{D}_{d,r}$: for every `2 ≤ d` and `2 ≤ r`, the set of fractionally
dividing $r$-tuples has product Haar probability measure zero in $\mathrm{SO}(d)^r$. -/
theorem measure_isFractionallyDivisible_eq_zero {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    productHaarProbMeasure d r
      {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        IsFractionallyDivisible d r γ} = 0 := by
  let hℓ : r / 2 ≤ r := Nat.div_le_self r 2
  let γ₃ : Fin (r - r) → Matrix.specialOrthogonalGroup (Fin d) ℝ :=
    fun i ↦ absurd i.isLt (by omega)
  have hsec := measure_divisibilitySection_zero_mono hd hr hℓ le_rfl
    (fun γ' ↦ (isMeagre_and_null_divisibilitySection_half hd hr γ').2) γ₃
  have heq : divisibilitySection d r le_rfl γ₃ =
      {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        IsFractionallyDivisible d r γ} := by
    ext γ
    have hj : joinTuple (le_refl r) (γ, γ₃) = γ :=
      funext fun i ↦ joinTuple_apply_of_lt le_rfl γ γ₃ i.isLt
    simp [hj]
  rwa [← heq]

/-- Combined Baire meagerness and Haar nullity: for every `2 ≤ d` and `2 ≤ r`,
$\mathcal{D}_{d,r}$ is both meagre and Haar null in $\mathrm{SO}(d)^r$. -/
theorem isMeagre_and_null_isFractionallyDivisible {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    IsMeagre {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        IsFractionallyDivisible d r γ} ∧
      productHaarProbMeasure d r
        {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
          IsFractionallyDivisible d r γ} = 0 :=
  ⟨isMeagre_isFractionallyDivisible hd hr, measure_isFractionallyDivisible_eq_zero hd hr⟩

end MainTheorems

end Papers.arxiv_2501_13522

end
