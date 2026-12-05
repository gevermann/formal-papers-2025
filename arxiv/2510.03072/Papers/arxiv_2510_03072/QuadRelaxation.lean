module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. Van Parys,
   "Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
   arXiv:2510.03072, https://arxiv.org/abs/2510.03072v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens and Bart P. G. Van Parys,
"Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
arXiv:2510.03072 (v1), https://arxiv.org/abs/2510.03072v1.
Original paper copyright (c) 2025 Martijn Gösgens, Bart P. G. Van Parys, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2510_03072/README.md for full attribution details.
-/
public import Papers.arxiv_2510_03072.UpperBounds
import Mathlib.Analysis.Matrix.PosDef

/-!
# Second-Order Cone / Quadratic-Recursion Relaxation `u_N^𝕃`

Second-order cone / quadratic-recursion relaxation `u_N^𝕃(σ)` via quadratic-recursion subsolutions
`y_{k+1} ≥ y_k + y_k^2`, explicit Schur-complement feasibility in the SDP performance program,
worst-case suboptimality bound `suboptimality_le_of_quadRecSubsol`, dominance `u_N^𝕊(σ) ≤ u_N^𝕃(σ)`,
and noiseless evaluation `u_N^𝕃(0) = 1`.

## Main declarations

- `Papers.arxiv_2510_03072.IsQuadRecSubsol`,
  `Papers.arxiv_2510_03072.quadRecSubsol_nonempty`,
  `Papers.arxiv_2510_03072.quadRecFactor`,
  `Papers.arxiv_2510_03072.quadRecAlpha`,
  `Papers.arxiv_2510_03072.uLBound`,
  `Papers.arxiv_2510_03072.one_le_quadRecRatio`,
  `Papers.arxiv_2510_03072.one_le_quadRecFactor`,
  `Papers.arxiv_2510_03072.uLBound_le_quadRecFactor`,
  `Papers.arxiv_2510_03072.sdpPerfEstimate_quadRecAlpha_le`,
  `Papers.arxiv_2510_03072.suboptimality_le_of_quadRecSubsol`,
  `Papers.arxiv_2510_03072.uSBound_le_uLBound`,
  `Papers.arxiv_2510_03072.uLBound_zero_eq_one`.

## Source correspondence

Read against `nonsmooth.tex` (`arXiv:2510.03072v1`):
- Section 2.1.

## Formalization Notes

None in this module; see `Papers/arxiv_2510_03072/QuadRecursion.lean` for errata in the
quadratic-recursion appendix.
-/

@[expose] public section

open Set BigOperators Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2510_03072

/-! ### 1. Second-order cone / quadratic-recursion relaxation `u_N^𝕃(σ)` -/

/-- Feasibility predicate for positive quadratic-recursion subsolutions `y : Fin (N + 1) → ℝ`:
`0 < y_0` and `y_k + y_k^2 ≤ y_{k+1}` for all `k ∈ Fin N`. -/
def IsQuadRecSubsol {N : ℕ} (y : Fin (N + 1) → ℝ) : Prop :=
  0 < y 0 ∧ ∀ k : Fin N, y k.castSucc + y k.castSucc ^ 2 ≤ y k.succ

/-- Definitional unfolding of `IsQuadRecSubsol`. -/
theorem isQuadRecSubsol_def {N : ℕ} (y : Fin (N + 1) → ℝ) :
    IsQuadRecSubsol y =
      (0 < y 0 ∧ ∀ k : Fin N, y k.castSucc + y k.castSucc ^ 2 ≤ y k.succ) := rfl

@[simp, grind =]
theorem isQuadRecSubsol_iff {N : ℕ} {y : Fin (N + 1) → ℝ} :
    IsQuadRecSubsol y ↔
      0 < y 0 ∧ ∀ k : Fin N, y k.castSucc + y k.castSucc ^ 2 ≤ y k.succ := Iff.rfl

/-- Every coordinate of a quadratic-recursion subsolution is strictly positive. -/
theorem IsQuadRecSubsol.pos {N : ℕ} {y : Fin (N + 1) → ℝ} (hy : IsQuadRecSubsol y) :
    ∀ k : Fin (N + 1), 0 < y k :=
  Fin.induction hy.1 fun k ih ↦ by linarith [hy.2 k, sq_nonneg (y k.castSucc)]

/-- Every quadratic-recursion subsolution is nondecreasing. -/
theorem IsQuadRecSubsol.mono {N : ℕ} {y : Fin (N + 1) → ℝ} (hy : IsQuadRecSubsol y) :
    Monotone y := by
  intro i j hij
  have hstep : ∀ d a : ℕ, (ha : a + d < N + 1) → y ⟨a, by omega⟩ ≤ y ⟨a + d, ha⟩ := by
    intro d; induction d with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro a ha
      refine (ih a (by omega)).trans ?_
      have hk := hy.2 ⟨a + r, by omega⟩
      have hsq : 0 ≤ y ⟨a + r, by omega⟩ ^ 2 := sq_nonneg _
      change y ⟨a + r, by omega⟩ + y ⟨a + r, by omega⟩ ^ 2 ≤ y ⟨a + (r + 1), ha⟩ at hk
      linarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i.val ≤ j.val from hij)
  have hj_eq : j = ⟨i.val + d, hd ▸ j.isLt⟩ := Fin.ext hd
  rw [hj_eq]; exact hstep d i.val (hd ▸ j.isLt)

/-- Nonemptiness of the set of quadratic-recursion subsolutions `{y | IsQuadRecSubsol y}`. -/
theorem quadRecSubsol_nonempty (N : ℕ) : {y : Fin (N + 1) → ℝ | IsQuadRecSubsol y}.Nonempty := by
  refine ⟨fun k ↦ (2 : ℝ) ^ (2 ^ k.val) / 2, by positivity, fun k ↦ ?_⟩
  simp only [Fin.val_succ, Fin.val_castSucc]
  set u : ℝ := (2 : ℝ) ^ (2 ^ k.val)
  have h1 : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
  have hu_ge : 2 ≤ u := by
    dsimp [u]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (2 ^ k.val) := pow_le_pow_right₀ (by norm_num) h1
  have hpow : (2 : ℝ) ^ (2 ^ (k.val + 1)) = u ^ 2 := by
    dsimp [u]; rw [← pow_mul, Nat.pow_succ]
  change u / 2 + (u / 2) ^ 2 ≤ (2 : ℝ) ^ (2 ^ (k.val + 1)) / 2
  rw [hpow]
  have hdiff : u / 2 + u ^ 2 / 4 ≤ u ^ 2 / 2 := by
    nlinarith
  linarith [show (u / 2) ^ 2 = u ^ 2 / 4 by ring]

/-- Normalized performance factor `√((σ^2 + ∑_{k=0}^N y_k) / ((N + 1) y_0))` associated to a
quadratic-recursion subsolution `y`. -/
noncomputable def quadRecFactor {N : ℕ} (y : Fin (N + 1) → ℝ) (σ : ℝ) : ℝ :=
  Real.sqrt ((σ ^ 2 + ∑ k : Fin (N + 1), y k) / ((N + 1 : ℝ) * y 0))

/-- Definitional unfolding of `quadRecFactor`. -/
theorem quadRecFactor_def {N : ℕ} (y : Fin (N + 1) → ℝ) (σ : ℝ) :
    quadRecFactor y σ =
      Real.sqrt ((σ ^ 2 + ∑ k : Fin (N + 1), y k) / ((N + 1 : ℝ) * y 0)) := rfl

/-- Conic combination profile
`α_k = (R (N - k) / (L √(N + 1)^3)) * (y_k / (y_0 * quadRecFactor y σ))` induced by a
quadratic-recursion subsolution `y`. -/
noncomputable def quadRecAlpha (R L : ℝ) {N : ℕ} (y : Fin (N + 1) → ℝ) (σ : ℝ) (k : Fin N) : ℝ :=
  (R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3)) *
    (y k.castSucc / (y 0 * quadRecFactor y σ))

/-- Definitional unfolding of `quadRecAlpha`. -/
theorem quadRecAlpha_def (R L : ℝ) {N : ℕ} (y : Fin (N + 1) → ℝ) (σ : ℝ) (k : Fin N) :
    quadRecAlpha R L y σ k =
      (R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3)) *
        (y k.castSucc / (y 0 * quadRecFactor y σ)) := rfl

@[simp, grind =]
theorem quadRecAlpha_apply (R L : ℝ) {N : ℕ} (y : Fin (N + 1) → ℝ) (σ : ℝ) (k : Fin N) :
    quadRecAlpha R L y σ k =
      (R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3)) *
        (y k.castSucc / (y 0 * quadRecFactor y σ)) := rfl

/-- Second-order cone / quadratic-recursion performance bound
`u_N^𝕃(σ) = √(inf_{IsQuadRecSubsol y} (σ^2 + ∑_{k=0}^N y_k) / ((N + 1) y_0))`. -/
noncomputable def uLBound (N : ℕ) (σ : ℝ) : ℝ :=
  Real.sqrt (sInf ((fun y : Fin (N + 1) → ℝ ↦
    (σ ^ 2 + ∑ k : Fin (N + 1), y k) / ((N + 1 : ℝ) * y 0)) '' {y | IsQuadRecSubsol y}))

/-- Definitional unfolding of `uLBound`. -/
theorem uLBound_def (N : ℕ) (σ : ℝ) :
    uLBound N σ =
      Real.sqrt (sInf ((fun y : Fin (N + 1) → ℝ ↦
        (σ ^ 2 + ∑ k : Fin (N + 1), y k) / ((N + 1 : ℝ) * y 0)) ''
          {y | IsQuadRecSubsol y})) := rfl

/-- Lower bound `1 ≤ (σ^2 + ∑_{k=0}^N y_k) / ((N + 1) y_0)` for any `IsQuadRecSubsol y`. -/
theorem one_le_quadRecRatio {N : ℕ} {y : Fin (N + 1) → ℝ} (hy : IsQuadRecSubsol y)
    (σ : ℝ) :
    1 ≤ (σ ^ 2 + ∑ k : Fin (N + 1), y k) / ((N + 1 : ℝ) * y 0) := by
  have hy0 : 0 < y 0 := hy.1
  rw [one_le_div (by positivity)]
  have hsum : (N + 1 : ℝ) * y 0 ≤ ∑ k : Fin (N + 1), y k := by
    have hle : ∑ _k : Fin (N + 1), y 0 ≤ ∑ k : Fin (N + 1), y k :=
      Finset.sum_le_sum fun k _ ↦ hy.mono (Fin.zero_le k)
    simpa using hle
  linarith [sq_nonneg σ]

/-- Every quadratic-recursion subsolution satisfies `1 ≤ quadRecFactor y σ`. -/
theorem one_le_quadRecFactor {N : ℕ} {y : Fin (N + 1) → ℝ} (hy : IsQuadRecSubsol y) (σ : ℝ) :
    1 ≤ quadRecFactor y σ := by
  rw [quadRecFactor_def, Real.le_sqrt zero_le_one (zero_le_one.trans (one_le_quadRecRatio hy σ)),
    one_pow]
  exact one_le_quadRecRatio hy σ

/-- Every quadratic-recursion subsolution gives an upper bound `uLBound N σ ≤ quadRecFactor y σ`. -/
theorem uLBound_le_quadRecFactor {N : ℕ} {y : Fin (N + 1) → ℝ} (hy : IsQuadRecSubsol y)
    (σ : ℝ) : uLBound N σ ≤ quadRecFactor y σ := by
  rw [uLBound_def, quadRecFactor_def]
  exact Real.sqrt_le_sqrt (csInf_le ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact one_le_quadRecRatio hz σ⟩
    ⟨y, hy, rfl⟩)

private lemma posSemidef_of_quadRecSubsol {N : ℕ} {y : Fin (N + 1) → ℝ} (hy : IsQuadRecSubsol y)
    {τ : ℝ} (hτ : 0 < τ) :
    let β : Fin N → ℝ := fun j ↦ 2 * (N - j.val : ℝ) * τ * y j.castSucc
    let νStar : ℝ := 1 / (4 * (N + 1 : ℝ) ^ 2 * τ * y 0)
    let ν : Fin (N + 1) → ℝ := fun k ↦ τ * y k
    (∀ j : Fin N, 0 ≤ β j) ∧ (τ, νStar, ν) ∈ sdpFeasibleSet N β := by
  intro β νStar ν
  have hy0 : 0 < y 0 := hy.1
  have hy_pos : ∀ k : Fin (N + 1), 0 < y k := hy.pos
  refine ⟨fun j ↦ ?_, hτ.le, by positivity, fun k ↦ mul_nonneg hτ.le (hy_pos k).le, ?_⟩
  · dsimp [β]
    have hd : 0 ≤ (N - j.val : ℝ) := sub_nonneg.mpr (by exact_mod_cast j.isLt.le)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd) hτ.le) (hy_pos j.castSucc).le
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_upperLambdaMatrix _ _ _ _, fun w ↦ ?_⟩
    rw [dotProduct_upperLambdaMatrix_mulVec]
    set wStar : ℝ := w (Sum.inl (Sum.inl ()))
    set wg : Fin (N + 1) → ℝ := fun k ↦ w (Sum.inl (Sum.inr k))
    set we : Fin N → ℝ := fun j ↦ w (Sum.inr j)
    have hβ_div : ∀ j : Fin N, β j / (N - j.val : ℝ) = 2 * τ * y j.castSucc := fun j ↦ by
      dsimp [β]
      have hd : (N - j.val : ℝ) ≠ 0 := by
        linarith [show (j.val : ℝ) < (N : ℝ) by exact_mod_cast j.isLt]
      field_simp [hd]
    simp_rw [hβ_div]
    have htel_y : ∀ k : Fin (N + 1),
        y k = y 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          (y j.succ - y j.castSucc) := by
      refine Fin.induction (by simp) fun k ih ↦ ?_
      have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.val < k.succ.val) =
          insert k (Finset.univ.filter (fun j : Fin N ↦ j.val < k.castSucc.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Fin.val_castSucc, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp)]; linarith
    have hquad_wg :
        (∑ k : Fin (N + 1), (τ * y k) * wg k ^ 2) +
          (∑ k : Fin (N + 1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
              (2 * τ * y j.castSucc) * (wg k * wg j.castSucc)) =
        τ * y 0 * (∑ k : Fin (N + 1), wg k) ^ 2 +
          τ * ∑ j : Fin N, (y j.succ - y j.castSucc) *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) ^ 2 := by
      have hpair : ∀ i k : Fin (N + 1),
          (if i.val ≤ k.val then y i else y k) * (wg i * wg k) =
          (if i = k then y i * wg i ^ 2 else 0) +
          (if i.val < k.val then y i * (wg k * wg i) else 0) +
          (if k.val < i.val then y k * (wg i * wg k) else 0) := fun i k ↦ by
        rcases lt_trichotomy i.val k.val with hlt | heq | hgt
        · have hik : i ≠ k := Fin.ne_of_val_ne hlt.ne
          have hng : ¬ k.val < i.val := not_lt_of_gt hlt
          simp only [hlt.le, ↓reduceIte, hik, hlt, hng, zero_add, add_zero]; ring
        · have hik : i = k := Fin.ext heq; subst hik; simp [sq]
        · have hik : i ≠ k := Fin.ne_of_val_ne hgt.ne'
          have hnl : ¬ i.val < k.val := not_lt_of_gt hgt
          have hnle : ¬ i.val ≤ k.val := not_le_of_gt hgt
          simp only [hnle, ↓reduceIte, hik, hnl, hgt, zero_add]
      have hlhs :
          (∑ k : Fin (N + 1), (τ * y k) * wg k ^ 2) +
            (∑ k : Fin (N + 1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
                (2 * τ * y j.castSucc) * (wg k * wg j.castSucc)) =
          τ * ∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
            (if i.val ≤ k.val then y i else y k) * (wg i * wg k) := by
        symm
        calc τ * ∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
                (if i.val ≤ k.val then y i else y k) * (wg i * wg k)
            = τ * ∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
                ((if i = k then y i * wg i ^ 2 else 0) +
                (if i.val < k.val then y i * (wg k * wg i) else 0) +
                (if k.val < i.val then y k * (wg i * wg k) else 0)) := by
              congr 1
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ hpair i k
          _ = τ * (∑ i : Fin (N + 1), ∑ k : Fin (N + 1), if i = k then y i * wg i ^ 2 else 0) +
                τ * ((∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
                    if i.val < k.val then y i * (wg k * wg i) else 0) +
                  (∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
                    if k.val < i.val then y k * (wg i * wg k) else 0)) := by
              simp only [Finset.sum_add_distrib, mul_add]; ring
          _ = (∑ k : Fin (N + 1), (τ * y k) * wg k ^ 2) +
                (∑ k : Fin (N + 1),
                  ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
                    (2 * τ * y j.castSucc) * (wg k * wg j.castSucc)) := by
              congr 1
              · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by ring
              · rw [Finset.sum_comm (f := fun i k ↦
                  if i.val < k.val then y i * (wg k * wg i) else 0),
                  ← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                have hbij :
                    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
                        (2 * τ * y j.castSucc) * (wg k * wg j.castSucc)) =
                    ∑ i : Fin (N + 1),
                      if i.val < k.val then (2 * τ * y i) * (wg k * wg i) else 0 := by
                  rw [← Finset.sum_filter]
                  refine Finset.sum_bij (fun j _ ↦ j.castSucc) ?_
                    (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) ?_ (fun _ _ ↦ rfl)
                  · intro j hj
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
                  · intro i hi
                    have hik := (Finset.mem_filter.mp hi).2
                    exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩,
                      Fin.ext rfl⟩
                rw [hbij]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                split_ifs <;> ring
      rw [hlhs]
      have hrhs :
          y 0 * (∑ k : Fin (N + 1), wg k) ^ 2 +
            (∑ j : Fin N, (y j.succ - y j.castSucc) *
              (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) ^ 2) =
          ∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
            (if i.val ≤ k.val then y i else y k) * (wg i * wg k) := by
        have hsq_all : y 0 * (∑ k : Fin (N + 1), wg k) ^ 2 =
            ∑ i : Fin (N + 1), ∑ k : Fin (N + 1), y 0 * (wg i * wg k) := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
        have hsq_tail : ∀ j : Fin N,
            (y j.succ - y j.castSucc) *
              (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) ^ 2 =
            ∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
              (if j.val < i.val ∧ j.val < k.val then y j.succ - y j.castSucc else 0) *
                (wg i * wg k) := fun j ↦ by
          rw [sq, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hi : j.val < i.val <;> by_cases hk : j.val < k.val <;> simp [hi, hk, mul_comm]
        rw [hsq_all]
        simp_rw [hsq_tail]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [← Finset.sum_mul, ← add_mul]
        congr 1
        by_cases hik : i.val ≤ k.val
        · simp only [hik, ↓reduceIte]
          have hfilt : (∑ j : Fin N,
              if j.val < i.val ∧ j.val < k.val then y j.succ - y j.castSucc else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val),
                (y j.succ - y j.castSucc) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have : (j.val < i.val ∧ j.val < k.val) ↔ j.val < i.val :=
              ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.lt_of_lt_of_le h hik⟩⟩
            simp [this]
          rw [hfilt, ← htel_y i]
        · simp only [hik, ↓reduceIte]
          have hki : k.val ≤ i.val := le_of_not_ge hik
          have hfilt : (∑ j : Fin N,
              if j.val < i.val ∧ j.val < k.val then y j.succ - y j.castSucc else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
                (y j.succ - y j.castSucc) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have : (j.val < i.val ∧ j.val < k.val) ↔ j.val < k.val :=
              ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.lt_of_lt_of_le h hki, h⟩⟩
            simp [this]
          rw [hfilt, ← htel_y k]
      rw [← hrhs]; ring
    have hsplit_off :
        (∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (2 * τ * y j.castSucc) * (wg k * (wg j.castSucc + we j))) =
        (∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (2 * τ * y j.castSucc) * (wg k * wg j.castSucc)) +
        τ * ∑ j : Fin N, 2 * y j.castSucc *
          (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) * we j := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      have h1 :
          (∑ k : Fin (N + 1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
              (2 * τ * y j.castSucc) * (wg k * we j)) =
          ∑ k : Fin (N + 1), ∑ j : Fin N,
            if j.val < k.val then τ * (2 * y j.castSucc * wg k * we j) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    have hrank1 : 0 ≤ νStar * wStar ^ 2 -
        (∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * (wg k * wStar)) +
        τ * y 0 * (∑ k : Fin (N + 1), wg k) ^ 2 := by
      have hlin : (∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * (wg k * wStar)) =
          (1 / (N + 1 : ℝ)) * wStar * ∑ k : Fin (N + 1), wg k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hlin]
      have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
      have hid : νStar * wStar ^ 2 - (1 / (N + 1 : ℝ)) * wStar * (∑ k : Fin (N + 1), wg k) +
          τ * y 0 * (∑ k : Fin (N + 1), wg k) ^ 2 =
          τ * y 0 * ((∑ k : Fin (N + 1), wg k) -
            wStar / (2 * (N + 1 : ℝ) * τ * y 0)) ^ 2 := by
        dsimp [νStar]; field_simp [hN1, hτ.ne', hy0.ne']; ring
      rw [hid]
      exact mul_nonneg (by positivity) (sq_nonneg _)
    have hslack_e :
        0 ≤ τ * (∑ j : Fin N, (y j.succ - y j.castSucc) *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) ^ 2) +
          τ * (∑ j : Fin N, 2 * y j.castSucc *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) * we j) +
          τ * ∑ j : Fin N, we j ^ 2 := by
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine mul_nonneg hτ.le (Finset.sum_nonneg fun j _ ↦ ?_)
      set Sj : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k
      have hid : (y j.succ - y j.castSucc) * Sj ^ 2 + 2 * y j.castSucc * Sj * we j + we j ^ 2 =
          (y j.succ - y j.castSucc - y j.castSucc ^ 2) * Sj ^ 2 +
            (we j + y j.castSucc * Sj) ^ 2 := by ring
      rw [hid]
      exact add_nonneg (mul_nonneg (by linarith [hy.2 j]) (sq_nonneg Sj)) (sq_nonneg _)
    change 0 ≤ νStar * wStar ^ 2 -
      (∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * (wg k * wStar)) +
      (∑ k : Fin (N + 1), (τ * y k) * wg k ^ 2) +
      (∑ k : Fin (N + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          (2 * τ * y j.castSucc) * (wg k * (wg j.castSucc + we j))) +
      τ * ∑ j : Fin N, we j ^ 2
    linarith [hquad_wg, hsplit_off, hrank1, hslack_e]

/-- **SDP Upper Bound Induced by Any Quadratic-Recursion Subsolution**: for `0 < R`, `0 < L`,
`γ : ℝ`, and any `y : Fin (N + 1) → ℝ` satisfying `IsQuadRecSubsol y`,
`sdpPerfEstimate R L γ (quadRecAlpha R L y (γ / L)) ≤
(R * L / √(N + 1)) * quadRecFactor y (γ / L)`. -/
theorem sdpPerfEstimate_quadRecAlpha_le {N : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (γ : ℝ)
    {y : Fin (N + 1) → ℝ} (hy : IsQuadRecSubsol y) :
    sdpPerfEstimate R L γ (quadRecAlpha R L y (γ / L)) ≤
      (R * L / Real.sqrt (N + 1)) * quadRecFactor y (γ / L) := by
  set σ : ℝ := γ / L
  set M : ℝ := (N + 1 : ℝ)
  have hM : 0 < M := by positivity
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hy0 : 0 < y 0 := hy.1
  set S_tot : ℝ := σ ^ 2 + ∑ k : Fin (N + 1), y k
  have hS_pos : 0 < S_tot := add_pos_of_nonneg_of_pos (sq_nonneg σ)
    (Finset.sum_pos (fun k _ ↦ hy.pos k) Finset.univ_nonempty)
  set τ : ℝ := 1 / (2 * M * Real.sqrt (y 0 * S_tot))
  have hτ_pos : 0 < τ := by positivity
  obtain ⟨_, hfeas⟩ := posSemidef_of_quadRecSubsol hy hτ_pos
  have hU_pos : 0 < quadRecFactor y σ := lt_of_lt_of_le zero_lt_one (one_le_quadRecFactor hy σ)
  have hsqrt_rel : Real.sqrt (y 0 * S_tot) = Real.sqrt M * y 0 * quadRecFactor y σ := by
    rw [quadRecFactor_def]
    change Real.sqrt (y 0 * S_tot) = Real.sqrt M * y 0 * Real.sqrt (S_tot / (M * y 0))
    have h1 : Real.sqrt M * y 0 = Real.sqrt (M * y 0 ^ 2) := by
      rw [Real.sqrt_mul hM.le, Real.sqrt_sq hy0.le]
    rw [h1, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hM.ne', hy0.ne']
  have hβ_eq : (fun j : Fin N ↦ quadRecAlpha R L y σ j * L / R) =
      fun j : Fin N ↦ 2 * (N - j.val : ℝ) * τ * y j.castSucc := by
    ext j
    rw [quadRecAlpha_apply]
    dsimp [τ]
    rw [hsqrt_rel]
    have hpow3 : Real.sqrt (N + 1) ^ 3 = M * Real.sqrt M := by
      dsimp [M]; rw [pow_succ, Real.sq_sqrt hM.le]
    rw [hpow3]
    field_simp [hR.ne', hL.ne', hM.ne', hsM.ne', hy0.ne', hU_pos.ne']
  rw [sdpPerfEstimate_def]
  change R * L * sInf ((fun p : ℝ × ℝ × (Fin (N + 1) → ℝ) ↦
      p.1 * σ ^ 2 + p.2.1 + ∑ k : Fin (N + 1), p.2.2 k) ''
        sdpFeasibleSet N (fun k ↦ quadRecAlpha R L y σ k * L / R)) ≤
    (R * L / Real.sqrt M) * quadRecFactor y σ
  rw [hβ_eq]
  have hle : sInf ((fun p : ℝ × ℝ × (Fin (N + 1) → ℝ) ↦
      p.1 * σ ^ 2 + p.2.1 + ∑ k : Fin (N + 1), p.2.2 k) ''
        sdpFeasibleSet N (fun j ↦ 2 * (N - j.val : ℝ) * τ * y j.castSucc)) ≤
      τ * σ ^ 2 + 1 / (4 * M ^ 2 * τ * y 0) + ∑ k : Fin (N + 1), τ * y k :=
    csInf_le (bddBelow_sdpObj_image N _ σ) ⟨_, hfeas, rfl⟩
  have hobj : τ * σ ^ 2 + 1 / (4 * M ^ 2 * τ * y 0) + (∑ k : Fin (N + 1), τ * y k) =
      quadRecFactor y σ / Real.sqrt M := by
    rw [← Finset.mul_sum]
    have h1 : τ * σ ^ 2 + 1 / (4 * M ^ 2 * τ * y 0) + τ * ∑ k : Fin (N + 1), y k =
        τ * S_tot + 1 / (4 * M ^ 2 * τ * y 0) := by dsimp [S_tot]; ring
    have hsq_prod : Real.sqrt (y 0 * S_tot) ^ 2 = y 0 * S_tot :=
      Real.sq_sqrt (mul_pos hy0 hS_pos).le
    have h2 : τ * S_tot + 1 / (4 * M ^ 2 * τ * y 0) = S_tot / (M * Real.sqrt (y 0 * S_tot)) := by
      dsimp [τ]
      have hsr : Real.sqrt (y 0 * S_tot) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hy0 hS_pos)).ne'
      field_simp [hM.ne', hy0.ne', hsr]; nlinarith [hsq_prod]
    rw [h1, h2, hsqrt_rel]
    have hU_sq : quadRecFactor y σ ^ 2 = S_tot / (M * y 0) := by
      rw [quadRecFactor_def]; exact Real.sq_sqrt (div_nonneg hS_pos.le (mul_pos hM hy0).le)
    have h3 : S_tot = M * y 0 * quadRecFactor y σ ^ 2 := by
      rw [hU_sq]; field_simp [hM.ne', hy0.ne']
    rw [h3]; field_simp [hM.ne', hsM.ne', hy0.ne', hU_pos.ne']
  rw [hobj] at hle
  calc R * L * sInf _ ≤ R * L * (quadRecFactor y σ / Real.sqrt M) :=
      mul_le_mul_of_nonneg_left hle (mul_pos hR hL).le
    _ = (R * L / Real.sqrt M) * quadRecFactor y σ := by ring

/-- **Suboptimality Guarantee from Any Quadratic-Recursion Subsolution**: for `0 < R`, `0 < L`,
any `y : Fin (N + 1) → ℝ` satisfying `IsQuadRecSubsol y`, and any admissible schedule
`s ∈ admissibleClass (quadRecAlpha R L y (γ / L))`, every adversarial trajectory within budget `γ`
satisfies `f(x_{N+1}) - minVal f ≤ (R * L / √(N + 1)) * quadRecFactor y (γ / L)`. -/
theorem suboptimality_le_of_quadRecSubsol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} {R L γ : ℝ} (hR : 0 < R) (hL : 0 < L)
    {y : Fin (N + 1) → ℝ} (hy : IsQuadRecSubsol y) {s : StepSchedule N}
    (hs : s ∈ admissibleClass (quadRecAlpha R L y (γ / L))) {x₀ : E} {f : E → ℝ}
    (hf : f ∈ problemClass R L x₀) {x g : Fin (N + 2) → E} {e : Fin N → E}
    (htraj : IsAdversarialSubgradTraj f s x₀ x g e)
    (hbudget : ∑ j : Fin N, ‖e j‖ ^ 2 ≤ γ ^ 2) :
    f (x (Fin.last (N + 1))) - minVal f ≤
      (R * L / Real.sqrt (N + 1)) * quadRecFactor y (γ / L) :=
  (suboptimality_le_sdpPerfEstimate hR hL hs hf htraj hbudget).trans
    (sdpPerfEstimate_quadRecAlpha_le hR hL γ hy)

/-- Relaxation inequality `uSBound N σ ≤ uLBound N σ` for all `N : ℕ` and `σ : ℝ`. -/
theorem uSBound_le_uLBound (N : ℕ) (σ : ℝ) : uSBound N σ ≤ uLBound N σ := by
  have huS_nn : 0 ≤ uSBound N σ := zero_le_one.trans (one_le_uSBound N σ)
  have hsInf_nn : 0 ≤ sInf ((fun y : Fin (N + 1) → ℝ ↦
      (σ ^ 2 + ∑ k : Fin (N + 1), y k) / ((N + 1 : ℝ) * y 0)) ''
        {y | IsQuadRecSubsol y}) :=
    Real.sInf_nonneg fun _ ⟨_, hy, h⟩ ↦
      h ▸ zero_le_one.trans (one_le_quadRecRatio hy σ)
  rw [uLBound_def, Real.le_sqrt' (one_pos.trans_le (one_le_uSBound N σ))]
  refine le_csInf ((quadRecSubsol_nonempty N).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hα_nn : ∀ k : Fin N, 0 ≤ quadRecAlpha 1 1 y σ k := fun k ↦ by
    rw [quadRecAlpha_apply]
    have hd : 0 ≤ (N - k.val : ℝ) := sub_nonneg.mpr (by exact_mod_cast k.isLt.le)
    have hyk : 0 < y k.castSucc := hy.pos k.castSucc
    have hy0 : 0 < y 0 := hy.1
    have hU : 0 < quadRecFactor y σ := lt_of_lt_of_le zero_lt_one (one_le_quadRecFactor hy σ)
    positivity
  have h1 := uSBound_mul_le_sdpPerfEstimate zero_lt_one zero_lt_one σ hα_nn
  have h2 := sdpPerfEstimate_quadRecAlpha_le zero_lt_one zero_lt_one σ hy
  rw [div_one] at h1 h2
  have h3 := h1.trans h2
  have hsM : 0 < Real.sqrt (N + 1) := Real.sqrt_pos.mpr (by positivity)
  have hle : uSBound N σ ≤ quadRecFactor y σ := by
    have hdiv : 0 < (1 * 1 / Real.sqrt (N + 1) : ℝ) := by positivity
    exact le_of_mul_le_mul_left h3 hdiv
  have hsq : uSBound N σ ^ 2 ≤ quadRecFactor y σ ^ 2 :=
    sq_le_sq' (by linarith) hle
  rw [quadRecFactor_def, Real.sq_sqrt (zero_le_one.trans (one_le_quadRecRatio hy σ))] at hsq
  exact hsq

/-- At `σ = 0`, the quadratic-recursion performance bound equals `1`. -/
@[simp, grind =]
theorem uLBound_zero_eq_one (N : ℕ) : uLBound N 0 = 1 := by
  refine le_antisymm ?_ ((uSBound_zero_eq_one N).symm.trans_le (uSBound_le_uLBound N 0))
  rw [uLBound_def, Real.sqrt_le_one]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set c : ℝ := min (1 / 2) (ε / (2 * (N + 1 : ℝ)))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hε (by positivity))
  have hc_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_eps : c * (N + 1 : ℝ) ≤ ε / 2 := by
    have h := min_le_right (1 / 2) (ε / (2 * (N + 1 : ℝ)))
    have hM : 0 < (N + 1 : ℝ) := by positivity
    calc c * (N + 1 : ℝ) ≤ (ε / (2 * (N + 1 : ℝ))) * (N + 1 : ℝ) :=
        mul_le_mul_of_nonneg_right h hM.le
      _ = ε / 2 := by field_simp [hM.ne']
  set y₀ : ℝ := c / (N + 1 : ℝ)
  have hy0_pos : 0 < y₀ := div_pos hc_pos (by positivity)
  let y : Fin (N + 1) → ℝ := fun k ↦ y₀ / (1 - (k.val : ℝ) * y₀)
  have hk_le_c : ∀ k : Fin (N + 1), (k.val : ℝ) * y₀ ≤ c := fun k ↦ by
    dsimp [y₀]
    have hkM : (k.val : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast k.isLt.le
    calc (k.val : ℝ) * (c / (N + 1 : ℝ)) ≤ (N + 1 : ℝ) * (c / (N + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hkM (by positivity)
      _ = c := mul_div_cancel₀ _ (by positivity)
  have hden_pos : ∀ k : Fin (N + 1), 1 / 2 ≤ 1 - (k.val : ℝ) * y₀ :=
    fun k ↦ by linarith [hk_le_c k]
  have hy_sub : IsQuadRecSubsol y := by
    refine ⟨by dsimp [y]; simp [hy0_pos], fun k ↦ ?_⟩
    dsimp [y]
    set d : ℝ := 1 - (k.val : ℝ) * y₀
    have hd : 0 < d := by have h := hden_pos k.castSucc; simp only [Fin.val_castSucc] at h; linarith
    have hd1 : 0 < d - y₀ := by
      have h := hden_pos k.succ; simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h; linarith
    have hdiff : y₀ / (d - y₀) - (y₀ / d + (y₀ / d) ^ 2) = y₀ ^ 3 / (d ^ 2 * (d - y₀)) := by
      field_simp [hd.ne', hd1.ne']; ring
    have hnn : 0 ≤ y₀ ^ 3 / (d ^ 2 * (d - y₀)) := by positivity
    change y₀ / d + (y₀ / d) ^ 2 ≤ y₀ / (1 - ((k.succ : Fin (N + 1)).val : ℝ) * y₀)
    have hkv : ((k.succ : Fin (N + 1)).val : ℝ) = (k.val : ℝ) + 1 := by simp [Fin.val_succ]
    rw [hkv, show 1 - ((k.val : ℝ) + 1) * y₀ = d - y₀ by dsimp [d]; ring]; linarith
  have hbdd : BddBelow ((fun y : Fin (N + 1) → ℝ ↦
      (0 ^ 2 + ∑ k : Fin (N + 1), y k) / ((N + 1 : ℝ) * y 0)) '' {y | IsQuadRecSubsol y}) :=
    ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact one_le_quadRecRatio hz 0⟩
  have hle := csInf_le hbdd ⟨y, hy_sub, rfl⟩
  dsimp only at hle
  have hy_ub : ∀ k : Fin (N + 1), y k ≤ y₀ * (1 + 2 * c) := fun k ↦ by
    dsimp [y]; rw [div_le_iff₀ (by linarith [hden_pos k])]
    have h1 : 1 ≤ (1 + 2 * c) * (1 - c) := by nlinarith
    have h2 : (1 + 2 * c) * (1 - c) ≤ (1 + 2 * c) * (1 - (k.val : ℝ) * y₀) :=
      mul_le_mul_of_nonneg_left (by linarith [hk_le_c k]) (by positivity)
    nlinarith
  have hsum_ub : (0 ^ 2 + ∑ k : Fin (N + 1), y k) / ((N + 1 : ℝ) * y 0) ≤ 1 + ε := by
    have hy0_eq : y 0 = y₀ := by dsimp [y]; simp
    rw [hy0_eq, div_le_iff₀ (by positivity)]
    have h1 : (∑ k : Fin (N + 1), y k) ≤ ∑ _k : Fin (N + 1), y₀ * (1 + 2 * c) :=
      Finset.sum_le_sum fun k _ ↦ hy_ub k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
      nsmul_eq_mul] at h1
    have h2c : 2 * c ≤ ε := by nlinarith [hc_eps, show (1 : ℝ) ≤ N + 1 by linarith]
    have h2 : (N + 1 : ℝ) * (y₀ * (1 + 2 * c)) ≤ (1 + ε) * ((N + 1 : ℝ) * y₀) := by
      calc (N + 1 : ℝ) * (y₀ * (1 + 2 * c)) = (1 + 2 * c) * ((N + 1 : ℝ) * y₀) := by ring
        _ ≤ (1 + ε) * ((N + 1 : ℝ) * y₀) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact hle.trans hsum_ub

end Papers.arxiv_2510_03072
