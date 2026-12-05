module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alankrita Bhatt, Or Ordentlich, Oron Sabag,
   "Optimal Online Bookmaking for Binary Games", arXiv:2501.06923v1,
   https://arxiv.org/abs/2501.06923v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2501_06923.Basic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Positivity

/-!
# Decisive Gamblers, Expected Skeleton Strategies, and Convex-Linear-Max Games

Section 3.1 (`\label{subsec:proof_bin_opt}`: Problem 1 `\label{problem}`, Theorem 2
`\label{th:discrete_is_opt}`) and the binary ($m = 2$) specialization
(`\label{eq:strategy_continuous}`, `\label{eq:strategy_continuous2}`, `\label{eq:balancing_main}`)
of Alankrita Bhatt, Or Ordentlich, and Oron Sabag, *Optimal Online Bookmaking for Binary Games*
(`arXiv:2501.06923`, `Bookmaking_TIT.tex`).

## Main declarations

- **Convex-linear-max games**: `simplexSet`, `convexLinearRealLoss`, `accumRealLoss`,
  `gameRealLoss`, `strategyRealLoss`, `optHouseRealLoss`, `bddAbove_gameRealLoss`,
  `bddBelow_gameRealLoss`, `bddBelow_strategyRealLoss`, `convexLinearLoss`,
  `IsSimplexConvexENNReal`, `jensen_of_isSimplexConvexENNReal`,
  `isSimplexConvexENNReal_inv_weight`, `convexLinearLoss_inv_eq_bookmakingLossVec`.
- **Skeleton & binary strategies**: `SkeletonStrategy`, `decisiveBetSeq`,
  `expectedSkeletonStrategy`, `pmfOfSimplex`, `expectedSkeletonStrategy_weights_eq_integral`,
  `expectedSkeletonStrategy_seqPrefix_weights_eq_integral`, `iIndepFun_eval_pi_pmfOfSimplex`,
  `BinarySkeletonStrategy`, `binarySkeletonEquiv`, `expectedBinaryStrategy`,
  `expectedBinaryStrategy_coe_apply`, `expectedBinaryStrategy_coe_eq_integral`.
- **Decisive reduction**: `toSkeletonStrategy`, `skeletonAccumLoss`, `skeletonGameLoss`,
  `skeletonStrategyLoss`, `gameLoss_expectedSkeleton_le`, `optHouseLoss_convexLinear_eq_skeleton`,
  `gameLoss_expectedSkeleton_bookmaking_le`, `optHouseLoss_bookmaking_eq_skeleton`,
  `skeletonAccumRealLoss`, `skeletonGameRealLoss`, `skeletonStrategyRealLoss`,
  `gameRealLoss_expectedSkeleton_le`, `optHouseRealLoss_eq_skeleton`, `binarySkeletonAccumZero`,
  `binarySkeletonAccumOne`, `binarySkeletonGameLoss`, `binarySkeletonStrategyLoss`,
  `binaryGameLoss_expectedBinaryStrategy_le`, `binaryOptHouseLoss_eq_skeleton`.

## Source correspondence

In `Bookmaking_TIT.tex`:
- `\label{problem}` (`\label{eq:prob_def_obj}`, L346–351): `simplexSet`, `convexLinearRealLoss`,
  `accumRealLoss`, `gameRealLoss`, `strategyRealLoss`, `optHouseRealLoss`, `convexLinearLoss`,
  `IsSimplexConvexENNReal`.
- `\label{eq:phi_limited}`, `\label{eq:ex0_skeleton}` (L356–370): `SkeletonStrategy`,
  `decisiveBetSeq`, `expectedSkeletonStrategy`, `pmfOfSimplex`,
  `expectedSkeletonStrategy_weights_eq_integral`, `iIndepFun_eval_pi_pmfOfSimplex`.
- `\label{th:discrete_is_opt}` (L372–409): `gameLoss_expectedSkeleton_le`,
  `optHouseLoss_convexLinear_eq_skeleton`, `gameLoss_expectedSkeleton_bookmaking_le`,
  `optHouseLoss_bookmaking_eq_skeleton`, `gameRealLoss_expectedSkeleton_le`,
  `optHouseRealLoss_eq_skeleton`.
- Binary ($m = 2$) reduction (L325–336, L412–416): `BinarySkeletonStrategy`,
  `binarySkeletonEquiv`, `expectedBinaryStrategy`, `expectedBinaryStrategy_coe_apply`,
  `expectedBinaryStrategy_coe_eq_integral`, `binarySkeletonAccumZero`, `binarySkeletonAccumOne`,
  `binarySkeletonGameLoss`, `binarySkeletonStrategyLoss`,
  `binaryGameLoss_expectedBinaryStrategy_le`, `binaryOptHouseLoss_eq_skeleton`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open ProbabilityTheory

namespace Papers.«arxiv_2501_06923»

section ConvexLinearMaxGames

/-- The standard simplex $\Delta_m \subseteq \mathbb{R}^m$ as the range of `StdSimplex.weights`. -/
def simplexSet (m : ℕ) : Set (Fin m → ℝ) :=
  Set.range (fun s : Convexity.StdSimplex ℝ (Fin m) ↦ (s.weights : Fin m → ℝ))
lemma simplexSet_def (m : ℕ) :
    simplexSet m = Set.range (fun s : Convexity.StdSimplex ℝ (Fin m) ↦ (s.weights : Fin m → ℝ)) :=
  rfl
@[simp, grind =] lemma mem_simplexSet_iff {m : ℕ} (v : Fin m → ℝ) :
    v ∈ simplexSet m ↔ (∀ i : Fin m, 0 ≤ v i) ∧ ∑ i : Fin m, v i = 1 := by
  rw [simplexSet_def, Convexity.StdSimplex.range_toFun_comp_weights]; simp [Set.mem_ofPred_eq]
lemma weights_mem_simplexSet {m : ℕ} (s : Convexity.StdSimplex ℝ (Fin m)) :
    (s.weights : Fin m → ℝ) ∈ simplexSet m := ⟨s, rfl⟩
lemma convex_simplexSet (m : ℕ) : Convex ℝ (simplexSet m) := by
  intro x hx y hy a b ha hb hab; rw [mem_simplexSet_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

/-- Real-valued convex-linear-max round loss $f_i(r, q) = q(i) g_i(r)$. -/
def convexLinearRealLoss {m : ℕ} (g : Fin m → (Fin m → ℝ) → ℝ)
    (r q : Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) : ℝ := q.weights i * g i r.weights
lemma convexLinearRealLoss_def {m : ℕ} (g : Fin m → (Fin m → ℝ) → ℝ)
    (r q : Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) :
    convexLinearRealLoss g r q i = q.weights i * g i r.weights := rfl
@[simp, grind =] lemma convexLinearRealLoss_single {m : ℕ} (g : Fin m → (Fin m → ℝ) → ℝ)
    (r : Convexity.StdSimplex ℝ (Fin m)) (j i : Fin m) : convexLinearRealLoss g r
      (Convexity.StdSimplex.single j) i = if j = i then g i r.weights else 0 := by
  rw [convexLinearRealLoss_def]; by_cases hji : j = i <;> simp [hji]
/-- Real-valued accumulated loss $\sum_{t=0}^{T-1} q_t(i) g_i(\phi_t(q^{<t}))$ on outcome `i`. -/
def accumRealLoss {m T : ℕ} (g : Fin m → (Fin m → ℝ) → ℝ) (φ : HouseStrategy m T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) : ℝ :=
  ∑ t : Fin T, convexLinearRealLoss g (φ t (seqPrefix q t)) (q t) i
lemma accumRealLoss_def {m T : ℕ} (g : Fin m → (Fin m → ℝ) → ℝ) (φ : HouseStrategy m T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) : accumRealLoss g φ q i =
      ∑ t : Fin T, convexLinearRealLoss g (φ t (seqPrefix q t)) (q t) i := rfl
/-- Real-valued worst-outcome game loss $\max_i \varphi_T(\phi, q^T)_i$ for `0 < m`. -/
def gameRealLoss {m T : ℕ} (hm : 0 < m) (g : Fin m → (Fin m → ℝ) → ℝ) (φ : HouseStrategy m T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ accumRealLoss g φ q i)
lemma gameRealLoss_def {m T : ℕ} (hm : 0 < m) (g : Fin m → (Fin m → ℝ) → ℝ)
    (φ : HouseStrategy m T) (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) : gameRealLoss hm g φ q =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ accumRealLoss g φ q i) := rfl
lemma accumRealLoss_le_gameRealLoss {m T : ℕ} (hm : 0 < m) (g : Fin m → (Fin m → ℝ) → ℝ)
    (φ : HouseStrategy m T) (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) :
    accumRealLoss g φ q i ≤ gameRealLoss hm g φ q :=
  Finset.le_sup' (fun j ↦ accumRealLoss g φ q j) (Finset.mem_univ i)
/-- Real-valued worst-case strategy loss $\sup_{q^T} \|\varphi_T(\phi, q^T)\|_\infty$ (`0 < m`). -/
def strategyRealLoss {m T : ℕ} (hm : 0 < m) (g : Fin m → (Fin m → ℝ) → ℝ)
    (φ : HouseStrategy m T) : ℝ := sSup (Set.range (gameRealLoss hm g φ))
lemma strategyRealLoss_def {m T : ℕ} (hm : 0 < m) (g : Fin m → (Fin m → ℝ) → ℝ)
    (φ : HouseStrategy m T) : strategyRealLoss hm g φ = sSup (Set.range (gameRealLoss hm g φ)) :=
  rfl
/-- Real-valued minimax optimal house loss $\inf_\phi \sup_{q^T} \|\varphi_T(\phi, q^T)\|_\infty$
for `0 < m`. -/
def optHouseRealLoss {m : ℕ} (hm : 0 < m) (T : ℕ) (g : Fin m → (Fin m → ℝ) → ℝ) : ℝ :=
  sInf (Set.range (strategyRealLoss hm g (T := T)))
lemma optHouseRealLoss_def {m : ℕ} (hm : 0 < m) (T : ℕ) (g : Fin m → (Fin m → ℝ) → ℝ) :
    optHouseRealLoss hm T g = sInf (Set.range (strategyRealLoss hm g (T := T))) := rfl

private lemma exists_abs_le_of_convexOn_simplexSet {m : ℕ} (hm : 0 < m)
    {f : (Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ (simplexSet m) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Convexity.StdSimplex ℝ (Fin m), |f r.weights| ≤ C := by
  let v : Fin m → (Fin m → ℝ) := fun k ↦ (Convexity.StdSimplex.single (R := ℝ) k).weights
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun k ↦ |f (v k)|)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (Finset.le_sup' (fun k ↦ |f (v k)|) (Finset.mem_univ ⟨0, hm⟩))
  have hM_le : ∀ k, f (v k) ≤ M :=
    fun k ↦ (le_abs_self _).trans (Finset.le_sup' (fun j ↦ |f (v j)|) (Finset.mem_univ k))
  let b : Fin m → ℝ := fun _ ↦ (m : ℝ)⁻¹; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨max M (|(m : ℝ) * f b| + (m : ℝ) * M), le_max_of_le_left hM0, fun r ↦ abs_le.mpr ?_⟩
  have hcomb : ∑ k : Fin m, r.weights k • v k = (r.weights : Fin m → ℝ) := by
    ext j; simp [v, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have h_upper : f r.weights ≤ M := (hcomb ▸ hf.map_sum_le (fun k _ ↦ r.weights_nonneg k)
    r.total_of_fintype (fun k _ ↦ weights_mem_simplexSet _)).trans
    ((Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hM_le k)
      (r.weights_nonneg k)).trans_eq (by rw [← Finset.sum_mul, r.total_of_fintype, one_mul]))
  have hb_comb : (m : ℝ)⁻¹ • (r.weights : Fin m → ℝ) +
      ∑ k : Fin m, ((m : ℝ)⁻¹ * (1 - r.weights k)) • v k = b := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, v,
      Convexity.StdSimplex.weights_single, Finsupp.single_apply]
    simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp [b]; ring
  have hw0 : ∀ k ∈ Finset.univ, 0 ≤ (m : ℝ)⁻¹ * (1 - r.weights k) := fun k _ ↦
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (sub_nonneg.mpr (r.weights_apply_le_one k))
  have hw_sum : (m : ℝ)⁻¹ + ∑ k : Fin m, (m : ℝ)⁻¹ * (1 - r.weights k) = 1 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, r.total_of_fintype]; field_simp; ring
  have h_bary := hb_comb ▸ hf.map_add_sum_le hw0 hw_sum (fun k _ ↦ weights_mem_simplexSet _)
    (inv_nonneg.mpr hm_pos.le) (weights_mem_simplexSet r)
  simp only [smul_eq_mul] at h_bary
  have h_sum_le : ∑ k : Fin m, ((m : ℝ)⁻¹ * (1 - r.weights k)) * f (v k) ≤
      (m : ℝ)⁻¹ * ((m : ℝ) - 1) * M :=
    (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hM_le k) (hw0 k hk)).trans_eq (by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, r.total_of_fintype])
  have h_step := mul_le_mul_of_nonneg_left (h_bary.trans (add_le_add_right h_sum_le _)) hm_pos.le
  rw [show (m : ℝ) * ((m : ℝ)⁻¹ * f r.weights + (m : ℝ)⁻¹ * ((m : ℝ) - 1) * M) =
    f r.weights + ((m : ℝ) - 1) * M by field_simp] at h_step
  have h_mul := h_step.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (by linarith : (m : ℝ) - 1 ≤ m) hM0) _)
  exact ⟨(neg_le_neg (le_max_right M _)).trans (by linarith [neg_abs_le ((m : ℝ) * f b), h_mul]),
    h_upper.trans (le_max_left _ _)⟩

private lemma exists_abs_gameRealLoss_le {m T : ℕ} (hm : 0 < m)
    {g : Fin m → (Fin m → ℝ) → ℝ} (hg : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i)) :
    ∃ C : ℝ, ∀ (φ : HouseStrategy m T) (q : Fin T → Convexity.StdSimplex ℝ (Fin m)),
      |gameRealLoss hm g φ q| ≤ C := by
  choose C _ hC using fun i ↦ exists_abs_le_of_convexOn_simplexSet hm
    ((hg i).subset (Set.subset_univ _) (convex_simplexSet m))
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ C
  refine ⟨(T : ℝ) * M, fun φ q ↦ ?_⟩
  have hacc : ∀ i : Fin m, |accumRealLoss g φ q i| ≤ (T : ℝ) * M := fun i ↦ by
    rw [accumRealLoss_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    rw [convexLinearRealLoss_def, abs_mul, abs_of_nonneg ((q t).weights_nonneg i)]
    exact (mul_le_mul ((q t).weights_apply_le_one i) (hC i _) (abs_nonneg _)
      zero_le_one).trans (by rw [one_mul]; exact Finset.le_sup' C (Finset.mem_univ i))
  rw [gameRealLoss_def]
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun i ↦ accumRealLoss g φ q i)
  exact hi0 ▸ hacc i0

/-- Uniform upper boundedness of `Set.range (gameRealLoss hm g φ)` for convex losses `g`. -/
theorem bddAbove_gameRealLoss {m T : ℕ} (hm : 0 < m) {g : Fin m → (Fin m → ℝ) → ℝ}
    (hg : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i)) (φ : HouseStrategy m T) :
    BddAbove (Set.range (gameRealLoss hm g φ)) :=
  let ⟨C, hC⟩ := exists_abs_gameRealLoss_le (T := T) hm hg
  ⟨C, by rintro _ ⟨q, rfl⟩; exact (le_abs_self _).trans (hC φ q)⟩
/-- Uniform lower boundedness of `Set.range (gameRealLoss hm g φ)` for convex losses `g`. -/
theorem bddBelow_gameRealLoss {m T : ℕ} (hm : 0 < m) {g : Fin m → (Fin m → ℝ) → ℝ}
    (hg : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i)) (φ : HouseStrategy m T) :
    BddBelow (Set.range (gameRealLoss hm g φ)) :=
  let ⟨C, hC⟩ := exists_abs_gameRealLoss_le (T := T) hm hg
  ⟨-C, by rintro _ ⟨q, rfl⟩; exact (abs_le.mp (hC φ q)).1⟩
lemma gameRealLoss_le_strategyRealLoss {m T : ℕ} (hm : 0 < m) {g : Fin m → (Fin m → ℝ) → ℝ}
    (hg : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i)) (φ : HouseStrategy m T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) :
    gameRealLoss hm g φ q ≤ strategyRealLoss hm g φ :=
  le_csSup (bddAbove_gameRealLoss hm hg φ) ⟨q, rfl⟩
/-- Uniform lower boundedness of `Set.range (strategyRealLoss hm g)` for convex losses `g`. -/
theorem bddBelow_strategyRealLoss {m T : ℕ} (hm : 0 < m) {g : Fin m → (Fin m → ℝ) → ℝ}
    (hg : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i)) :
    BddBelow (Set.range (strategyRealLoss hm g (T := T))) := by
  obtain ⟨C, hC⟩ := exists_abs_gameRealLoss_le (T := T) hm hg
  let q0 : Fin T → Convexity.StdSimplex ℝ (Fin m) := fun _ ↦ Convexity.StdSimplex.single ⟨0, hm⟩
  refine ⟨-C, ?_⟩; rintro _ ⟨φ, rfl⟩
  exact (abs_le.mp (hC φ q0)).1.trans (gameRealLoss_le_strategyRealLoss hm hg φ q0)

/-- Extended nonnegative convex-linear-max round loss $q(i) g_i(r)$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
def convexLinearLoss {m : ℕ} (g : Fin m → Convexity.StdSimplex ℝ (Fin m) → ℝ≥0∞)
    (r q : Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) : ℝ≥0∞ :=
  ENNReal.ofReal (q.weights i) * g i r
lemma convexLinearLoss_def {m : ℕ} (g : Fin m → Convexity.StdSimplex ℝ (Fin m) → ℝ≥0∞)
    (r q : Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) :
    convexLinearLoss g r q i = ENNReal.ofReal (q.weights i) * g i r := rfl
@[simp, grind =] lemma convexLinearLoss_single {m : ℕ}
    (g : Fin m → Convexity.StdSimplex ℝ (Fin m) → ℝ≥0∞)
    (r : Convexity.StdSimplex ℝ (Fin m)) (j i : Fin m) :
    convexLinearLoss g r (Convexity.StdSimplex.single j) i = if j = i then g i r else 0 := by
  rw [convexLinearLoss_def]; by_cases hji : j = i <;> simp [hji]
/-- Convexity on the standard simplex for `g : Convexity.StdSimplex ℝ (Fin m) → ℝ≥0∞`. -/
def IsSimplexConvexENNReal {m : ℕ} (g : Convexity.StdSimplex ℝ (Fin m) → ℝ≥0∞) : Prop :=
  ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (r₁ r₂ : Convexity.StdSimplex ℝ (Fin m)),
    g (Convexity.convexCombPair a b ha hb hab r₁ r₂) ≤
      ENNReal.ofReal a * g r₁ + ENNReal.ofReal b * g r₂
lemma isSimplexConvexENNReal_def {m : ℕ} (g : Convexity.StdSimplex ℝ (Fin m) → ℝ≥0∞) :
    IsSimplexConvexENNReal g ↔ ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      (r₁ r₂ : Convexity.StdSimplex ℝ (Fin m)), g (Convexity.convexCombPair a b ha hb hab r₁ r₂) ≤
        ENNReal.ofReal a * g r₁ + ENNReal.ofReal b * g r₂ := Iff.rfl

private def finsetSimplexComb {m : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (r : ι → Convexity.StdSimplex ℝ (Fin m)) : Convexity.StdSimplex ℝ (Fin m) where
  weights := ∑ x ∈ s, w x • (r x).weights
  nonneg i := by
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_nonneg fun x hx ↦ mul_nonneg (hw0 x hx) ((r x).weights_nonneg i)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum,
      Convexity.StdSimplex.total_of_fintype, mul_one]; exact hw1

private lemma jensen_finset_of_isSimplexConvexENNReal {m : ℕ}
    {g : Convexity.StdSimplex ℝ (Fin m) → ℝ≥0∞} (hg : IsSimplexConvexENNReal g) {ι : Type*} :
    ∀ (s : Finset ι) (w : ι → ℝ), (∀ x ∈ s, 0 ≤ w x) → (∑ x ∈ s, w x = 1) →
      ∀ (r : ι → Convexity.StdSimplex ℝ (Fin m)) (rBar : Convexity.StdSimplex ℝ (Fin m)),
      (∀ i : Fin m, rBar.weights i = ∑ x ∈ s, w x * (r x).weights i) →
      g rBar ≤ ∑ x ∈ s, ENNReal.ofReal (w x) * g (r x) := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty => intro w _ hw1 _ _ _; simp at hw1
  | @insert a s has ih =>
    intro w hw0 hw1 r rBar hr; rw [Finset.sum_insert has] at hw1 ⊢; set b : ℝ := ∑ x ∈ s, w x
    have ha0 := hw0 a (Finset.mem_insert_self a s)
    have hs0 : ∀ x ∈ s, 0 ≤ w x := fun x hx ↦ hw0 x (Finset.mem_insert_of_mem hx)
    rcases (Finset.sum_nonneg hs0).eq_or_lt with hb_zero | hb_pos
    · have hwx0 := (Finset.sum_eq_zero_iff_of_nonneg hs0).mp hb_zero.symm
      have hwa1 : w a = 1 := by linarith
      have hrBar_eq : rBar = r a := by ext i; rw [hr i, Finset.sum_insert has, hwa1, one_mul,
        Finset.sum_eq_zero (fun x hx ↦ by rw [hwx0 x hx, zero_mul]), add_zero]
      rw [hrBar_eq, hwa1, ENNReal.ofReal_one, one_mul]; exact le_self_add
    · have hb_ne : b ≠ 0 := hb_pos.ne'; let w' : ι → ℝ := fun x ↦ w x / b
      have hw'0 : ∀ x ∈ s, 0 ≤ w' x := fun x hx ↦ div_nonneg (hs0 x hx) hb_pos.le
      have hw'1 : ∑ x ∈ s, w' x = 1 := by simp only [w', ← Finset.sum_div]; exact div_self hb_ne
      let rRest := finsetSimplexComb s w' hw'0 hw'1 r
      have hrRest_w : ∀ i : Fin m, rRest.weights i = ∑ x ∈ s, w' x * (r x).weights i :=
        fun i ↦ by simp [rRest, finsetSimplexComb, smul_eq_mul]
      have h_comb : rBar = Convexity.convexCombPair (w a) b ha0 hb_pos.le hw1 (r a) rRest := by
        ext i; rw [hr i, Finset.sum_insert has, Convexity.StdSimplex.weights_convexCombPair,
          Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, hrRest_w i, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun x _ ↦ by
          dsimp [w']; rw [← mul_assoc, mul_comm b, div_mul_cancel₀ _ hb_ne]
      have h_ih := ih w' hw'0 hw'1 r rRest hrRest_w
      calc g rBar = g (Convexity.convexCombPair (w a) b ha0 hb_pos.le hw1 (r a) rRest) :=
            congrArg g h_comb
        _ ≤ ENNReal.ofReal (w a) * g (r a) + ENNReal.ofReal b * g rRest :=
            hg (w a) b ha0 hb_pos.le hw1 (r a) rRest
        _ ≤ ENNReal.ofReal (w a) * g (r a) + ENNReal.ofReal b *
              ∑ x ∈ s, ENNReal.ofReal (w' x) * g (r x) := by gcongr
        _ = ENNReal.ofReal (w a) * g (r a) + ∑ x ∈ s, ENNReal.ofReal (w x) * g (r x) := by
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hb_pos.le,
                show b * w' x = w x from mul_div_cancel₀ _ hb_ne]

/-- Finite **Jensen's inequality** on `Convexity.StdSimplex ℝ (Fin m)` for
`IsSimplexConvexENNReal` functions valued in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem jensen_of_isSimplexConvexENNReal {m : ℕ}
    {g : Convexity.StdSimplex ℝ (Fin m) → ℝ≥0∞} (hg : IsSimplexConvexENNReal g)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw0 : ∀ x : ι, 0 ≤ w x) (hw1 : ∑ x : ι, w x = 1)
    (r : ι → Convexity.StdSimplex ℝ (Fin m)) (rBar : Convexity.StdSimplex ℝ (Fin m))
    (hr : ∀ i : Fin m, rBar.weights i = ∑ x : ι, w x * (r x).weights i) :
    g rBar ≤ ∑ x : ι, ENNReal.ofReal (w x) * g (r x) :=
  jensen_finset_of_isSimplexConvexENNReal hg Finset.univ w (fun x _ ↦ hw0 x) hw1 r rBar hr

/-- Convexity on the standard simplex of $r \mapsto (\mathrm{ofReal}(r(i)))^{-1}$. -/
theorem isSimplexConvexENNReal_inv_weight {m : ℕ} (i : Fin m) :
    IsSimplexConvexENNReal (fun r : Convexity.StdSimplex ℝ (Fin m) ↦
      (ENNReal.ofReal (r.weights i))⁻¹) := by
  intro a b ha hb hab r₁ r₂
  simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add, Pi.add_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
  rcases (r₁.weights_nonneg i).eq_or_lt with hr1_zero | hr1_pos
  · rw [← hr1_zero, ENNReal.ofReal_zero, ENNReal.inv_zero,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne', top_add]; exact le_top
  rcases (r₂.weights_nonneg i).eq_or_lt with hr2_zero | hr2_pos
  · rw [← hr2_zero, ENNReal.ofReal_zero, ENNReal.inv_zero,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb_pos).ne', add_top]; exact le_top
  have hcomb_pos : 0 < a * r₁.weights i + b * r₂.weights i := by positivity
  have hreal_ineq : (a * r₁.weights i + b * r₂.weights i)⁻¹ ≤
      a * (r₁.weights i)⁻¹ + b * (r₂.weights i)⁻¹ := by
    have hdiff : 0 ≤ a * b * (r₁.weights i - r₂.weights i) ^ 2 := by positivity
    rw [inv_le_iff_one_le_mul₀ hcomb_pos]
    calc (1 : ℝ) = (a + b) ^ 2 * (r₁.weights i * r₂.weights i) *
            (r₁.weights i * r₂.weights i)⁻¹ := by
          rw [hab, one_pow, one_mul, mul_inv_cancel₀ (mul_pos hr1_pos hr2_pos).ne']
      _ ≤ ((a * r₂.weights i + b * r₁.weights i) * (a * r₁.weights i + b * r₂.weights i)) *
            (r₁.weights i * r₂.weights i)⁻¹ := mul_le_mul_of_nonneg_right
          (by linarith [hdiff]) (inv_nonneg.mpr (mul_pos hr1_pos hr2_pos).le)
      _ = (a * (r₁.weights i)⁻¹ + b * (r₂.weights i)⁻¹) * (a * r₁.weights i + b * r₂.weights i) :=
          by field_simp
  rw [← ENNReal.ofReal_inv_of_pos hcomb_pos, ← ENNReal.ofReal_inv_of_pos hr1_pos,
    ← ENNReal.ofReal_inv_of_pos hr2_pos, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (mul_nonneg ha (inv_nonneg.mpr hr1_pos.le))
      (mul_nonneg hb (inv_nonneg.mpr hr2_pos.le))]
  exact ENNReal.ofReal_le_ofReal hreal_ineq

/-- `bookmakingLossVec` is `convexLinearLoss` induced by $g_i(r) = (\mathrm{ofReal}(r(i)))^{-1}$. -/
lemma convexLinearLoss_inv_eq_bookmakingLossVec {m : ℕ} :
    convexLinearLoss (fun i (r : Convexity.StdSimplex ℝ (Fin m)) ↦
      (ENNReal.ofReal (r.weights i))⁻¹) = bookmakingLossVec := by
  ext r q i; rw [convexLinearLoss_def, bookmakingLossVec_def, div_eq_mul_inv]

end ConvexLinearMaxGames

section SkeletonAndExpectedStrategies

/-- A $T$-round skeleton house strategy mapping decisive symbol prefixes `Fin t.1 → Fin m`
to simplex distributions in `Convexity.StdSimplex ℝ (Fin m)`. -/
abbrev SkeletonStrategy (m T : ℕ) : Type :=
  (t : Fin T) → (Fin t.1 → Fin m) → Convexity.StdSimplex ℝ (Fin m)

/-- The decisive gambler bet sequence placing full mass on symbol `x t` at each round `t`. -/
def decisiveBetSeq {m T : ℕ} (x : Fin T → Fin m) : Fin T → Convexity.StdSimplex ℝ (Fin m) :=
  fun t ↦ Convexity.StdSimplex.single (x t)
lemma decisiveBetSeq_def {m T : ℕ} (x : Fin T → Fin m) :
    decisiveBetSeq x = fun t ↦ Convexity.StdSimplex.single (x t) := rfl
@[simp, grind =] lemma decisiveBetSeq_apply {m T : ℕ} (x : Fin T → Fin m) (t : Fin T) :
    decisiveBetSeq x t = Convexity.StdSimplex.single (x t) := rfl
@[simp] lemma seqPrefix_decisiveBetSeq {m T : ℕ} (x : Fin T → Fin m) (t : Fin T) :
    seqPrefix (decisiveBetSeq x) t = fun s ↦ Convexity.StdSimplex.single (seqPrefix x t s) := by
  ext s i; simp [seqPrefix_apply]

/-- The expected skeleton strategy
$\overline{\phi}_t(q^{<t}) = \mathbb{E}[\phi_t^{\mathtt{D}}(X^{<t})]$
induced by `φ`, where coordinates $X_s \sim q_s$ are independent. -/
def expectedSkeletonStrategy {m T : ℕ} (φ : SkeletonStrategy m T) : HouseStrategy m T :=
  fun t q ↦
    { weights := ∑ x : Fin t.1 → Fin m, (∏ s : Fin t.1, (q s).weights (x s)) • (φ t x).weights
      nonneg := fun i ↦ (by
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (Finset.prod_nonneg fun s _ ↦
          (q s).weights_nonneg (x s)) ((φ t x).weights_nonneg i))
      total := (by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum,
          Convexity.StdSimplex.total_of_fintype, mul_one, ← Fintype.prod_sum]
        simp [Convexity.StdSimplex.total_of_fintype]) }
@[simp, grind =] lemma expectedSkeletonStrategy_weights_apply {m T : ℕ}
    (φ : SkeletonStrategy m T) (t : Fin T) (q : Fin t.1 → Convexity.StdSimplex ℝ (Fin m))
    (i : Fin m) : (expectedSkeletonStrategy φ t q).weights i =
      ∑ x : Fin t.1 → Fin m, (∏ s : Fin t.1, (q s).weights (x s)) * (φ t x).weights i := by
  simp [expectedSkeletonStrategy, smul_eq_mul]
lemma expectedSkeletonStrategy_decisive {m T : ℕ} (φ : SkeletonStrategy m T) (t : Fin T)
    (x : Fin t.1 → Fin m) :
    expectedSkeletonStrategy φ t (fun s ↦ Convexity.StdSimplex.single (x s)) = φ t x := by
  ext i; rw [expectedSkeletonStrategy_weights_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    obtain ⟨s, hs⟩ : ∃ s : Fin t.1, x s ≠ y s := by
      by_contra hall; push Not at hall; exact hyx (funext fun s ↦ (hall s).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), zero_mul]
  · simp
lemma expectedSkeletonStrategy_seqPrefix_decisiveBetSeq {m T : ℕ}
    (φ : SkeletonStrategy m T) (t : Fin T) (x : Fin T → Fin m) :
    expectedSkeletonStrategy φ t (seqPrefix (decisiveBetSeq x) t) = φ t (seqPrefix x t) := by
  rw [seqPrefix_decisiveBetSeq, expectedSkeletonStrategy_decisive]
/-- The `PMF (Fin m)` associated to a simplex point `p : Convexity.StdSimplex ℝ (Fin m)`. -/
def pmfOfSimplex {m : ℕ} (p : Convexity.StdSimplex ℝ (Fin m)) : PMF (Fin m) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (p.weights i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.weights_nonneg i), p.total_of_fintype,
      ENNReal.ofReal_one])
@[simp, grind =] lemma pmfOfSimplex_apply {m : ℕ} (p : Convexity.StdSimplex ℝ (Fin m))
    (i : Fin m) : pmfOfSimplex p i = ENNReal.ofReal (p.weights i) := rfl
/-- Exact identification of `expectedSkeletonStrategy` with the Bochner expectation over the
product probability measure of independent draws from `q`. -/
theorem expectedSkeletonStrategy_weights_eq_integral {m T : ℕ} (φ : SkeletonStrategy m T)
    (t : Fin T) (q : Fin t.1 → Convexity.StdSimplex ℝ (Fin m)) (i : Fin m) :
    (expectedSkeletonStrategy φ t q).weights i =
      ∫ x : Fin t.1 → Fin m, (φ t x).weights i
        ∂(MeasureTheory.Measure.pi fun s ↦ (pmfOfSimplex (q s)).toMeasure) := by
  rw [MeasureTheory.integral_fintype .of_finite, expectedSkeletonStrategy_weights_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_singleton,
    ENNReal.toReal_prod]
  congr 1; simp_rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    pmfOfSimplex_apply]
  exact Finset.prod_congr rfl fun s _ ↦ (ENNReal.toReal_ofReal ((q s).weights_nonneg (x s))).symm
/-- Prefix specialization of `expectedSkeletonStrategy_weights_eq_integral` along
`seqPrefix q t`. -/
theorem expectedSkeletonStrategy_seqPrefix_weights_eq_integral {m T : ℕ}
    (φ : SkeletonStrategy m T) (t : Fin T) (q : Fin T → Convexity.StdSimplex ℝ (Fin m))
    (i : Fin m) : (expectedSkeletonStrategy φ t (seqPrefix q t)).weights i =
      ∫ x : Fin t.1 → Fin m, (φ t x).weights i
        ∂(MeasureTheory.Measure.pi fun s ↦ (pmfOfSimplex (seqPrefix q t s)).toMeasure) :=
  expectedSkeletonStrategy_weights_eq_integral φ t (seqPrefix q t) i
/-- Coordinate projections on `Fin t.1 → Fin m` are mutually independent under the product
measure `MeasureTheory.Measure.pi fun s ↦ (pmfOfSimplex (q s)).toMeasure`. -/
theorem iIndepFun_eval_pi_pmfOfSimplex {m T : ℕ} (t : Fin T)
    (q : Fin t.1 → Convexity.StdSimplex ℝ (Fin m)) :
    iIndepFun (fun s (x : Fin t.1 → Fin m) ↦ x s)
      (MeasureTheory.Measure.pi fun s ↦ (pmfOfSimplex (q s)).toMeasure) :=
  iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

end SkeletonAndExpectedStrategies

section DecisiveReductionTheorems

private lemma sum_pi_prod_mul_prefix {R : Type*} [CommSemiring R] {m T : ℕ}
    (p : Fin T → Fin m → R) (hp : ∀ s : Fin T, ∑ a : Fin m, p s a = 1)
    (t : Fin T) (h : (Fin t.1 → Fin m) → Fin m → R) :
    ∑ x : Fin T → Fin m, (∏ s : Fin T, p s (x s)) * h (seqPrefix x t) (x t) =
      ∑ xPref : Fin t.1 → Fin m, ∑ a : Fin m,
        (∏ s : Fin t.1, p ⟨s.1, s.2.trans t.2⟩ (xPref s)) * p t a * h xPref a := by
  let eIdx : Fin T ≃ Unit ⊕ Fin t.1 ⊕ Fin (T - (t.1 + 1)) :=
    { toFun := fun s ↦ if h1 : s.1 < t.1 then Sum.inr (Sum.inl ⟨s.1, h1⟩)
        else if h2 : s.1 = t.1 then Sum.inl () else Sum.inr (Sum.inr ⟨s.1 - (t.1 + 1), by omega⟩)
      invFun := fun x ↦ match x with
        | Sum.inl () => t | Sum.inr (Sum.inl s) => ⟨s.1, s.2.trans t.2⟩
        | Sum.inr (Sum.inr j) => ⟨t.1 + 1 + j.1, by omega⟩
      left_inv := fun s ↦ by
        dsimp; split_ifs with h1 h2 <;> dsimp
        · exact Fin.ext h2.symm
        · exact Fin.ext (by dsimp only; omega)
      right_inv := fun
        | Sum.inl () => by dsimp; split_ifs with h1 h2 <;> first | rfl | omega
        | Sum.inr (Sum.inl s) => by dsimp; split_ifs with h1 h2 <;> first | rfl | omega
        | Sum.inr (Sum.inr j) => by dsimp; split_ifs with h1 h2 <;> try omega
                                    congr 2; ext; simp only [Nat.add_sub_cancel_left] }
  let eFun : (Fin T → Fin m) ≃ (Fin t.1 → Fin m) × Fin m × (Fin (T - (t.1 + 1)) → Fin m) :=
    { toFun := fun x ↦ (seqPrefix x t, x t, fun j ↦ x ⟨t.1 + 1 + j.1, by omega⟩)
      invFun := fun (xPref, a, xSuf) s ↦ match eIdx s with
        | Sum.inl () => a | Sum.inr (Sum.inl j) => xPref j | Sum.inr (Sum.inr j) => xSuf j
      left_inv := fun x ↦ by
        ext s; dsimp; have hs : eIdx.symm (eIdx s) = s := eIdx.left_inv s
        cases hxs : eIdx s with
        | inl u => cases u; rw [hxs] at hs; exact congrArg (fun z ↦ (x z : ℕ)) hs
        | inr y => cases y <;> (rw [hxs] at hs; exact congrArg (fun z ↦ (x z : ℕ)) hs)
      right_inv := fun (xPref, a, xSuf) ↦ by
        ext
        · rename_i j; simp [seqPrefix_apply, show eIdx ⟨j.1, j.2.trans t.2⟩ = Sum.inr (Sum.inl j)
            from by dsimp [eIdx]; split_ifs with h1 h2 <;> first | rfl | omega]
        · simp [show eIdx t = Sum.inl () from by dsimp [eIdx]; split_ifs <;> first | rfl | omega]
        · rename_i j; simp [show eIdx ⟨t.1 + 1 + j.1, by omega⟩ = Sum.inr (Sum.inr j) from by
            dsimp [eIdx]; split_ifs with h1 h2 <;> try omega
            congr 2; ext; simp only [Nat.add_sub_cancel_left]] }
  rw [← eFun.symm.sum_comp]
  have hprod_eq : ∀ y : (Fin t.1 → Fin m) × Fin m × (Fin (T - (t.1 + 1)) → Fin m),
      (∏ s : Fin T, p s (eFun.symm y s)) = (∏ s : Fin t.1, p ⟨s.1, s.2.trans t.2⟩ (y.1 s)) *
        p t y.2.1 * (∏ j : Fin (T - (t.1 + 1)), p ⟨t.1 + 1 + j.1, by omega⟩ (y.2.2 j)) := by
    intro ⟨xPref, a, xSuf⟩
    rw [← eIdx.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sum_type]
    simp_rw [show ∀ s, eFun.symm (xPref, a, xSuf) (eIdx.symm (Sum.inr (Sum.inl s))) = xPref s from
      fun s ↦ by dsimp [eFun]; rw [eIdx.apply_symm_apply],
      show ∀ j, eFun.symm (xPref, a, xSuf) (eIdx.symm (Sum.inr (Sum.inr j))) = xSuf j from
      fun j ↦ by dsimp [eFun]; rw [eIdx.apply_symm_apply],
      show eFun.symm (xPref, a, xSuf) (eIdx.symm (Sum.inl ())) = a from by
      dsimp [eFun]; rw [eIdx.apply_symm_apply]]
    dsimp [eIdx]; ring
  have harg_eq : ∀ y : (Fin t.1 → Fin m) × Fin m × (Fin (T - (t.1 + 1)) → Fin m),
      h (seqPrefix (eFun.symm y) t) (eFun.symm y t) = h y.1 y.2.1 := fun ⟨xPref, a, xSuf⟩ ↦
    congrArg₂ h (congrArg Prod.fst (eFun.right_inv (xPref, a, xSuf)))
      (congrArg (fun z ↦ z.2.1) (eFun.right_inv (xPref, a, xSuf)))
  simp_rw [hprod_eq, harg_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xPref _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hsuf : ∑ xSuf : Fin (T - (t.1 + 1)) → Fin m, ∏ j : Fin (T - (t.1 + 1)),
      p ⟨t.1 + 1 + j.1, by omega⟩ (xSuf j) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun j _ ↦ hp _
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [hsuf, mul_one]

private lemma sum_prod_ite_eq {R : Type*} [CommSemiring R] {m k : ℕ}
    (w : Fin k → Fin m → R) (f : (Fin k → Fin m) → R) (c : Fin m → R) (i : Fin m) :
    c i * ∑ xPref : Fin k → Fin m, (∏ s : Fin k, w s (xPref s)) * f xPref =
      ∑ xPref : Fin k → Fin m, ∑ a : Fin m,
        (∏ s : Fin k, w s (xPref s)) * c a * (if a = i then f xPref else 0) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xPref _ ↦ ?_
  rw [Finset.sum_eq_single i (fun _ _ hai ↦ by simp [hai]) (by simp)]; simp only [↓reduceIte]; ring

private lemma sum_le_of_sum_pi_prod_le {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedAddMonoid R] {m T : ℕ} (hmul : ∀ a b c : R, 0 ≤ c → a ≤ b → c * a ≤ c * b)
    (p : Fin T → Fin m → R) (hp : ∀ s : Fin T, ∑ a : Fin m, p s a = 1)
    (hP0 : ∀ x : Fin T → Fin m, 0 ≤ ∏ s : Fin T, p s (x s))
    (f : (t : Fin T) → (Fin t.1 → Fin m) → R) (loss : Fin T → R) (i : Fin m) (M : R)
    (hround : ∀ t : Fin T, loss t ≤ ∑ x : Fin T → Fin m,
      (∏ s : Fin T, p s (x s)) * (if x t = i then f t (seqPrefix x t) else 0))
    (hle : ∀ x : Fin T → Fin m, (∑ t : Fin T, if x t = i then f t (seqPrefix x t) else 0) ≤ M) :
    ∑ t : Fin T, loss t ≤ M := by
  refine (Finset.sum_le_sum fun t _ ↦ hround t).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun x _ ↦ (Finset.mul_sum _ _ _).symm.trans_le
    (hmul _ _ _ (hP0 x) (hle x))).trans_eq ?_
  rw [← Finset.sum_mul, ← Fintype.prod_sum, Finset.prod_eq_one (fun s _ ↦ hp s), one_mul]

/-- Restriction of a `HouseStrategy m T` to decisive symbol prefixes. -/
def toSkeletonStrategy {m T : ℕ} (φ : HouseStrategy m T) : SkeletonStrategy m T :=
  fun t x ↦ φ t (fun s ↦ Convexity.StdSimplex.single (x s))
lemma toSkeletonStrategy_def {m T : ℕ} (φ : HouseStrategy m T) :
    toSkeletonStrategy φ = fun t x ↦ φ t (fun s ↦ Convexity.StdSimplex.single (x s)) := rfl
@[simp, grind =] lemma toSkeletonStrategy_apply {m T : ℕ} (φ : HouseStrategy m T)
    (t : Fin T) (x : Fin t.1 → Fin m) :
    toSkeletonStrategy φ t x = φ t (fun s ↦ Convexity.StdSimplex.single (x s)) := rfl
@[simp] lemma toSkeletonStrategy_expectedSkeletonStrategy {m T : ℕ} (φ : SkeletonStrategy m T) :
    toSkeletonStrategy (expectedSkeletonStrategy φ) = φ := by
  ext t x i; rw [toSkeletonStrategy_apply, expectedSkeletonStrategy_decisive]

section SkeletonLossENNReal

variable {m T : ℕ}
  (loss : Convexity.StdSimplex ℝ (Fin m) → Convexity.StdSimplex ℝ (Fin m) → Fin m → ℝ≥0∞)

/-- Accumulated loss of skeleton strategy `φ` against decisive sequence `x` on outcome `i`. -/
def skeletonAccumLoss (φ : SkeletonStrategy m T) (x : Fin T → Fin m) (i : Fin m) : ℝ≥0∞ :=
  ∑ t : Fin T, loss (φ t (seqPrefix x t)) (Convexity.StdSimplex.single (x t)) i
lemma skeletonAccumLoss_def (φ : SkeletonStrategy m T) (x : Fin T → Fin m) (i : Fin m) :
    skeletonAccumLoss loss φ x i =
      ∑ t : Fin T, loss (φ t (seqPrefix x t)) (Convexity.StdSimplex.single (x t)) i := rfl
/-- Worst-outcome game loss of skeleton strategy `φ` against decisive sequence `x`. -/
def skeletonGameLoss (φ : SkeletonStrategy m T) (x : Fin T → Fin m) : ℝ≥0∞ :=
  ⨆ i : Fin m, skeletonAccumLoss loss φ x i
lemma skeletonGameLoss_def (φ : SkeletonStrategy m T) (x : Fin T → Fin m) :
    skeletonGameLoss loss φ x = ⨆ i : Fin m, skeletonAccumLoss loss φ x i := rfl
/-- Worst-case loss of skeleton strategy `φ` over all decisive bet sequences `x`. -/
def skeletonStrategyLoss (φ : SkeletonStrategy m T) : ℝ≥0∞ :=
  ⨆ x : Fin T → Fin m, skeletonGameLoss loss φ x
lemma skeletonStrategyLoss_def (φ : SkeletonStrategy m T) :
    skeletonStrategyLoss loss φ = ⨆ x : Fin T → Fin m, skeletonGameLoss loss φ x := rfl
lemma accumLoss_decisiveBetSeq (φ : HouseStrategy m T) (x : Fin T → Fin m) (i : Fin m) :
    accumLoss loss φ (decisiveBetSeq x) i = skeletonAccumLoss loss (toSkeletonStrategy φ) x i := by
  rw [accumLoss_def, skeletonAccumLoss_def]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [seqPrefix_decisiveBetSeq, decisiveBetSeq_apply, toSkeletonStrategy_apply]
lemma gameLoss_decisiveBetSeq (φ : HouseStrategy m T) (x : Fin T → Fin m) :
    gameLoss loss φ (decisiveBetSeq x) = skeletonGameLoss loss (toSkeletonStrategy φ) x := by
  rw [gameLoss_def, skeletonGameLoss_def]; exact iSup_congr fun i ↦ accumLoss_decisiveBetSeq ..
lemma skeletonStrategyLoss_toSkeleton_le (φ : HouseStrategy m T) :
    skeletonStrategyLoss loss (toSkeletonStrategy φ) ≤ strategyLoss loss φ := by
  rw [skeletonStrategyLoss_def, strategyLoss_def]
  exact iSup_le fun x ↦ (gameLoss_decisiveBetSeq ..).symm ▸
    le_iSup (fun q ↦ gameLoss loss φ q) (decisiveBetSeq x)

end SkeletonLossENNReal

/-- Performance bound for `expectedSkeletonStrategy` in $\mathbb{R}_{\ge 0}^\infty$: against any
gambler sequence `q`, the expected skeleton strategy incurs game loss at most the worst-case
decisive skeleton loss of `φ`. -/
theorem gameLoss_expectedSkeleton_le {m T : ℕ}
    {g : Fin m → Convexity.StdSimplex ℝ (Fin m) → ℝ≥0∞}
    (hg : ∀ i : Fin m, IsSimplexConvexENNReal (g i))
    (φ : SkeletonStrategy m T) (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) :
    gameLoss (convexLinearLoss g) (expectedSkeletonStrategy φ) q ≤
      skeletonStrategyLoss (convexLinearLoss g) φ := by
  rw [gameLoss_def]; refine iSup_le fun i ↦ ?_; rw [accumLoss_def]
  let p : Fin T → Fin m → ℝ≥0∞ := fun s a ↦ ENNReal.ofReal ((q s).weights a)
  have hp : ∀ s : Fin T, ∑ a : Fin m, p s a = 1 := fun s ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ (q s).weights_nonneg a),
      (q s).total_of_fintype, ENNReal.ofReal_one]
  refine sum_le_of_sum_pi_prod_le (fun _ _ _ _ h ↦ mul_le_mul_right h _) p hp (fun _ ↦ zero_le)
    (fun t xPref ↦ g i (φ t xPref)) _ i _ (fun t ↦ ?_) (fun x ↦ ?_)
  · let w : (Fin t.1 → Fin m) → ℝ := fun xPref ↦ ∏ s : Fin t.1, (seqPrefix q t s).weights (xPref s)
    have hj := jensen_of_isSimplexConvexENNReal (hg i) w
      (fun xPref ↦ Finset.prod_nonneg fun s _ ↦ (seqPrefix q t s).weights_nonneg (xPref s))
      (by dsimp [w]; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun s _ ↦
        (seqPrefix q t s).total_of_fintype) (fun xPref ↦ φ t xPref)
      (expectedSkeletonStrategy φ t (seqPrefix q t))
      (fun k ↦ expectedSkeletonStrategy_weights_apply φ t (seqPrefix q t) k)
    have hw_ofReal : ∀ xPref : Fin t.1 → Fin m, ENNReal.ofReal (w xPref) =
        ∏ s : Fin t.1, p ⟨s.1, s.2.trans t.2⟩ (xPref s) := fun xPref ↦ by
      simp only [w, p, seqPrefix_apply]
      exact ENNReal.ofReal_prod_of_nonneg fun s _ ↦ (q ⟨s.1, s.2.trans t.2⟩).weights_nonneg _
    rw [sum_pi_prod_mul_prefix p hp t (fun xPref a ↦ if a = i then g i (φ t xPref) else 0),
      ← sum_prod_ite_eq (fun s a ↦ p ⟨s.1, s.2.trans t.2⟩ a) (fun xPref ↦ g i (φ t xPref)) (p t) i]
    exact (mul_le_mul_right hj _).trans_eq (congrArg (p t i * ·)
      (Finset.sum_congr rfl fun xPref _ ↦ congrArg (· * g i (φ t xPref)) (hw_ofReal xPref)))
  · exact (by rw [skeletonAccumLoss_def]; exact Finset.sum_congr rfl fun t _ ↦
      (convexLinearLoss_single _ _ _ _).symm : (∑ t : Fin T, _) = _).trans_le
      ((le_iSup (fun j ↦ skeletonAccumLoss (convexLinearLoss g) φ x j) i).trans
        (le_iSup (fun x' ↦ skeletonGameLoss (convexLinearLoss g) φ x') x))

/-- Minimax decisive reduction in $\mathbb{R}_{\ge 0}^\infty$: for `IsSimplexConvexENNReal`
losses `g`, the optimal house loss equals the infimum of `skeletonStrategyLoss`. -/
theorem optHouseLoss_convexLinear_eq_skeleton (m T : ℕ)
    {g : Fin m → Convexity.StdSimplex ℝ (Fin m) → ℝ≥0∞}
    (hg : ∀ i : Fin m, IsSimplexConvexENNReal (g i)) :
    optHouseLoss m T (convexLinearLoss g) =
      ⨅ φ : SkeletonStrategy m T, skeletonStrategyLoss (convexLinearLoss g) φ := by
  rw [optHouseLoss_def]; refine le_antisymm ?_ ?_
  · refine le_iInf fun φ ↦ (iInf_le (fun ψ ↦ strategyLoss (convexLinearLoss g) ψ)
      (expectedSkeletonStrategy φ)).trans ?_
    rw [strategyLoss_def]; exact iSup_le fun q ↦ gameLoss_expectedSkeleton_le hg φ q
  · exact le_iInf fun ψ ↦ (iInf_le (fun φ ↦ skeletonStrategyLoss (convexLinearLoss g) φ)
      (toSkeletonStrategy ψ)).trans (skeletonStrategyLoss_toSkeleton_le (convexLinearLoss g) ψ)
/-- Bookmaking specialization of `gameLoss_expectedSkeleton_le` for `bookmakingLossVec`. -/
theorem gameLoss_expectedSkeleton_bookmaking_le {m T : ℕ} (φ : SkeletonStrategy m T)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) : gameLoss bookmakingLossVec
      (expectedSkeletonStrategy φ) q ≤ skeletonStrategyLoss bookmakingLossVec φ := by
  rw [← convexLinearLoss_inv_eq_bookmakingLossVec]
  exact gameLoss_expectedSkeleton_le isSimplexConvexENNReal_inv_weight φ q
/-- Bookmaking specialization of `optHouseLoss_convexLinear_eq_skeleton`. -/
theorem optHouseLoss_bookmaking_eq_skeleton (m T : ℕ) : optHouseLoss m T bookmakingLossVec =
    ⨅ φ : SkeletonStrategy m T, skeletonStrategyLoss bookmakingLossVec φ := by
  rw [← convexLinearLoss_inv_eq_bookmakingLossVec]
  exact optHouseLoss_convexLinear_eq_skeleton m T isSimplexConvexENNReal_inv_weight

section SkeletonLossReal

/-- Real-valued accumulated loss of skeleton strategy `φ` against decisive `x` on outcome `i`. -/
def skeletonAccumRealLoss {m T : ℕ} (g : Fin m → (Fin m → ℝ) → ℝ)
    (φ : SkeletonStrategy m T) (x : Fin T → Fin m) (i : Fin m) : ℝ :=
  ∑ t : Fin T, convexLinearRealLoss g (φ t (seqPrefix x t)) (Convexity.StdSimplex.single (x t)) i
lemma skeletonAccumRealLoss_def {m T : ℕ} (g : Fin m → (Fin m → ℝ) → ℝ)
    (φ : SkeletonStrategy m T) (x : Fin T → Fin m) (i : Fin m) :
    skeletonAccumRealLoss g φ x i = ∑ t : Fin T,
      convexLinearRealLoss g (φ t (seqPrefix x t)) (Convexity.StdSimplex.single (x t)) i := rfl
/-- Real-valued worst-outcome game loss of skeleton `φ` against decisive `x` (`0 < m`). -/
def skeletonGameRealLoss {m T : ℕ} (hm : 0 < m) (g : Fin m → (Fin m → ℝ) → ℝ)
    (φ : SkeletonStrategy m T) (x : Fin T → Fin m) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ skeletonAccumRealLoss g φ x i)
lemma skeletonGameRealLoss_def {m T : ℕ} (hm : 0 < m) (g : Fin m → (Fin m → ℝ) → ℝ)
    (φ : SkeletonStrategy m T) (x : Fin T → Fin m) : skeletonGameRealLoss hm g φ x =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ skeletonAccumRealLoss g φ x i) := rfl
/-- Real-valued worst-case loss of skeleton `φ` over all decisive sequences `x` (`0 < m`). -/
def skeletonStrategyRealLoss {m T : ℕ} (hm : 0 < m) (g : Fin m → (Fin m → ℝ) → ℝ)
    (φ : SkeletonStrategy m T) : ℝ :=
  Finset.univ.sup' ⟨fun _ ↦ ⟨0, hm⟩, Finset.mem_univ _⟩ (fun x ↦ skeletonGameRealLoss hm g φ x)
lemma skeletonStrategyRealLoss_def {m T : ℕ} (hm : 0 < m) (g : Fin m → (Fin m → ℝ) → ℝ)
    (φ : SkeletonStrategy m T) :
    skeletonStrategyRealLoss hm g φ = Finset.univ.sup' ⟨fun _ ↦ ⟨0, hm⟩, Finset.mem_univ _⟩
      (fun x ↦ skeletonGameRealLoss hm g φ x) := rfl
lemma skeletonGameRealLoss_le_skeletonStrategyRealLoss {m T : ℕ} (hm : 0 < m)
    (g : Fin m → (Fin m → ℝ) → ℝ) (φ : SkeletonStrategy m T) (x : Fin T → Fin m) :
    skeletonGameRealLoss hm g φ x ≤ skeletonStrategyRealLoss hm g φ :=
  Finset.le_sup' (fun x' ↦ skeletonGameRealLoss hm g φ x') (Finset.mem_univ x)
private lemma accumRealLoss_decisiveBetSeq {m T : ℕ} (g : Fin m → (Fin m → ℝ) → ℝ)
    (φ : HouseStrategy m T) (x : Fin T → Fin m) (i : Fin m) :
    accumRealLoss g φ (decisiveBetSeq x) i =
      skeletonAccumRealLoss g (toSkeletonStrategy φ) x i := by
  rw [accumRealLoss_def, skeletonAccumRealLoss_def]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [seqPrefix_decisiveBetSeq, decisiveBetSeq_apply, toSkeletonStrategy_apply]
private lemma gameRealLoss_decisiveBetSeq {m T : ℕ} (hm : 0 < m)
    (g : Fin m → (Fin m → ℝ) → ℝ) (φ : HouseStrategy m T) (x : Fin T → Fin m) :
    gameRealLoss hm g φ (decisiveBetSeq x) =
      skeletonGameRealLoss hm g (toSkeletonStrategy φ) x := by
  rw [gameRealLoss_def, skeletonGameRealLoss_def]
  exact congrArg (Finset.univ.sup' _) (funext fun i ↦ accumRealLoss_decisiveBetSeq g φ x i)

/-- Real-valued performance bound for `expectedSkeletonStrategy` when `0 < m` and each `g_i` is
convex on `Set.univ`. -/
theorem gameRealLoss_expectedSkeleton_le {m T : ℕ} (hm : 0 < m)
    {g : Fin m → (Fin m → ℝ) → ℝ} (hg : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (φ : SkeletonStrategy m T) (q : Fin T → Convexity.StdSimplex ℝ (Fin m)) :
    gameRealLoss hm g (expectedSkeletonStrategy φ) q ≤ skeletonStrategyRealLoss hm g φ := by
  rw [gameRealLoss_def]; refine Finset.sup'_le _ _ fun i _ ↦ ?_; rw [accumRealLoss_def]
  let p : Fin T → Fin m → ℝ := fun s a ↦ (q s).weights a
  have hp : ∀ s : Fin T, ∑ a : Fin m, p s a = 1 := fun s ↦ (q s).total_of_fintype
  refine sum_le_of_sum_pi_prod_le (fun _ _ _ hc h ↦ mul_le_mul_of_nonneg_left h hc) p hp
    (fun x ↦ Finset.prod_nonneg fun s _ ↦ (q s).weights_nonneg (x s))
    (fun t xPref ↦ g i (φ t xPref).weights) _ i _ (fun t ↦ ?_) (fun x ↦ ?_)
  · let w : (Fin t.1 → Fin m) → ℝ := fun xPref ↦ ∏ s : Fin t.1, (seqPrefix q t s).weights (xPref s)
    have hcomb_w : (expectedSkeletonStrategy φ t (seqPrefix q t)).weights =
        ∑ xPref : Fin t.1 → Fin m, w xPref • ((φ t xPref).weights : Fin m → ℝ) := by
      ext k; rw [expectedSkeletonStrategy_weights_apply]; simp [w, smul_eq_mul]
    have hj : g i (expectedSkeletonStrategy φ t (seqPrefix q t)).weights ≤
        ∑ xPref : Fin t.1 → Fin m, (∏ s : Fin t.1, p ⟨s.1, s.2.trans t.2⟩ (xPref s)) *
          g i (φ t xPref).weights := by
      have hj0 := (hg i).map_sum_le (p := fun xPref ↦ ((φ t xPref).weights : Fin m → ℝ))
        (fun xPref _ ↦ Finset.prod_nonneg fun s _ ↦ (seqPrefix q t s).weights_nonneg (xPref s))
        (by dsimp [w]; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun s _ ↦
          (seqPrefix q t s).total_of_fintype) (fun xPref _ ↦ Set.mem_univ (φ t xPref).weights)
      rw [hcomb_w]; simpa only [smul_eq_mul, w, p, seqPrefix_apply] using hj0
    rw [sum_pi_prod_mul_prefix p hp t (fun xPref a ↦ if a = i then g i (φ t xPref).weights else 0),
      ← sum_prod_ite_eq (fun s a ↦ p ⟨s.1, s.2.trans t.2⟩ a)
        (fun xPref ↦ g i (φ t xPref).weights) (p t) i]
    exact mul_le_mul_of_nonneg_left hj ((q t).weights_nonneg i)
  · exact (by rw [skeletonAccumRealLoss_def]; exact Finset.sum_congr rfl fun t _ ↦
      (convexLinearRealLoss_single _ _ _ _).symm : (∑ t : Fin T, _) = _).trans_le
      ((Finset.le_sup' (fun j ↦ skeletonAccumRealLoss g φ x j) (Finset.mem_univ i)).trans
        (skeletonGameRealLoss_le_skeletonStrategyRealLoss hm g φ x))

/-- Minimax decisive reduction in $\mathbb{R}$: for `0 < m` and convex coordinate losses `g`,
the real-valued optimal house loss equals the infimum of `skeletonStrategyRealLoss`. -/
theorem optHouseRealLoss_eq_skeleton {m : ℕ} (hm : 0 < m) (T : ℕ)
    {g : Fin m → (Fin m → ℝ) → ℝ} (hg : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i)) :
    optHouseRealLoss hm T g = sInf (Set.range (skeletonStrategyRealLoss hm g (T := T))) := by
  let q0 : Fin T → Convexity.StdSimplex ℝ (Fin m) := fun _ ↦ Convexity.StdSimplex.single ⟨0, hm⟩
  have h_bdd_skel : BddBelow (Set.range (skeletonStrategyRealLoss hm g (T := T))) := by
    obtain ⟨C, hC⟩ := exists_abs_gameRealLoss_le (T := T) hm hg
    let x0 : Fin T → Fin m := fun _ ↦ ⟨0, hm⟩; refine ⟨-C, ?_⟩; rintro _ ⟨φ, rfl⟩
    have h1 := (abs_le.mp (hC (expectedSkeletonStrategy φ) (decisiveBetSeq x0))).1
    have h2 : gameRealLoss hm g (expectedSkeletonStrategy φ) (decisiveBetSeq x0) =
        skeletonGameRealLoss hm g φ x0 := by
      rw [gameRealLoss_decisiveBetSeq, toSkeletonStrategy_expectedSkeletonStrategy]
    exact h1.trans (h2 ▸ skeletonGameRealLoss_le_skeletonStrategyRealLoss hm g φ x0)
  rw [optHouseRealLoss_def]; refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨fun _ _ ↦ Convexity.StdSimplex.single ⟨0, hm⟩, rfl⟩⟩ ?_
    rintro _ ⟨φ, rfl⟩
    refine (csInf_le (bddBelow_strategyRealLoss hm hg) ⟨expectedSkeletonStrategy φ, rfl⟩).trans ?_
    rw [strategyRealLoss_def]; exact csSup_le ⟨_, ⟨q0, rfl⟩⟩
      (by rintro _ ⟨q, rfl⟩; exact gameRealLoss_expectedSkeleton_le hm hg φ q)
  · refine le_csInf ⟨_, ⟨fun _ _ ↦ Convexity.StdSimplex.single ⟨0, hm⟩, rfl⟩⟩ ?_
    rintro _ ⟨ψ, rfl⟩; refine (csInf_le h_bdd_skel ⟨toSkeletonStrategy ψ, rfl⟩).trans ?_
    rw [skeletonStrategyRealLoss_def]; refine Finset.sup'_le _ _ fun x _ ↦ ?_
    rw [← gameRealLoss_decisiveBetSeq]; exact gameRealLoss_le_strategyRealLoss hm hg ψ _

end SkeletonLossReal

end DecisiveReductionTheorems

section BinarySkeletonReduction

/-- A $T$-round binary skeleton house strategy mapping decisive binary prefixes to `[0, 1]`. -/
abbrev BinarySkeletonStrategy (T : ℕ) : Type :=
  (t : Fin T) → (Fin t.1 → Bool) → Set.Icc (0 : ℝ) 1

/-- Canonical equivalence between `SkeletonStrategy 2 T` and `BinarySkeletonStrategy T`. -/
def binarySkeletonEquiv (T : ℕ) : SkeletonStrategy 2 T ≃ BinarySkeletonStrategy T where
  toFun φ t x := Convexity.StdSimplex.equivIcc (φ t (fun s ↦ boolToFin (x s)))
  invFun r t x := Convexity.StdSimplex.equivIcc.symm (r t (fun s ↦ finToBool (x s)))
  left_inv φ := by ext t x i; simp
  right_inv r := by ext t x; simp
@[simp] lemma binarySkeletonEquiv_apply {T : ℕ} (φ : SkeletonStrategy 2 T) (t : Fin T)
    (x : Fin t.1 → Bool) : binarySkeletonEquiv T φ t x =
      Convexity.StdSimplex.equivIcc (φ t (fun s ↦ boolToFin (x s))) := rfl
@[simp] lemma binarySkeletonEquiv_symm_apply {T : ℕ} (r : BinarySkeletonStrategy T) (t : Fin T)
    (x : Fin t.1 → Fin 2) : (binarySkeletonEquiv T).symm r t x =
      Convexity.StdSimplex.equivIcc.symm (r t (fun s ↦ finToBool (x s))) := rfl

/-- The expected binary strategy $\overline{r}_t(q^{<t}) = \mathbb{E}[r_t(X^{<t})]$ induced by
a binary skeleton strategy `r : BinarySkeletonStrategy T`. -/
def expectedBinaryStrategy {T : ℕ} (r : BinarySkeletonStrategy T) : BinaryStrategy T :=
  binaryHouseEquiv T (expectedSkeletonStrategy ((binarySkeletonEquiv T).symm r))
lemma expectedBinaryStrategy_def {T : ℕ} (r : BinarySkeletonStrategy T) : expectedBinaryStrategy r =
    binaryHouseEquiv T (expectedSkeletonStrategy ((binarySkeletonEquiv T).symm r)) := rfl

private lemma stdSimplex_equivIcc_symm_weights_zero (p : Set.Icc (0 : ℝ) 1) :
    (Convexity.StdSimplex.equivIcc.symm p).weights 0 = 1 - (p : ℝ) := by
  simp [Convexity.StdSimplex.equivIcc, Convexity.StdSimplex.duple]
private lemma stdSimplex_equivIcc_symm_weights_one (p : Set.Icc (0 : ℝ) 1) :
    (Convexity.StdSimplex.equivIcc.symm p).weights 1 = (p : ℝ) := by
  simp [Convexity.StdSimplex.equivIcc]

/-- Explicit Bernoulli product-sum expansion of `expectedBinaryStrategy`. -/
theorem expectedBinaryStrategy_coe_apply {T : ℕ} (r : BinarySkeletonStrategy T) (t : Fin T)
    (q : Fin t.1 → Set.Icc (0 : ℝ) 1) : (expectedBinaryStrategy r t q : ℝ) = ∑ x : Fin t.1 → Bool,
      (∏ s : Fin t.1, if x s then (q s : ℝ) else 1 - (q s : ℝ)) * (r t x : ℝ) := by
  rw [expectedBinaryStrategy_def, binaryHouseEquiv_apply]
  change (expectedSkeletonStrategy ((binarySkeletonEquiv T).symm r) t
    (fun s ↦ Convexity.StdSimplex.equivIcc.symm (q s))).weights 1 = _
  rw [expectedSkeletonStrategy_weights_apply]
  let e : (Fin t.1 → Bool) ≃ (Fin t.1 → Fin 2) := Equiv.piCongrRight fun _ ↦ boolFinEquiv
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprod : (∏ s : Fin t.1, (Convexity.StdSimplex.equivIcc.symm (q s)).weights (e x s)) =
      ∏ s : Fin t.1, if x s then (q s : ℝ) else 1 - (q s : ℝ) := Finset.prod_congr rfl fun s _ ↦ by
    change (Convexity.StdSimplex.equivIcc.symm (q s)).weights (boolToFin (x s)) = _
    cases x s <;> simp [stdSimplex_equivIcc_symm_weights_zero, stdSimplex_equivIcc_symm_weights_one]
  rw [hprod, show (((binarySkeletonEquiv T).symm r) t (e x)).weights 1 = (r t x : ℝ) from by
    rw [binarySkeletonEquiv_symm_apply, stdSimplex_equivIcc_symm_weights_one]
    congr 2; ext s; simp [e]]

/-- Probabilistic expectation representation of `expectedBinaryStrategy` with respect to the
product of independent `bernoulliMeasure` distributions. -/
theorem expectedBinaryStrategy_coe_eq_integral {T : ℕ} (r : BinarySkeletonStrategy T) (t : Fin T)
    (q : Fin t.1 → Set.Icc (0 : ℝ) 1) : (expectedBinaryStrategy r t q : ℝ) =
      ∫ x : Fin t.1 → Bool, (r t x : ℝ) ∂(MeasureTheory.Measure.pi fun s ↦
        ProbabilityTheory.bernoulliMeasure true false (q s)) := by
  rw [expectedBinaryStrategy_coe_apply, MeasureTheory.integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_singleton,
    ENNReal.toReal_prod]
  congr 1; refine Finset.prod_congr rfl fun s _ ↦ ?_; rw [← MeasureTheory.measureReal_def]
  cases x s
  · rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false)
      (q s) (MeasurableSet.singleton false) (by simp) (by simp)]; simp
  · rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false)
      (q s) (MeasurableSet.singleton true) (by simp) (by simp)]; simp

/-- Decisive binary skeleton accumulated loss on outcome `0` in $\mathbb{R}_{\ge 0}^\infty$. -/
def binarySkeletonAccumZero {T : ℕ} (r : BinarySkeletonStrategy T) (x : Fin T → Bool) : ℝ≥0∞ :=
  ∑ t : Fin T, (if x t then (0 : ℝ≥0∞) else 1) / ENNReal.ofReal (1 - (r t (seqPrefix x t) : ℝ))
lemma binarySkeletonAccumZero_def {T : ℕ} (r : BinarySkeletonStrategy T) (x : Fin T → Bool) :
    binarySkeletonAccumZero r x = ∑ t : Fin T,
      (if x t then (0 : ℝ≥0∞) else 1) / ENNReal.ofReal (1 - (r t (seqPrefix x t) : ℝ)) := rfl
/-- Decisive binary skeleton accumulated loss on outcome `1` in $\mathbb{R}_{\ge 0}^\infty$. -/
def binarySkeletonAccumOne {T : ℕ} (r : BinarySkeletonStrategy T) (x : Fin T → Bool) : ℝ≥0∞ :=
  ∑ t : Fin T, (if x t then (1 : ℝ≥0∞) else 0) / ENNReal.ofReal (r t (seqPrefix x t) : ℝ)
lemma binarySkeletonAccumOne_def {T : ℕ} (r : BinarySkeletonStrategy T) (x : Fin T → Bool) :
    binarySkeletonAccumOne r x =
      ∑ t : Fin T, (if x t then (1 : ℝ≥0∞) else 0) / ENNReal.ofReal (r t (seqPrefix x t) : ℝ) := rfl
/-- Binary skeleton game loss against decisive sequence `x`. -/
def binarySkeletonGameLoss {T : ℕ} (r : BinarySkeletonStrategy T) (x : Fin T → Bool) : ℝ≥0∞ :=
  max (binarySkeletonAccumZero r x) (binarySkeletonAccumOne r x)
lemma binarySkeletonGameLoss_def {T : ℕ} (r : BinarySkeletonStrategy T) (x : Fin T → Bool) :
    binarySkeletonGameLoss r x = max (binarySkeletonAccumZero r x) (binarySkeletonAccumOne r x) :=
  rfl
/-- Worst-case decisive loss of a binary skeleton strategy `r : BinarySkeletonStrategy T`. -/
def binarySkeletonStrategyLoss {T : ℕ} (r : BinarySkeletonStrategy T) : ℝ≥0∞ :=
  ⨆ x : Fin T → Bool, binarySkeletonGameLoss r x
lemma binarySkeletonStrategyLoss_def {T : ℕ} (r : BinarySkeletonStrategy T) :
    binarySkeletonStrategyLoss r = ⨆ x : Fin T → Bool, binarySkeletonGameLoss r x := rfl
private lemma seqPrefix_finToBool_boolToFin {T : ℕ} (x : Fin T → Bool) (t : Fin T) :
    (fun s : Fin t.1 ↦ finToBool (seqPrefix (fun k ↦ boolToFin (x k)) t s)) = seqPrefix x t := by
  ext s; simp [seqPrefix_apply]
private lemma skeletonAccumLoss_zero_binary_eq {T : ℕ} (r : BinarySkeletonStrategy T)
    (x : Fin T → Bool) : skeletonAccumLoss bookmakingLossVec ((binarySkeletonEquiv T).symm r)
      (fun s ↦ boolToFin (x s)) 0 = binarySkeletonAccumZero r x := by
  rw [skeletonAccumLoss_def, binarySkeletonAccumZero_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [bookmakingLossVec_def, binarySkeletonEquiv_symm_apply, stdSimplex_equivIcc_symm_weights_zero,
    seqPrefix_finToBool_boolToFin]; cases x t <;> simp
private lemma skeletonAccumLoss_one_binary_eq {T : ℕ} (r : BinarySkeletonStrategy T)
    (x : Fin T → Bool) : skeletonAccumLoss bookmakingLossVec ((binarySkeletonEquiv T).symm r)
      (fun s ↦ boolToFin (x s)) 1 = binarySkeletonAccumOne r x := by
  rw [skeletonAccumLoss_def, binarySkeletonAccumOne_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [bookmakingLossVec_def, binarySkeletonEquiv_symm_apply, stdSimplex_equivIcc_symm_weights_one,
    seqPrefix_finToBool_boolToFin]; cases x t <;> simp
/-- Exact identification of `skeletonGameLoss` in `m = 2` with `binarySkeletonGameLoss`. -/
theorem skeletonGameLoss_binary_eq {T : ℕ} (r : BinarySkeletonStrategy T) (x : Fin T → Bool) :
    skeletonGameLoss bookmakingLossVec ((binarySkeletonEquiv T).symm r)
        (fun s ↦ boolToFin (x s)) = binarySkeletonGameLoss r x := by
  rw [skeletonGameLoss_def, binarySkeletonGameLoss_def, ← skeletonAccumLoss_zero_binary_eq,
    ← skeletonAccumLoss_one_binary_eq]
  refine le_antisymm (iSup_le fun i ↦ ?_) (max_le
    (le_iSup (fun i ↦ skeletonAccumLoss bookmakingLossVec ((binarySkeletonEquiv T).symm r)
      (fun s ↦ boolToFin (x s)) i) 0)
    (le_iSup (fun i ↦ skeletonAccumLoss bookmakingLossVec ((binarySkeletonEquiv T).symm r)
      (fun s ↦ boolToFin (x s)) i) 1))
  fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
/-- Exact identification of `skeletonStrategyLoss` in `m = 2` with `binarySkeletonStrategyLoss`. -/
theorem skeletonStrategyLoss_binary_eq {T : ℕ} (r : BinarySkeletonStrategy T) :
    skeletonStrategyLoss bookmakingLossVec ((binarySkeletonEquiv T).symm r) =
      binarySkeletonStrategyLoss r := by
  rw [skeletonStrategyLoss_def, binarySkeletonStrategyLoss_def]
  let e : (Fin T → Bool) ≃ (Fin T → Fin 2) := Equiv.piCongrRight fun _ ↦ boolFinEquiv
  rw [← e.iSup_comp]; exact iSup_congr fun x ↦ skeletonGameLoss_binary_eq r x
/-- Binary continuous-bet performance bound for `expectedBinaryStrategy`: against any bet
sequence `q : Fin T → Set.Icc (0 : ℝ) 1`, the expected binary strategy incurs loss at most the
worst-case decisive skeleton loss of `r`. -/
theorem binaryGameLoss_expectedBinaryStrategy_le {T : ℕ} (r : BinarySkeletonStrategy T)
    (q : Fin T → Set.Icc (0 : ℝ) 1) :
    binaryGameLoss (expectedBinaryStrategy r) q ≤ binarySkeletonStrategyLoss r := by
  let qSimp : Fin T → Convexity.StdSimplex ℝ (Fin 2) :=
    fun t ↦ Convexity.StdSimplex.equivIcc.symm (q t)
  rw [expectedBinaryStrategy_def, show q = fun t ↦ Convexity.StdSimplex.equivIcc (qSimp t) from
    funext fun t ↦ by simp [qSimp], ← gameLoss_binary_eq]
  exact (gameLoss_expectedSkeleton_bookmaking_le _ qSimp).trans_eq
    (skeletonStrategyLoss_binary_eq r)
/-- Binary decisive reduction: `binaryOptHouseLoss T` equals the infimum of
`binarySkeletonStrategyLoss r` over binary skeleton strategies `r : BinarySkeletonStrategy T`. -/
theorem binaryOptHouseLoss_eq_skeleton (T : ℕ) :
    binaryOptHouseLoss T = ⨅ r : BinarySkeletonStrategy T, binarySkeletonStrategyLoss r := by
  rw [← optHouseLoss_two_eq_binaryOptHouseLoss, optHouseLoss_bookmaking_eq_skeleton,
    ← (binarySkeletonEquiv T).symm.iInf_comp]
  exact iInf_congr fun r ↦ skeletonStrategyLoss_binary_eq r
end BinarySkeletonReduction
end Papers.«arxiv_2501_06923»
