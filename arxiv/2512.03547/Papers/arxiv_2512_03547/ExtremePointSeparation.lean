module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Clarke, Bartolomeo Stellato,
   "Learning-Based Hierarchical Approach for Fast Mixed-Integer Optimization", arXiv:2512.03547,
   https://arxiv.org/abs/2512.03547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03547.SurrogateLoss
public import Mathlib.Analysis.Convex.Exposed

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Exposed-Point Separation, Counterexamples to Lemma 3.1, and Theorem 3.1(4)

Formalizes `Lemma 3.1` and `Theorem 3.1(4)`
from Section 3 of Clarke and Stellato (`arXiv:2512.03547`), together with explicit counterexamples
clarifying the exact geometric and topological hypotheses.

## Main declarations

- `mem_exposedPoints_iff_exists_dotProduct`, `mem_exposedPoints_iff_mem_exposedPoints_convexHull`:
  dot-product and convex-hull characterizations of exposed points in `n → ℝ`.
- `lemma_sharpmin_repaired`: repaired `Lemma 3.1` under `xStar ∈ X.exposedPoints ℝ`.
- `stadiumSet`, `stadiumCost`, `counterexample_lemma_sharpmin`: 2D compact convex counterexample
  showing the original `Lemma 3.1` fails at a non-exposed extreme point even for convex `X` and
  smooth strictly convex `g`.
- `exists_genLoss_lt_of_extremePoints_convexHull`, `exists_genLoss_lt_of_convex_extremePoints`,
  `exists_genLoss_lt_of_exposedPoints`, `exists_gspoPlusLoss_lt_of_extremePoints_convexHull`:
  full proof of `Theorem 3.1(4)` for all `xStar ∈ (convexHull ℝ X).extremePoints ℝ` on compact
  sets without requiring exposedness.
- `counterexample_theorem_derivative5_noncompact`,
  `counterexample_theorem_derivative5_nonconvex_extremePoints`: sharpness counterexamples showing
  neither compactness of `X` nor convex-hull extremality can be dropped.
- `stadiumSet_thm_derivative5_positive`, `simplexVertices2_lemma_sharpmin_witness`: concrete
  positive witnesses demonstrating `Theorem 3.1(4)` at the non-exposed extreme point `![0, 0]` of
  `stadiumSet` and instantiating `lemma_sharpmin_repaired` at the exposed vertex `![1, 0]` of
  `simplexVertices2`.

## Source correspondence

Read against `main_arxiv.tex` (`arXiv:2512.03547`):
- `Theorem 3.1(4)` (`\label{thm:derivative:5}`, lines 600, 655–660).
- `Lemma 3.1` (`\label{lemma:sharpmin}`, lines 605–627).

## Formalization Notes

- `Lemma 3.1` (`\label{lemma:sharpmin}`, lines 605–627): the statement assumes only that
  `xStar` is an extreme point of compact `X` and argues in line 616 that `xStar` uniquely minimizes
  some linear functional on `X` (the definition of an exposed point). This fails at non-exposed
  extreme points, even for compact convex `X ⊆ ℝ²` and `g(x) = x₀² + x₁²`
  (`counterexample_lemma_sharpmin`); the lemma holds under `xStar ∈ X.exposedPoints ℝ`
  (`lemma_sharpmin_repaired`). Because `Theorem 3.1(4)` invokes `Lemma 3.1` (lines 657–659), its
  proof also breaks at non-exposed extreme points, though the conclusion of `Theorem 3.1(4)`
  remains true for every `xStar ∈ (convexHull ℝ X).extremePoints ℝ` on compact `X` via convex
  separation of the hypograph (`exists_genLoss_lt_of_extremePoints_convexHull`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_03547

open Set

/-! ### Exposed-Point Characterizations in Finite-Dimensional Euclidean Vectors -/

section ExposedPoints

private def dotDual {n : Type*} [Fintype n] (c : n → ℝ) : StrongDual ℝ (n → ℝ) where
  toFun x := c ⬝ᵥ x
  map_add' x y := dotProduct_add c x y
  map_smul' a x := by
    change c ⬝ᵥ (a • x) = a * (c ⬝ᵥ x)
    rw [dotProduct_smul, smul_eq_mul]
  cont := by
    simp only [dotProduct]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_apply i)

private def eVec {n : Type*} [DecidableEq n] (i : n) : n → ℝ :=
  fun j ↦ if i = j then 1 else 0

private lemma eq_sum_eVec {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℝ) :
    x = ∑ i : n, x i • eVec i := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma prod_eq_sum_eVec {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    (v, (0 : ℝ)) = ∑ i : n, v i • (eVec i, (0 : ℝ)) := by
  ext j
  · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero, Finset.sum_const_zero]

/-- A point `xStar ∈ X` is an exposed point of `X ⊆ ℝ^n` iff some vector `cTilde` attains its
strict minimum on `X` uniquely at `xStar`. -/
theorem mem_exposedPoints_iff_exists_dotProduct {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} {xStar : n → ℝ} :
    xStar ∈ X.exposedPoints ℝ ↔
      xStar ∈ X ∧ ∃ cTilde : n → ℝ, ∀ x ∈ X, x ≠ xStar → cTilde ⬝ᵥ xStar < cTilde ⬝ᵥ x := by
  classical
  rw [exposed_point_def]
  refine and_congr_right fun hxStar ↦ ⟨fun ⟨l, hl⟩ ↦ ?_, fun ⟨cTilde, hc⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ -(l (eVec i)), fun x hx hne ↦ ?_⟩
    have hl_eq : ∀ z : n → ℝ, l z = -((fun i ↦ -(l (eVec i))) ⬝ᵥ z) := fun z ↦ by
      conv_lhs => rw [eq_sum_eVec z, map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, neg_mul, Finset.sum_neg_distrib, neg_neg]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hle : l x ≤ l xStar := (hl x hx).1
    have hnot : ¬ l xStar ≤ l x := fun hge ↦ hne ((hl x hx).2 hge)
    have hlt : l x < l xStar := lt_iff_le_not_ge.mpr ⟨hle, hnot⟩
    rw [hl_eq x, hl_eq xStar] at hlt
    linarith
  · refine ⟨dotDual (-cTilde), fun y hy ↦ ⟨?_, fun hge ↦ ?_⟩⟩
    · change (-cTilde) ⬝ᵥ y ≤ (-cTilde) ⬝ᵥ xStar
      rw [neg_dotProduct, neg_dotProduct]
      by_cases h : y = xStar
      · rw [h]
      · exact neg_le_neg (hc y hy h).le
    · by_contra hne
      have h1 : cTilde ⬝ᵥ xStar < cTilde ⬝ᵥ y := hc y hy hne
      change (-cTilde) ⬝ᵥ xStar ≤ (-cTilde) ⬝ᵥ y at hge
      rw [neg_dotProduct, neg_dotProduct] at hge
      linarith

/-- Exposed points of `X` coincide with points of `X` that are exposed in `convexHull ℝ X`. -/
theorem mem_exposedPoints_iff_mem_exposedPoints_convexHull {n : Type*}
    {X : Set (n → ℝ)} {xStar : n → ℝ} :
    xStar ∈ X.exposedPoints ℝ ↔ xStar ∈ X ∧ xStar ∈ (convexHull ℝ X).exposedPoints ℝ := by
  classical
  rw [exposed_point_def, exposed_point_def]
  refine ⟨fun ⟨hxStar, l, hl⟩ ↦ ⟨hxStar, subset_convexHull ℝ X hxStar, l, fun y hy ↦ ?_⟩,
    fun ⟨hxStar, _, l, hl⟩ ↦ ⟨hxStar, l, fun x hx ↦ hl x (subset_convexHull ℝ X hx)⟩⟩
  obtain ⟨ι, _, z, w, hzs, _, hwpos, hwsum, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hle : ∀ i : ι, l (z i) ≤ l xStar := fun i ↦ (hl (z i) (hzs (mem_range_self i))).1
  have hsum_le : l (∑ i : ι, w i • z i) ≤ l xStar := by
    rw [map_sum]
    calc ∑ i : ι, l (w i • z i) = ∑ i : ι, w i * l (z i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      _ ≤ ∑ i : ι, w i * l xStar :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hwpos i).le
      _ = (∑ i : ι, w i) * l xStar := by rw [Finset.sum_mul]
      _ = l xStar := by rw [hwsum, one_mul]
  refine ⟨hsum_le, fun hge ↦ ?_⟩
  have hdiff0 : ∑ i : ι, w i * (l xStar - l (z i)) = 0 := by
    have heq : ∑ i : ι, w i * (l xStar - l (z i)) = l xStar - l (∑ i : ι, w i • z i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum, one_mul, map_sum,
        map_smul, smul_eq_mul]
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hwpos i).le (sub_nonneg.mpr (hle i))).mp hdiff0
  have hz_eq : ∀ i : ι, z i = xStar := fun i ↦ by
    rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with hw0 | hdiff
    · exact absurd hw0 (hwpos i).ne'
    · exact (hl (z i) (hzs (mem_range_self i))).2 (by linarith)
  calc ∑ i : ι, w i • z i = ∑ i : ι, w i • xStar := Finset.sum_congr rfl fun i _ ↦ by rw [hz_eq i]
    _ = (∑ i : ι, w i) • xStar := Finset.sum_smul.symm
    _ = xStar := by rw [hwsum, one_smul]

end ExposedPoints

/-! ### Repaired Lemma 3.1 and Non-Exposed Extreme Point Counterexample -/

section LemmaSharpmin

/-- Repaired `Lemma 3.1`: for a compact set `X`, upper cost `g`
satisfying `CostAssumption X g xStar`, and an **exposed** point `xStar ∈ X.exposedPoints ℝ`,
for every `ε > 0` there exists `c` minimized at `xStar` on `X` satisfying
`g x - g xStar - ε ≤ c ⬝ᵥ (x - xStar)` for all `x ∈ X`. -/
theorem lemma_sharpmin_repaired {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hcomp : IsCompact X) {g : (n → ℝ) → ℝ} {xStar : n → ℝ}
    (hcost : CostAssumption X g xStar) (hexp : xStar ∈ X.exposedPoints ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : n → ℝ, IsMinOn (fun x ↦ c ⬝ᵥ x) X xStar ∧
      ∀ x ∈ X, g x - g xStar - ε ≤ c ⬝ᵥ (x - xStar) := by
  obtain ⟨hxStar, cTilde, hcTilde⟩ := mem_exposedPoints_iff_exists_dotProduct.mp hexp
  obtain ⟨U, hUopen, hUeq⟩ := upperSemicontinuousOn_iff_preimage_Iio.mp hcost.upperSemicontinuous
    (g xStar + ε)
  have hxStarU : xStar ∈ U := by
    have hxmem : xStar ∈ X ∩ g ⁻¹' Set.Iio (g xStar + ε) :=
      ⟨hxStar, by change g xStar < g xStar + ε; linarith⟩
    rw [hUeq] at hxmem
    exact hxmem.2
  have hgU : ∀ x ∈ X, x ∈ U → g x < g xStar + ε := fun x hx hxU ↦ by
    have hmem : x ∈ X ∩ U := ⟨hx, hxU⟩
    rw [← hUeq] at hmem
    exact hmem.2
  by_cases hSne : (X \ U).Nonempty
  · have hScomp : IsCompact (X \ U) := hcomp.diff hUopen
    have hcont : Continuous (fun x : n → ℝ ↦ cTilde ⬝ᵥ (x - xStar)) := by
      simp only [dotProduct, Pi.sub_apply]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul ((continuous_apply i).sub continuous_const)
    obtain ⟨x₀, hx₀S, hx₀min⟩ := hScomp.exists_isMinOn hSne hcont.continuousOn
    have hx₀ne : x₀ ≠ xStar := fun h ↦ hx₀S.2 (h ▸ hxStarU)
    have hδ : 0 < cTilde ⬝ᵥ (x₀ - xStar) := by
      rw [dotProduct_sub]
      exact sub_pos.mpr (hcTilde x₀ hx₀S.1 hx₀ne)
    obtain ⟨M, hM⟩ := hcost.bddAbove
    set δ : ℝ := cTilde ⬝ᵥ (x₀ - xStar)
    set C : ℝ := max (M - g xStar - ε) 0
    have hC : 0 ≤ C := le_max_right _ _
    refine ⟨(C / δ) • cTilde, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · change ((C / δ) • cTilde) ⬝ᵥ xStar ≤ ((C / δ) • cTilde) ⬝ᵥ x
      rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      by_cases hxx : x = xStar
      · rw [hxx]
      · exact mul_le_mul_of_nonneg_left (hcTilde x hx hxx).le (div_nonneg hC hδ.le)
    · rw [smul_dotProduct, smul_eq_mul]
      by_cases hxU : x ∈ U
      · have h1 : g x - g xStar - ε ≤ 0 := by linarith [hgU x hx hxU]
        have h2 : 0 ≤ cTilde ⬝ᵥ (x - xStar) := by
          rw [dotProduct_sub]
          by_cases hxx : x = xStar
          · rw [hxx, sub_self]
          · exact sub_nonneg.mpr (hcTilde x hx hxx).le
        exact h1.trans (mul_nonneg (div_nonneg hC hδ.le) h2)
      · have hδx : δ ≤ cTilde ⬝ᵥ (x - xStar) := hx₀min ⟨hx, hxU⟩
        have hgx : g x ≤ M := hM ⟨x, hx, rfl⟩
        calc g x - g xStar - ε ≤ M - g xStar - ε := by linarith
          _ ≤ C := le_max_left _ _
          _ = (C / δ) * δ := by rw [div_mul_cancel₀ _ hδ.ne']
          _ ≤ (C / δ) * (cTilde ⬝ᵥ (x - xStar)) :=
              mul_le_mul_of_nonneg_left hδx (div_nonneg hC hδ.le)
  · refine ⟨0, fun _ _ ↦ by simp, fun x hx ↦ ?_⟩
    rw [zero_dotProduct]
    have hxU : x ∈ U := by
      by_contra hxnot
      exact hSne ⟨x, hx, hxnot⟩
    linarith [hgU x hx hxU]

/-- Compact convex 2D stadium `[-1, 0] × [0, 1] ∪ {(x₀, x₁) | 0 ≤ x₀ ∧ x₀² + (x₁ - 1/2)² ≤ 1/4}`,
for which `(0, 0)` is an extreme point that is not exposed. -/
def stadiumSet : Set (Fin 2 → ℝ) :=
  {x | (-1 ≤ x 0 ∧ x 0 ≤ 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
    (0 ≤ x 0 ∧ x 0 ^ 2 + (x 1 - 1 / 2) ^ 2 ≤ 1 / 4)}

/-- Strictly convex quadratic cost `x₀² + x₁²` minimized uniquely at `(0, 0)`. -/
def stadiumCost (x : Fin 2 → ℝ) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2

private lemma stadiumSet_snd_nonneg {x : Fin 2 → ℝ} (hx : x ∈ stadiumSet) : 0 ≤ x 1 := by
  rcases hx with ⟨_, _, hx1, _⟩ | ⟨_, hball⟩
  · exact hx1
  · nlinarith

private lemma stadiumSet_snd_le_one {x : Fin 2 → ℝ} (hx : x ∈ stadiumSet) : x 1 ≤ 1 := by
  rcases hx with ⟨_, _, _, hx1⟩ | ⟨_, hball⟩
  · exact hx1
  · nlinarith

private lemma stadiumSet_fst_abs_le_one {x : Fin 2 → ℝ} (hx : x ∈ stadiumSet) : |x 0| ≤ 1 := by
  rcases hx with ⟨hlo, hhi, _, _⟩ | ⟨_, hball⟩
  · exact abs_le.mpr ⟨hlo, by linarith⟩
  · exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma stadiumSet_fst_le_zero_of_snd_eq_zero {x : Fin 2 → ℝ} (hx : x ∈ stadiumSet)
    (hx1 : x 1 = 0) : x 0 ≤ 0 := by
  rcases hx with ⟨_, hhi, _, _⟩ | ⟨_, hball⟩
  · exact hhi
  · rw [hx1] at hball; nlinarith

/-- `stadiumSet` is compact. -/
theorem isCompact_stadiumSet : IsCompact stadiumSet := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · have hclosed1 : IsClosed {x : Fin 2 → ℝ | -1 ≤ x 0 ∧ x 0 ≤ 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
      simp only [Set.ofPred_and]
      exact (isClosed_le continuous_const (continuous_apply 0)).inter
        ((isClosed_le (continuous_apply 0) continuous_const).inter
          ((isClosed_le continuous_const (continuous_apply 1)).inter
            (isClosed_le (continuous_apply 1) continuous_const)))
    have hclosed2 : IsClosed {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ^ 2 + (x 1 - 1 / 2) ^ 2 ≤ 1 / 4} := by
      simp only [Set.ofPred_and]
      exact (isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le (((continuous_apply 0).pow 2).add
          (((continuous_apply 1).sub continuous_const).pow 2)) continuous_const)
    exact hclosed1.union hclosed2
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun x hx ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_⟩
    fin_cases i
    · dsimp; exact stadiumSet_fst_abs_le_one hx
    · dsimp; exact abs_le.mpr ⟨by linarith [stadiumSet_snd_nonneg hx], stadiumSet_snd_le_one hx⟩

/-- `stadiumSet` is convex. -/
theorem convex_stadiumSet : Convex ℝ stadiumSet := by
  intro x hx y hy a b ha hb hab
  have hconv_sq : ∀ u v : ℝ, (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := fun u v ↦ by
    calc (a * u + b * v) ^ 2
        ≤ (a * u + b * v) ^ 2 + a * b * (u - v) ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
      _ = (a + b) * (a * u ^ 2 + b * v ^ 2) := by ring
      _ = a * u ^ 2 + b * v ^ 2 := by rw [hab, one_mul]
  simp only [stadiumSet, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases hx with ⟨hx0lo, hx0hi, hx1lo, hx1hi⟩ | ⟨hx0lo, hxball⟩ <;>
    rcases hy with ⟨hy0lo, hy0hi, hy1lo, hy1hi⟩ | ⟨hy0lo, hyball⟩
  · exact Or.inl ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · have hy1lo : 0 ≤ y 1 := stadiumSet_snd_nonneg (Or.inr ⟨hy0lo, hyball⟩)
    have hy1hi : y 1 ≤ 1 := stadiumSet_snd_le_one (Or.inr ⟨hy0lo, hyball⟩)
    by_cases hz0 : a * x 0 + b * y 0 ≤ 0
    · exact Or.inl ⟨by nlinarith, hz0, by nlinarith, by nlinarith⟩
    · have hz0pos : 0 ≤ a * x 0 + b * y 0 := by linarith
      refine Or.inr ⟨hz0pos, ?_⟩
      have h1 : (a * x 0 + b * y 0) ^ 2 ≤ b * y 0 ^ 2 := by
        have hle : a * x 0 + b * y 0 ≤ b * y 0 := by nlinarith
        have hsq : (a * x 0 + b * y 0) ^ 2 ≤ (b * y 0) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (y 0), show b ^ 2 ≤ b from by nlinarith]
      have h2 : (a * x 1 + b * y 1 - 1 / 2) ^ 2 ≤
          a * (x 1 - 1 / 2) ^ 2 + b * (y 1 - 1 / 2) ^ 2 := by
        have hid : a * x 1 + b * y 1 - 1 / 2 = a * (x 1 - 1 / 2) + b * (y 1 - 1 / 2) := by
          nlinarith
        rw [hid]
        exact hconv_sq (x 1 - 1 / 2) (y 1 - 1 / 2)
      have hxb : (x 1 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
  · have hx1lo : 0 ≤ x 1 := stadiumSet_snd_nonneg (Or.inr ⟨hx0lo, hxball⟩)
    have hx1hi : x 1 ≤ 1 := stadiumSet_snd_le_one (Or.inr ⟨hx0lo, hxball⟩)
    by_cases hz0 : a * x 0 + b * y 0 ≤ 0
    · exact Or.inl ⟨by nlinarith, hz0, by nlinarith, by nlinarith⟩
    · have hz0pos : 0 ≤ a * x 0 + b * y 0 := by linarith
      refine Or.inr ⟨hz0pos, ?_⟩
      have h1 : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 := by
        have hle : a * x 0 + b * y 0 ≤ a * x 0 := by nlinarith
        have hsq : (a * x 0 + b * y 0) ^ 2 ≤ (a * x 0) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (x 0), show a ^ 2 ≤ a from by nlinarith]
      have h2 : (a * x 1 + b * y 1 - 1 / 2) ^ 2 ≤
          a * (x 1 - 1 / 2) ^ 2 + b * (y 1 - 1 / 2) ^ 2 := by
        have hid : a * x 1 + b * y 1 - 1 / 2 = a * (x 1 - 1 / 2) + b * (y 1 - 1 / 2) := by
          nlinarith
        rw [hid]
        exact hconv_sq (x 1 - 1 / 2) (y 1 - 1 / 2)
      have hyb : (y 1 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
  · refine Or.inr ⟨by nlinarith, ?_⟩
    have hid1 : a * x 1 + b * y 1 - 1 / 2 = a * (x 1 - 1 / 2) + b * (y 1 - 1 / 2) := by nlinarith
    rw [hid1]
    have h0 := hconv_sq (x 0) (y 0)
    have h1 := hconv_sq (x 1 - 1 / 2) (y 1 - 1 / 2)
    nlinarith

private lemma stadium_circle_mem (m : ℕ) :
    ![(m : ℝ) / ((m : ℝ) ^ 2 + 1), 1 / ((m : ℝ) ^ 2 + 1)] ∈ stadiumSet := by
  refine Or.inr ⟨by simp only [Matrix.cons_val_zero]; positivity, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpos : (0 : ℝ) < (m : ℝ) ^ 2 + 1 := by positivity
  exact le_of_eq (by field_simp; ring)

/-- Counterexample refuting the un-repaired `Lemma 3.1`: on the compact convex 2D set
`stadiumSet` with smooth strictly convex cost `stadiumCost`, `![0, 0]` is an extreme point of
both `stadiumSet` and `convexHull ℝ stadiumSet`, is not exposed, and admits no linear vector `c`
satisfying `IsMinOn (c ⬝ᵥ ·) stadiumSet ![0, 0]` and `stadiumCost x - 1/2 ≤ c ⬝ᵥ x`. -/
theorem counterexample_lemma_sharpmin :
    IsCompact stadiumSet ∧ Convex ℝ stadiumSet ∧
      CostAssumption stadiumSet stadiumCost ![0, 0] ∧
      ![0, 0] ∈ stadiumSet.extremePoints ℝ ∧
      ![0, 0] ∈ (convexHull ℝ stadiumSet).extremePoints ℝ ∧
      ![0, 0] ∉ stadiumSet.exposedPoints ℝ ∧
      ¬ ∃ c : Fin 2 → ℝ, IsMinOn (fun x ↦ c ⬝ᵥ x) stadiumSet ![0, 0] ∧
        ∀ x ∈ stadiumSet, stadiumCost x - stadiumCost ![0, 0] - (1 / 2 : ℝ) ≤
          c ⬝ᵥ (x - ![0, 0]) := by
  have hmem0 : (![0, 0] : Fin 2 → ℝ) ∈ stadiumSet :=
    Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hcont : Continuous stadiumCost :=
    ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
  have hcost : CostAssumption stadiumSet stadiumCost ![0, 0] := by
    refine ⟨hmem0, fun x _ ↦ ?_, ?_, ⟨0, ?_⟩, hcont.continuousOn.upperSemicontinuousOn⟩
    · change stadiumCost ![0, 0] ≤ stadiumCost x
      simp only [stadiumCost, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    · exact isCompact_stadiumSet.bddAbove_image hcont.continuousOn
    · rintro _ ⟨x, _, rfl⟩; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hext : ![0, 0] ∈ stadiumSet.extremePoints ℝ := by
    refine mem_extremePoints.mpr ⟨hmem0, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have h0eq : a * x₁ 0 + b * x₂ 0 = 0 := by
      have h := congr_fun hcomb 0
      simpa using h
    have h1eq : a * x₁ 1 + b * x₂ 1 = 0 := by
      have h := congr_fun hcomb 1
      simpa using h
    have hx₁1 : x₁ 1 = 0 := by nlinarith [stadiumSet_snd_nonneg hx₁, stadiumSet_snd_nonneg hx₂]
    have hx₂1 : x₂ 1 = 0 := by nlinarith [stadiumSet_snd_nonneg hx₁, stadiumSet_snd_nonneg hx₂]
    have hx₁0le := stadiumSet_fst_le_zero_of_snd_eq_zero hx₁ hx₁1
    have hx₂0le := stadiumSet_fst_le_zero_of_snd_eq_zero hx₂ hx₂1
    have hx₁0 : x₁ 0 = 0 := by nlinarith
    have hx₂0 : x₂ 0 = 0 := by nlinarith
    exact ⟨by ext i; fin_cases i <;> assumption, by ext i; fin_cases i <;> assumption⟩
  have hconvExt : ![0, 0] ∈ (convexHull ℝ stadiumSet).extremePoints ℝ := by
    rwa [convex_stadiumSet.convexHull_eq]
  have hnotExp : ![0, 0] ∉ stadiumSet.exposedPoints ℝ := by
    rw [mem_exposedPoints_iff_exists_dotProduct]
    rintro ⟨_, cTilde, hcTilde⟩
    have hm10 : (![-1, 0] : Fin 2 → ℝ) ∈ stadiumSet :=
      Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    have hne1 : (![-1, 0] : Fin 2 → ℝ) ≠ ![0, 0] := by
      intro h; have := congr_fun h 0; norm_num at this
    have hc0 : cTilde 0 < 0 := by
      have h := hcTilde ![-1, 0] hm10 hne1
      simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero] at h
      linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (cTilde 1 / (-cTilde 0))
    have hmpos : 0 < (-cTilde 0) := by linarith
    have hm_ineq : cTilde 1 < (m : ℝ) * (-cTilde 0) := (div_lt_iff₀ hmpos).mp hm
    let xm : Fin 2 → ℝ := ![(m : ℝ) / ((m : ℝ) ^ 2 + 1), 1 / ((m : ℝ) ^ 2 + 1)]
    have hxmem : xm ∈ stadiumSet := stadium_circle_mem m
    have hxne : xm ≠ ![0, 0] := by
      intro h
      have h1 := congr_fun h 1
      simp only [xm, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      have hpos : (0 : ℝ) < (m : ℝ) ^ 2 + 1 := by positivity
      exact (one_div_pos.mpr hpos).ne' h1
    have hdot := hcTilde xm hxmem hxne
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, xm, mul_zero, add_zero] at hdot
    have hpos : (0 : ℝ) < (m : ℝ) ^ 2 + 1 := by positivity
    have hneg : cTilde 0 * ((m : ℝ) / ((m : ℝ) ^ 2 + 1)) +
        cTilde 1 * (1 / ((m : ℝ) ^ 2 + 1)) < 0 := by
      have hnum : cTilde 0 * (m : ℝ) + cTilde 1 < 0 := by linarith
      have hid : cTilde 0 * ((m : ℝ) / ((m : ℝ) ^ 2 + 1)) +
          cTilde 1 * (1 / ((m : ℝ) ^ 2 + 1)) =
          (cTilde 0 * (m : ℝ) + cTilde 1) / ((m : ℝ) ^ 2 + 1) := by ring
      rw [hid]
      exact div_neg_of_neg_of_pos hnum hpos
    linarith
  refine ⟨isCompact_stadiumSet, convex_stadiumSet, hcost, hext, hconvExt, hnotExp, ?_⟩
  rintro ⟨c, hcmin, hclow⟩
  have hm10 : (![-1, 0] : Fin 2 → ℝ) ∈ stadiumSet :=
    Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hc0le : c 0 ≤ 0 := by
    have h : c ⬝ᵥ ![0, 0] ≤ c ⬝ᵥ ![-1, 0] := hcmin hm10
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero] at h
    linarith
  have hc0ge : 0 ≤ c 0 := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨m, hm⟩ := exists_nat_gt (c 1 / (-c 0))
    have hm_ineq : c 1 < (m : ℝ) * (-c 0) := (div_lt_iff₀ (by linarith)).mp hm
    let xm : Fin 2 → ℝ := ![(m : ℝ) / ((m : ℝ) ^ 2 + 1), 1 / ((m : ℝ) ^ 2 + 1)]
    have h : c ⬝ᵥ ![0, 0] ≤ c ⬝ᵥ xm := hcmin (stadium_circle_mem m)
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, xm, mul_zero, add_zero] at h
    have hpos : (0 : ℝ) < (m : ℝ) ^ 2 + 1 := by positivity
    have hid : c 0 * ((m : ℝ) / ((m : ℝ) ^ 2 + 1)) + c 1 * (1 / ((m : ℝ) ^ 2 + 1)) =
        (c 0 * (m : ℝ) + c 1) / ((m : ℝ) ^ 2 + 1) := by ring
    rw [hid] at h
    have hnum : 0 ≤ c 0 * (m : ℝ) + c 1 := by
      rw [← div_mul_cancel₀ (c 0 * (m : ℝ) + c 1) hpos.ne']
      exact mul_nonneg h hpos.le
    linarith
  have hc0eq : c 0 = 0 := le_antisymm hc0le hc0ge
  have hgap := hclow ![-1, 0] hm10
  simp only [stadiumCost, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, hc0eq] at hgap
  norm_num at hgap

end LemmaSharpmin

/-! ### Theorem 3.1(4): Full Proof for Extreme Points of the Convex Hull and Sharpness -/

section TheoremDerivativeFour

/-- `Theorem 3.1(4)`: on any compact set `X` with `CostAssumption
X g xStar`, if `xStar ∈ (convexHull ℝ X).extremePoints ℝ`, then for every `ε > 0` there exists
`cHat : n → ℝ` with `genLoss X g xStar cHat < ε`. Exposedness is not required. -/
theorem exists_genLoss_lt_of_extremePoints_convexHull {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hcomp : IsCompact X) {g : (n → ℝ) → ℝ} {xStar : n → ℝ}
    (hcost : CostAssumption X g xStar) (hext : xStar ∈ (convexHull ℝ X).extremePoints ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ cHat : n → ℝ, genLoss X g xStar cHat < ε := by
  classical
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  obtain ⟨M, hM⟩ := hcost.bddAbove
  let B : ℝ := g xStar - M
  have hBx : ∀ x ∈ X, B ≤ g xStar - g x := fun x hx ↦
    sub_le_sub_left (hM (mem_image_of_mem g hx)) _
  have hB0 : B ≤ 0 := by
    have := hBx xStar hcost.mem
    linarith
  let H : Set ((n → ℝ) × ℝ) := {q | q.1 ∈ X ∧ q.2 ≤ g q.1}
  have hHclosed : IsClosed H :=
    (upperSemicontinuousOn_iff_isClosed_hypograph hcomp.isClosed).mp hcost.upperSemicontinuous
  let φ : (n → ℝ) × ℝ → (n → ℝ) × ℝ := fun p ↦ (p.1, g xStar - p.2)
  have hφcont : Continuous φ := continuous_fst.prodMk (continuous_const.sub continuous_snd)
  let K₀ : Set ((n → ℝ) × ℝ) := (X ×ˢ Set.Icc B 0) ∩ (φ ⁻¹' H)
  have hK₀comp : IsCompact K₀ :=
    (hcomp.prod isCompact_Icc).inter_right (hHclosed.preimage hφcont)
  have hK₀_iff : ∀ p : (n → ℝ) × ℝ,
      p ∈ K₀ ↔ p.1 ∈ X ∧ p.2 ∈ Set.Icc B 0 ∧ g xStar - p.2 ≤ g p.1 := fun p ↦ by
    simp only [K₀, H, φ, mem_inter_iff, mem_prod, mem_preimage, mem_ofPred_eq]
    tauto
  let K : Set ((n → ℝ) × ℝ) := convexHull ℝ K₀
  have hKconv : Convex ℝ K := convex_convexHull ℝ K₀
  have hKclosed : IsClosed K := hK₀comp.convexHull.isClosed
  have hnotin : (xStar, -ε') ∉ K := by
    intro hmem
    obtain ⟨ι, _, z, w, hzs, _, hwpos, hwsum, hzsum⟩ := eq_pos_convex_span_of_mem_convexHull hmem
    have hzK₀ : ∀ i : ι, z i ∈ K₀ := fun i ↦ hzs (mem_range_self i)
    have hfst : ∑ i : ι, w i • (z i).1 = xStar := by
      simpa only [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hzsum
    have hsnd : ∑ i : ι, w i * (z i).2 = -ε' := by
      simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hzsum
    have hz_eq : ∀ i₀ : ι, (z i₀).1 = xStar := fun i₀ ↦ by
      have hw_le : w i₀ ≤ 1 :=
        hwsum ▸ Finset.single_le_sum (fun j _ ↦ (hwpos j).le) (Finset.mem_univ i₀)
      rcases eq_or_lt_of_le hw_le with hw1 | hwlt
      · have huniq : ∀ j : ι, j = i₀ := fun j ↦ by
          by_contra hne
          have hsum2 : w i₀ + w j ≤ ∑ i : ι, w i := by
            have hsub : ({i₀, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (hwpos k).le
            rwa [Finset.sum_pair (show i₀ ≠ j from fun h ↦ hne h.symm)] at hle
          linarith [hwpos j]
        have hsum_single : ∑ i : ι, w i • (z i).1 = w i₀ • (z i₀).1 :=
          Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (huniq j) hj) fun hi ↦
            absurd (Finset.mem_univ i₀) hi
        rw [hsum_single, hw1, one_smul] at hfst
        exact hfst
      · have hbpos : 0 < 1 - w i₀ := sub_pos.mpr hwlt
        let b : ℝ := 1 - w i₀
        let y : n → ℝ := ∑ i ∈ Finset.univ.erase i₀, (w i / b) • (z i).1
        have hwb : ∑ i ∈ Finset.univ.erase i₀, w i / b = 1 := by
          rw [← Finset.sum_div, Finset.sum_erase_eq_sub (Finset.mem_univ i₀), hwsum]
          exact div_self hbpos.ne'
        have hyconv : y ∈ convexHull ℝ X :=
          (convex_convexHull ℝ X).sum_mem (fun i _ ↦ div_nonneg (hwpos i).le hbpos.le) hwb
            fun i _ ↦ subset_convexHull ℝ X ((hK₀_iff (z i)).mp (hzK₀ i)).1
        have hseg : xStar ∈ openSegment ℝ (z i₀).1 y := by
          refine ⟨w i₀, b, hwpos i₀, hbpos, by linarith, ?_⟩
          have hy_smul : b • y = ∑ i ∈ Finset.univ.erase i₀, w i • (z i).1 := by
            simp only [y, Finset.smul_sum, smul_smul]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [mul_div_cancel₀ _ hbpos.ne']
          rw [hy_smul,
            Finset.add_sum_erase Finset.univ (fun i ↦ w i • (z i).1) (Finset.mem_univ i₀)]
          exact hfst
        have hzx₀ : (z i₀).1 ∈ convexHull ℝ X :=
          subset_convexHull ℝ X ((hK₀_iff (z i₀)).mp (hzK₀ i₀)).1
        exact ((mem_extremePoints.mp hext).2 _ hzx₀ _ hyconv hseg).1
    have hnonneg : ∀ i : ι, 0 ≤ (z i).2 := fun i ↦ by
      have h := ((hK₀_iff (z i)).mp (hzK₀ i)).2.2
      rw [hz_eq i] at h
      linarith
    have hsum_nonneg : 0 ≤ ∑ i : ι, w i * (z i).2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hwpos i).le (hnonneg i)
    linarith
  obtain ⟨L, _, hLx, hLK⟩ := geometric_hahn_banach_point_closed hKconv hKclosed hnotin
  have hLK₀ : ∀ p ∈ K₀, L (xStar, -ε') < L p := fun p hp ↦
    hLx.trans (hLK p (subset_convexHull ℝ K₀ hp))
  have hx0K₀ : (xStar, (0 : ℝ)) ∈ K₀ :=
    (hK₀_iff (xStar, 0)).mpr ⟨hcost.mem, ⟨hB0, le_rfl⟩, by linarith⟩
  have hdiff0 : 0 < L (xStar, 0) - L (xStar, -ε') := sub_pos.mpr (hLK₀ _ hx0K₀)
  let α : ℝ := L ((0 : n → ℝ), (1 : ℝ))
  have hLdecomp : ∀ (v : n → ℝ) (r : ℝ), L (v, r) = L (v, 0) + r * α := fun v r ↦ by
    have hv : (v, r) = (v, (0 : ℝ)) + r • ((0 : n → ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, smul_eq_mul]
  have hα : 0 < α := by
    have heq : L (xStar, 0) - L (xStar, -ε') = ε' * α := by
      rw [hLdecomp xStar 0, hLdecomp xStar (-ε'), zero_mul, add_zero]
      ring
    rw [heq] at hdiff0
    exact pos_of_mul_pos_right hdiff0 hε'.le
  let cHat : n → ℝ := fun i ↦ α⁻¹ * L (eVec i, 0)
  have hcHat_dot : ∀ v : n → ℝ, cHat ⬝ᵥ v = α⁻¹ * L (v, 0) := fun v ↦ by
    have hL : L (v, 0) = ∑ i : n, v i * L (eVec i, 0) := by
      conv_lhs => rw [prod_eq_sum_eVec v, map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [hL, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [cHat]; ring
  refine ⟨cHat, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  refine csSup_le (hcost.nonempty.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxK₀ : (x, g xStar - g x) ∈ K₀ := (hK₀_iff (x, g xStar - g x)).mpr
    ⟨hx, ⟨hBx x hx, sub_nonpos.mpr (hcost.isMin hx)⟩, by linarith⟩
  have hsep : L (xStar, -ε') < L (x, g xStar - g x) := hLK₀ _ hxK₀
  have hlin : L (x, g xStar - g x) - L (xStar, -ε') =
      L (x - xStar, 0) + (g xStar - g x + ε') * α := by
    have hsub : L (x - xStar, 0) = L (x, 0) - L (xStar, 0) := by
      have heq : (x - xStar, (0 : ℝ)) = (x, (0 : ℝ)) - (xStar, (0 : ℝ)) := by ext <;> simp
      rw [heq, map_sub]
    rw [hsub, hLdecomp x (g xStar - g x), hLdecomp xStar (-ε')]
    ring
  have hpos : 0 < α⁻¹ * L (x - xStar, 0) + (g xStar - g x + ε') := by
    have hmul : 0 < α⁻¹ * (L (x - xStar, 0) + (g xStar - g x + ε') * α) :=
      mul_pos (inv_pos.mpr hα) (by linarith)
    have hid : α⁻¹ * (L (x - xStar, 0) + (g xStar - g x + ε') * α) =
        α⁻¹ * L (x - xStar, 0) + (g xStar - g x + ε') := by
      field_simp [hα.ne']
    rwa [hid] at hmul
  dsimp only
  rw [hcHat_dot (x - xStar)]
  have hε'def : ε' = ε / 2 := rfl
  linarith

/-- Specialization of `Theorem 3.1(4)` to convex compact `X`. -/
theorem exists_genLoss_lt_of_convex_extremePoints {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hcomp : IsCompact X) (hconv : Convex ℝ X) {g : (n → ℝ) → ℝ} {xStar : n → ℝ}
    (hcost : CostAssumption X g xStar) (hext : xStar ∈ X.extremePoints ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ cHat : n → ℝ, genLoss X g xStar cHat < ε :=
  exists_genLoss_lt_of_extremePoints_convexHull hcomp hcost (by rwa [hconv.convexHull_eq]) hε

/-- Exposed-point specialization of `Theorem 3.1(4)`. -/
theorem exists_genLoss_lt_of_exposedPoints {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hcomp : IsCompact X) {g : (n → ℝ) → ℝ} {xStar : n → ℝ}
    (hcost : CostAssumption X g xStar) (hexp : xStar ∈ X.exposedPoints ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ cHat : n → ℝ, genLoss X g xStar cHat < ε :=
  exists_genLoss_lt_of_extremePoints_convexHull hcomp hcost
    (exposedPoints_subset_extremePoints
      ((mem_exposedPoints_iff_mem_exposedPoints_convexHull.mp hexp).2)) hε

/-- `GSPO+` specialization of `Theorem 3.1(4)` for `\eqref{eq:gspo}`. -/
theorem exists_gspoPlusLoss_lt_of_extremePoints_convexHull {Θ n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ}
    (hcomp : IsCompact (P.X θ)) {xStar : n₁ → ℝ}
    (hcost : CostAssumption (P.X θ) (P.trueCost θ) xStar)
    (hext : xStar ∈ (convexHull ℝ (P.X θ)).extremePoints ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ cHat : n₁ → ℝ, gspoPlusLoss P θ xStar cHat < ε := by
  obtain ⟨cHat, hlt⟩ := exists_genLoss_lt_of_extremePoints_convexHull hcomp hcost hext hε
  exact ⟨cHat, by rwa [gspoPlusLoss_eq_genLoss P hcost.nonempty hcomp.isBounded hcost.bddAbove]⟩

/-- Sharpness counterexample showing compactness of `X` cannot be dropped in `Theorem 3.1(4)`:
for the bounded non-compact set `X = {(0,0)} ∪ {(±1, 1/(k+1))}`, `(0, 0)` is an exposed extreme
point of `convexHull ℝ X` and `g = 1_{≠(0,0)}` satisfies `CostAssumption`, yet
`1 ≤ genLoss X g ![0, 0] cHat` for every `cHat`. -/
theorem counterexample_theorem_derivative5_noncompact :
    ∃ (X : Set (Fin 2 → ℝ)) (g : (Fin 2 → ℝ) → ℝ),
      Bornology.IsBounded X ∧ ¬ IsCompact X ∧
        CostAssumption X g ![0, 0] ∧
        ![0, 0] ∈ (convexHull ℝ X).extremePoints ℝ ∧
        ∀ cHat : Fin 2 → ℝ, (1 : ℝ) ≤ genLoss X g ![0, 0] cHat := by
  classical
  let X : Set (Fin 2 → ℝ) :=
    insert ![0, 0] {x | ∃ k : ℕ, x = ![-1, 1 / ((k : ℝ) + 1)] ∨ x = ![1, 1 / ((k : ℝ) + 1)]}
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ if x = ![0, 0] then 0 else 1
  have hmem0 : (![0, 0] : Fin 2 → ℝ) ∈ X := mem_insert _ _
  have hX_prop : ∀ x ∈ X, |x 0| ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ (x 1 = 0 → x = ![0, 0]) := by
    intro x hx
    rcases hx with rfl | ⟨k, rfl | rfl⟩
    · exact ⟨by norm_num, le_rfl, zero_le_one, fun _ ↦ rfl⟩
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      refine ⟨by norm_num, by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; positivity,
        by simpa using inv_le_one_of_one_le₀ (by linarith), fun h ↦ ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      exact absurd h (one_div_pos.mpr hk).ne'
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      refine ⟨by norm_num, by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; positivity,
        by simpa using inv_le_one_of_one_le₀ (by linarith), fun h ↦ ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      exact absurd h (one_div_pos.mpr hk).ne'
  have hXbdd : Bornology.IsBounded X := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun x hx ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_⟩
    obtain ⟨h0, h1lo, h1hi, _⟩ := hX_prop x hx
    fin_cases i
    · dsimp; exact h0
    · dsimp; exact abs_le.mpr ⟨by linarith, h1hi⟩
  have hXnotComp : ¬ IsCompact X := by
    intro hcomp
    have hclosed : IsClosed X := hcomp.isClosed
    have himg : (![1, 0] : Fin 2 → ℝ) ∈ closure X := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_lt : 1 / ((k : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ hkpos]
        have h1 : 1 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
        nlinarith
      refine ⟨![1, 1 / ((k : ℝ) + 1)], Or.inr ⟨k, Or.inr rfl⟩, ?_⟩
      rw [dist_pi_lt_iff hδ]
      intro i
      fin_cases i
      · simpa using hδ
      · simpa [Real.dist_eq, abs_of_pos hkpos] using hk_lt
    have hlim : (![1, 0] : Fin 2 → ℝ) ∈ X := hclosed.closure_eq ▸ himg
    have hzero := (hX_prop ![1, 0] hlim).2.2.2 (by simp)
    have hbad := congr_fun hzero 0
    norm_num at hbad
  have husc : UpperSemicontinuousOn g X := by
    rw [upperSemicontinuousOn_iff_preimage_Iio]
    intro b
    by_cases hb0 : b ≤ 0
    · refine ⟨∅, isOpen_empty, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, and_false, iff_false,
        not_and, not_lt]
      intro _; dsimp [g]; split_ifs <;> linarith
    · by_cases hb1 : b ≤ 1
      · refine ⟨Metric.ball ![0, 0] (1 / 2), Metric.isOpen_ball, ?_⟩
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iio, Metric.mem_ball]
        refine ⟨fun ⟨hx, hgx⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxball⟩ ↦ ⟨hx, ?_⟩⟩
        · have hx0 : x = ![0, 0] := by
            by_contra hne
            have h1 : g x = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
            linarith
          rw [hx0, dist_self]; norm_num
        · have hx0 : x = ![0, 0] := by
            rcases hx with rfl | ⟨k, rfl | rfl⟩
            · rfl
            · have hle := (norm_le_pi_norm (![-1, 1 / ((k : ℝ) + 1)] - ![0, 0]) 0)
              have hdist : (1 : ℝ) ≤ dist ![-1, 1 / ((k : ℝ) + 1)] ![0, 0] := by
                rw [dist_eq_norm]
                simpa using hle
              linarith
            · have hle := (norm_le_pi_norm (![1, 1 / ((k : ℝ) + 1)] - ![0, 0]) 0)
              have hdist : (1 : ℝ) ≤ dist ![1, 1 / ((k : ℝ) + 1)] ![0, 0] := by
                rw [dist_eq_norm]
                simpa using hle
              linarith
          simp only [g, hx0, ↓reduceIte]; linarith
      · refine ⟨Set.univ, isOpen_univ, ?_⟩
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_univ, and_true]
        refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
        dsimp [g]; split_ifs <;> linarith
  have hcost : CostAssumption X g ![0, 0] := by
    refine ⟨hmem0, fun x _ ↦ ?_, ⟨1, ?_⟩, ⟨0, ?_⟩, husc⟩
    · change g ![0, 0] ≤ g x; simp only [g, ↓reduceIte]; split_ifs <;> norm_num
    · rintro _ ⟨x, _, rfl⟩; dsimp [g]; split_ifs <;> norm_num
    · rintro _ ⟨x, _, rfl⟩; dsimp [g]; split_ifs <;> norm_num
  have hext : ![0, 0] ∈ (convexHull ℝ X).extremePoints ℝ := by
    refine mem_extremePoints.mpr ⟨subset_convexHull ℝ X hmem0, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hnonneg : ∀ y ∈ convexHull ℝ X, 0 ≤ y 1 ∧ (y 1 = 0 → y = ![0, 0]) := fun y hy ↦ by
      obtain ⟨ι, _, z, w, hzs, _, hwpos, hwsum, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hy
      have hz1 : ∀ i : ι, 0 ≤ (z i) 1 := fun i ↦ (hX_prop (z i) (hzs (mem_range_self i))).2.1
      refine ⟨by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hwpos i).le (hz1 i), fun hy1 ↦ ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hy1
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hwpos i).le (hz1 i)).mp hy1
      have hz_eq : ∀ i : ι, z i = ![0, 0] := fun i ↦ by
        rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with hw0 | hz10
        · exact absurd hw0 (hwpos i).ne'
        · exact (hX_prop (z i) (hzs (mem_range_self i))).2.2.2 hz10
      calc ∑ i : ι, w i • z i = ∑ i : ι, w i • ![0, 0] :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hz_eq i]
        _ = (∑ i : ι, w i) • ![0, 0] := Finset.sum_smul.symm
        _ = ![0, 0] := by rw [hwsum, one_smul]
    have h1eq : a * x₁ 1 + b * x₂ 1 = 0 := by simpa using congr_fun hcomb 1
    have hx₁1 : x₁ 1 = 0 := by nlinarith [(hnonneg x₁ hx₁).1, (hnonneg x₂ hx₂).1]
    have hx₂1 : x₂ 1 = 0 := by nlinarith [(hnonneg x₁ hx₁).1, (hnonneg x₂ hx₂).1]
    exact ⟨(hnonneg x₁ hx₁).2 hx₁1, (hnonneg x₂ hx₂).2 hx₂1⟩
  refine ⟨X, g, hXbdd, hXnotComp, hcost, hext, fun cHat ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  let d : ℝ := 1 - genLoss X g ![0, 0] cHat
  have hd : 0 < d := sub_pos.mpr hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (|cHat 1| / d)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hc1bd : |cHat 1| / ((k : ℝ) + 1) < d := by
    rw [div_lt_iff₀ hkpos]
    have h1 : |cHat 1| < (k : ℝ) * d := (div_lt_iff₀ hd).mp hk
    nlinarith
  have hpm : ∃ s : Fin 2 → ℝ, s ∈ X ∧ s ≠ ![0, 0] ∧ s 1 = 1 / ((k : ℝ) + 1) ∧
      cHat ⬝ᵥ s ≤ cHat 1 / ((k : ℝ) + 1) := by
    by_cases hc0 : 0 ≤ cHat 0
    · refine ⟨![-1, 1 / ((k : ℝ) + 1)], Or.inr ⟨k, Or.inl rfl⟩, ?_, by simp, ?_⟩
      · intro h; have := congr_fun h 0; norm_num at this
      · simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith [show cHat 1 * (1 / ((k : ℝ) + 1)) = cHat 1 / ((k : ℝ) + 1) by ring]
    · refine ⟨![1, 1 / ((k : ℝ) + 1)], Or.inr ⟨k, Or.inr rfl⟩, ?_, by simp, ?_⟩
      · intro h; have := congr_fun h 0; norm_num at this
      · simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith [show cHat 1 * (1 / ((k : ℝ) + 1)) = cHat 1 / ((k : ℝ) + 1) by ring]
  obtain ⟨s, hsX, hsne, _, hsdot⟩ := hpm
  have hle := le_genLoss_of_isBounded hXbdd hcost.bddAbove ![0, 0] cHat hsX
  have hgs : g s = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hsne
  have hg0 : g ![0, 0] = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hsdot' : cHat ⬝ᵥ (s - ![0, 0]) = cHat ⬝ᵥ s := by
    rw [show (s - ![0, 0] : Fin 2 → ℝ) = s from by ext i; fin_cases i <;> simp]
  rw [hgs, hg0, sub_zero, hsdot'] at hle
  have hc1_le : cHat 1 / ((k : ℝ) + 1) ≤ |cHat 1| / ((k : ℝ) + 1) :=
    div_le_div_of_nonneg_right (le_abs_self _) hkpos.le
  linarith

/-- Sharpness counterexample showing `xStar ∈ X.extremePoints ℝ` cannot replace
`xStar ∈ (convexHull ℝ X).extremePoints ℝ` in `Theorem 3.1(4)` for nonconvex `X`:
on `{![-1, 0], ![1, 0], ![0, 1], ![0, 1 / 2]}`, `![0, 1 / 2]` is an extreme point of `X`,
satisfies `CostAssumption`, yet `1 ≤ genLoss X g ![0, 1 / 2] cHat` for every `cHat`. -/
theorem counterexample_theorem_derivative5_nonconvex_extremePoints :
    ∃ (X : Set (Fin 2 → ℝ)) (g : (Fin 2 → ℝ) → ℝ),
      IsCompact X ∧ CostAssumption X g ![0, 1 / 2] ∧
        ![0, 1 / 2] ∈ X.extremePoints ℝ ∧
        ![0, 1 / 2] ∉ (convexHull ℝ X).extremePoints ℝ ∧
        ∀ cHat : Fin 2 → ℝ, (1 : ℝ) ≤ genLoss X g ![0, 1 / 2] cHat := by
  classical
  let X : Set (Fin 2 → ℝ) := {![-1, 0], ![1, 0], ![0, 1], ![0, 1 / 2]}
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ if x = ![0, 1 / 2] then 0 else 1
  have hXfin : X.Finite := ((Set.finite_singleton _).insert _ |>.insert _).insert _
  have hXcomp : IsCompact X := hXfin.isCompact
  have hmem : (![0, 1 / 2] : Fin 2 → ℝ) ∈ X := by simp [X]
  have husc : UpperSemicontinuousOn g X := by
    rw [upperSemicontinuousOn_iff_preimage_Iio]
    intro b
    by_cases hb0 : b ≤ 0
    · refine ⟨∅, isOpen_empty, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, and_false, iff_false,
        not_and, not_lt]
      intro _; dsimp [g]; split_ifs <;> linarith
    · by_cases hb1 : b ≤ 1
      · refine ⟨Metric.ball ![0, 1 / 2] (1 / 4), Metric.isOpen_ball, ?_⟩
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iio, Metric.mem_ball]
        refine ⟨fun ⟨hx, hgx⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxball⟩ ↦ ⟨hx, ?_⟩⟩
        · have hx0 : x = ![0, 1 / 2] := by
            by_contra hne
            have h1 : g x = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
            linarith
          rw [hx0, dist_self]; norm_num
        · have hx0 : x = ![0, 1 / 2] := by
            rcases hx with rfl | rfl | rfl | rfl
            · have hle := norm_le_pi_norm (![-1, 0] - ![0, 1 / 2] : Fin 2 → ℝ) 0
              rw [dist_eq_norm] at hxball
              simp only [Pi.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs] at hle
              linarith [abs_nonneg (-1 - (0 : ℝ)), le_abs_self (1 - (-0 : ℝ))]
            · have hle := norm_le_pi_norm (![1, 0] - ![0, 1 / 2] : Fin 2 → ℝ) 0
              rw [dist_eq_norm] at hxball
              simp only [Pi.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs] at hle
              linarith [abs_nonneg (1 - (0 : ℝ)), le_abs_self (1 - (0 : ℝ))]
            · have hle := norm_le_pi_norm (![0, 1] - ![0, 1 / 2] : Fin 2 → ℝ) 1
              rw [dist_eq_norm] at hxball
              simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                Real.norm_eq_abs] at hle
              linarith [le_abs_self ((1 : ℝ) - 1 / 2)]
            · rfl
          simp only [g, hx0, ↓reduceIte]; linarith
      · refine ⟨Set.univ, isOpen_univ, ?_⟩
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_univ, and_true]
        refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
        dsimp [g]; split_ifs <;> linarith
  have hcost : CostAssumption X g ![0, 1 / 2] := by
    refine ⟨hmem, fun x _ ↦ ?_, (hXfin.image g).bddAbove, (hXfin.image g).bddBelow, husc⟩
    change g ![0, 1 / 2] ≤ g x; simp only [g, ↓reduceIte]; split_ifs <;> norm_num
  have hextX : ![0, 1 / 2] ∈ X.extremePoints ℝ := by
    refine mem_extremePoints.mpr ⟨hmem, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have h0eq : a * x₁ 0 + b * x₂ 0 = 0 := by simpa using congr_fun hcomb 0
    have h1eq : a * x₁ 1 + b * x₂ 1 = 1 / 2 := by simpa using congr_fun hcomb 1
    rcases hx₁ with rfl | rfl | rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl | rfl
    all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, mul_one, mul_neg] at h0eq h1eq
    all_goals try exact absurd (by nlinarith : False) id
    · exact ⟨rfl, rfl⟩
  have hnotConvExt : ![0, 1 / 2] ∉ (convexHull ℝ X).extremePoints ℝ := by
    intro hextC
    have hm10 : (![-1, 0] : Fin 2 → ℝ) ∈ convexHull ℝ X :=
      subset_convexHull ℝ X (by simp [X])
    have hp10 : (![1, 0] : Fin 2 → ℝ) ∈ convexHull ℝ X :=
      subset_convexHull ℝ X (by simp [X])
    have h01 : (![0, 1] : Fin 2 → ℝ) ∈ convexHull ℝ X :=
      subset_convexHull ℝ X (by simp [X])
    have h00 : (![0, 0] : Fin 2 → ℝ) ∈ convexHull ℝ X := by
      have hid : (![0, 0] : Fin 2 → ℝ) = (1 / 2 : ℝ) • ![-1, 0] + (1 / 2 : ℝ) • ![1, 0] := by
        ext i; fin_cases i <;> norm_num
      rw [hid]
      exact (convex_convexHull ℝ X) hm10 hp10 (by norm_num) (by norm_num) (by norm_num)
    have hseg : (![0, 1 / 2] : Fin 2 → ℝ) ∈ openSegment ℝ ![0, 0] ![0, 1] := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i <;> norm_num
    have h00_eq := ((mem_extremePoints.mp hextC).2 _ h00 _ h01 hseg).1
    have hbad := congr_fun h00_eq 1
    norm_num at hbad
  refine ⟨X, g, hXcomp, hcost, hextX, hnotConvExt, fun cHat ↦ ?_⟩
  have hcomb0 :
      (1 / 4 : ℝ) * (cHat ⬝ᵥ (![-1, 0] - ![0, 1 / 2])) +
        (1 / 4 : ℝ) * (cHat ⬝ᵥ (![1, 0] - ![0, 1 / 2])) +
        (1 / 2 : ℝ) * (cHat ⬝ᵥ (![0, 1] - ![0, 1 / 2])) = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hex : ∃ x ∈ ({![-1, 0], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)),
      cHat ⬝ᵥ (x - ![0, 1 / 2]) ≤ 0 := by
    by_contra hall
    push Not at hall
    have h1 := hall ![-1, 0] (by simp)
    have h2 := hall ![1, 0] (by simp)
    have h3 := hall ![0, 1] (by simp)
    linarith
  obtain ⟨x, hx3, hxdot⟩ := hex
  have hxX : x ∈ X := by
    rcases hx3 with rfl | rfl | rfl <;> simp [X]
  have hxne : x ≠ ![0, 1 / 2] := by
    rcases hx3 with rfl | rfl | rfl <;> intro h <;> have h1 := congr_fun h 1 <;> norm_num at h1
  have hle := le_genLoss_of_isBounded hXcomp.isBounded hcost.bddAbove ![0, 1 / 2] cHat hxX
  have hgx : g x = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hxne
  have hg0 : g ![0, 1 / 2] = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  rw [hgx, hg0, sub_zero] at hle
  linarith

/-- Positive witness for `Theorem 3.1(4)` at the non-exposed extreme point `![0, 0]` of
`stadiumSet`: even though `Lemma 3.1` fails there (`counterexample_lemma_sharpmin`), `genLoss` can
still be made arbitrarily small. -/
theorem stadiumSet_thm_derivative5_positive {ε : ℝ} (hε : 0 < ε) :
    ∃ cHat : Fin 2 → ℝ, genLoss stadiumSet stadiumCost ![0, 0] cHat < ε := by
  obtain ⟨hcomp, _, hcost, _, hconvExt, _, _⟩ := counterexample_lemma_sharpmin
  exact exists_genLoss_lt_of_extremePoints_convexHull hcomp hcost hconvExt hε

/-- Positive witness instantiating `lemma_sharpmin_repaired` at the exposed extreme vertex `![1, 0]`
of `simplexVertices2` with `quadraticCost2`. -/
theorem simplexVertices2_lemma_sharpmin_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Fin 2 → ℝ, IsMinOn (fun x ↦ c ⬝ᵥ x) simplexVertices2 ![1, 0] ∧
      ∀ x ∈ simplexVertices2,
        quadraticCost2 x - quadraticCost2 ![1, 0] - ε ≤ c ⬝ᵥ (x - ![1, 0]) := by
  have hcomp : IsCompact simplexVertices2 :=
    ((Set.finite_singleton _).insert _ |>.insert _).isCompact
  have hcost : CostAssumption simplexVertices2 quadraticCost2 ![1, 0] :=
    simplexVertices2_costAssumption.1
  have hexp : ![1, 0] ∈ simplexVertices2.exposedPoints ℝ := by
    rw [mem_exposedPoints_iff_exists_dotProduct]
    refine ⟨by simp, ![-1, 0], fun x hx hne ↦ ?_⟩
    rcases mem_simplexVertices2_iff.mp hx with rfl | rfl | rfl
    · simp [dotProduct, Fin.sum_univ_two]
    · exact absurd rfl hne
    · simp [dotProduct, Fin.sum_univ_two]
  exact lemma_sharpmin_repaired hcomp hcost hexp hε

end TheoremDerivativeFour

end Papers.arxiv_2512_03547
