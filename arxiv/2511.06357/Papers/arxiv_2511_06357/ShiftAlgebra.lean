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

public import Papers.arxiv_2511_06357.Defs
public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weighted $\ell^1_w$ Banach–Malcev Shift Algebras

Formalization of the weighted shift Banach space framework and Lemma 2.2 in Section 2
(`main.tex:155–211`) of Nassim Athmouni, *Explicit Baker–Campbell–Hausdorff Radii in Special
Banach–Malcev Algebras of Shifts* (`arXiv:2511.06357v1`), under standard Lean axioms:

- Canonical Banach space `ShiftSpace w hw = SequenceSpace.WeightedLp 1 w hw ℝ` (and its `[RCLike 𝕜]`
  generalization `ShiftSpaceOver 𝕜 w hw` covering both `ℝ` and `ℂ`, `main.tex:136, 156`) with shift
  basis generators `shiftGen w hw n` (`shiftGenOver 𝕜 w hw n`, `‖S^n‖ = w n`) and coordinate series
  expansion `hasSum_shiftGen` (`hasSum_shiftGenOver`).
- Pairwise bracket ratios `localBracketRatio w c m n` (`localBracketRatioOver`), global bracket
  continuity constant `shiftBracketConst w c` (`shiftBracketConstOver`), continuous bilinear
  skew-symmetric extension `shiftBracket` (`shiftBracketOver`) with norm bound
  `‖shiftBracket x y‖ ≤ shiftBracketConst w c * ‖x‖ * ‖y‖`, and bounded adjoint operator
  `shiftAdCLM` (`shiftAdCLMOver`) with `‖shiftAdCLM x‖ ≤ shiftBracketConst w c * ‖x‖`.
- Density extension `shiftBracket_malcev_jacobi_of_span` (`shiftBracketOver_malcev_jacobi_of_span`)
  of the Malcev identity from finite-support shift combinations to `ShiftSpace w hw`
  (`ShiftSpaceOver 𝕜 w hw`), inducing `shiftNormedMalcevRingOfSpan` /
  `shiftNormedMalcevAlgebraOfSpan` (and `shiftNormedMalcevRingOverOfSpan` /
  `shiftNormedMalcevAlgebraOverOfSpan`), plus `exists_skewShift_not_malcev` showing that
  skew-symmetry and `B < ∞` alone do not imply the Malcev identity without generator compatibility.

## Main declarations

- `Papers.arxiv_2511_06357.ShiftSpace`, `Papers.arxiv_2511_06357.shiftGen`,
  `Papers.arxiv_2511_06357.hasSum_shiftGen`
- `Papers.arxiv_2511_06357.localBracketRatio`, `Papers.arxiv_2511_06357.shiftBracketConst`,
  `Papers.arxiv_2511_06357.shiftBracket`, `Papers.arxiv_2511_06357.norm_shiftBracket_le`
- `Papers.arxiv_2511_06357.shiftAdCLM`, `Papers.arxiv_2511_06357.norm_shiftAdCLM_le`
- `Papers.arxiv_2511_06357.shiftBracket_malcev_jacobi_of_span`,
  `Papers.arxiv_2511_06357.shiftNormedMalcevRingOfSpan`,
  `Papers.arxiv_2511_06357.shiftNormedMalcevAlgebraOfSpan`,
  `Papers.arxiv_2511_06357.exists_skewShift_not_malcev`
- `Papers.arxiv_2511_06357.ShiftSpaceOver`, `Papers.arxiv_2511_06357.shiftGenOver`,
  `Papers.arxiv_2511_06357.shiftBracketOver`, `Papers.arxiv_2511_06357.norm_shiftBracketOver_le`,
  `Papers.arxiv_2511_06357.shiftNormedMalcevAlgebraOverOfSpan`

## Source correspondence

- `main.tex` (`arXiv:2511.06357v1`), Section 2 (lines 136, 155–211): shift space $\ell^1_w$ over
  `ℝ` or `ℂ`, Eq. (2.1) (line 164), Eq. (2.2) (line 173), Eq. (2.3) (line 177), and Lemma 2.2
  (lines 198–211).

## Formalization Notes

- In Lemma 2.2 (`main.tex:198–200`), completeness of $\ell^1_w$, continuous skew-symmetric
  extension `‖[x, y]‖ ≤ B ‖x‖ ‖y‖`, and `‖ad_x‖ ≤ B ‖x‖` hold for any positive weight sequence
  `w_n > 0` and skew-symmetric structure constants `c_{m,n}^k = -c_{n,m}^k` with `B < ∞`, whereas
  the Malcev identity on the completion additionally requires the Malcev identity on finite-support
  shift generators (`exists_skewShift_not_malcev`).
-/

public noncomputable section

open Filter Set SequenceSpace
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2511_06357

/-- Canonical Banach space $\ell^1_w(\mathbb{N}, \mathbb{R})$ of formal shift series
`x = ∑_{n ≥ 0} a_n S^n` with norm `‖x‖ = ∑_{n ≥ 0} |a_n| w_n` (`main.tex:158–161`), realized on
`SequenceSpace.WeightedLp 1 w hw ℝ`. -/
@[nolint defsWithUnderscore]
abbrev ShiftSpace (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) : Type :=
  SequenceSpace.WeightedLp 1 w hw ℝ

/-- The `n`-th shift basis generator `S^n` in `ShiftSpace w hw`. -/
@[nolint defsWithUnderscore]
def shiftGen (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) : ShiftSpace w hw :=
  SequenceSpace.WeightedLp.single 1 n (1 : ℝ)

/-- Coordinate evaluation of `shiftGen w hw n`. -/
@[simp, grind =]
theorem shiftGen_apply (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n k : ℕ) :
    shiftGen w hw n k = if k = n then 1 else 0 := by
  rw [shiftGen, SequenceSpace.WeightedLp.single_apply, Pi.single_apply]

/-- Norm of the `n`-th shift generator: `‖S^n‖ = w n`. -/
@[simp]
theorem norm_shiftGen (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) :
    ‖shiftGen w hw n‖ = w n := by
  rw [shiftGen, SequenceSpace.WeightedLp.norm_single zero_lt_one, Real.norm_eq_abs, abs_one,
    mul_one]

/-- Series expansion `x = ∑' n, x n • S^n` of any element `x : ShiftSpace w hw`. -/
theorem hasSum_shiftGen (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (x : ShiftSpace w hw) :
    HasSum (fun n : ℕ ↦ x n • shiftGen w hw n) x := by
  have hsum_norm : Summable fun n : ℕ ↦ ‖x n • shiftGen w hw n‖ := by
    have h := SequenceSpace.WeightedLp.summable_mul_norm_one x
    refine h.congr fun n ↦ ?_
    rw [norm_smul, norm_shiftGen, mul_comm]
  have hsum : Summable fun n : ℕ ↦ x n • shiftGen w hw n := .of_norm hsum_norm
  convert hsum.hasSum using 1
  ext k
  have heval := (SequenceSpace.WeightedLp.evalCLM ℝ k).map_tsum hsum
  change x k = (∑' n : ℕ, x n • shiftGen w hw n) k
  rw [show ((∑' n : ℕ, x n • shiftGen w hw n) k) =
      SequenceSpace.WeightedLp.evalCLM ℝ k (∑' n : ℕ, x n • shiftGen w hw n) from rfl, heval]
  have hsingle : ∀ n : ℕ, SequenceSpace.WeightedLp.evalCLM ℝ k (x n • shiftGen w hw n) =
      if n = k then x k else 0 := fun n ↦ by
    rw [SequenceSpace.WeightedLp.evalCLM_apply, SequenceSpace.WeightedLp.smul_apply,
      shiftGen_apply]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hkn : k ≠ n := Ne.symm hnk; simp [hnk, hkn]
  simp_rw [hsingle, tsum_ite_eq]

/-- Partial-sum approximation `∑ m ∈ Finset.range N, x m • S^m → x` in `ShiftSpace w hw`. -/
theorem tendsto_sum_range_shiftGen (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (x : ShiftSpace w hw) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, x m • shiftGen w hw m) atTop (𝓝 x) :=
  (hasSum_shiftGen w hw x).tendsto_sum_nat

/-- Local bracket ratio `B_{m,n} = (∑' k, |c m n k| * w k) / (w m * w n)` (`eq:Bmn`,
`main.tex:173`). -/
@[nolint defsWithUnderscore]
def localBracketRatio (w : ℕ → ℝ) (c : ℕ → ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  (∑' k : ℕ, |c m n k| * w k) / (w m * w n)

/-- Definitional unfolding of `localBracketRatio`. -/
theorem localBracketRatio_def (w : ℕ → ℝ) (c : ℕ → ℕ → ℕ → ℝ) :
    localBracketRatio w c = fun m n : ℕ ↦ (∑' k : ℕ, |c m n k| * w k) / (w m * w n) := by rfl

/-- Evaluation formula for `localBracketRatio`. -/
@[simp, grind =]
theorem localBracketRatio_apply (w : ℕ → ℝ) (c : ℕ → ℕ → ℕ → ℝ) (m n : ℕ) :
    localBracketRatio w c m n = (∑' k : ℕ, |c m n k| * w k) / (w m * w n) := by rfl

/-- Nonnegativity of `localBracketRatio w c m n` for positive weights `w`. -/
theorem localBracketRatio_nonneg {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ) (m n : ℕ) :
    0 ≤ localBracketRatio w c m n := by
  rw [localBracketRatio_apply]
  exact div_nonneg (tsum_nonneg fun k ↦ mul_nonneg (abs_nonneg _) (hw k).le)
    (mul_pos (hw m) (hw n)).le

/-- Bracket continuity constant `B = ⨆ p : ℕ × ℕ, B_{p.1, p.2}` (`eq:Bconst`, `main.tex:177`). -/
@[nolint defsWithUnderscore]
def shiftBracketConst (w : ℕ → ℝ) (c : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ⨆ p : ℕ × ℕ, localBracketRatio w c p.1 p.2

/-- Definitional unfolding of `shiftBracketConst`. -/
theorem shiftBracketConst_def (w : ℕ → ℝ) (c : ℕ → ℕ → ℕ → ℝ) :
    shiftBracketConst w c = ⨆ p : ℕ × ℕ, localBracketRatio w c p.1 p.2 := by rfl

/-- Nonnegativity of `shiftBracketConst w c` for positive weights `w`. -/
theorem shiftBracketConst_nonneg {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2)) :
    0 ≤ shiftBracketConst w c := by
  rw [shiftBracketConst_def]
  exact le_ciSup_of_le hB (0, 0) (localBracketRatio_nonneg hw c 0 0)

/-- Each local generator sum `∑' k, |c m n k| * w k` is bounded by `B * w m * w n`. -/
theorem tsum_abs_mul_weight_le {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) {c : ℕ → ℕ → ℕ → ℝ}
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2)) (m n : ℕ) :
    (∑' k : ℕ, |c m n k| * w k) ≤ shiftBracketConst w c * w m * w n := by
  have hle : localBracketRatio w c m n ≤ shiftBracketConst w c := by
    rw [shiftBracketConst_def]
    exact le_ciSup hB (m, n)
  have hpos : 0 < w m * w n := mul_pos (hw m) (hw n)
  have hdiv := (div_le_iff₀ hpos).mp (by simpa only [localBracketRatio_apply] using hle)
  linarith

/-- Upper bound criterion `shiftBracketConst w c ≤ M` from pairwise bounds on
`localBracketRatio w c m n`. -/
theorem shiftBracketConst_le_of_forall {w : ℕ → ℝ} {c : ℕ → ℕ → ℕ → ℝ}
    {M : ℝ} (hM : ∀ m n : ℕ, localBracketRatio w c m n ≤ M) :
    BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2) ∧
      shiftBracketConst w c ≤ M := by
  have hbdd : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2) :=
    ⟨M, by rintro _ ⟨p, rfl⟩; exact hM p.1 p.2⟩
  refine ⟨hbdd, ?_⟩
  rw [shiftBracketConst_def]
  exact ciSup_le fun p ↦ hM p.1 p.2

private lemma summable_weightedLp_prod {X : Type*} [NormedAddCommGroup X] {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) (x y : SequenceSpace.WeightedLp 1 w hw X) :
    Summable fun p : ℕ × ℕ ↦ (w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖) :=
  Summable.mul_of_nonneg (SequenceSpace.WeightedLp.summable_mul_norm_one x)
    (SequenceSpace.WeightedLp.summable_mul_norm_one y)
    (fun m ↦ mul_nonneg (hw m).le (norm_nonneg _))
    (fun n ↦ mul_nonneg (hw n).le (norm_nonneg _))

private lemma tsum_weightedLp_prod_eq_norm_mul {X : Type*} [NormedAddCommGroup X] {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) (x y : SequenceSpace.WeightedLp 1 w hw X) :
    (∑' p : ℕ × ℕ, (w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖)) = ‖x‖ * ‖y‖ := by
  rw [← (SequenceSpace.WeightedLp.summable_mul_norm_one x).tsum_mul_tsum
      (SequenceSpace.WeightedLp.summable_mul_norm_one y) (summable_weightedLp_prod hw x y),
    ← SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one,
    ← SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one]

private lemma summable_shift_majorant {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) {c : ℕ → ℕ → ℕ → ℝ}
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x y : ShiftSpace w hw) :
    Summable (fun q : (ℕ × ℕ) × ℕ ↦ |x q.1.1| * |y q.1.2| * (|c q.1.1 q.1.2 q.2| * w q.2)) := by
  have hnonneg : ∀ q : (ℕ × ℕ) × ℕ,
      0 ≤ |x q.1.1| * |y q.1.2| * (|c q.1.1 q.1.2 q.2| * w q.2) := fun q ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (hw q.2).le)
  have hrow : ∀ p : ℕ × ℕ,
      Summable fun k : ℕ ↦ |x p.1| * |y p.2| * (|c p.1 p.2 k| * w k) := fun p ↦
    (hc_sum p.1 p.2).mul_left (|x p.1| * |y p.2|)
  have houter_dom : Summable fun p : ℕ × ℕ ↦
      shiftBracketConst w c * (w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖) := by
    simpa only [mul_assoc] using (summable_weightedLp_prod hw x y).mul_left (shiftBracketConst w c)
  have houter : Summable fun p : ℕ × ℕ ↦
      ∑' k : ℕ, |x p.1| * |y p.2| * (|c p.1 p.2 k| * w k) := by
    refine Summable.of_nonneg_of_le
      (fun p ↦ tsum_nonneg fun k ↦ hnonneg (p, k)) (fun p ↦ ?_) houter_dom
    rw [tsum_mul_left]
    have hb := tsum_abs_mul_weight_le hw hB p.1 p.2
    calc |x p.1| * |y p.2| * ∑' k : ℕ, |c p.1 p.2 k| * w k
        ≤ |x p.1| * |y p.2| * (shiftBracketConst w c * w p.1 * w p.2) :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = shiftBracketConst w c * (w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖) := by
          simp only [Real.norm_eq_abs]; ring
  exact (summable_prod_of_nonneg hnonneg).mpr ⟨hrow, houter⟩

private lemma summable_shift_coord {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) {c : ℕ → ℕ → ℕ → ℝ}
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x y : ShiftSpace w hw) (k : ℕ) :
    Summable fun p : ℕ × ℕ ↦ x p.1 * y p.2 * c p.1 p.2 k := by
  have hmaj := (summable_shift_majorant hw hc_sum hB x y).prod_symm
  have hk : Summable fun p : ℕ × ℕ ↦ |x p.1| * |y p.2| * (|c p.1 p.2 k| * w k) :=
    hmaj.prod_factor k
  have hk_abs : Summable fun p : ℕ × ℕ ↦ |x p.1 * y p.2 * c p.1 p.2 k| := by
    have hmul := hk.mul_right (w k)⁻¹
    refine hmul.congr fun p ↦ ?_
    have hwk : w k ≠ 0 := (hw k).ne'
    rw [abs_mul, abs_mul]
    field_simp [hwk]
  exact .of_abs hk_abs

private lemma summable_shift_output {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) {c : ℕ → ℕ → ℕ → ℝ}
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x y : ShiftSpace w hw) :
    Summable fun k : ℕ ↦ w k * ‖∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k‖ := by
  have hmaj := (summable_shift_majorant hw hc_sum hB x y).prod_symm
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw k).le (norm_nonneg _)) (fun k ↦ ?_)
    hmaj.prod
  have hcoord := summable_shift_coord hw hc_sum hB x y k
  have hnorm : ‖∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k‖ ≤
      ∑' p : ℕ × ℕ, ‖x p.1 * y p.2 * c p.1 p.2 k‖ :=
    norm_tsum_le_tsum_norm hcoord.norm
  calc w k * ‖∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k‖
      ≤ w k * ∑' p : ℕ × ℕ, ‖x p.1 * y p.2 * c p.1 p.2 k‖ :=
        mul_le_mul_of_nonneg_left hnorm (hw k).le
    _ = ∑' p : ℕ × ℕ, w k * ‖x p.1 * y p.2 * c p.1 p.2 k‖ := tsum_mul_left.symm
    _ = ∑' p : ℕ × ℕ, |x p.1| * |y p.2| * (|c p.1 p.2 k| * w k) := by
        refine tsum_congr fun p ↦ ?_
        simp only [Real.norm_eq_abs, abs_mul]; ring

/-- Continuous extension of the generator shift bracket `[S^m, S^n] = ∑_k c_{m,n}^k S^k` to the
Banach space `ShiftSpace w hw` (Lemma 2.2, `main.tex:198–211`). -/
@[nolint defsWithUnderscore]
def shiftBracket (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x y : ShiftSpace w hw) : ShiftSpace w hw :=
  SequenceSpace.WeightedLp.ofSummableOne
    (fun k : ℕ ↦ ∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k)
    (summable_shift_output hw hc_sum hB x y)

/-- Coordinate formula `[x, y]_k = ∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k` for
`shiftBracket`. -/
@[simp, grind =]
theorem shiftBracket_apply (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x y : ShiftSpace w hw) (k : ℕ) :
    shiftBracket w hw c hc_sum hB x y k = ∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k := by rfl

/-- On shift basis generators `S^m, S^n`, `[S^m, S^n]_k = c m n k` (`eq:shiftbracket`,
`main.tex:164`). -/
theorem shiftBracket_shiftGen_apply (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (m n k : ℕ) :
    shiftBracket w hw c hc_sum hB (shiftGen w hw m) (shiftGen w hw n) k = c m n k := by
  rw [shiftBracket_apply]
  have hterm : ∀ p : ℕ × ℕ, shiftGen w hw m p.1 * shiftGen w hw n p.2 * c p.1 p.2 k =
      if p = (m, n) then c m n k else 0 := fun p ↦ by
    rcases p with ⟨i, j⟩
    simp only [shiftGen_apply, Prod.mk.injEq]
    by_cases hi : i = m <;> by_cases hj : j = n <;> simp [hi, hj]
  simp_rw [hterm, tsum_ite_eq]

/-- Additivity of `shiftBracket` in its first argument. -/
theorem shiftBracket_add_left (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x₁ x₂ y : ShiftSpace w hw) :
    shiftBracket w hw c hc_sum hB (x₁ + x₂) y =
      shiftBracket w hw c hc_sum hB x₁ y + shiftBracket w hw c hc_sum hB x₂ y := by
  ext k
  simp only [shiftBracket_apply, SequenceSpace.WeightedLp.add_apply]
  have h₁ := summable_shift_coord hw hc_sum hB x₁ y k
  have h₂ := summable_shift_coord hw hc_sum hB x₂ y k
  rw [← h₁.tsum_add h₂]
  refine tsum_congr fun p ↦ by ring

/-- Additivity of `shiftBracket` in its second argument. -/
theorem shiftBracket_add_right (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x y₁ y₂ : ShiftSpace w hw) :
    shiftBracket w hw c hc_sum hB x (y₁ + y₂) =
      shiftBracket w hw c hc_sum hB x y₁ + shiftBracket w hw c hc_sum hB x y₂ := by
  ext k
  simp only [shiftBracket_apply, SequenceSpace.WeightedLp.add_apply]
  have h₁ := summable_shift_coord hw hc_sum hB x y₁ k
  have h₂ := summable_shift_coord hw hc_sum hB x y₂ k
  rw [← h₁.tsum_add h₂]
  refine tsum_congr fun p ↦ by ring

/-- Scalar linearity of `shiftBracket` in its first argument. -/
theorem shiftBracket_smul_left (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (r : ℝ) (x y : ShiftSpace w hw) :
    shiftBracket w hw c hc_sum hB (r • x) y = r • shiftBracket w hw c hc_sum hB x y := by
  ext k
  simp only [shiftBracket_apply, SequenceSpace.WeightedLp.smul_apply, smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr fun p ↦ by ring

/-- Scalar linearity of `shiftBracket` in its second argument. -/
theorem shiftBracket_smul_right (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (r : ℝ) (x y : ShiftSpace w hw) :
    shiftBracket w hw c hc_sum hB x (r • y) = r • shiftBracket w hw c hc_sum hB x y := by
  ext k
  simp only [shiftBracket_apply, SequenceSpace.WeightedLp.smul_apply, smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr fun p ↦ by ring

/-- Skew-symmetry `shiftBracket x y = -shiftBracket y x` inherited from `c m n k = -c n m k`. -/
theorem shiftBracket_skew (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_skew : ∀ m n k : ℕ, c m n k = -c n m k)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x y : ShiftSpace w hw) :
    shiftBracket w hw c hc_sum hB x y = -shiftBracket w hw c hc_sum hB y x := by
  ext k
  simp only [shiftBracket_apply, SequenceSpace.WeightedLp.neg_apply, ← tsum_neg]
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hc_skew p.1 p.2 k]
  ring

/-- Diagonal vanishing `shiftBracket x x = 0` inherited from `c m n k = -c n m k`. -/
theorem shiftBracket_self (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_skew : ∀ m n k : ℕ, c m n k = -c n m k)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x : ShiftSpace w hw) :
    shiftBracket w hw c hc_sum hB x x = 0 := by
  ext k
  have h := congrArg (fun z : ShiftSpace w hw ↦ z k)
    (shiftBracket_skew w hw c hc_skew hc_sum hB x x)
  simp only [SequenceSpace.WeightedLp.neg_apply, SequenceSpace.WeightedLp.zero_apply] at h ⊢
  linarith

/-- **Lemma 2.2 bracket continuity estimate (`main.tex:198–209`)**:
for all `x, y ∈ ShiftSpace w hw`, `‖shiftBracket x y‖ ≤ shiftBracketConst w c * ‖x‖ * ‖y‖`. -/
theorem norm_shiftBracket_le (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x y : ShiftSpace w hw) :
    ‖shiftBracket w hw c hc_sum hB x y‖ ≤ shiftBracketConst w c * ‖x‖ * ‖y‖ := by
  rw [SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one]
  have hout := summable_shift_output hw hc_sum hB x y
  have hmaj := summable_shift_majorant hw hc_sum hB x y
  have hmaj_symm := hmaj.prod_symm
  have hle_row : ∀ k : ℕ, w k * ‖shiftBracket w hw c hc_sum hB x y k‖ ≤
      ∑' p : ℕ × ℕ, |x p.1| * |y p.2| * (|c p.1 p.2 k| * w k) := fun k ↦ by
    rw [shiftBracket_apply]
    have hcoord := summable_shift_coord hw hc_sum hB x y k
    calc w k * ‖∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k‖
        ≤ w k * ∑' p : ℕ × ℕ, ‖x p.1 * y p.2 * c p.1 p.2 k‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hcoord.norm) (hw k).le
      _ = ∑' p : ℕ × ℕ, w k * ‖x p.1 * y p.2 * c p.1 p.2 k‖ := tsum_mul_left.symm
      _ = ∑' p : ℕ × ℕ, |x p.1| * |y p.2| * (|c p.1 p.2 k| * w k) := by
          refine tsum_congr fun p ↦ ?_
          simp only [Real.norm_eq_abs, abs_mul]; ring
  have h1 : (∑' k : ℕ, w k * ‖shiftBracket w hw c hc_sum hB x y k‖) ≤
      ∑' k : ℕ, ∑' p : ℕ × ℕ, |x p.1| * |y p.2| * (|c p.1 p.2 k| * w k) :=
    Summable.tsum_le_tsum hle_row hout hmaj_symm.prod
  have hswap : (∑' k : ℕ, ∑' p : ℕ × ℕ, |x p.1| * |y p.2| * (|c p.1 p.2 k| * w k)) =
      ∑' p : ℕ × ℕ, ∑' k : ℕ, |x p.1| * |y p.2| * (|c p.1 p.2 k| * w k) := by
    have hA := hmaj_symm.tsum_prod' (fun k ↦ hmaj_symm.prod_factor k)
    have hC := hmaj.tsum_prod' (fun p ↦ hmaj.prod_factor p)
    have hB_eq : (∑' q : ℕ × (ℕ × ℕ), |x q.2.1| * |y q.2.2| * (|c q.2.1 q.2.2 q.1| * w q.1)) =
        ∑' q : (ℕ × ℕ) × ℕ, |x q.1.1| * |y q.1.2| * (|c q.1.1 q.1.2 q.2| * w q.2) :=
      (Equiv.prodComm ℕ (ℕ × ℕ)).tsum_eq
        (fun q : (ℕ × ℕ) × ℕ ↦ |x q.1.1| * |y q.1.2| * (|c q.1.1 q.1.2 q.2| * w q.2))
    exact hA.symm.trans (hB_eq.trans hC)
  have hdom : Summable fun p : ℕ × ℕ ↦
      shiftBracketConst w c * ((w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖)) :=
    (summable_weightedLp_prod hw x y).mul_left (shiftBracketConst w c)
  have h2 : (∑' p : ℕ × ℕ, ∑' k : ℕ, |x p.1| * |y p.2| * (|c p.1 p.2 k| * w k)) ≤
      ∑' p : ℕ × ℕ, shiftBracketConst w c * ((w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖)) := by
    refine Summable.tsum_le_tsum (fun p ↦ ?_) hmaj.prod hdom
    rw [tsum_mul_left]
    calc |x p.1| * |y p.2| * ∑' k : ℕ, |c p.1 p.2 k| * w k
        ≤ |x p.1| * |y p.2| * (shiftBracketConst w c * w p.1 * w p.2) :=
          mul_le_mul_of_nonneg_left (tsum_abs_mul_weight_le hw hB p.1 p.2)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = shiftBracketConst w c * ((w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖)) := by
          simp only [Real.norm_eq_abs]; ring
  calc (∑' k : ℕ, w k * ‖shiftBracket w hw c hc_sum hB x y k‖)
      ≤ ∑' p : ℕ × ℕ, shiftBracketConst w c * ((w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖)) :=
        h1.trans (hswap.le.trans h2)
    _ = shiftBracketConst w c * ∑' p : ℕ × ℕ, (w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖) :=
        tsum_mul_left
    _ = shiftBracketConst w c * ‖x‖ * ‖y‖ := by
        rw [tsum_weightedLp_prod_eq_norm_mul hw x y, mul_assoc]

/-- Continuous bilinear map `ShiftSpace w hw →L[ℝ] ShiftSpace w hw →L[ℝ] ShiftSpace w hw`
representing `shiftBracket`. -/
@[nolint defsWithUnderscore]
def shiftBracketCLM (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2)) :
    ShiftSpace w hw →L[ℝ] ShiftSpace w hw →L[ℝ] ShiftSpace w hw :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ shiftBracket w hw c hc_sum hB x y
          map_add' := fun y₁ y₂ ↦ shiftBracket_add_right w hw c hc_sum hB x y₁ y₂
          map_smul' := fun r y ↦ shiftBracket_smul_right w hw c hc_sum hB r x y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦
        shiftBracket_add_left w hw c hc_sum hB x₁ x₂ y
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦
        shiftBracket_smul_left w hw c hc_sum hB r x y }
    (shiftBracketConst w c) fun x y ↦ norm_shiftBracket_le w hw c hc_sum hB x y

/-- Evaluation formula for `shiftBracketCLM`. -/
@[simp, grind =]
theorem shiftBracketCLM_apply (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x y : ShiftSpace w hw) :
    shiftBracketCLM w hw c hc_sum hB x y = shiftBracket w hw c hc_sum hB x y := by rfl

/-- Bounded adjoint operator `ad_x = shiftBracketCLM x` on `ShiftSpace w hw`
(Lemma 2.2, `main.tex:200`). -/
@[nolint defsWithUnderscore]
def shiftAdCLM (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x : ShiftSpace w hw) : ShiftSpace w hw →L[ℝ] ShiftSpace w hw :=
  shiftBracketCLM w hw c hc_sum hB x

/-- Evaluation formula for `shiftAdCLM`. -/
@[simp, grind =]
theorem shiftAdCLM_apply (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x y : ShiftSpace w hw) :
    shiftAdCLM w hw c hc_sum hB x y = shiftBracket w hw c hc_sum hB x y := by rfl

/-- **Lemma 2.2 adjoint bound (`main.tex:200`)**:
`‖ad_x‖ ≤ shiftBracketConst w c * ‖x‖` for all `x ∈ ShiftSpace w hw`. -/
theorem norm_shiftAdCLM_le (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x : ShiftSpace w hw) :
    ‖shiftAdCLM w hw c hc_sum hB x‖ ≤ shiftBracketConst w c * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (shiftBracketConst_nonneg hw c hB) (norm_nonneg x)) fun y ↦ ?_
  rw [shiftAdCLM_apply]
  exact norm_shiftBracket_le w hw c hc_sum hB x y

/-- Joint continuity of `shiftBracket` on `ShiftSpace w hw × ShiftSpace w hw`. -/
theorem continuous_shiftBracket (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2)) :
    Continuous (fun p : ShiftSpace w hw × ShiftSpace w hw ↦
      shiftBracket w hw c hc_sum hB p.1 p.2) :=
  (shiftBracketCLM w hw c hc_sum hB).isBoundedBilinearMap.continuous

/-- The Malcev Jacobian `J(x, y, z) = [[x, y], z] + [[y, z], x] + [[z, x], y]` evaluated with
respect to `shiftBracket w hw c hc_sum hB`. -/
@[nolint defsWithUnderscore]
def shiftMalcevJacobian (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x y z : ShiftSpace w hw) : ShiftSpace w hw :=
  shiftBracket w hw c hc_sum hB (shiftBracket w hw c hc_sum hB x y) z +
    shiftBracket w hw c hc_sum hB (shiftBracket w hw c hc_sum hB y z) x +
    shiftBracket w hw c hc_sum hB (shiftBracket w hw c hc_sum hB z x) y

/-- Evaluation formula for `shiftMalcevJacobian`. -/
@[simp, grind =]
theorem shiftMalcevJacobian_apply (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (x y z : ShiftSpace w hw) :
    shiftMalcevJacobian w hw c hc_sum hB x y z =
      shiftBracket w hw c hc_sum hB (shiftBracket w hw c hc_sum hB x y) z +
        shiftBracket w hw c hc_sum hB (shiftBracket w hw c hc_sum hB y z) x +
        shiftBracket w hw c hc_sum hB (shiftBracket w hw c hc_sum hB z x) y := by rfl

private lemma tendsto_shiftBracket_seq {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) {c : ℕ → ℕ → ℕ → ℝ}
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    {uSeq vSeq : ℕ → ShiftSpace w hw} {u v : ShiftSpace w hw}
    (hu : Tendsto uSeq atTop (𝓝 u)) (hv : Tendsto vSeq atTop (𝓝 v)) :
    Tendsto (fun N : ℕ ↦ shiftBracket w hw c hc_sum hB (uSeq N) (vSeq N)) atTop
      (𝓝 (shiftBracket w hw c hc_sum hB u v)) :=
  ((continuous_shiftBracket w hw c hc_sum hB).tendsto (u, v)).comp (hu.prodMk_nhds hv)

/-- Density extension of the Malcev identity from `Submodule.span ℝ (Set.range (shiftGen w hw))`
to all of `ShiftSpace w hw`. -/
theorem shiftBracket_malcev_jacobi_of_span (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → ℝ) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (hmalcev : ∀ x y z : ShiftSpace w hw,
      x ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      y ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      z ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      shiftMalcevJacobian w hw c hc_sum hB x y (shiftBracket w hw c hc_sum hB x z) =
        shiftBracket w hw c hc_sum hB (shiftMalcevJacobian w hw c hc_sum hB x y z) x)
    (x y z : ShiftSpace w hw) :
    shiftMalcevJacobian w hw c hc_sum hB x y (shiftBracket w hw c hc_sum hB x z) =
      shiftBracket w hw c hc_sum hB (shiftMalcevJacobian w hw c hc_sum hB x y z) x := by
  let S := Submodule.span ℝ (Set.range (shiftGen w hw))
  have hmem : ∀ (u : ShiftSpace w hw) (N : ℕ),
      (∑ m ∈ Finset.range N, u m • shiftGen w hw m) ∈ S := fun u N ↦
    Submodule.sum_mem S fun m _ ↦ Submodule.smul_mem S (u m) (Submodule.subset_span ⟨m, rfl⟩)
  let xSeq : ℕ → ShiftSpace w hw := fun N ↦ ∑ m ∈ Finset.range N, x m • shiftGen w hw m
  let ySeq : ℕ → ShiftSpace w hw := fun N ↦ ∑ m ∈ Finset.range N, y m • shiftGen w hw m
  let zSeq : ℕ → ShiftSpace w hw := fun N ↦ ∑ m ∈ Finset.range N, z m • shiftGen w hw m
  have hx : Tendsto xSeq atTop (𝓝 x) := tendsto_sum_range_shiftGen w hw x
  have hy : Tendsto ySeq atTop (𝓝 y) := tendsto_sum_range_shiftGen w hw y
  have hz : Tendsto zSeq atTop (𝓝 z) := tendsto_sum_range_shiftGen w hw z
  have hJ : ∀ {aSeq bSeq dSeq : ℕ → ShiftSpace w hw} {a b d : ShiftSpace w hw},
      Tendsto aSeq atTop (𝓝 a) → Tendsto bSeq atTop (𝓝 b) → Tendsto dSeq atTop (𝓝 d) →
      Tendsto (fun N : ℕ ↦ shiftMalcevJacobian w hw c hc_sum hB (aSeq N) (bSeq N) (dSeq N))
        atTop (𝓝 (shiftMalcevJacobian w hw c hc_sum hB a b d)) := by
    intro aSeq bSeq dSeq a b d ha hb hd
    have h1 := tendsto_shiftBracket_seq hw hc_sum hB
      (tendsto_shiftBracket_seq hw hc_sum hB ha hb) hd
    have h2 := tendsto_shiftBracket_seq hw hc_sum hB
      (tendsto_shiftBracket_seq hw hc_sum hB hb hd) ha
    have h3 := tendsto_shiftBracket_seq hw hc_sum hB
      (tendsto_shiftBracket_seq hw hc_sum hB hd ha) hb
    simpa only [shiftMalcevJacobian_apply] using (h1.add h2).add h3
  have hL := hJ hx hy (tendsto_shiftBracket_seq hw hc_sum hB hx hz)
  have hR := tendsto_shiftBracket_seq hw hc_sum hB (hJ hx hy hz) hx
  have heq : (fun N : ℕ ↦ shiftMalcevJacobian w hw c hc_sum hB (xSeq N) (ySeq N)
        (shiftBracket w hw c hc_sum hB (xSeq N) (zSeq N))) =
      (fun N : ℕ ↦ shiftBracket w hw c hc_sum hB
        (shiftMalcevJacobian w hw c hc_sum hB (xSeq N) (ySeq N) (zSeq N)) (xSeq N)) :=
    funext fun N ↦ hmalcev (xSeq N) (ySeq N) (zSeq N) (hmem x N) (hmem y N) (hmem z N)
  exact tendsto_nhds_unique hL (heq ▸ hR)

/-- **Repaired Lemma 2.2**: when `c m n k = -c n m k`, `B < ∞`, and
the Malcev identity holds on the `ℝ`-span of the shift generators `S^n`, the Banach space
`ShiftSpace w hw` equipped with `shiftBracket` forms a `NormedMalcevRing`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def shiftNormedMalcevRingOfSpan (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_skew : ∀ m n k : ℕ, c m n k = -c n m k)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (hmalcev : ∀ x y z : ShiftSpace w hw,
      x ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      y ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      z ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      shiftMalcevJacobian w hw c hc_sum hB x y (shiftBracket w hw c hc_sum hB x z) =
        shiftBracket w hw c hc_sum hB (shiftMalcevJacobian w hw c hc_sum hB x y z) x) :
    NormedMalcevRing (ShiftSpace w hw) :=
  @NormedMalcevRing.mk (ShiftSpace w hw)
    (SequenceSpace.WeightedLp.instNormedAddCommGroup (p := 1) (w := w) (hw := hw) (X := ℝ))
    ⟨shiftBracket w hw c hc_sum hB⟩
    (shiftBracket_add_left w hw c hc_sum hB)
    (shiftBracket_add_right w hw c hc_sum hB)
    (shiftBracket_self w hw c hc_skew hc_sum hB)
    (fun x y z ↦ by
      simpa only [malcevJacobian_apply, shiftMalcevJacobian_apply] using
        shiftBracket_malcev_jacobi_of_span w hw c hc_sum hB hmalcev x y z)

/-- `NormedMalcevAlgebra ℝ` structure accompanying `shiftNormedMalcevRingOfSpan`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def shiftNormedMalcevAlgebraOfSpan (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
    (hc_skew : ∀ m n k : ℕ, c m n k = -c n m k)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2))
    (hmalcev : ∀ x y z : ShiftSpace w hw,
      x ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      y ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      z ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      shiftMalcevJacobian w hw c hc_sum hB x y (shiftBracket w hw c hc_sum hB x z) =
        shiftBracket w hw c hc_sum hB (shiftMalcevJacobian w hw c hc_sum hB x y z) x) :
    @NormedMalcevAlgebra ℝ _ (ShiftSpace w hw)
      (shiftNormedMalcevRingOfSpan w hw c hc_skew hc_sum hB hmalcev) :=
  @NormedMalcevAlgebra.mk ℝ _ (ShiftSpace w hw)
    (shiftNormedMalcevRingOfSpan w hw c hc_skew hc_sum hB hmalcev)
    (SequenceSpace.WeightedLp.instNormedSpace (𝕜 := ℝ) (p := 1) (w := w) (hw := hw) (X := ℝ))
    (shiftBracket_smul_left w hw c hc_sum hB)
    (shiftBracket_smul_right w hw c hc_sum hB)

/-- Counterexample to the unguarded Malcev conclusion of Lemma 2.2:
there exist constant positive weights `w_n = 1` (`w_n ≤ 1 * 1^n`) and skew-symmetric structure
constants `c_{m,n}^k = -c n m k` with `shiftBracketConst w c ≤ 1` whose induced bracket on
`ShiftSpace w hw` violates the Malcev identity on `(S^0, S^1, S^2)`. -/
theorem exists_skewShift_not_malcev :
    ∃ (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
      (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
      (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2)),
      (∀ n : ℕ, w n ≤ 1) ∧
      (∀ m n k : ℕ, c m n k = -c n m k) ∧
      shiftBracketConst w c ≤ 1 ∧
      shiftMalcevJacobian w hw c hc_sum hB (shiftGen w hw 0) (shiftGen w hw 1)
          (shiftBracket w hw c hc_sum hB (shiftGen w hw 0) (shiftGen w hw 2)) ≠
        shiftBracket w hw c hc_sum hB
          (shiftMalcevJacobian w hw c hc_sum hB (shiftGen w hw 0) (shiftGen w hw 1)
            (shiftGen w hw 2))
          (shiftGen w hw 0) := by
  let w : ℕ → ℝ := fun _ ↦ 1
  have hw : ∀ n : ℕ, 0 < w n := fun _ ↦ zero_lt_one
  let c : ℕ → ℕ → ℕ → ℝ := fun m n k ↦
    if m = 0 ∧ n = 2 ∧ k = 2 then 1
    else if m = 2 ∧ n = 0 ∧ k = 2 then -1
    else if m = 1 ∧ n = 2 ∧ k = 3 then 1
    else if m = 2 ∧ n = 1 ∧ k = 3 then -1
    else 0
  have hc_skew : ∀ m n k : ℕ, c m n k = -c n m k := fun m n k ↦ by
    simp only [c]
    split_ifs <;> norm_num <;> omega
  have hc_supp : ∀ m n : ℕ, ∀ k ∉ ({2, 3} : Finset ℕ), |c m n k| * w k = 0 := fun m n k hk ↦ by
    have hk2 : k ≠ 2 := fun h ↦ hk (by simp [h])
    have hk3 : k ≠ 3 := fun h ↦ hk (by simp [h])
    simp [c, w, hk2, hk3]
  have hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k := fun m n ↦
    summable_of_ne_finset_zero (hc_supp m n)
  have hratio : ∀ m n : ℕ, localBracketRatio w c m n ≤ 1 := fun m n ↦ by
    rw [localBracketRatio_apply, tsum_eq_sum (hc_supp m n)]
    have h23 : (∑ k ∈ ({2, 3} : Finset ℕ), |c m n k| * w k) =
        |c m n 2| * w 2 + |c m n 3| * w 3 := by simp
    rw [h23]
    simp only [w, mul_one, div_one, c]
    split_ifs <;> norm_num <;> omega
  obtain ⟨hB, hBle⟩ := shiftBracketConst_le_of_forall hratio
  refine ⟨w, hw, c, hc_sum, hB, fun _ ↦ le_rfl, hc_skew, hBle, ?_⟩
  have h02 : shiftBracket w hw c hc_sum hB (shiftGen w hw 0) (shiftGen w hw 2) =
      shiftGen w hw 2 := by
    ext k
    rw [shiftBracket_shiftGen_apply, shiftGen_apply]
    by_cases hk : k = 2 <;> simp [c, hk]
  have h12 : shiftBracket w hw c hc_sum hB (shiftGen w hw 1) (shiftGen w hw 2) =
      shiftGen w hw 3 := by
    ext k
    rw [shiftBracket_shiftGen_apply, shiftGen_apply]
    by_cases hk : k = 3 <;> simp [c, hk]
  have h01 : shiftBracket w hw c hc_sum hB (shiftGen w hw 0) (shiftGen w hw 1) = 0 := by
    ext k
    rw [shiftBracket_shiftGen_apply]; simp [c]
  have h20 : shiftBracket w hw c hc_sum hB (shiftGen w hw 2) (shiftGen w hw 0) =
      -shiftGen w hw 2 := by
    rw [shiftBracket_skew w hw c hc_skew hc_sum hB, h02]
  have h30 : shiftBracket w hw c hc_sum hB (shiftGen w hw 3) (shiftGen w hw 0) = 0 := by
    ext k
    rw [shiftBracket_shiftGen_apply]; simp [c]
  have h0_zero : shiftBracket w hw c hc_sum hB 0 (shiftGen w hw 2) = 0 := by
    ext k
    simp [shiftBracket_apply]
  have hneg21 : shiftBracket w hw c hc_sum hB (-shiftGen w hw 2) (shiftGen w hw 1) =
      shiftGen w hw 3 := by
    have h21 : shiftBracket w hw c hc_sum hB (shiftGen w hw 2) (shiftGen w hw 1) =
        -shiftGen w hw 3 := by
      rw [shiftBracket_skew w hw c hc_skew hc_sum hB, h12]
    have hsmul := shiftBracket_smul_left w hw c hc_sum hB (-1 : ℝ) (shiftGen w hw 2)
      (shiftGen w hw 1)
    simpa only [neg_one_smul, h21, neg_neg] using hsmul
  have hJ : shiftMalcevJacobian w hw c hc_sum hB (shiftGen w hw 0) (shiftGen w hw 1)
      (shiftGen w hw 2) = shiftGen w hw 3 := by
    rw [shiftMalcevJacobian_apply, h01, h0_zero, h12, h30, h20, hneg21, zero_add, zero_add]
  intro heq
  rw [h02, hJ, h30] at heq
  have hk := congrArg (fun u : ShiftSpace w hw ↦ u 3) heq
  simp [shiftGen_apply] at hk

/-! ### 2. Scalar-general `[RCLike 𝕜]` weighted shift spaces (covering `ℝ` and `ℂ`) -/

section OverRCLike

/-- Canonical weighted Banach space $\ell^1_w(\mathbb{N}, \mathbb{K})$ over `[RCLike 𝕜]`
(covering both `ℝ` and `ℂ`, `main.tex:136, 158–161`). -/
@[nolint defsWithUnderscore]
abbrev ShiftSpaceOver (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) : Type _ :=
  SequenceSpace.WeightedLp 1 w hw 𝕜

/-- The `n`-th shift basis generator `S^n` in `ShiftSpaceOver 𝕜 w hw`. -/
@[nolint defsWithUnderscore]
def shiftGenOver (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) :
    ShiftSpaceOver 𝕜 w hw :=
  SequenceSpace.WeightedLp.single 1 n (1 : 𝕜)

/-- Coordinate evaluation of `shiftGenOver 𝕜 w hw n`. -/
@[simp, grind =]
theorem shiftGenOver_apply (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n k : ℕ) :
    shiftGenOver 𝕜 w hw n k = if k = n then (1 : 𝕜) else 0 := by
  rw [shiftGenOver, SequenceSpace.WeightedLp.single_apply, Pi.single_apply]

/-- Norm of the `n`-th shift generator: `‖S^n‖ = w n`. -/
@[simp]
theorem norm_shiftGenOver (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) :
    ‖shiftGenOver 𝕜 w hw n‖ = w n := by
  rw [shiftGenOver, SequenceSpace.WeightedLp.norm_single zero_lt_one, norm_one, mul_one]

/-- Series expansion `x = ∑' n, x n • S^n` of any element `x : ShiftSpaceOver 𝕜 w hw`. -/
theorem hasSum_shiftGenOver (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (x : ShiftSpaceOver 𝕜 w hw) :
    HasSum (fun n : ℕ ↦ x n • shiftGenOver 𝕜 w hw n) x := by
  have hsum_norm : Summable fun n : ℕ ↦ ‖x n • shiftGenOver 𝕜 w hw n‖ := by
    have h := SequenceSpace.WeightedLp.summable_mul_norm_one x
    refine h.congr fun n ↦ ?_
    rw [norm_smul, norm_shiftGenOver, mul_comm]
  have hsum : Summable fun n : ℕ ↦ x n • shiftGenOver 𝕜 w hw n := .of_norm hsum_norm
  convert hsum.hasSum using 1
  ext k
  have heval := (SequenceSpace.WeightedLp.evalCLM 𝕜 k).map_tsum hsum
  change x k = (∑' n : ℕ, x n • shiftGenOver 𝕜 w hw n) k
  rw [show ((∑' n : ℕ, x n • shiftGenOver 𝕜 w hw n) k) =
      SequenceSpace.WeightedLp.evalCLM 𝕜 k (∑' n : ℕ, x n • shiftGenOver 𝕜 w hw n) from rfl,
    heval]
  have hsingle : ∀ n : ℕ, SequenceSpace.WeightedLp.evalCLM 𝕜 k (x n • shiftGenOver 𝕜 w hw n) =
      if n = k then x k else 0 := fun n ↦ by
    rw [SequenceSpace.WeightedLp.evalCLM_apply, SequenceSpace.WeightedLp.smul_apply,
      shiftGenOver_apply]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hkn : k ≠ n := Ne.symm hnk; simp [hnk, hkn]
  simp_rw [hsingle, tsum_ite_eq]

/-- Partial-sum approximation `∑ m ∈ Finset.range N, x m • S^m → x` in `ShiftSpaceOver 𝕜 w hw`.
-/
theorem tendsto_sum_range_shiftGenOver (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (x : ShiftSpaceOver 𝕜 w hw) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, x m • shiftGenOver 𝕜 w hw m) atTop (𝓝 x) :=
  (hasSum_shiftGenOver 𝕜 w hw x).tendsto_sum_nat

/-- Local bracket ratio `B_{m,n} = (∑' k, ‖c m n k‖ * w k) / (w m * w n)` over `𝕜`
(`main.tex:173`). -/
@[nolint defsWithUnderscore]
def localBracketRatioOver {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ) (c : ℕ → ℕ → ℕ → 𝕜) (m n : ℕ) :
    ℝ :=
  (∑' k : ℕ, ‖c m n k‖ * w k) / (w m * w n)

/-- Evaluation formula for `localBracketRatioOver`. -/
@[simp, grind =]
theorem localBracketRatioOver_apply {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ) (c : ℕ → ℕ → ℕ → 𝕜)
    (m n : ℕ) :
    localBracketRatioOver w c m n = (∑' k : ℕ, ‖c m n k‖ * w k) / (w m * w n) := by rfl

/-- Nonnegativity of `localBracketRatioOver w c m n` for positive weights `w`. -/
theorem localBracketRatioOver_nonneg {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (m n : ℕ) : 0 ≤ localBracketRatioOver w c m n := by
  rw [localBracketRatioOver_apply]
  exact div_nonneg (tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _) (hw k).le)
    (mul_pos (hw m) (hw n)).le

/-- Bracket continuity constant `B = ⨆ p : ℕ × ℕ, localBracketRatioOver w c p.1 p.2`
(`main.tex:177`). -/
@[nolint defsWithUnderscore]
def shiftBracketConstOver {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ) (c : ℕ → ℕ → ℕ → 𝕜) : ℝ :=
  ⨆ p : ℕ × ℕ, localBracketRatioOver w c p.1 p.2

/-- Definitional unfolding of `shiftBracketConstOver`. -/
theorem shiftBracketConstOver_def {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ) (c : ℕ → ℕ → ℕ → 𝕜) :
    shiftBracketConstOver w c = ⨆ p : ℕ × ℕ, localBracketRatioOver w c p.1 p.2 := by rfl

/-- Nonnegativity of `shiftBracketConstOver w c` for positive weights `w`. -/
theorem shiftBracketConstOver_nonneg {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2)) :
    0 ≤ shiftBracketConstOver w c := by
  rw [shiftBracketConstOver_def]
  exact le_ciSup_of_le hB (0, 0) (localBracketRatioOver_nonneg hw c 0 0)

private lemma tsum_norm_mul_weight_le_over {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {c : ℕ → ℕ → ℕ → 𝕜}
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2)) (m n : ℕ) :
    (∑' k : ℕ, ‖c m n k‖ * w k) ≤ shiftBracketConstOver w c * w m * w n := by
  have hle : localBracketRatioOver w c m n ≤ shiftBracketConstOver w c := by
    rw [shiftBracketConstOver_def]
    exact le_ciSup hB (m, n)
  have hpos : 0 < w m * w n := mul_pos (hw m) (hw n)
  have hdiv := (div_le_iff₀ hpos).mp (by simpa only [localBracketRatioOver_apply] using hle)
  linarith

private lemma summable_shiftOver_majorant {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {c : ℕ → ℕ → ℕ → 𝕜}
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x y : ShiftSpaceOver 𝕜 w hw) :
    Summable (fun q : (ℕ × ℕ) × ℕ ↦
      ‖x q.1.1‖ * ‖y q.1.2‖ * (‖c q.1.1 q.1.2 q.2‖ * w q.2)) := by
  have hnonneg : ∀ q : (ℕ × ℕ) × ℕ,
      0 ≤ ‖x q.1.1‖ * ‖y q.1.2‖ * (‖c q.1.1 q.1.2 q.2‖ * w q.2) := fun q ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (hw q.2).le)
  have hrow : ∀ p : ℕ × ℕ,
      Summable fun k : ℕ ↦ ‖x p.1‖ * ‖y p.2‖ * (‖c p.1 p.2 k‖ * w k) := fun p ↦
    (hc_sum p.1 p.2).mul_left (‖x p.1‖ * ‖y p.2‖)
  have houter_dom : Summable fun p : ℕ × ℕ ↦
      shiftBracketConstOver w c * (w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖) := by
    simpa only [mul_assoc] using
      (summable_weightedLp_prod hw x y).mul_left (shiftBracketConstOver w c)
  have houter : Summable fun p : ℕ × ℕ ↦
      ∑' k : ℕ, ‖x p.1‖ * ‖y p.2‖ * (‖c p.1 p.2 k‖ * w k) := by
    refine Summable.of_nonneg_of_le
      (fun p ↦ tsum_nonneg fun k ↦ hnonneg (p, k)) (fun p ↦ ?_) houter_dom
    rw [tsum_mul_left]
    have hb := tsum_norm_mul_weight_le_over hw hB p.1 p.2
    calc ‖x p.1‖ * ‖y p.2‖ * ∑' k : ℕ, ‖c p.1 p.2 k‖ * w k
        ≤ ‖x p.1‖ * ‖y p.2‖ * (shiftBracketConstOver w c * w p.1 * w p.2) :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = shiftBracketConstOver w c * (w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖) := by ring
  exact (summable_prod_of_nonneg hnonneg).mpr ⟨hrow, houter⟩

private lemma summable_shiftOver_coord {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {c : ℕ → ℕ → ℕ → 𝕜}
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x y : ShiftSpaceOver 𝕜 w hw) (k : ℕ) :
    Summable fun p : ℕ × ℕ ↦ x p.1 * y p.2 * c p.1 p.2 k := by
  have hmaj := (summable_shiftOver_majorant hw hc_sum hB x y).prod_symm
  have hk : Summable fun p : ℕ × ℕ ↦ ‖x p.1‖ * ‖y p.2‖ * (‖c p.1 p.2 k‖ * w k) :=
    hmaj.prod_factor k
  have hk_norm : Summable fun p : ℕ × ℕ ↦ ‖x p.1 * y p.2 * c p.1 p.2 k‖ := by
    have hmul := hk.mul_right (w k)⁻¹
    refine hmul.congr fun p ↦ ?_
    have hwk : w k ≠ 0 := (hw k).ne'
    rw [norm_mul, norm_mul]
    field_simp [hwk]
  exact .of_norm hk_norm

private lemma summable_shiftOver_output {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {c : ℕ → ℕ → ℕ → 𝕜}
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x y : ShiftSpaceOver 𝕜 w hw) :
    Summable fun k : ℕ ↦ w k * ‖∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k‖ := by
  have hmaj := (summable_shiftOver_majorant hw hc_sum hB x y).prod_symm
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw k).le (norm_nonneg _)) (fun k ↦ ?_)
    hmaj.prod
  have hcoord := summable_shiftOver_coord hw hc_sum hB x y k
  have hnorm : ‖∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k‖ ≤
      ∑' p : ℕ × ℕ, ‖x p.1 * y p.2 * c p.1 p.2 k‖ :=
    norm_tsum_le_tsum_norm hcoord.norm
  calc w k * ‖∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k‖
      ≤ w k * ∑' p : ℕ × ℕ, ‖x p.1 * y p.2 * c p.1 p.2 k‖ :=
        mul_le_mul_of_nonneg_left hnorm (hw k).le
    _ = ∑' p : ℕ × ℕ, w k * ‖x p.1 * y p.2 * c p.1 p.2 k‖ := tsum_mul_left.symm
    _ = ∑' p : ℕ × ℕ, ‖x p.1‖ * ‖y p.2‖ * (‖c p.1 p.2 k‖ * w k) := by
        refine tsum_congr fun p ↦ ?_
        rw [norm_mul, norm_mul]; ring

/-- Continuous extension of the generator shift bracket `[S^m, S^n] = ∑_k c_{m,n}^k S^k` to
`ShiftSpaceOver 𝕜 w hw` over `[RCLike 𝕜]` (Lemma 2.2, `main.tex:198–211`). -/
@[nolint defsWithUnderscore]
def shiftBracketOver (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x y : ShiftSpaceOver 𝕜 w hw) : ShiftSpaceOver 𝕜 w hw :=
  SequenceSpace.WeightedLp.ofSummableOne
    (fun k : ℕ ↦ ∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k)
    (summable_shiftOver_output hw hc_sum hB x y)

/-- Coordinate formula for `shiftBracketOver`. -/
@[simp, grind =]
theorem shiftBracketOver_apply (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x y : ShiftSpaceOver 𝕜 w hw) (k : ℕ) :
    shiftBracketOver 𝕜 w hw c hc_sum hB x y k =
      ∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k := by rfl

/-- On shift basis generators `S^m, S^n`, `[S^m, S^n]_k = c m n k` over `[RCLike 𝕜]`. -/
theorem shiftBracketOver_shiftGenOver_apply (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (m n k : ℕ) :
    shiftBracketOver 𝕜 w hw c hc_sum hB (shiftGenOver 𝕜 w hw m) (shiftGenOver 𝕜 w hw n) k =
      c m n k := by
  rw [shiftBracketOver_apply]
  have hterm : ∀ p : ℕ × ℕ,
      shiftGenOver 𝕜 w hw m p.1 * shiftGenOver 𝕜 w hw n p.2 * c p.1 p.2 k =
        if p = (m, n) then c m n k else 0 := fun p ↦ by
    rcases p with ⟨i, j⟩
    simp only [shiftGenOver_apply, Prod.mk.injEq]
    by_cases hi : i = m <;> by_cases hj : j = n <;> simp [hi, hj]
  simp_rw [hterm, tsum_ite_eq]

/-- Additivity of `shiftBracketOver` in its first argument. -/
theorem shiftBracketOver_add_left (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x₁ x₂ y : ShiftSpaceOver 𝕜 w hw) :
    shiftBracketOver 𝕜 w hw c hc_sum hB (x₁ + x₂) y =
      shiftBracketOver 𝕜 w hw c hc_sum hB x₁ y + shiftBracketOver 𝕜 w hw c hc_sum hB x₂ y := by
  ext k
  simp only [shiftBracketOver_apply, SequenceSpace.WeightedLp.add_apply]
  have h₁ := summable_shiftOver_coord hw hc_sum hB x₁ y k
  have h₂ := summable_shiftOver_coord hw hc_sum hB x₂ y k
  rw [← h₁.tsum_add h₂]
  refine tsum_congr fun p ↦ by ring

/-- Additivity of `shiftBracketOver` in its second argument. -/
theorem shiftBracketOver_add_right (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x y₁ y₂ : ShiftSpaceOver 𝕜 w hw) :
    shiftBracketOver 𝕜 w hw c hc_sum hB x (y₁ + y₂) =
      shiftBracketOver 𝕜 w hw c hc_sum hB x y₁ + shiftBracketOver 𝕜 w hw c hc_sum hB x y₂ := by
  ext k
  simp only [shiftBracketOver_apply, SequenceSpace.WeightedLp.add_apply]
  have h₁ := summable_shiftOver_coord hw hc_sum hB x y₁ k
  have h₂ := summable_shiftOver_coord hw hc_sum hB x y₂ k
  rw [← h₁.tsum_add h₂]
  refine tsum_congr fun p ↦ by ring

/-- Scalar linearity of `shiftBracketOver` in its first argument. -/
theorem shiftBracketOver_smul_left (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (r : 𝕜) (x y : ShiftSpaceOver 𝕜 w hw) :
    shiftBracketOver 𝕜 w hw c hc_sum hB (r • x) y =
      r • shiftBracketOver 𝕜 w hw c hc_sum hB x y := by
  ext k
  simp only [shiftBracketOver_apply, SequenceSpace.WeightedLp.smul_apply, smul_eq_mul,
    ← tsum_mul_left]
  refine tsum_congr fun p ↦ by ring

/-- Scalar linearity of `shiftBracketOver` in its second argument. -/
theorem shiftBracketOver_smul_right (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (r : 𝕜) (x y : ShiftSpaceOver 𝕜 w hw) :
    shiftBracketOver 𝕜 w hw c hc_sum hB x (r • y) =
      r • shiftBracketOver 𝕜 w hw c hc_sum hB x y := by
  ext k
  simp only [shiftBracketOver_apply, SequenceSpace.WeightedLp.smul_apply, smul_eq_mul,
    ← tsum_mul_left]
  refine tsum_congr fun p ↦ by ring

/-- Skew-symmetry `shiftBracketOver x y = -shiftBracketOver y x`. -/
theorem shiftBracketOver_skew (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_skew : ∀ m n k : ℕ, c m n k = -c n m k)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x y : ShiftSpaceOver 𝕜 w hw) :
    shiftBracketOver 𝕜 w hw c hc_sum hB x y = -shiftBracketOver 𝕜 w hw c hc_sum hB y x := by
  ext k
  simp only [shiftBracketOver_apply, SequenceSpace.WeightedLp.neg_apply, ← tsum_neg]
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hc_skew p.1 p.2 k]
  ring

/-- Diagonal vanishing `shiftBracketOver x x = 0`. -/
theorem shiftBracketOver_self (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_skew : ∀ m n k : ℕ, c m n k = -c n m k)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x : ShiftSpaceOver 𝕜 w hw) :
    shiftBracketOver 𝕜 w hw c hc_sum hB x x = 0 := by
  ext k
  have h := congrArg (fun z : ShiftSpaceOver 𝕜 w hw ↦ z k)
    (shiftBracketOver_skew 𝕜 w hw c hc_skew hc_sum hB x x)
  simp only [SequenceSpace.WeightedLp.neg_apply, SequenceSpace.WeightedLp.zero_apply] at h ⊢
  have h2 : (2 : 𝕜) * shiftBracketOver 𝕜 w hw c hc_sum hB x x k = 0 := by
    rw [two_mul]
    conv_lhs => rhs; rw [h]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Lemma 2.2 bracket continuity estimate over `[RCLike 𝕜]` (`main.tex:198–209`)**:
`‖shiftBracketOver 𝕜 x y‖ ≤ shiftBracketConstOver w c * ‖x‖ * ‖y‖`. -/
theorem norm_shiftBracketOver_le (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x y : ShiftSpaceOver 𝕜 w hw) :
    ‖shiftBracketOver 𝕜 w hw c hc_sum hB x y‖ ≤ shiftBracketConstOver w c * ‖x‖ * ‖y‖ := by
  rw [SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one]
  have hout := summable_shiftOver_output hw hc_sum hB x y
  have hmaj := summable_shiftOver_majorant hw hc_sum hB x y
  have hmaj_symm := hmaj.prod_symm
  have hle_row : ∀ k : ℕ, w k * ‖shiftBracketOver 𝕜 w hw c hc_sum hB x y k‖ ≤
      ∑' p : ℕ × ℕ, ‖x p.1‖ * ‖y p.2‖ * (‖c p.1 p.2 k‖ * w k) := fun k ↦ by
    rw [shiftBracketOver_apply]
    have hcoord := summable_shiftOver_coord hw hc_sum hB x y k
    calc w k * ‖∑' p : ℕ × ℕ, x p.1 * y p.2 * c p.1 p.2 k‖
        ≤ w k * ∑' p : ℕ × ℕ, ‖x p.1 * y p.2 * c p.1 p.2 k‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hcoord.norm) (hw k).le
      _ = ∑' p : ℕ × ℕ, w k * ‖x p.1 * y p.2 * c p.1 p.2 k‖ := tsum_mul_left.symm
      _ = ∑' p : ℕ × ℕ, ‖x p.1‖ * ‖y p.2‖ * (‖c p.1 p.2 k‖ * w k) := by
          refine tsum_congr fun p ↦ ?_
          rw [norm_mul, norm_mul]; ring
  have h1 : (∑' k : ℕ, w k * ‖shiftBracketOver 𝕜 w hw c hc_sum hB x y k‖) ≤
      ∑' k : ℕ, ∑' p : ℕ × ℕ, ‖x p.1‖ * ‖y p.2‖ * (‖c p.1 p.2 k‖ * w k) :=
    Summable.tsum_le_tsum hle_row hout hmaj_symm.prod
  have hswap : (∑' k : ℕ, ∑' p : ℕ × ℕ, ‖x p.1‖ * ‖y p.2‖ * (‖c p.1 p.2 k‖ * w k)) =
      ∑' p : ℕ × ℕ, ∑' k : ℕ, ‖x p.1‖ * ‖y p.2‖ * (‖c p.1 p.2 k‖ * w k) := by
    have hA := hmaj_symm.tsum_prod' (fun k ↦ hmaj_symm.prod_factor k)
    have hC := hmaj.tsum_prod' (fun p ↦ hmaj.prod_factor p)
    have hB_eq : (∑' q : ℕ × (ℕ × ℕ),
          ‖x q.2.1‖ * ‖y q.2.2‖ * (‖c q.2.1 q.2.2 q.1‖ * w q.1)) =
        ∑' q : (ℕ × ℕ) × ℕ, ‖x q.1.1‖ * ‖y q.1.2‖ * (‖c q.1.1 q.1.2 q.2‖ * w q.2) :=
      (Equiv.prodComm ℕ (ℕ × ℕ)).tsum_eq
        (fun q : (ℕ × ℕ) × ℕ ↦ ‖x q.1.1‖ * ‖y q.1.2‖ * (‖c q.1.1 q.1.2 q.2‖ * w q.2))
    exact hA.symm.trans (hB_eq.trans hC)
  have hdom : Summable fun p : ℕ × ℕ ↦
      shiftBracketConstOver w c * ((w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖)) :=
    (summable_weightedLp_prod hw x y).mul_left (shiftBracketConstOver w c)
  have h2 : (∑' p : ℕ × ℕ, ∑' k : ℕ, ‖x p.1‖ * ‖y p.2‖ * (‖c p.1 p.2 k‖ * w k)) ≤
      ∑' p : ℕ × ℕ, shiftBracketConstOver w c * ((w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖)) := by
    refine Summable.tsum_le_tsum (fun p ↦ ?_) hmaj.prod hdom
    rw [tsum_mul_left]
    calc ‖x p.1‖ * ‖y p.2‖ * ∑' k : ℕ, ‖c p.1 p.2 k‖ * w k
        ≤ ‖x p.1‖ * ‖y p.2‖ * (shiftBracketConstOver w c * w p.1 * w p.2) :=
          mul_le_mul_of_nonneg_left (tsum_norm_mul_weight_le_over hw hB p.1 p.2)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = shiftBracketConstOver w c * ((w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖)) := by ring
  calc (∑' k : ℕ, w k * ‖shiftBracketOver 𝕜 w hw c hc_sum hB x y k‖)
      ≤ ∑' p : ℕ × ℕ, shiftBracketConstOver w c * ((w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖)) :=
        h1.trans (hswap.le.trans h2)
    _ = shiftBracketConstOver w c * ∑' p : ℕ × ℕ, (w p.1 * ‖x p.1‖) * (w p.2 * ‖y p.2‖) :=
        tsum_mul_left
    _ = shiftBracketConstOver w c * ‖x‖ * ‖y‖ := by
        rw [tsum_weightedLp_prod_eq_norm_mul hw x y, mul_assoc]

/-- Continuous bilinear map realizing `shiftBracketOver 𝕜`. -/
@[nolint defsWithUnderscore]
def shiftBracketCLMOver (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2)) :
    ShiftSpaceOver 𝕜 w hw →L[𝕜] ShiftSpaceOver 𝕜 w hw →L[𝕜] ShiftSpaceOver 𝕜 w hw :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ shiftBracketOver 𝕜 w hw c hc_sum hB x y
          map_add' := fun y₁ y₂ ↦ shiftBracketOver_add_right 𝕜 w hw c hc_sum hB x y₁ y₂
          map_smul' := fun r y ↦ shiftBracketOver_smul_right 𝕜 w hw c hc_sum hB r x y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦
        shiftBracketOver_add_left 𝕜 w hw c hc_sum hB x₁ x₂ y
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦
        shiftBracketOver_smul_left 𝕜 w hw c hc_sum hB r x y }
    (shiftBracketConstOver w c) fun x y ↦ norm_shiftBracketOver_le 𝕜 w hw c hc_sum hB x y

/-- Evaluation formula for `shiftBracketCLMOver`. -/
@[simp, grind =]
theorem shiftBracketCLMOver_apply (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x y : ShiftSpaceOver 𝕜 w hw) :
    shiftBracketCLMOver 𝕜 w hw c hc_sum hB x y =
      shiftBracketOver 𝕜 w hw c hc_sum hB x y := by rfl

/-- Bounded adjoint operator `ad_x` on `ShiftSpaceOver 𝕜 w hw` (`main.tex:200`). -/
@[nolint defsWithUnderscore]
def shiftAdCLMOver (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x : ShiftSpaceOver 𝕜 w hw) : ShiftSpaceOver 𝕜 w hw →L[𝕜] ShiftSpaceOver 𝕜 w hw :=
  shiftBracketCLMOver 𝕜 w hw c hc_sum hB x

/-- Evaluation formula for `shiftAdCLMOver`. -/
@[simp, grind =]
theorem shiftAdCLMOver_apply (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x y : ShiftSpaceOver 𝕜 w hw) :
    shiftAdCLMOver 𝕜 w hw c hc_sum hB x y = shiftBracketOver 𝕜 w hw c hc_sum hB x y := by rfl

/-- **Lemma 2.2 adjoint bound over `[RCLike 𝕜]` (`main.tex:200`)**:
`‖ad_x‖ ≤ shiftBracketConstOver w c * ‖x‖`. -/
theorem norm_shiftAdCLMOver_le (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x : ShiftSpaceOver 𝕜 w hw) :
    ‖shiftAdCLMOver 𝕜 w hw c hc_sum hB x‖ ≤ shiftBracketConstOver w c * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (shiftBracketConstOver_nonneg hw c hB) (norm_nonneg x)) fun y ↦ ?_
  rw [shiftAdCLMOver_apply]
  exact norm_shiftBracketOver_le 𝕜 w hw c hc_sum hB x y

/-- The Malcev Jacobian evaluated with respect to `shiftBracketOver 𝕜`. -/
@[nolint defsWithUnderscore]
def shiftMalcevJacobianOver (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x y z : ShiftSpaceOver 𝕜 w hw) : ShiftSpaceOver 𝕜 w hw :=
  shiftBracketOver 𝕜 w hw c hc_sum hB (shiftBracketOver 𝕜 w hw c hc_sum hB x y) z +
    shiftBracketOver 𝕜 w hw c hc_sum hB (shiftBracketOver 𝕜 w hw c hc_sum hB y z) x +
    shiftBracketOver 𝕜 w hw c hc_sum hB (shiftBracketOver 𝕜 w hw c hc_sum hB z x) y

/-- Evaluation formula for `shiftMalcevJacobianOver`. -/
@[simp, grind =]
theorem shiftMalcevJacobianOver_apply (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (x y z : ShiftSpaceOver 𝕜 w hw) :
    shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB x y z =
      shiftBracketOver 𝕜 w hw c hc_sum hB (shiftBracketOver 𝕜 w hw c hc_sum hB x y) z +
        shiftBracketOver 𝕜 w hw c hc_sum hB (shiftBracketOver 𝕜 w hw c hc_sum hB y z) x +
        shiftBracketOver 𝕜 w hw c hc_sum hB (shiftBracketOver 𝕜 w hw c hc_sum hB z x) y := by rfl

private lemma continuous_shiftBracketOver (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → 𝕜)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2)) :
    Continuous (fun p : ShiftSpaceOver 𝕜 w hw × ShiftSpaceOver 𝕜 w hw ↦
      shiftBracketOver 𝕜 w hw c hc_sum hB p.1 p.2) :=
  (shiftBracketCLMOver 𝕜 w hw c hc_sum hB).isBoundedBilinearMap.continuous

private lemma tendsto_shiftBracketOver_seq (𝕜 : Type*) [RCLike 𝕜] {w : ℕ → ℝ}
    (hw : ∀ n, 0 < w n) {c : ℕ → ℕ → ℕ → 𝕜}
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    {uSeq vSeq : ℕ → ShiftSpaceOver 𝕜 w hw} {u v : ShiftSpaceOver 𝕜 w hw}
    (hu : Tendsto uSeq atTop (𝓝 u)) (hv : Tendsto vSeq atTop (𝓝 v)) :
    Tendsto (fun N : ℕ ↦ shiftBracketOver 𝕜 w hw c hc_sum hB (uSeq N) (vSeq N)) atTop
      (𝓝 (shiftBracketOver 𝕜 w hw c hc_sum hB u v)) :=
  ((continuous_shiftBracketOver 𝕜 w hw c hc_sum hB).tendsto (u, v)).comp (hu.prodMk_nhds hv)

/-- Density extension of the Malcev identity from
`Submodule.span 𝕜 (Set.range (shiftGenOver 𝕜 w hw))` to all of `ShiftSpaceOver 𝕜 w hw`. -/
theorem shiftBracketOver_malcev_jacobi_of_span (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → 𝕜)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (hmalcev : ∀ x y z : ShiftSpaceOver 𝕜 w hw,
      x ∈ Submodule.span 𝕜 (Set.range (shiftGenOver 𝕜 w hw)) →
      y ∈ Submodule.span 𝕜 (Set.range (shiftGenOver 𝕜 w hw)) →
      z ∈ Submodule.span 𝕜 (Set.range (shiftGenOver 𝕜 w hw)) →
      shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB x y
          (shiftBracketOver 𝕜 w hw c hc_sum hB x z) =
        shiftBracketOver 𝕜 w hw c hc_sum hB
          (shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB x y z) x)
    (x y z : ShiftSpaceOver 𝕜 w hw) :
    shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB x y
        (shiftBracketOver 𝕜 w hw c hc_sum hB x z) =
      shiftBracketOver 𝕜 w hw c hc_sum hB
        (shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB x y z) x := by
  let S := Submodule.span 𝕜 (Set.range (shiftGenOver 𝕜 w hw))
  have hmem : ∀ (u : ShiftSpaceOver 𝕜 w hw) (N : ℕ),
      (∑ m ∈ Finset.range N, u m • shiftGenOver 𝕜 w hw m) ∈ S := fun u N ↦
    Submodule.sum_mem S fun m _ ↦ Submodule.smul_mem S (u m) (Submodule.subset_span ⟨m, rfl⟩)
  let xSeq : ℕ → ShiftSpaceOver 𝕜 w hw := fun N ↦ ∑ m ∈ Finset.range N, x m • shiftGenOver 𝕜 w hw m
  let ySeq : ℕ → ShiftSpaceOver 𝕜 w hw := fun N ↦ ∑ m ∈ Finset.range N, y m • shiftGenOver 𝕜 w hw m
  let zSeq : ℕ → ShiftSpaceOver 𝕜 w hw := fun N ↦ ∑ m ∈ Finset.range N, z m • shiftGenOver 𝕜 w hw m
  have hx : Tendsto xSeq atTop (𝓝 x) := tendsto_sum_range_shiftGenOver 𝕜 w hw x
  have hy : Tendsto ySeq atTop (𝓝 y) := tendsto_sum_range_shiftGenOver 𝕜 w hw y
  have hz : Tendsto zSeq atTop (𝓝 z) := tendsto_sum_range_shiftGenOver 𝕜 w hw z
  have hJ : ∀ {aSeq bSeq dSeq : ℕ → ShiftSpaceOver 𝕜 w hw} {a b d : ShiftSpaceOver 𝕜 w hw},
      Tendsto aSeq atTop (𝓝 a) → Tendsto bSeq atTop (𝓝 b) → Tendsto dSeq atTop (𝓝 d) →
      Tendsto (fun N : ℕ ↦
          shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB (aSeq N) (bSeq N) (dSeq N))
        atTop (𝓝 (shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB a b d)) := by
    intro aSeq bSeq dSeq a b d ha hb hd
    have h1 := tendsto_shiftBracketOver_seq 𝕜 hw hc_sum hB
      (tendsto_shiftBracketOver_seq 𝕜 hw hc_sum hB ha hb) hd
    have h2 := tendsto_shiftBracketOver_seq 𝕜 hw hc_sum hB
      (tendsto_shiftBracketOver_seq 𝕜 hw hc_sum hB hb hd) ha
    have h3 := tendsto_shiftBracketOver_seq 𝕜 hw hc_sum hB
      (tendsto_shiftBracketOver_seq 𝕜 hw hc_sum hB hd ha) hb
    simpa only [shiftMalcevJacobianOver] using (h1.add h2).add h3
  have hL := hJ hx hy (tendsto_shiftBracketOver_seq 𝕜 hw hc_sum hB hx hz)
  have hR := tendsto_shiftBracketOver_seq 𝕜 hw hc_sum hB (hJ hx hy hz) hx
  have heq : (fun N : ℕ ↦ shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB (xSeq N) (ySeq N)
        (shiftBracketOver 𝕜 w hw c hc_sum hB (xSeq N) (zSeq N))) =
      (fun N : ℕ ↦ shiftBracketOver 𝕜 w hw c hc_sum hB
        (shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB (xSeq N) (ySeq N) (zSeq N)) (xSeq N)) :=
    funext fun N ↦ hmalcev (xSeq N) (ySeq N) (zSeq N) (hmem x N) (hmem y N) (hmem z N)
  exact tendsto_nhds_unique hL (heq ▸ hR)

/-- **Repaired Lemma 2.2 over `[RCLike 𝕜]`**: `NormedMalcevRing` structure on
`ShiftSpaceOver 𝕜 w hw` induced by `shiftBracketOver`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def shiftNormedMalcevRingOverOfSpan (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_skew : ∀ m n k : ℕ, c m n k = -c n m k)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (hmalcev : ∀ x y z : ShiftSpaceOver 𝕜 w hw,
      x ∈ Submodule.span 𝕜 (Set.range (shiftGenOver 𝕜 w hw)) →
      y ∈ Submodule.span 𝕜 (Set.range (shiftGenOver 𝕜 w hw)) →
      z ∈ Submodule.span 𝕜 (Set.range (shiftGenOver 𝕜 w hw)) →
      shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB x y
          (shiftBracketOver 𝕜 w hw c hc_sum hB x z) =
        shiftBracketOver 𝕜 w hw c hc_sum hB
          (shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB x y z) x) :
    NormedMalcevRing (ShiftSpaceOver 𝕜 w hw) :=
  @NormedMalcevRing.mk (ShiftSpaceOver 𝕜 w hw)
    (SequenceSpace.WeightedLp.instNormedAddCommGroup (p := 1) (w := w) (hw := hw) (X := 𝕜))
    ⟨shiftBracketOver 𝕜 w hw c hc_sum hB⟩
    (shiftBracketOver_add_left 𝕜 w hw c hc_sum hB)
    (shiftBracketOver_add_right 𝕜 w hw c hc_sum hB)
    (shiftBracketOver_self 𝕜 w hw c hc_skew hc_sum hB)
    (fun x y z ↦ by
      simpa only [malcevJacobian_apply, shiftMalcevJacobianOver] using
        shiftBracketOver_malcev_jacobi_of_span 𝕜 w hw c hc_sum hB hmalcev x y z)

/-- `NormedMalcevAlgebra 𝕜` structure over `[RCLike 𝕜]` accompanying
`shiftNormedMalcevRingOverOfSpan` (covering both `ℝ` and `ℂ`, `main.tex:136, 198–200`). -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def shiftNormedMalcevAlgebraOverOfSpan (𝕜 : Type*) [RCLike 𝕜] (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (c : ℕ → ℕ → ℕ → 𝕜) (hc_skew : ∀ m n k : ℕ, c m n k = -c n m k)
    (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ ‖c m n k‖ * w k)
    (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatioOver w c p.1 p.2))
    (hmalcev : ∀ x y z : ShiftSpaceOver 𝕜 w hw,
      x ∈ Submodule.span 𝕜 (Set.range (shiftGenOver 𝕜 w hw)) →
      y ∈ Submodule.span 𝕜 (Set.range (shiftGenOver 𝕜 w hw)) →
      z ∈ Submodule.span 𝕜 (Set.range (shiftGenOver 𝕜 w hw)) →
      shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB x y
          (shiftBracketOver 𝕜 w hw c hc_sum hB x z) =
        shiftBracketOver 𝕜 w hw c hc_sum hB
          (shiftMalcevJacobianOver 𝕜 w hw c hc_sum hB x y z) x) :
    @NormedMalcevAlgebra 𝕜 _ (ShiftSpaceOver 𝕜 w hw)
      (shiftNormedMalcevRingOverOfSpan 𝕜 w hw c hc_skew hc_sum hB hmalcev) :=
  @NormedMalcevAlgebra.mk 𝕜 _ (ShiftSpaceOver 𝕜 w hw)
    (shiftNormedMalcevRingOverOfSpan 𝕜 w hw c hc_skew hc_sum hB hmalcev)
    (SequenceSpace.WeightedLp.instNormedSpace (𝕜 := 𝕜) (p := 1) (w := w) (hw := hw) (X := 𝕜))
    (shiftBracketOver_smul_left 𝕜 w hw c hc_sum hB)
    (shiftBracketOver_smul_right 𝕜 w hw c hc_sum hB)

end OverRCLike

end Papers.arxiv_2511_06357

