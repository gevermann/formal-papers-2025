module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Jackson, "The Chromatic Tiling
   Theorem: Scaling Laws and the Separation Dimension of Fractal Partitions", arXiv:2501.00892,
   https://arxiv.org/abs/2501.00892. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SierpinskiCarpet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2501_00892.AhlforsRegular

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

/-!
# Sierpiński Carpet in Euclidean Plane and Ahlfors Regularity

Euclidean model `sierpinskiCarpetEuc` of the planar Sierpiński carpet via the isometric equivalence
`ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2)`, together with shared cell-admissibility lemmas and the proof of
its Hausdorff Ahlfors $(\log 8 / \log 3)$-regularity and Hausdorff dimension.

## Main declarations

- **Euclidean bridge**: `Papers.arxiv_2501_00892.complexEuclideanEquiv`,
  `Papers.arxiv_2501_00892.complexEuclideanEquiv_def`,
  `Papers.arxiv_2501_00892.complexEuclideanEquiv_apply_zero`,
  `Papers.arxiv_2501_00892.complexEuclideanEquiv_apply_one`,
  `Papers.arxiv_2501_00892.complexEuclideanEquiv_symm_apply`,
  `Papers.arxiv_2501_00892.continuous_complexEuclideanEquiv`,
  `Papers.arxiv_2501_00892.measurable_complexEuclideanEquiv`,
  `Papers.arxiv_2501_00892.measurable_complexEuclideanEquiv_symm`,
  `Papers.arxiv_2501_00892.ball_coord_abs_lt`.
- **Euclidean Sierpiński carpet**: `Papers.arxiv_2501_00892.sierpinskiCarpetEuc`,
  `Papers.arxiv_2501_00892.sierpinskiCarpetEuc_def`,
  `Papers.arxiv_2501_00892.mem_sierpinskiCarpetEuc_iff`,
  `Papers.arxiv_2501_00892.complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff`,
  `Papers.arxiv_2501_00892.isClosed_sierpinskiCarpetEuc`,
  `Papers.arxiv_2501_00892.isCompact_sierpinskiCarpetEuc`,
  `Papers.arxiv_2501_00892.isPathConnected_sierpinskiCarpetEuc`,
  `Papers.arxiv_2501_00892.isConnected_sierpinskiCarpetEuc`,
  `Papers.arxiv_2501_00892.sierpinskiCarpetEuc_nonempty`,
  `Papers.arxiv_2501_00892.diam_sierpinskiCarpetEuc`.
- **Shared cell and digit helpers**: `Papers.arxiv_2501_00892.frontier_carpetCell_eq`,
  `Papers.arxiv_2501_00892.carpetDigit`, `Papers.arxiv_2501_00892.carpetDigit_spec`,
  `Papers.arxiv_2501_00892.carpetDigit_injective`,
  `Papers.arxiv_2501_00892.exists_carpetDigit`,
  `Papers.arxiv_2501_00892.isAdmissibleCarpetCell_mul_three_add`,
  `Papers.arxiv_2501_00892.isAdmissibleCarpetCell_div_three`.
- **Ahlfors regularity and Hausdorff dimension**:
  `Papers.arxiv_2501_00892.isHausdorffAhlforsRegular_sierpinskiCarpetEuc`,
  `Papers.arxiv_2501_00892.dimH_sierpinskiCarpetEuc`.

## Source correspondence

- `Chromatic_Tiling_Theorem.tex`:
  Section 3, Sierpiński carpet model and Ahlfors $(\log 8 / \log 3)$-regularity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00892

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

private noncomputable def pt (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
@[simp] private lemma pt_re (x y : ℝ) : (pt x y).re = x := by simp [pt]
@[simp] private lemma pt_im (x y : ℝ) : (pt x y).im = y := by simp [pt]

/-! ### Isometric Euclidean Bridge and `sierpinskiCarpetEuc` -/

section EuclideanBridge

/-- Isometric equivalence `ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2)` sending `z` to `(z.re, z.im)`. -/
noncomputable def complexEuclideanEquiv : ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
  orthonormalBasisOneI.repr.toIsometryEquiv

/-- Definitional expansion of `complexEuclideanEquiv`. -/
theorem complexEuclideanEquiv_def :
    complexEuclideanEquiv = orthonormalBasisOneI.repr.toIsometryEquiv := by rfl

/-- First coordinate of `complexEuclideanEquiv z` is `z.re`. -/
@[simp, grind =] theorem complexEuclideanEquiv_apply_zero (z : ℂ) :
    complexEuclideanEquiv z 0 = z.re := by
  change (orthonormalBasisOneI.repr z) 0 = z.re; simp

/-- Second coordinate of `complexEuclideanEquiv z` is `z.im`. -/
@[simp, grind =] theorem complexEuclideanEquiv_apply_one (z : ℂ) :
    complexEuclideanEquiv z 1 = z.im := by
  change (orthonormalBasisOneI.repr z) 1 = z.im; simp

/-- Explicit formula for the inverse map `complexEuclideanEquiv.symm`. -/
@[simp, grind =] theorem complexEuclideanEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    complexEuclideanEquiv.symm x = x 0 + x 1 * I := by
  change orthonormalBasisOneI.repr.symm x = x 0 + x 1 * I; simp

/-- Continuity of `complexEuclideanEquiv`. -/
theorem continuous_complexEuclideanEquiv : Continuous complexEuclideanEquiv :=
  complexEuclideanEquiv.continuous

/-- Measurability of `complexEuclideanEquiv`. -/
theorem measurable_complexEuclideanEquiv : Measurable complexEuclideanEquiv :=
  continuous_complexEuclideanEquiv.measurable

/-- Measurability of `complexEuclideanEquiv.symm`. -/
theorem measurable_complexEuclideanEquiv_symm : Measurable complexEuclideanEquiv.symm :=
  complexEuclideanEquiv.symm.continuous.measurable

/-- Membership in a Euclidean open ball implies strict coordinatewise distance bounds. -/
theorem ball_coord_abs_lt {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hy : y ∈ ball x r) :
    |y 0 - x 0| < r ∧ |y 1 - x 1| < r := by
  rw [mem_ball, ← complexEuclideanEquiv.symm.dist_eq, dist_eq_norm] at hy
  have hre : (complexEuclideanEquiv.symm y - complexEuclideanEquiv.symm x).re = y 0 - x 0 := by
    simp
  have him : (complexEuclideanEquiv.symm y - complexEuclideanEquiv.symm x).im = y 1 - x 1 := by
    simp
  exact ⟨hre ▸ (abs_re_le_norm _).trans_lt hy, him ▸ (abs_im_le_norm _).trans_lt hy⟩

/-- Exact boundary decomposition of a level-`k` carpet cell `carpetCell k a b`. -/
theorem frontier_carpetCell_eq (k a b : ℕ) :
    frontier (carpetCell k a b) = {(a : ℝ) / 3 ^ k, ((a + 1 : ℕ) : ℝ) / 3 ^ k} ×ℂ
          Icc ((b : ℝ) / 3 ^ k) (((b + 1 : ℕ) : ℝ) / 3 ^ k) ∪
        Icc ((a : ℝ) / 3 ^ k) (((a + 1 : ℕ) : ℝ) / 3 ^ k) ×ℂ
          {(b : ℝ) / 3 ^ k, ((b + 1 : ℕ) : ℝ) / 3 ^ k} := by
  have ha : (a : ℝ) / 3 ^ k ≤ ((a + 1 : ℕ) : ℝ) / 3 ^ k := by
    gcongr; exact_mod_cast Nat.le_succ a
  have hb : (b : ℝ) / 3 ^ k ≤ ((b + 1 : ℕ) : ℝ) / 3 ^ k := by
    gcongr; exact_mod_cast Nat.le_succ b
  rw [carpetCell_eq_reProdIm, frontier_reProdIm, closure_Icc, closure_Icc,
    frontier_Icc ha, frontier_Icc hb, union_comm]

/-- The planar Sierpiński carpet embedded isometrically in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def sierpinskiCarpetEuc : Set (EuclideanSpace ℝ (Fin 2)) :=
  complexEuclideanEquiv '' sierpinskiCarpet

/-- Definitional expansion of `sierpinskiCarpetEuc`. -/
theorem sierpinskiCarpetEuc_def :
    sierpinskiCarpetEuc = complexEuclideanEquiv '' sierpinskiCarpet := by rfl

/-- Membership characterization for `sierpinskiCarpetEuc`. -/
@[simp, grind =] theorem mem_sierpinskiCarpetEuc_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sierpinskiCarpetEuc ↔ complexEuclideanEquiv.symm x ∈ sierpinskiCarpet := by
  rw [sierpinskiCarpetEuc_def]
  exact ⟨fun ⟨_, hz, hx⟩ ↦ hx ▸ by simpa only [IsometryEquiv.symm_apply_apply] using hz,
    fun hx ↦ ⟨complexEuclideanEquiv.symm x, hx, complexEuclideanEquiv.apply_symm_apply x⟩⟩

/-- Membership of `complexEuclideanEquiv z` in `sierpinskiCarpetEuc`. -/
@[grind =] theorem complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff {z : ℂ} :
    complexEuclideanEquiv z ∈ sierpinskiCarpetEuc ↔ z ∈ sierpinskiCarpet := by
  rw [mem_sierpinskiCarpetEuc_iff, complexEuclideanEquiv.symm_apply_apply]

/-- `sierpinskiCarpetEuc` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_sierpinskiCarpetEuc : IsClosed sierpinskiCarpetEuc := by
  rw [sierpinskiCarpetEuc_def]
  exact complexEuclideanEquiv.toHomeomorph.isClosed_image.mpr isClosed_sierpinskiCarpet

/-- `sierpinskiCarpetEuc` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_sierpinskiCarpetEuc : IsCompact sierpinskiCarpetEuc := by
  rw [sierpinskiCarpetEuc_def]
  exact isCompact_sierpinskiCarpet.image complexEuclideanEquiv.continuous

/-- `sierpinskiCarpetEuc` is path-connected in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPathConnected_sierpinskiCarpetEuc : IsPathConnected sierpinskiCarpetEuc := by
  rw [sierpinskiCarpetEuc_def]
  exact isPathConnected_sierpinskiCarpet.image complexEuclideanEquiv.continuous

/-- `sierpinskiCarpetEuc` is connected in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isConnected_sierpinskiCarpetEuc : IsConnected sierpinskiCarpetEuc :=
  isPathConnected_sierpinskiCarpetEuc.isConnected

/-- `sierpinskiCarpetEuc` is nonempty. -/
theorem sierpinskiCarpetEuc_nonempty : sierpinskiCarpetEuc.Nonempty :=
  isConnected_sierpinskiCarpetEuc.nonempty

/-- Exact Euclidean diameter $\mathrm{diam}(S) = \sqrt{2}$ of `sierpinskiCarpetEuc`. -/
theorem diam_sierpinskiCarpetEuc : diam sierpinskiCarpetEuc = Real.sqrt 2 := by
  rw [sierpinskiCarpetEuc_def, complexEuclideanEquiv.isometry.diam_image]; refine le_antisymm
    (diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) fun z hz w hw ↦ ?_) ?_
  · have hz0 := sierpinskiCarpet_subset_unitSquare hz
    have hw0 := sierpinskiCarpet_subset_unitSquare hw
    rw [mem_reProdIm, mem_Icc, mem_Icc] at hz0 hw0
    rw [← complexEuclideanEquiv.dist_eq z w, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [complexEuclideanEquiv_apply_zero, complexEuclideanEquiv_apply_one, Real.dist_eq]
    have hsq (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : |a - b| ^ 2 ≤ 1 := by
      have : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (a - b)]
    exact Real.sqrt_le_sqrt
      (by linarith [hsq z.re w.re hz0.1 hw0.1, hsq z.im w.im hz0.2 hw0.2])
  · have h1I : (1 + I : ℂ) ∈ sierpinskiCarpet :=
      frontier_carpetCell_subset_sierpinskiCarpet (isAdmissibleCarpetCell_zero_zero 0)
        ((frontier_carpetCell_eq 0 0 0).symm ▸ .inr (mem_reProdIm.mpr ⟨by simp, .inr (by simp)⟩))
    have hdist : dist (0 : ℂ) (1 + I) = Real.sqrt 2 := by
      simp [dist_eq_norm, norm_def, normSq_apply]; norm_num
    exact hdist ▸ Metric.dist_le_diam_of_mem isCompact_sierpinskiCarpet.isBounded
      zero_mem_sierpinskiCarpet h1I

end EuclideanBridge

/-! ### Symbolic Coding and Ahlfors Regularity of `sierpinskiCarpetEuc` -/

section CarpetAhlforsRegular

/-- Enumeration of the `8` admissible base-`3` subcell digit pairs `(i, j) ≠ (1, 1)`. -/
def carpetDigit : Fin 8 → ℕ × ℕ
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0) | 3 => (0, 1)
  | 4 => (2, 1) | 5 => (0, 2) | 6 => (1, 2) | 7 => (2, 2)

/-- Every digit pair produced by `carpetDigit` lies in `{0, 1, 2}^2 \ {(1, 1)}`. -/
theorem carpetDigit_spec (d : Fin 8) :
    (carpetDigit d).1 < 3 ∧ (carpetDigit d).2 < 3 ∧
      ¬ ((carpetDigit d).1 = 1 ∧ (carpetDigit d).2 = 1) := by
  fin_cases d <;> decide

/-- `carpetDigit` is injective. -/
theorem carpetDigit_injective : Function.Injective carpetDigit := fun d₁ d₂ h ↦ by
  fin_cases d₁ <;> fin_cases d₂ <;> simp_all [carpetDigit]

/-- Every admissible base-`3` digit pair `(i, j) ∈ {0, 1, 2}^2 \ {(1, 1)}` is in the range of
`carpetDigit`. -/
theorem exists_carpetDigit {i j : ℕ} (hi : i < 3) (hj : j < 3) (hij : ¬ (i = 1 ∧ j = 1)) :
    ∃ d : Fin 8, carpetDigit d = (i, j) := by
  interval_cases i <;> interval_cases j <;> first | decide | exact absurd ⟨rfl, rfl⟩ hij

/-- Refining an admissible level-`m` carpet cell by an admissible base-`3` digit pair `(i, j)`
yields an admissible level-`(m + 1)` cell. -/
theorem isAdmissibleCarpetCell_mul_three_add {m a b i j : ℕ}
    (hadm : IsAdmissibleCarpetCell m a b) (hi : i < 3) (hj : j < 3) (hij : ¬ (i = 1 ∧ j = 1)) :
    IsAdmissibleCarpetCell (m + 1) (3 * a + i) (3 * b + j) := by
  rw [isAdmissibleCarpetCell_iff] at hadm ⊢; obtain ⟨ha, hb, hnot⟩ := hadm
  have hshift (c d k : ℕ) (hd : d < 3) : (3 * c + d) / 3 ^ (k + 1) = c / 3 ^ k := by
    rw [add_comm, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hd, zero_add]
  refine ⟨by rw [pow_succ']; omega, by rw [pow_succ']; omega, fun k hk ↦ ?_⟩
  cases k with
  | zero => simp [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, hij]
  | succ k => rw [hshift a i k hi, hshift b j k hj]; exact hnot k (Nat.lt_of_succ_lt_succ hk)

/-- The parent level-`k` cell of an admissible level-`(k + 1)` cell is admissible, and the
least-significant base-`3` digit pair is not `(1, 1)`. -/
theorem isAdmissibleCarpetCell_div_three {k a b : ℕ}
    (h : IsAdmissibleCarpetCell (k + 1) a b) :
    IsAdmissibleCarpetCell k (a / 3) (b / 3) ∧ ¬ (a % 3 = 1 ∧ b % 3 = 1) := by
  have h_iff := isAdmissibleCarpetCell_iff.mp h; rw [pow_succ'] at h_iff
  refine ⟨isAdmissibleCarpetCell_iff.mpr ⟨by omega, by omega, fun m hm ↦ ?_⟩, ?_⟩
  · rw [Nat.div_div_eq_div_mul, ← pow_succ', Nat.div_div_eq_div_mul, ← pow_succ']
    exact h_iff.2.2 (m + 1) (Nat.succ_lt_succ hm)
  · simpa only [pow_zero, Nat.div_one] using h_iff.2.2 0 (Nat.zero_lt_succ k)

private noncomputable def carpetRadix (d : ℕ → ℕ) : ℝ := ∑' n : ℕ, (d n : ℝ) / 3 ^ (n + 1)

private lemma summable_carpetRadix {d : ℕ → ℕ} (hd : ∀ n, d n < 3) :
    Summable fun n : ℕ ↦ (d n : ℝ) / 3 ^ (n + 1) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left 1)
  have hdn : (d n : ℝ) ≤ 3 := by exact_mod_cast (hd n).le
  have hpow : (0 : ℝ) < 3 ^ n := by positivity
  rw [pow_succ', div_le_iff₀ (by positivity)]
  calc (d n : ℝ) ≤ 3 := hdn
    _ = 1 * (1 / 3 : ℝ) ^ n * (3 * 3 ^ n) := by
        rw [one_mul, one_div, inv_pow]; field_simp [hpow.ne']

private def carpetPrefix : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0 | k + 1, d => 3 * carpetPrefix k d + d k

private lemma carpetPrefix_injective {d₁ d₂ : ℕ → ℕ} (hd₁ : ∀ n, d₁ n < 3)
    (hd₂ : ∀ n, d₂ n < 3) {k : ℕ} (h : carpetPrefix k d₁ = carpetPrefix k d₂) :
    ∀ i < k, d₁ i = d₂ i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [carpetPrefix, carpetPrefix] at h; have h1 := hd₁ k; have h2 := hd₂ k
    intro i hi
    exact (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (ih (by omega) i) (by rintro rfl; omega)

private lemma carpetPrefix_eq_of_eq_lt {d₁ d₂ : ℕ → ℕ} {k : ℕ}
    (h : ∀ i < k, d₁ i = d₂ i) : carpetPrefix k d₁ = carpetPrefix k d₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [carpetPrefix, carpetPrefix, ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)),
      h k (Nat.lt_succ_self k)]

private lemma carpetRadix_mem_Icc_prefix (k : ℕ) {d : ℕ → ℕ} (hd : ∀ n, d n < 3) :
    (carpetPrefix k d : ℝ) / 3 ^ k ≤ carpetRadix d ∧
      carpetRadix d ≤ ((carpetPrefix k d + 1 : ℕ) : ℝ) / 3 ^ k := by
  have hsplit : carpetRadix d =
      (carpetPrefix k d : ℝ) / 3 ^ k + ∑' n : ℕ, (d (n + k) : ℝ) / 3 ^ (n + k + 1) := by
    rw [carpetRadix, ← (summable_carpetRadix hd).sum_add_tsum_nat_add k]
    congr 1; induction k with
    | zero => simp [carpetPrefix]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, carpetPrefix, pow_succ']; push_cast
      have hpow : (0 : ℝ) < 3 ^ k := by positivity
      field_simp [hpow.ne']
  rw [hsplit]; have hs_tail := (summable_nat_add_iff k).mpr (summable_carpetRadix hd)
  have hgeom : Summable fun n : ℕ ↦ (2 / (3 * (3 : ℝ) ^ k)) * (1 / 3 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left _
  have htail_nn : 0 ≤ ∑' n : ℕ, (d (n + k) : ℝ) / 3 ^ (n + k + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  have htail_le : ∑' n : ℕ, (d (n + k) : ℝ) / 3 ^ (n + k + 1) ≤ 1 / 3 ^ k := by
    refine (hs_tail.tsum_le_tsum (fun n ↦ ?_) hgeom).trans_eq ?_
    · have hdn : (d (n + k) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (hd (n + k))
      rw [show (3 : ℝ) ^ (n + k + 1) = (3 * 3 ^ k) * 3 ^ n by rw [pow_succ, pow_add]; ring,
        one_div, inv_pow]
      calc (d (n + k) : ℝ) / ((3 * 3 ^ k) * 3 ^ n)
          = (d (n + k) : ℝ) / (3 * 3 ^ k) * (3 ^ n)⁻¹ := by ring
        _ ≤ (2 / (3 * 3 ^ k)) * (3 ^ n)⁻¹ := by gcongr
    · rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      have hpow : (0 : ℝ) < 3 ^ k := by positivity
      field_simp [hpow.ne']; norm_num
  refine ⟨by linarith, ?_⟩; push_cast
  linarith [show ((carpetPrefix k d : ℝ) + 1) / 3 ^ k =
    (carpetPrefix k d : ℝ) / 3 ^ k + 1 / 3 ^ k by ring]

private noncomputable def carpetCode (ω : ℕ → Fin 8) : ℂ :=
  pt (carpetRadix (fun n ↦ (carpetDigit (ω n)).1)) (carpetRadix (fun n ↦ (carpetDigit (ω n)).2))

private lemma carpetCode_mem_carpetCell (ω : ℕ → Fin 8) (k : ℕ) :
    carpetCode ω ∈ carpetCell k (carpetPrefix k (fun n ↦ (carpetDigit (ω n)).1))
      (carpetPrefix k (fun n ↦ (carpetDigit (ω n)).2)) := by
  rw [mem_carpetCell_iff]; dsimp [carpetCode]; rw [pt_re, pt_im]
  exact ⟨carpetRadix_mem_Icc_prefix k fun n ↦ (carpetDigit_spec (ω n)).1,
    carpetRadix_mem_Icc_prefix k fun n ↦ (carpetDigit_spec (ω n)).2.1⟩

private lemma continuous_carpetCode : Continuous carpetCode := by
  refine continuous_iff_continuousAt.mpr fun ω ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
    (by norm_num : (1 / 3 : ℝ) < 1)
  have hk_pow : (2 : ℝ) / 3 ^ k < ε := by
    have hk' : (1 : ℝ) / 3 ^ k < ε / 2 := by simpa [one_div_pow] using hk
    linarith [show (2 : ℝ) / 3 ^ k = 2 * (1 / 3 ^ k) by ring]
  let U : Set (ℕ → Fin 8) := {ω' | ∀ i < k, ω' i = ω i}; have hU_open : IsOpen U := by
    rw [show U = ((Finset.range k : Set ℕ)).pi (fun i ↦ {ω i}) by ext ω'; simp [U]]
    exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
  filter_upwards [hU_open.mem_nhds (fun _ _ ↦ rfl)] with ω' hω'
  have hpre1 := carpetPrefix_eq_of_eq_lt (d₁ := fun n ↦ (carpetDigit (ω' n)).1)
    (d₂ := fun n ↦ (carpetDigit (ω n)).1)
    fun i hi ↦ congrArg (fun d ↦ (carpetDigit d).1) (hω' i hi)
  have hpre2 := carpetPrefix_eq_of_eq_lt (d₁ := fun n ↦ (carpetDigit (ω' n)).2)
    (d₂ := fun n ↦ (carpetDigit (ω n)).2)
    fun i hi ↦ congrArg (fun d ↦ (carpetDigit d).2) (hω' i hi)
  have hmem1 := carpetCode_mem_carpetCell ω' k; rw [hpre1, hpre2] at hmem1
  exact (carpetCell_dist_le hmem1 (carpetCode_mem_carpetCell ω k)).trans_lt hk_pow

private lemma exists_carpetCode_prefix {k a b : ℕ} (hadm : IsAdmissibleCarpetCell k a b) :
    ∃ ω : ℕ → Fin 8, carpetPrefix k (fun n ↦ (carpetDigit (ω n)).1) = a ∧
      carpetPrefix k (fun n ↦ (carpetDigit (ω n)).2) = b := by
  induction k generalizing a b with
  | zero =>
    obtain ⟨rfl, rfl⟩ := isAdmissibleCarpetCell_zero_iff.mp hadm; exact ⟨fun _ ↦ 0, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hadm', h0⟩ := isAdmissibleCarpetCell_div_three hadm
    obtain ⟨ω', hω'1, hω'2⟩ := ih hadm'
    obtain ⟨d, hd⟩ := exists_carpetDigit (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega)) h0
    let ω : ℕ → Fin 8 := fun n ↦ if n = k then d else ω' n
    have hpre1 : carpetPrefix k (fun n ↦ (carpetDigit (ω n)).1) = a / 3 := by
      rw [← hω'1]; exact carpetPrefix_eq_of_eq_lt fun i hi ↦ by simp [ω, hi.ne]
    have hpre2 : carpetPrefix k (fun n ↦ (carpetDigit (ω n)).2) = b / 3 := by
      rw [← hω'2]; exact carpetPrefix_eq_of_eq_lt fun i hi ↦ by simp [ω, hi.ne]
    refine ⟨ω, ?_, ?_⟩
    · simp only [carpetPrefix, hpre1, ω, ↓reduceIte]
      have := congrArg Prod.fst hd; dsimp at this; omega
    · simp only [carpetPrefix, hpre2, ω, ↓reduceIte]
      have := congrArg Prod.snd hd; dsimp at this; omega

private lemma range_carpetCode : Set.range carpetCode = sierpinskiCarpet := by
  refine subset_antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨ω, rfl⟩
    refine mem_sierpinskiCarpet_iff.mpr fun m ↦ carpetCell_subset_sierpinskiCarpetStage ?_
      (carpetCode_mem_carpetCell ω m)
    induction m with
    | zero => exact isAdmissibleCarpetCell_zero_zero 0
    | succ m ih =>
      have hs := carpetDigit_spec (ω m)
      exact isAdmissibleCarpetCell_mul_three_add ih hs.1 hs.2.1 hs.2.2
  · have hclosed : IsClosed (Set.range carpetCode) := by
      rw [← image_univ]; exact (isCompact_univ.image continuous_carpetCode).isClosed
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
      (by norm_num : (1 / 3 : ℝ) < 1)
    have hpow : (2 : ℝ) / 3 ^ k < ε := by
      have hk' : (1 : ℝ) / 3 ^ k < ε / 2 := by simpa [one_div_pow] using hk
      linarith [show (2 : ℝ) / 3 ^ k = 2 * (1 / 3 ^ k) by ring]
    have hz_stage := mem_sierpinskiCarpet_iff.mp hz k
    rw [sierpinskiCarpetStage_eq_biUnion_carpetCell] at hz_stage
    simp only [mem_iUnion, exists_prop] at hz_stage; obtain ⟨a, b, hadm, hcell⟩ := hz_stage
    obtain ⟨ω, hω1, hω2⟩ := exists_carpetCode_prefix hadm
    have hmem := carpetCode_mem_carpetCell ω k; rw [hω1, hω2] at hmem
    exact ⟨carpetCode ω, mem_range_self ω, (carpetCell_dist_le hcell hmem).trans_lt hpow⟩

private noncomputable def carpetUniformDigit : Measure (Fin 8) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin 8))

private lemma isProbabilityMeasure_carpetUniformDigit :
    IsProbabilityMeasure carpetUniformDigit := by
  constructor; rw [carpetUniformDigit, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private noncomputable def carpetSymbolMeasure : Measure (ℕ → Fin 8) :=
  have : IsProbabilityMeasure carpetUniformDigit := isProbabilityMeasure_carpetUniformDigit
  Measure.infinitePi (fun _ : ℕ ↦ carpetUniformDigit)

private noncomputable def carpetMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  carpetSymbolMeasure.map (complexEuclideanEquiv ∘ carpetCode)

private lemma carpetSymbolMeasure_cylinder (ω₀ : ℕ → Fin 8) (m : ℕ) :
    carpetSymbolMeasure {ω | ∀ i < m, ω i = ω₀ i} = ((8 : ℝ≥0∞)⁻¹) ^ m := by
  have : IsProbabilityMeasure carpetUniformDigit := isProbabilityMeasure_carpetUniformDigit
  have hpi_set : {ω : ℕ → Fin 8 | ∀ i < m, ω i = ω₀ i} =
      (Finset.range m : Set ℕ).pi (fun i ↦ {ω₀ i}) := by ext ω; simp
  rw [hpi_set, carpetSymbolMeasure, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  have hpt : ∀ i : ℕ, carpetUniformDigit {ω₀ i} = (8 : ℝ≥0∞)⁻¹ := fun i ↦ by
    simp [carpetUniformDigit]
  simp [hpt]

private lemma inv_eight_pow_eq_rpow (m : ℕ) :
    ((8 : ℝ≥0∞)⁻¹) ^ m = ENNReal.ofReal (((1 : ℝ) / 3 ^ m) ^ (Real.log 8 / Real.log 3)) := by
  have h3d : (3 : ℝ) ^ (Real.log 8 / Real.log 3) = 8 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log (by norm_num)]
  have h8 : ((8 : ℝ≥0∞)⁻¹) ^ m = ENNReal.ofReal ((8 : ℝ)⁻¹ ^ m) := by
    rw [ENNReal.ofReal_pow (by positivity)]; congr 1
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]; norm_num
  rw [h8]; congr 1; have h3m : (0 : ℝ) < 3 ^ m := by positivity
  rw [one_div, Real.inv_rpow h3m.le, ← Real.rpow_natCast (3 : ℝ) m,
    ← Real.rpow_mul (by positivity), mul_comm (m : ℝ), Real.rpow_mul (by positivity), h3d,
    Real.rpow_natCast, inv_pow]

private lemma box_mem_Ico {t c r : ℝ} {m a : ℕ} (hr_lt : r < 3 / 3 ^ m) (ht : |t - c| ≤ r)
    (ha : (a : ℝ) / 3 ^ m ≤ t ∧ t ≤ ((a + 1 : ℕ) : ℝ) / 3 ^ m) :
    a ∈ Finset.Ico ⌊c * 3 ^ m - 4⌋₊ (⌊c * 3 ^ m - 4⌋₊ + 8) := by
  rw [Finset.mem_Ico]; have hpow : (0 : ℝ) < 3 ^ m := by positivity
  have htc : c - 3 / 3 ^ m < t ∧ t < c + 3 / 3 ^ m := by
    rw [abs_le] at ht; exact ⟨by linarith, by linarith⟩
  have ha_lo : c * 3 ^ m - 4 < a := by
    have := (lt_div_iff₀ hpow).mp
      (by push_cast at ha; linarith : c - 3 / 3 ^ m < ((a : ℝ) + 1) / 3 ^ m)
    linarith [show (c - 3 / 3 ^ m) * 3 ^ m = c * 3 ^ m - 3 by field_simp [hpow.ne']]
  have ha_hi : (a : ℝ) < c * 3 ^ m + 3 := by
    have := (div_lt_iff₀ hpow).mp (by linarith : (a : ℝ) / 3 ^ m < c + 3 / 3 ^ m)
    linarith [show (c + 3 / 3 ^ m) * 3 ^ m = c * 3 ^ m + 3 by field_simp [hpow.ne']]
  refine ⟨?_, ?_⟩
  · by_cases hneg : c * 3 ^ m - 4 < 0
    · rw [Nat.floor_eq_zero.mpr (by linarith)]; exact Nat.zero_le a
    · exact_mod_cast (Nat.floor_le (not_lt.mp hneg)).trans_lt ha_lo |>.le
  · have := Nat.lt_floor_add_one (c * 3 ^ m - 4)
    exact_mod_cast (by linarith : (a : ℝ) < (⌊c * 3 ^ m - 4⌋₊ : ℝ) + 8)

private lemma isAhlforsRegularUpTo_carpetMeasure :
    IsAhlforsRegularUpTo carpetMeasure (Real.log 8 / Real.log 3)
      (1 / 64) 64 1 sierpinskiCarpetEuc := by
  let s := Real.log 8 / Real.log 3
  have hs_nn : 0 ≤ s := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  refine ⟨hs_nn, by norm_num, by norm_num, zero_lt_one, fun x hx r hr hr1 ↦ ?_⟩
  have hr_lt1 : r < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (ENNReal.ofReal_one ▸ hr1)
  have hex_m : ∃ k : ℕ, (1 : ℝ) / 3 ^ k ≤ r := by
    have htend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / 3 ^ k) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 3 : ℝ) < 1)
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hr)).exists; exact ⟨k, hk.le⟩
  classical
  let m := Nat.find hex_m; have hm_le : (1 : ℝ) / 3 ^ m ≤ r := Nat.find_spec hex_m
  have hm_ne0 : m ≠ 0 := fun hm0 ↦ by have h0 := hm_le; rw [hm0] at h0; norm_num at h0; linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
  have hr_lt_3m : r < 3 / 3 ^ m := by
    have hlt := lt_of_not_ge (Nat.find_min hex_m (by omega : n < m))
    rw [hn, pow_succ']; calc r < 1 / 3 ^ n := hlt
      _ = 3 / (3 * 3 ^ n) := by ring
  have hinter_eq : carpetMeasure (sierpinskiCarpetEuc ∩ closedBall x r) =
      carpetSymbolMeasure ((complexEuclideanEquiv ∘ carpetCode) ⁻¹' closedBall x r) := by
    rw [carpetMeasure, Measure.map_apply
      (measurable_complexEuclideanEquiv.comp continuous_carpetCode.measurable)
      (isClosed_sierpinskiCarpetEuc.measurableSet.inter measurableSet_closedBall)]
    congr 1; ext ω; simp only [mem_preimage, mem_inter_iff, Function.comp_apply,
      complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff, and_iff_right_iff_imp]
    intro _; exact range_carpetCode ▸ mem_range_self ω
  rw [hinter_eq]; refine ⟨?_, ?_⟩
  · have hx' := mem_sierpinskiCarpetEuc_iff.mp hx; rw [← range_carpetCode] at hx'
    obtain ⟨ω₀, hω₀⟩ := hx'; have hC_sub : {ω | ∀ i < m + 1, ω i = ω₀ i} ⊆
        (complexEuclideanEquiv ∘ carpetCode) ⁻¹' closedBall x r := fun ω hω ↦ by
      rw [mem_preimage, Function.comp_apply, mem_closedBall,
        ← complexEuclideanEquiv.apply_symm_apply x, complexEuclideanEquiv.dist_eq, ← hω₀]
      have hpre1 := carpetPrefix_eq_of_eq_lt (d₁ := fun k ↦ (carpetDigit (ω k)).1)
        (d₂ := fun k ↦ (carpetDigit (ω₀ k)).1)
        fun i hi ↦ congrArg (fun d ↦ (carpetDigit d).1) (hω i hi)
      have hpre2 := carpetPrefix_eq_of_eq_lt (d₁ := fun k ↦ (carpetDigit (ω k)).2)
        (d₂ := fun k ↦ (carpetDigit (ω₀ k)).2)
        fun i hi ↦ congrArg (fun d ↦ (carpetDigit d).2) (hω i hi)
      have hmem1 := carpetCode_mem_carpetCell ω (m + 1); rw [hpre1, hpre2] at hmem1
      refine (carpetCell_dist_le hmem1 (carpetCode_mem_carpetCell ω₀ (m + 1))).trans ?_
      rw [pow_succ]; calc (2 : ℝ) / (3 ^ m * 3) ≤ 3 / (3 ^ m * 3) := by gcongr; norm_num
        _ = 1 / 3 ^ m := by ring
        _ ≤ r := hm_le
    have hlow_r : (1 / 64 : ℝ) * r ^ s ≤ ((1 : ℝ) / 3 ^ (m + 1)) ^ s := by
      have h3d : (3 : ℝ) ^ s = 8 := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
          mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log (by norm_num)]
      have h9 : (9 : ℝ) ^ s = 64 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity), mul_comm, Real.rpow_mul (by positivity), h3d]; norm_num
      have hr9_le : r / 9 ≤ (1 : ℝ) / 3 ^ (m + 1) := by
        rw [pow_succ]; have h3m : (0 : ℝ) < 3 ^ m := by positivity
        calc r / 9 ≤ (3 / 3 ^ m) / 9 := by linarith [hr_lt_3m]
          _ = 1 / (3 ^ m * 3) := by field_simp [h3m.ne']; ring
      calc (1 / 64 : ℝ) * r ^ s = r ^ s / (9 : ℝ) ^ s := by rw [h9]; ring
        _ = (r / 9) ^ s := (Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 9) s).symm
        _ ≤ ((1 : ℝ) / 3 ^ (m + 1)) ^ s := Real.rpow_le_rpow (by positivity) hr9_le hs_nn
    exact (ENNReal.ofReal_le_ofReal hlow_r).trans
      ((carpetSymbolMeasure_cylinder ω₀ (m + 1) ▸ inv_eight_pow_eq_rpow (m + 1)) ▸
        measure_mono hC_sub)
  · let z₀ := complexEuclideanEquiv.symm x
    let F := Finset.Ico ⌊z₀.re * 3 ^ m - 4⌋₊ (⌊z₀.re * 3 ^ m - 4⌋₊ + 8) ×ˢ
        Finset.Ico ⌊z₀.im * 3 ^ m - 4⌋₊ (⌊z₀.im * 3 ^ m - 4⌋₊ + 8)
    have hF_card : F.card ≤ 64 := by
      rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico,
        add_tsub_cancel_left, add_tsub_cancel_left]
    let cell : ℕ × ℕ → Set (ℕ → Fin 8) := fun pq ↦
      {ω | carpetPrefix m (fun k ↦ (carpetDigit (ω k)).1) = pq.1 ∧
        carpetPrefix m (fun k ↦ (carpetDigit (ω k)).2) = pq.2}
    have hcov : (complexEuclideanEquiv ∘ carpetCode) ⁻¹' closedBall x r ⊆
        ⋃ pq ∈ F, cell pq := by
      intro ω hω; rw [mem_preimage, Function.comp_apply, mem_closedBall,
        ← complexEuclideanEquiv.apply_symm_apply x, complexEuclideanEquiv.dist_eq] at hω
      have hdist : ‖carpetCode ω - z₀‖ ≤ r := by
        change dist (carpetCode ω) (complexEuclideanEquiv.symm x) ≤ r at hω; rwa [← dist_eq_norm]
      have hmem := mem_carpetCell_iff.mp (carpetCode_mem_carpetCell ω m)
      exact mem_iUnion.mpr ⟨(_, _), mem_iUnion.mpr ⟨Finset.mem_product.mpr
        ⟨box_mem_Ico hr_lt_3m ((abs_re_le_norm _).trans hdist) hmem.1,
         box_mem_Ico hr_lt_3m ((abs_im_le_norm _).trans hdist) hmem.2⟩, ⟨rfl, rfl⟩⟩⟩
    have hcell_le (pq : ℕ × ℕ) : carpetSymbolMeasure (cell pq) ≤ ((8 : ℝ≥0∞)⁻¹) ^ m := by
      rcases (cell pq).eq_empty_or_nonempty with hemp | ⟨ω₀, hω₀1, hω₀2⟩
      · simp [hemp]
      have hsub : cell pq ⊆ {ω | ∀ i < m, ω i = ω₀ i} := fun ω ⟨h1, h2⟩ i hi ↦
        carpetDigit_injective (Prod.ext (carpetPrefix_injective (fun n ↦ (carpetDigit_spec (ω n)).1)
            (fun n ↦ (carpetDigit_spec (ω₀ n)).1) (h1.trans hω₀1.symm) i hi)
          (carpetPrefix_injective (fun n ↦ (carpetDigit_spec (ω n)).2.1)
            (fun n ↦ (carpetDigit_spec (ω₀ n)).2.1) (h2.trans hω₀2.symm) i hi))
      exact (measure_mono hsub).trans_eq (carpetSymbolMeasure_cylinder ω₀ m)
    calc carpetSymbolMeasure ((complexEuclideanEquiv ∘ carpetCode) ⁻¹' closedBall x r)
        ≤ ∑ pq ∈ F, carpetSymbolMeasure (cell pq) :=
          (measure_mono hcov).trans (measure_biUnion_finset_le F cell)
      _ ≤ ∑ _pq ∈ F, ((8 : ℝ≥0∞)⁻¹) ^ m := Finset.sum_le_sum fun pq _ ↦ hcell_le pq
      _ = (F.card : ℝ≥0∞) * ((8 : ℝ≥0∞)⁻¹) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (64 : ℝ≥0∞) * ENNReal.ofReal (((1 : ℝ) / 3 ^ m) ^ s) := by
          rw [inv_eight_pow_eq_rpow]; gcongr; exact_mod_cast hF_card
      _ = ENNReal.ofReal (64 * ((1 : ℝ) / 3 ^ m) ^ s) := by
          rw [show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64)]
      _ ≤ ENNReal.ofReal (64 * r ^ s) := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hm_le hs_nn) (by norm_num))

/-- `sierpinskiCarpetEuc` is Hausdorff Ahlfors $(\log 8 / \log 3)$-regular. -/
theorem isHausdorffAhlforsRegular_sierpinskiCarpetEuc :
    IsHausdorffAhlforsRegular (Real.log 8 / Real.log 3) sierpinskiCarpetEuc := by
  exact isHausdorffAhlforsRegular_of_isAhlforsRegularUpTo
    isCompact_sierpinskiCarpetEuc sierpinskiCarpetEuc_nonempty isAhlforsRegularUpTo_carpetMeasure

/-- The Hausdorff dimension of `sierpinskiCarpetEuc` is $\log 8 / \log 3$. -/
theorem dimH_sierpinskiCarpetEuc :
    dimH sierpinskiCarpetEuc = ENNReal.ofReal (Real.log 8 / Real.log 3) :=
  isHausdorffAhlforsRegular_sierpinskiCarpetEuc.dimH_eq

end CarpetAhlforsRegular

end Papers.arxiv_2501_00892
