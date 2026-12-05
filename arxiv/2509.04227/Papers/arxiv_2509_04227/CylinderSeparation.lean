module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.WeightedDimension
public import Papers.arxiv_2509_04227.DoubleBase
public import Papers.arxiv_2509_04227.HoleSubshiftDecomp

/-!
# Bowen--Barreira Cylinder Separation and Interval Filling for Binary Hole Subshifts

This module introduces the Hausdorff dimension $d_{q_0,q_1}(\mathbf{a},\mathbf{b})$ and topological
entropy $h(\Omega_{\mathbf{a},\mathbf{b}})$ of binary open-hole subshifts
$\Omega_{\mathbf{a},\mathbf{b}}$ under double-base evaluation $\pi_{q_0,q_1}$, and proves the two
complementary geometric mechanisms governing $\pi_{q_0,q_1}(\Omega_{\mathbf{a},\mathbf{b}})$:

- **Core invariants (`holeDim`, `holeEntropy`)**: `[0, 1]` and `[0, log 2]` bounds, monotonicity
  under subshift inclusion, extremal invariance under $(\ell, r)$, bit-complement symmetry,
  Bowen--Dinaburg cover-entropy bridge, and Fekete word-complexity convergence.
- **Separated-cylinder Bowen--Barreira reduction**: compactness and nonemptiness of
  $[0]_{\mathbf{a},\mathbf{b}}$ and $[1]_{\mathbf{a},\mathbf{b}}$, attainment of $\max$ and $\min$,
  lexicographic monotonicity when $\max \le \min$, and exact bi-Lipschitz reduction of `holeDim` to
  `weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)` when $\max < \min$.
- **Overlapping-cylinder interval-filling theorem**: when
  $\min \pi_{q_0,q_1}([1]_{\mathbf{a},\mathbf{b}}) \le
  \max \pi_{q_0,q_1}([0]_{\mathbf{a},\mathbf{b}})$ and $a_0 = 0, b_0 = 1$, greedy threshold orbits
  realize every point of $[0, 1 / (q_1 - 1)]$ inside $\Omega_{\mathbf{a},\mathbf{b}}$.

## Main declarations

* `holeDim`, `holeEntropy`,
  `weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero`.
* `isGreatest_image_doubleBaseEval_holeCyl_zero`,
  `isLeast_image_doubleBaseEval_holeCyl_one`,
  `doubleBaseEval_mono_of_sSup_le_sInf`,
  `sSup_holeCyl_zero_eq_doubleBaseEval`,
  `sInf_holeCyl_one_eq_doubleBaseEval`.
* `holeDim_le_weightedSubshiftDim`,
  `holeDim_eq_weightedSubshiftDim_of_max_lt_min`,
  `weightedPrefixSum_holeShift_eq_sum_holeLang`,
  `tendsto_log_weightedPrefixSum_holeShift_eq_zero_iff`,
  `holeDim_eq_zero_iff_holeEntropy_eq_zero_of_max_lt_min`.
* `image_doubleBaseEval_holeShift_eq_Icc`,
  `holeDim_eq_min_one_weightedSubshiftDim`,
  `holeDim_eq_zero_iff_holeEntropy_eq_zero_of_zero_one`.

## Source correspondence

* `uniquehd.tex`:
  - , , :
    `holeDim_eq_weightedSubshiftDim_of_max_lt_min`,
    `tendsto_log_weightedPrefixSum_holeShift_eq_zero_iff`,
    `holeDim_eq_zero_iff_holeEntropy_eq_zero_of_max_lt_min`.
  - : `image_doubleBaseEval_holeShift_eq_Icc`.
  -  (weighted-dimension form): `holeDim_eq_min_one_weightedSubshiftDim`,
    `holeDim_eq_zero_iff_holeEntropy_eq_zero_of_zero_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory PiNat Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_04227

/-! ### 1. Core invariants: `holeDim` and `holeEntropy` -/

/-- Hausdorff dimension $d_{q_0,q_1}(\mathbf{a},\mathbf{b}) =
\dim_H \pi_{q_0,q_1}(\Omega_{\mathbf{a},\mathbf{b}})$ of the double-base image of the open-hole
subshift $\Omega_{\mathbf{a},\mathbf{b}}$. -/
def holeDim (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) : ℝ :=
  (dimH (doubleBaseEval q₀ q₁ '' holeShift a b)).toReal

/-- Definitional expansion of `holeDim`. -/
theorem holeDim_def (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) :
    holeDim q₀ q₁ a b = (dimH (doubleBaseEval q₀ q₁ '' holeShift a b)).toReal := rfl

/-- On `ℝ`, the Hausdorff dimension of any subset is at most `1`. -/
theorem dimH_real_le_one (S : Set ℝ) : dimH S ≤ 1 :=
  (dimH_mono (subset_univ S)).trans_eq Real.dimH_univ

/-- On `ℝ`, the Hausdorff dimension of any subset is finite (`≠ ⊤`). -/
theorem dimH_real_ne_top (S : Set ℝ) : dimH S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (dimH_real_le_one S)

/-- For `1 < q₀` and `1 < q₁`, `x ↦ doubleBaseEval q₀ q₁ x` is continuous on `ℕ → Fin 2`. -/
@[fun_prop]
theorem continuous_doubleBaseEval {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    Continuous (doubleBaseEval q₀ q₁) :=
  continuousOn_doubleBaseEval.comp_continuous
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ ↦ ⟨hq₀, hq₁⟩

/-- For `1 < q₀` and `1 < q₁`, the double-base image of `holeShift a b` lies inside
`[0, 1 / (q₁ - 1)]`. -/
theorem image_doubleBaseEval_holeShift_subset_Icc {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (a b : ℕ → Fin 2) :
    doubleBaseEval q₀ q₁ '' holeShift a b ⊆ Icc 0 (1 / (q₁ - 1)) := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨doubleBaseEval_nonneg hq₀ hq₁ x, doubleBaseEval_le hq₀ hq₁ x⟩

/-- Coercing `holeDim q₀ q₁ a b` to `ℝ≥0∞` recovers the exact Hausdorff dimension
`dimH (doubleBaseEval q₀ q₁ '' holeShift a b)`. -/
@[simp]
theorem ennreal_ofReal_holeDim (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) :
    ENNReal.ofReal (holeDim q₀ q₁ a b) = dimH (doubleBaseEval q₀ q₁ '' holeShift a b) :=
  ENNReal.ofReal_toReal (dimH_real_ne_top _)

/-- `holeDim q₀ q₁ a b` is always nonnegative. -/
theorem holeDim_nonneg (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) : 0 ≤ holeDim q₀ q₁ a b :=
  ENNReal.toReal_nonneg

/-- `holeDim q₀ q₁ a b` never exceeds `1`. -/
theorem holeDim_le_one (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) : holeDim q₀ q₁ a b ≤ 1 := by
  simpa [holeDim_def] using
    ENNReal.toReal_mono ENNReal.one_ne_top (dimH_real_le_one _)

/-- Monotonicity of `holeDim` with respect to inclusion of open-hole subshifts. -/
theorem holeDim_mono {q₀ q₁ : ℝ} {a b a' b' : ℕ → Fin 2}
    (h : holeShift a b ⊆ holeShift a' b') :
    holeDim q₀ q₁ a b ≤ holeDim q₀ q₁ a' b' :=
  ENNReal.toReal_mono (dimH_real_ne_top _) (dimH_mono (image_mono h))

/-- Replacing $(\mathbf{a},\mathbf{b})$ by $(\ell(\mathbf{a},\mathbf{b}),
r(\mathbf{a},\mathbf{b}))$ preserves `holeDim`. -/
@[simp]
theorem holeDim_leftExt_rightExt (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) :
    holeDim q₀ q₁ (leftExt a b) (rightExt a b) = holeDim q₀ q₁ a b := by
  rw [holeDim_def, holeDim_def, holeShift_leftExt_rightExt]

/-- Bit-complement duality for `holeDim`: swapping `(q₀, q₁)` and replacing `(a, b)` by
`(flipSeq b, flipSeq a)` preserves Hausdorff dimension for `1 < q₀, 1 < q₁`. -/
theorem holeDim_flipSeq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (a b : ℕ → Fin 2) :
    holeDim q₁ q₀ (flipSeq b) (flipSeq a) = holeDim q₀ q₁ a b := by
  have hq₀_ne : q₀ - 1 ≠ 0 := (sub_pos.mpr hq₀).ne'
  have hq₁_ne : q₁ - 1 ≠ 0 := (sub_pos.mpr hq₁).ne'
  let φ : ℝ → ℝ := fun y ↦ (1 - (q₁ - 1) * y) / (q₀ - 1)
  let ψ : ℝ → ℝ := fun z ↦ (1 - (q₀ - 1) * z) / (q₁ - 1)
  have himg : doubleBaseEval q₁ q₀ '' holeShift (flipSeq b) (flipSeq a) =
      φ '' (doubleBaseEval q₀ q₁ '' holeShift a b) := by
    rw [← image_flipSeq_holeShift, ← image_comp, ← image_comp]
    refine image_congr fun x _ ↦ ?_
    change doubleBaseEval q₁ q₀ (flipSeq x) = φ (doubleBaseEval q₀ q₁ x)
    rw [flipSeq_def, doubleBaseEval_sub_one hq₀ hq₁ x]
  have hrev : doubleBaseEval q₀ q₁ '' holeShift a b =
      ψ '' (φ '' (doubleBaseEval q₀ q₁ '' holeShift a b)) := by
    rw [← image_comp]
    symm
    refine (image_congr fun y _ ↦ ?_).trans (image_id _)
    dsimp only [comp_apply, id_eq, φ, ψ]
    field_simp
    ring
  have hφ : Differentiable ℝ φ := by fun_prop
  have hψ : Differentiable ℝ ψ := by fun_prop
  have hdim_eq : dimH (doubleBaseEval q₁ q₀ '' holeShift (flipSeq b) (flipSeq a)) =
      dimH (doubleBaseEval q₀ q₁ '' holeShift a b) := by
    rw [himg]
    refine le_antisymm hφ.differentiableOn.dimH_image_le ?_
    conv_lhs => rw [hrev]
    exact hψ.differentiableOn.dimH_image_le
  rw [holeDim_def, holeDim_def, hdim_eq]

/-- Topological entropy $h(\Omega_{\mathbf{a},\mathbf{b}})$ of the binary open-hole subshift
$\Omega_{\mathbf{a},\mathbf{b}}$, defined as its zero-exponent weighted subshift pressure. -/
def holeEntropy (a b : ℕ → Fin 2) : ℝ :=
  weightedSubshiftPressure (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) (holeShift a b) 0

/-- Definitional expansion of `holeEntropy`. -/
theorem holeEntropy_def (a b : ℕ → Fin 2) :
    holeEntropy a b =
      weightedSubshiftPressure (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) (holeShift a b) 0 := rfl

/-- Coercing `holeEntropy a b` to `EReal` recovers Bowen--Dinaburg topological cover entropy
`Dynamics.coverEntropy (shift 1) (holeShift a b)` under the discrete product uniformity. -/
theorem coe_holeEntropy_eq_coverEntropy (a b : ℕ → Fin 2) :
    ((holeEntropy a b : ℝ) : EReal) =
      @Dynamics.coverEntropy (ℕ → Fin 2) (@Pi.uniformSpace ℕ (fun _ ↦ Fin 2) fun _ ↦ ⊥)
        (shift 1) (holeShift a b) := by
  let _ : UniformSpace (Fin 2) := ⊥
  have _ : DiscreteUniformity (Fin 2) := ⟨rfl⟩
  rw [holeEntropy_def]
  exact coe_weightedSubshiftPressure_zero_eq_coverEntropy _ (holeShift_nonempty a b)
    (mapsTo_shift_holeShift a b 1)

/-- Fekete convergence `Real.log (Nat.card (holeLang a b n)) / n → holeEntropy a b` as `n → ∞`. -/
theorem tendsto_log_card_holeLang_div_holeEntropy (a b : ℕ → Fin 2) :
    Tendsto (fun n : ℕ ↦ Real.log (Nat.card (holeLang a b n)) / (n : ℝ)) atTop
      (𝓝 (holeEntropy a b)) := by
  have heq : (fun n : ℕ ↦ Real.log (Nat.card (holeLang a b n)) / (n : ℝ)) =
      fun n : ℕ ↦ Real.log
        (weightedPrefixSum (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) (holeShift a b) 0 n) / (n : ℝ) := by
    ext n
    rw [weightedPrefixSum_zero_exp, wordComplexity_def, ← holeLang_def]
  rw [heq, holeEntropy_def]
  exact tendsto_log_weightedPrefixSum_div (fun _ ↦ by norm_num) (holeShift_nonempty a b)
    (mapsTo_shift_holeShift a b 1) 0

/-- `holeEntropy a b` is always nonnegative. -/
theorem holeEntropy_nonneg (a b : ℕ → Fin 2) : 0 ≤ holeEntropy a b :=
  weightedSubshiftPressure_zero_nonneg _ (holeShift_nonempty a b)

/-- `holeEntropy a b` never exceeds `Real.log 2`. -/
theorem holeEntropy_le_log_two (a b : ℕ → Fin 2) : holeEntropy a b ≤ Real.log 2 := by
  rw [holeEntropy_def, weightedSubshiftPressure_eq_sInf_Ici (holeShift_nonempty a b)]
  simp_rw [weightedPrefixSum_zero_exp]
  simpa using sInf_log_wordComplexity_div_le_log_card (holeShift_nonempty a b)

/-- Monotonicity of `holeEntropy` with respect to inclusion of open-hole subshifts. -/
theorem holeEntropy_mono {a b a' b' : ℕ → Fin 2} (h : holeShift a b ⊆ holeShift a' b') :
    holeEntropy a b ≤ holeEntropy a' b' :=
  weightedSubshiftPressure_mono_set (fun _ ↦ by norm_num) (holeShift_nonempty a b) h 0

/-- Replacing $(\mathbf{a},\mathbf{b})$ by $(\ell(\mathbf{a},\mathbf{b}),
r(\mathbf{a},\mathbf{b}))$ preserves `holeEntropy`. -/
@[simp]
theorem holeEntropy_leftExt_rightExt (a b : ℕ → Fin 2) :
    holeEntropy (leftExt a b) (rightExt a b) = holeEntropy a b := by
  rw [holeEntropy_def, holeEntropy_def, holeShift_leftExt_rightExt]

/-- Bit-complement symmetry `holeEntropy (flipSeq b) (flipSeq a) = holeEntropy a b`. -/
@[simp]
theorem holeEntropy_flipSeq (a b : ℕ → Fin 2) :
    holeEntropy (flipSeq b) (flipSeq a) = holeEntropy a b := by
  have hcard : ∀ n : ℕ, Nat.card (holeLang (flipSeq b) (flipSeq a) n) =
      Nat.card (holeLang a b n) := fun n ↦ by
    refine Nat.card_congr
      { toFun := fun w ↦ ⟨flipBit ∘ w.1, ?_⟩
        invFun := fun w ↦ ⟨flipBit ∘ w.1, mem_holeLang_flipSeq_iff.mpr w.2⟩
        left_inv := fun w ↦ Subtype.ext (funext fun i ↦ flipBit_flipBit (w.1 i))
        right_inv := fun w ↦ Subtype.ext (funext fun i ↦ flipBit_flipBit (w.1 i)) }
    have hw := w.2
    rwa [← mem_holeLang_flipSeq_iff, flipSeq_flipSeq, flipSeq_flipSeq] at hw
  have ht1 := tendsto_log_card_holeLang_div_holeEntropy (flipSeq b) (flipSeq a)
  simp_rw [hcard] at ht1
  exact tendsto_nhds_unique ht1 (tendsto_log_card_holeLang_div_holeEntropy a b)

/-- For `1 < q₀` and `1 < q₁`, `weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) = 0` iff
`holeEntropy a b = 0`. -/
theorem weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) (a b : ℕ → Fin 2) :
    weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) = 0 ↔ holeEntropy a b = 0 := by
  let _ : UniformSpace (Fin 2) := ⊥
  have _ : DiscreteUniformity (Fin 2) := ⟨rfl⟩
  rw [weightedSubshiftDim_eq_zero_iff_coverEntropy_eq_zero (baseInv_pos hq₀ hq₁)
    (baseInv_lt_one hq₀ hq₁) (holeShift_nonempty a b) (mapsTo_shift_holeShift a b 1),
    ← coe_holeEntropy_eq_coverEntropy a b, EReal.coe_eq_zero]

/-! ### 2. Cylinder extrema and the Bowen--Barreira separated-cylinder lemma -/

/-- `zeroSeq` belongs to the `[0]`-cylinder of every `holeShift a b`. -/
theorem zeroSeq_mem_holeCyl_zero (a b : ℕ → Fin 2) : zeroSeq ∈ holeCyl a b [0] :=
  ⟨zeroSeq_mem_holeShift a b, mem_wordCylinder_iff.mpr fun i hi ↦ by
    obtain rfl : i = 0 := by simpa using hi
    rfl⟩

/-- `oneSeq` belongs to the `[1]`-cylinder of every `holeShift a b`. -/
theorem oneSeq_mem_holeCyl_one (a b : ℕ → Fin 2) : oneSeq ∈ holeCyl a b [1] :=
  ⟨oneSeq_mem_holeShift a b, mem_wordCylinder_iff.mpr fun i hi ↦ by
    obtain rfl : i = 0 := by simpa using hi
    rfl⟩

/-- The `[0]`-cylinder `holeCyl a b [0]` is always nonempty. -/
theorem holeCyl_zero_nonempty (a b : ℕ → Fin 2) : (holeCyl a b [0]).Nonempty :=
  ⟨zeroSeq, zeroSeq_mem_holeCyl_zero a b⟩

/-- The `[1]`-cylinder `holeCyl a b [1]` is always nonempty. -/
theorem holeCyl_one_nonempty (a b : ℕ → Fin 2) : (holeCyl a b [1]).Nonempty :=
  ⟨oneSeq, oneSeq_mem_holeCyl_one a b⟩

/-- Membership in a single-digit cylinder `holeCyl a b [c]`. -/
theorem mem_holeCyl_singleton_iff {a b : ℕ → Fin 2} {c : Fin 2} {x : ℕ → Fin 2} :
    x ∈ holeCyl a b [c] ↔ x ∈ holeShift a b ∧ x 0 = c := by
  rw [mem_holeCyl_iff, mem_wordCylinder_iff]
  refine and_congr_right' ⟨fun h ↦ h 0 (by simp), fun h0 i hi ↦ ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  exact h0

/-- For `1 < q₀` and `1 < q₁`, `doubleBaseEval q₀ q₁ '' holeCyl a b [0]` attains a greatest
element at `sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0])`. -/
theorem isGreatest_image_doubleBaseEval_holeCyl_zero {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (a b : ℕ → Fin 2) :
    IsGreatest (doubleBaseEval q₀ q₁ '' holeCyl a b [0])
      (sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0])) := by
  have hK : IsCompact (doubleBaseEval q₀ q₁ '' holeCyl a b [0]) :=
    (isCompact_holeCyl a b [0]).image (continuous_doubleBaseEval hq₀ hq₁)
  exact ⟨hK.sSup_mem ((holeCyl_zero_nonempty a b).image _), fun _ hy ↦ le_csSup hK.bddAbove hy⟩

/-- For `1 < q₀` and `1 < q₁`, `doubleBaseEval q₀ q₁ '' holeCyl a b [1]` attains a least
element at `sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1])`. -/
theorem isLeast_image_doubleBaseEval_holeCyl_one {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (a b : ℕ → Fin 2) :
    IsLeast (doubleBaseEval q₀ q₁ '' holeCyl a b [1])
      (sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1])) := by
  have hK : IsCompact (doubleBaseEval q₀ q₁ '' holeCyl a b [1]) :=
    (isCompact_holeCyl a b [1]).image (continuous_doubleBaseEval hq₀ hq₁)
  exact ⟨hK.sInf_mem ((holeCyl_one_nonempty a b).image _), fun _ hy ↦ csInf_le hK.bddBelow hy⟩

private theorem diff_doubleBaseEval_of_firstDiff_zero_one {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b x y : ℕ → Fin 2} (hx : x ∈ holeShift a b) (hy : y ∈ holeShift a b) (hne : x ≠ y)
    (hx0 : x (firstDiff x y) = 0) (hy1 : y (firstDiff x y) = 1) :
    weightedSymDist (baseInv q₀ q₁) x y *
        (sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1]) -
          sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0])) ≤
      doubleBaseEval q₀ q₁ y - doubleBaseEval q₀ q₁ x := by
  let m := firstDiff x y
  let w := List.ofFn fun i : Fin m ↦ x i
  have hwy : (List.ofFn fun i : Fin m ↦ y i) = w :=
    List.ext_getElem (by simp [w]) fun i hi1 _ ↦ by
      simp only [List.getElem_ofFn, w]
      exact (apply_eq_of_lt_firstDiff (by simpa [w] using hi1)).symm
  have hshx : shift m x ∈ holeCyl a b [0] :=
    mem_holeCyl_singleton_iff.mpr
      ⟨mapsTo_shift_holeShift a b m hx, by simpa [shift_apply, m] using hx0⟩
  have hshy : shift m y ∈ holeCyl a b [1] :=
    mem_holeCyl_singleton_iff.mpr
      ⟨mapsTo_shift_holeShift a b m hy, by simpa [shift_apply, m] using hy1⟩
  have hle0 : doubleBaseEval q₀ q₁ (shift m x) ≤
      sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0]) :=
    (isGreatest_image_doubleBaseEval_holeCyl_zero hq₀ hq₁ a b).2 ⟨shift m x, hshx, rfl⟩
  have hge1 : sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1]) ≤
      doubleBaseEval q₀ q₁ (shift m y) :=
    (isLeast_image_doubleBaseEval_holeCyl_one hq₀ hq₁ a b).2 ⟨shift m y, hshy, rfl⟩
  rw [doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ y m,
    doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ x m, hwy, add_sub_add_left_eq_sub, ← mul_sub,
    wordWeight_prefix_eq, ← weightedSymDist_of_ne _ hne]
  exact mul_le_mul_of_nonneg_left (by linarith)
    (weightedSymDist_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) x y)

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- When $\max \pi_{q_0,q_1}([0]_{\mathbf{a},\mathbf{b}}) \le
\min \pi_{q_0,q_1}([1]_{\mathbf{a},\mathbf{b}})$, `doubleBaseEval q₀ q₁` is monotone with respect
to lexicographic order on `holeShift a b`. -/
theorem doubleBaseEval_mono_of_sSup_le_sInf {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2}
    (hle : sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0]) ≤
      sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1]))
    {x y : ℕ → Fin 2} (hx : x ∈ holeShift a b) (hy : y ∈ holeShift a b)
    (hxy : toLex x ≤ toLex y) :
    doubleBaseEval q₀ q₁ x ≤ doubleBaseEval q₀ q₁ y := by
  rcases eq_or_ne x y with rfl | hne
  · exact le_rfl
  · have hlt : ∃ k : ℕ, (∀ j < k, x j = y j) ∧ x k < y k :=
      lt_of_le_of_ne hxy (mt toLex_inj.mp hne)
    rcases hlt with ⟨k, hpre, hxk⟩
    have hkm : k = firstDiff x y := by
      refine le_antisymm ?_ ?_
      · by_contra! hgt
        exact apply_firstDiff_ne hne (hpre _ hgt)
      · by_contra! hgt
        exact hxk.ne (apply_eq_of_lt_firstDiff hgt)
    have hm_lt : x (firstDiff x y) < y (firstDiff x y) := hkm ▸ hxk
    have hx0 : x (firstDiff x y) = 0 := by omega
    have hy1 : y (firstDiff x y) = 1 := by omega
    have hdiff := diff_doubleBaseEval_of_firstDiff_zero_one hq₀ hq₁ hx hy hne hx0 hy1
    have hnn : 0 ≤ weightedSymDist (baseInv q₀ q₁) x y *
        (sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1]) -
          sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0])) :=
      mul_nonneg (weightedSymDist_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) x y)
        (sub_nonneg.mpr hle)
    linarith

/-- When `a 0 = 0`, `b 0 = 1`, `a ∈ holeShift a b`, and `sSup [0] ≤ sInf [1]`,
`doubleBaseEval q₀ q₁ a` equals `sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0])`. -/
theorem sSup_holeCyl_zero_eq_doubleBaseEval {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) (ha : a ∈ holeShift a b)
    (hle : sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0]) ≤
      sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1])) :
    sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0]) = doubleBaseEval q₀ q₁ a := by
  refine le_antisymm ?_ ((isGreatest_image_doubleBaseEval_holeCyl_zero hq₀ hq₁ a b).2
    ⟨a, mem_holeCyl_singleton_iff.mpr ⟨ha, ha0⟩, rfl⟩)
  rcases (isGreatest_image_doubleBaseEval_holeCyl_zero hq₀ hq₁ a b).1 with ⟨x, hx_cyl, hxeq⟩
  rcases mem_holeCyl_singleton_iff.mp hx_cyl with ⟨hx_mem, hx0⟩
  have hxa : toLex x ≤ toLex a := by
    simpa using ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hx_mem).1 0 hx0
  rw [← hxeq]
  exact doubleBaseEval_mono_of_sSup_le_sInf hq₀ hq₁ hle hx_mem ha hxa

/-- When `a 0 = 0`, `b 0 = 1`, `b ∈ holeShift a b`, and `sSup [0] ≤ sInf [1]`,
`doubleBaseEval q₀ q₁ b` equals `sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1])`. -/
theorem sInf_holeCyl_one_eq_doubleBaseEval {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) (hb : b ∈ holeShift a b)
    (hle : sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0]) ≤
      sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1])) :
    sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1]) = doubleBaseEval q₀ q₁ b := by
  refine le_antisymm ((isLeast_image_doubleBaseEval_holeCyl_one hq₀ hq₁ a b).2
    ⟨b, mem_holeCyl_singleton_iff.mpr ⟨hb, hb0⟩, rfl⟩) ?_
  rcases (isLeast_image_doubleBaseEval_holeCyl_one hq₀ hq₁ a b).1 with ⟨x, hx_cyl, hxeq⟩
  rcases mem_holeCyl_singleton_iff.mp hx_cyl with ⟨hx_mem, hx1⟩
  have hbx : toLex b ≤ toLex x := by
    simpa using ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hx_mem).2 0 hx1
  rw [← hxeq]
  exact doubleBaseEval_mono_of_sSup_le_sInf hq₀ hq₁ hle hb hx_mem hbx

/-- Unconditional upper bound
`holeDim q₀ q₁ a b ≤ weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)` for all `1 < q₀, 1 < q₁`
and `a, b : ℕ → Fin 2`, by Lipschitz continuity of `doubleBaseEval q₀ q₁` on
`PiNat.weightedSymMetricSpace`. -/
theorem holeDim_le_weightedSubshiftDim {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (a b : ℕ → Fin 2) :
    holeDim q₀ q₁ a b ≤ weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) := by
  let _ : MetricSpace (ℕ → Fin 2) :=
    weightedSymMetricSpace (baseInv q₀ q₁) (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁)
  have hc : 0 ≤ 1 / (q₁ - 1) := div_nonneg zero_le_one (sub_pos.mpr hq₁).le
  have hlip : LipschitzWith ⟨1 / (q₁ - 1), hc⟩ (doubleBaseEval q₀ q₁) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      change dist (doubleBaseEval q₀ q₁ x) (doubleBaseEval q₀ q₁ y) ≤ (1 / (q₁ - 1)) * dist x y
      simpa [Real.dist_eq, weightedSymMetricSpace_dist_eq] using
        abs_doubleBaseEval_sub_le hq₀ hq₁ x y
  have hdim_le : dimH (doubleBaseEval q₀ q₁ '' holeShift a b) ≤
      ENNReal.ofReal (weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) :=
    (hlip.dimH_image_le (holeShift a b)).trans_eq
      (dimH_weightedSym_eq_weightedSubshiftDim (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁)
        (isClosed_holeShift a b) (mapsTo_shift_holeShift a b 1))
  have hs0 := weightedSubshiftDim_nonneg (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁)
    (holeShift a b)
  simpa [holeDim_def, ENNReal.toReal_ofReal hs0] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hdim_le

/-- **Bowen--Barreira dimension formula for separated cylinders**: for `1 < q₀` and `1 < q₁`, if
`sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0]) < sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1])`,
then `doubleBaseEval q₀ q₁` is bi-Lipschitz on `holeShift a b` with respect to
`PiNat.weightedSymDist (baseInv q₀ q₁)`, and hence
`holeDim q₀ q₁ a b = weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)`. -/
theorem holeDim_eq_weightedSubshiftDim_of_max_lt_min {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2}
    (hgap : sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0]) <
      sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1])) :
    holeDim q₀ q₁ a b = weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) := by
  let C := sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1]) -
    sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0])
  have hC : 0 < C := sub_pos.mpr hgap
  have hc₂ : 0 ≤ 1 / (q₁ - 1) := div_nonneg zero_le_one (sub_pos.mpr hq₁).le
  have hbi : ∀ x ∈ holeShift a b, ∀ y ∈ holeShift a b,
      C * weightedSymDist (baseInv q₀ q₁) x y ≤
          dist (doubleBaseEval q₀ q₁ x) (doubleBaseEval q₀ q₁ y) ∧
        dist (doubleBaseEval q₀ q₁ x) (doubleBaseEval q₀ q₁ y) ≤
          (1 / (q₁ - 1)) * weightedSymDist (baseInv q₀ q₁) x y := fun x hx y hy ↦ by
    refine ⟨?_, by simpa [Real.dist_eq] using abs_doubleBaseEval_sub_le hq₀ hq₁ x y⟩
    rcases eq_or_ne x y with rfl | hne
    · simp
    · rw [Real.dist_eq]
      have hne_idx : x (firstDiff x y) ≠ y (firstDiff x y) := apply_firstDiff_ne hne
      rcases fin2_eq_zero_or_one (x (firstDiff x y)) with hx0 | hx1
      · have hy1 : y (firstDiff x y) = 1 :=
          (fin2_eq_zero_or_one _).resolve_left (hx0 ▸ hne_idx.symm)
        have h := diff_doubleBaseEval_of_firstDiff_zero_one hq₀ hq₁ hx hy hne hx0 hy1
        rw [abs_sub_comm]
        exact (by rw [mul_comm]; exact h : C * weightedSymDist _ x y ≤ _).trans (le_abs_self _)
      · have hy0 : y (firstDiff x y) = 0 :=
          (fin2_eq_zero_or_one _).resolve_right (hx1 ▸ hne_idx.symm)
        have hy0' : y (firstDiff y x) = 0 := by rwa [firstDiff_comm]
        have hx1' : x (firstDiff y x) = 1 := by rwa [firstDiff_comm]
        have h := diff_doubleBaseEval_of_firstDiff_zero_one hq₀ hq₁ hy hx hne.symm hy0' hx1'
        rw [weightedSymDist_comm] at h
        exact (by rw [mul_comm]; exact h : C * weightedSymDist _ x y ≤ _).trans (le_abs_self _)
  have hdim := dimH_image_eq_weightedSubshiftDim_of_biLipschitz
    (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁) (isClosed_holeShift a b)
    (mapsTo_shift_holeShift a b 1) hC hc₂ hbi
  have hs0 := weightedSubshiftDim_nonneg (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁)
    (holeShift a b)
  rw [holeDim_def, hdim, ENNReal.toReal_ofReal hs0]

/-- Explicit expression of `weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) s n` as the sum over
`w ∈ holeLang a b n` of `(∏ i : Fin n, baseVal q₀ q₁ (w i) ^ s)⁻¹` for `0 < q₀, 0 < q₁`. -/
theorem weightedPrefixSum_holeShift_eq_sum_holeLang {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (a b : ℕ → Fin 2) (s : ℝ) (n : ℕ) :
    weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) s n = by
      classical
      exact ∑ w ∈ Finset.univ.filter (· ∈ holeLang a b n),
        (∏ i : Fin n, baseVal q₀ q₁ (w i) ^ s)⁻¹ := by
  classical
  rw [weightedPrefixSum_def]
  refine Finset.sum_congr (Finset.filter_congr fun w _ ↦ by rw [holeLang_def]) fun w _ ↦ ?_
  have hprod : ∀ m : ℕ, ∀ u : Fin m → Fin 2,
      wordWeight (baseInv q₀ q₁) (List.ofFn u) ^ s =
        (∏ i : Fin m, baseVal q₀ q₁ (u i) ^ s)⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro u
      have hb0 : 0 ≤ baseInv q₀ q₁ (u 0) :=
        inv_nonneg.mpr (baseVal_pos hq₀ hq₁ (u 0)).le
      have hw0 : 0 ≤ wordWeight (baseInv q₀ q₁) (List.ofFn fun i : Fin m ↦ u i.succ) :=
        wordWeight_nonneg (fun j ↦ inv_nonneg.mpr (baseVal_pos hq₀ hq₁ j).le) _
      rw [List.ofFn_succ, wordWeight_cons, Real.mul_rpow hb0 hw0, ih, Fin.prod_univ_succ,
        baseInv_def, Real.inv_rpow (baseVal_pos hq₀ hq₁ (u 0)).le, mul_inv]
  exact hprod n w

/-- Unique-root characterization of `weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)`: for
`1 < q₀` and `1 < q₁`, `Real.log (weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) s n) / n`
converges to `0` iff `s = weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)`. -/
theorem tendsto_log_weightedPrefixSum_holeShift_eq_zero_iff {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) (a b : ℕ → Fin 2) {s : ℝ} :
    Tendsto (fun n : ℕ ↦
        Real.log (weightedPrefixSum (baseInv q₀ q₁) (holeShift a b) s n) / (n : ℝ)) atTop (𝓝 0) ↔
      s = weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) := by
  have ht := tendsto_log_weightedPrefixSum_div (baseInv_pos hq₀ hq₁) (holeShift_nonempty a b)
    (mapsTo_shift_holeShift a b 1) s
  refine ⟨fun h ↦ eq_weightedSubshiftDim_of_pressure_eq_zero (baseInv_pos hq₀ hq₁)
    (baseInv_lt_one hq₀ hq₁) (holeShift_nonempty a b) (tendsto_nhds_unique ht h), ?_⟩
  rintro rfl
  rwa [weightedSubshiftPressure_weightedSubshiftDim (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁)
    (holeShift_nonempty a b)] at ht

/-- Under cylinder separation `sSup ... < sInf ...`, `holeDim q₀ q₁ a b = 0` iff
`holeEntropy a b = 0`. -/
theorem holeDim_eq_zero_iff_holeEntropy_eq_zero_of_max_lt_min {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) {a b : ℕ → Fin 2}
    (hgap : sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0]) <
      sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1])) :
    holeDim q₀ q₁ a b = 0 ↔ holeEntropy a b = 0 := by
  rw [holeDim_eq_weightedSubshiftDim_of_max_lt_min hq₀ hq₁ hgap,
    weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero hq₀ hq₁]

/-! ### 3. Overlapping-cylinder interval-filling theorem -/

/-- **Interval-filling theorem for overlapping cylinders**: for `1 < q₀, 1 < q₁` and
`a 0 = 0, b 0 = 1`, if
`sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1]) ≤ sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0])`,
then `doubleBaseEval q₀ q₁ '' holeShift a b = Icc 0 (1 / (q₁ - 1))`. -/
theorem image_doubleBaseEval_holeShift_eq_Icc {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1)
    (hle : sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1]) ≤
      sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0])) :
    doubleBaseEval q₀ q₁ '' holeShift a b = Icc 0 (1 / (q₁ - 1)) := by
  classical
  refine Subset.antisymm (image_doubleBaseEval_holeShift_subset_Icc hq₀ hq₁ a b) fun x hx ↦ ?_
  rcases (isGreatest_image_doubleBaseEval_holeCyl_zero hq₀ hq₁ a b).1 with ⟨a', ha'_cyl, ha'_eq⟩
  rcases (isLeast_image_doubleBaseEval_holeCyl_one hq₀ hq₁ a b).1 with ⟨b', hb'_cyl, hb'_eq⟩
  rcases mem_holeCyl_singleton_iff.mp ha'_cyl with ⟨ha'_mem, ha'0⟩
  rcases mem_holeCyl_singleton_iff.mp hb'_cyl with ⟨hb'_mem, hb'0⟩
  let α := doubleBaseEval q₀ q₁ a'
  let β := doubleBaseEval q₀ q₁ b'
  have hβα : β ≤ α := by dsimp [α, β]; linarith
  have ha'_le_a : toLex a' ≤ toLex a := by
    simpa using ((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha'_mem).1 0 ha'0
  have hb_le_b' : toLex b ≤ toLex b' := by
    simpa using ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb'_mem).2 0 hb'0
  let orbitX : ℕ → ℝ := fun n ↦
    Nat.rec (motive := fun _ ↦ ℝ) x
      (fun _ y ↦ expandingBranch q₀ q₁ (if α < y then 1 else 0) y) n
  let u : ℕ → Fin 2 := fun n ↦ if α < orbitX n then 1 else 0
  have horb_step : ∀ n, orbitX (n + 1) = expandingBranch q₀ q₁ (u n) (orbitX n) := fun _ ↦ rfl
  have horb_Icc : ∀ n, orbitX n ∈ Icc 0 (1 / (q₁ - 1)) := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [horb_step n]
      by_cases hgt : α < orbitX n
      · have hun : u n = 1 := ite_eq_left hgt
        rw [hun, expandingBranch_one]
        have hb'_step : 0 ≤ q₁ * β - 1 := by
          have h := doubleBaseEval_shift_one_eq_expandingBranch hq₀ hq₁ b'
          rw [hb'0, expandingBranch_one] at h
          linarith [doubleBaseEval_nonneg hq₀ hq₁ (shift 1 b')]
        have hq₁_ne : q₁ - 1 ≠ 0 := (sub_pos.mpr hq₁).ne'
        have hmax : q₁ * (1 / (q₁ - 1)) - 1 = 1 / (q₁ - 1) := by field_simp; ring
        exact ⟨by nlinarith [ih.1], by nlinarith [ih.2, hmax]⟩
      · have hun : u n = 0 := ite_eq_right hgt
        rw [hun, expandingBranch_zero]
        have ha'_step : q₀ * α ≤ 1 / (q₁ - 1) := by
          have h := doubleBaseEval_shift_one_eq_expandingBranch hq₀ hq₁ a'
          rw [ha'0, expandingBranch_zero] at h
          linarith [doubleBaseEval_le hq₀ hq₁ (shift 1 a')]
        exact ⟨mul_nonneg (zero_lt_one.trans hq₀).le ih.1, by nlinarith [not_lt.mp hgt]⟩
  have horb_eq : ∀ n, doubleBaseEval q₀ q₁ (shift n u) = orbitX n := by
    let rmax := max q₀⁻¹ q₁⁻¹
    have hrmax0 : 0 ≤ rmax :=
      le_trans (inv_nonneg.mpr (zero_lt_one.trans hq₀).le) (le_max_left _ _)
    have hrmax1 : rmax < 1 := max_lt (inv_lt_one_of_one_lt₀ hq₀) (inv_lt_one_of_one_lt₀ hq₁)
    let Δ : ℕ → ℝ := fun n ↦ |doubleBaseEval q₀ q₁ (shift n u) - orbitX n|
    have hΔ_bdd : ∀ n, Δ n ≤ 1 / (q₁ - 1) := fun n ↦ by
      have h1 := doubleBaseEval_nonneg hq₀ hq₁ (shift n u)
      have h2 := doubleBaseEval_le hq₀ hq₁ (shift n u)
      have h3 := (horb_Icc n).1
      have h4 := (horb_Icc n).2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hΔ_step : ∀ n, Δ n ≤ rmax * Δ (n + 1) := fun n ↦ by
      have hsh1 : shift 1 (shift n u) = shift (n + 1) u := by rw [← shift_add, add_comm]
      have h1 := doubleBaseEval_shift_one_eq_expandingBranch hq₀ hq₁ (shift n u)
      have hun0 : shift n u 0 = u n := by simp
      rw [hsh1, hun0, expandingBranch_def] at h1
      have h2 : orbitX (n + 1) = baseVal q₀ q₁ (u n) * orbitX n - ((u n).val : ℝ) := by
        rw [horb_step n, expandingBranch_def]
      have hsub : doubleBaseEval q₀ q₁ (shift (n + 1) u) - orbitX (n + 1) =
          baseVal q₀ q₁ (u n) * (doubleBaseEval q₀ q₁ (shift n u) - orbitX n) := by linarith
      have hb_pos : 0 < baseVal q₀ q₁ (u n) :=
        baseVal_pos (zero_lt_one.trans hq₀) (zero_lt_one.trans hq₁) (u n)
      have habs : Δ (n + 1) = baseVal q₀ q₁ (u n) * Δ n := by
        dsimp [Δ]; rw [hsub, abs_mul, abs_of_pos hb_pos]
      have hinv_le : (baseVal q₀ q₁ (u n))⁻¹ ≤ rmax := by
        rw [← baseInv_def]; exact baseInv_le_max q₀ q₁ (u n)
      calc Δ n = (baseVal q₀ q₁ (u n))⁻¹ * Δ (n + 1) := by rw [habs]; field_simp
        _ ≤ rmax * Δ (n + 1) := mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
    have hΔ_iter : ∀ k n, Δ n ≤ rmax ^ k * (1 / (q₁ - 1)) := by
      intro k
      induction k with
      | zero => intro n; simpa using hΔ_bdd n
      | succ k ih =>
        intro n
        calc Δ n ≤ rmax * Δ (n + 1) := hΔ_step n
          _ ≤ rmax * (rmax ^ k * (1 / (q₁ - 1))) := mul_le_mul_of_nonneg_left (ih (n + 1)) hrmax0
          _ = rmax ^ (k + 1) * (1 / (q₁ - 1)) := by rw [← mul_assoc, ← pow_succ']
    intro n
    have htend : Tendsto (fun k : ℕ ↦ rmax ^ k * (1 / (q₁ - 1))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax0 hrmax1).mul_const (1 / (q₁ - 1))
    have hle0 : Δ n ≤ 0 := ge_of_tendsto htend (Eventually.of_forall fun k ↦ hΔ_iter k n)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))
  have hu_mem : u ∈ holeShift a b := by
    refine (mem_holeShift_iff_of_zero_one ha0 hb0).mpr ⟨fun n hun0 ↦ ?_, fun n hun1 ↦ ?_⟩
    · refine le_trans ?_ ha'_le_a
      by_contra! hlt
      have hlt' : ∃ k : ℕ, (∀ j < k, a' j = shift n u j) ∧ a' k < shift n u k := hlt
      rcases hlt' with ⟨k, hpre, hk_lt⟩
      have hak0 : a' k = 0 := by omega
      have hunk1 : u (n + k) = 1 := by simp only [shift_apply] at hk_lt; omega
      have horb_n : orbitX n ≤ α := by
        by_contra! hgt
        have : u n = 1 := ite_eq_left hgt
        rw [hun0] at this; exact absurd this (by decide)
      have horb_nk : α < orbitX (n + k) := by
        by_contra! hle'
        have : u (n + k) = 0 := ite_eq_right (not_lt.mpr hle')
        rw [hunk1] at this; exact absurd this (by decide)
      let w := List.ofFn fun i : Fin k ↦ a' i
      have hwu : (List.ofFn fun i : Fin k ↦ shift n u i) = w :=
        List.ext_getElem (by simp [w]) fun i hi1 _ ↦ by
          simp only [List.getElem_ofFn, w]; exact (hpre i (by simpa [w] using hi1)).symm
      have hsh_add : shift k (shift n u) = shift (n + k) u := by rw [← shift_add, add_comm]
      have heq1 := doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ a' k
      have heq2 := doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ (shift n u) k
      rw [hwu, hsh_add, horb_eq n, horb_eq (n + k)] at heq2
      have hsub : α - orbitX n =
          wordWeight (baseInv q₀ q₁) w *
            (doubleBaseEval q₀ q₁ (shift k a') - orbitX (n + k)) := by
        dsimp [α, w] at heq1 ⊢; linarith
      have hw_pos : 0 < wordWeight (baseInv q₀ q₁) w := wordWeight_pos (baseInv_pos hq₀ hq₁) w
      have hsha'_cyl : shift k a' ∈ holeCyl a b [0] :=
        mem_holeCyl_singleton_iff.mpr
          ⟨mapsTo_shift_holeShift a b k ha'_mem, by simpa [shift_apply] using hak0⟩
      have hsha'_le : doubleBaseEval q₀ q₁ (shift k a') ≤ α := by
        dsimp [α]; rw [ha'_eq]
        exact (isGreatest_image_doubleBaseEval_holeCyl_zero hq₀ hq₁ a b).2 ⟨_, hsha'_cyl, rfl⟩
      nlinarith
    · refine le_trans hb_le_b' ?_
      by_contra! hlt
      have hlt' : ∃ k : ℕ, (∀ j < k, shift n u j = b' j) ∧ shift n u k < b' k := hlt
      rcases hlt' with ⟨k, hpre, hk_lt⟩
      have hunk0 : u (n + k) = 0 := by simp only [shift_apply] at hk_lt; omega
      have hbk1 : b' k = 1 := by simp only [shift_apply] at hk_lt; omega
      have horb_n : α < orbitX n := by
        by_contra! hle'
        have : u n = 0 := ite_eq_right (not_lt.mpr hle')
        rw [hun1] at this; exact absurd this (by decide)
      have horb_nk : orbitX (n + k) ≤ α := by
        by_contra! hgt
        have : u (n + k) = 1 := ite_eq_left hgt
        rw [hunk0] at this; exact absurd this (by decide)
      let w := List.ofFn fun i : Fin k ↦ b' i
      have hwu : (List.ofFn fun i : Fin k ↦ shift n u i) = w :=
        List.ext_getElem (by simp [w]) fun i hi1 _ ↦ by
          simp only [List.getElem_ofFn, w]; exact hpre i (by simpa [w] using hi1)
      have hsh_add : shift k (shift n u) = shift (n + k) u := by rw [← shift_add, add_comm]
      have heq1 := doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ b' k
      have heq2 := doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ (shift n u) k
      rw [hwu, hsh_add, horb_eq n, horb_eq (n + k)] at heq2
      have hsub : orbitX n - β =
          wordWeight (baseInv q₀ q₁) w *
            (orbitX (n + k) - doubleBaseEval q₀ q₁ (shift k b')) := by
        dsimp [β, w] at heq1 ⊢; linarith
      have hw_nn : 0 ≤ wordWeight (baseInv q₀ q₁) w :=
        wordWeight_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) w
      have hw_le1 : wordWeight (baseInv q₀ q₁) w ≤ 1 :=
        wordWeight_le_one (fun i ↦ (baseInv_pos hq₀ hq₁ i).le)
          (fun i ↦ (baseInv_lt_one hq₀ hq₁ i).le) w
      have hshb'_cyl : shift k b' ∈ holeCyl a b [1] :=
        mem_holeCyl_singleton_iff.mpr
          ⟨mapsTo_shift_holeShift a b k hb'_mem, by simpa [shift_apply] using hbk1⟩
      have hshb'_ge : β ≤ doubleBaseEval q₀ q₁ (shift k b') := by
        dsimp [β]; rw [hb'_eq]
        exact (isLeast_image_doubleBaseEval_holeCyl_one hq₀ hq₁ a b).2 ⟨_, hshb'_cyl, rfl⟩
      nlinarith
  exact ⟨u, hu_mem, by simpa [orbitX] using horb_eq 0⟩

/-- For `1 < q₁`, the interval `[0, 1 / (q₁ - 1)]` has Hausdorff dimension `1`. -/
theorem dimH_Icc_zero_inv_sub_one {q₁ : ℝ} (hq₁ : 1 < q₁) :
    dimH (Icc 0 (1 / (q₁ - 1))) = 1 := by
  have hM : 0 < 1 / (q₁ - 1) := div_pos zero_lt_one (sub_pos.mpr hq₁)
  have hint : (interior (Icc 0 (1 / (q₁ - 1)))).Nonempty := by
    rw [interior_Icc]
    exact ⟨(1 / (q₁ - 1)) / 2, by linarith, by linarith⟩
  rw [Real.dimH_of_nonempty_interior hint, Module.finrank_self, Nat.cast_one]

/-- **Exact Hausdorff dimension formula in terms of `weightedSubshiftDim`**: for `1 < q₀, 1 < q₁`
and `a 0 = 0, b 0 = 1`,
`holeDim q₀ q₁ a b = min 1 (weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b))`. -/
theorem holeDim_eq_min_one_weightedSubshiftDim {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) :
    holeDim q₀ q₁ a b = min 1 (weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) := by
  rcases lt_or_ge (sSup (doubleBaseEval q₀ q₁ '' holeCyl a b [0]))
      (sInf (doubleBaseEval q₀ q₁ '' holeCyl a b [1])) with hgap | hle
  · have heq := holeDim_eq_weightedSubshiftDim_of_max_lt_min hq₀ hq₁ hgap
    have hle1 : weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) ≤ 1 :=
      heq ▸ holeDim_le_one q₀ q₁ a b
    rw [heq, min_eq_right hle1]
  · have himg := image_doubleBaseEval_holeShift_eq_Icc hq₀ hq₁ ha0 hb0 hle
    have hdim1 : holeDim q₀ q₁ a b = 1 := by
      rw [holeDim_def, himg, dimH_Icc_zero_inv_sub_one hq₁, ENNReal.toReal_one]
    have hge1 : 1 ≤ weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) :=
      hdim1 ▸ holeDim_le_weightedSubshiftDim hq₀ hq₁ a b
    rw [hdim1, min_eq_left hge1]

/-- **Zero-dimension / zero-entropy equivalence for `a 0 = 0, b 0 = 1`**: for `1 < q₀, 1 < q₁` and
`a 0 = 0, b 0 = 1`, `holeDim q₀ q₁ a b = 0 ↔ holeEntropy a b = 0`. -/
theorem holeDim_eq_zero_iff_holeEntropy_eq_zero_of_zero_one {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) :
    holeDim q₀ q₁ a b = 0 ↔ holeEntropy a b = 0 := by
  rw [holeDim_eq_min_one_weightedSubshiftDim hq₀ hq₁ ha0 hb0,
    ← weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero hq₀ hq₁ a b]
  have hs0 := weightedSubshiftDim_nonneg (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁)
    (holeShift a b)
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases min_choice 1 (weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) with hm | hm <;>
    linarith

end Papers.arxiv_2509_04227
