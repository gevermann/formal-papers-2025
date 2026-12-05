module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Mondon, Huong Thi Trinh, Anne
   Ruiz-Gazen, Christine Thomas-Agnan, "ICS for complex data with application to outlier
   detection for density data", arXiv:2505.19403 (v1), https://arxiv.org/abs/2505.19403.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19403.BayesSpace
public import PaperLib.NumericalAnalysis.Approximation.BSplineRefinement.Basic
public import PaperLib.NumericalAnalysis.Approximation.CurrySchoenberg
public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Compositional Splines, ZB-Spline Bases, and CB-Spline Bases

Formalizes the compositional spline spaces `E = \mathcal{C}_d^{\Delta\gamma}(a,b)` and
`F = \mathcal{Z}_d^{\Delta\gamma}(a,b)` (`arXiv:2505.19403v1`, Section 3.2.1 and Appendix
"Reminder on compositional splines", `index.tex:875-889, 1943-1979`):

1. **B-spline subspace in `L^2(a, b)`**: Embeds active Cox–de Boor B-splines for a simple open
   `(d + 1)`-clamped knot sequence `k` (`bsplineL2`), proves linear independence via local
   polynomial evaluation on active spans (`linearIndependent_bsplineL2`), and constructs
   `bsplineBasis` of `splineSubspace` of dimension `numInteriorKnots d m + d + 1`.
2. **Curry–Schoenberg normalization and ZB-spline basis**: Proves unit integral on `[a, b]`,
   defines `zbSplineFun` (`M_j - M_{j+1}`), embeds into `zeroMeanL2 (lebesgueIoo a b)`
   (`zbSplineL2`), characterizes `zbSplineSubspace` (`mem_zbSplineSubspace_iff`), proves linear
   independence (`linearIndependent_zbSplineL2`), and builds `zbSplineBasis` of dimension
   `p = numInteriorKnots d m + d`.
3. **CB-spline basis in `BayesSpace (lebesgueIoo a b)`**: Defines `cbSplineFun` via
   `bayesClrInvFun`, proves `isBayesDensity_cbSplineFun` and `bayesClr_cbSplineFun`, builds
   `cbSplineElem`, `cbSplineSubspace`, `cbToZbIsometry`, `cbSplineBasis`, basis expansions
   `\label{eq-expan_B2}` and `\label{eq-expan_L2}` (`expansion_cbSpline`, `expansion_clr_zbSpline`,
   `repr_cbSpline_eq_repr_zbSpline`, `expansion_cbSpline_density`, `expansion_cbSpline_prod`), and
   `quadratic_compositionalSpline_witness`.

## Main declarations

- `Papers.arxiv_2505_19403.numInteriorKnots`, `zbDim`
- `Papers.arxiv_2505_19403.bsplineL2`, `splineSubspace`, `bsplineBasis`, `finrank_splineSubspace`
- `Papers.arxiv_2505_19403.currySchoenbergL2`, `zbSplineFun`, `zbSplineL2`, `zbSplineSubspace`,
  `zbSplineBasis`, `mem_zbSplineSubspace_iff`, `finrank_zbSplineSubspace`
- `Papers.arxiv_2505_19403.cbSplineFun`, `isBayesDensity_cbSplineFun`, `bayesClr_cbSplineFun`
- `Papers.arxiv_2505_19403.cbSplineElem`, `cbSplineSubspace`, `cbToZbIsometry`, `cbSplineBasis`,
  `finrank_cbSplineSubspace`, `repr_cbSpline_eq_repr_zbSpline`
- `Papers.arxiv_2505_19403.expansion_cbSpline`, `expansion_clr_zbSpline`,
  `expansion_cbSpline_density`, `expansion_cbSpline_prod`, `quadratic_compositionalSpline_witness`

## Source correspondence

- Spaces `E = \mathcal{C}_d^{\Delta\gamma}(a,b)` and `F = \mathcal{Z}_d^{\Delta\gamma}(a,b)`
  (`index.tex:875-889`): `numInteriorKnots`, `zbDim`, `cbSplineSubspace`, `zbSplineSubspace`,
  `cbToZbIsometry`, `finrank_cbSplineSubspace`, `finrank_zbSplineSubspace`.
- ZB-spline / CB-spline bases and `\label{eq-expan_B2}`, `\label{eq-expan_L2}`
  (`index.tex:1943-1979`): `zbSplineFun`, `zbSplineL2`, `zbSplineBasis`, `cbSplineFun`,
  `cbSplineElem`, `cbSplineBasis`, `expansion_cbSpline`, `expansion_clr_zbSpline`,
  `repr_cbSpline_eq_repr_zbSpline`, `expansion_cbSpline_density`, `expansion_cbSpline_prod`.

## Formalization Notes

None formalized here. (Note: `index.tex:1957-1960` writes `Z_1, \dots, Z_{k+d-1}` and
`\Delta\gamma = \{\gamma_1, \dots, \gamma_d\}` while immediately stating `p = k + d` and
`C = \{C_1, \dots, C_p\}` matching `index.tex:882-888`; this file uses the consistent count
`p = k + d`, where `k = numInteriorKnots d m = m - 2 * d - 2`.)
-/

public section

open MeasureTheory Finset
open scoped BigOperators RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2505_19403

/-! ### 0. Interior Knot Counts and Spline Dimensions -/

section DimensionCombinatorics

/-- Number of strictly interior knots `m - 2 * d - 2` in `(a, b)` for a simple open
`(d + 1)`-clamped knot sequence of degree `d` and last knot index `m`. -/
def numInteriorKnots (d m : ℕ) : ℕ := m - 2 * d - 2

/-- Definitional formula for `numInteriorKnots`. -/
theorem numInteriorKnots_def (d m : ℕ) : numInteriorKnots d m = m - 2 * d - 2 := (rfl)

/-- Dimension `BSpline.numBasis d m - 1` of the zero-integral ZB-spline and compositional CB-spline
subspaces for degree `d` and last knot index `m`. -/
def zbDim (d m : ℕ) : ℕ := BSpline.numBasis d m - 1

/-- Definitional formula for `zbDim`. -/
theorem zbDim_def (d m : ℕ) : zbDim d m = BSpline.numBasis d m - 1 := (rfl)

/-- For a simple open knot sequence, `BSpline.numBasis d m = numInteriorKnots d m + d + 1`. -/
theorem numBasis_eq_numInteriorKnots_add {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    BSpline.numBasis d m = numInteriorKnots d m + d + 1 := by
  have hm := hk.two_mul_le
  rw [BSpline.numBasis_def, numInteriorKnots_def]
  omega

/-- For a simple open knot sequence, the ZB-spline and CB-spline dimension equals
`numInteriorKnots d m + d`. -/
theorem zbDim_eq_numInteriorKnots_add {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    zbDim d m = numInteriorKnots d m + d := by
  have hm := hk.two_mul_le
  rw [zbDim_def, BSpline.numBasis_def, numInteriorKnots_def]
  omega

/-- Relation `zbDim d m + 1 = BSpline.numBasis d m` for a simple open knot sequence. -/
theorem zbDim_add_one {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    zbDim d m + 1 = BSpline.numBasis d m := by
  have hpos := hk.numBasis_pos
  rw [zbDim_def]
  omega

/-- Every indexed interior knot `k (d + 1 + i)` lies strictly inside `(a, b)`. -/
theorem interiorKnot_mem_Ioo {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (i : Fin (numInteriorKnots d m)) :
    k (d + 1 + i.val) ∈ Set.Ioo a b := by
  have hm := hk.two_mul_le
  have hi : i.val < m - 2 * d - 2 := by simpa [numInteriorKnots_def] using i.isLt
  have hlo : d < d + 1 + i.val := by omega
  have hhi : d + 1 + i.val < m - d - 1 := by omega
  rw [← hk.left_clamped le_rfl, ← hk.right_clamped le_rfl]
  refine ⟨hk.strictMonoOn ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ hlo,
    hk.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ hhi⟩

/-- The `numInteriorKnots d m` interior knots are strictly increasing on `(a, b)`. -/
theorem strictMono_interiorKnot {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    StrictMono (fun i : Fin (numInteriorKnots d m) ↦ k (d + 1 + i.val)) := by
  intro i j hij
  have hm := hk.two_mul_le
  have hi : i.val < m - 2 * d - 2 := by simpa [numInteriorKnots_def] using i.isLt
  have hj : j.val < m - 2 * d - 2 := by simpa [numInteriorKnots_def] using j.isLt
  exact hk.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by exact Nat.add_lt_add_left hij (d + 1))

/-- Characterization of knot indices `j` whose knot value `k j` lies strictly inside `(a, b)`. -/
theorem knot_mem_Ioo_iff {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : ℕ) :
    k j ∈ Set.Ioo a b ↔ d < j ∧ j < BSpline.numBasis d m := by
  have hm := hk.two_mul_le
  rw [BSpline.numBasis_def]
  constructor
  · rintro ⟨hja, hjb⟩
    refine ⟨?_, ?_⟩
    · by_contra hle
      rw [hk.left_clamped (not_lt.mp hle)] at hja
      exact lt_irrefl a hja
    · by_contra hle
      rw [hk.right_clamped (not_lt.mp hle)] at hjb
      exact lt_irrefl b hjb
  · rintro ⟨h1, h2⟩
    rw [← hk.left_clamped le_rfl, ← hk.right_clamped le_rfl]
    exact ⟨hk.strictMonoOn ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ h1,
      hk.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ h2⟩

end DimensionCombinatorics

/-! ### 1. B-Spline Subspace in `L^2(a, b)` -/

section BSplineL2Subspace

private lemma lp_coeFn_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hadd hsum
    rw [Finset.sum_insert hi, hadd, Pi.add_apply, hsum]

private lemma lp_coeFn_sum_smul {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]
    (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ((∑ i : ι, c i • f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i : ι, c i * (f i : α → ℝ) x := by
  have hfin : ∀ᵐ x ∂μ, ∀ i : ι, ((c i • f i : Lp ℝ 2 μ) : α → ℝ) x = c i * (f i : α → ℝ) x :=
    ae_all_iff.mpr fun i ↦ by
      filter_upwards [Lp.coeFn_smul (c i) (f i)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
  filter_upwards [lp_coeFn_sum Finset.univ (fun i ↦ c i • f i), hfin] with x hs hp
  rw [hs]
  exact Finset.sum_congr rfl fun i _ ↦ hp i

private lemma polynomial_eq_zero_of_ae_eq_zero_on_Ioo {a b : ℝ} (hab : a < b)
    (P : Polynomial ℝ) (hP : ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)), P.eval x = 0) :
    P = 0 := by
  by_contra hne
  have hsub : Set.Ioo a b ⊆ (P.roots.toFinset : Set ℝ) ∪ ({x | P.eval x ≠ 0} ∩ Set.Ioo a b) :=
    fun x hx ↦ by
      by_cases h0 : P.eval x = 0
      · exact Or.inl (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hne).mpr h0)))
      · exact Or.inr ⟨h0, hx⟩
  have hmeas_ne : MeasurableSet {x : ℝ | P.eval x ≠ 0} :=
    P.continuous.measurable (measurableSet_singleton 0).compl
  have hnull_ne : volume ({x : ℝ | P.eval x ≠ 0} ∩ Set.Ioo a b) = 0 := by
    rw [← Measure.restrict_apply hmeas_ne]
    exact ae_iff.mp hP
  have hnull_Ioo : volume (Set.Ioo a b) = 0 :=
    measure_mono_null hsub (measure_union_null
      (P.roots.toFinset.finite_toSet.measure_zero volume) hnull_ne)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull_Ioo
  linarith

/-- Every Cox–de Boor B-spline on a monotone knot sequence belongs to `L^2` over `(a, b)`. -/
theorem memLp_basis {k : ℕ → ℝ} (hk : Monotone k) (d j : ℕ) (a b : ℝ) :
    MemLp (BSpline.basis k d j) 2 (lebesgueIoo a b) := by
  refine MemLp.of_bound (BSpline.measurable_basis k d j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (BSpline.basis_nonneg hk d j x)]
  exact BSpline.basis_le_one hk d j x

/-- Embedding of the `j`-th active Cox–de Boor B-spline into `Lp ℝ 2 (lebesgueIoo a b)`. -/
noncomputable def bsplineL2 {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (BSpline.numBasis d m)) :
    Lp ℝ 2 (lebesgueIoo a b) :=
  (memLp_basis hk.monotone d j.val a b).toLp (BSpline.basis k d j.val)

/-- Definitional formula for `bsplineL2`. -/
theorem bsplineL2_def {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (BSpline.numBasis d m)) :
    bsplineL2 hk j = (memLp_basis hk.monotone d j.val a b).toLp (BSpline.basis k d j.val) :=
  (rfl)

/-- Pointwise a.e. evaluation of `bsplineL2 hk j` on `(a, b)`. -/
theorem bsplineL2_apply_ae {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (BSpline.numBasis d m)) :
    ∀ᵐ x ∂lebesgueIoo a b, (bsplineL2 hk j : ℝ → ℝ) x = BSpline.basis k d j.val x :=
  bsplineL2_def hk j ▸ MemLp.coeFn_toLp (memLp_basis hk.monotone d j.val a b)

/-- The finite-dimensional spline subspace `S_d^{\Delta\gamma}(a,b)` inside
`Lp ℝ 2 (lebesgueIoo a b)` spanned by the active Cox–de Boor B-splines. -/
noncomputable def splineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) : Submodule ℝ (Lp ℝ 2 (lebesgueIoo a b)) :=
  Submodule.span ℝ (Set.range (bsplineL2 hk))

/-- Definitional formula for `splineSubspace`. -/
theorem splineSubspace_def {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    splineSubspace hk = Submodule.span ℝ (Set.range (bsplineL2 hk)) := (rfl)

/-- Each B-spline `bsplineL2 hk j` belongs to `splineSubspace hk`. -/
theorem bsplineL2_mem_splineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (BSpline.numBasis d m)) :
    bsplineL2 hk j ∈ splineSubspace hk :=
  Submodule.subset_span (Set.mem_range_self j)

/-- Linear independence of the B-spline functions `(bsplineL2 hk)` in
`Lp ℝ 2 (lebesgueIoo a b)`. -/
theorem linearIndependent_bsplineL2 {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) : LinearIndependent ℝ (bsplineL2 hk) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hm := hk.two_mul_le
  have hi_lt : i.val < m - d - 1 := by simpa [BSpline.numBasis_def] using i.isLt
  have hae_sum : ∀ᵐ x ∂lebesgueIoo a b,
      ∑ j : Fin (BSpline.numBasis d m), c j * BSpline.basis k d j.val x = 0 := by
    have h0 : ((∑ j : Fin (BSpline.numBasis d m), c j • bsplineL2 hk j :
        Lp ℝ 2 (lebesgueIoo a b)) : ℝ → ℝ) =ᵐ[lebesgueIoo a b] 0 :=
      hc ▸ Lp.coeFn_zero ℝ 2 (lebesgueIoo a b)
    have hbas : ∀ᵐ x ∂lebesgueIoo a b, ∀ j : Fin (BSpline.numBasis d m),
        (bsplineL2 hk j : ℝ → ℝ) x = BSpline.basis k d j.val x :=
      ae_all_iff.mpr (bsplineL2_apply_ae hk)
    filter_upwards [h0, lp_coeFn_sum_smul c (bsplineL2 hk), hbas] with x hx0 hsum hb
    have hpt : ∑ j : Fin (BSpline.numBasis d m), c j * BSpline.basis k d j.val x =
        ∑ j : Fin (BSpline.numBasis d m), c j * (bsplineL2 hk j : ℝ → ℝ) x :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hb j]
    rw [hpt, ← hsum, hx0, Pi.zero_apply]
  let q : ℕ := max d i.val
  have hq_lo : d ≤ q := le_max_left d i.val
  have hq_hi : q < m - d - 1 := max_lt (by omega) hi_lt
  have hq_lt : k q < k (q + 1) :=
    hk.strictMonoOn ⟨hq_lo, by omega⟩ ⟨by omega, by omega⟩ (Nat.lt_succ_self q)
  have hsub_Ioo : Set.Ioo (k q) (k (q + 1)) ⊆ Set.Ioo a b := fun x hx ↦
    ⟨(hk.mem_Icc q).1.trans_lt hx.1, hx.2.trans_le (hk.mem_Icc (q + 1)).2⟩
  have hfree : ∀ r, k r ≤ k q ∨ k (q + 1) ≤ k r :=
    fun r ↦ (le_or_gt r q).imp (hk.monotone ·) (hk.monotone ·)
  let P : Polynomial ℝ := ∑ j : Fin (BSpline.numBasis d m),
    Polynomial.C (c j) * BSpline.basisPoly k (k q) (k (q + 1)) d j.val
  have hP_eval : ∀ x ∈ Set.Ioo (k q) (k (q + 1)),
      P.eval x = ∑ j : Fin (BSpline.numBasis d m), c j * BSpline.basis k d j.val x :=
    fun x hx ↦ by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [BSpline.basis_eq_eval_basisPoly hfree d j.val hx]
  have hP_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (k q) (k (q + 1)))), P.eval x = 0 := by
    have hae_q : ∀ᵐ x ∂(volume.restrict (Set.Ioo (k q) (k (q + 1)))),
        ∑ j : Fin (BSpline.numBasis d m), c j * BSpline.basis k d j.val x = 0 :=
      MeasureTheory.ae_mono (Measure.restrict_mono hsub_Ioo le_rfl)
        (lebesgueIoo_def a b ▸ hae_sum)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_q] with x hx hsum
    rw [hP_eval x hx, hsum]
  have hP0 : P = 0 := polynomial_eq_zero_of_ae_eq_zero_on_Ioo hq_lt P hP_ae
  have hli := Fintype.linearIndependent_iff.mp
    (BSpline.linearIndependent_basis_on_Ioo hk.monotone hq_lo hq_lt)
    (fun r : Fin (d + 1) ↦ c ⟨q - d + r.val, by rw [BSpline.numBasis_def]; omega⟩)
  have hzero_vec :
      ∑ r : Fin (d + 1), c ⟨q - d + r.val, by rw [BSpline.numBasis_def]; omega⟩ •
        (fun x : Set.Ioo (k q) (k (q + 1)) ↦ BSpline.basis k d (q - d + r.val) x.1) = 0 := by
    ext ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hbij : ∑ r : Fin (d + 1),
        c ⟨q - d + r.val, by rw [BSpline.numBasis_def]; omega⟩ *
          BSpline.basis k d (q - d + r.val) x =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (BSpline.numBasis d m) ↦
          j.val ∈ BSpline.activeSpanIndices d q), c j * BSpline.basis k d j.val x :=
      Finset.sum_bij
        (fun r _ ↦ ⟨q - d + r.val, by rw [BSpline.numBasis_def]; omega⟩)
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [BSpline.mem_activeSpanIndices]; have hr := r.isLt; dsimp only; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        (fun j hj ↦ by
          have hmem := (Finset.mem_filter.mp hj).2
          rw [BSpline.mem_activeSpanIndices] at hmem
          exact ⟨⟨j.val - (q - d), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, Finset.sum_filter_of_ne (fun j _ hne ↦
      BSpline.mem_activeSpanIndices_of_basis_ne_zero hk.monotone
        ⟨hx.1.le, hx.2⟩ (right_ne_zero_of_mul hne)), ← hP_eval x hx, hP0, Polynomial.eval_zero]
  simpa [show q - d + (i.val - (q - d)) = i.val by dsimp only [q]; omega] using
    hli hzero_vec ⟨i.val - (q - d), by dsimp only [q]; omega⟩

/-- B-spline basis of `splineSubspace hk` indexed by `Fin (BSpline.numBasis d m)`. -/
noncomputable def bsplineBasis {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    Module.Basis (Fin (BSpline.numBasis d m)) ℝ (splineSubspace hk) :=
  (Module.Basis.span (linearIndependent_bsplineL2 hk)).map
    (LinearEquiv.ofEq _ _ (splineSubspace_def hk).symm)

/-- Definitional formula for `bsplineBasis`. -/
theorem bsplineBasis_def {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    bsplineBasis hk = (Module.Basis.span (linearIndependent_bsplineL2 hk)).map
      (LinearEquiv.ofEq _ _ (splineSubspace_def hk).symm) := (rfl)

/-- Coercion of `bsplineBasis hk j` into `Lp ℝ 2 (lebesgueIoo a b)` equals `bsplineL2 hk j`. -/
@[simp, grind =]
theorem bsplineBasis_apply_coe {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (BSpline.numBasis d m)) :
    ((bsplineBasis hk j : splineSubspace hk) : Lp ℝ 2 (lebesgueIoo a b)) = bsplineL2 hk j := by
  rw [bsplineBasis_def, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]

/-- `splineSubspace hk` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    FiniteDimensional ℝ (splineSubspace hk) :=
  (bsplineBasis hk).finiteDimensional_of_finite

/-- `splineSubspace hk` is a complete Euclidean Hilbert subspace of `L^2(a, b)`. -/
instance instCompleteSpaceSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    CompleteSpace (splineSubspace hk) :=
  (Submodule.isClosed_of_finiteDimensional (splineSubspace hk)).completeSpace_coe

/-- Canonical Borel measurable structure on `splineSubspace hk`. -/
noncomputable instance instMeasurableSpaceSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    MeasurableSpace (splineSubspace hk) :=
  borel (splineSubspace hk)

/-- `splineSubspace hk` is a Borel space under its Hilbert norm topology. -/
instance instBorelSpaceSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    BorelSpace (splineSubspace hk) :=
  ⟨rfl⟩

/-- Dimension of `splineSubspace hk`: `BSpline.numBasis d m` (`= numInteriorKnots d m + d + 1`). -/
theorem finrank_splineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    Module.finrank ℝ (splineSubspace hk) = BSpline.numBasis d m := by
  rw [Module.finrank_eq_card_basis (bsplineBasis hk), Fintype.card_fin]

end BSplineL2Subspace

/-! ### 2. Curry–Schoenberg Normalization and ZB-Spline Basis -/

section ZBSplines

private lemma integral_lebesgueIoo_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x, f x ∂lebesgueIoo a b = ∫ x in a..b, f x := by
  rw [lebesgueIoo_def, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Every active Curry–Schoenberg B-spline integrates to `1` over `a..b`. -/
theorem integral_currySchoenberg_eq_one_of_isSimpleOpenKnot {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) {j : ℕ} (hj : j < BSpline.numBasis d m) :
    ∫ x in a..b, BSpline.currySchoenberg k d j x = 1 :=
  BSpline.integral_currySchoenberg_of_subset hk.monotone
    (hk.knot_lt_add_succ (by simpa [BSpline.numBasis_def] using hj))
    (hk.mem_Icc j).1 (hk.mem_Icc (j + d + 1)).2

/-- Every active Curry–Schoenberg B-spline integrates to `1` with respect to `lebesgueIoo a b`. -/
theorem integral_currySchoenberg_lebesgueIoo_eq_one {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) {j : ℕ} (hj : j < BSpline.numBasis d m) :
    ∫ x, BSpline.currySchoenberg k d j x ∂lebesgueIoo a b = 1 := by
  rw [integral_lebesgueIoo_eq_intervalIntegral hk.lt_endpoints.le]
  exact integral_currySchoenberg_eq_one_of_isSimpleOpenKnot hk hj

/-- Every Curry–Schoenberg B-spline on a monotone knot sequence belongs to `L^2(a, b)`. -/
theorem memLp_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k) (d j : ℕ) (a b : ℝ) :
    MemLp (BSpline.currySchoenberg k d j) 2 (lebesgueIoo a b) := by
  by_cases h : k (j + d + 1) = k j
  · have h0 : BSpline.currySchoenberg k d j = 0 := funext fun x ↦ BSpline.currySchoenberg_of_eq h x
    rw [h0]
    exact MemLp.zero
  · have hfun : BSpline.currySchoenberg k d j =
        (((d + 1 : ℕ) : ℝ) / (k (j + d + 1) - k j)) • BSpline.basis k d j :=
      funext (BSpline.currySchoenberg_of_ne h)
    rw [hfun]
    exact (memLp_basis hk d j a b).const_smul _

/-- Embedding of the `j`-th active Curry–Schoenberg B-spline into `Lp ℝ 2 (lebesgueIoo a b)`. -/
noncomputable def currySchoenbergL2 {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (BSpline.numBasis d m)) :
    Lp ℝ 2 (lebesgueIoo a b) :=
  (memLp_currySchoenberg hk.monotone d j.val a b).toLp (BSpline.currySchoenberg k d j.val)

/-- Definitional formula for `currySchoenbergL2`. -/
theorem currySchoenbergL2_def {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (BSpline.numBasis d m)) :
    currySchoenbergL2 hk j =
      (memLp_currySchoenberg hk.monotone d j.val a b).toLp (BSpline.currySchoenberg k d j.val) :=
  (rfl)

/-- Pointwise a.e. evaluation of `currySchoenbergL2 hk j` on `(a, b)`. -/
theorem currySchoenbergL2_apply_ae {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (BSpline.numBasis d m)) :
    ∀ᵐ x ∂lebesgueIoo a b,
      (currySchoenbergL2 hk j : ℝ → ℝ) x = BSpline.currySchoenberg k d j.val x :=
  currySchoenbergL2_def hk j ▸
    MemLp.coeFn_toLp (memLp_currySchoenberg hk.monotone d j.val a b)

/-- `currySchoenbergL2 hk j` is a positive scalar multiple of `bsplineL2 hk j`. -/
theorem currySchoenbergL2_eq_smul_bsplineL2 {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (BSpline.numBasis d m)) :
    currySchoenbergL2 hk j =
      (((d + 1 : ℕ) : ℝ) / (k (j.val + d + 1) - k j.val)) • bsplineL2 hk j := by
  have hj : j.val < m - d - 1 := by simpa [BSpline.numBasis_def] using j.isLt
  have hne : k (j.val + d + 1) ≠ k j.val := (hk.knot_lt_add_succ hj).ne'
  refine Lp.ext ?_
  filter_upwards [currySchoenbergL2_apply_ae hk j,
    Lp.coeFn_smul (((d + 1 : ℕ) : ℝ) / (k (j.val + d + 1) - k j.val)) (bsplineL2 hk j),
    bsplineL2_apply_ae hk j] with x hcs hsm hbas
  rw [hcs, hsm, Pi.smul_apply, smul_eq_mul, hbas, BSpline.currySchoenberg_of_ne hne]

/-- `bsplineL2 hk j` expressed as a positive scalar multiple of `currySchoenbergL2 hk j`. -/
theorem bsplineL2_eq_smul_currySchoenbergL2 {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (BSpline.numBasis d m)) :
    bsplineL2 hk j =
      ((k (j.val + d + 1) - k j.val) / ((d + 1 : ℕ) : ℝ)) • currySchoenbergL2 hk j := by
  have hj : j.val < m - d - 1 := by simpa [BSpline.numBasis_def] using j.isLt
  have hpos_den : 0 < k (j.val + d + 1) - k j.val := sub_pos.mpr (hk.knot_lt_add_succ hj)
  have hpos_num : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [currySchoenbergL2_eq_smul_bsplineL2 hk j, smul_smul]
  have hmul : ((k (j.val + d + 1) - k j.val) / ((d + 1 : ℕ) : ℝ)) *
      (((d + 1 : ℕ) : ℝ) / (k (j.val + d + 1) - k j.val)) = 1 := by
    field_simp [hpos_den.ne', hpos_num.ne']
  rw [hmul, one_smul]

/-- Every `currySchoenbergL2 hk j` lies in `splineSubspace hk`. -/
theorem currySchoenbergL2_mem_splineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (BSpline.numBasis d m)) :
    currySchoenbergL2 hk j ∈ splineSubspace hk := by
  rw [currySchoenbergL2_eq_smul_bsplineL2 hk j]
  exact Submodule.smul_mem _ _ (bsplineL2_mem_splineSubspace hk j)

/-- The integral of `currySchoenbergL2 hk j` under `lebesgueIoo a b` equals `1`. -/
theorem integral_currySchoenbergL2_eq_one {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (BSpline.numBasis d m)) :
    ∫ x, (currySchoenbergL2 hk j : ℝ → ℝ) x ∂lebesgueIoo a b = 1 := by
  rw [integral_congr_ae (currySchoenbergL2_apply_ae hk j)]
  exact integral_currySchoenberg_lebesgueIoo_eq_one hk j.isLt

/-- Linear independence of the Curry–Schoenberg B-splines `(currySchoenbergL2 hk)` in
`L^2(a, b)`. -/
theorem linearIndependent_currySchoenbergL2 {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    LinearIndependent ℝ (currySchoenbergL2 hk) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hcomb : ∑ i : Fin (BSpline.numBasis d m),
      (c i * (((d + 1 : ℕ) : ℝ) / (k (i.val + d + 1) - k i.val))) • bsplineL2 hk i = 0 := by
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [currySchoenbergL2_eq_smul_bsplineL2 hk i, smul_smul]
  have hzero := Fintype.linearIndependent_iff.mp (linearIndependent_bsplineL2 hk) _ hcomb j
  have hj : j.val < m - d - 1 := by simpa [BSpline.numBasis_def] using j.isLt
  have hpos : 0 < (((d + 1 : ℕ) : ℝ) / (k (j.val + d + 1) - k j.val)) :=
    div_pos (by positivity) (sub_pos.mpr (hk.knot_lt_add_succ hj))
  exact (mul_eq_zero.mp hzero).resolve_right hpos.ne'

/-- Pointwise **ZB-spline** function `Z_j(x) = M_j(x) - M_{j+1}(x)` formed as the difference of
adjacent Curry–Schoenberg normalized B-splines. -/
noncomputable def zbSplineFun (k : ℕ → ℝ) (d j : ℕ) (x : ℝ) : ℝ :=
  BSpline.currySchoenberg k d j x - BSpline.currySchoenberg k d (j + 1) x

/-- Definitional formula for `zbSplineFun`. -/
theorem zbSplineFun_def (k : ℕ → ℝ) (d j : ℕ) :
    zbSplineFun k d j = fun x ↦
      BSpline.currySchoenberg k d j x - BSpline.currySchoenberg k d (j + 1) x := (rfl)

/-- Pointwise evaluation of `zbSplineFun`. -/
@[simp, grind =]
theorem zbSplineFun_apply (k : ℕ → ℝ) (d j : ℕ) (x : ℝ) :
    zbSplineFun k d j x =
      BSpline.currySchoenberg k d j x - BSpline.currySchoenberg k d (j + 1) x := (rfl)

/-- Every `zbSplineFun k d j` is Borel measurable. -/
theorem measurable_zbSplineFun (k : ℕ → ℝ) (d j : ℕ) : Measurable (zbSplineFun k d j) :=
  (BSpline.measurable_currySchoenberg k d j).sub (BSpline.measurable_currySchoenberg k d (j + 1))

/-- Every `zbSplineFun k d j` on a monotone knot sequence belongs to `L^2(a, b)`. -/
theorem memLp_zbSplineFun {k : ℕ → ℝ} (hk : Monotone k) (d j : ℕ) (a b : ℝ) :
    MemLp (zbSplineFun k d j) 2 (lebesgueIoo a b) :=
  (memLp_currySchoenberg hk d j a b).sub (memLp_currySchoenberg hk d (j + 1) a b)

/-- Global uniform bound on any Curry–Schoenberg B-spline over a monotone knot sequence. -/
theorem exists_bound_currySchoenberg {k : ℕ → ℝ} (hk : Monotone k) (d j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |BSpline.currySchoenberg k d j x| ≤ C := by
  by_cases h : k (j + d + 1) = k j
  · exact ⟨0, le_rfl, fun x ↦ by rw [BSpline.currySchoenberg_of_eq h x, abs_zero]⟩
  · have hlt : k j < k (j + d + 1) := lt_of_le_of_ne (hk (by omega)) (Ne.symm h)
    let C : ℝ := ((d + 1 : ℕ) : ℝ) / (k (j + d + 1) - k j)
    have hC : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hlt).le
    refine ⟨C, hC, fun x ↦ ?_⟩
    rw [abs_of_nonneg (BSpline.currySchoenberg_nonneg hk d j x), BSpline.currySchoenberg_of_ne h]
    exact mul_le_of_le_one_right hC (BSpline.basis_le_one hk d j x)

/-- Global uniform bound on any ZB-spline function `zbSplineFun k d j`. -/
theorem exists_bound_zbSplineFun {k : ℕ → ℝ} (hk : Monotone k) (d j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |zbSplineFun k d j x| ≤ C := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_bound_currySchoenberg hk d j
  obtain ⟨C₂, hC₂, h₂⟩ := exists_bound_currySchoenberg hk d (j + 1)
  exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦
    (abs_sub _ _).trans (add_le_add (h₁ x) (h₂ x))⟩

/-- Every active ZB-spline `zbSplineFun k d j` (`j < zbDim d m`) integrates to `0` over `a..b`. -/
theorem integral_zbSplineFun_eq_zero {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) {j : ℕ} (hj : j < zbDim d m) :
    ∫ x in a..b, zbSplineFun k d j x = 0 := by
  have hj1 : j < BSpline.numBasis d m := lt_of_lt_of_le hj (by rw [zbDim_def]; omega)
  have hj2 : j + 1 < BSpline.numBasis d m := (zbDim_add_one hk) ▸ Nat.succ_lt_succ hj
  simp_rw [zbSplineFun_apply]
  rw [intervalIntegral.integral_sub (BSpline.intervalIntegrable_currySchoenberg hk.monotone d j a b)
      (BSpline.intervalIntegrable_currySchoenberg hk.monotone d (j + 1) a b),
    integral_currySchoenberg_eq_one_of_isSimpleOpenKnot hk hj1,
    integral_currySchoenberg_eq_one_of_isSimpleOpenKnot hk hj2, sub_self]

/-- Every active ZB-spline `zbSplineFun k d j` integrates to `0` under `lebesgueIoo a b`. -/
theorem integral_zbSplineFun_lebesgueIoo_eq_zero {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) {j : ℕ} (hj : j < zbDim d m) :
    ∫ x, zbSplineFun k d j x ∂lebesgueIoo a b = 0 := by
  rw [integral_lebesgueIoo_eq_intervalIntegral hk.lt_endpoints.le]
  exact integral_zbSplineFun_eq_zero hk hj

/-- The `j`-th **ZB-spline** embedded into `zeroMeanL2 (lebesgueIoo a b)`. -/
noncomputable def zbSplineL2 {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    zeroMeanL2 (lebesgueIoo a b) :=
  ⟨(memLp_zbSplineFun hk.monotone d j.val a b).toLp (zbSplineFun k d j.val), by
    rw [mem_zeroMeanL2_iff, integral_congr_ae
      (MemLp.coeFn_toLp (memLp_zbSplineFun hk.monotone d j.val a b))]
    exact integral_zbSplineFun_lebesgueIoo_eq_zero hk j.isLt⟩

/-- Coercion of `zbSplineL2 hk j` to `Lp ℝ 2 (lebesgueIoo a b)`. -/
theorem zbSplineL2_coe_eq_toLp {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    ((zbSplineL2 hk j : zeroMeanL2 (lebesgueIoo a b)) : Lp ℝ 2 (lebesgueIoo a b)) =
      (memLp_zbSplineFun hk.monotone d j.val a b).toLp (zbSplineFun k d j.val) := (rfl)

/-- Pointwise a.e. evaluation of `zbSplineL2 hk j` on `(a, b)`. -/
theorem zbSplineL2_apply_ae {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    ∀ᵐ x ∂lebesgueIoo a b,
      ((zbSplineL2 hk j : zeroMeanL2 (lebesgueIoo a b)) : ℝ → ℝ) x = zbSplineFun k d j.val x :=
  zbSplineL2_coe_eq_toLp hk j ▸
    MemLp.coeFn_toLp (memLp_zbSplineFun hk.monotone d j.val a b)

/-- Expression of `zbSplineL2 hk j` in `Lp ℝ 2 (lebesgueIoo a b)` as the difference of adjacent
Curry–Schoenberg B-splines. -/
theorem zbSplineL2_coe_eq_sub {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    ((zbSplineL2 hk j : zeroMeanL2 (lebesgueIoo a b)) : Lp ℝ 2 (lebesgueIoo a b)) =
      currySchoenbergL2 hk ⟨j.val, lt_of_lt_of_le j.isLt (by rw [zbDim_def]; omega)⟩ -
        currySchoenbergL2 hk ⟨j.val + 1, by
          rw [← zbDim_add_one hk]; exact Nat.succ_lt_succ j.isLt⟩ := by
  refine Lp.ext ?_
  let j0 : Fin (BSpline.numBasis d m) :=
    ⟨j.val, lt_of_lt_of_le j.isLt (by rw [zbDim_def]; omega)⟩
  let j1 : Fin (BSpline.numBasis d m) :=
    ⟨j.val + 1, by rw [← zbDim_add_one hk]; exact Nat.succ_lt_succ j.isLt⟩
  filter_upwards [zbSplineL2_apply_ae hk j,
    Lp.coeFn_sub (currySchoenbergL2 hk j0) (currySchoenbergL2 hk j1),
    currySchoenbergL2_apply_ae hk j0, currySchoenbergL2_apply_ae hk j1] with x hzb hsub h0 h1
  rw [hzb, hsub, Pi.sub_apply, h0, h1, zbSplineFun_apply]

/-- Every `zbSplineL2 hk j` belongs to `splineSubspace hk` when coerced to `Lp`. -/
theorem zbSplineL2_mem_splineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    ((zbSplineL2 hk j : zeroMeanL2 (lebesgueIoo a b)) : Lp ℝ 2 (lebesgueIoo a b)) ∈
      splineSubspace hk := by
  rw [zbSplineL2_coe_eq_sub]
  exact Submodule.sub_mem _ (currySchoenbergL2_mem_splineSubspace hk _)
    (currySchoenbergL2_mem_splineSubspace hk _)

/-- The ZB-spline subspace `\mathcal{Z}_d^{\Delta\gamma}(a,b)` inside
`zeroMeanL2 (lebesgueIoo a b)`. -/
noncomputable def zbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) : Submodule ℝ (zeroMeanL2 (lebesgueIoo a b)) :=
  Submodule.span ℝ (Set.range (zbSplineL2 hk))

/-- Definitional formula for `zbSplineSubspace`. -/
theorem zbSplineSubspace_def {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    zbSplineSubspace hk = Submodule.span ℝ (Set.range (zbSplineL2 hk)) := (rfl)

/-- Every `zbSplineL2 hk j` belongs to `zbSplineSubspace hk`. -/
theorem zbSplineL2_mem_zbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    zbSplineL2 hk j ∈ zbSplineSubspace hk :=
  Submodule.subset_span (Set.mem_range_self j)

private lemma sum_by_parts_spline {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (M : Fin (n + 1) → V) (α : Fin (n + 1) → ℝ) (hα : ∑ i : Fin (n + 1), α i = 0) :
    ∑ i : Fin (n + 1), α i • M i =
      ∑ j : Fin n, (∑ r : Fin (n + 1), if r.val < j.val + 1 then α r else 0) •
        (M j.castSucc - M j.succ) := by
  let s : ℕ → ℝ := fun k ↦ ∑ r : Fin (n + 1), if r.val < k then α r else 0
  have hs0 : s 0 = 0 := by simp [s]
  have hs_top : s (n + 1) = 0 := by
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hα
    split_ifs with h
    · rfl
    · exact absurd r.isLt h
  have hs_diff : ∀ i : Fin (n + 1), α i = s (i.val + 1) - s i.val := fun i ↦ by
    simp only [s, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hri
      have hne : r.val ≠ i.val := Fin.val_ne_of_ne hri
      by_cases hlt : r.val < i.val
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · have hlt' : ¬ r.val < i.val + 1 := by omega
        simp [hlt, hlt']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hL : ∑ i : Fin (n + 1), α i • M i =
      ∑ i : Fin (n + 1), s (i.val + 1) • M i - ∑ i : Fin (n + 1), s i.val • M i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hs_diff i, sub_smul]
  have h1 : ∑ i : Fin (n + 1), s (i.val + 1) • M i =
      ∑ j : Fin n, s (j.val + 1) • M j.castSucc := by
    rw [Fin.sum_univ_castSucc]
    simp [hs_top]
  have h2 : ∑ i : Fin (n + 1), s i.val • M i =
      ∑ j : Fin n, s (j.val + 1) • M j.succ := by
    rw [Fin.sum_univ_succ]
    simp [hs0]
  rw [hL, h1, h2, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  rfl

/-- Characterization of `zbSplineSubspace hk`: an element `u ∈ zeroMeanL2 (lebesgueIoo a b)`
belongs to `zbSplineSubspace hk` if and only if its underlying `L^2` function belongs to
`splineSubspace hk`. -/
theorem mem_zbSplineSubspace_iff {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (u : zeroMeanL2 (lebesgueIoo a b)) :
    (u : Lp ℝ 2 (lebesgueIoo a b)) ∈ splineSubspace hk ↔ u ∈ zbSplineSubspace hk := by
  constructor
  · intro hu
    have hspan : (u : Lp ℝ 2 (lebesgueIoo a b)) ∈
        Submodule.span ℝ (Set.range (bsplineL2 hk)) := hu
    rw [Submodule.mem_span_range_iff_exists_fun] at hspan
    obtain ⟨c, hc⟩ := hspan
    have hN : BSpline.numBasis d m = zbDim d m + 1 := (zbDim_add_one hk).symm
    let e : Fin (zbDim d m + 1) ≃ Fin (BSpline.numBasis d m) := (Fin.castOrderIso hN).symm.toEquiv
    let α : Fin (zbDim d m + 1) → ℝ := fun i ↦
      c (e i) * ((k ((e i).val + d + 1) - k (e i).val) / ((d + 1 : ℕ) : ℝ))
    let M : Fin (zbDim d m + 1) → Lp ℝ 2 (lebesgueIoo a b) := fun i ↦ currySchoenbergL2 hk (e i)
    have hu_eq : (u : Lp ℝ 2 (lebesgueIoo a b)) = ∑ i : Fin (zbDim d m + 1), α i • M i := by
      rw [← hc, ← Equiv.sum_comp e (fun i ↦ c i • bsplineL2 hk i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [α, M]
      rw [bsplineL2_eq_smul_currySchoenbergL2 hk (e i), smul_smul]
    have hsum_α : ∑ i : Fin (zbDim d m + 1), α i = 0 := by
      have hint_sum :
          ∫ x, (∑ i : Fin (zbDim d m + 1), α i • M i : Lp ℝ 2 (lebesgueIoo a b)) x
            ∂lebesgueIoo a b =
          ∑ i : Fin (zbDim d m + 1), α i := by
        rw [integral_congr_ae (lp_coeFn_sum_smul α M),
          MeasureTheory.integral_finsetSum _ fun i _ ↦
            ((Lp.memLp (M i)).integrable one_le_two).const_mul (α i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul, integral_currySchoenbergL2_eq_one hk (e i), mul_one]
      rw [← hu_eq, (mem_zeroMeanL2_iff).mp u.2] at hint_sum
      exact hint_sum.symm
    have hparts := sum_by_parts_spline M α hsum_α
    let β : Fin (zbDim d m) → ℝ := fun j ↦
      ∑ r : Fin (zbDim d m + 1), if r.val < j.val + 1 then α r else 0
    have hzb_eq : u = ∑ j : Fin (zbDim d m), β j • zbSplineL2 hk j := by
      refine Subtype.ext ?_
      rw [hu_eq, hparts, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [SetLike.val_smul, zbSplineL2_coe_eq_sub hk j]
      rfl
    rw [hzb_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (zbSplineL2_mem_zbSplineSubspace hk j)
  · intro hu
    rw [zbSplineSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨c, hc⟩ := hu
    rw [← hc]
    simp only [Submodule.coe_sum, SetLike.val_smul]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (zbSplineL2_mem_splineSubspace hk j)

/-- Linear independence of the ZB-spline functions `(zbSplineL2 hk)` in
`zeroMeanL2 (lebesgueIoo a b)`. -/
theorem linearIndependent_zbSplineL2 {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) : LinearIndependent ℝ (zbSplineL2 hk) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let n := zbDim d m
  have hN : BSpline.numBasis d m = n + 1 := (zbDim_add_one hk).symm
  let e : Fin (n + 1) ≃ Fin (BSpline.numBasis d m) := (Fin.castOrderIso hN).symm.toEquiv
  let M : Fin (n + 1) → Lp ℝ 2 (lebesgueIoo a b) := fun i ↦ currySchoenbergL2 hk (e i)
  have hM_li : LinearIndependent ℝ M :=
    (linearIndependent_currySchoenbergL2 hk).comp e e.injective
  let cL : Fin (n + 1) → ℝ := fun i ↦ if h : i.val < n then c ⟨i.val, h⟩ else 0
  let cR : Fin (n + 1) → ℝ := fun i ↦
    if _ : 0 < i.val then c ⟨i.val - 1, by have := i.isLt; omega⟩ else 0
  have hc_coe : (∑ j : Fin n, c j •
      ((zbSplineL2 hk j : zeroMeanL2 (lebesgueIoo a b)) : Lp ℝ 2 (lebesgueIoo a b))) = 0 := by
    have hc' := congrArg (fun v : zeroMeanL2 (lebesgueIoo a b) ↦ (v : Lp ℝ 2 (lebesgueIoo a b))) hc
    simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hc'
  have hdiff : ∀ j : Fin n,
      ((zbSplineL2 hk j : zeroMeanL2 (lebesgueIoo a b)) : Lp ℝ 2 (lebesgueIoo a b)) =
        M j.castSucc - M j.succ := fun j ↦ by
    dsimp only [M, e]
    rw [zbSplineL2_coe_eq_sub hk j]
    congr 2
  have hA : ∑ j : Fin n, c j • M j.castSucc = ∑ i : Fin (n + 1), cL i • M i := by
    rw [Fin.sum_univ_castSucc]
    have hlast : cL (Fin.last n) = 0 := by simp [cL]
    rw [hlast, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : cL j.castSucc = c j := by simp [cL, j.isLt]
    rw [hj]
  have hB : ∑ j : Fin n, c j • M j.succ = ∑ i : Fin (n + 1), cR i • M i := by
    rw [Fin.sum_univ_succ]
    have hzero : cR 0 = 0 := by simp [cR]
    rw [hzero, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : cR j.succ = c j := by simp [cR]
    rw [hj]
  have hcomb : ∑ i : Fin (n + 1), (cL i - cR i) • M i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hA, ← hB, ← Finset.sum_sub_distrib,
      ← smul_sub, ← hdiff, hc_coe]
  have hγ := Fintype.linearIndependent_iff.mp hM_li (fun i ↦ cL i - cR i) hcomb
  have hcL_zero : ∀ r : ℕ, (hr : r < n) → c ⟨r, hr⟩ = 0 := by
    intro r hr
    induction r with
    | zero =>
      have h0 := hγ ⟨0, Nat.zero_lt_succ n⟩
      have hcR0 : cR ⟨0, Nat.zero_lt_succ n⟩ = 0 := by simp [cR]
      have hcL0 : cL ⟨0, Nat.zero_lt_succ n⟩ = c ⟨0, hr⟩ := by simp [cL, hr]
      linarith
    | succ r ih =>
      have hsr := hγ (Fin.succ ⟨r, Nat.lt_of_succ_lt hr⟩)
      have hcR1 : cR (Fin.succ ⟨r, Nat.lt_of_succ_lt hr⟩) = c ⟨r, Nat.lt_of_succ_lt hr⟩ := by
        dsimp only [cR, Fin.val_succ]
        split_ifs <;> first | rfl | omega
      have hcL1 : cL (Fin.succ ⟨r, Nat.lt_of_succ_lt hr⟩) = c ⟨r + 1, hr⟩ := by simp [cL, hr]
      have hprev := ih (Nat.lt_of_succ_lt hr)
      linarith
  intro j
  exact hcL_zero j.val j.isLt

/-- ZB-spline basis of `zbSplineSubspace hk` indexed by `Fin (zbDim d m)`. -/
noncomputable def zbSplineBasis {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    Module.Basis (Fin (zbDim d m)) ℝ (zbSplineSubspace hk) :=
  (Module.Basis.span (linearIndependent_zbSplineL2 hk)).map
    (LinearEquiv.ofEq _ _ (zbSplineSubspace_def hk).symm)

/-- Definitional formula for `zbSplineBasis`. -/
theorem zbSplineBasis_def {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    zbSplineBasis hk = (Module.Basis.span (linearIndependent_zbSplineL2 hk)).map
      (LinearEquiv.ofEq _ _ (zbSplineSubspace_def hk).symm) := (rfl)

/-- Coercion of `zbSplineBasis hk j` into `zeroMeanL2 (lebesgueIoo a b)` equals
`zbSplineL2 hk j`. -/
@[simp, grind =]
theorem zbSplineBasis_apply_coe {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    ((zbSplineBasis hk j : zbSplineSubspace hk) : zeroMeanL2 (lebesgueIoo a b)) =
      zbSplineL2 hk j := by
  rw [zbSplineBasis_def, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]

/-- `zbSplineSubspace hk` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalZbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    FiniteDimensional ℝ (zbSplineSubspace hk) :=
  (zbSplineBasis hk).finiteDimensional_of_finite

/-- `zbSplineSubspace hk` is closed in `zeroMeanL2 (lebesgueIoo a b)`. -/
theorem isClosed_zbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    IsClosed (zbSplineSubspace hk : Set (zeroMeanL2 (lebesgueIoo a b))) :=
  Submodule.isClosed_of_finiteDimensional (zbSplineSubspace hk)

/-- `zbSplineSubspace hk` is a complete Hilbert subspace. -/
instance instCompleteSpaceZbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    CompleteSpace (zbSplineSubspace hk) :=
  (isClosed_zbSplineSubspace hk).completeSpace_coe

/-- Canonical Borel measurable structure on `zbSplineSubspace hk`. -/
noncomputable instance instMeasurableSpaceZbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    MeasurableSpace (zbSplineSubspace hk) :=
  borel (zbSplineSubspace hk)

/-- `zbSplineSubspace hk` is a Borel space under its Hilbert norm topology. -/
instance instBorelSpaceZbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    BorelSpace (zbSplineSubspace hk) :=
  ⟨rfl⟩

/-- Dimension of `zbSplineSubspace hk` in terms of `zbDim d m`. -/
theorem finrank_zbSplineSubspace_eq_zbDim {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    Module.finrank ℝ (zbSplineSubspace hk) = zbDim d m := by
  rw [Module.finrank_eq_card_basis (zbSplineBasis hk), Fintype.card_fin]

/-- Dimension of `zbSplineSubspace hk`: `p = numInteriorKnots d m + d`. -/
theorem finrank_zbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    Module.finrank ℝ (zbSplineSubspace hk) = numInteriorKnots d m + d := by
  rw [finrank_zbSplineSubspace_eq_zbDim hk, zbDim_eq_numInteriorKnots_add hk]

end ZBSplines

/-! ### 3. CB-Spline Subspace in `BayesSpace` and Basis Expansions -/

section CBSplines

/-- Pointwise **CB-spline** density function `C_j(t) = \mathrm{clr}^{-1}(Z_j)(t)` on `(a, b)`
obtained by applying `bayesClrInvFun` to `zbSplineFun k d j`. -/
noncomputable def cbSplineFun (k : ℕ → ℝ) (d : ℕ) (a b : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  bayesClrInvFun (lebesgueIoo a b) (zbSplineFun k d j) t

/-- Definitional formula for `cbSplineFun`. -/
theorem cbSplineFun_def (k : ℕ → ℝ) (d : ℕ) (a b : ℝ) (j : ℕ) :
    cbSplineFun k d a b j = bayesClrInvFun (lebesgueIoo a b) (zbSplineFun k d j) := (rfl)

/-- Pointwise evaluation of `cbSplineFun`. -/
@[simp, grind =]
theorem cbSplineFun_apply (k : ℕ → ℝ) (d : ℕ) (a b : ℝ) (j : ℕ) (t : ℝ) :
    cbSplineFun k d a b j t = bayesClrInvFun (lebesgueIoo a b) (zbSplineFun k d j) t := (rfl)

private lemma integrable_exp_of_measurable_bounded {u : ℝ → ℝ} {a b : ℝ}
    (hm : Measurable u) (hb : ∃ C : ℝ, ∀ t : ℝ, |u t| ≤ C) :
    Integrable (fun t ↦ Real.exp (u t)) (lebesgueIoo a b) := by
  obtain ⟨C, hC⟩ := hb
  refine (MemLp.of_bound (p := 1)
    (Real.continuous_exp.measurable.comp hm).aestronglyMeasurable (Real.exp C)
    (Filter.Eventually.of_forall fun t ↦ ?_)).integrable le_rfl
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((abs_le.mp (hC t)).2)

private lemma bayesClrInvFun_ae_spec {a b : ℝ} (hab : a < b)
    (v : zeroMeanL2 (lebesgueIoo a b)) {u : ℝ → ℝ}
    (hae : ((v : zeroMeanL2 (lebesgueIoo a b)) : Lp ℝ 2 (lebesgueIoo a b)) =ᵐ[lebesgueIoo a b] u)
    (hint : Integrable (fun t ↦ Real.exp (u t)) (lebesgueIoo a b)) :
    IsBayesDensity (lebesgueIoo a b) (bayesClrInvFun (lebesgueIoo a b) u) ∧
      bayesClr (lebesgueIoo a b) (bayesClrInvFun (lebesgueIoo a b) u) = v := by
  have hne : NeZero (lebesgueIoo a b) := neZero_lebesgueIoo hab
  have hexp_ae : (fun t ↦ Real.exp (u t)) =ᵐ[lebesgueIoo a b]
      fun t ↦ Real.exp ((v : Lp ℝ 2 (lebesgueIoo a b)) t) := by
    filter_upwards [hae] with t ht; rw [ht]
  have hv_int : Integrable (fun t ↦ Real.exp ((v : Lp ℝ 2 (lebesgueIoo a b)) t))
      (lebesgueIoo a b) := hint.congr hexp_ae
  have hbd_v := isBayesDensity_bayesClrInvFun (lebesgueIoo a b) v hv_int
  have hint_eq : ∫ s, Real.exp (u s) ∂lebesgueIoo a b =
      ∫ s, Real.exp ((v : Lp ℝ 2 (lebesgueIoo a b)) s) ∂lebesgueIoo a b :=
    integral_congr_ae hexp_ae
  have hfun_ae : bayesClrInvFun (lebesgueIoo a b) u =ᵐ[lebesgueIoo a b]
      bayesClrInvFun (lebesgueIoo a b) (v : Lp ℝ 2 (lebesgueIoo a b)) := by
    filter_upwards [hexp_ae] with t ht
    rw [bayesClrInvFun_apply, bayesClrInvFun_apply, ht, hint_eq]
  have hbd : IsBayesDensity (lebesgueIoo a b) (bayesClrInvFun (lebesgueIoo a b) u) := by
    rw [isBayesDensity_iff]
    exact ⟨hbd_v.hasSquareLogIntegrable.congr_ae hfun_ae.symm,
      (integral_congr_ae hfun_ae).trans hbd_v.integral_eq_one⟩
  refine ⟨hbd, ?_⟩
  have heq : bayesClr (lebesgueIoo a b) (bayesClrInvFun (lebesgueIoo a b) u) =
      bayesClr (lebesgueIoo a b)
        (bayesClrInvFun (lebesgueIoo a b) (v : Lp ℝ 2 (lebesgueIoo a b))) :=
    (bayesClr_eq_iff (lebesgueIoo a b) hbd.hasSquareLogIntegrable
      hbd_v.hasSquareLogIntegrable).mpr ⟨1, one_pos, by
        filter_upwards [hfun_ae] with t ht; rw [ht, one_mul]⟩
  rw [heq, bayesClr_bayesClrInvFun (lebesgueIoo a b) v hv_int]

/-- For every `j`, `exp ∘ zbSplineFun k d j` is integrable with respect to `lebesgueIoo a b`. -/
theorem integrable_exp_zbSplineFun {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : ℕ) :
    Integrable (fun t ↦ Real.exp (zbSplineFun k d j t)) (lebesgueIoo a b) :=
  integrable_exp_of_measurable_bounded (measurable_zbSplineFun k d j)
    (let ⟨C, _, hC⟩ := exists_bound_zbSplineFun hk.monotone d j; ⟨C, hC⟩)

/-- Every CB-spline function `cbSplineFun k d a b j.val` is a Bayes probability density with
respect to `lebesgueIoo a b`. -/
theorem isBayesDensity_cbSplineFun {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    IsBayesDensity (lebesgueIoo a b) (cbSplineFun k d a b j.val) :=
  (bayesClrInvFun_ae_spec hk.lt_endpoints (zbSplineL2 hk j)
    (zbSplineL2_apply_ae hk j) (integrable_exp_zbSplineFun hk j.val)).1

/-- The `clr` transform of `cbSplineFun k d a b j.val` equals the ZB-spline `zbSplineL2 hk j`. -/
theorem bayesClr_cbSplineFun {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    bayesClr (lebesgueIoo a b) (cbSplineFun k d a b j.val) = zbSplineL2 hk j :=
  (bayesClrInvFun_ae_spec hk.lt_endpoints (zbSplineL2 hk j)
    (zbSplineL2_apply_ae hk j) (integrable_exp_zbSplineFun hk j.val)).2

/-- The `j`-th **CB-spline** basis element in `BayesSpace (lebesgueIoo a b)`, defined as the
inverse `clr` image of `zbSplineL2 hk j`. -/
noncomputable def cbSplineElem {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    BayesSpace (lebesgueIoo a b) :=
  (bayesClrIsometry (lebesgueIoo a b)).symm (zbSplineL2 hk j)

/-- Definitional formula for `cbSplineElem`. -/
theorem cbSplineElem_def {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    cbSplineElem hk j = (bayesClrIsometry (lebesgueIoo a b)).symm (zbSplineL2 hk j) := (rfl)

/-- Applying `bayesClrIsometry` to `cbSplineElem hk j` recovers `zbSplineL2 hk j`. -/
theorem bayesClrIsometry_cbSplineElem {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    bayesClrIsometry (lebesgueIoo a b) (cbSplineElem hk j) = zbSplineL2 hk j := by
  rw [cbSplineElem_def]
  exact (bayesClrIsometry (lebesgueIoo a b)).apply_symm_apply _

/-- Applying `bayesClrEquiv` to `cbSplineElem hk j` recovers `zbSplineL2 hk j`. -/
@[simp, grind =]
theorem bayesClrEquiv_cbSplineElem {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    bayesClrEquiv (lebesgueIoo a b) (cbSplineElem hk j) = zbSplineL2 hk j := by
  rw [← bayesClrIsometry_apply]
  exact bayesClrIsometry_cbSplineElem hk j

/-- `cbSplineElem hk j` is represented in `BayesSpace` by the explicit Bayes density
`cbSplineFun k d a b j.val`. -/
theorem cbSplineElem_eq_mk {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    cbSplineElem hk j =
      BayesSpace.mk (cbSplineFun k d a b j.val)
        (isBayesDensity_cbSplineFun hk j).hasSquareLogIntegrable := by
  apply (bayesClrIsometry (lebesgueIoo a b)).injective
  rw [bayesClrIsometry_cbSplineElem, bayesClrIsometry_apply, bayesClrEquiv_mk,
    bayesClr_cbSplineFun hk j]

/-- The compositional spline subspace `\mathcal{C}_d^{\Delta\gamma}(a,b)` inside
`BayesSpace (lebesgueIoo a b)` spanned by the CB-splines. -/
noncomputable def cbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) : Submodule ℝ (BayesSpace (lebesgueIoo a b)) :=
  Submodule.span ℝ (Set.range (cbSplineElem hk))

/-- Definitional formula for `cbSplineSubspace`. -/
theorem cbSplineSubspace_def {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    cbSplineSubspace hk = Submodule.span ℝ (Set.range (cbSplineElem hk)) := (rfl)

/-- Every `cbSplineElem hk j` belongs to `cbSplineSubspace hk`. -/
theorem cbSplineElem_mem_cbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    cbSplineElem hk j ∈ cbSplineSubspace hk :=
  Submodule.subset_span (Set.mem_range_self j)

/-- `bayesClrIsometry (lebesgueIoo a b)` maps `cbSplineSubspace hk` onto `zbSplineSubspace hk`. -/
theorem map_cbSplineSubspace_eq_zbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    (cbSplineSubspace hk).map (bayesClrIsometry (lebesgueIoo a b)).toLinearMap =
      zbSplineSubspace hk := by
  rw [cbSplineSubspace_def, zbSplineSubspace_def, Submodule.map_span, ← Set.range_comp]
  congr 1
  ext x
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, (bayesClrIsometry_cbSplineElem hk j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, bayesClrIsometry_cbSplineElem hk j⟩

/-- An element `f ∈ BayesSpace (lebesgueIoo a b)` lies in `cbSplineSubspace hk` if and only if
`bayesClrIsometry (lebesgueIoo a b) f` lies in `zbSplineSubspace hk`. -/
theorem mem_cbSplineSubspace_iff {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (f : BayesSpace (lebesgueIoo a b)) :
    f ∈ cbSplineSubspace hk ↔ bayesClrIsometry (lebesgueIoo a b) f ∈ zbSplineSubspace hk := by
  rw [← map_cbSplineSubspace_eq_zbSplineSubspace hk, Submodule.mem_map]
  constructor
  · exact fun hf ↦ ⟨f, hf, rfl⟩
  · rintro ⟨g, hg, hfg⟩
    rwa [← (bayesClrIsometry (lebesgueIoo a b)).injective hfg]

/-- Characterization of `cbSplineSubspace hk` via membership of `clr f` in `splineSubspace hk`. -/
theorem mem_cbSplineSubspace_iff_splineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (f : BayesSpace (lebesgueIoo a b)) :
    f ∈ cbSplineSubspace hk ↔
      ((bayesClrIsometry (lebesgueIoo a b) f : zeroMeanL2 (lebesgueIoo a b)) :
        Lp ℝ 2 (lebesgueIoo a b)) ∈ splineSubspace hk := by
  rw [mem_cbSplineSubspace_iff hk f, mem_zbSplineSubspace_iff hk]

/-- Restricted linear isometric equivalence `\mathrm{clr}|_E : \mathcal{C}_d^{\Delta\gamma}(a,b)`
`\simeq \mathcal{Z}_d^{\Delta\gamma}(a,b)`. -/
noncomputable def cbToZbIsometry {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    cbSplineSubspace hk ≃ₗᵢ[ℝ] zbSplineSubspace hk where
  toFun f := ⟨bayesClrIsometry (lebesgueIoo a b) f.1,
    (mem_cbSplineSubspace_iff hk f.1).mp f.2⟩
  invFun u := ⟨(bayesClrIsometry (lebesgueIoo a b)).symm u.1,
    (mem_cbSplineSubspace_iff hk _).mpr (by
      rw [(bayesClrIsometry (lebesgueIoo a b)).apply_symm_apply]
      exact u.2)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv f := Subtype.ext ((bayesClrIsometry (lebesgueIoo a b)).symm_apply_apply f.1)
  right_inv u := Subtype.ext ((bayesClrIsometry (lebesgueIoo a b)).apply_symm_apply u.1)
  norm_map' f := (bayesClrIsometry (lebesgueIoo a b)).norm_map f.1

/-- Coercion of `cbToZbIsometry hk f` into `zeroMeanL2 (lebesgueIoo a b)`. -/
@[simp, grind =]
theorem cbToZbIsometry_apply_coe {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (f : cbSplineSubspace hk) :
    ((cbToZbIsometry hk f : zbSplineSubspace hk) : zeroMeanL2 (lebesgueIoo a b)) =
      bayesClrIsometry (lebesgueIoo a b) f.1 := (rfl)

/-- Coercion of `(cbToZbIsometry hk).symm u` into `BayesSpace (lebesgueIoo a b)`. -/
@[simp, grind =]
theorem cbToZbIsometry_symm_apply_coe {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (u : zbSplineSubspace hk) :
    (((cbToZbIsometry hk).symm u : cbSplineSubspace hk) : BayesSpace (lebesgueIoo a b)) =
      (bayesClrIsometry (lebesgueIoo a b)).symm u.1 := (rfl)

/-- Linear independence of the CB-spline elements `(cbSplineElem hk)` in `BayesSpace`. -/
theorem linearIndependent_cbSplineElem {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) : LinearIndependent ℝ (cbSplineElem hk) := by
  let e : zeroMeanL2 (lebesgueIoo a b) ≃ₗ[ℝ] BayesSpace (lebesgueIoo a b) :=
    (bayesClrIsometry (lebesgueIoo a b)).symm.toLinearEquiv
  change LinearIndependent ℝ (e ∘ zbSplineL2 hk)
  exact (e.toLinearMap.linearIndependent_iff e.ker).mpr (linearIndependent_zbSplineL2 hk)

/-- CB-spline basis of `cbSplineSubspace hk` indexed by `Fin (zbDim d m)`, obtained by
transporting `zbSplineBasis hk` via `(cbToZbIsometry hk).symm`. -/
noncomputable def cbSplineBasis {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    Module.Basis (Fin (zbDim d m)) ℝ (cbSplineSubspace hk) :=
  (zbSplineBasis hk).map (cbToZbIsometry hk).symm.toLinearEquiv

/-- Definitional formula for `cbSplineBasis`. -/
theorem cbSplineBasis_def {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    cbSplineBasis hk = (zbSplineBasis hk).map (cbToZbIsometry hk).symm.toLinearEquiv := (rfl)

/-- Coercion of `cbSplineBasis hk j` into `BayesSpace (lebesgueIoo a b)` equals
`cbSplineElem hk j`. -/
@[simp, grind =]
theorem cbSplineBasis_apply_coe {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j : Fin (zbDim d m)) :
    ((cbSplineBasis hk j : cbSplineSubspace hk) : BayesSpace (lebesgueIoo a b)) =
      cbSplineElem hk j := by
  rw [cbSplineBasis_def, Module.Basis.map_apply]
  change (((cbToZbIsometry hk).symm (zbSplineBasis hk j) : cbSplineSubspace hk) :
    BayesSpace (lebesgueIoo a b)) = cbSplineElem hk j
  rw [cbToZbIsometry_symm_apply_coe, zbSplineBasis_apply_coe, cbSplineElem_def]

/-- `cbSplineSubspace hk` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalCbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    FiniteDimensional ℝ (cbSplineSubspace hk) :=
  (cbSplineBasis hk).finiteDimensional_of_finite

/-- `cbSplineSubspace hk` is closed in `BayesSpace (lebesgueIoo a b)`. -/
theorem isClosed_cbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    IsClosed (cbSplineSubspace hk : Set (BayesSpace (lebesgueIoo a b))) :=
  Submodule.isClosed_of_finiteDimensional (cbSplineSubspace hk)

/-- `cbSplineSubspace hk` is a complete Euclidean Hilbert subspace of
`BayesSpace (lebesgueIoo a b)`. -/
instance instCompleteSpaceCbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    CompleteSpace (cbSplineSubspace hk) :=
  (isClosed_cbSplineSubspace hk).completeSpace_coe

/-- Dimension of `cbSplineSubspace hk` in terms of `zbDim d m`. -/
theorem finrank_cbSplineSubspace_eq_zbDim {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    Module.finrank ℝ (cbSplineSubspace hk) = zbDim d m := by
  rw [Module.finrank_eq_card_basis (cbSplineBasis hk), Fintype.card_fin]

/-- Dimension of `cbSplineSubspace hk`: `p = numInteriorKnots d m + d`. -/
theorem finrank_cbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    Module.finrank ℝ (cbSplineSubspace hk) = numInteriorKnots d m + d := by
  rw [finrank_cbSplineSubspace_eq_zbDim hk, zbDim_eq_numInteriorKnots_add hk]

/-- Coordinate equality `[f]_{C_j} = [\mathrm{clr}\, f]_{Z_j}` between the CB-spline basis and
the ZB-spline basis. -/
theorem repr_cbSpline_eq_repr_zbSpline {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (f : cbSplineSubspace hk) (j : Fin (zbDim d m)) :
    (cbSplineBasis hk).repr f j = (zbSplineBasis hk).repr (cbToZbIsometry hk f) j := by
  rw [cbSplineBasis_def, Module.Basis.map_repr]
  rfl

/-- CB-spline basis expansion of `f ∈ \mathcal{C}_d^{\Delta\gamma}(a,b)` in
`BayesSpace (lebesgueIoo a b)`. -/
theorem expansion_cbSpline {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (f : cbSplineSubspace hk) :
    (f : BayesSpace (lebesgueIoo a b)) =
      ∑ j : Fin (zbDim d m), (cbSplineBasis hk).repr f j • cbSplineElem hk j := by
  have hrep : f = ∑ j : Fin (zbDim d m), (cbSplineBasis hk).repr f j • cbSplineBasis hk j :=
    ((cbSplineBasis hk).sum_repr f).symm
  have hcoe := congrArg (fun x : cbSplineSubspace hk ↦ (x : BayesSpace (lebesgueIoo a b))) hrep
  simpa only [Submodule.coe_sum, SetLike.val_smul, cbSplineBasis_apply_coe] using hcoe

/-- ZB-spline basis expansion of `clr f` in `zeroMeanL2 (lebesgueIoo a b)` sharing the exact
CB-spline coordinates `[f]_{C_j}`. -/
theorem expansion_clr_zbSpline {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (f : cbSplineSubspace hk) :
    bayesClrIsometry (lebesgueIoo a b) (f : BayesSpace (lebesgueIoo a b)) =
      ∑ j : Fin (zbDim d m), (cbSplineBasis hk).repr f j • zbSplineL2 hk j := by
  have h := congrArg (bayesClrIsometry (lebesgueIoo a b)) (expansion_cbSpline hk f)
  simpa only [map_sum, map_smul, bayesClrIsometry_cbSplineElem] using h

/-- Pointwise a.e. ZB-spline expansion of `clr f` over `(a, b)`. -/
theorem expansion_clr_ae_zbSpline {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (f : cbSplineSubspace hk) :
    ∀ᵐ t ∂lebesgueIoo a b,
      ((bayesClrIsometry (lebesgueIoo a b) (f : BayesSpace (lebesgueIoo a b)) :
        zeroMeanL2 (lebesgueIoo a b)) : Lp ℝ 2 (lebesgueIoo a b)) t =
      ∑ j : Fin (zbDim d m), (cbSplineBasis hk).repr f j * zbSplineFun k d j.val t := by
  have h := congrArg (fun u : zeroMeanL2 (lebesgueIoo a b) ↦ (u : Lp ℝ 2 (lebesgueIoo a b)))
    (expansion_clr_zbSpline hk f)
  simp only [Submodule.coe_sum, SetLike.val_smul] at h
  have hzb : ∀ᵐ t ∂lebesgueIoo a b, ∀ j : Fin (zbDim d m),
      ((zbSplineL2 hk j : zeroMeanL2 (lebesgueIoo a b)) : ℝ → ℝ) t = zbSplineFun k d j.val t :=
    ae_all_iff.mpr (zbSplineL2_apply_ae hk)
  filter_upwards [lp_coeFn_sum_smul ((cbSplineBasis hk).repr f) (fun j ↦
      (zbSplineL2 hk j : Lp ℝ 2 (lebesgueIoo a b))), hzb] with t hs hp
  rw [h, hs]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hp j]

private lemma hasSquareLogIntegrable_and_bayesClr_prod {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (c : Fin (zbDim d m) → ℝ) :
    ∀ s : Finset (Fin (zbDim d m)),
      HasSquareLogIntegrable (lebesgueIoo a b)
          (fun t ↦ ∏ j ∈ s, cbSplineFun k d a b j.val t ^ c j) ∧
        bayesClr (lebesgueIoo a b)
            (fun t ↦ ∏ j ∈ s, cbSplineFun k d a b j.val t ^ c j) =
          ∑ j ∈ s, c j • zbSplineL2 hk j := by
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa only [Finset.prod_empty] using hasSquareLogIntegrable_one (lebesgueIoo a b),
      by simpa only [Finset.prod_empty, Finset.sum_empty] using bayesClr_one (lebesgueIoo a b)⟩
  | @insert j s hj ih =>
    obtain ⟨ih_mem, ih_clr⟩ := ih
    have hj_mem : HasSquareLogIntegrable (lebesgueIoo a b)
        (fun t ↦ cbSplineFun k d a b j.val t ^ c j) :=
      (isBayesDensity_cbSplineFun hk j).hasSquareLogIntegrable.rpow (c j)
    have hprod_eq : (fun t ↦ ∏ i ∈ insert j s, cbSplineFun k d a b i.val t ^ c i) =
        fun t ↦ (cbSplineFun k d a b j.val t ^ c j) *
          (∏ i ∈ s, cbSplineFun k d a b i.val t ^ c i) := by
      ext t; exact Finset.prod_insert hj
    refine ⟨hprod_eq ▸ hj_mem.mul ih_mem, ?_⟩
    rw [hprod_eq, bayesClr_mul (lebesgueIoo a b) hj_mem ih_mem,
      bayesClr_rpow (lebesgueIoo a b)
        (isBayesDensity_cbSplineFun hk j).hasSquareLogIntegrable (c j),
      bayesClr_cbSplineFun hk j, ih_clr, Finset.sum_insert hj]

/-- Explicit normalized Bayes density representative of `f ∈ \mathcal{C}_d^{\Delta\gamma}(a,b)`
given by applying `bayesClrInvFun` to the ZB-spline linear combination. -/
theorem expansion_cbSpline_density {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (f : cbSplineSubspace hk) :
    let u : ℝ → ℝ := fun t ↦
      ∑ j : Fin (zbDim d m), (cbSplineBasis hk).repr f j * zbSplineFun k d j.val t
    let g : ℝ → ℝ := bayesClrInvFun (lebesgueIoo a b) u
    IsBayesDensity (lebesgueIoo a b) g ∧
      (∀ hg : HasSquareLogIntegrable (lebesgueIoo a b) g,
        (f : BayesSpace (lebesgueIoo a b)) = BayesSpace.mk g hg) := by
  intro u g
  have hu_meas : Measurable u :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_zbSplineFun k d j.val).const_mul _
  have hu_bound : ∃ C : ℝ, ∀ t : ℝ, |u t| ≤ C := by
    choose C _ hC using fun j : Fin (zbDim d m) ↦ exists_bound_zbSplineFun hk.monotone d j.val
    refine ⟨∑ j : Fin (zbDim d m), |(cbSplineBasis hk).repr f j| * C j, fun t ↦ ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC j t) (abs_nonneg _)
  have hexp_int : Integrable (fun t ↦ Real.exp (u t)) (lebesgueIoo a b) :=
    integrable_exp_of_measurable_bounded hu_meas hu_bound
  obtain ⟨hbd, hclr⟩ := bayesClrInvFun_ae_spec hk.lt_endpoints
    (bayesClrIsometry (lebesgueIoo a b) (f : BayesSpace (lebesgueIoo a b)))
    (expansion_clr_ae_zbSpline hk f) hexp_int
  refine ⟨hbd, fun hg ↦ ?_⟩
  apply (bayesClrIsometry (lebesgueIoo a b)).injective
  rw [bayesClrIsometry_apply (lebesgueIoo a b) (BayesSpace.mk g hg), bayesClrEquiv_mk]
  exact hclr.symm

/-- Pointwise powering-perturbation product expansion of `f ∈ \mathcal{C}_d^{\Delta\gamma}(a,b)`
as `\prod_{j} C_j(t)^{[f]_{C_j}}` in `BayesSpace (lebesgueIoo a b)`. -/
theorem expansion_cbSpline_prod {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (f : cbSplineSubspace hk) :
    let g : ℝ → ℝ := fun t ↦
      ∏ j : Fin (zbDim d m), cbSplineFun k d a b j.val t ^ (cbSplineBasis hk).repr f j
    HasSquareLogIntegrable (lebesgueIoo a b) g ∧
      (∀ hg : HasSquareLogIntegrable (lebesgueIoo a b) g,
        (f : BayesSpace (lebesgueIoo a b)) = BayesSpace.mk g hg) := by
  intro g
  obtain ⟨hmem, hclr⟩ := hasSquareLogIntegrable_and_bayesClr_prod hk
    ((cbSplineBasis hk).repr f) Finset.univ
  refine ⟨hmem, fun hg ↦ ?_⟩
  apply (bayesClrIsometry (lebesgueIoo a b)).injective
  rw [bayesClrIsometry_apply (lebesgueIoo a b) (BayesSpace.mk g hg), bayesClrEquiv_mk,
    hclr, expansion_clr_zbSpline hk f]

/-- Concrete non-vacuity witness: quadratic (`d = 2`) clamped uniform splines on `[0, 1]` with one
interior knot at `1 / 2` yield a 4-dimensional B-spline space and 3-dimensional ZB-spline and
CB-spline subspaces. -/
theorem quadratic_compositionalSpline_witness :
    let k : ℕ → ℝ := BSpline.clampedUniformKnot 3 2 0 1
    ∃ hk : BSpline.IsSimpleOpenKnot k 2 7 0 1,
      numInteriorKnots 2 7 = 1 ∧
      BSpline.numBasis 2 7 = 4 ∧
      zbDim 2 7 = 3 ∧
      k 3 = 1 / 2 ∧
      Module.finrank ℝ (splineSubspace hk) = 4 ∧
      Module.finrank ℝ (zbSplineSubspace hk) = 3 ∧
      Module.finrank ℝ (cbSplineSubspace hk) = 3 := by
  intro k
  obtain ⟨hk, _, _, _, _, _, _, _, _, _⟩ := BSpline.exists_quadratic_dyadic_refinement_witness
  have hk3 : k 3 = 1 / 2 := by
    dsimp only [k]; rw [BSpline.clampedUniformKnot_def]; norm_num
  refine ⟨hk, by decide, by decide, by decide, hk3, ?_, ?_, ?_⟩
  · simpa [BSpline.numBasis_def] using finrank_splineSubspace hk
  · simpa [numInteriorKnots_def] using finrank_zbSplineSubspace hk
  · simpa [numInteriorKnots_def] using finrank_cbSplineSubspace hk

end CBSplines

end Papers.arxiv_2505_19403

