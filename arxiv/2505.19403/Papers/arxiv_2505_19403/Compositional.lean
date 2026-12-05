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

public import Papers.arxiv_2505_19403.Coordinates
public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.Statistics.Multivariate.CompositionalSimplex
public import PaperLib.LinearAlgebra.IntegralLattice.RootLatticeDecomp

/-!
# ICS for Compositional Data on the Aitchison Simplex

Formalizes Section 2.4.1 ("ICS for compositional data") of
`arXiv:2505.19403v1` (`index.tex:737-787`):

1. **Aitchison simplex carrier and Hilbert space structure** (`index.tex:741-743`):
   `AitchisonSimplex n` wrapping `Convexity.openSimplex (Fin n)`, equipped for `[NeZero n]`
   (in particular `n = p + 1`) with Aitchison perturbation (`+`, `0`, `-`, via
   `Statistics.simplexPerturb`), Aitchison powering (`•`, via `Statistics.simplexPower`), the
   Aitchison inner product (`⟪x, y⟫ = ∑ i, clr x i * clr y i`) and squared distance
   (`‖x - y‖ ^ 2 = Statistics.aitchisonDistSq x.1 y.1`), complete Euclidean Hilbert space
   instances, Borel measurable structure, and the linear isometric equivalence
   `simplexClrIso p : AitchisonSimplex (p + 1) ≃ₗᵢ[ℝ] EuclideanSpace.zeroSumHyperplane (p + 1)`
   of dimension `p`.
2. **CLR and ILR equivalence via `cor_isometry_covw`** (`index.tex:744-749`): recovering the
   centered log-ratio and isometric log-ratio ICS equivalences (`ics_aitchison_iff_clr`,
   `ics_aitchison_iff_ilr`).
3. **ALR basis `B_j` and Gram matrix** (`index.tex:751-765`): constructing the `alr_j` basis
   `alrBasis i₀` for any reference index `i₀ : Fin (p + 1)`, identifying its coordinate map with
   `alrCoord i₀`, and proving `basisGram (alrBasis i₀) = aitchisonGramMatrix p`, where
   `aitchisonGramMatrix p = 1 - (p + 1)⁻¹ • 1_p 1_pᵀ`.
4. **Truncated CLR representation and ALR-based ICS equivalence** (`index.tex:766-787`): defining
   `clrTruncated i₀ x` (dropping the `i₀`-th coordinate of `clr x`), proving
   `(aitchisonGramMatrix p).toEuclideanLin (alrCoord i₀ x) = clrTruncated i₀ x`, and deducing
   `sec_icscoda_alr_equiv` from Assertion (3) of `cor_coord` (`Coordinates.lean`), together with
   concrete 2-dimensional ALR and ICS witnesses on `AitchisonSimplex 3`
   (`fin3_aitchison_alr_witness`, `fin3_aitchison_ics_witness`).

## Main declarations

- `Papers.arxiv_2505_19403.AitchisonSimplex`
- `Papers.arxiv_2505_19403.simplexClrVec`
- `Papers.arxiv_2505_19403.simplexClrInvVec`
- `Papers.arxiv_2505_19403.simplexClrEquiv`
- `Papers.arxiv_2505_19403.simplexClrIso`
- `Papers.arxiv_2505_19403.finrank_aitchisonSimplex`
- `Papers.arxiv_2505_19403.weightedCovOp_aitchison_clr`
- `Papers.arxiv_2505_19403.ics_aitchison_iff_clr`
- `Papers.arxiv_2505_19403.weightedCovOp_aitchison_ilr`
- `Papers.arxiv_2505_19403.ics_aitchison_iff_ilr`
- `Papers.arxiv_2505_19403.alrBasisElem`
- `Papers.arxiv_2505_19403.alrCoord`
- `Papers.arxiv_2505_19403.alrEquiv`
- `Papers.arxiv_2505_19403.alrBasis`
- `Papers.arxiv_2505_19403.aitchisonGramMatrix`
- `Papers.arxiv_2505_19403.basisGram_alrBasis_eq`
- `Papers.arxiv_2505_19403.clrTruncated`
- `Papers.arxiv_2505_19403.aitchisonGramMatrix_mulVec_alrCoord`
- `Papers.arxiv_2505_19403.sec_icscoda_alr_equiv`
- `Papers.arxiv_2505_19403.sec_icscoda_alr_equiv_matrix`
- `Papers.arxiv_2505_19403.fin3_aitchison_alr_witness`
- `Papers.arxiv_2505_19403.fin3_aitchison_ics_witness`

## Source correspondence

- Aitchison simplex `(\mathcal{S}^{p+1}, \oplus, \odot, \langle\cdot,\cdot\rangle)` and
  `ruiz-gazen_detecting_2023` §5.1–5.2 equivalences (`index.tex:741-749`):
  `AitchisonSimplex`, `simplexClrVec`, `simplexClrInvVec`, `simplexClrIso`,
  `aitchison_norm_sub_sq_eq_aitchisonDistSq`, `finrank_aitchisonSimplex`,
  `ics_aitchison_iff_clr`, `ics_aitchison_iff_ilr`.
- ALR basis `B_j` and Gram matrix `G_{B_j}` (`index.tex:751-765`):
  `alrBasisElem`, `alrCoord`, `alrBasis_linearIndependent`, `alrBasis`, `repr_alrBasis_eq_alrCoord`,
  `aitchisonGramMatrix`, `basisGram_alrBasis_eq`.
- Truncated CLR and ALR-based ICS equivalence (`index.tex:766-787`):
  `clrTruncated`, `aitchisonGramMatrix_mulVec_alrCoord`, `sec_icscoda_alr_equiv`,
  `sec_icscoda_alr_equiv_matrix`.

## Formalization Notes

None formalized here. (Note: `index.tex:754` writes `1 ≤ j ≤ p` for the ALR reference index,
whereas any of the `p + 1` coordinates may serve as the denominator; this file covers all
`i₀ : Fin (p + 1)`.)
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace InnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2505_19403

/-! ### 1. Aitchison Simplex Carrier and Hilbert Structure (`index.tex:741-743`) -/

section AitchisonSimplexCarrier

/-- The `n`-part Aitchison simplex `S^n = {q : Fin n → ℝ | ∀ i, 0 < q i ∧ ∑ i, q i = 1}`,
wrapping the canonical open probability simplex `Convexity.openSimplex (Fin n)`. -/
@[expose] def AitchisonSimplex (n : ℕ) : Type :=
  {q : Fin n → ℝ // q ∈ Convexity.openSimplex (Fin n)}

theorem AitchisonSimplex_def (n : ℕ) :
    AitchisonSimplex n = {q : Fin n → ℝ // q ∈ Convexity.openSimplex (Fin n)} := (rfl)

@[ext]
theorem AitchisonSimplex.ext {n : ℕ} {x y : AitchisonSimplex n} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

theorem AitchisonSimplex.pos {n : ℕ} (x : AitchisonSimplex n) (i : Fin n) : 0 < x.1 i :=
  (Convexity.mem_openSimplex_iff.mp x.2).1 i

theorem AitchisonSimplex.sum_eq_one {n : ℕ} (x : AitchisonSimplex n) : ∑ i : Fin n, x.1 i = 1 :=
  (Convexity.mem_openSimplex_iff.mp x.2).2

/-- The centered log-ratio (`clr`) map from `AitchisonSimplex n` into the Euclidean zero-sum
hyperplane `EuclideanSpace.zeroSumHyperplane n`. -/
noncomputable def simplexClrVec {n : ℕ} (x : AitchisonSimplex n) :
    EuclideanSpace.zeroSumHyperplane n :=
  ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (Convexity.centeredLogRatio x.1), by
    have : Nonempty (Fin n) := Convexity.nonempty_of_mem_openSimplex x.2
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
    simpa using Convexity.sum_centeredLogRatio x.1⟩

theorem simplexClrVec_def {n : ℕ} (x : AitchisonSimplex n) :
    (simplexClrVec x : EuclideanSpace ℝ (Fin n)) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (Convexity.centeredLogRatio x.1) := (rfl)

@[simp, grind =]
theorem simplexClrVec_apply {n : ℕ} (x : AitchisonSimplex n) (i : Fin n) :
    (simplexClrVec x : EuclideanSpace ℝ (Fin n)) i = Convexity.centeredLogRatio x.1 i := (rfl)

private lemma coe_zeroSumHyperplane_mem_convexity {n : ℕ}
    (u : EuclideanSpace.zeroSumHyperplane n) :
    EuclideanSpace.equiv (Fin n) ℝ (u : EuclideanSpace ℝ (Fin n)) ∈
      Convexity.zeroSumHyperplane (Fin n) := by
  rw [Convexity.mem_zeroSumHyperplane]
  simpa using (EuclideanSpace.mem_zeroSumHyperplane_iff (u : EuclideanSpace ℝ (Fin n))).mp u.2

/-- Inverse `clr` map sending `u ∈ EuclideanSpace.zeroSumHyperplane n` back to
`AitchisonSimplex n` via `Finset.univ.softmax` (`Convexity.centeredLogRatioEquiv`). -/
noncomputable def simplexClrInvVec {n : ℕ} [NeZero n]
    (u : EuclideanSpace.zeroSumHyperplane n) : AitchisonSimplex n :=
  let s : Convexity.zeroSumHyperplane (Fin n) :=
    ⟨EuclideanSpace.equiv (Fin n) ℝ (u : EuclideanSpace ℝ (Fin n)),
      coe_zeroSumHyperplane_mem_convexity u⟩
  let q := (Convexity.centeredLogRatioEquiv (Fin n)).symm s
  ⟨q.1, q.2⟩

theorem simplexClrInvVec_val {n : ℕ} [NeZero n] (u : EuclideanSpace.zeroSumHyperplane n) :
    (simplexClrInvVec u).1 =
      Finset.univ.softmax (EuclideanSpace.equiv (Fin n) ℝ (u : EuclideanSpace ℝ (Fin n))) := (rfl)

@[simp, grind =]
theorem simplexClrInvVec_apply {n : ℕ} [NeZero n] (u : EuclideanSpace.zeroSumHyperplane n)
    (i : Fin n) :
    (simplexClrInvVec u).1 i =
      Finset.univ.softmax (EuclideanSpace.equiv (Fin n) ℝ (u : EuclideanSpace ℝ (Fin n))) i := (rfl)

@[simp]
theorem simplexClrInvVec_simplexClrVec {n : ℕ} [NeZero n] (x : AitchisonSimplex n) :
    simplexClrInvVec (simplexClrVec x) = x := by
  apply AitchisonSimplex.ext
  rw [simplexClrInvVec_val]
  have hclr : EuclideanSpace.equiv (Fin n) ℝ
      (simplexClrVec x : EuclideanSpace ℝ (Fin n)) = Convexity.centeredLogRatio x.1 := by
    ext i
    simp
  rw [hclr]
  exact Convexity.softmax_centeredLogRatio_of_mem_openSimplex x.2

@[simp]
theorem simplexClrVec_simplexClrInvVec {n : ℕ} [NeZero n]
    (u : EuclideanSpace.zeroSumHyperplane n) :
    simplexClrVec (simplexClrInvVec u) = u := by
  apply Subtype.ext
  ext i
  rw [simplexClrVec_apply, simplexClrInvVec_val,
    Convexity.centeredLogRatio_softmax_of_mem_zeroSumHyperplane
      (coe_zeroSumHyperplane_mem_convexity u)]
  rfl

theorem simplexClrVec_injective {n : ℕ} [NeZero n] :
    Function.Injective (simplexClrVec (n := n)) := by
  intro x y h
  have := congrArg simplexClrInvVec h
  simpa using this

section VectorSpaceOps

variable {n : ℕ} [NeZero n]

/-- Neutral uniform composition `(n⁻¹ , ..., n⁻¹)` in `AitchisonSimplex n`. -/
noncomputable instance instZeroAitchisonSimplex : Zero (AitchisonSimplex n) where
  zero := ⟨fun _ ↦ (n : ℝ)⁻¹, by
    simpa [Fintype.card_fin] using Convexity.uniform_mem_openSimplex (ι := Fin n)⟩

/-- Inhabited instance on `AitchisonSimplex n` pointing to the uniform barycenter `0`. -/
noncomputable instance instInhabitedAitchisonSimplex : Inhabited (AitchisonSimplex n) := ⟨0⟩

@[simp, grind =]
theorem aitchison_zero_val (i : Fin n) :
    ((0 : AitchisonSimplex n).1 i) = (n : ℝ)⁻¹ := (rfl)

/-- Aitchison perturbation `x ⊕ y` as addition on `AitchisonSimplex n`. -/
noncomputable instance instAddAitchisonSimplex : Add (AitchisonSimplex n) where
  add x y := ⟨Statistics.simplexPerturb x.1 y.1,
    Statistics.mem_openSimplex_simplexPerturb x.pos y.pos⟩

@[simp, grind =]
theorem aitchison_add_val (x y : AitchisonSimplex n) :
    (x + y).1 = Statistics.simplexPerturb x.1 y.1 := (rfl)

/-- Aitchison inverse `⊖ x = (-1) ⊙ x` as negation on `AitchisonSimplex n`. -/
noncomputable instance instNegAitchisonSimplex : Neg (AitchisonSimplex n) where
  neg x := ⟨Statistics.simplexPower (-1) x.1,
    Statistics.mem_openSimplex_simplexPower (-1) x.pos⟩

@[simp, grind =]
theorem aitchison_neg_val (x : AitchisonSimplex n) :
    (-x).1 = Statistics.simplexPower (-1) x.1 := (rfl)

/-- Aitchison difference `x ⊖ y = x ⊕ (⊖ y)` as subtraction on `AitchisonSimplex n`. -/
noncomputable instance instSubAitchisonSimplex : Sub (AitchisonSimplex n) where
  sub x y := ⟨Statistics.simplexPerturb x.1 (Statistics.simplexPower (-1) y.1),
    Statistics.mem_openSimplex_simplexPerturb x.pos
      (fun i ↦ (Convexity.mem_openSimplex_iff.mp
        (Statistics.mem_openSimplex_simplexPower (-1) y.pos)).1 i)⟩

@[simp, grind =]
theorem aitchison_sub_val (x y : AitchisonSimplex n) :
    (x - y).1 = Statistics.simplexPerturb x.1 (Statistics.simplexPower (-1) y.1) := (rfl)

/-- Aitchison powering `r ⊙ x` as real scalar multiplication on `AitchisonSimplex n`. -/
noncomputable instance instSMulRealAitchisonSimplex : SMul ℝ (AitchisonSimplex n) where
  smul r x := ⟨Statistics.simplexPower r x.1,
    Statistics.mem_openSimplex_simplexPower r x.pos⟩

@[simp, grind =]
theorem aitchison_smul_val (r : ℝ) (x : AitchisonSimplex n) :
    (r • x).1 = Statistics.simplexPower r x.1 := (rfl)

@[simp]
theorem simplexClrVec_zero : simplexClrVec (0 : AitchisonSimplex n) = 0 := by
  apply Subtype.ext
  ext i
  rw [simplexClrVec_apply]
  have h0 : (0 : AitchisonSimplex n).1 = fun _ : Fin n ↦ (Fintype.card (Fin n) : ℝ)⁻¹ := by
    ext k
    simp [Fintype.card_fin]
  rw [h0, Convexity.centeredLogRatio_uniform]
  simp

@[simp]
theorem simplexClrVec_add (x y : AitchisonSimplex n) :
    simplexClrVec (x + y) = simplexClrVec x + simplexClrVec y := by
  apply Subtype.ext
  ext i
  simp only [simplexClrVec_apply, aitchison_add_val, Submodule.coe_add, PiLp.add_apply,
    Statistics.centeredLogRatio_simplexPerturb x.pos y.pos]

@[simp]
theorem simplexClrVec_neg (x : AitchisonSimplex n) :
    simplexClrVec (-x) = -simplexClrVec x := by
  apply Subtype.ext
  ext i
  simp only [simplexClrVec_apply, aitchison_neg_val, Submodule.coe_neg, PiLp.neg_apply,
    Statistics.centeredLogRatio_simplexPower (-1) x.pos]
  ring

@[simp]
theorem simplexClrVec_smul (r : ℝ) (x : AitchisonSimplex n) :
    simplexClrVec (r • x) = r • simplexClrVec x := by
  apply Subtype.ext
  ext i
  simp only [simplexClrVec_apply, aitchison_smul_val, SetLike.val_smul, PiLp.smul_apply,
    smul_eq_mul, Statistics.centeredLogRatio_simplexPower r x.pos]

@[simp]
theorem simplexClrVec_sub (x y : AitchisonSimplex n) :
    simplexClrVec (x - y) = simplexClrVec x - simplexClrVec y := by
  apply Subtype.ext
  ext i
  have hneg : ∀ k, 0 < Statistics.simplexPower (-1) y.1 k := fun k ↦
    (Convexity.mem_openSimplex_iff.mp (Statistics.mem_openSimplex_simplexPower (-1) y.pos)).1 k
  simp only [simplexClrVec_apply, aitchison_sub_val, Submodule.coe_sub, PiLp.sub_apply,
    Statistics.centeredLogRatio_simplexPerturb x.pos hneg,
    Statistics.centeredLogRatio_simplexPower (-1) y.pos]
  ring

/-- Additive commutative group structure on `AitchisonSimplex n` under perturbation. -/
noncomputable instance instAddCommGroupAitchisonSimplex : AddCommGroup (AitchisonSimplex n) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := simplexClrVec_injective (by simp [add_assoc])
  zero_add a := simplexClrVec_injective (by simp)
  add_zero a := simplexClrVec_injective (by simp)
  neg_add_cancel a := simplexClrVec_injective (by simp)
  add_comm a b := simplexClrVec_injective (by simp [add_comm])
  sub_eq_add_neg a b := by
    apply AitchisonSimplex.ext
    rfl

/-- Real vector space structure on `AitchisonSimplex n` under perturbation and powering. -/
noncomputable instance instModuleRealAitchisonSimplex : Module ℝ (AitchisonSimplex n) where
  one_smul a := simplexClrVec_injective (by simp)
  mul_smul r s a := simplexClrVec_injective (by simp [mul_smul])
  smul_zero r := simplexClrVec_injective (by simp)
  smul_add r a b := simplexClrVec_injective (by simp [smul_add])
  add_smul r s a := simplexClrVec_injective (by simp [add_smul])
  zero_smul a := simplexClrVec_injective (by simp)

/-- Real inner-product core on `AitchisonSimplex n` with
`⟪x, y⟫ = ∑ i, centeredLogRatio x.1 i * centeredLogRatio y.1 i`. -/
@[instance_reducible]
noncomputable def aitchisonCore : InnerProductSpace.Core ℝ (AitchisonSimplex n) where
  inner x y := ∑ i : Fin n, Convexity.centeredLogRatio x.1 i * Convexity.centeredLogRatio y.1 i
  conj_inner_symm x y := by
    simp only [conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  definite x hx := by
    apply simplexClrVec_injective
    apply Subtype.ext
    ext i
    have hsum : ∑ j : Fin n, (Convexity.centeredLogRatio x.1 j) ^ 2 = 0 := by
      simpa only [sq] using hx
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (mem_univ i)
    rw [simplexClrVec_apply, sq_eq_zero_iff.mp h0]
    simp
  add_left x y z := by
    simp only [aitchison_add_val,
      Statistics.centeredLogRatio_simplexPerturb x.pos y.pos, add_mul, Finset.sum_add_distrib]
  smul_left x y r := by
    simp only [aitchison_smul_val, starRingEnd_apply, star_trivial,
      Statistics.centeredLogRatio_simplexPower r x.pos, mul_assoc, Finset.mul_sum]

/-- Normed additive commutative group structure on `AitchisonSimplex n` induced by
`aitchisonCore`. -/
noncomputable instance instNormedAddCommGroupAitchisonSimplex :
    NormedAddCommGroup (AitchisonSimplex n) :=
  aitchisonCore.toNormedAddCommGroup

/-- Real inner product space structure on `AitchisonSimplex n` with
`⟪x, y⟫_ℝ = ∑ i, centeredLogRatio x.1 i * centeredLogRatio y.1 i`. -/
noncomputable instance instInnerProductSpaceAitchisonSimplex :
    InnerProductSpace ℝ (AitchisonSimplex n) where
  inner x y := ∑ i : Fin n, Convexity.centeredLogRatio x.1 i * Convexity.centeredLogRatio y.1 i
  norm_smul_le r x := by
    change √(∑ i : Fin n, Convexity.centeredLogRatio (r • x).1 i *
        Convexity.centeredLogRatio (r • x).1 i) ≤
      ‖r‖ * √(∑ i : Fin n, Convexity.centeredLogRatio x.1 i * Convexity.centeredLogRatio x.1 i)
    have hmul : ∑ i : Fin n, Convexity.centeredLogRatio (r • x).1 i *
        Convexity.centeredLogRatio (r • x).1 i =
        r ^ 2 * ∑ i : Fin n, Convexity.centeredLogRatio x.1 i *
          Convexity.centeredLogRatio x.1 i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [aitchison_smul_val, Statistics.centeredLogRatio_simplexPower r x.pos]
      ring
    rw [hmul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  norm_sq_eq_re_inner x := by
    change (√(∑ i : Fin n, Convexity.centeredLogRatio x.1 i *
        Convexity.centeredLogRatio x.1 i)) ^ 2 =
      RCLike.re (∑ i : Fin n, Convexity.centeredLogRatio x.1 i * Convexity.centeredLogRatio x.1 i)
    rw [RCLike.re_to_real, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)]
  conj_inner_symm x y := by
    simp only [conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  add_left x y z := by
    simp only [aitchison_add_val,
      Statistics.centeredLogRatio_simplexPerturb x.pos y.pos, add_mul, Finset.sum_add_distrib]
  smul_left x y r := by
    simp only [aitchison_smul_val, starRingEnd_apply, star_trivial,
      Statistics.centeredLogRatio_simplexPower r x.pos, mul_assoc, Finset.mul_sum]

theorem aitchison_inner_def (x y : AitchisonSimplex n) :
    ⟪x, y⟫_ℝ = ∑ i : Fin n, Convexity.centeredLogRatio x.1 i * Convexity.centeredLogRatio y.1 i :=
  (rfl)

theorem aitchison_inner_eq_clr (x y : AitchisonSimplex n) :
    ⟪x, y⟫_ℝ = ⟪simplexClrVec x, simplexClrVec y⟫_ℝ := by
  rw [aitchison_inner_def, Submodule.coe_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

theorem aitchison_norm_sq_eq (x : AitchisonSimplex n) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (Convexity.centeredLogRatio x.1 i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, aitchison_inner_def]
  exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

/-- Squared norm difference in `AitchisonSimplex n` equals `Statistics.aitchisonDistSq`. -/
theorem aitchison_norm_sub_sq_eq_aitchisonDistSq (x y : AitchisonSimplex n) :
    ‖x - y‖ ^ 2 = Statistics.aitchisonDistSq x.1 y.1 := by
  rw [aitchison_norm_sq_eq, Statistics.aitchisonDistSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : Convexity.centeredLogRatio (x - y).1 i =
      Convexity.centeredLogRatio x.1 i - Convexity.centeredLogRatio y.1 i := by
    have h := congrArg (fun z : EuclideanSpace.zeroSumHyperplane n ↦
      (z : EuclideanSpace ℝ (Fin n)) i) (simplexClrVec_sub x y)
    simpa only [simplexClrVec_apply, Submodule.coe_sub, PiLp.sub_apply] using h
  rw [hsub]

/-- Linear equivalence `AitchisonSimplex n ≃ₗ[ℝ] EuclideanSpace.zeroSumHyperplane n` given by
`simplexClrVec` and `simplexClrInvVec`. -/
noncomputable def simplexClrEquivGen :
    AitchisonSimplex n ≃ₗ[ℝ] EuclideanSpace.zeroSumHyperplane n where
  toFun := simplexClrVec
  map_add' := simplexClrVec_add
  map_smul' := simplexClrVec_smul
  invFun := simplexClrInvVec
  left_inv := simplexClrInvVec_simplexClrVec
  right_inv := simplexClrVec_simplexClrInvVec

/-- Linear isometric equivalence `AitchisonSimplex n ≃ₗᵢ[ℝ] EuclideanSpace.zeroSumHyperplane n`. -/
noncomputable def simplexClrIsoGen :
    AitchisonSimplex n ≃ₗᵢ[ℝ] EuclideanSpace.zeroSumHyperplane n where
  toLinearEquiv := simplexClrEquivGen
  norm_map' x := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    exact congrArg Real.sqrt (aitchison_inner_eq_clr x x).symm

/-- Completeness of `AitchisonSimplex n` transported from `EuclideanSpace.zeroSumHyperplane n`. -/
noncomputable instance instCompleteSpaceAitchisonSimplex :
    CompleteSpace (AitchisonSimplex n) :=
  (simplexClrIsoGen (n := n)).toIsometryEquiv.completeSpace

/-- Finite-dimensionality of `AitchisonSimplex n` over `ℝ`. -/
instance instFiniteDimensionalAitchisonSimplex :
    FiniteDimensional ℝ (AitchisonSimplex n) :=
  (simplexClrIsoGen (n := n)).symm.toLinearEquiv.finiteDimensional

/-- Borel measurable space structure on `AitchisonSimplex n`. -/
noncomputable instance instMeasurableSpaceAitchisonSimplex :
    MeasurableSpace (AitchisonSimplex n) :=
  borel (AitchisonSimplex n)

/-- `AitchisonSimplex n` is a Borel space for its Hilbert norm topology. -/
instance instBorelSpaceAitchisonSimplex : BorelSpace (AitchisonSimplex n) := ⟨rfl⟩

/-- Second-countability of `AitchisonSimplex n`. -/
instance instSecondCountableTopologyAitchisonSimplex :
    SecondCountableTopology (AitchisonSimplex n) :=
  (simplexClrIsoGen (n := n)).toHomeomorph.isEmbedding.secondCountableTopology

end VectorSpaceOps

/-- Linear equivalence `AitchisonSimplex (p + 1) ≃ₗ[ℝ] EuclideanSpace.zeroSumHyperplane (p + 1)`
induced by the centered log-ratio transform. -/
noncomputable def simplexClrEquiv (p : ℕ) :
    AitchisonSimplex (p + 1) ≃ₗ[ℝ] EuclideanSpace.zeroSumHyperplane (p + 1) :=
  simplexClrEquivGen

/-- Linear isometric equivalence
`AitchisonSimplex (p + 1) ≃ₗᵢ[ℝ] EuclideanSpace.zeroSumHyperplane (p + 1)` (`index.tex:741-749`). -/
noncomputable def simplexClrIso (p : ℕ) :
    AitchisonSimplex (p + 1) ≃ₗᵢ[ℝ] EuclideanSpace.zeroSumHyperplane (p + 1) :=
  simplexClrIsoGen

@[simp, grind =]
theorem simplexClrIso_apply (p : ℕ) (x : AitchisonSimplex (p + 1)) :
    simplexClrIso p x = simplexClrVec x := (rfl)

@[simp, grind =]
theorem simplexClrIso_symm_apply (p : ℕ) (u : EuclideanSpace.zeroSumHyperplane (p + 1)) :
    (simplexClrIso p).symm u = simplexClrInvVec u := (rfl)

/-- Dimension of `EuclideanSpace.zeroSumHyperplane (p + 1)` equals `p`. -/
theorem finrank_euclidZeroSumHyperplane (p : ℕ) :
    Module.finrank ℝ (EuclideanSpace.zeroSumHyperplane (p + 1)) = p := by
  let e : EuclideanSpace.zeroSumHyperplane (p + 1) ≃ₗ[ℝ]
      Convexity.zeroSumHyperplane (Fin (p + 1)) :=
    { toFun := fun u ↦ ⟨EuclideanSpace.equiv (Fin (p + 1)) ℝ (u : EuclideanSpace ℝ (Fin (p + 1))),
        coe_zeroSumHyperplane_mem_convexity u⟩
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl
      invFun := fun s ↦ ⟨(EuclideanSpace.equiv (Fin (p + 1)) ℝ).symm s.1, by
        rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
        simpa using Convexity.mem_zeroSumHyperplane.mp s.2⟩
      left_inv := fun _ ↦ by ext i; rfl
      right_inv := fun _ ↦ by ext i; rfl }
  rw [e.finrank_eq, Convexity.finrank_zeroSumHyperplane, Fintype.card_fin]
  omega

/-- Dimension of `AitchisonSimplex (p + 1)` equals `p` (`index.tex:742`). -/
theorem finrank_aitchisonSimplex (p : ℕ) :
    Module.finrank ℝ (AitchisonSimplex (p + 1)) = p := by
  rw [(simplexClrIso p).toLinearEquiv.finrank_eq, finrank_euclidZeroSumHyperplane]

end AitchisonSimplexCarrier

/-! ### 2. CLR and ILR Specializations of `cor_isometry_covw` (`index.tex:744-749`) -/

section IsometryEquivalences

/-- Weighted covariance equivariance under `simplexClrIso p` (`index.tex:744-749`). -/
theorem weightedCovOp_aitchison_clr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} {w : ℝ → ℝ} {X : Ω → AitchisonSimplex (p + 1)}
    (hX : X ∈ weightedCovDomain P (AitchisonSimplex (p + 1)) w) :
    weightedCovOp P w (fun ω ↦ simplexClrIso p (X ω)) =
      (simplexClrIso p : AitchisonSimplex (p + 1) →L[ℝ]
          EuclideanSpace.zeroSumHyperplane (p + 1)) ∘L
        weightedCovOp P w X ∘L
        ((simplexClrIso p).symm : EuclideanSpace.zeroSumHyperplane (p + 1) →L[ℝ]
          AitchisonSimplex (p + 1)) :=
  weightedCovOp_comp_isometry (simplexClrIso p) hX

/-- Centered log-ratio ICS equivalence (`ruiz-gazen_detecting_2023` §5.2, `index.tex:744-749`):
applying `cor_isometry_covw` to `simplexClrIso p` identifies ICS in `AitchisonSimplex (p + 1)`
with ICS in `EuclideanSpace.zeroSumHyperplane (p + 1)`. -/
theorem ics_aitchison_iff_clr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} {w₁ w₂ : ℝ → ℝ} {X : Ω → AitchisonSimplex (p + 1)}
    (hX : X ∈ weightedCovDomain P (AitchisonSimplex (p + 1)) w₁ ∩
      weightedCovDomain P (AitchisonSimplex (p + 1)) w₂)
    (H : Module.Basis (Fin p) ℝ (AitchisonSimplex (p + 1))) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) X H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ simplexClrIso p (X ω)) (H.map (simplexClrIso p).toLinearEquiv) Λ :=
  (cor_isometry_covw (simplexClrIso p) hX).2 H Λ

/-- Weighted covariance equivariance under any isometric log-ratio map
`ilr : AitchisonSimplex (p + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p)` (`index.tex:744-749`). -/
theorem weightedCovOp_aitchison_ilr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} (ilr : AitchisonSimplex (p + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p))
    {w : ℝ → ℝ} {X : Ω → AitchisonSimplex (p + 1)}
    (hX : X ∈ weightedCovDomain P (AitchisonSimplex (p + 1)) w) :
    weightedCovOp P w (fun ω ↦ ilr (X ω)) =
      (ilr : AitchisonSimplex (p + 1) →L[ℝ] EuclideanSpace ℝ (Fin p)) ∘L
        weightedCovOp P w X ∘L
        (ilr.symm : EuclideanSpace ℝ (Fin p) →L[ℝ] AitchisonSimplex (p + 1)) :=
  weightedCovOp_comp_isometry ilr hX

/-- Isometric log-ratio ICS equivalence (`ruiz-gazen_detecting_2023` §5.1, `index.tex:744-749`):
applying `cor_isometry_covw` to any isometric log-ratio map
`ilr : AitchisonSimplex (p + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p)` identifies ICS in
`AitchisonSimplex (p + 1)` with multivariate ICS in `ℝ^p`. -/
theorem ics_aitchison_iff_ilr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} (ilr : AitchisonSimplex (p + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p))
    {w₁ w₂ : ℝ → ℝ} {X : Ω → AitchisonSimplex (p + 1)}
    (hX : X ∈ weightedCovDomain P (AitchisonSimplex (p + 1)) w₁ ∩
      weightedCovDomain P (AitchisonSimplex (p + 1)) w₂)
    (H : Module.Basis (Fin p) ℝ (AitchisonSimplex (p + 1))) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) X H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ ilr (X ω)) (H.map ilr.toLinearEquiv) Λ :=
  (cor_isometry_covw ilr hX).2 H Λ

end IsometryEquivalences

/-! ### 3. ALR Basis `B_j` and its Gram Matrix (`index.tex:751-765`) -/

section ALRBasisAndGram

/-- Equivalence between `Fin p` and `{i : Fin (p + 1) // i ≠ i₀}` given by `i₀.succAbove`. -/
noncomputable def succAboveEquivNe {p : ℕ} (i₀ : Fin (p + 1)) :
    Fin p ≃ {i : Fin (p + 1) // i ≠ i₀} :=
  Equiv.ofBijective (fun r : Fin p ↦ ⟨i₀.succAbove r, i₀.succAbove_ne r⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨_, hi⟩ ↦ let ⟨r, hr⟩ := Fin.exists_succAbove_eq hi; ⟨r, Subtype.ext hr⟩⟩

@[simp]
theorem succAboveEquivNe_apply {p : ℕ} (i₀ : Fin (p + 1)) (r : Fin p) :
    (succAboveEquivNe i₀ r : Fin (p + 1)) = i₀.succAbove r := (rfl)

/-- The `r`-th element of the `alr` basis `B_j` of `AitchisonSimplex (p + 1)` relative to
reference coordinate `i₀ : Fin (p + 1)`, obtained by applying `exp` and simplex closure to the
`(i₀.succAbove r)`-th canonical basis vector of `ℝ^{p+1}` (`index.tex:754-758`). -/
noncomputable def alrBasisElem {p : ℕ} (i₀ : Fin (p + 1)) (r : Fin p) :
    AitchisonSimplex (p + 1) :=
  ⟨Statistics.simplexClosure (fun i : Fin (p + 1) ↦ Real.exp (if i = i₀.succAbove r then 1 else 0)),
    Statistics.mem_openSimplex_simplexClosure fun _ ↦ Real.exp_pos _⟩

theorem alrBasisElem_def {p : ℕ} (i₀ : Fin (p + 1)) (r : Fin p) :
    (alrBasisElem i₀ r).1 =
      Statistics.simplexClosure
        (fun i : Fin (p + 1) ↦ Real.exp (if i = i₀.succAbove r then 1 else 0)) := (rfl)

theorem centeredLogRatio_alrBasisElem {p : ℕ} (i₀ : Fin (p + 1)) (r : Fin p) (i : Fin (p + 1)) :
    Convexity.centeredLogRatio (alrBasisElem i₀ r).1 i =
      (if i = i₀.succAbove r then (1 : ℝ) else 0) - ((p : ℝ) + 1)⁻¹ := by
  let v : Fin (p + 1) → ℝ := fun k ↦ Real.exp (if k = i₀.succAbove r then 1 else 0)
  have hv : ∀ k, 0 < v k := fun _ ↦ Real.exp_pos _
  rw [alrBasisElem_def, Statistics.centeredLogRatio_simplexClosure hv,
    Convexity.centeredLogRatio_apply]
  have hlog : ∀ k, Real.log (v k) = if k = i₀.succAbove r then (1 : ℝ) else 0 := fun k ↦ by
    simp [v]
  simp only [hlog, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one, div_eq_inv_mul, mul_one]

/-- The additive log-ratio coordinate vector `alr_j(x) ∈ EuclideanSpace ℝ (Fin p)` of
`x ∈ AitchisonSimplex (p + 1)` relative to reference index `i₀ : Fin (p + 1)`. -/
noncomputable def alrCoord {p : ℕ} (i₀ : Fin (p + 1)) (x : AitchisonSimplex (p + 1)) :
    EuclideanSpace ℝ (Fin p) :=
  (EuclideanSpace.equiv (Fin p) ℝ).symm
    fun r : Fin p ↦ Statistics.alr i₀ x.1 ⟨i₀.succAbove r, i₀.succAbove_ne r⟩

theorem alrCoord_def {p : ℕ} (i₀ : Fin (p + 1)) (x : AitchisonSimplex (p + 1)) :
    alrCoord i₀ x =
      (EuclideanSpace.equiv (Fin p) ℝ).symm
        (fun r : Fin p ↦ Statistics.alr i₀ x.1 ⟨i₀.succAbove r, i₀.succAbove_ne r⟩) := (rfl)

@[simp, grind =]
theorem alrCoord_apply {p : ℕ} (i₀ : Fin (p + 1)) (x : AitchisonSimplex (p + 1)) (r : Fin p) :
    alrCoord i₀ x r = Statistics.alr i₀ x.1 ⟨i₀.succAbove r, i₀.succAbove_ne r⟩ := (rfl)

theorem alrCoord_eq_clr_sub {p : ℕ} (i₀ : Fin (p + 1)) (x : AitchisonSimplex (p + 1))
    (r : Fin p) :
    alrCoord i₀ x r =
      Convexity.centeredLogRatio x.1 (i₀.succAbove r) - Convexity.centeredLogRatio x.1 i₀ := by
  rw [alrCoord_apply, Statistics.alr_eq_centeredLogRatio_sub i₀ x.pos]

@[simp]
theorem alrCoord_zero {p : ℕ} (i₀ : Fin (p + 1)) :
    alrCoord i₀ (0 : AitchisonSimplex (p + 1)) = 0 := by
  ext r
  rw [alrCoord_apply]
  have h0 : (0 : AitchisonSimplex (p + 1)).1 = fun _ ↦ (Fintype.card (Fin (p + 1)) : ℝ)⁻¹ := by
    ext k
    simp [Fintype.card_fin]
  rw [h0, Statistics.alr_uniform]
  simp

@[simp]
theorem alrCoord_add {p : ℕ} (i₀ : Fin (p + 1)) (x y : AitchisonSimplex (p + 1)) :
    alrCoord i₀ (x + y) = alrCoord i₀ x + alrCoord i₀ y := by
  ext r
  simp only [alrCoord_apply, aitchison_add_val, PiLp.add_apply,
    Statistics.alr_simplexPerturb i₀ x.pos y.pos]

@[simp]
theorem alrCoord_smul {p : ℕ} (i₀ : Fin (p + 1)) (c : ℝ) (x : AitchisonSimplex (p + 1)) :
    alrCoord i₀ (c • x) = c • alrCoord i₀ x := by
  ext r
  simp only [alrCoord_apply, aitchison_smul_val, PiLp.smul_apply, smul_eq_mul,
    Statistics.alr_simplexPower i₀ c x.pos]

@[simp]
theorem alrCoord_alrBasisElem {p : ℕ} (i₀ : Fin (p + 1)) (r : Fin p) :
    alrCoord i₀ (alrBasisElem i₀ r) = EuclideanSpace.basisFun (Fin p) ℝ r := by
  ext s
  rw [alrCoord_eq_clr_sub, centeredLogRatio_alrBasisElem, centeredLogRatio_alrBasisElem,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hne : i₀ ≠ i₀.succAbove r := (i₀.succAbove_ne r).symm
  have heq : (i₀.succAbove s = i₀.succAbove r) ↔ s = r :=
    ⟨fun h ↦ Fin.succAbove_right_injective h, fun h ↦ by subst h; rfl⟩
  simp only [hne, ↓reduceIte, heq]
  split_ifs <;> simp

/-- Inverse of `alrCoord i₀` mapping `v : EuclideanSpace ℝ (Fin p)` into
`AitchisonSimplex (p + 1)` via `Statistics.alrInv`. -/
noncomputable def alrCoordInv {p : ℕ} (i₀ : Fin (p + 1)) (v : EuclideanSpace ℝ (Fin p)) :
    AitchisonSimplex (p + 1) :=
  ⟨Statistics.alrInv i₀ (fun j : {i : Fin (p + 1) // i ≠ i₀} ↦ v ((succAboveEquivNe i₀).symm j)),
    Statistics.mem_openSimplex_alrInv i₀ _⟩

@[simp]
theorem alrCoord_alrCoordInv {p : ℕ} (i₀ : Fin (p + 1)) (v : EuclideanSpace ℝ (Fin p)) :
    alrCoord i₀ (alrCoordInv i₀ v) = v := by
  ext r
  rw [alrCoord_apply, alrCoordInv, Statistics.alr_alrInv]
  exact congrArg v ((succAboveEquivNe i₀).symm_apply_apply r)

@[simp]
theorem alrCoordInv_alrCoord {p : ℕ} (i₀ : Fin (p + 1)) (x : AitchisonSimplex (p + 1)) :
    alrCoordInv i₀ (alrCoord i₀ x) = x := by
  apply AitchisonSimplex.ext
  change Statistics.alrInv i₀ (fun j : {i : Fin (p + 1) // i ≠ i₀} ↦
      alrCoord i₀ x ((succAboveEquivNe i₀).symm j)) = x.1
  have hfun : (fun j : {i : Fin (p + 1) // i ≠ i₀} ↦
      alrCoord i₀ x ((succAboveEquivNe i₀).symm j)) = Statistics.alr i₀ x.1 := by
    ext ⟨i, hi⟩
    rw [alrCoord_apply]
    have hs := congrArg Subtype.val ((succAboveEquivNe i₀).apply_symm_apply ⟨i, hi⟩)
    simp only [succAboveEquivNe_apply] at hs
    congr 1
    exact Subtype.ext hs
  rw [hfun]
  exact Statistics.alrInv_alr i₀ x.2

/-- The additive log-ratio linear equivalence
`alrEquiv i₀ : AitchisonSimplex (p + 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p)`. -/
noncomputable def alrEquiv {p : ℕ} (i₀ : Fin (p + 1)) :
    AitchisonSimplex (p + 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun := alrCoord i₀
  map_add' := alrCoord_add i₀
  map_smul' := alrCoord_smul i₀
  invFun := alrCoordInv i₀
  left_inv := alrCoordInv_alrCoord i₀
  right_inv := alrCoord_alrCoordInv i₀

@[simp, grind =]
theorem alrEquiv_apply {p : ℕ} (i₀ : Fin (p + 1)) (x : AitchisonSimplex (p + 1)) :
    alrEquiv i₀ x = alrCoord i₀ x := (rfl)

@[simp, grind =]
theorem alrEquiv_symm_apply {p : ℕ} (i₀ : Fin (p + 1)) (v : EuclideanSpace ℝ (Fin p)) :
    (alrEquiv i₀).symm v = alrCoordInv i₀ v := (rfl)

/-- Linear independence of the ALR basis elements `alrBasisElem i₀`. -/
theorem alrBasis_linearIndependent {p : ℕ} (i₀ : Fin (p + 1)) :
    LinearIndependent ℝ (alrBasisElem i₀) := by
  have hcomp : (alrEquiv i₀).toLinearMap ∘ alrBasisElem i₀ =
      EuclideanSpace.basisFun (Fin p) ℝ := by
    ext r
    simp
  rw [← (alrEquiv i₀).toLinearMap.linearIndependent_iff (alrEquiv i₀).ker, hcomp]
  exact (EuclideanSpace.basisFun (Fin p) ℝ).toBasis.linearIndependent

/-- The ALR basis `B_j` of `AitchisonSimplex (p + 1)` corresponding to reference coordinate
`i₀ : Fin (p + 1)` (`index.tex:754-758`). -/
noncomputable def alrBasis {p : ℕ} (i₀ : Fin (p + 1)) :
    Module.Basis (Fin p) ℝ (AitchisonSimplex (p + 1)) :=
  (EuclideanSpace.basisFun (Fin p) ℝ).toBasis.map (alrEquiv i₀).symm

theorem alrBasis_def {p : ℕ} (i₀ : Fin (p + 1)) :
    alrBasis i₀ = (EuclideanSpace.basisFun (Fin p) ℝ).toBasis.map (alrEquiv i₀).symm := (rfl)

@[simp, grind =]
theorem alrBasis_apply {p : ℕ} (i₀ : Fin (p + 1)) (r : Fin p) :
    alrBasis i₀ r = alrBasisElem i₀ r := by
  apply (alrEquiv i₀).injective
  simp [alrBasis_def]

/-- Coordinates in `alrBasis i₀` coincide pointwise with `alrCoord i₀`. -/
@[simp, grind =]
theorem repr_alrBasis_eq_alrCoord {p : ℕ} (i₀ : Fin (p + 1)) (x : AitchisonSimplex (p + 1))
    (r : Fin p) :
    (alrBasis i₀).repr x r = alrCoord i₀ x r := by
  rw [alrBasis_def, Module.Basis.map_repr]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, alrEquiv_apply]

/-- The coordinate map `coordVec (alrBasis i₀)` from `Coordinates.lean` equals `alrCoord i₀`. -/
@[simp, grind =]
theorem coordVec_alrBasis_eq_alrCoord {p : ℕ} (i₀ : Fin (p + 1)) (x : AitchisonSimplex (p + 1)) :
    coordVec (alrBasis i₀) x = alrCoord i₀ x := by
  ext r
  rw [coordVec_apply, repr_alrBasis_eq_alrCoord]

theorem coordVec_alrBasis_eq_alrEquiv {p : ℕ} (i₀ : Fin (p + 1)) :
    coordVec (alrBasis i₀) = alrEquiv i₀ := by
  ext x r
  rw [coordVec_alrBasis_eq_alrCoord, alrEquiv_apply]

/-- The `(p × p)` Gram matrix `I_p - (p + 1)⁻¹ 1_p 1_pᵀ` of any ALR basis `B_j`
(`index.tex:760-765`). -/
noncomputable def aitchisonGramMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  1 - ((p + 1 : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))

theorem aitchisonGramMatrix_def (p : ℕ) :
    aitchisonGramMatrix p = 1 - ((p + 1 : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := (rfl)

@[simp, grind =]
theorem aitchisonGramMatrix_apply (p : ℕ) (r s : Fin p) :
    aitchisonGramMatrix p r s = (if r = s then 1 else 0) - ((p + 1 : ℝ)⁻¹) := by
  simp [aitchisonGramMatrix_def, Matrix.one_apply]

/-- Gram matrix identity `G_{B_j} = I_p - (p + 1)⁻¹ 1_p 1_pᵀ` (`index.tex:760-765`). -/
theorem basisGram_alrBasis_eq {p : ℕ} (i₀ : Fin (p + 1)) :
    basisGram (alrBasis i₀) = aitchisonGramMatrix p := by
  ext r s
  rw [basisGram_apply, alrBasis_apply, alrBasis_apply, aitchison_inner_def,
    aitchisonGramMatrix_apply]
  simp_rw [centeredLogRatio_alrBasisElem]
  set c : ℝ := ((p : ℝ) + 1)⁻¹
  have hc_mul : ((p : ℝ) + 1) * c = 1 := mul_inv_cancel₀ (by positivity)
  have hterm : ∑ i : Fin (p + 1),
      ((if i = i₀.succAbove r then (1 : ℝ) else 0) - c) *
        ((if i = i₀.succAbove s then (1 : ℝ) else 0) - c) =
      (∑ i : Fin (p + 1),
        (if i = i₀.succAbove r then (1 : ℝ) else 0) *
          (if i = i₀.succAbove s then (1 : ℝ) else 0)) -
      c * (∑ i : Fin (p + 1), (if i = i₀.succAbove r then (1 : ℝ) else 0)) -
      c * (∑ i : Fin (p + 1), (if i = i₀.succAbove s then (1 : ℝ) else 0)) +
      ((p : ℝ) + 1) * (c * c) := by
    have hexp : ∀ i : Fin (p + 1),
        ((if i = i₀.succAbove r then (1 : ℝ) else 0) - c) *
          ((if i = i₀.succAbove s then (1 : ℝ) else 0) - c) =
        (if i = i₀.succAbove r then (1 : ℝ) else 0) *
            (if i = i₀.succAbove s then (1 : ℝ) else 0) -
          c * (if i = i₀.succAbove r then (1 : ℝ) else 0) -
          c * (if i = i₀.succAbove s then (1 : ℝ) else 0) + c * c := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hprod : ∑ i : Fin (p + 1),
      (if i = i₀.succAbove r then (1 : ℝ) else 0) *
        (if i = i₀.succAbove s then (1 : ℝ) else 0) =
      if r = s then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (i₀.succAbove r)]
    · have hinj : i₀.succAbove r = i₀.succAbove s ↔ r = s :=
        ⟨fun h ↦ Fin.succAbove_right_injective h, fun h ↦ by subst h; rfl⟩
      simp [hinj]
    · intro i _ hir; simp [hir]
    · simp
  rw [hterm, hprod]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  rw [← mul_assoc, hc_mul, one_mul]
  ring

theorem aitchisonGramMatrix_isSymm (p : ℕ) : (aitchisonGramMatrix p).IsSymm := by
  rw [← basisGram_alrBasis_eq (0 : Fin (p + 1))]
  exact basisGram_isSymm (alrBasis (0 : Fin (p + 1)))

theorem aitchisonGramMatrix_posDef (p : ℕ) : (aitchisonGramMatrix p).PosDef := by
  rw [← basisGram_alrBasis_eq (0 : Fin (p + 1))]
  exact basisGram_posDef (alrBasis (0 : Fin (p + 1)))

end ALRBasisAndGram

/-! ### 4. Truncated CLR Vector and ALR-Based ICS Equivalence (`index.tex:766-787`) -/

section ALRReduction

/-- The truncated centered log-ratio vector `clr(x)^{(j)} ∈ EuclideanSpace ℝ (Fin p)` obtained
by dropping the `i₀`-th coordinate of `clr(x)` (`index.tex:780-783`). -/
noncomputable def clrTruncated {p : ℕ} (i₀ : Fin (p + 1)) (x : AitchisonSimplex (p + 1)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun r : Fin p ↦ Convexity.centeredLogRatio x.1 (i₀.succAbove r)

theorem clrTruncated_def {p : ℕ} (i₀ : Fin (p + 1)) (x : AitchisonSimplex (p + 1)) :
    clrTruncated i₀ x =
      WithLp.toLp 2 (fun r : Fin p ↦ Convexity.centeredLogRatio x.1 (i₀.succAbove r)) := (rfl)

@[simp, grind =]
theorem clrTruncated_apply {p : ℕ} (i₀ : Fin (p + 1)) (x : AitchisonSimplex (p + 1)) (r : Fin p) :
    clrTruncated i₀ x r = Convexity.centeredLogRatio x.1 (i₀.succAbove r) := (rfl)

@[simp]
theorem clrTruncated_add {p : ℕ} (i₀ : Fin (p + 1)) (x y : AitchisonSimplex (p + 1)) :
    clrTruncated i₀ (x + y) = clrTruncated i₀ x + clrTruncated i₀ y := by
  ext r
  simp only [clrTruncated_apply, aitchison_add_val, PiLp.add_apply,
    Statistics.centeredLogRatio_simplexPerturb x.pos y.pos]

@[simp]
theorem clrTruncated_smul {p : ℕ} (i₀ : Fin (p + 1)) (c : ℝ) (x : AitchisonSimplex (p + 1)) :
    clrTruncated i₀ (c • x) = c • clrTruncated i₀ x := by
  ext r
  simp only [clrTruncated_apply, aitchison_smul_val, PiLp.smul_apply, smul_eq_mul,
    Statistics.centeredLogRatio_simplexPower c x.pos]

/-- Algebraic identity `G_{B_j} alr_j(x) = clr(x)^{(j)}` (`index.tex:781`). -/
theorem aitchisonGramMatrix_mulVec_alrCoord {p : ℕ} (i₀ : Fin (p + 1))
    (x : AitchisonSimplex (p + 1)) :
    (aitchisonGramMatrix p).toEuclideanLin (alrCoord i₀ x) = clrTruncated i₀ x := by
  ext r
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, clrTruncated_apply]
  simp_rw [aitchisonGramMatrix_apply, alrCoord_eq_clr_sub, sub_mul, Finset.sum_sub_distrib]
  have hsum_clr : ∑ s : Fin p, Convexity.centeredLogRatio x.1 (i₀.succAbove s) =
      -Convexity.centeredLogRatio x.1 i₀ := by
    have h0 : ∑ i : Fin (p + 1), Convexity.centeredLogRatio x.1 i = 0 :=
      Convexity.sum_centeredLogRatio x.1
    rw [Fin.sum_univ_succAbove _ i₀] at h0
    linarith
  have hdiag : ∑ s : Fin p,
      (if r = s then (1 : ℝ) else 0) *
        (Convexity.centeredLogRatio x.1 (i₀.succAbove s) - Convexity.centeredLogRatio x.1 i₀) =
      Convexity.centeredLogRatio x.1 (i₀.succAbove r) - Convexity.centeredLogRatio x.1 i₀ := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hsr
      simp [Ne.symm hsr]
    · simp
  have htail : ∑ s : Fin p, ((p + 1 : ℝ)⁻¹) *
      (Convexity.centeredLogRatio x.1 (i₀.succAbove s) - Convexity.centeredLogRatio x.1 i₀) =
      -Convexity.centeredLogRatio x.1 i₀ := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_clr, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hne : (p : ℝ) + 1 ≠ 0 := by positivity
    have hlin : -Convexity.centeredLogRatio x.1 i₀ -
        (p : ℝ) * Convexity.centeredLogRatio x.1 i₀ =
        -((p : ℝ) + 1) * Convexity.centeredLogRatio x.1 i₀ := by ring
    rw [hlin, ← mul_assoc, mul_neg, inv_mul_cancel₀ hne]
    ring
  rw [hdiag, htail]
  ring

/-- `G_{B_j} [X]_B = clr(X)^{(j)}` at the level of `alrBasis i₀` coordinates. -/
theorem basisGram_toEuclideanLin_coordVec_alrBasis {p : ℕ} (i₀ : Fin (p + 1))
    (x : AitchisonSimplex (p + 1)) :
    (basisGram (alrBasis i₀)).toEuclideanLin (coordVec (alrBasis i₀) x) = clrTruncated i₀ x := by
  rw [basisGram_alrBasis_eq, coordVec_alrBasis_eq_alrCoord, aitchisonGramMatrix_mulVec_alrCoord]

theorem coordBasis_alrBasis_apply {p : ℕ} (i₀ : Fin (p + 1))
    (H : Module.Basis (Fin p) ℝ (AitchisonSimplex (p + 1))) (k : Fin p) :
    coordBasis (alrBasis i₀) H k = alrCoord i₀ (H k) := by
  rw [coordBasis_apply, coordVec_alrBasis_eq_alrCoord]

theorem basisCoordMatrix_alrBasis_apply {p : ℕ} (i₀ : Fin (p + 1))
    (H : Module.Basis (Fin p) ℝ (AitchisonSimplex (p + 1))) (r k : Fin p) :
    basisCoordMatrix (alrBasis i₀) H r k = alrCoord i₀ (H k) r := by
  rw [basisCoordMatrix_apply, repr_alrBasis_eq_alrCoord]

/-- **ALR-based ICS equivalence (`\label{sec-icscoda}`, `index.tex:766-783`)**:
`(H, Λ)` solves `ICS(X, Cov_{w₁}, Cov_{w₂})` in `AitchisonSimplex (p + 1)` if and only if
`(alr_j(H), Λ)` solves `ICS(clr(X)^{(j)}, Cov_{w₁}, Cov_{w₂})` in `EuclideanSpace ℝ (Fin p)`,
where the column vectors of `alr_j(H) = coordBasis (alrBasis i₀) H` are `alr_j(H k)`. -/
theorem sec_icscoda_alr_equiv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (i₀ : Fin (p + 1)) {w₁ w₂ : ℝ → ℝ}
    (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) {X : Ω → AitchisonSimplex (p + 1)}
    (hX : X ∈ weightedCovDomain P (AitchisonSimplex (p + 1)) w₁ ∩
      weightedCovDomain P (AitchisonSimplex (p + 1)) w₂)
    (H : Module.Basis (Fin p) ℝ (AitchisonSimplex (p + 1))) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) X H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ clrTruncated i₀ (X ω)) (coordBasis (alrBasis i₀) H) Λ := by
  have heq : (fun ω ↦ clrTruncated i₀ (X ω)) =
      fun ω ↦ (basisGram (alrBasis i₀)).toEuclideanLin (coordVec (alrBasis i₀) (X ω)) := by
    funext ω
    exact (basisGram_toEuclideanLin_coordVec_alrBasis i₀ (X ω)).symm
  rw [heq]
  exact cor_coord_one_iff_three (alrBasis i₀) hw₁ hw₂ hX H Λ

/-- Matrix characterization of `sec_icscoda_alr_equiv`: `(H, Λ)` solves
`ICS(X, Cov_{w₁}, Cov_{w₂})` in `AitchisonSimplex (p + 1)` iff `Λ` is antitone and
`M = [H]_{B_j}` (whose columns are `alr_j(H k)`) simultaneously diagonalizes the weighted
covariance matrices of `clr(X)^{(j)}` in `ℝ^p`. -/
theorem sec_icscoda_alr_equiv_matrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (i₀ : Fin (p + 1)) {w₁ w₂ : ℝ → ℝ}
    (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) {X : Ω → AitchisonSimplex (p + 1)}
    (hX : X ∈ weightedCovDomain P (AitchisonSimplex (p + 1)) w₁ ∩
      weightedCovDomain P (AitchisonSimplex (p + 1)) w₂)
    (H : Module.Basis (Fin p) ℝ (AitchisonSimplex (p + 1))) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) X H Λ ↔
      Antitone Λ ∧
      (basisCoordMatrix (alrBasis i₀) H)ᵀ *
        euclideanOpMatrix (weightedCovOp P w₁ (fun ω ↦ clrTruncated i₀ (X ω))) *
        basisCoordMatrix (alrBasis i₀) H = 1 ∧
      (basisCoordMatrix (alrBasis i₀) H)ᵀ *
        euclideanOpMatrix (weightedCovOp P w₂ (fun ω ↦ clrTruncated i₀ (X ω))) *
        basisCoordMatrix (alrBasis i₀) H = Matrix.diagonal Λ := by
  rw [sec_icscoda_alr_equiv i₀ hw₁ hw₂ hX H Λ, isICSSolution_euclidean_iff_matrix,
    basisMatrix_coordBasis]

/-- Non-trivial concrete witness on `AitchisonSimplex 3`: `dim = 2`, the `alr_0` Gram matrix
equals `!![2 / 3, -1 / 3; -1 / 3, 2 / 3]`, and `(1/2, 1/3, 1/6)` satisfies
`G_{B_0} alr_0(q) = clr(q)^{(0)}` and `0 < ‖q - 0‖ ^ 2 = aitchisonDistSq q (1/3, 1/3, 1/3)`. -/
theorem fin3_aitchison_alr_witness :
    ∃ q : AitchisonSimplex 3,
      Module.finrank ℝ (AitchisonSimplex 3) = 2 ∧
      basisGram (alrBasis (0 : Fin 3)) = !![(2 / 3 : ℝ), -1 / 3; -1 / 3, 2 / 3] ∧
      (aitchisonGramMatrix 2).toEuclideanLin (alrCoord 0 q) = clrTruncated 0 q ∧
      0 < ‖q - 0‖ ^ 2 ∧
      ‖q - 0‖ ^ 2 = Statistics.aitchisonDistSq q.1 (0 : AitchisonSimplex 3).1 := by
  have hmem : (![(1 / 2 : ℝ), 1 / 3, 1 / 6] : Fin 3 → ℝ) ∈ Convexity.openSimplex (Fin 3) := by
    refine Convexity.mem_openSimplex_iff.mpr ⟨fun i ↦ ?_, by rw [Fin.sum_univ_three]; norm_num⟩
    fin_cases i <;> norm_num
  let q : AitchisonSimplex 3 := ⟨![1 / 2, 1 / 3, 1 / 6], hmem⟩
  refine ⟨q, finrank_aitchisonSimplex 2, ?_,
    aitchisonGramMatrix_mulVec_alrCoord 0 q, ?_,
    aitchison_norm_sub_sq_eq_aitchisonDistSq q 0⟩
  · rw [basisGram_alrBasis_eq (0 : Fin 3)]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [aitchisonGramMatrix_apply] <;> norm_num
  · have hq0 : q ≠ 0 := by
      intro h
      have hval := congrArg (fun x : AitchisonSimplex 3 ↦ x.1 0) h
      simp [q] at hval
    have hpos : 0 < ‖q - 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq0)
    positivity

/-- Genuine 2-dimensional ICS non-vacuity witness on `AitchisonSimplex 3`: a 4-point sample
spanning `AitchisonSimplex 3` lies in
`weightedCovDomain (TauCeti.Probability.empiricalFiniteMeasure id)` for both `Cov` and `Cov_4`
and admits an `ICS` eigenbasis `(H, Λ)` equivalent to the ALR-based multivariate ICS solution on
`clrTruncated 0 ∘ x`. -/
theorem fin3_aitchison_ics_witness :
    let P : Measure (Fin 4) :=
      (TauCeti.Probability.empiricalFiniteMeasure (id : Fin 4 → Fin 4) : Measure (Fin 4))
    let b := alrBasis (0 : Fin 3)
    let x : Fin 4 → AitchisonSimplex 3 := ![b 0, -(b 0), b 1, -(b 1)]
    ∃ (H : Module.Basis (Fin 2) ℝ (AitchisonSimplex 3)) (Λ : Fin 2 → ℝ),
      IsICSSolution (weightedCovOp P (fun _ ↦ 1)) (weightedCovOp P (cov4Weight 2)) x H Λ ∧
      IsICSSolution (weightedCovOp P (fun _ ↦ 1)) (weightedCovOp P (cov4Weight 2))
        (fun k ↦ clrTruncated 0 (x k)) (coordBasis b H) Λ ∧
      ∀ j : Fin 2, 0 ≤ Λ j := by
  intro P b x
  have hsum : ∑ k : Fin 4, x k = 0 := by
    rw [Fin.sum_univ_four]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    abel
  have hinj : Function.Injective (covOp P x : AitchisonSimplex 3 →ₗ[ℝ] AitchisonSimplex 3) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have h0 : ⟪covOp P x u, u⟫_ℝ = 0 := by
      change ⟪(covOp P x : AitchisonSimplex 3 →ₗ[ℝ] AitchisonSimplex 3) u, u⟫_ℝ = 0
      rw [hu, inner_zero_left]
    rw [empirical_covOp_inner x u u, hsum, smul_zero] at h0
    simp_rw [sub_zero] at h0
    have hsum0 : ∑ k : Fin 4, ⟪x k, u⟫_ℝ * ⟪x k, u⟫_ℝ = 0 := by
      have h4 : ((4 : ℕ) : ℝ)⁻¹ ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h0).resolve_left h4
    have hterm : ∀ k : Fin 4, ⟪x k, u⟫_ℝ ^ 2 = 0 := fun k ↦ by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).mp hsum0 k
        (Finset.mem_univ k)
      simpa only [sq] using hk
    have hb0 : ⟪b 0, u⟫_ℝ = 0 := sq_eq_zero_iff.mp (hterm 0)
    have hb1 : ⟪b 1, u⟫_ℝ = 0 := sq_eq_zero_iff.mp (hterm 2)
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [← b.sum_repr y, sum_inner, inner_zero_right, Fin.sum_univ_two,
      real_inner_smul_left, real_inner_smul_left, hb0, hb1]
    ring
  have hUnitCov : IsUnit (covOp P x) :=
    ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hdom1 : x ∈ weightedCovDomain P (AitchisonSimplex 3) (fun _ ↦ 1) :=
    (mem_weightedCovDomain_empirical_iff _ x).mpr hUnitCov
  have hdom2 : x ∈ weightedCovDomain P (AitchisonSimplex 3) (cov4Weight 2) :=
    mem_weightedCovDomain_cov4_iff.mpr ⟨MemLp.of_discrete, hUnitCov⟩
  have hUnit1 : IsUnit (weightedCovOp P (fun _ ↦ 1) x) := by
    rw [weightedCovOp_one MemLp.of_discrete]
    exact hUnitCov
  obtain ⟨H, Λ, hICS, hnn⟩ := prp_existence (finrank_aitchisonSimplex 2)
    (weightedCovOp_isPositive P (fun _ ↦ 1) x) hUnit1 (weightedCovOp_isPositive P (cov4Weight 2) x)
  have hICS_alr := (sec_icscoda_alr_equiv (0 : Fin 3) measurable_const (measurable_cov4Weight 2)
    ⟨hdom1, hdom2⟩ H Λ).mp hICS
  exact ⟨H, Λ, hICS, hICS_alr, hnn⟩

end ALRReduction

end Papers.arxiv_2505_19403
