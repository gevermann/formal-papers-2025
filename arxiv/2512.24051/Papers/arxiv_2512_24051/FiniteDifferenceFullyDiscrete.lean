module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24051.FiniteDifferenceAdjoint

/-!
# Fully Discrete Finite-Difference Scheme and $L^1$ / $L^p$ Convergence Rates

Section 2.2 periodic Cartesian grid, modulo-`I` discrete difference operators, fully discrete
explicit finite-difference scheme, piecewise-multilinear $\mathbb{Q}_1$ interpolant, semi-discrete
vs. fully discrete $L^\infty$ bound (Proposition 2.8), Remark 2.9 ($L^\infty$ rate
`O((h + Δt)^{1/2})`), and fully discrete $L^1$ and $L^p$ rates (Corollary 2.10) for Alessio Basti
and Fabio Camilli, *"$L^p$ error estimates for numerical approximation of convex Hamilton–Jacobi
equations"* (`arXiv:2512.24051v2`, `Basti_Camilli_accepted.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

As noted in Remark 2.11, the finite-difference estimates of Section 2 extend to the inhomogeneous
equation `∂_t u + H(Du) = V(x, t)` for continuous `V` on `𝕋^d × (0, T)` that is uniformly
Lipschitz continuous in `x`.

## Main declarations

- **Periodic grid and tensor-hat helpers**: `gridNodeVec`, `gridLift`, `gridLift_cast`,
  `gridLift_add_mul`, `gridLift_eval_gridNodeVec`, `gridTensorInterp_gridLift_gridNodeVec`,
  `gridTensorInterp_gridLift_fin`, `norm_gridNodeVec_sub_le_of_mem_activeGridCell`,
  `isLatticePeriodic_gridTensorInterp_gridLift`, `continuous_gridTensorInterp_gridLift`,
  `abs_gridTensorInterp_sub_le_of_lip_euclid`,
  `abs_gridTensorInterp_sub_le_of_lipschitzWith_euclid`,
  `abs_gridTensorInterp_gridLift_sub_le_of_lipschitzWith`.
- **Fully discrete finite-difference scheme**: `gridFwdDiffVec`, `gridBwdDiffVec`,
  `gridFDStep`, `gridFDScheme`, `gridFDScheme_succ_sub`, `fullyDiscreteFD`,
  `gridLift_gridFDScheme_eq_fdScheme`, `isLatticePeriodic_fullyDiscreteFD`,
  `continuous_fullyDiscreteFD`.
- **Main estimates**: `prop_stima_semi_fully`, `prop_stima_semi_fully_eLpNorm`,
  `rem_fully_fd_Linfty`, `cor_stima_fully_fd_L1`, `cor_stima_fully_fd_L1_eLpNorm`,
  `cor_stima_fully_fd_Lp`, and `cor_stima_fully_fd`.

## Source correspondence

- `Basti_Camilli_accepted.tex` (`arXiv:2512.24051v2`), Section 2.2:
  - Periodic grid and scheme: `gridNodeVec`, `gridLift`, `gridFwdDiffVec`, `gridBwdDiffVec`,
    `gridFDStep`, `gridFDScheme`, `gridFDScheme_succ_sub`, `fullyDiscreteFD`,
    `gridLift_gridFDScheme_eq_fdScheme`.
  - Proposition 2.8: `prop_stima_semi_fully` and `prop_stima_semi_fully_eLpNorm`.
  - Remark 2.9: `rem_fully_fd_Linfty`.
  - Corollary 2.10: `cor_stima_fully_fd_L1`, `cor_stima_fully_fd_L1_eLpNorm`,
    `cor_stima_fully_fd_Lp`, `cor_stima_fully_fd`.
  - Remark 2.11: documented above for `∂_t u + H(Du) = V(x, t)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

namespace NumericalAnalysis

open Finset

/-- Lattice node `z` at uniform spacing `h` in `Fin d → ℝ`. -/
def gridNode {d : ℕ} (h : ℝ) (z : Fin d → ℤ) : Fin d → ℝ :=
  fun j ↦ (z j : ℝ) * h

lemma gridNode_apply {d : ℕ} (h : ℝ) (z : Fin d → ℤ) (j : Fin d) :
    gridNode h z j = (z j : ℝ) * h := by
  rw [gridNode]

/-- Finite set of active integer-lattice cell corners around `x` at grid spacing `h`. -/
def activeGridCell {d : ℕ} (h : ℝ) (x : Fin d → ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j : Fin d ↦ ({⌊x j / h⌋, ⌊x j / h⌋ + 1} : Finset ℤ)

lemma mem_activeGridCell_iff {d : ℕ} {h : ℝ} {x : Fin d → ℝ} {z : Fin d → ℤ} :
    z ∈ activeGridCell h x ↔ ∀ j : Fin d, z j = ⌊x j / h⌋ ∨ z j = ⌊x j / h⌋ + 1 := by
  simp [activeGridCell, Fintype.mem_piFinset]

theorem abs_gridNode_sub_le_of_mem_activeGridCell {d : ℕ} {h : ℝ} (hh : 0 < h)
    {x : Fin d → ℝ} {z : Fin d → ℤ} (hz : z ∈ activeGridCell h x) (j : Fin d) :
    |gridNode h z j - x j| ≤ h := by
  rw [mem_activeGridCell_iff] at hz
  rw [gridNode_apply]
  have hfl : (⌊x j / h⌋ : ℝ) ≤ x j / h := Int.floor_le (x j / h)
  have hce : x j / h < (⌊x j / h⌋ : ℝ) + 1 := Int.lt_floor_add_one (x j / h)
  have h1 : (⌊x j / h⌋ : ℝ) * h ≤ x j := (le_div_iff₀ hh).mp hfl
  have h2 : x j < ((⌊x j / h⌋ : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hce
  rcases hz j with hzj | hzj
  · rw [hzj]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [hzj, Int.cast_add, Int.cast_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Multilinear tensor-hat basis function centered at lattice node `z` with spacing `h`. -/
def gridTensorHat {d : ℕ} (h : ℝ) (z : Fin d → ℤ) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, max (1 - |x j - (z j : ℝ) * h| / h) 0

lemma gridTensorHat_def {d : ℕ} (h : ℝ) (z : Fin d → ℤ) (x : Fin d → ℝ) :
    gridTensorHat h z x = ∏ j : Fin d, max (1 - |x j - (z j : ℝ) * h| / h) 0 := by
  rw [gridTensorHat]

private lemma gridTensorHat_nonneg {d : ℕ} (h : ℝ) (z : Fin d → ℤ) (x : Fin d → ℝ) :
    0 ≤ gridTensorHat h z x :=
  Finset.prod_nonneg fun _ _ ↦ le_max_right _ _

private lemma gridTensorHat_eq_zero_of_notMem {d : ℕ} {h : ℝ} (hh : 0 < h)
    {x : Fin d → ℝ} {z : Fin d → ℤ} (hz : z ∉ activeGridCell h x) :
    gridTensorHat h z x = 0 := by
  rw [mem_activeGridCell_iff] at hz
  push Not at hz
  obtain ⟨j, hj0, hj1⟩ := hz
  rw [gridTensorHat_def]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  refine max_eq_right (sub_nonpos.mpr ((one_le_div hh).mpr ?_))
  have hfl : (⌊x j / h⌋ : ℝ) ≤ x j / h := Int.floor_le (x j / h)
  have hce : x j / h < (⌊x j / h⌋ : ℝ) + 1 := Int.lt_floor_add_one (x j / h)
  have h1 : (⌊x j / h⌋ : ℝ) * h ≤ x j := (le_div_iff₀ hh).mp hfl
  have h2 : x j < ((⌊x j / h⌋ : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hce
  rcases lt_or_gt_of_ne hj0 with hlt | hgt
  · have hle : (z j : ℝ) ≤ (⌊x j / h⌋ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have hmul : (z j : ℝ) * h ≤ (⌊x j / h⌋ : ℝ) * h - h := by nlinarith
    exact (le_abs_self _).trans' (by linarith)
  · have hge_int : ⌊x j / h⌋ + 2 ≤ z j := by omega
    have hge : (⌊x j / h⌋ : ℝ) + 2 ≤ (z j : ℝ) := by exact_mod_cast hge_int
    have hmul : (⌊x j / h⌋ : ℝ) * h + 2 * h ≤ (z j : ℝ) * h := by nlinarith
    exact (neg_le_abs _).trans' (by linarith)

private lemma sum_activeGridCell_gridTensorHat :
    ∀ {d : ℕ} {h : ℝ}, 0 < h → ∀ (x : Fin d → ℝ),
      ∑ z ∈ activeGridCell h x, gridTensorHat h z x = 1
  | 0, h, _, x => by
    have huniv : activeGridCell h x = {Fin.elim0} := by
      ext z
      exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim z _),
        fun _ ↦ mem_activeGridCell_iff.mpr fun j ↦ Fin.elim0 j⟩
    rw [huniv, Finset.sum_singleton, gridTensorHat_def, Finset.univ_eq_empty, Finset.prod_empty]
  | d + 1, h, hh, x => by
    let k₀ : ℤ := ⌊x 0 / h⌋
    let S₀ : Finset ℤ := {k₀, k₀ + 1}
    let S₁ : Finset (Fin d → ℤ) := activeGridCell h (x ∘ Fin.succ)
    have hbij : ∑ z ∈ activeGridCell h x, gridTensorHat h z x =
        ∑ p ∈ S₀ ×ˢ S₁, max (1 - |x 0 - (p.1 : ℝ) * h| / h) 0 *
          gridTensorHat h p.2 (x ∘ Fin.succ) := by
      refine (Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_).symm
      · intro p hp
        rw [Finset.mem_product] at hp
        rw [mem_activeGridCell_iff]
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero]
          simpa [S₀, k₀] using hp.1
        · simp only [Fin.cons_succ]
          exact (mem_activeGridCell_iff.mp hp.2) j
      · intro p hp q hq hpq
        exact Prod.ext (by simpa using congrFun hpq 0)
          (funext fun j ↦ by simpa using congrFun hpq j.succ)
      · intro z hz
        refine ⟨(z 0, z ∘ Fin.succ), Finset.mem_product.mpr ⟨?_, ?_⟩, Fin.cons_self_tail z⟩
        · simpa [S₀, k₀] using (mem_activeGridCell_iff.mp hz) 0
        · rw [mem_activeGridCell_iff]
          exact fun j ↦ (mem_activeGridCell_iff.mp hz) j.succ
      · intro p _
        rw [gridTensorHat_def, gridTensorHat_def, Fin.prod_univ_succ]
        simp
    rw [hbij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum,
      sum_activeGridCell_gridTensorHat hh (x ∘ Fin.succ), mul_one]
    have hne : k₀ ∉ ({k₀ + 1} : Finset ℤ) := by simp
    dsimp only [S₀]
    rw [Finset.sum_insert hne, Finset.sum_singleton]
    have hfl : (k₀ : ℝ) ≤ x 0 / h := Int.floor_le (x 0 / h)
    have hce : x 0 / h < (k₀ : ℝ) + 1 := Int.lt_floor_add_one (x 0 / h)
    have h1 : (k₀ : ℝ) * h ≤ x 0 := (le_div_iff₀ hh).mp hfl
    have h2 : x 0 < ((k₀ : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hce
    rw [abs_of_nonneg (by linarith), Int.cast_add, Int.cast_one,
      abs_of_neg (by linarith : x 0 - ((k₀ : ℝ) + 1) * h < 0)]
    have ha : 0 ≤ 1 - (x 0 - (k₀ : ℝ) * h) / h := by rw [sub_nonneg, div_le_one hh]; linarith
    have hb : 0 ≤ 1 - -(x 0 - ((k₀ : ℝ) + 1) * h) / h := by
      rw [sub_nonneg, div_le_one hh]; linarith
    rw [max_eq_left ha, max_eq_left hb]
    field_simp [hh.ne']
    ring

/-- Piecewise-multilinear $\mathbb{Q}_1$ tensor-hat interpolant of `ψ` on `Fin d → ℝ`. -/
def gridTensorInterp {d : ℕ} (h : ℝ) (ψ : (Fin d → ℤ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ z ∈ activeGridCell h x, ψ z * gridTensorHat h z x

lemma gridTensorInterp_def {d : ℕ} (h : ℝ) (ψ : (Fin d → ℤ) → ℝ) (x : Fin d → ℝ) :
    gridTensorInterp h ψ x = ∑ z ∈ activeGridCell h x, ψ z * gridTensorHat h z x := by
  rw [gridTensorInterp]

theorem gridTensorInterp_const {d : ℕ} {h : ℝ} (hh : 0 < h) (c : ℝ) (x : Fin d → ℝ) :
    gridTensorInterp h (fun _ ↦ c) x = c := by
  rw [gridTensorInterp_def, ← Finset.mul_sum, sum_activeGridCell_gridTensorHat hh x, mul_one]

theorem abs_gridTensorInterp_sub_le {d : ℕ} {h : ℝ} (hh : 0 < h)
    (ψ₁ ψ₂ : (Fin d → ℤ) → ℝ) (x : Fin d → ℝ) {M : ℝ}
    (hM : ∀ z ∈ activeGridCell h x, |ψ₁ z - ψ₂ z| ≤ M) :
    |gridTensorInterp h ψ₁ x - gridTensorInterp h ψ₂ x| ≤ M := by
  rw [gridTensorInterp_def, gridTensorInterp_def, ← Finset.sum_sub_distrib]
  have hrew : ∑ z ∈ activeGridCell h x, (ψ₁ z * gridTensorHat h z x - ψ₂ z * gridTensorHat h z x) =
      ∑ z ∈ activeGridCell h x, (ψ₁ z - ψ₂ z) * gridTensorHat h z x :=
    Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hrew]
  calc
    |∑ z ∈ activeGridCell h x, (ψ₁ z - ψ₂ z) * gridTensorHat h z x|
      ≤ ∑ z ∈ activeGridCell h x, |(ψ₁ z - ψ₂ z) * gridTensorHat h z x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z ∈ activeGridCell h x, |ψ₁ z - ψ₂ z| * gridTensorHat h z x :=
        Finset.sum_congr rfl fun z _ ↦ by
          rw [abs_mul, abs_of_nonneg (gridTensorHat_nonneg h z x)]
    _ ≤ ∑ z ∈ activeGridCell h x, M * gridTensorHat h z x :=
        Finset.sum_le_sum fun z hz ↦
          mul_le_mul_of_nonneg_right (hM z hz) (gridTensorHat_nonneg h z x)
    _ = M * ∑ z ∈ activeGridCell h x, gridTensorHat h z x := (Finset.mul_sum _ _ _).symm
    _ = M := by rw [sum_activeGridCell_gridTensorHat hh x, mul_one]

theorem gridTensorInterp_gridNode {d : ℕ} {h : ℝ} (hh : 0 < h) (ψ : (Fin d → ℤ) → ℝ)
    (z : Fin d → ℤ) :
    gridTensorInterp h ψ (gridNode h z) = ψ z := by
  rw [gridTensorInterp_def]
  have hz_mem : z ∈ activeGridCell h (gridNode h z) := by
    rw [mem_activeGridCell_iff]
    intro j; left
    rw [gridNode_apply, mul_div_cancel_right₀ _ hh.ne', Int.floor_intCast]
  have hhat_self : gridTensorHat h z (gridNode h z) = 1 := by
    rw [gridTensorHat_def]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [gridNode_apply, sub_self, abs_zero, zero_div, sub_zero, max_eq_left zero_le_one]
  have hhat_ne : ∀ w ∈ activeGridCell h (gridNode h z), w ≠ z →
      ψ w * gridTensorHat h w (gridNode h z) = 0 := by
    intro w _ hwz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hwz
    rw [gridTensorHat_def, Finset.prod_eq_zero (Finset.mem_univ j)]
    · rw [mul_zero]
    · refine max_eq_right (sub_nonpos.mpr ((one_le_div hh).mpr ?_))
      rw [gridNode_apply, ← sub_mul, abs_mul, abs_of_pos hh]
      have h1 : (1 : ℝ) ≤ |(z j : ℝ) - (w j : ℝ)| := by
        have hne_int : z j - w j ≠ 0 := sub_ne_zero.mpr hj.symm
        exact_mod_cast Int.one_le_abs hne_int
      nlinarith
  rw [Finset.sum_eq_single z hhat_ne (fun h ↦ absurd hz_mem h), hhat_self, mul_one]

theorem continuous_gridTensorInterp {d : ℕ} {h : ℝ} (hh : 0 < h) (ψ : (Fin d → ℤ) → ℝ) :
    Continuous (gridTensorInterp h ψ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let S : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun j : Fin d ↦
      ({⌊x₀ j / h⌋ - 1, ⌊x₀ j / h⌋, ⌊x₀ j / h⌋ + 1, ⌊x₀ j / h⌋ + 2} : Finset ℤ)
  let U : Set (Fin d → ℝ) := ⋂ j : Fin d, {x | |x j - x₀ j| < h / 2}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦
    isOpen_lt ((continuous_apply j).sub continuous_const).abs continuous_const
  have hx₀_mem : x₀ ∈ U := Set.mem_iInter.mpr fun j ↦ by simpa using half_pos hh
  have heq : gridTensorInterp h ψ =ᶠ[nhds x₀] fun x ↦ ∑ z ∈ S, ψ z * gridTensorHat h z x := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hx₀_mem) fun x hx ↦ ?_
    have hsub : activeGridCell h x ⊆ S := by
      intro z hz
      rw [mem_activeGridCell_iff] at hz
      simp only [S, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
      intro j
      have hxj : |x j - x₀ j| < h / 2 := Set.mem_iInter.mp hx j
      have hdiv : x₀ j / h - 1 / 2 < x j / h ∧ x j / h < x₀ j / h + 1 / 2 := by
        have h1 := (abs_lt.mp hxj).1
        have h2 := (abs_lt.mp hxj).2
        constructor <;> [rw [lt_div_iff₀ hh]; rw [div_lt_iff₀ hh]] <;>
          [nlinarith [div_mul_cancel₀ (x₀ j) hh.ne']; nlinarith [div_mul_cancel₀ (x₀ j) hh.ne']]
      have hfl_lo : ⌊x₀ j / h⌋ - 1 ≤ ⌊x j / h⌋ := by
        rw [Int.le_floor, Int.cast_sub, Int.cast_one]
        linarith [Int.floor_le (x₀ j / h)]
      have hfl_hi : ⌊x j / h⌋ ≤ ⌊x₀ j / h⌋ + 1 := by
        have hlt : x j / h < (⌊x₀ j / h⌋ + 2 : ℤ) := by
          push_cast; linarith [Int.lt_floor_add_one (x₀ j / h)]
        have hlt_int : ⌊x j / h⌋ < ⌊x₀ j / h⌋ + 2 := Int.floor_lt.mpr hlt
        omega
      rcases hz j with hzj | hzj <;> omega
    rw [gridTensorInterp_def]
    exact Finset.sum_subset hsub fun z _ hz_not ↦ by
      rw [gridTensorHat_eq_zero_of_notMem hh hz_not, mul_zero]
  have hcont_S : Continuous (fun x ↦ ∑ z ∈ S, ψ z * gridTensorHat h z x) := by
    refine continuous_finsetSum S fun z _ ↦ continuous_const.mul ?_
    unfold gridTensorHat
    fun_prop
  exact hcont_S.continuousAt.congr heq.symm

end NumericalAnalysis

open Filter Finset MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Periodic Cartesian Grid and Tensor-Hat Interpolation Helpers -/

section PeriodicGrid

variable {d : ℕ}

/-- Lattice node `z` at uniform spacing `h = 1 / I` viewed in `EuclideanSpace ℝ (Fin d)`. -/
def gridNodeVec (d I : ℕ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (NumericalAnalysis.gridNode ((I : ℝ)⁻¹) z)

lemma gridNodeVec_def (d I : ℕ) (z : Fin d → ℤ) :
    gridNodeVec d I z = WithLp.toLp 2 (NumericalAnalysis.gridNode ((I : ℝ)⁻¹) z) := by
  rw [gridNodeVec]

@[simp, grind =]
lemma gridNodeVec_apply (d I : ℕ) (z : Fin d → ℤ) (j : Fin d) :
    gridNodeVec d I z j = (z j : ℝ) * (I : ℝ)⁻¹ := by
  rw [gridNodeVec_def]; simp [NumericalAnalysis.gridNode_apply]

@[simp, grind =]
lemma gridNodeVec_zero (d I : ℕ) : gridNodeVec d I 0 = 0 := by
  ext j; simp

lemma gridNodeVec_add (d I : ℕ) (z w : Fin d → ℤ) :
    gridNodeVec d I (z + w) = gridNodeVec d I z + gridNodeVec d I w := by
  ext j; simp [add_mul]

lemma gridNodeVec_add_mul_intLattice (d I : ℕ) [NeZero I] (z k : Fin d → ℤ) :
    gridNodeVec d I (fun j ↦ z j + (I : ℤ) * k j) =
      Dynamics.intShift k (gridNodeVec d I z) := by
  have hI_ne : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne I)
  ext j
  rw [gridNodeVec_apply, Dynamics.intShift_apply, gridNodeVec_apply]
  push_cast
  field_simp [hI_ne]

private lemma gridNodeVec_add_single_one (d I : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    gridNodeVec d I z + (I : ℝ)⁻¹ • EuclideanSpace.single i (1 : ℝ) =
      gridNodeVec d I (fun j ↦ if j = i then z j + 1 else z j) := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridNodeVec_apply,
    EuclideanSpace.single, PiLp.single_apply]
  split_ifs with hji
  · subst hji; push_cast; ring
  · simp

private lemma gridNodeVec_sub_single_one (d I : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    gridNodeVec d I z - (I : ℝ)⁻¹ • EuclideanSpace.single i (1 : ℝ) =
      gridNodeVec d I (fun j ↦ if j = i then z j - 1 else z j) := by
  ext j
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gridNodeVec_apply,
    EuclideanSpace.single, PiLp.single_apply]
  split_ifs with hji
  · subst hji; push_cast; ring
  · simp

/-- Euclidean distance bound from any active grid-cell vertex `z` to `x`:
`‖gridNodeVec d I z - x‖ ≤ √d / I`. -/
theorem norm_gridNodeVec_sub_le_of_mem_activeGridCell {I : ℕ} [NeZero I]
    {x : EuclideanSpace ℝ (Fin d)} {z : Fin d → ℤ}
    (hz : z ∈ NumericalAnalysis.activeGridCell ((I : ℝ)⁻¹) (WithLp.ofLp x)) :
    ‖gridNodeVec d I z - x‖ ≤ Real.sqrt d * (I : ℝ)⁻¹ := by
  have hh : 0 < (I : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos I))
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ j : Fin d, ‖(gridNodeVec d I z - x) j‖ ^ 2)
      ≤ Real.sqrt (∑ _j : Fin d, ((I : ℝ)⁻¹) ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        have hcoord := NumericalAnalysis.abs_gridNode_sub_le_of_mem_activeGridCell hh hz j
        have heq : gridNodeVec d I z j - x j =
            NumericalAnalysis.gridNode ((I : ℝ)⁻¹) z j - WithLp.ofLp x j := by
          rw [gridNodeVec_apply, NumericalAnalysis.gridNode_apply]
        rw [heq]
        exact sq_le_sq' (by linarith [abs_nonneg (NumericalAnalysis.gridNode ((I : ℝ)⁻¹) z j -
          WithLp.ofLp x j)]) hcoord
    _ = Real.sqrt d * (I : ℝ)⁻¹ := by
        simp [Real.sqrt_mul (Nat.cast_nonneg d)]

/-- Periodic lift of a grid function `φ : (Fin d → Fin I) → ℝ` onto the integer lattice
`Fin d → ℤ` via coordinatewise reduction modulo `I`. -/
def gridLift (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ) (z : Fin d → ℤ) : ℝ :=
  φ (fun j ↦ Fin.ofNat I (Int.natMod (z j) I))

lemma gridLift_def (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ) :
    gridLift I φ = fun z ↦ φ (fun j ↦ Fin.ofNat I (Int.natMod (z j) I)) := by
  ext z; rw [gridLift]

lemma gridLift_apply (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ) (z : Fin d → ℤ) :
    gridLift I φ z = φ (fun j ↦ Fin.ofNat I (Int.natMod (z j) I)) := by
  rw [gridLift_def]

private lemma val_finOfNat_natMod (I : ℕ) [NeZero I] (a : ℤ) :
    ((Fin.ofNat I (Int.natMod a I) : Fin I) : ℤ) = a % (I : ℤ) := by
  have hI_pos : (0 : ℤ) < (I : ℤ) := Int.natCast_pos.mpr (NeZero.pos I)
  have hlt_nat : Int.natMod a I < I := by
    rw [Int.natMod]
    exact (Int.toNat_lt (Int.emod_nonneg a hI_pos.ne')).mpr (Int.emod_lt_of_pos a hI_pos)
  have hval : (Fin.ofNat I (Int.natMod a I) : ℕ) = Int.natMod a I := by
    simp [Nat.mod_eq_of_lt hlt_nat]
  rw [hval, Int.natMod]
  exact Int.toNat_of_nonneg (Int.emod_nonneg a hI_pos.ne')

private lemma natMod_coe_fin (I : ℕ) [NeZero I] (a : Fin I) :
    Fin.ofNat I (Int.natMod (a : ℤ) I) = a := by
  ext
  have ha : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg _
  have ha_lt : (a : ℤ) < (I : ℤ) := Int.ofNat_lt.mpr a.isLt
  have hmod : (a : ℤ) % (I : ℤ) = (a : ℤ) := Int.emod_eq_of_lt ha ha_lt
  have hnat : Int.natMod (a : ℤ) I = (a : ℕ) := by
    rw [Int.natMod, hmod, Int.toNat_natCast]
  simp [hnat]

@[simp]
lemma gridLift_cast (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ) (idx : Fin d → Fin I) :
    gridLift I φ (fun j ↦ (idx j : ℤ)) = φ idx := by
  rw [gridLift_apply]
  congr 1
  ext j
  exact congrArg Fin.val (natMod_coe_fin I (idx j))

@[simp]
lemma gridLift_add_mul (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ) (z k : Fin d → ℤ) :
    gridLift I φ (fun j ↦ z j + (I : ℤ) * k j) = gridLift I φ z := by
  rw [gridLift_apply, gridLift_apply]
  congr 1
  ext j
  simp only [Int.natMod, mul_comm (I : ℤ) (k j), Int.add_mul_emod_self_right]

private lemma gridLift_congr_emod {I : ℕ} [NeZero I] (φ : (Fin d → Fin I) → ℝ)
    {z w : Fin d → ℤ} (h : ∀ j, z j % (I : ℤ) = w j % (I : ℤ)) :
    gridLift I φ z = gridLift I φ w := by
  rw [gridLift_apply, gridLift_apply]
  congr 1
  ext j
  simp only [Int.natMod, h j]

/-- Continuity of the tensor-hat interpolant of a lifted periodic grid function on
`EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_gridTensorInterp_gridLift {I : ℕ} [NeZero I] (φ : (Fin d → Fin I) → ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹) (gridLift I φ) (WithLp.ofLp x)) := by
  have hh : 0 < (I : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos I))
  exact (NumericalAnalysis.continuous_gridTensorInterp hh (gridLift I φ)).comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))

/-- `ℤ^d`-periodicity of the tensor-hat interpolant of any `I`-periodic grid function `ψ`
on `EuclideanSpace ℝ (Fin d)`. -/
theorem isLatticePeriodic_gridTensorInterp_of_periodic {I : ℕ} [NeZero I]
    {ψ : (Fin d → ℤ) → ℝ} (hψ : ∀ z k : Fin d → ℤ, ψ (fun j ↦ z j + (I : ℤ) * k j) = ψ z) :
    Dynamics.IsLatticePeriodic (fun x : EuclideanSpace ℝ (Fin d) ↦
      NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹) ψ (WithLp.ofLp x)) := by
  intro x k
  have hI_pos : 0 < (I : ℝ) := Nat.cast_pos.mpr (NeZero.pos I)
  have hI_ne : (I : ℝ) ≠ 0 := hI_pos.ne'
  set h : ℝ := (I : ℝ)⁻¹
  let m : Fin d → ℤ := fun j ↦ (I : ℤ) * k j
  have hdiv_shift (j : Fin d) :
      WithLp.ofLp (Dynamics.intShift k x) j / h = WithLp.ofLp x j / h + (m j : ℝ) := by
    change (Dynamics.intShift k x j) / (I : ℝ)⁻¹ = (x j) / (I : ℝ)⁻¹ + ((m j : ℤ) : ℝ)
    rw [Dynamics.intShift_apply]
    dsimp only [m]
    push_cast
    field_simp [hI_ne]
  have hfloor_shift (j : Fin d) :
      ⌊WithLp.ofLp (Dynamics.intShift k x) j / h⌋ = ⌊WithLp.ofLp x j / h⌋ + m j := by
    rw [hdiv_shift j, Int.floor_add_intCast]
  have hcell : NumericalAnalysis.activeGridCell h (WithLp.ofLp (Dynamics.intShift k x)) =
      (NumericalAnalysis.activeGridCell h (WithLp.ofLp x)).image (fun z ↦ z + m) := by
    ext z
    rw [NumericalAnalysis.mem_activeGridCell_iff, Finset.mem_image]
    constructor
    · intro hz
      refine ⟨z - m, ?_, sub_add_cancel z m⟩
      rw [NumericalAnalysis.mem_activeGridCell_iff]
      intro j
      rcases hz j with h0 | h1
      · left; rw [Pi.sub_apply, h0, hfloor_shift j]; ring
      · right; rw [Pi.sub_apply, h1, hfloor_shift j]; ring
    · rintro ⟨w, hw, rfl⟩ j
      rw [NumericalAnalysis.mem_activeGridCell_iff] at hw
      rcases hw j with h0 | h1
      · left; rw [Pi.add_apply, h0, hfloor_shift j]
      · right; rw [Pi.add_apply, h1, hfloor_shift j]; ring
  have hhat (z : Fin d → ℤ) :
      NumericalAnalysis.gridTensorHat h (z + m) (WithLp.ofLp (Dynamics.intShift k x)) =
        NumericalAnalysis.gridTensorHat h z (WithLp.ofLp x) := by
    rw [NumericalAnalysis.gridTensorHat_def, NumericalAnalysis.gridTensorHat_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    have hx_j : WithLp.ofLp (Dynamics.intShift k x) j = WithLp.ofLp x j + (k j : ℝ) :=
      Dynamics.intShift_apply k x j
    have hm_j : ((z + m) j : ℝ) * h = (z j : ℝ) * h + (k j : ℝ) := by
      rw [Pi.add_apply]
      dsimp only [m, h]
      push_cast
      field_simp [hI_ne]
    rw [hx_j, hm_j]
    ring_nf
  dsimp only
  rw [NumericalAnalysis.gridTensorInterp_def, NumericalAnalysis.gridTensorInterp_def, hcell,
    Finset.sum_image (fun a _ b _ hab ↦ add_right_cancel hab)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hhat z, show ψ (z + m) = ψ z from hψ z k]

/-- `ℤ^d`-periodicity of the tensor-hat interpolant of a lifted grid function `gridLift I φ`. -/
theorem isLatticePeriodic_gridTensorInterp_gridLift {I : ℕ} [NeZero I]
    (φ : (Fin d → Fin I) → ℝ) :
    Dynamics.IsLatticePeriodic (fun x : EuclideanSpace ℝ (Fin d) ↦
      NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹) (gridLift I φ) (WithLp.ofLp x)) :=
  isLatticePeriodic_gridTensorInterp_of_periodic (fun z k ↦ gridLift_add_mul I φ z k)

/-- First-order `O(√d / I)` interpolation error on `EuclideanSpace ℝ (Fin d)` for any function
satisfying `|f x - f y| ≤ L * ‖x - y‖` with `0 ≤ L`. -/
theorem abs_gridTensorInterp_sub_le_of_lip_euclid {I : ℕ} [NeZero I] {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    |NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹)
        (fun z ↦ f (gridNodeVec d I z)) (WithLp.ofLp x) - f x| ≤
      L * Real.sqrt d * (I : ℝ)⁻¹ := by
  have hh : 0 < (I : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos I))
  have hconst : f x = NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹) (fun _ ↦ f x)
      (WithLp.ofLp x) :=
    (NumericalAnalysis.gridTensorInterp_const hh (f x) (WithLp.ofLp x)).symm
  rw [hconst]
  refine NumericalAnalysis.abs_gridTensorInterp_sub_le hh (fun z ↦ f (gridNodeVec d I z))
    (fun _ ↦ f x) (WithLp.ofLp x) fun z hz ↦ ?_
  calc
    |f (gridNodeVec d I z) - f x|
      ≤ L * ‖gridNodeVec d I z - x‖ := hf (gridNodeVec d I z) x
    _ ≤ L * (Real.sqrt d * (I : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (norm_gridNodeVec_sub_le_of_mem_activeGridCell hz) hL
    _ = L * Real.sqrt d * (I : ℝ)⁻¹ := by ring

/-- Evaluation of `gridLift I` on nodal samples of a `ℤ^d`-periodic function reproduces its
nodal values on all of `Fin d → ℤ`. -/
theorem gridLift_eval_gridNodeVec {I : ℕ} [NeZero I] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Dynamics.IsLatticePeriodic f) (z : Fin d → ℤ) :
    gridLift I (fun idx ↦ f (gridNodeVec d I (fun j ↦ (idx j : ℤ)))) z =
      f (gridNodeVec d I z) := by
  rw [gridLift_apply]
  let idx : Fin d → Fin I := fun j ↦ Fin.ofNat I (Int.natMod (z j) I)
  let k : Fin d → ℤ := fun j ↦ z j / (I : ℤ)
  have hz_eq : z = fun j ↦ (idx j : ℤ) + (I : ℤ) * k j := by
    ext j
    have hv : (idx j : ℤ) = z j % (I : ℤ) := val_finOfNat_natMod I (z j)
    dsimp only [k]
    rw [hv, Int.emod_add_mul_ediv]
  conv_rhs => rw [hz_eq, gridNodeVec_add_mul_intLattice]
  exact (hf (gridNodeVec d I (fun j ↦ (idx j : ℤ))) k).symm

/-- Nodal interpolation identity on `Fin d → ℤ` for `gridTensorInterp` of `gridLift I φ`. -/
theorem gridTensorInterp_gridLift_gridNodeVec {I : ℕ} [NeZero I]
    (φ : (Fin d → Fin I) → ℝ) (z : Fin d → ℤ) :
    NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹) (gridLift I φ)
        (WithLp.ofLp (gridNodeVec d I z)) = gridLift I φ z := by
  have hh : 0 < (I : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos I))
  rw [gridNodeVec_def]
  exact NumericalAnalysis.gridTensorInterp_gridNode hh (gridLift I φ) z

/-- Nodal interpolation identity on `Fin d → Fin I` for `gridTensorInterp` of `gridLift I φ`. -/
theorem gridTensorInterp_gridLift_fin {I : ℕ} [NeZero I]
    (φ : (Fin d → Fin I) → ℝ) (idx : Fin d → Fin I) :
    NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹) (gridLift I φ)
        (WithLp.ofLp (gridNodeVec d I (fun j ↦ (idx j : ℤ)))) = φ idx := by
  rw [gridTensorInterp_gridLift_gridNodeVec, gridLift_cast]

/-- First-order `O(√d / I)` interpolation error on `EuclideanSpace ℝ (Fin d)` for any
`LipschitzWith K` function `f`. -/
theorem abs_gridTensorInterp_sub_le_of_lipschitzWith_euclid {I : ℕ} [NeZero I] {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f)
    (x : EuclideanSpace ℝ (Fin d)) :
    |NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹)
        (fun z ↦ f (gridNodeVec d I z)) (WithLp.ofLp x) - f x| ≤
      (K : ℝ) * Real.sqrt d * (I : ℝ)⁻¹ :=
  abs_gridTensorInterp_sub_le_of_lip_euclid K.coe_nonneg
    (fun u v ↦ by simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul u v) x

/-- Combined nodal perturbation and $\mathbb{Q}_1$ interpolation error bound for `gridLift I φ`
approximating a `ℤ^d`-periodic `LipschitzWith K` function `f`. -/
theorem abs_gridTensorInterp_gridLift_sub_le_of_lipschitzWith {I : ℕ} [NeZero I] {K : ℝ≥0}
    {M : ℝ} {φ : (Fin d → Fin I) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_per : Dynamics.IsLatticePeriodic f) (hf_lip : LipschitzWith K f)
    (hnode : ∀ idx : Fin d → Fin I, |φ idx - f (gridNodeVec d I (fun j ↦ (idx j : ℤ)))| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    |NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹) (gridLift I φ) (WithLp.ofLp x) - f x| ≤
      M + (K : ℝ) * Real.sqrt d * (I : ℝ)⁻¹ := by
  have hh : 0 < (I : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos I))
  have h1 : |NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹) (gridLift I φ) (WithLp.ofLp x) -
      NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹)
        (fun z ↦ f (gridNodeVec d I z)) (WithLp.ofLp x)| ≤ M := by
    refine NumericalAnalysis.abs_gridTensorInterp_sub_le hh (gridLift I φ)
      (fun z ↦ f (gridNodeVec d I z)) (WithLp.ofLp x) fun z _ ↦ ?_
    rw [← gridLift_eval_gridNodeVec hf_per z, gridLift_apply, gridLift_apply]
    exact hnode _
  have h2 := abs_gridTensorInterp_sub_le_of_lipschitzWith_euclid (I := I) hf_lip x
  have htri := abs_sub_le
    (NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹) (gridLift I φ) (WithLp.ofLp x))
    (NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹)
      (fun z ↦ f (gridNodeVec d I z)) (WithLp.ofLp x))
    (f x)
  linarith

end PeriodicGrid

/-! ### Fully Discrete Finite-Difference Scheme and Nodal Coincidence -/

section FullyDiscreteFD

variable {d : ℕ}

/-- Vector forward finite-difference operator modulo `I` on the periodic grid `Fin d → Fin I`. -/
def gridFwdDiffVec (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ)
    (idx : Fin d → Fin I) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (gridLift I φ (fun j ↦ if j = i then (idx j : ℤ) + 1 else (idx j : ℤ)) - φ idx) /
      (I : ℝ)⁻¹

lemma gridFwdDiffVec_def (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ) :
    gridFwdDiffVec I φ = fun idx ↦ WithLp.toLp 2 fun i ↦
      (gridLift I φ (fun j ↦ if j = i then (idx j : ℤ) + 1 else (idx j : ℤ)) - φ idx) /
        (I : ℝ)⁻¹ := by
  ext idx i; rw [gridFwdDiffVec]

@[simp, grind =]
lemma gridFwdDiffVec_apply (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ)
    (idx : Fin d → Fin I) (i : Fin d) :
    gridFwdDiffVec I φ idx i =
      (gridLift I φ (fun j ↦ if j = i then (idx j : ℤ) + 1 else (idx j : ℤ)) - φ idx) /
        (I : ℝ)⁻¹ := by
  rw [gridFwdDiffVec_def]

/-- Vector backward finite-difference operator modulo `I` on the periodic grid `Fin d → Fin I`. -/
def gridBwdDiffVec (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ)
    (idx : Fin d → Fin I) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (φ idx - gridLift I φ (fun j ↦ if j = i then (idx j : ℤ) - 1 else (idx j : ℤ))) /
      (I : ℝ)⁻¹

lemma gridBwdDiffVec_def (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ) :
    gridBwdDiffVec I φ = fun idx ↦ WithLp.toLp 2 fun i ↦
      (φ idx - gridLift I φ (fun j ↦ if j = i then (idx j : ℤ) - 1 else (idx j : ℤ))) /
        (I : ℝ)⁻¹ := by
  ext idx i; rw [gridBwdDiffVec]

@[simp, grind =]
lemma gridBwdDiffVec_apply (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ)
    (idx : Fin d → Fin I) (i : Fin d) :
    gridBwdDiffVec I φ idx i =
      (φ idx - gridLift I φ (fun j ↦ if j = i then (idx j : ℤ) - 1 else (idx j : ℤ))) /
        (I : ℝ)⁻¹ := by
  rw [gridBwdDiffVec_def]

/-- Single explicit update step of the fully discrete finite-difference scheme
`\eqref{HJ_app_fully_d}` on the periodic grid `Fin d → Fin I`. -/
def gridFDStep (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (I : ℕ) [NeZero I] (dt : ℝ) (φ : (Fin d → Fin I) → ℝ) (idx : Fin d → Fin I) : ℝ :=
  φ idx - dt * F (-gridFwdDiffVec I φ idx, gridBwdDiffVec I φ idx)

lemma gridFDStep_def (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (I : ℕ) [NeZero I] (dt : ℝ) (φ : (Fin d → Fin I) → ℝ) :
    gridFDStep F I dt φ = fun idx ↦
      φ idx - dt * F (-gridFwdDiffVec I φ idx, gridBwdDiffVec I φ idx) := by
  ext idx; rw [gridFDStep]

@[simp, grind =]
lemma gridFDStep_apply (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (I : ℕ) [NeZero I] (dt : ℝ) (φ : (Fin d → Fin I) → ℝ) (idx : Fin d → Fin I) :
    gridFDStep F I dt φ idx =
      φ idx - dt * F (-gridFwdDiffVec I φ idx, gridBwdDiffVec I φ idx) := by
  rw [gridFDStep_def]

/-- Grid iterates `\tilde u_n^\varepsilon` (`n : ℕ`) of the fully discrete finite-difference
scheme `\eqref{HJ_app_fully_d}` on `Fin d → Fin I`. -/
def gridFDScheme (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) :
    ℕ → (Fin d → Fin I) → ℝ
  | 0 => fun idx ↦ g (gridNodeVec d I (fun j ↦ (idx j : ℤ)))
  | n + 1 => gridFDStep F I dt (gridFDScheme F g I dt n)

lemma gridFDScheme_zero (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) :
    gridFDScheme F g I dt 0 = fun idx ↦ g (gridNodeVec d I (fun j ↦ (idx j : ℤ))) := by
  rw [gridFDScheme]

@[simp, grind =]
lemma gridFDScheme_zero_apply (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) (idx : Fin d → Fin I) :
    gridFDScheme F g I dt 0 idx = g (gridNodeVec d I (fun j ↦ (idx j : ℤ))) := by
  rw [gridFDScheme_zero]

@[simp, grind =]
lemma gridFDScheme_succ (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) (n : ℕ) :
    gridFDScheme F g I dt (n + 1) = gridFDStep F I dt (gridFDScheme F g I dt n) := by
  rw [gridFDScheme]

lemma gridFDScheme_succ_apply (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) (n : ℕ)
    (idx : Fin d → Fin I) :
    gridFDScheme F g I dt (n + 1) idx = gridFDScheme F g I dt n idx -
      dt * F (-gridFwdDiffVec I (gridFDScheme F g I dt n) idx,
        gridBwdDiffVec I (gridFDScheme F g I dt n) idx) := by
  rw [gridFDScheme_succ, gridFDStep_apply]

/-- Pointwise grid equation matching `\eqref{HJ_app_fully_d}`:
`\tilde u_{n+1}^\varepsilon(x_i) - \tilde u_n^\varepsilon(x_i) +
  \Delta t\,F(-\delta_h \tilde u_n^\varepsilon(x_i), \delta_{-h} \tilde u_n^\varepsilon(x_i))
  = 0`. -/
theorem gridFDScheme_succ_sub (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) (n : ℕ)
    (idx : Fin d → Fin I) :
    gridFDScheme F g I dt (n + 1) idx - gridFDScheme F g I dt n idx +
      dt * F (-gridFwdDiffVec I (gridFDScheme F g I dt n) idx,
        gridBwdDiffVec I (gridFDScheme F g I dt n) idx) = 0 := by
  rw [gridFDScheme_succ_apply]; ring

/-- Continuous piecewise-multilinear interpolant
`\tilde u_n^\varepsilon = \mathcal{I}[\tilde u_n^\varepsilon]` (`\eqref{FD_sol}`, lines 538–547)
of the fully discrete finite-difference grid iterates. -/
def fullyDiscreteFD (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹)
    (gridLift I (gridFDScheme F g I dt n)) (WithLp.ofLp x)

lemma fullyDiscreteFD_def (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) (n : ℕ) :
    fullyDiscreteFD F g I dt n = fun x ↦
      NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹)
        (gridLift I (gridFDScheme F g I dt n)) (WithLp.ofLp x) := by
  ext x; rw [fullyDiscreteFD]

@[simp, grind =]
lemma fullyDiscreteFD_apply (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fullyDiscreteFD F g I dt n x =
      NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹)
        (gridLift I (gridFDScheme F g I dt n)) (WithLp.ofLp x) := by
  rw [fullyDiscreteFD_def]

theorem fullyDiscreteFD_gridNodeVec (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) (n : ℕ) (z : Fin d → ℤ) :
    fullyDiscreteFD F g I dt n (gridNodeVec d I z) =
      gridLift I (gridFDScheme F g I dt n) z := by
  rw [fullyDiscreteFD_apply]
  exact gridTensorInterp_gridLift_gridNodeVec (gridFDScheme F g I dt n) z

theorem fullyDiscreteFD_gridNodeVec_fin
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) (n : ℕ)
    (idx : Fin d → Fin I) :
    fullyDiscreteFD F g I dt n (gridNodeVec d I (fun j ↦ (idx j : ℤ))) =
      gridFDScheme F g I dt n idx := by
  rw [fullyDiscreteFD_gridNodeVec, gridLift_cast]

theorem isLatticePeriodic_fullyDiscreteFD
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) (n : ℕ) :
    Dynamics.IsLatticePeriodic (fullyDiscreteFD F g I dt n) := by
  simpa only [fullyDiscreteFD_def] using
    isLatticePeriodic_gridTensorInterp_gridLift (gridFDScheme F g I dt n)

theorem continuous_fullyDiscreteFD
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ) (n : ℕ) :
    Continuous (fullyDiscreteFD F g I dt n) := by
  simpa only [fullyDiscreteFD_def] using
    continuous_gridTensorInterp_gridLift (gridFDScheme F g I dt n)

private lemma gridFwdDiffVec_eq_fwdDiffVec {I : ℕ} [NeZero I]
    {φ : (Fin d → Fin I) → ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoinc : ∀ z : Fin d → ℤ, gridLift I φ z = v (gridNodeVec d I z)) (z : Fin d → ℤ) :
    gridFwdDiffVec I φ (fun j ↦ Fin.ofNat I (Int.natMod (z j) I)) =
      fwdDiffVec ((I : ℝ)⁻¹) v (gridNodeVec d I z) := by
  let idx : Fin d → Fin I := fun j ↦ Fin.ofNat I (Int.natMod (z j) I)
  have hmod (i j : Fin d) :
      (if j = i then (idx j : ℤ) + 1 else (idx j : ℤ)) % (I : ℤ) =
        (if j = i then z j + 1 else z j) % (I : ℤ) := by
    by_cases hji : j = i
    · subst hji
      have hv : (idx j : ℤ) = z j % (I : ℤ) := val_finOfNat_natMod I (z j)
      simp only [↓reduceIte, hv]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    · have hv : (idx j : ℤ) = z j % (I : ℤ) := val_finOfNat_natMod I (z j)
      simp only [hji, ↓reduceIte, hv, Int.emod_emod]
  ext i
  rw [gridFwdDiffVec_apply, fwdDiffVec_apply, Dynamics.coordFwdDiff_apply,
    gridNodeVec_add_single_one, gridLift_congr_emod φ (hmod i),
    hcoinc (fun j ↦ if j = i then z j + 1 else z j)]
  have h0 : φ idx = v (gridNodeVec d I z) := by
    have h1 : φ idx = gridLift I φ z := by rw [gridLift_apply]
    rw [h1, hcoinc z]
  rw [h0]

private lemma gridBwdDiffVec_eq_bwdDiffVec {I : ℕ} [NeZero I]
    {φ : (Fin d → Fin I) → ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoinc : ∀ z : Fin d → ℤ, gridLift I φ z = v (gridNodeVec d I z)) (z : Fin d → ℤ) :
    gridBwdDiffVec I φ (fun j ↦ Fin.ofNat I (Int.natMod (z j) I)) =
      bwdDiffVec ((I : ℝ)⁻¹) v (gridNodeVec d I z) := by
  let idx : Fin d → Fin I := fun j ↦ Fin.ofNat I (Int.natMod (z j) I)
  have hmod (i j : Fin d) :
      (if j = i then (idx j : ℤ) - 1 else (idx j : ℤ)) % (I : ℤ) =
        (if j = i then z j - 1 else z j) % (I : ℤ) := by
    by_cases hji : j = i
    · subst hji
      have hv : (idx j : ℤ) = z j % (I : ℤ) := val_finOfNat_natMod I (z j)
      simp only [↓reduceIte, hv]
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    · have hv : (idx j : ℤ) = z j % (I : ℤ) := val_finOfNat_natMod I (z j)
      simp only [hji, ↓reduceIte, hv, Int.emod_emod]
  ext i
  rw [gridBwdDiffVec_apply, bwdDiffVec_apply, Dynamics.coordBwdDiff_apply,
    gridNodeVec_sub_single_one, gridLift_congr_emod φ (hmod i),
    hcoinc (fun j ↦ if j = i then z j - 1 else z j)]
  have h0 : φ idx = v (gridNodeVec d I z) := by
    have h1 : φ idx = gridLift I φ z := by rw [gridLift_apply]
    rw [h1, hcoinc z]
  rw [h0]

/-- Exact nodal coincidence between the fully discrete finite-difference grid iterates and the
semi-discrete finite-difference scheme: `\tilde u_n^\varepsilon(x_z) = u_n^\varepsilon(x_z)`
for every `n : ℕ` and every integer lattice point `z : Fin d → ℤ`. -/
theorem gridLift_gridFDScheme_eq_fdScheme
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Dynamics.IsLatticePeriodic g)
    (I : ℕ) [NeZero I] (dt : ℝ) (n : ℕ) (z : Fin d → ℤ) :
    gridLift I (gridFDScheme F g I dt n) z =
      fdScheme F g ((I : ℝ)⁻¹) dt n (gridNodeVec d I z) := by
  induction n generalizing z with
  | zero =>
    rw [gridFDScheme_zero, fdScheme_zero]
    exact gridLift_eval_gridNodeVec hg z
  | succ n ih =>
    let idx : Fin d → Fin I := fun j ↦ Fin.ofNat I (Int.natMod (z j) I)
    rw [gridLift_apply, gridFDScheme_succ_apply, fdScheme_succ_apply]
    have h0 : gridFDScheme F g I dt n idx =
        fdScheme F g ((I : ℝ)⁻¹) dt n (gridNodeVec d I z) := by
      rw [← ih z, gridLift_apply]
    have hfwd := gridFwdDiffVec_eq_fwdDiffVec ih z
    have hbwd := gridBwdDiffVec_eq_bwdDiffVec ih z
    change gridFDScheme F g I dt n idx -
        dt * F (-gridFwdDiffVec I (gridFDScheme F g I dt n) idx,
          gridBwdDiffVec I (gridFDScheme F g I dt n) idx) = _
    rw [h0, hfwd, hbwd]

theorem fullyDiscreteFD_eq_gridTensorInterp_fdScheme
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Dynamics.IsLatticePeriodic g)
    (I : ℕ) [NeZero I] (dt : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    fullyDiscreteFD F g I dt n x = NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹)
      (fun z ↦ fdScheme F g ((I : ℝ)⁻¹) dt n (gridNodeVec d I z)) (WithLp.ofLp x) := by
  rw [fullyDiscreteFD_apply]
  congr 1
  ext z
  exact gridLift_gridFDScheme_eq_fdScheme F hg I dt n z

end FullyDiscreteFD

/-! ### Proposition 2.8, Remark 2.9, and Corollary 2.10 -/

section ConvergenceEstimates

variable {d : ℕ}

/-- **Proposition 2.8 (`\label{prop:stima_semi_fully}`, lines 549–574)**: Uniform $L^\infty$
error `|u_n^ε(x) - \tilde u_n^ε(x)| ≤ Kg * √d / I` between the semi-discrete and fully discrete
finite-difference schemes. -/
theorem prop_stima_semi_fully {d I : ℕ} [NeZero I] {Kg Cg : ℝ≥0} {R dt : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsPaperInitialDatum Kg Cg g) (hKg : (Kg : ℝ) ≤ R)
    (hmono : IsMonotoneFDScheme R ((I : ℝ)⁻¹) dt F) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |fdScheme F g ((I : ℝ)⁻¹) dt n x - fullyDiscreteFD F g I dt n x| ≤
      (Kg : ℝ) * Real.sqrt d * ((I : ℝ)⁻¹) := by
  rw [fullyDiscreteFD_eq_gridTensorInterp_fdScheme F hg.isLatticePeriodic I dt n x,
    abs_sub_comm]
  exact abs_gridTensorInterp_sub_le_of_lipschitzWith_euclid
    (lipschitzWith_fdScheme hmono hg.lipschitzWith hKg n) x

/-- Essential-supremum (`eLpNorm ... ⊤`) version of Proposition 2.8 on `fundamentalCube d`. -/
theorem prop_stima_semi_fully_eLpNorm {d I : ℕ} [NeZero I] {Kg Cg : ℝ≥0} {R dt : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsPaperInitialDatum Kg Cg g) (hKg : (Kg : ℝ) ≤ R)
    (hmono : IsMonotoneFDScheme R ((I : ℝ)⁻¹) dt F) (n : ℕ) :
    eLpNorm (fun x ↦ fdScheme F g ((I : ℝ)⁻¹) dt n x - fullyDiscreteFD F g I dt n x) ⊤
        (volume.restrict (Dynamics.fundamentalCube d)) ≤
      ENNReal.ofReal ((Kg : ℝ) * Real.sqrt d * ((I : ℝ)⁻¹)) := by
  have hcont : Continuous
      (fun x ↦ fdScheme F g ((I : ℝ)⁻¹) dt n x - fullyDiscreteFD F g I dt n x) :=
    (lipschitzWith_fdScheme hmono hg.lipschitzWith hKg n).continuous.sub
      (continuous_fullyDiscreteFD F g I dt n)
  exact (eLpNorm_le_of_ae_bound hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact prop_stima_semi_fully hg hKg hmono n x)).trans_eq (by simp)

private lemma inv_natCast_le_one (I : ℕ) [NeZero I] : (I : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le)

private lemma inv_natCast_le_sqrt_add {I : ℕ} [NeZero I] {dt : ℝ} (hdt : 0 ≤ dt) :
    (I : ℝ)⁻¹ ≤ Real.sqrt ((I : ℝ)⁻¹ + dt) := by
  have hh_nn : 0 ≤ (I : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg I)
  have hh_sq : ((I : ℝ)⁻¹) ^ 2 ≤ (I : ℝ)⁻¹ := by
    nlinarith [inv_natCast_le_one I]
  exact Real.le_sqrt_of_sq_le (hh_sq.trans (le_add_of_nonneg_right hdt))

/-- **Remark 2.9 (lines 575–577): Fully Discrete $L^\infty$ Convergence Rate
`O((h + Δt)^{1/2})`**. -/
theorem rem_fully_fd_Linfty {d : ℕ} {Kg Cg : ℝ≥0} {R T : ℝ}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g)
    (hF : IsNumericalHamiltonian H F) (hKg : (Kg : ℝ) ≤ R) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I N : ℕ} [NeZero I] {dt : ℝ}, (N : ℝ) * dt = T →
        IsMonotoneFDScheme R ((I : ℝ)⁻¹) dt F →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsForwardHJViscositySolution H g T u →
          ∀ n : ℕ, n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
            |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x| ≤
              C * Real.sqrt ((I : ℝ)⁻¹ + dt) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := thm_Linfty_estimate hH hg hF hKg hT
  let C : ℝ := C₀ + (Kg : ℝ) * Real.sqrt d
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ (Kg : ℝ) * Real.sqrt d := by positivity
    linarith
  refine ⟨C, hC_pos, fun {I N} _ {dt} hNT hM u hu n hn x ↦ ?_⟩
  have hsemi := prop_stima_semi_fully hg hKg hM n x
  rw [abs_sub_comm] at hsemi
  have hcont := hC₀ hNT hM u hu n hn x
  have htri := abs_sub_le (fullyDiscreteFD F g I dt n x) (fdScheme F g ((I : ℝ)⁻¹) dt n x)
    (u ((n : ℝ) * dt) x)
  have hh_sqrt := inv_natCast_le_sqrt_add (I := I) hM.dt_pos.le
  calc
    |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x|
      ≤ (Kg : ℝ) * Real.sqrt d * ((I : ℝ)⁻¹) + C₀ * Real.sqrt ((I : ℝ)⁻¹ + dt) := by linarith
    _ ≤ (Kg : ℝ) * Real.sqrt d * Real.sqrt ((I : ℝ)⁻¹ + dt) +
          C₀ * Real.sqrt ((I : ℝ)⁻¹ + dt) := by
        gcongr
    _ = C * Real.sqrt ((I : ℝ)⁻¹ + dt) := by dsimp only [C]; ring

private lemma continuous_fullyDiscreteFD_sub_visc {R T dt : ℝ} {I N : ℕ} [NeZero I]
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hNT : (N : ℝ) * dt = T) (hM : IsMonotoneFDScheme R ((I : ℝ)⁻¹) dt F)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsForwardHJViscositySolution H g T u)
    {n : ℕ} (hn : n ≤ N) :
    Continuous (fun x ↦ fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x) := by
  have hn_mem : (n : ℝ) * dt ∈ Set.Icc 0 T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg n) hM.dt_pos.le, ?_⟩
    rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hM.dt_pos.le
  have hcont_u : Continuous (u ((n : ℝ) * dt)) :=
    (isForwardHJViscositySolution_iff.mp hu).1.comp_continuous
      (continuous_const.prodMk continuous_id) fun x ↦ ⟨hn_mem, trivial⟩
  exact (continuous_fullyDiscreteFD F g I dt n).sub hcont_u

/-- **Corollary 2.10 (`\label{stima_ fully_L1}`, lines 580–589): Fully Discrete $L^1$ Convergence
Rate `O(h + Δt)`**. -/
theorem cor_stima_fully_fd_L1 {d : ℕ} {Kg Cg : ℝ≥0} {R T : ℝ}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g)
    (hF : IsNumericalHamiltonian H F) (hKg : (Kg : ℝ) ≤ R) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I N : ℕ} [NeZero I] {dt : ℝ}, (N : ℝ) * dt = T →
        IsMonotoneFDScheme R ((I : ℝ)⁻¹) dt F →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsForwardHJViscositySolution H g T u →
          ∀ n : ℕ, n ≤ N →
            ∫ x in Dynamics.fundamentalCube d,
              |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x| ≤ C * ((I : ℝ)⁻¹ + dt) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := thm_stima_L1_finitediff hH hg hF hKg hT
  let C : ℝ := C₁ + (Kg : ℝ) * Real.sqrt d
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ (Kg : ℝ) * Real.sqrt d := by positivity
    linarith
  refine ⟨C, hC_pos, fun {I N} _ {dt} hNT hM u hu n hn ↦ ?_⟩
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ |fullyDiscreteFD F g I dt n x - fdScheme F g ((I : ℝ)⁻¹) dt n x|
  let f₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ |fdScheme F g ((I : ℝ)⁻¹) dt n x - u ((n : ℝ) * dt) x|
  have hc_fd : Continuous (fdScheme F g ((I : ℝ)⁻¹) dt n) :=
    (lipschitzWith_fdScheme hM hg.lipschitzWith hKg n).continuous
  have hc_u : Continuous (u ((n : ℝ) * dt)) := by
    have hn_mem : (n : ℝ) * dt ∈ Set.Icc 0 T := by
      refine ⟨mul_nonneg (Nat.cast_nonneg n) hM.dt_pos.le, ?_⟩
      rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hM.dt_pos.le
    exact (isForwardHJViscositySolution_iff.mp hu).1.comp_continuous
      (continuous_const.prodMk continuous_id) fun x ↦ ⟨hn_mem, trivial⟩
  have hc_err : Continuous (fun x ↦ |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x|) :=
    (continuous_fullyDiscreteFD_sub_visc hNT hM hu hn).abs
  have hc_f₁ : Continuous f₁ :=
    ((continuous_fullyDiscreteFD F g I dt n).sub hc_fd).abs
  have hc_f₂ : Continuous f₂ := (hc_fd.sub hc_u).abs
  have hint (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Continuous φ) :
      IntegrableOn φ (Dynamics.fundamentalCube d) volume := by
    rw [IntegrableOn, Dynamics.fundamentalCube_def, ← MeasureTheory.unitCubeIco_def,
      volume_restrict_unitCubeIco_eq]
    exact hφ.continuousOn.integrableOn_compact (isCompact_unitCube d)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x| ≤ f₁ x + f₂ x := fun x ↦ by
    dsimp only [f₁, f₂]
    exact abs_sub_le (fullyDiscreteFD F g I dt n x) (fdScheme F g ((I : ℝ)⁻¹) dt n x)
      (u ((n : ℝ) * dt) x)
  have hf₁_int : ∫ x in Dynamics.fundamentalCube d, f₁ x ≤
      (Kg : ℝ) * Real.sqrt d * ((I : ℝ)⁻¹) := by
    calc
      ∫ x in Dynamics.fundamentalCube d, f₁ x
        ≤ ∫ _x in Dynamics.fundamentalCube d, ((Kg : ℝ) * Real.sqrt d * ((I : ℝ)⁻¹)) :=
          integral_mono (hint f₁ hc_f₁) (integrableOn_const (hs := by
            rw [Dynamics.volume_fundamentalCube]; exact ENNReal.one_ne_top)) fun x ↦ by
            dsimp only [f₁]
            rw [abs_sub_comm]
            exact prop_stima_semi_fully hg hKg hM n x
      _ = (Kg : ℝ) * Real.sqrt d * ((I : ℝ)⁻¹) := by
          rw [setIntegral_const, Measure.real_def, Dynamics.volume_fundamentalCube,
            ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hf₂_int : ∫ x in Dynamics.fundamentalCube d, f₂ x ≤ C₁ * ((I : ℝ)⁻¹ + dt) :=
    hC₁ hNT hM u hu n hn
  have hle_sum : ∫ x in Dynamics.fundamentalCube d,
        |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x| ≤
      (∫ x in Dynamics.fundamentalCube d, f₁ x) + ∫ x in Dynamics.fundamentalCube d, f₂ x := by
    refine (integral_mono (hint _ hc_err) ((hint f₁ hc_f₁).add (hint f₂ hc_f₂)) hpt).trans_eq ?_
    exact integral_add (hint f₁ hc_f₁) (hint f₂ hc_f₂)
  have hinv_le : (I : ℝ)⁻¹ ≤ (I : ℝ)⁻¹ + dt := le_add_of_nonneg_right hM.dt_pos.le
  calc
    ∫ x in Dynamics.fundamentalCube d, |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x|
      ≤ (Kg : ℝ) * Real.sqrt d * ((I : ℝ)⁻¹) + C₁ * ((I : ℝ)⁻¹ + dt) := by linarith
    _ ≤ (Kg : ℝ) * Real.sqrt d * ((I : ℝ)⁻¹ + dt) + C₁ * ((I : ℝ)⁻¹ + dt) := by
        gcongr
    _ = C * ((I : ℝ)⁻¹ + dt) := by dsimp only [C]; ring

/-- `eLpNorm ... 1` version of Corollary 2.10 on `fundamentalCube d`:
`‖\tilde u_n^\varepsilon - u(\cdot, n \Delta t)‖_{L^1(\mathbb{T}^d)} \le C (h + \Delta t)`. -/
theorem cor_stima_fully_fd_L1_eLpNorm {d : ℕ} {Kg Cg : ℝ≥0} {R T : ℝ}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g)
    (hF : IsNumericalHamiltonian H F) (hKg : (Kg : ℝ) ≤ R) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I N : ℕ} [NeZero I] {dt : ℝ}, (N : ℝ) * dt = T →
        IsMonotoneFDScheme R ((I : ℝ)⁻¹) dt F →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsForwardHJViscositySolution H g T u →
          ∀ n : ℕ, n ≤ N →
            eLpNorm (fun x ↦ fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x) 1
                (volume.restrict (Dynamics.fundamentalCube d)) ≤
              ENNReal.ofReal (C * ((I : ℝ)⁻¹ + dt)) := by
  obtain ⟨C, hC_pos, hC⟩ := cor_stima_fully_fd_L1 hH hg hF hKg hT
  refine ⟨C, hC_pos, fun {I N} _ {dt} hNT hM u hu n hn ↦ ?_⟩
  have hcont := continuous_fullyDiscreteFD_sub_visc hNT hM hu hn
  have hint : IntegrableOn (fun x ↦ |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x|)
      (Dynamics.fundamentalCube d) volume := by
    rw [IntegrableOn, Dynamics.fundamentalCube_def, ← MeasureTheory.unitCubeIco_def,
      volume_restrict_unitCubeIco_eq]
    exact hcont.abs.continuousOn.integrableOn_compact (isCompact_unitCube d)
  rw [eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable]
  have hlin : (∫⁻ x in Dynamics.fundamentalCube d,
        ‖fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x‖ₑ) =
      ENNReal.ofReal (∫ x in Dynamics.fundamentalCube d,
        |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x|) := by
    have heq : (fun x ↦ ‖fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x‖ₑ) =
        fun x ↦ ENNReal.ofReal |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x| := by
      ext x; exact Real.eNorm_eq_ofReal_abs _
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  rw [hlin]
  exact ENNReal.ofReal_le_ofReal (hC hNT hM u hu n hn)

/-- **Corollary 2.10 (Fully Discrete $L^p$ Rate, lines 585–589)**:
For all `p ∈ [1, ∞]`, `‖\tilde u_n^\varepsilon - u(\cdot, n \Delta t)‖_{L^p(\mathbb{T}^d)}
\le C (1/I + \Delta t)^{1/2 + 1/(2p)}`. -/
theorem cor_stima_fully_fd_Lp {d : ℕ} {Kg Cg : ℝ≥0} {R T : ℝ}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g)
    (hF : IsNumericalHamiltonian H F) (hKg : (Kg : ℝ) ≤ R) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        ∀ {I N : ℕ} [NeZero I] {dt : ℝ}, (N : ℝ) * dt = T →
          IsMonotoneFDScheme R ((I : ℝ)⁻¹) dt F →
          ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsForwardHJViscositySolution H g T u →
            ∀ n : ℕ, n ≤ N →
              eLpNorm (fun x ↦ fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x) p
                  (volume.restrict (Dynamics.fundamentalCube d)) ≤
                ENNReal.ofReal (C * ((I : ℝ)⁻¹ + dt) ^ (1 / 2 + 1 / (2 * p.toReal))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := cor_stima_fully_fd_L1 hH hg hF hKg hT
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := rem_fully_fd_Linfty hH hg hF hKg hT
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_max_of_lt_left hC₁_pos
  refine ⟨C, hC_pos, fun p hp {I N} _ {dt} hNT hM u hu n hn ↦ ?_⟩
  have hε_pos : 0 < (I : ℝ)⁻¹ + dt := add_pos hM.h_pos hM.dt_pos
  have hcont := continuous_fullyDiscreteFD_sub_visc hNT hM hu hn
  have hl1 : ∫ x in Dynamics.fundamentalCube d,
      |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x| ≤ C * ((I : ℝ)⁻¹ + dt) :=
    (hC₁ hNT hM u hu n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hε_pos.le)
  have hlinf : ∀ x, |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x| ≤
      C * ((I : ℝ)⁻¹ + dt) ^ (1 / 2 : ℝ) := fun x ↦ by
    rw [← Real.sqrt_eq_rpow]
    exact (hC₂ hNT hM u hu n hn x).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.sqrt_nonneg _))
  have hinterp := eLpNorm_fundamentalCube_le_of_l1_linf hp hcont.aestronglyMeasurable
    (mul_nonneg hC_pos.le hε_pos.le)
    (mul_nonneg hC_pos.le (Real.rpow_nonneg hε_pos.le _)) hl1 hlinf
  refine hinterp.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  set r : ℝ := p.toReal⁻¹
  rw [Real.mul_rpow hC_pos.le hε_pos.le,
    Real.mul_rpow hC_pos.le (Real.rpow_nonneg hε_pos.le _),
    ← Real.rpow_mul hε_pos.le]
  calc
    C ^ r * ((I : ℝ)⁻¹ + dt) ^ r *
        (C ^ (1 - r) * ((I : ℝ)⁻¹ + dt) ^ ((1 / 2 : ℝ) * (1 - r)))
      = (C ^ r * C ^ (1 - r)) *
          (((I : ℝ)⁻¹ + dt) ^ r * ((I : ℝ)⁻¹ + dt) ^ ((1 / 2 : ℝ) * (1 - r))) := by ring
    _ = C ^ (r + (1 - r)) * ((I : ℝ)⁻¹ + dt) ^ (r + (1 / 2 : ℝ) * (1 - r)) := by
        rw [← Real.rpow_add hC_pos, ← Real.rpow_add hε_pos]
    _ = C * ((I : ℝ)⁻¹ + dt) ^ (1 / 2 + 1 / (2 * p.toReal)) := by
        rw [show r + (1 - r) = 1 by ring, Real.rpow_one]
        congr 2
        dsimp only [r]
        rw [div_eq_mul_inv (1 : ℝ) (2 * p.toReal), mul_inv, one_mul]
        ring

/-- Combined statement of **Corollary 2.10** with a single uniform constant `C > 0` for both the
$L^1$ bound (`\eqref{stima_ fully_L1}`) and the $L^p$ bounds (`1 ≤ p ≤ ∞`). -/
theorem cor_stima_fully_fd {d : ℕ} {Kg Cg : ℝ≥0} {R T : ℝ}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g)
    (hF : IsNumericalHamiltonian H F) (hKg : (Kg : ℝ) ≤ R) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I N : ℕ} [NeZero I] {dt : ℝ}, (N : ℝ) * dt = T →
        IsMonotoneFDScheme R ((I : ℝ)⁻¹) dt F →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsForwardHJViscositySolution H g T u →
          ∀ n : ℕ, n ≤ N →
            (∫ x in Dynamics.fundamentalCube d,
                |fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x| ≤
              C * ((I : ℝ)⁻¹ + dt)) ∧
            (∀ p : ℝ≥0∞, 1 ≤ p →
              eLpNorm (fun x ↦ fullyDiscreteFD F g I dt n x - u ((n : ℝ) * dt) x) p
                  (volume.restrict (Dynamics.fundamentalCube d)) ≤
                ENNReal.ofReal
                  (C * ((I : ℝ)⁻¹ + dt) ^ (1 / 2 + 1 / (2 * p.toReal)))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := cor_stima_fully_fd_L1 hH hg hF hKg hT
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := cor_stima_fully_fd_Lp hH hg hF hKg hT
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_max_of_lt_left hC₁_pos
  refine ⟨C, hC_pos, fun {I N} _ {dt} hNT hM u hu n hn ↦ ⟨?_, fun p hp ↦ ?_⟩⟩
  · exact (hC₁ hNT hM u hu n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (add_pos hM.h_pos hM.dt_pos).le)
  · refine (hC₂ p hp hNT hM u hu n hn).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
      (Real.rpow_nonneg (add_pos hM.h_pos hM.dt_pos).le _)

end ConvergenceEstimates

end Papers.arxiv_2512_24051
