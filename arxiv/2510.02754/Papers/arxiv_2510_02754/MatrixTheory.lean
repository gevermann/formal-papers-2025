module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Papers.arxiv_2510_02754.ThetaSets

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Restricted Vertical Scaling Matrices, Irreducibility, and Spectral Radius Convergence

Formalizes the interval extrema helpers `absSupOn` and `absInfOn`, the upper and lower vertical
scaling matrices $\overline{M}_{r,k}$, $\underline{M}_{r,k}$ and their restricted and starred
counterparts $\overline{M}_{r,k}|_{\Theta_{r,k}}$, $\underline{M}_{r,k}|_{\Theta_{r,k}}$,
$\overline{M}_{r,k}^*$, $\underline{M}_{r,k}^*$, connectivity and irreducibility (`lem3.3` and
`thm:irr`), spectral radius transfer (`lem:new-eq` and `lem:3-rho-key-lem-1`), and monotonicity and
convergence (`thm:rho-up-sub`).

## Main declarations

- `Papers.arxiv_2510_02754.absSupOn`, `Papers.arxiv_2510_02754.absInfOn`
- `Papers.arxiv_2510_02754.GenAffineRFIF.upperMatrix`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.lowerMatrix`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.restrictedUpperMatrix`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.restrictedLowerMatrix`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperStarMatrix`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.lowerStarMatrix`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.omegaTilde`
- `Papers.arxiv_2510_02754.GenAffineRFIF.exists_chain_thetaSet`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.isIrreducible_restrictedLowerMatrix_of_ne_zero`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.isIrreducible_restrictedUpperMatrix_of_ne_zero`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.isIrreducible_restrictedMatrix_eventually_of_ne_zero`
- `Papers.arxiv_2510_02754.GenAffineRFIF.perronRoot_submatrixClass_upperStarMatrix_thetaTilde_eq`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.perronRoot_submatrixClass_upperMatrix_eq_omegaTilde`
- `Papers.arxiv_2510_02754.GenAffineRFIF.perronRoot_restrictedUpperMatrix_antitone`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.upperRho`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.tendsto_perronRoot_restrictedUpperMatrix`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.perronRoot_restrictedLowerMatrix_monotone`,
  `Papers.arxiv_2510_02754.GenAffineRFIF.tendsto_perronRoot_restrictedLowerMatrix_of_ne_zero`

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 2.2 (`L383-L411`): vertical scaling matrices and principal submatrices
  - Section 2.3 (`L417-L446`): `thm:irr` and `thm:rho-up-sub`
  - Section 3.2 (`L580-L625`): `lem3.3` and proof of `thm:irr`
  - Section 3.3 (`L629-L928`): `lem:psm`, `lem:SptlRadIncr-Nonngtv`, `th:PF`, `lem:PFN`,
    `lem:new-eq`, `lem:3-rho-key-lem-1`, and proof of `thm:rho-up-sub`
-/

public section

namespace Papers.arxiv_2510_02754

open Filter Set
open scoped Matrix Topology

section IntervalExtrema

/-- Supremum of `|h x|` over `x ∈ E`. -/
noncomputable def absSupOn (h : ℝ → ℝ) (E : Set ℝ) : ℝ := sSup ((fun x ↦ |h x|) '' E)

/-- Definitional unfolding of `absSupOn`. -/
lemma absSupOn_def (h : ℝ → ℝ) (E : Set ℝ) :
    absSupOn h E = sSup ((fun x ↦ |h x|) '' E) := by rfl

/-- Infimum of `|h x|` over `x ∈ E`. -/
noncomputable def absInfOn (h : ℝ → ℝ) (E : Set ℝ) : ℝ := sInf ((fun x ↦ |h x|) '' E)

/-- Definitional unfolding of `absInfOn`. -/
lemma absInfOn_def (h : ℝ → ℝ) (E : Set ℝ) :
    absInfOn h E = sInf ((fun x ↦ |h x|) '' E) := by rfl

/-- `absSupOn h E` is always nonnegative. -/
theorem absSupOn_nonneg (h : ℝ → ℝ) (E : Set ℝ) : 0 ≤ absSupOn h E := by
  rw [absSupOn_def]; exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

/-- `absInfOn h E` is always nonnegative. -/
theorem absInfOn_nonneg (h : ℝ → ℝ) (E : Set ℝ) : 0 ≤ absInfOn h E := by
  rw [absInfOn_def]; exact Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

private lemma bddAbove_abs_image_of_subset {h : ℝ → ℝ} {E U : Set ℝ}
    (hU : IsCompact U) (hh : ContinuousOn h U) (hEU : E ⊆ U) :
    BddAbove ((fun x ↦ |h x|) '' E) :=
  (hU.image_of_continuousOn hh.abs).bddAbove.mono (image_mono hEU)

private lemma bddBelow_abs_image (h : ℝ → ℝ) (E : Set ℝ) :
    BddBelow ((fun x ↦ |h x|) '' E) :=
  ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _⟩

/-- Upper bound `|h x| ≤ absSupOn h E` when `E ⊆ U` with `U` compact and `h` continuous on `U`. -/
theorem abs_le_absSupOn_of_subset {h : ℝ → ℝ} {E U : Set ℝ}
    (hU : IsCompact U) (hh : ContinuousOn h U) (hEU : E ⊆ U) {x : ℝ} (hx : x ∈ E) :
    |h x| ≤ absSupOn h E := by
  rw [absSupOn_def]; exact le_csSup (bddAbove_abs_image_of_subset hU hh hEU) ⟨x, hx, rfl⟩

/-- Upper bound `|h x| ≤ absSupOn h E` when `E` is compact and `h` is continuous on `E`. -/
theorem abs_le_absSupOn {h : ℝ → ℝ} {E : Set ℝ}
    (hE : IsCompact E) (hh : ContinuousOn h E) {x : ℝ} (hx : x ∈ E) : |h x| ≤ absSupOn h E :=
  abs_le_absSupOn_of_subset hE hh Subset.rfl hx

/-- Lower bound `absInfOn h E ≤ |h x|` for every `x ∈ E`. -/
theorem absInfOn_le_abs {h : ℝ → ℝ} {E : Set ℝ} {x : ℝ} (hx : x ∈ E) : absInfOn h E ≤ |h x| := by
  rw [absInfOn_def]; exact csInf_le (bddBelow_abs_image h E) ⟨x, hx, rfl⟩

/-- Ordering `absInfOn h E ≤ absSupOn h E` on nonempty `E ⊆ U` with `U` compact and `h` continuous
on `U`. -/
theorem absInfOn_le_absSupOn_of_subset {h : ℝ → ℝ} {E U : Set ℝ}
    (hU : IsCompact U) (hh : ContinuousOn h U) (hEU : E ⊆ U) (hne : E.Nonempty) :
    absInfOn h E ≤ absSupOn h E := by
  obtain ⟨x, hx⟩ := hne; exact (absInfOn_le_abs hx).trans (abs_le_absSupOn_of_subset hU hh hEU hx)

/-- Ordering `absInfOn h E ≤ absSupOn h E` on nonempty compact `E` where `h` is continuous. -/
theorem absInfOn_le_absSupOn {h : ℝ → ℝ} {E : Set ℝ}
    (hE : IsCompact E) (hh : ContinuousOn h E) (hne : E.Nonempty) :
    absInfOn h E ≤ absSupOn h E :=
  absInfOn_le_absSupOn_of_subset hE hh Subset.rfl hne

/-- Attainment of `absSupOn h E` on nonempty compact `E` where `h` is continuous. -/
theorem exists_mem_absSupOn_eq {h : ℝ → ℝ} {E : Set ℝ}
    (hE : IsCompact E) (hne : E.Nonempty) (hh : ContinuousOn h E) :
    ∃ x ∈ E, |h x| = absSupOn h E := by
  obtain ⟨x, hx, hmax⟩ := hE.exists_isMaxOn hne hh.abs
  refine ⟨x, hx, le_antisymm (abs_le_absSupOn hE hh hx) ?_⟩
  rw [absSupOn_def]
  exact csSup_le (hne.image _) (forall_mem_image.mpr fun y hy ↦ isMaxOn_iff.mp hmax y hy)

/-- Attainment of `absInfOn h E` on nonempty compact `E` where `h` is continuous. -/
theorem exists_mem_absInfOn_eq {h : ℝ → ℝ} {E : Set ℝ}
    (hE : IsCompact E) (hne : E.Nonempty) (hh : ContinuousOn h E) :
    ∃ x ∈ E, |h x| = absInfOn h E := by
  obtain ⟨x, hx, hmin⟩ := hE.exists_isMinOn hne hh.abs
  refine ⟨x, hx, le_antisymm ?_ (absInfOn_le_abs hx)⟩
  rw [absInfOn_def]
  exact le_csInf (hne.image _) (forall_mem_image.mpr fun y hy ↦ isMinOn_iff.mp hmin y hy)

/-- Monotonicity of `absSupOn` with respect to set inclusion inside compact `U`. -/
theorem absSupOn_mono {h : ℝ → ℝ} {E₁ E₂ U : Set ℝ} (hU : IsCompact U) (hh : ContinuousOn h U)
    (h₁₂ : E₁ ⊆ E₂) (h₂U : E₂ ⊆ U) (h₁ne : E₁.Nonempty) : absSupOn h E₁ ≤ absSupOn h E₂ := by
  rw [absSupOn_def, absSupOn_def]
  exact csSup_le_csSup (bddAbove_abs_image_of_subset hU hh h₂U) (h₁ne.image _) (image_mono h₁₂)

/-- Antitonicity of `absInfOn` with respect to set inclusion. -/
theorem absInfOn_mono {h : ℝ → ℝ} {E₁ E₂ : Set ℝ} (h₁₂ : E₁ ⊆ E₂) (h₁ne : E₁.Nonempty) :
    absInfOn h E₂ ≤ absInfOn h E₁ := by
  rw [absInfOn_def, absInfOn_def]
  exact csInf_le_csInf (bddBelow_abs_image h E₂) (h₁ne.image _) (image_mono h₁₂)

/-- Oscillation bound: if `|h x - h y| ≤ δ` on nonempty `E`, then `absSupOn h E - absInfOn h E ≤ δ`.
-/
theorem absSupOn_sub_absInfOn_le {h : ℝ → ℝ} {E : Set ℝ} {δ : ℝ}
    (hne : E.Nonempty) (hosc : ∀ x ∈ E, ∀ y ∈ E, |h x - h y| ≤ δ) :
    absSupOn h E - absInfOn h E ≤ δ := by
  rw [absSupOn_def, absInfOn_def]
  have h1 : ∀ y ∈ E, sSup ((fun x ↦ |h x|) '' E) - δ ≤ |h y| := fun y hy ↦ by
    have hs : sSup ((fun x ↦ |h x|) '' E) ≤ |h y| + δ :=
      csSup_le (hne.image _) (forall_mem_image.mpr fun x hx ↦ by
        linarith [(abs_sub_abs_le_abs_sub (h x) (h y)).trans (hosc x hx y hy)])
    linarith
  have h2 := le_csInf (hne.image _) (forall_mem_image.mpr h1)
  linarith

end IntervalExtrema

section MatrixBackground

/-- Principal submatrix spectral radius bound (`lem:psm`): if `A` is entrywise nonnegative, then
`perronRoot (submatrixClass A J) ≤ perronRoot A`. -/
theorem perronRoot_submatrixClass_le_of_nonneg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) (J : Set ι) [Fintype J] :
    Matrix.perronRoot (Matrix.submatrixClass A J) ≤ Matrix.perronRoot A :=
  Matrix.perronRoot_submatrixClass_le hA.apply J

/-- Entrywise monotonicity of `Matrix.perronRoot` (`lem:SptlRadIncr-Nonngtv`): if `A` is entrywise
nonnegative and `A ≤ B` entrywise, then `perronRoot A ≤ perronRoot B`. -/
theorem perronRoot_le_of_entrywise_le_of_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) (hAB : ∀ i j, A i j ≤ B i j) :
    Matrix.perronRoot A ≤ Matrix.perronRoot B :=
  Matrix.perronRoot_le_of_entrywise_le hA hAB

/-- Perron–Frobenius theorem for irreducible matrices (`th:PF`): `0 < perronRoot A` and `A` has a
strictly positive right eigenvector for `perronRoot A`. -/
theorem perronFrobenius_irreducible {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    0 < Matrix.perronRoot A ∧
      ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = Matrix.perronRoot A • v := by
  obtain ⟨r, hr, v, hv, hAv⟩ := hA.exists_mulVec_eq_smul
  have hρ := Matrix.perronRoot_eq_of_isIrreducible_mulVec hA hr.le hv hAv
  exact ⟨hρ ▸ hr, v, hv, hρ ▸ hAv⟩

/-- Perron–Frobenius theorem for nonnegative matrices (`lem:PFN`): `A` has a nonnegative nonzero
right eigenvector for `perronRoot A`. -/
theorem perronFrobenius_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) :
    ∃ v : ι → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ A *ᵥ v = Matrix.perronRoot A • v := by
  obtain ⟨r, hr, hspec, v, hv0, hvne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA.apply
  have hρ : Matrix.perronRoot A = r := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr]
  exact ⟨v, hv0, hvne, hρ ▸ hAv⟩

/-- Collatz–Wielandt lower bound for nonnegative matrices: if `μ • v ≤ A *ᵥ v` for a nonnegative
nonzero vector `v`, then `μ ≤ perronRoot A`. -/
theorem le_perronRoot_of_smul_le_mulVec {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) {v : ι → ℝ} {μ : ℝ}
    (hv0 : 0 ≤ v) (hvne : v ≠ 0) (hAv : μ • v ≤ A *ᵥ v) : μ ≤ Matrix.perronRoot A := by
  have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA.apply hv0 hvne hAv
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A] at hspec
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)).mp hspec

/-- Subset monotonicity of `perronRoot` for principal submatrices of a nonnegative matrix. -/
theorem perronRoot_submatrixClass_le_of_subset {ι : Type*}
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) {S T : Set ι} [Fintype S] [Fintype T]
    (hST : S ⊆ T) :
    Matrix.perronRoot (Matrix.submatrixClass A S) ≤
      Matrix.perronRoot (Matrix.submatrixClass A T) := by
  classical
  by_cases hS : IsEmpty S
  · rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact Matrix.perronRoot_nonneg _
  · have _ : Nonempty S := not_isEmpty_iff.mp hS
    have hAS : (Matrix.submatrixClass A S).IsEntrywiseNonneg := fun i j ↦ hA.apply i.1 j.1
    have hAT : (Matrix.submatrixClass A T).IsEntrywiseNonneg := fun i j ↦ hA.apply i.1 j.1
    obtain ⟨v, hv0, hvne, hAv⟩ := perronFrobenius_nonneg hAS
    let w : T → ℝ := fun j ↦ if hj : j.1 ∈ S then v ⟨j.1, hj⟩ else 0
    have hw0 : 0 ≤ w := fun j ↦ by dsimp only [w]; split_ifs; exacts [hv0 _, le_rfl]
    have hwne : w ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvne
      refine Function.ne_iff.mpr ⟨⟨i₀.1, hST i₀.2⟩, ?_⟩
      dsimp only [w]; split_ifs with h; exacts [hi₀, absurd i₀.2 h]
    have hAw : Matrix.perronRoot (Matrix.submatrixClass A S) • w ≤
        (Matrix.submatrixClass A T) *ᵥ w := fun i ↦ by
      dsimp only [Pi.smul_apply, smul_eq_mul, w]
      split_ifs with hi
      · have hrow := congrFun hAv ⟨i.1, hi⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrixClass_apply,
          Pi.smul_apply, smul_eq_mul] at hrow ⊢
        rw [← hrow]
        let f : ↥S → ↥T := fun j ↦ ⟨j.1, hST j.2⟩
        have hf_inj : Function.Injective f := fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab)
        calc ∑ j : S, A i.1 j.1 * v j
            = ∑ j ∈ Finset.univ.map ⟨f, hf_inj⟩,
                A i.1 j.1 * (if hj : j.1 ∈ S then v ⟨j.1, hj⟩ else 0) := by
                rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [f, j.2]
          _ ≤ ∑ j : T, A i.1 j.1 * (if hj : j.1 ∈ S then v ⟨j.1, hj⟩ else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
                  mul_nonneg (hA.apply i.1 j.1) (hw0 j)
      · rw [mul_zero]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.apply i.1 j.1) (hw0 j)
    exact le_perronRoot_of_smul_le_mulVec hAT hw0 hwne hAw

/-- Positive homogeneity of `Matrix.perronRoot` for nonnegative scalars. -/
theorem perronRoot_smul_nonneg {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℝ) :
    Matrix.perronRoot (c • A) = c * Matrix.perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius]
  have hmap : (c • A).map Complex.ofReal = (c : ℂ) • (A.map Complex.ofReal) := by
    ext i j; simp [Matrix.smul_apply]
  rw [hmap, gelfandRadius_smul, Complex.norm_real, Real.norm_of_nonneg hc]

end MatrixBackground

namespace GenAffineRFIF

section VerticalMatrices

/-- Level-`(m+1)` upper vertical scaling matrix $\overline{M}_{r, m+1}$ (`k = m + 1`). -/
noncomputable def upperMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Matrix (Fin (g.gridCount r m)) (Fin (g.gridCount r m)) ℝ := by
  classical
  exact Matrix.of fun i j ↦ if g.gridInterval r m j ⊆ g.gridDomain r m i then
    absSupOn (g.S (g.gridOwner r m i)) (g.gridInterval r m j) else 0

/-- Definitional unfolding of `upperMatrix`. -/
lemma upperMatrix_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.upperMatrix r m = by
      classical
      exact Matrix.of fun i j ↦ if g.gridInterval r m j ⊆ g.gridDomain r m i then
        absSupOn (g.S (g.gridOwner r m i)) (g.gridInterval r m j) else 0 := by rfl

/-- Entry formula for `upperMatrix`. -/
theorem upperMatrix_apply (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i j : Fin (g.gridCount r m)) :
    g.upperMatrix r m i j = by
      classical
      exact if g.gridInterval r m j ⊆ g.gridDomain r m i then
        absSupOn (g.S (g.gridOwner r m i)) (g.gridInterval r m j) else 0 := by rfl

/-- Entry formula for `upperMatrix` when `I_{r, j}^{m+1} ⊆ D_{r, i}^{m+1}`. -/
theorem upperMatrix_apply_of_subset (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i j : Fin (g.gridCount r m)} (h : g.gridInterval r m j ⊆ g.gridDomain r m i) :
    g.upperMatrix r m i j = absSupOn (g.S (g.gridOwner r m i)) (g.gridInterval r m j) := by
  classical
  rw [upperMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Entry formula for `upperMatrix` when `¬ (I_{r, j}^{m+1} ⊆ D_{r, i}^{m+1})`. -/
theorem upperMatrix_apply_of_not_subset (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i j : Fin (g.gridCount r m)} (h : ¬ g.gridInterval r m j ⊆ g.gridDomain r m i) :
    g.upperMatrix r m i j = 0 := by
  classical
  rw [upperMatrix_apply, ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- Level-`(m+1)` lower vertical scaling matrix $\underline{M}_{r, m+1}$ (`k = m + 1`). -/
noncomputable def lowerMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Matrix (Fin (g.gridCount r m)) (Fin (g.gridCount r m)) ℝ := by
  classical
  exact Matrix.of fun i j ↦ if g.gridInterval r m j ⊆ g.gridDomain r m i then
    absInfOn (g.S (g.gridOwner r m i)) (g.gridInterval r m j) else 0

/-- Definitional unfolding of `lowerMatrix`. -/
lemma lowerMatrix_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.lowerMatrix r m = by
      classical
      exact Matrix.of fun i j ↦ if g.gridInterval r m j ⊆ g.gridDomain r m i then
        absInfOn (g.S (g.gridOwner r m i)) (g.gridInterval r m j) else 0 := by rfl

/-- Entry formula for `lowerMatrix`. -/
theorem lowerMatrix_apply (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i j : Fin (g.gridCount r m)) :
    g.lowerMatrix r m i j = by
      classical
      exact if g.gridInterval r m j ⊆ g.gridDomain r m i then
        absInfOn (g.S (g.gridOwner r m i)) (g.gridInterval r m j) else 0 := by rfl

/-- Entry formula for `lowerMatrix` when `I_{r, j}^{m+1} ⊆ D_{r, i}^{m+1}`. -/
theorem lowerMatrix_apply_of_subset (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i j : Fin (g.gridCount r m)} (h : g.gridInterval r m j ⊆ g.gridDomain r m i) :
    g.lowerMatrix r m i j = absInfOn (g.S (g.gridOwner r m i)) (g.gridInterval r m j) := by
  classical
  rw [lowerMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Entry formula for `lowerMatrix` when `¬ (I_{r, j}^{m+1} ⊆ D_{r, i}^{m+1})`. -/
theorem lowerMatrix_apply_of_not_subset (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i j : Fin (g.gridCount r m)} (h : ¬ g.gridInterval r m j ⊆ g.gridDomain r m i) :
    g.lowerMatrix r m i j = 0 := by
  classical
  rw [lowerMatrix_apply, ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- Upper restricted vertical scaling matrix $\overline{M}_{r, m+1}|_{\Theta_{r, m+1}}$. -/
noncomputable def restrictedUpperMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Matrix ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))
      ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))) ℝ :=
  Matrix.submatrixClass (g.upperMatrix r m) (g.thetaSet r m : Set (Fin (g.gridCount r m)))

/-- Definitional unfolding of `restrictedUpperMatrix`. -/
lemma restrictedUpperMatrix_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.restrictedUpperMatrix r m = Matrix.submatrixClass (g.upperMatrix r m)
      (g.thetaSet r m : Set (Fin (g.gridCount r m))) := by rfl

/-- Entry formula for `restrictedUpperMatrix`. -/
@[simp]
theorem restrictedUpperMatrix_apply (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i j : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))) :
    g.restrictedUpperMatrix r m i j = g.upperMatrix r m i.1 j.1 := by rfl

/-- Lower restricted vertical scaling matrix $\underline{M}_{r, m+1}|_{\Theta_{r, m+1}}$. -/
noncomputable def restrictedLowerMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Matrix ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))
      ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))) ℝ :=
  Matrix.submatrixClass (g.lowerMatrix r m) (g.thetaSet r m : Set (Fin (g.gridCount r m)))

/-- Definitional unfolding of `restrictedLowerMatrix`. -/
lemma restrictedLowerMatrix_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.restrictedLowerMatrix r m = Matrix.submatrixClass (g.lowerMatrix r m)
      (g.thetaSet r m : Set (Fin (g.gridCount r m))) := by rfl

/-- Entry formula for `restrictedLowerMatrix`. -/
@[simp]
theorem restrictedLowerMatrix_apply (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i j : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))) :
    g.restrictedLowerMatrix r m i j = g.lowerMatrix r m i.1 j.1 := by rfl

/-- Auxiliary starred upper scaling matrix $\overline{M}_{r, m+1}^*$ (`k = m + 1`). -/
noncomputable def upperStarMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Matrix (Fin (g.gridCount r (m + 1))) (Fin (g.gridCount r (m + 1))) ℝ := by
  classical
  exact Matrix.of fun i' j' ↦ if g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i' then
    absSupOn (g.S (g.gridOwner r (m + 1) i')) (g.gridDomain r (m + 1) i') else 0

/-- Definitional unfolding of `upperStarMatrix`. -/
lemma upperStarMatrix_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.upperStarMatrix r m = by
      classical
      exact Matrix.of fun i' j' ↦ if g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i' then
        absSupOn (g.S (g.gridOwner r (m + 1) i')) (g.gridDomain r (m + 1) i') else 0 := by rfl

/-- Entry formula for `upperStarMatrix`. -/
theorem upperStarMatrix_apply (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i' j' : Fin (g.gridCount r (m + 1))) :
    g.upperStarMatrix r m i' j' = by
      classical
      exact if g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i' then
        absSupOn (g.S (g.gridOwner r (m + 1) i')) (g.gridDomain r (m + 1) i') else 0 := by rfl

/-- Entry formula for `upperStarMatrix` when `I_{r, j'}^{m+2} ⊆ D_{r, i'}^{m+2}`. -/
theorem upperStarMatrix_apply_of_subset (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i' j' : Fin (g.gridCount r (m + 1))}
    (h : g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i') :
    g.upperStarMatrix r m i' j' =
      absSupOn (g.S (g.gridOwner r (m + 1) i')) (g.gridDomain r (m + 1) i') := by
  classical
  rw [upperStarMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Entry formula for `upperStarMatrix` when `¬ (I_{r, j'}^{m+2} ⊆ D_{r, i'}^{m+2})`. -/
theorem upperStarMatrix_apply_of_not_subset (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i' j' : Fin (g.gridCount r (m + 1))}
    (h : ¬ g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i') :
    g.upperStarMatrix r m i' j' = 0 := by
  classical
  rw [upperStarMatrix_apply, ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- Auxiliary starred lower scaling matrix $\underline{M}_{r, m+1}^*$ (`k = m + 1`). -/
noncomputable def lowerStarMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    Matrix (Fin (g.gridCount r (m + 1))) (Fin (g.gridCount r (m + 1))) ℝ := by
  classical
  exact Matrix.of fun i' j' ↦ if g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i' then
    absInfOn (g.S (g.gridOwner r (m + 1) i')) (g.gridDomain r (m + 1) i') else 0

/-- Definitional unfolding of `lowerStarMatrix`. -/
lemma lowerStarMatrix_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.lowerStarMatrix r m = by
      classical
      exact Matrix.of fun i' j' ↦ if g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i' then
        absInfOn (g.S (g.gridOwner r (m + 1) i')) (g.gridDomain r (m + 1) i') else 0 := by rfl

/-- Entry formula for `lowerStarMatrix`. -/
theorem lowerStarMatrix_apply (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i' j' : Fin (g.gridCount r (m + 1))) :
    g.lowerStarMatrix r m i' j' = by
      classical
      exact if g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i' then
        absInfOn (g.S (g.gridOwner r (m + 1) i')) (g.gridDomain r (m + 1) i') else 0 := by rfl

/-- Entry formula for `lowerStarMatrix` when `I_{r, j'}^{m+2} ⊆ D_{r, i'}^{m+2}`. -/
theorem lowerStarMatrix_apply_of_subset (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i' j' : Fin (g.gridCount r (m + 1))}
    (h : g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i') :
    g.lowerStarMatrix r m i' j' =
      absInfOn (g.S (g.gridOwner r (m + 1) i')) (g.gridDomain r (m + 1) i') := by
  classical
  rw [lowerStarMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Entry formula for `lowerStarMatrix` when `¬ (I_{r, j'}^{m+2} ⊆ D_{r, i'}^{m+2})`. -/
theorem lowerStarMatrix_apply_of_not_subset (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i' j' : Fin (g.gridCount r (m + 1))}
    (h : ¬ g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i') :
    g.lowerStarMatrix r m i' j' = 0 := by
  classical
  rw [lowerStarMatrix_apply, ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- Entrywise nonnegativity of `upperMatrix`. -/
theorem isEntrywiseNonneg_upperMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    (g.upperMatrix r m).IsEntrywiseNonneg := fun i j ↦ by
  rw [g.upperMatrix_apply]; split_ifs; exacts [absSupOn_nonneg _ _, le_rfl]

/-- Entrywise nonnegativity of `lowerMatrix`. -/
theorem isEntrywiseNonneg_lowerMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    (g.lowerMatrix r m).IsEntrywiseNonneg := fun i j ↦ by
  rw [g.lowerMatrix_apply]; split_ifs; exacts [absInfOn_nonneg _ _, le_rfl]

/-- Entrywise nonnegativity of `restrictedUpperMatrix`. -/
theorem isEntrywiseNonneg_restrictedUpperMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    (g.restrictedUpperMatrix r m).IsEntrywiseNonneg :=
  fun i j ↦ g.isEntrywiseNonneg_upperMatrix r m i.1 j.1

/-- Entrywise nonnegativity of `restrictedLowerMatrix`. -/
theorem isEntrywiseNonneg_restrictedLowerMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    (g.restrictedLowerMatrix r m).IsEntrywiseNonneg :=
  fun i j ↦ g.isEntrywiseNonneg_lowerMatrix r m i.1 j.1

/-- Entrywise nonnegativity of `upperStarMatrix`. -/
theorem isEntrywiseNonneg_upperStarMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    (g.upperStarMatrix r m).IsEntrywiseNonneg := fun i' j' ↦ by
  rw [g.upperStarMatrix_apply]; split_ifs; exacts [absSupOn_nonneg _ _, le_rfl]

/-- Entrywise nonnegativity of `lowerStarMatrix`. -/
theorem isEntrywiseNonneg_lowerStarMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    (g.lowerStarMatrix r m).IsEntrywiseNonneg := fun i' j' ↦ by
  rw [g.lowerStarMatrix_apply]; split_ifs; exacts [absInfOn_nonneg _ _, le_rfl]

/-- Entrywise comparison `lowerMatrix ≤ upperMatrix`. -/
theorem lowerMatrix_le_upperMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i j : Fin (g.gridCount r m)) : g.lowerMatrix r m i j ≤ g.upperMatrix r m i j := by
  classical
  by_cases h : g.gridInterval r m j ⊆ g.gridDomain r m i
  · rw [g.lowerMatrix_apply_of_subset r m h, g.upperMatrix_apply_of_subset r m h]
    exact absInfOn_le_absSupOn_of_subset (g.isCompact_domainInterval _) (g.hA2 _).1
      (h.trans (g.gridDomain_subset_domainInterval r m i)) (g.gridInterval_nonempty r m j)
  · rw [g.lowerMatrix_apply_of_not_subset r m h, g.upperMatrix_apply_of_not_subset r m h]

/-- Entrywise comparison `restrictedLowerMatrix ≤ restrictedUpperMatrix`. -/
theorem restrictedLowerMatrix_le_restrictedUpperMatrix (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m : ℕ) (i j : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m)))) :
    g.restrictedLowerMatrix r m i j ≤ g.restrictedUpperMatrix r m i j :=
  g.lowerMatrix_le_upperMatrix r m i.1 j.1

/-- Entrywise bound $\overline{M}_{r, m+2} \le \overline{M}_{r, m+1}^*$. -/
theorem upperMatrix_succ_le_upperStarMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i' j' : Fin (g.gridCount r (m + 1))) :
    g.upperMatrix r (m + 1) i' j' ≤ g.upperStarMatrix r m i' j' := by
  classical
  by_cases h : g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i'
  · rw [g.upperMatrix_apply_of_subset r (m + 1) h, g.upperStarMatrix_apply_of_subset r m h]
    exact absSupOn_mono (g.isCompact_domainInterval _) (g.hA2 _).1 h
      (g.gridDomain_subset_domainInterval r (m + 1) i') (g.gridInterval_nonempty r (m + 1) j')
  · rw [g.upperMatrix_apply_of_not_subset r (m + 1) h, g.upperStarMatrix_apply_of_not_subset r m h]

/-- Entrywise bound $\underline{M}_{r, m+1}^* \le \underline{M}_{r, m+2}$. -/
theorem lowerStarMatrix_le_lowerMatrix_succ (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i' j' : Fin (g.gridCount r (m + 1))) :
    g.lowerStarMatrix r m i' j' ≤ g.lowerMatrix r (m + 1) i' j' := by
  classical
  by_cases h : g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i'
  · rw [g.lowerStarMatrix_apply_of_subset r m h, g.lowerMatrix_apply_of_subset r (m + 1) h]
    exact absInfOn_mono h (g.gridInterval_nonempty r (m + 1) j')
  · rw [g.lowerStarMatrix_apply_of_not_subset r m h, g.lowerMatrix_apply_of_not_subset r (m + 1) h]

/-- Extended child index set $\widetilde{\Omega}(r)$ for $\Omega \subseteq \mathrm{Fin}(d_r
T_r^m)$. -/
noncomputable def omegaTilde (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (Ω : Finset (Fin (g.gridCount r m))) : Finset (Fin (g.gridCount r (m + 1))) :=
  Ω.biUnion fun i ↦ Finset.univ.image fun c : Fin (g.period r) ↦ g.gridChild r m i c

/-- Definitional unfolding of `omegaTilde`. -/
lemma omegaTilde_def (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (Ω : Finset (Fin (g.gridCount r m))) :
    g.omegaTilde r m Ω =
      Ω.biUnion fun i ↦ Finset.univ.image fun c : Fin (g.period r) ↦ g.gridChild r m i c := by
  rfl

/-- Membership characterization for `omegaTilde`. -/
@[simp]
theorem mem_omegaTilde_iff (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (Ω : Finset (Fin (g.gridCount r m))) (i' : Fin (g.gridCount r (m + 1))) :
    i' ∈ g.omegaTilde r m Ω ↔ ∃ i ∈ Ω, ∃ c : Fin (g.period r), i' = g.gridChild r m i c := by
  simp only [omegaTilde_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, c, hc⟩ ↦ ⟨i, hi, c, hc.symm⟩, fun ⟨i, hi, c, hc⟩ ↦ ⟨i, hi, c, hc.symm⟩⟩

/-- Specialization $\widetilde{\Theta}_{r, m+1} = \widetilde{\Omega}(r)$ for
$\Omega = \Theta_{r, m+1}$. -/
theorem thetaTilde_eq_omegaTilde (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.thetaTilde r m = g.omegaTilde r m (g.thetaSet r m) := by
  ext i'; rw [mem_thetaTilde_iff, mem_omegaTilde_iff]

end VerticalMatrices

section Irreducibility

/-- **Lemma `lem3.3`**: for all $r$, $m : \mathbb{N}$, and $i, j \in \Theta_{r, m+1}$, there
exists a positive-length chain $\{i_\ell\}_{\ell=0}^t$ ($1 \le t$) in $\Theta_{r, m+1}$ from
$i_0 = j$ to $i_t = i$ satisfying $I_{r, i_{\ell-1}}^{m+1} \subseteq D_{r, i_\ell}^{m+1}$ for
all $1 \le \ell \le t$. -/
theorem exists_chain_thetaSet (g : GenAffineRFIF) (r : Fin g.sccCount) :
    ∀ (m : ℕ) {i j : Fin (g.gridCount r m)},
      i ∈ g.thetaSet r m → j ∈ g.thetaSet r m →
      ∃ (t : ℕ) (seq : ℕ → Fin (g.gridCount r m)),
        1 ≤ t ∧ seq 0 = j ∧ seq t = i ∧ (∀ ℓ ≤ t, seq ℓ ∈ g.thetaSet r m) ∧
          ∀ ℓ, 1 ≤ ℓ → ℓ ≤ t → g.gridInterval r m (seq (ℓ - 1)) ⊆ g.gridDomain r m (seq ℓ)
  | 0, i, j, _, _ => by
    classical
    have hscc := g.toRFIFData.isSCC_scc r
    rw [isSCC_def, isStronglyConnectedSet_def] at hscc
    have hp := hscc.1.2 (g.gridOwner r 0 i) (g.gridOwner_mem_scc r 0 i)
      (g.gridOwner r 0 j) (g.gridOwner_mem_scc r 0 j)
    obtain ⟨t, seqN, ht, h0, hti, hmem, hadj⟩ :=
      (hasPathIn_iff_exists_seq g.toRFIFData _ _ _).mp hp
    let pick : ℕ → Fin (g.gridCount r 0) := fun ℓ ↦
      if ℓ = 0 then j else if ℓ = t then i else
      if h : seqN ℓ ∈ g.toRFIFData.scc r then
        g.gridIndexEquiv r 0 ((g.exists_sccElem_eq_of_mem_scc r h).choose, 0) else i
    have hown : ∀ ℓ ≤ t, g.gridOwner r 0 (pick ℓ) = seqN ℓ := fun ℓ hℓ ↦ by
      dsimp only [pick]
      split_ifs with hℓ0 hℓt hℓs
      · rw [hℓ0, h0]
      · rw [hℓt, hti]
      · rw [g.gridOwner_gridIndexEquiv]; exact (g.exists_sccElem_eq_of_mem_scc r hℓs).choose_spec
      · exact absurd (hmem ℓ hℓ) hℓs
    refine ⟨t, pick, ht, by simp [pick], by simp [pick, show t ≠ 0 by omega],
      fun ℓ _ ↦ by rw [g.thetaSet_zero]; exact Finset.mem_univ _, fun ℓ h1 h2 ↦ ?_⟩
    rw [g.gridInterval_zero, g.gridDomain_zero, hown (ℓ - 1) (by omega), hown ℓ h2]
    have hed := hadj ℓ h1 h2; rwa [rfifDigraph_adj] at hed
  | m + 1, i', j', hi', hj' => by
    obtain ⟨j, hj, cj, rfl⟩ := (g.mem_thetaTilde_iff r m j').mp
      (g.thetaSet_succ_subset_thetaTilde r m hj')
    obtain ⟨i₀, ci, i, _, hi, rfl, hi'_dom⟩ :=
      g.exists_mem_thetaSet_gridDomain_eq_of_mem_thetaSet_succ r m hi'
    obtain ⟨q, seq, hq, hseq0, hseqq, hseq_mem, hseq_sub⟩ := exists_chain_thetaSet g r m hi hj
    have hchild : ∀ s, 1 ≤ s → s ≤ q → ∃ c : Fin (g.period r),
        g.gridDomain r (m + 1) (g.gridChild r m (seq s) c) = g.gridInterval r m (seq (s - 1)) :=
      fun s hs1 hsq ↦ ⟨_, (g.exists_gridChild_image_eq_of_gridInterval_subset_gridDomain r m
        (seq s) (seq (s - 1)) (hseq_sub s hs1 hsq)).choose_spec.2⟩
    let step : ℕ → Fin (g.gridCount r (m + 1)) := fun s ↦
      if hs : 1 ≤ s ∧ s ≤ q then g.gridChild r m (seq s) (hchild s hs.1 hs.2).choose
      else g.gridChild r m j cj
    have hstep_dom : ∀ s, (hs : 1 ≤ s ∧ s ≤ q) →
        g.gridDomain r (m + 1) (step s) = g.gridInterval r m (seq (s - 1)) := fun s hs ↦ by
      dsimp only [step]; split_ifs; exact (hchild s hs.1 hs.2).choose_spec
    have hstep_theta : ∀ s, (hs : 1 ≤ s ∧ s ≤ q) → step s ∈ g.thetaSet r (m + 1) := fun s hs ↦ by
      dsimp only [step]; split_ifs
      exact g.mem_thetaSet_succ_of_gridDomain_eq r m (hseq_mem (s - 1) (by omega))
        (hchild s hs.1 hs.2).choose_spec
    have hstep_int : ∀ s, (hs : 1 ≤ s ∧ s ≤ q) →
        g.gridInterval r (m + 1) (step s) ⊆ g.gridInterval r m (seq s) := fun s hs ↦ by
      dsimp only [step]; split_ifs; exact g.gridInterval_gridChild_subset r m (seq s) _
    let seq' : ℕ → Fin (g.gridCount r (m + 1)) := fun s ↦
      if s = 0 then g.gridChild r m j cj else if s = q + 1 then g.gridChild r m i₀ ci else step s
    have hseq'_mid : ∀ s, 1 ≤ s → s ≤ q → seq' s = step s := fun s hs1 hs2 ↦ by
      dsimp only [seq']; split_ifs <;> omega
    refine ⟨q + 1, seq', by omega, by simp [seq'], by simp [seq'], fun ℓ hℓ ↦ ?_,
      fun ℓ h1 h2 ↦ ?_⟩
    · dsimp only [seq']; split_ifs; exacts [hj', hi', hstep_theta ℓ ⟨by omega, by omega⟩]
    · rcases eq_or_lt_of_le h1 with rfl | h1lt
      · have hs0 : seq' 0 = g.gridChild r m j cj := by simp [seq']
        rw [hs0, hseq'_mid 1 le_rfl hq, hstep_dom 1 ⟨le_rfl, hq⟩, hseq0]
        exact g.gridInterval_gridChild_subset r m j cj
      · rcases eq_or_lt_of_le h2 with rfl | h2lt
        · have hsq1 : seq' (q + 1) = g.gridChild r m i₀ ci := by simp [seq']
          rw [Nat.add_sub_cancel, hseq'_mid q hq le_rfl, hsq1, hi'_dom, ← hseqq]
          exact hstep_int q ⟨hq, le_rfl⟩
        · rw [hseq'_mid (ℓ - 1) (by omega) (by omega), hseq'_mid ℓ (by omega) (by omega),
            hstep_dom ℓ ⟨by omega, by omega⟩]
          exact hstep_int (ℓ - 1) ⟨by omega, by omega⟩

private lemma isIrreducible_restricted_of_pos (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {A : Matrix (Fin (g.gridCount r m)) (Fin (g.gridCount r m)) ℝ} (hA : A.IsEntrywiseNonneg)
    (hpos : ∀ {i j : Fin (g.gridCount r m)}, i ∈ g.thetaSet r m → j ∈ g.thetaSet r m →
      g.gridInterval r m j ⊆ g.gridDomain r m i → 0 < A i j) :
    (Matrix.submatrixClass A (g.thetaSet r m : Set (Fin (g.gridCount r m)))).IsIrreducible := by
  classical
  have hnn : ∀ i j : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))),
      0 ≤ Matrix.submatrixClass A (g.thetaSet r m : Set (Fin (g.gridCount r m))) i j :=
    fun i j ↦ hA.apply i.1 j.1
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  intro i j
  obtain ⟨t, seq, ht, h0, hti, hmem, hsub⟩ := g.exists_chain_thetaSet r m i.2 j.2
  have hacc : ∀ ℓ : ℕ, 1 ≤ ℓ → (hℓ : ℓ ≤ t) →
      Matrix.HasAccess (Matrix.submatrixClass A (g.thetaSet r m : Set (Fin (g.gridCount r m))))
        ⟨seq ℓ, hmem ℓ hℓ⟩ ⟨seq 0, hmem 0 (Nat.zero_le t)⟩ := by
    intro ℓ h1 h2
    induction ℓ with
    | zero => omega
    | succ ℓ ih =>
      have hed : 0 < Matrix.submatrixClass A (g.thetaSet r m : Set (Fin (g.gridCount r m)))
          ⟨seq (ℓ + 1), hmem (ℓ + 1) h2⟩ ⟨seq ℓ, hmem ℓ (by omega)⟩ := by
        rw [Matrix.submatrixClass_apply]
        exact hpos (hmem (ℓ + 1) h2) (hmem ℓ (by omega)) (hsub (ℓ + 1) h1 h2)
      have hsingle := Matrix.hasAccess_of_pos hed
      rcases eq_or_lt_of_le h1 with heq | hgt
      · have hℓ0 : ℓ = 0 := by omega
        subst hℓ0; exact hsingle
      · exact hsingle.trans hnn (ih (by omega) (by omega))
  have hi_eq : (⟨seq t, hmem t le_rfl⟩ : ↥(g.thetaSet r m : Set _)) = i := Subtype.ext hti
  have hj_eq : (⟨seq 0, hmem 0 (Nat.zero_le t)⟩ : ↥(g.thetaSet r m : Set _)) = j :=
    Subtype.ext h0
  rw [← hi_eq, ← hj_eq]; exact hacc t ht le_rfl

/-- For every `m : ℕ` and `i ∈ Θ_{r, m+1}`, $D_{r, i}^{m+1} \subseteq B_{r, m}$. -/
theorem gridDomain_subset_basicSet (g : GenAffineRFIF) (r : Fin g.sccCount) :
    ∀ (m : ℕ) {i : Fin (g.gridCount r m)},
      i ∈ g.thetaSet r m → g.gridDomain r m i ⊆ g.basicSet r m
  | 0, i, _ => by
    rw [g.gridDomain_zero r i, basicSet_zero]
    exact subset_biUnion_of_mem (g.gridOwner_mem_scc r 0 i)
  | m + 1, i, hi => by
    obtain ⟨_, _, ℓ, _, hℓ, _, hdom⟩ :=
      g.exists_mem_thetaSet_gridDomain_eq_of_mem_thetaSet_succ r m hi
    rw [hdom]; exact (g.mem_thetaSet_iff_subset_basicSet r m ℓ).mp hℓ

private lemma lowerMatrix_pos_of_sub_ne_zero (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    {i j : Fin (g.gridCount r m)} (hsub : g.gridInterval r m j ⊆ g.gridDomain r m i)
    (hne : ∀ x ∈ g.gridInterval r m j, g.S (g.gridOwner r m i) x ≠ 0) :
    0 < g.lowerMatrix r m i j := by
  rw [g.lowerMatrix_apply_of_subset r m hsub]
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_mem_absInfOn_eq (g.isCompact_gridInterval r m j)
    (g.gridInterval_nonempty r m j)
    ((g.hA2 _).1.mono (hsub.trans (g.gridDomain_subset_domainInterval r m i)))
  rw [← hx₀_eq]; exact abs_pos.mpr (hne x₀ hx₀)

/-- **Theorem `thm:irr`(1)** (sharp nonvanishing form for lower matrices): if `S_n x ≠ 0` on
`D_n` for all `n ∈ Λ_r`, then `restrictedLowerMatrix r m` is irreducible for every `m : ℕ`. -/
theorem isIrreducible_restrictedLowerMatrix_of_ne_zero (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r, ∀ x ∈ g.domainInterval n, g.S n x ≠ 0) (m : ℕ) :
    (g.restrictedLowerMatrix r m).IsIrreducible :=
  g.isIrreducible_restricted_of_pos r m (g.isEntrywiseNonneg_lowerMatrix r m)
    fun {i _} _ _ hsub ↦ g.lowerMatrix_pos_of_sub_ne_zero r m hsub fun x hx ↦
      hS _ (g.gridOwner_mem_scc r m i) x (g.gridDomain_subset_domainInterval r m i (hsub hx))

/-- **Theorem `thm:irr`(1)** (sharp nonvanishing form for upper matrices): if `S_n x ≠ 0` on
`D_n` for all `n ∈ Λ_r`, then `restrictedUpperMatrix r m` is irreducible for every `m : ℕ`. -/
theorem isIrreducible_restrictedUpperMatrix_of_ne_zero (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r, ∀ x ∈ g.domainInterval n, g.S n x ≠ 0) (m : ℕ) :
    (g.restrictedUpperMatrix r m).IsIrreducible :=
  g.isIrreducible_restricted_of_pos r m (g.isEntrywiseNonneg_upperMatrix r m)
    fun {i j} _ _ hsub ↦
      (g.lowerMatrix_pos_of_sub_ne_zero r m hsub fun x hx ↦
        hS _ (g.gridOwner_mem_scc r m i) x
          (g.gridDomain_subset_domainInterval r m i (hsub hx))).trans_le
        (g.lowerMatrix_le_upperMatrix r m i j)

/-- **Theorem `thm:irr`(1)** (literal positivity corollary for lower matrices). -/
theorem isIrreducible_restrictedLowerMatrix_of_pos (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r, ∀ x ∈ g.domainInterval n, 0 < g.S n x) (m : ℕ) :
    (g.restrictedLowerMatrix r m).IsIrreducible :=
  g.isIrreducible_restrictedLowerMatrix_of_ne_zero r (fun n hn x hx ↦ (hS n hn x hx).ne') m

/-- **Theorem `thm:irr`(1)** (literal positivity corollary for upper matrices). -/
theorem isIrreducible_restrictedUpperMatrix_of_pos (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r, ∀ x ∈ g.domainInterval n, 0 < g.S n x) (m : ℕ) :
    (g.restrictedUpperMatrix r m).IsIrreducible :=
  g.isIrreducible_restrictedUpperMatrix_of_ne_zero r (fun n hn x hx ↦ (hS n hn x hx).ne') m

/-- Compactness step in `thm:irr`(2): if `S_n ≠ 0` on `D_n ∩ K_r` for all `n ∈ Λ_r`, then there
exists `k₁ : ℕ` such that `S_n ≠ 0` on `D_n ∩ B_{r, k}` for all `k ≥ k₁` and `n ∈ Λ_r`. -/
theorem exists_level_compact_ne_zero (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r, ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, g.S n x ≠ 0) :
    ∃ k₁ : ℕ, ∀ k ≥ k₁, ∀ n ∈ g.toRFIFData.scc r,
      ∀ x ∈ g.domainInterval n ∩ g.basicSet r k, g.S n x ≠ 0 := by
  classical
  have hper_n : ∀ n : Fin g.N, ∃ kn : ℕ, n ∈ g.toRFIFData.scc r →
      (g.domainInterval n ∩ g.basicSet r kn ∩ {x : ℝ | g.S n x = 0}) = ∅ := by
    intro n
    by_cases hn : n ∈ g.toRFIFData.scc r
    · let Z : ℕ → Set ℝ := fun k ↦ g.domainInterval n ∩ g.basicSet r k ∩ {x : ℝ | g.S n x = 0}
      have hZ_closed : ∀ k : ℕ, IsClosed (Z k) := fun k ↦ by
        have hS_closed : IsClosed (g.domainInterval n ∩ (g.S n) ⁻¹' {0}) :=
          (g.hA2 n).1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
        have heq : Z k = (g.domainInterval n ∩ (g.S n) ⁻¹' {0}) ∩ g.basicSet r k := by
          ext x; simp [Z, and_left_comm, and_comm]
        rw [heq]; exact hS_closed.inter (g.isClosed_basicSet r k)
      have hZ_comp : IsCompact (Z 0) :=
        (g.isCompact_domainInterval n).of_isClosed_subset (hZ_closed 0)
          (inter_subset_left.trans inter_subset_left)
      have hZ_sub : ∀ k : ℕ, Z (k + 1) ⊆ Z k := fun k ↦
        inter_subset_inter_left _ (inter_subset_inter_right _ (g.basicSet_succ_subset r k))
      have hZ_empty : ⋂ k : ℕ, Z k = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro x hx; rw [mem_iInter] at hx
        exact hS n hn x ⟨(hx 0).1.1, (g.mem_limitBasicSet_iff r x).mpr fun k ↦ (hx k).1.2⟩
          (hx 0).2
      by_contra! hne
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        Z hZ_sub (fun k ↦ (hne k).2) hZ_comp hZ_closed
      rw [hZ_empty] at hx; exact hx
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose kfn hkfn using hper_n
  refine ⟨(g.toRFIFData.scc r).sup kfn, fun k hk n hn x ⟨hxD, hxB⟩ hzero ↦ ?_⟩
  have hle : kfn n ≤ k := (Finset.le_sup hn).trans hk
  have hxmem : x ∈ g.domainInterval n ∩ g.basicSet r (kfn n) ∩ {x : ℝ | g.S n x = 0} :=
    ⟨⟨hxD, g.basicSet_antitone r hle hxB⟩, hzero⟩
  rw [hkfn n hn] at hxmem; exact hxmem

/-- **Theorem `thm:irr`(2)** (sharp nonvanishing form): if `S_n ≠ 0` on `D_n ∩ K_r` for all
`n ∈ Λ_r`, then `restrictedLowerMatrix r m` and `restrictedUpperMatrix r m` are irreducible for
all sufficiently large `m`. -/
theorem isIrreducible_restrictedMatrix_eventually_of_ne_zero (g : GenAffineRFIF)
    (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r, ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, g.S n x ≠ 0) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, (g.restrictedLowerMatrix r m).IsIrreducible ∧
      (g.restrictedUpperMatrix r m).IsIrreducible := by
  obtain ⟨k₁, hk₁⟩ := g.exists_level_compact_ne_zero r hS
  refine ⟨k₁, fun m hm ↦ ?_⟩
  have hpos_entry : ∀ {i j : Fin (g.gridCount r m)},
      i ∈ g.thetaSet r m → j ∈ g.thetaSet r m →
      g.gridInterval r m j ⊆ g.gridDomain r m i → 0 < g.lowerMatrix r m i j :=
    fun {i _} hi _ hsub ↦ g.lowerMatrix_pos_of_sub_ne_zero r m hsub fun x hx ↦
      hk₁ m hm _ (g.gridOwner_mem_scc r m i) x
        ⟨g.gridDomain_subset_domainInterval r m i (hsub hx),
         g.gridDomain_subset_basicSet r m hi (hsub hx)⟩
  refine ⟨g.isIrreducible_restricted_of_pos r m (g.isEntrywiseNonneg_lowerMatrix r m) hpos_entry,
    g.isIrreducible_restricted_of_pos r m (g.isEntrywiseNonneg_upperMatrix r m) fun hi hj hsub ↦
      (hpos_entry hi hj hsub).trans_le (g.lowerMatrix_le_upperMatrix r m _ _)⟩

/-- **Theorem `thm:irr`(2)** (literal positivity corollary). -/
theorem isIrreducible_restrictedMatrix_eventually_of_pos (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r, ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, 0 < g.S n x) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, (g.restrictedLowerMatrix r m).IsIrreducible ∧
      (g.restrictedUpperMatrix r m).IsIrreducible :=
  g.isIrreducible_restrictedMatrix_eventually_of_ne_zero r fun n hn x hx ↦ (hS n hn x hx).ne'

end Irreducibility

section SpectralTransfer

private noncomputable def scalingMatrix (g : GenAffineRFIF) (valFn : Fin g.N → Set ℝ → ℝ)
    (r : Fin g.sccCount) (m : ℕ) :
    Matrix (Fin (g.gridCount r m)) (Fin (g.gridCount r m)) ℝ := by
  classical
  exact Matrix.of fun i j ↦ if g.gridInterval r m j ⊆ g.gridDomain r m i then
    valFn (g.gridOwner r m i) (g.gridInterval r m j) else 0

private lemma scalingMatrix_apply (g : GenAffineRFIF) (valFn : Fin g.N → Set ℝ → ℝ)
    (r : Fin g.sccCount) (m : ℕ) (i j : Fin (g.gridCount r m)) :
    g.scalingMatrix valFn r m i j = by
      classical
      exact if g.gridInterval r m j ⊆ g.gridDomain r m i then
        valFn (g.gridOwner r m i) (g.gridInterval r m j) else 0 := by rfl

private noncomputable def scalingStarMatrix (g : GenAffineRFIF) (valFn : Fin g.N → Set ℝ → ℝ)
    (r : Fin g.sccCount) (m : ℕ) :
    Matrix (Fin (g.gridCount r (m + 1))) (Fin (g.gridCount r (m + 1))) ℝ := by
  classical
  exact Matrix.of fun i' j' ↦ if g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i' then
    valFn (g.gridOwner r (m + 1) i') (g.gridDomain r (m + 1) i') else 0

private lemma scalingStarMatrix_apply (g : GenAffineRFIF) (valFn : Fin g.N → Set ℝ → ℝ)
    (r : Fin g.sccCount) (m : ℕ) (i' j' : Fin (g.gridCount r (m + 1))) :
    g.scalingStarMatrix valFn r m i' j' = by
      classical
      exact if g.gridInterval r (m + 1) j' ⊆ g.gridDomain r (m + 1) i' then
        valFn (g.gridOwner r (m + 1) i') (g.gridDomain r (m + 1) i') else 0 := by rfl

private lemma isEntrywiseNonneg_scalingMatrix (g : GenAffineRFIF)
    {valFn : Fin g.N → Set ℝ → ℝ} (hval : ∀ n E, 0 ≤ valFn n E)
    (r : Fin g.sccCount) (m : ℕ) :
    (g.scalingMatrix valFn r m).IsEntrywiseNonneg := fun i j ↦ by
  classical
  rw [g.scalingMatrix_apply]; split_ifs; exacts [hval _ _, le_rfl]

private lemma isEntrywiseNonneg_scalingStarMatrix (g : GenAffineRFIF)
    {valFn : Fin g.N → Set ℝ → ℝ} (hval : ∀ n E, 0 ≤ valFn n E)
    (r : Fin g.sccCount) (m : ℕ) :
    (g.scalingStarMatrix valFn r m).IsEntrywiseNonneg := fun i' j' ↦ by
  classical
  rw [g.scalingStarMatrix_apply]; split_ifs; exacts [hval _ _, le_rfl]

private lemma scalingStarMatrix_eq_zero_of_thetaTilde_sdiff_thetaSet (g : GenAffineRFIF)
    (valFn : Fin g.N → Set ℝ → ℝ) (r : Fin g.sccCount) (m : ℕ)
    {i' j' : Fin (g.gridCount r (m + 1))}
    (hi'_not : i' ∉ g.thetaSet r (m + 1)) (hj' : j' ∈ g.thetaTilde r m) :
    g.scalingStarMatrix valFn r m i' j' = 0 := by
  classical
  rw [g.scalingStarMatrix_apply]
  split_ifs with hsub
  · exfalso
    have hD_not : g.gridDomain r (m + 1) i' ∉ g.basicIntervalSet r (m + 1) := fun hmem ↦ by
      apply hi'_not
      rw [g.mem_thetaSet_iff r (m + 1) i', ← g.image_L_gridDomain r (m + 1) i']
      exact (g.mem_basicIntervalSet_succ r (m + 1) _).mpr
        ⟨g.gridOwner r (m + 1) i', g.gridOwner_mem_scc r (m + 1) i',
          g.gridDomain r (m + 1) i', hmem,
          g.gridDomain_subset_domainInterval r (m + 1) i', rfl⟩
    have hemp := (g.gridDomain_succ_dichotomy r m i').resolve_left hD_not
    have hj'_sub := (g.mem_thetaTilde_iff_subset_basicSet r m j').mp hj'
    obtain ⟨z, hz⟩ := g.gridInterval_interior_nonempty r (m + 1) j'
    have hz' := interior_mono (subset_inter hsub hj'_sub) hz
    rw [hemp] at hz'; exact hz'
  · rfl

private lemma perronRoot_submatrixClass_scalingStarMatrix_thetaTilde_eq (g : GenAffineRFIF)
    {valFn : Fin g.N → Set ℝ → ℝ} (hval : ∀ n E, 0 ≤ valFn n E)
    (r : Fin g.sccCount) (m : ℕ) :
    Matrix.perronRoot (Matrix.submatrixClass (g.scalingStarMatrix valFn r m)
        (g.thetaTilde r m : Set (Fin (g.gridCount r (m + 1))))) =
      Matrix.perronRoot (Matrix.submatrixClass (g.scalingStarMatrix valFn r m)
        (g.thetaSet r (m + 1) : Set (Fin (g.gridCount r (m + 1))))) := by
  classical
  have hnn := g.isEntrywiseNonneg_scalingStarMatrix hval r m
  set M_tilde := Matrix.submatrixClass (g.scalingStarMatrix valFn r m)
    (g.thetaTilde r m : Set (Fin (g.gridCount r (m + 1))))
  set M_succ := Matrix.submatrixClass (g.scalingStarMatrix valFn r m)
    (g.thetaSet r (m + 1) : Set (Fin (g.gridCount r (m + 1))))
  refine le_antisymm ?_
    (perronRoot_submatrixClass_le_of_subset hnn (g.thetaSet_succ_subset_thetaTilde r m))
  by_cases hlam0 : Matrix.perronRoot M_tilde = 0
  · rw [hlam0]; exact Matrix.perronRoot_nonneg _
  have hlam_pos : 0 < Matrix.perronRoot M_tilde :=
    lt_of_le_of_ne (Matrix.perronRoot_nonneg M_tilde) (Ne.symm hlam0)
  by_cases hEmpty : IsEmpty ↥(g.thetaTilde r m : Set (Fin (g.gridCount r (m + 1))))
  · rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact Matrix.perronRoot_nonneg _
  have _ : Nonempty ↥(g.thetaTilde r m : Set (Fin (g.gridCount r (m + 1)))) :=
    not_isEmpty_iff.mp hEmpty
  have hnn_tilde : M_tilde.IsEntrywiseNonneg := fun a b ↦ hnn.apply a.1 b.1
  have hnn_succ : M_succ.IsEntrywiseNonneg := fun a b ↦ hnn.apply a.1 b.1
  obtain ⟨w, hw0, hwne, hMw⟩ := perronFrobenius_nonneg hnn_tilde
  have hw_zero : ∀ i' : ↥(g.thetaTilde r m : Set (Fin (g.gridCount r (m + 1)))),
      i'.1 ∉ g.thetaSet r (m + 1) → w i' = 0 := fun i' hi'_not ↦ by
    have hrow := congrFun hMw i'
    have hsum0 : (M_tilde *ᵥ w) i' = 0 := by
      simp only [Matrix.mulVec, dotProduct, M_tilde, Matrix.submatrixClass_apply]
      exact Finset.sum_eq_zero fun j' _ ↦ by
        rw [g.scalingStarMatrix_eq_zero_of_thetaTilde_sdiff_thetaSet valFn r m hi'_not j'.2,
          zero_mul]
    rw [hsum0, Pi.smul_apply, smul_eq_mul] at hrow
    exact (mul_eq_zero.mp hrow.symm).resolve_left hlam_pos.ne'
  let u : ↥(g.thetaSet r (m + 1) : Set (Fin (g.gridCount r (m + 1)))) → ℝ :=
    fun i ↦ w ⟨i.1, g.thetaSet_succ_subset_thetaTilde r m i.2⟩
  have hu0 : 0 ≤ u := fun i ↦ hw0 _
  have hune : u ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hwne
    exact Function.ne_iff.mpr ⟨⟨i₀.1, by_contra fun hnot ↦ hi₀ (hw_zero i₀ hnot)⟩, hi₀⟩
  have hMu : M_succ *ᵥ u = Matrix.perronRoot M_tilde • u := by
    ext i
    let i_tilde : ↥(g.thetaTilde r m : Set (Fin (g.gridCount r (m + 1)))) :=
      ⟨i.1, g.thetaSet_succ_subset_thetaTilde r m i.2⟩
    have hrow := congrFun hMw i_tilde
    simp only [Matrix.mulVec, dotProduct, M_tilde, M_succ, Matrix.submatrixClass_apply,
      Pi.smul_apply, smul_eq_mul] at hrow ⊢
    rw [← hrow]
    let emb : ↥(g.thetaSet r (m + 1) : Set (Fin (g.gridCount r (m + 1)))) →
        ↥(g.thetaTilde r m : Set (Fin (g.gridCount r (m + 1)))) :=
      fun j ↦ ⟨j.1, g.thetaSet_succ_subset_thetaTilde r m j.2⟩
    have hemb_inj : Function.Injective emb := fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab)
    calc ∑ j : ↥(g.thetaSet r (m + 1) : Set (Fin (g.gridCount r (m + 1)))),
          g.scalingStarMatrix valFn r m i.1 j.1 * u j
        = ∑ j ∈ Finset.univ.map ⟨emb, hemb_inj⟩,
            g.scalingStarMatrix valFn r m i_tilde.1 j.1 * w j := by rw [Finset.sum_map]; rfl
      _ = ∑ j : ↥(g.thetaTilde r m : Set (Fin (g.gridCount r (m + 1)))),
            g.scalingStarMatrix valFn r m i_tilde.1 j.1 * w j := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
          have hj_not_theta : j.1 ∉ g.thetaSet r (m + 1) := fun hj_in ↦
            hj_not (Finset.mem_map.mpr ⟨⟨j.1, hj_in⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          rw [hw_zero j hj_not_theta, mul_zero]
  exact le_perronRoot_of_smul_le_mulVec hnn_succ hu0 hune hMu.ge

private noncomputable def omegaTildeEquiv (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (Ω : Finset (Fin (g.gridCount r m))) :
    ↥(Ω : Set (Fin (g.gridCount r m))) × Fin (g.period r) ≃
      ↥(g.omegaTilde r m Ω : Set (Fin (g.gridCount r (m + 1)))) :=
  Equiv.ofBijective
    (fun p ↦ ⟨g.gridChild r m p.1.1 p.2,
      (g.mem_omegaTilde_iff r m Ω _).mpr ⟨p.1.1, p.1.2, p.2, rfl⟩⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        have hpair := Prod.mk.inj ((g.gridChild_injective r m) (Subtype.mk.inj h))
        exact Prod.ext (Subtype.ext hpair.1) hpair.2,
      fun ⟨i', hi'⟩ ↦ by
        obtain ⟨i, hi, c, rfl⟩ := (g.mem_omegaTilde_iff r m Ω i').mp hi'
        exact ⟨(⟨i, hi⟩, c), rfl⟩⟩

private lemma omegaTildeEquiv_apply (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (Ω : Finset (Fin (g.gridCount r m)))
    (p : ↥(Ω : Set (Fin (g.gridCount r m))) × Fin (g.period r)) :
    (g.omegaTildeEquiv r m Ω p).1 = g.gridChild r m p.1.1 p.2 := by rfl

private lemma eq_of_gridInterval_gridChild_subset (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m : ℕ) {j ℓ : Fin (g.gridCount r m)} {d : Fin (g.period r)}
    (hsub : g.gridInterval r (m + 1) (g.gridChild r m j d) ⊆ g.gridInterval r m ℓ) : j = ℓ := by
  by_contra hne
  obtain ⟨z, hz⟩ := g.gridInterval_interior_nonempty r (m + 1) (g.gridChild r m j d)
  have hemp := g.gridInterval_disjoint_interior r m hne; rw [interior_inter] at hemp
  have hz' : z ∈ interior (g.gridInterval r m j) ∩ interior (g.gridInterval r m ℓ) :=
    ⟨interior_mono (g.gridInterval_gridChild_subset r m j d) hz, interior_mono hsub hz⟩
  rw [hemp] at hz'; exact hz'

private lemma gridDomain_gridChild_cases (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (Ω : Finset (Fin (g.gridCount r m))) (i : ↥(Ω : Set (Fin (g.gridCount r m))))
    (c : Fin (g.period r)) :
    (∃ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
      g.gridDomain r (m + 1) (g.gridChild r m i.1 c) = g.gridInterval r m ℓ.1 ∧
      g.gridInterval r m ℓ.1 ⊆ g.gridDomain r m i.1 ∧
      ∀ (j : ↥(Ω : Set (Fin (g.gridCount r m)))) (d : Fin (g.period r)),
        (g.gridInterval r (m + 1) (g.gridChild r m j.1 d) ⊆
          g.gridDomain r (m + 1) (g.gridChild r m i.1 c)) ↔ j = ℓ) ∨
    ((¬ ∃ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
        g.gridDomain r (m + 1) (g.gridChild r m i.1 c) = g.gridInterval r m ℓ.1) ∧
      ∀ (j : ↥(Ω : Set (Fin (g.gridCount r m)))) (d : Fin (g.period r)),
        ¬ g.gridInterval r (m + 1) (g.gridChild r m j.1 d) ⊆
          g.gridDomain r (m + 1) (g.gridChild r m i.1 c)) := by
  let i' := g.gridChild r m i.1 c
  by_cases hex : ∃ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
      g.gridDomain r (m + 1) i' = g.gridInterval r m ℓ.1
  · obtain ⟨ℓ, hℓ⟩ := hex
    exact Or.inl ⟨ℓ, hℓ, (g.gridInterval_subset_gridDomain_of_gridDomain_gridChild_eq r m hℓ).1,
      fun j d ↦ ⟨fun hsub ↦ Subtype.ext (g.eq_of_gridInterval_gridChild_subset r m (hℓ ▸ hsub)),
        by rintro rfl; rw [hℓ]; exact g.gridInterval_gridChild_subset r m j.1 d⟩⟩
  · right; refine ⟨hex, fun j d hsub ↦ ?_⟩
    obtain ⟨n_i, p_i, hD_eq⟩ := g.gridDomain_succ_eq_sub_cell r m i'
    by_cases hn_scc : n_i ∈ g.toRFIFData.scc r
    · obtain ⟨t, ht⟩ := g.exists_sccElem_eq_of_mem_scc r hn_scc
      let ℓ := g.gridIndexEquiv r m (t, p_i)
      have hDj : g.gridDomain r (m + 1) i' = g.gridInterval r m ℓ := by
        rw [hD_eq, gridInterval_def, g.gridOwner_gridIndexEquiv, ht, g.gridOffset_gridIndexEquiv]
      exact hex ⟨j, (g.eq_of_gridInterval_gridChild_subset r m (hDj ▸ hsub)) ▸ hDj⟩
    · obtain ⟨z, hz⟩ := g.gridInterval_interior_nonempty r (m + 1) (g.gridChild r m j.1 d)
      have hz_sub_n : z ∈ interior (g.subinterval n_i) := by
        refine interior_mono (fun y hy ↦ ?_) (interior_mono hsub hz)
        rw [hD_eq] at hy; rw [RFIFData.mem_subinterval_iff]
        have hlen := g.gridLen_pos r m
        have hp_le : (p_i.1 : ℝ) + 1 ≤ (g.period r : ℝ) ^ m := by exact_mod_cast p_i.isLt
        have hmul : ((p_i.1 : ℝ) + 1) * g.gridLen r m ≤ g.stepLen :=
          (mul_le_mul_of_nonneg_right hp_le hlen.le).trans_eq
            (g.stepLen_eq_pow_mul_gridLen r m).symm
        exact ⟨by nlinarith [hy.1], by linarith [hy.2, g.subinterval_len_eq n_i]⟩
      have hz_sub_q : z ∈ interior (g.subinterval (g.gridOwner r m j.1)) :=
        interior_mono ((g.gridInterval_gridChild_subset r m j.1 d).trans
          (g.gridInterval_subset_subinterval r m j.1)) hz
      have hne_nq : n_i ≠ g.gridOwner r m j.1 :=
        fun heq ↦ hn_scc (heq ▸ g.gridOwner_mem_scc r m j.1)
      rw [RFIFData.subinterval_def, interior_Icc] at hz_sub_n hz_sub_q
      rcases lt_or_gt_of_ne hne_nq with hlt | hgt
      · have := g.hx.monotone (Fin.succ_le_castSucc_iff.mpr hlt); linarith [hz_sub_n.2, hz_sub_q.1]
      · have := g.hx.monotone (Fin.succ_le_castSucc_iff.mpr hgt); linarith [hz_sub_n.1, hz_sub_q.2]

private lemma sum_period_gridChild_eq (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (Ω : Finset (Fin (g.gridCount r m))) (i : ↥(Ω : Set (Fin (g.gridCount r m))))
    (f : ↥(Ω : Set (Fin (g.gridCount r m))) → ℝ)
    (hf0 : ∀ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
      ¬ g.gridInterval r m ℓ.1 ⊆ g.gridDomain r m i.1 → f ℓ = 0) :
    (∑ c : Fin (g.period r), by
      classical
      exact if h : ∃ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
          g.gridDomain r (m + 1) (g.gridChild r m i.1 c) = g.gridInterval r m ℓ.1 then
        f h.choose else 0) =
      ∑ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))), f ℓ := by
  classical
  let C_good : Finset (Fin (g.period r)) := Finset.univ.filter fun c ↦
    ∃ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
      g.gridDomain r (m + 1) (g.gridChild r m i.1 c) = g.gridInterval r m ℓ.1
  let L_good : Finset ↥(Ω : Set (Fin (g.gridCount r m))) := Finset.univ.filter fun ℓ ↦
    g.gridInterval r m ℓ.1 ⊆ g.gridDomain r m i.1
  have hL : (∑ c : Fin (g.period r),
      if h : ∃ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
          g.gridDomain r (m + 1) (g.gridChild r m i.1 c) = g.gridInterval r m ℓ.1 then
        f h.choose else 0) = ∑ c ∈ C_good,
      if h : ∃ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
          g.gridDomain r (m + 1) (g.gridChild r m i.1 c) = g.gridInterval r m ℓ.1 then
        f h.choose else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
    split_ifs with hex
    exacts [absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hex⟩) hc, rfl]
  have hR : ∑ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))), f ℓ = ∑ ℓ ∈ L_good, f ℓ := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hℓ ↦ ?_).symm
    exact hf0 ℓ fun hsub ↦ hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hsub⟩)
  rw [hL, hR]
  refine Finset.sum_bij (fun c hc ↦ (Finset.mem_filter.mp hc).2.choose) ?_ ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (g.gridInterval_subset_gridDomain_of_gridDomain_gridChild_eq r m
        (Finset.mem_filter.mp hc).2.choose_spec).1⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have h1 := (Finset.mem_filter.mp hc₁).2.choose_spec
    have h2 := (Finset.mem_filter.mp hc₂).2.choose_spec
    rw [heq] at h1; exact g.gridChild_unique_of_gridDomain_eq r m h1 h2
  · intro ℓ hℓ
    obtain ⟨c, _, hdom⟩ := g.exists_gridChild_image_eq_of_gridInterval_subset_gridDomain r m i.1 ℓ.1
      (Finset.mem_filter.mp hℓ).2
    have hc : c ∈ C_good := Finset.mem_filter.mpr ⟨Finset.mem_univ c, ℓ, hdom⟩
    exact ⟨c, hc, Subtype.ext (g.eq_of_gridInterval_eq r m
      ((Finset.mem_filter.mp hc).2.choose_spec.symm.trans hdom))⟩
  · intro c hc
    split_ifs with hnot; exacts [rfl, absurd (Finset.mem_filter.mp hc).2 hnot]

private lemma scalingStarMatrix_mulVec_omegaTilde (g : GenAffineRFIF)
    (valFn : Fin g.N → Set ℝ → ℝ) (r : Fin g.sccCount) (m : ℕ)
    (Ω : Finset (Fin (g.gridCount r m)))
    (f : ↥(g.omegaTilde r m Ω : Set (Fin (g.gridCount r (m + 1)))) → ℝ)
    (i : ↥(Ω : Set (Fin (g.gridCount r m)))) (c : Fin (g.period r)) :
    ((Matrix.submatrixClass (g.scalingStarMatrix valFn r m)
        (g.omegaTilde r m Ω : Set (Fin (g.gridCount r (m + 1))))) *ᵥ f)
      (g.omegaTildeEquiv r m Ω (i, c)) = by
      classical
      exact if h : ∃ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
          g.gridDomain r (m + 1) (g.gridChild r m i.1 c) = g.gridInterval r m ℓ.1 then
        g.scalingMatrix valFn r m i.1 h.choose.1 *
          ∑ d : Fin (g.period r), f (g.omegaTildeEquiv r m Ω (h.choose, d))
      else 0 := by
  classical
  let eqv := g.omegaTildeEquiv r m Ω
  change ((Matrix.submatrixClass (g.scalingStarMatrix valFn r m)
      (g.omegaTilde r m Ω : Set (Fin (g.gridCount r (m + 1))))) *ᵥ f) (eqv (i, c)) = _
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrixClass_apply]
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  rcases g.gridDomain_gridChild_cases r m Ω i c with ⟨ℓ, hdom, hsub_dom, hiff⟩ | ⟨hnot, hno⟩
  · split_ifs with h
    · have hchoose : h.choose = ℓ :=
        Subtype.ext (g.eq_of_gridInterval_eq r m (h.choose_spec.symm.trans hdom))
      rw [hchoose]
      have hrow_eq : ∀ j : ↥(Ω : Set (Fin (g.gridCount r m))),
          (∑ d : Fin (g.period r),
            g.scalingStarMatrix valFn r m (eqv (i, c)).1 (eqv (j, d)).1 * f (eqv (j, d))) =
          if j = ℓ then
            g.scalingMatrix valFn r m i.1 ℓ.1 * ∑ d : Fin (g.period r), f (eqv (ℓ, d))
          else 0 := fun j ↦ by
        have hcongr : ∀ d : Fin (g.period r),
            g.scalingStarMatrix valFn r m (eqv (i, c)).1 (eqv (j, d)).1 * f (eqv (j, d)) =
              (if j = ℓ then g.scalingMatrix valFn r m i.1 ℓ.1 else 0) * f (eqv (j, d)) := by
          intro d; congr 1
          rw [g.omegaTildeEquiv_apply, g.omegaTildeEquiv_apply]; dsimp only
          rw [g.scalingStarMatrix_apply, g.scalingMatrix_apply]
          by_cases hj : j = ℓ
          · subst hj
            have h1 := (hiff j d).mpr rfl
            split_ifs
            · rw [g.gridOwner_gridChild, hdom]
            · rename_i hne; exact absurd rfl hne
          · have h1 : ¬ g.gridInterval r (m + 1) (g.gridChild r m j.1 d) ⊆
                g.gridDomain r (m + 1) (g.gridChild r m i.1 c) := fun h ↦ hj ((hiff j d).mp h)
            split_ifs
            rfl
        simp_rw [hcongr, ← Finset.mul_sum]
        split_ifs with hj
        · subst hj; rfl
        · rw [zero_mul]
      simp_rw [hrow_eq]; simp [eqv]
    · exact absurd ⟨ℓ, hdom⟩ h
  · split_ifs
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
    rw [g.omegaTildeEquiv_apply, g.omegaTildeEquiv_apply]; dsimp only
    rw [g.scalingStarMatrix_apply]
    split_ifs with h; exacts [absurd h (hno j d), zero_mul _]

private lemma perronRoot_submatrixClass_scalingMatrix_eq_omegaTilde (g : GenAffineRFIF)
    {valFn : Fin g.N → Set ℝ → ℝ} (hval : ∀ n E, 0 ≤ valFn n E)
    (r : Fin g.sccCount) (m : ℕ) (Ω : Finset (Fin (g.gridCount r m))) :
    Matrix.perronRoot (Matrix.submatrixClass (g.scalingMatrix valFn r m)
        (Ω : Set (Fin (g.gridCount r m)))) =
      Matrix.perronRoot (Matrix.submatrixClass (g.scalingStarMatrix valFn r m)
        (g.omegaTilde r m Ω : Set (Fin (g.gridCount r (m + 1))))) := by
  classical
  by_cases hEmpty : IsEmpty ↥(Ω : Set (Fin (g.gridCount r m)))
  · have _ : IsEmpty ↥(g.omegaTilde r m Ω : Set (Fin (g.gridCount r (m + 1)))) :=
      ⟨fun ⟨i', hi'⟩ ↦ by
        obtain ⟨i, hi, _⟩ := (g.mem_omegaTilde_iff r m Ω i').mp hi'
        exact hEmpty.false ⟨i, hi⟩⟩
    rw [Matrix.perronRoot_eq_zero_of_isEmpty, Matrix.perronRoot_eq_zero_of_isEmpty]
  have _ : Nonempty ↥(Ω : Set (Fin (g.gridCount r m))) := not_isEmpty_iff.mp hEmpty
  let eqv := g.omegaTildeEquiv r m Ω
  have _ : Nonempty ↥(g.omegaTilde r m Ω : Set (Fin (g.gridCount r (m + 1)))) :=
    ⟨eqv (Classical.arbitrary _, ⟨0, g.period_pos r⟩)⟩
  set M := g.scalingMatrix valFn r m
  set AΩ := Matrix.submatrixClass M (Ω : Set (Fin (g.gridCount r m)))
  set AΩ_star := Matrix.submatrixClass (g.scalingStarMatrix valFn r m)
    (g.omegaTilde r m Ω : Set (Fin (g.gridCount r (m + 1))))
  have hnn_M := g.isEntrywiseNonneg_scalingMatrix hval r m
  have hnn_Ms := g.isEntrywiseNonneg_scalingStarMatrix hval r m
  have hnn_AΩ : AΩ.IsEntrywiseNonneg := fun a b ↦ hnn_M.apply a.1 b.1
  have hnn_AΩs : AΩ_star.IsEntrywiseNonneg := fun a b ↦ hnn_Ms.apply a.1 b.1
  have h_le_1 : Matrix.perronRoot AΩ_star ≤ Matrix.perronRoot AΩ := by
    by_cases hlam0 : Matrix.perronRoot AΩ_star = 0
    · rw [hlam0]; exact Matrix.perronRoot_nonneg _
    obtain ⟨w, hw0, hwne, hMw⟩ := perronFrobenius_nonneg hnn_AΩs
    let u : ↥(Ω : Set (Fin (g.gridCount r m))) → ℝ := fun i ↦
      ∑ c : Fin (g.period r), w (eqv (i, c))
    have hu0 : 0 ≤ u := fun i ↦ Finset.sum_nonneg fun c _ ↦ hw0 _
    have hune : u ≠ 0 := by
      obtain ⟨j', hj'⟩ := Function.ne_iff.mp hwne
      obtain ⟨⟨i₀, c₀⟩, rfl⟩ := eqv.surjective j'
      have hu_pos : 0 < u i₀ :=
        (lt_of_le_of_ne (hw0 (eqv (i₀, c₀))) (Ne.symm hj')).trans_le
          (Finset.single_le_sum (fun c _ ↦ hw0 (eqv (i₀, c))) (Finset.mem_univ c₀))
      exact Function.ne_iff.mpr ⟨i₀, hu_pos.ne'⟩
    have hAu : AΩ *ᵥ u = Matrix.perronRoot AΩ_star • u := by
      ext i
      have hterm : ∀ c : Fin (g.period r),
          Matrix.perronRoot AΩ_star * w (eqv (i, c)) =
            if h : ∃ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
                g.gridDomain r (m + 1) (g.gridChild r m i.1 c) = g.gridInterval r m ℓ.1 then
              M i.1 h.choose.1 * u h.choose else 0 := fun c ↦ by
        have hrow := congrFun hMw (eqv (i, c))
        rw [g.scalingStarMatrix_mulVec_omegaTilde valFn r m Ω w i c] at hrow
        exact hrow.symm
      simp only [Pi.smul_apply, smul_eq_mul, u, Finset.mul_sum]; simp_rw [hterm]
      rw [g.sum_period_gridChild_eq r m Ω i (fun ℓ ↦ M i.1 ℓ.1 * u ℓ) fun ℓ hnot ↦ by
        dsimp only [M]; rw [g.scalingMatrix_apply]; split_ifs; rw [zero_mul]]
      rfl
    exact le_perronRoot_of_smul_le_mulVec hnn_AΩ hu0 hune hAu.ge
  have h_le_2 : Matrix.perronRoot AΩ ≤ Matrix.perronRoot AΩ_star := by
    by_cases hmu0 : Matrix.perronRoot AΩ = 0
    · rw [hmu0]; exact Matrix.perronRoot_nonneg _
    have hmu_pos : 0 < Matrix.perronRoot AΩ :=
      lt_of_le_of_ne (Matrix.perronRoot_nonneg AΩ) (Ne.symm hmu0)
    obtain ⟨v, hv0, hvne, hMv⟩ := perronFrobenius_nonneg hnn_AΩ
    let v_tilde : ↥(g.omegaTilde r m Ω : Set (Fin (g.gridCount r (m + 1)))) → ℝ := fun i' ↦
      let i := (eqv.symm i').1; let c := (eqv.symm i').2
      if h : ∃ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
          g.gridDomain r (m + 1) (g.gridChild r m i.1 c) = g.gridInterval r m ℓ.1 then
        M i.1 h.choose.1 * v h.choose else 0
    have hv_tilde_apply : ∀ (i : ↥(Ω : Set (Fin (g.gridCount r m)))) (c : Fin (g.period r)),
        v_tilde (eqv (i, c)) =
          if h : ∃ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
              g.gridDomain r (m + 1) (g.gridChild r m i.1 c) = g.gridInterval r m ℓ.1 then
            M i.1 h.choose.1 * v h.choose else 0 := fun i c ↦ by
      dsimp only [v_tilde]; rw [eqv.symm_apply_apply]
    have hv_tilde0 : 0 ≤ v_tilde := fun i' ↦ by
      dsimp only [v_tilde]; split_ifs; exacts [mul_nonneg (hnn_M.apply _ _) (hv0 _), le_rfl]
    have hsum_v : ∀ i : ↥(Ω : Set (Fin (g.gridCount r m))),
        (∑ c : Fin (g.period r), v_tilde (g.omegaTildeEquiv r m Ω (i, c))) =
          Matrix.perronRoot AΩ * v i := fun i ↦ by
      change (∑ c : Fin (g.period r), v_tilde (eqv (i, c))) = _
      simp_rw [hv_tilde_apply]
      rw [g.sum_period_gridChild_eq r m Ω i (fun ℓ ↦ M i.1 ℓ.1 * v ℓ) fun ℓ hnot ↦ by
        dsimp only [M]; rw [g.scalingMatrix_apply]; split_ifs; rw [zero_mul]]
      exact congrFun hMv i
    have hv_tildene : v_tilde ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvne
      have hsum_pos : 0 < ∑ c : Fin (g.period r), v_tilde (g.omegaTildeEquiv r m Ω (i₀, c)) := by
        rw [hsum_v i₀]; exact mul_pos hmu_pos (lt_of_le_of_ne (hv0 i₀) (Ne.symm hi₀))
      intro hv0_eq; simp [hv0_eq] at hsum_pos
    have hAv_tilde : AΩ_star *ᵥ v_tilde = Matrix.perronRoot AΩ • v_tilde := by
      ext i'
      obtain ⟨⟨i, c⟩, rfl⟩ := eqv.surjective i'
      change (AΩ_star *ᵥ v_tilde) (g.omegaTildeEquiv r m Ω (i, c)) =
        (Matrix.perronRoot AΩ • v_tilde) (g.omegaTildeEquiv r m Ω (i, c))
      rw [g.scalingStarMatrix_mulVec_omegaTilde valFn r m Ω v_tilde i c]
      simp_rw [hsum_v]
      rw [Pi.smul_apply, smul_eq_mul]
      change (if h : ∃ ℓ : ↥(Ω : Set (Fin (g.gridCount r m))),
          g.gridDomain r (m + 1) (g.gridChild r m i.1 c) = g.gridInterval r m ℓ.1 then
        M i.1 h.choose.1 * (Matrix.perronRoot AΩ * v h.choose) else 0) =
        Matrix.perronRoot AΩ * v_tilde (eqv (i, c))
      rw [hv_tilde_apply i c]
      split_ifs <;> ring
    exact le_perronRoot_of_smul_le_mulVec hnn_AΩs hv_tilde0 hv_tildene hAv_tilde.ge
  exact le_antisymm h_le_2 h_le_1

/-- **Lemma `lem:new-eq`** for $\overline{M}_{r, m+1}^*$:
$\rho(\overline{M}_{r, m+1}^*|_{\widetilde{\Theta}_{r, m+1}}) =
\rho(\overline{M}_{r, m+1}^*|_{\Theta_{r, m+2}})$. -/
theorem perronRoot_submatrixClass_upperStarMatrix_thetaTilde_eq (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) :
    Matrix.perronRoot (Matrix.submatrixClass (g.upperStarMatrix r m)
        (g.thetaTilde r m : Set (Fin (g.gridCount r (m + 1))))) =
      Matrix.perronRoot (Matrix.submatrixClass (g.upperStarMatrix r m)
        (g.thetaSet r (m + 1) : Set (Fin (g.gridCount r (m + 1))))) :=
  g.perronRoot_submatrixClass_scalingStarMatrix_thetaTilde_eq
    (fun n E ↦ absSupOn_nonneg (g.S n) E) r m

/-- **Lemma `lem:new-eq`** for $\underline{M}_{r, m+1}^*$:
$\rho(\underline{M}_{r, m+1}^*|_{\widetilde{\Theta}_{r, m+1}}) =
\rho(\underline{M}_{r, m+1}^*|_{\Theta_{r, m+2}})$. -/
theorem perronRoot_submatrixClass_lowerStarMatrix_thetaTilde_eq (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) :
    Matrix.perronRoot (Matrix.submatrixClass (g.lowerStarMatrix r m)
        (g.thetaTilde r m : Set (Fin (g.gridCount r (m + 1))))) =
      Matrix.perronRoot (Matrix.submatrixClass (g.lowerStarMatrix r m)
        (g.thetaSet r (m + 1) : Set (Fin (g.gridCount r (m + 1))))) :=
  g.perronRoot_submatrixClass_scalingStarMatrix_thetaTilde_eq
    (fun n E ↦ absInfOn_nonneg (g.S n) E) r m

/-- **Lemma `lem:3-rho-key-lem-1`** for $\overline{M}_{r, m+1}$:
$\rho(\overline{M}_{r, m+1}|_\Omega) = \rho(\overline{M}_{r, m+1}^*|_{\widetilde{\Omega}})$. -/
theorem perronRoot_submatrixClass_upperMatrix_eq_omegaTilde (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) (Ω : Finset (Fin (g.gridCount r m))) :
    Matrix.perronRoot (Matrix.submatrixClass (g.upperMatrix r m)
        (Ω : Set (Fin (g.gridCount r m)))) =
      Matrix.perronRoot (Matrix.submatrixClass (g.upperStarMatrix r m)
        (g.omegaTilde r m Ω : Set (Fin (g.gridCount r (m + 1))))) :=
  g.perronRoot_submatrixClass_scalingMatrix_eq_omegaTilde
    (fun n E ↦ absSupOn_nonneg (g.S n) E) r m Ω

/-- **Lemma `lem:3-rho-key-lem-1`** for $\underline{M}_{r, m+1}$:
$\rho(\underline{M}_{r, m+1}|_\Omega) = \rho(\underline{M}_{r, m+1}^*|_{\widetilde{\Omega}})$. -/
theorem perronRoot_submatrixClass_lowerMatrix_eq_omegaTilde (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) (Ω : Finset (Fin (g.gridCount r m))) :
    Matrix.perronRoot (Matrix.submatrixClass (g.lowerMatrix r m)
        (Ω : Set (Fin (g.gridCount r m)))) =
      Matrix.perronRoot (Matrix.submatrixClass (g.lowerStarMatrix r m)
        (g.omegaTilde r m Ω : Set (Fin (g.gridCount r (m + 1))))) :=
  g.perronRoot_submatrixClass_scalingMatrix_eq_omegaTilde
    (fun n E ↦ absInfOn_nonneg (g.S n) E) r m Ω

/-- Combined transfer $\rho(\overline{M}_{r, m+1}|_{\Theta_{r, m+1}}) =
\rho(\overline{M}_{r, m+1}^*|_{\Theta_{r, m+2}})$. -/
theorem perronRoot_restrictedUpperMatrix_eq_thetaSet_succ (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) :
    Matrix.perronRoot (g.restrictedUpperMatrix r m) =
      Matrix.perronRoot (Matrix.submatrixClass (g.upperStarMatrix r m)
        (g.thetaSet r (m + 1) : Set (Fin (g.gridCount r (m + 1))))) := by
  rw [restrictedUpperMatrix_def, g.perronRoot_submatrixClass_upperMatrix_eq_omegaTilde,
    ← g.thetaTilde_eq_omegaTilde, g.perronRoot_submatrixClass_upperStarMatrix_thetaTilde_eq]

/-- Combined transfer $\rho(\underline{M}_{r, m+1}|_{\Theta_{r, m+1}}) =
\rho(\underline{M}_{r, m+1}^*|_{\Theta_{r, m+2}})$. -/
theorem perronRoot_restrictedLowerMatrix_eq_thetaSet_succ (g : GenAffineRFIF)
    (r : Fin g.sccCount) (m : ℕ) :
    Matrix.perronRoot (g.restrictedLowerMatrix r m) =
      Matrix.perronRoot (Matrix.submatrixClass (g.lowerStarMatrix r m)
        (g.thetaSet r (m + 1) : Set (Fin (g.gridCount r (m + 1))))) := by
  rw [restrictedLowerMatrix_def, g.perronRoot_submatrixClass_lowerMatrix_eq_omegaTilde,
    ← g.thetaTilde_eq_omegaTilde, g.perronRoot_submatrixClass_lowerStarMatrix_thetaTilde_eq]

end SpectralTransfer

section Convergence

/-- **Theorem `thm:rho-up-sub`(1)** (monotonicity): the upper spectral radii
$\rho(\overline{M}_{r, m+1}|_{\Theta_{r, m+1}})$ are antitone in `m : ℕ`. -/
theorem perronRoot_restrictedUpperMatrix_antitone (g : GenAffineRFIF) (r : Fin g.sccCount) :
    Antitone (fun m : ℕ ↦ Matrix.perronRoot (g.restrictedUpperMatrix r m)) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  rw [g.perronRoot_restrictedUpperMatrix_eq_thetaSet_succ r m, g.restrictedUpperMatrix_def]
  exact perronRoot_le_of_entrywise_le_of_nonneg
    (fun i j ↦ g.isEntrywiseNonneg_upperMatrix r (m + 1) i.1 j.1)
    fun i j ↦ g.upperMatrix_succ_le_upperStarMatrix r m i.1 j.1

/-- Limiting upper spectral radius
$\rho_r := \inf_m \rho(\overline{M}_{r, m+1}|_{\Theta_{r, m+1}})$. -/
noncomputable def upperRho (g : GenAffineRFIF) (r : Fin g.sccCount) : ℝ :=
  ⨅ m : ℕ, Matrix.perronRoot (g.restrictedUpperMatrix r m)

/-- Definitional unfolding of `upperRho`. -/
lemma upperRho_def (g : GenAffineRFIF) (r : Fin g.sccCount) :
    g.upperRho r = ⨅ m : ℕ, Matrix.perronRoot (g.restrictedUpperMatrix r m) := by rfl

/-- Nonnegativity `0 ≤ g.upperRho r`. -/
theorem upperRho_nonneg (g : GenAffineRFIF) (r : Fin g.sccCount) : 0 ≤ g.upperRho r := by
  rw [upperRho_def]; exact le_ciInf fun m ↦ Matrix.perronRoot_nonneg _

/-- Upper bound `g.upperRho r ≤ Matrix.perronRoot (g.restrictedUpperMatrix r m)` for all `m`. -/
theorem upperRho_le (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ) :
    g.upperRho r ≤ Matrix.perronRoot (g.restrictedUpperMatrix r m) := by
  rw [upperRho_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun k ↦ Matrix.perronRoot_nonneg _⟩ m

/-- **Theorem `thm:rho-up-sub`(1)** (convergence):
$\rho(\overline{M}_{r, m+1}|_{\Theta_{r, m+1}}) \to \rho_r$ as $m \to \infty$. -/
theorem tendsto_perronRoot_restrictedUpperMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) :
    Tendsto (fun m : ℕ ↦ Matrix.perronRoot (g.restrictedUpperMatrix r m)) atTop
      (𝓝 (g.upperRho r)) := by
  rw [upperRho_def]
  exact tendsto_atTop_ciInf (g.perronRoot_restrictedUpperMatrix_antitone r)
    ⟨0, Set.forall_mem_range.mpr fun k ↦ Matrix.perronRoot_nonneg _⟩

/-- **Theorem `thm:rho-up-sub`(2)** (monotonicity): the lower spectral radii
$\rho(\underline{M}_{r, m+1}|_{\Theta_{r, m+1}})$ are monotone in `m : ℕ`. -/
theorem perronRoot_restrictedLowerMatrix_monotone (g : GenAffineRFIF) (r : Fin g.sccCount) :
    Monotone (fun m : ℕ ↦ Matrix.perronRoot (g.restrictedLowerMatrix r m)) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [g.perronRoot_restrictedLowerMatrix_eq_thetaSet_succ r m, g.restrictedLowerMatrix_def]
  exact perronRoot_le_of_entrywise_le_of_nonneg
    (fun i j ↦ g.isEntrywiseNonneg_lowerStarMatrix r m i.1 j.1)
    fun i j ↦ g.lowerStarMatrix_le_lowerMatrix_succ r m i.1 j.1

/-- Universal bound $\rho(\underline{M}_{r, m+1}|_{\Theta_{r, m+1}}) \le \rho_r$ for all
`m : ℕ`. -/
theorem perronRoot_restrictedLowerMatrix_le_upperRho (g : GenAffineRFIF) (r : Fin g.sccCount)
    (m : ℕ) :
    Matrix.perronRoot (g.restrictedLowerMatrix r m) ≤ g.upperRho r := by
  rw [upperRho_def]; refine le_ciInf fun k ↦ ?_
  have h1 := g.perronRoot_restrictedLowerMatrix_monotone r (le_max_left m k)
  have h2 := perronRoot_le_of_entrywise_le_of_nonneg
    (g.isEntrywiseNonneg_restrictedLowerMatrix r (max m k))
    (g.restrictedLowerMatrix_le_restrictedUpperMatrix r (max m k))
  exact (h1.trans h2).trans (g.perronRoot_restrictedUpperMatrix_antitone r (le_max_right m k))

/-- Unconditional existence of the limit of $\rho(\underline{M}_{r, m+1}|_{\Theta_{r, m+1}})$ as
$m \to \infty$ (`thm:rho-up-sub`(2), first part). -/
theorem exists_tendsto_perronRoot_restrictedLowerMatrix (g : GenAffineRFIF) (r : Fin g.sccCount) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ g.upperRho r ∧
      Tendsto (fun m : ℕ ↦ Matrix.perronRoot (g.restrictedLowerMatrix r m)) atTop (𝓝 L) := by
  let L : ℝ := ⨆ m : ℕ, Matrix.perronRoot (g.restrictedLowerMatrix r m)
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ Matrix.perronRoot (g.restrictedLowerMatrix r m)) :=
    ⟨g.upperRho r, Set.forall_mem_range.mpr (g.perronRoot_restrictedLowerMatrix_le_upperRho r)⟩
  refine ⟨L, (Matrix.perronRoot_nonneg _).trans (le_ciSup hbdd 0),
    ciSup_le (g.perronRoot_restrictedLowerMatrix_le_upperRho r),
    tendsto_atTop_ciSup (g.perronRoot_restrictedLowerMatrix_monotone r) hbdd⟩

/-- Diameter bound $|x - y| \le \mathrm{gridLen}(r, m)$ on `g.gridDomain r (m + 1) i`. -/
theorem gridDomain_succ_dist_le (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (i : Fin (g.gridCount r (m + 1))) {x y : ℝ}
    (hx : x ∈ g.gridDomain r (m + 1) i) (hy : y ∈ g.gridDomain r (m + 1) i) :
    |x - y| ≤ g.gridLen r m := by
  obtain ⟨_, _, hD⟩ := g.gridDomain_succ_eq_sub_cell r m i
  rw [hD, mem_Icc] at hx hy; rw [abs_le]; constructor <;> linarith

/-- Diameter bound $|x - y| \le \mathrm{gridLen}(r, m)$ on `g.gridInterval r m j`. -/
theorem gridInterval_dist_le (g : GenAffineRFIF) (r : Fin g.sccCount) (m : ℕ)
    (j : Fin (g.gridCount r m)) {x y : ℝ}
    (hx : x ∈ g.gridInterval r m j) (hy : y ∈ g.gridInterval r m j) :
    |x - y| ≤ g.gridLen r m := by
  rw [g.gridInterval_eq_global r m j, mem_Icc] at hx hy; rw [abs_le]; constructor <;> linarith

/-- Vanishing grid width $\mathrm{gridLen}(r, m) \to 0$ as $m \to \infty$. -/
theorem tendsto_gridLen_zero (g : GenAffineRFIF) (r : Fin g.sccCount) :
    Tendsto (fun m : ℕ ↦ g.gridLen r m) atTop (𝓝 0) := by
  have hT_gt : (1 : ℝ) < (g.period r : ℝ) := by exact_mod_cast g.two_le_period r
  have hinv_pow : Tendsto (fun m : ℕ ↦ ((g.period r : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hT_gt)
  have hmul : Tendsto (fun m : ℕ ↦ g.stepLen * ((g.period r : ℝ)⁻¹) ^ m) atTop
      (𝓝 (g.stepLen * 0)) := tendsto_const_nhds.mul hinv_pow
  rw [mul_zero] at hmul
  refine hmul.congr fun m ↦ ?_
  rw [g.gridLen_def, div_eq_mul_inv, inv_pow]

/-- **Theorem `thm:rho-up-sub`(2)** (sharp nonvanishing form): if `S_n ≠ 0` on `D_n ∩ K_r` for
all `n ∈ Λ_r`, then $\rho(\underline{M}_{r, m+1}|_{\Theta_{r, m+1}}) \to \rho_r$. -/
theorem tendsto_perronRoot_restrictedLowerMatrix_of_ne_zero (g : GenAffineRFIF)
    (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r, ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, g.S n x ≠ 0) :
    Tendsto (fun m : ℕ ↦ Matrix.perronRoot (g.restrictedLowerMatrix r m)) atTop
      (𝓝 (g.upperRho r)) := by
  classical
  obtain ⟨k₁, hk₁⟩ := g.exists_level_compact_ne_zero r hS
  have hmin_n : ∀ n : Fin g.N, ∃ s : ℝ, 0 < s ∧
      (n ∈ g.toRFIFData.scc r → ∀ x ∈ g.domainInterval n ∩ g.basicSet r k₁, s ≤ |g.S n x|) := by
    intro n
    by_cases hn : n ∈ g.toRFIFData.scc r
    · by_cases hne : (g.domainInterval n ∩ g.basicSet r k₁).Nonempty
      · have hcomp := (g.isCompact_domainInterval n).inter_right (g.isClosed_basicSet r k₁)
        obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne ((g.hA2 n).1.mono inter_subset_left).abs
        exact ⟨|g.S n x₀|, abs_pos.mpr (hk₁ k₁ le_rfl n hn x₀ hx₀),
          fun _ x hx ↦ isMinOn_iff.mp hmin x hx⟩
      · exact ⟨1, one_pos, fun _ x hx ↦ absurd ⟨x, hx⟩ hne⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hn⟩
  choose sfn hsfn_pos hsfn_le using hmin_n
  have hscc_ne : (g.toRFIFData.scc r).Nonempty := by
    have hscc := g.toRFIFData.isSCC_scc r; rw [isSCC_def, isStronglyConnectedSet_def] at hscc
    exact Finset.coe_nonempty.mp hscc.1.1
  let s_r : ℝ := (g.toRFIFData.scc r).inf' hscc_ne sfn
  have hs_r_pos : 0 < s_r := (Finset.lt_inf'_iff _).mpr fun n _ ↦ hsfn_pos n
  have hs_r_le : ∀ n ∈ g.toRFIFData.scc r, ∀ x ∈ g.domainInterval n ∩ g.basicSet r k₁,
      s_r ≤ |g.S n x| := fun n hn x hx ↦ (Finset.inf'_le sfn hn).trans (hsfn_le n hn x hx)
  rw [Metric.tendsto_atTop]; intro δ hδ
  let ε : ℝ := δ / (g.upperRho r + 1)
  have hε : 0 < ε := div_pos hδ (by linarith [g.upperRho_nonneg r])
  have hunif : ∀ n : Fin g.N, ∃ γ > 0, ∀ x ∈ g.domainInterval n, ∀ y ∈ g.domainInterval n,
      |x - y| < γ → |g.S n x - g.S n y| < s_r * ε := fun n ↦ by
    have hu := (g.isCompact_domainInterval n).uniformContinuousOn_of_continuous (g.hA2 n).1
    obtain ⟨γ, hγ, hγ_spec⟩ := Metric.uniformContinuousOn_iff.mp hu (s_r * ε) (mul_pos hs_r_pos hε)
    exact ⟨γ, hγ, fun x hx y hy hxy ↦ by
      simpa only [Real.dist_eq] using hγ_spec x hx y hy (by simpa only [Real.dist_eq] using hxy)⟩
  choose γfn hγfn_pos hγfn_spec using hunif
  let γ : ℝ := Finset.univ.inf' Finset.univ_nonempty γfn
  have hγ : 0 < γ := (Finset.lt_inf'_iff _).mpr fun n _ ↦ hγfn_pos n
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp ((g.tendsto_gridLen_zero r).eventually (gt_mem_nhds hγ))
  refine ⟨max k₁ m₁, fun m hm ↦ ?_⟩
  have hm_k₁ : k₁ ≤ m := (le_max_left _ _).trans hm
  have hm_len : g.gridLen r m < γ := hm₁ m ((le_max_right _ _).trans hm)
  have hentry : ∀ i j : ↥(g.thetaSet r m : Set (Fin (g.gridCount r m))),
      g.restrictedUpperMatrix r m i j ≤ (1 + ε) * g.restrictedLowerMatrix r m i j := fun i j ↦ by
    rw [restrictedUpperMatrix_apply, restrictedLowerMatrix_apply]
    by_cases hsub : g.gridInterval r m j.1 ⊆ g.gridDomain r m i.1
    · rw [g.upperMatrix_apply_of_subset r m hsub, g.lowerMatrix_apply_of_subset r m hsub]
      let n := g.gridOwner r m i.1
      have hn : n ∈ g.toRFIFData.scc r := g.gridOwner_mem_scc r m i.1
      have hsub_D : g.gridInterval r m j.1 ⊆ g.domainInterval n :=
        hsub.trans (g.gridDomain_subset_domainInterval r m i.1)
      have hsub_B : g.gridInterval r m j.1 ⊆ g.basicSet r k₁ :=
        hsub.trans ((g.gridDomain_subset_basicSet r m i.2).trans (g.basicSet_antitone r hm_k₁))
      have hsr_low : s_r ≤ absInfOn (g.S n) (g.gridInterval r m j.1) := by
        rw [absInfOn_def]
        exact le_csInf ((g.gridInterval_nonempty r m j.1).image _)
          (forall_mem_image.mpr fun x hx ↦ hs_r_le n hn x ⟨hsub_D hx, hsub_B hx⟩)
      have hosc : ∀ x ∈ g.gridInterval r m j.1, ∀ y ∈ g.gridInterval r m j.1,
          |g.S n x - g.S n y| ≤ s_r * ε := fun x hx y hy ↦
        (hγfn_spec n x (hsub_D hx) y (hsub_D hy) ((g.gridInterval_dist_le r m j.1 hx hy).trans_lt
          (hm_len.trans_le (Finset.inf'_le γfn (Finset.mem_univ n))))).le
      have hdiff := absSupOn_sub_absInfOn_le (g.gridInterval_nonempty r m j.1) hosc
      nlinarith
    · rw [g.upperMatrix_apply_of_not_subset r m hsub, g.lowerMatrix_apply_of_not_subset r m hsub,
        mul_zero]
  have hper_le : Matrix.perronRoot (g.restrictedUpperMatrix r m) ≤
      (1 + ε) * Matrix.perronRoot (g.restrictedLowerMatrix r m) := by
    have h1 := perronRoot_le_of_entrywise_le_of_nonneg
      (g.isEntrywiseNonneg_restrictedUpperMatrix r m) hentry
    have hsmul : ((1 + ε) • g.restrictedLowerMatrix r m) =
        fun i j ↦ (1 + ε) * g.restrictedLowerMatrix r m i j := rfl
    rwa [← hsmul, perronRoot_smul_nonneg (by positivity)] at h1
  have hlow_le := g.perronRoot_restrictedLowerMatrix_le_upperRho r m
  have hrho_le := (g.upperRho_le r m).trans hper_le
  have hdiff_lt : g.upperRho r - Matrix.perronRoot (g.restrictedLowerMatrix r m) < δ := by
    have h1 : g.upperRho r - Matrix.perronRoot (g.restrictedLowerMatrix r m) ≤
        ε * Matrix.perronRoot (g.restrictedLowerMatrix r m) := by linarith
    have h2 : ε * Matrix.perronRoot (g.restrictedLowerMatrix r m) ≤ ε * g.upperRho r :=
      mul_le_mul_of_nonneg_left hlow_le hε.le
    have h3 : ε * g.upperRho r < δ := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [g.upperRho_nonneg r])]
      nlinarith [g.upperRho_nonneg r]
    exact (h1.trans h2).trans_lt h3
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlow_le)]; exact hdiff_lt

/-- **Theorem `thm:rho-up-sub`(2)** (literal positivity corollary). -/
theorem tendsto_perronRoot_restrictedLowerMatrix_of_pos (g : GenAffineRFIF) (r : Fin g.sccCount)
    (hS : ∀ n ∈ g.toRFIFData.scc r, ∀ x ∈ g.domainInterval n ∩ g.limitBasicSet r, 0 < g.S n x) :
    Tendsto (fun m : ℕ ↦ Matrix.perronRoot (g.restrictedLowerMatrix r m)) atTop
      (𝓝 (g.upperRho r)) :=
  g.tendsto_perronRoot_restrictedLowerMatrix_of_ne_zero r fun n hn x hx ↦ (hS n hn x hx).ne'

end Convergence

end GenAffineRFIF

end Papers.arxiv_2510_02754
