module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motaz Mokatren, "On composition of
   muiltivariable formal power series", arXiv:2504.04433, https://arxiv.org/abs/2504.04433.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04433.FormalJacobian

/-!
# Existence and Uniqueness of the Formal Composition Inverse

This module formalizes the two-sided formal composition inverse predicate, the constant-term and
degree-$1$ origin-Jacobian linear system, the composition group of nonunit invertible formal power
series vectors, the existence and uniqueness criterion for the composition inverse of nonunit
power series vectors, and the unit-vector counterexample and corollary from Section 4 of Motaz
Mokatren, *On composition of muiltivariable formal power series* (`arXiv:2504.04433v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04433.IsFormalCompInv`, `Papers.arxiv_2504_04433.IsFormalCompInv.symm`,
  `Papers.arxiv_2504_04433.isFormalCompInv_X`: two-sided formal vector composition inverse.
- `Papers.arxiv_2504_04433.formalCompPartialSum_eq_const_add_linear_add_higher`,
  `Papers.arxiv_2504_04433.constantCoeff_eq_zero_of_formalVecComp_eq_X`,
  `Papers.arxiv_2504_04433.linearSystem_of_formalVecComp_eq_X`,
  `Papers.arxiv_2504_04433.originJacobian_mul_eq_one_of_formalVecComp_eq_X`,
  `Papers.arxiv_2504_04433.det_originJacobian_mul_eq_one_of_formalVecComp_eq_X`,
  `Papers.arxiv_2504_04433.NonunitCompAuto`: degree-$\le 1$ decomposition, forced vanishing of
  inverse constant terms, origin-Jacobian system, and group of nonunit invertible vectors.
- `Papers.arxiv_2504_04433.isFormalCompInv_formalCoordInv`,
  `Papers.arxiv_2504_04433.existsUnique_isFormalCompInv_iff_det_ne_zero`,
  `Papers.arxiv_2504_04433.existsUnique_isFormalCompInv_iff_det_formalJacobian_ne_zero`,
  `Papers.arxiv_2504_04433.exists_isFormalCompInv_iff_det_ne_zero`: existence, uniqueness, and
  explicit `formalCoordInv` formula over a Hausdorff field.
- `Papers.arxiv_2504_04433.example25G`, `Papers.arxiv_2504_04433.example25GInv`,
  `Papers.arxiv_2504_04433.isFormalCompInv_example25`,
  `Papers.arxiv_2504_04433.exists_unit_vec_isFormalCompInv`,
  `Papers.arxiv_2504_04433.exists_nonpoly_nonunit_isFormalCompInv`: unit-component inverse pair,
  corollary beyond nonunit vectors, and non-polynomial nonunit intended-domain witness.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.04433v1`):

- **Section 4, Theorem 24 and proof** (`main.tex`, lines 411–457):
  `IsFormalCompInv`, `isFormalCompInv_def`, `isFormalCompInv_iff`, `IsFormalCompInv.symm`,
  `isFormalCompInv_X`, `formalCompPartialSum_eq_const_add_linear_add_higher`,
  `constantCoeff_eq_zero_of_formalVecComp_eq_X`, `not_isUnit_of_formalVecComp_eq_X`,
  `linearSystem_of_formalVecComp_eq_X`, `originJacobian_mul_eq_one_of_formalVecComp_eq_X`,
  `originJacobian_comm_mul_eq_one_of_formalVecComp_eq_X`,
  `det_originJacobian_mul_eq_one_of_formalVecComp_eq_X`, `NonunitCompAuto`,
  `isFormalCompInv_formalCoordInv`, `existsUnique_isFormalCompInv_iff_det_ne_zero`,
  `existsUnique_isFormalCompInv_iff_det_formalJacobian_ne_zero`,
  `exists_isFormalCompInv_iff_det_ne_zero`, `not_exists_isFormalCompInv_duplicate_X`.
- **Section 4, Example 25** (`main.tex`, lines 460–466):
  `example25G`, `example25G_def`, `example25GInv`, `example25GInv_def`, `isUnit_example25G`,
  `formalVecComp_example25_left`, `formalVecComp_example25_right`, `isFormalCompInv_example25`.
- **Section 4, Corollary 26 and non-polynomial witness** (`main.tex`, lines 467–469):
  `exists_unit_vec_isFormalCompInv`, `coeff_two_formalCoordInv_shearQuadAuto`,
  `shearQuadAuto_nonpoly_isFormalCompInv`, `exists_nonpoly_nonunit_isFormalCompInv`.

## Formalization Notes

- **Higher-degree linear systems in Theorem 24's proof (`main.tex`, lines 452–453,
  `arXiv:2504.04433v1`)**:
  Comparing coefficients in $\hat{\alpha}_j$ ($j \ge 2$) for $G^{-1} \circ G = I$ yields an
  inhomogeneous recursive linear system rather than a homogeneous system solved by setting
  $b^i_\alpha = 0$ for $|\alpha| \ge 2$. For $G(x_1, x_2) = (x_1 + x_1^2, x_2)$, the unique
  inverse has $b^1_{(2, 0)} = -1 \neq 0$ and is non-polynomial
  (`coeff_two_formalCoordInv_shearQuadAuto`, `exists_nonpoly_nonunit_isFormalCompInv`); Theorem 24
  holds via recursive approximation (`MvPowerSeries.formalCoordInv`).
- **Prose shorthand $J_G(\theta) \neq 0$ (`main.tex`, line 451, `arXiv:2504.04433v1`)**:
  Line 451 writes $J_G(\theta) \neq 0$ after $\det(J_G(\theta)) \det(J_{G^{-1}}(\theta)) = 1$ on
  line 450; Theorem 24 (line 413) states the sharp condition $\det(J_G(\theta)) \neq 0$ (see
  `not_exists_isFormalCompInv_duplicate_X` for $G = (x_1, x_1)$).
-/

public section

namespace Papers.arxiv_2504_04433

open Filter MvPowerSeries

/-! ### 1. Formal composition inverse predicate -/

section Defs

variable {n : ℕ} {R : Type*} [CommSemiring R] [TopologicalSpace R]

/-- Two formal power series vectors $G, H : \mathrm{Fin}\,n \to R\llbracket x_1, \ldots, x_n
\rrbracket$ are mutual **formal composition inverses** if both $H \circ G$ and $G \circ H$
converge coefficientwise and equal the identity coordinate vector $X$. -/
def IsFormalCompInv (G H : Fin n → MvPowerSeries (Fin n) R) : Prop :=
  HasFormalVecComp H G ∧ formalVecComp H G = X ∧ HasFormalVecComp G H ∧ formalVecComp G H = X

/-- Definitional expansion of full two-sided formal composition invertibility. -/
theorem isFormalCompInv_def (G H : Fin n → MvPowerSeries (Fin n) R) :
    IsFormalCompInv G H = (HasFormalVecComp H G ∧ formalVecComp H G = X ∧
      HasFormalVecComp G H ∧ formalVecComp G H = X) := by rfl

/-- Characterization of two-sided formal composition invertibility. -/
@[grind =] theorem isFormalCompInv_iff {G H : Fin n → MvPowerSeries (Fin n) R} :
    IsFormalCompInv G H ↔ HasFormalVecComp H G ∧ formalVecComp H G = X ∧
      HasFormalVecComp G H ∧ formalVecComp G H = X := by rfl

/-- Symmetry of the two-sided formal composition inverse relation. -/
theorem IsFormalCompInv.symm {G H : Fin n → MvPowerSeries (Fin n) R} (h : IsFormalCompInv G H) :
    IsFormalCompInv H G := ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

/-- Commutativity of the two-sided formal composition inverse relation. -/
theorem isFormalCompInv_comm {G H : Fin n → MvPowerSeries (Fin n) R} :
    IsFormalCompInv G H ↔ IsFormalCompInv H G := ⟨IsFormalCompInv.symm, IsFormalCompInv.symm⟩

/-- Over a Hausdorff coefficient semiring, the identity coordinate vector $X$ is self-inverse. -/
theorem isFormalCompInv_X [T2Space R] :
    IsFormalCompInv (X : Fin n → MvPowerSeries (Fin n) R) X :=
  ⟨hasFormalVecComp_iff.mpr fun i ↦ hasFormalComp_X i X, formalVecComp_X_left X,
    hasFormalVecComp_iff.mpr fun i ↦ hasFormalComp_X i X, formalVecComp_X_left X⟩

end Defs

/-! ### 2. Origin-Jacobian linear system and nonunit automorphism group -/

section NecessaryAndGroup

private lemma coeff_fpsMonomial_eq_zero_of_degree_lt {n : ℕ} {σ R : Type*} [CommRing R]
    {G : Fin n → MvPowerSeries σ R} (hG : ∀ k, constantCoeff (G k) = 0)
    {α : Fin n →₀ ℕ} {γ : σ →₀ ℕ} (hdeg : γ.degree < α.degree) :
    coeff γ (fpsMonomial G α) = 0 := by
  rw [coeff_fpsMonomial_eq_sum_hatAlphaLe]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hslt : ∑ i : Fin n, s i < ∑ i : Fin n, α i := by
    rw [← degree_eq_sum, ← degree_eq_sum]; exact lt_of_le_of_lt (mem_hatAlphaLe.mp hs) hdeg
  obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, s i < α i := by
    by_contra! hle; exact (not_le_of_gt hslt) (Finset.sum_le_sum hle)
  have hprod : ∏ j : Fin n, ((α j).choose (s j) : R) * constantCoeff (G j) ^ (α j - s j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hG i, zero_pow (Nat.sub_ne_zero_of_lt hi)])
  rw [hprod, zero_mul]

/-- Decomposition of the rectangular partial sum $\sum_{\alpha \le \beta} b_\alpha G^\alpha$
(for $\beta_k \ge 1$) into its constant term, degree-$1$ linear combination, and degree-$\ge 2$
monomial sum. -/
theorem formalCompPartialSum_eq_const_add_linear_add_higher {n : ℕ} {σ R : Type*}
    [CommSemiring R] (f : MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R)
    {β : Fin n →₀ ℕ} (hβ : ∀ k : Fin n, 1 ≤ β k) :
    formalCompPartialSum f G β = C (constantCoeff f) +
      (∑ k : Fin n, C (coeff (Finsupp.single k 1) f) * G k) +
      ∑ α ∈ (Finset.Iic β).filter (fun α ↦ 2 ≤ α.degree), C (coeff α f) * fpsMonomial G α := by
  rw [formalCompPartialSum_def,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Iic β) (fun α ↦ α.degree < 2)]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not _ (fun α ↦ α.degree = 0)]
    congr 1
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro α hα hne
        have h0 : α.degree = 0 := (Finset.mem_filter.mp hα).2
        rw [degree_eq_sum, Finset.sum_eq_zero_iff] at h0
        exact (hne (Finsupp.ext fun i ↦ h0 i (Finset.mem_univ i))).elim
      · intro hmem
        refine (hmem (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ?_, by simp⟩)).elim
        exact ⟨Finset.mem_Iic.mpr fun _ ↦ Nat.zero_le _, by simp⟩
    · refine (Finset.sum_bij (fun k _ ↦ Finsupp.single k 1) ?_ ?_ ?_ ?_).symm
      · intro k _
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun i ↦ ?_, by simp⟩, by simp⟩
        by_cases hik : i = k
        · subst hik; simpa using hβ i
        · simp [Finsupp.single_eq_of_ne hik]
      · exact fun _ _ _ _ h ↦ (Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h
      · intro α hα
        rcases Finset.mem_filter.mp hα with ⟨hα₁, hne0⟩
        have hlt2 : α.degree < 2 := (Finset.mem_filter.mp hα₁).2
        have hdeg1 : α.degree = 1 :=
          Nat.le_antisymm (Nat.le_of_lt_succ hlt2) (Nat.pos_of_ne_zero hne0)
        obtain ⟨k, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one α).mpr hdeg1
        exact ⟨k, Finset.mem_univ k, rfl⟩
      · intro k _; simp
  · refine Finset.sum_congr (Finset.ext fun α ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, not_lt]

section T2Ring

variable {n : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Composing any formal power series $f$ on the right with a constant-free tuple $G$ preserves
the constant coefficient. -/
theorem constantCoeff_formalComp_of_constantCoeff_zero
    {σ : Type*} {G : Fin n → MvPowerSeries σ R} (hG : ∀ j, constantCoeff (G j) = 0)
    (f : MvPowerSeries (Fin n) R) : constantCoeff (formalComp f G) = constantCoeff f := by
  rw [formalComp_eq_subst_of_constantCoeff_zero hG,
    ← substComp_apply (fun _ : Unit ↦ f) G (), constantCoeff_substComp _ hG]

/-- If every component of $G$ has zero constant coefficient and $H \circ G = X$, then every
component of $H$ has zero constant coefficient. -/
theorem constantCoeff_eq_zero_of_formalVecComp_eq_X {G H : Fin n → MvPowerSeries (Fin n) R}
    (hG : ∀ j, constantCoeff (G j) = 0) (hHG : formalVecComp H G = X) :
    ∀ i, constantCoeff (H i) = 0 := fun i ↦ by
  have hi := congrArg constantCoeff (congrFun hHG i)
  rwa [formalVecComp_apply, constantCoeff_formalComp_of_constantCoeff_zero hG,
    constantCoeff_X] at hi

/-- Over a Hausdorff field, if every component of $G$ is a nonunit and $H \circ G = X$, then
every component of $H$ is also a nonunit. -/
theorem not_isUnit_of_formalVecComp_eq_X {𝔽 : Type*} [Field 𝔽] [TopologicalSpace 𝔽] [T2Space 𝔽]
    {G H : Fin n → MvPowerSeries (Fin n) 𝔽}
    (hG : ∀ j, ¬ IsUnit (G j)) (hHG : formalVecComp H G = X) : ∀ i, ¬ IsUnit (H i) := by
  simp_rw [not_isUnit_fps_iff] at hG ⊢; exact constantCoeff_eq_zero_of_formalVecComp_eq_X hG hHG

/-- Degree-$1$ coefficient formula $(f \circ G)_{e_j} = \sum_k f_{e_k} (G_k)_{e_j}$ for any
constant-free inner tuple $G$. -/
theorem coeff_single_one_formalComp_of_constantCoeff_zero
    {σ : Type*} {G : Fin n → MvPowerSeries σ R} (hG : ∀ k, constantCoeff (G k) = 0)
    (f : MvPowerSeries (Fin n) R) (j : σ) :
    coeff (Finsupp.single j 1) (formalComp f G) =
      ∑ k : Fin n, coeff (Finsupp.single k 1) f * coeff (Finsupp.single j 1) (G k) := by
  let β₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ 1
  have hdegj : (Finsupp.single j 1).degree = 1 := Finsupp.sum_single_index (h := fun _ x ↦ x) rfl
  have hlin : ∀ β ≥ β₀, coeff (Finsupp.single j 1) (formalCompPartialSum f G β) =
      ∑ k : Fin n, coeff (Finsupp.single k 1) f * coeff (Finsupp.single j 1) (G k) := by
    intro β hβ
    have hβ1 : ∀ k : Fin n, 1 ≤ β k := fun k ↦ by simpa [β₀] using hβ k
    rw [formalCompPartialSum_eq_const_add_linear_add_higher f G hβ1, map_add, map_add, map_sum,
      map_sum]
    have hc : coeff (Finsupp.single j 1) (C (constantCoeff f) : MvPowerSeries σ R) = 0 := by
      classical simp [coeff_C]
    have hh : ∑ α ∈ (Finset.Iic β).filter (fun α ↦ 2 ≤ α.degree),
        coeff (Finsupp.single j 1) (C (coeff α f) * fpsMonomial G α) = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by
        have h2 : 2 ≤ α.degree := (Finset.mem_filter.mp hα).2
        rw [coeff_C_mul, coeff_fpsMonomial_eq_zero_of_degree_lt hG (by omega), mul_zero]
    rw [hc, zero_add, hh, add_zero]; exact Finset.sum_congr rfl fun k _ ↦ coeff_C_mul _ _ _
  rw [coeff_formalComp]; exact (tendsto_atTop_of_eventually_const hlin).limUnder_eq

/-- Degree-$1$ linear system $\sum_k (H_i)_{e_k} (G_k)_{e_j} = \delta_{i, j}$ obtained by
comparing `Finsupp.single j 1` coefficients in $H \circ G = X$. -/
theorem linearSystem_of_formalVecComp_eq_X {G H : Fin n → MvPowerSeries (Fin n) R}
    (hG : ∀ j, constantCoeff (G j) = 0) (hHG : formalVecComp H G = X) (i j : Fin n) :
    ∑ k : Fin n, coeff (Finsupp.single k 1) (H i) * coeff (Finsupp.single j 1) (G k) =
      if i = j then 1 else 0 := by
  rw [← coeff_single_one_formalComp_of_constantCoeff_zero hG (H i) j, ← formalVecComp_apply,
    hHG, coeff_X]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h₁.symm)).elim
  · exact (h₁ (h₂ ▸ rfl)).elim
  · rfl

/-- Left matrix inverse identity $J_H(\theta) \cdot J_G(\theta) = I_n$ at the origin from
$H \circ G = X$ for constant-free $G$. -/
theorem originJacobian_mul_eq_one_of_formalVecComp_eq_X {G H : Fin n → MvPowerSeries (Fin n) R}
    (hG : ∀ j, constantCoeff (G j) = 0) (hHG : formalVecComp H G = X) :
    originJacobian H * originJacobian G = 1 := by
  ext i j; simp only [Matrix.mul_apply, originJacobian_eq_coeff_single, Matrix.one_apply]
  exact linearSystem_of_formalVecComp_eq_X hG hHG i j

/-- Determinant product identity $\det(J_G(\theta)) \cdot \det(J_H(\theta)) = 1$ from
$H \circ G = X$ for constant-free $G$. -/
theorem det_originJacobian_mul_eq_one_of_formalVecComp_eq_X
    {G H : Fin n → MvPowerSeries (Fin n) R}
    (hG : ∀ j, constantCoeff (G j) = 0) (hHG : formalVecComp H G = X) :
    (originJacobian G).det * (originJacobian H).det = 1 := by
  rw [mul_comm, ← Matrix.det_mul, originJacobian_mul_eq_one_of_formalVecComp_eq_X hG hHG,
    Matrix.det_one]

/-- Commuted matrix inverse identity $J_G(\theta) \cdot J_H(\theta) = I_n$ at the origin from
$H \circ G = X$ for constant-free $G$. -/
theorem originJacobian_comm_mul_eq_one_of_formalVecComp_eq_X
    {G H : Fin n → MvPowerSeries (Fin n) R}
    (hG : ∀ j, constantCoeff (G j) = 0) (hHG : formalVecComp H G = X) :
    originJacobian G * originJacobian H = 1 := by
  have hJG := originJacobian_mul_eq_one_of_formalVecComp_eq_X hG hHG
  have hdet : IsUnit (originJacobian G).det := Matrix.isUnit_det_of_left_inverse hJG
  have hHeq : originJacobian H = (originJacobian G)⁻¹ := by
    rw [← Matrix.mul_one (originJacobian H), ← Matrix.mul_nonsing_inv (originJacobian G) hdet,
      ← Matrix.mul_assoc, hJG, Matrix.one_mul]
  rw [hHeq, Matrix.mul_nonsing_inv _ hdet]

/-- Associativity $(F \circ G) \circ K = F \circ (G \circ K)$ of `formalVecComp` when the inner
families $G$ and $K$ have zero constant coefficients. -/
theorem formalVecComp_assoc_of_constantCoeff_zero {ι σ : Type*} {m : ℕ}
    (F : ι → MvPowerSeries (Fin n) R)
    {G : Fin n → MvPowerSeries (Fin m) R} {K : Fin m → MvPowerSeries σ R}
    (hG : ∀ j, constantCoeff (G j) = 0) (hK : ∀ l, constantCoeff (K l) = 0) :
    formalVecComp (formalVecComp F G) K = formalVecComp F (formalVecComp G K) := by
  have hGK : ∀ j, constantCoeff (formalVecComp G K j) = 0 := fun j ↦ by
    rw [formalVecComp_apply, constantCoeff_formalComp_of_constantCoeff_zero hK, hG j]
  rw [formalVecComp_eq_substComp_of_constantCoeff_zero hG F,
    formalVecComp_eq_substComp_of_constantCoeff_zero hK (substComp F G),
    formalVecComp_eq_substComp_of_constantCoeff_zero hGK F,
    formalVecComp_eq_substComp_of_constantCoeff_zero hK G, substComp_assoc F hG hK]

/-- Equivalence between `IsFormalCompInv G H` and `substComp H G = X ∧ substComp G H = X` for
constant-free tuples $G$ and $H$. -/
theorem isFormalCompInv_iff_substComp_of_constantCoeff_zero
    {G H : Fin n → MvPowerSeries (Fin n) R}
    (hG : ∀ i, constantCoeff (G i) = 0) (hH : ∀ i, constantCoeff (H i) = 0) :
    IsFormalCompInv G H ↔ substComp H G = X ∧ substComp G H = X := by
  rw [isFormalCompInv_iff, formalVecComp_eq_substComp_of_constantCoeff_zero hG H,
    formalVecComp_eq_substComp_of_constantCoeff_zero hH G]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2.2⟩, fun h ↦
    ⟨hasFormalVecComp_of_constantCoeff_zero hG H, h.1,
      hasFormalVecComp_of_constantCoeff_zero hH G, h.2⟩⟩

/-- When every component of $G$ has zero constant coefficient and $\det(J_G(\theta))$ is a unit,
`formalCoordInv G` has zero constant coefficients and is a formal composition inverse of $G$. -/
theorem isFormalCompInv_formalCoordInv_of_isUnit_det {G : Fin n → MvPowerSeries (Fin n) R}
    (hG : ∀ i, constantCoeff (G i) = 0) (hdet : IsUnit (originJacobian G).det) :
    IsFormalCompInv G (formalCoordInv G) ∧ ∀ i, constantCoeff (formalCoordInv G i) = 0 := by
  have hInv₀ : ∀ i, constantCoeff (formalCoordInv G i) = 0 := constantCoeff_formalCoordInv hG hdet
  exact ⟨(isFormalCompInv_iff_substComp_of_constantCoeff_zero hG hInv₀).mpr
    ⟨substComp_formalCoordInv_left hG hdet, substComp_formalCoordInv_right hG hdet⟩, hInv₀⟩

end T2Ring

/-- The subtype of constant-free formal power series vectors in $n$ variables over $R$ admitting a
constant-free two-sided formal composition inverse. -/
@[expose]
def NonunitCompAuto (n : ℕ) (R : Type*) [CommRing R] [TopologicalSpace R] : Type _ :=
  { G : Fin n → MvPowerSeries (Fin n) R //
    (∀ i, constantCoeff (G i) = 0) ∧ ∃ H, (∀ i, constantCoeff (H i) = 0) ∧ IsFormalCompInv G H }

section GroupStructure

variable {n : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]

private lemma isFormalCompInv_formalCoordInv_nonunitCompAuto (G : NonunitCompAuto n R) :
    IsFormalCompInv G.1 (formalCoordInv G.1) ∧ ∀ i, constantCoeff (formalCoordInv G.1 i) = 0 := by
  rcases G.2.2 with ⟨H, -, hGH⟩
  exact isFormalCompInv_formalCoordInv_of_isUnit_det G.2.1
    (Matrix.isUnit_det_of_left_inverse
      (originJacobian_mul_eq_one_of_formalVecComp_eq_X G.2.1 hGH.2.1))

/-- Group structure on `NonunitCompAuto n R` under formal vector composition `formalVecComp`, with
identity `X` and inverse `formalCoordInv`. -/
noncomputable instance instGroupNonunitCompAuto : Group (NonunitCompAuto n R) where
  mul G₁ G₂ := ⟨formalVecComp G₁.1 G₂.1,
    fun i ↦ by
      rw [formalVecComp_apply, constantCoeff_formalComp_of_constantCoeff_zero G₂.2.1, G₁.2.1 i],
    by
      rcases G₁.2.2 with ⟨H₁, hH₁₀, h₁⟩; rcases G₂.2.2 with ⟨H₂, hH₂₀, h₂⟩
      have hG₁₂ : ∀ i, constantCoeff (formalVecComp G₁.1 G₂.1 i) = 0 := fun i ↦ by
        rw [formalVecComp_apply, constantCoeff_formalComp_of_constantCoeff_zero G₂.2.1, G₁.2.1 i]
      have hH₂₁ : ∀ i, constantCoeff (formalVecComp H₂ H₁ i) = 0 := fun i ↦ by
        rw [formalVecComp_apply, constantCoeff_formalComp_of_constantCoeff_zero hH₁₀, hH₂₀ i]
      refine ⟨formalVecComp H₂ H₁, hH₂₁, hasFormalVecComp_of_constantCoeff_zero hG₁₂ _, ?_,
        hasFormalVecComp_of_constantCoeff_zero hH₂₁ _, ?_⟩
      · rw [formalVecComp_assoc_of_constantCoeff_zero H₂ hH₁₀ hG₁₂,
          ← formalVecComp_assoc_of_constantCoeff_zero H₁ G₁.2.1 G₂.2.1,
          h₁.2.1, formalVecComp_X_left, h₂.2.1]
      · rw [formalVecComp_assoc_of_constantCoeff_zero G₁.1 G₂.2.1 hH₂₁,
          ← formalVecComp_assoc_of_constantCoeff_zero G₂.1 hH₂₀ hH₁₀,
          h₂.2.2.2, formalVecComp_X_left, h₁.2.2.2]⟩
  one := ⟨X, fun _ ↦ constantCoeff_X _, X, fun _ ↦ constantCoeff_X _, isFormalCompInv_X⟩
  inv G := ⟨formalCoordInv G.1, by
    obtain ⟨hInv, hInv₀⟩ := isFormalCompInv_formalCoordInv_nonunitCompAuto G
    exact ⟨hInv₀, G.1, G.2.1, hInv.symm⟩⟩
  mul_assoc G₁ G₂ G₃ := Subtype.ext (formalVecComp_assoc_of_constantCoeff_zero G₁.1 G₂.2.1 G₃.2.1)
  one_mul G := Subtype.ext (formalVecComp_X_left G.1)
  mul_one G := Subtype.ext (formalVecComp_X_right G.1)
  inv_mul_cancel G := by
    exact Subtype.ext (isFormalCompInv_formalCoordInv_nonunitCompAuto G).1.2.1

/-- Underlying vector of the group product in `NonunitCompAuto n R`. -/
@[simp] theorem val_mul_nonunitCompAuto (G₁ G₂ : NonunitCompAuto n R) :
    (G₁ * G₂).1 = formalVecComp G₁.1 G₂.1 := by rfl

/-- Underlying vector of the group identity in `NonunitCompAuto n R`. -/
@[simp] theorem val_one_nonunitCompAuto : (1 : NonunitCompAuto n R).1 = X := by rfl

/-- Underlying vector of the group inverse in `NonunitCompAuto n R`. -/
@[simp] theorem val_inv_nonunitCompAuto (G : NonunitCompAuto n R) :
    (G⁻¹).1 = formalCoordInv G.1 := by rfl

/-- Every formal composition inverse $H$ of a constant-free tuple $G$ equals `formalCoordInv G`,
deduced from inverse uniqueness in the group `NonunitCompAuto n R`. -/
theorem eq_formalCoordInv_of_isFormalCompInv {G H : Fin n → MvPowerSeries (Fin n) R}
    (hG : ∀ i, constantCoeff (G i) = 0) (hGH : IsFormalCompInv G H) : H = formalCoordInv G := by
  have hH₀ : ∀ i, constantCoeff (H i) = 0 :=
    constantCoeff_eq_zero_of_formalVecComp_eq_X hG hGH.2.1
  let g : NonunitCompAuto n R := ⟨G, hG, H, hH₀, hGH⟩
  let h : NonunitCompAuto n R := ⟨H, hH₀, G, hG, hGH.symm⟩
  have heq : h = g⁻¹ := eq_inv_of_mul_eq_one_right (Subtype.ext hGH.2.2.2)
  exact congrArg Subtype.val heq

end GroupStructure

end NecessaryAndGroup

/-! ### 3. Existence and uniqueness of the composition inverse over a field -/

section InverseTheoremField

variable {n : ℕ} {𝔽 : Type*} [Field 𝔽] [TopologicalSpace 𝔽] [T2Space 𝔽]

/-- Explicit composition inverse formula over a Hausdorff field: if every component of $G$ is a
nonunit and $\det(J_G(\theta)) \neq 0$, then `formalCoordInv G` is a formal composition inverse of
$G$ and every component of `formalCoordInv G` is a nonunit. -/
theorem isFormalCompInv_formalCoordInv {G : Fin n → MvPowerSeries (Fin n) 𝔽}
    (hG : ∀ i, ¬ IsUnit (G i)) (hdet : (originJacobian G).det ≠ 0) :
    IsFormalCompInv G (formalCoordInv G) ∧ ∀ i, ¬ IsUnit (formalCoordInv G i) := by
  have hG₀ : ∀ i, constantCoeff (G i) = 0 := fun i ↦ not_isUnit_fps_iff.mp (hG i)
  obtain ⟨hInv, hInv₀⟩ := isFormalCompInv_formalCoordInv_of_isUnit_det hG₀ hdet.isUnit
  exact ⟨hInv, fun i ↦ not_isUnit_fps_iff.mpr (hInv₀ i)⟩

/-- Necessary and sufficient Jacobian criterion for the existence and uniqueness of a formal
composition inverse of a nonunit formal power series vector $G$ over a Hausdorff field. -/
theorem existsUnique_isFormalCompInv_iff_det_ne_zero {G : Fin n → MvPowerSeries (Fin n) 𝔽}
    (hG : ∀ i, ¬ IsUnit (G i)) :
    (∃! H : Fin n → MvPowerSeries (Fin n) 𝔽, IsFormalCompInv G H) ↔
      (originJacobian G).det ≠ 0 := by
  have hG₀ : ∀ i, constantCoeff (G i) = 0 := fun i ↦ not_isUnit_fps_iff.mp (hG i)
  refine ⟨fun ⟨H, hGH, _⟩ ↦ left_ne_zero_of_mul_eq_one
    (det_originJacobian_mul_eq_one_of_formalVecComp_eq_X hG₀ hGH.2.1), fun hdet ↦ ?_⟩
  exact ⟨formalCoordInv G, (isFormalCompInv_formalCoordInv hG hdet).1,
    fun H hGH ↦ eq_formalCoordInv_of_isFormalCompInv hG₀ hGH⟩

/-- Formal-Jacobian statement of the existence and uniqueness criterion for a formal composition
inverse of a nonunit formal power series vector $G$, expressed directly via
`((formalJacobian G).map constantCoeff).det ≠ 0`. -/
theorem existsUnique_isFormalCompInv_iff_det_formalJacobian_ne_zero
    {G : Fin n → MvPowerSeries (Fin n) 𝔽} (hG : ∀ i, ¬ IsUnit (G i)) :
    (∃! H : Fin n → MvPowerSeries (Fin n) 𝔽, IsFormalCompInv G H) ↔
      ((formalJacobian G).map (constantCoeff (σ := Fin n) (R := 𝔽))).det ≠ 0 := by
  rw [map_constantCoeff_formalJacobian, existsUnique_isFormalCompInv_iff_det_ne_zero hG]

/-- Necessary and sufficient Jacobian criterion for the existence of a formal composition inverse
of a nonunit formal power series vector $G$ over a Hausdorff field. -/
theorem exists_isFormalCompInv_iff_det_ne_zero {G : Fin n → MvPowerSeries (Fin n) 𝔽}
    (hG : ∀ i, ¬ IsUnit (G i)) :
    (∃ H : Fin n → MvPowerSeries (Fin n) 𝔽, IsFormalCompInv G H) ↔
      (originJacobian G).det ≠ 0 := by
  have hG₀ : ∀ i, constantCoeff (G i) = 0 := fun i ↦ not_isUnit_fps_iff.mp (hG i)
  exact ⟨fun ⟨H, hGH⟩ ↦ left_ne_zero_of_mul_eq_one
    (det_originJacobian_mul_eq_one_of_formalVecComp_eq_X hG₀ hGH.2.1),
    fun hdet ↦ ((existsUnique_isFormalCompInv_iff_det_ne_zero hG).mpr hdet).exists⟩

/-- Sharpness witness distinguishing $\det(J_G(\theta)) \neq 0$ from $J_G(\theta) \neq 0$: the
nonunit vector $G(x_1, x_2) = (x_1, x_1)$ has nonzero origin Jacobian matrix yet admits no formal
composition inverse. -/
theorem not_exists_isFormalCompInv_duplicate_X :
    let G : Fin 2 → MvPowerSeries (Fin 2) 𝔽 := ![X 0, X 0]
    (∀ i, ¬ IsUnit (G i)) ∧ originJacobian G ≠ 0 ∧ (originJacobian G).det = 0 ∧
      ¬ ∃ H : Fin 2 → MvPowerSeries (Fin 2) 𝔽, IsFormalCompInv G H := by
  intro G
  have hG : ∀ i, ¬ IsUnit (G i) := fun i ↦ by fin_cases i <;> simp [G, not_isUnit_fps_iff]
  have hJ00 : originJacobian G 0 0 = 1 := by simp [G]
  have hJne : originJacobian G ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hJ00, h0]; rfl)
  have hno : ¬ ∃ H : Fin 2 → MvPowerSeries (Fin 2) 𝔽, IsFormalCompInv G H := by
    rintro ⟨H, hGH⟩
    have h0 := congrFun hGH.2.2.2 0; have h1 := congrFun hGH.2.2.2 1
    simp only [G, formalVecComp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      formalComp_X_left] at h0 h1
    have hne01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
      fun h ↦ Fin.zero_ne_one ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h)
    have hc := congrArg (coeff (Finsupp.single (0 : Fin 2) 1)) (h0.symm.trans h1)
    simp [coeff_X, hne01] at hc
  have hdet0 : (originJacobian G).det = 0 := by
    by_contra hne; exact hno ((exists_isFormalCompInv_iff_det_ne_zero hG).mpr hne)
  exact ⟨hG, hJne, hdet0, hno⟩

end InverseTheoremField

/-! ### 4. Unit-component inverse pair, general corollary, and non-polynomial nonunit witness -/

section UnitCounterexampleAndWitnesses

/-- Two-variable formal power series vector $G(x_1, x_2) = (1 + x_1 + x_2, 1 + x_1 - x_2)$ whose
components are both units. -/
noncomputable def example25G (𝔽 : Type*) [Field 𝔽] : Fin 2 → MvPowerSeries (Fin 2) 𝔽 :=
  ![1 + X 0 + X 1, 1 + X 0 - X 1]

/-- Definitional formula for the affine unit pair $(1 + x_1 + x_2, 1 + x_1 - x_2)$. -/
theorem example25G_def (𝔽 : Type*) [Field 𝔽] :
    example25G 𝔽 = ![1 + X 0 + X 1, 1 + X 0 - X 1] := by rfl

/-- First component $1 + x_1 + x_2$ of the affine unit power series pair. -/
@[simp, grind =] theorem example25G_zero (𝔽 : Type*) [Field 𝔽] :
    example25G 𝔽 0 = 1 + X 0 + X 1 := by rfl

/-- Second component $1 + x_1 - x_2$ of the affine unit power series pair. -/
@[simp, grind =] theorem example25G_one (𝔽 : Type*) [Field 𝔽] :
    example25G 𝔽 1 = 1 + X 0 - X 1 := by rfl

/-- Two-variable formal power series vector $G^{-1}(x_1, x_2) =
(-1 + \tfrac{1}{2}x_1 + \tfrac{1}{2}x_2, \tfrac{1}{2}x_1 - \tfrac{1}{2}x_2)$. -/
noncomputable def example25GInv (𝔽 : Type*) [Field 𝔽] : Fin 2 → MvPowerSeries (Fin 2) 𝔽 :=
  ![-1 + C (2⁻¹ : 𝔽) * X 0 + C (2⁻¹ : 𝔽) * X 1, C (2⁻¹ : 𝔽) * X 0 - C (2⁻¹ : 𝔽) * X 1]

/-- Definitional formula for the affine compositional inverse pair. -/
theorem example25GInv_def (𝔽 : Type*) [Field 𝔽] :
    example25GInv 𝔽 = ![-1 + C (2⁻¹ : 𝔽) * X 0 + C (2⁻¹ : 𝔽) * X 1,
      C (2⁻¹ : 𝔽) * X 0 - C (2⁻¹ : 𝔽) * X 1] := by rfl

/-- First component $-1 + \tfrac{1}{2}x_1 + \tfrac{1}{2}x_2$ of the affine inverse pair. -/
@[simp, grind =] theorem example25GInv_zero (𝔽 : Type*) [Field 𝔽] :
    example25GInv 𝔽 0 = -1 + C (2⁻¹ : 𝔽) * X 0 + C (2⁻¹ : 𝔽) * X 1 := by rfl

/-- Second component $\tfrac{1}{2}x_1 - \tfrac{1}{2}x_2$ of the affine inverse pair. -/
@[simp, grind =] theorem example25GInv_one (𝔽 : Type*) [Field 𝔽] :
    example25GInv 𝔽 1 = C (2⁻¹ : 𝔽) * X 0 - C (2⁻¹ : 𝔽) * X 1 := by rfl

/-- Both components of $(1 + x_1 + x_2, 1 + x_1 - x_2)$ are multiplicative units. -/
theorem isUnit_example25G {𝔽 : Type*} [Field 𝔽] (i : Fin 2) : IsUnit (example25G 𝔽 i) := by
  fin_cases i <;> simp [isUnit_fps_iff]

private lemma coe_mvPolynomial_sub {𝔽 : Type*} [Field 𝔽] (p q : MvPolynomial (Fin 2) 𝔽) :
    ((p - q : MvPolynomial (Fin 2) 𝔽) : MvPowerSeries (Fin 2) 𝔽) = p - q := by
  ext d; simp [MvPolynomial.coeff_coe]

private lemma coe_mvPolynomial_neg {𝔽 : Type*} [Field 𝔽] (p : MvPolynomial (Fin 2) 𝔽) :
    ((-p : MvPolynomial (Fin 2) 𝔽) : MvPowerSeries (Fin 2) 𝔽) = -p := by
  ext d; simp [MvPolynomial.coeff_coe]

private noncomputable def polyG (𝔽 : Type*) [Field 𝔽] : Fin 2 → MvPolynomial (Fin 2) 𝔽 :=
  ![1 + MvPolynomial.X 0 + MvPolynomial.X 1, 1 + MvPolynomial.X 0 - MvPolynomial.X 1]

private noncomputable def polyGInv (𝔽 : Type*) [Field 𝔽] : Fin 2 → MvPolynomial (Fin 2) 𝔽 :=
  ![-1 + MvPolynomial.C (2⁻¹ : 𝔽) * MvPolynomial.X 0 +
      MvPolynomial.C (2⁻¹ : 𝔽) * MvPolynomial.X 1,
    MvPolynomial.C (2⁻¹ : 𝔽) * MvPolynomial.X 0 -
      MvPolynomial.C (2⁻¹ : 𝔽) * MvPolynomial.X 1]

private lemma example25G_eq_coe {𝔽 : Type*} [Field 𝔽] (i : Fin 2) :
    example25G 𝔽 i = (polyG 𝔽 i : MvPowerSeries (Fin 2) 𝔽) := by
  fin_cases i <;> simp [polyG, coe_mvPolynomial_sub]

private lemma example25GInv_eq_coe {𝔽 : Type*} [Field 𝔽] (i : Fin 2) :
    example25GInv 𝔽 i = (polyGInv 𝔽 i : MvPowerSeries (Fin 2) 𝔽) := by
  fin_cases i <;> simp [polyGInv, coe_mvPolynomial_sub, coe_mvPolynomial_neg]

/-- Left formal composition convergence for the affine unit power series pair and its inverse. -/
theorem hasFormalVecComp_example25_left {𝔽 : Type*} [Field 𝔽] [TopologicalSpace 𝔽] :
    HasFormalVecComp (example25GInv 𝔽) (example25G 𝔽) :=
  hasFormalVecComp_iff.mpr fun i ↦ by
    rw [example25GInv_eq_coe]; exact hasFormalComp_coe_mvPolynomial _ _

/-- Right formal composition convergence for the affine unit power series pair and its inverse. -/
theorem hasFormalVecComp_example25_right {𝔽 : Type*} [Field 𝔽] [TopologicalSpace 𝔽] :
    HasFormalVecComp (example25G 𝔽) (example25GInv 𝔽) :=
  hasFormalVecComp_iff.mpr fun i ↦ by
    rw [example25G_eq_coe]; exact hasFormalComp_coe_mvPolynomial _ _

private lemma C_two_inv_add_self {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] :
    (C (2⁻¹ : 𝔽) : MvPowerSeries (Fin 2) 𝔽) + C (2⁻¹ : 𝔽) = 1 := by
  rw [← map_add, show (2⁻¹ : 𝔽) + 2⁻¹ = 2 * 2⁻¹ by ring, mul_inv_cancel₀ two_ne_zero, map_one]

/-- Left composition identity $G^{-1} \circ G = X$ for the affine unit power series pair over a
characteristic-zero Hausdorff field. -/
theorem formalVecComp_example25_left {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    [TopologicalSpace 𝔽] [T2Space 𝔽] : formalVecComp (example25GInv 𝔽) (example25G 𝔽) = X := by
  have h2 := C_two_inv_add_self (𝔽 := 𝔽)
  funext i; rw [formalVecComp_apply, example25GInv_eq_coe, formalComp_coe_mvPolynomial]
  fin_cases i
  · simp only [polyGInv, Fin.zero_eta, Matrix.cons_val_zero, map_add, map_neg, map_one, map_mul,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, example25G_zero, example25G_one]
    trans -1 + (C (2⁻¹ : 𝔽) + C (2⁻¹ : 𝔽)) + (C (2⁻¹ : 𝔽) + C (2⁻¹ : 𝔽)) * X 0
    · ring
    · rw [h2]; ring
  · simp only [polyGInv, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, example25G_zero, example25G_one]
    trans (C (2⁻¹ : 𝔽) + C (2⁻¹ : 𝔽)) * X 1
    · ring
    · rw [h2]; ring

/-- Right composition identity $G \circ G^{-1} = X$ for the affine unit power series pair over a
characteristic-zero Hausdorff field. -/
theorem formalVecComp_example25_right {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    [TopologicalSpace 𝔽] [T2Space 𝔽] : formalVecComp (example25G 𝔽) (example25GInv 𝔽) = X := by
  have h2 := C_two_inv_add_self (𝔽 := 𝔽)
  funext i; rw [formalVecComp_apply, example25G_eq_coe, formalComp_coe_mvPolynomial]
  fin_cases i
  · simp only [polyG, Fin.zero_eta, Matrix.cons_val_zero, map_add, map_one, MvPolynomial.aeval_X,
      example25GInv_zero, example25GInv_one]
    trans (C (2⁻¹ : 𝔽) + C (2⁻¹ : 𝔽)) * X 0
    · ring
    · rw [h2]; ring
  · simp only [polyG, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_sub,
      map_one, MvPolynomial.aeval_X, example25GInv_zero, example25GInv_one]
    trans (C (2⁻¹ : 𝔽) + C (2⁻¹ : 𝔽)) * X 1
    · ring
    · rw [h2]; ring

/-- Over a characteristic-zero Hausdorff field, $(1 + x_1 + x_2, 1 + x_1 - x_2)$ and
$(-1 + \tfrac{1}{2}x_1 + \tfrac{1}{2}x_2, \tfrac{1}{2}x_1 - \tfrac{1}{2}x_2)$ are mutual formal
composition inverses. -/
theorem isFormalCompInv_example25 {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    [TopologicalSpace 𝔽] [T2Space 𝔽] : IsFormalCompInv (example25G 𝔽) (example25GInv 𝔽) :=
  ⟨hasFormalVecComp_example25_left, formalVecComp_example25_left,
    hasFormalVecComp_example25_right, formalVecComp_example25_right⟩

/-- Existence of a formal composition inverse is not restricted to nonunit formal power series
vectors: over any characteristic-zero Hausdorff field, there exists a vector of unit formal power
series admitting a formal composition inverse. -/
theorem exists_unit_vec_isFormalCompInv {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    [TopologicalSpace 𝔽] [T2Space 𝔽] :
    ∃ G H : Fin 2 → MvPowerSeries (Fin 2) 𝔽,
      (∀ i : Fin 2, IsUnit (G i)) ∧ IsFormalCompInv G H :=
  ⟨example25G 𝔽, example25GInv 𝔽, isUnit_example25G, isFormalCompInv_example25⟩

/-- For the quadratic shear $G(x_1, x_2) = (x_1 + x_1^2, x_2)$, the $(2, 0)$-coefficient of the
first component of `formalCoordInv G` equals $-1$, witnessing that the degree-$\ge 2$ inverse
coefficients do not vanish. -/
theorem coeff_two_formalCoordInv_shearQuadAuto {R : Type*} [CommRing R] :
    coeff (Finsupp.single (0 : Fin 2) 2)
      (formalCoordInv (shearQuadAuto (σ := Fin 2) (R := R) 0) 0) = -1 := by
  let G : Fin 2 → MvPowerSeries (Fin 2) R := shearQuadAuto 0
  let g : Fin 2 → MvPowerSeries (Fin 2) R := formalCoordInv G
  have hf₀ : ∀ i, constantCoeff (G i) = 0 := constantCoeff_shearQuadAuto 0
  have hdet : IsUnit (originJacobian G).det := by simp [G]
  have hg₀ : ∀ i, constantCoeff (g i) = 0 := constantCoeff_formalCoordInv hf₀ hdet
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero hg₀
  have hrel : g 0 + g 0 ^ 2 = X 0 := by
    have hc := congrFun (substComp_formalCoordInv_right hf₀ hdet) 0; rw [substComp_apply] at hc
    change subst g (shearQuadAuto 0 0) = X 0 at hc
    rwa [shearQuadAuto_apply_self, subst_add hgs, subst_pow hgs, subst_X hgs] at hc
  have hg1 : coeff (Finsupp.single 0 1) (g 0) = 1 := by
    rw [← originJacobian_eq_coeff_single, originJacobian_formalCoordInv hf₀ hdet]; simp [G]
  have hsq : coeff (Finsupp.single (0 : Fin 2) 2) (g 0 ^ 2) = 1 := by
    rw [sq, coeff_mul_eq_sum_Iic, Finset.sum_eq_single (Finsupp.single 0 1)]
    · have hsub : Finsupp.single (0 : Fin 2) 2 - Finsupp.single 0 1 = Finsupp.single 0 1 := by
        ext k; fin_cases k <;> simp
      rw [hsub, hg1, mul_one]
    · intro β hβ hne
      have hβ0 : β 0 ≤ 2 := by simpa using Finset.mem_Iic.mp hβ 0
      have hβ1 : β 1 = 0 := Nat.eq_zero_of_le_zero (by simpa using Finset.mem_Iic.mp hβ 1)
      rcases (show β 0 = 0 ∨ β 0 = 2 by
        rcases lt_trichotomy (β 0) 1 with hlt | heq | hgt
        · exact Or.inl (by omega)
        · exact (hne (Finsupp.ext fun k ↦ by fin_cases k <;> simp [heq, hβ1])).elim
        · exact Or.inr (by omega)) with h0 | h2
      · rw [show β = 0 from Finsupp.ext fun k ↦ by fin_cases k <;> simp [h0, hβ1],
          coeff_zero_eq_constantCoeff_apply, hg₀ 0, zero_mul]
      · rw [show Finsupp.single (0 : Fin 2) 2 - β = 0 from
          Finsupp.ext fun k ↦ by fin_cases k <;> simp [h2, hβ1],
          coeff_zero_eq_constantCoeff_apply, hg₀ 0, mul_zero]
    · exact fun hmem ↦ (hmem (Finset.mem_Iic.mpr fun k ↦ by fin_cases k <;> simp)).elim
  have hcoeff := congrArg (coeff (Finsupp.single (0 : Fin 2) 2)) hrel
  have hX2 : coeff (Finsupp.single (0 : Fin 2) 2) (X 0 : MvPowerSeries (Fin 2) R) = 0 := by
    rw [coeff_X, ite_eq_right_iff]; intro h
    have h21 : (2 : ℕ) = 1 := by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
    omega
  rw [map_add, hsq, hX2] at hcoeff; exact eq_neg_of_add_eq_zero_left hcoeff

/-- Over any Hausdorff field, the quadratic shear $G = (X_0 + X_0^2, X_1)$ has nonunit components
and nonzero origin-Jacobian determinant, and its formal composition inverse `formalCoordInv G` is
not coerced from any polynomial. -/
theorem shearQuadAuto_nonpoly_isFormalCompInv {𝔽 : Type*} [Field 𝔽]
    [TopologicalSpace 𝔽] [T2Space 𝔽] :
    let G := shearQuadAuto (σ := Fin 2) (R := 𝔽) 0
    (∀ i, ¬ IsUnit (G i)) ∧ (originJacobian G).det ≠ 0 ∧ IsFormalCompInv G (formalCoordInv G) ∧
      ¬ ∃ P : MvPolynomial (Fin 2) 𝔽, (P : MvPowerSeries (Fin 2) 𝔽) = formalCoordInv G 0 := by
  intro G
  have hG : ∀ i, ¬ IsUnit (G i) := fun i ↦
    not_isUnit_fps_iff.mpr (constantCoeff_shearQuadAuto 0 i)
  have hdet : (originJacobian G).det ≠ 0 := by simp [G]
  exact ⟨hG, hdet, (isFormalCompInv_formalCoordInv hG hdet).1,
    not_exists_coe_eq_formalCoordInv_shearQuadAuto 0⟩

/-- Intended-domain non-vacuity witness: over any Hausdorff field, there exists a nonunit formal
power series vector with nonzero origin-Jacobian determinant whose unique formal composition
inverse is genuinely non-polynomial. -/
theorem exists_nonpoly_nonunit_isFormalCompInv {𝔽 : Type*} [Field 𝔽]
    [TopologicalSpace 𝔽] [T2Space 𝔽] :
    ∃ G : Fin 2 → MvPowerSeries (Fin 2) 𝔽,
      (∀ i, ¬ IsUnit (G i)) ∧ (originJacobian G).det ≠ 0 ∧ IsFormalCompInv G (formalCoordInv G) ∧
        ¬ ∃ P : MvPolynomial (Fin 2) 𝔽, (P : MvPowerSeries (Fin 2) 𝔽) = formalCoordInv G 0 :=
  ⟨shearQuadAuto 0, shearQuadAuto_nonpoly_isFormalCompInv⟩

end UnitCounterexampleAndWitnesses

end Papers.arxiv_2504_04433
