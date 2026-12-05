module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irene Gómez-Bueno, Manuel Jesús Castro
   Díaz, Carlos Parés, "High-order well-balanced methods for systems of balance laws: a
   control-based approach", arXiv:2505.02047, https://arxiv.org/abs/2505.02047, DOI:
   https://doi.org/10.1016/j.amc.2020.125820. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02047.BalanceLaw
public import Papers.arxiv_2505_02047.ControlAdjoint
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.FiniteVolume.WENO
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour

/-!
# Discrete Well-Balanced Reconstruction, Theorem 1, and Numerical Ingredients

Formalization of Section 4 (`lines 668–773`) and Section 5 numerical ingredients
(`lines 1076–1128`) strictly before `\end{document}` of
`2019_wbcontrol.tex` (`arXiv:2505.02047`), Irene Gómez-Bueno,
Manuel Jesús Castro Díaz, and Carlos Parés, *High-order well-balanced methods for systems of
balance laws: a control-based approach*:

1. **Cell quadrature rules and piecewise-uniform subgrid meshes** (`lines 671–680`, `1085–1088`):
   `cellQuadPoint`, `cellQuadAvg`, quadrature conservation/linearity/error estimates against
   `cellAverageInt`, equivalence with `discreteControlFunctional`, `cellSubgridPointCount`,
   `cellMeshBreak`, and `cellSubgridPoint`.
2. **4-step discrete well-balanced reconstruction** (`lines 685–719`):
   `discreteStep1Fluct`, `discreteWBLeftInterface`, `discreteWBRightInterface`,
   `discreteWBQuadValue`, standard-reconstruction fallback when `Ustar0 = 0`, and quadrature-average
   conservation.
3. **Discrete semidiscrete scheme and well-balancedness** (`\eqref{met_num_disc}`,
   `\label{th:wbc}`, `lines 723–741`): `discreteBalancedFVRHS`, `IsWellBalancedDiscreteFor`,
   Theorem 1 (`isWellBalancedDiscreteFor_of_stationaryApprox`), and its cocycle corollary
   (`isWellBalancedDiscreteFor_of_cocycle`).
4. **First- and second-order midpoint and MUSCL reductions** (Section 4.1, `lines 743–773`):
   midpoint equivalence on `Quadrature.gaussLegendreUnitRule 0`, `discreteFirstOrderFVRHS`,
   first-order reduction, componentwise MUSCL fluctuation operator `musclRecon`, and second-order
   MUSCL reduction (`discreteBalancedFVRHS_muscl_midpoint_eq`).
5. **Section 5 numerical ingredients and non-vacuous witness** (`lines 1076–1128`):
   third-order CWENO fluctuation reconstruction (`cwenoCellRecon`), RK4 subgrid integrator
   (`rk4CellQuadValues`), TVD RK3 step (`discreteTVDRK3Step`), and a non-vacuous
   intended-domain witness of Theorem 1 on the 2D witness balance law (`witnessFlux`,
   `witnessSource`, `witnessH'`) with `ODE.nonautFlowGlobal`, `Quadrature.gaussLegendreUnitRule 1`,
   `laxFriedrichsFlux`, `cwenoCellRecon`, and `discreteTVDRK3Step`.

## Main declarations

- Quadrature & subgrids: `cellQuadPoint`, `cellQuadAvg`, `cellQuadAvg_eq_discreteControlFunctional`,
  `norm_cellAverageInt_sub_cellQuadAvg_le`, `cellSubgridPointCount`, `cellMeshBreak`,
  `cellSubgridPoint`.
- 4-step discrete reconstruction: `discreteStep1Fluct`, `discreteWBLeftInterface`,
  `discreteWBRightInterface`, `discreteWBQuadValue`, `discreteWBQuadValue_quadAvg`.
- Discrete semidiscrete scheme & Theorem 1: `discreteBalancedFVRHS`, `IsWellBalancedDiscreteFor`,
  `isWellBalancedDiscreteFor_of_stationaryApprox`, `isWellBalancedDiscreteFor_of_cocycle`.
- Section 4.1 reductions: `discreteFirstOrderFVRHS`, `musclRecon`,
  `discreteBalancedFVRHS_firstOrder_eq`, `discreteBalancedFVRHS_muscl_midpoint_eq`.
- Section 5 & witness: `cwenoCellRecon`, `rk4MeshBreakRollout`, `rk4CellQuadValues`,
  `discreteTVDRK3Step`, `witness2D_isWellBalancedDiscrete`.

## Source correspondence

- `2019_wbcontrol.tex`:
  - Quadrature & meshes (`lines 671–680`, `1085–1088`): `cellQuadPoint`, `cellQuadAvg`,
    `cellSubgridPointCount`, `cellMeshBreak`, `cellSubgridPoint`.
  - 4-step discrete reconstruction (`lines 685–719`): `discreteStep1Fluct`,
    `discreteWBLeftInterface`, `discreteWBRightInterface`, `discreteWBQuadValue`.
  - Semidiscrete scheme `\eqref{met_num_disc}` & `\label{th:wbc}` (`lines 723–741`):
    `discreteBalancedFVRHS`, `IsWellBalancedDiscreteFor`,
    `isWellBalancedDiscreteFor_of_stationaryApprox`, `isWellBalancedDiscreteFor_of_cocycle`.
  - Section 4.1 (`\label{step1h_1and2order}`, `\label{met_num_disc_fo}`, `lines 743–773`):
    `discreteFirstOrderFVRHS`, `musclRecon`, `discreteBalancedFVRHS_firstOrder_eq`,
    `discreteBalancedFVRHS_muscl_midpoint_eq`.
  - Section 5 (`lines 1076–1128`): `cwenoCellRecon`, `rk4MeshBreakRollout`, `rk4CellQuadValues`,
    `discreteTVDRK3Step`, `witness2D_isWellBalancedDiscrete`.
-/

@[expose] public section

open NumericalAnalysis NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2505_02047

/-! ### 1. Cell Quadrature Rules and Piecewise-Uniform Subgrid Meshes -/

section QuadratureAndSubgrid

/-- The `l`-th quadrature node $x_l^i = x_{i-1/2} + \Delta x \cdot \xi_l$ on cell `i` of width
`dx` for a unit quadrature rule `Q : Quadrature.UnitRule (M + 1)` on `[0, 1]`. -/
noncomputable def cellQuadPoint (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1)) (i : ℤ)
    (l : Fin (M + 1)) : ℝ :=
  cellLeftEdge dx i + dx * Q.nodes l

theorem cellQuadPoint_def (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1)) (i : ℤ)
    (l : Fin (M + 1)) : cellQuadPoint dx Q i l = cellLeftEdge dx i + dx * Q.nodes l := rfl

@[simp, grind =]
theorem cellQuadPoint_apply (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1)) (i : ℤ)
    (l : Fin (M + 1)) : cellQuadPoint dx Q i l = cellLeftEdge dx i + dx * Q.nodes l := rfl

/-- When `0 ≤ dx` and `Q` has all nodes in `[0, 1]`, every quadrature node `cellQuadPoint dx Q i l`
belongs to the closed cell `[x_{i-1/2}, x_{i+1/2}]`. -/
theorem cellQuadPoint_mem_Icc {dx : ℝ} (hdx : 0 ≤ dx) {M : ℕ}
    {Q : Quadrature.UnitRule (M + 1)} (hQ : Q.IsInUnitInterval) (i : ℤ) (l : Fin (M + 1)) :
    cellQuadPoint dx Q i l ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) := by
  have hnode := hQ l
  have hR : cellLeftEdge dx i + dx = cellRightEdge dx i := by
    linarith [cellRightEdge_sub_cellLeftEdge dx i]
  rw [Set.mem_Icc, cellQuadPoint_apply]
  exact ⟨by nlinarith [hnode.1], by nlinarith [hnode.2]⟩

/-- When `0 < dx` and `Q.nodes l ∈ (0, 1)`, `cellQuadPoint dx Q i l` lies in the open cell
`(x_{i-1/2}, x_{i+1/2})`. -/
theorem cellQuadPoint_mem_Ioo {dx : ℝ} (hdx : 0 < dx) {M : ℕ}
    {Q : Quadrature.UnitRule (M + 1)} (i : ℤ) {l : Fin (M + 1)}
    (hl : Q.nodes l ∈ Set.Ioo (0 : ℝ) 1) :
    cellQuadPoint dx Q i l ∈ Set.Ioo (cellLeftEdge dx i) (cellRightEdge dx i) := by
  have hR : cellLeftEdge dx i + dx = cellRightEdge dx i := by
    linarith [cellRightEdge_sub_cellLeftEdge dx i]
  rw [Set.mem_Ioo, cellQuadPoint_apply]
  exact ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩

/-- Discrete quadrature cell average $\sum_{l=0}^M \alpha_l u_l$ on a real module `E`. -/
def cellQuadAvg {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Quadrature.UnitRule (M + 1)) (u : Fin (M + 1) → E) : E :=
  ∑ l : Fin (M + 1), Q.weights l • u l

theorem cellQuadAvg_def {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Quadrature.UnitRule (M + 1)) (u : Fin (M + 1) → E) :
    cellQuadAvg Q u = ∑ l : Fin (M + 1), Q.weights l • u l := rfl

@[simp, grind =]
theorem cellQuadAvg_apply {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Quadrature.UnitRule (M + 1)) (u : Fin (M + 1) → E) :
    cellQuadAvg Q u = ∑ l : Fin (M + 1), Q.weights l • u l := rfl

/-- `cellQuadAvg` of the zero nodal map vanishes. -/
theorem cellQuadAvg_zero {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Quadrature.UnitRule (M + 1)) : cellQuadAvg Q (fun _ ↦ (0 : E)) = 0 := by
  simp [cellQuadAvg_apply]

/-- Additivity of `cellQuadAvg` in the nodal values. -/
theorem cellQuadAvg_add {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Quadrature.UnitRule (M + 1)) (u v : Fin (M + 1) → E) :
    cellQuadAvg Q (fun l ↦ u l + v l) = cellQuadAvg Q u + cellQuadAvg Q v := by
  simp [cellQuadAvg_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `cellQuadAvg`. -/
theorem cellQuadAvg_smul {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Quadrature.UnitRule (M + 1)) (c : ℝ) (u : Fin (M + 1) → E) :
    cellQuadAvg Q (fun l ↦ c • u l) = c • cellQuadAvg Q u := by
  rw [cellQuadAvg_apply, cellQuadAvg_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _

/-- Subtraction linearity of `cellQuadAvg`. -/
theorem cellQuadAvg_sub {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : Quadrature.UnitRule (M + 1)) (u v : Fin (M + 1) → E) :
    cellQuadAvg Q (fun l ↦ u l - v l) = cellQuadAvg Q u - cellQuadAvg Q v := by
  simp [cellQuadAvg_apply, smul_sub, Finset.sum_sub_distrib]

/-- Constant reproduction of `cellQuadAvg` when the quadrature weights sum to `1`. -/
theorem cellQuadAvg_const {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Q : Quadrature.UnitRule (M + 1)} (hsum : ∑ l : Fin (M + 1), Q.weights l = 1) (c : E) :
    cellQuadAvg Q (fun _ ↦ c) = c := by rw [cellQuadAvg_apply, ← Finset.sum_smul, hsum, one_smul]

/-- Linear-map commutation for `cellQuadAvg`. -/
theorem map_cellQuadAvg {M : ℕ} {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (Q : Quadrature.UnitRule (M + 1))
    (L : E →ₗ[ℝ] F) (u : Fin (M + 1) → E) :
    L (cellQuadAvg Q u) = cellQuadAvg Q (fun l ↦ L (u l)) := by
  simp [cellQuadAvg_apply, map_sum, map_smul]

/-- Equivalence between `cellQuadAvg` and `discreteControlFunctional` on Euclidean space. -/
theorem cellQuadAvg_eq_discreteControlFunctional {M N : ℕ}
    (Q : Quadrature.UnitRule (M + 1)) (u : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) :
    cellQuadAvg Q u = discreteControlFunctional Q u := by
  rw [cellQuadAvg_apply, discreteControlFunctional_apply]

/-- Relation between `cellQuadAvg` of nodal samples on cell `i` and `Q.evalInterval` for `dx ≠ 0`.
-/
theorem cellQuadAvg_eq_dx_inv_smul_evalInterval {M : ℕ} {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (Q : Quadrature.UnitRule (M + 1))
    {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) (u : ℝ → E) :
    cellQuadAvg Q (fun l ↦ u (cellQuadPoint dx Q i l)) =
      dx⁻¹ • Q.evalInterval (cellLeftEdge dx i) dx u := by
  rw [cellQuadAvg_apply, Q.evalInterval_apply, smul_smul, inv_mul_cancel₀ hdx, one_smul]
  simp_rw [cellQuadPoint_apply]

/-- Quadrature and approximation error bound between the exact integral cell average
`cellAverageInt dx u i` and `cellQuadAvg Q u_h` on cell `[x_{i-1/2}, x_{i+1/2}]` (`dx > 0`). -/
theorem norm_cellAverageInt_sub_cellQuadAvg_le {M d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Q : Quadrature.UnitRule (M + 1)} (hQ_mem : Q.IsInUnitInterval) (hQ_deg : Q.IsExactOfDegree d)
    {dx B ε : ℝ} (hdx : 0 < dx) {u : ℝ → E} (i : ℤ)
    (hu_cd : ContDiffOn ℝ (d + 1) u (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i)))
    (hB : ∀ s ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i),
      ‖iteratedDerivWithin (d + 1) u
        (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i)) s‖ ≤ B)
    {u_h : Fin (M + 1) → E}
    (hu_h : ∀ l : Fin (M + 1), ‖u_h l - u (cellQuadPoint dx Q i l)‖ ≤ ε) :
    ‖cellAverageInt dx u i - cellQuadAvg Q u_h‖ ≤
      (1 + Q.weightNorm) * B / ((d + 1).factorial : ℝ) * dx ^ (d + 1) + Q.weightNorm * ε := by
  have hR : cellLeftEdge dx i + dx = cellRightEdge dx i := by
    linarith [cellRightEdge_sub_cellLeftEdge dx i]
  have hquad := Q.norm_integral_sub_evalInterval_le_of_contDiff hQ_mem hQ_deg
    (t₀ := cellLeftEdge dx i) hdx (by simpa only [hR] using hu_cd) (by simpa only [hR] using hB)
  rw [hR] at hquad
  have havg_quad : ‖cellAverageInt dx u i -
      cellQuadAvg Q (fun l ↦ u (cellQuadPoint dx Q i l))‖ ≤
      (1 + Q.weightNorm) * B / ((d + 1).factorial : ℝ) * dx ^ (d + 1) := by
    rw [cellQuadAvg_eq_dx_inv_smul_evalInterval Q hdx.ne' i u, cellAverageInt_def, ← smul_sub,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdx.le)]
    calc dx⁻¹ * ‖(∫ x in cellLeftEdge dx i..cellRightEdge dx i, u x) -
          Q.evalInterval (cellLeftEdge dx i) dx u‖
        ≤ dx⁻¹ * ((1 + Q.weightNorm) * B / ((d + 1).factorial : ℝ) * dx ^ (d + 2)) := by gcongr
      _ = (1 + Q.weightNorm) * B / ((d + 1).factorial : ℝ) * dx ^ (d + 1) := by
            rw [pow_succ', ← mul_assoc]; field_simp [hdx.ne']
  have hnodal : ‖cellQuadAvg Q (fun l ↦ u (cellQuadPoint dx Q i l)) - cellQuadAvg Q u_h‖ ≤
      Q.weightNorm * ε := by
    rw [← cellQuadAvg_sub]
    calc ‖cellQuadAvg Q (fun l ↦ u (cellQuadPoint dx Q i l) - u_h l)‖
        ≤ ∑ l : Fin (M + 1), ‖Q.weights l • (u (cellQuadPoint dx Q i l) - u_h l)‖ :=
            norm_sum_le _ _
      _ = ∑ l : Fin (M + 1), |Q.weights l| * ‖u (cellQuadPoint dx Q i l) - u_h l‖ := by
            simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ l : Fin (M + 1), |Q.weights l| * ε := by
            gcongr with l; rw [norm_sub_rev]; exact hu_h l
      _ = Q.weightNorm * ε := by rw [← Finset.sum_mul, Q.weightNorm_apply]
  calc ‖cellAverageInt dx u i - cellQuadAvg Q u_h‖
      = ‖(cellAverageInt dx u i - cellQuadAvg Q (fun l ↦ u (cellQuadPoint dx Q i l))) +
          (cellQuadAvg Q (fun l ↦ u (cellQuadPoint dx Q i l)) - cellQuadAvg Q u_h)‖ := by
            rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add havg_quad hnodal)

/-- Total number of mesh points `N_p * (M + 2) + 1` in a cell subgrid obtained by partitioning
each of the `M + 2` subintervals `[x_{i-1/2}, x_0^i], ..., [x_M^i, x_{i+1/2}]` into `N_p`
uniform subintervals (`line 1088`). -/
abbrev cellSubgridPointCount (M Np : ℕ) : ℕ := Np * (M + 2) + 1

theorem cellSubgridPointCount_def (M Np : ℕ) :
    cellSubgridPointCount M Np = Np * (M + 2) + 1 := rfl

/-- Strict positivity of `cellSubgridPointCount M Np`. -/
theorem cellSubgridPointCount_pos (M Np : ℕ) : 0 < cellSubgridPointCount M Np := by
  rw [cellSubgridPointCount_def]
  exact Nat.succ_pos _

/-- The `M + 3` coarse cell breakpoints
$x_{i-1/2}, x_0^i, \dots, x_M^i, x_{i+1/2}$ on cell `i`. -/
noncomputable def cellMeshBreak (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1))
    (i : ℤ) (k : Fin (M + 3)) : ℝ :=
  if hk0 : k.val = 0 then cellLeftEdge dx i
  else if hkl : k.val = M + 2 then cellRightEdge dx i
  else cellQuadPoint dx Q i ⟨k.val - 1, by omega⟩

theorem cellMeshBreak_def (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1))
    (i : ℤ) (k : Fin (M + 3)) :
    cellMeshBreak dx Q i k =
      if hk0 : k.val = 0 then cellLeftEdge dx i
      else if hkl : k.val = M + 2 then cellRightEdge dx i
      else cellQuadPoint dx Q i ⟨k.val - 1, by omega⟩ := rfl

@[simp, grind =]
theorem cellMeshBreak_zero (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1)) (i : ℤ) :
    cellMeshBreak dx Q i 0 = cellLeftEdge dx i := by
  simp [cellMeshBreak_def]

@[simp, grind =]
theorem cellMeshBreak_last (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1)) (i : ℤ) :
    cellMeshBreak dx Q i (Fin.last (M + 2)) = cellRightEdge dx i := by
  simp [cellMeshBreak_def]

/-- Evaluating `cellMeshBreak` at interior index `l.val + 1` yields the quadrature node
`cellQuadPoint dx Q i l`. -/
@[simp, grind =]
theorem cellMeshBreak_quad (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1)) (i : ℤ)
    (l : Fin (M + 1)) :
    cellMeshBreak dx Q i ⟨l.val + 1, by omega⟩ = cellQuadPoint dx Q i l := by
  rw [cellMeshBreak_def]
  have h1 : l.val + 1 ≠ 0 := Nat.succ_ne_zero _
  have h2 : l.val + 1 ≠ M + 2 := by omega
  rw [dite_eq_right (fun h ↦ absurd h h1), dite_eq_right (fun h ↦ absurd h h2)]
  rfl

private lemma cellMeshBreak_interior_eq {dx : ℝ} {M : ℕ} {Q : Quadrature.UnitRule (M + 1)}
    {i : ℤ} {a : Fin (M + 3)} (ha0 : a.val ≠ 0) (hal : a.val ≠ M + 2) :
    cellMeshBreak dx Q i a = cellQuadPoint dx Q i ⟨a.val - 1, by omega⟩ := by
  rw [cellMeshBreak_def, dite_eq_right (fun h ↦ absurd h ha0),
    dite_eq_right (fun h ↦ absurd h hal)]

/-- Strict monotonicity of the coarse cell breakpoints when `0 < dx` and `Q.nodes` are strictly
increasing in `(0, 1)`. -/
theorem strictMono_cellMeshBreak {dx : ℝ} (hdx : 0 < dx) {M : ℕ}
    {Q : Quadrature.UnitRule (M + 1)} (hQ_mono : StrictMono Q.nodes)
    (hQ_Ioo : ∀ l, Q.nodes l ∈ Set.Ioo (0 : ℝ) 1) (i : ℤ) :
    StrictMono (cellMeshBreak dx Q i) := by
  intro a b hab; rw [Fin.lt_def] at hab
  by_cases ha0 : a.val = 0
  · have ha : a = 0 := Fin.ext ha0; rw [ha, cellMeshBreak_zero]
    by_cases hbl : b.val = M + 2
    · have hb : b = Fin.last (M + 2) := Fin.ext hbl
      rw [hb, cellMeshBreak_last]; exact cellLeftEdge_lt_cellRightEdge hdx i
    · rw [cellMeshBreak_interior_eq (by omega) hbl]
      exact (cellQuadPoint_mem_Ioo hdx i (hQ_Ioo _)).1
  · by_cases hbl : b.val = M + 2
    · have hal : a.val ≠ M + 2 := by omega
      have hb : b = Fin.last (M + 2) := Fin.ext hbl
      rw [cellMeshBreak_interior_eq ha0 hal, hb, cellMeshBreak_last]
      exact (cellQuadPoint_mem_Ioo hdx i (hQ_Ioo _)).2
    · have hal : a.val ≠ M + 2 := by omega
      have hb0 : b.val ≠ 0 := by omega
      rw [cellMeshBreak_interior_eq ha0 hal, cellMeshBreak_interior_eq hb0 hbl,
        cellQuadPoint_apply, cellQuadPoint_apply]
      have hlt : (⟨a.val - 1, by omega⟩ : Fin (M + 1)) < ⟨b.val - 1, by omega⟩ := by
        simp [Fin.lt_def]; omega
      linarith [mul_lt_mul_of_pos_right (hQ_mono hlt) hdx]

/-- Monotonicity of `cellMeshBreak` when `0 ≤ dx`, `Q.IsInUnitInterval`, and `Monotone Q.nodes`.
-/
theorem monotone_cellMeshBreak {dx : ℝ} (hdx : 0 ≤ dx) {M : ℕ}
    {Q : Quadrature.UnitRule (M + 1)} (hQ_mono : Monotone Q.nodes)
    (hQ_mem : Q.IsInUnitInterval) (i : ℤ) : Monotone (cellMeshBreak dx Q i) := by
  intro a b hab; rw [Fin.le_def] at hab
  rcases eq_or_lt_of_le hab with heq | hlt
  · exact le_of_eq (congrArg (cellMeshBreak dx Q i) (Fin.ext heq))
  · by_cases ha0 : a.val = 0
    · have ha : a = 0 := Fin.ext ha0; rw [ha, cellMeshBreak_zero]
      by_cases hbl : b.val = M + 2
      · have hb : b = Fin.last (M + 2) := Fin.ext hbl
        rw [hb, cellMeshBreak_last]; linarith [cellRightEdge_sub_cellLeftEdge dx i]
      · rw [cellMeshBreak_interior_eq (by omega) hbl]
        exact (cellQuadPoint_mem_Icc hdx hQ_mem i _).1
    · by_cases hbl : b.val = M + 2
      · have hal : a.val ≠ M + 2 := by omega
        have hb : b = Fin.last (M + 2) := Fin.ext hbl
        rw [cellMeshBreak_interior_eq ha0 hal, hb, cellMeshBreak_last]
        exact (cellQuadPoint_mem_Icc hdx hQ_mem i _).2
      · have hal : a.val ≠ M + 2 := by omega
        have hb0 : b.val ≠ 0 := by omega
        rw [cellMeshBreak_interior_eq ha0 hal, cellMeshBreak_interior_eq hb0 hbl,
          cellQuadPoint_apply, cellQuadPoint_apply]
        have hle : (⟨a.val - 1, by omega⟩ : Fin (M + 1)) ≤ ⟨b.val - 1, by omega⟩ := by
          simp [Fin.le_def]; omega
        linarith [mul_le_mul_of_nonneg_right (hQ_mono hle) hdx]

/-- The piecewise-uniform subgrid partition on cell `i` formed by subdividing each of the `M + 2`
coarse subintervals `[cellMeshBreak k.castSucc, cellMeshBreak k.succ]` into `Np` equal parts
(`lines 1085–1088`). -/
noncomputable def cellSubgridPoint (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1))
    (Np : ℕ) (i : ℤ) (p : Fin (cellSubgridPointCount M Np)) : ℝ :=
  if Np = 0 then cellLeftEdge dx i else if p.val = Np * (M + 2) then cellRightEdge dx i
  else let k := min (p.val / Np) (M + 1)
    cellMeshBreak dx Q i ⟨k, by omega⟩ + ((p.val % Np : ℕ) : ℝ) / (Np : ℝ) *
      (cellMeshBreak dx Q i ⟨k + 1, by omega⟩ - cellMeshBreak dx Q i ⟨k, by omega⟩)

theorem cellSubgridPoint_def (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1))
    (Np : ℕ) (i : ℤ) (p : Fin (cellSubgridPointCount M Np)) :
    cellSubgridPoint dx Q Np i p =
      if Np = 0 then cellLeftEdge dx i else if p.val = Np * (M + 2) then cellRightEdge dx i
      else let k := min (p.val / Np) (M + 1)
        cellMeshBreak dx Q i ⟨k, by omega⟩ + ((p.val % Np : ℕ) : ℝ) / (Np : ℝ) *
          (cellMeshBreak dx Q i ⟨k + 1, by omega⟩ - cellMeshBreak dx Q i ⟨k, by omega⟩) := rfl

private lemma cellSubgridPoint_interior {dx : ℝ} {M : ℕ} (Q : Quadrature.UnitRule (M + 1))
    {Np : ℕ} (hNp : 0 < Np) (i : ℤ) {p : Fin (cellSubgridPointCount M Np)}
    (hp : p.val < Np * (M + 2)) :
    cellSubgridPoint dx Q Np i p =
      let k := p.val / Np
      let hk : k < M + 2 := (Nat.div_lt_iff_lt_mul hNp).mpr (by linarith [mul_comm Np (M + 2)])
      cellMeshBreak dx Q i ⟨k, by omega⟩ + (((p.val % Np : ℕ) : ℝ) / (Np : ℝ)) *
        (cellMeshBreak dx Q i ⟨k + 1, by omega⟩ - cellMeshBreak dx Q i ⟨k, by omega⟩) := by
  have hk : p.val / Np < M + 2 :=
    (Nat.div_lt_iff_lt_mul hNp).mpr (by linarith [mul_comm Np (M + 2)])
  have hmin : min (p.val / Np) (M + 1) = p.val / Np := Nat.min_eq_left (Nat.lt_succ_iff.mp hk)
  rw [cellSubgridPoint_def, ite_eq_right (fun h ↦ absurd h hNp.ne'),
    ite_eq_right (fun h ↦ absurd h hp.ne)]
  dsimp only; simp_rw [hmin]

/-- Initial subgrid point (`p = 0`) equals the left cell interface `cellLeftEdge dx i`. -/
@[simp, grind =]
theorem cellSubgridPoint_zero (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1))
    (Np : ℕ) (i : ℤ) : cellSubgridPoint dx Q Np i 0 = cellLeftEdge dx i := by
  rw [cellSubgridPoint_def]; by_cases hNp : Np = 0 <;> simp [hNp]

/-- Final subgrid point (`p = Fin.last (Np * (M + 2))`) equals `cellRightEdge dx i` for `0 < Np`.
-/
@[simp, grind =]
theorem cellSubgridPoint_last (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1))
    {Np : ℕ} (hNp : 0 < Np) (i : ℤ) :
    cellSubgridPoint dx Q Np i ⟨Np * (M + 2), by simp [cellSubgridPointCount_def]⟩ =
      cellRightEdge dx i := by rw [cellSubgridPoint_def]; simp [hNp.ne']

/-- Every quadrature node `cellQuadPoint dx Q i l` appears in `cellSubgridPoint` at index
`(l.val + 1) * Np` whenever `0 < Np`. -/
theorem cellSubgridPoint_quad (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1))
    {Np : ℕ} (hNp : 0 < Np) (i : ℤ) (l : Fin (M + 1)) :
    cellSubgridPoint dx Q Np i
      ⟨(l.val + 1) * Np, by have h1 : l.val + 1 ≤ M + 1 := l.isLt; nlinarith⟩ =
      cellQuadPoint dx Q i l := by
  have hp : (l.val + 1) * Np < Np * (M + 2) := by
    have h1 : l.val + 1 < M + 2 := by omega
    nlinarith
  rw [cellSubgridPoint_interior Q hNp i hp]
  simp only [Nat.mul_div_left _ hNp, Nat.mul_mod_left, Nat.cast_zero, zero_div, zero_mul, add_zero]
  exact cellMeshBreak_quad dx Q i l

/-- Every subgrid point lies in `[cellLeftEdge dx i, cellRightEdge dx i]` when `0 ≤ dx`,
`0 < Np`, `Q.IsInUnitInterval`, and `Monotone Q.nodes`. -/
theorem cellSubgridPoint_mem_Icc {dx : ℝ} (hdx : 0 ≤ dx) {M : ℕ}
    {Q : Quadrature.UnitRule (M + 1)} (hQ_mono : Monotone Q.nodes) (hQ_mem : Q.IsInUnitInterval)
    {Np : ℕ} (hNp : 0 < Np) (i : ℤ) (p : Fin (cellSubgridPointCount M Np)) :
    cellSubgridPoint dx Q Np i p ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) := by
  have hlt_succ : p.val < Np * (M + 2) + 1 := p.isLt
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt_succ) with hp_last | hp_lt
  · rw [cellSubgridPoint_def, ite_eq_right (fun h ↦ absurd h hNp.ne'), ite_eq_left hp_last]
    exact ⟨by linarith [cellRightEdge_sub_cellLeftEdge dx i], le_rfl⟩
  · rw [cellSubgridPoint_interior Q hNp i hp_lt]; dsimp only
    have hk : p.val / Np < M + 2 :=
      (Nat.div_lt_iff_lt_mul hNp).mpr (by linarith [mul_comm Np (M + 2)])
    have hmon := monotone_cellMeshBreak hdx hQ_mono hQ_mem i
    have ha_ge : cellLeftEdge dx i ≤ cellMeshBreak dx Q i ⟨p.val / Np, by omega⟩ := by
      simpa [cellMeshBreak_zero] using hmon (Fin.zero_le _)
    have hb_le : cellMeshBreak dx Q i ⟨p.val / Np + 1, by omega⟩ ≤ cellRightEdge dx i := by
      simpa [cellMeshBreak_last] using hmon (Fin.le_last _)
    have hab := hmon (by simp [Fin.le_def] : (⟨p.val / Np, by omega⟩ : Fin (M + 3)) ≤
      ⟨p.val / Np + 1, by omega⟩)
    have hr_nn : (0 : ℝ) ≤ ((p.val % Np : ℕ) : ℝ) / (Np : ℝ) := by positivity
    have hr_le : ((p.val % Np : ℕ) : ℝ) / (Np : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hNp)).mpr (by exact_mod_cast (Nat.mod_lt p.val hNp).le)
    constructor <;> nlinarith

/-- Strict monotonicity of the piecewise-uniform subgrid `cellSubgridPoint` when `0 < dx`,
`0 < Np`, and `Q.nodes` is strictly increasing in `(0, 1)`. -/
theorem strictMono_cellSubgridPoint {dx : ℝ} (hdx : 0 < dx) {M : ℕ}
    {Q : Quadrature.UnitRule (M + 1)} (hQ_mono : StrictMono Q.nodes)
    (hQ_Ioo : ∀ l, Q.nodes l ∈ Set.Ioo (0 : ℝ) 1) {Np : ℕ} (hNp : 0 < Np) (i : ℤ) :
    StrictMono (cellSubgridPoint dx Q Np i) := by
  have hbreak := strictMono_cellMeshBreak hdx hQ_mono hQ_Ioo i
  have hNp_pos : (0 : ℝ) < (Np : ℝ) := Nat.cast_pos.mpr hNp
  intro p q hpq; rw [Fin.lt_def] at hpq
  have hq_lt_succ : q.val < Np * (M + 2) + 1 := q.isLt
  have hp_lt : p.val < Np * (M + 2) := by omega
  rw [cellSubgridPoint_interior Q hNp i hp_lt]; dsimp only
  have hkp : p.val / Np < M + 2 :=
    (Nat.div_lt_iff_lt_mul hNp).mpr (by linarith [mul_comm Np (M + 2)])
  have hbreak_p := hbreak (by simp [Fin.lt_def] : (⟨p.val / Np, by omega⟩ : Fin (M + 3)) <
    ⟨p.val / Np + 1, by omega⟩)
  have hrp_lt : ((p.val % Np : ℕ) : ℝ) / (Np : ℝ) < 1 :=
    (div_lt_one hNp_pos).mpr (by exact_mod_cast Nat.mod_lt p.val hNp)
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hq_lt_succ) with hq_last | hq_lt
  · rw [cellSubgridPoint_def, ite_eq_right (fun h ↦ absurd h hNp.ne'), ite_eq_left hq_last]
    have hb_le : cellMeshBreak dx Q i ⟨p.val / Np + 1, by omega⟩ ≤ cellRightEdge dx i := by
      simpa [cellMeshBreak_last] using hbreak.monotone (Fin.le_last _)
    nlinarith
  · rw [cellSubgridPoint_interior Q hNp i hq_lt]; dsimp only
    have hkq : q.val / Np < M + 2 :=
      (Nat.div_lt_iff_lt_mul hNp).mpr (by linarith [mul_comm Np (M + 2)])
    have hbreak_q := hbreak (by simp [Fin.lt_def] : (⟨q.val / Np, by omega⟩ : Fin (M + 3)) <
      ⟨q.val / Np + 1, by omega⟩)
    rcases eq_or_lt_of_le (Nat.div_le_div_right hpq.le : p.val / Np ≤ q.val / Np) with
        hkeq | hklt
    · have hr_lt : p.val % Np < q.val % Np := by
        nlinarith [Nat.div_add_mod p.val Np, Nat.div_add_mod q.val Np, hkeq]
      have ha_eq : cellMeshBreak dx Q i ⟨q.val / Np, by omega⟩ =
          cellMeshBreak dx Q i ⟨p.val / Np, by omega⟩ := congrArg _ (Fin.ext hkeq.symm)
      have hb_eq : cellMeshBreak dx Q i ⟨q.val / Np + 1, by omega⟩ =
          cellMeshBreak dx Q i ⟨p.val / Np + 1, by omega⟩ := congrArg _ (Fin.ext (by simp [hkeq]))
      rw [ha_eq, hb_eq]
      have hdiv_lt : ((p.val % Np : ℕ) : ℝ) / (Np : ℝ) < ((q.val % Np : ℕ) : ℝ) / (Np : ℝ) :=
        div_lt_div_of_pos_right (Nat.cast_lt.mpr hr_lt) hNp_pos
      nlinarith
    · have hb_le_a := hbreak.monotone (by simp [Fin.le_def]; omega :
        (⟨p.val / Np + 1, by omega⟩ : Fin (M + 3)) ≤ ⟨q.val / Np, by omega⟩)
      have hrq_nn : (0 : ℝ) ≤ ((q.val % Np : ℕ) : ℝ) / (Np : ℝ) := by positivity
      nlinarith

end QuadratureAndSubgrid

/-! ### 2. Four-Step Discrete Well-Balanced Reconstruction -/

section DiscreteWBReconstruction

section Step1AndInterfaces

variable {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (dx : ℝ) (Q : ℤ → Quadrature.UnitRule (M + 1))
variable (Ustar0 : (ℤ → E) → ℤ → E) (odeApprox : ℝ → E → ℝ → E)

/-- Step 1 & 3 discrete fluctuation cell value on stencil cell `j` relative to the cell-`i`
discrete stationary approximation:
$V_j = U_j - \sum_{l=0}^M \alpha_l^j U^{*,i}_{h,j,l}$. -/
noncomputable def discreteStep1Fluct (Ubar : ℤ → E) (i j : ℤ) : E :=
  Ubar j - cellQuadAvg (Q j)
    (fun l ↦ odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellQuadPoint dx (Q j) j l))

theorem discreteStep1Fluct_def (Ubar : ℤ → E) (i j : ℤ) :
    discreteStep1Fluct dx Q Ustar0 odeApprox Ubar i j = Ubar j - cellQuadAvg (Q j)
      (fun l ↦ odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellQuadPoint dx (Q j) j l)) := rfl

@[simp, grind =]
theorem discreteStep1Fluct_apply (Ubar : ℤ → E) (i j : ℤ) :
    discreteStep1Fluct dx Q Ustar0 odeApprox Ubar i j = Ubar j - cellQuadAvg (Q j)
      (fun l ↦ odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellQuadPoint dx (Q j) j l)) := rfl

/-- Fallback to standard reconstruction (`line 200`): when Step 1 returns `Ustar0 Ubar i = 0` and
the discrete ODE solver preserves `0`, the fluctuations reduce to `Ubar`. -/
theorem discreteStep1Fluct_eq_self_of_zero (Ubar : ℤ → E) (i : ℤ)
    (hU0 : Ustar0 Ubar i = 0) (hOde0 : ∀ x : ℝ, odeApprox (cellLeftEdge dx i) 0 x = 0) :
    discreteStep1Fluct dx Q Ustar0 odeApprox Ubar i = Ubar := by
  ext j; simp [discreteStep1Fluct_apply, hU0, hOde0]

section InterfacesAndQuad

variable (qOp : (ℤ → E) → ℤ → ℝ → E)

/-- Step 4 left interface value $U_{i-1/2}^+ = U^*_{i-1/2} + Q_i(x_{i-1/2}; \{V_j\})$. -/
noncomputable def discreteWBLeftInterface (Ubar : ℤ → E) (i : ℤ) : E :=
  Ustar0 Ubar i + qOp (discreteStep1Fluct dx Q Ustar0 odeApprox Ubar i) i (cellLeftEdge dx i)

theorem discreteWBLeftInterface_def (Ubar : ℤ → E) (i : ℤ) :
    discreteWBLeftInterface dx Q Ustar0 odeApprox qOp Ubar i =
      Ustar0 Ubar i + qOp (discreteStep1Fluct dx Q Ustar0 odeApprox Ubar i) i (cellLeftEdge dx i) :=
  rfl

@[simp, grind =]
theorem discreteWBLeftInterface_apply (Ubar : ℤ → E) (i : ℤ) :
    discreteWBLeftInterface dx Q Ustar0 odeApprox qOp Ubar i =
      Ustar0 Ubar i + qOp (discreteStep1Fluct dx Q Ustar0 odeApprox Ubar i) i (cellLeftEdge dx i) :=
  rfl

/-- Step 4 right interface value $U_{i+1/2}^- = U^*_{i+1/2} + Q_i(x_{i+1/2}; \{V_j\})$. -/
noncomputable def discreteWBRightInterface (Ubar : ℤ → E) (i : ℤ) : E :=
  odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellRightEdge dx i) +
    qOp (discreteStep1Fluct dx Q Ustar0 odeApprox Ubar i) i (cellRightEdge dx i)

theorem discreteWBRightInterface_def (Ubar : ℤ → E) (i : ℤ) :
    discreteWBRightInterface dx Q Ustar0 odeApprox qOp Ubar i =
      odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellRightEdge dx i) +
        qOp (discreteStep1Fluct dx Q Ustar0 odeApprox Ubar i) i (cellRightEdge dx i) := rfl

@[simp, grind =]
theorem discreteWBRightInterface_apply (Ubar : ℤ → E) (i : ℤ) :
    discreteWBRightInterface dx Q Ustar0 odeApprox qOp Ubar i =
      odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellRightEdge dx i) +
        qOp (discreteStep1Fluct dx Q Ustar0 odeApprox Ubar i) i (cellRightEdge dx i) := rfl

/-- Step 4 quadrature node value $P_l^i = U^{*,i}_{h,l} + Q_i(x_l^i; \{V_j\})$. -/
noncomputable def discreteWBQuadValue (Ubar : ℤ → E) (i : ℤ) (l : Fin (M + 1)) : E :=
  odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellQuadPoint dx (Q i) i l) +
    qOp (discreteStep1Fluct dx Q Ustar0 odeApprox Ubar i) i (cellQuadPoint dx (Q i) i l)

theorem discreteWBQuadValue_def (Ubar : ℤ → E) (i : ℤ) (l : Fin (M + 1)) :
    discreteWBQuadValue dx Q Ustar0 odeApprox qOp Ubar i l =
      odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellQuadPoint dx (Q i) i l) +
        qOp (discreteStep1Fluct dx Q Ustar0 odeApprox Ubar i) i (cellQuadPoint dx (Q i) i l) := rfl

@[simp, grind =]
theorem discreteWBQuadValue_apply (Ubar : ℤ → E) (i : ℤ) (l : Fin (M + 1)) :
    discreteWBQuadValue dx Q Ustar0 odeApprox qOp Ubar i l =
      odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellQuadPoint dx (Q i) i l) +
        qOp (discreteStep1Fluct dx Q Ustar0 odeApprox Ubar i) i (cellQuadPoint dx (Q i) i l) := rfl

/-- Fallback to standard reconstruction at the left cell interface when `Ustar0 Ubar i = 0` and
`odeApprox` preserves `0`. -/
theorem discreteWBLeftInterface_eq_of_zero (Ubar : ℤ → E) (i : ℤ) (hU0 : Ustar0 Ubar i = 0)
    (hOde0 : ∀ x : ℝ, odeApprox (cellLeftEdge dx i) 0 x = 0) :
    discreteWBLeftInterface dx Q Ustar0 odeApprox qOp Ubar i = qOp Ubar i (cellLeftEdge dx i) := by
  rw [discreteWBLeftInterface_apply,
    discreteStep1Fluct_eq_self_of_zero dx Q Ustar0 odeApprox Ubar i hU0 hOde0, hU0, zero_add]

/-- Fallback to standard reconstruction at the right cell interface when `Ustar0 Ubar i = 0` and
`odeApprox` preserves `0`. -/
theorem discreteWBRightInterface_eq_of_zero (Ubar : ℤ → E) (i : ℤ) (hU0 : Ustar0 Ubar i = 0)
    (hOde0 : ∀ x : ℝ, odeApprox (cellLeftEdge dx i) 0 x = 0) :
    discreteWBRightInterface dx Q Ustar0 odeApprox qOp Ubar i =
      qOp Ubar i (cellRightEdge dx i) := by
  rw [discreteWBRightInterface_apply,
    discreteStep1Fluct_eq_self_of_zero dx Q Ustar0 odeApprox Ubar i hU0 hOde0, hU0, hOde0, zero_add]

/-- Fallback to standard reconstruction at quadrature nodes when `Ustar0 Ubar i = 0` and
`odeApprox` preserves `0`. -/
theorem discreteWBQuadValue_eq_of_zero (Ubar : ℤ → E) (i : ℤ) (l : Fin (M + 1))
    (hU0 : Ustar0 Ubar i = 0) (hOde0 : ∀ x : ℝ, odeApprox (cellLeftEdge dx i) 0 x = 0) :
    discreteWBQuadValue dx Q Ustar0 odeApprox qOp Ubar i l =
      qOp Ubar i (cellQuadPoint dx (Q i) i l) := by
  rw [discreteWBQuadValue_apply,
    discreteStep1Fluct_eq_self_of_zero dx Q Ustar0 odeApprox Ubar i hU0 hOde0, hU0, hOde0, zero_add]

/-- Quadrature-average conservation of the 4-step discrete well-balanced reconstruction: if Step 1
matches `Ubar i` in quadrature average and `qOp` preserves quadrature cell averages, then
`discreteWBQuadValue` has quadrature cell average `Ubar i`. -/
theorem discreteWBQuadValue_quadAvg (Ubar : ℤ → E) (i : ℤ)
    (hStep1 : cellQuadAvg (Q i)
      (fun l ↦ odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellQuadPoint dx (Q i) i l)) =
      Ubar i)
    (hqCons : ∀ V : ℤ → E,
      cellQuadAvg (Q i) (fun l ↦ qOp V i (cellQuadPoint dx (Q i) i l)) = V i) :
    cellQuadAvg (Q i) (fun l ↦ discreteWBQuadValue dx Q Ustar0 odeApprox qOp Ubar i l) =
      Ubar i := by
  simp_rw [discreteWBQuadValue_apply]
  rw [cellQuadAvg_add, hStep1, hqCons, discreteStep1Fluct_apply, hStep1, sub_self, add_zero]

end InterfacesAndQuad

end Step1AndInterfaces

end DiscreteWBReconstruction

/-! ### 3. Discrete Semidiscrete Scheme and Well-Balancedness (Theorem 1) -/

section DiscreteBalancedScheme

variable {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

section DiscreteRHSDef

variable (dx : ℝ) (f S : E → E) (H' : ℝ → ℝ) (numFlux : E → E → E)
variable (Q : ℤ → Quadrature.UnitRule (M + 1)) (Ustar0 : (ℤ → E) → ℤ → E)
variable (odeApprox : ℝ → E → ℝ → E) (qOp : (ℤ → E) → ℤ → ℝ → E)

/-- Fully discrete quadrature-based flux-balanced semidiscrete finite-volume RHS:
$$-\frac{1}{\Delta x}\bigl((F_{i+1/2} - f(U^*_{i+1/2})) - (F_{i-1/2} - f(U^*_{i-1/2}))\bigr)
  + \sum_{l=0}^M \alpha_l^i \bigl(S(P_l^i) - S(U^{*,i}_{h,l})\bigr) H_x(x_l^i).$$ -/
noncomputable def discreteBalancedFVRHS (Ubar : ℤ → E) (i : ℤ) : E :=
  -(dx⁻¹ • ((numFlux (discreteWBRightInterface dx Q Ustar0 odeApprox qOp Ubar i)
        (discreteWBLeftInterface dx Q Ustar0 odeApprox qOp Ubar (i + 1)) -
        f (odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellRightEdge dx i))) -
      (numFlux (discreteWBRightInterface dx Q Ustar0 odeApprox qOp Ubar (i - 1))
        (discreteWBLeftInterface dx Q Ustar0 odeApprox qOp Ubar i) - f (Ustar0 Ubar i)))) +
    ∑ l : Fin (M + 1), (Q i).weights l • (H' (cellQuadPoint dx (Q i) i l) •
      (S (discreteWBQuadValue dx Q Ustar0 odeApprox qOp Ubar i l) -
        S (odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellQuadPoint dx (Q i) i l))))

theorem discreteBalancedFVRHS_def (Ubar : ℤ → E) (i : ℤ) :
    discreteBalancedFVRHS dx f S H' numFlux Q Ustar0 odeApprox qOp Ubar i =
      -(dx⁻¹ • ((numFlux (discreteWBRightInterface dx Q Ustar0 odeApprox qOp Ubar i)
            (discreteWBLeftInterface dx Q Ustar0 odeApprox qOp Ubar (i + 1)) -
            f (odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellRightEdge dx i))) -
          (numFlux (discreteWBRightInterface dx Q Ustar0 odeApprox qOp Ubar (i - 1))
            (discreteWBLeftInterface dx Q Ustar0 odeApprox qOp Ubar i) - f (Ustar0 Ubar i)))) +
        ∑ l : Fin (M + 1), (Q i).weights l • (H' (cellQuadPoint dx (Q i) i l) •
          (S (discreteWBQuadValue dx Q Ustar0 odeApprox qOp Ubar i l) -
            S (odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellQuadPoint dx (Q i) i l)))) := rfl

/-- Well-balancedness predicate for the discrete semidiscrete scheme `discreteBalancedFVRHS`:
`Ubar` is an equilibrium of `discreteBalancedFVRHS` at every cell `i : ℤ`. -/
def IsWellBalancedDiscreteFor (Ubar : ℤ → E) : Prop :=
  ∀ i : ℤ, discreteBalancedFVRHS dx f S H' numFlux Q Ustar0 odeApprox qOp Ubar i = 0

theorem isWellBalancedDiscreteFor_def (Ubar : ℤ → E) :
    IsWellBalancedDiscreteFor dx f S H' numFlux Q Ustar0 odeApprox qOp Ubar ↔
      ∀ i : ℤ, discreteBalancedFVRHS dx f S H' numFlux Q Ustar0 odeApprox qOp Ubar i = 0 := Iff.rfl

@[simp, grind =]
theorem isWellBalancedDiscreteFor_iff (Ubar : ℤ → E) :
    IsWellBalancedDiscreteFor dx f S H' numFlux Q Ustar0 odeApprox qOp Ubar ↔
      ∀ i : ℤ, discreteBalancedFVRHS dx f S H' numFlux Q Ustar0 odeApprox qOp Ubar i = 0 := Iff.rfl

end DiscreteRHSDef

private lemma leftEdge_mem_Icc_of_nonneg {dx : ℝ} (hdx : 0 ≤ dx) (i : ℤ) :
    cellLeftEdge dx i ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) :=
  ⟨le_rfl, by linarith [cellRightEdge_sub_cellLeftEdge dx i]⟩

private lemma rightEdge_mem_Icc_of_nonneg {dx : ℝ} (hdx : 0 ≤ dx) (i : ℤ) :
    cellRightEdge dx i ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) :=
  ⟨by linarith [cellRightEdge_sub_cellLeftEdge dx i], le_rfl⟩

/-- Vanishing of the discrete Step-1 fluctuations on any stationary discrete node-value sequence
whose cellwise ODE approximations agree across stencil cells. -/
theorem discreteStep1Fluct_eq_zero_of_stationaryApprox (dx : ℝ)
    (Q : ℤ → Quadrature.UnitRule (M + 1)) (Ustar0 : (ℤ → E) → ℤ → E)
    (odeApprox : ℝ → E → ℝ → E) (u_h : ℤ → E)
    (hStep1 : ∀ i : ℤ, Ustar0 (fun j ↦ cellQuadAvg (Q j)
      (fun l ↦ odeApprox (cellLeftEdge dx j) (u_h j) (cellQuadPoint dx (Q j) j l))) i = u_h i)
    (hCons : ∀ i j : ℤ, ∀ x : ℝ,
      odeApprox (cellLeftEdge dx i) (u_h i) x = odeApprox (cellLeftEdge dx j) (u_h j) x)
    (i : ℤ) :
    discreteStep1Fluct dx Q Ustar0 odeApprox (fun j ↦ cellQuadAvg (Q j)
      (fun l ↦ odeApprox (cellLeftEdge dx j) (u_h j) (cellQuadPoint dx (Q j) j l))) i = 0 := by
  ext j; rw [discreteStep1Fluct_apply, hStep1 i]
  rw [show (fun l ↦ odeApprox (cellLeftEdge dx i) (u_h i) (cellQuadPoint dx (Q j) j l)) =
      fun l ↦ odeApprox (cellLeftEdge dx j) (u_h j) (cellQuadPoint dx (Q j) j l) from
      funext fun l ↦ hCons i j _, sub_self, Pi.zero_apply]

/-- The discrete well-balanced scheme `discreteBalancedFVRHS` is exactly well-balanced for any
stationary discrete node-value sequence generated from interface states `u_h : ℤ → E` by
`odeApprox` and averaged by `cellQuadAvg`, provided `numFlux` is consistent with `f`, `qOp`
vanishes on the zero sequence on every cell, Step 1 recovers `u_h`, `odeApprox` preserves initial
data at cell left edges, and `odeApprox` is consistent across stencil cells. -/
theorem isWellBalancedDiscreteFor_of_stationaryApprox {dx : ℝ} (hdx : 0 ≤ dx)
    {f S : E → E} {H' : ℝ → ℝ} {numFlux : E → E → E}
    {Q : ℤ → Quadrature.UnitRule (M + 1)} (hQ_mem : ∀ i, (Q i).IsInUnitInterval)
    (Ustar0 : (ℤ → E) → ℤ → E) (odeApprox : ℝ → E → ℝ → E) (qOp : (ℤ → E) → ℤ → ℝ → E)
    (u_h : ℤ → E) (hF : IsConsistentNumFlux f numFlux)
    (hqOp : ∀ i : ℤ, ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i), qOp 0 i x = 0)
    (hStep1 : ∀ i : ℤ, Ustar0 (fun j ↦ cellQuadAvg (Q j)
      (fun l ↦ odeApprox (cellLeftEdge dx j) (u_h j) (cellQuadPoint dx (Q j) j l))) i = u_h i)
    (hInit : ∀ i : ℤ, odeApprox (cellLeftEdge dx i) (u_h i) (cellLeftEdge dx i) = u_h i)
    (hCons : ∀ i j : ℤ, ∀ x : ℝ,
      odeApprox (cellLeftEdge dx i) (u_h i) x = odeApprox (cellLeftEdge dx j) (u_h j) x) :
    IsWellBalancedDiscreteFor dx f S H' numFlux Q Ustar0 odeApprox qOp (fun j ↦ cellQuadAvg (Q j)
      (fun l ↦ odeApprox (cellLeftEdge dx j) (u_h j) (cellQuadPoint dx (Q j) j l))) := by
  let U_h : ℤ → E := fun j ↦ cellQuadAvg (Q j)
    (fun l ↦ odeApprox (cellLeftEdge dx j) (u_h j) (cellQuadPoint dx (Q j) j l))
  have hfluct :=
    discreteStep1Fluct_eq_zero_of_stationaryApprox dx Q Ustar0 odeApprox u_h hStep1 hCons
  have hleft : ∀ k : ℤ,
      discreteWBLeftInterface dx Q Ustar0 odeApprox qOp U_h k = u_h k := fun k ↦ by
    rw [discreteWBLeftInterface_apply, hfluct k, hqOp k _ (leftEdge_mem_Icc_of_nonneg hdx k),
      add_zero, hStep1 k]
  have hright : ∀ k : ℤ,
      discreteWBRightInterface dx Q Ustar0 odeApprox qOp U_h k = u_h (k + 1) := fun k ↦ by
    rw [discreteWBRightInterface_apply, hfluct k, hqOp k _ (rightEdge_mem_Icc_of_nonneg hdx k),
      add_zero, hStep1 k, cellRightEdge_eq_succ_cellLeftEdge, hCons k (k + 1), hInit (k + 1)]
  intro i
  have hquad : ∀ l : Fin (M + 1), discreteWBQuadValue dx Q Ustar0 odeApprox qOp U_h i l =
      odeApprox (cellLeftEdge dx i) (Ustar0 U_h i) (cellQuadPoint dx (Q i) i l) := fun l ↦ by
    rw [discreteWBQuadValue_apply, hfluct i, hqOp i _ (cellQuadPoint_mem_Icc hdx (hQ_mem i) i l),
      add_zero]
  have huRStar : odeApprox (cellLeftEdge dx i) (Ustar0 U_h i) (cellRightEdge dx i) = u_h (i + 1) :=
    by rw [hStep1 i, cellRightEdge_eq_succ_cellLeftEdge, hCons i (i + 1), hInit (i + 1)]
  rw [discreteBalancedFVRHS_def, hright i, hleft (i + 1), hright (i - 1), hleft i,
    show i - 1 + 1 = i by ring, huRStar, hStep1 i, hF (u_h (i + 1)), hF (u_h i), sub_self,
    sub_self, sub_self, smul_zero, neg_zero, zero_add]
  exact Finset.sum_eq_zero fun l _ ↦ by rw [hquad l, hStep1 i, sub_self, smul_zero, smul_zero]

/-- Groupoid/cocycle corollary for discrete well-balancedness: if `odeApprox` satisfies the cocycle
property `odeApprox x₁ (odeApprox x₀ u x₁) x₂ = odeApprox x₀ u x₂` and initial identity
`odeApprox x₀ u x₀ = u`, then propagating a reference interface state `u₀` across cell edges
automatically satisfies stencil consistency and yields exact discrete well-balancedness. -/
theorem isWellBalancedDiscreteFor_of_cocycle {dx : ℝ} (hdx : 0 ≤ dx)
    {f S : E → E} {H' : ℝ → ℝ} {numFlux : E → E → E}
    {Q : ℤ → Quadrature.UnitRule (M + 1)} (hQ_mem : ∀ i, (Q i).IsInUnitInterval)
    (Ustar0 : (ℤ → E) → ℤ → E) (odeApprox : ℝ → E → ℝ → E) (qOp : (ℤ → E) → ℤ → ℝ → E) (u₀ : E)
    (hF : IsConsistentNumFlux f numFlux)
    (hqOp : ∀ i : ℤ, ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i), qOp 0 i x = 0)
    (hCocycle : ∀ x₀ x₁ x₂ : ℝ, ∀ u : E,
      odeApprox x₁ (odeApprox x₀ u x₁) x₂ = odeApprox x₀ u x₂)
    (hId : ∀ x₀ : ℝ, ∀ u : E, odeApprox x₀ u x₀ = u)
    (hStep1 : ∀ i : ℤ, Ustar0 (fun j ↦ cellQuadAvg (Q j)
      (fun l ↦ odeApprox (cellLeftEdge dx j)
        (odeApprox (cellLeftEdge dx 0) u₀ (cellLeftEdge dx j))
        (cellQuadPoint dx (Q j) j l))) i =
      odeApprox (cellLeftEdge dx 0) u₀ (cellLeftEdge dx i)) :
    IsWellBalancedDiscreteFor dx f S H' numFlux Q Ustar0 odeApprox qOp
      (fun j ↦ cellQuadAvg (Q j) (fun l ↦ odeApprox (cellLeftEdge dx j)
        (odeApprox (cellLeftEdge dx 0) u₀ (cellLeftEdge dx j))
        (cellQuadPoint dx (Q j) j l))) :=
  isWellBalancedDiscreteFor_of_stationaryApprox hdx hQ_mem Ustar0 odeApprox qOp
    (fun j ↦ odeApprox (cellLeftEdge dx 0) u₀ (cellLeftEdge dx j)) hF hqOp hStep1
    (fun _ ↦ hId _ _) (fun _ _ _ ↦ by rw [hCocycle, hCocycle])

end DiscreteBalancedScheme

/-! ### 4. First- and Second-Order Midpoint and MUSCL Reductions (Section 4.1) -/

section MidpointAndMUSCL

/-- The unique quadrature point of `Quadrature.gaussLegendreUnitRule 0` on cell `i` is the cell
center `cellCenter dx i`. -/
@[grind =]
theorem cellQuadPoint_gaussLegendreUnitRule_zero (dx : ℝ) (i : ℤ) :
    cellQuadPoint dx (Quadrature.gaussLegendreUnitRule 0) i 0 = cellCenter dx i := by
  rw [cellQuadPoint_apply, Quadrature.gaussLegendreUnitRule_nodes,
    Quadrature.gaussLegendreUnitNodes_zero_zero, cellLeftEdge_def, cellCenter_def]; ring

/-- The 1-point Gauss–Legendre (midpoint) rule evaluates `cellQuadAvg` as `u 0`. -/
@[grind =]
theorem cellQuadAvg_gaussLegendreUnitRule_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : Fin 1 → E) : cellQuadAvg (Quadrature.gaussLegendreUnitRule 0) u = u 0 := by
  rw [cellQuadAvg_apply, Fin.sum_univ_one, Quadrature.gaussLegendreUnitRule_zero_weights_zero,
    one_smul]

/-- Step-1 midpoint equivalence: under the 1-point Gauss–Legendre midpoint rule, matching the
discrete cell average reduces to `u = Ubar i`. -/
theorem cellQuadAvg_gaussLegendreUnitRule_zero_eq_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : E) (Ubar : ℤ → E) (i : ℤ) :
    cellQuadAvg (Quadrature.gaussLegendreUnitRule 0) (fun _ : Fin 1 ↦ u) = Ubar i ↔ u = Ubar i := by
  rw [cellQuadAvg_gaussLegendreUnitRule_zero]

/-- Midpoint Step-1 equivalence for an arbitrary discrete ODE propagator `odeApprox`:
`cellQuadAvg (gaussLegendreUnitRule 0) (...) = Ubar i` iff
`odeApprox (cellLeftEdge dx i) u₀ (cellCenter dx i) = Ubar i`. -/
theorem step1_midpoint_eq_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (dx : ℝ) (odeApprox : ℝ → E → ℝ → E) (u₀ : E) (Ubar : ℤ → E) (i : ℤ) :
    cellQuadAvg (Quadrature.gaussLegendreUnitRule 0) (fun l ↦ odeApprox (cellLeftEdge dx i) u₀
      (cellQuadPoint dx (Quadrature.gaussLegendreUnitRule 0) i l)) = Ubar i ↔
      odeApprox (cellLeftEdge dx i) u₀ (cellCenter dx i) = Ubar i := by
  rw [cellQuadAvg_gaussLegendreUnitRule_zero, cellQuadPoint_gaussLegendreUnitRule_zero]

/-- Solving the cell-centered Cauchy problem backwards from `(cellCenter dx i, Ubar i)` to
`cellLeftEdge dx i` yields an explicit solution of the midpoint Step-1 problem whenever
`odeApprox` satisfies the cocycle and identity laws. -/
theorem step1_midpoint_of_cauchy {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (dx : ℝ) (odeApprox : ℝ → E → ℝ → E) (Ustar0 : (ℤ → E) → ℤ → E) (Ubar : ℤ → E) (i : ℤ)
    (hCocycle : ∀ x₀ x₁ x₂ : ℝ, ∀ u : E,
      odeApprox x₁ (odeApprox x₀ u x₁) x₂ = odeApprox x₀ u x₂)
    (hId : ∀ x₀ : ℝ, ∀ u : E, odeApprox x₀ u x₀ = u)
    (hCauchy : Ustar0 Ubar i = odeApprox (cellCenter dx i) (Ubar i) (cellLeftEdge dx i)) :
    odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellCenter dx i) = Ubar i ∧
      cellQuadAvg (Quadrature.gaussLegendreUnitRule 0) (fun l ↦ odeApprox (cellLeftEdge dx i)
        (Ustar0 Ubar i) (cellQuadPoint dx (Quadrature.gaussLegendreUnitRule 0) i l)) = Ubar i := by
  have hmid : odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellCenter dx i) = Ubar i := by
    rw [hCauchy, hCocycle, hId]
  exact ⟨hmid, (step1_midpoint_eq_iff dx odeApprox (Ustar0 Ubar i) Ubar i).mpr hmid⟩

/-- Source-free first/second-order discrete semidiscrete RHS:
$$-\frac{1}{\Delta x}\bigl((F_{i+1/2} - f(U^*_{i+1/2})) - (F_{i-1/2} - f(U^*_{i-1/2}))\bigr).$$ -/
noncomputable def discreteFirstOrderFVRHS {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (f : E → E) (numFlux : E → E → E) (Q : ℤ → Quadrature.UnitRule (M + 1))
    (Ustar0 : (ℤ → E) → ℤ → E) (odeApprox : ℝ → E → ℝ → E) (qOp : (ℤ → E) → ℤ → ℝ → E)
    (Ubar : ℤ → E) (i : ℤ) : E :=
  -(dx⁻¹ • ((numFlux (discreteWBRightInterface dx Q Ustar0 odeApprox qOp Ubar i)
        (discreteWBLeftInterface dx Q Ustar0 odeApprox qOp Ubar (i + 1)) -
        f (odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellRightEdge dx i))) -
      (numFlux (discreteWBRightInterface dx Q Ustar0 odeApprox qOp Ubar (i - 1))
        (discreteWBLeftInterface dx Q Ustar0 odeApprox qOp Ubar i) - f (Ustar0 Ubar i))))

theorem discreteFirstOrderFVRHS_def {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (f : E → E) (numFlux : E → E → E) (Q : ℤ → Quadrature.UnitRule (M + 1))
    (Ustar0 : (ℤ → E) → ℤ → E) (odeApprox : ℝ → E → ℝ → E) (qOp : (ℤ → E) → ℤ → ℝ → E)
    (Ubar : ℤ → E) (i : ℤ) :
    discreteFirstOrderFVRHS dx f numFlux Q Ustar0 odeApprox qOp Ubar i =
      -(dx⁻¹ • ((numFlux (discreteWBRightInterface dx Q Ustar0 odeApprox qOp Ubar i)
            (discreteWBLeftInterface dx Q Ustar0 odeApprox qOp Ubar (i + 1)) -
            f (odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellRightEdge dx i))) -
          (numFlux (discreteWBRightInterface dx Q Ustar0 odeApprox qOp Ubar (i - 1))
            (discreteWBLeftInterface dx Q Ustar0 odeApprox qOp Ubar i) - f (Ustar0 Ubar i)))) := rfl

/-- First-order reduction (`lines 762–771`): with zero fluctuation reconstruction `qOp = 0`,
`discreteBalancedFVRHS` reduces identically to `discreteFirstOrderFVRHS`. -/
theorem discreteBalancedFVRHS_firstOrder_eq {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (f S : E → E) (H' : ℝ → ℝ) (numFlux : E → E → E)
    (Q : ℤ → Quadrature.UnitRule (M + 1)) (Ustar0 : (ℤ → E) → ℤ → E)
    (odeApprox : ℝ → E → ℝ → E) (Ubar : ℤ → E) (i : ℤ) :
    discreteBalancedFVRHS dx f S H' numFlux Q Ustar0 odeApprox (fun _ _ _ ↦ 0) Ubar i =
      discreteFirstOrderFVRHS dx f numFlux Q Ustar0 odeApprox (fun _ _ _ ↦ 0) Ubar i := by
  rw [discreteBalancedFVRHS_def, discreteFirstOrderFVRHS_def]
  have hsum0 : ∑ l : Fin (M + 1), (Q i).weights l • (H' (cellQuadPoint dx (Q i) i l) •
      (S (discreteWBQuadValue dx Q Ustar0 odeApprox (fun _ _ _ ↦ 0) Ubar i l) -
        S (odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellQuadPoint dx (Q i) i l)))) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [discreteWBQuadValue_apply]
  rw [hsum0, add_zero]

/-- First-order midpoint Step-4 values (`lines 764–766`). -/
theorem discreteWB_firstOrder_midpoint_values {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (Ustar0 : (ℤ → E) → ℤ → E) (odeApprox : ℝ → E → ℝ → E) (Ubar : ℤ → E) (i : ℤ)
    (hMid : odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellCenter dx i) = Ubar i) :
    discreteWBLeftInterface dx (fun _ ↦ Quadrature.gaussLegendreUnitRule 0) Ustar0 odeApprox
        (fun _ _ _ ↦ 0) Ubar i = Ustar0 Ubar i ∧
      discreteWBRightInterface dx (fun _ ↦ Quadrature.gaussLegendreUnitRule 0) Ustar0 odeApprox
        (fun _ _ _ ↦ 0) Ubar i =
        odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellRightEdge dx i) ∧
      discreteWBQuadValue dx (fun _ ↦ Quadrature.gaussLegendreUnitRule 0) Ustar0 odeApprox
        (fun _ _ _ ↦ 0) Ubar i 0 = Ubar i :=
  ⟨by simp [discreteWBLeftInterface_apply], by simp [discreteWBRightInterface_apply],
    by rw [discreteWBQuadValue_apply, cellQuadPoint_gaussLegendreUnitRule_zero, hMid, add_zero]⟩

/-- Componentwise second-order MUSCL reconstruction operator on `EuclideanSpace ℝ (Fin N)`
built from `minmodSlope` (`SlopeLimiter.lean`). -/
noncomputable def musclRecon {N : ℕ} (dx : ℝ) (V : ℤ → EuclideanSpace ℝ (Fin N))
    (i : ℤ) (x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun k : Fin N ↦
    V i k + minmodSlope dx (V (i - 1) k) (V i k) (V (i + 1) k) * (x - cellCenter dx i))

theorem musclRecon_def {N : ℕ} (dx : ℝ) (V : ℤ → EuclideanSpace ℝ (Fin N)) (i : ℤ) (x : ℝ) :
    musclRecon dx V i x = WithLp.toLp 2 (fun k : Fin N ↦
      V i k + minmodSlope dx (V (i - 1) k) (V i k) (V (i + 1) k) * (x - cellCenter dx i)) := rfl

@[simp, grind =]
theorem musclRecon_apply {N : ℕ} (dx : ℝ) (V : ℤ → EuclideanSpace ℝ (Fin N))
    (i : ℤ) (x : ℝ) (k : Fin N) :
    musclRecon dx V i x k =
      V i k + minmodSlope dx (V (i - 1) k) (V i k) (V (i + 1) k) * (x - cellCenter dx i) := rfl

/-- `musclRecon` vanishes identically on the zero sequence. -/
@[simp, grind =]
theorem musclRecon_zero {N : ℕ} (dx : ℝ) (i : ℤ) (x : ℝ) :
    musclRecon dx (0 : ℤ → EuclideanSpace ℝ (Fin N)) i x = 0 := by ext k; simp [musclRecon_apply]

/-- At the cell center `cellCenter dx i`, `musclRecon dx V i` evaluates to `V i` for any `dx`
and any `V`. -/
@[simp, grind =]
theorem musclRecon_cellCenter {N : ℕ} (dx : ℝ) (V : ℤ → EuclideanSpace ℝ (Fin N)) (i : ℤ) :
    musclRecon dx V i (cellCenter dx i) = V i := by ext k; simp [musclRecon_apply]

/-- At the left cell interface `cellLeftEdge dx i` (`0 < dx`), `musclRecon` agrees componentwise
with `musclLeftPlus`. -/
theorem musclRecon_cellLeftEdge {N : ℕ} {dx : ℝ} (hdx : 0 < dx)
    (V : ℤ → EuclideanSpace ℝ (Fin N)) (i : ℤ) (k : Fin N) :
    musclRecon dx V i (cellLeftEdge dx i) k =
      musclLeftPlus (V (i - 1) k) (V i k) (V (i + 1) k) := by
  rw [musclRecon_apply, musclLeftPlus_eq_of_minmodSlope hdx,
    show cellLeftEdge dx i - cellCenter dx i = -(dx / 2) by
      rw [cellLeftEdge_def, cellCenter_def]; ring]
  ring

/-- At the right cell interface `cellRightEdge dx i` (`0 < dx`), `musclRecon` agrees componentwise
with `musclRightMinus`. -/
theorem musclRecon_cellRightEdge {N : ℕ} {dx : ℝ} (hdx : 0 < dx)
    (V : ℤ → EuclideanSpace ℝ (Fin N)) (i : ℤ) (k : Fin N) :
    musclRecon dx V i (cellRightEdge dx i) k =
      musclRightMinus (V (i - 1) k) (V i k) (V (i + 1) k) := by
  rw [musclRecon_apply, musclRightMinus_eq_of_minmodSlope hdx,
    show cellRightEdge dx i - cellCenter dx i = dx / 2 by
      rw [cellRightEdge_def, cellCenter_def]; ring]
  ring

/-- **Second-order MUSCL reduction (`line 773`)**: for ANY cell-average sequence
`Ubar : ℤ → EuclideanSpace ℝ (Fin N)` (not necessarily stationary), if Step 1 holds at the midpoint
of cell `i` (`odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellCenter dx i) = Ubar i`), then:
1. the central fluctuation vanishes: `V_i = 0`,
2. the reconstructed midpoint state is `P_0^i = Ubar i`, and
3. the discrete source term vanishes identically, so `discreteBalancedFVRHS` reduces to
   `discreteFirstOrderFVRHS`. -/
theorem discreteBalancedFVRHS_muscl_midpoint_eq {N : ℕ}
    (dx : ℝ) (f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (H' : ℝ → ℝ)
    (numFlux : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Ustar0 : (ℤ → EuclideanSpace ℝ (Fin N)) → ℤ → EuclideanSpace ℝ (Fin N))
    (odeApprox : ℝ → EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N))
    (Ubar : ℤ → EuclideanSpace ℝ (Fin N)) (i : ℤ)
    (hMid : odeApprox (cellLeftEdge dx i) (Ustar0 Ubar i) (cellCenter dx i) = Ubar i) :
    discreteStep1Fluct dx (fun _ ↦ Quadrature.gaussLegendreUnitRule 0) Ustar0 odeApprox Ubar i i =
        0 ∧
      discreteWBQuadValue dx (fun _ ↦ Quadrature.gaussLegendreUnitRule 0) Ustar0 odeApprox
        (musclRecon dx) Ubar i 0 = Ubar i ∧
      discreteBalancedFVRHS dx f S H' numFlux (fun _ ↦ Quadrature.gaussLegendreUnitRule 0)
        Ustar0 odeApprox (musclRecon dx) Ubar i =
        discreteFirstOrderFVRHS dx f numFlux (fun _ ↦ Quadrature.gaussLegendreUnitRule 0)
          Ustar0 odeApprox (musclRecon dx) Ubar i := by
  have hVi : discreteStep1Fluct dx (fun _ ↦ Quadrature.gaussLegendreUnitRule 0) Ustar0 odeApprox
      Ubar i i = 0 := by
    rw [discreteStep1Fluct_apply, cellQuadAvg_gaussLegendreUnitRule_zero,
      cellQuadPoint_gaussLegendreUnitRule_zero, hMid, sub_self]
  have hP0 : discreteWBQuadValue dx (fun _ ↦ Quadrature.gaussLegendreUnitRule 0) Ustar0 odeApprox
      (musclRecon dx) Ubar i 0 = Ubar i := by
    rw [discreteWBQuadValue_apply, cellQuadPoint_gaussLegendreUnitRule_zero, hMid,
      musclRecon_cellCenter, hVi, add_zero]
  refine ⟨hVi, hP0, ?_⟩
  rw [discreteBalancedFVRHS_def, discreteFirstOrderFVRHS_def, Fin.sum_univ_one,
    cellQuadPoint_gaussLegendreUnitRule_zero, hMid, hP0, sub_self, smul_zero, smul_zero, add_zero]

end MidpointAndMUSCL

/-! ### 5. Section 5 Numerical Ingredients (`lines 1076–1128`) -/

section Section5Ingredients

/-- Specialization of the cell quadrature error bound to the 2-point Gauss–Legendre rule
`Quadrature.gaussLegendreUnitRule 1` (exact of degree `3`, `weightNorm = 1`), yielding
`O(dx^4) + ε` accuracy (`line 1082`). -/
theorem norm_cellAverageInt_sub_cellQuadAvg_gaussLegendreOne_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {dx B ε : ℝ} (hdx : 0 < dx) {u : ℝ → E} (i : ℤ)
    (hu_cd : ContDiffOn ℝ 4 u (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i)))
    (hB : ∀ s ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i),
      ‖iteratedDerivWithin 4 u (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i)) s‖ ≤ B)
    {u_h : Fin 2 → E} (hu_h : ∀ l : Fin 2,
      ‖u_h l - u (cellQuadPoint dx (Quadrature.gaussLegendreUnitRule 1) i l)‖ ≤ ε) :
    ‖cellAverageInt dx u i - cellQuadAvg (Quadrature.gaussLegendreUnitRule 1) u_h‖ ≤
      B / 12 * dx ^ 4 + ε := by
  have h := norm_cellAverageInt_sub_cellQuadAvg_le (d := 3)
    (Quadrature.isInUnitInterval_gaussLegendreUnitRule 1)
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule 1) hdx i hu_cd hB hu_h
  rw [Quadrature.weightNorm_gaussLegendreUnitRule 1] at h
  norm_num at h; exact h.trans_eq (by ring)

/-- Strict monotonicity of `cellSubgridPoint` specialized to `Quadrature.gaussLegendreUnitRule 1`
(which has `3 * Np + 1` points on `[x_{i-1/2}, x_{i+1/2}]`, `lines 1085–1088`). -/
theorem strictMono_cellSubgridPoint_gaussLegendreOne {dx : ℝ} (hdx : 0 < dx)
    {Np : ℕ} (hNp : 0 < Np) (i : ℤ) :
    StrictMono (cellSubgridPoint dx (Quadrature.gaussLegendreUnitRule 1) Np i) :=
  strictMono_cellSubgridPoint hdx (Quadrature.strictMono_gaussLegendreUnitNodes 1)
    (Quadrature.gaussLegendreUnitNodes_mem_Ioo 1) hNp i

/-- Third-order CWENO fluctuation reconstruction operator on cell `i` (`line 1095`), built from
`cwenoRecon` (`WENO.lean`) using a quadratic central polynomial and two linear one-sided stencils.
-/
noncomputable def cwenoCellRecon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε dx : ℝ) (V : ℤ → E) (i : ℤ) (x : ℝ) : E :=
  let ξ := (x - cellCenter dx i) / dx
  let d1 := V (i + 1) - V (i - 1); let d2 := V (i - 1) - (2 : ℝ) • V i + V (i + 1)
  let pOpt := (V i - (1 / 24 : ℝ) • d2) + (ξ / 2) • d1 + (ξ ^ 2 / 2) • d2
  let si : Fin 3 → ℝ :=
    ![‖d1‖ ^ 2 / 4 + (13 / 3 : ℝ) * ‖d2‖ ^ 2, ‖V i - V (i - 1)‖ ^ 2, ‖V (i + 1) - V i‖ ^ 2]
  cwenoRecon ε (wenoZTau si) ![1 / 2, 1 / 4, 1 / 4] si pOpt
    ![V i + ξ • (V i - V (i - 1)), V i + ξ • (V (i + 1) - V i)]

theorem cwenoCellRecon_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε dx : ℝ) (V : ℤ → E) (i : ℤ) (x : ℝ) :
    cwenoCellRecon ε dx V i x =
      let ξ := (x - cellCenter dx i) / dx
      let d1 := V (i + 1) - V (i - 1); let d2 := V (i - 1) - (2 : ℝ) • V i + V (i + 1)
      let pOpt := (V i - (1 / 24 : ℝ) • d2) + (ξ / 2) • d1 + (ξ ^ 2 / 2) • d2
      let si : Fin 3 → ℝ :=
        ![‖d1‖ ^ 2 / 4 + (13 / 3 : ℝ) * ‖d2‖ ^ 2, ‖V i - V (i - 1)‖ ^ 2, ‖V (i + 1) - V i‖ ^ 2]
      cwenoRecon ε (wenoZTau si) ![1 / 2, 1 / 4, 1 / 4] si pOpt
        ![V i + ξ • (V i - V (i - 1)), V i + ξ • (V (i + 1) - V i)] := rfl

private lemma cwenoRecon_fun_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ε τ : ℝ) (lam si : Fin 3 → ℝ) (pOpt : Fin 2 → E) (pDir : Fin 2 → Fin 2 → E) (l : Fin 2) :
    cwenoRecon ε τ lam si pOpt pDir l = cwenoRecon ε τ lam si (pOpt l) (fun k ↦ pDir k l) := by
  rw [cwenoRecon_def, wenoZBlend_def, cwenoRecon_def, wenoZBlend_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.smul_apply]
  refine k.cases ?_ (fun j ↦ ?_)
  · simp [cwenoStencils_zero, cwenoCentral_def, Fin.sum_univ_two]
  · simp [cwenoStencils_succ]

/-- `cwenoCellRecon` vanishes identically on the zero sequence `V = 0`. -/
@[simp, grind =]
theorem cwenoCellRecon_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε dx : ℝ) (i : ℤ) (x : ℝ) : cwenoCellRecon ε dx (0 : ℤ → E) i x = 0 := by
  rw [cwenoCellRecon_def]; dsimp only
  simp only [Pi.zero_apply, sub_self, smul_zero, add_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero]
  have hsi : (![(0 : ℝ), 0, 0] : Fin 3 → ℝ) = fun _ ↦ 0 := by ext k; fin_cases k <;> rfl
  have hsum : ∑ k : Fin 3, (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) k = 1 := by
    simp [Fin.sum_univ_three]; norm_num
  rw [hsi, wenoZTau_const, cwenoRecon_eq_pOpt_of_tau_zero hsum (by norm_num)]

private lemma gaussLegendreOne_shifted_sum_moments {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) :
    let ξ := fun l : Fin 2 ↦
      (cellQuadPoint dx (Quadrature.gaussLegendreUnitRule 1) i l - cellCenter dx i) / dx
    ξ 0 + ξ 1 = 0 ∧ ξ 0 ^ 2 + ξ 1 ^ 2 = 1 / 6 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : (cellQuadPoint dx (Quadrature.gaussLegendreUnitRule 1) i 0 - cellCenter dx i) / dx =
      -1 / (2 * Real.sqrt 3) := by
    rw [cellQuadPoint_apply, Quadrature.gaussLegendreUnitRule_nodes,
      Quadrature.gaussLegendreUnitNodes_one_zero, cellLeftEdge_def, cellCenter_def]
    field_simp [hdx, hpos.ne']; ring
  have h1 : (cellQuadPoint dx (Quadrature.gaussLegendreUnitRule 1) i 1 - cellCenter dx i) / dx =
      1 / (2 * Real.sqrt 3) := by
    rw [cellQuadPoint_apply, Quadrature.gaussLegendreUnitRule_nodes,
      Quadrature.gaussLegendreUnitNodes_one_one, cellLeftEdge_def, cellCenter_def]
    field_simp [hdx, hpos.ne']; ring
  dsimp only; rw [h0, h1]; refine ⟨by ring, ?_⟩; field_simp [hpos.ne']; nlinarith [hsq]

/-- Exact cell-average conservation of `cwenoCellRecon` under the 2-point Gauss–Legendre rule
for any fluctuation profile `V : ℤ → E` (`dx ≠ 0`, `0 < ε`). -/
theorem cwenoCellRecon_quadAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε dx : ℝ} (hε : 0 < ε) (hdx : dx ≠ 0) (V : ℤ → E) (i : ℤ) :
    cellQuadAvg (Quadrature.gaussLegendreUnitRule 1)
      (fun l ↦ cwenoCellRecon ε dx V i
        (cellQuadPoint dx (Quadrature.gaussLegendreUnitRule 1) i l)) = V i := by
  let Q1 := Quadrature.gaussLegendreUnitRule 1
  let ξ : Fin 2 → ℝ := fun l ↦ (cellQuadPoint dx Q1 i l - cellCenter dx i) / dx
  let d1 := V (i + 1) - V (i - 1); let d2 := V (i - 1) - (2 : ℝ) • V i + V (i + 1)
  let pOpt : Fin 2 → E := fun l ↦ (V i - (1 / 24 : ℝ) • d2) + (ξ l / 2) • d1 + (ξ l ^ 2 / 2) • d2
  let pL : Fin 2 → E := fun l ↦ V i + ξ l • (V i - V (i - 1))
  let pR : Fin 2 → E := fun l ↦ V i + ξ l • (V (i + 1) - V i)
  let lam : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let si : Fin 3 → ℝ :=
    ![‖d1‖ ^ 2 / 4 + (13 / 3 : ℝ) * ‖d2‖ ^ 2, ‖V i - V (i - 1)‖ ^ 2, ‖V (i + 1) - V i‖ ^ 2]
  let L : (Fin 2 → E) →ₗ[ℝ] E :=
    { toFun := cellQuadAvg Q1, map_add' := cellQuadAvg_add Q1, map_smul' := cellQuadAvg_smul Q1 }
  have hfun : (fun l ↦ cwenoCellRecon ε dx V i (cellQuadPoint dx Q1 i l)) =
      cwenoRecon ε (wenoZTau si) lam si pOpt ![pL, pR] := by
    ext l; rw [cwenoRecon_fun_apply, cwenoCellRecon_def]
    rw [show (fun k : Fin 2 ↦ ![pL, pR] k l) = ![pL l, pR l] by ext k; fin_cases k <;> rfl]
  obtain ⟨hm1, hm2⟩ := gaussLegendreOne_shifted_sum_moments hdx i
  have hm1' : ξ 0 + ξ 1 = 0 := hm1; have hm2' : ξ 0 ^ 2 + ξ 1 ^ 2 = 1 / 6 := hm2
  have hw0 := Quadrature.gaussLegendreUnitRule_one_weights_zero
  have hw1 := Quadrature.gaussLegendreUnitRule_one_weights_one
  have hOpt : L pOpt = V i := by
    change cellQuadAvg Q1 pOpt = V i; rw [cellQuadAvg_apply, Fin.sum_univ_two, hw0, hw1]
    dsimp only [pOpt]
    have hsm1 : ((1 / 2 : ℝ) * (ξ 0 / 2)) • d1 + ((1 / 2 : ℝ) * (ξ 1 / 2)) • d1 = 0 := by
      rw [← add_smul, show (1 / 2 : ℝ) * (ξ 0 / 2) + (1 / 2 : ℝ) * (ξ 1 / 2) = 0 by linarith,
        zero_smul]
    have hsm2 : ((1 / 2 : ℝ) * (ξ 0 ^ 2 / 2)) • d2 + ((1 / 2 : ℝ) * (ξ 1 ^ 2 / 2)) • d2 =
        (1 / 24 : ℝ) • d2 := by
      rw [← add_smul, show (1 / 2 : ℝ) * (ξ 0 ^ 2 / 2) + (1 / 2 : ℝ) * (ξ 1 ^ 2 / 2) = 1 / 24 by
        linarith]
    simp only [smul_add, smul_sub, smul_smul]
    have hre : (1 / 2 : ℝ) • V i - ((1 / 2 : ℝ) * (1 / 24)) • d2 + ((1 / 2 : ℝ) * (ξ 0 / 2)) • d1 +
          ((1 / 2 : ℝ) * (ξ 0 ^ 2 / 2)) • d2 + ((1 / 2 : ℝ) • V i - ((1 / 2 : ℝ) * (1 / 24)) • d2 +
          ((1 / 2 : ℝ) * (ξ 1 / 2)) • d1 + ((1 / 2 : ℝ) * (ξ 1 ^ 2 / 2)) • d2) =
        ((1 / 2 : ℝ) • V i + (1 / 2 : ℝ) • V i) -
          (((1 / 2 : ℝ) * (1 / 24)) • d2 + ((1 / 2 : ℝ) * (1 / 24)) • d2) +
          (((1 / 2 : ℝ) * (ξ 0 / 2)) • d1 + ((1 / 2 : ℝ) * (ξ 1 / 2)) • d1) +
          (((1 / 2 : ℝ) * (ξ 0 ^ 2 / 2)) • d2 + ((1 / 2 : ℝ) * (ξ 1 ^ 2 / 2)) • d2) := by abel
    rw [hre, hsm1, hsm2]; module
  have hDir : ∀ k : Fin 2, L (![pL, pR] k) = V i := fun k ↦ by
    change cellQuadAvg Q1 (![pL, pR] k) = V i; rw [cellQuadAvg_apply, Fin.sum_univ_two, hw0, hw1]
    have hz : (1 / 2 : ℝ) * ξ 0 + (1 / 2 : ℝ) * ξ 1 = 0 := by linarith
    fin_cases k <;>
    · first | change (1 / 2 : ℝ) • pL 0 + (1 / 2 : ℝ) • pL 1 = V i
            | change (1 / 2 : ℝ) • pR 0 + (1 / 2 : ℝ) • pR 1 = V i
      dsimp only [pL, pR]; simp only [smul_add, smul_smul]
      rw [add_add_add_comm, ← add_smul, ← add_smul, hz, zero_smul, add_zero]; norm_num
  change L (fun l ↦ cwenoCellRecon ε dx V i (cellQuadPoint dx Q1 i l)) = V i; rw [hfun]
  exact cwenoRecon_map_linear L (fun k ↦ by fin_cases k <;> norm_num [lam])
    (by simp [lam, Fin.sum_univ_three]; norm_num) (by norm_num [lam]) (wenoZTau_nonneg si) hε
    (fun k ↦ by fin_cases k <;> dsimp [si] <;> positivity) hOpt hDir

/-- Advancing across a single subinterval `[a, b]` by `Np` uniform steps of `rk4Step`
(`RungeKuttaFour.lean`, `lines 1078, 1085–1088`). -/
noncomputable def rk4UniformSteps {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : ℝ → E → E) (a b : ℝ) (Np : ℕ) (y₀ : E) : E :=
  rk4Trajectory G ((b - a) / (Np : ℝ)) a y₀ Np

theorem rk4UniformSteps_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : ℝ → E → E) (a b : ℝ) (Np : ℕ) (y₀ : E) :
    rk4UniformSteps G a b Np y₀ = rk4Trajectory G ((b - a) / (Np : ℝ)) a y₀ Np := rfl

/-- Recursive RK4 rollout across the `M + 2` coarse cell intervals
`[cellMeshBreak k, cellMeshBreak (k + 1)]` on cell `i`, using `Np` uniform RK4 steps per
subinterval (`lines 1078, 1085–1088`). -/
noncomputable def rk4MeshBreakRollout {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : ℝ → E → E) (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1)) (Np : ℕ)
    (i : ℤ) (u₀ : E) : ℕ → E
  | 0 => u₀
  | k + 1 =>
    if hk : k < M + 2 then rk4UniformSteps G (cellMeshBreak dx Q i ⟨k, by omega⟩)
      (cellMeshBreak dx Q i ⟨k + 1, by omega⟩) Np (rk4MeshBreakRollout G dx Q Np i u₀ k)
    else rk4MeshBreakRollout G dx Q Np i u₀ k

/-- RK4 nodal approximations at the quadrature points `cellQuadPoint dx Q i l` on cell `i`. -/
noncomputable def rk4CellQuadValues {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : ℝ → E → E) (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1)) (Np : ℕ)
    (i : ℤ) (u₀ : E) (l : Fin (M + 1)) : E :=
  rk4MeshBreakRollout G dx Q Np i u₀ (l.val + 1)

/-- Equilibrium preservation for `rk4CellQuadValues`: if `u₀` is an equilibrium of `G`, then
every RK4 subgrid quadrature value equals `u₀`. -/
theorem rk4CellQuadValues_eq_self_of_equilibrium {E : Type*} [AddCommGroup E] [Module ℝ E]
    {G : ℝ → E → E} {u₀ : E} (hu₀ : ∀ t : ℝ, G t u₀ = 0)
    (dx : ℝ) {M : ℕ} (Q : Quadrature.UnitRule (M + 1)) (Np : ℕ) (i : ℤ) (l : Fin (M + 1)) :
    rk4CellQuadValues G dx Q Np i u₀ l = u₀ := by
  have hall : ∀ k : ℕ, rk4MeshBreakRollout G dx Q Np i u₀ k = u₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [rk4MeshBreakRollout]; split_ifs
      · rw [ih, rk4UniformSteps_def, rk4Trajectory_eq_self_of_equilibrium hu₀]
      · exact ih
  exact hall (l.val + 1)

/-- Closed-form Dahlquist evaluation of `rk4UniformSteps` on the linear autonomous ODE `u' = u`.
-/
theorem rk4UniformSteps_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (Np : ℕ) (y₀ : E) :
    rk4UniformSteps (fun _ z ↦ z) a b Np y₀ =
      (rk4StabilityPoly ((b - a) / (Np : ℝ))) ^ Np • y₀ := by
  simpa only [rk4UniformSteps_def, one_smul, mul_one] using
    rk4Trajectory_smul_autonomous (E := E) 1 ((b - a) / (Np : ℝ)) a y₀ Np

/-- Third-order TVD Runge–Kutta (`shuOsherRK3Tableau` / `shuOsherStages`, `line 1097`) one-step
time update for a semidiscrete spatial operator `L`. -/
noncomputable def discreteTVDRK3Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : (ℤ → E) → ℤ → E) (dt : ℝ) (Ubar : ℤ → E) : ℤ → E :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt Ubar 3

theorem discreteTVDRK3Step_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : (ℤ → E) → ℤ → E) (dt : ℝ) (Ubar : ℤ → E) :
    discreteTVDRK3Step L dt Ubar =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt Ubar 3 := rfl

/-- `discreteTVDRK3Step` coincides with the Butcher readout of `shuOsherRK3Tableau`. -/
theorem discreteTVDRK3Step_eq_stageOut {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : (ℤ → E) → ℤ → E) (dt : ℝ) (Ubar : ℤ → E) :
    discreteTVDRK3Step L dt Ubar = shuOsherRK3Tableau.stageOut L dt Ubar
      (fun s : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt Ubar s) :=
  shuOsherStages_three_eq_stageOut L dt Ubar

/-- Any discrete equilibrium of `discreteBalancedFVRHS` (`IsWellBalancedDiscreteFor`) is
preserved identically by the third-order TVD Runge–Kutta step `discreteTVDRK3Step`. -/
theorem discreteTVDRK3Step_eq_self_of_isWellBalancedDiscreteFor {M : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] {dx dt : ℝ} {f S : E → E} {H' : ℝ → ℝ}
    {numFlux : E → E → E} {Q : ℤ → Quadrature.UnitRule (M + 1)}
    {Ustar0 : (ℤ → E) → ℤ → E} {odeApprox : ℝ → E → ℝ → E} {qOp : (ℤ → E) → ℤ → ℝ → E}
    {U_h : ℤ → E}
    (hwb : IsWellBalancedDiscreteFor dx f S H' numFlux Q Ustar0 odeApprox qOp U_h) :
    discreteTVDRK3Step
      (discreteBalancedFVRHS dx f S H' numFlux Q Ustar0 odeApprox qOp) dt U_h = U_h := by
  let L := discreteBalancedFVRHS dx f S H' numFlux Q Ustar0 odeApprox qOp
  change discreteTVDRK3Step L dt U_h = U_h
  have hL0 : L U_h = 0 := funext hwb
  have hsol := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt U_h))
  have hY0 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U_h 0 = U_h :=
    shuOsherStages_zero _ _ L dt U_h
  have hY1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U_h 1 = U_h := by
    have h1 := (hsol 1).symm; rw [Fin.sum_univ_three] at h1
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_one_zero, shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
      shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2), hY0, hL0, zero_smul,
      smul_zero, add_zero] at h1; exact h1
  have hY2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U_h 2 = U_h := by
    have h2 := (hsol 2).symm; rw [Fin.sum_univ_three] at h2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), hY0, hY1, hL0, zero_smul, smul_zero,
      add_zero] at h2; exact h2
  rw [discreteTVDRK3Step_eq_stageOut, ButcherTableau.stageOut_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hY0, hY1, hY2, hL0,
    smul_zero, add_zero]

/-- Strong stability preservation for `discreteTVDRK3Step` under forward-Euler step stability. -/
theorem discreteTVDRK3Step_strong_stability {E : Type*} [AddCommGroup E] [Module ℝ E]
    {J : (ℤ → E) → ℝ} {L : (ℤ → E) → ℤ → E} {τ_FE dt : ℝ} (Ubar : ℤ → E)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : ℤ → E, J (forwardEulerStep L τ u) ≤ J u)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ τ_FE) :
    J (discreteTVDRK3Step L dt Ubar) ≤ J Ubar :=
  (shuOsherRK3_strong_stability Ubar hJ hFE hdt_nonneg hdt_le).2

end Section5Ingredients

/-! ### 6. Non-Vacuous Intended-Domain Instantiations of Theorem 1 -/

section NonVacuousWitnesses

/-- Global cocycle (groupoid) law for `ODE.nonautFlowGlobal` under global continuity and uniform
Lipschitz continuity of `F`. -/
theorem nonautFlowGlobal_cocycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {K : ℝ} (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ τ : ℝ, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    (x₀ x₁ x₂ : ℝ) (u : E) :
    ODE.nonautFlowGlobal F x₁ (ODE.nonautFlowGlobal F x₀ u x₁) x₂ =
      ODE.nonautFlowGlobal F x₀ u x₂ :=
  (ODE.eq_nonautFlowGlobal_of_hasDerivAt hF_cont hF_lip rfl
    (ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip x₀ u) x₂).symm

/-- Explicit stationary ODE field `balanceODEField witnessFlux witnessSource witnessH'` for the
2D witness balance law (`BalanceLaw.lean`). -/
noncomputable def witnessODEField (x : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  balanceODEField witnessFlux witnessSource witnessH' x U

theorem witnessODEField_def (x : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    witnessODEField x U = balanceODEField witnessFlux witnessSource witnessH' x U := rfl

/-- Closed-form evaluation `witnessODEField x U = (U₀, 2 U₁)`. -/
@[simp, grind =]
theorem witnessODEField_apply (x : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    witnessODEField x U = WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then U 0 else 2 * U 1) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
      (3 : ℝ) • (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)
  let Linv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
      (1 / 3 : ℝ) • (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)
  have hwf : witnessFlux = L := by
    ext v k; fin_cases k <;> simp [L, witnessFlux_apply_zero, witnessFlux_apply_one]
  have hfderiv : fderiv ℝ witnessFlux U = L := by rw [hwf]; exact L.hasFDerivAt.fderiv
  have hinv : L.inverse = Linv :=
    ContinuousLinearMap.inverse_eq (by ext v k; fin_cases k <;> simp [L, Linv])
      (by ext v k; fin_cases k <;> simp [L, Linv])
  rw [witnessODEField_def, balanceODEField_apply, hfderiv, hinv, witnessH'_apply, one_smul]
  ext k; fin_cases k <;> [simp [Linv, witnessSource_apply_zero];
    (simp [Linv, witnessSource_apply_one]; ring)]

private lemma continuous_uncurry_witnessODEField :
    Continuous (Function.uncurry witnessODEField) := by
  have hfun : Function.uncurry witnessODEField = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then p.2 0 else 2 * p.2 1) := by
    ext p k; simp [Function.uncurry]
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · exact (EuclideanSpace.proj 0).continuous.comp continuous_snd
  · exact continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp continuous_snd)

private lemma lipschitz_witnessODEField :
    ∀ τ : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖witnessODEField τ x - witnessODEField τ y‖ ≤ 2 * ‖x - y‖ := by
  intro τ x y
  have hsq : ‖witnessODEField τ x - witnessODEField τ y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.sub_apply, witnessODEField_apply, ↓reduceIte,
      one_ne_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  nlinarith [norm_nonneg (witnessODEField τ x - witnessODEField τ y), norm_nonneg (x - y)]

/-- Closed-form trajectory of `ODE.nonautFlowGlobal witnessODEField`:
`x ↦ (u₀ exp(x - x₀), u₁ exp(2(x - x₀)))`. -/
theorem witnessODEFlow_eq (x₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    ODE.nonautFlowGlobal witnessODEField x₀ u x =
      WithLp.toLp 2 (fun k : Fin 2 ↦
        if k = 0 then u 0 * Real.exp (x - x₀) else u 1 * Real.exp (2 * (x - x₀))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
    (u 0 * Real.exp (τ - x₀)) • e₀ + (u 1 * Real.exp (2 * (τ - x₀))) • e₁
  have hγ_eq : ∀ τ : ℝ, γ τ = WithLp.toLp 2 (fun k : Fin 2 ↦
      if k = 0 then u 0 * Real.exp (τ - x₀) else u 1 * Real.exp (2 * (τ - x₀))) := fun τ ↦ by
    ext k; fin_cases k <;> simp [γ, e₀, e₁]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (witnessODEField t (γ t)) t := fun t ↦ by
    have h0 : HasDerivAt (fun τ : ℝ ↦ u 0 * Real.exp (τ - x₀)) (u 0 * Real.exp (t - x₀)) t := by
      simpa using ((Real.hasDerivAt_exp (t - x₀)).comp t
        ((hasDerivAt_id t).sub_const x₀)).const_mul (u 0)
    have h1 : HasDerivAt (fun τ : ℝ ↦ u 1 * Real.exp (2 * (τ - x₀)))
        (2 * (u 1 * Real.exp (2 * (t - x₀)))) t := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * (τ - x₀)) 2 t := by
        simpa using ((hasDerivAt_id t).sub_const x₀).const_mul (2 : ℝ)
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((Real.hasDerivAt_exp (2 * (t - x₀))).comp t hlin).const_mul (u 1)
    refine ((h0.smul_const e₀).add (h1.smul_const e₁)).congr_deriv ?_
    ext k; fin_cases k <;> simp [γ, e₀, e₁]
  have hinit : γ x₀ = u := by rw [hγ_eq]; ext k; fin_cases k <;> simp
  rw [← ODE.eq_nonautFlowGlobal_of_hasDerivAt continuous_uncurry_witnessODEField
    lipschitz_witnessODEField hinit hγ_deriv x, hγ_eq]

/-- Exact discrete Step-1 left-edge selector for the 2D witness balance law paired with the
2-point Gauss–Legendre rule `Quadrature.gaussLegendreUnitRule 1`. -/
noncomputable def witnessDiscUstar0 (dx : ℝ) (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  let ξ := (Quadrature.gaussLegendreUnitRule 1).nodes
  WithLp.toLp 2 (fun k : Fin 2 ↦
    if k = 0 then Ubar i 0 / ((Real.exp (dx * ξ 0) + Real.exp (dx * ξ 1)) / 2)
    else Ubar i 1 / ((Real.exp (2 * dx * ξ 0) + Real.exp (2 * dx * ξ 1)) / 2))

private lemma witness_cellQuadAvg_flow (dx : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (j : ℤ) :
    cellQuadAvg (Quadrature.gaussLegendreUnitRule 1)
      (fun l ↦ ODE.nonautFlowGlobal witnessODEField (cellLeftEdge dx j) u
        (cellQuadPoint dx (Quadrature.gaussLegendreUnitRule 1) j l)) =
      let ξ := (Quadrature.gaussLegendreUnitRule 1).nodes
      WithLp.toLp 2 (fun k : Fin 2 ↦
        if k = 0 then ((Real.exp (dx * ξ 0) + Real.exp (dx * ξ 1)) / 2) * u 0
        else ((Real.exp (2 * dx * ξ 0) + Real.exp (2 * dx * ξ 1)) / 2) * u 1) := by
  rw [cellQuadAvg_apply, Fin.sum_univ_two, Quadrature.gaussLegendreUnitRule_one_weights_zero,
    Quadrature.gaussLegendreUnitRule_one_weights_one]
  ext k; fin_cases k <;> simp [witnessODEFlow_eq, cellQuadPoint_apply, mul_assoc, mul_left_comm] <;>
    ring

/-- For every cell-average sequence `Ubar`, `witnessDiscUstar0` solves the discrete Step-1
problem on cell `i` for `ODE.nonautFlowGlobal witnessODEField` and
`Quadrature.gaussLegendreUnitRule 1`. -/
theorem witnessDiscUstar0_step1 (dx : ℝ) (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ) :
    cellQuadAvg (Quadrature.gaussLegendreUnitRule 1)
      (fun l ↦ ODE.nonautFlowGlobal witnessODEField (cellLeftEdge dx i)
        (witnessDiscUstar0 dx Ubar i)
        (cellQuadPoint dx (Quadrature.gaussLegendreUnitRule 1) i l)) = Ubar i := by
  let ξ := (Quadrature.gaussLegendreUnitRule 1).nodes
  have hpos0 : 0 < (Real.exp (dx * ξ 0) + Real.exp (dx * ξ 1)) / 2 := by positivity
  have hpos1 : 0 < (Real.exp (2 * dx * ξ 0) + Real.exp (2 * dx * ξ 1)) / 2 := by positivity
  rw [witness_cellQuadAvg_flow]; ext k; fin_cases k
  · simp only [witnessDiscUstar0, Fin.zero_eta, Fin.isValue, ↓reduceIte, Nat.reduceAdd,
      Quadrature.gaussLegendreUnitRule_nodes]; exact mul_div_cancel₀ _ hpos0.ne'
  · simp only [witnessDiscUstar0, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      Nat.reduceAdd, Quadrature.gaussLegendreUnitRule_nodes]; exact mul_div_cancel₀ _ hpos1.ne'

/-- On cell averages generated from `ODE.nonautFlowGlobal witnessODEField`, `witnessDiscUstar0`
reproduces the exact interface values `u_h i`. -/
theorem witnessDiscUstar0_reproduces (dx : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)) (i : ℤ) :
    witnessDiscUstar0 dx (fun j ↦ cellQuadAvg (Quadrature.gaussLegendreUnitRule 1)
      (fun l ↦ ODE.nonautFlowGlobal witnessODEField (cellLeftEdge dx j)
        (ODE.nonautFlowGlobal witnessODEField (cellLeftEdge dx 0) u₀ (cellLeftEdge dx j))
        (cellQuadPoint dx (Quadrature.gaussLegendreUnitRule 1) j l))) i =
      ODE.nonautFlowGlobal witnessODEField (cellLeftEdge dx 0) u₀ (cellLeftEdge dx i) := by
  let ξ := (Quadrature.gaussLegendreUnitRule 1).nodes
  have hpos0 : 0 < (Real.exp (dx * ξ 0) + Real.exp (dx * ξ 1)) / 2 := by positivity
  have hpos1 : 0 < (Real.exp (2 * dx * ξ 0) + Real.exp (2 * dx * ξ 1)) / 2 := by positivity
  simp_rw [witness_cellQuadAvg_flow]; ext k; fin_cases k
  · simp only [witnessDiscUstar0, Fin.isValue, Nat.reduceAdd,
      Quadrature.gaussLegendreUnitRule_nodes, Fin.zero_eta, ↓reduceIte]
    exact mul_div_cancel_left₀ _ hpos0.ne'
  · simp only [witnessDiscUstar0, Fin.isValue, Nat.reduceAdd,
      Quadrature.gaussLegendreUnitRule_nodes, Fin.mk_one, one_ne_zero, ↓reduceIte]
    exact mul_div_cancel_left₀ _ hpos1.ne'

/-- Intended-domain witness of discrete well-balancedness: for the 2D non-resonant witness
balance law `(witnessFlux, witnessSource, witnessH')` with `ODE.nonautFlowGlobal witnessODEField`,
2-point Gauss–Legendre quadrature, Lax–Friedrichs numerical flux, and third-order CWENO
reconstruction, the discrete cell averages of `witnessStationary` form an exact equilibrium of
`discreteBalancedFVRHS` and are preserved identically by `discreteTVDRK3Step`. -/
theorem witness2D_isWellBalancedDiscrete {dx : ℝ} (hdx : 0 ≤ dx) (L ε dt : ℝ) :
    let ode := ODE.nonautFlowGlobal witnessODEField
    let u₀ := witnessStationary (cellLeftEdge dx 0)
    let U_h := fun j : ℤ ↦ cellQuadAvg (Quadrature.gaussLegendreUnitRule 1)
      (fun l ↦ ode (cellLeftEdge dx j) (ode (cellLeftEdge dx 0) u₀ (cellLeftEdge dx j))
        (cellQuadPoint dx (Quadrature.gaussLegendreUnitRule 1) j l))
    IsWellBalancedDiscreteFor dx witnessFlux witnessSource witnessH'
      (laxFriedrichsFlux witnessFlux L) (fun _ ↦ Quadrature.gaussLegendreUnitRule 1)
      (witnessDiscUstar0 dx) ode (cwenoCellRecon ε dx) U_h ∧
      discreteTVDRK3Step (discreteBalancedFVRHS dx witnessFlux witnessSource witnessH'
        (laxFriedrichsFlux witnessFlux L) (fun _ ↦ Quadrature.gaussLegendreUnitRule 1)
        (witnessDiscUstar0 dx) ode (cwenoCellRecon ε dx)) dt U_h = U_h := by
  dsimp only
  have hwb := isWellBalancedDiscreteFor_of_cocycle (S := witnessSource) (H' := witnessH') hdx
    (fun _ ↦ Quadrature.isInUnitInterval_gaussLegendreUnitRule 1)
    (witnessDiscUstar0 dx) (ODE.nonautFlowGlobal witnessODEField) (cwenoCellRecon ε dx)
    (witnessStationary (cellLeftEdge dx 0)) (isConsistentNumFlux_laxFriedrichsFlux witnessFlux L)
    (fun i x _ ↦ cwenoCellRecon_zero ε dx i x)
    (nonautFlowGlobal_cocycle continuous_uncurry_witnessODEField lipschitz_witnessODEField)
    (fun x₀ u ↦ ODE.nonautFlowGlobal_init witnessODEField x₀ u)
    (fun i ↦ witnessDiscUstar0_reproduces dx (witnessStationary (cellLeftEdge dx 0)) i)
  exact ⟨hwb, discreteTVDRK3Step_eq_self_of_isWellBalancedDiscreteFor hwb⟩

end NonVacuousWitnesses

end Papers.arxiv_2505_02047
