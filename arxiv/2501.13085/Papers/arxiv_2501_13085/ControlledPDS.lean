module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Cacace, Alessio Oliviero, Mario
   Pezzella, "Modified Patankar Semi-Lagrangian Scheme for the Optimal Control of
   Production-Destruction Systems", arXiv:2501.13085v1, https://arxiv.org/abs/2501.13085v1, DOI:
   https://doi.org/10.1007/s10915-025-03167-7. Original paper copyright (c) 2025-2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.NumericalAnalysis.TimeIntegration.Patankar
public import PaperLib.Optimization.Control.BellmanHJB.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Controlled Production–Destruction Systems: Rates, Vector Fields, and Well-Posedness

Formalizes Section 1 (lines 161–195) and the definitions and Carathéodory well-posedness theory of
Section 2 (lines 206–265, 294–302) of S. Cacace, A. Oliviero, and M. Pezzella, *"Modified Patankar
Semi-Lagrangian Scheme for the Optimal Control of Production-Destruction Systems"*
(`arXiv:2501.13085v1`), modeling $\mathbb{R}^N$ on `EuclideanSpace ℝ (Fin N)` and $\mathbb{R}^M$
on `EuclideanSpace ℝ (Fin M)` in `namespace Papers.arxiv_2501_13085` under standard Lean axioms.

## Main declarations

- Diagonal extraction & Hadamard–trace identity: `diagPart`, `sum_diagPart_mulVec_one_eq_trace`,
  `sum_hadamard_eq_sum_diagPart_mul_transpose`.
- State regions & mass: `totalMass`, `omegaZeroBox`, `invariantSubsimplex`,
  `invariantSubsimplex_subset_omegaZeroBox`, `massSimplex_subset_invariantSubsimplex`.
- PDS rate system `(A₁)–(A₄)` & boundary domination: `IsPDSRateSystem`,
  `IsPDSRateSystem.D_eq_zero_of_coord_zero`, `IsPDSRateSystem.abs_P_apply_le_mul_coord`,
  `IsPDSRateSystem.abs_D_apply_le_mul_coord_of_lipschitz_P`,
  `IsPDSRateSystem.abs_D_apply_le_mul_coord`.
- Vector fields & Carathéodory solutions: `pdsField`, `cpdsField`, `IsPDSSolutionOn`,
  `IsCPDSSolutionOn`, `IsPositiveCPDS`, `IsConservativeCPDS`.
- Well-posedness: `continuousOn_uncurry_cpdsField`, `exists_lipschitzWith_cpdsField`,
  `isCPDSSolutionOn_controlledSol`, `eqOn_controlledSol_of_isCPDSSolutionOn`,
  `isCPDSSolutionOn_iff_eq_add_intervalIntegral`, `cpds_existsUnique_solution`,
  `pds_existsUnique_solution`.

## Source correspondence

`Pezzella_Cacace_Oliviero.tex` (`arXiv:2501.13085v1`), lines 161–265, 294–302:
- Eq. (1.1): `pdsField`, `IsPDSSolutionOn`, `pds_existsUnique_solution`.
- Assumptions $(A_1)$–$(A_4)$: `IsPDSRateSystem`, `isPDSRateSystem_iff`.
- Eq. (1.2): `omegaZeroBox`, `invariantSubsimplex`.
- Eqs. (2.5) and (2.7), Definitions 2.1–2.2: `cpdsField`, `IsCPDSSolutionOn`, `IsPositiveCPDS`,
  `IsConservativeCPDS`.
- Theorem 1, Remark 2.1: `cpds_existsUnique_solution`,
  `isCPDSSolutionOn_iff_eq_add_intervalIntegral`.
- Eq. (2.9): `diagPart`, `sum_diagPart_mulVec_one_eq_trace`,
  `sum_hadamard_eq_sum_diagPart_mul_transpose`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Elementwise NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2501_13085

/-! ### 0. Matrix diagonal extraction and Hadamard–trace identity -/

section DiagPart

/-- Diagonal matrix `diagPart M` retaining `M i i` on the diagonal and `0` off-diagonal. -/
def diagPart {n α : Type*} [DecidableEq n] [Zero α] (M : Matrix n n α) : Matrix n n α :=
  Matrix.diagonal (Matrix.diag M)

theorem diagPart_def {n α : Type*} [DecidableEq n] [Zero α] (M : Matrix n n α) :
    diagPart M = Matrix.diagonal (Matrix.diag M) := rfl

theorem diagPart_apply {n α : Type*} [DecidableEq n] [Zero α] (M : Matrix n n α) (i j : n) :
    diagPart M i j = if i = j then M i i else 0 := by simp [diagPart, Matrix.diagonal_apply]

@[simp, grind =]
theorem diagPart_apply_self {n α : Type*} [DecidableEq n] [Zero α] (M : Matrix n n α) (i : n) :
    diagPart M i i = M i i := by simp [diagPart]

@[simp, grind =]
theorem diagPart_apply_of_ne {n α : Type*} [DecidableEq n] [Zero α] (M : Matrix n n α) {i j : n}
    (hij : i ≠ j) : diagPart M i j = 0 := by simp [diagPart, hij]

/-- Grand row sum `∑ i, (diagPart M *ᵥ 1) i` equals `M.trace`. -/
theorem sum_diagPart_mulVec_one_eq_trace {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : (∑ i, (diagPart M *ᵥ (1 : n → ℝ)) i) = M.trace := by
  simp [diagPart, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Matrix.trace]

/-- Hadamard–diagonal identity `∑ i, ((A ⊙ B) *ᵥ 1) i = ∑ i, (diagPart (A * Bᵀ) *ᵥ 1) i`. -/
theorem sum_hadamard_eq_sum_diagPart_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) :
    (∑ i, ((A ⊙ B) *ᵥ (1 : n → ℝ)) i) = ∑ i, (diagPart (A * Bᵀ) *ᵥ (1 : n → ℝ)) i := by
  rw [NumericalAnalysis.sum_hadamard_mulVec_one, sum_diagPart_mulVec_one_eq_trace]

end DiagPart

/-! ### 1. Total mass, coordinatewise box `Ω₀`, and positively invariant subsimplex -/

section StateRegions

/-- Total mass `∑ i, x i` (`= 𝟏ᵀ x`) of a state vector `x ∈ ℝ^N`. -/
def totalMass {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ := ∑ i : Fin N, x i

theorem totalMass_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : totalMass x = ∑ i : Fin N, x i := rfl

@[simp, grind =]
theorem totalMass_zero (N : ℕ) : totalMass (0 : EuclideanSpace ℝ (Fin N)) = 0 := by simp [totalMass]

@[simp, grind =]
theorem totalMass_toLp {N : ℕ} (f : Fin N → ℝ) :
    totalMass (WithLp.toLp 2 f) = ∑ i : Fin N, f i := rfl

@[simp, grind =]
theorem totalMass_add {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    totalMass (x + y) = totalMass x + totalMass y := by simp [totalMass, Finset.sum_add_distrib]

@[simp, grind =]
theorem totalMass_sub {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    totalMass (x - y) = totalMass x - totalMass y := by simp [totalMass, Finset.sum_sub_distrib]

@[simp, grind =]
theorem totalMass_smul {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    totalMass (c • x) = c * totalMass x := by simp [totalMass, Finset.mul_sum]

/-- On `ODE.nonnegOrthant (Fin N)`, `totalMass` is nonnegative. -/
theorem totalMass_nonneg {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.nonnegOrthant (Fin N)) : 0 ≤ totalMass x :=
  Finset.sum_nonneg fun i _ ↦ ODE.mem_nonnegOrthant_iff.mp hx i

/-- Every coordinate of `x ∈ ODE.nonnegOrthant (Fin N)` is at most `totalMass x`. -/
theorem apply_le_totalMass {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.nonnegOrthant (Fin N)) (i : Fin N) : x i ≤ totalMass x :=
  Finset.single_le_sum (fun j _ ↦ ODE.mem_nonnegOrthant_iff.mp hx j) (Finset.mem_univ i)

/-- For `1 < N`, every coordinate of a strictly positive state is strictly below `totalMass x`. -/
theorem apply_lt_totalMass_of_pos {N : ℕ} (hN : 1 < N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ i : Fin N, 0 < x i) (i : Fin N) : x i < totalMass x := by
  have hj_ex : ∃ j : Fin N, j ≠ i := by
    by_cases hi0 : i.1 = 0
    · exact ⟨⟨1, hN⟩, fun h ↦ by have hv := congrArg Fin.val h; simp [hi0] at hv⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
  obtain ⟨j, hji⟩ := hj_ex
  rw [totalMass_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  linarith [lt_of_lt_of_le (hx j) (Finset.single_le_sum (fun k _ ↦ (hx k).le) hj_mem)]

/-- Chain rule for `totalMass` along a differentiable trajectory. -/
theorem hasDerivAt_totalMass {N : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin N)}
    {v : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hy : HasDerivAt y v t) :
    HasDerivAt (fun s ↦ totalMass (y s)) (totalMass v) t := by
  have hc (i : Fin N) : HasDerivAt (fun s ↦ y s i) (v i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hy
  exact HasDerivAt.fun_sum fun i _ ↦ hc i

/-- Coordinatewise box `Ω₀ = {x ∈ ℝ^N | ∀ i, 0 ≤ x_i ∧ x_i ≤ 𝟏ᵀ y₀}`. -/
def omegaZeroBox {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ i : Fin N, 0 ≤ x i ∧ x i ≤ totalMass y₀}

theorem omegaZeroBox_def {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) :
    omegaZeroBox y₀ = {x | ∀ i : Fin N, 0 ≤ x i ∧ x i ≤ totalMass y₀} := rfl

@[simp, grind =]
theorem mem_omegaZeroBox_iff {N : ℕ} {y₀ x : EuclideanSpace ℝ (Fin N)} :
    x ∈ omegaZeroBox y₀ ↔ ∀ i : Fin N, 0 ≤ x i ∧ x i ≤ totalMass y₀ := Iff.rfl

/-- `omegaZeroBox y₀` coincides with `ODE.boxCube (Fin N) 0 (totalMass y₀)`. -/
theorem omegaZeroBox_eq_boxCube {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) :
    omegaZeroBox y₀ = ODE.boxCube (Fin N) 0 (totalMass y₀) := rfl

/-- Every `y₀ ∈ ODE.nonnegOrthant (Fin N)` belongs to `omegaZeroBox y₀`. -/
theorem self_mem_omegaZeroBox {N : ℕ} {y₀ : EuclideanSpace ℝ (Fin N)}
    (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin N)) : y₀ ∈ omegaZeroBox y₀ :=
  fun i ↦ ⟨ODE.mem_nonnegOrthant_iff.mp hy₀ i, apply_le_totalMass hy₀ i⟩

/-- Positively invariant subsimplex `{x ∈ ℝ^N | (∀ i, 0 ≤ x_i) ∧ 𝟏ᵀ x ≤ 𝟏ᵀ y₀}`. -/
def invariantSubsimplex {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | (∀ i : Fin N, 0 ≤ x i) ∧ totalMass x ≤ totalMass y₀}

theorem invariantSubsimplex_def {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) :
    invariantSubsimplex y₀ = {x | (∀ i : Fin N, 0 ≤ x i) ∧ totalMass x ≤ totalMass y₀} := rfl

@[simp, grind =]
theorem mem_invariantSubsimplex_iff {N : ℕ} {y₀ x : EuclideanSpace ℝ (Fin N)} :
    x ∈ invariantSubsimplex y₀ ↔ (∀ i : Fin N, 0 ≤ x i) ∧ totalMass x ≤ totalMass y₀ := Iff.rfl

/-- Every `y₀ ∈ ODE.nonnegOrthant (Fin N)` belongs to `invariantSubsimplex y₀`. -/
theorem self_mem_invariantSubsimplex {N : ℕ} {y₀ : EuclideanSpace ℝ (Fin N)}
    (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin N)) : y₀ ∈ invariantSubsimplex y₀ :=
  ⟨ODE.mem_nonnegOrthant_iff.mp hy₀, le_rfl⟩

/-- `invariantSubsimplex y₀` is contained in `ODE.nonnegOrthant (Fin N)`. -/
theorem invariantSubsimplex_subset_nonnegOrthant {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) :
    invariantSubsimplex y₀ ⊆ ODE.nonnegOrthant (Fin N) :=
  fun _ hx ↦ ODE.mem_nonnegOrthant_iff.mpr hx.1

/-- `invariantSubsimplex y₀` is contained in `omegaZeroBox y₀`. -/
theorem invariantSubsimplex_subset_omegaZeroBox {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) :
    invariantSubsimplex y₀ ⊆ omegaZeroBox y₀ := fun _ hx i ↦
  ⟨hx.1 i, (apply_le_totalMass (ODE.mem_nonnegOrthant_iff.mpr hx.1) i).trans hx.2⟩

/-- `ODE.massSimplex (Fin N) (totalMass y₀)` is contained in `invariantSubsimplex y₀`. -/
theorem massSimplex_subset_invariantSubsimplex {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) :
    ODE.massSimplex (Fin N) (totalMass y₀) ⊆ invariantSubsimplex y₀ := fun _ hx ↦
  ⟨(ODE.mem_massSimplex_iff.mp hx).1, (ODE.mem_massSimplex_iff.mp hx).2.le⟩

end StateRegions

/-! ### 2. Standing PDS assumptions `(A₁)–(A₄)` and boundary linear domination -/

section PDSAssumptions

/-- Standing production–destruction rate hypotheses on `ODE.nonnegOrthant (Fin N)`: entrywise
nonnegativity and continuity, transposition balance `P x = (D x)ᵀ`, zero diagonals, and boundary
production vanishing `x j = 0 → P x i j = 0`. -/
def IsPDSRateSystem {N : ℕ} (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ((∀ x ∈ ODE.nonnegOrthant (Fin N), (P x).IsEntrywiseNonneg ∧ (D x).IsEntrywiseNonneg) ∧
    ContinuousOn P (ODE.nonnegOrthant (Fin N)) ∧ ContinuousOn D (ODE.nonnegOrthant (Fin N))) ∧
  (∀ x ∈ ODE.nonnegOrthant (Fin N), P x = (D x)ᵀ) ∧
  (∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ i : Fin N, P x i i = 0 ∧ D x i i = 0) ∧
  (∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ i j : Fin N, x j = 0 → P x i j = 0)

theorem isPDSRateSystem_def {N : ℕ} (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ) :
    IsPDSRateSystem P D =
      (((∀ x ∈ ODE.nonnegOrthant (Fin N), (P x).IsEntrywiseNonneg ∧ (D x).IsEntrywiseNonneg) ∧
        ContinuousOn P (ODE.nonnegOrthant (Fin N)) ∧ ContinuousOn D (ODE.nonnegOrthant (Fin N))) ∧
      (∀ x ∈ ODE.nonnegOrthant (Fin N), P x = (D x)ᵀ) ∧
      (∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ i : Fin N, P x i i = 0 ∧ D x i i = 0) ∧
      (∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ i j : Fin N, x j = 0 → P x i j = 0)) := rfl

@[simp, grind =]
theorem isPDSRateSystem_iff {N : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} :
    IsPDSRateSystem P D ↔
      ((∀ x ∈ ODE.nonnegOrthant (Fin N), (P x).IsEntrywiseNonneg ∧ (D x).IsEntrywiseNonneg) ∧
        ContinuousOn P (ODE.nonnegOrthant (Fin N)) ∧ ContinuousOn D (ODE.nonnegOrthant (Fin N))) ∧
      (∀ x ∈ ODE.nonnegOrthant (Fin N), P x = (D x)ᵀ) ∧
      (∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ i : Fin N, P x i i = 0 ∧ D x i i = 0) ∧
      (∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ i j : Fin N, x j = 0 → P x i j = 0) := Iff.rfl

namespace IsPDSRateSystem

variable {N : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}

/-- Entrywise nonnegativity of `P x` on `ODE.nonnegOrthant (Fin N)`. -/
theorem apply_nonneg_P (h : IsPDSRateSystem P D) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.nonnegOrthant (Fin N)) (i j : Fin N) : 0 ≤ P x i j := (h.1.1 x hx).1.apply i j

/-- Transposition symmetry `P x = (D x)ᵀ` on `ODE.nonnegOrthant (Fin N)`. -/
theorem transpose_eq (h : IsPDSRateSystem P D) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.nonnegOrthant (Fin N)) : P x = (D x)ᵀ := h.2.1 x hx

/-- Entrywise transposition `D x i j = P x j i` on `ODE.nonnegOrthant (Fin N)`. -/
theorem D_apply_eq_P_swap (h : IsPDSRateSystem P D) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.nonnegOrthant (Fin N)) (i j : Fin N) : D x i j = P x j i := by
  simpa only [Matrix.transpose_apply] using (congr_fun₂ (h.transpose_eq hx) j i).symm

/-- Vanishing diagonal `P x i i = 0` on `ODE.nonnegOrthant (Fin N)`. -/
theorem diag_zero_P (h : IsPDSRateSystem P D) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.nonnegOrthant (Fin N)) (i : Fin N) : P x i i = 0 := (h.2.2.1 x hx i).1

/-- Boundary production vanishing `x j = 0 → P x i j = 0` on `ODE.nonnegOrthant (Fin N)`. -/
theorem P_eq_zero_of_coord_zero (h : IsPDSRateSystem P D) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.nonnegOrthant (Fin N)) (i : Fin N) {j : Fin N} (hxj : x j = 0) :
    P x i j = 0 := h.2.2.2 x hx i j hxj

/-- Boundary destruction vanishing: `x i = 0 → D x i j = 0` on `ODE.nonnegOrthant (Fin N)`. -/
theorem D_eq_zero_of_coord_zero (h : IsPDSRateSystem P D) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.nonnegOrthant (Fin N)) {i : Fin N} (hxi : x i = 0) (j : Fin N) :
    D x i j = 0 := h.D_apply_eq_P_swap hx i j ▸ h.P_eq_zero_of_coord_zero hx j hxi

/-- At the origin `x = 0`, `P 0 = 0`. -/
theorem P_zero (h : IsPDSRateSystem P D) : P 0 = 0 := by
  ext i j; exact h.P_eq_zero_of_coord_zero (ODE.zero_mem_nonnegOrthant (Fin N)) i rfl

/-- At the origin `x = 0`, `D 0 = 0`. -/
theorem D_zero (h : IsPDSRateSystem P D) : D 0 = 0 := by
  ext i j; exact h.D_eq_zero_of_coord_zero (ODE.zero_mem_nonnegOrthant (Fin N)) rfl j

private lemma norm_sub_update_zero {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.nonnegOrthant (Fin N)) (j : Fin N) :
    ‖x - WithLp.toLp 2 (Function.update (fun k ↦ x k) j 0)‖ = x j ∧
      WithLp.toLp 2 (Function.update (fun k ↦ x k) j 0) ∈ ODE.nonnegOrthant (Fin N) := by
  set y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Function.update (fun k ↦ x k) j 0)
  have hy : y ∈ ODE.nonnegOrthant (Fin N) := ODE.mem_nonnegOrthant_iff.mpr fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [y]
    · simpa [y, hkj] using ODE.mem_nonnegOrthant_iff.mp hx k
  have hsq : ‖x - y‖ ^ 2 = x j ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [y, hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [y]
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (ODE.mem_nonnegOrthant_iff.mp hx j)).mp hsq, hy⟩

/-- Linear boundary domination of `P`: `|P x i j| ≤ LP * x j` on `ODE.nonnegOrthant (Fin N)`. -/
theorem abs_P_apply_le_mul_coord (h : IsPDSRateSystem P D) {LP : ℝ≥0} (hLP : LipschitzWith LP P)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.nonnegOrthant (Fin N)) (i j : Fin N) :
    |P x i j| ≤ (LP : ℝ) * x j := by
  set y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Function.update (fun k ↦ x k) j 0)
  obtain ⟨hnorm, hy⟩ := norm_sub_update_zero hx j
  have hy0 : P y i j = 0 := h.P_eq_zero_of_coord_zero hy i (by simp)
  calc |P x i j| = ‖(P x - P y) i j‖ := by rw [Matrix.sub_apply, hy0, sub_zero, Real.norm_eq_abs]
    _ ≤ ‖P x - P y‖ := Matrix.norm_apply_le_norm (P x - P y)
    _ ≤ (LP : ℝ) * ‖x - y‖ := by simpa only [dist_eq_norm] using hLP.dist_le_mul x y
    _ = (LP : ℝ) * x j := by rw [hnorm]

/-- Linear boundary domination of `D` from `LipschitzWith LP P`: `|D x i j| ≤ LP * x i`. -/
theorem abs_D_apply_le_mul_coord_of_lipschitz_P (h : IsPDSRateSystem P D) {LP : ℝ≥0}
    (hLP : LipschitzWith LP P) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.nonnegOrthant (Fin N)) (i j : Fin N) : |D x i j| ≤ (LP : ℝ) * x i :=
  h.D_apply_eq_P_swap hx i j ▸ h.abs_P_apply_le_mul_coord hLP hx j i

/-- Linear boundary domination of `D` from `LipschitzWith LD D`: `|D x i j| ≤ LD * x i`. -/
theorem abs_D_apply_le_mul_coord (h : IsPDSRateSystem P D) {LD : ℝ≥0} (hLD : LipschitzWith LD D)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.nonnegOrthant (Fin N)) (i j : Fin N) :
    |D x i j| ≤ (LD : ℝ) * x i := by
  set y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Function.update (fun k ↦ x k) i 0)
  obtain ⟨hnorm, hy⟩ := norm_sub_update_zero hx i
  have hy0 : D y i j = 0 := h.D_eq_zero_of_coord_zero hy (by simp) j
  calc |D x i j| = ‖(D x - D y) i j‖ := by rw [Matrix.sub_apply, hy0, sub_zero, Real.norm_eq_abs]
    _ ≤ ‖D x - D y‖ := Matrix.norm_apply_le_norm (D x - D y)
    _ ≤ (LD : ℝ) * ‖x - y‖ := by simpa only [dist_eq_norm] using hLD.dist_le_mul x y
    _ = (LD : ℝ) * x i := by rw [hnorm]

end IsPDSRateSystem

end PDSAssumptions

/-! ### 3. Uncontrolled / controlled PDS vector fields and Carathéodory solutions -/

section VectorFieldsAndSolutions

section UncontrolledDefs

variable {N : ℕ} (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)

/-- Uncontrolled PDS vector field `(P(x) - D(x)) 𝟏` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def pdsField (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (NumericalAnalysis.pdsFlux (P x) (D x))

theorem pdsField_def (x : EuclideanSpace ℝ (Fin N)) :
    pdsField P D x = WithLp.toLp 2 (NumericalAnalysis.pdsFlux (P x) (D x)) := rfl

@[simp, grind =]
theorem pdsField_apply (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    pdsField P D x i = ∑ j : Fin N, (P x i j - D x i j) := by
  change NumericalAnalysis.pdsFlux (P x) (D x) i = _; rw [NumericalAnalysis.pdsFlux_apply]

/-- Carathéodory solution of the uncontrolled PDS `y'(t) = pdsField P D (y t)` on `[t₀, ∞)`. -/
def IsPDSSolutionOn (t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin N))
    (y : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  y t₀ = y₀ ∧ ∀ T ≥ t₀, AbsolutelyContinuousOnInterval y t₀ T ∧
    ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt y (pdsField P D (y t)) t

theorem isPDSSolutionOn_def (t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin N))
    (y : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsPDSSolutionOn P D t₀ y₀ y =
      (y t₀ = y₀ ∧ ∀ T ≥ t₀, AbsolutelyContinuousOnInterval y t₀ T ∧
        ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt y (pdsField P D (y t)) t) := rfl

@[simp, grind =]
theorem isPDSSolutionOn_iff {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {t₀ : ℝ} {y₀ : EuclideanSpace ℝ (Fin N)} {y : ℝ → EuclideanSpace ℝ (Fin N)} :
    IsPDSSolutionOn P D t₀ y₀ y ↔
      y t₀ = y₀ ∧ ∀ T ≥ t₀, AbsolutelyContinuousOnInterval y t₀ T ∧
        ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt y (pdsField P D (y t)) t := Iff.rfl

end UncontrolledDefs

/-- Under `P x = (D x)ᵀ`, `totalMass (pdsField P D x) = 0`. -/
theorem totalMass_pdsField_eq_zero {N : ℕ}
    {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hPD : P x = (D x)ᵀ) : totalMass (pdsField P D x) = 0 :=
  NumericalAnalysis.sum_pdsFlux_eq_zero_of_transpose hPD

section ControlledDefs

variable {N M : ℕ} (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
  (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)

/-- Controlled PDS vector field `F(x, a) = (P(x) ⊙ Pc(a) - D(x) ⊙ Dc(a)) 𝟏`. -/
noncomputable def cpdsField (x : EuclideanSpace ℝ (Fin N)) (a : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (NumericalAnalysis.cpdsFlux (P x) (D x) (Pc a) (Dc a))

theorem cpdsField_def (x : EuclideanSpace ℝ (Fin N)) (a : EuclideanSpace ℝ (Fin M)) :
    cpdsField P D Pc Dc x a =
      WithLp.toLp 2 (NumericalAnalysis.cpdsFlux (P x) (D x) (Pc a) (Dc a)) := rfl

@[simp, grind =]
theorem cpdsField_apply (x : EuclideanSpace ℝ (Fin N)) (a : EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    cpdsField P D Pc Dc x a i = ∑ j : Fin N, (P x i j * Pc a i j - D x i j * Dc a i j) := by
  change NumericalAnalysis.cpdsFlux (P x) (D x) (Pc a) (Dc a) i = _
  rw [NumericalAnalysis.cpdsFlux_apply]

@[simp]
theorem cpdsField_const_one (x : EuclideanSpace ℝ (Fin N)) (a : EuclideanSpace ℝ (Fin M)) :
    cpdsField P D (fun _ ↦ Matrix.of fun _ _ ↦ 1) (fun _ ↦ Matrix.of fun _ _ ↦ 1) x a =
      pdsField P D x := by ext i; simp [cpdsField_apply, pdsField_apply]

/-- Locally absolutely continuous, almost-everywhere differentiable Carathéodory solution of the
CPDS `y'(t) = cpdsField P D Pc Dc (y t) (α t)` with `y(t₀) = y₀` on `[t₀, ∞)`. -/
def IsCPDSSolutionOn (α : ℝ → EuclideanSpace ℝ (Fin M)) (t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin N))
    (y : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  y t₀ = y₀ ∧ ∀ T ≥ t₀, AbsolutelyContinuousOnInterval y t₀ T ∧
    ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt y (cpdsField P D Pc Dc (y t) (α t)) t

theorem isCPDSSolutionOn_def (α : ℝ → EuclideanSpace ℝ (Fin M)) (t₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin N)) (y : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y =
      (y t₀ = y₀ ∧ ∀ T ≥ t₀, AbsolutelyContinuousOnInterval y t₀ T ∧
        ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt y (cpdsField P D Pc Dc (y t) (α t)) t) := rfl

/-- Positivity of a CPDS: `y₀ > 0 → y(t) > 0` for all `t ≥ t₀` and all admissible controls
`α ∈ Dynamics.admissibleControls A`. -/
def IsPositiveCPDS (A : Set (EuclideanSpace ℝ (Fin M))) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ y₀ : EuclideanSpace ℝ (Fin N), (∀ i : Fin N, 0 < y₀ i) →
    ∀ α ∈ Dynamics.admissibleControls A, ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
      IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y → ∀ t : ℝ, t₀ ≤ t → ∀ i : Fin N, 0 < y t i

theorem isPositiveCPDS_def (A : Set (EuclideanSpace ℝ (Fin M))) :
    IsPositiveCPDS P D Pc Dc A =
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ y₀ : EuclideanSpace ℝ (Fin N), (∀ i : Fin N, 0 < y₀ i) →
        ∀ α ∈ Dynamics.admissibleControls A, ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
          IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y → ∀ t : ℝ, t₀ ≤ t → ∀ i : Fin N, 0 < y t i) := rfl

/-- Conservativity of a CPDS: `totalMass (y t) - totalMass y₀ = 0` (`𝟏ᵀ (y(t) - y₀) = 0`) for all
`t ≥ t₀`, `y₀ ∈ ODE.nonnegOrthant (Fin N)`, and `α ∈ Dynamics.admissibleControls A`. -/
def IsConservativeCPDS (A : Set (EuclideanSpace ℝ (Fin M))) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ y₀ ∈ ODE.nonnegOrthant (Fin N),
    ∀ α ∈ Dynamics.admissibleControls A, ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
      IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y → ∀ t : ℝ, t₀ ≤ t → totalMass (y t) - totalMass y₀ = 0

theorem isConservativeCPDS_def (A : Set (EuclideanSpace ℝ (Fin M))) :
    IsConservativeCPDS P D Pc Dc A =
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ y₀ ∈ ODE.nonnegOrthant (Fin N),
        ∀ α ∈ Dynamics.admissibleControls A, ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
          IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y →
            ∀ t : ℝ, t₀ ≤ t → totalMass (y t) - totalMass y₀ = 0) := rfl

end ControlledDefs

section ControlledAPI

variable {N M : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}

/-- Under `IsPDSRateSystem P D`, the origin `x = 0` is an equilibrium of `cpdsField`. -/
theorem cpdsField_zero_of_isPDSRateSystem (hPDS : IsPDSRateSystem P D)
    (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
    (a : EuclideanSpace ℝ (Fin M)) : cpdsField P D Pc Dc 0 a = 0 := by
  ext i; simp [cpdsField_apply, hPDS.P_zero, hPDS.D_zero]

/-- Under `P x = (D x)ᵀ`, `totalMass (cpdsField P D Pc Dc x a) = (P x * ((Pc a)ᵀ - Dc a)).trace`. -/
theorem totalMass_cpdsField_eq_trace (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (a : EuclideanSpace ℝ (Fin M)) (hPD : P x = (D x)ᵀ) :
    totalMass (cpdsField P D Pc Dc x a) = (P x * ((Pc a)ᵀ - Dc a)).trace :=
  NumericalAnalysis.sum_cpdsFlux_eq_trace_of_transpose (Pc a) (Dc a) hPD

/-- Under `P x = (D x)ᵀ` and `Pc a = (Dc a)ᵀ`, `totalMass (cpdsField P D Pc Dc x a) = 0`. -/
theorem totalMass_cpdsField_eq_zero_of_transpose {x : EuclideanSpace ℝ (Fin N)}
    {a : EuclideanSpace ℝ (Fin M)} (hPD : P x = (D x)ᵀ) (hPcDc : Pc a = (Dc a)ᵀ) :
    totalMass (cpdsField P D Pc Dc x a) = 0 :=
  NumericalAnalysis.sum_cpdsFlux_eq_zero_of_transpose hPD hPcDc

@[simp, grind =]
theorem isCPDSSolutionOn_iff {α : ℝ → EuclideanSpace ℝ (Fin M)} {t₀ : ℝ}
    {y₀ : EuclideanSpace ℝ (Fin N)} {y : ℝ → EuclideanSpace ℝ (Fin N)} :
    IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y ↔
      y t₀ = y₀ ∧ ∀ T ≥ t₀, AbsolutelyContinuousOnInterval y t₀ T ∧
        ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt y (cpdsField P D Pc Dc (y t) (α t)) t :=
  Iff.rfl

@[simp, grind =]
theorem isPositiveCPDS_iff {A : Set (EuclideanSpace ℝ (Fin M))} :
    IsPositiveCPDS P D Pc Dc A ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ y₀ : EuclideanSpace ℝ (Fin N), (∀ i : Fin N, 0 < y₀ i) →
        ∀ α ∈ Dynamics.admissibleControls A, ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
          IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y → ∀ t : ℝ, t₀ ≤ t → ∀ i : Fin N, 0 < y t i := Iff.rfl

@[simp, grind =]
theorem isConservativeCPDS_iff {A : Set (EuclideanSpace ℝ (Fin M))} :
    IsConservativeCPDS P D Pc Dc A ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ y₀ ∈ ODE.nonnegOrthant (Fin N),
        ∀ α ∈ Dynamics.admissibleControls A, ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
          IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y →
            ∀ t : ℝ, t₀ ≤ t → totalMass (y t) - totalMass y₀ = 0 := Iff.rfl

/-- Exact mass-conservation equality `totalMass (y t) = totalMass y₀` from `IsConservativeCPDS`. -/
theorem IsConservativeCPDS.totalMass_eq {A : Set (EuclideanSpace ℝ (Fin M))}
    (hcons : IsConservativeCPDS P D Pc Dc A) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin N))
    {α : ℝ → EuclideanSpace ℝ (Fin M)} (hα : α ∈ Dynamics.admissibleControls A)
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y)
    {t : ℝ} (ht : t₀ ≤ t) : totalMass (y t) = totalMass y₀ :=
  sub_eq_zero.mp (hcons t₀ ht₀ y₀ hy₀ α hα y hy t ht)

end ControlledAPI

namespace IsCPDSSolutionOn

variable {N M : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
  {α : ℝ → EuclideanSpace ℝ (Fin M)} {t₀ : ℝ} {y₀ : EuclideanSpace ℝ (Fin N)}
  {y : ℝ → EuclideanSpace ℝ (Fin N)}

/-- Initial condition `y t₀ = y₀`. -/
theorem initial (hy : IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y) : y t₀ = y₀ := hy.1

/-- Absolute continuity of `y` on `[t₀, T]` for `t₀ ≤ T`. -/
theorem absolutelyContinuousOnInterval (hy : IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y)
    {T : ℝ} (hT : t₀ ≤ T) : AbsolutelyContinuousOnInterval y t₀ T := (hy.2 T hT).1

/-- Almost-everywhere differentiability of `y` on `[t₀, T]` for `t₀ ≤ T`. -/
theorem ae_hasDerivAt (hy : IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y) {T : ℝ} (hT : t₀ ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt y (cpdsField P D Pc Dc (y t) (α t)) t :=
  (hy.2 T hT).2

/-- Global continuity of `y` on `[t₀, ∞)`. -/
theorem continuousOn_Ici (hy : IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y) :
    ContinuousOn y (Ici t₀) := fun t ht ↦ by
  have hT : t₀ ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hcont : ContinuousOn y (Icc t₀ (t + 1)) :=
    uIcc_of_le hT ▸ (hy.absolutelyContinuousOnInterval hT).continuousOn
  refine (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ?_)
  exact ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩

/-- Bochner integral equation `y t = y₀ + ∫ s in t₀..t, cpdsField P D Pc Dc (y s) (α s)`. -/
theorem eq_add_intervalIntegral (hy : IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y) {t : ℝ} (ht : t₀ ≤ t) :
    y t = y₀ + ∫ s in t₀..t, cpdsField P D Pc Dc (y s) (α s) := by
  have hV : ∀ᵐ s, s ∈ uIoc t₀ t → HasDerivAt y (cpdsField P D Pc Dc (y s) (α s)) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hy.ae_hasDerivAt ht)] with s hs hmem
    rw [uIoc_of_le ht] at hmem; exact hs ⟨hmem.1.le, hmem.2⟩
  have hint := (hy.absolutelyContinuousOnInterval ht).integral_eq_sub_of_ae_hasDerivAt hV
  rw [hy.initial] at hint; rw [hint]; abel

end IsCPDSSolutionOn

/-- Uncontrolled PDS solutions coincide with CPDS solutions under all-ones modulations. -/
theorem isPDSSolutionOn_iff_isCPDSSolutionOn_const_one {N : ℕ}
    (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin N)) (y : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsPDSSolutionOn P D t₀ y₀ y ↔
      IsCPDSSolutionOn P D
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ Matrix.of fun _ _ ↦ 1)
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ Matrix.of fun _ _ ↦ 1) (fun _ ↦ 0) t₀ y₀ y := by
  simp [isPDSSolutionOn_iff, isCPDSSolutionOn_iff]

end VectorFieldsAndSolutions

/-! ### 4. Existence and uniqueness of CPDS solutions -/

section ExistenceAndUniqueness

section Regularity

variable {N M : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
  {A : Set (EuclideanSpace ℝ (Fin M))} {LP LD : ℝ≥0}

/-- Joint continuity of `Function.uncurry (cpdsField P D Pc Dc)` on `univ ×ˢ A`. -/
theorem continuousOn_uncurry_cpdsField
    (hP : Continuous P) (hD : Continuous D) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A) :
    ContinuousOn (Function.uncurry (cpdsField P D Pc Dc)) (univ ×ˢ A) := by
  have h_raw : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        NumericalAnalysis.cpdsFlux (P q.1) (D q.1) (Pc q.2) (Dc q.2)) (univ ×ˢ A) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    simp_rw [NumericalAnalysis.cpdsFlux_apply]
    have hsnd : MapsTo Prod.snd (univ ×ˢ A :
        Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))) A := fun _ hq ↦ hq.2
    have hterm (j : Fin N) : ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          P q.1 i j * Pc q.2 i j - D q.1 i j * Dc q.2 i j) (univ ×ˢ A) :=
      ((((continuous_apply j).comp ((continuous_apply i).comp hP)).comp
        continuous_fst).continuousOn.mul
        (((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hPc)).comp continuous_snd.continuousOn hsnd)).sub
      ((((continuous_apply j).comp ((continuous_apply i).comp hD)).comp
        continuous_fst).continuousOn.mul
        (((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hDc)).comp continuous_snd.continuousOn hsnd))
    change ContinuousOn (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      ∑ j : Fin N, (P q.1 i j * Pc q.2 i j - D q.1 i j * Dc q.2 i j)) (univ ×ˢ A)
    fun_prop
  exact (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp_continuousOn h_raw

/-- Uniform spatial Lipschitz continuity of `cpdsField` across all controls `a ∈ A`. -/
theorem exists_lipschitzWith_cpdsField
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A) :
    ∃ K : ℝ≥0, ∀ a ∈ A, LipschitzWith K (fun x ↦ cpdsField P D Pc Dc x a) := by
  obtain ⟨Mp, hMp⟩ := hA.exists_bound_of_continuousOn hPc
  obtain ⟨Md, hMd⟩ := hA.exists_bound_of_continuousOn hDc
  let pBar : ℝ := max Mp 0
  let dBar : ℝ := max Md 0
  have hp_le (a : _) (ha : a ∈ A) (i j : Fin N) : |Pc a i j| ≤ pBar := by
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_apply_le_norm (Pc a)).trans ((hMp a ha).trans (le_max_left Mp 0))
  have hd_le (a : _) (ha : a ∈ A) (i j : Fin N) : |Dc a i j| ≤ dBar := by
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_apply_le_norm (Dc a)).trans ((hMd a ha).trans (le_max_left Md 0))
  let c : ℝ := Real.sqrt (N : ℝ) * (N : ℝ) * (pBar * (LP : ℝ) + dBar * (LD : ℝ))
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c.toNNReal, fun a ha ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal c hc0, dist_eq_norm, dist_eq_norm]
  have hcoord (i : Fin N) : |(cpdsField P D Pc Dc x a - cpdsField P D Pc Dc y a) i| ≤
      (N : ℝ) * (pBar * (LP : ℝ) + dBar * (LD : ℝ)) * ‖x - y‖ := by
    have hdiff : (cpdsField P D Pc Dc x a - cpdsField P D Pc Dc y a) i =
        ∑ j : Fin N, ((P x i j - P y i j) * Pc a i j - (D x i j - D y i j) * Dc a i j) := by
      simp only [PiLp.sub_apply, cpdsField_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm_le (j : Fin N) :
        |(P x i j - P y i j) * Pc a i j - (D x i j - D y i j) * Dc a i j| ≤
          (pBar * (LP : ℝ) + dBar * (LD : ℝ)) * ‖x - y‖ := by
      have hP_e : |P x i j - P y i j| ≤ (LP : ℝ) * ‖x - y‖ := by
        rw [← Real.norm_eq_abs, ← Matrix.sub_apply]
        exact (Matrix.norm_apply_le_norm (P x - P y)).trans
          (by simpa only [dist_eq_norm] using hLP.dist_le_mul x y)
      have hD_e : |D x i j - D y i j| ≤ (LD : ℝ) * ‖x - y‖ := by
        rw [← Real.norm_eq_abs, ← Matrix.sub_apply]
        exact (Matrix.norm_apply_le_norm (D x - D y)).trans
          (by simpa only [dist_eq_norm] using hLD.dist_le_mul x y)
      have h1 : |(P x i j - P y i j) * Pc a i j| ≤ pBar * ((LP : ℝ) * ‖x - y‖) := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hp_le a ha i j) hP_e (abs_nonneg _) (by positivity)
      have h2 : |(D x i j - D y i j) * Dc a i j| ≤ dBar * ((LD : ℝ) * ‖x - y‖) := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hd_le a ha i j) hD_e (abs_nonneg _) (by positivity)
      linarith [abs_sub ((P x i j - P y i j) * Pc a i j) ((D x i j - D y i j) * Dc a i j)]
    rw [hdiff]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_eq (by simp [mul_assoc]))
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc0 (norm_nonneg _)), EuclideanSpace.real_norm_sq_eq]
  have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  calc ∑ i : Fin N, ((cpdsField P D Pc Dc x a - cpdsField P D Pc Dc y a) i) ^ 2
      ≤ ∑ _i : Fin N, ((N : ℝ) * (pBar * (LP : ℝ) + dBar * (LD : ℝ)) * ‖x - y‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hcoord i)
    _ = (N : ℝ) * ((N : ℝ) * (pBar * (LP : ℝ) + dBar * (LD : ℝ)) * ‖x - y‖) ^ 2 := by simp
    _ = (c * ‖x - y‖) ^ 2 := by
        dsimp only [c]
        linear_combination ((N : ℝ) * (pBar * (LP : ℝ) + dBar * (LD : ℝ)) * ‖x - y‖) ^ 2 *
          hsqN.symm

/-- `Dynamics.controlledSol (cpdsField P D Pc Dc) α t₀ y₀` solves `IsCPDSSolutionOn`. -/
theorem isCPDSSolutionOn_controlledSol
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {α : ℝ → EuclideanSpace ℝ (Fin M)}
    (hα : α ∈ Dynamics.admissibleControls A) (y₀ : EuclideanSpace ℝ (Fin N)) :
    IsCPDSSolutionOn P D Pc Dc α t₀ y₀
      (Dynamics.controlledSol (cpdsField P D Pc Dc) α t₀ y₀) := by
  have hF_cont := continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  exact ⟨Dynamics.controlledSol_initial _ _ _ _, fun T hT ↦
    ⟨Dynamics.absolutelyContinuousOnInterval_controlledSol hA hF_cont hF_lip hα ht₀ hT y₀,
     Dynamics.ae_hasDerivAt_controlledSol hA hF_cont hF_lip hα ht₀ hT y₀⟩⟩

/-- Uniqueness of CPDS Carathéodory trajectories on `[t₀, ∞)`. -/
theorem eqOn_controlledSol_of_isCPDSSolutionOn
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {α : ℝ → EuclideanSpace ℝ (Fin M)}
    (hα : α ∈ Dynamics.admissibleControls A) {y₀ : EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y) :
    EqOn y (Dynamics.controlledSol (cpdsField P D Pc Dc) α t₀ y₀) (Ici t₀) := by
  have hF_cont := continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  exact fun t ht ↦ Dynamics.eqOn_controlledSol_of_ae_hasDerivAt hA hF_cont hF_lip hα ht₀ ht
    (hy.absolutelyContinuousOnInterval ht) hy.initial (hy.ae_hasDerivAt ht) ⟨ht, le_rfl⟩

/-- Integral-equation characterization of `IsCPDSSolutionOn` on `[t₀, ∞)`. -/
theorem isCPDSSolutionOn_iff_eq_add_intervalIntegral
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {α : ℝ → EuclideanSpace ℝ (Fin M)}
    (hα : α ∈ Dynamics.admissibleControls A) {y₀ : EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} :
    IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y ↔
      ContinuousOn y (Ici t₀) ∧
        ∀ t ≥ t₀, y t = y₀ + ∫ s in t₀..t, cpdsField P D Pc Dc (y s) (α s) := by
  refine ⟨fun hy ↦ ⟨hy.continuousOn_Ici, fun t ht ↦ hy.eq_add_intervalIntegral ht⟩, ?_⟩
  rintro ⟨hy_cont, hy_int⟩
  have hF_cont := continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  have hy₀ : y t₀ = y₀ := by simpa using hy_int t₀ le_rfl
  refine ⟨hy₀, fun T hT ↦ ?_⟩
  have hfT := Dynamics.isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀ hT
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    (hfT.integrableOn_comp (hy_cont.mono Icc_subset_Ici_self))).mpr fun t ht ↦ hy₀ ▸ hy_int t ht.1

/-- Global existence and uniqueness of the Carathéodory CPDS solution on `[t₀, ∞)` under Lipschitz
`P, D`, compact `A`, and continuous `Pc, Dc` on `A`. -/
theorem cpds_existsUnique_solution
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {α : ℝ → EuclideanSpace ℝ (Fin M)}
    (hα : α ∈ Dynamics.admissibleControls A) (y₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin N),
      IsCPDSSolutionOn P D Pc Dc α t₀ y₀ y ∧
        ∀ z : ℝ → EuclideanSpace ℝ (Fin N),
          IsCPDSSolutionOn P D Pc Dc α t₀ y₀ z → EqOn z y (Ici t₀) :=
  ⟨Dynamics.controlledSol (cpdsField P D Pc Dc) α t₀ y₀,
    isCPDSSolutionOn_controlledSol hLP hLD hA hPc hDc ht₀ hα y₀,
    fun _ hz ↦ eqOn_controlledSol_of_isCPDSSolutionOn hLP hLD hA hPc hDc ht₀ hα hz⟩

end Regularity

/-- Global existence and uniqueness of the uncontrolled PDS solution on `[t₀, ∞)`. -/
theorem pds_existsUnique_solution {N : ℕ}
    {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} {LP LD : ℝ≥0}
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (y₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin N),
      IsPDSSolutionOn P D t₀ y₀ y ∧
        ∀ z : ℝ → EuclideanSpace ℝ (Fin N), IsPDSSolutionOn P D t₀ y₀ z → EqOn z y (Ici t₀) := by
  let oneMat : EuclideanSpace ℝ (Fin 1) → Matrix (Fin N) (Fin N) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  have hα : (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) ∈
      Dynamics.admissibleControls ({0} : Set (EuclideanSpace ℝ (Fin 1))) :=
    Dynamics.const_mem_admissibleControls (mem_singleton 0)
  obtain ⟨y, hy, huniq⟩ := cpds_existsUnique_solution hLP hLD isCompact_singleton
    (continuousOn_const : ContinuousOn oneMat {0}) (continuousOn_const : ContinuousOn oneMat {0})
    ht₀ hα y₀
  exact ⟨y, (isPDSSolutionOn_iff_isCPDSSolutionOn_const_one P D t₀ y₀ y).mpr hy,
    fun z hz ↦ huniq z ((isPDSSolutionOn_iff_isCPDSSolutionOn_const_one P D t₀ y₀ z).mp hz)⟩

end ExistenceAndUniqueness

end Papers.arxiv_2501_13085
