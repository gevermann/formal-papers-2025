module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius Herb, Felix Fritzen, "Accelerating
   Conjugate Gradient Solvers for Homogenization Problems with Unitary Neural Operators",
   arXiv:2508.02681, https://arxiv.org/abs/2508.02681v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2508_02681.GridAndNeuralOperators

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Thermal and Mechanical Homogenization PDEs, Mandel Basis, and Error Metrics

Formalization of representative volume element (RVE) geometry, opposite boundary faces, two-phase
microstructures, boundary conditions, linear heat conduction homogenization, 2D and 3D Mandel bases,
plane-strain embedding, linear elasticity homogenization with isotropic projectors and Lamé
stiffness tensors, and solver evaluation metrics from Sections 5, 6, and Appendix A of Julius Herb
and Felix Fritzen, *Accelerating Conjugate Gradient Solvers for Homogenization Problems with Unitary
Neural Operators* (`arXiv:2508.02681v2`, 2026-02-04), under standard Lean axioms.

## Main declarations

* **RVE geometry, faces, two-phase partitions, and BCs**: `rveDomain`, `rveDomain_nonempty`,
  `isCompact_rveDomain`, `volume_real_rveDomain_pos`, `rveFaceNeg`, `rveFacePos`, `rveFacePair`,
  `frontier_rveDomain`, `disjoint_rveFaceNeg_rveFacePos`, `add_smul_single_mem_rveFacePos`,
  `IsTwoPhasePartition`, `phaseIndicator`, `phaseIndicator_mem_zero_one`,
  `IsTwoPhasePartition.phaseIndicator_add_eq_one`, `phaseContrast`, `phaseContrast_pos`,
  `HasZeroMeanOn`, `IsHomogDirichletBC`, `IsPeriodicFaceBC`, `IsPeriodicBC`, `IsMixedBC`,
  `exists_nonzero_zeroMean_bc_fluctuation`.
* **Linear heat conduction homogenization**: `thermalTempDecomp`, `hasFDerivAt_thermalTempDecomp`,
  `fderiv_thermalTempDecomp`, `fourierHeatFlux`, `twoPhaseConductivity`,
  `isSymm_twoPhaseConductivity`, `posDef_twoPhaseConductivity`,
  `dotProduct_twoPhaseConductivity_mulVec_ge`, `dotProduct_twoPhaseConductivity_mulVec_le`,
  `thermalWeakBilin`, `thermalWeakLoad`, `thermalWeakBilin_comm`,
  `thermalWeakBilin_twoPhaseConductivity_ge`.
* **Mandel bases, plane strain, and linear elasticity**: `mandelBasis2D`,
  `frobenius_inner_mandelBasis2D`, `toMandel2D`, `fromMandel2D`, `norm_toMandel2D_of_isSymm`,
  `mandelBasis3D`, `frobenius_inner_mandelBasis3D`, `toMandel3D`, `fromMandel3D`,
  `norm_toMandel3D_of_isSymm`, `planeStrainEmbed`, `trace_planeStrainEmbed`,
  `norm_planeStrainEmbed`, `paperPIso1`, `paperPIso2`, `paperPIso1_add_paperPIso2`,
  `tensorComp_paperPIso1_three_self`, `tensorComp_paperPIso2_three_self`,
  `tensorComp_paperPIso1_paperPIso2_three`, `lameStiffnessTensor`,
  `applyMatrix_lameStiffnessTensor_of_isSymm`, `quadContract_lameStiffnessTensor_ge_of_isSymm`,
  `twoPhaseStiffnessTensor`, `quadContract_twoPhaseStiffnessTensor_ge_of_isSymm`, `mechDispDecomp`,
  `hasFDerivAt_mechDispDecomp`, `symmPart_toMatrix_mechDispDecomp`.
* **Error and preconditioner metrics**: `domainMean`, `nRMSE`, `nRMSE_self`, `nRMSE_nonneg`,
  `nRMSE_smul_pos`, `nRMSE_eq_zero_iff_ae_eq`, `precondEffectiveness`,
  `one_lt_precondEffectiveness_iff`, `exists_twoPhase_rve_benchmark`.

## Source correspondence

* `main.tex` (`arXiv:2508.02681v2`, 2026-02-04):
  * Section 5: `rveDomain`–`exists_nonzero_zeroMean_bc_fluctuation`.
  * Section 5.1: `thermalTempDecomp`–`thermalWeakBilin_twoPhaseConductivity_ge`.
  * Appendix A & Section 5.2:
    `mandelBasis2D`–`symmPart_toMatrix_mechDispDecomp`.
  * Section 6:
    `domainMean`–`exists_twoPhase_rve_benchmark`.

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2508_02681
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma frobenius_inner_smul_left_real {ι : Type*} [Fintype ι] (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
private lemma frobenius_inner_smul_right_real {ι : Type*} [Fintype ι] (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

/-! ### RVE Cube Geometry, Boundary Faces, Two-Phase Partitions, and Boundary Conditions -/
section RVEGeometry

/-- The $d$-dimensional RVE cube $\Omega = [-L_0 / 2, L_0 / 2]^d \subset \mathbb{R}^d$. -/
def rveDomain (d : ℕ) (L₀ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-L₀ / 2) (L₀ / 2)}
theorem rveDomain_def (d : ℕ) (L₀ : ℝ) :
    rveDomain d L₀ = {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-L₀ / 2) (L₀ / 2)} := by rfl
@[simp, grind =] theorem mem_rveDomain_iff {d : ℕ} {L₀ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ rveDomain d L₀ ↔ ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-L₀ / 2) (L₀ / 2) := Iff.rfl
private lemma rveDomain_eq_preimage (d : ℕ) (L₀ : ℝ) :
    rveDomain d L₀ = (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ) ⁻¹'
      Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-L₀ / 2) (L₀ / 2) := by
  ext x; simp only [rveDomain_def, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]; rfl
private lemma zero_mem_rveDomain {d : ℕ} {L₀ : ℝ} (hL : 0 ≤ L₀) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ rveDomain d L₀ := fun i ↦ by
  rw [WithLp.ofLp_zero, Pi.zero_apply, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
/-- For $0 < L_0$, the RVE cube `rveDomain d L₀` is nonempty. -/
theorem rveDomain_nonempty {d : ℕ} {L₀ : ℝ} (hL : 0 < L₀) : (rveDomain d L₀).Nonempty :=
  ⟨0, zero_mem_rveDomain hL.le⟩
/-- The RVE cube `rveDomain d L₀` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_rveDomain (d : ℕ) (L₀ : ℝ) : IsClosed (rveDomain d L₀) := by
  rw [rveDomain_eq_preimage]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage
    (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ).continuous
/-- The RVE cube `rveDomain d L₀` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_rveDomain (d : ℕ) (L₀ : ℝ) : IsCompact (rveDomain d L₀) := by
  rw [rveDomain_eq_preimage]
  exact (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
/-- Exact interior of `rveDomain d L₀` as the open cube $(-L_0 / 2, L_0 / 2)^d$. -/
theorem interior_rveDomain (d : ℕ) (L₀ : ℝ) :
    interior (rveDomain d L₀) = {x | ∀ i : Fin d, x.ofLp i ∈ Set.Ioo (-L₀ / 2) (L₀ / 2)} := by
  rw [rveDomain_eq_preimage, ← (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ).preimage_interior,
    interior_pi_set Set.finite_univ]
  ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, interior_Icc, Set.mem_ofPred_eq]; rfl
/-- For $0 < L_0$, `rveDomain d L₀` has strictly positive finite Lebesgue measure. -/
theorem volume_real_rveDomain_pos {d : ℕ} {L₀ : ℝ} (hL : 0 < L₀) :
    0 < (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).real
      (rveDomain d L₀) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (rveDomain d L₀) := by
    rw [interior_rveDomain]; intro i
    rw [WithLp.ofLp_zero, Pi.zero_apply, Set.mem_Ioo]; exact ⟨by linarith, by linarith⟩
  have hpos : 0 < MeasureTheory.volume (rveDomain d L₀) :=
    (isOpen_interior.measure_pos MeasureTheory.volume ⟨0, h0⟩).trans_le
      (MeasureTheory.measure_mono interior_subset)
  exact ENNReal.toReal_pos hpos.ne' (isCompact_rveDomain d L₀).measure_lt_top.ne
/-- Negative boundary face $\Gamma_i^- = \{x \in \partial \Omega \mid x_i = -L_0 / 2\}$. -/
def rveFaceNeg (d : ℕ) (L₀ : ℝ) (i : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ frontier (rveDomain d L₀) | x.ofLp i = -L₀ / 2}
theorem rveFaceNeg_def (d : ℕ) (L₀ : ℝ) (i : Fin d) :
    rveFaceNeg d L₀ i = {x ∈ frontier (rveDomain d L₀) | x.ofLp i = -L₀ / 2} := by rfl
/-- Positive boundary face $\Gamma_i^+ = \{x \in \partial \Omega \mid x_i = L_0 / 2\}$. -/
def rveFacePos (d : ℕ) (L₀ : ℝ) (i : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ frontier (rveDomain d L₀) | x.ofLp i = L₀ / 2}
theorem rveFacePos_def (d : ℕ) (L₀ : ℝ) (i : Fin d) :
    rveFacePos d L₀ i = {x ∈ frontier (rveDomain d L₀) | x.ofLp i = L₀ / 2} := by rfl
/-- Opposite boundary face pair $\Gamma_i^\pm = \Gamma_i^- \cup \Gamma_i^+$. -/
def rveFacePair (d : ℕ) (L₀ : ℝ) (i : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  rveFaceNeg d L₀ i ∪ rveFacePos d L₀ i
theorem rveFacePair_def (d : ℕ) (L₀ : ℝ) (i : Fin d) :
    rveFacePair d L₀ i = rveFaceNeg d L₀ i ∪ rveFacePos d L₀ i := by rfl

section FaceLemmas
variable {d : ℕ} {L₀ : ℝ} {i : Fin d} {x : EuclideanSpace ℝ (Fin d)}
@[simp, grind =] theorem mem_rveFaceNeg_iff :
    x ∈ rveFaceNeg d L₀ i ↔ x ∈ frontier (rveDomain d L₀) ∧ x.ofLp i = -L₀ / 2 := Iff.rfl
@[simp, grind =] theorem mem_rveFacePos_iff :
    x ∈ rveFacePos d L₀ i ↔ x ∈ frontier (rveDomain d L₀) ∧ x.ofLp i = L₀ / 2 := Iff.rfl
@[simp, grind =] theorem mem_rveFacePair_iff :
    x ∈ rveFacePair d L₀ i ↔ x ∈ rveFaceNeg d L₀ i ∨ x ∈ rveFacePos d L₀ i := Iff.rfl
/-- Characterization of `rveFaceNeg` via membership in `rveDomain` and coordinate equality. -/
theorem mem_rveFaceNeg_iff_mem_rveDomain :
    x ∈ rveFaceNeg d L₀ i ↔ x ∈ rveDomain d L₀ ∧ x.ofLp i = -L₀ / 2 := by
  rw [mem_rveFaceNeg_iff, frontier, (isClosed_rveDomain d L₀).closure_eq, interior_rveDomain]
  exact ⟨fun ⟨⟨hx, _⟩, hi⟩ ↦ ⟨hx, hi⟩, fun ⟨hx, hi⟩ ↦ ⟨⟨hx, fun h ↦ by linarith [(h i).1]⟩, hi⟩⟩
/-- Characterization of `rveFacePos` via membership in `rveDomain` and coordinate equality. -/
theorem mem_rveFacePos_iff_mem_rveDomain :
    x ∈ rveFacePos d L₀ i ↔ x ∈ rveDomain d L₀ ∧ x.ofLp i = L₀ / 2 := by
  rw [mem_rveFacePos_iff, frontier, (isClosed_rveDomain d L₀).closure_eq, interior_rveDomain]
  exact ⟨fun ⟨⟨hx, _⟩, hi⟩ ↦ ⟨hx, hi⟩, fun ⟨hx, hi⟩ ↦ ⟨⟨hx, fun h ↦ by linarith [(h i).2]⟩, hi⟩⟩
/-- Translating $x \in \Gamma_i^-$ by $L_0 e_i$ lands on the opposite face $\Gamma_i^+$. -/
theorem add_smul_single_mem_rveFacePos (hx : x ∈ rveFaceNeg d L₀ i) :
    x + L₀ • EuclideanSpace.single i 1 ∈ rveFacePos d L₀ i := by
  rw [mem_rveFaceNeg_iff_mem_rveDomain] at hx; rw [mem_rveFacePos_iff_mem_rveDomain]
  have hL0 : -L₀ / 2 ≤ L₀ / 2 := (hx.1 i).1.trans (hx.1 i).2
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, PiLp.ofLp_single,
      smul_eq_mul]
    by_cases hki : k = i
    · subst hki; rw [Pi.single_eq_same, mul_one, hx.2, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · rw [Pi.single_eq_of_ne hki, mul_zero, add_zero]; exact hx.1 k
  · rw [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, PiLp.ofLp_single,
      Pi.single_eq_same, smul_eq_mul, mul_one, hx.2]; ring
end FaceLemmas
/-- The boundary $\partial \Omega$ equals the union $\bigcup_i \Gamma_i^\pm$ of all face pairs. -/
theorem frontier_rveDomain (d : ℕ) (L₀ : ℝ) :
    frontier (rveDomain d L₀) = ⋃ i : Fin d, rveFacePair d L₀ i := by
  ext x; simp only [Set.mem_iUnion, mem_rveFacePair_iff, mem_rveFaceNeg_iff, mem_rveFacePos_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨_, h⟩ ↦ h.elim And.left And.left⟩
  have hx' := hx
  rw [frontier, (isClosed_rveDomain d L₀).closure_eq, interior_rveDomain, Set.mem_sdiff] at hx'
  rcases hx' with ⟨hdom, hnotint⟩
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_forall, not_and] at hnotint
  obtain ⟨i, hi⟩ := hnotint; have hIcc := Set.mem_Icc.mp (hdom i)
  by_cases hleft : x.ofLp i = -L₀ / 2
  · exact ⟨i, Or.inl ⟨hx, hleft⟩⟩
  · exact ⟨i, Or.inr ⟨hx, le_antisymm hIcc.2
      (le_of_not_gt (hi (lt_of_le_of_ne hIcc.1 (Ne.symm hleft))))⟩⟩
/-- For $0 < L_0$, the opposite faces `rveFaceNeg d L₀ i` and `rveFacePos d L₀ i` are disjoint. -/
theorem disjoint_rveFaceNeg_rveFacePos {d : ℕ} {L₀ : ℝ} (hL : 0 < L₀) (i : Fin d) :
    Disjoint (rveFaceNeg d L₀ i) (rveFacePos d L₀ i) :=
  Set.disjoint_left.mpr fun _ hneg hpos ↦ by linarith [hneg.2, hpos.2]
end RVEGeometry

section TwoPhasePartitions
variable {X : Type*}
/-- Disjoint two-phase material partition $\Omega = \Omega_0 \sqcup \Omega_1$. -/
def IsTwoPhasePartition (Ω Ω₀ Ω₁ : Set X) : Prop := Disjoint Ω₀ Ω₁ ∧ Ω₀ ∪ Ω₁ = Ω
theorem isTwoPhasePartition_def (Ω Ω₀ Ω₁ : Set X) :
    IsTwoPhasePartition Ω Ω₀ Ω₁ = (Disjoint Ω₀ Ω₁ ∧ Ω₀ ∪ Ω₁ = Ω) := by rfl
@[simp, grind =] theorem isTwoPhasePartition_iff {Ω Ω₀ Ω₁ : Set X} :
    IsTwoPhasePartition Ω Ω₀ Ω₁ ↔ Disjoint Ω₀ Ω₁ ∧ Ω₀ ∪ Ω₁ = Ω := Iff.rfl
/-- Characteristic indicator function $\chi_p : X \to \{0, 1\} \subset \mathbb{R}$ of a phase. -/
noncomputable def phaseIndicator (Ω_p : Set X) : X → ℝ := Set.indicator Ω_p 1
theorem phaseIndicator_def (Ω_p : Set X) : phaseIndicator Ω_p = Set.indicator Ω_p 1 := by rfl
@[simp, grind =] theorem phaseIndicator_apply_of_mem {Ω_p : Set X} {x : X} (hx : x ∈ Ω_p) :
    phaseIndicator Ω_p x = 1 := Set.indicator_of_mem hx 1
@[simp, grind =] theorem phaseIndicator_apply_of_notMem {Ω_p : Set X} {x : X} (hx : x ∉ Ω_p) :
    phaseIndicator Ω_p x = 0 := Set.indicator_of_notMem hx 1
/-- Every value of `phaseIndicator Ω_p` lies in `{0, 1}`. -/
theorem phaseIndicator_mem_zero_one (Ω_p : Set X) (x : X) :
    phaseIndicator Ω_p x ∈ ({0, 1} : Set ℝ) := by by_cases hx : x ∈ Ω_p <;> simp [hx]
/-- On a two-phase partition $\Omega = \Omega_0 \sqcup \Omega_1$, $\chi_0(x) + \chi_1(x) = 1$. -/
theorem IsTwoPhasePartition.phaseIndicator_add_eq_one {Ω Ω₀ Ω₁ : Set X}
    (h : IsTwoPhasePartition Ω Ω₀ Ω₁) {x : X} (hx : x ∈ Ω) :
    phaseIndicator Ω₀ x + phaseIndicator Ω₁ x = 1 := by
  rw [← h.2, Set.mem_union] at hx; rcases hx with hx0 | hx1
  · simp [hx0, Set.disjoint_left.mp h.1 hx0]
  · simp [hx1, Set.disjoint_right.mp h.1 hx1]
private lemma IsTwoPhasePartition.linear_comb_cases {Ω Ω₀ Ω₁ : Set X}
    (h : IsTwoPhasePartition Ω Ω₀ Ω₁) (a b : ℝ) {x : X} (hx : x ∈ Ω) :
    a * phaseIndicator Ω₀ x + b * phaseIndicator Ω₁ x = a ∨
      a * phaseIndicator Ω₀ x + b * phaseIndicator Ω₁ x = b := by
  rw [← h.2, Set.mem_union] at hx; rcases hx with hx0 | hx1
  · left; simp [hx0, Set.disjoint_left.mp h.1 hx0]
  · right; simp [hx1, Set.disjoint_right.mp h.1 hx1]
/-- Lower bound $\min(a, b) \le a \chi_0(x) + b \chi_1(x)$ on a two-phase domain. -/
theorem IsTwoPhasePartition.min_le_linear_comb {Ω Ω₀ Ω₁ : Set X}
    (h : IsTwoPhasePartition Ω Ω₀ Ω₁) (a b : ℝ) {x : X} (hx : x ∈ Ω) :
    min a b ≤ a * phaseIndicator Ω₀ x + b * phaseIndicator Ω₁ x := by
  rcases h.linear_comb_cases a b hx with h0 | h1
  · rw [h0]; exact min_le_left a b
  · rw [h1]; exact min_le_right a b
/-- Upper bound $a \chi_0(x) + b \chi_1(x) \le \max(a, b)$ on a two-phase domain. -/
theorem IsTwoPhasePartition.linear_comb_le_max {Ω Ω₀ Ω₁ : Set X}
    (h : IsTwoPhasePartition Ω Ω₀ Ω₁) (a b : ℝ) {x : X} (hx : x ∈ Ω) :
    a * phaseIndicator Ω₀ x + b * phaseIndicator Ω₁ x ≤ max a b := by
  rcases h.linear_comb_cases a b hx with h0 | h1
  · rw [h0]; exact le_max_left a b
  · rw [h1]; exact le_max_right a b
/-- Material phase contrast ratio $R = \kappa_0 / \kappa_1$. -/
noncomputable def phaseContrast (κ₀ κ₁ : ℝ) : ℝ := κ₀ / κ₁
theorem phaseContrast_def (κ₀ κ₁ : ℝ) : phaseContrast κ₀ κ₁ = κ₀ / κ₁ := by rfl
@[simp, grind =] theorem phaseContrast_apply (κ₀ κ₁ : ℝ) : phaseContrast κ₀ κ₁ = κ₀ / κ₁ := by rfl
/-- Strict positivity of the phase contrast $R = \kappa_0 / \kappa_1$ for positive phase moduli. -/
theorem phaseContrast_pos {κ₀ κ₁ : ℝ} (h₀ : 0 < κ₀) (h₁ : 0 < κ₁) :
    0 < phaseContrast κ₀ κ₁ := div_pos h₀ h₁
end TwoPhasePartitions

section ZeroMean
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Zero-mean integrable condition: `u` is integrable on `Ω` with respect to `ν` and
satisfies $\int_\Omega u(x)\,\mathrm{d}\nu(x) = 0$. -/
def HasZeroMeanOn (ν : MeasureTheory.Measure X) (Ω : Set X) (u : X → E) : Prop :=
  MeasureTheory.IntegrableOn u Ω ν ∧ ∫ x in Ω, u x ∂ν = 0
theorem hasZeroMeanOn_def (ν : MeasureTheory.Measure X) (Ω : Set X) (u : X → E) :
    HasZeroMeanOn ν Ω u = (MeasureTheory.IntegrableOn u Ω ν ∧ ∫ x in Ω, u x ∂ν = 0) := by rfl
@[grind =] theorem hasZeroMeanOn_iff {ν : MeasureTheory.Measure X} {Ω : Set X} {u : X → E} :
    HasZeroMeanOn ν Ω u ↔ MeasureTheory.IntegrableOn u Ω ν ∧ ∫ x in Ω, u x ∂ν = 0 := Iff.rfl
/-- Any field satisfying `HasZeroMeanOn ν Ω u` is integrable on `Ω` with respect to `ν`. -/
theorem HasZeroMeanOn.integrableOn {ν : MeasureTheory.Measure X} {Ω : Set X} {u : X → E}
    (h : HasZeroMeanOn ν Ω u) : MeasureTheory.IntegrableOn u Ω ν := h.1
/-- Any field satisfying `HasZeroMeanOn ν Ω u` has vanishing set integral on `Ω`. -/
theorem HasZeroMeanOn.integral_eq {ν : MeasureTheory.Measure X} {Ω : Set X} {u : X → E}
    (h : HasZeroMeanOn ν Ω u) : ∫ x in Ω, u x ∂ν = 0 := h.2
/-- Non-integrable fields cannot satisfy `HasZeroMeanOn`. -/
theorem not_hasZeroMeanOn_of_not_integrableOn {ν : MeasureTheory.Measure X} {Ω : Set X}
    {u : X → E} (hu : ¬ MeasureTheory.IntegrableOn u Ω ν) : ¬ HasZeroMeanOn ν Ω u :=
  fun h ↦ hu h.1
/-- The identically zero field has zero mean on every domain. -/
theorem hasZeroMeanOn_zero (ν : MeasureTheory.Measure X) (Ω : Set X) :
    HasZeroMeanOn ν Ω (fun _ ↦ (0 : E)) :=
  ⟨MeasureTheory.integrableOn_zero, by simp⟩
/-- Sum of two zero-mean integrable fields has zero mean. -/
theorem HasZeroMeanOn.add {ν : MeasureTheory.Measure X} {Ω : Set X} {u v : X → E}
    (hu : HasZeroMeanOn ν Ω u) (hv : HasZeroMeanOn ν Ω v) :
    HasZeroMeanOn ν Ω (fun x ↦ u x + v x) :=
  ⟨hu.1.add hv.1, by rw [MeasureTheory.integral_add hu.1 hv.1, hu.2, hv.2, add_zero]⟩
/-- Scalar multiple of a zero-mean integrable field has zero mean. -/
theorem HasZeroMeanOn.smul {ν : MeasureTheory.Measure X} {Ω : Set X} {u : X → E}
    (c : ℝ) (hu : HasZeroMeanOn ν Ω u) : HasZeroMeanOn ν Ω (fun x ↦ c • u x) :=
  ⟨hu.1.smul c, by rw [MeasureTheory.integral_smul, hu.2, smul_zero]⟩
end ZeroMean

section BoundaryConditions
/-- Homogeneous Dirichlet BC $\tilde{u}|_{\partial\Omega} = 0$ on `rveDomain d L₀`. -/
def IsHomogDirichletBC (d : ℕ) (L₀ : ℝ) {E : Type*} [Zero E]
    (u : EuclideanSpace ℝ (Fin d) → E) : Prop := ∀ x ∈ frontier (rveDomain d L₀), u x = 0
/-- Single-axis periodic BC $\tilde{u}(x + L_0 e_i) = \tilde{u}(x)$ for all $x \in \Gamma_i^-$. -/
def IsPeriodicFaceBC (d : ℕ) (L₀ : ℝ) (i : Fin d) {E : Type*}
    (u : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ x ∈ rveFaceNeg d L₀ i, u (x + L₀ • EuclideanSpace.single i 1) = u x
/-- Full periodic boundary condition across all $d$ coordinate axes of `rveDomain d L₀`. -/
def IsPeriodicBC (d : ℕ) (L₀ : ℝ) {E : Type*} (u : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ i : Fin d, IsPeriodicFaceBC d L₀ i u
/-- Mixed BC clamping $\Gamma_j^\pm$ to zero with periodicity along all axes $i \ne j$. -/
def IsMixedBC (d : ℕ) (L₀ : ℝ) (j : Fin d) {E : Type*} [Zero E]
    (u : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  (∀ i : Fin d, i ≠ j → IsPeriodicFaceBC d L₀ i u) ∧ (∀ x ∈ rveFacePair d L₀ j, u x = 0)

section BCLemmas
variable {d : ℕ} {L₀ : ℝ} {E : Type*}
theorem isHomogDirichletBC_def [Zero E] (u : EuclideanSpace ℝ (Fin d) → E) :
    IsHomogDirichletBC d L₀ u = (∀ x ∈ frontier (rveDomain d L₀), u x = 0) := by rfl
@[simp, grind =] theorem isHomogDirichletBC_iff [Zero E] {u : EuclideanSpace ℝ (Fin d) → E} :
    IsHomogDirichletBC d L₀ u ↔ ∀ x ∈ frontier (rveDomain d L₀), u x = 0 := Iff.rfl
theorem isPeriodicFaceBC_def (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → E) :
    IsPeriodicFaceBC d L₀ i u =
      (∀ x ∈ rveFaceNeg d L₀ i, u (x + L₀ • EuclideanSpace.single i 1) = u x) := by rfl
@[simp, grind =] theorem isPeriodicFaceBC_iff {i : Fin d} {u : EuclideanSpace ℝ (Fin d) → E} :
    IsPeriodicFaceBC d L₀ i u ↔
      ∀ x ∈ rveFaceNeg d L₀ i, u (x + L₀ • EuclideanSpace.single i 1) = u x := Iff.rfl
theorem isPeriodicBC_def (u : EuclideanSpace ℝ (Fin d) → E) :
    IsPeriodicBC d L₀ u = ∀ i : Fin d, IsPeriodicFaceBC d L₀ i u := by rfl
@[simp, grind =] theorem isPeriodicBC_iff {u : EuclideanSpace ℝ (Fin d) → E} :
    IsPeriodicBC d L₀ u ↔ ∀ i : Fin d, IsPeriodicFaceBC d L₀ i u := Iff.rfl
theorem isMixedBC_def (j : Fin d) [Zero E] (u : EuclideanSpace ℝ (Fin d) → E) :
    IsMixedBC d L₀ j u = ((∀ i : Fin d, i ≠ j → IsPeriodicFaceBC d L₀ i u) ∧
      (∀ x ∈ rveFacePair d L₀ j, u x = 0)) := by rfl
@[simp, grind =] theorem isMixedBC_iff {j : Fin d} [Zero E] {u : EuclideanSpace ℝ (Fin d) → E} :
    IsMixedBC d L₀ j u ↔ (∀ i : Fin d, i ≠ j → IsPeriodicFaceBC d L₀ i u) ∧
      (∀ x ∈ rveFacePair d L₀ j, u x = 0) := Iff.rfl
/-- Homogeneous Dirichlet BCs imply periodic BCs along every axis. -/
theorem IsHomogDirichletBC.isPeriodicBC [Zero E] {u : EuclideanSpace ℝ (Fin d) → E}
    (h : IsHomogDirichletBC d L₀ u) : IsPeriodicBC d L₀ u := fun _ _ hx ↦ by
  rw [h _ (add_smul_single_mem_rveFacePos hx).1, h _ hx.1]
/-- Homogeneous Dirichlet BCs imply mixed BCs for any clamped axis $j$. -/
theorem IsHomogDirichletBC.isMixedBC [Zero E] {u : EuclideanSpace ℝ (Fin d) → E}
    (h : IsHomogDirichletBC d L₀ u) (j : Fin d) : IsMixedBC d L₀ j u :=
  ⟨fun i _ ↦ h.isPeriodicBC i, fun x hx ↦ h x (hx.elim And.left And.left)⟩
/-- Non-zero smooth odd polynomial fluctuation $u(x) = x_0 \prod_i ((L_0 / 2)^2 - x_i^2)$ on
`rveDomain d L₀` jointly inhabiting zero mean and Dirichlet, periodic, and mixed BCs. -/
theorem exists_nonzero_zeroMean_bc_fluctuation [NeZero d] (hL : 0 < L₀) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ, Differentiable ℝ u ∧
      MeasureTheory.IntegrableOn u (rveDomain d L₀) MeasureTheory.volume ∧
      (∃ x ∈ rveDomain d L₀, u x ≠ 0) ∧
      HasZeroMeanOn MeasureTheory.volume (rveDomain d L₀) u ∧
      IsHomogDirichletBC d L₀ u ∧ IsPeriodicBC d L₀ u ∧ ∀ j : Fin d, IsMixedBC d L₀ j u := by
  let u : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ x.ofLp 0 * ∏ i : Fin d, ((L₀ / 2) ^ 2 - (x.ofLp i) ^ 2)
  have hcoord : ∀ k : Fin d, Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp k) :=
    fun k ↦ ((ContinuousLinearMap.proj k).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).toContinuousLinearMap).differentiable
  have hprod : Differentiable ℝ (∏ i : Fin d, fun x : EuclideanSpace ℝ (Fin d) ↦
      (L₀ / 2) ^ 2 - (x.ofLp i) ^ 2) :=
    Finset.prod_induction _ (Differentiable ℝ) (fun _ _ ha hb ↦ ha.mul hb) (differentiable_const 1)
      fun i _ ↦ (differentiable_const _).sub ((hcoord i).pow 2)
  have hp_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, ((L₀ / 2) ^ 2 - (x.ofLp i) ^ 2)) =
      ∏ i : Fin d, fun x : EuclideanSpace ℝ (Fin d) ↦ (L₀ / 2) ^ 2 - (x.ofLp i) ^ 2 := by
    ext x; simp [Finset.prod_apply]
  have hdiff : Differentiable ℝ u := (hcoord 0).mul (hp_eq ▸ hprod)
  have hint : MeasureTheory.IntegrableOn u (rveDomain d L₀) MeasureTheory.volume :=
    hdiff.continuous.continuousOn.integrableOn_compact (isCompact_rveDomain d L₀)
  have hdir : IsHomogDirichletBC d L₀ u := fun x hx ↦ by
    rw [frontier_rveDomain, Set.mem_iUnion] at hx; obtain ⟨i, hi⟩ := hx
    have hsq : (L₀ / 2) ^ 2 - (x.ofLp i) ^ 2 = 0 := by
      rcases hi with ⟨_, hi⟩ | ⟨_, hi⟩ <;> (rw [hi]; ring)
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hsq)
  have hmean : HasZeroMeanOn MeasureTheory.volume (rveDomain d L₀) u := by
    have hsymm : (⇑(LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))) ⁻¹'
        rveDomain d L₀ = rveDomain d L₀ := by
      ext x; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_neg, mem_rveDomain_iff,
        WithLp.ofLp_neg, Pi.neg_apply, Set.mem_Icc]
      exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp := (LinearIsometryEquiv.neg ℝ
      (E := EuclideanSpace ℝ (Fin d))).measurePreserving.setIntegral_preimage_emb
      (MeasurableEquiv.neg _).measurableEmbedding u (rveDomain d L₀)
    have hodd : ∀ x, u ((LinearIsometryEquiv.neg ℝ) x) = -u x := fun x ↦ by
      simp only [LinearIsometryEquiv.coe_neg, u, WithLp.ofLp_neg, Pi.neg_apply, neg_sq, neg_mul]
    rw [hsymm] at hmp; simp_rw [hodd] at hmp; rw [MeasureTheory.integral_neg] at hmp
    exact ⟨hint, by linarith⟩
  refine ⟨u, hdiff, hint, ⟨(L₀ / 4) • EuclideanSpace.single 0 1, fun i ↦ ?_, ?_⟩, hmean, hdir,
    hdir.isPeriodicBC, hdir.isMixedBC⟩
  · rw [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; rw [Pi.single_eq_same, mul_one, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
    · rw [Pi.single_eq_of_ne hi, mul_zero, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
  · refine (mul_pos ?_ (Finset.prod_pos fun i _ ↦ ?_)).ne'
    · rw [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul,
        mul_one]; linarith
    · rw [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, smul_eq_mul]
      by_cases hi : i = 0
      · subst hi; rw [Pi.single_eq_same, mul_one]; nlinarith
      · rw [Pi.single_eq_of_ne hi, mul_zero]; nlinarith
end BCLemmas
end BoundaryConditions

/-! ### Linear Heat Conduction Homogenization -/

section ThermalDecompAndFlux
variable {d : ℕ}
/-- Temperature decomposition $\bar{\vartheta} + \langle \bar{g}, x \rangle + \tilde{\vartheta}$. -/
noncomputable def thermalTempDecomp (θ_macro : ℝ) (g_macro : EuclideanSpace ℝ (Fin d))
    (θ_fluct : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  θ_macro + ⟪g_macro, x⟫_ℝ + θ_fluct x
theorem thermalTempDecomp_def (θ_macro : ℝ) (g_macro : EuclideanSpace ℝ (Fin d))
    (θ_fluct : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    thermalTempDecomp θ_macro g_macro θ_fluct x = θ_macro + ⟪g_macro, x⟫_ℝ + θ_fluct x := by rfl
@[simp, grind =] theorem thermalTempDecomp_apply (θ_macro : ℝ) (g_macro : EuclideanSpace ℝ (Fin d))
    (θ_fluct : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    thermalTempDecomp θ_macro g_macro θ_fluct x = θ_macro + ⟪g_macro, x⟫_ℝ + θ_fluct x := by rfl
/-- Fréchet derivative of `thermalTempDecomp` at $x$ is `innerSL ℝ g_macro + Dθ`. -/
theorem hasFDerivAt_thermalTempDecomp (θ_macro : ℝ) (g_macro : EuclideanSpace ℝ (Fin d))
    {θ_fluct : EuclideanSpace ℝ (Fin d) → ℝ} {Dθ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hθ : HasFDerivAt θ_fluct Dθ x) :
    HasFDerivAt (thermalTempDecomp θ_macro g_macro θ_fluct) (innerSL ℝ g_macro + Dθ) x :=
  (((innerSL ℝ g_macro).hasFDerivAt (x := x)).const_add θ_macro).add hθ
/-- Explicit `fderiv` formula for `thermalTempDecomp`. -/
theorem fderiv_thermalTempDecomp (θ_macro : ℝ) (g_macro : EuclideanSpace ℝ (Fin d))
    {θ_fluct : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hθ : DifferentiableAt ℝ θ_fluct x) : fderiv ℝ (thermalTempDecomp θ_macro g_macro θ_fluct) x =
      innerSL ℝ g_macro + fderiv ℝ θ_fluct x :=
  (hasFDerivAt_thermalTempDecomp θ_macro g_macro hθ.hasFDerivAt).fderiv
/-- Fourier's heat conduction law $q = -\kappa g$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def fourierHeatFlux (κ : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(κ.toEuclideanLin g)
theorem fourierHeatFlux_def (κ : Matrix (Fin d) (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    fourierHeatFlux κ g = -(κ.toEuclideanLin g) := by rfl
@[simp, grind =] theorem fourierHeatFlux_apply (κ : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (fourierHeatFlux κ g).ofLp i = -(κ *ᵥ g.ofLp) i := by
  rw [fourierHeatFlux_def, WithLp.ofLp_neg, Pi.neg_apply, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp]
@[simp, grind =] theorem fourierHeatFlux_zero (κ : Matrix (Fin d) (Fin d) ℝ) :
    fourierHeatFlux κ 0 = 0 := by simp [fourierHeatFlux_def]
/-- Additivity of Fourier's heat conduction law $q = -\kappa g$. -/
theorem fourierHeatFlux_add (κ : Matrix (Fin d) (Fin d) ℝ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin d)) :
    fourierHeatFlux κ (g₁ + g₂) = fourierHeatFlux κ g₁ + fourierHeatFlux κ g₂ := by
  rw [fourierHeatFlux_def, fourierHeatFlux_def, fourierHeatFlux_def, map_add, neg_add]
/-- Scalar homogeneity of Fourier's heat conduction law $q = -\kappa g$. -/
theorem fourierHeatFlux_smul (κ : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    fourierHeatFlux κ (c • g) = c • fourierHeatFlux κ g := by
  simp [fourierHeatFlux_def, map_smul, smul_neg]
end ThermalDecompAndFlux
section ThermalConductivity
variable {X : Type*} {d : ℕ}
/-- Phasewise-constant isotropic conductivity tensor $(\kappa_0 \chi_0 + \kappa_1 \chi_1) I_d$. -/
noncomputable def twoPhaseConductivity (Ω₀ Ω₁ : Set X) (κ₀ κ₁ : ℝ) (x : X) :
    Matrix (Fin d) (Fin d) ℝ :=
  (κ₀ * phaseIndicator Ω₀ x + κ₁ * phaseIndicator Ω₁ x) • (1 : Matrix (Fin d) (Fin d) ℝ)
theorem twoPhaseConductivity_def (Ω₀ Ω₁ : Set X) (κ₀ κ₁ : ℝ) (x : X) :
    twoPhaseConductivity (d := d) Ω₀ Ω₁ κ₀ κ₁ x =
      (κ₀ * phaseIndicator Ω₀ x + κ₁ * phaseIndicator Ω₁ x) • 1 := by rfl
@[simp, grind =] theorem twoPhaseConductivity_apply (Ω₀ Ω₁ : Set X) (κ₀ κ₁ : ℝ) (x : X)
    (i j : Fin d) : twoPhaseConductivity (d := d) Ω₀ Ω₁ κ₀ κ₁ x i j =
      (κ₀ * phaseIndicator Ω₀ x + κ₁ * phaseIndicator Ω₁ x) * (1 : Matrix (Fin d) (Fin d) ℝ) i j :=
  by rfl
/-- Symmetry of `twoPhaseConductivity` at every point. -/
theorem isSymm_twoPhaseConductivity (Ω₀ Ω₁ : Set X) (κ₀ κ₁ : ℝ) (x : X) :
    (twoPhaseConductivity (d := d) Ω₀ Ω₁ κ₀ κ₁ x).IsSymm := Matrix.isSymm_one.smul _
/-- Positive definiteness of `twoPhaseConductivity` on $\Omega$ for $\kappa_0, \kappa_1 > 0$. -/
theorem posDef_twoPhaseConductivity {Ω Ω₀ Ω₁ : Set X} (hpart : IsTwoPhasePartition Ω Ω₀ Ω₁)
    {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁) {x : X} (hx : x ∈ Ω) :
    (twoPhaseConductivity (d := d) Ω₀ Ω₁ κ₀ κ₁ x).PosDef :=
  Matrix.PosDef.one.smul ((lt_min hκ₀ hκ₁).trans_le (hpart.min_le_linear_comb κ₀ κ₁ hx))
/-- Sharp uniform ellipticity lower bound on $\Omega$. -/
theorem dotProduct_twoPhaseConductivity_mulVec_ge {Ω Ω₀ Ω₁ : Set X}
    (hpart : IsTwoPhasePartition Ω Ω₀ Ω₁) (κ₀ κ₁ : ℝ) {x : X} (hx : x ∈ Ω) (g : Fin d → ℝ) :
    min κ₀ κ₁ * (g ⬝ᵥ g) ≤ g ⬝ᵥ (twoPhaseConductivity Ω₀ Ω₁ κ₀ κ₁ x *ᵥ g) := by
  rw [twoPhaseConductivity_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hpart.min_le_linear_comb κ₀ κ₁ hx)
    (dotProduct_self_star_nonneg g)
/-- Sharp uniform ellipticity upper bound on $\Omega$. -/
theorem dotProduct_twoPhaseConductivity_mulVec_le {Ω Ω₀ Ω₁ : Set X}
    (hpart : IsTwoPhasePartition Ω Ω₀ Ω₁) (κ₀ κ₁ : ℝ) {x : X} (hx : x ∈ Ω) (g : Fin d → ℝ) :
    g ⬝ᵥ (twoPhaseConductivity Ω₀ Ω₁ κ₀ κ₁ x *ᵥ g) ≤ max κ₀ κ₁ * (g ⬝ᵥ g) := by
  rw [twoPhaseConductivity_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hpart.linear_comb_le_max κ₀ κ₁ hx)
    (dotProduct_self_star_nonneg g)
/-- Explicit formula for `fourierHeatFlux` under the two-phase isotropic conductivity tensor. -/
theorem fourierHeatFlux_twoPhaseConductivity (Ω₀ Ω₁ : Set X) (κ₀ κ₁ : ℝ) (x : X)
    (g : EuclideanSpace ℝ (Fin d)) :
    fourierHeatFlux (twoPhaseConductivity (d := d) Ω₀ Ω₁ κ₀ κ₁ x) g =
      -((κ₀ * phaseIndicator Ω₀ x + κ₁ * phaseIndicator Ω₁ x) • g) := by
  ext i
  simp [fourierHeatFlux_apply, twoPhaseConductivity_def, Matrix.smul_mulVec, Matrix.one_mulVec]
/-- Euclidean $\ell^2$ norm of `fourierHeatFlux` under the two-phase isotropic conductivity. -/
theorem norm_fourierHeatFlux_twoPhaseConductivity (Ω₀ Ω₁ : Set X) (κ₀ κ₁ : ℝ) (x : X)
    (g : EuclideanSpace ℝ (Fin d)) :
    ‖fourierHeatFlux (twoPhaseConductivity (d := d) Ω₀ Ω₁ κ₀ κ₁ x) g‖ =
      |κ₀ * phaseIndicator Ω₀ x + κ₁ * phaseIndicator Ω₁ x| * ‖g‖ := by
  rw [fourierHeatFlux_twoPhaseConductivity, norm_neg, norm_smul, Real.norm_eq_abs]
end ThermalConductivity

section ThermalWeakIntegral
variable {X : Type*} [MeasurableSpace X] {d : ℕ}
/-- Weak thermal homogenization bilinear form on gradient fields over $(\Omega, \nu)$. -/
noncomputable def thermalWeakBilin (ν : MeasureTheory.Measure X) (Ω : Set X)
    (κ : X → Matrix (Fin d) (Fin d) ℝ) (grad_u grad_w : X → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in Ω, ⟪grad_w x, (κ x).toEuclideanLin (grad_u x)⟫_ℝ ∂ν
theorem thermalWeakBilin_def (ν : MeasureTheory.Measure X) (Ω : Set X)
    (κ : X → Matrix (Fin d) (Fin d) ℝ) (grad_u grad_w : X → EuclideanSpace ℝ (Fin d)) :
    thermalWeakBilin ν Ω κ grad_u grad_w =
      ∫ x in Ω, ⟪grad_w x, (κ x).toEuclideanLin (grad_u x)⟫_ℝ ∂ν := by rfl
/-- Weak thermal homogenization load functional induced by macroscopic gradient $\bar{g}$. -/
noncomputable def thermalWeakLoad (ν : MeasureTheory.Measure X) (Ω : Set X)
    (κ : X → Matrix (Fin d) (Fin d) ℝ) (g_macro : EuclideanSpace ℝ (Fin d))
    (grad_w : X → EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∫ x in Ω, ⟪grad_w x, (κ x).toEuclideanLin g_macro⟫_ℝ ∂ν
theorem thermalWeakLoad_def (ν : MeasureTheory.Measure X) (Ω : Set X)
    (κ : X → Matrix (Fin d) (Fin d) ℝ) (g_macro : EuclideanSpace ℝ (Fin d))
    (grad_w : X → EuclideanSpace ℝ (Fin d)) :
    thermalWeakLoad ν Ω κ g_macro grad_w =
      -∫ x in Ω, ⟪grad_w x, (κ x).toEuclideanLin g_macro⟫_ℝ ∂ν := by rfl
/-- Reformulation of `thermalWeakLoad` directly in terms of `fourierHeatFlux`. -/
theorem thermalWeakLoad_eq_integral_inner_fourierHeatFlux (ν : MeasureTheory.Measure X)
    (Ω : Set X) (κ : X → Matrix (Fin d) (Fin d) ℝ)
    (g_macro : EuclideanSpace ℝ (Fin d)) (grad_w : X → EuclideanSpace ℝ (Fin d)) :
    thermalWeakLoad ν Ω κ g_macro grad_w =
      ∫ x in Ω, ⟪grad_w x, fourierHeatFlux (κ x) g_macro⟫_ℝ ∂ν := by
  simp [thermalWeakLoad_def, fourierHeatFlux_def, inner_neg_right, MeasureTheory.integral_neg]
private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix (Fin d) (Fin d) ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) : ⟪w, M.toEuclideanLin v⟫_ℝ = w.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mul_comm]
/-- Symmetry of `thermalWeakBilin` when $\kappa(x)$ is symmetric across $\Omega$. -/
theorem thermalWeakBilin_comm (ν : MeasureTheory.Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω)
    {κ : X → Matrix (Fin d) (Fin d) ℝ} (hκ : ∀ x ∈ Ω, (κ x).IsSymm)
    (grad_u grad_w : X → EuclideanSpace ℝ (Fin d)) :
    thermalWeakBilin ν Ω κ grad_u grad_w = thermalWeakBilin ν Ω κ grad_w grad_u := by
  refine MeasureTheory.setIntegral_congr_fun hΩ fun x hx ↦ ?_
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct, ← (hκ x hx).eq]
  exact (Matrix.dotProduct_transpose_mulVec (κ x) (grad_w x).ofLp (grad_u x).ofLp).trans
    (by rw [(hκ x hx).eq])
/-- Uniform $L^2$-gradient coercivity of `thermalWeakBilin` for `twoPhaseConductivity`. -/
theorem thermalWeakBilin_twoPhaseConductivity_ge (ν : MeasureTheory.Measure X)
    {Ω Ω₀ Ω₁ : Set X} (hΩ : MeasurableSet Ω) (hpart : IsTwoPhasePartition Ω Ω₀ Ω₁) (κ₀ κ₁ : ℝ)
    {grad_u : X → EuclideanSpace ℝ (Fin d)}
    (hint_norm : MeasureTheory.IntegrableOn (fun x ↦ ‖grad_u x‖ ^ 2) Ω ν)
    (hint_bilin : MeasureTheory.IntegrableOn
      (fun x ↦ ⟪grad_u x, (twoPhaseConductivity Ω₀ Ω₁ κ₀ κ₁ x).toEuclideanLin (grad_u x)⟫_ℝ)
      Ω ν) :
    min κ₀ κ₁ * ∫ x in Ω, ‖grad_u x‖ ^ 2 ∂ν ≤
      thermalWeakBilin ν Ω (twoPhaseConductivity Ω₀ Ω₁ κ₀ κ₁) grad_u grad_u := by
  rw [← MeasureTheory.integral_const_mul, thermalWeakBilin_def]
  refine MeasureTheory.setIntegral_mono_on (hint_norm.const_mul (min κ₀ κ₁)) hint_bilin hΩ
    fun x hx ↦ ?_
  have hnorm : ‖grad_u x‖ ^ 2 = (grad_u x).ofLp ⬝ᵥ (grad_u x).ofLp := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hnorm, inner_toEuclideanLin_eq_dotProduct]
  exact dotProduct_twoPhaseConductivity_mulVec_ge hpart κ₀ κ₁ hx (grad_u x).ofLp
end ThermalWeakIntegral

/-! ### Mandel Basis, Plane Strain Embedding, and Linear Elasticity Homogenization -/

section MandelAndPlaneStrain
private noncomputable def toMandelGen {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun ε := WithLp.toLp 2 fun p ↦ ⟪B p, ε⟫_ℝ
  map_add' _ _ := by ext p; simp [inner_add_right]
  map_smul' c a := by
    ext p; change ⟪B p, c • a⟫_ℝ = c * ⟪B p, a⟫_ℝ; exact frobenius_inner_smul_right_real c (B p) a
private noncomputable def fromMandelGen {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun v := ∑ p : Fin m, v.ofLp p • B p
  map_add' _ _ := by simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]
private lemma isSymm_fromMandelGen {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ p, (B p).IsSymm) (v : EuclideanSpace ℝ (Fin m)) : (fromMandelGen B v).IsSymm := by
  rw [Matrix.IsSymm]; change (∑ p : Fin m, v.ofLp p • B p)ᵀ = ∑ p : Fin m, v.ofLp p • B p
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.transpose_smul, (hB p).eq]
private lemma toMandelGen_fromMandelGen {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (horth : ∀ p q, ⟪B p, B q⟫_ℝ = if p = q then 1 else 0) (v : EuclideanSpace ℝ (Fin m)) :
    toMandelGen B (fromMandelGen B v) = v := by
  ext p; change ⟪B p, ∑ q : Fin m, v.ofLp q • B q⟫_ℝ = v.ofLp p; rw [inner_sum]
  have hterm : ∀ q : Fin m, ⟪B p, v.ofLp q • B q⟫_ℝ = if p = q then v.ofLp q else 0 := fun q ↦ by
    rw [frobenius_inner_smul_right_real, horth p q]; split_ifs <;> ring
  simp [hterm]
private lemma norm_fromMandelGen {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (horth : ∀ p q, ⟪B p, B q⟫_ℝ = if p = q then 1 else 0) (v : EuclideanSpace ℝ (Fin m)) :
    ‖fromMandelGen B v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  change ⟪∑ p : Fin m, v.ofLp p • B p, ∑ q : Fin m, v.ofLp q • B q⟫_ℝ = _
  rw [sum_inner]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [inner_sum]
  have h : ∀ q : Fin m, ⟪v.ofLp p • B p, v.ofLp q • B q⟫_ℝ =
      if p = q then v.ofLp q * v.ofLp p else 0 := fun q ↦ by
    rw [frobenius_inner_smul_left_real, frobenius_inner_smul_right_real, horth p q]
    split_ifs <;> ring
  simp [h, sq]
private lemma sqrt_two_half_sq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
  calc Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 ^ 2 / 4 := by ring
    _ = 1 / 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
private lemma sqrt_two_half_symm (a b : ℝ) :
    (Real.sqrt 2 / 2 * a + Real.sqrt 2 / 2 * b) * (Real.sqrt 2 / 2) = 2⁻¹ * a + 2⁻¹ * b := by
  calc (Real.sqrt 2 / 2 * a + Real.sqrt 2 / 2 * b) * (Real.sqrt 2 / 2)
      = Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) * (a + b) := by ring
    _ = 1 / 2 * (a + b) := by rw [sqrt_two_half_sq]
    _ = 2⁻¹ * a + 2⁻¹ * b := by ring
private lemma inv_two_add_self (a : ℝ) : (2 : ℝ)⁻¹ * a + 2⁻¹ * a = a := by ring

/-- Two-dimensional orthonormal Mandel basis $\{B^{(1)}, B^{(2)}, B^{(3)}\}$. -/
noncomputable def mandelBasis2D : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![1, 0], ![0, 0]]
  | 1 => Matrix.of ![![0, 0], ![0, 1]]
  | 2 => Matrix.of ![![0, Real.sqrt 2 / 2], ![Real.sqrt 2 / 2, 0]]
/-- Symmetry of every 2D Mandel basis matrix `mandelBasis2D p`. -/
theorem isSymm_mandelBasis2D (p : Fin 3) : (mandelBasis2D p).IsSymm := by
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [mandelBasis2D]
/-- Exact Frobenius orthonormality $\langle B^{(p)}, B^{(q)} \rangle = \delta_{pq}$ in 2D. -/
theorem frobenius_inner_mandelBasis2D (p q : Fin 3) :
    ⟪mandelBasis2D p, mandelBasis2D q⟫_ℝ = if p = q then 1 else 0 := by
  have hhalf : (2 : ℝ)⁻¹ + 2⁻¹ = 1 := by norm_num
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  fin_cases p <;> fin_cases q <;> simp [Fin.sum_univ_two, mandelBasis2D, sqrt_two_half_sq, hhalf]
/-- Linear Mandel coordinate projection $\mathbb{R}^{2 \times 2} \to \mathbb{R}^3$. -/
noncomputable def toMandel2D : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  toMandelGen mandelBasis2D
theorem toMandel2D_apply (ε : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 3) :
    (toMandel2D ε).ofLp p = ⟪mandelBasis2D p, ε⟫_ℝ := by rfl
/-- Linear Mandel tensor reconstruction $\mathbb{R}^3 \to \mathbb{R}^{2 \times 2}$. -/
noncomputable def fromMandel2D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  fromMandelGen mandelBasis2D
theorem fromMandel2D_def (v : EuclideanSpace ℝ (Fin 3)) :
    fromMandel2D v = ∑ p : Fin 3, v.ofLp p • mandelBasis2D p := by rfl
/-- Every matrix reconstructed by `fromMandel2D` is symmetric. -/
theorem isSymm_fromMandel2D (v : EuclideanSpace ℝ (Fin 3)) : (fromMandel2D v).IsSymm :=
  isSymm_fromMandelGen isSymm_mandelBasis2D v
/-- Left-inverse identity `toMandel2D (fromMandel2D v) = v` on $\mathbb{R}^3$. -/
@[simp, grind =] theorem toMandel2D_fromMandel2D (v : EuclideanSpace ℝ (Fin 3)) :
    toMandel2D (fromMandel2D v) = v := toMandelGen_fromMandelGen frobenius_inner_mandelBasis2D v
/-- `fromMandel2D (toMandel2D ε)` extracts `Matrix.infinitesimalStrain ε`. -/
theorem fromMandel2D_toMandel2D_eq_infinitesimalStrain (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    fromMandel2D (toMandel2D ε) = Matrix.infinitesimalStrain ε := by
  ext i j
  simp only [fromMandel2D_def, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
    toMandel2D_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, smul_eq_mul,
    Matrix.infinitesimalStrain_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.isValue, mandelBasis2D, sqrt_two_half_symm, mul_add, inv_two_add_self, add_comm]
/-- Right-inverse identity `fromMandel2D (toMandel2D ε) = ε` on symmetric $2 \times 2$ matrices. -/
theorem fromMandel2D_toMandel2D_of_isSymm {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε.IsSymm) :
    fromMandel2D (toMandel2D ε) = ε := by
  rw [fromMandel2D_toMandel2D_eq_infinitesimalStrain,
    Matrix.infinitesimalStrain_eq_self_of_isSymm hε]
/-- Exact Frobenius–Euclidean norm isometry `‖fromMandel2D v‖ = ‖v‖`. -/
@[simp, grind =] theorem norm_fromMandel2D (v : EuclideanSpace ℝ (Fin 3)) :
    ‖fromMandel2D v‖ = ‖v‖ := norm_fromMandelGen frobenius_inner_mandelBasis2D v
/-- Exact Frobenius–Euclidean norm preservation `‖toMandel2D ε‖ = ‖ε‖` on symmetric matrices. -/
theorem norm_toMandel2D_of_isSymm {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε.IsSymm) :
    ‖toMandel2D ε‖ = ‖ε‖ := by
  conv_rhs => rw [← fromMandel2D_toMandel2D_of_isSymm hε, norm_fromMandel2D]

/-- Three-dimensional orthonormal Mandel basis $\{B^{(1)}, \dots, B^{(6)}\}$. -/
noncomputable def mandelBasis3D : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  | 1 => Matrix.of ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  | 2 => Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
  | 3 => Matrix.of ![![0, Real.sqrt 2 / 2, 0], ![Real.sqrt 2 / 2, 0, 0], ![0, 0, 0]]
  | 4 => Matrix.of ![![0, 0, Real.sqrt 2 / 2], ![0, 0, 0], ![Real.sqrt 2 / 2, 0, 0]]
  | 5 => Matrix.of ![![0, 0, 0], ![0, 0, Real.sqrt 2 / 2], ![0, Real.sqrt 2 / 2, 0]]
/-- Symmetry of every 3D Mandel basis matrix `mandelBasis3D p`. -/
theorem isSymm_mandelBasis3D (p : Fin 6) : (mandelBasis3D p).IsSymm := by
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [mandelBasis3D]
/-- Exact Frobenius orthonormality $\langle B^{(p)}, B^{(q)} \rangle = \delta_{pq}$ in 3D. -/
theorem frobenius_inner_mandelBasis3D (p q : Fin 6) :
    ⟪mandelBasis3D p, mandelBasis3D q⟫_ℝ = if p = q then 1 else 0 := by
  have hhalf : (2 : ℝ)⁻¹ + 2⁻¹ = 1 := by norm_num
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  fin_cases p <;> fin_cases q <;> simp [Fin.sum_univ_three, mandelBasis3D, sqrt_two_half_sq, hhalf]
/-- Linear Mandel coordinate projection $\mathbb{R}^{3 \times 3} \to \mathbb{R}^6$. -/
noncomputable def toMandel3D : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) :=
  toMandelGen mandelBasis3D
theorem toMandel3D_apply (ε : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 6) :
    (toMandel3D ε).ofLp p = ⟪mandelBasis3D p, ε⟫_ℝ := by rfl
/-- Linear Mandel tensor reconstruction $\mathbb{R}^6 \to \mathbb{R}^{3 \times 3}$. -/
noncomputable def fromMandel3D : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  fromMandelGen mandelBasis3D
theorem fromMandel3D_def (v : EuclideanSpace ℝ (Fin 6)) :
    fromMandel3D v = ∑ p : Fin 6, v.ofLp p • mandelBasis3D p := by rfl
/-- Every matrix reconstructed by `fromMandel3D` is symmetric. -/
theorem isSymm_fromMandel3D (v : EuclideanSpace ℝ (Fin 6)) : (fromMandel3D v).IsSymm :=
  isSymm_fromMandelGen isSymm_mandelBasis3D v
/-- Left-inverse identity `toMandel3D (fromMandel3D v) = v` on $\mathbb{R}^6$. -/
@[simp, grind =] theorem toMandel3D_fromMandel3D (v : EuclideanSpace ℝ (Fin 6)) :
    toMandel3D (fromMandel3D v) = v := toMandelGen_fromMandelGen frobenius_inner_mandelBasis3D v
/-- `fromMandel3D (toMandel3D ε)` extracts `Matrix.infinitesimalStrain ε`. -/
theorem fromMandel3D_toMandel3D_eq_infinitesimalStrain (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    fromMandel3D (toMandel3D ε) = Matrix.infinitesimalStrain ε := by
  have h10 : (2 : ℝ)⁻¹ * ε 1 0 + 2⁻¹ * ε 0 1 = 2⁻¹ * ε 0 1 + 2⁻¹ * ε 1 0 := add_comm _ _
  have h20 : (2 : ℝ)⁻¹ * ε 2 0 + 2⁻¹ * ε 0 2 = 2⁻¹ * ε 0 2 + 2⁻¹ * ε 2 0 := add_comm _ _
  have h21 : (2 : ℝ)⁻¹ * ε 2 1 + 2⁻¹ * ε 1 2 = 2⁻¹ * ε 1 2 + 2⁻¹ * ε 2 1 := add_comm _ _
  ext i j
  simp only [fromMandel3D_def, Fin.sum_univ_six, Matrix.add_apply, Matrix.smul_apply,
    toMandel3D_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three, smul_eq_mul,
    Matrix.infinitesimalStrain_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.isValue, mandelBasis3D, sqrt_two_half_symm, mul_add, inv_two_add_self, h10, h20, h21]
/-- Right-inverse identity `fromMandel3D (toMandel3D ε) = ε` on symmetric $3 \times 3$ matrices. -/
theorem fromMandel3D_toMandel3D_of_isSymm {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    fromMandel3D (toMandel3D ε) = ε := by
  rw [fromMandel3D_toMandel3D_eq_infinitesimalStrain,
    Matrix.infinitesimalStrain_eq_self_of_isSymm hε]
/-- Exact Frobenius–Euclidean norm isometry `‖fromMandel3D v‖ = ‖v‖`. -/
@[simp, grind =] theorem norm_fromMandel3D (v : EuclideanSpace ℝ (Fin 6)) :
    ‖fromMandel3D v‖ = ‖v‖ := norm_fromMandelGen frobenius_inner_mandelBasis3D v
/-- Exact Frobenius–Euclidean norm preservation `‖toMandel3D ε‖ = ‖ε‖` on symmetric matrices. -/
theorem norm_toMandel3D_of_isSymm {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    ‖toMandel3D ε‖ = ‖ε‖ := by
  conv_rhs => rw [← fromMandel3D_toMandel3D_of_isSymm hε, norm_fromMandel3D]

/-- Plane-strain linear embedding $\mathbb{R}^{2 \times 2} \to \mathbb{R}^{3 \times 3}$ with
vanishing out-of-plane entries. -/
def planeStrainEmbed : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun ε := Matrix.of ![![ε 0 0, ε 0 1, 0], ![ε 1 0, ε 1 1, 0], ![0, 0, 0]]
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
theorem planeStrainEmbed_def (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε = Matrix.of ![![ε 0 0, ε 0 1, 0], ![ε 1 0, ε 1 1, 0], ![0, 0, 0]] := by rfl
@[simp, grind =] theorem planeStrainEmbed_apply_castSucc (ε : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) : planeStrainEmbed ε i.castSucc j.castSucc = ε i j := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp, grind =] theorem planeStrainEmbed_apply_two_two (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε 2 2 = 0 := by rfl
@[simp, grind =] theorem planeStrainEmbed_apply_zero_two (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε 0 2 = 0 := by rfl
@[simp, grind =] theorem planeStrainEmbed_apply_two_zero (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε 2 0 = 0 := by rfl
@[simp, grind =] theorem planeStrainEmbed_apply_one_two (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε 1 2 = 0 := by rfl
@[simp, grind =] theorem planeStrainEmbed_apply_two_one (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε 2 1 = 0 := by rfl
/-- `planeStrainEmbed` preserves symmetry of $2 \times 2$ strain tensors. -/
theorem isSymm_planeStrainEmbed {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε.IsSymm) :
    (planeStrainEmbed ε).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planeStrainEmbed_def, hε.apply 0 1]
/-- `planeStrainEmbed` preserves the matrix trace. -/
@[simp, grind =] theorem trace_planeStrainEmbed (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    (planeStrainEmbed ε).trace = ε.trace := by
  simp [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, planeStrainEmbed_def]
private lemma frobenius_inner_planeStrainEmbed (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪planeStrainEmbed A, planeStrainEmbed B⟫_ℝ = ⟪A, B⟫_ℝ := by
  simp [Fin.sum_univ_three, Fin.sum_univ_two, planeStrainEmbed_def]
/-- `planeStrainEmbed` is an exact Frobenius-norm isometry. -/
@[simp, grind =] theorem norm_planeStrainEmbed (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖planeStrainEmbed ε‖ = ‖ε‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, frobenius_inner_planeStrainEmbed]
end MandelAndPlaneStrain

section MechanicalProjectorsAndLame
/-- Isotropic fourth-order tensor $\mathbb{P}_1^{\mathrm{iso}} = \frac{1}{3}\,I_d \otimes I_d$. -/
noncomputable def paperPIso1 (d : ℕ) : Elasticity.FourthOrderTensor (Fin d) :=
  (1 / 3 : ℝ) • Elasticity.outerProd (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)
theorem paperPIso1_def (d : ℕ) : paperPIso1 d = (1 / 3 : ℝ) •
    Elasticity.outerProd (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl
/-- Complementary fourth-order tensor $\mathbb{P}_2^{\mathrm{iso}} = \mathbb{I}^{\mathrm{s}} -
\mathbb{P}_1^{\mathrm{iso}}$. -/
noncomputable def paperPIso2 (d : ℕ) : Elasticity.FourthOrderTensor (Fin d) :=
  Elasticity.symmIdentity - paperPIso1 d
theorem paperPIso2_def (d : ℕ) : paperPIso2 d = Elasticity.symmIdentity - paperPIso1 d := by rfl
/-- Partition of the symmetric fourth-order identity `paperPIso1 d + paperPIso2 d`. -/
@[simp, grind =] theorem paperPIso1_add_paperPIso2 (d : ℕ) :
    paperPIso1 d + paperPIso2 d =
      (Elasticity.symmIdentity : Elasticity.FourthOrderTensor (Fin d)) := add_sub_cancel _ _
private lemma paperPIso1_three_eq :
    paperPIso1 3 = (Elasticity.sphericalProjector : Elasticity.FourthOrderTensor (Fin 3)) := by
  rw [paperPIso1_def, Elasticity.sphericalProjector_def, Fintype.card_fin]; norm_num
private lemma paperPIso2_three_eq :
    paperPIso2 3 = (Elasticity.deviatoricProjector : Elasticity.FourthOrderTensor (Fin 3)) := by
  rw [paperPIso2_def, Elasticity.deviatoricProjector_def, paperPIso1_three_eq]
/-- In dimension $d = 3$, $\mathbb{P}_1^{\mathrm{iso}}$ is idempotent under double contraction. -/
@[simp, grind =] theorem tensorComp_paperPIso1_three_self :
    Elasticity.tensorComp (paperPIso1 3) (paperPIso1 3) = paperPIso1 3 := by
  rw [paperPIso1_three_eq]; exact Elasticity.tensorComp_sphericalProjector_self
/-- In dimension $d = 3$, $\mathbb{P}_2^{\mathrm{iso}}$ is idempotent under double contraction. -/
@[simp, grind =] theorem tensorComp_paperPIso2_three_self :
    Elasticity.tensorComp (paperPIso2 3) (paperPIso2 3) = paperPIso2 3 := by
  rw [paperPIso2_three_eq]; exact Elasticity.tensorComp_deviatoricProjector_self
/-- In dimension $d = 3$, $\mathbb{P}_1^{\mathrm{iso}} : \mathbb{P}_2^{\mathrm{iso}} = 0$. -/
@[simp, grind =] theorem tensorComp_paperPIso1_paperPIso2_three :
    Elasticity.tensorComp (paperPIso1 3) (paperPIso2 3) = 0 := by
  rw [paperPIso1_three_eq, paperPIso2_three_eq]
  exact Elasticity.tensorComp_sphericalProjector_deviatoricProjector
/-- Isotropic Lamé stiffness tensor $\mathbb{D} = 3 \lambda\,\mathbb{P}_1^{\mathrm{iso}} +
2 \mu\,\mathbb{I}^{\mathrm{s}}$. -/
noncomputable def lameStiffnessTensor (d : ℕ) (lam mu : ℝ) :
    Elasticity.FourthOrderTensor (Fin d) :=
  (3 * lam) • paperPIso1 d + (2 * mu) • Elasticity.symmIdentity
theorem lameStiffnessTensor_def (d : ℕ) (lam mu : ℝ) :
    lameStiffnessTensor d lam mu =
      (3 * lam) • paperPIso1 d + (2 * mu) • Elasticity.symmIdentity := by rfl
/-- Minor index symmetry of `lameStiffnessTensor d lam mu`. -/
theorem hasMinorSymm_lameStiffnessTensor (d : ℕ) (lam mu : ℝ) :
    Elasticity.HasMinorSymm (lameStiffnessTensor d lam mu) :=
  Elasticity.hasMinorSymm_add
    (Elasticity.hasMinorSymm_smul _ (Elasticity.hasMinorSymm_smul _
      (Elasticity.hasMinorSymm_outerProd Matrix.isSymm_one Matrix.isSymm_one)))
    (Elasticity.hasMinorSymm_smul _ Elasticity.hasMinorSymm_symmIdentity)
/-- Major index symmetry of `lameStiffnessTensor d lam mu`. -/
theorem hasMajorSymm_lameStiffnessTensor (d : ℕ) (lam mu : ℝ) :
    Elasticity.HasMajorSymm (lameStiffnessTensor d lam mu) :=
  Elasticity.hasMajorSymm_add
    (Elasticity.hasMajorSymm_smul _ (Elasticity.hasMajorSymm_smul _
      (Elasticity.hasMajorSymm_outerProd_self 1)))
    (Elasticity.hasMajorSymm_smul _ Elasticity.hasMajorSymm_symmIdentity)

section LameAction
variable {d : ℕ}
private lemma frobenius_inner_one_eq_trace (A : Matrix (Fin d) (Fin d) ℝ) :
    ⟪(1 : Matrix (Fin d) (Fin d) ℝ), A⟫_ℝ = A.trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi
/-- Action $\mathbb{D} : A = \lambda (\mathrm{tr}\,A) I_d + 2 \mu\,\mathrm{sym}(A)$. -/
theorem applyMatrix_lameStiffnessTensor (lam mu : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Elasticity.applyMatrix (lameStiffnessTensor d lam mu) A =
      lam • A.trace • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 * mu) • Matrix.infinitesimalStrain A := by
  rw [lameStiffnessTensor_def, paperPIso1_def, Elasticity.applyMatrix_add_left,
    Elasticity.applyMatrix_smul_left, Elasticity.applyMatrix_smul_left,
    Elasticity.applyMatrix_smul_left, Elasticity.applyMatrix_outerProd,
    Elasticity.applyMatrix_symmIdentity, frobenius_inner_one_eq_trace]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
/-- Hooke's law $\mathbb{D} : \varepsilon = \lambda (\mathrm{tr}\,\varepsilon) I_d +
2 \mu \varepsilon$ for symmetric strains. -/
theorem applyMatrix_lameStiffnessTensor_of_isSymm (lam mu : ℝ) {ε : Matrix (Fin d) (Fin d) ℝ}
    (hε : ε.IsSymm) : Elasticity.applyMatrix (lameStiffnessTensor d lam mu) ε =
      lam • ε.trace • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 * mu) • ε := by
  rw [applyMatrix_lameStiffnessTensor, Matrix.infinitesimalStrain_eq_self_of_isSymm hε]
/-- Exact quadratic energy $\mathbb{D} :: (\varepsilon \otimes \varepsilon) =
\lambda (\mathrm{tr}\,\varepsilon)^2 + 2 \mu \|\varepsilon\|^2$ for symmetric $\varepsilon$. -/
theorem quadContract_lameStiffnessTensor_outerProd_of_isSymm (lam mu : ℝ)
    {ε : Matrix (Fin d) (Fin d) ℝ} (hε : ε.IsSymm) :
    Elasticity.quadContract (lameStiffnessTensor d lam mu) (Elasticity.outerProd ε ε) =
      lam * ε.trace ^ 2 + 2 * mu * ‖ε‖ ^ 2 := by
  rw [Elasticity.quadContract_outerProd_right, applyMatrix_lameStiffnessTensor_of_isSymm lam mu hε,
    inner_add_right, smul_smul, frobenius_inner_smul_right_real, frobenius_inner_smul_right_real,
    real_inner_comm (1 : Matrix (Fin d) (Fin d) ℝ) ε, frobenius_inner_one_eq_trace,
    real_inner_self_eq_norm_sq]; ring
/-- Coercivity $2 \mu \|\varepsilon\|^2 \le \mathbb{D} :: (\varepsilon \otimes \varepsilon)$ for
$\lambda \ge 0$ and symmetric $\varepsilon$. -/
theorem quadContract_lameStiffnessTensor_ge_of_isSymm {lam : ℝ} (hlam : 0 ≤ lam) (mu : ℝ)
    {ε : Matrix (Fin d) (Fin d) ℝ} (hε : ε.IsSymm) :
    2 * mu * ‖ε‖ ^ 2 ≤
      Elasticity.quadContract (lameStiffnessTensor d lam mu) (Elasticity.outerProd ε ε) := by
  rw [quadContract_lameStiffnessTensor_outerProd_of_isSymm lam mu hε]
  linarith [mul_nonneg hlam (sq_nonneg ε.trace)]
/-- Strict positivity $0 < \mathbb{D} :: (\varepsilon \otimes \varepsilon)$ on nonzero symmetric
strains when $\lambda \ge 0$ and $\mu > 0$. -/
theorem quadContract_lameStiffnessTensor_pos_of_isSymm {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) {ε : Matrix (Fin d) (Fin d) ℝ} (hε : ε.IsSymm) (hne : ε ≠ 0) :
    0 < Elasticity.quadContract (lameStiffnessTensor d lam mu) (Elasticity.outerProd ε ε) := by
  have hnorm : 0 < ‖ε‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
  exact (by positivity : 0 < 2 * mu * ‖ε‖ ^ 2).trans_le
    (quadContract_lameStiffnessTensor_ge_of_isSymm hlam mu hε)
end LameAction
end MechanicalProjectorsAndLame

section TwoPhaseStiffness
variable {X : Type*}
/-- Two-phase isotropic stiffness tensor $\chi_0(x)\mathbb{D}_0 + \chi_1(x)\mathbb{D}_1$. -/
noncomputable def twoPhaseStiffnessTensor (d : ℕ) (Ω₀ Ω₁ : Set X)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (x : X) : Elasticity.FourthOrderTensor (Fin d) :=
  phaseIndicator Ω₀ x • lameStiffnessTensor d lam₀ mu₀ +
    phaseIndicator Ω₁ x • lameStiffnessTensor d lam₁ mu₁
theorem twoPhaseStiffnessTensor_def (d : ℕ) (Ω₀ Ω₁ : Set X)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (x : X) : twoPhaseStiffnessTensor d Ω₀ Ω₁ lam₀ mu₀ lam₁ mu₁ x =
      phaseIndicator Ω₀ x • lameStiffnessTensor d lam₀ mu₀ +
        phaseIndicator Ω₁ x • lameStiffnessTensor d lam₁ mu₁ := by rfl
/-- Equivalence with `lameStiffnessTensor` at phase-interpolated Lamé parameters. -/
theorem twoPhaseStiffnessTensor_eq_lameStiffnessTensor (d : ℕ) (Ω₀ Ω₁ : Set X)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (x : X) :
    twoPhaseStiffnessTensor d Ω₀ Ω₁ lam₀ mu₀ lam₁ mu₁ x =
      lameStiffnessTensor d (lam₀ * phaseIndicator Ω₀ x + lam₁ * phaseIndicator Ω₁ x)
        (mu₀ * phaseIndicator Ω₀ x + mu₁ * phaseIndicator Ω₁ x) := by
  funext i j k l
  simp only [twoPhaseStiffnessTensor_def, lameStiffnessTensor_def, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]; ring
/-- Minor index symmetry of `twoPhaseStiffnessTensor`. -/
theorem hasMinorSymm_twoPhaseStiffnessTensor (d : ℕ) (Ω₀ Ω₁ : Set X) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (x : X) : Elasticity.HasMinorSymm (twoPhaseStiffnessTensor d Ω₀ Ω₁ lam₀ mu₀ lam₁ mu₁ x) := by
  rw [twoPhaseStiffnessTensor_eq_lameStiffnessTensor]; exact hasMinorSymm_lameStiffnessTensor d _ _
/-- Major index symmetry of `twoPhaseStiffnessTensor`. -/
theorem hasMajorSymm_twoPhaseStiffnessTensor (d : ℕ) (Ω₀ Ω₁ : Set X) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (x : X) : Elasticity.HasMajorSymm (twoPhaseStiffnessTensor d Ω₀ Ω₁ lam₀ mu₀ lam₁ mu₁ x) := by
  rw [twoPhaseStiffnessTensor_eq_lameStiffnessTensor]; exact hasMajorSymm_lameStiffnessTensor d _ _
/-- Uniform symmetric-strain coercivity on a two-phase RVE. -/
theorem quadContract_twoPhaseStiffnessTensor_ge_of_isSymm {d : ℕ} {Ω Ω₀ Ω₁ : Set X}
    (hpart : IsTwoPhasePartition Ω Ω₀ Ω₁) {lam₀ mu₀ lam₁ mu₁ : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hlam₁ : 0 ≤ lam₁) {x : X} (hx : x ∈ Ω)
    {ε : Matrix (Fin d) (Fin d) ℝ} (hε : ε.IsSymm) :
    2 * min mu₀ mu₁ * ‖ε‖ ^ 2 ≤
      Elasticity.quadContract (twoPhaseStiffnessTensor d Ω₀ Ω₁ lam₀ mu₀ lam₁ mu₁ x)
        (Elasticity.outerProd ε ε) := by
  have hlam : 0 ≤ lam₀ * phaseIndicator Ω₀ x + lam₁ * phaseIndicator Ω₁ x :=
    (le_min hlam₀ hlam₁).trans (hpart.min_le_linear_comb lam₀ lam₁ hx)
  have hmu : min mu₀ mu₁ ≤ mu₀ * phaseIndicator Ω₀ x + mu₁ * phaseIndicator Ω₁ x :=
    hpart.min_le_linear_comb mu₀ mu₁ hx
  rw [twoPhaseStiffnessTensor_eq_lameStiffnessTensor]
  exact (by nlinarith [sq_nonneg ‖ε‖] : 2 * min mu₀ mu₁ * ‖ε‖ ^ 2 ≤
      2 * (mu₀ * phaseIndicator Ω₀ x + mu₁ * phaseIndicator Ω₁ x) * ‖ε‖ ^ 2).trans
    (quadContract_lameStiffnessTensor_ge_of_isSymm hlam _ hε)
end TwoPhaseStiffness

section MechDispDecomp
variable {d : ℕ}
/-- Displacement fluctuation decomposition $u(x) = \bar{\varepsilon} x + \tilde{u}(x)$. -/
noncomputable def mechDispDecomp (ε_macro : Matrix (Fin d) (Fin d) ℝ)
    (u_fluct : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ε_macro.toEuclideanLin x + u_fluct x
theorem mechDispDecomp_def (ε_macro : Matrix (Fin d) (Fin d) ℝ)
    (u_fluct : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    mechDispDecomp ε_macro u_fluct x = ε_macro.toEuclideanLin x + u_fluct x := by rfl
@[simp, grind =] theorem mechDispDecomp_apply (ε_macro : Matrix (Fin d) (Fin d) ℝ)
    (u_fluct : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    mechDispDecomp ε_macro u_fluct x = ε_macro.toEuclideanLin x + u_fluct x := by rfl
/-- Fréchet derivative of `mechDispDecomp` at $x$ equals $\bar{\varepsilon} + D\tilde{u}$. -/
theorem hasFDerivAt_mechDispDecomp (ε_macro : Matrix (Fin d) (Fin d) ℝ)
    {u_fluct : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : HasFDerivAt u_fluct Du x) :
    HasFDerivAt (mechDispDecomp ε_macro u_fluct)
      (ε_macro.toEuclideanLin.toContinuousLinearMap + Du) x :=
  (ε_macro.toEuclideanLin.toContinuousLinearMap.hasFDerivAt (x := x)).add hu
/-- Agreement between `symmPart` and `Matrix.infinitesimalStrain` on square real matrices. -/
theorem symmPart_eq_infinitesimalStrain {ι : Type*} (A : Matrix ι ι ℝ) :
    symmPart A = Matrix.infinitesimalStrain A := by
  ext i j; simp only [symmPart_apply, Matrix.infinitesimalStrain_apply]; ring
/-- Symmetric strain decomposition of `mechDispDecomp` via `symmPart` on the canonical basis. -/
theorem symmPart_toMatrix_mechDispDecomp {ε_macro : Matrix (Fin d) (Fin d) ℝ} (hε : ε_macro.IsSymm)
    {u_fluct : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : HasFDerivAt u_fluct Du x) :
    let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    symmPart ((fderiv ℝ (mechDispDecomp ε_macro u_fluct) x).toLinearMap.toMatrix b b) =
      ε_macro + symmPart (Du.toLinearMap.toMatrix b b) := by
  intro b
  rw [(hasFDerivAt_mechDispDecomp ε_macro hu).fderiv, ContinuousLinearMap.toLinearMap_add,
    LinearMap.coe_toContinuousLinearMap, map_add]
  have hmat : ε_macro.toEuclideanLin.toMatrix b b = ε_macro :=
    Matrix.toEuclideanLin.symm_apply_apply ε_macro
  rw [hmat, symmPart_eq_infinitesimalStrain,
    symmPart_eq_infinitesimalStrain (Du.toLinearMap.toMatrix b b),
    Matrix.infinitesimalStrain_add, Matrix.infinitesimalStrain_eq_self_of_isSymm hε]
end MechDispDecomp

/-! ### Error Metrics, Preconditioner Effectiveness, and Intended-Domain Benchmarks -/

section DomainMeanAndNRMSE
variable {X : Type*} [MeasurableSpace X]
/-- Spatial domain average $|\Omega|^{-1} \int_\Omega f(x)\,\mathrm{d}\nu(x)$. -/
noncomputable def domainMean (ν : MeasureTheory.Measure X) (Ω : Set X) (f : X → ℝ) : ℝ :=
  (ν.real Ω)⁻¹ * ∫ x in Ω, f x ∂ν
theorem domainMean_def (ν : MeasureTheory.Measure X) (Ω : Set X) (f : X → ℝ) :
    domainMean ν Ω f = (ν.real Ω)⁻¹ * ∫ x in Ω, f x ∂ν := by rfl
@[simp, grind =] theorem domainMean_zero (ν : MeasureTheory.Measure X) (Ω : Set X) :
    domainMean ν Ω (fun _ ↦ (0 : ℝ)) = 0 := by simp [domainMean_def]
/-- For $0 < \nu.\mathrm{real}\,\Omega$, the spatial mean of a constant equals that constant. -/
theorem domainMean_const {ν : MeasureTheory.Measure X} {Ω : Set X} (hν : 0 < ν.real Ω) (c : ℝ) :
    domainMean ν Ω (fun _ ↦ c) = c := by
  rw [domainMean_def, MeasureTheory.setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hν.ne']
/-- Scalar homogeneity of `domainMean`. -/
theorem domainMean_smul (ν : MeasureTheory.Measure X) (Ω : Set X) (c : ℝ) (f : X → ℝ) :
    domainMean ν Ω (fun x ↦ c * f x) = c * domainMean ν Ω f := by
  rw [domainMean_def, domainMean_def, MeasureTheory.integral_const_mul]; ring
/-- Nonnegativity of `domainMean` for nonnegative integrands. -/
theorem domainMean_nonneg_of_nonneg (ν : MeasureTheory.Measure X) (Ω : Set X) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ domainMean ν Ω f :=
  mul_nonneg (inv_nonneg.mpr MeasureTheory.measureReal_nonneg) (MeasureTheory.integral_nonneg hf)
/-- Normalized error metric $\langle \|u_{\mathrm{pred}} - u_{\mathrm{ref}}\|_2 \rangle /
\langle \|u_{\mathrm{ref}}\|_2 \rangle$. -/
noncomputable def nRMSE {c : ℕ} (ν : MeasureTheory.Measure X) (Ω : Set X)
    (u_pred u_ref : X → EuclideanSpace ℝ (Fin c)) : ℝ :=
  domainMean ν Ω (fun x ↦ ‖u_pred x - u_ref x‖) / domainMean ν Ω (fun x ↦ ‖u_ref x‖)
theorem nRMSE_def {c : ℕ} (ν : MeasureTheory.Measure X) (Ω : Set X)
    (u_pred u_ref : X → EuclideanSpace ℝ (Fin c)) : nRMSE ν Ω u_pred u_ref =
      domainMean ν Ω (fun x ↦ ‖u_pred x - u_ref x‖) / domainMean ν Ω (fun x ↦ ‖u_ref x‖) := by rfl
/-- Exact recovery gives `nRMSE ν Ω u u = 0`. -/
@[simp, grind =] theorem nRMSE_self {c : ℕ} (ν : MeasureTheory.Measure X) (Ω : Set X)
    (u : X → EuclideanSpace ℝ (Fin c)) : nRMSE ν Ω u u = 0 := by simp [nRMSE_def]
/-- Nonnegativity $0 \le \mathrm{nRMSE}(u_{\mathrm{pred}}, u_{\mathrm{ref}})$. -/
theorem nRMSE_nonneg {c : ℕ} (ν : MeasureTheory.Measure X) (Ω : Set X)
    (u_pred u_ref : X → EuclideanSpace ℝ (Fin c)) : 0 ≤ nRMSE ν Ω u_pred u_ref :=
  div_nonneg (domainMean_nonneg_of_nonneg ν Ω fun _ ↦ norm_nonneg _)
    (domainMean_nonneg_of_nonneg ν Ω fun _ ↦ norm_nonneg _)
/-- For $0 < \nu.\mathrm{real}\,\Omega$, `nRMSE` equals the ratio of set integrals. -/
theorem nRMSE_eq_integral_div_integral {c : ℕ} {ν : MeasureTheory.Measure X} {Ω : Set X}
    (hν : 0 < ν.real Ω) (u_pred u_ref : X → EuclideanSpace ℝ (Fin c)) :
    nRMSE ν Ω u_pred u_ref =
      (∫ x in Ω, ‖u_pred x - u_ref x‖ ∂ν) / (∫ x in Ω, ‖u_ref x‖ ∂ν) := by
  rw [nRMSE_def, domainMean_def, domainMean_def, mul_div_mul_left _ _ (inv_ne_zero hν.ne')]
/-- Positive-scale invariance $\mathrm{nRMSE}(\alpha u_{\mathrm{pred}}, \alpha u_{\mathrm{ref}}) =
\mathrm{nRMSE}(u_{\mathrm{pred}}, u_{\mathrm{ref}})$ for $0 < \alpha$. -/
theorem nRMSE_smul_pos {c : ℕ} {ν : MeasureTheory.Measure X} {Ω : Set X}
    (u_pred u_ref : X → EuclideanSpace ℝ (Fin c)) {α : ℝ} (hα : 0 < α) :
    nRMSE ν Ω (fun x ↦ α • u_pred x) (fun x ↦ α • u_ref x) = nRMSE ν Ω u_pred u_ref := by
  have hsub : (fun x ↦ ‖α • u_pred x - α • u_ref x‖) = fun x ↦ α * ‖u_pred x - u_ref x‖ := by
    ext x; rw [← smul_sub, norm_smul, Real.norm_of_nonneg hα.le]
  have href : (fun x ↦ ‖α • u_ref x‖) = fun x ↦ α * ‖u_ref x‖ := by
    ext x; rw [norm_smul, Real.norm_of_nonneg hα.le]
  rw [nRMSE_def, nRMSE_def, hsub, href, domainMean_smul, domainMean_smul,
    mul_div_mul_left _ _ hα.ne']
/-- Under $0 < \nu.\mathrm{real}\,\Omega$, $0 < \langle \|u_{\mathrm{ref}}\|_2 \rangle$, and
integrability of $\|u_{\mathrm{pred}} - u_{\mathrm{ref}}\|$ on $\Omega$, `nRMSE` vanishes iff
$u_{\mathrm{pred}} = u_{\mathrm{ref}}$ almost everywhere on $\Omega$. -/
theorem nRMSE_eq_zero_iff_ae_eq {c : ℕ} {ν : MeasureTheory.Measure X} {Ω : Set X}
    (hν : 0 < ν.real Ω) {u_pred u_ref : X → EuclideanSpace ℝ (Fin c)}
    (href : 0 < domainMean ν Ω (fun x ↦ ‖u_ref x‖))
    (hint : MeasureTheory.IntegrableOn (fun x ↦ ‖u_pred x - u_ref x‖) Ω ν) :
    nRMSE ν Ω u_pred u_ref = 0 ↔ u_pred =ᵐ[ν.restrict Ω] u_ref := by
  rw [nRMSE_def, div_eq_zero_iff, or_iff_left href.ne', domainMean_def, mul_eq_zero,
    or_iff_right (inv_ne_zero hν.ne'),
    MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hint]
  exact ⟨fun h ↦ h.mono fun _ hx ↦ sub_eq_zero.mp (norm_eq_zero.mp hx),
    fun h ↦ h.mono fun _ hx ↦ norm_eq_zero.mpr (sub_eq_zero.mpr hx)⟩
end DomainMeanAndNRMSE

section EffectivenessAndBenchmarks
/-- Preconditioner effectiveness ratio $N_{\mathrm{iter,CG}} / N_{\mathrm{iter,prec}}$. -/
noncomputable def precondEffectiveness (itersCG itersPrec : ℕ) : ℝ :=
  (itersCG : ℝ) / (itersPrec : ℝ)
theorem precondEffectiveness_def (itersCG itersPrec : ℕ) :
    precondEffectiveness itersCG itersPrec = (itersCG : ℝ) / (itersPrec : ℝ) := by rfl
@[simp, grind =] theorem precondEffectiveness_apply (itersCG itersPrec : ℕ) :
    precondEffectiveness itersCG itersPrec = (itersCG : ℝ) / (itersPrec : ℝ) := by rfl
/-- Nonnegativity of `precondEffectiveness`. -/
theorem precondEffectiveness_nonneg (itersCG itersPrec : ℕ) :
    0 ≤ precondEffectiveness itersCG itersPrec := by rw [precondEffectiveness_def]; positivity
/-- For $0 < N_{\mathrm{iter,prec}}$, `precondEffectiveness` strictly exceeds $1$ iff
$N_{\mathrm{iter,prec}} < N_{\mathrm{iter,CG}}$. -/
theorem one_lt_precondEffectiveness_iff {itersCG itersPrec : ℕ} (hPrec : 0 < itersPrec) :
    1 < precondEffectiveness itersCG itersPrec ↔ itersPrec < itersCG := by
  rw [precondEffectiveness_def, one_lt_div (Nat.cast_pos.mpr hPrec), Nat.cast_lt]
/-- Laminar negative half-cube phase $\Omega_0 = \{x \in \Omega \mid x_0 < 0\}$ of an RVE. -/
def laminarPhaseZero (d : ℕ) [NeZero d] (L₀ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ rveDomain d L₀ | x.ofLp 0 < 0}
/-- Laminar non-negative half-cube phase $\Omega_1 = \{x \in \Omega \mid 0 \le x_0\}$ of an RVE. -/
def laminarPhaseOne (d : ℕ) [NeZero d] (L₀ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ rveDomain d L₀ | 0 ≤ x.ofLp 0}
/-- `laminarPhaseZero` and `laminarPhaseOne` form a genuine two-phase partition of `rveDomain`. -/
theorem isTwoPhasePartition_laminar (d : ℕ) [NeZero d] (L₀ : ℝ) :
    IsTwoPhasePartition (rveDomain d L₀) (laminarPhaseZero d L₀) (laminarPhaseOne d L₀) := by
  refine ⟨Set.disjoint_left.mpr fun _ hx0 hx1 ↦ not_le_of_gt hx0.2 hx1.2, ?_⟩
  ext x; simp only [Set.mem_union, laminarPhaseZero, laminarPhaseOne, Set.mem_sep_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
    (lt_or_ge (x.ofLp 0) 0).imp (fun h0 ↦ ⟨hx, h0⟩) (fun h1 ↦ ⟨hx, h1⟩)⟩
/-- Intended-domain benchmark witness on `rveDomain d L₀` with phase contrast $R = 5$. -/
theorem exists_twoPhase_rve_benchmark {d : ℕ} [NeZero d] {L₀ : ℝ} (hL : 0 < L₀) :
    let Ω := rveDomain d L₀
    let Ω₀ := laminarPhaseZero d L₀
    let Ω₁ := laminarPhaseOne d L₀
    IsTwoPhasePartition Ω Ω₀ Ω₁ ∧ Ω₀.Nonempty ∧ Ω₁.Nonempty ∧
      0 < (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).real Ω ∧
      phaseContrast 1 (1 / 5 : ℝ) = 5 ∧
      ∀ x ∈ Ω, (twoPhaseConductivity (d := d) Ω₀ Ω₁ 1 (1 / 5) x).PosDef := by
  refine ⟨isTwoPhasePartition_laminar d L₀, ?_, ⟨0, zero_mem_rveDomain hL.le, by simp⟩,
    volume_real_rveDomain_pos hL, by norm_num [phaseContrast_def], fun _ hx ↦
      posDef_twoPhaseConductivity (isTwoPhasePartition_laminar d L₀) (by norm_num) (by norm_num) hx⟩
  refine ⟨(-L₀ / 4) • EuclideanSpace.single 0 1, ?_, ?_⟩
  · intro i
    rw [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; rw [Pi.single_eq_same, mul_one, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
    · rw [Pi.single_eq_of_ne hi, mul_zero, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
  · rw [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]
    linarith
end EffectivenessAndBenchmarks

end Papers.arxiv_2508_02681
