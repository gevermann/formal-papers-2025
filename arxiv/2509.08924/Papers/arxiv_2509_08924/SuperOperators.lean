module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08924.QuantumStates

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Super-Operators, Trace-Induced Operator Norm, Hilbert–Schmidt Adjoint, and Positivity

Formalizes the space $\mathcal{L}(\mathbb{M}_D)$ of linear super-operators on $D \times D$ complex
matrices equipped with the trace-induced $1 \to 1$ operator norm, the Hilbert–Schmidt adjoint
$\varphi^\dagger$, rank-one super-operators $\Xi_{L,R}(X) = \mathrm{Tr}(L X) R$, normalized
super-operators $\varphi / \mathrm{Tr}(\varphi^\dagger(\mathbb{I}))$, and positive super-operators
from Sections 1.1, 1.2, and 2.2 of Pathirana and Schenker (`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».SuperOp`: linear maps $\mathbb{M}_D \to \mathbb{M}_D$ equipped with
  the $1 \to 1$ trace operator norm (`NormedAddCommGroup`, `NormedSpace ℝ/ℂ`, `FiniteDimensional`,
  `BorelSpace`).
* `Papers.«arxiv-2509.08924».superOpAdjoint`: Hilbert–Schmidt adjoint $\varphi^\dagger$ satisfying
  $\langle \varphi(A), B \rangle = \langle A, \varphi^\dagger(B) \rangle$.
* `Papers.«arxiv-2509.08924».rankOneSuperOp`, `normalizedSuperOp`: rank-one limit super-operators
  and trace-normalized propagators.
* `Papers.«arxiv-2509.08924».IsPositiveSuperOp`: cone of positive super-operators, adjoint
  invariance, and closedness in the $1 \to 1$ norm.

## Source correspondence

Corresponds to `Sections/1_intro.tex` (Equations (1.7), (1.11)) and
`Sections/2_prelim.tex`, Section `\label{section:q_operations}`
(Equations (2.1), (2.3)).

-/

public section

open Filter Function Metric Set Topology Matrix
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2509_08924

private lemma continuous_sum_complex_superOp {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (0 : ℂ))
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-! ### 1. Super-operators and the `1 → 1` trace operator norm -/

/-- The space $\mathcal{L}(\mathbb{M}_D)$ of $\mathbb{C}$-linear operators (super-operators) from
$\mathbb{M}_D$ to $\mathbb{M}_D$, equipped with the $1 \to 1$ operator norm induced by the matrix
trace norm. -/
structure SuperOp (D : ℕ) where
  /-- Underlying $\mathbb{C}$-linear endomorphism of $M_D(\mathbb{C})$. -/
  toLinearMap : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)

instance instCoeFunSuperOp (D : ℕ) :
    CoeFun (SuperOp D) (fun _ ↦ Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ) where
  coe φ X := φ.toLinearMap X

@[ext]
lemma SuperOp.ext {D : ℕ} {φ ψ : SuperOp D}
    (h : ∀ X : Matrix (Fin D) (Fin D) ℂ, φ X = ψ X) : φ = ψ := by
  cases φ
  cases ψ
  congr 1
  exact LinearMap.ext h

@[simp]
lemma SuperOp.coe_mk {D : ℕ} (L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    (SuperOp.mk L) X = L X := by rfl

lemma SuperOp.toLinearMap_apply {D : ℕ} (φ : SuperOp D) (X : Matrix (Fin D) (Fin D) ℂ) :
    φ.toLinearMap X = φ X := by rfl

@[simp]
lemma SuperOp.map_zero {D : ℕ} (φ : SuperOp D) : φ 0 = 0 :=
  φ.toLinearMap.map_zero

lemma SuperOp.map_add {D : ℕ} (φ : SuperOp D) (X Y : Matrix (Fin D) (Fin D) ℂ) :
    φ (X + Y) = φ X + φ Y :=
  φ.toLinearMap.map_add X Y

lemma SuperOp.map_sub {D : ℕ} (φ : SuperOp D) (X Y : Matrix (Fin D) (Fin D) ℂ) :
    φ (X - Y) = φ X - φ Y :=
  φ.toLinearMap.map_sub X Y

lemma SuperOp.map_neg {D : ℕ} (φ : SuperOp D) (X : Matrix (Fin D) (Fin D) ℂ) :
    φ (-X) = -φ X :=
  φ.toLinearMap.map_neg X

lemma SuperOp.map_smul {D : ℕ} (φ : SuperOp D) (c : ℂ) (X : Matrix (Fin D) (Fin D) ℂ) :
    φ (c • X) = c • φ X :=
  φ.toLinearMap.map_smul c X

lemma SuperOp.map_real_smul {D : ℕ} (φ : SuperOp D) (r : ℝ) (X : Matrix (Fin D) (Fin D) ℂ) :
    φ (r • X) = r • φ X := by
  have hsmul : ∀ M : Matrix (Fin D) (Fin D) ℂ, r • M = (r : ℂ) • M := fun M ↦ by
    ext i j; simp [Complex.real_smul]
  rw [hsmul, hsmul, φ.map_smul]

lemma SuperOp.map_sum {D : ℕ} {ι : Type*} (φ : SuperOp D) (s : Finset ι)
    (f : ι → Matrix (Fin D) (Fin D) ℂ) :
    φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) :=
  _root_.map_sum φ.toLinearMap f s

instance instZeroSuperOp (D : ℕ) : Zero (SuperOp D) := ⟨⟨0⟩⟩
instance instAddSuperOp (D : ℕ) : Add (SuperOp D) := ⟨fun φ ψ ↦ ⟨φ.toLinearMap + ψ.toLinearMap⟩⟩
instance instNegSuperOp (D : ℕ) : Neg (SuperOp D) := ⟨fun φ ↦ ⟨-φ.toLinearMap⟩⟩
instance instSubSuperOp (D : ℕ) : Sub (SuperOp D) := ⟨fun φ ψ ↦ ⟨φ.toLinearMap - ψ.toLinearMap⟩⟩
instance instSMulComplexSuperOp (D : ℕ) : SMul ℂ (SuperOp D) := ⟨fun c φ ↦ ⟨c • φ.toLinearMap⟩⟩
instance instSMulRealSuperOp (D : ℕ) : SMul ℝ (SuperOp D) :=
  ⟨fun r φ ↦ ⟨(r : ℂ) • φ.toLinearMap⟩⟩

@[simp] lemma SuperOp.zero_apply {D : ℕ} (X : Matrix (Fin D) (Fin D) ℂ) :
    (0 : SuperOp D) X = 0 := by rfl
@[simp] lemma SuperOp.add_apply {D : ℕ} (φ ψ : SuperOp D) (X : Matrix (Fin D) (Fin D) ℂ) :
    (φ + ψ) X = φ X + ψ X := by rfl
@[simp] lemma SuperOp.neg_apply {D : ℕ} (φ : SuperOp D) (X : Matrix (Fin D) (Fin D) ℂ) :
    (-φ) X = -φ X := by rfl
@[simp] lemma SuperOp.sub_apply {D : ℕ} (φ ψ : SuperOp D) (X : Matrix (Fin D) (Fin D) ℂ) :
    (φ - ψ) X = φ X - ψ X := by rfl
@[simp] lemma SuperOp.smul_apply {D : ℕ} (c : ℂ) (φ : SuperOp D) (X : Matrix (Fin D) (Fin D) ℂ) :
    (c • φ) X = c • φ X := by rfl
@[simp] lemma SuperOp.real_smul_apply {D : ℕ} (r : ℝ) (φ : SuperOp D)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    (r • φ) X = (r : ℂ) • φ X := by rfl

instance instAddCommGroupSuperOp (D : ℕ) : AddCommGroup (SuperOp D) where
  add_assoc a b c := SuperOp.ext fun X ↦ add_assoc (a X) (b X) (c X)
  zero_add a := SuperOp.ext fun X ↦ zero_add (a X)
  add_zero a := SuperOp.ext fun X ↦ add_zero (a X)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := SuperOp.ext fun X ↦ neg_add_cancel (a X)
  add_comm a b := SuperOp.ext fun X ↦ add_comm (a X) (b X)
  sub_eq_add_neg a b := SuperOp.ext fun X ↦ sub_eq_add_neg (a X) (b X)

instance instModuleComplexSuperOp (D : ℕ) : Module ℂ (SuperOp D) where
  one_smul a := SuperOp.ext fun X ↦ one_smul ℂ (a X)
  mul_smul c d a := SuperOp.ext fun X ↦ mul_smul c d (a X)
  smul_zero c := SuperOp.ext fun _ ↦ smul_zero c
  smul_add c a b := SuperOp.ext fun X ↦ smul_add c (a X) (b X)
  add_smul c d a := SuperOp.ext fun X ↦ add_smul c d (a X)
  zero_smul a := SuperOp.ext fun X ↦ zero_smul ℂ (a X)

instance instModuleRealSuperOp (D : ℕ) : Module ℝ (SuperOp D) where
  one_smul a := SuperOp.ext fun X ↦ by simp
  mul_smul c d a := SuperOp.ext fun X ↦ by simp [mul_smul]
  smul_zero c := SuperOp.ext fun _ ↦ by simp
  smul_add c a b := SuperOp.ext fun X ↦ by simp [smul_add]
  add_smul c d a := SuperOp.ext fun X ↦ by simp [add_smul]
  zero_smul a := SuperOp.ext fun _ ↦ by simp

/-- Identity super-operator on $\mathbb{M}_D$. -/
def SuperOp.id (D : ℕ) : SuperOp D := ⟨LinearMap.id⟩

@[simp]
lemma SuperOp.id_apply {D : ℕ} (X : Matrix (Fin D) (Fin D) ℂ) :
    SuperOp.id D X = X := by rfl

/-- Composition $\varphi \circ \psi$ of two super-operators on $\mathbb{M}_D$. -/
def SuperOp.comp {D : ℕ} (φ ψ : SuperOp D) : SuperOp D :=
  ⟨φ.toLinearMap.comp ψ.toLinearMap⟩

@[simp]
lemma SuperOp.comp_apply {D : ℕ} (φ ψ : SuperOp D) (X : Matrix (Fin D) (Fin D) ℂ) :
    (φ.comp ψ) X = φ (ψ X) := by rfl

lemma SuperOp.comp_assoc {D : ℕ} (φ ψ χ : SuperOp D) :
    (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) := by
  ext X; rfl

/-- The trace-induced $1 \to 1$ operator norm
$\|\varphi\|_{1 \to 1} = \sup \{\|\varphi(X)\|_1 : \|X\|_1 \le 1\}$. -/
noncomputable def superOpNorm {D : ℕ} (φ : SuperOp D) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix (Fin D) (Fin D) ℂ, X.traceNorm ≤ 1 ∧ r = (φ X).traceNorm}

lemma superOpNorm_def {D : ℕ} (φ : SuperOp D) :
    superOpNorm φ =
      sSup {r : ℝ | ∃ X : Matrix (Fin D) (Fin D) ℂ, X.traceNorm ≤ 1 ∧ r = (φ X).traceNorm} := by
  rfl

private lemma bddAbove_superOpNorm_set {D : ℕ} (φ : SuperOp D) :
    BddAbove {r : ℝ | ∃ X : Matrix (Fin D) (Fin D) ℂ, X.traceNorm ≤ 1 ∧ r = (φ X).traceNorm} := by
  refine ⟨∑ i : Fin D, ∑ j : Fin D, (φ (Matrix.single i j 1)).traceNorm, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  have hφX : φ X = ∑ i : Fin D, ∑ j : Fin D, X i j • φ (Matrix.single i j 1) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    rw [φ.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [φ.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ φ.map_smul _ _
  rw [hφX]
  calc (∑ i : Fin D, ∑ j : Fin D, X i j • φ (Matrix.single i j 1)).traceNorm
      ≤ ∑ i : Fin D, (∑ j : Fin D, X i j • φ (Matrix.single i j 1)).traceNorm :=
        traceNorm_sum_le _ _
    _ ≤ ∑ i : Fin D, ∑ j : Fin D, (X i j • φ (Matrix.single i j 1)).traceNorm :=
        Finset.sum_le_sum fun i _ ↦ traceNorm_sum_le _ _
    _ = ∑ i : Fin D, ∑ j : Fin D, ‖X i j‖ * (φ (Matrix.single i j 1)).traceNorm := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        exact Matrix.traceNorm_smul _ _
    _ ≤ ∑ i : Fin D, ∑ j : Fin D, 1 * (φ (Matrix.single i j 1)).traceNorm := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          ((norm_entry_le_traceNorm X i j).trans hX) (Matrix.traceNorm_nonneg _)
    _ = ∑ i : Fin D, ∑ j : Fin D, (φ (Matrix.single i j 1)).traceNorm := by simp

private lemma zero_mem_superOpNorm_set {D : ℕ} (φ : SuperOp D) :
    (0 : ℝ) ∈ {r : ℝ | ∃ X : Matrix (Fin D) (Fin D) ℂ, X.traceNorm ≤ 1 ∧ r = (φ X).traceNorm} :=
  ⟨0, by simp, by simp⟩

lemma superOpNorm_nonneg {D : ℕ} (φ : SuperOp D) : 0 ≤ superOpNorm φ :=
  le_csSup (bddAbove_superOpNorm_set φ) (zero_mem_superOpNorm_set φ)

lemma traceNorm_apply_le_of_traceNorm_le_one {D : ℕ} (φ : SuperOp D)
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : X.traceNorm ≤ 1) :
    (φ X).traceNorm ≤ superOpNorm φ :=
  le_csSup (bddAbove_superOpNorm_set φ) ⟨X, hX, rfl⟩

lemma traceNorm_apply_le_superOpNorm_mul {D : ℕ} (φ : SuperOp D)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    (φ X).traceNorm ≤ superOpNorm φ * X.traceNorm := by
  by_cases hX0 : X.traceNorm = 0
  · have hX : X = 0 := Matrix.traceNorm_eq_zero_iff.mp hX0
    subst hX
    simp
  · have hXpos : 0 < X.traceNorm :=
      lt_of_le_of_ne (Matrix.traceNorm_nonneg X) (Ne.symm hX0)
    let c : ℂ := ((X.traceNorm⁻¹ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = X.traceNorm⁻¹ := by
      dsimp [c]
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hXpos.le)]
    have hY_norm : (c • X).traceNorm ≤ 1 := by
      rw [Matrix.traceNorm_smul, hc_norm, inv_mul_cancel₀ hXpos.ne']
    have hle := traceNorm_apply_le_of_traceNorm_le_one φ hY_norm
    rw [φ.map_smul, Matrix.traceNorm_smul, hc_norm] at hle
    calc (φ X).traceNorm = X.traceNorm * (X.traceNorm⁻¹ * (φ X).traceNorm) := by
          rw [← mul_assoc, mul_inv_cancel₀ hXpos.ne', one_mul]
      _ ≤ X.traceNorm * superOpNorm φ := mul_le_mul_of_nonneg_left hle hXpos.le
      _ = superOpNorm φ * X.traceNorm := mul_comm _ _

lemma superOpNorm_le_iff {D : ℕ} (φ : SuperOp D) {C : ℝ} :
    superOpNorm φ ≤ C ↔
      ∀ X : Matrix (Fin D) (Fin D) ℂ, X.traceNorm ≤ 1 → (φ X).traceNorm ≤ C := by
  refine ⟨fun h X hX ↦ (traceNorm_apply_le_of_traceNorm_le_one φ hX).trans h, fun h ↦ ?_⟩
  refine csSup_le ⟨0, zero_mem_superOpNorm_set φ⟩ ?_
  rintro r ⟨X, hX, rfl⟩
  exact h X hX

private lemma superOpNorm_neg {D : ℕ} (χ : SuperOp D) :
    superOpNorm (-χ) = superOpNorm χ := by
  have hneg : ∀ ψ : SuperOp D, superOpNorm (-ψ) ≤ superOpNorm ψ := fun ψ ↦
    (superOpNorm_le_iff _).mpr fun X hX ↦ by
      rw [SuperOp.neg_apply, Matrix.traceNorm_neg]
      exact traceNorm_apply_le_of_traceNorm_le_one ψ hX
  exact le_antisymm (hneg χ) (by simpa using hneg (-χ))

noncomputable instance instNormedAddCommGroupSuperOp (D : ℕ) :
    NormedAddCommGroup (SuperOp D) where
  norm := superOpNorm
  dist φ ψ := superOpNorm (φ - ψ)
  dist_self φ := by
    refine le_antisymm (superOpNorm_le_iff _ |>.mpr fun X _ ↦ by simp)
      (superOpNorm_nonneg _)
  dist_comm φ ψ := by rw [← superOpNorm_neg, neg_sub]
  dist_triangle φ ψ χ := by
    have hdecomp : φ - χ = (φ - ψ) + (ψ - χ) := by abel
    rw [hdecomp, superOpNorm_le_iff]
    intro X hX
    rw [SuperOp.add_apply]
    exact (Matrix.traceNorm_add_le _ _).trans
      (add_le_add (traceNorm_apply_le_of_traceNorm_le_one _ hX)
        (traceNorm_apply_le_of_traceNorm_le_one _ hX))
  edist_dist φ ψ := by simp [ENNReal.ofReal_eq_coe_nnreal (superOpNorm_nonneg _)]
  dist_eq x y := by
    have heq : -x + y = -(x - y) := by abel
    rw [heq, superOpNorm_neg]
  eq_of_dist_eq_zero {φ ψ} h := SuperOp.ext fun X ↦ by
    have hle := traceNorm_apply_le_superOpNorm_mul (φ - ψ) X
    rw [h, zero_mul] at hle
    have h0 : ((φ - ψ) X).traceNorm = 0 :=
      le_antisymm hle (Matrix.traceNorm_nonneg _)
    have hsub : φ X - ψ X = 0 := Matrix.traceNorm_eq_zero_iff.mp h0
    exact sub_eq_zero.mp hsub

lemma SuperOp.norm_def {D : ℕ} (φ : SuperOp D) : ‖φ‖ = superOpNorm φ := by rfl

lemma SuperOp.dist_eq {D : ℕ} (φ ψ : SuperOp D) : dist φ ψ = ‖φ - ψ‖ := by rfl

lemma SuperOp.traceNorm_apply_le {D : ℕ} (φ : SuperOp D) (X : Matrix (Fin D) (Fin D) ℂ) :
    (φ X).traceNorm ≤ ‖φ‖ * X.traceNorm :=
  traceNorm_apply_le_superOpNorm_mul φ X

lemma SuperOp.traceNorm_apply_state_le {D : ℕ} (φ : SuperOp D) (ρ : DensityMatrix D) :
    (φ ρ.mat).traceNorm ≤ ‖φ‖ := by
  simpa [ρ.traceNorm_eq_one] using φ.traceNorm_apply_le ρ.mat

lemma SuperOp.norm_le_iff {D : ℕ} (φ : SuperOp D) {C : ℝ} :
    ‖φ‖ ≤ C ↔ ∀ X : Matrix (Fin D) (Fin D) ℂ, X.traceNorm ≤ 1 → (φ X).traceNorm ≤ C :=
  superOpNorm_le_iff φ

lemma SuperOp.norm_comp_le {D : ℕ} (φ ψ : SuperOp D) :
    ‖φ.comp ψ‖ ≤ ‖φ‖ * ‖ψ‖ := by
  rw [SuperOp.norm_le_iff]
  intro X hX
  rw [SuperOp.comp_apply]
  calc (φ (ψ X)).traceNorm ≤ ‖φ‖ * (ψ X).traceNorm := φ.traceNorm_apply_le _
    _ ≤ ‖φ‖ * (‖ψ‖ * X.traceNorm) :=
        mul_le_mul_of_nonneg_left (ψ.traceNorm_apply_le X) (norm_nonneg φ)
    _ ≤ ‖φ‖ * (‖ψ‖ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hX (norm_nonneg ψ)) (norm_nonneg φ)
    _ = ‖φ‖ * ‖ψ‖ := by ring

/-- Bound on $\|\varphi\|_{1 \to 1}$ from uniform bound on $\mathbb{S}_D$ via four-state
decomposition: if $\|\varphi(\rho)\|_1 \le C$ for all $\rho \in \mathbb{S}_D$, then
$\|\varphi\|_{1 \to 1} \le 2 C$. -/
lemma SuperOp.norm_le_two_mul_of_forall_state {D : ℕ} [NeZero D] (φ : SuperOp D) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ ρ : DensityMatrix D, (φ ρ.mat).traceNorm ≤ C) :
    ‖φ‖ ≤ 2 * C := by
  rw [SuperOp.norm_le_iff]
  intro X hX
  obtain ⟨α, ρ, hX_eq, hα⟩ := exists_four_states_decomposition X
  rw [hX_eq, φ.map_sum]
  calc (∑ k : Fin 4, φ (α k • (ρ k).mat)).traceNorm
      ≤ ∑ k : Fin 4, (φ (α k • (ρ k).mat)).traceNorm := traceNorm_sum_le _ _
    _ = ∑ k : Fin 4, ‖α k‖ * (φ (ρ k).mat).traceNorm := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [φ.map_smul, Matrix.traceNorm_smul]
    _ ≤ ∑ k : Fin 4, ‖α k‖ * C :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h (ρ k)) (norm_nonneg _)
    _ = (∑ k : Fin 4, ‖α k‖) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * X.traceNorm) * C := mul_le_mul_of_nonneg_right hα hC
    _ ≤ (2 * 1) * C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX zero_le_two) hC
    _ = 2 * C := by ring

noncomputable instance instNormedSpaceComplexSuperOp (D : ℕ) : NormedSpace ℂ (SuperOp D) where
  norm_smul_le c φ := by
    rw [SuperOp.norm_le_iff]
    intro X hX
    rw [SuperOp.smul_apply, Matrix.traceNorm_smul]
    exact mul_le_mul_of_nonneg_left (traceNorm_apply_le_of_traceNorm_le_one φ hX) (norm_nonneg c)

noncomputable instance instNormedSpaceRealSuperOp (D : ℕ) : NormedSpace ℝ (SuperOp D) where
  norm_smul_le r φ := by
    change ‖(r : ℂ) • φ‖ ≤ ‖r‖ * ‖φ‖
    simpa [Complex.norm_real] using norm_smul_le (r : ℂ) φ

/-- Coordinate $\mathbb{C}$-linear equivalence between `SuperOp D` and `Fin D⁴ → ℂ`. -/
def superOpCoordEquiv (D : ℕ) :
    SuperOp D ≃ₗ[ℂ] (Fin D × Fin D × Fin D × Fin D → ℂ) where
  toFun φ := fun p ↦ φ (Matrix.single p.1 p.2.1 1) p.2.2.1 p.2.2.2
  map_add' φ ψ := funext fun _ ↦ rfl
  map_smul' c φ := funext fun _ ↦ rfl
  invFun c :=
    ⟨{ toFun := fun X ↦ ∑ i : Fin D, ∑ j : Fin D,
         X i j • Matrix.of (fun k l ↦ c ⟨i, j, k, l⟩)
       map_add' := fun X Y ↦ by
         ext k l
         simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.add_apply,
           smul_eq_mul, add_mul, Finset.sum_add_distrib]
       map_smul' := fun r X ↦ by
         ext k l
         simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
           mul_assoc, Finset.mul_sum, RingHom.id_apply] }⟩
  left_inv φ := SuperOp.ext fun X ↦ by
    change (∑ i : Fin D, ∑ j : Fin D, X i j • Matrix.of (fun k l ↦ φ (Matrix.single i j 1) k l)) =
      φ X
    conv_rhs => rw [matrix_eq_sum_single X]
    rw [φ.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [φ.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [φ.map_smul]
    rfl
  right_inv c := by
    ext ⟨i₀, j₀, k, l⟩
    change (∑ i : Fin D, ∑ j : Fin D,
      Matrix.single i₀ j₀ (1 : ℂ) i j • Matrix.of (fun a b ↦ c ⟨i, j, a, b⟩)) k l =
        c ⟨i₀, j₀, k, l⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single i₀]
    · rw [Fintype.sum_eq_single j₀]
      · simp [Matrix.single]
      · intro j hj
        have h0 : Matrix.single i₀ j₀ (1 : ℂ) i₀ j = 0 := by simp [Matrix.single, hj.symm]
        rw [h0, zero_mul]
    · intro i hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : Matrix.single i₀ j₀ (1 : ℂ) i j = 0 := by simp [Matrix.single, hi.symm]
      rw [h0, zero_mul]

instance instFiniteDimensionalComplexSuperOp (D : ℕ) : FiniteDimensional ℂ (SuperOp D) :=
  Module.Finite.equiv (superOpCoordEquiv D).symm

instance instFiniteDimensionalRealSuperOp (D : ℕ) : FiniteDimensional ℝ (SuperOp D) :=
  Module.Finite.trans ℂ (SuperOp D)

noncomputable instance instMeasurableSpaceSuperOp (D : ℕ) : MeasurableSpace (SuperOp D) :=
  borel (SuperOp D)

instance instBorelSpaceSuperOp (D : ℕ) : BorelSpace (SuperOp D) := ⟨rfl⟩

@[continuity]
lemma continuous_superOp_apply_entry {D : ℕ} (X : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) :
    Continuous (fun φ : SuperOp D ↦ φ X i j) := by
  refine Metric.continuous_iff.mpr fun φ ε hε ↦ ?_
  have hC : 0 < X.traceNorm + 1 := by have := Matrix.traceNorm_nonneg X; positivity
  refine ⟨ε / (X.traceNorm + 1), div_pos hε hC, fun ψ hψ ↦ ?_⟩
  rw [Complex.dist_eq, ← Matrix.sub_apply, ← SuperOp.sub_apply]
  rw [SuperOp.dist_eq] at hψ
  have h1 : ‖(ψ - φ) X i j‖ ≤ ((ψ - φ) X).traceNorm := norm_entry_le_traceNorm _ i j
  have h2 : ((ψ - φ) X).traceNorm ≤ ‖ψ - φ‖ * X.traceNorm := (ψ - φ).traceNorm_apply_le X
  have h3 : ‖ψ - φ‖ * X.traceNorm ≤ ‖ψ - φ‖ * (X.traceNorm + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have h4 : ‖ψ - φ‖ * (X.traceNorm + 1) < (ε / (X.traceNorm + 1)) * (X.traceNorm + 1) :=
    mul_lt_mul_of_pos_right hψ hC
  rw [div_mul_cancel₀ _ hC.ne'] at h4
  exact (h1.trans (h2.trans h3)).trans_lt h4

@[continuity]
lemma continuous_superOp_apply {D : ℕ} (X : Matrix (Fin D) (Fin D) ℂ) :
    Continuous (fun φ : SuperOp D ↦ φ X) := by
  change Continuous (fun φ : SuperOp D ↦ (fun i j : Fin D ↦ φ X i j))
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_superOp_apply_entry X i j

@[continuity]
lemma continuous_superOp_trace_apply {D : ℕ} (X : Matrix (Fin D) (Fin D) ℂ) :
    Continuous (fun φ : SuperOp D ↦ (φ X).trace) := by
  simpa [Matrix.trace, Matrix.diag_apply] using
    continuous_sum_complex_superOp Finset.univ (fun i : Fin D ↦ fun φ : SuperOp D ↦ φ X i i)
      (fun i _ ↦ continuous_superOp_apply_entry X i i)

/-! ### 2. Hilbert–Schmidt adjoint, rank-one super-operators, and normalization -/

/-- The Hilbert–Schmidt adjoint $\varphi^\dagger \in \mathcal{L}(\mathbb{M}_D)$, uniquely
characterized by $\langle \varphi(A), B \rangle = \langle A, \varphi^\dagger(B) \rangle$. -/
def superOpAdjoint {D : ℕ} (φ : SuperOp D) : SuperOp D where
  toLinearMap :=
    { toFun := fun B ↦ Matrix.of (fun i j ↦ hsInner (φ (Matrix.single i j 1)) B)
      map_add' := fun B₁ B₂ ↦ by
        ext i j; simp [hsInner_add_right]
      map_smul' := fun c B ↦ by
        ext i j; simp [hsInner_smul_right] }

lemma superOpAdjoint_apply_entry {D : ℕ} (φ : SuperOp D) (B : Matrix (Fin D) (Fin D) ℂ)
    (i j : Fin D) :
    superOpAdjoint φ B i j = hsInner (φ (Matrix.single i j 1)) B := by rfl

/-- Defining Hilbert–Schmidt duality identity $\langle \varphi(A), B \rangle =
\langle A, \varphi^\dagger(B) \rangle$. -/
theorem hsInner_superOp_apply {D : ℕ} (φ : SuperOp D) (A B : Matrix (Fin D) (Fin D) ℂ) :
    hsInner (φ A) B = hsInner A (superOpAdjoint φ B) := by
  have hsum_left : ∀ (s : Finset (Fin D)) (g : Fin D → Matrix (Fin D) (Fin D) ℂ),
      hsInner (∑ k ∈ s, g k) B = ∑ k ∈ s, hsInner (g k) B := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [hsInner_def]
    | @insert a s has ih => rw [Finset.sum_insert has, hsInner_add_left, ih, Finset.sum_insert has]
  have hlhs : hsInner (φ A) B =
      ∑ i : Fin D, ∑ j : Fin D, starRingEnd ℂ (A i j) * hsInner (φ (Matrix.single i j 1)) B := by
    conv_lhs => rw [matrix_eq_sum_single A]
    rw [φ.map_sum, hsum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [φ.map_sum, hsum_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [φ.map_smul, hsInner_smul_left]
  have hrhs : hsInner A (superOpAdjoint φ B) =
      ∑ i : Fin D, ∑ j : Fin D, starRingEnd ℂ (A i j) * hsInner (φ (Matrix.single i j 1)) B := by
    rw [hsInner_def, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      superOpAdjoint_apply_entry, Complex.star_def]
    exact Finset.sum_comm
  rw [hlhs, hrhs]

/-- Uniqueness of the Hilbert–Schmidt adjoint. -/
theorem eq_superOpAdjoint_of_hsInner_eq {D : ℕ} (φ ψ : SuperOp D)
    (h : ∀ A B : Matrix (Fin D) (Fin D) ℂ, hsInner (φ A) B = hsInner A (ψ B)) :
    ψ = superOpAdjoint φ := by
  ext B i j
  rw [← hsInner_single_one_left i j (ψ B), ← h, superOpAdjoint_apply_entry]

@[simp, grind =]
lemma superOpAdjoint_involutive {D : ℕ} (φ : SuperOp D) :
    superOpAdjoint (superOpAdjoint φ) = φ := by
  symm
  refine eq_superOpAdjoint_of_hsInner_eq _ _ fun A B ↦ ?_
  have h := congrArg (starRingEnd ℂ) (hsInner_superOp_apply φ B A)
  simpa [hsInner_conj_symm] using h.symm

@[simp, grind =]
lemma superOpAdjoint_comp {D : ℕ} (φ ψ : SuperOp D) :
    superOpAdjoint (φ.comp ψ) = (superOpAdjoint ψ).comp (superOpAdjoint φ) := by
  symm
  refine eq_superOpAdjoint_of_hsInner_eq _ _ fun A B ↦ ?_
  rw [SuperOp.comp_apply, hsInner_superOp_apply, hsInner_superOp_apply, SuperOp.comp_apply]

@[continuity]
lemma continuous_superOpAdjoint (D : ℕ) :
    Continuous (superOpAdjoint : SuperOp D → SuperOp D) := by
  let L : SuperOp D →ₗ[ℝ] SuperOp D :=
    { toFun := superOpAdjoint
      map_add' := fun φ ψ ↦ (eq_superOpAdjoint_of_hsInner_eq _ _ fun A B ↦ by
        rw [SuperOp.add_apply, SuperOp.add_apply, hsInner_add_left, hsInner_add_right,
          hsInner_superOp_apply, hsInner_superOp_apply]).symm
      map_smul' := fun r φ ↦ (eq_superOpAdjoint_of_hsInner_eq _ _ fun A B ↦ by
        rw [RingHom.id_apply, SuperOp.real_smul_apply, SuperOp.real_smul_apply,
          hsInner_smul_left, hsInner_smul_right, Complex.conj_ofReal,
          hsInner_superOp_apply]).symm }
  exact L.continuous_of_finiteDimensional

/-- Trace duality identity $\mathrm{Tr}(\varphi(X)) = \langle \varphi^\dagger(1), X \rangle$. -/
lemma trace_superOp_apply_eq_hsInner {D : ℕ} (φ : SuperOp D) (X : Matrix (Fin D) (Fin D) ℂ) :
    (φ X).trace = hsInner (superOpAdjoint φ 1) X := by
  rw [← hsInner_one_left (φ X), ← hsInner_conj_symm, hsInner_superOp_apply, hsInner_conj_symm]

/-- Rank-one super-operator $\Xi_{L,R}(X) = \mathrm{Tr}(L X) R$. -/
def rankOneSuperOp {D : ℕ} (L R : Matrix (Fin D) (Fin D) ℂ) : SuperOp D where
  toLinearMap :=
    { toFun := fun X ↦ (L * X).trace • R
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add, add_smul]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, smul_assoc]; rfl }

@[simp]
lemma rankOneSuperOp_apply {D : ℕ} (L R X : Matrix (Fin D) (Fin D) ℂ) :
    rankOneSuperOp L R X = (L * X).trace • R := by rfl

/-- Trace-normalized super-operator
$\widetilde{\varphi} = \varphi / \mathrm{Tr}[\varphi^\dagger(1)]$. -/
noncomputable def normalizedSuperOp {D : ℕ} (φ : SuperOp D) : SuperOp D :=
  ((superOpAdjoint φ 1).trace)⁻¹ • φ

@[simp]
lemma normalizedSuperOp_apply {D : ℕ} (φ : SuperOp D) (X : Matrix (Fin D) (Fin D) ℂ) :
    normalizedSuperOp φ X = ((superOpAdjoint φ 1).trace)⁻¹ • φ X := by rfl

/-! ### 3. Positive super-operators -/

/-- A super-operator $\varphi \in \mathcal{L}(\mathbb{M}_D)$ is positive if $\varphi(X) \ge 0$ for
all $X \ge 0$. -/
def IsPositiveSuperOp {D : ℕ} (φ : SuperOp D) : Prop :=
  ∀ ⦃X : Matrix (Fin D) (Fin D) ℂ⦄, X.PosSemidef → (φ X).PosSemidef

lemma isPositiveSuperOp_def {D : ℕ} (φ : SuperOp D) :
    IsPositiveSuperOp φ = ∀ ⦃X : Matrix (Fin D) (Fin D) ℂ⦄, X.PosSemidef → (φ X).PosSemidef := by
  rfl

/-- Characterization of positive super-operators by preservation of $\mathbb{S}_D$ into the PSD
cone. -/
lemma isPositiveSuperOp_iff_forall_state {D : ℕ} (φ : SuperOp D) :
    IsPositiveSuperOp φ ↔ ∀ ρ : DensityMatrix D, (φ ρ.mat).PosSemidef := by
  refine ⟨fun h ρ ↦ h ρ.posSemidef, fun h X hX ↦ ?_⟩
  by_cases hX0 : X = 0
  · subst hX0; rw [φ.map_zero]; exact Matrix.PosSemidef.zero
  · obtain ⟨t, ρ, ht, _, rfl⟩ := exists_densityMatrix_smul_of_posSemidef hX hX0
    rw [φ.map_smul]
    have hsmul : (t : ℂ) • φ ρ.mat = t • φ ρ.mat := by ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact (h ρ).smul ht.le

lemma IsPositiveSuperOp.comp {D : ℕ} {φ ψ : SuperOp D}
    (hφ : IsPositiveSuperOp φ) (hψ : IsPositiveSuperOp ψ) :
    IsPositiveSuperOp (φ.comp ψ) :=
  fun _ hX ↦ hφ (hψ hX)

lemma IsPositiveSuperOp.isHermitian_apply {D : ℕ} {φ : SuperOp D} (hφ : IsPositiveSuperOp φ)
    {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.IsHermitian) :
    (φ H).IsHermitian := by
  obtain ⟨P, Q, _, hP, hQ, _, _, rfl, _, _, _⟩ := exists_posSemidef_jordan_decomposition hH
  rw [φ.map_sub]
  exact (hφ hP).isHermitian.sub (hφ hQ).isHermitian

/-- Positivity of $\varphi$ is equivalent to positivity of $\varphi^\dagger$. -/
theorem isPositiveSuperOp_adjoint_iff {D : ℕ} (φ : SuperOp D) :
    IsPositiveSuperOp (superOpAdjoint φ) ↔ IsPositiveSuperOp φ := by
  have aux : ∀ ψ : SuperOp D, IsPositiveSuperOp ψ → IsPositiveSuperOp (superOpAdjoint ψ) := by
    intro ψ hψ B hB
    refine posSemidef_of_dotProduct_mulVec_real_nonneg _ fun v ↦ ?_
    rw [← hsInner_outerProductMatrix_left, ← hsInner_superOp_apply]
    exact hsInner_nonneg_of_posSemidef (hψ (outerProductMatrix_posSemidef v)) hB
  exact ⟨fun h ↦ superOpAdjoint_involutive φ ▸ aux _ h, aux φ⟩

lemma IsPositiveSuperOp.trace_apply_eq_trace_adjoint_one_mul {D : ℕ} {φ : SuperOp D}
    (hφ : IsPositiveSuperOp φ) (X : Matrix (Fin D) (Fin D) ℂ) :
    (φ X).trace = (superOpAdjoint φ 1 * X).trace := by
  have h1 : (superOpAdjoint φ 1).PosSemidef :=
    (isPositiveSuperOp_adjoint_iff φ).mpr hφ Matrix.PosSemidef.one
  rw [trace_superOp_apply_eq_hsInner, hsInner_def, h1.isHermitian.eq]

lemma isClosed_isPositiveSuperOp (D : ℕ) :
    IsClosed {φ : SuperOp D | IsPositiveSuperOp φ} := by
  have heq : {φ : SuperOp D | IsPositiveSuperOp φ} =
      ⋂ (X : {M : Matrix (Fin D) (Fin D) ℂ // M.PosSemidef}),
        (⋂ (i : Fin D), ⋂ (j : Fin D), {φ : SuperOp D | star (φ X.1 j i) = φ X.1 i j}) ∩
        (⋂ y : Fin D → ℂ, {φ : SuperOp D | 0 ≤ Complex.re (star y ⬝ᵥ φ X.1 *ᵥ y)}) := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    refine ⟨fun hφ ⟨X, hX⟩ ↦ ⟨fun i j ↦ ?_, fun y ↦ ?_⟩, fun h X hX ↦ ?_⟩
    · exact congrFun (congrFun (hφ hX).isHermitian.eq i) j
    · exact (Complex.nonneg_iff.mp ((hφ hX).dotProduct_mulVec_nonneg y)).1
    · have hherm : (φ X).IsHermitian := by ext i j; exact (h ⟨X, hX⟩).1 i j
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun y ↦ ?_
      rw [Complex.nonneg_iff]
      exact ⟨(h ⟨X, hX⟩).2 y, (im_dotProduct_mulVec_of_isHermitian hherm y).symm⟩
  rw [heq]
  refine isClosed_iInter fun X ↦ IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (continuous_star.comp (continuous_superOp_apply_entry X.1 j i))
        (continuous_superOp_apply_entry X.1 i j)
  · refine isClosed_iInter fun y ↦ isClosed_le continuous_const (Complex.continuous_re.comp ?_)
    simp only [dotProduct, mulVec]
    exact continuous_sum_complex_superOp Finset.univ _ fun i _ ↦ continuous_const.mul
      (continuous_sum_complex_superOp Finset.univ _ fun j _ ↦
        (continuous_superOp_apply_entry X.1 i j).mul continuous_const)

end Papers.arxiv_2509_08924
