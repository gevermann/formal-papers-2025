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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2509_08924.MatrixTraceNorm

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Quantum States, Interior States, and Trace-Norm State Space Topology

Formalizes the finite-dimensional quantum state space $\mathbb{S}_D$, interior $\mathbb{S}_D^\circ$,
boundary $\partial \mathbb{S}_D$, smallest eigenvalue $\eta(\rho)$, trace-norm metric compactness of
$\mathbb{S}_D$, openness of $\mathbb{S}_D^\circ$, and four-state decompositions in $\mathbb{M}_D$
from Section 2.2 and Section 3.4 of Pathirana and Schenker (`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».DensityMatrix`: quantum states $\mathbb{S}_D$, bundling the canonical
  `Matrix.IsDensityMatrix` predicate (`PosSemidef` with unit trace).
* `Papers.«arxiv-2509.08924».IsInteriorState`, `IsBoundaryState`, `InteriorState`,
  `maximallyMixedState`, `pureBasisState`, `smallestEigenvalue`: full-rank interior
  $\mathbb{S}_D^\circ$, boundary $\partial \mathbb{S}_D$, minimum eigenvalue $\eta(\rho)$,
  trace-norm `MetricSpace` and `CompactSpace` instances, and openness of $\mathbb{S}_D^\circ$.
* `Papers.«arxiv-2509.08924».exists_four_states_decomposition`: decomposition
  $X = \sum_{k=0}^3 \alpha_k \rho_k$ with $\rho_k \in \mathbb{S}_D$ and
  $\sum_{k=0}^3 \|\alpha_k\| \le 2 \|X\|_1$.

## Source correspondence

Corresponds to `Sections/2_prelim.tex`, Section
`\label{section:q_operations}`, Equation (2.5), and
`Sections/3_basic_results.tex` (four-state decomposition in the
proof of `\label{thm:super-op-convergence}`).

-/

public section

open Filter Function Metric Set Topology Matrix Unitary
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2509_08924

private lemma continuous_sum_complex {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (0 : ℂ))
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma ofReal_smul_matrix_eq {D : ℕ} (r : ℝ) (M : Matrix (Fin D) (Fin D) ℂ) :
    (r : ℂ) • M = r • M := by
  ext i j
  simp [Complex.real_smul]

/-- A quantum state (density matrix) in $\mathbb{S}_D$: a $D \times D$ complex matrix satisfying
`Matrix.IsDensityMatrix` (positive semidefinite of unit trace). -/
@[ext]
structure DensityMatrix (D : ℕ) where
  /-- Underlying $D \times D$ complex matrix. -/
  mat : Matrix (Fin D) (Fin D) ℂ
  /-- Canonical density-matrix predicate (`mat.PosSemidef ∧ mat.trace = 1`). -/
  isDensityMatrix : mat.IsDensityMatrix

/-- Positive semidefiniteness of a `DensityMatrix`. -/
lemma DensityMatrix.posSemidef {D : ℕ} (ρ : DensityMatrix D) : ρ.mat.PosSemidef :=
  ρ.isDensityMatrix.posSemidef

/-- Unit-trace normalization $\mathrm{Tr}(\rho) = 1$ of a `DensityMatrix`. -/
@[simp, grind =]
lemma DensityMatrix.trace_eq_one {D : ℕ} (ρ : DensityMatrix D) : ρ.mat.trace = 1 :=
  ρ.isDensityMatrix.trace

/-- Constructor for `DensityMatrix` from `PosSemidef` and `trace = 1`. -/
def DensityMatrix.mkOfPosSemidef {D : ℕ} (mat : Matrix (Fin D) (Fin D) ℂ)
    (hpos : mat.PosSemidef) (htr : mat.trace = 1) : DensityMatrix D :=
  ⟨mat, Matrix.isDensityMatrix_iff.mpr ⟨hpos, htr⟩⟩

@[simp]
lemma DensityMatrix.mkOfPosSemidef_mat {D : ℕ} (mat : Matrix (Fin D) (Fin D) ℂ)
    (hpos : mat.PosSemidef) (htr : mat.trace = 1) :
    (DensityMatrix.mkOfPosSemidef mat hpos htr).mat = mat := by rfl

/-- Characterization of `DensityMatrix` via `Matrix.IsDensityMatrix`. -/
lemma densityMatrix_iff {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    (∃ ρ : DensityMatrix D, ρ.mat = A) ↔ A.IsDensityMatrix :=
  ⟨fun ⟨ρ, h⟩ ↦ h ▸ ρ.isDensityMatrix, fun h ↦ ⟨⟨A, h⟩, rfl⟩⟩

/-- Existence of any density matrix in $\mathbb{S}_D$ implies `0 < D`. -/
lemma DensityMatrix.pos_dim {D : ℕ} (ρ : DensityMatrix D) : 0 < D :=
  Fin.pos_iff_nonempty.mpr ρ.isDensityMatrix.nonempty

@[simp, grind =]
lemma DensityMatrix.traceNorm_eq_one {D : ℕ} (ρ : DensityMatrix D) :
    ρ.mat.traceNorm = 1 := by
  rw [ρ.posSemidef.traceNorm_eq_re_trace, ρ.trace_eq_one]
  simp

/-- Every density matrix satisfies $\rho \le \mathbb{I}_D$ in Loewner order. -/
lemma DensityMatrix.one_sub_posSemidef {D : ℕ} (ρ : DensityMatrix D) :
    ((1 : Matrix (Fin D) (Fin D) ℂ) - ρ.mat).PosSemidef := by
  have h := le_traceNorm_smul_one_of_isHermitian ρ.posSemidef.isHermitian ρ.traceNorm_eq_one.le
  simpa using h

/-- Any nonzero positive semidefinite matrix is a positive real scalar multiple of a density
matrix. -/
lemma exists_densityMatrix_smul_of_posSemidef {D : ℕ}
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : X.PosSemidef) (hX0 : X ≠ 0) :
    ∃ (t : ℝ) (ρ : DensityMatrix D), 0 < t ∧ t = X.traceNorm ∧ X = (t : ℂ) • ρ.mat := by
  have htr_pos : 0 < Complex.re X.trace := by
    have hD : 0 < D := by
      by_contra! hle
      have hD0 : D = 0 := Nat.le_zero.mp hle
      subst hD0
      exact hX0 (Subsingleton.elim X 0)
    have : NeZero D := ⟨hD.ne'⟩
    simpa using re_hsInner_pos_of_posSemidef_of_posDef hX hX0 Matrix.PosDef.one
  set t : ℝ := Complex.re X.trace
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htr_pos.ne'
  have htr_eq : (t : ℂ) = X.trace :=
    Complex.conj_eq_iff_re.mp (by
      change star X.trace = X.trace
      rw [← Matrix.trace_conjTranspose, hX.isHermitian.eq])
  refine ⟨t, DensityMatrix.mkOfPosSemidef ((t⁻¹ : ℂ) • X)
    (by
      have hsmul : ((t⁻¹ : ℂ) • X) = (t⁻¹ : ℝ) • X := by
        rw [← Complex.ofReal_inv, ofReal_smul_matrix_eq]
      rw [hsmul]
      exact hX.smul (inv_nonneg.mpr htr_pos.le))
    (by rw [Matrix.trace_smul, ← htr_eq, smul_eq_mul, inv_mul_cancel₀ ht_ne]),
    htr_pos, hX.traceNorm_eq_re_trace.symm, ?_⟩
  rw [DensityMatrix.mkOfPosSemidef_mat, smul_smul, mul_inv_cancel₀ ht_ne, one_smul]

/-- The maximally mixed state $\frac{1}{D} \mathbb{I}_D \in \mathbb{S}_D^\circ$ when $D \ge 1$. -/
noncomputable def maximallyMixedState (D : ℕ) [NeZero D] : DensityMatrix D :=
  DensityMatrix.mkOfPosSemidef (((D : ℂ)⁻¹) • (1 : Matrix (Fin D) (Fin D) ℂ))
    (by
      have hD : (0 : ℝ) ≤ (D : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg D)
      have heq : ((D : ℂ)⁻¹) • (1 : Matrix (Fin D) (Fin D) ℂ) =
          ((D : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ofReal_smul_matrix_eq]
      rw [heq]
      exact Matrix.PosSemidef.one.smul hD)
    (by
      have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
      simp [Matrix.trace_smul, Matrix.trace_one, hD])

@[simp]
lemma maximallyMixedState_mat (D : ℕ) [NeZero D] :
    (maximallyMixedState D).mat = ((D : ℂ)⁻¹) • (1 : Matrix (Fin D) (Fin D) ℂ) := by rfl

/-- Any $X \in \mathbb{M}_D$ ($D \ge 1$) decomposes as $X = \sum_{k=0}^3 \alpha_k \rho_k$ with
$\rho_k \in \mathbb{S}_D$ and $\sum_{k=0}^3 \|\alpha_k\| \le 2 \|X\|_1$. -/
theorem exists_four_states_decomposition {D : ℕ} [NeZero D] (X : Matrix (Fin D) (Fin D) ℂ) :
    ∃ (α : Fin 4 → ℂ) (ρ : Fin 4 → DensityMatrix D),
      X = ∑ k : Fin 4, α k • (ρ k).mat ∧ ∑ k : Fin 4, ‖α k‖ ≤ 2 * X.traceNorm := by
  classical
  let ρ₀ : DensityMatrix D := maximallyMixedState D
  have psd_to_state : ∀ P : Matrix (Fin D) (Fin D) ℂ, P.PosSemidef →
      ∃ (t : ℝ) (σ : DensityMatrix D), 0 ≤ t ∧ t = P.traceNorm ∧ P = (t : ℂ) • σ.mat := by
    intro P hP
    by_cases hP0 : P = 0
    · subst hP0; exact ⟨0, ρ₀, le_rfl, by simp, by simp⟩
    · obtain ⟨t, σ, ht, htn, hPeq⟩ := exists_densityMatrix_smul_of_posSemidef hP hP0
      exact ⟨t, σ, ht.le, htn, hPeq⟩
  let H₁ : Matrix (Fin D) (Fin D) ℂ := (2⁻¹ : ℂ) • (X + Xᴴ)
  let H₂ : Matrix (Fin D) (Fin D) ℂ := (-Complex.I / 2 : ℂ) • (X - Xᴴ)
  have hH₁ : H₁.IsHermitian := by
    ext i j
    simp [H₁, Matrix.add_apply, Matrix.conjTranspose_apply, add_comm]
  have hH₂ : H₂.IsHermitian := by
    ext i j
    simp only [H₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hst : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by simp
    rw [hst]; ring
  have hX_decomp : X = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI2 : Complex.I * (-Complex.I / 2) = (2⁻¹ : ℂ) := by
      calc Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = 2⁻¹ := by rw [Complex.I_mul_I]; ring
    rw [← mul_assoc, hI2]
    norm_num; ring
  have hH₁_norm : H₁.traceNorm ≤ X.traceNorm := by
    change ((2⁻¹ : ℂ) • (X + Xᴴ)).traceNorm ≤ X.traceNorm
    rw [Matrix.traceNorm_smul]
    have h1 : (X + Xᴴ).traceNorm ≤ X.traceNorm + Xᴴ.traceNorm := Matrix.traceNorm_add_le _ _
    rw [Matrix.traceNorm_conjTranspose] at h1
    have hn : ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) := by norm_num
    rw [hn]; linarith
  have hH₂_norm : H₂.traceNorm ≤ X.traceNorm := by
    change ((-Complex.I / 2 : ℂ) • (X - Xᴴ)).traceNorm ≤ X.traceNorm
    rw [Matrix.traceNorm_smul]
    have h1 : (X - Xᴴ).traceNorm ≤ X.traceNorm + (-Xᴴ).traceNorm := by
      simpa [sub_eq_add_neg] using Matrix.traceNorm_add_le X (-Xᴴ)
    rw [Matrix.traceNorm_neg, Matrix.traceNorm_conjTranspose] at h1
    have hn : ‖(-Complex.I / 2 : ℂ)‖ = (2⁻¹ : ℝ) := by norm_num
    rw [hn]; linarith
  obtain ⟨P₁, Q₁, _, hP₁, hQ₁, _, _, hH₁_eq, _, _, hH₁_tr⟩ :=
    exists_posSemidef_jordan_decomposition hH₁
  obtain ⟨P₂, Q₂, _, hP₂, hQ₂, _, _, hH₂_eq, _, _, hH₂_tr⟩ :=
    exists_posSemidef_jordan_decomposition hH₂
  obtain ⟨t₀, σ₀, ht₀, htn₀, hP₁_eq⟩ := psd_to_state P₁ hP₁
  obtain ⟨t₁, σ₁, ht₁, htn₁, hQ₁_eq⟩ := psd_to_state Q₁ hQ₁
  obtain ⟨t₂, σ₂, ht₂, htn₂, hP₂_eq⟩ := psd_to_state P₂ hP₂
  obtain ⟨t₃, σ₃, ht₃, htn₃, hQ₂_eq⟩ := psd_to_state Q₂ hQ₂
  refine ⟨![(t₀ : ℂ), -(t₁ : ℂ), Complex.I * (t₂ : ℂ), -Complex.I * (t₃ : ℂ)],
    ![σ₀, σ₁, σ₂, σ₃], ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hX_decomp, hH₁_eq, hH₂_eq, hP₁_eq, hQ₁_eq, hP₂_eq, hQ₂_eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht₀, abs_of_nonneg ht₁, abs_of_nonneg ht₂, abs_of_nonneg ht₃]
    linarith

/-- A density matrix lies in the interior $\mathbb{S}_D^\circ$ if it is positive definite
(equivalently, has trivial kernel). -/
def IsInteriorState {D : ℕ} (ρ : DensityMatrix D) : Prop :=
  ρ.mat.PosDef

lemma isInteriorState_def {D : ℕ} (ρ : DensityMatrix D) :
    IsInteriorState ρ = ρ.mat.PosDef := by rfl

@[simp, grind =]
lemma isInteriorState_iff {D : ℕ} (ρ : DensityMatrix D) :
    IsInteriorState ρ ↔ ρ.mat.PosDef := by rfl

/-- Characterization of $\mathbb{S}_D^\circ$ via trivial kernel $\ker(\rho) = \{0\}$. -/
theorem isInteriorState_iff_ker_eq_bot {D : ℕ} (ρ : DensityMatrix D) :
    IsInteriorState ρ ↔ LinearMap.ker ρ.mat.mulVecLin = ⊥ := by
  rw [isInteriorState_iff, LinearMap.ker_eq_bot']
  refine ⟨fun h v hv ↦ ?_, fun hker ↦
      Matrix.PosDef.of_dotProduct_mulVec_pos ρ.posSemidef.isHermitian fun x hx ↦ ?_⟩
  · by_contra hv0
    have hpos := h.dotProduct_mulVec_pos hv0
    rw [Matrix.mulVecLin_apply] at hv
    simp [hv] at hpos
  · have hnonneg := ρ.posSemidef.dotProduct_mulVec_nonneg x
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · have hmul : ρ.mat.mulVecLin x = 0 := by
        rw [Matrix.mulVecLin_apply]
        exact ρ.posSemidef.dotProduct_mulVec_zero_iff.mp h0.symm
      exact absurd (hker x hmul) hx
    · exact hpos

/-- The boundary $\partial \mathbb{S}_D = \mathbb{S}_D \setminus \mathbb{S}_D^\circ$. -/
def IsBoundaryState {D : ℕ} (ρ : DensityMatrix D) : Prop :=
  ¬ IsInteriorState ρ

lemma isBoundaryState_def {D : ℕ} (ρ : DensityMatrix D) :
    IsBoundaryState ρ = ¬ IsInteriorState ρ := by rfl

@[simp, grind =]
lemma isBoundaryState_iff {D : ℕ} (ρ : DensityMatrix D) :
    IsBoundaryState ρ ↔ ¬ IsInteriorState ρ := by rfl

/-- Characterization of $\partial \mathbb{S}_D$ via existence of a zero eigenvalue. -/
theorem isBoundaryState_iff_exists_eigenvalue_zero {D : ℕ} (ρ : DensityMatrix D) :
    IsBoundaryState ρ ↔ ∃ i : Fin D, ρ.posSemidef.isHermitian.eigenvalues i = 0 := by
  rw [isBoundaryState_iff, isInteriorState_iff,
    ρ.posSemidef.isHermitian.posDef_iff_eigenvalues_pos]
  push Not
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, le_antisymm hi (ρ.posSemidef.eigenvalues_nonneg i)⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, hi.le⟩⟩

/-- Subtype of full-rank interior density matrices $\mathbb{S}_D^\circ$. -/
abbrev InteriorState (D : ℕ) := {ρ : DensityMatrix D // IsInteriorState ρ}

lemma isInteriorState_maximallyMixedState (D : ℕ) [NeZero D] :
    IsInteriorState (maximallyMixedState D) := by
  have hD : (0 : ℝ) < (D : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos D))
  rw [isInteriorState_iff, maximallyMixedState_mat]
  have heq : ((D : ℂ)⁻¹) • (1 : Matrix (Fin D) (Fin D) ℂ) =
      ((D : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ofReal_smul_matrix_eq]
  rw [heq]
  exact Matrix.PosDef.one.smul hD

noncomputable instance instInhabitedDensityMatrix (D : ℕ) [NeZero D] :
    Inhabited (DensityMatrix D) :=
  ⟨maximallyMixedState D⟩

noncomputable instance instInhabitedInteriorState (D : ℕ) [NeZero D] :
    Inhabited (InteriorState D) :=
  ⟨⟨maximallyMixedState D, isInteriorState_maximallyMixedState D⟩⟩

/-- Pure basis state $|i\rangle\langle i| \in \mathbb{S}_D$. -/
def pureBasisState {D : ℕ} (i : Fin D) : DensityMatrix D :=
  DensityMatrix.mkOfPosSemidef (Matrix.single i i 1)
    (by
      have heq : Matrix.single i i (1 : ℂ) = outerProductMatrix (Pi.single i 1) := by
        ext a b
        by_cases ha : a = i
        · subst ha
          by_cases hb : b = a
          · subst hb; simp [Matrix.single]
          · simp [Matrix.single, hb, Ne.symm hb]
        · simp [Matrix.single, ha, Ne.symm ha]
      rw [heq]
      exact outerProductMatrix_posSemidef _)
    (by
      rw [Matrix.trace, Fintype.sum_eq_single i]
      · simp [Matrix.single]
      · intro k hk; simp [Matrix.single, Ne.symm hk])

@[simp]
lemma pureBasisState_mat {D : ℕ} (i : Fin D) :
    (pureBasisState i).mat = Matrix.single i i 1 := by rfl

/-- When $D \ge 2$, every pure basis state $|i\rangle\langle i|$ lies on $\partial \mathbb{S}_D$. -/
lemma isBoundaryState_pureBasisState {D : ℕ} (hD : 2 ≤ D) (i : Fin D) :
    IsBoundaryState (pureBasisState i) := by
  rw [isBoundaryState_iff, isInteriorState_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  push Not
  have hi_lt : i.val < D := i.isLt
  have hex : ∃ j : Fin D, j ≠ i := by
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hv := congrArg Fin.val h
      simp [hi0] at hv
    · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
      have hv := congrArg Fin.val h
      exact hi0 hv.symm
  obtain ⟨j, hji⟩ := hex
  refine ⟨Pi.single j 1, ?_, fun h0 ↦ ?_⟩
  · ext a
    rw [Matrix.mulVecLin_apply, pureBasisState_mat, mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbj : b = j
    · subst hbj
      have hs0 : Matrix.single i i (1 : ℂ) a b = 0 := by
        simp [Matrix.single, Ne.symm hji]
      rw [hs0, zero_mul]
    · rw [Pi.single_eq_of_ne hbj, mul_zero]
  · have h1 := congrFun h0 j
    simp at h1

/-- Smallest eigenvalue $\eta(\rho)$ of a density matrix $\rho \in \mathbb{S}_D$. -/
noncomputable def smallestEigenvalue {D : ℕ} (ρ : DensityMatrix D) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp ρ.pos_dim))
    ρ.posSemidef.isHermitian.eigenvalues

lemma smallestEigenvalue_def {D : ℕ} (ρ : DensityMatrix D) :
    smallestEigenvalue ρ =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp ρ.pos_dim))
        ρ.posSemidef.isHermitian.eigenvalues := by rfl

lemma smallestEigenvalue_nonneg {D : ℕ} (ρ : DensityMatrix D) :
    0 ≤ smallestEigenvalue ρ := by
  rw [smallestEigenvalue_def, Finset.le_inf'_iff]
  intro i _
  exact ρ.posSemidef.eigenvalues_nonneg i

lemma smallestEigenvalue_le_one {D : ℕ} (ρ : DensityMatrix D) :
    smallestEigenvalue ρ ≤ 1 := by
  obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp ρ.pos_dim
  have h1 : smallestEigenvalue ρ ≤ ρ.posSemidef.isHermitian.eigenvalues i₀ :=
    Finset.inf'_le _ (Finset.mem_univ i₀)
  have hsum : ∑ i : Fin D, |ρ.posSemidef.isHermitian.eigenvalues i| = 1 := by
    rw [← ρ.posSemidef.isHermitian.traceNorm_eq_sum_abs_eigenvalues, ρ.traceNorm_eq_one]
  have h2 : ρ.posSemidef.isHermitian.eigenvalues i₀ ≤
      ∑ i : Fin D, |ρ.posSemidef.isHermitian.eigenvalues i| := by
    calc ρ.posSemidef.isHermitian.eigenvalues i₀
        ≤ |ρ.posSemidef.isHermitian.eigenvalues i₀| := le_abs_self _
      _ ≤ ∑ i : Fin D, |ρ.posSemidef.isHermitian.eigenvalues i| :=
          Finset.single_le_sum
            (f := fun j : Fin D ↦ |ρ.posSemidef.isHermitian.eigenvalues j|)
            (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
  linarith

lemma smallestEigenvalue_pos_iff {D : ℕ} (ρ : DensityMatrix D) :
    0 < smallestEigenvalue ρ ↔ IsInteriorState ρ := by
  rw [smallestEigenvalue_def, Finset.lt_inf'_iff, isInteriorState_iff,
    ρ.posSemidef.isHermitian.posDef_iff_eigenvalues_pos]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

lemma smallestEigenvalue_smul_one_le {D : ℕ} (ρ : DensityMatrix D) :
    (ρ.mat - (smallestEigenvalue ρ : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)).PosSemidef := by
  classical
  let U : Matrix (Fin D) (Fin D) ℂ := ρ.posSemidef.isHermitian.eigenvectorUnitary.1
  let d : Fin D → ℝ := fun j ↦ ρ.posSemidef.isHermitian.eigenvalues j - smallestEigenvalue ρ
  have hd_nonneg : ∀ j, 0 ≤ d j := fun j ↦
    sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ j))
  have hdiag_psd : (Matrix.diagonal (fun j ↦ (d j : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ RCLike.ofReal_nonneg.mpr (hd_nonneg j)
  have hspec :
      ρ.mat - (smallestEigenvalue ρ : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
      U * Matrix.diagonal (fun j ↦ (d j : ℂ)) * Uᴴ := by
    conv_lhs => rw [ρ.posSemidef.isHermitian.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    change U * Matrix.diagonal (RCLike.ofReal ∘ ρ.posSemidef.isHermitian.eigenvalues) * Uᴴ -
      (smallestEigenvalue ρ : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) = _
    have h1 : (smallestEigenvalue ρ : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
        U * Matrix.diagonal (fun _ ↦ (smallestEigenvalue ρ : ℂ)) * Uᴴ := by
      have hdiag1 : Matrix.diagonal (fun _ : Fin D ↦ (smallestEigenvalue ρ : ℂ)) =
          (smallestEigenvalue ρ : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← star_eq_conjTranspose,
        Unitary.mul_star_self_of_mem ρ.posSemidef.isHermitian.eigenvectorUnitary.2]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    by_cases hab : a = b <;> simp [d, hab]
  rw [hspec]
  exact hdiag_psd.mul_mul_conjTranspose_same U

/-- Convex combination `(1 - t) • ρ + t • δ` of two density matrices for `t ∈ [0, 1]`. -/
def convexCombState {D : ℕ} (ρ δ : DensityMatrix D) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    DensityMatrix D :=
  DensityMatrix.mkOfPosSemidef (((1 - t : ℝ) : ℂ) • ρ.mat + (t : ℂ) • δ.mat)
    (by
      rw [ofReal_smul_matrix_eq, ofReal_smul_matrix_eq]
      exact (ρ.posSemidef.smul (sub_nonneg.mpr ht1)).add (δ.posSemidef.smul ht0))
    (by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_eq_one, δ.trace_eq_one,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, sub_add_cancel,
        Complex.ofReal_one])

@[simp]
lemma convexCombState_mat {D : ℕ} (ρ δ : DensityMatrix D) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (convexCombState ρ δ ht0 ht1).mat = ((1 - t : ℝ) : ℂ) • ρ.mat + (t : ℂ) • δ.mat := by rfl

lemma isInteriorState_convexCombState {D : ℕ} (ρ : DensityMatrix D) {δ : DensityMatrix D}
    (hδ : IsInteriorState δ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsInteriorState (convexCombState ρ δ ht0.le ht1) := by
  rw [isInteriorState_iff, convexCombState_mat]
  have h1 : (((1 - t : ℝ) : ℂ) • ρ.mat).PosSemidef := by
    rw [ofReal_smul_matrix_eq]
    exact ρ.posSemidef.smul (sub_nonneg.mpr ht1)
  have h2 : ((t : ℂ) • δ.mat).PosDef := by
    rw [ofReal_smul_matrix_eq]
    exact hδ.smul ht0
  exact h2.posSemidef_add h1

/-- Trace-norm metric space structure on `DensityMatrix D`. -/
noncomputable instance instMetricSpaceDensityMatrix (D : ℕ) : MetricSpace (DensityMatrix D) where
  dist ρ δ := (ρ.mat - δ.mat).traceNorm
  dist_self ρ := by simp
  dist_comm ρ δ := by rw [← Matrix.traceNorm_neg, neg_sub]
  dist_triangle ρ δ σ := by
    have h : ρ.mat - σ.mat = (ρ.mat - δ.mat) + (δ.mat - σ.mat) := by abel
    rw [h]
    exact Matrix.traceNorm_add_le _ _
  eq_of_dist_eq_zero {ρ δ} h := by
    ext1
    exact sub_eq_zero.mp (Matrix.traceNorm_eq_zero_iff.mp h)

lemma DensityMatrix.dist_eq {D : ℕ} (ρ δ : DensityMatrix D) :
    dist ρ δ = (ρ.mat - δ.mat).traceNorm := by rfl

lemma DensityMatrix.dist_le_two {D : ℕ} (ρ δ : DensityMatrix D) :
    dist ρ δ ≤ 2 := by
  rw [DensityMatrix.dist_eq, sub_eq_add_neg]
  calc (ρ.mat + -δ.mat).traceNorm
      ≤ ρ.mat.traceNorm + (-δ.mat).traceNorm := Matrix.traceNorm_add_le _ _
    _ = 2 := by rw [Matrix.traceNorm_neg, ρ.traceNorm_eq_one, δ.traceNorm_eq_one]; norm_num

noncomputable instance instMeasurableSpaceDensityMatrix (D : ℕ) :
    MeasurableSpace (DensityMatrix D) :=
  borel (DensityMatrix D)

instance instBorelSpaceDensityMatrix (D : ℕ) : BorelSpace (DensityMatrix D) :=
  ⟨rfl⟩

@[continuity]
lemma continuous_densityMatrix_entry (D : ℕ) (i j : Fin D) :
    Continuous (fun ρ : DensityMatrix D ↦ ρ.mat i j) := by
  refine Metric.continuous_iff.mpr fun ρ ε hε ↦ ⟨ε, hε, fun δ hδ ↦ ?_⟩
  rw [Complex.dist_eq, ← Matrix.sub_apply]
  exact (norm_entry_le_traceNorm (δ.mat - ρ.mat) i j).trans_lt hδ

@[continuity]
lemma continuous_densityMatrix_mat (D : ℕ) :
    Continuous (fun ρ : DensityMatrix D ↦ ρ.mat) := by
  change Continuous (fun ρ : DensityMatrix D ↦ (fun i j : Fin D ↦ ρ.mat i j))
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_densityMatrix_entry D i j

/-- Compactness of `DensityMatrix D` in the trace-norm topology. -/
instance instCompactSpaceDensityMatrix (D : ℕ) : CompactSpace (DensityMatrix D) := by
  let S : Set (Fin D × Fin D → ℂ) :=
    {v | (∀ i j, ‖v (i, j)‖ ≤ 1) ∧
      (Matrix.of (fun i j ↦ v (i, j))).PosSemidef ∧
      (Matrix.of (fun i j ↦ v (i, j))).trace = 1}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {v : Fin D × Fin D → ℂ | ∀ i j, ‖v (i, j)‖ ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (continuous_norm.comp (continuous_apply (i, j))) continuous_const
    have h2 : IsClosed {v : Fin D × Fin D → ℂ |
        (Matrix.of (fun i j ↦ v (i, j))).PosSemidef} := by
      have heq : {v : Fin D × Fin D → ℂ | (Matrix.of (fun i j ↦ v (i, j))).PosSemidef} =
          (⋂ (i : Fin D), ⋂ (j : Fin D), {v | star (v (j, i)) = v (i, j)}) ∩
          (⋂ x : Fin D → ℂ, {v | 0 ≤ Complex.re
            (star x ⬝ᵥ Matrix.of (fun i j ↦ v (i, j)) *ᵥ x)}) := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        refine ⟨fun hv ↦ ⟨fun i j ↦ ?_, fun x ↦ ?_⟩, fun ⟨hherm, hquad⟩ ↦ ?_⟩
        · exact congrFun (congrFun hv.isHermitian.eq i) j
        · exact (Complex.nonneg_iff.mp (hv.dotProduct_mulVec_nonneg x)).1
        · have hH : (Matrix.of (fun i j ↦ v (i, j))).IsHermitian := by
            ext i j; exact hherm i j
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
          rw [Complex.nonneg_iff]
          exact ⟨hquad x, (im_dotProduct_mulVec_of_isHermitian hH x).symm⟩
      rw [heq]
      refine IsClosed.inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq (continuous_star.comp (continuous_apply (j, i))) (continuous_apply (i, j)))
        (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
      refine Complex.continuous_re.comp ?_
      simp only [dotProduct, mulVec, Matrix.of_apply]
      exact continuous_sum_complex Finset.univ _ fun i _ ↦ continuous_const.mul
        (continuous_sum_complex Finset.univ _ fun j _ ↦
          (continuous_apply (i, j)).mul continuous_const)
    have h3 : IsClosed {v : Fin D × Fin D → ℂ |
        (Matrix.of (fun i j ↦ v (i, j))).trace = 1} := by
      refine isClosed_eq ?_ continuous_const
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      exact continuous_sum_complex Finset.univ _ fun i _ ↦ continuous_apply (i, i)
    exact h1.inter (h2.inter h3)
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv ↦ ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro ⟨i, j⟩
    exact hv.1 i j
  have hS_compact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  let f : S → DensityMatrix D := fun v ↦
    DensityMatrix.mkOfPosSemidef (Matrix.of (fun i j ↦ v.1 (i, j))) v.2.2.1 v.2.2.2
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro u
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hC : 0 < (D * D + 1 : ℝ) := by positivity
    refine ⟨ε / (D * D + 1), div_pos hε hC, fun v huv ↦ ?_⟩
    rw [DensityMatrix.dist_eq]
    have hdiff : (f v).mat - (f u).mat = Matrix.of (fun i j ↦ v.1 (i, j) - u.1 (i, j)) := by
      ext i j; simp [f]
    rw [hdiff]
    have hle1 : (Matrix.of (fun i j ↦ v.1 (i, j) - u.1 (i, j))).traceNorm ≤
        ∑ i : Fin D, ∑ j : Fin D, ‖v.1 (i, j) - u.1 (i, j)‖ :=
      traceNorm_le_sum_norm_entry _
    have hle2 : ∑ i : Fin D, ∑ j : Fin D, ‖v.1 (i, j) - u.1 (i, j)‖ ≤
        ∑ _i : Fin D, ∑ _j : Fin D, dist v u := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      change ‖v.1 (i, j) - u.1 (i, j)‖ ≤ dist v.1 u.1
      rw [dist_eq_norm]
      exact norm_le_pi_norm (v.1 - u.1) (i, j)
    have hsum_c : (∑ _i : Fin D, ∑ _j : Fin D, dist v u) = (D * D : ℝ) * dist v u := by
      simp [mul_assoc]
    have hlt : (D * D : ℝ) * dist v u < ε := by
      have h1 : (D * D : ℝ) * dist v u ≤ (D * D + 1 : ℝ) * dist v u :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      have h2 : (D * D + 1 : ℝ) * dist v u < (D * D + 1 : ℝ) * (ε / (D * D + 1)) :=
        mul_lt_mul_of_pos_left huv hC
      rw [mul_div_cancel₀ _ hC.ne'] at h2
      exact h1.trans_lt h2
    exact (hle1.trans (hle2.trans_eq hsum_c)).trans_lt hlt
  have hrange : Set.range f = Set.univ := by
    refine Set.eq_univ_of_forall fun ρ ↦ ?_
    have hvS : (fun p : Fin D × Fin D ↦ ρ.mat p.1 p.2) ∈ S := by
      refine ⟨fun i j ↦ (norm_entry_le_traceNorm ρ.mat i j).trans_eq ρ.traceNorm_eq_one, ?_, ?_⟩
      · have hmat : Matrix.of (fun i j ↦ ρ.mat i j) = ρ.mat := by ext i j; rfl
        rw [hmat]; exact ρ.posSemidef
      · have hmat : Matrix.of (fun i j ↦ ρ.mat i j) = ρ.mat := by ext i j; rfl
        rw [hmat]; exact ρ.trace_eq_one
    refine ⟨⟨fun p ↦ ρ.mat p.1 p.2, hvS⟩, ?_⟩
    ext i j
    rfl
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
  exact isCompact_univ_iff.mp (hrange ▸ isCompact_range hf_cont)

/-- The interior $\mathbb{S}_D^\circ$ is open in $\mathbb{S}_D$ in the trace-norm topology. -/
theorem isOpen_interiorStates (D : ℕ) :
    IsOpen {ρ : DensityMatrix D | IsInteriorState ρ} := by
  rw [Metric.isOpen_iff]
  intro ρ hρ
  have hη : 0 < smallestEigenvalue ρ := (smallestEigenvalue_pos_iff ρ).mpr hρ
  refine ⟨smallestEigenvalue ρ, hη, fun δ hδ ↦ ?_⟩
  rw [mem_ball, DensityMatrix.dist_eq] at hδ
  rw [Set.mem_ofPred_eq, isInteriorState_iff]
  have hherm : δ.mat.IsHermitian := δ.posSemidef.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hx_norm_pos : 0 < ∑ i : Fin D, ‖x i‖ ^ 2 := by
    by_contra! hle
    have h0 : ∑ i : Fin D, ‖x i‖ ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖x i‖)).mp h0
    apply hx
    ext i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hi0 i (Finset.mem_univ i)))
  have hρ_psd := smallestEigenvalue_smul_one_le ρ
  have hρ_lb : smallestEigenvalue ρ * ∑ i : Fin D, ‖x i‖ ^ 2 ≤
      Complex.re (star x ⬝ᵥ ρ.mat *ᵥ x) := by
    have hnn :=
      (Complex.nonneg_iff.mp (hρ_psd.dotProduct_mulVec_nonneg x)).1
    have hsub : star x ⬝ᵥ (ρ.mat - (smallestEigenvalue ρ : ℂ) •
        (1 : Matrix (Fin D) (Fin D) ℂ)) *ᵥ x =
        star x ⬝ᵥ ρ.mat *ᵥ x -
          ((smallestEigenvalue ρ : ℂ) * ∑ i : Fin D, ((‖x i‖ ^ 2 : ℝ) : ℂ)) := by
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      congr 2
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm ((starRingEnd ℂ) (x i)) (x i),
        Complex.mul_conj', ← Complex.ofReal_pow]
    rw [hsub, Complex.sub_re] at hnn
    have hre_smul :
        Complex.re ((smallestEigenvalue ρ : ℂ) * ∑ i : Fin D, ((‖x i‖ ^ 2 : ℝ) : ℂ)) =
          smallestEigenvalue ρ * ∑ i : Fin D, ‖x i‖ ^ 2 := by
      rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith
  have hdiff_herm : (ρ.mat - δ.mat).IsHermitian :=
    ρ.posSemidef.isHermitian.sub δ.posSemidef.isHermitian
  have hdiff_ub : |Complex.re (star x ⬝ᵥ (ρ.mat - δ.mat) *ᵥ x)| ≤
      (ρ.mat - δ.mat).traceNorm * ∑ i : Fin D, ‖x i‖ ^ 2 :=
    abs_re_dotProduct_mulVec_le_traceNorm hdiff_herm x
  have hdiff_sub : star x ⬝ᵥ (ρ.mat - δ.mat) *ᵥ x =
      star x ⬝ᵥ ρ.mat *ᵥ x - star x ⬝ᵥ δ.mat *ᵥ x := by
    simp [sub_mulVec, dotProduct_sub]
  rw [hdiff_sub, Complex.sub_re] at hdiff_ub
  have hdiff_le := (le_abs_self _).trans hdiff_ub
  have hstrict : (δ.mat - ρ.mat).traceNorm * ∑ i : Fin D, ‖x i‖ ^ 2 <
      smallestEigenvalue ρ * ∑ i : Fin D, ‖x i‖ ^ 2 :=
    mul_lt_mul_of_pos_right hδ hx_norm_pos
  rw [← Matrix.traceNorm_neg, neg_sub] at hstrict
  have him0 : Complex.im (star x ⬝ᵥ δ.mat *ᵥ x) = 0 :=
    im_dotProduct_mulVec_of_isHermitian hherm x
  rw [Complex.pos_iff]
  exact ⟨by linarith, him0.symm⟩

/-- The boundary $\partial \mathbb{S}_D$ is closed in $\mathbb{S}_D$ in the trace-norm topology. -/
theorem isClosed_boundaryStates (D : ℕ) :
    IsClosed {ρ : DensityMatrix D | IsBoundaryState ρ} :=
  (isOpen_interiorStates D).isClosed_compl

end Papers.arxiv_2509_08924
