module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Bar-Shalom, Alexander Ovseevich,
   Michael Margaliot, "Guardian maps for continuous-time systems: A Lie-algebraic approach",
   arXiv:2509.17016, https://arxiv.org/abs/2509.17016v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed

/-!
# Lie Differentiation of Continuous Matrix Group Representations

This file formalizes the Lie-theoretic differentiation of continuous real matrix group
representations `R : GL n ℝ →* GL m ℝ` into Lie algebra representations
`Matrix n n ℝ →ₗ⁅ℝ⁆ Matrix m m ℝ`, together with the Kronecker-square example `g ↦ g ⊗ₖ g`
differentiating to the Kronecker sum `A ↦ A ⊕ A`.

## Main declarations

* `Papers.arxiv_2509_17016.expGL`: the matrix exponential as an element of `GL n ℝ`, with
  `expGL_val`, `expGL_zero`, `expGL_neg`, `expGL_add_smul`, `expGL_conj`, `continuous_expGL`.
* `Papers.arxiv_2509_17016.groupRep_one`, `Papers.arxiv_2509_17016.groupRep_inv`,
  `Papers.arxiv_2509_17016.groupRep_conj`: basic algebraic properties of group representations.
* `Papers.arxiv_2509_17016.groupRepDeriv`: directional derivative at the identity along
  one-parameter subgroups `t ↦ R (exp (t • A))`.
* `Papers.arxiv_2509_17016.hasDerivAt_groupRep_exp`,
  `Papers.arxiv_2509_17016.groupRep_exp_smul`, `Papers.arxiv_2509_17016.groupRepDeriv_smul`,
  `Papers.arxiv_2509_17016.groupRepDeriv_add`, `Papers.arxiv_2509_17016.groupRepDeriv_lie`:
  regularity of one-parameter subgroups, Lie–Trotter additivity, and bracket preservation from
  continuity alone.
* `Papers.arxiv_2509_17016.lieRepOfGroupRep`: bundled Lie algebra representation
  `Matrix n n ℝ →ₗ⁅ℝ⁆ Matrix m m ℝ`, with `lieRepOfGroupRep_eq_of_hasDerivAt`.
* `Papers.arxiv_2509_17016.kronSelfGroupRep`,
  `Papers.arxiv_2509_17016.kronSelfGroupRep_continuous`,
  `Papers.arxiv_2509_17016.lieRepOfGroupRep_kronSelfGroupRep`: Kronecker-square representation
  and its differentiation to `Matrix.kroneckerSum A A`.

## Source correspondence

Corresponds to `main.tex`, Section II (Preliminaries):
* Equation `\eqref{eq:def_rho}`–`\eqref{eq:gr_rep}` (lines 750–766): `expGL`, `groupRepDeriv`,
  `hasDerivAt_groupRep_exp`, `groupRep_exp_smul`, `lieRepOfGroupRep`,
  `lieRepOfGroupRep_eq_of_hasDerivAt`.
* Example `\ref{exa:oplus_lie_aleg}` (lines 767–787): `kronSelfGroupRep`,
  `kronSelfGroupRep_continuous`, `lieRepOfGroupRep_kronSelfGroupRep`.
* Remark `\ref{rem:gropu_I}` (lines 790–808): `groupRep_one`, `groupRep_inv`, `groupRep_conj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_17016

open Filter Topology
open scoped Kronecker

/-! ### 0. Entrywise calculus and operator-norm transport bridges -/

section Bridges

private theorem matrix_sum_single_eq {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (A : Matrix p q ℝ) :
    ∑ i : p, ∑ j : q, A i j • Matrix.single i j (1 : ℝ) = A := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  rw [Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj])
    (fun h ↦ absurd (Finset.mem_univ b) h)]
  simp

private theorem continuous_linearMap_matrix {p q r s : Type*} [Finite p] [Finite q]
    (f : Matrix p q ℝ →ₗ[ℝ] Matrix r s ℝ) :
    Continuous f := by
  have := Fintype.ofFinite p
  have := Fintype.ofFinite q
  classical
  have heq : (f : Matrix p q ℝ → Matrix r s ℝ) =
      fun A ↦ ∑ i : p, ∑ j : q, A i j • f (Matrix.single i j (1 : ℝ)) := by
    funext A
    conv_lhs => rw [← matrix_sum_single_eq A]
    simp only [map_sum, map_smul]
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact (continuous_id.matrix_elem i j).smul continuous_const

private theorem matrix_hasDerivAt_of_entrywise {p q : Type*} [Finite p] [Finite q]
    {f : ℝ → Matrix p q ℝ} {f' : Matrix p q ℝ} {t₀ : ℝ}
    (h : ∀ i : p, ∀ j : q, HasDerivAt (fun t ↦ f t i j) (f' i j) t₀) :
    HasDerivAt f f' t₀ := by
  have := Fintype.ofFinite p
  have := Fintype.ofFinite q
  classical
  rw [hasDerivAt_iff_hasFDerivAt]
  refine HasFDerivAt.of_isLittleOTVS ?_
  have hterm : ∀ i : p, ∀ j : q,
      (fun x : ℝ ↦ (f x i j - f t₀ i j - (x - t₀) * f' i j) • Matrix.single i j (1 : ℝ))
        =o[ℝ; 𝓝 t₀] (fun x : ℝ ↦ x - t₀) := by
    intro i j
    let s : ℝ →L[ℝ] Matrix p q ℝ :=
      ContinuousLinearMap.toSpanSingleton ℝ (Matrix.single i j (1 : ℝ))
    have hs := s.isBigOTVS_comp.trans_isLittleOTVS (h i j).hasFDerivAt.isLittleOTVS
    simpa [s, Function.comp_def, smul_eq_mul] using hs
  have hsum := Asymptotics.IsLittleOTVS.sum (s := (Finset.univ : Finset p)) fun i _ ↦
    Asymptotics.IsLittleOTVS.sum (s := (Finset.univ : Finset q)) fun j _ ↦ hterm i j
  refine hsum.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  simp only [Finset.sum_apply]
  have hL : (∑ i : p, ∑ j : q,
      (f x i j - f t₀ i j - (x - t₀) * f' i j) • Matrix.single i j (1 : ℝ)) =
      ∑ i : p, ∑ j : q, (f x - f t₀ - (x - t₀) • f') i j • Matrix.single i j (1 : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hL, matrix_sum_single_eq]
  simp

private theorem matrix_hasDerivAt_entrywise {p q : Type*}
    {f : ℝ → Matrix p q ℝ} {f' : Matrix p q ℝ} {t₀ : ℝ}
    (h : HasDerivAt f f' t₀) (i : p) (j : q) :
    HasDerivAt (fun t ↦ f t i j) (f' i j) t₀ := by
  let e : Matrix p q ℝ →L[ℝ] ℝ :=
    ⟨Matrix.entryLinearMap ℝ ℝ i j, continuous_id.matrix_elem i j⟩
  rw [hasDerivAt_iff_hasFDerivAt]
  refine HasFDerivAt.of_isLittleOTVS ?_
  have he := e.isBigOTVS_comp.trans_isLittleOTVS h.hasFDerivAt.isLittleOTVS
  refine he.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp [e, Function.comp_def]
  simp [smul_eq_mul]
  rfl

private theorem matrix_hasDerivAt_unique {p q : Type*}
    {f : ℝ → Matrix p q ℝ} {M₁ M₂ : Matrix p q ℝ} {t₀ : ℝ}
    (h1 : HasDerivAt f M₁ t₀) (h2 : HasDerivAt f M₂ t₀) : M₁ = M₂ := by
  ext i j
  exact (matrix_hasDerivAt_entrywise h1 i j).unique (matrix_hasDerivAt_entrywise h2 i j)

private theorem matrix_deriv_eq_of_hasDerivAt {p q : Type*}
    {f : ℝ → Matrix p q ℝ} {f' : Matrix p q ℝ} {t₀ : ℝ}
    (h : HasDerivAt f f' t₀) : deriv f t₀ = f' := by
  have hdiff : DifferentiableAt ℝ f t₀ := h.hasFDerivAt.differentiableAt
  have h1 : HasDerivAt f (deriv f t₀) t₀ := by
    rw [deriv, ← fderivWithin_univ, hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ]
    rw [fderivWithin_def]
    split_ifs with h0 h1
    · convert h0 using 1
      exact ContinuousLinearMap.ext_ring (by simp)
    · convert Classical.choose_spec h1 using 1
      exact ContinuousLinearMap.ext_ring (by simp)
    · exact absurd (differentiableWithinAt_univ.mpr hdiff) h1
  exact matrix_hasDerivAt_unique h1 h

section OperatorHelpers

open scoped Matrix.Norms.Operator

private noncomputable def entryCLM {p q : Type*} [Fintype p] [Fintype q] (i : p) (j : q) :
    Matrix p q ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).mkContinuous 1 fun A ↦ by
    simpa using Matrix.norm_apply_le_linfty_opNorm A i j

private theorem continuous_exp_matrix {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (NormedSpace.exp : Matrix n n ℝ → Matrix n n ℝ) := by
  refine continuous_matrix fun i j ↦ ?_
  have hc : Continuous (fun A : Matrix n n ℝ ↦ entryCLM i j (NormedSpace.exp A)) :=
    (entryCLM i j).continuous.comp NormedSpace.exp_continuous
  exact hc

private theorem hasDerivAt_exp_smul_const_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A)) (NormedSpace.exp (t • A) * A) t := by
  refine matrix_hasDerivAt_of_entrywise fun i j ↦ ?_
  exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)

end OperatorHelpers

end Bridges

/-! ### 1. Matrix exponential into `GL` and basic representation identities -/

section ExpGL

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix exponential `NormedSpace.exp A` packaged as an element of `GL n ℝ`. -/
noncomputable def expGL (A : Matrix n n ℝ) : GL n ℝ :=
  (Matrix.isUnit_exp A).unit

/-- Definitional expansion of `expGL`. -/
theorem expGL_def (A : Matrix n n ℝ) : expGL A = (Matrix.isUnit_exp A).unit :=
  rfl

/-- Coercing `expGL A` back to `Matrix n n ℝ` recovers `NormedSpace.exp A`. -/
@[simp, grind =]
theorem expGL_val (A : Matrix n n ℝ) : (expGL A : Matrix n n ℝ) = NormedSpace.exp A :=
  rfl

/-- The exponential of the zero matrix is the identity in `GL n ℝ`. -/
@[simp]
theorem expGL_zero : expGL (0 : Matrix n n ℝ) = 1 := by
  ext i j
  simp [NormedSpace.exp_zero]

/-- Negating the matrix inverts `expGL A` in `GL n ℝ`. -/
@[simp]
theorem expGL_neg (A : Matrix n n ℝ) : expGL (-A) = (expGL A)⁻¹ := by
  apply Units.ext
  rw [expGL_val, Matrix.GeneralLinearGroup.coe_inv, expGL_val, Matrix.exp_neg]

/-- Exponentials of commuting matrices multiply in `GL n ℝ`. -/
theorem expGL_add_of_commute {A B : Matrix n n ℝ} (h : Commute A B) :
    expGL (A + B) = expGL A * expGL B := by
  apply Units.ext
  rw [expGL_val, Matrix.GeneralLinearGroup.coe_mul, expGL_val, expGL_val,
    Matrix.exp_add_of_commute A B h]

/-- Scaling the same matrix turns addition of scalars into multiplication in `GL n ℝ`. -/
theorem expGL_add_smul (s t : ℝ) (A : Matrix n n ℝ) :
    expGL ((s + t) • A) = expGL (s • A) * expGL (t • A) := by
  rw [add_smul]
  exact expGL_add_of_commute (((Commute.refl A).smul_left s).smul_right t)

/-- Conjugation in `Matrix n n ℝ` by `g : GL n ℝ` commutes with `expGL`. -/
theorem expGL_conj (g : GL n ℝ) (A : Matrix n n ℝ) :
    expGL ((g : Matrix n n ℝ) * A * ((g⁻¹ : GL n ℝ) : Matrix n n ℝ)) = g * expGL A * g⁻¹ := by
  apply Units.ext
  simpa only [expGL_val, Matrix.GeneralLinearGroup.coe_mul] using
    Matrix.exp_units_conj g A

/-- The map `A ↦ expGL A` from `Matrix n n ℝ` to `GL n ℝ` is continuous. -/
theorem continuous_expGL : Continuous (expGL : Matrix n n ℝ → GL n ℝ) := by
  refine Units.continuous_iff.mpr ⟨continuous_exp_matrix, ?_⟩
  have hneg : (fun A : Matrix n n ℝ ↦ (((expGL A)⁻¹ : GL n ℝ) : Matrix n n ℝ)) =
      fun A ↦ NormedSpace.exp (-A) := by
    funext A
    rw [← expGL_neg, expGL_val]
  rw [hneg]
  exact continuous_exp_matrix.comp continuous_neg

end ExpGL

section GroupRepBasic

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- A group representation maps the identity matrix to the identity matrix. -/
theorem groupRep_one (R : GL n ℝ →* GL m ℝ) : R 1 = 1 :=
  R.map_one

/-- The inverse of `R h` is `R h⁻¹`. -/
theorem groupRep_inv (R : GL n ℝ →* GL m ℝ) (h : GL n ℝ) : (R h)⁻¹ = R h⁻¹ :=
  (R.map_inv h).symm

/-- A group representation preserves conjugation `h * g * h⁻¹`. -/
theorem groupRep_conj (R : GL n ℝ →* GL m ℝ) (h g : GL n ℝ) :
    R (h * g * h⁻¹) = R h * R g * (R h)⁻¹ := by
  simp only [map_mul, map_inv]

end GroupRepBasic

/-! ### 2. One-parameter subgroup regularity and Lie–Trotter product formula -/

section OneParamSubgroup

private def MatOp (m : Type*) := Matrix m m ℝ

section MatOpInstances

variable {m : Type*} [Fintype m] [DecidableEq m]

private noncomputable instance : NormedRing (MatOp m) :=
  Matrix.linftyOpNormedRing (n := m) (α := ℝ)

private noncomputable instance : NormedAlgebra ℝ (MatOp m) :=
  Matrix.linftyOpNormedAlgebra (R := ℝ) (n := m) (α := ℝ)

private noncomputable instance : CompleteSpace (MatOp m) := by
  open scoped Matrix.Norms.Operator in
  exact Matrix.linftyOpCompleteSpace (p := m) (q := m) (R := ℝ)

private def toMatOp : Matrix m m ℝ → MatOp m := id
private def ofMatOp : MatOp m → Matrix m m ℝ := id

private theorem continuous_toMatOp : Continuous (toMatOp : Matrix m m ℝ → MatOp m) := by
  have heq : (toMatOp : Matrix m m ℝ → MatOp m) =
      fun A ↦ ∑ i : m, ∑ j : m, A i j • toMatOp (Matrix.single i j (1 : ℝ)) := by
    funext A
    change A = ∑ i : m, ∑ j : m, A i j • Matrix.single i j (1 : ℝ)
    exact (matrix_sum_single_eq A).symm
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact (continuous_id.matrix_elem i j).smul continuous_const

private noncomputable def matOpEntryCLM (i j : m) : MatOp m →L[ℝ] ℝ :=
  ({ toFun := fun A : MatOp m ↦ (ofMatOp A) i j
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : MatOp m →ₗ[ℝ] ℝ).mkContinuous 1 fun A ↦ by
    open scoped Matrix.Norms.Operator in
    have hnorm : ‖(ofMatOp A : Matrix m m ℝ)‖ = ‖A‖ := rfl
    change ‖(ofMatOp A) i j‖ ≤ 1 * ‖A‖
    rw [one_mul, ← hnorm]
    exact Matrix.norm_apply_le_linfty_opNorm (ofMatOp A) i j

private theorem continuous_ofMatOp_entry (i j : m) :
    Continuous (fun A : MatOp m ↦ (ofMatOp A) i j) :=
  (matOpEntryCLM i j).continuous

private theorem isOpen_isUnit_matOp : IsOpen {A : MatOp m | IsUnit A} := by
  have hdet : Continuous (fun A : MatOp m ↦ (ofMatOp A).det) := by
    simp_rw [Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul ?_ _
    exact continuous_finsetProd _ fun k _ ↦ continuous_ofMatOp_entry (σ k) k
  have heq : {A : MatOp m | IsUnit A} = (fun A : MatOp m ↦ (ofMatOp A).det) ⁻¹' {0}ᶜ := by
    ext A
    have hunit : IsUnit A ↔ IsUnit (ofMatOp A) :=
      ⟨fun ⟨u, hu⟩ ↦ ⟨⟨ofMatOp u.val, ofMatOp u.inv, u.val_inv, u.inv_val⟩, hu⟩,
       fun ⟨u, hu⟩ ↦ ⟨⟨toMatOp u.val, toMatOp u.inv, u.val_inv, u.inv_val⟩, hu⟩⟩
    change IsUnit A ↔ _
    rw [hunit]
    simp [Matrix.isUnit_iff_isUnit_det]
  rw [heq]
  exact isOpen_compl_singleton.preimage hdet

private theorem ofMatOp_exp_eq (A : Matrix m m ℝ) :
    ofMatOp (NormedSpace.exp (toMatOp A)) = NormedSpace.exp A := by
  ext i j
  have hs1 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) * ((A ^ k) i j))
      (ofMatOp (NormedSpace.exp (toMatOp A)) i j) := by
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (toMatOp A)).map
      (matOpEntryCLM i j) (matOpEntryCLM i j).continuous
    refine h0.congr_fun fun k ↦ ?_
    change (ofMatOp ((k.factorial⁻¹ : ℝ) • (toMatOp A ^ k))) i j = _
    rfl
  have hs2 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) * ((A ^ k) i j))
      (NormedSpace.exp A i j) := by
    open scoped Matrix.Norms.Operator in
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map
      (entryCLM i j) (entryCLM i j).continuous
    refine h0.congr_fun fun k ↦ ?_
    change ((k.factorial⁻¹ : ℝ) • (A ^ k)) i j = _
    rfl
  exact hs1.unique hs2

private theorem one_param_subgroup_eq_exp {γ : ℝ → Matrix m m ℝ}
    (hγ_cont : Continuous γ) (hγ_zero : γ 0 = 1)
    (hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t) :
    ∃ M : Matrix m m ℝ,
      (∀ t : ℝ, HasDerivAt γ (γ t * M) t) ∧
      (∀ t : ℝ, γ t = NormedSpace.exp (t • M)) := by
  let γo : ℝ → MatOp m := fun t ↦ toMatOp (γ t)
  have hγo_cont : Continuous γo := continuous_toMatOp.comp hγ_cont
  have hγo_zero : γo 0 = 1 := hγ_zero
  have hγo_add : ∀ s t : ℝ, γo (s + t) = γo s * γo t := hγ_add
  let F : ℝ → MatOp m := fun t ↦ ∫ u in (0 : ℝ)..t, γo u
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (γo t) t := fun t ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hγo_cont.intervalIntegrable 0 t)
      hγo_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hγo_cont.continuousAt).hasDerivAt
  have h_slope : Tendsto (fun δ : ℝ ↦ δ⁻¹ • F δ) (𝓝[>] (0 : ℝ)) (𝓝 (1 : MatOp m)) := by
    have h0 : HasDerivAt F 1 0 := by simpa only [hγo_zero] using hF_deriv 0
    have hsl := h0.tendsto_slope_zero_right
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ _
    simp [F]
  have h_unit_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), IsUnit (δ⁻¹ • F δ) :=
    h_slope.eventually (isOpen_isUnit_matOp.mem_nhds isUnit_one)
  obtain ⟨δ, hδ_unit, hδ_pos⟩ := (h_unit_ev.and self_mem_nhdsWithin).exists
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  have hFδ_unit : IsUnit (F δ) := by
    have hδ_mat : IsUnit (δ • (1 : MatOp m)) := by
      refine ⟨⟨δ • (1 : MatOp m), δ⁻¹ • (1 : MatOp m), ?_, ?_⟩, rfl⟩
      · rw [smul_mul_smul_comm, mul_inv_cancel₀ hδ_ne, mul_one, one_smul]
      · rw [smul_mul_smul_comm, inv_mul_cancel₀ hδ_ne, mul_one, one_smul]
    have h1 : (δ • (1 : MatOp m)) * (δ⁻¹ • F δ) = F δ := by
      rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hδ_ne, one_smul]
    rw [← h1]
    exact hδ_mat.mul hδ_unit
  obtain ⟨U, hU⟩ := hFδ_unit
  have h_eq : ∀ t : ℝ, γo t = (F (t + δ) - F t) * (U⁻¹ : (MatOp m)ˣ) := by
    intro t
    have hmul : γo t * F δ = F (t + δ) - F t := by
      let L : MatOp m →L[ℝ] MatOp m := ContinuousLinearMap.mul ℝ (MatOp m) (γo t)
      have hL : γo t * F δ = ∫ u in (0 : ℝ)..δ, γo t * γo u := by
        simpa [L, F] using (L.intervalIntegral_comp_comm (hγo_cont.intervalIntegrable 0 δ)).symm
      rw [hL]
      have hcongr : (∫ u in (0 : ℝ)..δ, γo t * γo u) = ∫ u in (0 : ℝ)..δ, γo (t + u) :=
        intervalIntegral.integral_congr fun u _ ↦ (hγo_add t u).symm
      rw [hcongr, intervalIntegral.integral_comp_add_left γo t]
      have hint : IntervalIntegrable γo MeasureTheory.volume 0 (t + δ) :=
        hγo_cont.intervalIntegrable 0 (t + δ)
      have hint2 : IntervalIntegrable γo MeasureTheory.volume 0 t :=
        hγo_cont.intervalIntegrable 0 t
      simpa [F, zero_add] using (intervalIntegral.integral_interval_sub_left hint hint2).symm
    calc γo t = γo t * (F δ * (U⁻¹ : (MatOp m)ˣ)) := by
          rw [← hU, Units.mul_inv, mul_one]
      _ = (γo t * F δ) * (U⁻¹ : (MatOp m)ˣ) := by rw [mul_assoc]
      _ = (F (t + δ) - F t) * (U⁻¹ : (MatOp m)ˣ) := by rw [hmul]
  have hγo_diff : Differentiable ℝ γo := by
    intro t
    have h1 : HasDerivAt (fun s ↦ F (s + δ)) (γo (t + δ)) t := by
      simpa only [Function.comp_def, id_eq, one_smul] using
        (hF_deriv (t + δ)).scomp_of_eq t ((hasDerivAt_id t).add_const δ) rfl
    have h2 : HasDerivAt (fun s ↦ F (s + δ) - F s) (γo (t + δ) - γo t) t :=
      h1.sub (hF_deriv t)
    have h3 : HasDerivAt (fun s ↦ (F (s + δ) - F s) * (U⁻¹ : (MatOp m)ˣ))
        ((γo (t + δ) - γo t) * (U⁻¹ : (MatOp m)ˣ)) t :=
      h2.mul_const _
    have hfun : γo = fun s ↦ (F (s + δ) - F s) * (U⁻¹ : (MatOp m)ˣ) := funext h_eq
    rw [hfun]
    exact h3.differentiableAt
  have hγo_deriv : ∀ t : ℝ, HasDerivAt γo (γo t * deriv γo 0) t := by
    intro t
    have h_lhs := (hγo_diff t).hasDerivAt.scomp_of_eq 0 ((hasDerivAt_id 0).const_add t)
      (add_zero t).symm
    have h_rhs := (hγo_diff 0).hasDerivAt.const_mul (γo t)
    have h_fun_eq : (fun s ↦ γo (t + s)) = fun s ↦ γo t * γo s := funext (hγo_add t)
    have h_lhs' : HasDerivAt (fun s ↦ γo t * γo s) (deriv γo t) 0 := by
      rw [← h_fun_eq]
      simpa only [Function.comp_def, id_eq, one_smul] using h_lhs
    have h_eq_deriv : γo t * deriv γo 0 = deriv γo t := h_rhs.unique h_lhs'
    rw [h_eq_deriv]
    exact (hγo_diff t).hasDerivAt
  let M : Matrix m m ℝ := ofMatOp (deriv γo 0)
  refine ⟨M, fun t ↦ ?_, fun t ↦ ?_⟩
  · refine matrix_hasDerivAt_of_entrywise fun i j ↦ ?_
    exact (matOpEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hγo_deriv t)
  · let Mo : MatOp m := deriv γo 0
    let h : ℝ → MatOp m := fun s ↦ γo s * NormedSpace.exp (s • (-Mo))
    have hh_deriv : ∀ s : ℝ, HasDerivAt h 0 s := by
      intro s
      have h1 := hγo_deriv s
      have h2 := hasDerivAt_exp_smul_const' (-Mo) s
      have hmul := h1.mul h2
      convert hmul using 1
      dsimp only [Mo]
      noncomm_ring
    have hh_const : h t = h 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hh_deriv s).differentiableAt)
        (fun s ↦ (hh_deriv s).deriv) t 0
    dsimp only [h] at hh_const
    rw [zero_smul, NormedSpace.exp_zero, hγo_zero, mul_one] at hh_const
    have hexp_o : γo t = NormedSpace.exp (t • Mo) := by
      have hcomm : Commute (t • (-Mo)) (t • Mo) :=
        ((Commute.refl Mo).neg_left.smul_left t).smul_right t
      have hsum_exp : NormedSpace.exp (t • (-Mo)) * NormedSpace.exp (t • Mo) = 1 := by
        have hrad := NormedSpace.expSeries_radius_eq_top ℝ (MatOp m)
        let r := (NormedSpace.expSeries ℝ (MatOp m)).radius
        have hm1 : t • (-Mo) ∈ Metric.eball (0 : MatOp m) r := by
          dsimp [r]; rw [hrad]; exact edist_lt_top _ _
        have hm2 : t • Mo ∈ Metric.eball (0 : MatOp m) r := by
          dsimp [r]; rw [hrad]; exact edist_lt_top _ _
        calc NormedSpace.exp (t • (-Mo)) * NormedSpace.exp (t • Mo)
            = NormedSpace.exp (t • (-Mo) + t • Mo) :=
              (NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm hm1 hm2).symm
          _ = NormedSpace.exp (0 : MatOp m) := by rw [← smul_add, neg_add_cancel, smul_zero]
          _ = 1 := NormedSpace.exp_zero
      calc γo t = γo t * (NormedSpace.exp (t • (-Mo)) * NormedSpace.exp (t • Mo)) := by
            rw [hsum_exp, mul_one]
        _ = (γo t * NormedSpace.exp (t • (-Mo))) * NormedSpace.exp (t • Mo) := by rw [mul_assoc]
        _ = NormedSpace.exp (t • Mo) := by rw [hh_const, one_mul]
    calc γ t = ofMatOp (γo t) := rfl
      _ = ofMatOp (NormedSpace.exp (toMatOp (t • M))) := by rw [hexp_o]; rfl
      _ = NormedSpace.exp (t • M) := ofMatOp_exp_eq (t • M)

end MatOpInstances

end OneParamSubgroup

section LieTrotter

open scoped Matrix.Norms.Operator

private theorem linfty_opNorm_one_le {d : Type*} [Fintype d] [DecidableEq d] :
    ‖(1 : Matrix d d ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp

private theorem linfty_opNorm_pow_le {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  rcases k with _ | k
  · simpa using linfty_opNorm_one_le
  · exact norm_pow_le' A (Nat.succ_pos k)

private theorem linfty_opNorm_exp_le {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • A ^ k) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' A
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖(k.factorial⁻¹ : ℝ) • A ^ k‖) :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A
  have hreal_sum : Summable (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ‖A‖ ^ k) := by
    simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial ‖A‖
  calc ‖NormedSpace.exp A‖ = ‖∑' k : ℕ, (k.factorial⁻¹ : ℝ) • A ^ k‖ := by rw [hsum.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖(k.factorial⁻¹ : ℝ) • A ^ k‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖A‖ ^ k := by
      refine hnorm_sum.tsum_le_tsum (fun k ↦ ?_) hreal_sum
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      exact linfty_opNorm_pow_le A k
    _ = Real.exp ‖A‖ := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      refine tsum_congr fun k ↦ ?_
      ring

private theorem factorial_add_two_ge_two_pow (m : ℕ) : 2 ^ (m + 1) ≤ (m + 2).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private theorem linfty_opNorm_exp_sub_one_sub_le {d : Type*} [Fintype d] [DecidableEq d]
    {Z : Matrix d d ℝ} (hZ : ‖Z‖ ≤ 1) :
    ‖NormedSpace.exp Z - (1 + Z)‖ ≤ ‖Z‖ ^ 2 := by
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • Z ^ k) (NormedSpace.exp Z) :=
    NormedSpace.exp_series_hasSum_exp' Z
  have h_tsum : Summable (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • Z ^ k) := hsum.summable
  have hsplit := h_tsum.sum_add_tsum_nat_add 2
  rw [hsum.tsum_eq] at hsplit
  have hhead : ∑ i ∈ Finset.range 2, (i.factorial⁻¹ : ℝ) • Z ^ i = 1 + Z := by
    simp [Finset.sum_range_succ]
  rw [hhead] at hsplit
  have hdiff : NormedSpace.exp Z - (1 + Z) =
      ∑' m : ℕ, (((m + 2).factorial⁻¹ : ℝ) • Z ^ (m + 2)) :=
    sub_eq_of_eq_add' hsplit.symm
  rw [hdiff]
  have hnorm_tail : Summable (fun m : ℕ ↦ ‖((m + 2).factorial⁻¹ : ℝ) • Z ^ (m + 2)‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) Z).comp_injective (add_left_injective 2)
  have hgeom : Summable (fun m : ℕ ↦ ‖Z‖ ^ 2 * (2⁻¹ : ℝ) ^ (m + 1)) :=
    (summable_geometric_two.mul_left (2⁻¹ : ℝ)).mul_left (‖Z‖ ^ 2) |>.congr fun m ↦ by ring
  calc ‖∑' m : ℕ, (((m + 2).factorial⁻¹ : ℝ) • Z ^ (m + 2))‖
      ≤ ∑' m : ℕ, ‖(((m + 2).factorial⁻¹ : ℝ) • Z ^ (m + 2))‖ :=
        norm_tsum_le_tsum_norm hnorm_tail
    _ ≤ ∑' m : ℕ, ‖Z‖ ^ 2 * (2⁻¹ : ℝ) ^ (m + 1) := by
        refine hnorm_tail.tsum_le_tsum (fun m ↦ ?_) hgeom
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hpow : ‖Z ^ (m + 2)‖ ≤ ‖Z‖ ^ 2 := by
          calc ‖Z ^ (m + 2)‖ ≤ ‖Z‖ ^ (m + 2) := norm_pow_le' Z (by omega)
            _ = ‖Z‖ ^ 2 * ‖Z‖ ^ m := by ring
            _ ≤ ‖Z‖ ^ 2 * 1 ^ m := by gcongr
            _ = ‖Z‖ ^ 2 := by simp
        have hfac : ((m + 2).factorial : ℝ)⁻¹ ≤ (2⁻¹ : ℝ) ^ (m + 1) := by
          calc ((m + 2).factorial : ℝ)⁻¹
              ≤ ((2 : ℝ) ^ (m + 1))⁻¹ :=
                inv_anti₀ (by positivity) (by exact_mod_cast factorial_add_two_ge_two_pow m)
            _ = (2⁻¹ : ℝ) ^ (m + 1) := (inv_pow (2 : ℝ) (m + 1)).symm
        calc ((m + 2).factorial : ℝ)⁻¹ * ‖Z ^ (m + 2)‖
            ≤ (2⁻¹ : ℝ) ^ (m + 1) * ‖Z‖ ^ 2 := mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
          _ = ‖Z‖ ^ 2 * (2⁻¹ : ℝ) ^ (m + 1) := mul_comm _ _
    _ = ‖Z‖ ^ 2 * ∑' m : ℕ, (2⁻¹ : ℝ) ^ (m + 1) := tsum_mul_left
    _ = ‖Z‖ ^ 2 := by
        have hhalf : ∑' m : ℕ, (2⁻¹ : ℝ) ^ (m + 1) = 1 := by
          have : (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ (m + 1)) = fun m ↦ (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ m := by
            ext m; ring
          rw [this, tsum_mul_left]
          simp only [← one_div, tsum_geometric_two]
          norm_num
        rw [hhalf, mul_one]

private theorem pow_sub_pow_eq_sum {𝔸 : Type*} [Ring 𝔸] (a b : 𝔸) (k : ℕ) :
    a ^ k - b ^ k = ∑ j ∈ Finset.range k, a ^ j * (a - b) * b ^ (k - 1 - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = (a ^ k - b ^ k) * b + a ^ k * (a - b) := by
      simp only [pow_succ, sub_mul, mul_sub]
      abel
    rw [hsplit, ih, Finset.sum_mul, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hpow : k - 1 - j + 1 = k - j := by omega
      simp only [mul_assoc, ← pow_succ, hpow, Nat.add_sub_cancel]
    · simp

private theorem tendsto_lie_trotter_norm_op {d : Type*} [Fintype d] [DecidableEq d]
    (X Y : Matrix d d ℝ) :
    Tendsto
      (fun k : ℕ ↦
        ‖(NormedSpace.exp ((1 / (k : ℝ)) • X) * NormedSpace.exp ((1 / (k : ℝ)) • Y)) ^ k -
          NormedSpace.exp (X + Y)‖)
      atTop (𝓝 0) := by
  let U : ℕ → Matrix d d ℝ := fun k ↦
    NormedSpace.exp ((1 / (k : ℝ)) • X) * NormedSpace.exp ((1 / (k : ℝ)) • Y)
  let V : ℕ → Matrix d d ℝ := fun k ↦ NormedSpace.exp ((1 / (k : ℝ)) • (X + Y))
  let C : ℝ := ‖X‖ * ‖Y‖ + 2 * ‖Y‖ ^ 2 + Real.exp 1 * ‖X‖ ^ 2 + (‖X‖ + ‖Y‖) ^ 2
  let M : ℝ := Real.exp (2 * (‖X‖ + ‖Y‖)) * C
  have h_tendsto_zero : Tendsto (fun k : ℕ ↦ M / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_tendsto_zero
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (‖X‖ + ‖Y‖) + 1)] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hXY_le : ‖X‖ + ‖Y‖ ≤ (k : ℝ) := by
    have h1 : ‖X‖ + ‖Y‖ ≤ ↑(Nat.ceil (‖X‖ + ‖Y‖)) := Nat.le_ceil _
    have h2 : (Nat.ceil (‖X‖ + ‖Y‖) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (‖X‖ + ‖Y‖) ≤ k)
    exact h1.trans h2
  have hVk_pow : V k ^ k = NormedSpace.exp (X + Y) := by
    dsimp [V]
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_one_div_cancel hk_pos.ne', one_smul]
  change ‖U k ^ k - NormedSpace.exp (X + Y)‖ ≤ M / (k : ℝ)
  rw [← hVk_pow, pow_sub_pow_eq_sum]
  let Xk := (1 / (k : ℝ)) • X
  let Yk := (1 / (k : ℝ)) • Y
  have hXk_norm : ‖Xk‖ = ‖X‖ / (k : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
  have hYk_norm : ‖Yk‖ = ‖Y‖ / (k : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
  have hXk_le : ‖Xk‖ ≤ 1 := by
    rw [hXk_norm, div_le_one hk_pos]
    exact le_trans (le_add_of_nonneg_right (norm_nonneg Y)) hXY_le
  have hYk_le : ‖Yk‖ ≤ 1 := by
    rw [hYk_norm, div_le_one hk_pos]
    exact le_trans (le_add_of_nonneg_left (norm_nonneg X)) hXY_le
  have hXYk_le : ‖Xk + Yk‖ ≤ 1 := by
    calc ‖Xk + Yk‖ ≤ ‖Xk‖ + ‖Yk‖ := norm_add_le _ _
      _ = (‖X‖ + ‖Y‖) / (k : ℝ) := by rw [hXk_norm, hYk_norm, add_div]
      _ ≤ 1 := (div_le_one hk_pos).mpr hXY_le
  have hR1 := linfty_opNorm_exp_sub_one_sub_le hXk_le
  have hR2 := linfty_opNorm_exp_sub_one_sub_le hYk_le
  have hR3 := linfty_opNorm_exp_sub_one_sub_le hXYk_le
  let R1 := NormedSpace.exp Xk - (1 + Xk)
  let R2 := NormedSpace.exp Yk - (1 + Yk)
  let R3 := NormedSpace.exp (Xk + Yk) - (1 + (Xk + Yk))
  have hUV_eq : U k - V k = Xk * Yk + (1 + Xk) * R2 + R1 * NormedSpace.exp Yk - R3 := by
    have hE1 : NormedSpace.exp Xk = 1 + Xk + R1 := (add_sub_cancel (1 + Xk) _).symm
    have hE2 : NormedSpace.exp Yk = 1 + Yk + R2 := (add_sub_cancel (1 + Yk) _).symm
    have hE3 : NormedSpace.exp (Xk + Yk) = 1 + (Xk + Yk) + R3 :=
      (add_sub_cancel (1 + (Xk + Yk)) _).symm
    dsimp [U, V]
    rw [smul_add]
    change NormedSpace.exp Xk * NormedSpace.exp Yk - NormedSpace.exp (Xk + Yk) = _
    calc NormedSpace.exp Xk * NormedSpace.exp Yk - NormedSpace.exp (Xk + Yk)
        = (1 + Xk) * NormedSpace.exp Yk + R1 * NormedSpace.exp Yk - (1 + (Xk + Yk) + R3) := by
          rw [hE1, hE3, add_mul]
      _ = (1 + Xk) * (1 + Yk + R2) + R1 * NormedSpace.exp Yk - (1 + (Xk + Yk) + R3) := by
          rw [hE2]
      _ = Xk * Yk + (1 + Xk) * R2 + R1 * NormedSpace.exp Yk - R3 := by
          noncomm_ring
  have hUV_bound : ‖U k - V k‖ ≤ C / (k : ℝ) ^ 2 := by
    rw [hUV_eq]
    have ht1 : ‖Xk * Yk‖ ≤ ‖X‖ * ‖Y‖ / (k : ℝ) ^ 2 := by
      calc ‖Xk * Yk‖ ≤ ‖Xk‖ * ‖Yk‖ := norm_mul_le _ _
        _ = ‖X‖ * ‖Y‖ / (k : ℝ) ^ 2 := by rw [hXk_norm, hYk_norm]; ring
    have ht2 : ‖(1 + Xk) * R2‖ ≤ 2 * ‖Y‖ ^ 2 / (k : ℝ) ^ 2 := by
      have h1X : ‖(1 : Matrix d d ℝ) + Xk‖ ≤ 2 := by
        calc ‖(1 : Matrix d d ℝ) + Xk‖ ≤ ‖(1 : Matrix d d ℝ)‖ + ‖Xk‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add linfty_opNorm_one_le hXk_le
          _ = 2 := by norm_num
      calc ‖(1 + Xk) * R2‖ ≤ ‖(1 : Matrix d d ℝ) + Xk‖ * ‖R2‖ := norm_mul_le _ _
        _ ≤ 2 * ‖Yk‖ ^ 2 := mul_le_mul h1X hR2 (norm_nonneg _) (by positivity)
        _ = 2 * ‖Y‖ ^ 2 / (k : ℝ) ^ 2 := by rw [hYk_norm]; ring
    have ht3 : ‖R1 * NormedSpace.exp Yk‖ ≤ Real.exp 1 * ‖X‖ ^ 2 / (k : ℝ) ^ 2 := by
      have hexpY : ‖NormedSpace.exp Yk‖ ≤ Real.exp 1 :=
        (linfty_opNorm_exp_le Yk).trans (Real.exp_le_exp.mpr hYk_le)
      calc ‖R1 * NormedSpace.exp Yk‖ ≤ ‖R1‖ * ‖NormedSpace.exp Yk‖ := norm_mul_le _ _
        _ ≤ ‖Xk‖ ^ 2 * Real.exp 1 := mul_le_mul hR1 hexpY (norm_nonneg _) (by positivity)
        _ = Real.exp 1 * ‖X‖ ^ 2 / (k : ℝ) ^ 2 := by rw [hXk_norm]; ring
    have ht4 : ‖R3‖ ≤ (‖X‖ + ‖Y‖) ^ 2 / (k : ℝ) ^ 2 := by
      calc ‖R3‖ ≤ ‖Xk + Yk‖ ^ 2 := hR3
        _ ≤ (‖Xk‖ + ‖Yk‖) ^ 2 := by gcongr; exact norm_add_le _ _
        _ = (‖X‖ + ‖Y‖) ^ 2 / (k : ℝ) ^ 2 := by rw [hXk_norm, hYk_norm]; ring
    calc ‖Xk * Yk + (1 + Xk) * R2 + R1 * NormedSpace.exp Yk - R3‖
        ≤ ‖Xk * Yk + (1 + Xk) * R2 + R1 * NormedSpace.exp Yk‖ + ‖R3‖ := norm_sub_le _ _
      _ ≤ (‖Xk * Yk‖ + ‖(1 + Xk) * R2‖ + ‖R1 * NormedSpace.exp Yk‖) + ‖R3‖ := by
          gcongr; exact norm_add₃_le
      _ ≤ (‖X‖ * ‖Y‖ / (k : ℝ) ^ 2 + 2 * ‖Y‖ ^ 2 / (k : ℝ) ^ 2 +
            Real.exp 1 * ‖X‖ ^ 2 / (k : ℝ) ^ 2) + (‖X‖ + ‖Y‖) ^ 2 / (k : ℝ) ^ 2 := by
          gcongr
      _ = C / (k : ℝ) ^ 2 := by simp only [C]; ring
  have hU_pow : ∀ j : ℕ, j ≤ k → ‖U k ^ j‖ ≤ Real.exp (‖X‖ + ‖Y‖) := by
    intro j hj
    have hU1 : ‖U k‖ ≤ Real.exp ((‖X‖ + ‖Y‖) / (k : ℝ)) := by
      calc ‖NormedSpace.exp Xk * NormedSpace.exp Yk‖
          ≤ ‖NormedSpace.exp Xk‖ * ‖NormedSpace.exp Yk‖ := norm_mul_le _ _
        _ ≤ Real.exp ‖Xk‖ * Real.exp ‖Yk‖ :=
            mul_le_mul (linfty_opNorm_exp_le _) (linfty_opNorm_exp_le _)
              (norm_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (‖Xk‖ + ‖Yk‖) := (Real.exp_add _ _).symm
        _ = Real.exp ((‖X‖ + ‖Y‖) / (k : ℝ)) := by rw [hXk_norm, hYk_norm, add_div]
    calc ‖U k ^ j‖ ≤ ‖U k‖ ^ j := linfty_opNorm_pow_le _ _
      _ ≤ (Real.exp ((‖X‖ + ‖Y‖) / (k : ℝ))) ^ j :=
          pow_le_pow_left₀ (norm_nonneg _) hU1 j
      _ = Real.exp ((j : ℝ) * ((‖X‖ + ‖Y‖) / (k : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((k : ℝ) * ((‖X‖ + ‖Y‖) / (k : ℝ))) := by gcongr
      _ = Real.exp (‖X‖ + ‖Y‖) := by rw [mul_div_cancel₀ _ hk_pos.ne']
  have hV_pow : ∀ j : ℕ, j ≤ k → ‖V k ^ j‖ ≤ Real.exp (‖X‖ + ‖Y‖) := by
    intro j hj
    have hV1 : ‖V k‖ ≤ Real.exp ((‖X‖ + ‖Y‖) / (k : ℝ)) := by
      dsimp [V]
      rw [smul_add]
      calc ‖NormedSpace.exp (Xk + Yk)‖ ≤ Real.exp ‖Xk + Yk‖ := linfty_opNorm_exp_le _
        _ ≤ Real.exp (‖Xk‖ + ‖Yk‖) := Real.exp_le_exp.mpr (norm_add_le _ _)
        _ = Real.exp ((‖X‖ + ‖Y‖) / (k : ℝ)) := by rw [hXk_norm, hYk_norm, add_div]
    calc ‖V k ^ j‖ ≤ ‖V k‖ ^ j := linfty_opNorm_pow_le _ _
      _ ≤ (Real.exp ((‖X‖ + ‖Y‖) / (k : ℝ))) ^ j :=
          pow_le_pow_left₀ (norm_nonneg _) hV1 j
      _ = Real.exp ((j : ℝ) * ((‖X‖ + ‖Y‖) / (k : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((k : ℝ) * ((‖X‖ + ‖Y‖) / (k : ℝ))) := by gcongr
      _ = Real.exp (‖X‖ + ‖Y‖) := by rw [mul_div_cancel₀ _ hk_pos.ne']
  calc ‖∑ j ∈ Finset.range k, U k ^ j * (U k - V k) * V k ^ (k - 1 - j)‖
      ≤ ∑ j ∈ Finset.range k, ‖U k ^ j * (U k - V k) * V k ^ (k - 1 - j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, (Real.exp (2 * (‖X‖ + ‖Y‖)) * (C / (k : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have h1 := hU_pow j hj.le
        have h2 := hV_pow (k - 1 - j) (by omega)
        calc ‖U k ^ j * (U k - V k) * V k ^ (k - 1 - j)‖
            ≤ ‖U k ^ j‖ * ‖U k - V k‖ * ‖V k ^ (k - 1 - j)‖ := by
              calc ‖U k ^ j * (U k - V k) * V k ^ (k - 1 - j)‖
                  ≤ ‖U k ^ j * (U k - V k)‖ * ‖V k ^ (k - 1 - j)‖ := norm_mul_le _ _
                _ ≤ (‖U k ^ j‖ * ‖U k - V k‖) * ‖V k ^ (k - 1 - j)‖ := by
                    gcongr; exact norm_mul_le _ _
          _ ≤ Real.exp (‖X‖ + ‖Y‖) * (C / (k : ℝ) ^ 2) * Real.exp (‖X‖ + ‖Y‖) := by
              gcongr
          _ = Real.exp (2 * (‖X‖ + ‖Y‖)) * (C / (k : ℝ) ^ 2) := by
              have hexp2 : Real.exp (‖X‖ + ‖Y‖) * Real.exp (‖X‖ + ‖Y‖) =
                  Real.exp (2 * (‖X‖ + ‖Y‖)) := by
                rw [← Real.exp_add, two_mul]
              rw [mul_right_comm, hexp2]
    _ = (k : ℝ) * (Real.exp (2 * (‖X‖ + ‖Y‖)) * (C / (k : ℝ) ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = M / (k : ℝ) := by
        dsimp [M]
        field_simp [hk_pos.ne']

end LieTrotter

section LieTrotterDefault

private theorem tendsto_lie_trotter {d : Type*} [Fintype d] [DecidableEq d]
    (X Y : Matrix d d ℝ) :
    Tendsto
      (fun k : ℕ ↦
        (NormedSpace.exp ((1 / (k : ℝ)) • X) * NormedSpace.exp ((1 / (k : ℝ)) • Y)) ^ k)
      atTop (𝓝 (NormedSpace.exp (X + Y))) := by
  have hnorm := tendsto_lie_trotter_norm_op X Y
  change Tendsto
    (fun k : ℕ ↦ fun i : d ↦ fun j : d ↦
      ((NormedSpace.exp ((1 / (k : ℝ)) • X) * NormedSpace.exp ((1 / (k : ℝ)) • Y)) ^ k) i j)
    atTop (𝓝 (fun i : d ↦ fun j : d ↦ NormedSpace.exp (X + Y) i j))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hnorm
  open scoped Matrix.Norms.Operator in
  exact Matrix.norm_apply_le_linfty_opNorm
    ((NormedSpace.exp ((1 / (k : ℝ)) • X) * NormedSpace.exp ((1 / (k : ℝ)) • Y)) ^ k -
      NormedSpace.exp (X + Y)) i j

end LieTrotterDefault

/-! ### 3. Differentiating a continuous representation gives a Lie algebra homomorphism -/

section LieRep

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Directional derivative at `0` of a group representation `R` along `t ↦ exp (t • A)`. -/
noncomputable def groupRepDeriv (R : GL n ℝ →* GL m ℝ) (A : Matrix n n ℝ) : Matrix m m ℝ :=
  deriv (fun t : ℝ ↦ ((R (expGL (t • A)) : GL m ℝ) : Matrix m m ℝ)) 0

/-- Definitional expansion of `groupRepDeriv`. -/
theorem groupRepDeriv_def (R : GL n ℝ →* GL m ℝ) (A : Matrix n n ℝ) :
    groupRepDeriv R A = deriv (fun t : ℝ ↦ ((R (expGL (t • A)) : GL m ℝ) : Matrix m m ℝ)) 0 :=
  rfl

private theorem one_param_groupRep_props (R : GL n ℝ →* GL m ℝ) (hR : Continuous R)
    (A : Matrix n n ℝ) :
    ∃ M : Matrix m m ℝ,
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ((R (expGL (s • A)) : GL m ℝ) : Matrix m m ℝ))
        (((R (expGL (t • A)) : GL m ℝ) : Matrix m m ℝ) * M) t) ∧
      (∀ t : ℝ, ((R (expGL (t • A)) : GL m ℝ) : Matrix m m ℝ) =
        NormedSpace.exp (t • M)) := by
  let γ : ℝ → Matrix m m ℝ := fun t ↦ ((R (expGL (t • A)) : GL m ℝ) : Matrix m m ℝ)
  have hγ_cont : Continuous γ :=
    Units.continuous_val.comp
      (hR.comp (continuous_expGL.comp (continuous_id.smul continuous_const)))
  have hγ_zero : γ 0 = 1 := by
    simp [γ, zero_smul, expGL_zero, map_one]
  have hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t := by
    intro s t
    simp [γ, expGL_add_smul, map_mul]
  exact one_param_subgroup_eq_exp hγ_cont hγ_zero hγ_add

/-- A continuous group representation is differentiable along every one-parameter subgroup
`t ↦ exp (t • A)`, with derivative `groupRepDeriv R A` at `t = 0`. -/
theorem hasDerivAt_groupRep_exp (R : GL n ℝ →* GL m ℝ) (hR : Continuous R)
    (A : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((R (expGL (t • A)) : GL m ℝ) : Matrix m m ℝ))
      (groupRepDeriv R A) 0 := by
  obtain ⟨M, hderiv, _⟩ := one_param_groupRep_props R hR A
  have h0 : HasDerivAt (fun t : ℝ ↦ ((R (expGL (t • A)) : GL m ℝ) : Matrix m m ℝ)) M 0 := by
    simpa only [zero_smul, expGL_zero, map_one, Matrix.GeneralLinearGroup.coe_one, one_mul] using
      hderiv 0
  have hderiv_eq : groupRepDeriv R A = M := matrix_deriv_eq_of_hasDerivAt h0
  rw [hderiv_eq]
  exact h0

/-- Along any one-parameter subgroup `t ↦ exp (t • A)`, a continuous representation satisfies
`R (exp (t • A)) = exp (t • groupRepDeriv R A)`. -/
theorem groupRep_exp_smul (R : GL n ℝ →* GL m ℝ) (hR : Continuous R)
    (A : Matrix n n ℝ) (t : ℝ) :
    ((R (expGL (t • A)) : GL m ℝ) : Matrix m m ℝ) = NormedSpace.exp (t • groupRepDeriv R A) := by
  obtain ⟨M, hderiv, hexp⟩ := one_param_groupRep_props R hR A
  have h0 : HasDerivAt (fun s : ℝ ↦ ((R (expGL (s • A)) : GL m ℝ) : Matrix m m ℝ)) M 0 := by
    simpa only [zero_smul, expGL_zero, map_one, Matrix.GeneralLinearGroup.coe_one, one_mul] using
      hderiv 0
  have hderiv_eq : groupRepDeriv R A = M := matrix_deriv_eq_of_hasDerivAt h0
  rw [hderiv_eq]
  exact hexp t

/-- `groupRepDeriv R` is homogeneous under real scalar multiplication. -/
theorem groupRepDeriv_smul (R : GL n ℝ →* GL m ℝ) (hR : Continuous R)
    (c : ℝ) (A : Matrix n n ℝ) :
    groupRepDeriv R (c • A) = c • groupRepDeriv R A := by
  have h0 := hasDerivAt_groupRep_exp R hR A
  have hcomp : HasDerivAt (fun t : ℝ ↦ ((R (expGL ((t * c) • A)) : GL m ℝ) : Matrix m m ℝ))
      (c • groupRepDeriv R A) 0 := by
    refine matrix_hasDerivAt_of_entrywise fun i j ↦ ?_
    have h0_ij := matrix_hasDerivAt_entrywise h0 i j
    have ht : HasDerivAt (fun t : ℝ ↦ t * c) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
    have hc := h0_ij.comp_of_eq 0 ht (zero_mul c).symm
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc
  have heq : (fun t : ℝ ↦ ((R (expGL (t • (c • A))) : GL m ℝ) : Matrix m m ℝ)) =
      fun t : ℝ ↦ ((R (expGL ((t * c) • A)) : GL m ℝ) : Matrix m m ℝ) := by
    funext t
    rw [smul_smul]
  rw [groupRepDeriv_def, heq]
  exact matrix_deriv_eq_of_hasDerivAt hcomp

/-- `groupRepDeriv R` is additive, via the Lie–Trotter product formula. -/
theorem groupRepDeriv_add (R : GL n ℝ →* GL m ℝ) (hR : Continuous R)
    (A B : Matrix n n ℝ) :
    groupRepDeriv R (A + B) = groupRepDeriv R A + groupRepDeriv R B := by
  have hexp_eq : ∀ t : ℝ,
      NormedSpace.exp (t • groupRepDeriv R (A + B)) =
        NormedSpace.exp (t • (groupRepDeriv R A + groupRepDeriv R B)) := by
    intro t
    let gk : ℕ → GL n ℝ := fun k ↦
      expGL ((1 / (k : ℝ)) • (t • A)) * expGL ((1 / (k : ℝ)) • (t • B))
    have hgk_val : Tendsto (fun k : ℕ ↦ ((gk k ^ k : GL n ℝ) : Matrix n n ℝ)) atTop
        (𝓝 ((expGL (t • (A + B)) : GL n ℝ) : Matrix n n ℝ)) := by
      have hlt := tendsto_lie_trotter (t • A) (t • B)
      rw [← smul_add] at hlt
      refine hlt.congr fun k ↦ ?_
      simp [gk, Units.val_pow_eq_pow_val]
    have hgk_inv : Tendsto (fun k : ℕ ↦ (((gk k ^ k)⁻¹ : GL n ℝ) : Matrix n n ℝ)) atTop
        (𝓝 (((expGL (t • (A + B)))⁻¹ : GL n ℝ) : Matrix n n ℝ)) := by
      have hlt := tendsto_lie_trotter (-(t • B)) (-(t • A))
      have hsum_neg : -(t • B) + -(t • A) = -(t • (A + B)) := by rw [smul_add]; abel
      rw [hsum_neg] at hlt
      have htarget : NormedSpace.exp (-(t • (A + B))) =
          (((expGL (t • (A + B)))⁻¹ : GL n ℝ) : Matrix n n ℝ) := by
        rw [← expGL_neg, expGL_val]
      rw [htarget] at hlt
      refine hlt.congr fun k ↦ ?_
      have hpow_inv : (gk k ^ k)⁻¹ =
          (expGL ((1 / (k : ℝ)) • -(t • B)) * expGL ((1 / (k : ℝ)) • -(t • A))) ^ k := by
        rw [← inv_pow]
        congr 1
        dsimp [gk]
        rw [mul_inv_rev, ← expGL_neg, ← expGL_neg, smul_neg, smul_neg]
      rw [hpow_inv]
      simp [Units.val_pow_eq_pow_val, Matrix.exp_neg]
    have hgk : Tendsto (fun k : ℕ ↦ gk k ^ k) atTop (𝓝 (expGL (t • (A + B)))) := by
      rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
      exact hgk_val.prodMk_nhds (MulOpposite.continuous_op.continuousAt.tendsto.comp hgk_inv)
    have hRgk : Tendsto (fun k : ℕ ↦ ((R (gk k ^ k) : GL m ℝ) : Matrix m m ℝ)) atTop
        (𝓝 ((R (expGL (t • (A + B))) : GL m ℝ) : Matrix m m ℝ)) :=
      (Units.continuous_val.comp hR).continuousAt.tendsto.comp hgk
    have hRgk_eq : (fun k : ℕ ↦ ((R (gk k ^ k) : GL m ℝ) : Matrix m m ℝ)) =
        fun k : ℕ ↦
          (NormedSpace.exp ((1 / (k : ℝ)) • (t • groupRepDeriv R A)) *
            NormedSpace.exp ((1 / (k : ℝ)) • (t • groupRepDeriv R B))) ^ k := by
      funext k
      have hpow : R (gk k ^ k) =
          (R (expGL ((1 / (k : ℝ)) • (t • A))) * R (expGL ((1 / (k : ℝ)) • (t • B)))) ^ k := by
        simp [gk, map_pow, map_mul]
      rw [hpow, Units.val_pow_eq_pow_val, Matrix.GeneralLinearGroup.coe_mul]
      rw [smul_smul, smul_smul, groupRep_exp_smul R hR A, groupRep_exp_smul R hR B,
        ← smul_smul, ← smul_smul]
    rw [hRgk_eq, groupRep_exp_smul R hR (A + B)] at hRgk
    have hlt_m := tendsto_lie_trotter (t • groupRepDeriv R A) (t • groupRepDeriv R B)
    rw [← smul_add] at hlt_m
    exact tendsto_nhds_unique hRgk hlt_m
  have h1 := hasDerivAt_exp_smul_const_matrix (groupRepDeriv R (A + B)) (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const_matrix (groupRepDeriv R A + groupRepDeriv R B) (0 : ℝ)
  have hfun : (fun u : ℝ ↦ NormedSpace.exp (u • groupRepDeriv R (A + B))) =
      fun u : ℝ ↦ NormedSpace.exp (u • (groupRepDeriv R A + groupRepDeriv R B)) := funext hexp_eq
  rw [hfun] at h1
  have h_eq := matrix_hasDerivAt_unique h1 h2
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using h_eq

private theorem hasDerivAt_conj_exp_mul_exp {d : Type*} [Fintype d] [DecidableEq d]
    (X Y : Matrix d d ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • (-X)))
      (X * Y - Y * X) (0 : ℝ) := by
  refine matrix_hasDerivAt_of_entrywise fun i j ↦ ?_
  have hent_fun : (fun t : ℝ ↦ (NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • (-X))) i j) =
      fun t : ℝ ↦ ∑ k : d, ∑ l : d,
        NormedSpace.exp (t • X) i k * Y k l * NormedSpace.exp (t • (-X)) l j := by
    funext t
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [hent_fun]
  have hX : ∀ a b : d, HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X) a b) (X a b) (0 : ℝ) := by
    intro a b
    have := matrix_hasDerivAt_entrywise (hasDerivAt_exp_smul_const_matrix X (0 : ℝ)) a b
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using this
  have hnX : ∀ a b : d,
      HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (-X)) a b) (-X a b) (0 : ℝ) := by
    intro a b
    have := matrix_hasDerivAt_entrywise (hasDerivAt_exp_smul_const_matrix (-X) (0 : ℝ)) a b
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul, Matrix.neg_apply] using this
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k : d, ∑ l : d,
        NormedSpace.exp (t • X) i k * Y k l * NormedSpace.exp (t • (-X)) l j)
      (∑ k : d, ∑ l : d,
        (X i k * Y k l * (1 : Matrix d d ℝ) l j +
          (1 : Matrix d d ℝ) i k * Y k l * (-X l j))) (0 : ℝ) := by
    refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
    have hmul1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X) i k * Y k l)
        (X i k * Y k l) (0 : ℝ) := (hX i k).mul_const (Y k l)
    have hmul2 := hmul1.mul (hnX l j)
    convert hmul2 using 1
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
  convert hsum using 1
  simp only [Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, Matrix.one_apply]
  have hL : (∑ k : d, ∑ l : d, X i k * Y k l * (if l = j then (1 : ℝ) else 0)) =
      ∑ k : d, X i k * Y k j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hR : (∑ k : d, ∑ l : d, (if i = k then (1 : ℝ) else 0) * Y k l * X l j) =
      ∑ l : d, Y i l * X l j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp
  rw [hL, hR]
  simp only [Matrix.sub_apply, Matrix.mul_apply, sub_eq_add_neg]

/-- `groupRepDeriv R` preserves the commutator Lie bracket `A * B - B * A`. -/
theorem groupRepDeriv_lie (R : GL n ℝ →* GL m ℝ) (hR : Continuous R)
    (A B : Matrix n n ℝ) :
    groupRepDeriv R (A * B - B * A) =
      groupRepDeriv R A * groupRepDeriv R B - groupRepDeriv R B * groupRepDeriv R A := by
  have h_conj_eq : ∀ t : ℝ,
      groupRepDeriv R (NormedSpace.exp (t • A) * B * NormedSpace.exp (t • (-A))) =
        NormedSpace.exp (t • groupRepDeriv R A) * groupRepDeriv R B *
          NormedSpace.exp (t • (-groupRepDeriv R A)) := by
    intro t
    have h_exp_eq : ∀ s : ℝ,
        NormedSpace.exp (s • groupRepDeriv R
          (NormedSpace.exp (t • A) * B * NormedSpace.exp (t • (-A)))) =
          NormedSpace.exp (s • (NormedSpace.exp (t • groupRepDeriv R A) * groupRepDeriv R B *
            NormedSpace.exp (t • (-groupRepDeriv R A)))) := by
      intro s
      let g : GL n ℝ := expGL (t • A)
      have hg_inv : ((g⁻¹ : GL n ℝ) : Matrix n n ℝ) = NormedSpace.exp (t • (-A)) := by
        simp [g, ← expGL_neg, smul_neg]
      have hs_conj : s • (NormedSpace.exp (t • A) * B * NormedSpace.exp (t • (-A))) =
          (g : Matrix n n ℝ) * (s • B) * ((g⁻¹ : GL n ℝ) : Matrix n n ℝ) := by
        rw [← hg_inv, expGL_val]
        simp [g]
      have h_gl_conj : expGL (s • (NormedSpace.exp (t • A) * B * NormedSpace.exp (t • (-A)))) =
          g * expGL (s • B) * g⁻¹ := by
        rw [hs_conj, expGL_conj]
      have hR_conj := congrArg (fun x : GL m ℝ ↦ (x : Matrix m m ℝ)) (congrArg R h_gl_conj)
      rw [groupRep_conj] at hR_conj
      have hRg : (R g : Matrix m m ℝ) = NormedSpace.exp (t • groupRepDeriv R A) := by
        simpa [g] using groupRep_exp_smul R hR A t
      have hRg_inv : (((R g)⁻¹ : GL m ℝ) : Matrix m m ℝ) =
          NormedSpace.exp (t • (-groupRepDeriv R A)) := by
        rw [groupRep_inv]
        have hgi : g⁻¹ = expGL ((-t) • A) := by
          simp [g, ← expGL_neg, neg_smul]
        rw [hgi, groupRep_exp_smul R hR A (-t), neg_smul, smul_neg]
      rw [groupRep_exp_smul R hR _ s] at hR_conj
      simp only [Matrix.GeneralLinearGroup.coe_mul] at hR_conj
      rw [groupRep_exp_smul R hR B s, hRg, hRg_inv] at hR_conj
      rw [hR_conj]
      have hconj_m := Matrix.exp_units_conj (expGL (t • groupRepDeriv R A)) (s • groupRepDeriv R B)
      have h_lhs_m : (expGL (t • groupRepDeriv R A) : Matrix m m ℝ) * (s • groupRepDeriv R B) *
          (((expGL (t • groupRepDeriv R A))⁻¹ : GL m ℝ) : Matrix m m ℝ) =
          s • (NormedSpace.exp (t • groupRepDeriv R A) * groupRepDeriv R B *
            NormedSpace.exp (t • (-groupRepDeriv R A))) := by
        rw [expGL_val, ← expGL_neg, expGL_val, smul_neg]
        simp
      rw [h_lhs_m] at hconj_m
      rw [hconj_m, expGL_val, ← expGL_neg, expGL_val, smul_neg]
    have hd1 := hasDerivAt_exp_smul_const_matrix
      (groupRepDeriv R (NormedSpace.exp (t • A) * B * NormedSpace.exp (t • (-A)))) (0 : ℝ)
    have hd2 := hasDerivAt_exp_smul_const_matrix
      (NormedSpace.exp (t • groupRepDeriv R A) * groupRepDeriv R B *
        NormedSpace.exp (t • (-groupRepDeriv R A))) (0 : ℝ)
    have hfun : (fun u : ℝ ↦ NormedSpace.exp (u • groupRepDeriv R
        (NormedSpace.exp (t • A) * B * NormedSpace.exp (t • (-A))))) =
        fun u : ℝ ↦ NormedSpace.exp (u • (NormedSpace.exp (t • groupRepDeriv R A) *
          groupRepDeriv R B * NormedSpace.exp (t • (-groupRepDeriv R A)))) := funext h_exp_eq
    rw [hfun] at hd1
    have h_eq := matrix_hasDerivAt_unique hd1 hd2
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using h_eq
  let L_lin : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ :=
    { toFun := groupRepDeriv R
      map_add' := groupRepDeriv_add R hR
      map_smul' := groupRepDeriv_smul R hR }
  let L : Matrix n n ℝ →L[ℝ] Matrix m m ℝ :=
    ⟨L_lin, continuous_linearMap_matrix L_lin⟩
  have h_lhs : HasDerivAt
      (fun t : ℝ ↦ groupRepDeriv R (NormedSpace.exp (t • A) * B * NormedSpace.exp (t • (-A))))
      (groupRepDeriv R (A * B - B * A)) (0 : ℝ) := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine HasFDerivAt.of_isLittleOTVS ?_
    have hcomp := L.isBigOTVS_comp.trans_isLittleOTVS
      (hasDerivAt_conj_exp_mul_exp A B).hasFDerivAt.isLittleOTVS
    refine hcomp.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp [Function.comp_def]
    have h0_val : NormedSpace.exp ((0 : ℝ) • A) * B * NormedSpace.exp ((0 : ℝ) • (-A)) = B := by
      simp [zero_smul, NormedSpace.exp_zero]
    rw [h0_val, sub_zero]
    change L (NormedSpace.exp (x • A) * B * NormedSpace.exp (x • (-A)) - B -
      x • (A * B - B * A)) = _
    rw [L.map_sub, L.map_sub, L.map_smul]
    rfl
  have h_rhs : HasDerivAt
      (fun t : ℝ ↦ NormedSpace.exp (t • groupRepDeriv R A) * groupRepDeriv R B *
        NormedSpace.exp (t • (-groupRepDeriv R A)))
      (groupRepDeriv R A * groupRepDeriv R B - groupRepDeriv R B * groupRepDeriv R A) (0 : ℝ) :=
    hasDerivAt_conj_exp_mul_exp (groupRepDeriv R A) (groupRepDeriv R B)
  have hfun_eq : (fun t : ℝ ↦ groupRepDeriv R
      (NormedSpace.exp (t • A) * B * NormedSpace.exp (t • (-A)))) =
      fun t : ℝ ↦ NormedSpace.exp (t • groupRepDeriv R A) * groupRepDeriv R B *
        NormedSpace.exp (t • (-groupRepDeriv R A)) := funext h_conj_eq
  rw [hfun_eq] at h_lhs
  exact matrix_hasDerivAt_unique h_lhs h_rhs

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Differentiating a continuous matrix group representation `R : GL n ℝ →* GL m ℝ` yields a Lie
algebra homomorphism `Matrix n n ℝ →ₗ⁅ℝ⁆ Matrix m m ℝ`. -/
noncomputable def lieRepOfGroupRep (R : GL n ℝ →* GL m ℝ) (hR : Continuous R) :
    Matrix n n ℝ →ₗ⁅ℝ⁆ Matrix m m ℝ where
  toFun := groupRepDeriv R
  map_add' := by exact groupRepDeriv_add R hR
  map_smul' := by exact groupRepDeriv_smul R hR
  map_lie' {A B} := by exact groupRepDeriv_lie R hR A B

/-- Application of `lieRepOfGroupRep R hR` agrees with `groupRepDeriv R`. -/
@[simp, grind =]
theorem lieRepOfGroupRep_apply (R : GL n ℝ →* GL m ℝ) (hR : Continuous R)
    (A : Matrix n n ℝ) :
    lieRepOfGroupRep R hR A = groupRepDeriv R A :=
  rfl

/-- `lieRepOfGroupRep R hR` preserves the matrix commutator `A * B - B * A`. -/
theorem lieRepOfGroupRep_map_lie (R : GL n ℝ →* GL m ℝ) (hR : Continuous R)
    (A B : Matrix n n ℝ) :
    lieRepOfGroupRep R hR (A * B - B * A) =
      lieRepOfGroupRep R hR A * lieRepOfGroupRep R hR B -
        lieRepOfGroupRep R hR B * lieRepOfGroupRep R hR A :=
  groupRepDeriv_lie R hR A B

/-- If `t ↦ R (exp (t • A))` has derivative `M` at `t = 0`, then `lieRepOfGroupRep R hR A = M`. -/
theorem lieRepOfGroupRep_eq_of_hasDerivAt (R : GL n ℝ →* GL m ℝ) (hR : Continuous R)
    {A : Matrix n n ℝ} {M : Matrix m m ℝ}
    (hM : HasDerivAt (fun t : ℝ ↦ ((R (expGL (t • A)) : GL m ℝ) : Matrix m m ℝ)) M 0) :
    lieRepOfGroupRep R hR A = M :=
  matrix_hasDerivAt_unique (hasDerivAt_groupRep_exp R hR A) hM

end LieRep

/-! ### 4. Kronecker-square representation and Kronecker-sum Lie representation -/

section KroneckerSquare

/-- The Kronecker-square group representation `g ↦ g ⊗ₖ g` on `GL n ℝ`. -/
def kronSelfGroupRep (n : Type*) [Fintype n] [DecidableEq n] : GL n ℝ →* GL (n × n) ℝ where
  toFun g :=
    { val := (g : Matrix n n ℝ) ⊗ₖ (g : Matrix n n ℝ)
      inv := ((g⁻¹ : GL n ℝ) : Matrix n n ℝ) ⊗ₖ ((g⁻¹ : GL n ℝ) : Matrix n n ℝ)
      val_inv := by
        rw [← Matrix.mul_kronecker_mul, Units.mul_inv, Matrix.one_kronecker_one]
      inv_val := by
        rw [← Matrix.mul_kronecker_mul, Units.inv_mul, Matrix.one_kronecker_one] }
  map_one' := by
    apply Units.ext
    exact Matrix.one_kronecker_one
  map_mul' g h := by
    apply Units.ext
    simp [Matrix.mul_kronecker_mul]

/-- Entrywise expansion of `kronSelfGroupRep n g`. -/
@[simp, grind =]
theorem kronSelfGroupRep_apply_val {n : Type*} [Fintype n] [DecidableEq n] (g : GL n ℝ) :
    ((kronSelfGroupRep n g : GL (n × n) ℝ) : Matrix (n × n) (n × n) ℝ) =
      (g : Matrix n n ℝ) ⊗ₖ (g : Matrix n n ℝ) :=
  rfl

/-- The Kronecker-square representation `kronSelfGroupRep n` is continuous. -/
theorem kronSelfGroupRep_continuous (n : Type*) [Fintype n] [DecidableEq n] :
    Continuous (kronSelfGroupRep n) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · refine continuous_matrix fun i j ↦ ?_
    change Continuous fun g : GL n ℝ ↦ (g : Matrix n n ℝ) i.1 j.1 * (g : Matrix n n ℝ) i.2 j.2
    exact (Units.continuous_val.matrix_elem i.1 j.1).mul
      (Units.continuous_val.matrix_elem i.2 j.2)
  · refine continuous_matrix fun i j ↦ ?_
    change Continuous fun g : GL n ℝ ↦
      ((g⁻¹ : GL n ℝ) : Matrix n n ℝ) i.1 j.1 * ((g⁻¹ : GL n ℝ) : Matrix n n ℝ) i.2 j.2
    exact (Units.continuous_coe_inv.matrix_elem i.1 j.1).mul
      (Units.continuous_coe_inv.matrix_elem i.2 j.2)

/-- Differentiating `kronSelfGroupRep n` yields `A ↦ Matrix.kroneckerSum A A`. -/
theorem lieRepOfGroupRep_kronSelfGroupRep {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    lieRepOfGroupRep (kronSelfGroupRep n) (kronSelfGroupRep_continuous n) A =
      Matrix.kroneckerSum A A := by
  refine lieRepOfGroupRep_eq_of_hasDerivAt _ _ ?_
  have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) A (0 : ℝ) := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const_matrix A (0 : ℝ)
  have hentry : ∀ i j : n, HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) i j) (A i j) (0 : ℝ) :=
    fun i j ↦ matrix_hasDerivAt_entrywise hexp i j
  refine matrix_hasDerivAt_of_entrywise fun i j ↦ ?_
  have hmul : HasDerivAt
      (fun t : ℝ ↦ NormedSpace.exp (t • A) i.1 j.1 * NormedSpace.exp (t • A) i.2 j.2)
      (A i.1 j.1 * (if i.2 = j.2 then (1 : ℝ) else 0) +
        (if i.1 = j.1 then (1 : ℝ) else 0) * A i.2 j.2) (0 : ℝ) := by
    have h0 := (hentry i.1 j.1).mul (hentry i.2 j.2)
    convert h0 using 1
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
  have hks : Matrix.kroneckerSum A A i j =
      A i.1 j.1 * (if i.2 = j.2 then (1 : ℝ) else 0) +
        (if i.1 = j.1 then (1 : ℝ) else 0) * A i.2 j.2 := by
    simp only [Matrix.kroneckerSum_apply]
    split_ifs <;> ring
  rw [hks]
  convert hmul using 1
  funext t
  rw [kronSelfGroupRep_apply_val, expGL_val, Matrix.kronecker_apply]

end KroneckerSquare

end Papers.arxiv_2509_17016
