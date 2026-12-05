module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tsirulev, "Computation of
   operator exponentials using the Dunford-Cauchy integral", arXiv:2509.08600 (v1),
   https://arxiv.org/abs/2509.08600v1, DOI: https://doi.org/10.1134/S1063779625700078. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08600.ExampleTwo
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Section 4, Example 2: Spectrum, Eigenvalue Multiplicities, and Partition Function

This module completes the formalization of Section 4 Example 2 of Alexander
Tsirulev, *Computation of operator exponentials using the Dunford-Cauchy integral*
(`arXiv:2509.08600v1`), building on `Papers/arxiv_2509_08600/ExampleTwo.lean` over canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

1. **General Hermitian spectral multiplicity and Riesz-projection trace identities:**
   `isHermitian_pointRieszProjection_trace_eq_card_eigenvalues`,
   `isHermitian_charpoly_rootMultiplicity_eq_card_eigenvalues`,
   `isHermitian_finrank_eigenspace_eq_card_eigenvalues`,
   `isHermitian_finrank_eigenspace_eq_charpoly_rootMultiplicity`.
2. **Spectrum, simple poles, resolvent residues, and corrected partition function:**
   `exampleTwo_spectrum`, `exampleTwo_spectrumFinset`, `exampleTwo_resolvent_00_partial_inv`,
   `exampleTwo_simple_poles_and_residues`, `exampleTwo_sum_residue_r0`,
   `exampleTwo_partitionFn_eq`, `exampleTwoSymmTransform`, `exampleTwo_partitionFn_symmetry`,
   `exampleTwoPaperPartitionFn`, `exampleTwo_partitionFn_eq_sixteen_mul_paper`,
   `exampleTwo_four_distinct_poles_witness`, `exampleTwo_partitionFn_erratum_counterexample`.
3. **Exact eigenvalue multiplicities (`4` for $\hat{H}_2$ vs. `2` for $A$) and counterexample:**
   `exampleTwoHamiltonian_rootMultiplicity_eq_four_mul`,
   `exampleTwoHamiltonian_four_dvd_rootMultiplicity`,
   `exampleTwoHamiltonian_rootMultiplicity_ne_two`, `exampleTwoHamiltonian_charpoly_eq`,
   `exampleTwoHamiltonian_eigenvalue_multiplicity`,
   `exampleTwo_eigenvalue_multiplicity_erratum_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2509_08600

open Complex Filter Topology
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. General Hermitian Eigenvalue Multiplicities and Riesz Projection Trace -/

section HermitianMultiplicity

/-- The trace of the matrix realization of the point Riesz projection `P_{s₀}` of a Hermitian
matrix `H` at `s₀ ∈ spectrum ℂ H` equals the eigenvalue multiplicity of `s₀` in
`hH.eigenvalues`. -/
theorem isHermitian_pointRieszProjection_trace_eq_card_eigenvalues
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {s₀ : ℂ} (hs₀ : s₀ ∈ spectrum ℂ H) :
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
      (((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H :
        EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤).pointRieszProjection s₀)).trace =
      ((Finset.univ.filter fun i : ι ↦ (hH.eigenvalues i : ℂ) = s₀).card : ℂ) := by
  classical
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
  let A := (T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤
  let P : Matrix ι ι ℂ :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm (A.pointRieszProjection s₀)
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hP_eig : ∀ j : ι, P *ᵥ ⇑(hH.eigenvectorBasis j) =
      if (hH.eigenvalues j : ℂ) = s₀ then ⇑(hH.eigenvectorBasis j) else 0 := by
    intro j
    have hApp : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P (hH.eigenvectorBasis j) =
        A.pointRieszProjection s₀ (hH.eigenvectorBasis j) := by
      dsimp only [P]; rw [StarAlgEquiv.apply_symm_apply]
    rw [pointRieszProjection_toEuclideanCLM_isHermitian_apply hH hs₀] at hApp
    have hsum : (∑ i : ι, if (hH.eigenvalues i : ℂ) = s₀ then
        ⟪hH.eigenvectorBasis i, hH.eigenvectorBasis j⟫_ℂ • hH.eigenvectorBasis i else 0) =
        if (hH.eigenvalues j : ℂ) = s₀ then hH.eigenvectorBasis j else 0 := by
      rw [Finset.sum_eq_single j]
      · rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j j,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul]
      · intro i _ hij
        split_ifs
        · rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j,
            ite_eq_right_iff.mpr fun h ↦ absurd h hij, zero_smul]
        · rfl
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum] at hApp
    have hvec := congrArg WithLp.ofLp hApp
    simpa only [Matrix.ofLp_toEuclideanCLM, apply_ite WithLp.ofLp, WithLp.ofLp_zero] using hvec
  have hUPU : ∀ j : ι, (star U * P * U) *ᵥ Pi.single j (1 : ℂ) =
      if (hH.eigenvalues j : ℂ) = s₀ then Pi.single j (1 : ℂ) else 0 := by
    intro j
    rw [← Matrix.mulVec_mulVec]
    dsimp only [U]
    rw [hH.eigenvectorUnitary_mulVec j, ← Matrix.mulVec_mulVec, hP_eig j]
    split_ifs with hj
    · exact hH.star_eigenvectorUnitary_mulVec j
    · exact Matrix.mulVec_zero _
  have htr : P.trace = (star U * P * U).trace := by
    rw [Matrix.trace_mul_comm (star U * P) U, ← Matrix.mul_assoc,
      show U * star U = (1 : Matrix ι ι ℂ) from Unitary.coe_mul_star_self hH.eigenvectorUnitary,
      Matrix.one_mul]
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply]
  have hdiag : ∀ j : ι, (star U * P * U) j j =
      if (hH.eigenvalues j : ℂ) = s₀ then (1 : ℂ) else 0 := fun j ↦ by
    have h1 := congrFun (hUPU j) j
    split_ifs at h1 ⊢ <;> simpa using h1
  simp_rw [hdiag, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-- The algebraic multiplicity of `μ : ℂ` as a root of `H.charpoly` for a Hermitian matrix `H`
equals the number of indices `i` with `(hH.eigenvalues i : ℂ) = μ`. -/
theorem isHermitian_charpoly_rootMultiplicity_eq_card_eigenvalues
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (μ : ℂ) :
    H.charpoly.rootMultiplicity μ =
      (Finset.univ.filter fun i : ι ↦ (hH.eigenvalues i : ℂ) = μ).card := by
  classical
  rw [← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues, Multiset.count_map]
  simp only [Function.comp_apply, ← Finset.filter_val, Finset.card_def, eq_comm (a := μ)]
  convert rfl

/-- The geometric multiplicity `Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' H) μ)` of
a Hermitian matrix `H` equals the number of indices `i` with `(hH.eigenvalues i : ℂ) = μ`. -/
theorem isHermitian_finrank_eigenspace_eq_card_eigenvalues
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' H) μ) =
      (Finset.univ.filter fun i : ι ↦ (hH.eigenvalues i : ℂ) = μ).card := by
  classical
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i : ι ↦ (hH.eigenvalues i : ℂ)
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hstar_mul : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * D * star U := by
    rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal]; rfl
  let wFun : ({ i : ι // (hH.eigenvalues i : ℂ) = μ } → ℂ) → ι → ℂ := fun c i ↦
    if hi : (hH.eigenvalues i : ℂ) = μ then c ⟨i, hi⟩ else 0
  have hDw : ∀ c, D *ᵥ wFun c = μ • wFun c := fun c ↦ by
    ext i
    simp only [D, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, wFun]
    split_ifs with hi
    · rw [hi]
    · simp
  have hw_mem : ∀ c, U *ᵥ wFun c ∈ Module.End.eigenspace (Matrix.toLin' H) μ := fun c ↦ by
    have hsu : star U *ᵥ (U *ᵥ wFun c) = wFun c := by
      rw [Matrix.mulVec_mulVec, hstar_mul, Matrix.one_mulVec]
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    calc H *ᵥ (U *ᵥ wFun c)
        = (U * D * star U) *ᵥ (U *ᵥ wFun c) := by rw [hspec]
      _ = (U * D) *ᵥ (star U *ᵥ (U *ᵥ wFun c)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (U * D) *ᵥ wFun c := by rw [hsu]
      _ = U *ᵥ (D *ᵥ wFun c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = μ • (U *ᵥ wFun c) := by rw [hDw, Matrix.mulVec_smul]
  have hv_zero : ∀ v ∈ Module.End.eigenspace (Matrix.toLin' H) μ, ∀ i : ι,
      (hH.eigenvalues i : ℂ) ≠ μ → (star U *ᵥ v) i = 0 := by
    intro v hv i hne
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
    have hmul : D *ᵥ (star U *ᵥ v) = μ • (star U *ᵥ v) := by
      calc D *ᵥ (star U *ᵥ v)
          = (star U * U) *ᵥ (D *ᵥ (star U *ᵥ v)) := by rw [hstar_mul, Matrix.one_mulVec]
        _ = star U *ᵥ (U *ᵥ (D *ᵥ (star U *ᵥ v))) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = star U *ᵥ (H *ᵥ v) := by
            rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = μ • (star U *ᵥ v) := by rw [hv, Matrix.mulVec_smul]
    have hi := congrFun hmul i
    simp only [D, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
    have hprod : ((hH.eigenvalues i : ℂ) - μ) * (star U *ᵥ v) i = 0 := by linear_combination hi
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
  let e : Module.End.eigenspace (Matrix.toLin' H) μ ≃ₗ[ℂ]
      ({ i : ι // (hH.eigenvalues i : ℂ) = μ } → ℂ) :=
    { toFun := fun v i ↦ (star U *ᵥ v.1) i.1
      map_add' := fun v₁ v₂ ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec_smul]
      invFun := fun c ↦ ⟨U *ᵥ wFun c, hw_mem c⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        have hw : wFun (fun i ↦ (star U *ᵥ v.1) i.1) = star U *ᵥ v.1 := by
          ext i; dsimp only [wFun]; split_ifs with hi
          · rfl
          · exact (hv_zero v.1 v.2 i hi).symm
        dsimp only
        rw [hw, Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
      right_inv := fun c ↦ by
        ext i
        dsimp only
        rw [Matrix.mulVec_mulVec, hstar_mul, Matrix.one_mulVec]
        dsimp only [wFun]
        split_ifs with hi
        · rfl
        · exact absurd i.2 hi }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype]

/-- Geometric and algebraic multiplicities coincide for any Hermitian matrix `H` and `μ : ℂ`. -/
theorem isHermitian_finrank_eigenspace_eq_charpoly_rootMultiplicity
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' H) μ) =
      H.charpoly.rootMultiplicity μ := by
  rw [isHermitian_finrank_eigenspace_eq_card_eigenvalues hH μ,
    isHermitian_charpoly_rootMultiplicity_eq_card_eigenvalues hH μ]

end HermitianMultiplicity

/-! ### 2. Spectrum, Simple Poles, Partition Function, Symmetry, and Multiplicities -/

section SpectrumAndPartitionFunction

/-- Exact spectrum of `exampleTwoHamiltonian h` for all `h : Fin 7 → ℝ`. -/
theorem exampleTwo_spectrum (h : Fin 7 → ℝ) :
    spectrum ℂ (exampleTwoHamiltonian h) =
      {(exampleTwoPole1Pos h : ℂ), (exampleTwoPole1Neg h : ℂ),
       (exampleTwoPole2Pos h : ℂ), (exampleTwoPole2Neg h : ℂ)} := by
  ext z
  rw [exampleTwoHamiltonian_def, mem_spectrum_pauliHamiltonian_iff_det_eq_zero
      zero_notMem_exampleTwoSupport isPauliComposeClosed_exampleTwoSupport,
    ← exampleTwoAlgoMatrix_def, exampleTwo_det, exampleTwo_factor1_eq, exampleTwo_factor2_eq]
  simp [mul_eq_zero, sub_eq_zero, or_assoc]

/-- Exact spectral finset of `exampleTwoHamiltonian h` for all `h : Fin 7 → ℝ`. -/
theorem exampleTwo_spectrumFinset (h : Fin 7 → ℝ) :
    spectrumFinset (exampleTwoHamiltonian h) =
      {(exampleTwoPole1Pos h : ℂ), (exampleTwoPole1Neg h : ℂ),
       (exampleTwoPole2Pos h : ℂ), (exampleTwoPole2Neg h : ℂ)} := by
  ext z; rw [mem_spectrumFinset_iff, exampleTwo_spectrum]; simp

/-- Four-term partial-fraction expansion of `_root_.resolvent (exampleTwoAlgoMatrix h) z 0 0`
on `_root_.resolventSet ℂ (exampleTwoHamiltonian h)`. -/
theorem exampleTwo_resolvent_00_partial_inv (h : Fin 7 → ℝ) {z : ℂ}
    (hz : z ∈ _root_.resolventSet ℂ (exampleTwoHamiltonian h)) :
    _root_.resolvent (exampleTwoAlgoMatrix h) z 0 0 =
      (1 / 4 : ℂ) *
        ((z - (exampleTwoPole1Pos h : ℂ))⁻¹ + (z - (exampleTwoPole1Neg h : ℂ))⁻¹ +
          (z - (exampleTwoPole2Pos h : ℂ))⁻¹ + (z - (exampleTwoPole2Neg h : ℂ))⁻¹) := by
  have hnot : z ∉ spectrum ℂ (exampleTwoHamiltonian h) := by
    rwa [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff] at hz
  rw [exampleTwo_spectrum] at hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  rcases hnot with ⟨hp1, hp2, hp3, hp4⟩
  have hp12 : (z + (h 0 : ℂ)) /
      ((z - (exampleTwoPole1Pos h : ℂ)) * (z - (exampleTwoPole1Neg h : ℂ))) =
      (1 / 2 : ℂ) * ((z - (exampleTwoPole1Pos h : ℂ))⁻¹ +
        (z - (exampleTwoPole1Neg h : ℂ))⁻¹) := by
    field_simp [sub_ne_zero.mpr hp1, sub_ne_zero.mpr hp2]
    rw [exampleTwoPole1Pos_def, exampleTwoPole1Neg_def]; push_cast; ring
  have hp34 : (z - (h 0 : ℂ)) /
      ((z - (exampleTwoPole2Pos h : ℂ)) * (z - (exampleTwoPole2Neg h : ℂ))) =
      (1 / 2 : ℂ) * ((z - (exampleTwoPole2Pos h : ℂ))⁻¹ +
        (z - (exampleTwoPole2Neg h : ℂ))⁻¹) := by
    field_simp [sub_ne_zero.mpr hp3, sub_ne_zero.mpr hp4]
    rw [exampleTwoPole2Pos_def, exampleTwoPole2Neg_def]; push_cast; ring
  rw [exampleTwo_resolvent_00_partial h hz,
    show (z + (h 0 : ℂ)) ^ 2 - ((exampleTwoMu h : ℂ) - (exampleTwoNu h : ℂ)) =
      (z - (exampleTwoPole1Pos h : ℂ)) * (z - (exampleTwoPole1Neg h : ℂ)) by
        linear_combination exampleTwo_factor1_eq h z,
    show (z - (h 0 : ℂ)) ^ 2 - ((exampleTwoMu h : ℂ) + (exampleTwoNu h : ℂ)) =
      (z - (exampleTwoPole2Pos h : ℂ)) * (z - (exampleTwoPole2Neg h : ℂ)) by
        linear_combination exampleTwo_factor2_eq h z, hp12, hp34]
  ring

private lemma eventually_resolventSet_exampleTwo_nhdsNE (h : Fin 7 → ℝ) (s : ℂ) :
    ∀ᶠ z in 𝓝[≠] s, z ∈ _root_.resolventSet ℂ (exampleTwoHamiltonian h) := by
  have hfin : (spectrum ℂ (exampleTwoHamiltonian h) \ {s}).Finite :=
    (Matrix.finite_spectrum _).subset Set.sdiff_subset
  filter_upwards [nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds (fun hw ↦ hw.2 rfl)),
    self_mem_nhdsWithin] with z hz1 hz2
  rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff]
  exact fun hzS ↦ hz1 ⟨hzS, hz2⟩

private lemma analyticAt_exp_neg_mul (β p : ℂ) :
    AnalyticAt ℂ (fun z ↦ Complex.exp (-β * z)) p :=
  (Complex.differentiable_exp.comp
    ((differentiable_const (-β)).mul differentiable_id)).analyticAt p

private lemma analyticAt_pole_rem {p q₁ q₂ q₃ : ℂ} (hpq₁ : p ≠ q₁) (hpq₂ : p ≠ q₂)
    (hpq₃ : p ≠ q₃) :
    AnalyticAt ℂ (fun z ↦ (1 / 4 : ℂ) * ((z - q₁)⁻¹ + (z - q₂)⁻¹ + (z - q₃)⁻¹)) p :=
  analyticAt_const.mul <| ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hpq₁)).add
    ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hpq₂)) |>.add
      ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hpq₃))

private lemma meromorphicOrderAt_resolvent_pole_aux {r : ℂ → ℂ} {p q₁ q₂ q₃ : ℂ}
    (hr_mero : MeromorphicAt r p) (hpq₁ : p ≠ q₁) (hpq₂ : p ≠ q₂) (hpq₃ : p ≠ q₃)
    (heq : r =ᶠ[𝓝[≠] p] fun z ↦
      (1 / 4 : ℂ) * ((z - p)⁻¹ + (z - q₁)⁻¹ + (z - q₂)⁻¹ + (z - q₃)⁻¹)) :
    meromorphicOrderAt r p = (-1 : ℤ) := by
  let g : ℂ → ℂ := fun z ↦ (1 / 4 : ℂ) * ((z - q₁)⁻¹ + (z - q₂)⁻¹ + (z - q₃)⁻¹)
  let ψ : ℂ → ℂ := fun z ↦ (1 / 4 : ℂ) + (z - p) * g z
  have hψ_an : AnalyticAt ℂ ψ p := analyticAt_const.add
    ((analyticAt_id.sub analyticAt_const).mul (analyticAt_pole_rem hpq₁ hpq₂ hpq₃))
  have h_ev : r =ᶠ[𝓝[≠] p] fun z ↦ (z - p) ^ (-1 : ℤ) • ψ z := by
    filter_upwards [heq, self_mem_nhdsWithin] with z hz hzne
    rw [hz, zpow_neg_one, smul_eq_mul]; dsimp only [ψ, g]; field_simp [sub_ne_zero.mpr hzne]; ring
  exact (meromorphicOrderAt_eq_int_iff hr_mero).mpr ⟨ψ, hψ_an, by simp [ψ], h_ev⟩

private lemma residue_exp_resolvent_pole_aux {r : ℂ → ℂ} {β p q₁ q₂ q₃ : ℂ}
    (hpq₁ : p ≠ q₁) (hpq₂ : p ≠ q₂) (hpq₃ : p ≠ q₃)
    (heq : r =ᶠ[𝓝[≠] p] fun z ↦
      (1 / 4 : ℂ) * ((z - p)⁻¹ + (z - q₁)⁻¹ + (z - q₂)⁻¹ + (z - q₃)⁻¹)) :
    TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * r z) p =
      (1 / 4 : ℂ) * Complex.exp (-β * p) := by
  let g : ℂ → ℂ := fun z ↦ (1 / 4 : ℂ) * ((z - q₁)⁻¹ + (z - q₂)⁻¹ + (z - q₃)⁻¹)
  have hexp_an := analyticAt_exp_neg_mul β p
  have hm1 : MeromorphicAt (fun z ↦ Complex.exp (-β * z) * ((1 / 4 : ℂ) * (z - p)⁻¹)) p :=
    hexp_an.meromorphicAt.mul
      (analyticAt_const.meromorphicAt.mul (TauCeti.Contour.meromorphicAt_sub_inv p))
  have ha2 : AnalyticAt ℂ (fun z ↦ Complex.exp (-β * z) * g z) p :=
    hexp_an.mul (analyticAt_pole_rem hpq₁ hpq₂ hpq₃)
  have hcongr : (fun z ↦ Complex.exp (-β * z) * r z) =ᶠ[𝓝[≠] p]
      (fun z ↦ Complex.exp (-β * z) * ((1 / 4 : ℂ) * (z - p)⁻¹)) +
        (fun z ↦ Complex.exp (-β * z) * g z) := by
    filter_upwards [heq] with z hz; rw [hz]; simp only [Pi.add_apply, g]; ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_add hm1 ha2.meromorphicAt,
    TauCeti.Contour.residue_eq_zero_of_analyticAt ha2, add_zero]
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hm1 ?_
  refine ((analyticAt_const.mul hexp_an).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Pi.mul_apply]; field_simp [sub_ne_zero.mpr hz]

/-- When the four poles `z₁⁺, z₁⁻, z₂⁺, z₂⁻` are distinct, each is a simple pole of
`z ↦ _root_.resolvent (exampleTwoAlgoMatrix h) z 0 0` with residue `(1 / 4) * exp (-β * s)`. -/
theorem exampleTwo_simple_poles_and_residues (h : Fin 7 → ℝ) (β : ℂ)
    (h1 : 0 < exampleTwoMu h - exampleTwoNu h) (h2 : 0 < exampleTwoMu h + exampleTwoNu h)
    (hdisj : Disjoint
      ({(exampleTwoPole1Pos h : ℂ), (exampleTwoPole1Neg h : ℂ)} : Set ℂ)
      ({(exampleTwoPole2Pos h : ℂ), (exampleTwoPole2Neg h : ℂ)} : Set ℂ)) :
    let p₁ : ℂ := exampleTwoPole1Pos h
    let p₂ : ℂ := exampleTwoPole1Neg h
    let p₃ : ℂ := exampleTwoPole2Pos h
    let p₄ : ℂ := exampleTwoPole2Neg h
    let r₀ : ℂ → ℂ := fun z ↦ _root_.resolvent (exampleTwoAlgoMatrix h) z 0 0
    (meromorphicOrderAt r₀ p₁ = (-1 : ℤ) ∧ meromorphicOrderAt r₀ p₂ = (-1 : ℤ) ∧
      meromorphicOrderAt r₀ p₃ = (-1 : ℤ) ∧ meromorphicOrderAt r₀ p₄ = (-1 : ℤ)) ∧
    (TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * r₀ z) p₁ =
        (1 / 4 : ℂ) * Complex.exp (-β * p₁) ∧
      TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * r₀ z) p₂ =
        (1 / 4 : ℂ) * Complex.exp (-β * p₂) ∧
      TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * r₀ z) p₃ =
        (1 / 4 : ℂ) * Complex.exp (-β * p₃) ∧
      TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * r₀ z) p₄ =
        (1 / 4 : ℂ) * Complex.exp (-β * p₄)) := by
  intro p₁ p₂ p₃ p₄ r₀
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := exampleTwo_poles_pairwise_ne h h1 h2 hdisj
  have hev : ∀ s : ℂ, r₀ =ᶠ[𝓝[≠] s] fun z ↦
      (1 / 4 : ℂ) * ((z - p₁)⁻¹ + (z - p₂)⁻¹ + (z - p₃)⁻¹ + (z - p₄)⁻¹) := fun s ↦ by
    filter_upwards [eventually_resolventSet_exampleTwo_nhdsNE h s] with z hz
    exact exampleTwo_resolvent_00_partial_inv h hz
  have hev2 : r₀ =ᶠ[𝓝[≠] p₂] fun z ↦
      (1 / 4 : ℂ) * ((z - p₂)⁻¹ + (z - p₁)⁻¹ + (z - p₃)⁻¹ + (z - p₄)⁻¹) :=
    (hev p₂).trans (Filter.Eventually.of_forall fun z ↦ by ring)
  have hev3 : r₀ =ᶠ[𝓝[≠] p₃] fun z ↦
      (1 / 4 : ℂ) * ((z - p₃)⁻¹ + (z - p₁)⁻¹ + (z - p₂)⁻¹ + (z - p₄)⁻¹) :=
    (hev p₃).trans (Filter.Eventually.of_forall fun z ↦ by ring)
  have hev4 : r₀ =ᶠ[𝓝[≠] p₄] fun z ↦
      (1 / 4 : ℂ) * ((z - p₄)⁻¹ + (z - p₁)⁻¹ + (z - p₂)⁻¹ + (z - p₃)⁻¹) :=
    (hev p₄).trans (Filter.Eventually.of_forall fun z ↦ by ring)
  have hmero : ∀ s : ℂ, MeromorphicAt r₀ s := fun s ↦
    meromorphicOn_resolvent_pauliAlgoMatrix_apply (exampleTwoCoeff h) exampleTwoKeyEquiv 0 0 s
      (Set.mem_univ s)
  refine ⟨⟨meromorphicOrderAt_resolvent_pole_aux (hmero p₁) h12 h13 h14 (hev p₁),
      meromorphicOrderAt_resolvent_pole_aux (hmero p₂) h12.symm h23 h24 hev2,
      meromorphicOrderAt_resolvent_pole_aux (hmero p₃) h13.symm h23.symm h34 hev3,
      meromorphicOrderAt_resolvent_pole_aux (hmero p₄) h14.symm h24.symm h34.symm hev4⟩,
    ⟨residue_exp_resolvent_pole_aux h12 h13 h14 (hev p₁),
      residue_exp_resolvent_pole_aux h12.symm h23 h24 hev2,
      residue_exp_resolvent_pole_aux h13.symm h23.symm h34 hev3,
      residue_exp_resolvent_pole_aux h14.symm h24.symm h34.symm hev4⟩⟩

private lemma sum_residue_exp_mul_sub_inv (S : Finset ℂ) (β p : ℂ) (hp : p ∈ S) :
    ∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * (z - p)⁻¹) s =
      Complex.exp (-β * p) := by
  rw [Finset.sum_eq_single_of_mem p hp]
  · have hm : MeromorphicAt (fun z ↦ Complex.exp (-β * z) * (z - p)⁻¹) p :=
      (analyticAt_exp_neg_mul β p).meromorphicAt.mul (TauCeti.Contour.meromorphicAt_sub_inv p)
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hm ?_
    refine ((analyticAt_exp_neg_mul β p).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [mul_comm (z - p), mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hz), mul_one]
  · intro s _ hsp
    refine TauCeti.Contour.residue_eq_zero_of_analyticAt ((analyticAt_exp_neg_mul β s).mul ?_)
    fun_prop (disch := exact sub_ne_zero.mpr hsp)

private lemma exp_symm_add_eq (β a b : ℂ) :
    Complex.exp (-β * (a + b)) + Complex.exp (-β * (a - b)) =
      2 * Complex.exp (-β * a) * Complex.cosh (β * b) := by
  rw [Complex.cosh, show -β * (a + b) = -β * a + -(β * b) by ring,
    show -β * (a - b) = -β * a + β * b by ring, Complex.exp_add, Complex.exp_add]; ring

/-- Unconditional residue sum of `exp (-β z) * r₀(z)` over
`spectrumFinset (exampleTwoHamiltonian h)` for all `h : Fin 7 → ℝ` and all `β : ℂ` (even when
eigenvalues coalesce). -/
theorem exampleTwo_sum_residue_r0 (h : Fin 7 → ℝ) (β : ℂ) :
    ∑ s ∈ spectrumFinset (exampleTwoHamiltonian h), TauCeti.Contour.residue
        (fun z ↦ Complex.exp (-β * z) * _root_.resolvent (exampleTwoAlgoMatrix h) z 0 0) s =
      (1 / 2 : ℂ) * Complex.exp (β * (h 0 : ℂ)) *
          Complex.cosh (β * (Real.sqrt (exampleTwoMu h - exampleTwoNu h) : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp (-β * (h 0 : ℂ)) *
          Complex.cosh (β * (Real.sqrt (exampleTwoMu h + exampleTwoNu h) : ℂ)) := by
  let p₁ : ℂ := exampleTwoPole1Pos h; let p₂ : ℂ := exampleTwoPole1Neg h
  let p₃ : ℂ := exampleTwoPole2Pos h; let p₄ : ℂ := exampleTwoPole2Neg h
  let f : ℂ → ℂ → ℂ := fun p z ↦ Complex.exp (-β * z) * (z - p)⁻¹
  have hm : ∀ p s : ℂ, MeromorphicAt (f p) s := fun p s ↦
    (analyticAt_exp_neg_mul β s).meromorphicAt.mul
      ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv)
  have hres_s : ∀ s : ℂ, TauCeti.Contour.residue
      (fun z ↦ Complex.exp (-β * z) * _root_.resolvent (exampleTwoAlgoMatrix h) z 0 0) s =
      (1 / 4 : ℂ) * (TauCeti.Contour.residue (f p₁) s + TauCeti.Contour.residue (f p₂) s +
        TauCeti.Contour.residue (f p₃) s + TauCeti.Contour.residue (f p₄) s) := fun s ↦ by
    have hev :
        (fun z ↦ Complex.exp (-β * z) * _root_.resolvent (exampleTwoAlgoMatrix h) z 0 0) =ᶠ[
          𝓝[≠] s] fun z ↦ (1 / 4 : ℂ) * ((f p₁ + f p₂ + f p₃ + f p₄) z) := by
      filter_upwards [eventually_resolventSet_exampleTwo_nhdsNE h s] with z hz
      rw [exampleTwo_resolvent_00_partial_inv h hz]; simp only [Pi.add_apply, f]; ring
    rw [TauCeti.Contour.residue_congr_nhdsNE hev, TauCeti.Contour.residue_const_mul,
      TauCeti.Contour.residue_add ((hm p₁ s).add (hm p₂ s) |>.add (hm p₃ s)) (hm p₄ s),
      TauCeti.Contour.residue_add ((hm p₁ s).add (hm p₂ s)) (hm p₃ s),
      TauCeti.Contour.residue_add (hm p₁ s) (hm p₂ s)]
  simp_rw [hres_s, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hpS : p₁ ∈ spectrumFinset (exampleTwoHamiltonian h) ∧
      p₂ ∈ spectrumFinset (exampleTwoHamiltonian h) ∧
      p₃ ∈ spectrumFinset (exampleTwoHamiltonian h) ∧
      p₄ ∈ spectrumFinset (exampleTwoHamiltonian h) := by
    rw [exampleTwo_spectrumFinset]; simp [p₁, p₂, p₃, p₄]
  rw [sum_residue_exp_mul_sub_inv _ β p₁ hpS.1, sum_residue_exp_mul_sub_inv _ β p₂ hpS.2.1,
    sum_residue_exp_mul_sub_inv _ β p₃ hpS.2.2.1, sum_residue_exp_mul_sub_inv _ β p₄ hpS.2.2.2]
  have h1 : Complex.exp (-β * p₁) + Complex.exp (-β * p₂) =
      2 * Complex.exp (β * (h 0 : ℂ)) *
        Complex.cosh (β * (Real.sqrt (exampleTwoMu h - exampleTwoNu h) : ℂ)) := by
    simpa [p₁, p₂, exampleTwoPole1Pos_def, exampleTwoPole1Neg_def, sub_eq_add_neg] using
      exp_symm_add_eq β (-(h 0 : ℂ)) (Real.sqrt (exampleTwoMu h - exampleTwoNu h) : ℂ)
  have h2 : Complex.exp (-β * p₃) + Complex.exp (-β * p₄) =
      2 * Complex.exp (-β * (h 0 : ℂ)) *
        Complex.cosh (β * (Real.sqrt (exampleTwoMu h + exampleTwoNu h) : ℂ)) := by
    simpa [p₃, p₄, exampleTwoPole2Pos_def, exampleTwoPole2Neg_def] using
      exp_symm_add_eq β (h 0 : ℂ) (Real.sqrt (exampleTwoMu h + exampleTwoNu h) : ℂ)
  rw [add_assoc (Complex.exp (-β * p₁) + Complex.exp (-β * p₂)), h1, h2]; ring

/-- Exact partition function for $\hat{H}_2$ (including the $2^4 = 16$ trace factor):
$\mathcal{Z} = 8\mathrm{e}^{\beta h_1}\cosh(\beta\sqrt{\mu-\nu}) +
8\mathrm{e}^{-\beta h_1}\cosh(\beta\sqrt{\mu+\nu})$. -/
theorem exampleTwo_partitionFn_eq (h : Fin 7 → ℝ) (β : ℂ) :
    gibbsPartitionFn (exampleTwoHamiltonian h) β =
      8 * Complex.exp (β * (h 0 : ℂ)) *
          Complex.cosh (β * (Real.sqrt (exampleTwoMu h - exampleTwoNu h) : ℂ)) +
        8 * Complex.exp (-β * (h 0 : ℂ)) *
          Complex.cosh (β * (Real.sqrt (exampleTwoMu h + exampleTwoNu h) : ℂ)) := by
  rw [exampleTwoHamiltonian_def,
    gibbsPartitionFn_pauliHamiltonian_eq_sum_residue zero_notMem_exampleTwoSupport
      isPauliComposeClosed_exampleTwoSupport (exampleTwoCoeff h) exampleTwoKeyEquiv β,
    ← exampleTwoHamiltonian_def, ← exampleTwoAlgoMatrix_def, exampleTwo_sum_residue_r0,
    qubitHilbertDim_def]
  norm_num [Nat.cast_pow, Nat.cast_ofNat]; ring

/-- Sign-flip symmetry transformation `h₁ ↦ -h₁`, `(h₃, h₅, h₇) ↦ (-h₃, -h₅, -h₇)`, preserving
`μ` and negating `ν`. -/
def exampleTwoSymmTransform (h : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![-h 0, h 1, -h 2, h 3, -h 4, h 5, -h 6]

/-- Unfolding lemma for `exampleTwoSymmTransform`. -/
theorem exampleTwoSymmTransform_def (h : Fin 7 → ℝ) :
    exampleTwoSymmTransform h = ![-h 0, h 1, -h 2, h 3, -h 4, h 5, -h 6] := rfl

/-- `exampleTwoSymmTransform` preserves `exampleTwoMu`. -/
theorem exampleTwoMu_symmTransform (h : Fin 7 → ℝ) :
    exampleTwoMu (exampleTwoSymmTransform h) = exampleTwoMu h := by
  simp [exampleTwoMu_def, exampleTwoSymmTransform_def]

/-- `exampleTwoSymmTransform` negates `exampleTwoNu`. -/
theorem exampleTwoNu_symmTransform (h : Fin 7 → ℝ) :
    exampleTwoNu (exampleTwoSymmTransform h) = -exampleTwoNu h := by
  simp [exampleTwoNu_def, exampleTwoSymmTransform_def]; ring

/-- Abstract thermodynamic symmetry: any coupling `h'` with `h' 0 = -h 0`, `μ(h') = μ(h)`, and
`ν(h') = -ν(h)` yields the same partition function $\mathcal{Z}$. -/
theorem exampleTwo_partitionFn_symmetry_of_eq {h h' : Fin 7 → ℝ}
    (hh0 : h' 0 = -h 0) (hmu : exampleTwoMu h' = exampleTwoMu h)
    (hnu : exampleTwoNu h' = -exampleTwoNu h) (β : ℂ) :
    gibbsPartitionFn (exampleTwoHamiltonian h') β =
      gibbsPartitionFn (exampleTwoHamiltonian h) β := by
  rw [exampleTwo_partitionFn_eq, exampleTwo_partitionFn_eq, hh0, hmu, hnu]
  simp only [sub_eq_add_neg, Complex.ofReal_neg]; ring_nf

/-- Thermodynamic symmetry of $\mathcal{Z}$ under `exampleTwoSymmTransform`. -/
theorem exampleTwo_partitionFn_symmetry (h : Fin 7 → ℝ) (β : ℂ) :
    gibbsPartitionFn (exampleTwoHamiltonian (exampleTwoSymmTransform h)) β =
      gibbsPartitionFn (exampleTwoHamiltonian h) β :=
  exampleTwo_partitionFn_symmetry_of_eq (by simp [exampleTwoSymmTransform_def])
    (exampleTwoMu_symmTransform h) (exampleTwoNu_symmTransform h) β

/-- Partition function expression without the Hilbert-space trace factor $N = 2^4 = 16$. -/
noncomputable def exampleTwoPaperPartitionFn (h : Fin 7 → ℝ) (β : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Complex.exp (β * (h 0 : ℂ)) *
      Complex.cosh (β * (Real.sqrt (exampleTwoMu h - exampleTwoNu h) : ℂ)) +
    (1 / 2 : ℂ) * Complex.exp (-β * (h 0 : ℂ)) *
      Complex.cosh (β * (Real.sqrt (exampleTwoMu h + exampleTwoNu h) : ℂ))

/-- Unfolding lemma for `exampleTwoPaperPartitionFn`. -/
theorem exampleTwoPaperPartitionFn_def (h : Fin 7 → ℝ) (β : ℂ) :
    exampleTwoPaperPartitionFn h β =
      (1 / 2 : ℂ) * Complex.exp (β * (h 0 : ℂ)) *
          Complex.cosh (β * (Real.sqrt (exampleTwoMu h - exampleTwoNu h) : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp (-β * (h 0 : ℂ)) *
          Complex.cosh (β * (Real.sqrt (exampleTwoMu h + exampleTwoNu h) : ℂ)) := rfl

/-- Exact factor-$16$ scaling relating `gibbsPartitionFn (exampleTwoHamiltonian h) β` and
`exampleTwoPaperPartitionFn h β`. -/
theorem exampleTwo_partitionFn_eq_sixteen_mul_paper (h : Fin 7 → ℝ) (β : ℂ) :
    gibbsPartitionFn (exampleTwoHamiltonian h) β = 16 * exampleTwoPaperPartitionFn h β := by
  rw [exampleTwo_partitionFn_eq, exampleTwoPaperPartitionFn_def]; ring

/-- Non-degenerate four-distinct-pole witness `h = fun _ ↦ 1`: `μ = 6`, `ν = 2`,
`0 < μ - ν = 4`, `0 < μ + ν = 8`, and `{z₁⁺, z₁⁻}` is disjoint from `{z₂⁺, z₂⁻}`. -/
theorem exampleTwo_four_distinct_poles_witness :
    let h : Fin 7 → ℝ := fun _ ↦ 1
    0 < exampleTwoMu h - exampleTwoNu h ∧ 0 < exampleTwoMu h + exampleTwoNu h ∧
      Disjoint
        ({(exampleTwoPole1Pos h : ℂ), (exampleTwoPole1Neg h : ℂ)} : Set ℂ)
        ({(exampleTwoPole2Pos h : ℂ), (exampleTwoPole2Neg h : ℂ)} : Set ℂ) := by
  intro h
  have hsub : exampleTwoMu h - exampleTwoNu h = 4 := by
    simp [exampleTwoMu_def, exampleTwoNu_def, h]; norm_num
  have hadd : exampleTwoMu h + exampleTwoNu h = 8 := by
    simp [exampleTwoMu_def, exampleTwoNu_def, h]; norm_num
  refine ⟨by linarith, by linarith, Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
  have hz1_re : z.re = 1 ∨ z.re = -3 := by
    rcases Set.mem_insert_iff.mp hz1 with rfl | hz1'
    · left; simp only [exampleTwoPole1Pos_def, Complex.ofReal_re, h, hsub]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    · right; rw [Set.mem_singleton_iff.mp hz1']
      simp only [exampleTwoPole1Neg_def, Complex.ofReal_re, h, hsub]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hsq8 : (z.re - 1) ^ 2 = 8 := by
    rcases Set.mem_insert_iff.mp hz2 with rfl | hz2'
    · simp only [exampleTwoPole2Pos_def, Complex.ofReal_re, h, hadd]
      rw [show (1 + Real.sqrt 8 - 1) ^ 2 = Real.sqrt 8 ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    · rw [Set.mem_singleton_iff.mp hz2']
      simp only [exampleTwoPole2Neg_def, Complex.ofReal_re, h, hadd]
      rw [show (1 - Real.sqrt 8 - 1) ^ 2 = Real.sqrt 8 ^ 2 by ring, Real.sq_sqrt (by norm_num)]
  rcases hz1_re with hre | hre <;> rw [hre] at hsq8 <;> norm_num at hsq8

/-- Non-degenerate witness on `h = fun _ ↦ 1` showing that `exampleTwoPaperPartitionFn` differs
from `gibbsPartitionFn (exampleTwoHamiltonian h)` at both `β = 0` (`1 ≠ 16`) and `β = 1`. -/
theorem exampleTwo_partitionFn_erratum_counterexample :
    let h : Fin 7 → ℝ := fun _ ↦ 1
    exampleTwoPaperPartitionFn h 0 = 1 ∧
      gibbsPartitionFn (exampleTwoHamiltonian h) 0 = 16 ∧
      exampleTwoPaperPartitionFn h 0 ≠ gibbsPartitionFn (exampleTwoHamiltonian h) 0 ∧
      exampleTwoPaperPartitionFn h 1 ≠ gibbsPartitionFn (exampleTwoHamiltonian h) 1 := by
  intro h
  have h0_paper : exampleTwoPaperPartitionFn h 0 = 1 := by
    simp only [exampleTwoPaperPartitionFn_def, zero_mul, Complex.exp_zero, Complex.cosh_zero]
    norm_num
  have h0_true : gibbsPartitionFn (exampleTwoHamiltonian h) 0 = 16 := by
    rw [exampleTwo_partitionFn_eq_sixteen_mul_paper, h0_paper]; norm_num
  refine ⟨h0_paper, h0_true, by rw [h0_paper, h0_true]; norm_num, fun heq ↦ ?_⟩
  have h16 := exampleTwo_partitionFn_eq_sixteen_mul_paper h 1
  have hnz : gibbsPartitionFn (exampleTwoHamiltonian h) ((1 : ℝ) : ℂ) ≠ 0 :=
    gibbsPartitionFn_ne_zero (exampleTwoHamiltonian_isHermitian h) 1
  rw [Complex.ofReal_one] at hnz
  have hp0 : exampleTwoPaperPartitionFn h 1 ≠ 0 := fun hp ↦ by
    rw [hp, mul_zero] at h16; exact hnz h16
  rw [h16] at heq
  exact hp0 ((mul_eq_zero.mp (by linear_combination -heq :
    (15 : ℂ) * exampleTwoPaperPartitionFn h 1 = 0)).resolve_left (by norm_num))

private lemma exampleTwoHamiltonian_resolvent_trace_eq (h : Fin 7 → ℝ) {z : ℂ}
    (hz : z ∈ _root_.resolventSet ℂ (exampleTwoHamiltonian h)) :
    (_root_.resolvent (exampleTwoHamiltonian h) z).trace =
      16 * _root_.resolvent (exampleTwoAlgoMatrix h) z 0 0 := by
  rw [exampleTwoHamiltonian_def,
    resolvent_pauliHamiltonian_eq_add_sum zero_notMem_exampleTwoSupport
      isPauliComposeClosed_exampleTwoSupport (exampleTwoCoeff h) exampleTwoKeyEquiv hz,
    ← exampleTwoAlgoMatrix_def, Matrix.trace_add, Matrix.trace_smul, trace_pauliOp_zero 4,
    qubitHilbertDim_def, Matrix.trace_sum]
  have hzero : ∀ i : Fin 7,
      (_root_.resolvent (exampleTwoAlgoMatrix h) z i.succ 0 •
        pauliOp (exampleTwoKeyEquiv i).1).trace = 0 := fun i ↦ by
    rw [Matrix.trace_smul, smul_eq_mul, trace_pauliOp_ne_zero, mul_zero]
    exact fun heq ↦ zero_notMem_exampleTwoSupport (heq ▸ (exampleTwoKeyEquiv i).2)
  simp only [hzero, Finset.sum_const_zero, add_zero, smul_eq_mul]
  norm_num [Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma residue_sub_inv_eq_ite (p s₀ : ℂ) :
    TauCeti.Contour.residue (fun z : ℂ ↦ (z - p)⁻¹) s₀ = if p = s₀ then 1 else 0 := by
  by_cases hps : p = s₀
  · subst hps
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
      (TauCeti.Contour.meromorphicAt_sub_inv p) ?_
    refine (tendsto_const_nhds (x := (1 : ℂ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hz)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hps]
    refine TauCeti.Contour.residue_eq_zero_of_analyticAt ?_
    exact (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr (Ne.symm hps))

/-- Exact multiplicity formula for `exampleTwoHamiltonian h` at any `s₀ : ℂ` (for every
`h : Fin 7 → ℝ`, including coalescing eigenvalues): each spectral pole contributes `4` to the
multiplicity of `s₀`. -/
theorem exampleTwoHamiltonian_rootMultiplicity_eq_four_mul (h : Fin 7 → ℝ) (s₀ : ℂ) :
    (exampleTwoHamiltonian h).charpoly.rootMultiplicity s₀ =
      4 * ((if (exampleTwoPole1Pos h : ℂ) = s₀ then 1 else 0) +
        (if (exampleTwoPole1Neg h : ℂ) = s₀ then 1 else 0) +
        (if (exampleTwoPole2Pos h : ℂ) = s₀ then 1 else 0) +
        (if (exampleTwoPole2Neg h : ℂ) = s₀ then 1 else 0)) := by
  let p₁ : ℂ := exampleTwoPole1Pos h
  let p₂ : ℂ := exampleTwoPole1Neg h
  let p₃ : ℂ := exampleTwoPole2Pos h
  let p₄ : ℂ := exampleTwoPole2Neg h
  by_cases hs₀ : s₀ ∈ spectrum ℂ (exampleTwoHamiltonian h)
  · have hH := exampleTwoHamiltonian_isHermitian h
    have hP_trace := isHermitian_pointRieszProjection_trace_eq_card_eigenvalues hH hs₀
    have hres_P := residue_resolvent_isHermitian_eq_pointRieszProjection hH isOpen_univ
      (differentiableOn_const (1 : ℂ)) (Set.mem_univ s₀) hs₀
    simp only [one_smul] at hres_P
    have htrace_res : (TauCeti.Contour.residue (_root_.resolvent (exampleTwoHamiltonian h))
        s₀).trace =
        TauCeti.Contour.residue (fun z ↦ (_root_.resolvent (exampleTwoHamiltonian h) z).trace)
          s₀ :=
      (residue_matrix_trace (meromorphicAt_resolvent (exampleTwoHamiltonian h) s₀)).symm
    have hev : (fun z ↦ (_root_.resolvent (exampleTwoHamiltonian h) z).trace) =ᶠ[𝓝[≠] s₀]
        (fun z ↦ (4 : ℂ) * ((z - p₁)⁻¹ + (z - p₂)⁻¹ + (z - p₃)⁻¹ + (z - p₄)⁻¹)) := by
      filter_upwards [eventually_resolventSet_exampleTwo_nhdsNE h s₀] with z hz
      rw [exampleTwoHamiltonian_resolvent_trace_eq h hz, exampleTwo_resolvent_00_partial_inv h hz]
      simp only [p₁, p₂, p₃, p₄]; ring
    have hm : ∀ p : ℂ, MeromorphicAt (fun z ↦ (z - p)⁻¹) s₀ := fun p ↦
      (analyticAt_id.sub analyticAt_const).meromorphicAt.inv
    have hcalc : TauCeti.Contour.residue
        (fun z ↦ (_root_.resolvent (exampleTwoHamiltonian h) z).trace) s₀ =
        ((4 * ((if p₁ = s₀ then 1 else 0) + (if p₂ = s₀ then 1 else 0) +
          (if p₃ = s₀ then 1 else 0) + (if p₄ = s₀ then 1 else 0)) : ℕ) : ℂ) := by
      rw [TauCeti.Contour.residue_congr_nhdsNE hev, TauCeti.Contour.residue_const_mul]
      change (4 : ℂ) * TauCeti.Contour.residue
          ((fun z ↦ (z - p₁)⁻¹) + (fun z ↦ (z - p₂)⁻¹) + (fun z ↦ (z - p₃)⁻¹) +
            (fun z ↦ (z - p₄)⁻¹)) s₀ = _
      rw [TauCeti.Contour.residue_add (((hm p₁).add (hm p₂)).add (hm p₃)) (hm p₄),
        TauCeti.Contour.residue_add ((hm p₁).add (hm p₂)) (hm p₃),
        TauCeti.Contour.residue_add (hm p₁) (hm p₂),
        residue_sub_inv_eq_ite p₁ s₀, residue_sub_inv_eq_ite p₂ s₀,
        residue_sub_inv_eq_ite p₃ s₀, residue_sub_inv_eq_ite p₄ s₀]
      push_cast; convert rfl
    rw [isHermitian_charpoly_rootMultiplicity_eq_card_eigenvalues hH s₀]
    apply Nat.cast_injective (R := ℂ)
    rw [← hP_trace, ← hres_P]
    change (TauCeti.Contour.residue (_root_.resolvent (exampleTwoHamiltonian h)) s₀).trace = _
    rw [htrace_res, hcalc]
  · have hnot : ¬ (exampleTwoHamiltonian h).charpoly.IsRoot s₀ := by
      rwa [← Matrix.mem_spectrum_iff_isRoot_charpoly]
    rw [Polynomial.rootMultiplicity_eq_zero hnot]
    rw [exampleTwo_spectrum] at hs₀
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs₀
    rcases hs₀ with ⟨h1, h2, h3, h4⟩
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

/-- Unconditionally, `4` divides the characteristic-polynomial multiplicity of every `s₀ : ℂ`
for `exampleTwoHamiltonian h`. -/
theorem exampleTwoHamiltonian_four_dvd_rootMultiplicity (h : Fin 7 → ℝ) (s₀ : ℂ) :
    4 ∣ (exampleTwoHamiltonian h).charpoly.rootMultiplicity s₀ :=
  ⟨_, exampleTwoHamiltonian_rootMultiplicity_eq_four_mul h s₀⟩

/-- No eigenvalue of `exampleTwoHamiltonian h` ever has multiplicity `2`, for any `h : Fin 7 → ℝ`.
-/
theorem exampleTwoHamiltonian_rootMultiplicity_ne_two (h : Fin 7 → ℝ) (s₀ : ℂ) :
    (exampleTwoHamiltonian h).charpoly.rootMultiplicity s₀ ≠ 2 := by
  have hmul := exampleTwoHamiltonian_rootMultiplicity_eq_four_mul h s₀
  omega

/-- Exact factored characteristic polynomial of the $16 \times 16$ Hamiltonian
`exampleTwoHamiltonian h`: `(exampleTwoHamiltonian h).charpoly = exampleTwoR0DenPoly h ^ 4`. -/
theorem exampleTwoHamiltonian_charpoly_eq (h : Fin 7 → ℝ) :
    (exampleTwoHamiltonian h).charpoly = exampleTwoR0DenPoly h ^ 4 := by
  classical
  let P := (exampleTwoHamiltonian h).charpoly
  let Q := exampleTwoR0DenPoly h ^ 4
  have hP_splits : P.Splits := (exampleTwoHamiltonian_isHermitian h).splits_charpoly
  have hP_monic : P.Monic := Matrix.charpoly_monic _
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hden_monic : (exampleTwoR0DenPoly h).Monic := by
    rw [exampleTwoR0DenPoly_eq_prod_poles]
    exact (((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul
      (Polynomial.monic_X_sub_C _)).mul (Polynomial.monic_X_sub_C _)
  have hQ_monic : Q.Monic := hden_monic.pow 4
  have hden_ne : exampleTwoR0DenPoly h ≠ 0 := hden_monic.ne_zero
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hroots : P.roots = Q.roots := by
    refine Multiset.ext.mpr fun s₀ ↦ ?_
    rw [Polynomial.count_roots, Polynomial.count_roots]
    rw [exampleTwoHamiltonian_rootMultiplicity_eq_four_mul h s₀]
    dsimp only [Q]
    rw [show exampleTwoR0DenPoly h ^ 4 =
        exampleTwoR0DenPoly h * (exampleTwoR0DenPoly h *
          (exampleTwoR0DenPoly h * exampleTwoR0DenPoly h)) by ring]
    have hmul4 : (exampleTwoR0DenPoly h * (exampleTwoR0DenPoly h *
        (exampleTwoR0DenPoly h * exampleTwoR0DenPoly h))).rootMultiplicity s₀ =
        4 * (exampleTwoR0DenPoly h).rootMultiplicity s₀ := by
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hden_ne (mul_ne_zero hden_ne
          (mul_ne_zero hden_ne hden_ne))),
        Polynomial.rootMultiplicity_mul (mul_ne_zero hden_ne (mul_ne_zero hden_ne hden_ne)),
        Polynomial.rootMultiplicity_mul (mul_ne_zero hden_ne hden_ne)]
      ring
    rw [hmul4, exampleTwoR0DenPoly_eq_prod_poles]
    have hp1 : Polynomial.X - Polynomial.C (exampleTwoPole1Pos h : ℂ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    have hp2 : Polynomial.X - Polynomial.C (exampleTwoPole1Neg h : ℂ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    have hp3 : Polynomial.X - Polynomial.C (exampleTwoPole2Pos h : ℂ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    have hp4 : Polynomial.X - Polynomial.C (exampleTwoPole2Neg h : ℂ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hp1 hp2) hp3) hp4),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hp1 hp2) hp3),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hp1 hp2),
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
    simp only [eq_comm (a := s₀)]
  calc P = (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
        hP_splits.eq_prod_roots_of_monic hP_monic
    _ = (Q.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by rw [hroots]
    _ = Q := (hQ_splits.eq_prod_roots_of_monic hQ_monic).symm

/-- Exact eigenvalue multiplicities when the four poles are distinct: every pole has
multiplicity `4` in the $16 \times 16$ Hamiltonian `exampleTwoHamiltonian h` (both algebraically
via `charpoly.rootMultiplicity`, in `hH.eigenvalues`, and geometrically via `eigenspace`),
whereas it has multiplicity `2` in the $8 \times 8$ matrix `exampleTwoAlgoMatrix h`. -/
theorem exampleTwoHamiltonian_eigenvalue_multiplicity (h : Fin 7 → ℝ)
    (h1 : 0 < exampleTwoMu h - exampleTwoNu h) (h2 : 0 < exampleTwoMu h + exampleTwoNu h)
    (hdisj : Disjoint
      ({(exampleTwoPole1Pos h : ℂ), (exampleTwoPole1Neg h : ℂ)} : Set ℂ)
      ({(exampleTwoPole2Pos h : ℂ), (exampleTwoPole2Neg h : ℂ)} : Set ℂ)) :
    let p₁ : ℂ := exampleTwoPole1Pos h
    let p₂ : ℂ := exampleTwoPole1Neg h
    let p₃ : ℂ := exampleTwoPole2Pos h
    let p₄ : ℂ := exampleTwoPole2Neg h
    ∀ p ∈ ({p₁, p₂, p₃, p₄} : Set ℂ),
      (Finset.univ.filter fun i : Fin 4 → Bool ↦
          ((exampleTwoHamiltonian_isHermitian h).eigenvalues i : ℂ) = p).card = 4 ∧
        (exampleTwoHamiltonian h).charpoly.rootMultiplicity p = 4 ∧
        Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (exampleTwoHamiltonian h)) p) = 4 ∧
        (exampleTwoAlgoMatrix h).charpoly.rootMultiplicity p = 2 := by
  intro p₁ p₂ p₃ p₄ p hp
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := exampleTwo_poles_pairwise_ne h h1 h2 hdisj
  have hroot4 : (exampleTwoHamiltonian h).charpoly.rootMultiplicity p = 4 := by
    rw [exampleTwoHamiltonian_rootMultiplicity_eq_four_mul h p]
    rcases hp with rfl | rfl | rfl | rfl <;> dsimp only [p₁, p₂, p₃, p₄]
    · simp [h12.symm, h13.symm, h14.symm]
    · simp [h12, h23.symm, h24.symm]
    · simp [h13, h23, h34.symm]
    · simp [h14, h24, h34]
  have hcard4 : (Finset.univ.filter fun i : Fin 4 → Bool ↦
      ((exampleTwoHamiltonian_isHermitian h).eigenvalues i : ℂ) = p).card = 4 := by
    rw [← isHermitian_charpoly_rootMultiplicity_eq_card_eigenvalues
      (exampleTwoHamiltonian_isHermitian h) p, hroot4]
  have hfinrank4 : Module.finrank ℂ
      (Module.End.eigenspace (Matrix.toLin' (exampleTwoHamiltonian h)) p) = 4 := by
    rw [isHermitian_finrank_eigenspace_eq_charpoly_rootMultiplicity
      (exampleTwoHamiltonian_isHermitian h) p, hroot4]
  have hA2 : (exampleTwoAlgoMatrix h).charpoly.rootMultiplicity p = 2 := by
    rw [← exampleTwoDetPoly_eq_charpoly, exampleTwoDetPoly_eq_r0DenPoly_sq, sq]
    have hp1 : Polynomial.X - Polynomial.C p₁ ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hp2 : Polynomial.X - Polynomial.C p₂ ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hp3 : Polynomial.X - Polynomial.C p₃ ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hp4 : Polynomial.X - Polynomial.C p₄ ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hden_ne : exampleTwoR0DenPoly h ≠ 0 := by
      rw [exampleTwoR0DenPoly_eq_prod_poles]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp1 hp2) hp3) hp4
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hden_ne hden_ne),
      exampleTwoR0DenPoly_eq_prod_poles,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hp1 hp2) hp3) hp4),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hp1 hp2) hp3),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hp1 hp2),
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
    rcases hp with rfl | rfl | rfl | rfl <;> dsimp only [p₁, p₂, p₃, p₄]
    · simp [h12, h13, h14]
    · simp [h12.symm, h23, h24]
    · simp [h13.symm, h23.symm, h34]
    · simp [h14.symm, h24.symm, h34.symm]
  exact ⟨hcard4, hroot4, hfinrank4, hA2⟩

/-- Explicit multiplicity counterexample on the non-degenerate four-distinct-pole witness
`h = fun _ ↦ 1`: every eigenvalue of `exampleTwoHamiltonian h` has algebraic multiplicity `4`
(never `2`), eigenvalue-list count `4` (`≠ 2`), and eigenspace dimension `4` (`≠ 2`), whereas
the reduced $8 \times 8$ system matrix `exampleTwoAlgoMatrix h` has multiplicity `2`. -/
theorem exampleTwo_eigenvalue_multiplicity_erratum_counterexample :
    let h : Fin 7 → ℝ := fun _ ↦ 1
    let p₁ : ℂ := exampleTwoPole1Pos h
    let p₂ : ℂ := exampleTwoPole1Neg h
    let p₃ : ℂ := exampleTwoPole2Pos h
    let p₄ : ℂ := exampleTwoPole2Neg h
    ∀ p ∈ ({p₁, p₂, p₃, p₄} : Set ℂ),
      (exampleTwoHamiltonian h).charpoly.rootMultiplicity p = 4 ∧
        (exampleTwoHamiltonian h).charpoly.rootMultiplicity p ≠ 2 ∧
        (Finset.univ.filter fun i : Fin 4 → Bool ↦
          ((exampleTwoHamiltonian_isHermitian h).eigenvalues i : ℂ) = p).card = 4 ∧
        (Finset.univ.filter fun i : Fin 4 → Bool ↦
          ((exampleTwoHamiltonian_isHermitian h).eigenvalues i : ℂ) = p).card ≠ 2 ∧
        Module.finrank ℂ
          (Module.End.eigenspace (Matrix.toLin' (exampleTwoHamiltonian h)) p) = 4 ∧
        Module.finrank ℂ
          (Module.End.eigenspace (Matrix.toLin' (exampleTwoHamiltonian h)) p) ≠ 2 ∧
        (exampleTwoAlgoMatrix h).charpoly.rootMultiplicity p = 2 := by
  intro h p₁ p₂ p₃ p₄ p hp
  obtain ⟨h1, h2, hdisj⟩ := exampleTwo_four_distinct_poles_witness
  obtain ⟨hcard4, hroot4, hfinrank4, hA2⟩ :=
    exampleTwoHamiltonian_eigenvalue_multiplicity h h1 h2 hdisj p hp
  exact ⟨hroot4, by omega, hcard4, by omega, hfinrank4, by omega, hA2⟩

end SpectrumAndPartitionFunction

end Papers.arxiv_2509_08600
