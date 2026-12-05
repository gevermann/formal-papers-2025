module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Adhikari, "Krylov Polynomials and
   Quantum Query Complexity", arXiv:2510.11786, https://arxiv.org/abs/2510.11786. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2510_11786.QueryDuality
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining

/-!
# Family of Initial States and Non-Vacuity Witnesses

This module formalizes Subsection 4.2 (`sec:family`, `main.tex:616-641`) of Kiran Adhikari,
*Krylov Polynomials and Quantum Query Complexity* (`arXiv:2510.11786`), together with concrete
finite- and infinite-dimensional non-vacuity witnesses:

* Joint Krylov subspace `𝒦_fam(H, 𝒮) = ⨆ j, 𝒦(H, ψ^(j))`, subadditivity `m_fam ≤ ∑_j m_j`
  (`main.tex:625-628`), and joint Krylov compression `H_fam = V_fam† H V_fam`.
* Family spectral measure `μ_fam = (1/r) ∑_j μ_{H, ψ^(j)}` and family query duality
  `Q_opt^fam(f, ε) = n_{μ_fam}(f, ε)` (`main.tex:636`).
* Finite-support bound `Q_opt^fam(f, 0) ≤ m_fam - 1` and counterexample
  `family_query_degenerate_counterexample` showing literal `Q_opt^fam = m_fam - 1` (`main.tex:632`)
  requires simple spectrum on `𝒦_fam`.
* Concrete finite-dimensional (`ℂ^3`, `krylovDim = 2 < 3`) and infinite-dimensional
  (`ℓ²(ℕ, ℂ)`, `krylovDim = ⊤`) non-vacuity witnesses.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Polynomial TauCeti
open scoped InnerProductSpace ENNReal Matrix

namespace Papers.arxiv_2510_11786


section FamilyOfInitialStates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Joint Krylov subspace `𝒦_fam(H, 𝒮) = ⨆ j, 𝒦(H, |ψ^(j)⟩)` (`main.tex:625-626`). -/
def jointKrylovSubspace (H : E →L[ℂ] E) {r : ℕ} (ψ : Fin r → E) : Submodule ℂ E :=
  ⨆ j : Fin r, krylovClosure H (ψ j)

/-- Subadditivity of joint Krylov dimension (`main.tex:628`):
`m_fam ≤ ∑_{j=1}^r m_j` when each single-state Krylov subspace has finite dimension `m_j`. -/
theorem finrank_jointKrylovSubspace_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {r : ℕ} {ψ : Fin r → E} (hψ : ∀ j, ‖ψ j‖ = 1)
    {m : Fin r → ℕ} (hm : ∀ j, krylovDim H (ψ j) = m j) :
    Module.finrank ℂ (jointKrylovSubspace H ψ) ≤ ∑ j : Fin r, m j := by
  have hfin : ∀ j : Fin r, FiniteDimensional ℂ (krylovClosure H (ψ j)) := fun j ↦ by
    rw [krylovClosure_eq_krylovSubspace_of_krylovDim_eq H (ψ j) (hm j)]
    infer_instance
  have hle_finset : ∀ s : Finset (Fin r),
      FiniteDimensional ℂ (⨆ j ∈ s, krylovClosure H (ψ j) : Submodule ℂ E) ∧
      Module.finrank ℂ (⨆ j ∈ s, krylovClosure H (ψ j) : Submodule ℂ E) ≤
        ∑ j ∈ s, Module.finrank ℂ (krylovClosure H (ψ j)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      have hbot : (⨆ j ∈ (∅ : Finset (Fin r)), krylovClosure H (ψ j) : Submodule ℂ E) = ⊥ := by
        simp
      rw [hbot]
      exact ⟨inferInstance, by simp⟩
    | @insert a s ha ih =>
      rcases ih with ⟨hfin_s, hdim_s⟩
      have hsup_eq : (⨆ j ∈ insert a s, krylovClosure H (ψ j) : Submodule ℂ E) =
          krylovClosure H (ψ a) ⊔ (⨆ j ∈ s, krylovClosure H (ψ j) : Submodule ℂ E) := by
        simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      rw [hsup_eq, Finset.sum_insert ha]
      have hfin_a := hfin a
      have hfin_sup : FiniteDimensional ℂ
          (krylovClosure H (ψ a) ⊔ (⨆ j ∈ s, krylovClosure H (ψ j) : Submodule ℂ E) :
            Submodule ℂ E) := inferInstance
      refine ⟨hfin_sup, ?_⟩
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (krylovClosure H (ψ a))
        (⨆ j ∈ s, krylovClosure H (ψ j) : Submodule ℂ E)
      omega
  have hEq : jointKrylovSubspace H ψ =
      (⨆ j ∈ (Finset.univ : Finset (Fin r)), krylovClosure H (ψ j) : Submodule ℂ E) := by
    unfold jointKrylovSubspace; simp
  calc Module.finrank ℂ (jointKrylovSubspace H ψ)
      = Module.finrank ℂ
          (⨆ j ∈ (Finset.univ : Finset (Fin r)), krylovClosure H (ψ j) : Submodule ℂ E) := by
          rw [hEq]
    _ ≤ ∑ j : Fin r, Module.finrank ℂ (krylovClosure H (ψ j)) := (hle_finset Finset.univ).2
    _ = ∑ j : Fin r, m j :=
        Finset.sum_congr rfl fun j _ ↦ finrank_krylovClosure_of_krylovDim_eq hH (hψ j) (hm j)

omit [CompleteSpace E] in
/-- `jointKrylovSubspace H ψ` is invariant under `H`. -/
theorem apply_mem_jointKrylovSubspace {H : E →L[ℂ] E} {r : ℕ} {ψ : Fin r → E}
    {x : E} (hx : x ∈ jointKrylovSubspace H ψ) : H x ∈ jointKrylovSubspace H ψ := by
  have hle : jointKrylovSubspace H ψ ≤ (jointKrylovSubspace H ψ).comap (H : E →ₗ[ℂ] E) := by
    unfold jointKrylovSubspace
    rw [iSup_le_iff]
    intro j y hy
    exact Submodule.mem_iSup_of_mem j (apply_mem_krylovClosure hy)
  exact hle hx

/-- Family spectral measure `μ_fam = (1/r) ∑_{j=1}^r μ_{H, ψ^(j)}` (`main.tex:630-638`). -/
def familySpectralMeasure (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    {r : ℕ} (ψ : Fin r → E) : Measure ℝ :=
  ((r : ℝ≥0∞)⁻¹) • ∑ j : Fin r, spectralMeasure H hH (ψ j)

/-- `familySpectralMeasure` is a finite measure. -/
instance isFiniteMeasure_familySpectralMeasure (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    {r : ℕ} (ψ : Fin r → E) : IsFiniteMeasure (familySpectralMeasure H hH ψ) := by
  refine ⟨?_⟩
  unfold familySpectralMeasure
  by_cases hr : r = 0
  · subst hr
    simp
  · rw [smul_apply, smul_eq_mul]
    have hsum : (∑ j : Fin r, spectralMeasure H hH (ψ j)) Set.univ =
        ∑ j : Fin r, spectralMeasure H hH (ψ j) Set.univ := by simp
    rw [hsum]
    exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)))
      (ENNReal.sum_lt_top.mpr fun j _ ↦ measure_lt_top _ _)

/-- For `r > 0` unit states, `familySpectralMeasure H hH ψ` is a probability measure. -/
theorem isProbabilityMeasure_familySpectralMeasure (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    {r : ℕ} (hr : 0 < r) {ψ : Fin r → E} (hψ : ∀ j, ‖ψ j‖ = 1) :
    IsProbabilityMeasure (familySpectralMeasure H hH ψ) := by
  refine ⟨?_⟩
  unfold familySpectralMeasure
  have hsum_apply : ∀ (s : Finset (Fin r)) (t : Set ℝ),
      (∑ j ∈ s, spectralMeasure H hH (ψ j)) t = ∑ j ∈ s, spectralMeasure H hH (ψ j) t :=
    fun s t ↦ by simp
  rw [smul_apply, smul_eq_mul]
  change (r : ℝ≥0∞)⁻¹ * (∑ j ∈ Finset.univ, spectralMeasure H hH (ψ j)) Set.univ = 1
  rw [hsum_apply]
  have hone : ∀ j : Fin r, spectralMeasure H hH (ψ j) Set.univ = 1 := fun j ↦ by
    have _ := isProbabilityMeasure_spectralMeasure H hH (hψ j)
    exact measure_univ
  simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hr.ne') (ENNReal.natCast_ne_top r)

/-- Mean-squared error identity across a family of initial states:
`∫ |f(λ) - p(λ)|² ∂μ_fam = (1/r) ∑_{j=1}^r ‖(f(H) - p(H)) ψ^(j)‖²`. -/
theorem integral_norm_sq_familySpectralMeasure (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    {r : ℕ} (ψ : Fin r → E) (f : BoundedBorelFunction ℝ) (p : ℂ[X]) :
    ∫ x : ℝ, ‖f x - p.eval (x : ℂ)‖ ^ 2 ∂(familySpectralMeasure H hH ψ) =
      (r : ℝ)⁻¹ * ∑ j : Fin r, ‖(borelOp H hH f - Polynomial.aeval H p) (ψ j)‖ ^ 2 := by
  unfold familySpectralMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  have hint : ∀ j : Fin r, Integrable (fun x : ℝ ↦ ‖f x - p.eval (x : ℂ)‖ ^ 2)
      (spectralMeasure H hH (ψ j)) := by
    intro j
    set gp := specCutSymbol H hH (fun x : ℝ ↦ p.eval (x : ℂ))
      (p.continuous.comp Complex.continuous_ofReal).continuousOn
    obtain ⟨M, -, hM⟩ := (f - gp).exists_bound
    refine Integrable.of_bound
      (((continuous_pow 2).comp continuous_norm).measurable.comp
        (f.measurable.sub
          (p.continuous.comp Complex.continuous_ofReal).measurable)).aestronglyMeasurable
      (M ^ 2) ?_
    filter_upwards [ae_mem_spectrum_spectralMeasure H hH (ψ j)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hMx : ‖f x - p.eval (x : ℂ)‖ ≤ M := by
      simpa [gp, specCutSymbol_apply_of_mem _ _ _ _ hx] using hM x
    exact pow_le_pow_left₀ (norm_nonneg _) hMx 2
  rw [integral_finsetSum_measure (fun j _ ↦ hint j)]
  refine Finset.sum_congr rfl fun j _ ↦ (norm_sq_borelOp_sub_aeval H hH f p (ψ j)).symm

/-- Family-aware polynomial query complexity `Q_opt^fam(f, ε)` (`main.tex:636`):
the minimal polynomial degree achieving root-mean-squared state error `≤ ε` across `𝒮`. -/
def familyQueryComplexity (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    {r : ℕ} (ψ : Fin r → E) (f : BoundedBorelFunction ℝ) (ε : ℝ) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = d ∧ ∃ p : ℂ[X], p.natDegree ≤ n ∧
    (r : ℝ)⁻¹ * ∑ j : Fin r, ‖(borelOp H hH f - Polynomial.aeval H p) (ψ j)‖ ^ 2 ≤ ε ^ 2 }

/-- Family Krylov–Favard Query Duality (`main.tex:636`):
`Q_opt^fam(f, ε) = n_{μ_fam}(f, ε)`. -/
theorem familyQueryComplexity_eq_stateAwareDegree (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    {r : ℕ} (ψ : Fin r → E) (f : BoundedBorelFunction ℝ) (ε : ℝ) :
    familyQueryComplexity H hH ψ f ε =
      stateAwareDegree (familySpectralMeasure H hH ψ) f ε := by
  symm
  exact stateAwareDegree_eq_sInf_of_eq (familySpectralMeasure H hH ψ) f ε
    (fun p ↦ (r : ℝ)⁻¹ * ∑ j : Fin r, ‖(borelOp H hH f - Polynomial.aeval H p) (ψ j)‖ ^ 2)
    (fun p ↦ (integral_norm_sq_familySpectralMeasure H hH ψ f p).symm)

/-- Joint compression onto a finite-dimensional `jointKrylovSubspace H ψ` (`main.tex:628`):
there exists a linear isometry `V_fam : ℂ^{m_fam} →ₗᵢ[ℂ] E` with range `jointKrylovSubspace H ψ`
such that the compressed self-adjoint operator `H_fam = V_fam† H V_fam` reproduces `cfc f H (ψ j)`
and `timeEvolution H t (ψ j)` for every `j : Fin r`. -/
theorem exists_jointKrylovCompression {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {r : ℕ} (ψ : Fin r → E) [FiniteDimensional ℂ (jointKrylovSubspace H ψ)] :
    let mFam := Module.finrank ℂ (jointKrylovSubspace H ψ)
    ∃ (V : EuclideanSpace ℂ (Fin mFam) →ₗᵢ[ℂ] E),
      LinearMap.range (V.toContinuousLinearMap : EuclideanSpace ℂ (Fin mFam) →ₗ[ℂ] E) =
        jointKrylovSubspace H ψ ∧
      let Hfam := V.toContinuousLinearMap.adjoint.comp (H.comp V.toContinuousLinearMap)
      IsSelfAdjoint Hfam ∧
      (∀ t : ℝ, ∀ j : Fin r,
        timeEvolution H t (ψ j) =
          V (timeEvolution Hfam t (V.toContinuousLinearMap.adjoint (ψ j)))) ∧
      (∀ (f : ℂ → ℂ), ContinuousOn f (spectrum ℂ H) → ∀ j : Fin r,
        cfc f H (ψ j) = V (cfc f Hfam (V.toContinuousLinearMap.adjoint (ψ j)))) := by
  let K := jointKrylovSubspace H ψ
  let mFam := Module.finrank ℂ K
  let b : OrthonormalBasis (Fin mFam) ℂ K := stdOrthonormalBasis ℂ K
  let V : EuclideanSpace ℂ (Fin mFam) →ₗᵢ[ℂ] E :=
    K.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let Vclm := V.toContinuousLinearMap
  have hrange : LinearMap.range (Vclm : EuclideanSpace ℂ (Fin mFam) →ₗ[ℂ] E) = K := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; exact (b.repr.symm v).property
    · intro x hx
      refine ⟨b.repr ⟨x, hx⟩, ?_⟩
      change ((b.repr.symm (b.repr ⟨x, hx⟩) : K) : E) = x
      simp
  have hVV : Vclm.comp Vclm.adjoint = K.starProjection := by
    ext x
    have hmem : Vclm (Vclm.adjoint x) ∈ K := by
      rw [← hrange]; exact ⟨Vclm.adjoint x, rfl⟩
    have hVadjV : ∀ v, Vclm.adjoint (Vclm v) = v := by
      intro v
      apply ext_inner_left ℂ
      intro u
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact V.inner_map_map u v
    have horth : x - Vclm (Vclm.adjoint x) ∈ Kᗮ := by
      rw [← hrange, Submodule.mem_orthogonal]
      rintro _ ⟨v, rfl⟩
      rw [inner_sub_right]
      have heq : ⟪Vclm v, Vclm (Vclm.adjoint x)⟫_ℂ = ⟪Vclm v, x⟫_ℂ := by
        calc ⟪Vclm v, Vclm (Vclm.adjoint x)⟫_ℂ
            = ⟪Vclm.adjoint (Vclm v), Vclm.adjoint x⟫_ℂ :=
                (ContinuousLinearMap.adjoint_inner_left Vclm _ _).symm
          _ = ⟪v, Vclm.adjoint x⟫_ℂ := by rw [hVadjV v]
          _ = ⟪Vclm v, x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right Vclm v x
      change ⟪Vclm v, x⟫_ℂ - ⟪Vclm v, Vclm (Vclm.adjoint x)⟫_ℂ = 0
      rw [heq, sub_self]
    have hproj0 : K.starProjection (x - Vclm (Vclm.adjoint x)) = 0 := by
      have hmemP : K.starProjection (x - Vclm (Vclm.adjoint x)) ∈ K :=
        Submodule.starProjection_apply_mem K _
      have hinner0 : ⟪K.starProjection (x - Vclm (Vclm.adjoint x)),
          K.starProjection (x - Vclm (Vclm.adjoint x))⟫_ℂ = 0 := by
        rw [← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr hmemP]
        rw [Submodule.mem_orthogonal] at horth
        exact horth _ hmemP
      exact inner_self_eq_zero.mp hinner0
    have hsplit : x = Vclm (Vclm.adjoint x) + (x - Vclm (Vclm.adjoint x)) := by abel
    change Vclm (Vclm.adjoint x) = K.starProjection x
    conv_rhs => rw [hsplit]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem, hproj0, add_zero]
  let Hfam := Vclm.adjoint.comp (H.comp Vclm)
  have hHfam : IsSelfAdjoint Hfam := hH.adjoint_conj Vclm
  have hintertwine : H.comp Vclm = Vclm.comp Hfam := by
    ext v
    have hVv : Vclm v ∈ K := by rw [← hrange]; exact ⟨v, rfl⟩
    have hHVv : H (Vclm v) ∈ K := apply_mem_jointKrylovSubspace hVv
    have hproj := congrArg (fun T ↦ T (H (Vclm v))) hVV
    change H (Vclm v) = Vclm (Vclm.adjoint (H (Vclm v)))
    rw [show Vclm (Vclm.adjoint (H (Vclm v))) = K.starProjection (H (Vclm v)) from hproj,
      Submodule.starProjection_eq_self_iff.mpr hHVv]
  have hspec_sub : spectrum ℂ Hfam ⊆ spectrum ℂ H := by
    intro z hz
    by_contra hres
    rw [spectrum.mem_iff, not_not] at hres
    rcases hres with ⟨u, hu⟩
    let R : E →L[ℂ] E := ↑u⁻¹
    have hRu : R * (algebraMap ℂ (E →L[ℂ] E) z - H) = 1 := by rw [← hu]; simp [R]
    have huR : (algebraMap ℂ (E →L[ℂ] E) z - H) * R = 1 := by rw [← hu]; simp [R]
    have hI : Vclm.adjoint.comp Vclm = ContinuousLinearMap.id ℂ _ := by
      apply ContinuousLinearMap.ext
      intro v
      apply ext_inner_left ℂ
      intro u
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.adjoint_inner_right]
      exact V.inner_map_map u v
    have hsubR : (algebraMap ℂ (E →L[ℂ] E) z - H).comp Vclm =
        Vclm.comp (algebraMap ℂ _ z - Hfam) := by
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hintertwine]
    have hadj_inter : Vclm.adjoint.comp H = Hfam.comp Vclm.adjoint := by
      have h := congrArg ContinuousLinearMap.adjoint hintertwine
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        hH.adjoint_eq, hHfam.adjoint_eq] at h
      exact h
    have hsubL : Vclm.adjoint.comp (algebraMap ℂ (E →L[ℂ] E) z - H) =
        (algebraMap ℂ _ z - Hfam).comp Vclm.adjoint := by
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hadj_inter]
    let RJ := Vclm.adjoint.comp (R.comp Vclm)
    have hleft : RJ * (algebraMap ℂ _ z - Hfam) = 1 := by
      change (Vclm.adjoint.comp (R.comp Vclm)).comp (algebraMap ℂ _ z - Hfam) =
        ContinuousLinearMap.id ℂ _
      rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, ← hsubR,
        ← ContinuousLinearMap.comp_assoc R, show R.comp (algebraMap ℂ (E →L[ℂ] E) z - H) =
          ContinuousLinearMap.id ℂ E from hRu, ContinuousLinearMap.id_comp, hI]
    have hright : (algebraMap ℂ _ z - Hfam) * RJ = 1 := by
      change (algebraMap ℂ _ z - Hfam).comp (Vclm.adjoint.comp (R.comp Vclm)) =
        ContinuousLinearMap.id ℂ _
      rw [← ContinuousLinearMap.comp_assoc, ← hsubL, ContinuousLinearMap.comp_assoc Vclm.adjoint,
        ← ContinuousLinearMap.comp_assoc _ R,
        show (algebraMap ℂ (E →L[ℂ] E) z - H).comp R = ContinuousLinearMap.id ℂ E from huR,
        ContinuousLinearMap.id_comp, hI]
    exact hz ⟨⟨algebraMap ℂ _ z - Hfam, RJ, hright, hleft⟩, rfl⟩
  have hcfc : ∀ (f : ℂ → ℂ), ContinuousOn f (spectrum ℂ H) →
      (cfc f H).comp Vclm = Vclm.comp (cfc f Hfam) := by
    intro f hf
    let _ : IsStarNormal H := hH.isStarNormal
    let _ : IsStarNormal Hfam := hHfam.isStarNormal
    have hstar : Vclm.comp (star Hfam) = (star H).comp Vclm := by
      rw [hH.star_eq, hHfam.star_eq]; exact hintertwine.symm
    exact (ContinuousLinearMap.comp_cfc_eq_cfc_comp Vclm hintertwine.symm hstar f
      (hf.mono hspec_sub) hf hHfam.isStarNormal hH.isStarNormal).symm
  have hψ_mem : ∀ j : Fin r, Vclm (Vclm.adjoint (ψ j)) = ψ j := by
    intro j
    have hmem : ψ j ∈ K := Submodule.mem_iSup_of_mem j
      (krylovSpan_le_krylovClosure H (ψ j) (krylovSubspace_le_krylovSpan H (ψ j) 1
        (by simpa using aeval_apply_mem_krylovSubspace H (ψ j) (p := 1) (d := 0) (by simp))))
    have hproj := congrArg (fun T ↦ T (ψ j)) hVV
    exact (show Vclm (Vclm.adjoint (ψ j)) = K.starProjection (ψ j) from hproj).trans
      (Submodule.starProjection_eq_self_iff.mpr hmem)
  refine ⟨V, hrange, hHfam, ?_, ?_⟩
  · intro t j
    rw [timeEvolution_eq_cfc hH, timeEvolution_eq_cfc hHfam]
    have hcont : ContinuousOn (fun z : ℂ ↦ Complex.exp ((-Complex.I * (t : ℂ)) * z))
        (spectrum ℂ H) :=
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have h := congrArg (fun T ↦ T (Vclm.adjoint (ψ j))) (hcfc _ hcont)
    simpa [Vclm, hψ_mem j] using h
  · intro f hf j
    have h := congrArg (fun T ↦ T (Vclm.adjoint (ψ j))) (hcfc f hf)
    simpa [Vclm, hψ_mem j] using h

/-- Finite-dimensional upper bound for the family query complexity (`main.tex:632` repaired):
when `jointKrylovSubspace H ψ` has finite dimension `mFam`, `Q_opt^fam(f, 0) ≤ mFam - 1`
(in fact `≤ |spec(H|_{𝒦_fam})| - 1`). -/
theorem familyQueryComplexity_zero_le_finrank_sub_one {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {r : ℕ} (ψ : Fin r → E) [FiniteDimensional ℂ (jointKrylovSubspace H ψ)]
    (f : BoundedBorelFunction ℝ) :
    familyQueryComplexity H hH ψ f 0 ≤
      ((Module.finrank ℂ (jointKrylovSubspace H ψ) - 1 : ℕ) : ℕ∞) := by
  set mFam := Module.finrank ℂ (jointKrylovSubspace H ψ)
  obtain ⟨V, hrange, hHfam, -, hcfc⟩ := exists_jointKrylovCompression hH ψ
  set Vclm := V.toContinuousLinearMap
  set Hfam := Vclm.adjoint.comp (H.comp Vclm)
  -- Represent `Hfam` by its Hermitian matrix `Mfam : Matrix (Fin mFam) (Fin mFam) ℂ`.
  let Mfam : Matrix (Fin mFam) (Fin mFam) ℂ :=
    Matrix.of fun i j ↦ ⟪stdBasisVec mFam i, Hfam (stdBasisVec mFam j)⟫_ℂ
  have hMfam : Mfam.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.ext_iff]
    intro i j
    simp only [Matrix.conjTranspose_apply, Mfam, Matrix.of_apply, Complex.star_def]
    rw [inner_conj_symm]
    exact hHfam.isSymmetric _ _
  -- Interpolate `f` on the `≤ mFam` distinct eigenvalues of `Mfam` by a polynomial of degree `≤
  -- mFam - 1`.
  let eigs : Finset ℝ := Finset.univ.image hMfam.eigenvalues
  have heigs_card : eigs.card ≤ mFam :=
    (Finset.card_image_le).trans (by simp)
  let p : ℂ[X] := Lagrange.interpolate eigs (fun x : ℝ ↦ (x : ℂ)) (fun x : ℝ ↦ f x)
  have hp_deg : p.natDegree ≤ mFam - 1 := by
    have hlt := Lagrange.degree_interpolate_lt (r := fun x : ℝ ↦ f x)
      (v := fun x : ℝ ↦ (x : ℂ)) (s := eigs) (Complex.ofReal_injective.injOn)
    by_cases hp0 : p = 0
    · rw [hp0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · rw [Polynomial.degree_eq_natDegree hp0] at hlt
      have hnat : p.natDegree < eigs.card := Nat.cast_lt.mp hlt
      omega
  -- Show `p` agrees with `f` on `spectrum ℝ Hfam`, hence `(f(H) - p(H)) (ψ j) = 0` for all `j`.
  have hspec_Hfam : spectrum ℝ Hfam = (eigs : Set ℝ) := by
    have hM_eq : (Hfam : EuclideanSpace ℂ (Fin mFam) →ₗ[ℂ] EuclideanSpace ℂ (Fin mFam)) =
        Matrix.toEuclideanLin Mfam := by
      ext v i
      have hv : v = ∑ j : Fin mFam, v j • stdBasisVec mFam j := by
        ext k; simp [stdBasisVec_apply]
      have hcoord : Hfam v i = ⟪stdBasisVec mFam i, Hfam v⟫_ℂ :=
        (inner_stdBasisVec_left mFam i (Hfam v)).symm
      change Hfam v i = (Matrix.toEuclideanLin Mfam v) i
      conv_lhs => rw [hcoord, hv]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Mfam, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have h1 : spectrum ℝ Hfam = spectrum ℝ Mfam := by
      have hspecC : spectrum ℂ Hfam = spectrum ℂ Mfam := by
        have h2 : spectrum ℂ Hfam = spectrum ℂ (Hfam : EuclideanSpace ℂ (Fin mFam) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin mFam)) := by
          ext z
          simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
          constructor <;> intro h hu
          · exact h (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr hu)
          · exact h (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp hu)
        rw [h2, hM_eq]
        exact Matrix.spectrum_toLpLin (𝕜 := ℂ) (A := Mfam) 2
      ext x
      have hH_iff : x ∈ spectrum ℝ Hfam ↔ (x : ℂ) ∈ spectrum ℂ Hfam := by
        simp [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      have hM_iff : x ∈ spectrum ℝ Mfam ↔ (x : ℂ) ∈ spectrum ℂ Mfam := by
        simp [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      rw [hH_iff, hM_iff, hspecC]
    rw [h1, hMfam.spectrum_real_eq_range_eigenvalues]
    ext x; simp [eigs]
  refine csInf_le (OrderBot.bddBelow _) ⟨mFam - 1, rfl, p, hp_deg, ?_⟩
  have hzero : ∀ j : Fin r, ‖(borelOp H hH f - Polynomial.aeval H p) (ψ j)‖ ^ 2 = 0 := by
    intro j
    -- `spectralMeasure H hH (ψ j) = spectralMeasure Hfam hHfam (Vclm.adjoint (ψ j))`!
    have hψ_eq : Vclm (Vclm.adjoint (ψ j)) = ψ j := by
      have hmem : ψ j ∈ jointKrylovSubspace H ψ := Submodule.mem_iSup_of_mem j
        (krylovSpan_le_krylovClosure H (ψ j) (krylovSubspace_le_krylovSpan H (ψ j) 1
          (by simpa using aeval_apply_mem_krylovSubspace H (ψ j) (p := 1) (d := 0) (by simp))))
      rw [← hrange] at hmem
      rcases hmem with ⟨v, hv⟩
      change Vclm v = ψ j at hv
      have hVadjV : Vclm.adjoint (Vclm v) = v := by
        apply ext_inner_left ℂ; intro u
        rw [ContinuousLinearMap.adjoint_inner_right]; exact V.inner_map_map u v
      rw [← hv, hVadjV]
    have hμ_eq : spectralMeasure H hH (ψ j) = spectralMeasure Hfam hHfam (Vclm.adjoint (ψ j)) := by
      symm
      refine eq_spectralMeasure_of_moments H hH (ψ j)
        (spectralMeasure Hfam hHfam (Vclm.adjoint (ψ j))) ?_ ?_
      · -- `spectrum ℝ Hfam ⊆ spectrum ℝ H`
        have hsub : spectrum ℝ Hfam ⊆ spectrum ℝ H := by
          intro x hx
          by_contra hxH
          have hmem_eigs : x ∈ eigs := by rwa [← Finset.mem_coe, ← hspec_Hfam]
          rcases Finset.mem_image.mp hmem_eigs with ⟨i, -, rfl⟩
          let w := hMfam.eigenvectorBasis i
          have hHw : Hfam w = (hMfam.eigenvalues i : ℂ) • w := by
            ext k
            have hcoord : Hfam w k = ⟪stdBasisVec mFam k, Hfam w⟫_ℂ :=
              (inner_stdBasisVec_left mFam k (Hfam w)).symm
            have hw_sum : w = ∑ l : Fin mFam, w l • stdBasisVec mFam l := by
              ext l'; simp [stdBasisVec_apply]
            have hmul := congrFun (hMfam.mulVec_eigenvectorBasis i) k
            conv_lhs => rw [hcoord, hw_sum]
            simp only [map_sum, map_smul, inner_sum, inner_smul_right]
            have : ∑ l : Fin mFam, w l * ⟪stdBasisVec mFam k, Hfam (stdBasisVec mFam l)⟫_ℂ =
                (Mfam *ᵥ ⇑w) k := by
              simp only [Matrix.mulVec, dotProduct, Mfam, Matrix.of_apply]
              exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
            rw [this, hmul]
            simp [w, Complex.real_smul]
          have hHVw : H (Vclm w) = (hMfam.eigenvalues i : ℂ) • (Vclm w) := by
            have h1 : H (Vclm w) = Vclm (Hfam w) := by
              have hVw_range : Vclm w ∈ LinearMap.range
                  (Vclm : EuclideanSpace ℂ (Fin mFam) →ₗ[ℂ] E) := ⟨w, rfl⟩
              have hVw_mem : Vclm w ∈ jointKrylovSubspace H ψ :=
                Eq.mp (congrArg (fun S : Submodule ℂ E ↦ Vclm w ∈ S) hrange) hVw_range
              have hHVw_mem : H (Vclm w) ∈ LinearMap.range
                  (Vclm : EuclideanSpace ℂ (Fin mFam) →ₗ[ℂ] E) :=
                Eq.mp (congrArg (fun S : Submodule ℂ E ↦ H (Vclm w) ∈ S) hrange.symm)
                  (apply_mem_jointKrylovSubspace hVw_mem)
              rcases hHVw_mem with ⟨u, hu⟩
              change Vclm u = H (Vclm w) at hu
              have hVadjV : Vclm.adjoint (Vclm u) = u := by
                apply ext_inner_left ℂ; intro y
                rw [ContinuousLinearMap.adjoint_inner_right]; exact V.inner_map_map y u
              change H (Vclm w) = Vclm (Vclm.adjoint (H (Vclm w)))
              rw [← hu, hVadjV]
            rw [h1, hHw, map_smul]
          have hVw_ne : Vclm w ≠ 0 := by
            intro h0
            have hnorm : ‖w‖ = 0 := by
              rw [← V.norm_map w]
              simpa [Vclm] using congrArg norm h0
            have hw1 : ‖w‖ = 1 := hMfam.eigenvectorBasis.orthonormal.1 i
            linarith
          have hunit : IsUnit (algebraMap ℝ (E →L[ℂ] E) (hMfam.eigenvalues i) - H) := by
            simpa [spectrum.mem_iff] using hxH
          rcases hunit with ⟨u, hu⟩
          have hzero' : (algebraMap ℝ (E →L[ℂ] E) (hMfam.eigenvalues i) - H) (Vclm w) = 0 := by
            simp [Algebra.algebraMap_eq_smul_one, hHVw]
          have h1 : Vclm w = 0 := by
            have := congrArg (fun T : E →L[ℂ] E ↦ (↑u⁻¹ : E →L[ℂ] E) (T (Vclm w))) hu
            rw [hzero', map_zero, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] at this
            exact this
          exact hVw_ne h1
        exact measure_mono_null (Set.compl_subset_compl.mpr hsub)
          (spectralMeasure_compl_spectrum Hfam hHfam _)
      · intro k
        rw [← moment_eq_integral Hfam hHfam _ k, moment_eq_inner, moment_eq_inner]
        have hcont : ContinuousOn (fun z : ℂ ↦ z ^ k) (spectrum ℂ H) :=
          (continuous_pow k).continuousOn
        have h1 := hcfc (fun z : ℂ ↦ z ^ k) hcont j
        let _ : IsStarNormal H := hH.isStarNormal
        let _ : IsStarNormal Hfam := hHfam.isStarNormal
        rw [cfc_pow_id (R := ℂ) H k, cfc_pow_id (R := ℂ) Hfam k] at h1
        have hinner_eq := congrArg
          (fun u ↦ ⟪u, V ((Hfam ^ k) (Vclm.adjoint (ψ j)))⟫_ℂ) hψ_eq.symm
        rw [h1, hinner_eq]
        exact (V.inner_map_map _ _).symm
    rw [norm_sq_borelOp_sub_aeval H hH f p (ψ j), hμ_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_mem_spectrum_spectralMeasure Hfam hHfam (Vclm.adjoint (ψ j))] with x hx
    have hxe : x ∈ eigs := by rwa [← Finset.mem_coe, ← hspec_Hfam]
    have hp_eq : p.eval (x : ℂ) = f x :=
      Lagrange.eval_interpolate_at_node _ (Complex.ofReal_injective.injOn) hxe
    simp [hp_eq]
  simp only [hzero, Finset.sum_const_zero, mul_zero]
  norm_num

/-- Counterexample to literal `Q_opt^fam = m_fam - 1` (`main.tex:632`) when `H|_{𝒦_fam}` has
degenerate eigenvalues: on `ℂ^2` with `H = I_2` and `𝒮 = {|e₀⟩, |e₁⟩}`, we have `m_fam = 2`,
yet `Q_opt^fam(f, 0) = 0 < 1 = m_fam - 1` for EVERY bounded Borel function `f`. -/
theorem family_query_degenerate_counterexample :
    ∃ (H : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (hH : IsSelfAdjoint H) (ψ : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      (∀ j, ‖ψ j‖ = 1) ∧
      Module.finrank ℂ (jointKrylovSubspace H ψ) = 2 ∧
      ∀ f : BoundedBorelFunction ℝ,
        familyQueryComplexity H hH ψ f 0 = 0 ∧
        familyQueryComplexity H hH ψ f 0 <
          ((Module.finrank ℂ (jointKrylovSubspace H ψ) - 1 : ℕ) : ℕ∞) := by
  let H : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := ContinuousLinearMap.id ℂ _
  have hH : IsSelfAdjoint H := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    exact ContinuousLinearMap.adjoint_id
  let ψ : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun j ↦ stdBasisVec 2 j
  have hψ : ∀ j, ‖ψ j‖ = 1 := fun j ↦ norm_stdBasisVec 2 j
  have htop : jointKrylovSubspace H ψ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • ψ 0 + x 1 • ψ 1 := by
      ext k; fin_cases k <;> simp [ψ, stdBasisVec_apply]
    rw [hx]
    have h0 : ψ 0 ∈ jointKrylovSubspace H ψ :=
      Submodule.mem_iSup_of_mem 0 (krylovSpan_le_krylovClosure H (ψ 0)
        (krylovSubspace_le_krylovSpan H (ψ 0) 1
          (by simpa using aeval_apply_mem_krylovSubspace H (ψ 0) (p := 1) (d := 0) (by simp))))
    have h1 : ψ 1 ∈ jointKrylovSubspace H ψ :=
      Submodule.mem_iSup_of_mem 1 (krylovSpan_le_krylovClosure H (ψ 1)
        (krylovSubspace_le_krylovSpan H (ψ 1) 1
          (by simpa using aeval_apply_mem_krylovSubspace H (ψ 1) (p := 1) (d := 0) (by simp))))
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  have hdim : Module.finrank ℂ (jointKrylovSubspace H ψ) = 2 := by
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  refine ⟨H, hH, ψ, hψ, hdim, fun f ↦ ?_⟩
  have hspec : spectrum ℝ H ⊆ {1} := by
    intro r hr
    by_contra hr1
    rw [Set.mem_singleton_iff] at hr1
    rw [spectrum.mem_iff] at hr
    apply hr
    have heq : algebraMap ℝ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) r - H =
        ((r : ℂ) - 1) • ContinuousLinearMap.id ℂ _ := by
      ext v i
      simp [H, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
      ring
    rw [heq]
    have hne : (r : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h ↦ hr1 (Complex.ofReal_injective (by simpa using h))
    exact ⟨⟨((r : ℂ) - 1) • ContinuousLinearMap.id ℂ _,
      ((r : ℂ) - 1)⁻¹ • ContinuousLinearMap.id ℂ _,
      by apply ContinuousLinearMap.ext; intro v; simp [mul_apply_eq_comp, smul_smul,
           inv_mul_cancel₀ hne],
      by apply ContinuousLinearMap.ext; intro v; simp [mul_apply_eq_comp, smul_smul,
           mul_inv_cancel₀ hne]⟩, rfl⟩
  have hQ0 : familyQueryComplexity H hH ψ f 0 = 0 := by
    apply le_antisymm _ bot_le
    refine csInf_le (OrderBot.bddBelow _) ⟨0, rfl, Polynomial.C (f 1), by simp, ?_⟩
    have hzero : ∀ j : Fin 2, ‖(borelOp H hH f -
      Polynomial.aeval H (Polynomial.C (f 1))) (ψ j)‖ ^ 2 = 0 := by
      intro j
      rw [norm_sq_borelOp_sub_aeval H hH f _ (ψ j)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_mem_spectrum_spectralMeasure H hH (ψ j)] with x hx
      have hx1 : x = 1 := Set.mem_singleton_iff.mp (hspec hx)
      simp [hx1]
    simp only [hzero, Finset.sum_const_zero, mul_zero]
    norm_num
  refine ⟨hQ0, ?_⟩
  rw [hQ0, hdim]
  norm_num

end FamilyOfInitialStates

section NonVacuityWitnesses

/-- Non-vacuity witness (finite-dimensional genuine compression):
on `ℂ^3` with `H = diag(1, 2, 4)` and `|ψ₀⟩ = (|0⟩ + |1⟩) / √2`, `H` is self-adjoint,
`‖ψ₀‖ = 1`, `krylovDim H ψ₀ = 2 < 3`, and `lanczosB H ψ₀ 1 = 1 / 2 > 0`. -/
theorem nonvacuous_finite_krylov_witness :
    ∃ (H : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
      (ψ₀ : EuclideanSpace ℂ (Fin 3)),
      IsSelfAdjoint H ∧ ‖ψ₀‖ = 1 ∧ krylovDim H ψ₀ = 2 ∧ 0 < lanczosB H ψ₀ 1 := by
  let Hmat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 2, 4]
  let H : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (Matrix.toEuclideanLin Hmat).toContinuousLinearMap
  have hH : IsSelfAdjoint H := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    change (Matrix.toEuclideanLin Hmat).IsSymmetric
    rw [Matrix.isSymmetric_toEuclideanLin_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Hmat]
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc_sq : c ^ 2 = (2 : ℝ)⁻¹ := by
    dsimp [c]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let ψ₀ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![(c : ℂ), (c : ℂ), 0]
  have hψ : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [ψ₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, norm_zero, zero_pow two_ne_zero, add_zero]
      linarith [hc_sq]
    nlinarith [norm_nonneg ψ₀]
  have hH_apply : ∀ v : EuclideanSpace ℂ (Fin 3), H v = WithLp.toLp 2 (Hmat *ᵥ v.ofLp) := fun v ↦
    Matrix.toLpLin_apply 2 2 Hmat v
  have hHψ₀ : H ψ₀ = WithLp.toLp 2 ![(c : ℂ), (2 * c : ℂ), 0] := by
    rw [hH_apply]
    ext i; fin_cases i <;> simp [Hmat, ψ₀, Matrix.mulVec_diagonal]
  have ha₀ : lanczosA H ψ₀ 0 = 3 / 2 := by
    rw [lanczosA_eq_re_inner, krylovVec_zero, hHψ₀, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [ψ₀, dotProduct, Fin.sum_univ_three, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Complex.star_def, Complex.conj_ofReal, zero_mul, add_zero, RCLike.re_to_complex]
    have : ((c : ℂ) * (c : ℂ) + (2 * (c : ℂ)) * (c : ℂ)).re = 3 * c ^ 2 := by
      simp; ring
    rw [this]; linarith [hc_sq]
  have hres₀ : lanczosResidual H ψ₀ 0 = WithLp.toLp 2 ![(-(c / 2) : ℂ), ((c / 2) : ℂ), 0] := by
    rw [lanczosResidual_eq, krylovVec_zero, lanczosPrev_zero, lanczosB_zero, ha₀, hHψ₀]
    ext i; fin_cases i <;> simp [ψ₀] <;> ring
  have hb₁ : lanczosB H ψ₀ 1 = 1 / 2 := by
    rw [lanczosB_succ, hres₀]
    have hsq : ‖(WithLp.toLp 2 ![(-(c / 2) : ℂ), ((c / 2) : ℂ),
      0] : EuclideanSpace ℂ (Fin 3))‖ ^ 2 =
        (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_neg, norm_div,
        Complex.norm_real, Real.norm_eq_abs, norm_ofNat, norm_zero, zero_pow two_ne_zero,
        add_zero]
      have : (|c| / 2) ^ 2 = c ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
      linarith [this, hc_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(-(c / 2) : ℂ), ((c / 2) : ℂ), 0] :
      EuclideanSpace ℂ (Fin 3))]
  have hK₁ : krylovVec H ψ₀ 1 = WithLp.toLp 2 ![(-c : ℂ), (c : ℂ), 0] := by
    rw [krylovVec_succ, hb₁, hres₀]
    have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    ext i; fin_cases i <;> simp <;> ring
  have hHK₁ : H (krylovVec H ψ₀ 1) = WithLp.toLp 2 ![(-c : ℂ), (2 * c : ℂ), 0] := by
    rw [hK₁, hH_apply]
    ext i; fin_cases i <;> simp [Hmat, Matrix.mulVec_diagonal]
  have ha₁ : lanczosA H ψ₀ 1 = 3 / 2 := by
    rw [lanczosA_eq_re_inner, hHK₁, hK₁, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Complex.star_def, Complex.conj_ofReal, map_neg, zero_mul, add_zero, RCLike.re_to_complex]
    have : ((-(c : ℂ)) * (-(c : ℂ)) + (2 * (c : ℂ)) * (c : ℂ)).re = 3 * c ^ 2 := by
      simp; ring
    rw [this]; linarith [hc_sq]
  have hres₁ : lanczosResidual H ψ₀ 1 = 0 := by
    rw [lanczosResidual_eq, hHK₁, hK₁, ha₁, hb₁, lanczosPrev_succ, krylovVec_zero]
    ext i; fin_cases i <;> simp [ψ₀] <;> ring
  have hK₂ : krylovVec H ψ₀ 2 = 0 := by
    rw [krylovVec_succ_eq_zero_iff, lanczosB_succ, hres₁, norm_zero]
  have hm : krylovDim H ψ₀ = 2 := by
    exact (krylovDim_eq_nat_iff H ψ₀ 2).mpr ⟨fun k hk ↦ by
      interval_cases k
      · intro h0
        have h0' : ‖ψ₀‖ = 0 := by simpa [krylovVec_zero] using congrArg norm h0
        linarith
      · intro h1
        have h1' : krylovVec H ψ₀ (0 + 1) = 0 := h1
        rw [krylovVec_succ_eq_zero_iff, hb₁] at h1'
        norm_num at h1', hK₂⟩
  exact ⟨H, ψ₀, hH, hψ, hm, by rw [hb₁]; norm_num⟩

/-- Non-vacuity witness (genuine infinite-dimensional Krylov space):
on the complex Hilbert space `ℓ²(ℕ, ℂ) = lp (fun _ : ℕ ↦ ℂ) 2`, the diagonal bounded self-adjoint
Hamiltonian `(H x) n = (1 / (n + 1)) * x n` and normalized state `ψ₀` with `ψ₀ n = c / (n + 1)`
(`ψ₀ n ≠ 0` for all `n`) satisfy `IsSelfAdjoint H`, `‖ψ₀‖ = 1`, and `krylovDim H ψ₀ = ⊤`. -/
theorem nonvacuous_infinite_krylov_witness :
    ∃ (H : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2),
      IsSelfAdjoint H ∧ ‖ψ₀‖ = 1 ∧ krylovDim H ψ₀ = ⊤ := by
  let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hlam_pos : ∀ n : ℕ, 0 < lam n := fun n ↦ inv_pos.mpr (by positivity)
  have hlam_le : ∀ n : ℕ, lam n ≤ 1 :=
    fun n ↦ inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  -- Construct `H : ℓ² →L[ℂ] ℓ²` multiplying coordinate `n` by `lam n`.
  have hmemH : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      Memℓp (fun n : ℕ ↦ (lam n : ℂ) * x n) 2 := by
    intro x
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.property
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hx
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hlam_pos n).le]
    have h1 : lam n * ‖x n‖ ≤ 1 * ‖x n‖ := mul_le_mul_of_nonneg_right (hlam_le n) (norm_nonneg _)
    nlinarith [norm_nonneg (x n), mul_nonneg (hlam_pos n).le (norm_nonneg (x n))]
  let Hlin : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ (lam n : ℂ) * x n, hmemH x⟩
      map_add' := fun x y ↦ by ext n; exact mul_add _ _ _
      map_smul' := fun c x ↦ by ext n; simp; ring }
  let H : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    Hlin.mkContinuous 1 fun x ↦ by
      rw [one_mul]
      have hsq : ‖Hlin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have h1 := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (Hlin x)
        have h2 := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
        rw [← h1.tsum_eq, ← h2.tsum_eq]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) h1.summable h2.summable
        change ‖(lam n : ℂ) * x n‖ ^ 2 ≤ ‖x n‖ ^ 2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos n).le, mul_pow]
        have hlam_sq : lam n ^ 2 ≤ 1 := by nlinarith [hlam_pos n, hlam_le n]
        nlinarith [sq_nonneg ‖x n‖]
      nlinarith [norm_nonneg (Hlin x), norm_nonneg x]
  have hH : IsSelfAdjoint H := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change ⟪(lam n : ℂ) * x n, y n⟫_ℂ = ⟪x n, (lam n : ℂ) * y n⟫_ℂ
    simp [RCLike.inner_apply, Complex.conj_ofReal]
    ring
  -- Construct `v₀ ∈ ℓ²` with `v₀ n = (n + 1)⁻¹`, normalize to `ψ₀`.
  have hv₀_mem : Memℓp (fun n : ℕ ↦ (lam n : ℂ)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real,
      Real.norm_of_nonneg (hlam_pos _).le]
    have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      hsum.comp_injective (fun _ _ h ↦ Nat.succ.inj h)
    refine hshift.congr fun n ↦ ?_
    simp [lam]
  let v₀ : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ (lam n : ℂ), hv₀_mem⟩
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h0
    simp [v₀, lam] at h
  let ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2 := (((‖v₀‖⁻¹ : ℝ) : ℂ)) • v₀
  have hψ : ‖ψ₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have hψ_ne_coord : ∀ n : ℕ, ψ₀ n ≠ 0 := fun n ↦ by
    change ((‖v₀‖⁻¹ : ℝ) : ℂ) * (lam n : ℂ) ≠ 0
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv₀_ne)))
      (Complex.ofReal_ne_zero.mpr (hlam_pos n).ne')
  -- Action of any polynomial `p : ℂ[X]` on `ψ₀` is coordinatewise `p(lam n) * ψ₀ n`.
  have hpoly_coord : ∀ (p : ℂ[X]) (n : ℕ), (Polynomial.aeval H p ψ₀) n =
    p.eval (lam n : ℂ) * ψ₀ n := by
    intro p n
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, FunLike.coe_add, Pi.add_apply, lp.coeFn_add,
        Polynomial.eval_add, add_mul, hp, hq]
    | monomial k c =>
      have hpow : ∀ m : ℕ, ((H ^ m) ψ₀) n = (lam n : ℂ) ^ m * ψ₀ n := by
        intro m
        induction m with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ', mul_apply_eq_comp]
          change (lam n : ℂ) * ((H ^ r) ψ₀) n = _
          rw [ihr, pow_succ']; ring
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, FunLike.coe_smul, Pi.smul_apply, lp.coeFn_smul, smul_eq_mul,
        Polynomial.eval_monomial, hpow, mul_assoc]
  -- Prove `krylovDim H ψ₀ = ⊤`: if finite `m`, then `Q_m(H) ψ₀ = 0` gives infinitely many roots!
  have hdim_top : krylovDim H ψ₀ = ⊤ := by
    by_contra hne_top
    set m := (krylovDim H ψ₀).toNat
    have hm : krylovDim H ψ₀ = m := (ENat.natCast_toNat hne_top).symm
    have hm_pos : 0 < m := by
      have hpos := krylovDim_pos H hψ
      rw [hm] at hpos
      exact Nat.cast_pos.mp hpos
    have hm1_ne : krylovVec H ψ₀ (m - 1) ≠ 0 :=
      (lt_krylovDim_iff H ψ₀ (m - 1)).mp (hm ▸ Nat.cast_lt.mpr (Nat.sub_lt hm_pos zero_lt_one))
    obtain ⟨hQ_deg, hQ_lc⟩ := favardResidualPoly_degree_and_leadingCoeff H ψ₀ hm1_ne
    have hQ_ne : (favardResidualPoly H ψ₀ (m - 1)).map (algebraMap ℝ ℂ) ≠ 0 := by
      intro h0
      have h0' : favardResidualPoly H ψ₀ (m - 1) = 0 :=
        Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h0)
      rw [h0', Polynomial.leadingCoeff_zero] at hQ_lc
      exact lt_irrefl 0 hQ_lc
    have hres0 : lanczosResidual H ψ₀ (m - 1) = 0 := by
      have hKm0 : krylovVec H ψ₀ m = 0 := ((krylovDim_eq_nat_iff H ψ₀ m).mp hm).2
      have hbm0 : lanczosB H ψ₀ m = 0 := lanczosB_eq_zero_of_krylovVec_eq_zero H ψ₀ hKm0
      have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      exact norm_eq_zero.mp (by rw [← lanczosB_succ, hm_eq, hbm0])
    let QC := (favardResidualPoly H ψ₀ (m - 1)).map (algebraMap ℝ ℂ)
    have hroot : ∀ n : ℕ, QC.eval (lam n : ℂ) = 0 := by
      intro n
      have h0 : (Polynomial.aeval H QC ψ₀) n = 0 := by
        rw [aeval_favardResidualPoly_apply, hres0]; rfl
      rw [hpoly_coord QC n] at h0
      exact (mul_eq_zero.mp h0).resolve_right (hψ_ne_coord n)
    have hlam_inj : Function.Injective (fun n : ℕ ↦ (lam n : ℂ)) := by
      intro i j hij
      have h1 : lam i = lam j := Complex.ofReal_injective hij
      have h2 : (i : ℝ) + 1 = (j : ℝ) + 1 := inv_injective h1
      exact Nat.cast_injective (R := ℝ) (add_right_cancel h2)
    have hsub : (Finset.range (QC.natDegree +
      1)).image (fun n : ℕ ↦ (lam n : ℂ)) ⊆ QC.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨n, -, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      exact hroot n
    have hcard : QC.natDegree + 1 ≤ QC.roots.card := by
      calc QC.natDegree + 1
          = ((Finset.range (QC.natDegree + 1)).image (fun n : ℕ ↦ (lam n : ℂ))).card := by
              rw [Finset.card_image_of_injective _ hlam_inj, Finset.card_range]
        _ ≤ QC.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ QC.roots.card := Multiset.toFinset_card_le _
    linarith [Polynomial.card_roots' QC]
  exact ⟨H, ψ₀, hH, hψ, hdim_top⟩

end NonVacuityWitnesses

end Papers.arxiv_2510_11786
