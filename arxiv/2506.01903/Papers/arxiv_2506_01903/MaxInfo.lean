module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han-Hsuan Lin, Ronald de Wolf, "Getting
   almost all the bits from a quantum random access code", arXiv:2506.01903,
   https://arxiv.org/abs/2506.01903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2506_01903.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefKernel
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2506_01903.PGM

/-!
# Max-Information, CPTP Monotonicity, and Max Channel Capacity

This module formalizes Facts 1–2 and Remark 1 from Section 2.2 (`main.tex:322-443`) of Han-Hsuan
Lin and Ronald de Wolf, *Getting almost all the bits from a quantum random access code*
(`arXiv:2506.01903`).

## Main definitions

* `Papers.arxiv_2506_01903.povmMeasurementCPTP`: the quantum-to-classical CPTP channel
  `M ↦ diag_y(Tr(Q_y M))` induced by a POVM `Q`.

## Main results

* `Papers.arxiv_2506_01903.cqState_le_one_kronecker_right`,
  `Papers.arxiv_2506_01903.cqState_le_left_kronecker_one`: Fact 1
  (`\label{rhoablessthanrhoaidentity}`, `main.tex:343-363`).
* `Papers.arxiv_2506_01903.exists_densityMatrix_maxInfo_eq`,
  `Papers.arxiv_2506_01903.maxInfo_eq_sInf_maxRelEntropyReal`: attainment of `I_max` and exact
  equivalence with `inf_{σ_B} D_max(ρ_{AB} ‖ ρ_A ⊗ σ_B)` (`main.tex:331-338`).
* `Papers.arxiv_2506_01903.maxInfo_cptp_le`,
  `Papers.arxiv_2506_01903.maxInfo_cqState_le_logb_card`,
  `maxChannelCapacity_povm_qubits_le`: Fact 2 (Monotonicity, `main.tex:365-375`) and its
  application to `m`-qubit POVM channels
  (`main.tex:738-741`).
* `Papers.arxiv_2506_01903.maxInfo_channelCQState_eq_of_support_eq`,
  `Papers.arxiv_2506_01903.maxChannelCapacity_eq_uniform`,
  `Papers.arxiv_2506_01903.exists_refDist_maxChannelCapacity`: Remark 1
  (`\label{rmk:cmax}`, `main.tex:441-443`) and classical attainment of `C_max(E)`.
-/

public section

namespace Papers.arxiv_2506_01903

open Matrix Finset
open Cslib.Quantum
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Fact 1 (`\label{rhoablessthanrhoaidentity}`, `main.tex:343-363`) -/

section FactOne

private theorem posSemidef_single_one {X : Type*} [DecidableEq X] (x : X) :
    (Matrix.single x x (1 : ℂ)).PosSemidef := by
  have hdiag : Matrix.single x x (1 : ℂ) =
      Matrix.diagonal (fun y : X ↦ if y = x then (1 : ℂ) else 0) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hax : a = x <;> simp [Matrix.single_apply, hax, eq_comm]
    · simp only [Matrix.single_apply, Matrix.diagonal_apply_ne _ hab]
      split_ifs with h1
      · exact False.elim (hab (h1.1.symm.trans h1.2))
      · rfl
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro y
  split_ifs <;> simp

private theorem posSemidef_one_sub_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : (1 - ρ).PosSemidef := by
  have hH := hρ.posSemidef.isHermitian
  have hle1 (i : ι) : hH.eigenvalues i ≤ 1 := by
    have hsum : ∑ j, hH.eigenvalues j = 1 := by
      have ht := hH.trace_eq_sum_eigenvalues
      rw [hρ.trace_eq_one] at ht
      have hre := congrArg Complex.re ht
      simpa using hre.symm
    calc
      hH.eigenvalues i ≤ ∑ j, hH.eigenvalues j :=
        Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
      _ = 1 := hsum
  have hspec : (1 : Matrix ι ι ℂ) - ρ = cfc (fun t : ℝ ↦ 1 - t) ρ := by
    have h1 : (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ ↦ (1 : ℝ)) ρ :=
      (cfc_const (R := ℝ) (1 : ℝ) ρ (ha := hH.isSelfAdjoint)).symm
    have hid : ρ = cfc (fun t : ℝ ↦ t) ρ :=
      (cfc_id' ℝ ρ (ha := hH.isSelfAdjoint)).symm
    conv_lhs => arg 1; rw [h1]
    conv_lhs => arg 2; rw [hid]
    rw [← cfc_sub (R := ℝ) (a := ρ)
      (hf := ρ.finite_real_spectrum.continuousOn _)
      (hg := ρ.finite_real_spectrum.continuousOn _)]
  rw [hspec]
  refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun t ht ↦ ?_)
  rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hH] at ht
  obtain ⟨i, rfl⟩ := ht
  linarith [hle1 i]

/-- **Fact 1a** (`\label{rhoablessthanrhoaidentity}`, `main.tex:343-355`): for any classical-quantum
state `ρ_{XA}`, `ρ_{XA} ≤ I_X ⊗ ρ_A`. -/
theorem cqState_le_one_kronecker_right {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    cqState p ρ ≤ (1 : Matrix X X ℂ) ⊗ₖ partialTraceLeft (cqState p ρ) := by
  rw [Matrix.le_iff, partialTraceLeft_cqState]
  have h1 : (1 : Matrix X X ℂ) ⊗ₖ ensembleAvg p ρ =
      ∑ x : X, Matrix.single x x (1 : ℂ) ⊗ₖ ensembleAvg p ρ := by
    ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩
    rw [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      rw [Matrix.one_apply_eq, one_mul, Finset.sum_eq_single x₁]
      · simp
      · intro x _ hne; simp [hne]
      · simp
    · rw [Matrix.one_apply_ne hx, zero_mul]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply]
      split_ifs with h
      · exact False.elim (hx (h.1.symm.trans h.2))
      · simp
  have hdiff :
      (1 : Matrix X X ℂ) ⊗ₖ ensembleAvg p ρ - cqState p ρ =
        ∑ x : X, Matrix.single x x (1 : ℂ) ⊗ₖ (ensembleAvg p ρ - (p x).toReal • ρ x) := by
    rw [h1, cqState_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩
    simp [Matrix.kroneckerMap_apply, Complex.real_smul, mul_sub]
    ring
  rw [hdiff]
  refine Matrix.posSemidef_sum Finset.univ fun x _ ↦ ?_
  refine (posSemidef_single_one x).kronecker ?_
  have hsub : ensembleAvg p ρ - (p x).toReal • ρ x =
      ∑ y ∈ Finset.univ.erase x, (p y).toReal • ρ y := by
    have := Finset.add_sum_erase Finset.univ (fun y ↦ (p y).toReal • ρ y) (Finset.mem_univ x)
    exact (eq_sub_of_add_eq' this).symm
  rw [hsub]
  exact Matrix.posSemidef_sum _ fun y _ ↦ (hρ y).posSemidef.smul ENNReal.toReal_nonneg

/-- **Fact 1b** (`\label{rhoablessthanrhoaidentity}`, `main.tex:343-362`): for any classical-quantum
state `ρ_{XA}`, `ρ_{XA} ≤ ρ_X ⊗ I_A`. -/
theorem cqState_le_left_kronecker_one {X ι : Type*} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    cqState p ρ ≤ partialTraceRight (cqState p ρ) ⊗ₖ (1 : Matrix ι ι ℂ) := by
  rw [Matrix.le_iff, partialTraceRight_cqState p hρ]
  have hdiag : diagonalDensityMatrix p ⊗ₖ (1 : Matrix ι ι ℂ) =
      ∑ x : X, (p x).toReal • (Matrix.single x x (1 : ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩
    rw [Matrix.sum_apply, Matrix.kroneckerMap_apply, diagonalDensityMatrix_eq_diagonal]
    by_cases hx : x₁ = x₂
    · subst hx
      rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single x₁]
      · simp [Complex.real_smul]
      · intro x _ hne; simp [hne]
      · simp
    · rw [Matrix.diagonal_apply_ne _ hx, zero_mul]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
      split_ifs with h
      · exact False.elim (hx (h.1.symm.trans h.2))
      · simp
  have hdiff :
      diagonalDensityMatrix p ⊗ₖ (1 : Matrix ι ι ℂ) - cqState p ρ =
        ∑ x : X, (p x).toReal • (Matrix.single x x (1 : ℂ) ⊗ₖ (1 - ρ x)) := by
    rw [hdiag, cqState_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩
    simp [Matrix.kroneckerMap_apply, Complex.real_smul, mul_sub]
  rw [hdiff]
  refine Matrix.posSemidef_sum Finset.univ fun x _ ↦ ?_
  exact ((posSemidef_single_one x).kronecker (posSemidef_one_sub_of_isDensityMatrix (hρ x))).smul
    ENNReal.toReal_nonneg

end FactOne

/-! ### Max-relative entropy and max-information properties -/

section MaxInfoAPI

private theorem isClosed_posSemidef' {ι : Type*} [Finite ι] :
    IsClosed {M : Matrix ι ι ℂ | M.PosSemidef} := by
  let _ := Fintype.ofFinite ι
  have heq :
      {M : Matrix ι ι ℂ | M.PosSemidef} =
        (⋂ i, ⋂ j, {M : Matrix ι ι ℂ | star (M j i) = M i j}) ∩
        (⋂ v : ι → ℂ,
          {M : Matrix ι ι ℂ | (star v ⬝ᵥ (M *ᵥ v)).im = 0} ∩
          {M : Matrix ι ι ℂ | 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re}) := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hM
      refine ⟨fun i j ↦ ?_, fun v ↦ ?_⟩
      · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian.eq i) j
      · have hnn := Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)
        exact ⟨hnn.2.symm, hnn.1⟩
    · rintro ⟨hherm, hquad⟩
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
      · ext i j; exact hherm i j
      · exact Complex.nonneg_iff.mpr ⟨(hquad v).2, (hquad v).1.symm⟩
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
    · exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    · exact (continuous_apply j).comp (continuous_apply i)
  · refine isClosed_iInter fun v ↦ ?_
    have hq : Continuous fun M : Matrix ι ι ℂ ↦ star v ⬝ᵥ (M *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact (isClosed_eq (Complex.continuous_im.comp hq) continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hq))

private theorem isClosed_densityMatrixSet {ι : Type*} [Fintype ι] :
    IsClosed {σ : Matrix ι ι ℂ | IsDensityMatrix σ} := by
  have heq : {σ : Matrix ι ι ℂ | IsDensityMatrix σ} =
      {σ : Matrix ι ι ℂ | σ.PosSemidef} ∩ {σ : Matrix ι ι ℂ | σ.trace = 1} := by
    ext σ; exact ⟨fun h ↦ ⟨h.posSemidef, h.trace_eq_one⟩, fun h ↦ ⟨h.1, h.2⟩⟩
  rw [heq]
  refine isClosed_posSemidef'.inter (isClosed_eq ?_ continuous_const)
  change Continuous fun σ : Matrix ι ι ℂ ↦ ∑ i : ι, σ i i
  fun_prop

private theorem norm_entry_le_one_of_isDensityMatrix {ι : Type*} [Fintype ι]
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) (i j : ι) : ‖σ i j‖ ≤ 1 := by
  classical
  have h1 := posSemidef_one_sub_of_isDensityMatrix hσ
  have hdiag (k : ι) : (σ k k).re ≤ 1 := by
    have hnn := (Complex.nonneg_iff.mp (h1.dotProduct_mulVec_nonneg (Pi.single k (1 : ℂ)))).1
    have hval : star (Pi.single k (1 : ℂ)) ⬝ᵥ ((1 - σ) *ᵥ Pi.single k (1 : ℂ)) = 1 - σ k k := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval, Complex.sub_re, Complex.one_re] at hnn
    linarith
  by_cases hij : σ i j = 0
  · simp [hij]
  · set c : ℂ := σ i j / (‖σ i j‖ : ℂ)
    have hnorm_pos : (0 : ℝ) < ‖σ i j‖ := norm_pos_iff.mpr hij
    have hnorm_c : ‖c‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
    have hmul_c : star c * σ i j = (‖σ i j‖ : ℂ) := by
      simp only [c, star_div₀, Complex.star_def, Complex.conj_ofReal]
      have hsq : (starRingEnd ℂ) (σ i j) * σ i j = ((‖σ i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [div_mul_eq_mul_div, hsq]
      have hne : (‖σ i j‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
      push_cast
      field_simp [hne]
    have hji : star (σ i j) = σ j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hσ.posSemidef.isHermitian.eq j) i
    have hmul_c' : c * σ j i = (‖σ i j‖ : ℂ) := by
      have h := congrArg star hmul_c
      rw [star_mul, star_star, hji] at h
      simpa [Complex.star_def, Complex.conj_ofReal, mul_comm] using h
    let v : ι → ℂ := c • Pi.single i (1 : ℂ) - Pi.single j (1 : ℂ)
    have hquad := (Complex.nonneg_iff.mp (hσ.posSemidef.dotProduct_mulVec_nonneg v)).1
    have hsingle (a b : ι) : Pi.single a (1 : ℂ) ⬝ᵥ (σ *ᵥ Pi.single b (1 : ℂ)) = σ a b := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hstar_single (a : ι) :
        star (Pi.single a (1 : ℂ) : ι → ℂ) = Pi.single a (1 : ℂ) := by
      funext k; by_cases h : k = a <;> simp [h]
    have hdot :
        star v ⬝ᵥ (σ *ᵥ v) =
          (star c * c) * σ i i - star c * σ i j - c * σ j i + σ j j := by
      simp only [v, star_sub, star_smul, hstar_single, Matrix.mulVec_sub, Matrix.mulVec_smul,
        dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsingle]
      ring
    have hcc : star c * c = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_c]
      simp
    rw [hdot, hcc, one_mul, hmul_c, hmul_c'] at hquad
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hquad
    linarith [hdiag i, hdiag j]

private theorem isCompact_densityMatrixSet {ι : Type*} [Fintype ι] :
    IsCompact {σ : Matrix ι ι ℂ | IsDensityMatrix σ} := by
  let B : Set (Matrix ι ι ℂ) :=
    Set.pi Set.univ fun _ : ι ↦ Set.pi Set.univ fun _ : ι ↦ Metric.closedBall (0 : ℂ) 1
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  refine hB.of_isClosed_subset isClosed_densityMatrixSet fun σ hσ i _ j _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_entry_le_one_of_isDensityMatrix hσ i j

/-- If `ρ, σ` are density matrices with `SupportLE ρ σ`, then `ρ ≤ 2^r • σ` for some `r : ℝ`. -/
theorem exists_le_rpow_smul_of_supportLE {ι : Type*} [Fintype ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hsupp : SupportLE ρ σ) :
    ∃ r : ℝ, ρ ≤ ((2 : ℝ) ^ r) • σ := by
  classical
  have hH := hσ.posSemidef.isHermitian
  let posIdx := Finset.univ.filter fun i : ι ↦ 0 < hH.eigenvalues i
  have hpos_ne : posIdx.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i : ι, hH.eigenvalues i = 0 := fun i ↦ by
      have hnot : ¬ 0 < hH.eigenvalues i := by
        intro hlt
        have : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        rw [hemp] at this
        exact Finset.notMem_empty i this
      exact le_antisymm (not_lt.mp hnot) (hσ.posSemidef.eigenvalues_nonneg i)
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hσ.trace_eq_one] at htr
    simp [hall] at htr
  set lamMin : ℝ := (posIdx.image hH.eigenvalues).min' (hpos_ne.image _)
  have hlam_pos : 0 < lamMin := by
    have hmem := Finset.min'_mem (posIdx.image hH.eigenvalues) (hpos_ne.image _)
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    dsimp only [lamMin]
    rw [← heq]
    exact (Finset.mem_filter.mp hi).2
  have hsupp_le : suppProj σ ≤ lamMin⁻¹ • σ := by
    rw [Matrix.le_iff]
    have hdiff : lamMin⁻¹ • σ - suppProj σ =
        cfc (fun t : ℝ ↦ lamMin⁻¹ * t - if t = 0 then (0 : ℝ) else 1) σ := by
      have hid : σ = cfc (fun t : ℝ ↦ t) σ :=
        (cfc_id' ℝ σ (ha := hH.isSelfAdjoint)).symm
      have hsmul : lamMin⁻¹ • σ = cfc (fun t : ℝ ↦ lamMin⁻¹ * t) σ := by
        conv_lhs => rw [hid]
        rw [← cfc_smul (R := ℝ) lamMin⁻¹ (fun t : ℝ ↦ t) σ]
        rfl
      rw [hsmul, suppProj_eq_cfc, ← cfc_sub (R := ℝ) (a := σ)
        (hf := σ.finite_real_spectrum.continuousOn _)
        (hg := σ.finite_real_spectrum.continuousOn _)]
    rw [hdiff]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun t ht ↦ ?_)
    rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hH] at ht
    obtain ⟨i, rfl⟩ := ht
    by_cases hz : hH.eigenvalues i = 0
    · simp [hz]
    · have hi_pos : 0 < hH.eigenvalues i :=
        lt_of_le_of_ne (hσ.posSemidef.eigenvalues_nonneg i) (Ne.symm hz)
      have hge : lamMin ≤ hH.eigenvalues i :=
        Finset.min'_le _ _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos⟩))
      rw [ite_eq_right hz]
      have h1 : 1 ≤ lamMin⁻¹ * hH.eigenvalues i := by
        rw [inv_mul_eq_div, one_le_div hlam_pos]
        exact hge
      linarith
  have hρ_le_supp : ρ ≤ suppProj σ := by
    rw [Matrix.le_iff]
    have h1 := (posSemidef_one_sub_of_isDensityMatrix hρ).mul_mul_conjTranspose_same (suppProj σ)
    have hP_herm := (posSemidef_suppProj (ρ := σ)).isHermitian
    have hP_sq : suppProj σ * suppProj σ = suppProj σ := by
      have hc := σ.finite_real_spectrum.continuousOn (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else 1)
      rw [suppProj_eq_cfc, ← cfc_mul (R := ℝ) _ _ σ hc hc]
      refine cfc_congr fun t _ ↦ by split_ifs <;> simp
    have hconj : suppProj σ * (1 - ρ) * (suppProj σ)ᴴ = suppProj σ - ρ := by
      rw [hP_herm.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hP_sq,
        suppProj_mul_of_supportLE hσ.posSemidef hρ.posSemidef.isHermitian hsupp,
        mul_suppProj_of_supportLE hσ.posSemidef hsupp]
    rwa [hconj] at h1
  refine ⟨Real.logb 2 lamMin⁻¹, ?_⟩
  rw [Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hlam_pos)]
  exact hρ_le_supp.trans hsupp_le

/-- If `ρ ≤ 2^r • σ` for density matrices `ρ, σ`, then `0 ≤ r`. -/
theorem nonneg_of_le_rpow_smul {ι : Type*} [Fintype ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {r : ℝ}
    (h : ρ ≤ ((2 : ℝ) ^ r) • σ) : 0 ≤ r := by
  have hnn : 0 ≤ (((2 : ℝ) ^ r) • σ - ρ).trace.re :=
    (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  rw [Matrix.trace_sub, Matrix.trace_smul, hσ.trace_eq_one, hρ.trace_eq_one,
    Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re, Complex.one_re] at hnn
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := by linarith
  by_contra hneg
  push Not at hneg
  have hlt : (2 : ℝ) ^ r < (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hneg
  rw [Real.rpow_zero] at hlt
  linarith

/-- The max-relative entropy infimum is achieved whenever `SupportLE ρ σ`. -/
theorem le_rpow_maxRelEntropyReal {ι : Type*} [Fintype ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hsupp : SupportLE ρ σ) :
    ρ ≤ ((2 : ℝ) ^ maxRelEntropyReal ρ σ) • σ := by
  set S : Set ℝ := {r : ℝ | ρ ≤ ((2 : ℝ) ^ r) • σ}
  have hne : S.Nonempty := exists_le_rpow_smul_of_supportLE hρ hσ hsupp
  have hbdd : BddBelow S := ⟨0, fun r hr ↦ nonneg_of_le_rpow_smul hρ hσ hr⟩
  have hcl : IsClosed S := by
    have hcont : Continuous fun r : ℝ ↦ ((2 : ℝ) ^ r) • σ - ρ := by
      have hr : Continuous fun r : ℝ ↦ (2 : ℝ) ^ r :=
        continuous_const.rpow continuous_id (fun _ ↦ Or.inl (by norm_num))
      exact (hr.smul continuous_const).sub continuous_const
    exact isClosed_posSemidef'.preimage hcont
  exact hcl.csInf_mem hne hbdd

/-- Every positive semidefinite bipartite matrix is supported inside `supp(ρ_A) ⊗ H_B`. -/
theorem supportLE_partialTraceRight_kronecker_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) :
    SupportLE ρ (partialTraceRight ρ ⊗ₖ (1 : Matrix β β ℂ)) := by
  intro v hv
  have hv_sum : v = ∑ b : β, fun p : α × β ↦ if p.2 = b then v p else 0 := by
    funext ⟨a, b⟩
    rw [Finset.sum_apply]
    simp
  rw [hv_sum, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  let u : α → ℂ := fun a ↦ v (a, b)
  have hu_ker : partialTraceRight ρ *ᵥ u = 0 := by
    funext a
    have hva := congrFun hv (a, b)
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Pi.zero_apply] at hva ⊢
    rw [← hva]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp [u]
    · intro b' _ hne; simp [Matrix.one_apply_ne (Ne.symm hne)]
    · simp
  have hu_quad : star u ⬝ᵥ (partialTraceRight ρ *ᵥ u) = 0 := by
    rw [hu_ker, dotProduct_zero]
  let wb (b' : β) : α × β → ℂ := fun p ↦ if p.2 = b' then u p.1 else 0
  have hsum_quad :
      ∑ b' : β, star (wb b') ⬝ᵥ (ρ *ᵥ wb b') = star u ⬝ᵥ (partialTraceRight ρ *ᵥ u) := by
    have hterm (b' : β) :
        star (wb b') ⬝ᵥ (ρ *ᵥ wb b') =
          ∑ a : α, ∑ a' : α, star (u a) * (ρ (a, b') (a', b') * u a') := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single b']
      · refine Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [Finset.sum_eq_single b']
        · simp [wb]
        · intro b2 _ hne; simp [wb, hne]
        · simp
      · intro b1 _ hne
        refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b2 _ ↦ ?_
        simp [wb, hne]
      · simp
    simp_rw [hterm]
    simp only [dotProduct, Matrix.mulVec, partialTraceRight_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ by
      simp only [Pi.star_apply]
  rw [hu_quad] at hsum_quad
  have hterm_zero : star (wb b) ⬝ᵥ (ρ *ᵥ wb b) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ hρ.dotProduct_mulVec_nonneg (wb b')).mp
      hsum_quad b (Finset.mem_univ b)
  have hwb_eq : (fun p : α × β ↦ if p.2 = b then v p else 0) = wb b := by
    funext ⟨a, b'⟩
    by_cases h : b' = b
    · subst h; simp [wb, u]
    · simp [wb, h]
  rw [hwb_eq]
  exact hρ.dotProduct_mulVec_zero_iff.mp hterm_zero

/-- The maximally mixed state `(|β|⁻¹ : ℝ) • 1` is a density matrix on any nonempty finite `β`. -/
theorem isDensityMatrix_maximallyMixed {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β] :
    IsDensityMatrix (((Fintype.card β : ℝ)⁻¹) • (1 : Matrix β β ℂ)) := by
  have hpos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hpos.le)
  · rw [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
    exact_mod_cast inv_mul_cancel₀ hpos.ne'

/-- Attainment of `maxInfo`: for any bipartite density matrix `ρ` on `α × β` (`[Nonempty β]`),
there exists a density matrix `σ` on `β` achieving `ρ ≤ 2^{I_max(ρ)} • (ρ_A ⊗ σ)`
(`main.tex:331-338`). -/
theorem exists_densityMatrix_maxInfo_eq {α β : Type*} [Fintype α]
    [Fintype β] [Nonempty β] {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ∃ σ : Matrix β β ℂ, IsDensityMatrix σ ∧
      ρ ≤ ((2 : ℝ) ^ maxInfo ρ) • (partialTraceRight ρ ⊗ₖ σ) := by
  classical
  have : FirstCountableTopology (Matrix β β ℂ) :=
    inferInstanceAs (FirstCountableTopology (β → β → ℂ))
  set S : Set ℝ :=
    {r : ℝ | ∃ σ : Matrix β β ℂ,
      IsDensityMatrix σ ∧ ρ ≤ ((2 : ℝ) ^ r) • (partialTraceRight ρ ⊗ₖ σ)}
  have hS_ne : S.Nonempty := by
    let uB : Matrix β β ℂ := ((Fintype.card β : ℝ)⁻¹) • (1 : Matrix β β ℂ)
    have huB : IsDensityMatrix uB := isDensityMatrix_maximallyMixed
    have hprod : IsDensityMatrix (partialTraceRight ρ ⊗ₖ uB) :=
      ⟨hρ.partialTraceRight.posSemidef.kronecker huB.posSemidef, by
        rw [Matrix.trace_kronecker, hρ.partialTraceRight.trace_eq_one, huB.trace_eq_one, mul_one]⟩
    have hsupp : SupportLE ρ (partialTraceRight ρ ⊗ₖ uB) := by
      have hcard_ne : ((Fintype.card β : ℝ)⁻¹ : ℂ) ≠ 0 := by
        exact_mod_cast inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      intro v hv
      apply supportLE_partialTraceRight_kronecker_one hρ.posSemidef v
      have hkr : partialTraceRight ρ ⊗ₖ uB =
          ((Fintype.card β : ℝ)⁻¹ : ℂ) • (partialTraceRight ρ ⊗ₖ (1 : Matrix β β ℂ)) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp [uB, Matrix.kroneckerMap_apply, Complex.real_smul, mul_left_comm]
      rw [hkr, Matrix.smul_mulVec] at hv
      exact (smul_eq_zero.mp hv).resolve_left hcard_ne
    obtain ⟨r, hr⟩ := exists_le_rpow_smul_of_supportLE hρ hprod hsupp
    exact ⟨r, uB, huB, hr⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, fun r ⟨σ, hσ, hle⟩ ↦ ?_⟩
    have hprod : IsDensityMatrix (partialTraceRight ρ ⊗ₖ σ) :=
      ⟨hρ.partialTraceRight.posSemidef.kronecker hσ.posSemidef, by
        rw [Matrix.trace_kronecker, hρ.partialTraceRight.trace_eq_one, hσ.trace_eq_one, mul_one]⟩
    exact nonneg_of_le_rpow_smul hρ hprod hle
  have hex (k : ℕ) : ∃ r ∈ S, r < maxInfo ρ + (1 : ℝ) / (k + 1 : ℕ) :=
    exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right _ (by positivity))
  choose rseq hrS hrlt using hex
  choose σseq hσdens hσle using hrS
  have hcomp : IsCompact {σ : Matrix β β ℂ | IsDensityMatrix σ} := isCompact_densityMatrixSet
  obtain ⟨σ, hσ, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hσdens
  have hr_tend : Filter.Tendsto (fun k ↦ rseq (φ k)) Filter.atTop (nhds (maxInfo ρ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (φ k + 1 : ℕ)) Filter.atTop (nhds 0) := by
          simpa [Nat.cast_add, Nat.cast_one, Function.comp_def] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.add hinv)
      (fun k ↦ csInf_le hS_bdd ⟨σseq (φ k), hσdens (φ k), hσle (φ k)⟩)
      (fun k ↦ (hrlt (φ k)).le)
  have hkr_cont : Continuous fun M : Matrix β β ℂ ↦ partialTraceRight ρ ⊗ₖ M := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    simp only [Matrix.kroneckerMap_apply]
    exact continuous_const.mul ((continuous_apply b.2).comp (continuous_apply a.2))
  have h2r_tend : Filter.Tendsto (fun k ↦ (2 : ℝ) ^ rseq (φ k)) Filter.atTop
      (nhds ((2 : ℝ) ^ maxInfo ρ)) :=
    (continuous_const.rpow continuous_id (fun _ ↦ Or.inl (by norm_num))).continuousAt.tendsto.comp
      hr_tend
  have hdiff_tend :
      Filter.Tendsto
        (fun k ↦ ((2 : ℝ) ^ rseq (φ k)) • (partialTraceRight ρ ⊗ₖ σseq (φ k)) - ρ)
        Filter.atTop
        (nhds (((2 : ℝ) ^ maxInfo ρ) • (partialTraceRight ρ ⊗ₖ σ) - ρ)) :=
    (h2r_tend.smul (hkr_cont.continuousAt.tendsto.comp hφ_tend)).sub tendsto_const_nhds
  refine ⟨σ, hσ, Matrix.le_iff.mpr ?_⟩
  exact isClosed_posSemidef'.mem_of_tendsto hdiff_tend
    (Filter.Eventually.of_forall fun k ↦ Matrix.le_iff.mp (hσle (φ k)))

/-- `maxInfo ρ` is nonnegative for any bipartite density matrix `ρ` (`[Nonempty β]`). -/
theorem maxInfo_nonneg {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) : 0 ≤ maxInfo ρ := by
  obtain ⟨σ, hσ, hle⟩ := exists_densityMatrix_maxInfo_eq hρ
  have hprod : IsDensityMatrix (partialTraceRight ρ ⊗ₖ σ) :=
    ⟨hρ.partialTraceRight.posSemidef.kronecker hσ.posSemidef, by
      rw [Matrix.trace_kronecker, hρ.partialTraceRight.trace_eq_one, hσ.trace_eq_one, mul_one]⟩
  exact nonneg_of_le_rpow_smul hρ hprod hle

/-- Any feasible `(σ, r)` with `ρ ≤ 2^r • (ρ_A ⊗ σ)` upper bounds `maxInfo ρ`. -/
theorem maxInfo_le_of_witness {α β : Type*} [Fintype α]
    [Fintype β] {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ)
    {σ : Matrix β β ℂ} (hσ : IsDensityMatrix σ) {r : ℝ}
    (hle : ρ ≤ ((2 : ℝ) ^ r) • (partialTraceRight ρ ⊗ₖ σ)) : maxInfo ρ ≤ r := by
  have hbdd : BddBelow {t : ℝ | ∃ τ : Matrix β β ℂ,
      IsDensityMatrix τ ∧ ρ ≤ ((2 : ℝ) ^ t) • (partialTraceRight ρ ⊗ₖ τ)} := by
    refine ⟨0, fun t ⟨τ, hτ, ht⟩ ↦ ?_⟩
    have hprod : IsDensityMatrix (partialTraceRight ρ ⊗ₖ τ) :=
      ⟨hρ.partialTraceRight.posSemidef.kronecker hτ.posSemidef, by
        rw [Matrix.trace_kronecker, hρ.partialTraceRight.trace_eq_one, hτ.trace_eq_one, mul_one]⟩
    exact nonneg_of_le_rpow_smul hρ hprod ht
  exact csInf_le hbdd ⟨σ, hσ, hle⟩

/-- **Equivalence with Definition 6** (`main.tex:331-336`):
`maxInfo ρ = sInf {D_max(ρ ‖ ρ_A ⊗ σ) | IsDensityMatrix σ ∧ SupportLE ρ (ρ_A ⊗ σ)}`. -/
theorem maxInfo_eq_sInf_maxRelEntropyReal {α β : Type*} [Fintype α]
    [Fintype β] [Nonempty β] {ρ : Matrix (α × β) (α × β) ℂ}
    (hρ : IsDensityMatrix ρ) :
    maxInfo ρ =
      sInf {d : ℝ | ∃ σ : Matrix β β ℂ,
        IsDensityMatrix σ ∧ SupportLE ρ (partialTraceRight ρ ⊗ₖ σ) ∧
          d = maxRelEntropyReal ρ (partialTraceRight ρ ⊗ₖ σ)} := by
  set T : Set ℝ := {d : ℝ | ∃ σ : Matrix β β ℂ,
    IsDensityMatrix σ ∧ SupportLE ρ (partialTraceRight ρ ⊗ₖ σ) ∧
      d = maxRelEntropyReal ρ (partialTraceRight ρ ⊗ₖ σ)}
  obtain ⟨σopt, hσopt, hle_opt⟩ := exists_densityMatrix_maxInfo_eq hρ
  have hsupp_opt : SupportLE ρ (partialTraceRight ρ ⊗ₖ σopt) := by
    have h1 := SupportLE.of_le hρ.posSemidef hle_opt
    intro v hv
    apply h1 v
    rw [Matrix.smul_mulVec, hv, smul_zero]
  have hT_ne : T.Nonempty := ⟨_, σopt, hσopt, hsupp_opt, rfl⟩
  have hT_bdd : BddBelow T := by
    refine ⟨maxInfo ρ, ?_⟩
    rintro d ⟨σ, hσ, hsupp, rfl⟩
    have hprod : IsDensityMatrix (partialTraceRight ρ ⊗ₖ σ) :=
      ⟨hρ.partialTraceRight.posSemidef.kronecker hσ.posSemidef, by
        rw [Matrix.trace_kronecker, hρ.partialTraceRight.trace_eq_one, hσ.trace_eq_one, mul_one]⟩
    exact maxInfo_le_of_witness hρ hσ (le_rpow_maxRelEntropyReal hρ hprod hsupp)
  apply le_antisymm
  · refine le_csInf hT_ne ?_
    rintro d ⟨σ, hσ, hsupp, rfl⟩
    have hprod : IsDensityMatrix (partialTraceRight ρ ⊗ₖ σ) :=
      ⟨hρ.partialTraceRight.posSemidef.kronecker hσ.posSemidef, by
        rw [Matrix.trace_kronecker, hρ.partialTraceRight.trace_eq_one, hσ.trace_eq_one, mul_one]⟩
    exact maxInfo_le_of_witness hρ hσ (le_rpow_maxRelEntropyReal hρ hprod hsupp)
  · refine (csInf_le hT_bdd ⟨σopt, hσopt, hsupp_opt, rfl⟩).trans ?_
    have hprod : IsDensityMatrix (partialTraceRight ρ ⊗ₖ σopt) :=
      ⟨hρ.partialTraceRight.posSemidef.kronecker hσopt.posSemidef, by
        rw [Matrix.trace_kronecker, hρ.partialTraceRight.trace_eq_one, hσopt.trace_eq_one, mul_one]⟩
    have hbdd : BddBelow {r : ℝ | ρ ≤ ((2 : ℝ) ^ r) • (partialTraceRight ρ ⊗ₖ σopt)} :=
      ⟨0, fun r hr ↦ nonneg_of_le_rpow_smul hρ hprod hr⟩
    exact csInf_le hbdd hle_opt

end MaxInfoAPI

/-! ### Fact 2 (Monotonicity, `main.tex:365-375`) and POVM CPTP channel -/

section FactTwo

/-- **Fact 2a** (Data processing / monotonicity of max-information under CPTP maps,
`main.tex:365-371`):
`I_max(X : B)_{(I_X ⊗ E)(ρ)} ≤ I_max(X : A)_ρ`. -/
theorem maxInfo_cptp_le {X ι κ : Type*} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    (Φ : CPTPMap ι κ) :
    maxInfo (Φ.tensorLeft (cqState p ρ)) ≤ maxInfo (cqState p ρ) := by
  have hcq : IsDensityMatrix (cqState p ρ) := isDensityMatrix_cqState p hρ
  obtain ⟨σ, hσ, hle⟩ := exists_densityMatrix_maxInfo_eq hcq
  have hΦρ : ∀ x, IsDensityMatrix (Φ.toLinearMap (ρ x)) := fun x ↦ Φ.isDensityMatrix (hρ x)
  have hcq' : IsDensityMatrix (Φ.tensorLeft (cqState p ρ)) := by
    rw [Φ.tensorLeft_cqState]; exact isDensityMatrix_cqState p hΦρ
  have hΦσ : IsDensityMatrix (Φ.toLinearMap σ) := Φ.isDensityMatrix hσ
  refine maxInfo_le_of_witness hcq' hΦσ ?_
  rw [Φ.tensorLeft_cqState, partialTraceRight_cqState p hΦρ]
  rw [partialTraceRight_cqState p hρ] at hle
  have hblock (x : X) :
      (p x).toReal • ρ x ≤ ((2 : ℝ) ^ maxInfo (cqState p ρ)) • ((p x).toReal • σ) := by
    rw [Matrix.le_iff]
    have hdiff := Matrix.le_iff.mp hle
    have hsub := hdiff.submatrix (fun i : ι ↦ (x, i))
    convert hsub using 1
    ext i j
    simp [Matrix.submatrix_apply, cqState_apply, diagonalDensityMatrix_eq_diagonal,
      Matrix.kroneckerMap_apply, Complex.real_smul]
  have hblock' (x : X) :
      (p x).toReal • Φ.toLinearMap (ρ x) ≤
        ((2 : ℝ) ^ maxInfo (cqState p ρ)) • ((p x).toReal • Φ.toLinearMap σ) := by
    have hm := Φ.mono (hblock x)
    have hsmul (r : ℝ) (M : Matrix ι ι ℂ) : Φ.toLinearMap (r • M) = r • Φ.toLinearMap M := by
      have h1 : r • M = (r : ℂ) • M := by ext a b; simp [Complex.real_smul]
      have h2 : r • Φ.toLinearMap M = (r : ℂ) • Φ.toLinearMap M := by
        ext a b; simp [Complex.real_smul]
      rw [h1, h2, map_smul]
    simpa only [hsmul] using hm
  rw [Matrix.le_iff]
  have hsum :
      ((2 : ℝ) ^ maxInfo (cqState p ρ)) • (diagonalDensityMatrix p ⊗ₖ Φ.toLinearMap σ) -
        cqState p (fun x ↦ Φ.toLinearMap (ρ x)) =
      ∑ x : X, Matrix.single x x (1 : ℂ) ⊗ₖ
        (((2 : ℝ) ^ maxInfo (cqState p ρ)) • ((p x).toReal • Φ.toLinearMap σ) -
          (p x).toReal • Φ.toLinearMap (ρ x)) := by
    ext ⟨x₁, k₁⟩ ⟨x₂, k₂⟩
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      diagonalDensityMatrix_eq_diagonal, cqState_apply, Matrix.sum_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      rw [Matrix.diagonal_apply_eq, ite_eq_left rfl, Finset.sum_eq_single x₁]
      · simp [Complex.real_smul]
      · intro x _ hne; simp [hne]
      · simp
    · rw [Matrix.diagonal_apply_ne _ hx, zero_mul, smul_zero, ite_eq_right hx, sub_zero]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply]
      split_ifs with h
      · exact False.elim (hx (h.1.symm.trans h.2))
      · simp
  rw [hsum]
  exact Matrix.posSemidef_sum Finset.univ fun x _ ↦
    (posSemidef_single_one x).kronecker (Matrix.le_iff.mp (hblock' x))

/-- **Fact 2b** (`\label{fact:mono}`, `main.tex:367, 373-374`): for any cq-state `ρ_{XA}` on
`X × ι` (`[Nonempty ι]`), `I_max(X : A)_ρ ≤ log₂ |ι|`. -/
theorem maxInfo_cqState_le_logb_card {X ι : Type*} [Fintype X] [DecidableEq X]
    [Fintype ι] [Nonempty ι]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    maxInfo (cqState p ρ) ≤ Real.logb 2 (Fintype.card ι) := by
  classical
  have hcq : IsDensityMatrix (cqState p ρ) := isDensityMatrix_cqState p hρ
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let uA : Matrix ι ι ℂ := ((Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ)
  refine maxInfo_le_of_witness hcq isDensityMatrix_maximallyMixed ?_
  have hrpow : (2 : ℝ) ^ Real.logb 2 (Fintype.card ι) = (Fintype.card ι : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hpos
  have heq : ((2 : ℝ) ^ Real.logb 2 (Fintype.card ι)) • (partialTraceRight (cqState p ρ) ⊗ₖ uA) =
      partialTraceRight (cqState p ρ) ⊗ₖ (1 : Matrix ι ι ℂ) := by
    rw [hrpow]
    ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩
    simp only [uA, Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul,
      Complex.ofReal_inv]
    have hinv : ((Fintype.card ι : ℝ) : ℂ) * ((Fintype.card ι : ℝ) : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (by exact_mod_cast hpos.ne')
    calc
      ((Fintype.card ι : ℝ) : ℂ) * (partialTraceRight (cqState p ρ) x₁ x₂ *
          (((Fintype.card ι : ℝ) : ℂ)⁻¹ * (1 : Matrix ι ι ℂ) i₁ i₂))
          = (((Fintype.card ι : ℝ) : ℂ) * ((Fintype.card ι : ℝ) : ℂ)⁻¹) *
              (partialTraceRight (cqState p ρ) x₁ x₂ * (1 : Matrix ι ι ℂ) i₁ i₂) := by ring
      _ = partialTraceRight (cqState p ρ) x₁ x₂ * (1 : Matrix ι ι ℂ) i₁ i₂ := by
            rw [hinv, one_mul]
  rw [heq]
  exact cqState_le_left_kronecker_one p hρ

/-- The quantum-to-classical CPTP measurement channel `M ↦ diag_y(Tr(Q_y M))` associated to a
POVM `Q : POVM Y ι`. -/
noncomputable def povmMeasurementCPTP {Y ι : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype ι] [DecidableEq ι] (Q : POVM Y ι) : CPTPMap ι Y where
  toLinearMap :=
    { toFun := fun M ↦ Matrix.diagonal fun y ↦ (Q.effect y * M).trace
      map_add' := fun M N ↦ by
        ext y₁ y₂
        by_cases h : y₁ = y₂
        · subst h; simp [Matrix.mul_add, Matrix.trace_add]
        · simp [h]
      map_smul' := fun c M ↦ by
        ext y₁ y₂
        by_cases h : y₁ = y₂
        · subst h; simp [Matrix.trace_smul]
        · simp [h] }
  completelyPositive := fun k M hM ↦ by
    classical
    have hL_ex (y : Y) : ∃ L : Matrix ι ι ℂ, Q.effect y = Lᴴ * L := by
      obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Q.posSemidef y).nonneg
      exact ⟨L, by rwa [Matrix.star_eq_conjTranspose] at hL⟩
    choose L hL using hL_ex
    let K (yi : Y × ι) : Matrix Y ι ℂ := Matrix.single yi.1 yi.2 (1 : ℂ) * L yi.1
    have hK_apply (y : Y) (i : ι) (y' : Y) (r : ι) :
        K (y, i) y' r = if y = y' then L y i r else 0 := by
      simp only [K, Matrix.mul_apply, Matrix.single_apply]
      by_cases h : y = y'
      · subst h
        rw [ite_eq_left rfl, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj.symm]
        · simp
      · rw [ite_eq_right h]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [h]
    have hKraus :
        tensorIdApply k
          { toFun := fun N ↦ Matrix.diagonal fun y ↦ (Q.effect y * N).trace
            map_add' := fun N₁ N₂ ↦ by
              ext y₁ y₂; by_cases h : y₁ = y₂ <;> simp [h, Matrix.mul_add, Matrix.trace_add]
            map_smul' := fun c N ↦ by
              ext y₁ y₂; by_cases h : y₁ = y₂ <;> simp [h, Matrix.trace_smul] }
          M =
        ∑ yi : Y × ι, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K yi) * M *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K yi)ᴴ := by
      ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
      rw [tensorIdApply_apply, Matrix.sum_apply, Fintype.sum_prod_type]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hterm (y : Y) (i : ι) :
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K (y, i)) * M *
              ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K (y, i))ᴴ) (a₁, y₁) (a₂, y₂) =
            if y = y₁ ∧ y = y₂ then
              (L y * (Matrix.of fun r s ↦ M (a₁, r) (a₂, s)) * (L y)ᴴ) i i
            else 0 := by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply]
        rw [Finset.sum_eq_single a₂]
        · simp only [Matrix.one_apply_eq, one_mul]
          have hsum_a1 (s : ι) :
              ∑ x₁ : Fin k, ∑ x₂ : ι,
                (1 : Matrix (Fin k) (Fin k) ℂ) a₁ x₁ * K (y, i) y₁ x₂ * M (x₁, x₂) (a₂, s) =
              ∑ x₂ : ι, K (y, i) y₁ x₂ * M (a₁, x₂) (a₂, s) := by
            rw [Finset.sum_eq_single a₁]
            · simp
            · intro x₁ _ hx₁
              refine Finset.sum_eq_zero fun x₂ _ ↦ ?_
              simp [Matrix.one_apply_ne (Ne.symm hx₁)]
            · simp
          simp_rw [hsum_a1, hK_apply]
          by_cases h1 : y = y₁
          · subst h1
            by_cases h2 : y = y₂
            · subst h2
              simp
            · simp [h2]
          · simp [h1]
        · intro x₁ _ hx₁
          refine Finset.sum_eq_zero fun x₂ _ ↦ ?_
          simp [Matrix.one_apply_ne (Ne.symm hx₁)]
        · simp
      simp_rw [hterm]
      by_cases hy : y₁ = y₂
      · subst hy
        rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single y₁]
        · simp only [and_self, ite_true]
          have hcyc : (Q.effect y₁ * Matrix.of fun r s ↦ M (a₁, r) (a₂, s)).trace =
              (L y₁ * (Matrix.of fun r s ↦ M (a₁, r) (a₂, s)) * (L y₁)ᴴ).trace := by
            rw [hL y₁, Matrix.mul_assoc, Matrix.trace_mul_comm (L y₁)ᴴ, Matrix.mul_assoc]
          rw [hcyc, Matrix.trace]
          rfl
        · intro y _ hne
          exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hne h.1
        · simp
      · rw [Matrix.diagonal_apply_ne _ hy]
        symm
        refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        exact ite_eq_right fun h ↦ hy (h.1.symm.trans h.2)
    rw [hKraus]
    exact Matrix.posSemidef_sum Finset.univ fun yi _ ↦ hM.mul_mul_conjTranspose_same _
  tracePreserving := fun M ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_diagonal, ← Matrix.trace_sum,
      ← Matrix.sum_mul, Q.sum_effect, Matrix.one_mul]

/-- The POVM measurement channel maps any density matrix `ρ` to the diagonal density matrix of
its measurement outcome `PMF`. -/
theorem povmMeasurementCPTP_apply_isDensityMatrix {Y ι : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype ι] [DecidableEq ι] (Q : POVM Y ι) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (povmMeasurementCPTP Q).toLinearMap ρ =
      diagonalDensityMatrix (Q.measureDensity ρ hρ) := by
  ext y₁ y₂
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [povmMeasurementCPTP, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply_eq,
      diagonalDensityMatrix_eq_diagonal, POVM.measureDensity_apply]
    rw [ENNReal.toReal_ofReal (Q.densityProb_nonneg hρ.posSemidef y₁), POVM.densityProb]
    have him : (Q.effect y₁ * ρ).trace.im = 0 :=
      (Complex.nonneg_iff.mp ((Q.posSemidef y₁).trace_mul_nonneg hρ.posSemidef)).2.symm
    exact Complex.ext rfl him
  · simp [povmMeasurementCPTP, diagonalDensityMatrix_eq_diagonal, hy]

/-- **Consequence for Section 6** (`main.tex:738-741`): any classical channel `E(x) = Tr(Q_y ρ_x)`
obtained by measuring `m`-qubit states with a POVM `Q` has `C_max(E) ≤ m`. -/
theorem maxChannelCapacity_povm_qubits_le {X Y : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] {m : ℕ}
    (ρ : X → Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (hρ : ∀ x, IsDensityMatrix (ρ x))
    (Q : POVM Y (Fin m → Bool)) :
    maxChannelCapacity (fun x ↦ Q.measureDensity (ρ x) (hρ x)) ≤ (m : ℝ) := by
  let E : ClassicalChannel X Y := fun x ↦ Q.measureDensity (ρ x) (hρ x)
  have hne : (Set.range fun P : PMF X ↦ maxInfo (channelCQState E P)).Nonempty :=
    ⟨_, ⟨Cslib.Probability.PMF.uniformOfFintype X, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨P, rfl⟩
  have hcq_eq : channelCQState E P = (povmMeasurementCPTP Q).tensorLeft (cqState P ρ) := by
    rw [(povmMeasurementCPTP Q).tensorLeft_cqState, channelCQState_eq_cqState]
    congr 1
    funext x
    exact (povmMeasurementCPTP_apply_isDensityMatrix Q (hρ x)).symm
  change maxInfo (channelCQState E P) ≤ (m : ℝ)
  rw [hcq_eq]
  calc
    maxInfo ((povmMeasurementCPTP Q).tensorLeft (cqState P ρ))
        ≤ maxInfo (cqState P ρ) := maxInfo_cptp_le P hρ (povmMeasurementCPTP Q)
    _ ≤ Real.logb 2 (Fintype.card (Fin m → Bool)) := maxInfo_cqState_le_logb_card P hρ
    _ = (m : ℝ) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
            Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

end FactTwo

/-! ### Remark 1 (`\label{rmk:cmax}`, `main.tex:441-443`) and Reference Distribution for `C_max` -/

section RemarkOne

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private theorem channelCQState_le_iff_exists_pmf (E : ClassicalChannel X Y) (P : PMF X) (r : ℝ) :
    (∃ σ : Matrix Y Y ℂ, IsDensityMatrix σ ∧
        channelCQState E P ≤ ((2 : ℝ) ^ r) • (partialTraceRight (channelCQState E P) ⊗ₖ σ)) ↔
      ∃ Z : PMF Y, ∀ x ∈ P.support, ∀ y : Y, (E x y).toReal ≤ (2 : ℝ) ^ r * (Z y).toReal := by
  have hρ : ∀ x, IsDensityMatrix (diagonalDensityMatrix (E x)) :=
    fun x ↦ isDensityMatrix_diagonalDensityMatrix (E x)
  rw [channelCQState_eq_cqState, partialTraceRight_cqState P hρ]
  constructor
  · rintro ⟨σ, hσ, hle⟩
    have hdiag_nn (y : Y) : 0 ≤ (σ y y).re :=
      (Complex.nonneg_iff.mp (hσ.posSemidef.dotProduct_mulVec_nonneg (Pi.single y (1 : ℂ)))).1 |>
        fun h ↦ by
          have hv : star (Pi.single y (1 : ℂ)) ⬝ᵥ (σ *ᵥ Pi.single y (1 : ℂ)) = σ y y := by
            simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          rwa [hv] at h
    have hdiag_sum : ∑ y : Y, (σ y y).re = 1 := by
      have hre := congrArg Complex.re hσ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using hre
    let Z : PMF Y := PMF.ofFintype (fun y ↦ ENNReal.ofReal (σ y y).re) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hdiag_nn y), hdiag_sum, ENNReal.ofReal_one]
    refine ⟨Z, fun x hx y ↦ ?_⟩
    have hpx_pos : 0 < (P x).toReal := ENNReal.toReal_pos hx (P.apply_ne_top x)
    have hdiff := Matrix.le_iff.mp hle
    have hnn := (Complex.nonneg_iff.mp
      (hdiff.dotProduct_mulVec_nonneg (Pi.single (x, y) (1 : ℂ)))).1
    have hval :
        star (Pi.single (x, y) (1 : ℂ)) ⬝ᵥ
            ((((2 : ℝ) ^ r) • (diagonalDensityMatrix P ⊗ₖ σ) -
                cqState P fun x ↦ diagonalDensityMatrix (E x)) *ᵥ
              Pi.single (x, y) (1 : ℂ)) =
          ((((2 : ℝ) ^ r : ℝ) : ℂ) * ((P x).toReal : ℂ) * σ y y) -
            ((P x).toReal : ℂ) * ((E x y).toReal : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, cqState_apply,
        diagonalDensityMatrix_eq_diagonal, Matrix.kroneckerMap_apply, Complex.real_smul, mul_assoc]
    rw [hval, Complex.sub_re] at hnn
    have h1 : ((((2 : ℝ) ^ r : ℝ) : ℂ) * ((P x).toReal : ℂ) * σ y y).re =
        (2 : ℝ) ^ r * (P x).toReal * (σ y y).re := by
      rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    have h2 : (((P x).toReal : ℂ) * ((E x y).toReal : ℂ)).re = (P x).toReal * (E x y).toReal := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h1, h2] at hnn
    have hZ : (Z y).toReal = (σ y y).re := by
      simp [Z, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hdiag_nn y)]
    rw [hZ]
    have hmul : (P x).toReal * (E x y).toReal ≤ (P x).toReal * ((2 : ℝ) ^ r * (σ y y).re) := by
      linarith
    exact le_of_mul_le_mul_left hmul hpx_pos
  · rintro ⟨Z, hZ⟩
    refine ⟨diagonalDensityMatrix Z, isDensityMatrix_diagonalDensityMatrix Z, ?_⟩
    rw [Matrix.le_iff]
    have hdiag :
        ((2 : ℝ) ^ r) • (diagonalDensityMatrix P ⊗ₖ diagonalDensityMatrix Z) -
            cqState P (fun x ↦ diagonalDensityMatrix (E x)) =
          Matrix.diagonal fun p : X × Y ↦
            ((((2 : ℝ) ^ r * (P p.1).toReal * (Z p.2).toReal -
                (P p.1).toReal * (E p.1 p.2).toReal) : ℝ) : ℂ) := by
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      by_cases h : (x₁, y₁) = (x₂, y₂)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp [Matrix.diagonal_apply_eq, cqState_apply, diagonalDensityMatrix_eq_diagonal,
          Matrix.kroneckerMap_apply, Complex.real_smul]
        ring
      · rw [Matrix.diagonal_apply_ne _ h, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.kroneckerMap_apply, cqState_apply]
        by_cases hx : x₁ = x₂
        · subst hx
          have hy : y₁ ≠ y₂ := fun hy ↦ h (Prod.ext rfl hy)
          simp [diagonalDensityMatrix_eq_diagonal, Matrix.diagonal_apply_ne _ hy]
        · simp [diagonalDensityMatrix_eq_diagonal, hx]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro ⟨x, y⟩
    refine Complex.zero_le_real.mpr ?_
    by_cases hx : x ∈ P.support
    · have hxy := hZ x hx y
      have hpx : 0 ≤ (P x).toReal := ENNReal.toReal_nonneg
      nlinarith
    · simp [(P.apply_eq_zero_iff x).mpr hx]

/-- **Remark 1** (`\label{rmk:cmax}`, `main.tex:441-443`): for a classical channel `E`,
`I_max(X : Y)` depends only on the support of `P_X`. -/
theorem maxInfo_channelCQState_eq_of_support_eq (E : ClassicalChannel X Y) {P₁ P₂ : PMF X}
    (hsupp : P₁.support = P₂.support) :
    maxInfo (channelCQState E P₁) = maxInfo (channelCQState E P₂) := by
  rw [maxInfo_eq_sInf, maxInfo_eq_sInf]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, channelCQState_le_iff_exists_pmf, hsupp]

/-- Monotonicity of `I_max(X : Y)` in the support of the input distribution `P_X`. -/
theorem maxInfo_channelCQState_mono_support [Nonempty Y] (E : ClassicalChannel X Y)
    {P₁ P₂ : PMF X} (hsupp : P₁.support ⊆ P₂.support) :
    maxInfo (channelCQState E P₁) ≤ maxInfo (channelCQState E P₂) := by
  have hcq₁ : IsDensityMatrix (channelCQState E P₁) :=
    isDensityMatrix_cqState P₁ fun x ↦ isDensityMatrix_diagonalDensityMatrix (E x)
  have hcq₂ : IsDensityMatrix (channelCQState E P₂) :=
    isDensityMatrix_cqState P₂ fun x ↦ isDensityMatrix_diagonalDensityMatrix (E x)
  obtain ⟨σ, hσ, hle⟩ := exists_densityMatrix_maxInfo_eq hcq₂
  obtain ⟨Z, hZ⟩ := (channelCQState_le_iff_exists_pmf E P₂ _).mp ⟨σ, hσ, hle⟩
  obtain ⟨σ', hσ', hle'⟩ := (channelCQState_le_iff_exists_pmf E P₁ _).mpr
    ⟨Z, fun x hx y ↦ hZ x (hsupp hx) y⟩
  exact maxInfo_le_of_witness hcq₁ hσ' hle'

/-- Max channel capacity `C_max(E)` is achieved by the uniform input distribution (or any
full-support input distribution) (`main.tex:441-443, 485`). -/
theorem maxChannelCapacity_eq_uniform [Nonempty X] [Nonempty Y] (E : ClassicalChannel X Y) :
    maxChannelCapacity E =
      maxInfo (channelCQState E (Cslib.Probability.PMF.uniformOfFintype X)) := by
  have hU_supp : (Cslib.Probability.PMF.uniformOfFintype X).support = Set.univ := by
    ext x
    simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  have hne : (Set.range fun P : PMF X ↦ maxInfo (channelCQState E P)).Nonempty :=
    ⟨_, ⟨Cslib.Probability.PMF.uniformOfFintype X, rfl⟩⟩
  have hbdd : BddAbove (Set.range fun P : PMF X ↦ maxInfo (channelCQState E P)) := by
    refine ⟨maxInfo (channelCQState E (Cslib.Probability.PMF.uniformOfFintype X)), ?_⟩
    rintro _ ⟨P, rfl⟩
    exact maxInfo_channelCQState_mono_support E (by rw [hU_supp]; exact Set.subset_univ _)
  apply le_antisymm
  · exact csSup_le hne fun _ ⟨P, hP⟩ ↦ hP ▸
      maxInfo_channelCQState_mono_support E (by rw [hU_supp]; exact Set.subset_univ _)
  · exact le_csSup hbdd ⟨Cslib.Probability.PMF.uniformOfFintype X, rfl⟩

/-- Nonnegativity of `maxChannelCapacity E`. -/
theorem maxChannelCapacity_nonneg [Nonempty X] [Nonempty Y] (E : ClassicalChannel X Y) :
    0 ≤ maxChannelCapacity E := by
  rw [maxChannelCapacity_eq_uniform]
  exact maxInfo_nonneg
    (isDensityMatrix_cqState _ fun x ↦ isDensityMatrix_diagonalDensityMatrix (E x))

/-- Existence of a classical reference distribution `Z : PMF Y` realizing `C_max(E)` simultaneously
for all inputs `x ∈ X` (`main.tex:485`, classical attainment from `main.tex:337`). -/
theorem exists_refDist_maxChannelCapacity [Nonempty X] [Nonempty Y] (E : ClassicalChannel X Y) :
    ∃ Z : PMF Y, ∀ x : X, ∀ y : Y,
      (E x y).toReal ≤ (2 : ℝ) ^ maxChannelCapacity E * (Z y).toReal := by
  rw [maxChannelCapacity_eq_uniform]
  have hcq : IsDensityMatrix (channelCQState E (Cslib.Probability.PMF.uniformOfFintype X)) :=
    isDensityMatrix_cqState _ fun x ↦ isDensityMatrix_diagonalDensityMatrix (E x)
  obtain ⟨σ, hσ, hle⟩ := exists_densityMatrix_maxInfo_eq hcq
  obtain ⟨Z, hZ⟩ := (channelCQState_le_iff_exists_pmf E _ _).mp ⟨σ, hσ, hle⟩
  refine ⟨Z, fun x y ↦ hZ x ?_ y⟩
  simp [Cslib.Probability.PMF.uniformOfFintype_apply]

end RemarkOne

end Papers.arxiv_2506_01903
