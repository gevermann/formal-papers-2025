module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi and Jyamira Oppekepenguin,
   "Spectral decomposition of power-bounded operators: The finite spectrum case",
   arXiv:2501.02769, https://arxiv.org/abs/2501.02769 (2025-01-06).
   Original paper copyright (c) 2025 Shiho Oi and Jyamira Oppekepenguin, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.Spectral.RieszPerturbation
public import Papers.arxiv_2501_02769.GelfandTheorem
public import Papers.arxiv_2501_02769.LagrangeProjection

/-!
# Spectral Decomposition of Two-Sided Power-Bounded Operators (`arXiv:2501.02769`)

Formalization of Section 3 of Shiho Oi and Jyamira Oppekepenguin, *Spectral decomposition of
power-bounded operators: The finite spectrum case* (`arXiv:2501.02769`,
`main.tex`), covering:

- The Riesz projection contour formula and a counterexample + repair for the integrand sign
  `(T - w I)⁻¹` vs `(w I - T)⁻¹`;
- The generalization of the Koehler–Rosenthal theorem to two-sided power-bounded operators;
- Spectral decomposition of invertible two-sided power-bounded operators with finite spectrum;
- Algebraicity and the annihilating nodal product for two-sided power-bounded operators with
  finite spectrum (final unlabelled corollary).

## Main declarations

- Riesz contour sign check and repair:
  `Papers.arxiv_2501_02769.literalRieszIntegral`,
  `Papers.arxiv_2501_02769.literalRieszIntegral_def`,
  `Papers.arxiv_2501_02769.literalRieszIntegral_eq_neg_rieszProjection`,
  `Papers.arxiv_2501_02769.literalRieszIntegral_counterexample`,
  `Papers.arxiv_2501_02769.rieszProjection_eq_contourIntegral_resolvent`.
- Koehler–Rosenthal theorem and spectral decomposition:
  `Papers.arxiv_2501_02769.isIsolatedSpectralPoint_toPMap_top_iff`,
  `Papers.arxiv_2501_02769.isIsolatedSpectralPoint_toPMap_top_of_finite`,
  `Papers.arxiv_2501_02769.isSimpleSpectralPole_of_isTwoSidedPowerBounded_of_isIsolated`,
  `Papers.arxiv_2501_02769.koehlerRosenthal_of_isTwoSidedPowerBounded`,
  `Papers.arxiv_2501_02769.eq_pointRieszProjection_of_spectralProjections`,
  `Papers.arxiv_2501_02769.isTwoSidedPowerBounded_iff_spectralProjections`,
  `Papers.arxiv_2501_02769.spectralDecomposition_of_finite_spectrum`,
  `Papers.arxiv_2501_02769.isAlgebraic_of_isTwoSidedPowerBounded_of_finite_spectrum`.

## Source correspondence

`main.tex`, Section 3:
- Riesz projection definition (lines 331–342, 357, 416):
  `Papers.arxiv_2501_02769.literalRieszIntegral`,
  `Papers.arxiv_2501_02769.literalRieszIntegral_counterexample`,
  `Papers.arxiv_2501_02769.rieszProjection_eq_contourIntegral_resolvent`.
- Theorem `\label{KR}` (lines 345–375):
  `Papers.arxiv_2501_02769.koehlerRosenthal_of_isTwoSidedPowerBounded` (and
  `Papers.arxiv_2501_02769.isSimpleSpectralPole_of_isTwoSidedPowerBounded_of_isIsolated`).
- Corollary `\label{sd}` (lines 377–397):
  `Papers.arxiv_2501_02769.spectralDecomposition_of_finite_spectrum`,
  `Papers.arxiv_2501_02769.isTwoSidedPowerBounded_iff_spectralProjections`.
- Unlabelled Corollary (lines 470–475):
  `Papers.arxiv_2501_02769.isAlgebraic_of_isTwoSidedPowerBounded_of_finite_spectrum`.

## Formalization Notes

Under standard positive (counterclockwise) Cauchy contour orientation (`windingNumber = 1`), the
integrand `(T - w I)⁻¹` written in Section 3 (Definition on lines 335–337, Theorem `\label{KR}`
proof on line 357, and Corollary `\label{sd}` proof on line 416) equals `-(w I - T)⁻¹` and yields
`-P_σ` rather than the idempotent Riesz projection `P_σ` (see `literalRieszIntegral_counterexample`
for `X = ℂ`, `T = I`, and `circleCycle 1 (1 / 2)` where the literal integral evaluates to `-I`).
Replacing the integrand with `(w I - T)⁻¹` (`LinearPMap.rieszProjection`) restores idempotence,
`∑ Q_j = I`, and all downstream results. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2501_02769

open ContinuousLinearMap Filter Metric Set TauCeti.Contour Topology
open scoped Real

/-! ### Riesz Projection Integrand Sign Discrepancy and Repair -/

section RieszSign

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Contour integral `(2πi)⁻¹ • ∮_C (T - w • 1)⁻¹ dw` matching the literal integrand in Section 3
of the manuscript. -/
noncomputable def literalRieszIntegral (T : X →L[ℂ] X) (C : Cycle) : X →L[ℂ] X :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    Cycle.integral (fun w ↦ Ring.inverse (T - algebraMap ℂ (X →L[ℂ] X) w)) C

theorem literalRieszIntegral_def (T : X →L[ℂ] X) (C : Cycle) :
    literalRieszIntegral T C =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun w ↦ Ring.inverse (T - algebraMap ℂ (X →L[ℂ] X) w)) C :=
  rfl

private lemma ring_inverse_sub_algebraMap_eq_neg_resolvent {T : X →L[ℂ] X} {w : ℂ}
    (hw : w ∈ _root_.resolventSet ℂ T) :
    Ring.inverse (T - algebraMap ℂ (X →L[ℂ] X) w) = -(T.toLinearMap.toPMap ⊤).resolvent w := by
  have hneg : T - algebraMap ℂ (X →L[ℂ] X) w = ((-hw.unit : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) := by
    rw [Units.val_neg, hw.unit_spec, neg_sub]
  rw [hneg, Ring.inverse_unit, inv_neg, Units.val_neg, T.resolvent_toPMap_top hw,
    _root_.spectrum.resolvent_eq hw]

/-- On any cycle in the resolvent set of `T`, `literalRieszIntegral T C` equals the negative of
`LinearPMap.rieszProjection`. -/
theorem literalRieszIntegral_eq_neg_rieszProjection {T : X →L[ℂ] X} {C : Cycle}
    (hC : C.IsIn (_root_.resolventSet ℂ T)) :
    literalRieszIntegral T C = -(T.toLinearMap.toPMap ⊤).rieszProjection C := by
  rw [literalRieszIntegral_def, LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def,
    ← smul_neg]
  congr 1
  have hcongr : Cycle.integral (fun w ↦ Ring.inverse (T - algebraMap ℂ (X →L[ℂ] X) w)) C =
      Cycle.integral (fun w ↦ (-1 : ℂ) • ((1 : ℂ) • (T.toLinearMap.toPMap ⊤).resolvent w)) C :=
    Cycle.integral_congr fun w hw ↦ by
      rw [ring_inverse_sub_algebraMap_eq_neg_resolvent (Cycle.isIn_iff.mp hC hw),
        one_smul, neg_one_smul]
  rw [hcongr, Cycle.integral_smul, neg_one_smul]

/-- Repaired Riesz projection contour integral with integrand `(w • 1 - T)⁻¹`
(`_root_.resolvent`). -/
theorem rieszProjection_eq_contourIntegral_resolvent {T : X →L[ℂ] X} {C : Cycle}
    (hC : C.IsIn (_root_.resolventSet ℂ T)) :
    (T.toLinearMap.toPMap ⊤).rieszProjection C =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun w ↦ Ring.inverse (algebraMap ℂ (X →L[ℂ] X) w - T)) C := by
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]
  congr 1
  refine Cycle.integral_congr fun w hw ↦ ?_
  have hwR := Cycle.isIn_iff.mp hC hw
  rw [one_smul, T.resolvent_toPMap_top hwR, _root_.spectrum.resolvent_eq hwR]
  exact (Ring.inverse_unit hwR.unit).symm.trans (congrArg Ring.inverse hwR.unit_spec)

/-- Counterexample to the literal integrand `(T - w I)⁻¹` under positive contour orientation:
on `X = ℂ`, `T = 1 : ℂ →L[ℂ] ℂ` is two-sided power bounded with spectrum `{1}` and spectral cycle
`C := circleCycle 1 (1 / 2)` isolating `{1}` from `∅`, yet `literalRieszIntegral T C = -1`, which
is neither idempotent nor equal to `1`. -/
theorem literalRieszIntegral_counterexample :
    let T : ℂ →L[ℂ] ℂ := 1
    let C : Cycle := circleCycle 1 (1 / 2)
    IsTwoSidedPowerBounded T ∧
      spectrum ℂ T = {1} ∧
      (T.toLinearMap.toPMap ⊤).IsSpectralCycle {1} C ∧
      literalRieszIntegral T C = -1 ∧
      literalRieszIntegral T C * literalRieszIntegral T C ≠ literalRieszIntegral T C ∧
      literalRieszIntegral T C ≠ 1 := by
  intro T C
  have hT_pb : IsTwoSidedPowerBounded T := by
    refine ⟨1, rfl, 1, Set.forall_mem_range.mpr fun n ↦ ?_⟩
    rw [one_zpow, Units.val_one, norm_one]
  have hspec : spectrum ℂ T = {1} := by
    ext z
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_singleton_iff]
    constructor
    · intro hnot
      by_contra hne
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hunit : IsUnit ((z - 1) • T) := by
        simpa [T, Algebra.algebraMap_eq_smul_one] using
          (IsUnit.mk0 (z - 1) hsub).map (algebraMap ℂ (ℂ →L[ℂ] ℂ))
      have heq : z • T - T = (z - 1) • T := by module
      exact hnot (heq ▸ hunit)
    · rintro rfl
      dsimp only [T]
      rw [one_smul, sub_self]
      exact not_isUnit_zero
  have hiso : Metric.ball (1 : ℂ) 1 ∩ (T.toLinearMap.toPMap ⊤).spectrum = {1} := by
    rw [T.spectrum_toPMap_top, hspec]
    ext z
    simp [Metric.mem_ball]
  have hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {1} C :=
    LinearPMap.isSpectralCycle_circleCycle hiso (by norm_num) (by norm_num)
  have hC_full : (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) C := by
    simpa [hspec] using hC
  have hC_res : C.IsIn (_root_.resolventSet ℂ T) := Cycle.isIn_iff.mpr fun w hw ↦
    (T.mem_resolventSet_toPMap_top_iff w).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hw)
  have hP1 : (T.toLinearMap.toPMap ⊤).rieszProjection C = 1 :=
    rieszProjection_spectrum_eq_one hC_full
  have hlit : literalRieszIntegral T C = -1 := by
    rw [literalRieszIntegral_eq_neg_rieszProjection hC_res, hP1]
  refine ⟨hT_pb, hspec, hC, hlit, ?_, ?_⟩
  · rw [hlit]
    intro heq
    have h1 := DFunLike.congr_fun heq (1 : ℂ)
    norm_num at h1
  · rw [hlit]
    intro heq
    have h1 := DFunLike.congr_fun heq (1 : ℂ)
    norm_num at h1

end RieszSign

/-! ### Bridges Between Topological Spectral Isolation, Eigenspaces, and `LinearPMap` -/

section Bridges

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A scalar `lam` is an isolated spectral point of `T.toLinearMap.toPMap ⊤` if and only if
`lam ∈ spectrum ℂ T` and `lam` is not an accumulation point of `spectrum ℂ T`. -/
theorem isIsolatedSpectralPoint_toPMap_top_iff (T : X →L[ℂ] X) (lam : ℂ) :
    (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint lam ↔
      lam ∈ spectrum ℂ T ∧ ¬ AccPt lam (𝓟 (spectrum ℂ T)) := by
  rw [LinearPMap.isIsolatedSpectralPoint_iff]
  simp_rw [T.spectrum_toPMap_top]
  constructor
  · rintro ⟨r, hr, hball⟩
    have hlam : lam ∈ spectrum ℂ T := (hball.symm ▸ Set.mem_singleton lam).2
    refine ⟨hlam, fun hacc ↦ ?_⟩
    have hdisj : Disjoint (𝓝[≠] lam) (𝓟 (spectrum ℂ T)) := by
      rw [Filter.disjoint_principal_right, Metric.mem_nhdsWithin_iff]
      refine ⟨r, hr, fun z ⟨hzB, hz_ne⟩ hzS ↦ ?_⟩
      exact hz_ne (hball ▸ ⟨hzB, hzS⟩)
    exact hacc.ne (_root_.disjoint_iff.mp hdisj)
  · rintro ⟨hlam, hnot⟩
    rw [AccPt, not_neBot, ← _root_.disjoint_iff, Filter.disjoint_principal_right,
      Metric.mem_nhdsWithin_iff] at hnot
    obtain ⟨r, hr, hsub⟩ := hnot
    refine ⟨r, hr, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzB, hzS⟩
      by_contra hne
      exact hsub ⟨hzB, hne⟩ hzS
    · rintro rfl
      exact ⟨Metric.mem_ball_self hr, hlam⟩

/-- Every element of a finite spectrum is an isolated spectral point. -/
theorem isIsolatedSpectralPoint_toPMap_top_of_finite (T : X →L[ℂ] X)
    (hfin : (spectrum ℂ T).Finite) {lam : ℂ} (hlam : lam ∈ spectrum ℂ T) :
    (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint lam := by
  rw [LinearPMap.isIsolatedSpectralPoint_iff]
  have hcl : _root_.IsClosed (spectrum ℂ T \ {lam}) := hfin.sdiff.isClosed
  have hopen : IsOpen (spectrum ℂ T \ {lam})ᶜ := hcl.isOpen_compl
  have hmem : lam ∈ (spectrum ℂ T \ {lam})ᶜ := fun h ↦ h.2 rfl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen lam hmem
  refine ⟨r, hr, ?_⟩
  rw [T.spectrum_toPMap_top]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hzB, hzS⟩
    by_contra hne
    exact hball hzB ⟨hzS, hne⟩
  · rintro rfl
    exact ⟨Metric.mem_ball_self hr, hlam⟩

private lemma eigenspace_eq_map_toPMap_top_ker (T : X →L[ℂ] X) (lam : ℂ) :
    Submodule.map (T.toLinearMap.toPMap ⊤).domain.subtype
        (LinearMap.ker (lam • (T.toLinearMap.toPMap ⊤).domain.subtype -
          (T.toLinearMap.toPMap ⊤).toFun)) =
      Module.End.eigenspace T.toLinearMap lam := by
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    Submodule.coe_subtype, sub_eq_zero, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨⟨y, _⟩, hy, rfl⟩
    exact hy.symm
  · intro hx
    exact ⟨⟨x, Submodule.mem_top⟩, hx.symm, rfl⟩

end Bridges

/-! ### Generalization of the Koehler–Rosenthal Theorem -/

section KoehlerRosenthal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- If `T` is two-sided power bounded and `lam` is an isolated point of `spectrum ℂ T`, then the
restriction `LinearPMap.spectralPartOnRange hC` is two-sided power bounded with norm powers bounded
by those of `T`. -/
private lemma isTwoSidedPowerBounded_spectralPartOnRange {T : X →L[ℂ] X}
    (hT : IsTwoSidedPowerBounded T) {lam : ℂ}
    (hiso : (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint lam)
    {C : Cycle} (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {lam} C) :
    IsTwoSidedPowerBounded (LinearPMap.spectralPartOnRange hC) := by
  let P := (T.toLinearMap.toPMap ⊤).rieszProjection C
  let M := LinearMap.range P.toLinearMap
  let T_M : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC
  have : CompleteSpace M := (LinearPMap.isClosed_range_rieszProjection hC).completeSpace_coe
  have hspec_TM : spectrum ℂ T_M = {lam} := LinearPMap.spectrum_spectralPartOnRange hC
  have hlam_mem : lam ∈ spectrum ℂ T := by
    simpa [T.spectrum_toPMap_top] using hiso.mem_spectrum
  have hlam_norm : ‖lam‖ = 1 := norm_eq_one_of_mem_spectrum_of_isTwoSidedPowerBounded hT hlam_mem
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp (hlam_norm ▸ one_ne_zero)
  have hunit_TM : IsUnit T_M := by
    rw [← _root_.spectrum.zero_notMem_iff ℂ, hspec_TM, Set.mem_singleton_iff]
    exact hlam_ne.symm
  obtain ⟨u_M, hu_M⟩ := hunit_TM
  obtain ⟨B, _, hB⟩ := hT.exists_norm_zpow_le
  obtain ⟨u, hu, _⟩ := hT
  have hTM_coe : ∀ y : M, (T_M y : X) = T (y : X) := fun y ↦
    LinearPMap.coe_spectralPartOnRange_apply hC y
  have hpow_nat : ∀ (n : ℕ) (y : M),
      (((u_M ^ n : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y : X) =
        ((u ^ n : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) (y : X) := by
    intro n
    induction n with
    | zero =>
      intro y
      simp
    | succ n ih =>
      intro y
      rw [pow_succ', Units.val_mul, hu_M]
      change (T_M (((u_M ^ n : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y) : X) = _
      rw [hTM_coe, ih]
      rw [pow_succ', Units.val_mul, hu]
      rfl
  have hinv_coe : ∀ y : M,
      (((u_M⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y : X) =
        ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) (y : X) := by
    intro y
    have hmul : T ((((u_M⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y : M) : X) = (y : X) := by
      rw [← hTM_coe, ← hu_M]
      change (((u_M * u_M⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y : X) = (y : X)
      simp
    calc (((u_M⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y : X)
        = (((u⁻¹ * u : (X →L[ℂ] X)ˣ) : X →L[ℂ] X))
            ((((u_M⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y : M) : X) := by simp
      _ = ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X)
            (T ((((u_M⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y : M) : X)) := by
          rw [Units.val_mul, hu]
          rfl
      _ = ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) (y : X) := by rw [hmul]
  have hinv_pow_nat : ∀ (n : ℕ) (y : M),
      (((u_M⁻¹ ^ n : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y : X) =
        ((u⁻¹ ^ n : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) (y : X) := by
    intro n
    induction n with
    | zero =>
      intro y
      simp
    | succ n ih =>
      intro y
      rw [pow_succ', Units.val_mul]
      change (((u_M⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M)
          (((u_M⁻¹ ^ n : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y) : X) = _
      rw [hinv_coe, ih, pow_succ', Units.val_mul]
      rfl
  have hzpow_coe : ∀ (n : ℤ) (y : M),
      (((u_M ^ n : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y : X) =
        ((u ^ n : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) (y : X) := by
    intro n y
    cases n with
    | ofNat k =>
      simpa using hpow_nat k y
    | negSucc k =>
      simpa [zpow_negSucc, ← inv_pow] using hinv_pow_nat (k + 1) y
  refine ⟨u_M, hu_M, B, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  refine opNorm_le_bound _ ((norm_nonneg ((u ^ n : (X →L[ℂ] X)ˣ) : X →L[ℂ] X)).trans (hB u hu n))
    fun y ↦ ?_
  change ‖(((u_M ^ n : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y : X)‖ ≤ B * ‖(y : X)‖
  rw [hzpow_coe n y]
  exact (((u ^ n : (X →L[ℂ] X)ˣ) : X →L[ℂ] X).le_opNorm (y : X)).trans
    (mul_le_mul_of_nonneg_right (hB u hu n) (norm_nonneg _))

/-- If `T` is two-sided power bounded and `lam` is an isolated point of `spectrum ℂ T`, then `lam`
is a simple spectral pole of `T.toLinearMap.toPMap ⊤`. -/
theorem isSimpleSpectralPole_of_isTwoSidedPowerBounded_of_isIsolated {T : X →L[ℂ] X}
    (hT : IsTwoSidedPowerBounded T) {lam : ℂ}
    (hiso : (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint lam) :
    (T.toLinearMap.toPMap ⊤).IsSimpleSpectralPole lam := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  let M := LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  have : CompleteSpace M := (LinearPMap.isClosed_range_rieszProjection hC).completeSpace_coe
  have hTM_pb := isTwoSidedPowerBounded_spectralPartOnRange hT hiso hC
  have hTM_eq : LinearPMap.spectralPartOnRange hC = lam • (1 : M →L[ℂ] M) :=
    eq_smul_one_of_isTwoSidedPowerBounded_of_spectrum_eq_singleton hTM_pb
      (LinearPMap.spectrum_spectralPartOnRange hC)
  exact (LinearPMap.isSimpleSpectralPole_iff_spectralPartOnRange_eq_smul hiso hC).mpr hTM_eq

/-- **Generalization of the Koehler–Rosenthal theorem**: for a two-sided power-bounded operator
`T : X →L[ℂ] X` on a complex Banach space and an isolated point `lam` of `spectrum ℂ T`, `lam` is an
eigenvalue of `T`, the eigenspace of `T` corresponding to `lam` is the range of the Riesz
projection `P := (T.toLinearMap.toPMap ⊤).pointRieszProjection lam`, and
`LinearMap.ker P.toLinearMap` is a `T`-invariant complement. -/
theorem koehlerRosenthal_of_isTwoSidedPowerBounded {T : X →L[ℂ] X} (hT : IsTwoSidedPowerBounded T)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ T) (hiso : ¬ AccPt lam (𝓟 (spectrum ℂ T))) :
    let P := (T.toLinearMap.toPMap ⊤).pointRieszProjection lam
    Module.End.HasEigenvalue T.toLinearMap lam ∧
      LinearMap.range P.toLinearMap = Module.End.eigenspace T.toLinearMap lam ∧
      IsCompl (LinearMap.range P.toLinearMap) (LinearMap.ker P.toLinearMap) ∧
      (∀ x ∈ LinearMap.range P.toLinearMap, T x ∈ LinearMap.range P.toLinearMap) ∧
      (∀ x ∈ LinearMap.ker P.toLinearMap, T x ∈ LinearMap.ker P.toLinearMap) := by
  have hiso' : (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint lam :=
    (isIsolatedSpectralPoint_toPMap_top_iff T lam).mpr ⟨hlam, hiso⟩
  have hsp := isSimpleSpectralPole_of_isTwoSidedPowerBounded_of_isIsolated hT hiso'
  obtain ⟨C, hC⟩ := hiso'.exists_isSpectralCycle
  have hP_eq : (T.toLinearMap.toPMap ⊤).pointRieszProjection lam =
      (T.toLinearMap.toPMap ⊤).rieszProjection C :=
    LinearPMap.pointRieszProjection_eq_rieszProjection hiso' hC
  have hrange : LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection lam).toLinearMap =
      Module.End.eigenspace T.toLinearMap lam := by
    rw [(LinearPMap.isSimpleSpectralPole_iff_range_eq_eigenspace hiso').mp hsp]
    exact eigenspace_eq_map_toPMap_top_ker T lam
  have heig : Module.End.HasEigenvalue T.toLinearMap lam := by
    rw [Module.End.hasEigenvalue_iff, ← hrange]
    intro hbot
    have hP0 : (T.toLinearMap.toPMap ⊤).pointRieszProjection lam = 0 := by
      ext x
      have hx : ((T.toLinearMap.toPMap ⊤).pointRieszProjection lam) x ∈
          (⊥ : Submodule ℂ X) := hbot ▸ ⟨x, rfl⟩
      simpa using hx
    exact LinearPMap.pointRieszProjection_ne_zero hiso' hP0
  have hcompl : IsCompl
      (LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection lam).toLinearMap)
      (LinearMap.ker ((T.toLinearMap.toPMap ⊤).pointRieszProjection lam).toLinearMap) := by
    rw [hP_eq]
    exact LinearPMap.isCompl_range_ker_rieszProjection hC
  have hinv_range : ∀ x ∈ LinearMap.range
      ((T.toLinearMap.toPMap ⊤).pointRieszProjection lam).toLinearMap,
      T x ∈ LinearMap.range
        ((T.toLinearMap.toPMap ⊤).pointRieszProjection lam).toLinearMap := by
    intro x hx
    rw [hrange, Module.End.mem_eigenspace_iff] at hx ⊢
    change T (T x) = lam • T x
    change T x = lam • x at hx
    rw [hx, map_smul, hx]
  have hinv_ker : ∀ x ∈ LinearMap.ker
      ((T.toLinearMap.toPMap ⊤).pointRieszProjection lam).toLinearMap,
      T x ∈ LinearMap.ker
        ((T.toLinearMap.toPMap ⊤).pointRieszProjection lam).toLinearMap := by
    intro x hx
    rw [hP_eq] at hx ⊢
    exact (LinearPMap.isInvariant_ker_rieszProjection hC.isIn_resolventSet).apply_mem
      ⟨x, Submodule.mem_top⟩ hx
  exact ⟨heig, hrange, hcompl, hinv_range, hinv_ker⟩

end KoehlerRosenthal

/-! ### Spectral Decomposition for Finite Spectrum -/

section SpectralDecomposition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma proj_pow_eq_sum {m : ℕ} (T : X →L[ℂ] X) (P : Fin m → (X →L[ℂ] X))
    (lam : Fin m → ℂ) (hT : T = ∑ j, lam j • P j) (hP_idem : ∀ j, P j * P j = P j)
    (hP_orth : ∀ i j, i ≠ j → P i * P j = 0) (hP_sum : (1 : X →L[ℂ] X) = ∑ j, P j) (n : ℕ) :
    T ^ n = ∑ j, lam j ^ n • P j := by
  induction n with
  | zero =>
    simpa [pow_zero] using hP_sum
  | succ n ih =>
    rw [pow_succ, ih, hT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, hP_idem i, ← pow_succ]
    · intro j _ hji
      rw [smul_mul_smul_comm, hP_orth i j hji.symm, smul_zero]
    · simp

omit [CompleteSpace X] in
private lemma isTwoSidedPowerBounded_of_spectralProjections {m : ℕ} {T : X →L[ℂ] X}
    {lam : Fin m → ℂ} (hlam_norm : ∀ j, ‖lam j‖ = 1) (P : Fin m → (X →L[ℂ] X))
    (hT : T = ∑ j, lam j • P j) (hP_idem : ∀ j, P j * P j = P j)
    (hP_orth : ∀ i j, i ≠ j → P i * P j = 0) (hP_sum : (1 : X →L[ℂ] X) = ∑ j, P j) :
    IsTwoSidedPowerBounded T := by
  have hlam_ne : ∀ j, lam j ≠ 0 := fun j ↦ norm_ne_zero_iff.mp (hlam_norm j ▸ one_ne_zero)
  let V : X →L[ℂ] X := ∑ j, (lam j)⁻¹ • P j
  have hmul_V : ∀ (a b : Fin m → ℂ),
      (∑ j, a j • P j) * (∑ j, b j • P j) = ∑ j, (a j * b j) • P j := by
    intro a b
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, hP_idem i]
    · intro j _ hji
      rw [smul_mul_smul_comm, hP_orth i j hji.symm, smul_zero]
    · simp
  have hTV : T * V = 1 := by
    rw [hT, hmul_V]
    trans ∑ j, P j
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_inv_cancel₀ (hlam_ne j), one_smul]
    · exact hP_sum.symm
  have hVT : V * T = 1 := by
    rw [hT, hmul_V]
    trans ∑ j, P j
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inv_mul_cancel₀ (hlam_ne j), one_smul]
    · exact hP_sum.symm
  let u : (X →L[ℂ] X)ˣ := ⟨T, V, hTV, hVT⟩
  refine ⟨u, rfl, ∑ j, ‖P j‖, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  have hV_pow : ∀ k : ℕ, V ^ k = ∑ j, ((lam j)⁻¹) ^ k • P j :=
    proj_pow_eq_sum V P (fun j ↦ (lam j)⁻¹) rfl hP_idem hP_orth hP_sum
  have hpow_zpow : ∀ k : ℤ,
      ((u ^ k : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) = ∑ j, (lam j) ^ k • P j := by
    intro k
    cases k with
    | ofNat m =>
      simpa [u] using proj_pow_eq_sum T P lam hT hP_idem hP_orth hP_sum m
    | negSucc m =>
      have huinv : ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) = V := rfl
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, huinv, hV_pow (m + 1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zpow_negSucc, inv_pow]
  rw [hpow_zpow n]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, norm_zpow, hlam_norm j, one_zpow, one_mul]

private lemma isSpectralCycle_finset_sum_circles {m : ℕ} {T : X →L[ℂ] X} {lam : Fin m → ℂ}
    (hlam : Function.Injective lam)
    (C : Fin m → Cycle) (hC : ∀ j : Fin m, (T.toLinearMap.toPMap ⊤).IsSpectralCycle {lam j} (C j))
    (S : Finset (Fin m)) :
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle (⋃ j ∈ S, {lam j}) (∑ j ∈ S, C j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using LinearPMap.isSpectralCycle_empty_zero (T.toLinearMap.toPMap ⊤)
  | @insert j S hjS ih =>
    rw [Finset.sum_insert hjS, Finset.set_biUnion_insert]
    have hdisj : Disjoint ({lam j} : Set ℂ) (⋃ i ∈ S, {lam i}) := by
      rw [Set.disjoint_left]
      rintro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, not_exists]
      intro i hi heq
      exact hjS (hlam heq ▸ hi)
    exact (hC j).add ih hdisj

private lemma pointRieszProjection_sum_eq_one_and_decomp {m : ℕ} {T : X →L[ℂ] X}
    (hT : IsTwoSidedPowerBounded T) {lam : Fin m → ℂ} (hlam : Function.Injective lam)
    (hspec : spectrum ℂ T = Set.range lam) :
    let Q := fun j : Fin m ↦ (T.toLinearMap.toPMap ⊤).pointRieszProjection (lam j)
    (∀ j : Fin m,
      Module.End.HasEigenvalue T.toLinearMap (lam j) ∧
      LinearMap.range (Q j).toLinearMap = Module.End.eigenspace T.toLinearMap (lam j) ∧
      IsCompl (LinearMap.range (Q j).toLinearMap) (LinearMap.ker (Q j).toLinearMap) ∧
      (∀ x ∈ LinearMap.range (Q j).toLinearMap, T x ∈ LinearMap.range (Q j).toLinearMap) ∧
      (∀ x ∈ LinearMap.ker (Q j).toLinearMap, T x ∈ LinearMap.ker (Q j).toLinearMap)) ∧
      (1 : X →L[ℂ] X) = ∑ j, Q j ∧
      T = ∑ j, lam j • Q j := by
  have hfin : (spectrum ℂ T).Finite := hspec ▸ Set.finite_range lam
  have hiso : ∀ j : Fin m, (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint (lam j) := fun j ↦
    isIsolatedSpectralPoint_toPMap_top_of_finite T hfin (hspec ▸ Set.mem_range_self j)
  let Q : Fin m → (X →L[ℂ] X) := fun j ↦ (T.toLinearMap.toPMap ⊤).pointRieszProjection (lam j)
  have hKR : ∀ j : Fin m,
      Module.End.HasEigenvalue T.toLinearMap (lam j) ∧
      LinearMap.range (Q j).toLinearMap = Module.End.eigenspace T.toLinearMap (lam j) ∧
      IsCompl (LinearMap.range (Q j).toLinearMap) (LinearMap.ker (Q j).toLinearMap) ∧
      (∀ x ∈ LinearMap.range (Q j).toLinearMap, T x ∈ LinearMap.range (Q j).toLinearMap) ∧
      (∀ x ∈ LinearMap.ker (Q j).toLinearMap, T x ∈ LinearMap.ker (Q j).toLinearMap) := by
    intro j
    have hj := (isIsolatedSpectralPoint_toPMap_top_iff T (lam j)).mp (hiso j)
    exact koehlerRosenthal_of_isTwoSidedPowerBounded hT hj.1 hj.2
  have hex : ∀ j : Fin m, ∃ C : Cycle, (T.toLinearMap.toPMap ⊤).IsSpectralCycle {lam j} C :=
    fun j ↦ (hiso j).exists_isSpectralCycle
  classical
  choose C hC using hex
  have hQ_sum : (1 : X →L[ℂ] X) = ∑ j, Q j := by
    have hC_all := isSpectralCycle_finset_sum_circles hlam C hC Finset.univ
    have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin m)), {lam j}) = spectrum ℂ T := by
      rw [hspec]
      ext z
      simp
    rw [hunion] at hC_all
    have h1 : (T.toLinearMap.toPMap ⊤).rieszProjection (∑ j, C j) = 1 :=
      rieszProjection_spectrum_eq_one hC_all
    rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_sum_cycle] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← LinearPMap.rieszProjection_def,
      ← LinearPMap.pointRieszProjection_eq_rieszProjection (hiso j) (hC j)]
  have hTQ : T = ∑ j, lam j • Q j := by
    ext x
    have hx : x = ∑ j, Q j x := by
      calc x = (1 : X →L[ℂ] X) x := rfl
        _ = (∑ j, Q j) x := by rw [hQ_sum]
        _ = ∑ j, Q j x := sum_apply _ _ _
    conv_lhs => rw [hx, map_sum]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heig : Q j x ∈ Module.End.eigenspace T.toLinearMap (lam j) := by
      rw [← (hKR j).2.1]
      exact ⟨x, rfl⟩
    rw [Module.End.mem_eigenspace_iff] at heig
    simpa using heig
  exact ⟨hKR, hQ_sum, hTQ⟩

/-- Uniqueness and invariant-complement property for spectral projection families of finite-spectrum
operators: any family of projections `P : Fin m → (X →L[ℂ] X)` satisfying the spectral
decomposition conditions coincides pointwise with `(T.toLinearMap.toPMap ⊤).pointRieszProjection`
and induces complementary `T`-invariant decompositions `range (P j) ⊕ ker (P j) = X`. -/
theorem eq_pointRieszProjection_of_spectralProjections {m : ℕ} {T : X →L[ℂ] X} {lam : Fin m → ℂ}
    (hlam : Function.Injective lam) (hspec : spectrum ℂ T = Set.range lam)
    {P : Fin m → (X →L[ℂ] X)} (hlam_norm : ∀ j, ‖lam j‖ = 1) (hT : T = ∑ j, lam j • P j)
    (hP_idem : ∀ j, P j * P j = P j)
    (hP_range : ∀ j,
      LinearMap.range (P j).toLinearMap = Module.End.eigenspace T.toLinearMap (lam j))
    (hP_orth : ∀ i j, i ≠ j → P i * P j = 0) (hP_sum : (1 : X →L[ℂ] X) = ∑ j, P j) :
    ∀ j : Fin m, P j = (T.toLinearMap.toPMap ⊤).pointRieszProjection (lam j) ∧
      IsCompl (LinearMap.range (P j).toLinearMap) (LinearMap.ker (P j).toLinearMap) ∧
      (∀ x ∈ LinearMap.range (P j).toLinearMap, T x ∈ LinearMap.range (P j).toLinearMap) ∧
      (∀ x ∈ LinearMap.ker (P j).toLinearMap, T x ∈ LinearMap.ker (P j).toLinearMap) := by
  have hT_pb : IsTwoSidedPowerBounded T :=
    isTwoSidedPowerBounded_of_spectralProjections hlam_norm P hT hP_idem hP_orth hP_sum
  obtain ⟨hKR, _, hTQ⟩ := pointRieszProjection_sum_eq_one_and_decomp hT_pb hlam hspec
  let Q : Fin m → (X →L[ℂ] X) := fun j ↦ (T.toLinearMap.toPMap ⊤).pointRieszProjection (lam j)
  have hPiQi : ∀ i : Fin m, P i * Q i = Q i := fun i ↦ by
    ext x
    have hmem : Q i x ∈ LinearMap.range (P i).toLinearMap := by
      rw [hP_range i, ← (hKR i).2.1]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hmem
    change P i (Q i x) = Q i x
    rw [← hy]
    exact DFunLike.congr_fun (hP_idem i) y
  have hPiQj : ∀ i j : Fin m, i ≠ j → P i * Q j = 0 := fun i j hij ↦ by
    ext x
    have hmem : Q j x ∈ LinearMap.range (P j).toLinearMap := by
      rw [hP_range j, ← (hKR j).2.1]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hmem
    change P i (Q j x) = 0
    rw [← hy]
    exact DFunLike.congr_fun (hP_orth i j hij) y
  have hPQ : ∀ j : Fin m, P j = Q j := by
    intro i
    have hleft : P i * T = lam i • P i := by
      rw [hT, Finset.mul_sum, Finset.sum_eq_single i]
      · rw [mul_smul_comm, hP_idem i]
      · intro j _ hji
        rw [mul_smul_comm, hP_orth i j hji.symm, smul_zero]
      · simp
    have hright : P i * T = lam i • Q i := by
      rw [hTQ, Finset.mul_sum, Finset.sum_eq_single i]
      · rw [mul_smul_comm, hPiQi i]
      · intro j _ hji
        rw [mul_smul_comm, hPiQj i j hji.symm, smul_zero]
      · simp
    have hlam_ne : lam i ≠ 0 := norm_ne_zero_iff.mp (hlam_norm i ▸ one_ne_zero)
    exact smul_right_injective (X →L[ℂ] X) hlam_ne (hleft.symm.trans hright)
  intro j
  refine ⟨hPQ j, ?_, ?_, ?_⟩
  · rw [hPQ j]; exact (hKR j).2.2.1
  · rw [hPQ j]; exact (hKR j).2.2.2.1
  · rw [hPQ j]; exact (hKR j).2.2.2.2

/-- Characterization of two-sided power-boundedness for operators with finite spectrum via
spectral projections onto the eigenspaces. -/
theorem isTwoSidedPowerBounded_iff_spectralProjections {m : ℕ} (T : X →L[ℂ] X)
    {lam : Fin m → ℂ} (hlam : Function.Injective lam) (hspec : spectrum ℂ T = Set.range lam) :
    IsTwoSidedPowerBounded T ↔
      (∀ j : Fin m, ‖lam j‖ = 1) ∧
      ∃ P : Fin m → (X →L[ℂ] X),
        T = ∑ j, lam j • P j ∧
        (∀ j, P j * P j = P j) ∧
        (∀ j, LinearMap.range (P j).toLinearMap = Module.End.eigenspace T.toLinearMap (lam j)) ∧
        (∀ i j, i ≠ j → P i * P j = 0) ∧
        (1 : X →L[ℂ] X) = ∑ j, P j := by
  constructor
  · intro hT
    have hlam_norm : ∀ j : Fin m, ‖lam j‖ = 1 := fun j ↦
      norm_eq_one_of_mem_spectrum_of_isTwoSidedPowerBounded hT (hspec ▸ Set.mem_range_self j)
    have hfin : (spectrum ℂ T).Finite := hspec ▸ Set.finite_range lam
    have hiso : ∀ j : Fin m, (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint (lam j) := fun j ↦
      isIsolatedSpectralPoint_toPMap_top_of_finite T hfin (hspec ▸ Set.mem_range_self j)
    obtain ⟨hKR, hQ_sum, hTQ⟩ := pointRieszProjection_sum_eq_one_and_decomp hT hlam hspec
    let Q : Fin m → (X →L[ℂ] X) := fun j ↦ (T.toLinearMap.toPMap ⊤).pointRieszProjection (lam j)
    have hex : ∀ j : Fin m, ∃ C : Cycle, (T.toLinearMap.toPMap ⊤).IsSpectralCycle {lam j} C :=
      fun j ↦ (hiso j).exists_isSpectralCycle
    classical
    choose C hC using hex
    have hQ_idem : ∀ j, Q j * Q j = Q j := fun j ↦
      LinearPMap.pointRieszProjection_mul_self (hiso j)
    have hQ_orth : ∀ i j, i ≠ j → Q i * Q j = 0 := fun i j hij ↦ by
      dsimp only [Q]
      rw [LinearPMap.pointRieszProjection_eq_rieszProjection (hiso i) (hC i),
        LinearPMap.pointRieszProjection_eq_rieszProjection (hiso j) (hC j)]
      exact LinearPMap.rieszProjection_mul_eq_zero (hC i) (hC j)
        (Set.disjoint_singleton.mpr (hlam.ne hij))
    exact ⟨hlam_norm, Q, hTQ, hQ_idem, fun j ↦ (hKR j).2.1, hQ_orth, hQ_sum⟩
  · rintro ⟨hlam_norm, P, hT, hP_idem, _, hP_orth, hP_sum⟩
    exact isTwoSidedPowerBounded_of_spectralProjections hlam_norm P hT hP_idem hP_orth hP_sum

/-- **Spectral decomposition of power-bounded operators with finite spectrum**:
for an invertible bounded linear operator `T : X →L[ℂ] X` on a complex Banach space whose spectrum
is a finite set `Set.range lam` (with `lam : Fin m → ℂ` injective), `T` has uniformly bounded
integer powers if and only if `‖lam j‖ = 1` for all `j` and `T = ∑ j, lam j • P j` for mutually
orthogonal projections `P j` summing to `1` whose ranges are the eigenspaces of `T`. Moreover,
any such projection family is uniquely the family of point Riesz projections and gives
complementary `T`-invariant subspaces. -/
theorem spectralDecomposition_of_finite_spectrum {m : ℕ} (T : X →L[ℂ] X) (hT : IsUnit T)
    {lam : Fin m → ℂ} (hlam : Function.Injective lam) (hspec : spectrum ℂ T = Set.range lam) :
    (BddAbove (Set.range fun n : ℤ ↦ ‖((hT.unit ^ n : (X →L[ℂ] X)ˣ) : X →L[ℂ] X)‖) ↔
      (∀ j : Fin m, ‖lam j‖ = 1) ∧
      ∃ P : Fin m → (X →L[ℂ] X),
        T = ∑ j, lam j • P j ∧
        (∀ j, P j * P j = P j) ∧
        (∀ j, LinearMap.range (P j).toLinearMap = Module.End.eigenspace T.toLinearMap (lam j)) ∧
        (∀ i j, i ≠ j → P i * P j = 0) ∧
        (1 : X →L[ℂ] X) = ∑ j, P j) ∧
    (∀ P : Fin m → (X →L[ℂ] X),
      (∀ j : Fin m, ‖lam j‖ = 1) →
      T = ∑ j, lam j • P j →
      (∀ j, P j * P j = P j) →
      (∀ j, LinearMap.range (P j).toLinearMap = Module.End.eigenspace T.toLinearMap (lam j)) →
      (∀ i j, i ≠ j → P i * P j = 0) →
      (1 : X →L[ℂ] X) = ∑ j, P j →
      ∀ j : Fin m, P j = (T.toLinearMap.toPMap ⊤).pointRieszProjection (lam j) ∧
        IsCompl (LinearMap.range (P j).toLinearMap) (LinearMap.ker (P j).toLinearMap) ∧
        (∀ x ∈ LinearMap.range (P j).toLinearMap, T x ∈ LinearMap.range (P j).toLinearMap) ∧
        (∀ x ∈ LinearMap.ker (P j).toLinearMap, T x ∈ LinearMap.ker (P j).toLinearMap)) := by
  have hiff_pb :
      BddAbove (Set.range fun n : ℤ ↦ ‖((hT.unit ^ n : (X →L[ℂ] X)ˣ) : X →L[ℂ] X)‖) ↔
        IsTwoSidedPowerBounded T := by
    constructor
    · intro hbdd
      exact ⟨hT.unit, hT.unit_spec, hbdd⟩
    · intro hpb
      exact hpb.bddAbove_norm_zpow hT.unit_spec
  refine ⟨hiff_pb.trans (isTwoSidedPowerBounded_iff_spectralProjections T hlam hspec), ?_⟩
  intro P hlam_norm hTP hP_idem hP_range hP_orth hP_sum j
  exact eq_pointRieszProjection_of_spectralProjections hlam hspec hlam_norm hTP hP_idem hP_range
    hP_orth hP_sum j

end SpectralDecomposition

/-! ### Final Corollary: Algebraicity of Two-Sided Power-Bounded Operators with Finite Spectrum -/

section AlgebraicFiniteSpectrum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Every two-sided power-bounded operator `T : X →L[ℂ] X` on a complex Banach space with finite
spectrum `Set.range lam` (with `lam : Fin m → ℂ` injective) is algebraic over `ℂ` and satisfies
`∏ j, (T - lam j • 1) = 0`. -/
theorem isAlgebraic_of_isTwoSidedPowerBounded_of_finite_spectrum {m : ℕ} {T : X →L[ℂ] X}
    (hT : IsTwoSidedPowerBounded T) {lam : Fin m → ℂ} (hlam : Function.Injective lam)
    (hspec : spectrum ℂ T = Set.range lam) :
    IsAlgebraic ℂ T ∧
      ((List.finRange m).map fun j ↦ T - lam j • (1 : X →L[ℂ] X)).prod = 0 := by
  obtain ⟨_, P, hTP, hP_idem, _, hP_orth, hP_sum⟩ :=
    (isTwoSidedPowerBounded_iff_spectralProjections T hlam hspec).mp hT
  exact isAlgebraic_of_spectralProjections T P hlam hTP hP_idem hP_sum hP_orth

end AlgebraicFiniteSpectrum

end Papers.arxiv_2501_02769
