module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20631.EllipticCurveMeasure
public import Papers.arxiv_2511_20631.SerreTheorem

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Canonical Formal-Group $p$-Adic Analytic $1$-Manifold Structure on Elliptic Curves

Equips `E.toAffine.Point` for a minimal integral elliptic curve $E / K$ over a nonarchimedean local
field with its canonical formal-group $p$-adic analytic $1$-manifold structure, invariant volume
$1$-form, glued `AnalyticVolumeMeasure` matching `ellipticCurveVolumeMeasure K E`, and the
resulting Serre invariant formula (`SerreNumber.tex`, Section 4.2, lines 569–598,
`arXiv:2511.20631`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_20631.ellipticCosetChart`: formal-group chart on each coset $q + E_1(K)$.
* `Papers.arxiv_2511_20631.ellipticPointChartedSpace`,
  `Papers.arxiv_2511_20631.ellipticPoint_hasGroupoid`: $p$-adic analytic $1$-manifold structure.
* `Papers.arxiv_2511_20631.ellipticPointTopForm`,
  `Papers.arxiv_2511_20631.ellipticPointAnalyticVolumeMeasure`,
  `Papers.arxiv_2511_20631.ellipticPointAnalyticVolumeMeasure_measure`: top form and measure
  match with `ellipticCurveVolumeMeasure K E`.
* `Papers.arxiv_2511_20631.serreInvariant_ellipticCurve_eq`:
  $i(E(K)) \equiv [E(K) : E_0(K)] \cdot \lvert \overline{E}_{\mathrm{ns}}(k) \rvert \pmod{q - 1}$.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Pointwise WithZero

namespace Papers.arxiv_2511_20631

open PaperLib

/-! ### Canonical Formal-Group $p$-Adic Analytic $1$-Manifold Structure on $E(K)$ -/

section EllipticPointManifold

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq K]

omit [DecidableEq K] in
private theorem varpi_mul_mem_valBall_iff {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (x : K) :
    (ϖ : K) * x ∈ UnitaryDoubling.valBall K 1 ↔ x ∈ (𝒪[K] : Set K) := by
  by_cases hx0 : x = 0
  · subst hx0; simp [(𝒪[K]).zero_mem]
  · have hmul : (ϖ : K) * x ≠ 0 := mul_ne_zero ϖ.ne_zero hx0
    rw [UnitaryDoubling.mem_valBall_iff_le_toAdd hmul]
    have hunit : Units.mk0 ((ϖ : K) * x) hmul = ϖ * Units.mk0 x hx0 := by ext; rfl
    rw [hunit, map_mul, hϖ, toAdd_mul, toAdd_ofAdd]
    have hxint : x ∈ (𝒪[K] : Set K) ↔
        0 ≤ (TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd := by
      simpa using TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 x hx0)
    rw [hxint]
    omega

omit [DecidableEq K] in
private theorem inv_varpi_mul_mem_integer_of_mem_valBall {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {t : K}
    (ht : t ∈ UnitaryDoubling.valBall K 1) :
    ((ϖ⁻¹ : Kˣ) : K) * t ∈ (𝒪[K] : Set K) := by
  rw [← varpi_mul_mem_valBall_iff K hϖ, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_mul]
  exact ht

private noncomputable def ellipticCosetRep (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    (q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E) : E.toAffine.Point :=
  Function.surjInv QuotientAddGroup.mk_surjective q

private def ellipticCoset (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    (q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E) : Set E.toAffine.Point :=
  {P : E.toAffine.Point | QuotientAddGroup.mk P = q}

private theorem mem_ellipticCoset_iff (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    {q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E} {P : E.toAffine.Point} :
    P ∈ ellipticCoset K E q ↔ QuotientAddGroup.mk P = q :=
  Iff.rfl

private theorem ellipticCoset_eq_image (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    (q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E) :
    ellipticCoset K E q =
      (fun R ↦ ellipticCosetRep K E q + R) ''
        (ellipticKernelOfReduction K E : Set E.toAffine.Point) := by
  ext P
  refine ⟨fun hP ↦ ?_, ?_⟩
  · refine ⟨-ellipticCosetRep K E q + P, ?_, by dsimp only; abel⟩
    exact QuotientAddGroup.eq.mp ((Function.surjInv_eq QuotientAddGroup.mk_surjective q).trans
      ((mem_ellipticCoset_iff K E).mp hP).symm)
  · rintro ⟨R, hR, rfl⟩
    dsimp only [ellipticCosetRep]
    rw [mem_ellipticCoset_iff, QuotientAddGroup.mk_add,
      Function.surjInv_eq QuotientAddGroup.mk_surjective,
      (QuotientAddGroup.eq_zero_iff (N := ellipticKernelOfReduction K E) R).mpr hR, add_zero]

private theorem isClosed_ellipticCoset (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    (q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E) :
    @IsClosed E.toAffine.Point (ellipticPointTopologicalSpace K E) (ellipticCoset K E q) := by
  let _ := ellipticPointTopologicalSpace K E
  let _ := ellipticPoint_t2Space K E
  let _ := ellipticPoint_isTopologicalAddGroup K E
  rw [ellipticCoset_eq_image]
  exact ((isCompact_ellipticKernelOfReduction K E).image
    (continuous_const_add (ellipticCosetRep K E q))).isClosed

private theorem isOpen_ellipticCoset (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    (q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E) :
    @IsOpen E.toAffine.Point (ellipticPointTopologicalSpace K E) (ellipticCoset K E q) := by
  let _ := ellipticPointTopologicalSpace K E
  have hcompl : (ellipticCoset K E q)ᶜ =
      ⋃ q' ∈ ({q}ᶜ : Set (E.toAffine.Point ⧸ ellipticKernelOfReduction K E)),
        ellipticCoset K E q' := by
    ext P
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop,
      mem_ellipticCoset_iff]
    exact ⟨fun h ↦ ⟨QuotientAddGroup.mk P, h, rfl⟩, fun ⟨_q', hq', hmk⟩ ↦ hmk ▸ hq'⟩
  rw [← isClosed_compl_iff, hcompl]
  exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun q' _ ↦ isClosed_ellipticCoset K E q'

private theorem fderiv_id_eventuallyEq_local {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : ℕ} (τPi : TopologicalSpace (Fin n → 𝕜))
    (hτ : (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toUniformSpace.toTopologicalSpace =
      τPi)
    {φ : (Fin n → 𝕜) → (Fin n → 𝕜)} {z : Fin n → 𝕜}
    (hev : φ =ᶠ[@nhds (Fin n → 𝕜) τPi z] id) :
    @fderiv 𝕜 _ (Fin n → 𝕜) _ _ τPi (Fin n → 𝕜) _ _ τPi φ z =
      ContinuousLinearMap.id 𝕜 (Fin n → 𝕜) := by
  have hpi : (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toUniformSpace.toTopologicalSpace =
      @Pi.topologicalSpace (Fin n) (fun _ ↦ 𝕜) (fun _ ↦ inferInstance) := by
    refine TopologicalSpace.ext_nhds fun w ↦ ?_
    rw [nhds_pi]
  cases hτ
  have hev' : φ =ᶠ[𝓝 z] id := by rwa [← hpi]
  simpa only [hpi] using
    (Filter.EventuallyEq.fderiv_eq hev').trans (fderiv_id (𝕜 := 𝕜) (E := Fin n → 𝕜))

omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K] [DecidableEq K] in
private theorem localFieldAddHaar_borel_self : @BorelSpace K _ (borel K) :=
  let _ : MeasurableSpace K := borel K; ⟨rfl⟩

omit [DecidableEq K] in
private theorem localFieldAddHaar_congr_borel {m₁ m₂ : MeasurableSpace K}
    (h₁ : @BorelSpace K _ m₁) (h₂ : @BorelSpace K _ m₂) (s : Set K) :
    (let _ := m₁; let _ := h₁; UnitaryDoubling.localFieldAddHaar K s) =
      (let _ := m₂; let _ := h₂; UnitaryDoubling.localFieldAddHaar K s) := by
  obtain rfl : m₁ = m₂ := (@BorelSpace.measurable_eq K _ m₁ h₁).trans
    (@BorelSpace.measurable_eq K _ m₂ h₂).symm
  cases h₁; cases h₂
  rfl

/-- Canonical formal-group $p$-adic analytic chart on the coset $q + E_1(K) \subseteq E(K)$
mapping `rep q + φ t` (`t ∈ m_K`) to `ϖ⁻¹ * t ∈ 𝒪_K`. -/
noncomputable def ellipticCosetChart (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E) :
    @OpenPartialHomeomorph E.toAffine.Point (Fin 1 → K)
      (ellipticPointTopologicalSpace K E) inferInstance := by
  classical
  let _ := ellipticPointTopologicalSpace K E
  let _ := ellipticPoint_t2Space K E
  let _ := ellipticPoint_isTopologicalAddGroup K E
  let φ := formalGroupEquivKernelOfReduction K E
  let rep := ellipticCosetRep K E q
  have hmem_ker : ∀ {P : E.toAffine.Point}, P ∈ ellipticCoset K E q →
      -rep + P ∈ ellipticKernelOfReduction K E := fun {P} hP ↦
    QuotientAddGroup.eq.mp ((Function.surjInv_eq QuotientAddGroup.mk_surjective q).trans
      ((mem_ellipticCoset_iff K E).mp hP).symm)
  have hmem_ball : ∀ {z : Fin 1 → K}, z ∈ coordBall K 1 0 0 →
      (ϖ : K) * z 0 ∈ UnitaryDoubling.valBall K 1 := fun {z} hz ↦
    (varpi_mul_mem_valBall_iff K hϖ (z 0)).mpr ((coordBall_zero_zero K 1 ▸ hz) 0)
  let toFun : E.toAffine.Point → (Fin 1 → K) := fun P _ ↦
    if hP : -rep + P ∈ ellipticKernelOfReduction K E then
      ((ϖ⁻¹ : Kˣ) : K) * (φ.symm ⟨-rep + P, hP⟩ : K)
    else 0
  let invFun : (Fin 1 → K) → E.toAffine.Point := fun z ↦
    if hz : (ϖ : K) * z 0 ∈ UnitaryDoubling.valBall K 1 then
      rep + (φ ⟨(ϖ : K) * z 0, hz⟩ : E.toAffine.Point)
    else rep
  have hmap_src : ∀ P ∈ ellipticCoset K E q, toFun P ∈ coordBall K 1 0 0 := by
    intro P hP
    rw [coordBall_zero_zero, Set.mem_ofPred_eq]
    intro _
    dsimp only [toFun]
    split_ifs with hker
    · exact inv_varpi_mul_mem_integer_of_mem_valBall K hϖ (φ.symm ⟨-rep + P, hker⟩).2
    · exact absurd (hmem_ker hP) hker
  have hmap_tgt : ∀ z ∈ coordBall K 1 0 0, invFun z ∈ ellipticCoset K E q := by
    intro z hz
    rw [ellipticCoset_eq_image]
    dsimp only [invFun]
    split_ifs with hzb
    · exact ⟨φ ⟨(ϖ : K) * z 0, hzb⟩, (φ _).2, rfl⟩
    · exact absurd (hmem_ball hz) hzb
  have hleft : ∀ P ∈ ellipticCoset K E q, invFun (toFun P) = P := by
    intro P hP
    have hker := hmem_ker hP
    have hto : toFun P 0 = ((ϖ⁻¹ : Kˣ) : K) * (φ.symm ⟨-rep + P, hker⟩ : K) := by
      dsimp only [toFun]
      rw [dite_eq_left hker]
    have hmul : (ϖ : K) * toFun P 0 = (φ.symm ⟨-rep + P, hker⟩ : K) := by
      rw [hto, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    dsimp only [invFun]
    split_ifs with hzb
    · have hsub_eq : (⟨(ϖ : K) * toFun P 0, hzb⟩ : UnitaryDoubling.valBall K 1) =
          φ.symm ⟨-rep + P, hker⟩ := Subtype.ext hmul
      rw [hsub_eq, φ.apply_symm_apply]
      change rep + (-rep + P) = P
      abel
    · exact absurd (hmul ▸ (φ.symm ⟨-rep + P, hker⟩).2) hzb
  have hright : ∀ z ∈ coordBall K 1 0 0, toFun (invFun z) = z := by
    intro z hz
    have hzb := hmem_ball hz
    have hinv : invFun z = rep + (φ ⟨(ϖ : K) * z 0, hzb⟩ : E.toAffine.Point) := by
      dsimp only [invFun]
      rw [dite_eq_left hzb]
    have hsub : -rep + invFun z = (φ ⟨(ϖ : K) * z 0, hzb⟩ : E.toAffine.Point) := by
      rw [hinv]; abel
    have hker : -rep + invFun z ∈ ellipticKernelOfReduction K E := by
      rw [hsub]; exact (φ _).2
    ext i; fin_cases i
    dsimp only [toFun]
    rw [dite_eq_left hker]
    have hpt_eq : (⟨-rep + invFun z, hker⟩ : ellipticKernelOfReduction K E) =
        φ ⟨(ϖ : K) * z 0, hzb⟩ := Subtype.ext hsub
    rw [hpt_eq, φ.symm_apply_apply]
    change ((ϖ⁻¹ : Kˣ) : K) * ((ϖ : K) * z 0) = z 0
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  let e_sub : coordBall K 1 0 0 ≃ ellipticCoset K E q :=
    { toFun := fun z ↦ ⟨invFun z.1, hmap_tgt z.1 z.2⟩
      invFun := fun P ↦ ⟨toFun P.1, hmap_src P.1 P.2⟩
      left_inv := fun z ↦ Subtype.ext (hright z.1 z.2)
      right_inv := fun P ↦ Subtype.ext (hleft P.1 P.2) }
  have hcont_inv_raw : Continuous (fun z : coordBall K 1 0 0 ↦ invFun z.1) := by
    have heq : (fun z : coordBall K 1 0 0 ↦ invFun z.1) = fun z ↦
        rep + (φ ⟨(ϖ : K) * z.1 0, hmem_ball z.2⟩ : E.toAffine.Point) := by
      ext z
      dsimp only [invFun]
      rw [dite_eq_left (hmem_ball z.2)]
    rw [heq]
    have hball_cont : Continuous (fun z : coordBall K 1 0 0 ↦
        (⟨(ϖ : K) * z.1 0, hmem_ball z.2⟩ : UnitaryDoubling.valBall K 1)) :=
      (continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).subtype_mk _
    exact (continuous_const_add rep).comp
      ((continuous_coe_formalGroupEquivKernelOfReduction K E).comp hball_cont)
  have hcont_sub : Continuous e_sub := hcont_inv_raw.subtype_mk _
  have _ : CompactSpace (coordBall K 1 0 0) :=
    isCompact_iff_compactSpace.mp (LocalField.isCompact_coordBall K 1 0 0)
  let h_homeo : coordBall K 1 0 0 ≃ₜ ellipticCoset K E q :=
    Continuous.homeoOfEquivCompactToT2 (f := e_sub) hcont_sub
  have hcont_to : ContinuousOn toFun (ellipticCoset K E q) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (ellipticCoset K E q).domRestrict toFun = Subtype.val ∘ h_homeo.symm := rfl
    rw [hres]
    exact continuous_subtype_val.comp h_homeo.symm.continuous
  have hcont_inv : ContinuousOn invFun (coordBall K 1 0 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcont_inv_raw
  exact
    { toFun := toFun
      invFun := invFun
      source := ellipticCoset K E q
      target := coordBall K 1 0 0
      map_source' := hmap_src
      map_target' := hmap_tgt
      left_inv' := hleft
      right_inv' := hright
      open_source := isOpen_ellipticCoset K E q
      open_target := (isClopen_coordBall K 1 0 0).isOpen
      continuousOn_toFun := hcont_to
      continuousOn_invFun := hcont_inv }

/-- Source of `ellipticCosetChart K E hϖ q`: the coset $\{P \in E(K) \mid [P] = q\}$. -/
@[simp] theorem ellipticCosetChart_source (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E) :
    let _ := ellipticPointTopologicalSpace K E
    (ellipticCosetChart K E hϖ q).source =
      {P : E.toAffine.Point | QuotientAddGroup.mk P = q} := by
  unfold ellipticCosetChart; rfl

/-- Target of `ellipticCosetChart K E hϖ q`: the unit ball `coordBall K 1 0 0`. -/
@[simp] theorem ellipticCosetChart_target (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E) :
    let _ := ellipticPointTopologicalSpace K E
    (ellipticCosetChart K E hϖ q).target = coordBall K 1 0 0 := by
  unfold ellipticCosetChart; rfl

/-- Forward evaluation of `ellipticCosetChart K E hϖ q` on `rep q + φ t`. -/
theorem ellipticCosetChart_apply_add (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E)
    (t : UnitaryDoubling.valBall K 1) :
    let _ := ellipticPointTopologicalSpace K E
    ellipticCosetChart K E hϖ q
      (Function.surjInv QuotientAddGroup.mk_surjective q +
        (formalGroupEquivKernelOfReduction K E t : E.toAffine.Point)) =
      fun _ ↦ ((ϖ⁻¹ : Kˣ) : K) * (t : K) := by
  classical
  dsimp only
  unfold ellipticCosetChart
  dsimp only [ellipticCosetRep]
  let rep := Function.surjInv QuotientAddGroup.mk_surjective q
  let φ := formalGroupEquivKernelOfReduction K E
  have hsub : -rep + (rep + (φ t : E.toAffine.Point)) = (φ t : E.toAffine.Point) := by abel
  have hker : -rep + (rep + (φ t : E.toAffine.Point)) ∈ ellipticKernelOfReduction K E := by
    rw [hsub]; exact (φ t).2
  change (fun _ : Fin 1 ↦ if hP : -rep + (rep + (φ t : E.toAffine.Point)) ∈
      ellipticKernelOfReduction K E then
    ((ϖ⁻¹ : Kˣ) : K) * (φ.symm ⟨-rep + (rep + (φ t : E.toAffine.Point)), hP⟩ : K) else 0) = _
  ext i; fin_cases i
  rw [dite_eq_left hker]
  have hpt : (⟨-rep + (rep + (φ t : E.toAffine.Point)), hker⟩ :
      ellipticKernelOfReduction K E) = φ t := Subtype.ext hsub
  rw [hpt, φ.symm_apply_apply]

/-- Inverse evaluation of `ellipticCosetChart K E hϖ q` on `z ∈ coordBall K 1 0 0`. -/
theorem ellipticCosetChart_symm_of_mem (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E)
    {z : Fin 1 → K} (_ : z ∈ coordBall K 1 0 0)
    (hzb : (ϖ : K) * z 0 ∈ UnitaryDoubling.valBall K 1) :
    let _ := ellipticPointTopologicalSpace K E
    (ellipticCosetChart K E hϖ q).symm z =
      Function.surjInv QuotientAddGroup.mk_surjective q +
        (formalGroupEquivKernelOfReduction K E ⟨(ϖ : K) * z 0, hzb⟩ : E.toAffine.Point) := by
  classical
  dsimp only
  unfold ellipticCosetChart
  dsimp only [ellipticCosetRep]
  change (if hz' : (ϖ : K) * z 0 ∈ UnitaryDoubling.valBall K 1 then
    Function.surjInv QuotientAddGroup.mk_surjective q +
      (formalGroupEquivKernelOfReduction K E ⟨(ϖ : K) * z 0, hz'⟩ : E.toAffine.Point)
    else Function.surjInv QuotientAddGroup.mk_surjective q) = _
  rw [dite_eq_left hzb]

/-- The canonical formal-group `ChartedSpace (Fin 1 → K)` on `E.toAffine.Point`. -/
@[expose, instance_reducible]
noncomputable def ellipticPointChartedSpace (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    @ChartedSpace (Fin 1 → K) _ E.toAffine.Point (ellipticPointTopologicalSpace K E) :=
  let _ := ellipticPointTopologicalSpace K E
  { atlas := Set.range (ellipticCosetChart K E hϖ)
    chartAt P := ellipticCosetChart K E hϖ (QuotientAddGroup.mk P)
    mem_chart_source P := by rw [ellipticCosetChart_source]; rfl
    chart_mem_atlas P := ⟨QuotientAddGroup.mk P, rfl⟩ }

/-- `E.toAffine.Point` equipped with `ellipticPointChartedSpace` carries the structure groupoid
`analyticGroupoid K 1`. -/
theorem ellipticPoint_hasGroupoid (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := ellipticPointTopologicalSpace K E
    let _ := ellipticPointChartedSpace K E hϖ
    HasGroupoid E.toAffine.Point (analyticGroupoid K 1) := by
  let _ := ellipticPointTopologicalSpace K E
  let _ := ellipticPointChartedSpace K E hϖ
  refine ⟨fun {e₁ e₂} he₁ he₂ ↦ ?_⟩
  rcases he₁ with ⟨q₁, rfl⟩
  rcases he₂ with ⟨q₂, rfl⟩
  rw [LocalField.mem_analyticGroupoid_iff]
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  by_cases hqq : q₁ = q₂
  · subst hqq
    let tr := (ellipticCosetChart K E hϖ q₁).symm ≫ₕ ellipticCosetChart K E hϖ q₁
    exact ⟨(analyticOnNhd_id (𝕜 := K) (s := tr.source)).congr
        (isOpen_normed_of_isOpen K tr.open_source)
        (fun z hz ↦ ((ellipticCosetChart K E hϖ q₁).right_inv hz.1).symm),
      (analyticOnNhd_id (𝕜 := K) (s := tr.target)).congr
        (isOpen_normed_of_isOpen K tr.open_target)
        (fun z hz ↦ ((ellipticCosetChart K E hϖ q₁).right_inv hz.1).symm)⟩
  · have hemp : ((ellipticCosetChart K E hϖ q₁).symm ≫ₕ
        ellipticCosetChart K E hϖ q₂).source = ∅ := by
      ext z; simp only [trans_source, mem_inter_iff, mem_preimage, symm_toPartialEquiv,
        PartialEquiv.symm_source, ellipticCosetChart_target, ellipticCosetChart_source,
        Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hz1 hz2
      have hmk1 : QuotientAddGroup.mk ((ellipticCosetChart K E hϖ q₁).symm z) = q₁ := by
        have hsrc := (ellipticCosetChart K E hϖ q₁).map_target
          ((ellipticCosetChart_target K E hϖ q₁).symm ▸ hz1)
        rwa [ellipticCosetChart_source] at hsrc
      exact hqq (hmk1.symm.trans hz2)
    have hemp' : ((ellipticCosetChart K E hϖ q₁).symm ≫ₕ
        ellipticCosetChart K E hϖ q₂).target = ∅ := by
      ext z; simp only [trans_target, mem_inter_iff, mem_preimage, symm_target,
        ellipticCosetChart_source, ellipticCosetChart_target, Set.mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_and]
      intro hz2 hz1
      have hmk2 : QuotientAddGroup.mk ((ellipticCosetChart K E hϖ q₂).symm z) = q₂ := by
        have hsrc := (ellipticCosetChart K E hϖ q₂).map_target
          ((ellipticCosetChart_target K E hϖ q₂).symm ▸ hz2)
        rwa [ellipticCosetChart_source] at hsrc
      exact hqq (hz1.symm.trans hmk2)
    rw [LocalField.isPadicAnalyticOn_def, LocalField.isPadicAnalyticOn_def, hemp, hemp']
    exact ⟨analyticOnNhd_empty, analyticOnNhd_empty⟩

/-- The canonical invariant nowhere-vanishing analytic $1$-form on `E.toAffine.Point` with
constant chart coefficient `ϖ` (matching `dt = ϖ dz` on each formal-group chart). -/
noncomputable def ellipticPointTopForm (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := ellipticPointTopologicalSpace K E
    let _ := ellipticPointChartedSpace K E hϖ
    let _ := ellipticPoint_hasGroupoid K E hϖ
    NowhereVanishingAnalyticForm K 1 E.toAffine.Point := by
  let _ := ellipticPointTopologicalSpace K E
  let _ := ellipticPointChartedSpace K E hϖ
  let _ := ellipticPoint_hasGroupoid K E hϖ
  refine
    { coeff := fun _ _ ↦ (ϖ : K)
      analyticOn_coeff := fun _ _ ↦ by
        let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
        exact analyticOnNhd_const
      coeff_ne_zero := fun _ _ _ _ ↦ ϖ.ne_zero
      cocycle := fun e₁ he₁ e₂ he₂ z hz ↦ ?_ }
  rcases he₁ with ⟨q₁, rfl⟩
  rcases he₂ with ⟨q₂, rfl⟩
  have hq : q₁ = q₂ := by
    have h1 : QuotientAddGroup.mk ((ellipticCosetChart K E hϖ q₁).symm z) = q₁ := by
      have hsrc := (ellipticCosetChart K E hϖ q₁).map_target hz.1
      rwa [ellipticCosetChart_source] at hsrc
    have h2 : QuotientAddGroup.mk ((ellipticCosetChart K E hϖ q₁).symm z) = q₂ := by
      have hsrc : (ellipticCosetChart K E hϖ q₁).symm z ∈
          (ellipticCosetChart K E hϖ q₂).source := hz.2
      rwa [ellipticCosetChart_source] at hsrc
    exact h1.symm.trans h2
  subst hq
  let tr := (ellipticCosetChart K E hϖ q₁).symm ≫ₕ ellipticCosetChart K E hϖ q₁
  have hev : (↑tr : (Fin 1 → K) → (Fin 1 → K)) =ᶠ[@nhds (Fin 1 → K)
      (@Pi.topologicalSpace (Fin 1) (fun _ ↦ K) (fun _ ↦ ‹TopologicalSpace K›)) z] id := by
    have hop : @IsOpen (Fin 1 → K)
        (@Pi.topologicalSpace (Fin 1) (fun _ ↦ K) (fun _ ↦ ‹TopologicalSpace K›)) tr.source :=
      tr.open_source
    filter_upwards [@IsOpen.mem_nhds (Fin 1 → K)
      (@Pi.topologicalSpace (Fin 1) (fun _ ↦ K) (fun _ ↦ ‹TopologicalSpace K›))
      z _ hop hz] with w hw
    exact (ellipticCosetChart K E hϖ q₁).right_inv hw.1
  have hid := @fderiv_id_eventuallyEq_local K (TauCeti.normalizedNontriviallyNormedField K) 1 _
    (LocalField.pi_normedTopologicalSpace_eq K 1) _ z hev
  dsimp only
  rw [hid]
  simp

/-- Constant coefficient `ϖ` of `ellipticPointTopForm K E hϖ`. -/
@[simp] theorem ellipticPointTopForm_coeff (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (e : @OpenPartialHomeomorph E.toAffine.Point (Fin 1 → K)
      (ellipticPointTopologicalSpace K E) inferInstance)
    (z : Fin 1 → K) :
    let _ := ellipticPointTopologicalSpace K E
    let _ := ellipticPointChartedSpace K E hϖ
    let _ := ellipticPoint_hasGroupoid K E hϖ
    (ellipticPointTopForm K E hϖ).coeff e z = (ϖ : K) := by
  unfold ellipticPointTopForm; rfl

private theorem ellipticCurveVolumeMeasure_isFiniteMeasure
    [MeasurableSpace K] [BorelSpace K] (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E] :
    @IsFiniteMeasure E.toAffine.Point (ellipticPointMeasurableSpace K E)
      (ellipticCurveVolumeMeasure K E) := by
  let _ := ellipticPointTopologicalSpace K E
  let _ := ellipticPointMeasurableSpace K E
  let _ := ellipticPoint_borelSpace K E
  let _ := ellipticPoint_t2Space K E
  let _ := ellipticPoint_isTopologicalAddGroup K E
  let _ : Fintype (E.toAffine.Point ⧸ ellipticKernelOfReduction K E) := Fintype.ofFinite _
  refine ⟨?_⟩
  rw [ellipticCurveVolumeMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ q : E.toAffine.Point ⧸ ellipticKernelOfReduction K E,
      ((ellipticKernelMeasure K E).map
        (fun R ↦ Function.surjInv QuotientAddGroup.mk_surjective q + R)) Set.univ =
        (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ := fun q ↦ by
    rw [Measure.map_apply (measurable_ellipticPointTranslate K E _) MeasurableSet.univ,
      Set.preimage_univ, ellipticKernelMeasure_apply, Set.preimage_univ, Set.preimage_univ,
      ballMeasure_apply, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    exact (localFieldAddHaar_congr_borel K (m₁ := borel K) (m₂ := ‹MeasurableSpace K›)
      (localFieldAddHaar_borel_self K) inferInstance (UnitaryDoubling.valBall K 1)).trans
      (by rw [UnitaryDoubling.localFieldAddHaar_valBall, ENNReal.zpow_neg, zpow_one])
  simp only [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr (Nat.card_pos (α := 𝓀[K]))))

private theorem ellipticPoint_measure_eq_chart_integral
    [MeasurableSpace K] [BorelSpace K] (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := ellipticPointTopologicalSpace K E
    let _ := ellipticPointMeasurableSpace K E
    let _ := ellipticPointChartedSpace K E hϖ
    let _ := ellipticPoint_hasGroupoid K E hϖ
    ∀ e ∈ atlas (Fin 1 → K) E.toAffine.Point,
      ∀ A : Set E.toAffine.Point,
        MeasurableSet A → A ⊆ e.source →
          ellipticCurveVolumeMeasure K E A =
            ∫⁻ z in e '' A, ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
              ((ellipticPointTopForm K E hϖ).coeff e z)) ∂(haarProd K 1) := by
  dsimp only
  let _ := ellipticPointTopologicalSpace K E
  let _ := ellipticPointMeasurableSpace K E
  let _ := ellipticPoint_borelSpace K E
  let _ := ellipticPoint_t2Space K E
  let _ := ellipticPoint_isTopologicalAddGroup K E
  let _ := ellipticPointChartedSpace K E hϖ
  let _ := ellipticPoint_hasGroupoid K E hϖ
  intro e he A hA hAsub
  rcases he with ⟨q, rfl⟩
  let φ := formalGroupEquivKernelOfReduction K E
  let S : Set K := Subtype.val '' (φ ⁻¹' (Subtype.val ⁻¹'
    ((fun R ↦ ellipticCosetRep K E q + R) ⁻¹' A)))
  have hlhs : ellipticCurveVolumeMeasure K E A = UnitaryDoubling.localFieldAddHaar K S := by
    rw [ellipticCurveVolumeMeasure_def, Measure.sum_apply _ hA, tsum_eq_single q]
    · rw [Measure.map_apply (measurable_ellipticPointTranslate K E _) hA,
        ellipticKernelMeasure_apply, ballMeasure_apply]
      exact localFieldAddHaar_congr_borel K (m₁ := borel K) (m₂ := ‹MeasurableSpace K›)
        (localFieldAddHaar_borel_self K) inferInstance S
    · intro q' hq'
      rw [Measure.map_apply (measurable_ellipticPointTranslate K E _) hA]
      refine ellipticKernelMeasure_eq_zero_of_disjoint K E
        (Set.disjoint_left.mpr fun R hRA hRK ↦ ?_)
      have hA_coset : ellipticCosetRep K E q' + R ∈ ellipticCoset K E q := by
        have hsrc := hAsub hRA
        rwa [ellipticCosetChart_source] at hsrc
      have hmk1 : QuotientAddGroup.mk (ellipticCosetRep K E q' + R) = q' := by
        dsimp only [ellipticCosetRep]
        rw [QuotientAddGroup.mk_add, Function.surjInv_eq QuotientAddGroup.mk_surjective,
          (QuotientAddGroup.eq_zero_iff (N := ellipticKernelOfReduction K E) R).mpr hRK, add_zero]
      exact hq' (hmk1.symm.trans ((mem_ellipticCoset_iff K E).mp hA_coset))
  have hϖ_abs : TauCeti.normalizedAbsoluteValue K (ϖ : K) = (Nat.card 𝓀[K] : ℚ≥0)⁻¹ := by
    rw [TauCeti.normalizedAbsoluteValue_coe, hϖ, toAdd_ofAdd, zpow_neg_one]
  have hrhs_const :
      (∫⁻ z in ellipticCosetChart K E hϖ q '' A,
        ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
          ((ellipticPointTopForm K E hϖ).coeff (ellipticCosetChart K E hϖ q) z))
        ∂(haarProd K 1)) =
      (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ * haarProd K 1 (ellipticCosetChart K E hϖ q '' A) := by
    have hcoeff : ∀ z, ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
        ((ellipticPointTopForm K E hϖ).coeff (ellipticCosetChart K E hϖ q) z)) =
        (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ := fun z ↦ by
      rw [ellipticPointTopForm_coeff, hϖ_abs, NNRat.cast_inv, NNRat.cast_natCast,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos), ENNReal.ofReal_natCast]
    simp_rw [hcoeff]
    exact setLIntegral_const _ _
  let L : (Fin 1 → K) ≃ₗ[K] (Fin 1 → K) :=
    { toFun := fun w ↦ ((ϖ⁻¹ : Kˣ) : K) • w
      invFun := fun w ↦ (ϖ : K) • w
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun c _ ↦ smul_comm ((ϖ⁻¹ : Kˣ) : K) c _
      left_inv := fun w ↦ by
        ext i; simp
      right_inv := fun w ↦ by
        ext i; simp }
  have himg_eq : ellipticCosetChart K E hϖ q '' A =
      L '' Set.pi Set.univ (fun _ : Fin 1 ↦ S) := by
    ext z
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨?_, ?_⟩
    · rintro ⟨P, hpA, rfl⟩
      have hp_src : P ∈ ellipticCoset K E q := by
        have h := hAsub hpA; rwa [ellipticCosetChart_source] at h
      have hker : -ellipticCosetRep K E q + P ∈ ellipticKernelOfReduction K E :=
        QuotientAddGroup.eq.mp ((Function.surjInv_eq QuotientAddGroup.mk_surjective q).trans
          ((mem_ellipticCoset_iff K E).mp hp_src).symm)
      let t := φ.symm ⟨-ellipticCosetRep K E q + P, hker⟩
      have htS : (t : K) ∈ S := ⟨t, by
        change ellipticCosetRep K E q + (φ t : E.toAffine.Point) ∈ A
        have hsum : ellipticCosetRep K E q + (φ t : E.toAffine.Point) = P := by
          have hft : (φ t : E.toAffine.Point) = -ellipticCosetRep K E q + P :=
            congrArg Subtype.val (φ.apply_symm_apply _)
          rw [hft]; abel
        rwa [hsum], rfl⟩
      refine ⟨fun _ ↦ (t : K), fun _ ↦ htS, ?_⟩
      have hP_eq : P = ellipticCosetRep K E q + (φ t : E.toAffine.Point) := by
        have hft : (φ t : E.toAffine.Point) = -ellipticCosetRep K E q + P :=
          congrArg Subtype.val (φ.apply_symm_apply _)
        rw [hft]; abel
      conv_rhs => rw [hP_eq]
      dsimp only [ellipticCosetRep]
      rw [ellipticCosetChart_apply_add K E hϖ q t]
      ext i; fin_cases i; rfl
    · rintro ⟨w, hwS, rfl⟩
      obtain ⟨t, htA, htw⟩ := hwS 0
      refine ⟨ellipticCosetRep K E q + (φ t : E.toAffine.Point), htA, ?_⟩
      dsimp only [ellipticCosetRep]
      rw [ellipticCosetChart_apply_add K E hϖ q t]
      ext i; fin_cases i; simp [L, htw]
  have hdet_eq : (L : (Fin 1 → K) →ₗ[K] (Fin 1 → K)).toMatrix'.det = ((ϖ⁻¹ : Kˣ) : K) := by
    rw [Matrix.det_fin_one, LinearMap.toMatrix'_apply]
    change (((ϖ⁻¹ : Kˣ) : K) • (Pi.single 0 (1 : K) : Fin 1 → K)) 0 = _
    simp
  have hinv_abs : ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
      ((L : (Fin 1 → K) →ₗ[K] (Fin 1 → K)).toMatrix'.det)) = (Nat.card 𝓀[K] : ℝ≥0∞) := by
    rw [hdet_eq, Units.val_inv_eq_inv_val, map_inv₀, hϖ_abs, inv_inv, NNRat.cast_natCast,
      ENNReal.ofReal_natCast]
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqtop : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [hlhs, hrhs_const, himg_eq, haarProd_def K 1, ← LocalField.haarProd_def K 1,
    LocalField.haarProd_image_linearEquiv, hinv_abs, LocalField.haarProd_def K 1,
    Measure.pi_pi, Fin.prod_univ_one, ← mul_assoc, ENNReal.inv_mul_cancel hq0 hqtop, one_mul]

/-- The glued `AnalyticVolumeMeasure` on `E.toAffine.Point` associated with `ellipticPointTopForm`,
whose underlying measure literally equals `ellipticCurveVolumeMeasure K E`. -/
noncomputable def ellipticPointAnalyticVolumeMeasure
    [MeasurableSpace K] [BorelSpace K] (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := ellipticPointTopologicalSpace K E
    let _ := ellipticPointMeasurableSpace K E
    let _ := ellipticPointChartedSpace K E hϖ
    let _ := ellipticPoint_hasGroupoid K E hϖ
    AnalyticVolumeMeasure K (ellipticPointTopForm K E hϖ) := by
  dsimp only
  let _ := ellipticPointTopologicalSpace K E
  let _ := ellipticPointMeasurableSpace K E
  let _ := ellipticPointChartedSpace K E hϖ
  let _ := ellipticPoint_hasGroupoid K E hϖ
  exact
    { measure := ellipticCurveVolumeMeasure K E
      isFiniteMeasure := ellipticCurveVolumeMeasure_isFiniteMeasure K E
      measure_eq_chart_integral := ellipticPoint_measure_eq_chart_integral K E hϖ }

/-- The underlying measure of `ellipticPointAnalyticVolumeMeasure K E hϖ` equals
`ellipticCurveVolumeMeasure K E`. -/
@[simp] theorem ellipticPointAnalyticVolumeMeasure_measure [MeasurableSpace K] [BorelSpace K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := ellipticPointTopologicalSpace K E
    let _ := ellipticPointMeasurableSpace K E
    let _ := ellipticPointChartedSpace K E hϖ
    let _ := ellipticPoint_hasGroupoid K E hϖ
    (ellipticPointAnalyticVolumeMeasure K E hϖ).measure = ellipticCurveVolumeMeasure K E := by
  dsimp only
  unfold ellipticPointAnalyticVolumeMeasure
  rfl

/-- **Serre invariant of a minimal elliptic curve (`SerreNumber.tex:569-598`, Theorem 2.2):**
Equipping `E.toAffine.Point` with its canonical formal-group $p$-adic analytic $1$-manifold
structure `ellipticPointChartedSpace`, the canonical Serre invariant satisfies
$$i(E(K)) \equiv [E(K) : E_0(K)] \cdot \lvert \overline{E}_{\mathrm{ns}}(k) \rvert
  \pmod{q - 1}.$$ -/
theorem serreInvariant_ellipticCurve_eq (E : WeierstrassCurve K) [E.IsElliptic]
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E]
    [WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E]
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := ellipticPointTopologicalSpace K E
    let _ := ellipticPoint_t2Space K E
    let _ := ellipticPoint_compactSpace K E
    let _ := ellipticPointChartedSpace K E hϖ
    manifoldSerreInvariant K 1 E.toAffine.Point =
      (((ellipticNonsingularSubgroup K E).index *
          Nat.card ((WeierstrassCurve.integralModel
              (ValuativeRel.valuation K).valuationSubring E).map
            (IsLocalRing.residue
              (ValuativeRel.valuation K).valuationSubring)).toAffine.Point : ℕ) :
        ZMod (Nat.card 𝓀[K] - 1)) := by
  dsimp only
  let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let _ := ellipticPointTopologicalSpace K E
  let _ := ellipticPoint_t2Space K E
  let _ := ellipticPoint_compactSpace K E
  let _ := ellipticPointMeasurableSpace K E
  let _ := ellipticPoint_borelSpace K E
  let _ := ellipticPointChartedSpace K E hϖ
  let _ := ellipticPoint_hasGroupoid K E hϖ
  let μω : AnalyticVolumeMeasure K (ellipticPointTopForm K E hϖ) :=
    ellipticPointAnalyticVolumeMeasure K E hϖ
  let N : ℕ := (ellipticNonsingularSubgroup K E).index *
    Nat.card ((WeierstrassCurve.integralModel
        (ValuativeRel.valuation K).valuationSubring E).map
      (IsLocalRing.residue
        (ValuativeRel.valuation K).valuationSubring)).toAffine.Point
  have hmeas_eq : μω.measure.real Set.univ = (N : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ 1 := by
    change (ellipticCurveVolumeMeasure K E).real Set.univ = _
    dsimp only [N]
    rw [measure_ellipticCurve_eq K E, ← mul_div_assoc, ← Nat.cast_mul, pow_one]
  have huniv : IsQAdicRat K (μω.measure.real Set.univ) :=
    (isQAdicRat_def K _).mpr ⟨(N : ℤ), 1, by simpa only [Int.cast_natCast] using hmeas_eq⟩
  exact (serreInvariant_eq_manifoldSerreInvariant K μω huniv).symm.trans
    (serreInvariant_eq_of_univ_eq K μω huniv N 1 hmeas_eq)

end EllipticPointManifold

end Papers.arxiv_2511_20631
