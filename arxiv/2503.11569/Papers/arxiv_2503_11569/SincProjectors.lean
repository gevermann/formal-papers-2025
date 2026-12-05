module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Sinc.DoubleExpTransform
public import PaperLib.NumericalAnalysis.Approximation.Sinc.Projector
public import Papers.arxiv_2503_11569.Defs

/-!
# Generalized SE/DE-Sinc Projectors, Step Sizes, and Operator-Norm Stability

This module formalizes domain admissibility, the paper's mesh step-size rules, boundary-corrected
generalized SE-Sinc and DE-Sinc projectors (`projSECLM`, `projDECLM`), synthesized cardinal
expansions (`vSEApprox`, `vDEApprox`), and Lemmas 6.1 and 6.11 from
`VolterraFredholm.tex` (`arXiv:2503.11569v3`).

## Main declarations

* `Papers.arxiv_2503_11569.isAdmissibleStripImageDomain_seDomain`,
  `Papers.arxiv_2503_11569.isAdmissibleStripImageDomain_deDomain`,
  `Papers.arxiv_2503_11569.seStepSize`, `Papers.arxiv_2503_11569.deStepSize`,
  `Papers.arxiv_2503_11569.restrictClosedDomainToIcc`.
* `Papers.arxiv_2503_11569.projSECLM`, `Papers.arxiv_2503_11569.projDECLM`,
  `Papers.arxiv_2503_11569.vSEApprox`, `Papers.arxiv_2503_11569.vDEApprox`,
  `Papers.arxiv_2503_11569.exists_opNorm_projSECLM_le_log`,
  `Papers.arxiv_2503_11569.exists_opNorm_projDECLM_le_log`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* `\label{eq:ProjSE}`, `\label{eq:ProjDE}` (Section 2.1, lines 364–390) and
  `\label{eq:vSEn}`, `\label{eq:vDEn}` (lines 276–282, 1020–1027):
  `projSECLM`, `projDECLM`, `vSEApprox`, `vDEApprox`.
* `\label{eq:h-SE}` (line 442), `\label{eq:h-DE}` (line 457): `seStepSize`, `deStepSize`.
* Section 6.1 Lemma 6.1 (lines 1245–1252) and Section 6.5 Lemma 6.11 (lines 1734–1741):
  `exists_opNorm_projSECLM_le_log`, `exists_opNorm_projDECLM_le_log`.

-/

public section

open Filter Set Topology

namespace Papers.arxiv_2503_11569

/-! ### 1. Domain Admissibility, Mesh Step Sizes, and Restrictions -/

/-- The single-exponential strip-image domain `Sinc.seDomain a b d` satisfies
`IsAdmissibleStripImageDomain a b` whenever `a < b` and `0 < d < π`. -/
theorem isAdmissibleStripImageDomain_seDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi) : IsAdmissibleStripImageDomain a b (Sinc.seDomain a b d) :=
  isAdmissibleStripImageDomain_iff.mpr
    ⟨hab, Sinc.isOpen_seDomain hab hd0 hdπ, Sinc.isConnected_seDomain a b hd0 hdπ,
      Sinc.isBounded_seDomain hab hd0 hdπ, Sinc.Ioo_subset_seDomain hab hd0,
      fun _ hz hne hre _ hs ↦ Sinc.seDomain_closure_segment_left hab hd0 hdπ hz hne hre hs,
      fun _ hz hne hre _ hs ↦ Sinc.seDomain_closure_segment_right hab hd0 hdπ hz hne hre hs,
      fun _ hz hre _ ht ↦ Sinc.seDomain_closure_vertical_midpoint hab hd0 hdπ hz hre ht⟩

/-- The double-exponential strip-image domain `Sinc.deDomain a b d` satisfies
`IsAdmissibleStripImageDomain a b` whenever `a < b` and `0 < d < π / 2`. -/
theorem isAdmissibleStripImageDomain_deDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) : IsAdmissibleStripImageDomain a b (Sinc.deDomain a b d) :=
  isAdmissibleStripImageDomain_iff.mpr
    ⟨hab, Sinc.isOpen_deDomain hab hd0 hdπ, Sinc.isConnected_deDomain a b hd0 hdπ,
      Sinc.isBounded_deDomain hab hd0 hdπ, Sinc.Ioo_subset_deDomain hab hd0,
      fun _ hz hne hre _ hs ↦ Sinc.deDomain_closure_segment_left hab hd0 hdπ hz hne hre hs,
      fun _ hz hne hre _ hs ↦ Sinc.deDomain_closure_segment_right hab hd0 hdπ hz hne hre hs,
      fun _ hz hre _ ht ↦ Sinc.deDomain_closure_vertical_midpoint hab hd0 hdπ hz hre ht⟩

/-- Single-exponential Sinc mesh step size $h = \sqrt{\pi d / (\alpha N)}$. -/
noncomputable def seStepSize (d α : ℝ) (N : ℕ) : ℝ := Real.sqrt (Real.pi * d / (α * N))

/-- Definitional expansion of `seStepSize`. -/
theorem seStepSize_def (d α : ℝ) (N : ℕ) :
    seStepSize d α N = Real.sqrt (Real.pi * d / (α * N)) := by rfl

/-- Positivity of `seStepSize` for `0 < d`, `0 < α`, and `1 ≤ N`. -/
theorem seStepSize_pos {d α : ℝ} {N : ℕ} (hd : 0 < d) (hα : 0 < α) (hN : 1 ≤ N) :
    0 < seStepSize d α N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [seStepSize_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos Real.pi_pos hd) (mul_pos hα hNpos))

/-- Double-exponential Sinc mesh step size $h = \log(2 d N / \alpha) / N$. -/
noncomputable def deStepSize (d α : ℝ) (N : ℕ) : ℝ := Real.log (2 * d * N / α) / N

/-- Definitional expansion of `deStepSize`. -/
theorem deStepSize_def (d α : ℝ) (N : ℕ) :
    deStepSize d α N = Real.log (2 * d * N / α) / N := by rfl

/-- Positivity of `deStepSize` for `1 ≤ N` and `1 < 2 * d * N / α`. -/
theorem deStepSize_pos {d α : ℝ} {N : ℕ} (hN : 1 ≤ N) (hlog : 1 < 2 * d * N / α) :
    0 < deStepSize d α N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [deStepSize_def]
  exact div_pos (Real.log_pos hlog) hNpos

/-- Restriction of `f : ℂ → ℂ` satisfying `IsMemHC D f` on an admissible domain `D` to a
continuous function on `[a, b]`. -/
noncomputable def restrictClosedDomainToIcc {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {f : ℂ → ℂ} (hf : IsMemHC D f) :
    C(Set.Icc a b, ℂ) :=
  ⟨fun t ↦ f (t : ℝ), hf.continuousOn.comp_continuous
    (Complex.continuous_ofReal.comp continuous_subtype_val)
    fun t ↦ hD.mem_closure_of_mem_Icc t.2⟩

/-- Definitional expansion of `restrictClosedDomainToIcc`. -/
theorem restrictClosedDomainToIcc_def {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {f : ℂ → ℂ} (hf : IsMemHC D f) :
    (restrictClosedDomainToIcc hD hf : Set.Icc a b → ℂ) =
      fun t : Set.Icc a b ↦ f (t : ℝ) := by
  rfl

@[simp, grind =] theorem restrictClosedDomainToIcc_apply {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {f : ℂ → ℂ} (hf : IsMemHC D f)
    (t : Set.Icc a b) : restrictClosedDomainToIcc hD hf t = f (t : ℝ) := by rfl

/-! ### 2. Generalized SE/DE Projectors, Synthesized Approximations, and Norm Bounds -/

/-- Boundary-corrected generalized SE-Sinc projector $\mathcal{P}_N^{\mathrm{SE}}$ on
`C(Set.Icc a b, ℂ)`. -/
noncomputable def projSECLM {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h) :
    C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
  Sinc.genSincProjectorCLM ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
    (fun _ ht ↦ Sinc.seReal_seInv hab ht) (Sinc.seInv_seReal hab)
    (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) N hh

/-- Definitional expansion of `projSECLM`. -/
theorem projSECLM_def {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h) :
    projSECLM hab N hh =
      Sinc.genSincProjectorCLM ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
        (fun _ ht ↦ Sinc.seReal_seInv hab ht) (Sinc.seInv_seReal hab)
        (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) N hh := by rfl

@[simp, grind =] theorem projSECLM_apply_node {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ}
    (hh : 0 < h) (f : C(Set.Icc a b, ℂ)) (i : Finset.Icc (-(N : ℤ)) N) :
    projSECLM hab N hh f (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) =
      f (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) := by
  rw [projSECLM_def]; exact Sinc.genSincProjectorCLM_node ..

/-- Idempotence of the generalized SE-Sinc projector `projSECLM`. -/
theorem projSECLM_comp_self {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h) :
    (projSECLM hab N hh).comp (projSECLM hab N hh) = projSECLM hab N hh := by
  rw [projSECLM_def]; exact Sinc.genSincProjectorCLM_comp_self ..

/-- Left-endpoint evaluation of `projSECLM`. -/
theorem projSECLM_apply_left {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (f : C(Set.Icc a b, ℂ)) :
    projSECLM hab N hh f ⟨a, le_rfl, hab.le⟩ =
      f ⟨Sinc.seReal a b (-(N : ℝ) * h), (Sinc.seReal_mem_Ioo hab _).1.le,
        (Sinc.seReal_mem_Ioo hab _).2.le⟩ := by
  rw [projSECLM_def]; exact Sinc.genSincProjectorCLM_apply_left ..

/-- Right-endpoint evaluation of `projSECLM`. -/
theorem projSECLM_apply_right {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (f : C(Set.Icc a b, ℂ)) :
    projSECLM hab N hh f ⟨b, hab.le, le_rfl⟩ =
      f ⟨Sinc.seReal a b ((N : ℝ) * h), (Sinc.seReal_mem_Ioo hab _).1.le,
        (Sinc.seReal_mem_Ioo hab _).2.le⟩ := by
  rw [projSECLM_def]; exact Sinc.genSincProjectorCLM_apply_right ..

/-- Interior boundary-corrected evaluation of `projSECLM` on `(a, b)`. -/
theorem projSECLM_apply_Ioo {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (f : C(Set.Icc a b, ℂ)) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    projSECLM hab N hh f ⟨t, ht.1.le, ht.2.le⟩ =
      f ⟨Sinc.seReal a b (-(N : ℝ) * h), (Sinc.seReal_mem_Ioo hab _).1.le,
          (Sinc.seReal_mem_Ioo hab _).2.le⟩ * (((b - t) / (b - a) : ℝ) : ℂ) +
        f ⟨Sinc.seReal a b ((N : ℝ) * h), (Sinc.seReal_mem_Ioo hab _).1.le,
          (Sinc.seReal_mem_Ioo hab _).2.le⟩ * (((t - a) / (b - a) : ℝ) : ℂ) +
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (f ⟨Sinc.seReal a b ((j : ℝ) * h), (Sinc.seReal_mem_Ioo hab _).1.le,
              (Sinc.seReal_mem_Ioo hab _).2.le⟩ -
            f ⟨Sinc.seReal a b (-(N : ℝ) * h), (Sinc.seReal_mem_Ioo hab _).1.le,
              (Sinc.seReal_mem_Ioo hab _).2.le⟩ *
              (((b - Sinc.seReal a b ((j : ℝ) * h)) / (b - a) : ℝ) : ℂ) -
            f ⟨Sinc.seReal a b ((N : ℝ) * h), (Sinc.seReal_mem_Ioo hab _).1.le,
              (Sinc.seReal_mem_Ioo hab _).2.le⟩ *
              (((Sinc.seReal a b ((j : ℝ) * h) - a) / (b - a) : ℝ) : ℂ)) *
            (Sinc.basis j h (Sinc.seInv a b t) : ℂ) := by
  rw [projSECLM_def]; exact Sinc.genSincProjectorCLM_apply_Ioo _ _ _ _ _ _ _ _ _ _ _ ht

/-- Boundary-corrected generalized DE-Sinc projector $\mathcal{P}_N^{\mathrm{DE}}$ on
`C(Set.Icc a b, ℂ)`. -/
noncomputable def projDECLM {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h) :
    C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
  Sinc.genSincProjectorCLM ℂ hab (Sinc.continuous_deReal a b) (Sinc.deReal_mem_Ioo hab)
    (fun _ ht ↦ Sinc.deReal_deInv hab ht) (Sinc.deInv_deReal hab)
    (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) N hh

/-- Definitional expansion of `projDECLM`. -/
theorem projDECLM_def {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h) :
    projDECLM hab N hh =
      Sinc.genSincProjectorCLM ℂ hab (Sinc.continuous_deReal a b) (Sinc.deReal_mem_Ioo hab)
        (fun _ ht ↦ Sinc.deReal_deInv hab ht) (Sinc.deInv_deReal hab)
        (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) N hh := by rfl

@[simp, grind =] theorem projDECLM_apply_node {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ}
    (hh : 0 < h) (f : C(Set.Icc a b, ℂ)) (i : Finset.Icc (-(N : ℤ)) N) :
    projDECLM hab N hh f (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h i) =
      f (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h i) := by
  rw [projDECLM_def]; exact Sinc.genSincProjectorCLM_node ..

/-- Idempotence of the generalized DE-Sinc projector `projDECLM`. -/
theorem projDECLM_comp_self {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h) :
    (projDECLM hab N hh).comp (projDECLM hab N hh) = projDECLM hab N hh := by
  rw [projDECLM_def]; exact Sinc.genSincProjectorCLM_comp_self ..

/-- Left-endpoint evaluation of `projDECLM`. -/
theorem projDECLM_apply_left {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (f : C(Set.Icc a b, ℂ)) :
    projDECLM hab N hh f ⟨a, le_rfl, hab.le⟩ =
      f ⟨Sinc.deReal a b (-(N : ℝ) * h), (Sinc.deReal_mem_Ioo hab _).1.le,
        (Sinc.deReal_mem_Ioo hab _).2.le⟩ := by
  rw [projDECLM_def]; exact Sinc.genSincProjectorCLM_apply_left ..

/-- Right-endpoint evaluation of `projDECLM`. -/
theorem projDECLM_apply_right {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (f : C(Set.Icc a b, ℂ)) :
    projDECLM hab N hh f ⟨b, hab.le, le_rfl⟩ =
      f ⟨Sinc.deReal a b ((N : ℝ) * h), (Sinc.deReal_mem_Ioo hab _).1.le,
        (Sinc.deReal_mem_Ioo hab _).2.le⟩ := by
  rw [projDECLM_def]; exact Sinc.genSincProjectorCLM_apply_right ..

/-- Interior boundary-corrected evaluation of `projDECLM` on `(a, b)`. -/
theorem projDECLM_apply_Ioo {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (f : C(Set.Icc a b, ℂ)) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    projDECLM hab N hh f ⟨t, ht.1.le, ht.2.le⟩ =
      f ⟨Sinc.deReal a b (-(N : ℝ) * h), (Sinc.deReal_mem_Ioo hab _).1.le,
          (Sinc.deReal_mem_Ioo hab _).2.le⟩ * (((b - t) / (b - a) : ℝ) : ℂ) +
        f ⟨Sinc.deReal a b ((N : ℝ) * h), (Sinc.deReal_mem_Ioo hab _).1.le,
          (Sinc.deReal_mem_Ioo hab _).2.le⟩ * (((t - a) / (b - a) : ℝ) : ℂ) +
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (f ⟨Sinc.deReal a b ((j : ℝ) * h), (Sinc.deReal_mem_Ioo hab _).1.le,
              (Sinc.deReal_mem_Ioo hab _).2.le⟩ -
            f ⟨Sinc.deReal a b (-(N : ℝ) * h), (Sinc.deReal_mem_Ioo hab _).1.le,
              (Sinc.deReal_mem_Ioo hab _).2.le⟩ *
              (((b - Sinc.deReal a b ((j : ℝ) * h)) / (b - a) : ℝ) : ℂ) -
            f ⟨Sinc.deReal a b ((N : ℝ) * h), (Sinc.deReal_mem_Ioo hab _).1.le,
              (Sinc.deReal_mem_Ioo hab _).2.le⟩ *
              (((Sinc.deReal a b ((j : ℝ) * h) - a) / (b - a) : ℝ) : ℂ)) *
            (Sinc.basis j h (Sinc.deInv a b t) : ℂ) := by
  rw [projDECLM_def]; exact Sinc.genSincProjectorCLM_apply_Ioo _ _ _ _ _ _ _ _ _ _ _ ht

/-- Synthesized generalized SE-Sinc cardinal expansion $v_N^{\mathrm{SE}}$ from nodal coefficients
`c : Finset.Icc (-(N : ℤ)) N → ℂ`. -/
noncomputable def vSEApprox {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) : C(Set.Icc a b, ℂ) :=
  IntegralEquation.cardinalExpand
    (Sinc.genSincBasis ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
      (fun _ ht ↦ Sinc.seReal_seInv hab ht) (Sinc.seInv_seReal hab)
      (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) N hh) c

/-- Definitional expansion of `vSEApprox`. -/
theorem vSEApprox_def {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) :
    vSEApprox hab N hh c =
      IntegralEquation.cardinalExpand
        (Sinc.genSincBasis ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
          (fun _ ht ↦ Sinc.seReal_seInv hab ht) (Sinc.seInv_seReal hab)
          (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) N hh) c := by rfl

@[simp, grind =] theorem vSEApprox_node {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) (i : Finset.Icc (-(N : ℤ)) N) :
    vSEApprox hab N hh c (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) = c i := by
  rw [vSEApprox_def]
  exact IntegralEquation.cardinalExpand_node (Sinc.genSincBasis_node ℂ hab _ _ _ _ _ _ N hh) c i

/-- Left-endpoint value of `vSEApprox` at `a`. -/
theorem vSEApprox_apply_left {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) :
    vSEApprox hab N hh c ⟨a, le_rfl, hab.le⟩ = c ⟨-(N : ℤ), by simp⟩ := by
  rw [vSEApprox_def]; exact Sinc.cardinalExpand_genSincBasis_apply_left ..

/-- Right-endpoint value of `vSEApprox` at `b`. -/
theorem vSEApprox_apply_right {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) :
    vSEApprox hab N hh c ⟨b, hab.le, le_rfl⟩ = c ⟨(N : ℤ), by simp⟩ := by
  rw [vSEApprox_def]; exact Sinc.cardinalExpand_genSincBasis_apply_right ..

/-- Interior evaluation formula for `vSEApprox` at `t ∈ (a, b)`. -/
theorem vSEApprox_apply_Ioo {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    vSEApprox hab N hh c ⟨t, ht.1.le, ht.2.le⟩ =
      c ⟨-(N : ℤ), by simp⟩ * (((b - t) / (b - a) : ℝ) : ℂ) +
        (∑ j : Finset.Icc (-(N : ℤ)) N,
          (c j - c ⟨-(N : ℤ), by simp⟩ *
              (((b - Sinc.seReal a b ((j : ℤ) * h)) / (b - a) : ℝ) : ℂ) -
            c ⟨(N : ℤ), by simp⟩ *
              (((Sinc.seReal a b ((j : ℤ) * h) - a) / (b - a) : ℝ) : ℂ)) *
            (Sinc.basis (j : ℤ) h (Sinc.seInv a b t) : ℂ)) +
        c ⟨(N : ℤ), by simp⟩ * (((t - a) / (b - a) : ℝ) : ℂ) := by
  rw [vSEApprox_def]; exact Sinc.cardinalExpand_genSincBasis_apply_Ioo _ _ _ _ _ _ _ _ _ _ _ ht

/-- Projection identity `projSECLM ... f = vSEApprox ... (fun j ↦ f (node j))`. -/
theorem projSECLM_eq_vSEApprox {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (f : C(Set.Icc a b, ℂ)) :
    projSECLM hab N hh f =
      vSEApprox hab N hh (fun j ↦ f (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h j)) := by
  rw [projSECLM_def, vSEApprox_def, Sinc.genSincProjectorCLM_def,
    IntegralEquation.cardinalProjectorCLM_eq_cardinalExpand]

/-- Synthesized generalized DE-Sinc cardinal expansion $v_N^{\mathrm{DE}}$ from nodal coefficients
`c : Finset.Icc (-(N : ℤ)) N → ℂ`. -/
noncomputable def vDEApprox {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) : C(Set.Icc a b, ℂ) :=
  IntegralEquation.cardinalExpand
    (Sinc.genSincBasis ℂ hab (Sinc.continuous_deReal a b) (Sinc.deReal_mem_Ioo hab)
      (fun _ ht ↦ Sinc.deReal_deInv hab ht) (Sinc.deInv_deReal hab)
      (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) N hh) c

/-- Definitional expansion of `vDEApprox`. -/
theorem vDEApprox_def {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) :
    vDEApprox hab N hh c =
      IntegralEquation.cardinalExpand
        (Sinc.genSincBasis ℂ hab (Sinc.continuous_deReal a b) (Sinc.deReal_mem_Ioo hab)
          (fun _ ht ↦ Sinc.deReal_deInv hab ht) (Sinc.deInv_deReal hab)
          (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) N hh) c := by rfl

@[simp, grind =] theorem vDEApprox_node {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) (i : Finset.Icc (-(N : ℤ)) N) :
    vDEApprox hab N hh c (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h i) = c i := by
  rw [vDEApprox_def]
  exact IntegralEquation.cardinalExpand_node (Sinc.genSincBasis_node ℂ hab _ _ _ _ _ _ N hh) c i

/-- Left-endpoint value of `vDEApprox` at `a`. -/
theorem vDEApprox_apply_left {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) :
    vDEApprox hab N hh c ⟨a, le_rfl, hab.le⟩ = c ⟨-(N : ℤ), by simp⟩ := by
  rw [vDEApprox_def]; exact Sinc.cardinalExpand_genSincBasis_apply_left ..

/-- Right-endpoint value of `vDEApprox` at `b`. -/
theorem vDEApprox_apply_right {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) :
    vDEApprox hab N hh c ⟨b, hab.le, le_rfl⟩ = c ⟨(N : ℤ), by simp⟩ := by
  rw [vDEApprox_def]; exact Sinc.cardinalExpand_genSincBasis_apply_right ..

/-- Interior evaluation formula for `vDEApprox` at `t ∈ (a, b)`. -/
theorem vDEApprox_apply_Ioo {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    vDEApprox hab N hh c ⟨t, ht.1.le, ht.2.le⟩ =
      c ⟨-(N : ℤ), by simp⟩ * (((b - t) / (b - a) : ℝ) : ℂ) +
        (∑ j : Finset.Icc (-(N : ℤ)) N,
          (c j - c ⟨-(N : ℤ), by simp⟩ *
              (((b - Sinc.deReal a b ((j : ℤ) * h)) / (b - a) : ℝ) : ℂ) -
            c ⟨(N : ℤ), by simp⟩ *
              (((Sinc.deReal a b ((j : ℤ) * h) - a) / (b - a) : ℝ) : ℂ)) *
            (Sinc.basis (j : ℤ) h (Sinc.deInv a b t) : ℂ)) +
        c ⟨(N : ℤ), by simp⟩ * (((t - a) / (b - a) : ℝ) : ℂ) := by
  rw [vDEApprox_def]; exact Sinc.cardinalExpand_genSincBasis_apply_Ioo _ _ _ _ _ _ _ _ _ _ _ ht

/-- Projection identity `projDECLM ... f = vDEApprox ... (fun j ↦ f (node j))`. -/
theorem projDECLM_eq_vDEApprox {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (f : C(Set.Icc a b, ℂ)) :
    projDECLM hab N hh f =
      vDEApprox hab N hh (fun j ↦ f (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h j)) := by
  rw [projDECLM_def, vDEApprox_def, Sinc.genSincProjectorCLM_def,
    IntegralEquation.cardinalProjectorCLM_eq_cardinalExpand]

/-- Universal $O(\log(N + 1))$ operator-norm bound for `projSECLM`. -/
theorem exists_opNorm_projSECLM_le_log :
    ∃ C > 0, ∀ {a b : ℝ} (hab : a < b) {N : ℕ}, 1 ≤ N → ∀ {h : ℝ} (hh : 0 < h),
      ‖projSECLM hab N hh‖ ≤ C * Real.log (N + 1) := by
  obtain ⟨C, hC, hbd⟩ := Sinc.exists_opNorm_genSincProjectorCLM_le_log
  exact ⟨C, hC, fun hab _ hN _ hh ↦ by rw [projSECLM_def]; exact hbd ℂ hab _ _ _ _ _ _ hN hh⟩

/-- Universal $O(\log(N + 1))$ operator-norm bound for `projDECLM`. -/
theorem exists_opNorm_projDECLM_le_log :
    ∃ C > 0, ∀ {a b : ℝ} (hab : a < b) {N : ℕ}, 1 ≤ N → ∀ {h : ℝ} (hh : 0 < h),
      ‖projDECLM hab N hh‖ ≤ C * Real.log (N + 1) := by
  obtain ⟨C, hC, hbd⟩ := Sinc.exists_opNorm_genSincProjectorCLM_le_log
  exact ⟨C, hC, fun hab _ hN _ hh ↦ by rw [projDECLM_def]; exact hbd ℂ hab _ _ _ _ _ _ hN hh⟩

end Papers.arxiv_2503_11569
