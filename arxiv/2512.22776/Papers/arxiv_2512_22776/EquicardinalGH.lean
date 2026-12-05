module

public import Papers.arxiv_2512_22776.Pseudometrics

/-!
# Equicardinal and Bijective Gromov–Hausdorff Distances

This module formalizes Subsection 4.1 of Bogatyĭ–Reznichenko–Tuzhilin,
*Surjective Mappings in the Hyers–Ulam Theorem and the Gromov–Hausdorff Distance*
(`arXiv:2512.22776`, `ghm-10english.tex`, staged `2025-12-28`).

We work natively in `[0, ∞]` (`ℝ≥0∞`) over arbitrary `PseudoEMetricSpace` carriers so that empty
bijection families naturally receive infimum `⊤` without finite-truncation artifacts.

## Main declarations

- **Map classes and pair families**:
  `Papers.arxiv_2512_22776.injMaps`, `Papers.arxiv_2512_22776.surjMaps`,
  `Papers.arxiv_2512_22776.bijMaps`, `Papers.arxiv_2512_22776.injPairFamily`,
  `Papers.arxiv_2512_22776.surjPairFamily`, `Papers.arxiv_2512_22776.bijPairFamily`,
  `Papers.arxiv_2512_22776.invBijPairFamily`, and inclusion relations.
- **Equicardinal and bijective Gromov–Hausdorff pseudometrics**:
  `Papers.arxiv_2512_22776.eghDistIn`, `Papers.arxiv_2512_22776.eghDistSurj`,
  `Papers.arxiv_2512_22776.eghDistBij`, `Papers.arxiv_2512_22776.eghDistInv`,
  `Papers.arxiv_2512_22776.emghDistIn`, `Papers.arxiv_2512_22776.emghDistSurj`,
  `Papers.arxiv_2512_22776.emghDistBij`, `Papers.arxiv_2512_22776.emghDistInv`, and the
  monotonicity chain relating them.
- **Bijection symmetries and identifications**:
  Proposition `\ref{prop:1-1equal}` (`Papers.arxiv_2512_22776.edistPlus_equiv_symm`,
  `Papers.arxiv_2512_22776.edistMinus_equiv_symm`,
  `Papers.arxiv_2512_22776.ecodistPlus_equiv_symm`,
  `Papers.arxiv_2512_22776.ecodistMinus_equiv_symm`,
  `Papers.arxiv_2512_22776.emetricDistortion_equiv_symm`,
  `Papers.arxiv_2512_22776.emetricCodistortion_equiv_symm`,
  `Papers.arxiv_2512_22776.emghDistPair_equiv_symm`,
  `Papers.arxiv_2512_22776.eghDistPair_equiv_symm`), Corollary `\ref{cor:ghi}`
  (`Papers.arxiv_2512_22776.emghDistInv_eq_eghDistInv`,
  `Papers.arxiv_2512_22776.eghDistInv_eq_half_iInf_equiv`,
  `Papers.arxiv_2512_22776.eghDistInv_eq_half_iInf_equiv_symm`), and Proposition
  `\ref{prop:dghbi=dghi}` (`Papers.arxiv_2512_22776.emghDistBij_eq_eghDistInv`,
  `Papers.arxiv_2512_22776.eghDistBij_eq_emghDistBij`).
- **Non-vacuity witness**:
  `Papers.arxiv_2512_22776.equicardinal_dist_real_witness`.

## Source correspondence

- Subsection 4.1 (`\label{ssec:peq}`, `ghm-10english.tex`, lines 305–368): `injMaps`, `surjMaps`,
  `bijMaps`, `injPairFamily`, `surjPairFamily`, `bijPairFamily`, `invBijPairFamily`, `eghDistIn`,
  `eghDistSurj`, `eghDistBij`, `eghDistInv`, `emghDistIn`, `emghDistSurj`, `emghDistBij`,
  `emghDistInv`, monotonicity chain, Proposition `\ref{prop:1-1equal}`, Corollary `\ref{cor:ghi}`,
  and Proposition `\ref{prop:dghbi=dghi}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_22776

open Metric
open scoped ENNReal NNReal

section Equicardinal

/-- Set $\mathcal{M}_{\mathrm{in}}(X, Y)$ of injective maps from $X$ to $Y$. -/
def injMaps (X Y : Type*) : Set (X → Y) := {f | Function.Injective f}

theorem injMaps_def (X Y : Type*) : injMaps X Y = {f | Function.Injective f} := by rfl

@[simp, grind =]
theorem mem_injMaps_iff {X Y : Type*} {f : X → Y} :
    f ∈ injMaps X Y ↔ Function.Injective f := Iff.rfl

/-- Set $\mathcal{M}_{\mathrm{sur}}(X, Y)$ of surjective maps from $X$ to $Y$. -/
def surjMaps (X Y : Type*) : Set (X → Y) := {f | Function.Surjective f}

theorem surjMaps_def (X Y : Type*) : surjMaps X Y = {f | Function.Surjective f} := by rfl

@[simp, grind =]
theorem mem_surjMaps_iff {X Y : Type*} {f : X → Y} :
    f ∈ surjMaps X Y ↔ Function.Surjective f := Iff.rfl

/-- Set $\mathcal{M}_{\mathrm{bi}}(X, Y)$ of bijective maps from $X$ to $Y$. -/
def bijMaps (X Y : Type*) : Set (X → Y) := {f | Function.Bijective f}

theorem bijMaps_def (X Y : Type*) : bijMaps X Y = {f | Function.Bijective f} := by rfl

@[simp, grind =]
theorem mem_bijMaps_iff {X Y : Type*} {f : X → Y} :
    f ∈ bijMaps X Y ↔ Function.Bijective f := Iff.rfl

/-- Set $\mathcal{F}_{\mathrm{in}}(X, Y) =
\mathcal{M}_{\mathrm{in}}(X, Y) \times \mathcal{M}_{\mathrm{in}}(Y, X)$. -/
def injPairFamily (X Y : Type*) : Set ((X → Y) × (Y → X)) := injMaps X Y ×ˢ injMaps Y X

theorem injPairFamily_def (X Y : Type*) : injPairFamily X Y = injMaps X Y ×ˢ injMaps Y X := by rfl

@[simp, grind =]
theorem mem_injPairFamily_iff {X Y : Type*} {p : (X → Y) × (Y → X)} :
    p ∈ injPairFamily X Y ↔ Function.Injective p.1 ∧ Function.Injective p.2 := Iff.rfl

/-- Set $\mathcal{F}_{\mathrm{sur}}(X, Y) =
\mathcal{M}_{\mathrm{sur}}(X, Y) \times \mathcal{M}_{\mathrm{sur}}(Y, X)$. -/
def surjPairFamily (X Y : Type*) : Set ((X → Y) × (Y → X)) := surjMaps X Y ×ˢ surjMaps Y X

theorem surjPairFamily_def (X Y : Type*) :
    surjPairFamily X Y = surjMaps X Y ×ˢ surjMaps Y X := by rfl

@[simp, grind =]
theorem mem_surjPairFamily_iff {X Y : Type*} {p : (X → Y) × (Y → X)} :
    p ∈ surjPairFamily X Y ↔ Function.Surjective p.1 ∧ Function.Surjective p.2 := Iff.rfl

/-- Set $\mathcal{F}_{\mathrm{bi}}(X, Y) =
\mathcal{M}_{\mathrm{bi}}(X, Y) \times \mathcal{M}_{\mathrm{bi}}(Y, X)$. -/
def bijPairFamily (X Y : Type*) : Set ((X → Y) × (Y → X)) := bijMaps X Y ×ˢ bijMaps Y X

theorem bijPairFamily_def (X Y : Type*) : bijPairFamily X Y = bijMaps X Y ×ˢ bijMaps Y X := by rfl

@[simp, grind =]
theorem mem_bijPairFamily_iff {X Y : Type*} {p : (X → Y) × (Y → X)} :
    p ∈ bijPairFamily X Y ↔ Function.Bijective p.1 ∧ Function.Bijective p.2 := Iff.rfl

/-- Set $\mathcal{F}_i(X, Y) = \{(f, f^{-1}) : f \in \mathcal{M}_{\mathrm{bi}}(X, Y)\}$. -/
def invBijPairFamily (X Y : Type*) : Set ((X → Y) × (Y → X)) :=
  Set.range (fun f : X ≃ Y ↦ ((f : X → Y), (f.symm : Y → X)))

theorem invBijPairFamily_def (X Y : Type*) :
    invBijPairFamily X Y = Set.range (fun f : X ≃ Y ↦ ((f : X → Y), (f.symm : Y → X))) := by rfl

@[simp, grind =]
theorem mem_invBijPairFamily_iff {X Y : Type*} {p : (X → Y) × (Y → X)} :
    p ∈ invBijPairFamily X Y ↔ ∃ e : X ≃ Y, ((e : X → Y), (e.symm : Y → X)) = p := Iff.rfl

/-- Bijective maps are injective. -/
theorem bijMaps_subset_injMaps (X Y : Type*) : bijMaps X Y ⊆ injMaps X Y :=
  fun _ hf ↦ hf.injective

/-- Bijective maps are surjective. -/
theorem bijMaps_subset_surjMaps (X Y : Type*) : bijMaps X Y ⊆ surjMaps X Y :=
  fun _ hf ↦ hf.surjective

/-- Bijective map pairs are injective map pairs. -/
theorem bijPairFamily_subset_injPairFamily (X Y : Type*) :
    bijPairFamily X Y ⊆ injPairFamily X Y :=
  Set.prod_mono (bijMaps_subset_injMaps X Y) (bijMaps_subset_injMaps Y X)

/-- Bijective map pairs are surjective map pairs. -/
theorem bijPairFamily_subset_surjPairFamily (X Y : Type*) :
    bijPairFamily X Y ⊆ surjPairFamily X Y :=
  Set.prod_mono (bijMaps_subset_surjMaps X Y) (bijMaps_subset_surjMaps Y X)

/-- Mutually inverse bijection pairs are bijective map pairs. -/
theorem invBijPairFamily_subset_bijPairFamily (X Y : Type*) :
    invBijPairFamily X Y ⊆ bijPairFamily X Y := by
  rintro p hp
  obtain ⟨e, rfl⟩ := mem_invBijPairFamily_iff.mp hp
  rw [mem_bijPairFamily_iff]
  exact ⟨e.bijective, e.symm.bijective⟩

section Distances

variable (X Y : Type*) [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Injective GH distance $d_{GH}^{\mathrm{in}}(X, Y)$. -/
noncomputable def eghDistIn : ℝ≥0∞ := eghDistClass X Y (injPairFamily X Y)

theorem eghDistIn_def : eghDistIn X Y = eghDistClass X Y (injPairFamily X Y) := by rfl

/-- Surjective GH distance $d_{GH}^{\mathrm{sur}}(X, Y)$. -/
noncomputable def eghDistSurj : ℝ≥0∞ := eghDistClass X Y (surjPairFamily X Y)

theorem eghDistSurj_def : eghDistSurj X Y = eghDistClass X Y (surjPairFamily X Y) := by rfl

/-- Bijective GH distance $d_{GH}^{\mathrm{bi}}(X, Y)$. -/
noncomputable def eghDistBij : ℝ≥0∞ := eghDistClass X Y (bijPairFamily X Y)

theorem eghDistBij_def : eghDistBij X Y = eghDistClass X Y (bijPairFamily X Y) := by rfl

/-- Inverse-bijection GH distance $d_{GH}^i(X, Y)$. -/
noncomputable def eghDistInv : ℝ≥0∞ := eghDistClass X Y (invBijPairFamily X Y)

theorem eghDistInv_def : eghDistInv X Y = eghDistClass X Y (invBijPairFamily X Y) := by rfl

/-- Modified injective GH distance $md_{GH}^{\mathrm{in}}(X, Y)$. -/
noncomputable def emghDistIn : ℝ≥0∞ := emghDistClass X Y (injPairFamily X Y)

theorem emghDistIn_def : emghDistIn X Y = emghDistClass X Y (injPairFamily X Y) := by rfl

/-- Modified surjective GH distance $md_{GH}^{\mathrm{sur}}(X, Y)$. -/
noncomputable def emghDistSurj : ℝ≥0∞ := emghDistClass X Y (surjPairFamily X Y)

theorem emghDistSurj_def : emghDistSurj X Y = emghDistClass X Y (surjPairFamily X Y) := by rfl

/-- Modified bijective GH distance $md_{GH}^{\mathrm{bi}}(X, Y)$. -/
noncomputable def emghDistBij : ℝ≥0∞ := emghDistClass X Y (bijPairFamily X Y)

theorem emghDistBij_def : emghDistBij X Y = emghDistClass X Y (bijPairFamily X Y) := by rfl

/-- Modified inverse-bijection GH distance $md_{GH}^i(X, Y)$. -/
noncomputable def emghDistInv : ℝ≥0∞ := emghDistClass X Y (invBijPairFamily X Y)

theorem emghDistInv_def : emghDistInv X Y = emghDistClass X Y (invBijPairFamily X Y) := by rfl

/-- $md_{GH}^{\mathrm{in}}(X, Y) \le d_{GH}^{\mathrm{in}}(X, Y)$. -/
theorem emghDistIn_le_eghDistIn : emghDistIn X Y ≤ eghDistIn X Y :=
  emghDistClass_le_eghDistClass (injPairFamily X Y)

/-- $md_{GH}^{\mathrm{sur}}(X, Y) \le d_{GH}^{\mathrm{sur}}(X, Y)$. -/
theorem emghDistSurj_le_eghDistSurj : emghDistSurj X Y ≤ eghDistSurj X Y :=
  emghDistClass_le_eghDistClass (surjPairFamily X Y)

/-- $md_{GH}^{\mathrm{bi}}(X, Y) \le d_{GH}^{\mathrm{bi}}(X, Y)$. -/
theorem emghDistBij_le_eghDistBij : emghDistBij X Y ≤ eghDistBij X Y :=
  emghDistClass_le_eghDistClass (bijPairFamily X Y)

/-- $md_{GH}^i(X, Y) \le d_{GH}^i(X, Y)$. -/
theorem emghDistInv_le_eghDistInv : emghDistInv X Y ≤ eghDistInv X Y :=
  emghDistClass_le_eghDistClass (invBijPairFamily X Y)

/-- $d_{GH}(X, Y) \le d_{GH}^{\mathrm{in}}(X, Y)$. -/
theorem eghDist_le_eghDistIn : eghDist X Y ≤ eghDistIn X Y := by
  rw [eghDist_def, eghDistIn_def]
  exact eghDistClass_antitone (Set.subset_univ _)

/-- $d_{GH}^{\mathrm{in}}(X, Y) \le d_{GH}^{\mathrm{bi}}(X, Y)$. -/
theorem eghDistIn_le_eghDistBij : eghDistIn X Y ≤ eghDistBij X Y :=
  eghDistClass_antitone (bijPairFamily_subset_injPairFamily X Y)

/-- $d_{GH}^{\mathrm{bi}}(X, Y) \le d_{GH}^i(X, Y)$. -/
theorem eghDistBij_le_eghDistInv : eghDistBij X Y ≤ eghDistInv X Y :=
  eghDistClass_antitone (invBijPairFamily_subset_bijPairFamily X Y)

/-- $d_{GH}(X, Y) \le d_{GH}^{\mathrm{sur}}(X, Y)$. -/
theorem eghDist_le_eghDistSurj : eghDist X Y ≤ eghDistSurj X Y := by
  rw [eghDist_def, eghDistSurj_def]
  exact eghDistClass_antitone (Set.subset_univ _)

/-- $d_{GH}^{\mathrm{sur}}(X, Y) \le d_{GH}^{\mathrm{bi}}(X, Y)$. -/
theorem eghDistSurj_le_eghDistBij : eghDistSurj X Y ≤ eghDistBij X Y :=
  eghDistClass_antitone (bijPairFamily_subset_surjPairFamily X Y)

/-- $md_{GH}(X, Y) \le md_{GH}^{\mathrm{in}}(X, Y)$. -/
theorem emghDist_le_emghDistIn : emghDist X Y ≤ emghDistIn X Y := by
  rw [emghDist_def, emghDistIn_def]
  exact emghDistClass_antitone (Set.subset_univ _)

/-- $md_{GH}^{\mathrm{in}}(X, Y) \le md_{GH}^{\mathrm{bi}}(X, Y)$. -/
theorem emghDistIn_le_emghDistBij : emghDistIn X Y ≤ emghDistBij X Y :=
  emghDistClass_antitone (bijPairFamily_subset_injPairFamily X Y)

/-- $md_{GH}^{\mathrm{bi}}(X, Y) \le md_{GH}^i(X, Y)$. -/
theorem emghDistBij_le_emghDistInv : emghDistBij X Y ≤ emghDistInv X Y :=
  emghDistClass_antitone (invBijPairFamily_subset_bijPairFamily X Y)

/-- $md_{GH}(X, Y) \le md_{GH}^{\mathrm{sur}}(X, Y)$. -/
theorem emghDist_le_emghDistSurj : emghDist X Y ≤ emghDistSurj X Y := by
  rw [emghDist_def, emghDistSurj_def]
  exact emghDistClass_antitone (Set.subset_univ _)

/-- $md_{GH}^{\mathrm{sur}}(X, Y) \le md_{GH}^{\mathrm{bi}}(X, Y)$. -/
theorem emghDistSurj_le_emghDistBij : emghDistSurj X Y ≤ emghDistBij X Y :=
  emghDistClass_antitone (bijPairFamily_subset_surjPairFamily X Y)

end Distances

section BijectionSymmetries

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- For an equivalence $e : X \simeq Y$, $d_{e^{-1}}^+ = d_e^-$. -/
theorem edistPlus_equiv_symm (e : X ≃ Y) :
    edistPlus (e.symm : Y → X) = edistMinus (e : X → Y) := by
  refine le_antisymm ?_ ?_
  · rw [edistPlus_le_iff]
    intro y y'
    simpa only [e.apply_symm_apply] using
      edist_sub_edist_map_le_edistMinus (e : X → Y) (e.symm y) (e.symm y')
  · rw [edistMinus_le_iff]
    intro x x'
    simpa only [e.symm_apply_apply] using
      edist_map_sub_edist_le_edistPlus (e.symm : Y → X) (e x) (e x')

/-- For an equivalence $e : X \simeq Y$, $d_{e^{-1}}^- = d_e^+$. -/
theorem edistMinus_equiv_symm (e : X ≃ Y) :
    edistMinus (e.symm : Y → X) = edistPlus (e : X → Y) :=
  (edistPlus_equiv_symm e.symm).symm

/-- For an equivalence $e : X \simeq Y$, $d_{(e, e^{-1})}^+ = d_e^+$. -/
theorem ecodistPlus_equiv_symm (e : X ≃ Y) :
    ecodistPlus (e : X → Y) (e.symm : Y → X) = edistPlus (e : X → Y) := by
  refine le_antisymm ?_ ?_
  · rw [ecodistPlus_le_iff]
    intro x y
    simpa only [e.apply_symm_apply] using
      edist_map_sub_edist_le_edistPlus (e : X → Y) x (e.symm y)
  · rw [edistPlus_le_iff]
    intro x x'
    simpa only [e.symm_apply_apply] using
      edist_map_sub_edist_le_ecodistPlus (e : X → Y) (e.symm : Y → X) x (e x')

/-- For an equivalence $e : X \simeq Y$, $d_{(e, e^{-1})}^- = d_e^-$. -/
theorem ecodistMinus_equiv_symm (e : X ≃ Y) :
    ecodistMinus (e : X → Y) (e.symm : Y → X) = edistMinus (e : X → Y) := by
  refine le_antisymm ?_ ?_
  · rw [ecodistMinus_le_iff]
    intro x y
    simpa only [e.apply_symm_apply] using
      edist_sub_edist_map_le_edistMinus (e : X → Y) x (e.symm y)
  · rw [edistMinus_le_iff]
    intro x x'
    simpa only [e.symm_apply_apply] using
      edist_sub_edist_map_le_ecodistMinus (e : X → Y) (e.symm : Y → X) x (e x')

/-- Inversion preserves extended metric distortion: $\mathrm{edis}(e^{-1}) = \mathrm{edis}(e)$. -/
theorem emetricDistortion_equiv_symm (e : X ≃ Y) :
    emetricDistortion (e.symm : Y → X) = emetricDistortion (e : X → Y) := by
  rw [emetricDistortion_def, emetricDistortion_def, edistPlus_equiv_symm, edistMinus_equiv_symm,
    max_comm]

/-- For an equivalence $e : X \simeq Y$, $\mathrm{ecodis}(e, e^{-1}) = \mathrm{edis}(e)$. -/
theorem emetricCodistortion_equiv_symm (e : X ≃ Y) :
    emetricCodistortion (e : X → Y) (e.symm : Y → X) = emetricDistortion (e : X → Y) := by
  rw [emetricCodistortion_def, emetricDistortion_def, ecodistPlus_equiv_symm,
    ecodistMinus_equiv_symm]

/-- For an equivalence $e : X \simeq Y$, $md_{GH}(e, e^{-1}) = \frac{1}{2}\mathrm{edis}(e)$. -/
theorem emghDistPair_equiv_symm (e : X ≃ Y) :
    emghDistPair (e : X → Y) (e.symm : Y → X) = (emetricDistortion (e : X → Y)) / 2 := by
  rw [emghDistPair_def, emetricDistortion_equiv_symm, max_self]

/-- For an equivalence $e : X \simeq Y$, $d_{GH}(e, e^{-1}) = \frac{1}{2}\mathrm{edis}(e)$. -/
theorem eghDistPair_equiv_symm (e : X ≃ Y) :
    eghDistPair (e : X → Y) (e.symm : Y → X) = (emetricDistortion (e : X → Y)) / 2 := by
  rw [eghDistPair_def, emetricDistortion_equiv_symm, emetricCodistortion_equiv_symm, max_self,
    max_self]

variable (X Y)

/-- Inverse-bijection modified GH distance equals inverse-bijection GH distance:
$md_{GH}^i(X, Y) = d_{GH}^i(X, Y)$. -/
theorem emghDistInv_eq_eghDistInv : emghDistInv X Y = eghDistInv X Y := by
  rw [emghDistInv_def, eghDistInv_def, emghDistClass_def, eghDistClass_def]
  refine le_antisymm (iInf₂_mono fun p _ ↦ emghDistPair_le_eghDistPair p.1 p.2) ?_
  refine le_iInf₂ fun p hp ↦ ?_
  obtain ⟨e, rfl⟩ := mem_invBijPairFamily_iff.mp hp
  refine iInf₂_le_of_le ((e : X → Y), (e.symm : Y → X))
    (mem_invBijPairFamily_iff.mpr ⟨e, rfl⟩) ?_
  rw [eghDistPair_equiv_symm, emghDistPair_equiv_symm]

/-- Infimum over equivalences $X \simeq Y$ for `eghDistInv`:
$d_{GH}^i(X, Y) = \frac{1}{2}\inf_{e : X \simeq Y} \mathrm{edis}(e)$. -/
theorem eghDistInv_eq_half_iInf_equiv :
    eghDistInv X Y = (⨅ e : X ≃ Y, emetricDistortion (e : X → Y)) / 2 := by
  rw [eghDistInv_def, eghDistClass_def, ENNReal.iInf_div_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun e ↦ iInf₂_le_of_le ((e : X → Y), (e.symm : Y → X))
      (mem_invBijPairFamily_iff.mpr ⟨e, rfl⟩) ?_
    rw [eghDistPair_equiv_symm]
  · refine le_iInf₂ fun p hp ↦ ?_
    obtain ⟨e, rfl⟩ := mem_invBijPairFamily_iff.mp hp
    rw [eghDistPair_equiv_symm]
    exact iInf_le (fun f : X ≃ Y ↦ emetricDistortion (f : X → Y) / 2) e

/-- Infimum over reverse equivalences $Y \simeq X$ for `eghDistInv`:
$d_{GH}^i(X, Y) = \frac{1}{2}\inf_{e : Y \simeq X} \mathrm{edis}(e)$. -/
theorem eghDistInv_eq_half_iInf_equiv_symm :
    eghDistInv X Y = (⨅ e : Y ≃ X, emetricDistortion (e : Y → X)) / 2 := by
  rw [eghDistInv_eq_half_iInf_equiv]
  congr 1
  refine le_antisymm ?_ ?_
  · exact le_iInf fun e ↦ (iInf_le (fun f : X ≃ Y ↦ emetricDistortion (f : X → Y)) e.symm).trans
      (emetricDistortion_equiv_symm e.symm).ge
  · exact le_iInf fun e ↦ (iInf_le (fun g : Y ≃ X ↦ emetricDistortion (g : Y → X)) e.symm).trans
      (emetricDistortion_equiv_symm e).le

/-- Modified bijective GH distance equals inverse-bijection GH distance:
$md_{GH}^{\mathrm{bi}}(X, Y) = d_{GH}^i(X, Y)$. -/
theorem emghDistBij_eq_eghDistInv : emghDistBij X Y = eghDistInv X Y := by
  refine le_antisymm ((emghDistBij_le_emghDistInv X Y).trans (emghDistInv_eq_eghDistInv X Y).le) ?_
  rw [eghDistInv_eq_half_iInf_equiv, ENNReal.iInf_div_of_ne two_ne_zero ENNReal.ofNat_ne_top,
    emghDistBij_def, emghDistClass_def]
  refine le_iInf₂ fun p hp ↦ ?_
  rw [mem_bijPairFamily_iff] at hp
  let e : X ≃ Y := Equiv.ofBijective p.1 hp.1
  have he : (e : X → Y) = p.1 := rfl
  calc
    (⨅ f : X ≃ Y, emetricDistortion (f : X → Y) / 2)
      ≤ emetricDistortion (e : X → Y) / 2 :=
        iInf_le (fun f : X ≃ Y ↦ emetricDistortion (f : X → Y) / 2) e
    _ = emetricDistortion p.1 / 2 := by rw [he]
    _ ≤ max (emetricDistortion p.1) (emetricDistortion p.2) / 2 := by
      gcongr; exact le_max_left _ _
    _ = emghDistPair p.1 p.2 := (emghDistPair_def p.1 p.2).symm

/-- Bijective GH distance equals modified bijective GH distance:
$d_{GH}^{\mathrm{bi}}(X, Y) = md_{GH}^{\mathrm{bi}}(X, Y)$. -/
theorem eghDistBij_eq_emghDistBij : eghDistBij X Y = emghDistBij X Y :=
  le_antisymm ((eghDistBij_le_eghDistInv X Y).trans (emghDistBij_eq_eghDistInv X Y).ge)
    (emghDistBij_le_eghDistBij X Y)

end BijectionSymmetries

/-- Non-vacuity witness on `ℝ`: all equicardinal Gromov–Hausdorff distances between `ℝ` and `ℝ`
vanish, realized by `Equiv.refl ℝ`. -/
theorem equicardinal_dist_real_witness :
    eghDistIn ℝ ℝ = 0 ∧ eghDistSurj ℝ ℝ = 0 ∧ eghDistBij ℝ ℝ = 0 ∧ eghDistInv ℝ ℝ = 0 := by
  have hInv : eghDistInv ℝ ℝ = 0 := by
    rw [← nonpos_iff_eq_zero, eghDistInv_def]
    refine (eghDistClass_le (p := ((Equiv.refl ℝ : ℝ → ℝ), ((Equiv.refl ℝ).symm : ℝ → ℝ)))
      (mem_invBijPairFamily_iff.mpr ⟨Equiv.refl ℝ, rfl⟩)).trans ?_
    rw [eghDistPair_equiv_symm (Equiv.refl ℝ)]
    have hid : ((Equiv.refl ℝ : ℝ ≃ ℝ) : ℝ → ℝ) = id := rfl
    rw [hid, emetricDistortion_id]
    simp
  have hBij : eghDistBij ℝ ℝ = 0 :=
    nonpos_iff_eq_zero.mp ((eghDistBij_le_eghDistInv ℝ ℝ).trans hInv.le)
  have hIn : eghDistIn ℝ ℝ = 0 :=
    nonpos_iff_eq_zero.mp ((eghDistIn_le_eghDistBij ℝ ℝ).trans hBij.le)
  have hSurj : eghDistSurj ℝ ℝ = 0 :=
    nonpos_iff_eq_zero.mp ((eghDistSurj_le_eghDistBij ℝ ℝ).trans hBij.le)
  exact ⟨hIn, hSurj, hBij, hInv⟩

end Equicardinal

end Papers.arxiv_2512_22776
