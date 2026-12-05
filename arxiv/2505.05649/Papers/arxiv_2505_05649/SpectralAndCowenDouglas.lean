module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Pietrzycki, "Cowen-Douglas operators
   and analytic continuation", arXiv:2505.05649, https://arxiv.org/abs/2505.05649. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05649.Defs
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Polynomial and Resolvent Spans, Approximate Point Spectrum, and Cowen--Douglas Class

Formalizes the polynomial-vs-resolvent span theorem, the approximate-point and point-spectrum
characterization on invariant subspaces, and the Cowen--Douglas classification theorem under strong
operator convergence `(Mz ^ k) ∘L (L ^ k) → 0`, formalized under standard Lean axioms.

## Main declarations

* `polySpan`, `resolventSpan`, `unboundedResolventSpan`: closed linear spans of polynomial images
  `Mz ^ k (ker L)`, all resolvent images `(Mz - λ • 1)⁻¹ (ker L)`, and resolvent images over the
  unbounded connected component of `(spectrum ℂ Mz)ᶜ`.
* `polySpan_eq_unboundedResolventSpan`, `polySpan_le_resolventSpan`,
  `polySpan_eq_top_of_sot_tendsto_zero`, `resolventSpan_eq_top_of_sot_tendsto_zero`: equality of
  `polySpan` with `unboundedResolventSpan`, containment in `resolventSpan`, and density of both
  under strong operator convergence `(Mz ^ k) ∘L (L ^ k) → 0` (Lemma `rpps`).
* `invResComplement`, `approximatePointSpectrum_restrictInvariant_inter_eq`,
  `hasEigenvalue_restrictInvariant_inter_eq`, `IsSection2Space.dopel`: three-way spectral
  characterization on `(spectrum ℂ Mz)ᶜ` for closed `L`-invariant subspaces (Theorem `dopel`).
* `IsSection2Space.isConnected_compl_spectrum_of_sot`,
  `IsSection2Space.isCowenDouglas_of_sot_tendsto_zero`: connectedness of `(spectrum ℂ Mz)ᶜ` and
  membership `L ∈ B_n(Ω')` on `Ω' = {λ⁻¹ | λ ∉ spectrum ℂ Mz}` when `(Mz ^ k) ∘L (L ^ k) → 0` in
  the strong operator topology (Theorem `iscd`).

## Source correspondence

Formalizes Lemma `rpps`, Theorem `dopel`, and Theorem `iscd` of Paweł Pietrzycki,
"Cowen-Douglas operators and analytic continuation", `arXiv:2505.05649`.

## Formalization Notes

See `README.md#formalization-notes` regarding the disconnected-resolvent-set obstruction to
unconditional equality `polySpan = resolventSpan` in Lemma `rpps`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2505_05649

/-! ### Shifted resolvent identities and norm estimates -/

section Helpers

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

private lemma isUnit_sub_smul_of_notMem_spectrum {Mz : B →L[ℂ] B} {lam : ℂ}
    (hlam : lam ∉ spectrum ℂ Mz) : IsUnit (Mz - lam • (1 : B →L[ℂ] B)) := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hlam
  simpa [neg_sub] using hlam.neg

private lemma sub_smul_comp_ringInverse {Mz : B →L[ℂ] B} {lam : ℂ}
    (hlam : lam ∉ spectrum ℂ Mz) :
    (Mz - lam • (1 : B →L[ℂ] B)) ∘L Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_sub_smul_of_notMem_spectrum hlam)

private lemma ringInverse_comp_sub_smul {Mz : B →L[ℂ] B} {lam : ℂ}
    (hlam : lam ∉ spectrum ℂ Mz) :
    Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) ∘L (Mz - lam • (1 : B →L[ℂ] B)) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_sub_smul_of_notMem_spectrum hlam)

private lemma sub_smul_ringInverse_apply {Mz : B →L[ℂ] B} {lam : ℂ}
    (hlam : lam ∉ spectrum ℂ Mz) (x : B) :
    (Mz - lam • (1 : B →L[ℂ] B)) (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) x) = x :=
  DFunLike.congr_fun (sub_smul_comp_ringInverse hlam) x

private lemma ringInverse_sub_smul_apply {Mz : B →L[ℂ] B} {lam : ℂ}
    (hlam : lam ∉ spectrum ℂ Mz) (x : B) :
    Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) ((Mz - lam • (1 : B →L[ℂ] B)) x) = x :=
  DFunLike.congr_fun (ringInverse_comp_sub_smul hlam) x

private lemma comp_sub_smul_of_left_inv {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1) (lam : ℂ) :
    L ∘L (Mz - lam • (1 : B →L[ℂ] B)) = (1 : B →L[ℂ] B) - lam • L := by
  ext x
  simp [ContinuousLinearMap.comp_apply, DFunLike.congr_fun hL x]

private lemma ringInverse_sub_smul_eq_neg_inv_smul_oneSub [CompleteSpace B]
    (Mz : B →L[ℂ] B) {lam : ℂ} (hnorm : ‖Mz‖ < ‖lam‖) :
    ∃ u : (B →L[ℂ] B)ˣ,
      (u : B →L[ℂ] B) = 1 - lam⁻¹ • Mz ∧
      Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) = (-lam)⁻¹ • (↑u⁻¹ : B →L[ℂ] B) := by
  have hlam0 : lam ≠ 0 := by
    intro rfl
    simp only [norm_zero] at hnorm
    linarith [norm_nonneg Mz]
  have ha_norm : ‖lam⁻¹ • Mz‖ < 1 := by
    rw [norm_smul, norm_inv]
    calc ‖lam‖⁻¹ * ‖Mz‖ < ‖lam‖⁻¹ * ‖lam‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hlam0)
  let u := Units.oneSub (lam⁻¹ • Mz) ha_norm
  have hu_val : (u : B →L[ℂ] B) = 1 - lam⁻¹ • Mz := rfl
  have hfac : Mz - lam • (1 : B →L[ℂ] B) = (-lam) • (u : B →L[ℂ] B) := by
    rw [hu_val, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hlam0]
    simp only [neg_smul, one_smul, sub_neg_eq_add]
    abel
  have hmul_r : (Mz - lam • (1 : B →L[ℂ] B)) * ((-lam)⁻¹ • (↑u⁻¹ : B →L[ℂ] B)) = 1 := by
    rw [hfac, smul_mul_smul_comm, mul_inv_cancel₀ (neg_ne_zero.mpr hlam0), one_smul,
      Units.mul_inv]
  have hmul_l : ((-lam)⁻¹ • (↑u⁻¹ : B →L[ℂ] B)) * (Mz - lam • (1 : B →L[ℂ] B)) = 1 := by
    rw [hfac, smul_mul_smul_comm, inv_mul_cancel₀ (neg_ne_zero.mpr hlam0), one_smul,
      Units.inv_mul]
  let v : (B →L[ℂ] B)ˣ := ⟨Mz - lam • (1 : B →L[ℂ] B), (-lam)⁻¹ • (↑u⁻¹ : B →L[ℂ] B),
    hmul_r, hmul_l⟩
  refine ⟨u, hu_val, ?_⟩
  change Ring.inverse (v : B →L[ℂ] B) = _
  rw [Ring.inverse_unit]
  rfl

private lemma norm_ringInverse_sub_smul_le [CompleteSpace B] (Mz : B →L[ℂ] B)
    {lam : ℂ} (hnorm : ‖Mz‖ < ‖lam‖) :
    ‖Ring.inverse (Mz - lam • (1 : B →L[ℂ] B))‖ ≤ (‖lam‖ - ‖Mz‖)⁻¹ := by
  have hlam_pos : 0 < ‖lam‖ := (norm_nonneg Mz).trans_lt hnorm
  obtain ⟨u, hu_val, hinv⟩ := ringInverse_sub_smul_eq_neg_inv_smul_oneSub Mz hnorm
  have ha_norm : ‖lam⁻¹ • Mz‖ < 1 := by
    rw [norm_smul, norm_inv]
    calc ‖lam‖⁻¹ * ‖Mz‖ < ‖lam‖⁻¹ * ‖lam‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ hlam_pos.ne'
  have hu_eq : (↑u⁻¹ : B →L[ℂ] B) = 1 + (lam⁻¹ • Mz) * (↑u⁻¹ : B →L[ℂ] B) := by
    have h1 : (1 - lam⁻¹ • Mz) * (↑u⁻¹ : B →L[ℂ] B) = 1 := by
      rw [← hu_val, Units.mul_inv]
    calc (↑u⁻¹ : B →L[ℂ] B)
        = (1 - lam⁻¹ • Mz) * (↑u⁻¹ : B →L[ℂ] B) + (lam⁻¹ • Mz) * (↑u⁻¹ : B →L[ℂ] B) := by
            rw [sub_mul, one_mul, sub_add_cancel]
      _ = 1 + (lam⁻¹ • Mz) * (↑u⁻¹ : B →L[ℂ] B) := by rw [h1]
  have hu_le : ‖(↑u⁻¹ : B →L[ℂ] B)‖ ≤ (1 - ‖lam⁻¹ • Mz‖)⁻¹ := by
    have h1 : ‖(↑u⁻¹ : B →L[ℂ] B)‖ ≤ 1 + ‖lam⁻¹ • Mz‖ * ‖(↑u⁻¹ : B →L[ℂ] B)‖ := by
      calc ‖(↑u⁻¹ : B →L[ℂ] B)‖
          = ‖1 + (lam⁻¹ • Mz) * (↑u⁻¹ : B →L[ℂ] B)‖ := by conv_lhs => rw [hu_eq]
        _ ≤ ‖(1 : B →L[ℂ] B)‖ + ‖(lam⁻¹ • Mz) * (↑u⁻¹ : B →L[ℂ] B)‖ := norm_add_le _ _
        _ ≤ 1 + ‖lam⁻¹ • Mz‖ * ‖(↑u⁻¹ : B →L[ℂ] B)‖ := by
            gcongr
            · exact ContinuousLinearMap.norm_id_le
            · exact ContinuousLinearMap.opNorm_comp_le _ _
    have hpos : 0 < 1 - ‖lam⁻¹ • Mz‖ := sub_pos.mpr ha_norm
    have h2 : (1 - ‖lam⁻¹ • Mz‖) * ‖(↑u⁻¹ : B →L[ℂ] B)‖ ≤ 1 := by linarith
    calc ‖(↑u⁻¹ : B →L[ℂ] B)‖
        = (1 - ‖lam⁻¹ • Mz‖)⁻¹ * ((1 - ‖lam⁻¹ • Mz‖) * ‖(↑u⁻¹ : B →L[ℂ] B)‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (1 - ‖lam⁻¹ • Mz‖)⁻¹ * 1 := by gcongr
      _ = (1 - ‖lam⁻¹ • Mz‖)⁻¹ := mul_one _
  rw [hinv, norm_smul, norm_inv, norm_neg]
  calc ‖lam‖⁻¹ * ‖(↑u⁻¹ : B →L[ℂ] B)‖
      ≤ ‖lam‖⁻¹ * (1 - ‖lam⁻¹ • Mz‖)⁻¹ := by gcongr
    _ = (‖lam‖ - ‖Mz‖)⁻¹ := by
        rw [norm_smul, norm_inv, ← mul_inv_rev, mul_comm (1 - ‖lam‖⁻¹ * ‖Mz‖) ‖lam‖,
          mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]

private lemma notMem_spectrum_of_norm_lt [CompleteSpace B] (Mz : B →L[ℂ] B) {lam : ℂ}
    (hnorm : ‖Mz‖ < ‖lam‖) : lam ∉ spectrum ℂ Mz := by
  rw [spectrum.notMem_iff, ← spectrum.mem_resolventSet_iff]
  refine spectrum.mem_resolventSet_of_norm_lt_mul ?_
  calc ‖Mz‖ * ‖(1 : B →L[ℂ] B)‖ ≤ ‖Mz‖ * 1 := by
        gcongr; exact ContinuousLinearMap.norm_id_le
    _ = ‖Mz‖ := mul_one _
    _ < ‖lam‖ := hnorm

private lemma isPathConnected_norm_gt (R : ℝ) (hR : 0 ≤ R) :
    IsPathConnected {lam : ℂ | R < ‖lam‖} := by
  let S : Set ℂ := {lam : ℂ | R < ‖lam‖}
  let c : ℂ := ((R + 1 : ℝ) : ℂ)
  have hc_norm : ‖c‖ = R + 1 := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by linarith)
  have hc : c ∈ S := by
    change R < ‖c‖
    rw [hc_norm]
    linarith
  refine ⟨c, hc, ?_⟩
  intro z hz
  change R < ‖z‖ at hz
  have hz_pos : 0 < ‖z‖ := hR.trans_lt hz
  let z' : ℂ := ((R + 1) / ‖z‖ : ℝ) • z
  have hz'_norm : ‖z'‖ = R + 1 := by
    simp only [z', norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), div_mul_cancel₀ _ hz_pos.ne']
  have hseg : segment ℝ z z' ⊆ S := by
    intro w hw
    rw [segment_eq_image'] at hw
    rcases hw with ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have ht_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcoeff : 0 < (1 - t) + t * ((R + 1) / ‖z‖) := by
      rcases eq_or_lt_of_le ht0 with rfl | htp
      · norm_num
      · have : 0 < t * ((R + 1) / ‖z‖) := by positivity
        linarith
    have hpt : z + t • (z' - z) = ((1 - t) + t * ((R + 1) / ‖z‖)) • z := by
      simp only [z']
      module
    change R < ‖z + t • (z' - z)‖
    rw [hpt, norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff]
    calc R = (1 - t) * R + t * R := by ring
      _ < (1 - t) * ‖z‖ + t * (R + 1) := by
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · linarith
          · have h1 : (1 - t) * R ≤ (1 - t) * ‖z‖ := mul_le_mul_of_nonneg_left hz.le ht_nonneg
            have h2 : t * R < t * (R + 1) := mul_lt_mul_of_pos_left (by linarith) ht_pos
            linarith
      _ = ((1 - t) + t * ((R + 1) / ‖z‖)) * ‖z‖ := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hz_pos.ne']
  have hJ1 : JoinedIn S z z' := JoinedIn.of_segment_subset hseg
  have hsphere : IsPathConnected (Metric.sphere (0 : ℂ) (R + 1)) :=
    isPathConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 (by linarith)
  have hsphere_sub : Metric.sphere (0 : ℂ) (R + 1) ⊆ S := fun w hw ↦ by
    change R < ‖w‖
    rw [mem_sphere_zero_iff_norm.mp hw]
    linarith
  have hz'_sph : z' ∈ Metric.sphere (0 : ℂ) (R + 1) := by simpa [mem_sphere_zero_iff_norm]
  have hc_sph : c ∈ Metric.sphere (0 : ℂ) (R + 1) := by simpa [mem_sphere_zero_iff_norm]
  have hJ2 : JoinedIn S z' c := (hsphere.joinedIn z' hz'_sph c hc_sph).mono hsphere_sub
  exact (hJ1.trans hJ2).symm

private lemma norm_gt_subset_connectedComponentIn [CompleteSpace B] (Mz : B →L[ℂ] B) :
    {lam : ℂ | ‖Mz‖ < ‖lam‖} ⊆
      connectedComponentIn (spectrum ℂ Mz)ᶜ ((‖Mz‖ + 1 : ℝ) : ℂ) := by
  have hconn := isPathConnected_norm_gt ‖Mz‖ (norm_nonneg Mz)
  refine hconn.isConnected.isPreconnected.subset_connectedComponentIn ?_ ?_
  · change ‖Mz‖ < ‖((‖Mz‖ + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [norm_nonneg Mz])]
    linarith
  · exact fun lam hlam ↦ notMem_spectrum_of_norm_lt Mz hlam

end Helpers

/-! ### Polynomial span, resolvent span, and Lemma `rpps` -/

section PolynomialAndResolventSpan

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- The closed linear span of the polynomial orbit `{Mz ^ k h | k : ℕ, h ∈ ker L}`. -/
def polySpan (Mz L : B →L[ℂ] B) : Submodule ℂ B :=
  (⨆ k : ℕ, Submodule.map ((Mz ^ k : B →L[ℂ] B) : B →ₗ[ℂ] B)
    (LinearMap.ker (L : B →ₗ[ℂ] B))).topologicalClosure

/-- Definitional unfolding of `polySpan`. -/
theorem polySpan_def (Mz L : B →L[ℂ] B) :
    polySpan Mz L =
      (⨆ k : ℕ, Submodule.map ((Mz ^ k : B →L[ℂ] B) : B →ₗ[ℂ] B)
        (LinearMap.ker (L : B →ₗ[ℂ] B))).topologicalClosure :=
  rfl

/-- `polySpan Mz L` is a closed submodule of `B`. -/
theorem isClosed_polySpan (Mz L : B →L[ℂ] B) : IsClosed (polySpan Mz L : Set B) :=
  Submodule.isClosed_topologicalClosure _

/-- Every polynomial image `(Mz ^ k) h` of `h ∈ ker L` lies in `polySpan Mz L`. -/
theorem pow_apply_mem_polySpan {Mz L : B →L[ℂ] B} {k : ℕ} {h : B}
    (hh : h ∈ LinearMap.ker (L : B →ₗ[ℂ] B)) : (Mz ^ k) h ∈ polySpan Mz L := by
  rw [polySpan_def]
  exact Submodule.le_topologicalClosure _
    (Submodule.mem_iSup_of_mem k ⟨h, hh, rfl⟩)

/-- Every vector in `ker L` lies in `polySpan Mz L`. -/
theorem mem_polySpan_of_mem_ker {Mz L : B →L[ℂ] B} {h : B}
    (hh : h ∈ LinearMap.ker (L : B →ₗ[ℂ] B)) : h ∈ polySpan Mz L := by
  simpa only [pow_zero, one_apply_eq_self] using pow_apply_mem_polySpan (k := 0) hh

/-- The closed linear span of `(Mz - λ • 1)⁻¹ h` over all `λ ∉ spectrum ℂ Mz` and `h ∈ ker L`. -/
def resolventSpan (Mz L : B →L[ℂ] B) : Submodule ℂ B :=
  (⨆ lam ∈ (spectrum ℂ Mz)ᶜ,
    Submodule.map ((Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) : B →L[ℂ] B) : B →ₗ[ℂ] B)
      (LinearMap.ker (L : B →ₗ[ℂ] B))).topologicalClosure

/-- Definitional unfolding of `resolventSpan`. -/
theorem resolventSpan_def (Mz L : B →L[ℂ] B) :
    resolventSpan Mz L =
      (⨆ lam ∈ (spectrum ℂ Mz)ᶜ,
        Submodule.map ((Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) : B →L[ℂ] B) : B →ₗ[ℂ] B)
          (LinearMap.ker (L : B →ₗ[ℂ] B))).topologicalClosure :=
  rfl

/-- `resolventSpan Mz L` is a closed submodule of `B`. -/
theorem isClosed_resolventSpan (Mz L : B →L[ℂ] B) : IsClosed (resolventSpan Mz L : Set B) :=
  Submodule.isClosed_topologicalClosure _

/-- Every resolvent image `Ring.inverse (Mz - lam • 1) h` for `lam ∉ spectrum ℂ Mz` and
`h ∈ ker L` lies in `resolventSpan Mz L`. -/
theorem ringInverse_apply_mem_resolventSpan {Mz L : B →L[ℂ] B} {lam : ℂ}
    (hlam : lam ∉ spectrum ℂ Mz) {h : B} (hh : h ∈ LinearMap.ker (L : B →ₗ[ℂ] B)) :
    Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h ∈ resolventSpan Mz L := by
  rw [resolventSpan_def]
  exact Submodule.le_topologicalClosure _
    (Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem hlam ⟨h, hh, rfl⟩))

/-- The closed linear span of `(Mz - λ • 1)⁻¹ h` over the unbounded connected component of
`(spectrum ℂ Mz)ᶜ` containing `‖Mz‖ + 1`. -/
def unboundedResolventSpan (Mz L : B →L[ℂ] B) : Submodule ℂ B :=
  (⨆ lam ∈ connectedComponentIn (spectrum ℂ Mz)ᶜ ((‖Mz‖ + 1 : ℝ) : ℂ),
    Submodule.map ((Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) : B →L[ℂ] B) : B →ₗ[ℂ] B)
      (LinearMap.ker (L : B →ₗ[ℂ] B))).topologicalClosure

/-- Definitional unfolding of `unboundedResolventSpan`. -/
theorem unboundedResolventSpan_def (Mz L : B →L[ℂ] B) :
    unboundedResolventSpan Mz L =
      (⨆ lam ∈ connectedComponentIn (spectrum ℂ Mz)ᶜ ((‖Mz‖ + 1 : ℝ) : ℂ),
        Submodule.map ((Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) : B →L[ℂ] B) : B →ₗ[ℂ] B)
          (LinearMap.ker (L : B →ₗ[ℂ] B))).topologicalClosure :=
  rfl

/-- `unboundedResolventSpan Mz L` is a closed submodule of `B`. -/
theorem isClosed_unboundedResolventSpan (Mz L : B →L[ℂ] B) :
    IsClosed (unboundedResolventSpan Mz L : Set B) :=
  Submodule.isClosed_topologicalClosure _

/-- Every resolvent image `Ring.inverse (Mz - lam • 1) h` for `lam` in the unbounded connected
component of `(spectrum ℂ Mz)ᶜ` and `h ∈ ker L` lies in `unboundedResolventSpan Mz L`. -/
theorem ringInverse_apply_mem_unboundedResolventSpan {Mz L : B →L[ℂ] B} {lam : ℂ}
    (hlam : lam ∈ connectedComponentIn (spectrum ℂ Mz)ᶜ ((‖Mz‖ + 1 : ℝ) : ℂ))
    {h : B} (hh : h ∈ LinearMap.ker (L : B →ₗ[ℂ] B)) :
    Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h ∈ unboundedResolventSpan Mz L := by
  rw [unboundedResolventSpan_def]
  exact Submodule.le_topologicalClosure _
    (Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem hlam ⟨h, hh, rfl⟩))

/-- `unboundedResolventSpan Mz L` is always contained in `resolventSpan Mz L`. -/
theorem unboundedResolventSpan_le_resolventSpan (Mz L : B →L[ℂ] B) :
    unboundedResolventSpan Mz L ≤ resolventSpan Mz L := by
  rw [unboundedResolventSpan_def, resolventSpan_def]
  refine Submodule.topologicalClosure_mono ?_
  refine iSup₂_le fun lam hlam ↦ ?_
  exact le_iSup₂_of_le lam (connectedComponentIn_subset _ _ hlam) le_rfl

private lemma polySpan_le_iSup_closure_of_norm_gt_subset [CompleteSpace B]
    (Mz L : B →L[ℂ] B) {U : Set ℂ} (hU : {lam : ℂ | ‖Mz‖ < ‖lam‖} ⊆ U)
    (hU_spec : U ⊆ (spectrum ℂ Mz)ᶜ) :
    polySpan Mz L ≤
      (⨆ lam ∈ U,
        Submodule.map ((Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) : B →L[ℂ] B) : B →ₗ[ℂ] B)
          (LinearMap.ker (L : B →ₗ[ℂ] B))).topologicalClosure := by
  let S := (⨆ lam ∈ U,
    Submodule.map ((Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) : B →L[ℂ] B) : B →ₗ[ℂ] B)
      (LinearMap.ker (L : B →ₗ[ℂ] B))).topologicalClosure
  have hS_closed : IsClosed (S : Set B) := Submodule.isClosed_topologicalClosure _
  have hmem_S : ∀ {lam : ℂ}, lam ∈ U → ∀ {h : B}, h ∈ LinearMap.ker (L : B →ₗ[ℂ] B) →
      Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h ∈ S := fun {lam} hlam {h} hh ↦
    Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem hlam ⟨h, hh, rfl⟩))
  have hker : ∀ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B), h ∈ S := by
    intro h hh
    let g : ℝ → B := fun t ↦ -(t : ℂ) • Ring.inverse (Mz - (t : ℂ) • (1 : B →L[ℂ] B)) h
    have hmem : ∀ᶠ t : ℝ in atTop, g t ∈ S := by
      filter_upwards [eventually_gt_atTop ‖Mz‖] with t ht
      have ht_norm : ‖Mz‖ < ‖(t : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ((norm_nonneg Mz).trans_lt ht)]
        exact ht
      exact Submodule.smul_mem _ _ (hmem_S (hU ht_norm) hh)
    have htend : Tendsto g atTop (𝓝 h) := by
      have hdiff : ∀ᶠ t : ℝ in atTop, ‖g t - h‖ ≤ ‖Mz‖ * (t - ‖Mz‖)⁻¹ * ‖h‖ := by
        filter_upwards [eventually_gt_atTop ‖Mz‖] with t ht
        have ht_norm : ‖Mz‖ < ‖(t : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ((norm_nonneg Mz).trans_lt ht)]
          exact ht
        have hnot : (t : ℂ) ∉ spectrum ℂ Mz := hU_spec (hU ht_norm)
        let R := Ring.inverse (Mz - (t : ℂ) • (1 : B →L[ℂ] B))
        have hEq : (Mz - (t : ℂ) • (1 : B →L[ℂ] B)) (R h) = h :=
          sub_smul_ringInverse_apply hnot h
        have hg_sub : g t - h = -(Mz (R h)) := by
          have h1 : Mz (R h) - (t : ℂ) • R h = h := by
            simpa [sub_apply, smul_apply] using hEq
          have h2 : Mz (R h) = h + (t : ℂ) • R h := eq_add_of_sub_eq h1
          change -(t : ℂ) • R h - h = -(Mz (R h))
          rw [h2]
          simp only [neg_smul]
          abel
        rw [hg_sub, norm_neg]
        calc ‖Mz (R h)‖ ≤ ‖Mz‖ * ‖R h‖ := Mz.le_opNorm _
          _ ≤ ‖Mz‖ * (‖R‖ * ‖h‖) := by gcongr; exact R.le_opNorm h
          _ ≤ ‖Mz‖ * ((‖(t : ℂ)‖ - ‖Mz‖)⁻¹ * ‖h‖) := by
              gcongr; exact norm_ringInverse_sub_smul_le Mz ht_norm
          _ = ‖Mz‖ * (t - ‖Mz‖)⁻¹ * ‖h‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos ((norm_nonneg Mz).trans_lt ht), mul_assoc]
      have hzero : Tendsto (fun t : ℝ ↦ ‖Mz‖ * (t - ‖Mz‖)⁻¹ * ‖h‖) atTop (𝓝 0) := by
        have ht1 : Tendsto (fun t : ℝ ↦ t - ‖Mz‖) atTop atTop :=
          tendsto_id.atTop_add tendsto_const_nhds
        have ht2 : Tendsto (fun t : ℝ ↦ (t - ‖Mz‖)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ht1
        simpa using (tendsto_const_nhds.mul ht2).mul tendsto_const_nhds
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hdiff hzero
    exact hS_closed.mem_of_tendsto htend hmem
  have hMz_inv : S ≤ Submodule.comap (Mz : B →ₗ[ℂ] B) S := by
    have hcomap_closed : IsClosed ((Submodule.comap (Mz : B →ₗ[ℂ] B) S : Submodule ℂ B) : Set B) :=
      hS_closed.preimage Mz.continuous
    refine Submodule.topologicalClosure_minimal _ ?_ hcomap_closed
    refine iSup₂_le fun lam hlam ↦ ?_
    rintro _ ⟨h, hh, rfl⟩
    change Mz (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h) ∈ S
    have hnot : lam ∉ spectrum ℂ Mz := hU_spec hlam
    have hEq : (Mz - lam • (1 : B →L[ℂ] B)) (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h) = h :=
      sub_smul_ringInverse_apply hnot h
    have hMz_eq : Mz (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h) =
        h + lam • Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h := by
      have h1 : Mz (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h) -
          lam • Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h = h := by
        simpa [sub_apply, smul_apply] using hEq
      exact eq_add_of_sub_eq h1
    rw [hMz_eq]
    exact Submodule.add_mem _ (hker h hh) (Submodule.smul_mem _ _ (hmem_S hlam hh))
  rw [polySpan_def]
  refine Submodule.topologicalClosure_minimal _ ?_ hS_closed
  refine iSup_le fun k ↦ ?_
  rintro _ ⟨h, hh, rfl⟩
  induction k with
  | zero =>
      simp only [pow_zero]
      change h ∈ S
      exact hker h hh
  | succ k ih =>
      have hstep : ((Mz ^ (k + 1) : B →L[ℂ] B) : B →ₗ[ℂ] B) h =
          Mz (((Mz ^ k : B →L[ℂ] B) : B →ₗ[ℂ] B) h) := by
        change (Mz ^ (k + 1)) h = Mz ((Mz ^ k) h)
        rw [pow_succ', mul_apply_eq_comp]
      rw [hstep]
      exact hMz_inv ih

/-- On a Banach space, `polySpan Mz L ≤ unboundedResolventSpan Mz L`. -/
theorem polySpan_le_unboundedResolventSpan [CompleteSpace B] (Mz L : B →L[ℂ] B) :
    polySpan Mz L ≤ unboundedResolventSpan Mz L :=
  polySpan_le_iSup_closure_of_norm_gt_subset Mz L
    (norm_gt_subset_connectedComponentIn Mz) (connectedComponentIn_subset _ _)

private lemma ringInverse_mem_polySpan_of_norm_lt [CompleteSpace B] (Mz L : B →L[ℂ] B)
    {lam : ℂ} (hnorm : ‖Mz‖ < ‖lam‖) {h : B} (hh : h ∈ LinearMap.ker (L : B →ₗ[ℂ] B)) :
    Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h ∈ polySpan Mz L := by
  have hlam0 : lam ≠ 0 := by
    intro rfl
    simp only [norm_zero] at hnorm
    linarith [norm_nonneg Mz]
  have ha_norm : ‖lam⁻¹ • Mz‖ < 1 := by
    rw [norm_smul, norm_inv]
    calc ‖lam‖⁻¹ * ‖Mz‖ < ‖lam‖⁻¹ * ‖lam‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hlam0)
  obtain ⟨u, hu_val, hinv⟩ := ringInverse_sub_smul_eq_neg_inv_smul_oneSub Mz hnorm
  have hsum_op : HasSum (fun k : ℕ ↦ (lam⁻¹ • Mz) ^ k) (Ring.inverse (1 - lam⁻¹ • Mz)) := by
    simpa using hasSum_geom_series_inverse (lam⁻¹ • Mz) ha_norm
  have hu_inv : (↑u⁻¹ : B →L[ℂ] B) = Ring.inverse (1 - lam⁻¹ • Mz) := by
    rw [← hu_val, Ring.inverse_unit]
  have hsum_vec : HasSum (fun k : ℕ ↦ (-lam)⁻¹ • (((lam⁻¹ • Mz) ^ k) h))
      (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h) := by
    let ev : (B →L[ℂ] B) →L[ℂ] B := (-lam)⁻¹ • ContinuousLinearMap.apply ℂ B h
    have hmap := hsum_op.map ev ev.continuous
    have hlim : ev (Ring.inverse (1 - lam⁻¹ • Mz)) =
        Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h := by
      simp only [ev, smul_apply, ContinuousLinearMap.apply_apply, ← hu_inv, hinv]
    simpa only [ev, Function.comp_def, smul_apply, ContinuousLinearMap.apply_apply, hlim]
      using hmap
  refine (isClosed_polySpan Mz L).mem_of_tendsto hsum_vec.tendsto_sum_nat ?_
  refine Eventually.of_forall fun n ↦ Submodule.sum_mem _ fun k _ ↦ ?_
  rw [smul_pow]
  simp only [smul_apply]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (pow_apply_mem_polySpan hh))

/-- On a Banach space, `unboundedResolventSpan Mz L ≤ polySpan Mz L`. -/
theorem unboundedResolventSpan_le_polySpan [CompleteSpace B] (Mz L : B →L[ℂ] B) :
    unboundedResolventSpan Mz L ≤ polySpan Mz L := by
  rw [unboundedResolventSpan_def]
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_polySpan Mz L)
  refine iSup₂_le fun lam hlam ↦ ?_
  rintro _ ⟨h, hh, rfl⟩
  by_contra hnotmem
  let S : Submodule ℂ B := polySpan Mz L
  have hS_closed : IsClosed (S : Set B) := isClosed_polySpan Mz L
  have hmk_ne : S.mkQ (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h) ≠ 0 := by
    rwa [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨ψ, -, hψ⟩ := exists_dual_vector ℂ (S.mkQ (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h))
    (norm_ne_zero_iff.mpr hmk_ne)
  let φ : StrongDual ℂ B := ψ.comp S.mkQL
  have hφ_vanish : ∀ x ∈ S, φ x = 0 := fun x hx ↦ by
    change ψ (S.mkQ x) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero]
  have hφ_ne : φ (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h) ≠ 0 := by
    change ψ (S.mkQ (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h)) ≠ 0
    rw [hψ]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hmk_ne)
  let F : ℂ → ℂ := fun z ↦ φ (Ring.inverse (Mz - z • (1 : B →L[ℂ] B)) h)
  let W : Set ℂ := connectedComponentIn (spectrum ℂ Mz)ᶜ ((‖Mz‖ + 1 : ℝ) : ℂ)
  have hF_ana : AnalyticOnNhd ℂ F W := by
    intro z hz
    have hz_spec : z ∉ spectrum ℂ Mz := connectedComponentIn_subset _ _ hz
    have hunit : IsUnit (Mz - z • (1 : B →L[ℂ] B)) := isUnit_sub_smul_of_notMem_spectrum hz_spec
    have hT_ana : AnalyticAt ℂ (fun w : ℂ ↦ Mz - w • (1 : B →L[ℂ] B)) z :=
      analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
    have hinv_ana : AnalyticAt ℂ (Ring.inverse : (B →L[ℂ] B) → (B →L[ℂ] B))
        (Mz - z • (1 : B →L[ℂ] B)) :=
      analyticOnNhd_inverse _ hunit
    let L_eval : (B →L[ℂ] B) →L[ℂ] ℂ := φ.comp (ContinuousLinearMap.apply ℂ B h)
    have hcomp_inv : AnalyticAt ℂ (fun w : ℂ ↦ Ring.inverse (Mz - w • (1 : B →L[ℂ] B))) z :=
      hinv_ana.comp_of_eq hT_ana rfl
    exact (L_eval.analyticAt _).comp hcomp_inv
  let z₀ : ℂ := ((‖Mz‖ + 1 : ℝ) : ℂ)
  have hz₀_norm : ‖Mz‖ < ‖z₀‖ := by
    simp only [z₀, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith [norm_nonneg Mz])]
    linarith
  have hz₀_W : z₀ ∈ W := mem_connectedComponentIn (notMem_spectrum_of_norm_lt Mz hz₀_norm)
  have hF_ev : F =ᶠ[𝓝 z₀] 0 := by
    have hopen : IsOpen {z : ℂ | ‖Mz‖ < ‖z‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hz₀_norm] with z hz
    exact hφ_vanish _ (ringInverse_mem_polySpan_of_norm_lt Mz L hz hh)
  have hF_zero : F lam = 0 :=
    hF_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_connectedComponentIn hz₀_W hF_ev hlam
  exact hφ_ne hF_zero

/-- On a Banach space, `polySpan Mz L` equals `unboundedResolventSpan Mz L`. -/
theorem polySpan_eq_unboundedResolventSpan [CompleteSpace B] (Mz L : B →L[ℂ] B) :
    polySpan Mz L = unboundedResolventSpan Mz L :=
  le_antisymm (polySpan_le_unboundedResolventSpan Mz L)
    (unboundedResolventSpan_le_polySpan Mz L)

/-- On a Banach space, `unboundedResolventSpan Mz L` coincides with the closed span over
`{λ : ℂ | ‖Mz‖ < ‖λ‖}`. -/
theorem unboundedResolventSpan_eq_iSup_norm_gt [CompleteSpace B] (Mz L : B →L[ℂ] B) :
    unboundedResolventSpan Mz L =
      (⨆ lam ∈ {lam : ℂ | ‖Mz‖ < ‖lam‖},
        Submodule.map ((Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) : B →L[ℂ] B) : B →ₗ[ℂ] B)
          (LinearMap.ker (L : B →ₗ[ℂ] B))).topologicalClosure := by
  refine le_antisymm ?_ ?_
  · rw [← polySpan_eq_unboundedResolventSpan]
    exact polySpan_le_iSup_closure_of_norm_gt_subset Mz L subset_rfl
      fun lam hlam ↦ notMem_spectrum_of_norm_lt Mz hlam
  · rw [unboundedResolventSpan_def]
    refine Submodule.topologicalClosure_mono ?_
    refine iSup₂_le fun lam hlam ↦ ?_
    exact le_iSup₂_of_le lam (norm_gt_subset_connectedComponentIn Mz hlam) le_rfl

/-- On a Banach space, `polySpan Mz L` is always contained in `resolventSpan Mz L`. -/
theorem polySpan_le_resolventSpan [CompleteSpace B] (Mz L : B →L[ℂ] B) :
    polySpan Mz L ≤ resolventSpan Mz L :=
  (polySpan_eq_unboundedResolventSpan Mz L).le.trans
    (unboundedResolventSpan_le_resolventSpan Mz L)

/-- When `(spectrum ℂ Mz)ᶜ` is preconnected on a Banach space, `polySpan Mz L` equals the full
resolvent span `resolventSpan Mz L`. -/
theorem polySpan_eq_resolventSpan_of_isPreconnected [CompleteSpace B] (Mz L : B →L[ℂ] B)
    (hconn : IsPreconnected (spectrum ℂ Mz)ᶜ) :
    polySpan Mz L = resolventSpan Mz L := by
  have hz₀ : ((‖Mz‖ + 1 : ℝ) : ℂ) ∈ (spectrum ℂ Mz)ᶜ := by
    refine notMem_spectrum_of_norm_lt Mz ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [norm_nonneg Mz])]
    linarith
  rw [polySpan_eq_unboundedResolventSpan, unboundedResolventSpan_def, resolventSpan_def,
    hconn.connectedComponentIn hz₀]

private lemma eq_pow_comp_add_sum (Mz L : B →L[ℂ] B) (f : B) (n : ℕ) :
    f = ((Mz ^ n) ∘L (L ^ n)) f +
      ∑ k ∈ Finset.range n, (Mz ^ k) ((1 - Mz ∘L L) ((L ^ k) f)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, add_right_comm]
      have hterm : ((Mz ^ (n + 1)) ∘L (L ^ (n + 1))) f +
          (Mz ^ n) ((1 - Mz ∘L L) ((L ^ n) f)) = ((Mz ^ n) ∘L (L ^ n)) f := by
        simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub]
        have hstep : (Mz ^ (n + 1)) ((L ^ (n + 1)) f) = (Mz ^ n) (Mz (L ((L ^ n) f))) := by
          rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        rw [hstep]
        abel
      rw [hterm]
      exact ih

/-- If `L ∘L Mz = 1` and `(Mz ^ k) ∘L (L ^ k)` converges to `0` in the strong operator topology,
then `polySpan Mz L = ⊤`. -/
theorem polySpan_eq_top_of_sot_tendsto_zero {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1)
    (hsot : ∀ f : B, Tendsto (fun k ↦ ((Mz ^ k) ∘L (L ^ k)) f) atTop (𝓝 0)) :
    polySpan Mz L = ⊤ := by
  rw [eq_top_iff]
  intro f _
  let s : ℕ → B := fun n ↦ ∑ k ∈ Finset.range n, (Mz ^ k) ((1 - Mz ∘L L) ((L ^ k) f))
  have hs_mem : ∀ n : ℕ, s n ∈ polySpan Mz L := fun n ↦ by
    refine Submodule.sum_mem _ fun k _ ↦ pow_apply_mem_polySpan ?_
    rw [LinearMap.mem_ker]
    change L ((1 - Mz ∘L L) ((L ^ k) f)) = 0
    have h1 : L ((1 - Mz ∘L L) ((L ^ k) f)) = L ((L ^ k) f) - (L ∘L Mz) (L ((L ^ k) f)) := by
      simp [ContinuousLinearMap.comp_apply]
    rw [h1, hL, one_apply_eq_self, sub_self]
  have hs_eq : ∀ n : ℕ, s n = f - ((Mz ^ n) ∘L (L ^ n)) f := fun n ↦
    eq_sub_of_add_eq' (eq_pow_comp_add_sum Mz L f n).symm
  have hs_tend : Tendsto s atTop (𝓝 f) := by
    have h2 : Tendsto (fun n ↦ f - ((Mz ^ n) ∘L (L ^ n)) f) atTop (𝓝 (f - 0)) :=
      tendsto_const_nhds.sub (hsot f)
    simpa only [sub_zero, ← hs_eq] using h2
  exact (isClosed_polySpan Mz L).mem_of_tendsto hs_tend (Eventually.of_forall hs_mem)

/-- On a Banach space, if `L ∘L Mz = 1` and `(Mz ^ k) ∘L (L ^ k) → 0` in the strong operator
topology, then `unboundedResolventSpan Mz L = ⊤`. -/
theorem unboundedResolventSpan_eq_top_of_sot_tendsto_zero [CompleteSpace B]
    {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1)
    (hsot : ∀ f : B, Tendsto (fun k ↦ ((Mz ^ k) ∘L (L ^ k)) f) atTop (𝓝 0)) :
    unboundedResolventSpan Mz L = ⊤ :=
  eq_top_iff.mpr ((polySpan_eq_top_of_sot_tendsto_zero hL hsot).symm.le.trans
    (polySpan_le_unboundedResolventSpan Mz L))

/-- On a Banach space, if `L ∘L Mz = 1` and `(Mz ^ k) ∘L (L ^ k) → 0` in the strong operator
topology, then `resolventSpan Mz L = ⊤`. -/
theorem resolventSpan_eq_top_of_sot_tendsto_zero [CompleteSpace B]
    {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1)
    (hsot : ∀ f : B, Tendsto (fun k ↦ ((Mz ^ k) ∘L (L ^ k)) f) atTop (𝓝 0)) :
    resolventSpan Mz L = ⊤ :=
  eq_top_iff.mpr ((polySpan_eq_top_of_sot_tendsto_zero hL hsot).symm.le.trans
    (polySpan_le_resolventSpan Mz L))

end PolynomialAndResolventSpan

/-! ### Theorem `dopel`: approximate point and point spectrum on `invResComplement` -/

section Dopel

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- The set of reciprocals of nonzero complex numbers outside the spectrum of `Mz`. -/
def invResComplement (Mz : B →L[ℂ] B) : Set ℂ :=
  {μ : ℂ | ∃ lam ∉ spectrum ℂ Mz, lam ≠ 0 ∧ lam⁻¹ = μ}

/-- Definitional unfolding of `invResComplement`. -/
theorem invResComplement_def (Mz : B →L[ℂ] B) :
    invResComplement Mz = {μ : ℂ | ∃ lam ∉ spectrum ℂ Mz, lam ≠ 0 ∧ lam⁻¹ = μ} :=
  rfl

/-- Membership characterization of `invResComplement`. -/
@[simp, grind =]
theorem mem_invResComplement_iff (Mz : B →L[ℂ] B) (μ : ℂ) :
    μ ∈ invResComplement Mz ↔ ∃ lam ∉ spectrum ℂ Mz, lam ≠ 0 ∧ lam⁻¹ = μ :=
  Iff.rfl

/-- Whenever `0 ∈ spectrum ℂ Mz`, `invResComplement Mz` simplifies to
`{lam⁻¹ | lam ∉ spectrum ℂ Mz}`. -/
theorem invResComplement_eq_image_of_zero_mem {Mz : B →L[ℂ] B} (h0 : (0 : ℂ) ∈ spectrum ℂ Mz) :
    invResComplement Mz = {lam⁻¹ | lam ∉ spectrum ℂ Mz} := by
  ext μ
  constructor
  · rintro ⟨lam, hlam, -, rfl⟩
    exact ⟨lam, hlam, rfl⟩
  · rintro ⟨lam, hlam, rfl⟩
    have hne : lam ≠ 0 := by
      intro rfl
      exact hlam h0
    exact ⟨lam, hlam, hne, rfl⟩

private lemma hasEigenvalue_restrictInvariant_of_ringInverse_mem {Mz L : B →L[ℂ] B}
    (hL : L ∘L Mz = 1) {M : Submodule ℂ B} (hM : ∀ f ∈ M, L f ∈ M)
    {lam : ℂ} (hlam : lam ∉ spectrum ℂ Mz) (hne : lam ≠ 0)
    {h : B} (hh : h ∈ LinearMap.ker (L : B →ₗ[ℂ] B)) (hh0 : h ≠ 0)
    (hmem : Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h ∈ M) :
    Module.End.HasEigenvalue ((restrictInvariant L M hM : M →ₗ[ℂ] M)) lam⁻¹ := by
  let g : B := Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h
  have hg_eq : (Mz - lam • (1 : B →L[ℂ] B)) g = h := sub_smul_ringInverse_apply hlam h
  have hg0 : g ≠ 0 := by
    intro hg
    apply hh0
    rw [← hg_eq, hg, map_zero]
  have hLg_zero : (1 - lam • L) g = 0 := by
    rw [← comp_sub_smul_of_left_inv hL lam, ContinuousLinearMap.comp_apply, hg_eq]
    exact LinearMap.mem_ker.mp hh
  have hLg : L g = lam⁻¹ • g := by
    have h1 : g - lam • L g = 0 := by
      simpa [sub_apply, smul_apply] using hLg_zero
    have h2 : lam • L g = g := (sub_eq_zero.mp h1).symm
    calc L g = (lam⁻¹ * lam) • L g := by rw [inv_mul_cancel₀ hne, one_smul]
      _ = lam⁻¹ • (lam • L g) := mul_smul _ _ _
      _ = lam⁻¹ • g := by rw [h2]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (⟨g, hmem⟩ : M))
    ⟨?_, fun hzero ↦ hg0 (congrArg Subtype.val hzero)⟩
  rw [Module.End.mem_eigenspace_iff]
  ext
  change (restrictInvariant L M hM ⟨g, hmem⟩ : B) = (lam⁻¹ • (⟨g, hmem⟩ : M) : B)
  rw [restrictInvariant_apply]
  exact hLg

private lemma exists_ringInverse_mem_of_mem_approximatePointSpectrum {Mz L : B →L[ℂ] B}
    (hL : L ∘L Mz = 1) (hfin : FiniteDimensional ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)))
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M)
    {lam : ℂ} (hlam : lam ∉ spectrum ℂ Mz) (hne : lam ≠ 0)
    (hap : lam⁻¹ ∈ (restrictInvariant L M hM).approximatePointSpectrum) :
    ∃ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B), h ≠ 0 ∧
      Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h ∈ M := by
  obtain ⟨f, hf_norm, hf_lim⟩ :=
    (ContinuousLinearMap.mem_approximatePointSpectrum_iff _ _).mp hap
  have hf_limB : Tendsto (fun n ↦ (1 - lam • L) (f n : B)) atTop (𝓝 0) := by
    have hlim_val : Tendsto (fun n ↦ ((restrictInvariant L M hM (f n) - lam⁻¹ • f n : M) : B))
        atTop (𝓝 0) :=
      (continuous_subtype_val.tendsto (0 : M)).comp hf_lim
    have h1 : Tendsto (fun n ↦ (-lam) • ((restrictInvariant L M hM (f n) - lam⁻¹ • f n : M) : B))
        atTop (𝓝 0) := by
      simpa only [smul_zero] using (tendsto_const_nhds (x := -lam)).smul hlim_val
    have heq : (fun n ↦ (-lam) • ((restrictInvariant L M hM (f n) - lam⁻¹ • f n : M) : B)) =
        (fun n ↦ (1 - lam • L) (f n : B)) := by
      ext n
      simp only [Submodule.coe_sub, SetLike.val_smul, restrictInvariant_apply, smul_sub,
        smul_smul, neg_mul, mul_inv_cancel₀ hne, neg_smul, sub_neg_eq_add,
        sub_apply, one_apply_eq_self, smul_apply, one_smul]
      abel
    rwa [heq] at h1
  have hMz_lim : Tendsto (fun n ↦ Mz ((1 - lam • L) (f n : B))) atTop (𝓝 0) := by
    have h1 := (Mz.continuous.tendsto 0).comp hf_limB
    simpa only [Function.comp_def, map_zero] using h1
  let u : ℕ → LinearMap.ker (L : B →ₗ[ℂ] B) := fun n ↦
    ⟨lam • (1 - Mz ∘L L) (f n : B), by
      refine Submodule.smul_mem _ _ ?_
      rw [LinearMap.mem_ker]
      change L ((1 - Mz ∘L L) (f n : B)) = 0
      have hcomp : L ((1 - Mz ∘L L) (f n : B)) =
          L (f n : B) - (L ∘L Mz) (L (f n : B)) := by
        simp [ContinuousLinearMap.comp_apply]
      rw [hcomp, hL, one_apply_eq_self, sub_self]⟩
  let Rbound : ℝ := ‖lam‖ * ‖(1 : B →L[ℂ] B) - Mz ∘L L‖
  have hu_bdd : ∀ n : ℕ, u n ∈ Metric.closedBall (0 : LinearMap.ker (L : B →ₗ[ℂ] B)) Rbound :=
    fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖lam • (1 - Mz ∘L L) (f n : B)‖ ≤ Rbound
      rw [norm_smul]
      calc ‖lam‖ * ‖(1 - Mz ∘L L) (f n : B)‖
          ≤ ‖lam‖ * (‖(1 : B →L[ℂ] B) - Mz ∘L L‖ * ‖(f n : B)‖) := by
              gcongr; exact ((1 : B →L[ℂ] B) - Mz ∘L L).le_opNorm _
        _ = Rbound := by
            have hfn : ‖(f n : B)‖ = 1 := hf_norm n
            rw [hfn, mul_one]
  have : ProperSpace (LinearMap.ker (L : B →ₗ[ℂ] B)) := FiniteDimensional.proper ℂ _
  have hcomp : IsCompact (Metric.closedBall (0 : LinearMap.ker (L : B →ₗ[ℂ] B)) Rbound) :=
    isCompact_closedBall _ _
  obtain ⟨h₀, -, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hu_bdd
  have hφ_limB : Tendsto (fun k ↦ (u (φ k) : B)) atTop (𝓝 (h₀ : B)) :=
    (continuous_subtype_val.tendsto h₀).comp hφ_lim
  have hMz_sub : Tendsto (fun k ↦ Mz ((1 - lam • L) (f (φ k) : B))) atTop (𝓝 0) :=
    hMz_lim.comp hφ_mono.tendsto_atTop
  have hsub_id : ∀ x : B, (Mz - lam • (1 : B →L[ℂ] B)) x =
      Mz ((1 - lam • L) x) - lam • (1 - Mz ∘L L) x := fun x ↦ by
    simp only [sub_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      map_sub, map_smul, smul_sub]
    abel
  have hdiff_lim : Tendsto (fun k ↦ (Mz - lam • (1 : B →L[ℂ] B)) (f (φ k) : B))
      atTop (𝓝 (-(h₀ : B))) := by
    have hEq : (fun k ↦ (Mz - lam • (1 : B →L[ℂ] B)) (f (φ k) : B)) =
        fun k ↦ Mz ((1 - lam • L) (f (φ k) : B)) - (u (φ k) : B) := by
      ext k
      exact hsub_id (f (φ k) : B)
    rw [hEq]
    simpa only [zero_sub] using hMz_sub.sub hφ_limB
  let R := Ring.inverse (Mz - lam • (1 : B →L[ℂ] B))
  have hf_sub_lim : Tendsto (fun k ↦ (f (φ k) : B)) atTop (𝓝 (R (-(h₀ : B)))) := by
    have hR : Tendsto (fun k ↦ R ((Mz - lam • (1 : B →L[ℂ] B)) (f (φ k) : B)))
        atTop (𝓝 (R (-(h₀ : B)))) :=
      (R.continuous.tendsto (-(h₀ : B))).comp hdiff_lim
    have hReq : (fun k ↦ R ((Mz - lam • (1 : B →L[ℂ] B)) (f (φ k) : B))) =
        fun k ↦ (f (φ k) : B) := by
      ext k
      exact ringInverse_sub_smul_apply hlam (f (φ k) : B)
    rwa [hReq] at hR
  refine ⟨-(h₀ : B), Submodule.neg_mem _ h₀.2, ?_, ?_⟩
  · have hnorm_lim : Tendsto (fun k ↦ ‖(f (φ k) : B)‖) atTop (𝓝 ‖R (-(h₀ : B))‖) :=
      continuous_norm.continuousAt.tendsto.comp hf_sub_lim
    have hnorm_one : ‖R (-(h₀ : B))‖ = 1 :=
      tendsto_nhds_unique hnorm_lim (tendsto_const_nhds.congr'
        (Eventually.of_forall fun k ↦ (hf_norm (φ k)).symm))
    intro hzero
    rw [hzero, map_zero, norm_zero] at hnorm_one
    norm_num at hnorm_one
  · exact hM_closed.mem_of_tendsto hf_sub_lim (Eventually.of_forall fun k ↦ (f (φ k)).2)

/-- Approximate point spectrum and point spectrum of `L|_M` coincide on `invResComplement Mz`
whenever `L ∘L Mz = 1`, `ker L` is finite-dimensional, and `M` is closed and `L`-invariant. -/
theorem approximatePointSpectrum_restrictInvariant_inter_eq
    {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1)
    (hfin : FiniteDimensional ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)))
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M) :
    (restrictInvariant L M hM).approximatePointSpectrum ∩ invResComplement Mz =
      {μ : ℂ | Module.End.HasEigenvalue ((restrictInvariant L M hM : M →ₗ[ℂ] M)) μ} ∩
        invResComplement Mz := by
  ext μ
  constructor
  · rintro ⟨hap, lam, hlam, hne, rfl⟩
    obtain ⟨h, hh, hh0, hmem⟩ :=
      exists_ringInverse_mem_of_mem_approximatePointSpectrum hL hfin hM_closed hM hlam hne hap
    exact ⟨hasEigenvalue_restrictInvariant_of_ringInverse_mem hL hM hlam hne hh hh0 hmem,
      lam, hlam, hne, rfl⟩
  · rintro ⟨heig, hres⟩
    exact ⟨ContinuousLinearMap.mem_approximatePointSpectrum_of_hasEigenvalue _ heig, hres⟩

/-- On `invResComplement Mz`, the point spectrum of `L|_M` consists of those `λ⁻¹` for which
`(Mz - λ • 1)⁻¹ h ∈ M` for some nonzero `h ∈ ker L`. -/
theorem hasEigenvalue_restrictInvariant_inter_eq
    {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1)
    (hfin : FiniteDimensional ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)))
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M) :
    {μ : ℂ | Module.End.HasEigenvalue ((restrictInvariant L M hM : M →ₗ[ℂ] M)) μ} ∩
        invResComplement Mz =
      {μ : ℂ | ∃ lam ∉ spectrum ℂ Mz, lam ≠ 0 ∧ lam⁻¹ = μ ∧
        ∃ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B), h ≠ 0 ∧
          Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h ∈ M} := by
  ext μ
  constructor
  · rintro ⟨heig, lam, hlam, hne, rfl⟩
    have hap := ContinuousLinearMap.mem_approximatePointSpectrum_of_hasEigenvalue _ heig
    obtain ⟨h, hh, hh0, hmem⟩ :=
      exists_ringInverse_mem_of_mem_approximatePointSpectrum hL hfin hM_closed hM hlam hne hap
    exact ⟨lam, hlam, hne, rfl, h, hh, hh0, hmem⟩
  · rintro ⟨lam, hlam, hne, rfl, h, hh, hh0, hmem⟩
    exact ⟨hasEigenvalue_restrictInvariant_of_ringInverse_mem hL hM hlam hne hh hh0 hmem,
      lam, hlam, hne, rfl⟩

/-- Three-way spectral characterization on `invResComplement Mz` for a closed `L`-invariant
subspace `M`. -/
theorem dopel {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1)
    (hfin : FiniteDimensional ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)))
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M) :
    (restrictInvariant L M hM).approximatePointSpectrum ∩ invResComplement Mz =
        {μ : ℂ | Module.End.HasEigenvalue ((restrictInvariant L M hM : M →ₗ[ℂ] M)) μ} ∩
          invResComplement Mz ∧
      {μ : ℂ | Module.End.HasEigenvalue ((restrictInvariant L M hM : M →ₗ[ℂ] M)) μ} ∩
          invResComplement Mz =
        {μ : ℂ | ∃ lam ∉ spectrum ℂ Mz, lam ≠ 0 ∧ lam⁻¹ = μ ∧
          ∃ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B), h ≠ 0 ∧
            Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h ∈ M} :=
  ⟨approximatePointSpectrum_restrictInvariant_inter_eq hL hfin hM_closed hM,
    hasEigenvalue_restrictInvariant_inter_eq hL hfin hM_closed hM⟩

/-- Specialization of the three-way spectral characterization to a complete Section 2 space, where
`0 ∈ spectrum ℂ Mz` simplifies `invResComplement Mz` to `{λ⁻¹ | λ ∉ spectrum ℂ Mz}`. -/
theorem IsSection2Space.dopel [CompleteSpace B] {n : ℕ} {Ω : Set ℂ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L)
    {M : Submodule ℂ B} (hM_closed : IsClosed (M : Set B)) (hM : ∀ f ∈ M, L f ∈ M) :
    (restrictInvariant L M hM).approximatePointSpectrum ∩ {lam⁻¹ | lam ∉ spectrum ℂ Mz} =
        {μ : ℂ | Module.End.HasEigenvalue ((restrictInvariant L M hM : M →ₗ[ℂ] M)) μ} ∩
          {lam⁻¹ | lam ∉ spectrum ℂ Mz} ∧
      {μ : ℂ | Module.End.HasEigenvalue ((restrictInvariant L M hM : M →ₗ[ℂ] M)) μ} ∩
          {lam⁻¹ | lam ∉ spectrum ℂ Mz} =
        {μ : ℂ | ∃ lam ∉ spectrum ℂ Mz, lam⁻¹ = μ ∧
          ∃ hker ∈ LinearMap.ker (L : B →ₗ[ℂ] B), hker ≠ 0 ∧
            Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) hker ∈ M} := by
  have h0 : (0 : ℂ) ∈ spectrum ℂ Mz := h.zero_mem_spectrum h.pos
  have hinv := invResComplement_eq_image_of_zero_mem h0
  obtain ⟨h1, h2⟩ := Papers.arxiv_2505_05649.dopel h.left_inv h.finiteDimensional_ker
    hM_closed hM
  rw [hinv] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  ext μ
  constructor
  · rintro ⟨lam, hlam, -, rfl, hker, hh, hh0, hmem⟩
    exact ⟨lam, hlam, rfl, hker, hh, hh0, hmem⟩
  · rintro ⟨lam, hlam, rfl, hker, hh, hh0, hmem⟩
    have hne : lam ≠ 0 := by
      intro rfl
      exact hlam h0
    exact ⟨lam, hlam, hne, rfl, hker, hh, hh0, hmem⟩

end Dopel

/-! ### Theorem `iscd`: connectedness of the resolvent set and Cowen--Douglas property -/

section CowenDouglasTheorem

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- For `L ∘L Mz = 1`, `lam ∉ spectrum ℂ Mz`, and `lam ≠ 0`, `Ring.inverse (Mz - lam • 1)` gives
a linear equivalence `ker L ≃ₗ[ℂ] ker (L - lam⁻¹ • 1)`. -/
def kerEquivKerSubInv {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1)
    {lam : ℂ} (hlam : lam ∉ spectrum ℂ Mz) (hne : lam ≠ 0) :
    LinearMap.ker (L : B →ₗ[ℂ] B) ≃ₗ[ℂ]
      LinearMap.ker ((L : B →ₗ[ℂ] B) - lam⁻¹ • 1) where
  toFun h := ⟨Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h.1, by
    rw [LinearMap.mem_ker]
    change (L - lam⁻¹ • (1 : B →L[ℂ] B)) (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h.1) = 0
    have hLM : (1 - lam • L) (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h.1) = 0 := by
      rw [← comp_sub_smul_of_left_inv hL lam, ContinuousLinearMap.comp_apply,
        sub_smul_ringInverse_apply hlam h.1]
      exact LinearMap.mem_ker.mp h.2
    have hrel : (L - lam⁻¹ • (1 : B →L[ℂ] B)) (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h.1) =
        (-lam⁻¹) • ((1 - lam • L) (Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h.1)) := by
      simp only [sub_apply, smul_apply, one_apply_eq_self, smul_sub, smul_smul, neg_mul,
        inv_mul_cancel₀ hne, neg_smul, one_smul, sub_neg_eq_add]
      abel
    rw [hrel, hLM, smul_zero]⟩
  invFun g := ⟨(Mz - lam • (1 : B →L[ℂ] B)) g.1, by
    rw [LinearMap.mem_ker]
    change L ((Mz - lam • (1 : B →L[ℂ] B)) g.1) = 0
    rw [← ContinuousLinearMap.comp_apply, comp_sub_smul_of_left_inv hL lam]
    have hg : (L - lam⁻¹ • (1 : B →L[ℂ] B)) g.1 = 0 := LinearMap.mem_ker.mp g.2
    have hrel : (1 - lam • L) g.1 = (-lam) • ((L - lam⁻¹ • (1 : B →L[ℂ] B)) g.1) := by
      simp only [sub_apply, smul_apply, one_apply_eq_self, smul_sub, smul_smul, neg_mul,
        mul_inv_cancel₀ hne, neg_smul, one_smul, sub_neg_eq_add]
      abel
    rw [hrel, hg, smul_zero]⟩
  left_inv h := by exact Subtype.ext (sub_smul_ringInverse_apply hlam h.1)
  right_inv g := by exact Subtype.ext (ringInverse_sub_smul_apply hlam g.1)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

/-- Evaluation formula for `kerEquivKerSubInv`. -/
@[simp]
theorem kerEquivKerSubInv_apply {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1)
    {lam : ℂ} (hlam : lam ∉ spectrum ℂ Mz) (hne : lam ≠ 0)
    (h : LinearMap.ker (L : B →ₗ[ℂ] B)) :
    (kerEquivKerSubInv hL hlam hne h : B) = Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) h.1 :=
  rfl

/-- Evaluation formula for `(kerEquivKerSubInv ...).symm`. -/
@[simp]
theorem kerEquivKerSubInv_symm_apply {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1)
    {lam : ℂ} (hlam : lam ∉ spectrum ℂ Mz) (hne : lam ≠ 0)
    (g : LinearMap.ker ((L : B →ₗ[ℂ] B) - lam⁻¹ • 1)) :
    ((kerEquivKerSubInv hL hlam hne).symm g : B) = (Mz - lam • (1 : B →L[ℂ] B)) g.1 :=
  rfl

private lemma isMultiplicationOp_pow {Ω : Set ℂ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz : B →L[ℂ] B}
    (hMz : IsMultiplicationOp Ω toFun Mz) (k : ℕ) (f : B) (z : ↥Ω) :
    toFun ((Mz ^ k) f) z = (z.1 ^ k) • toFun f z := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, hMz _ z, ih, pow_succ', mul_smul]

/-- In a complete Section 2 space where `(Mz ^ k) ∘L (L ^ k) → 0` in the strong operator topology,
every connected component of `(spectrum ℂ Mz)ᶜ` is unbounded and `(spectrum ℂ Mz)ᶜ` is open and
connected. -/
theorem IsSection2Space.isConnected_compl_spectrum_of_sot [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B} (h : IsSection2Space n Ω toFun Mz L)
    (hsot : ∀ f : B, Tendsto (fun k ↦ ((Mz ^ k) ∘L (L ^ k)) f) atTop (𝓝 0)) :
    IsConnected (spectrum ℂ Mz)ᶜ := by
  have hU_open : IsOpen (spectrum ℂ Mz)ᶜ := (spectrum.isClosed Mz).isOpen_compl
  have hz₀_mem : ((‖Mz‖ + 1 : ℝ) : ℂ) ∈ (spectrum ℂ Mz)ᶜ := by
    refine notMem_spectrum_of_norm_lt Mz ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [norm_nonneg Mz])]
    linarith
  have h0_spec : (0 : ℂ) ∈ spectrum ℂ Mz := h.zero_mem_spectrum h.pos
  have hker_ne : ∃ hker ∈ LinearMap.ker (L : B →ₗ[ℂ] B), hker ≠ 0 := by
    have hfin_ker := h.finiteDimensional_ker
    have hfinrank : 0 < Module.finrank ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)) := by
      rw [h.finrank_ker_eq]
      exact h.pos
    have : Nontrivial (LinearMap.ker (L : B →ₗ[ℂ] B)) :=
      Module.finrank_pos_iff.mp hfinrank
    obtain ⟨x, hx⟩ := exists_ne (0 : LinearMap.ker (L : B →ₗ[ℂ] B))
    exact ⟨x.1, x.2, Subtype.coe_ne_coe.mpr hx⟩
  obtain ⟨hker, hhker_mem, hhker_ne⟩ := hker_ne
  obtain ⟨U_h, _, hcl_sub, F, hF_ana, hF_eq⟩ := h.isKerAnalyticNearClosure hker hhker_mem
  have hF_nzero : ∃ z_nz : ↥Ω, F z_nz.1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hto0 : toFun hker = 0 := by
      ext z
      rw [← hF_eq z]
      exact hall z
    have hh0 : hker = 0 := h.isBanachAnalyticSpace.1 (by simpa using hto0)
    exact hhker_ne hh0
  obtain ⟨z_nz, hz_nz⟩ := hF_nzero
  have hW_unbounded : ∀ w₀ ∈ (spectrum ℂ Mz)ᶜ,
      ¬ Bornology.IsBounded (connectedComponentIn (spectrum ℂ Mz)ᶜ w₀) := by
    intro w₀ hw₀ hW_bdd
    let W : Set ℂ := connectedComponentIn (spectrum ℂ Mz)ᶜ w₀
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀ (h0 ▸ h0_spec)
    have hw₀_W : w₀ ∈ W := mem_connectedComponentIn hw₀
    have hW_open : IsOpen W := hU_open.connectedComponentIn
    have hclW_compact : IsCompact (closure W) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hW_bdd.closure
    obtain ⟨ζ, hζ_cl, hζ_max⟩ :=
      hclW_compact.exists_isMaxOn ⟨w₀, subset_closure hw₀_W⟩ continuous_norm.continuousOn
    have h_strict_inc : ∀ z ∈ W, ∃ z' ∈ W, ‖z‖ < ‖z'‖ := by
      intro z hz
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open z hz
      let dir : ℂ := if z = 0 then 1 else ((‖z‖⁻¹ : ℝ) : ℂ) • z
      have hdir_norm : ‖dir‖ = 1 := by
        by_cases hzd : z = 0
        · simp [dir, hzd]
        · simp only [dir, hzd, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hzd))]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzd)
      let z' : ℂ := z + ((r / 2 : ℝ) : ℂ) • dir
      have hz'_ball : z' ∈ Metric.ball z r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (half_pos hr_pos), hdir_norm, mul_one]
        linarith
      have hz'_norm : ‖z‖ < ‖z'‖ := by
        by_cases hzd : z = 0
        · simp [z', dir, hzd]
          linarith
        · have hz'_eq : z' = ((1 + (r / 2) * ‖z‖⁻¹ : ℝ) : ℂ) • z := by
            simp only [z', dir, hzd, ↓reduceIte, smul_smul]
            rw [← Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
          rw [hz'_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity), add_mul, one_mul, mul_assoc,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzd), mul_one]
          linarith
      exact ⟨z', hr_sub hz'_ball, hz'_norm⟩
    obtain ⟨w₁, hw₁_W, hw₁_norm⟩ := h_strict_inc w₀ hw₀_W
    have hw₀_lt_ζ : ‖w₀‖ < ‖ζ‖ := hw₁_norm.trans_le (hζ_max (subset_closure hw₁_W))
    have hζ_notMem_W : ζ ∉ W := by
      intro hζ_W
      obtain ⟨ζ', hζ'_W, hζ'_norm⟩ := h_strict_inc ζ hζ_W
      exact (hζ_max (subset_closure hζ'_W)).not_gt hζ'_norm
    have hζ_spec : ζ ∈ spectrum ℂ Mz := by
      by_contra hζ_compl
      have hpre : IsPreconnected (closure W ∩ (spectrum ℂ Mz)ᶜ) :=
        isPreconnected_connectedComponentIn.subset_closure
          (subset_inter subset_closure (connectedComponentIn_subset _ _)) inter_subset_left
      have hsub_W : closure W ∩ (spectrum ℂ Mz)ᶜ ⊆ W :=
        hpre.subset_connectedComponentIn ⟨subset_closure hw₀_W, hw₀⟩ inter_subset_right
      exact hζ_notMem_W (hsub_W ⟨hζ_cl, hζ_compl⟩)
    have hζ_clΩ : ζ ∈ closure Ω := by rwa [← h.spectrum_eq]
    let V : Set ℂ := Metric.ball ζ (‖ζ‖ - ‖w₀‖)
    have hV_open : IsOpen V := isOpen_ball
    have hVΩ_ne : (V ∩ Ω).Nonempty :=
      (Metric.mem_closure_iff.mp hζ_clΩ (‖ζ‖ - ‖w₀‖) (sub_pos.mpr hw₀_lt_ζ)).imp
        fun z ⟨hzΩ, hz_dist⟩ ↦ ⟨by rwa [mem_ball_comm], hzΩ⟩
    have hF_nzero_V : ∃ z₁ ∈ V ∩ Ω, F z₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨z_v, hz_v⟩ := hVΩ_ne
      have hF_ev : F =ᶠ[𝓝 z_v] 0 := by
        filter_upwards [(hV_open.inter h.isOpen).mem_nhds hz_v] with z hz
        exact hall z hz
      have hF_anaΩ : AnalyticOnNhd ℂ F Ω := hF_ana.mono (subset_closure.trans hcl_sub)
      exact hz_nz (hF_anaΩ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        h.isConnected.isPreconnected hz_v.2 hF_ev z_nz.2)
    obtain ⟨z₁, ⟨hz₁_V, hz₁_Ω⟩, hz₁_ne⟩ := hF_nzero_V
    have hz₁_norm : ‖w₀‖ < ‖z₁‖ := by
      have hdist : ‖z₁ - ζ‖ < ‖ζ‖ - ‖w₀‖ := by simpa [V, Metric.mem_ball, dist_eq_norm] using hz₁_V
      have htri : ‖ζ‖ - ‖z₁‖ ≤ ‖ζ - z₁‖ := norm_sub_norm_le ζ z₁
      rw [norm_sub_rev] at htri
      linarith
    let g : B := Ring.inverse (Mz - w₀ • (1 : B →L[ℂ] B)) hker
    have hLg : L g = w₀⁻¹ • g := by
      have hLM : (1 - w₀ • L) g = 0 := by
        rw [← comp_sub_smul_of_left_inv h.left_inv w₀, ContinuousLinearMap.comp_apply,
          sub_smul_ringInverse_apply hw₀ hker]
        exact LinearMap.mem_ker.mp hhker_mem
      have h1 : g - w₀ • L g = 0 := by
        simpa [sub_apply, smul_apply] using hLM
      have h2 : w₀ • L g = g := (sub_eq_zero.mp h1).symm
      calc L g = (w₀⁻¹ * w₀) • L g := by rw [inv_mul_cancel₀ hw₀_ne, one_smul]
        _ = w₀⁻¹ • (w₀ • L g) := mul_smul _ _ _
        _ = w₀⁻¹ • g := by rw [h2]
    have hL_pow : ∀ k : ℕ, (L ^ k) g = (w₀⁻¹ ^ k) • g := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hLg, smul_smul, pow_succ]
    have hgz₁_ne : toFun g ⟨z₁, hz₁_Ω⟩ ≠ 0 := by
      have hg_eq : Mz g - w₀ • g = hker := by
        simpa [sub_apply, smul_apply] using sub_smul_ringInverse_apply hw₀ hker
      have hval : (z₁ - w₀) • toFun g ⟨z₁, hz₁_Ω⟩ = toFun hker ⟨z₁, hz₁_Ω⟩ := by
        have h1 := congrFun (congrArg toFun hg_eq) ⟨z₁, hz₁_Ω⟩
        rw [map_sub, map_smul] at h1
        change toFun (Mz g) ⟨z₁, hz₁_Ω⟩ - w₀ • toFun g ⟨z₁, hz₁_Ω⟩ = toFun hker ⟨z₁, hz₁_Ω⟩ at h1
        rw [h.isMultiplicationOp g ⟨z₁, hz₁_Ω⟩, ← sub_smul] at h1
        exact h1
      intro hzero
      rw [hzero, smul_zero, ← hF_eq ⟨z₁, hz₁_Ω⟩] at hval
      exact hz₁_ne hval.symm
    let eval_z₁ := h.isBanachAnalyticSpace.evalCLM ⟨z₁, hz₁_Ω⟩
    have heval_lim : Tendsto (fun k ↦ ‖eval_z₁ (((Mz ^ k) ∘L (L ^ k)) g)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ eval_z₁ (((Mz ^ k) ∘L (L ^ k)) g)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using (eval_z₁.continuous.tendsto 0).comp (hsot g)
      simpa only [norm_zero] using h1.norm
    have hlower : ∀ k : ℕ, ‖toFun g ⟨z₁, hz₁_Ω⟩‖ ≤ ‖eval_z₁ (((Mz ^ k) ∘L (L ^ k)) g)‖ :=
      fun k ↦ by
        rw [IsBanachAnalyticSpace.evalCLM_apply, ContinuousLinearMap.comp_apply, hL_pow k,
          map_smul, map_smul, Pi.smul_apply,
          isMultiplicationOp_pow h.isMultiplicationOp k g ⟨z₁, hz₁_Ω⟩,
          norm_smul, norm_smul, norm_pow, norm_pow, norm_inv, ← mul_assoc, ← mul_pow]
        have hratio : 1 ≤ (‖w₀‖⁻¹ * ‖z₁‖) ^ k := by
          refine one_le_pow₀ ?_
          have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
          calc (1 : ℝ) = ‖w₀‖⁻¹ * ‖w₀‖ := (inv_mul_cancel₀ hw₀_pos.ne').symm
            _ ≤ ‖w₀‖⁻¹ * ‖z₁‖ := by gcongr
        calc ‖toFun g ⟨z₁, hz₁_Ω⟩‖ = 1 * ‖toFun g ⟨z₁, hz₁_Ω⟩‖ := (one_mul _).symm
          _ ≤ (‖w₀‖⁻¹ * ‖z₁‖) ^ k * ‖toFun g ⟨z₁, hz₁_Ω⟩‖ := by gcongr
    have hle0 : ‖toFun g ⟨z₁, hz₁_Ω⟩‖ ≤ 0 :=
      ge_of_tendsto heval_lim (Eventually.of_forall hlower)
    exact (norm_pos_iff.mpr hgz₁_ne).not_ge hle0
  have hU_eq : (spectrum ℂ Mz)ᶜ =
      connectedComponentIn (spectrum ℂ Mz)ᶜ ((‖Mz‖ + 1 : ℝ) : ℂ) := by
    refine subset_antisymm ?_ (connectedComponentIn_subset _ _)
    intro w hw
    have hunb := hW_unbounded w hw
    have hnot_sub : ¬ (connectedComponentIn (spectrum ℂ Mz)ᶜ w ⊆
        Metric.closedBall (0 : ℂ) ‖Mz‖) := fun hsub ↦
      hunb (Metric.isBounded_closedBall.subset hsub)
    obtain ⟨y, hy_W, hy_out⟩ := Set.not_subset.mp hnot_sub
    have hy_norm : ‖Mz‖ < ‖y‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy_out
    have hy_W₀ : y ∈ connectedComponentIn (spectrum ℂ Mz)ᶜ ((‖Mz‖ + 1 : ℝ) : ℂ) :=
      norm_gt_subset_connectedComponentIn Mz hy_norm
    have hcomp_eq : connectedComponentIn (spectrum ℂ Mz)ᶜ w =
        connectedComponentIn (spectrum ℂ Mz)ᶜ ((‖Mz‖ + 1 : ℝ) : ℂ) := by
      rw [connectedComponentIn_eq hy_W, connectedComponentIn_eq hy_W₀]
    rw [← hcomp_eq]
    exact mem_connectedComponentIn hw
  rw [hU_eq]
  exact isConnected_connectedComponentIn_iff.mpr hz₀_mem

/-- In a complete Section 2 space where `(Mz ^ k) ∘L (L ^ k)` converges to `0` in the strong
operator topology, `L` belongs to the Cowen--Douglas class `B_n(Ω')` on
`Ω' = {λ⁻¹ | λ ∉ spectrum ℂ Mz}`. -/
theorem IsSection2Space.isCowenDouglas_of_sot_tendsto_zero [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B} (h : IsSection2Space n Ω toFun Mz L)
    (hsot : ∀ f : B, Tendsto (fun k ↦ ((Mz ^ k) ∘L (L ^ k)) f) atTop (𝓝 0)) :
    IsCowenDouglas n {lam⁻¹ | lam ∉ spectrum ℂ Mz} L := by
  let Ω' : Set ℂ := {lam⁻¹ | lam ∉ spectrum ℂ Mz}
  have h0 : (0 : ℂ) ∈ spectrum ℂ Mz := h.zero_mem_spectrum h.pos
  have hcompl_open : IsOpen (spectrum ℂ Mz)ᶜ := (spectrum.isClosed Mz).isOpen_compl
  have hcompl_conn : IsConnected (spectrum ℂ Mz)ᶜ :=
    IsSection2Space.isConnected_compl_spectrum_of_sot h hsot
  have hpre : Ω' = Inv.inv ⁻¹' (spectrum ℂ Mz)ᶜ := by
    ext μ
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      simpa using hlam
    · intro hμ
      exact ⟨μ⁻¹, hμ, inv_inv μ⟩
  have hΩ'_open : IsOpen Ω' := by
    rw [isOpen_iff_mem_nhds]
    intro μ hμ
    have hμ0 : μ ≠ 0 := by
      intro rfl
      rw [hpre] at hμ
      simp only [Set.mem_preimage, inv_zero, Set.mem_compl_iff] at hμ
      exact hμ h0
    rw [hpre]
    exact (continuousAt_inv₀ hμ0).preimage_mem_nhds (hcompl_open.mem_nhds (by rwa [hpre] at hμ))
  have hΩ'_conn : IsConnected Ω' := by
    have himg : Inv.inv '' (spectrum ℂ Mz)ᶜ = Ω' := rfl
    rw [← himg]
    refine IsConnected.image hcompl_conn Inv.inv fun lam hlam ↦ ?_
    have hne : lam ≠ 0 := fun hlam0 ↦ hlam (hlam0 ▸ h0)
    exact (continuousAt_inv₀ hne).continuousWithinAt
  have hΩ'_spec : Ω' ⊆ spectrum ℂ L := by
    rintro _ ⟨lam, hlam, rfl⟩
    exact inv_mem_spectrum_of_isLeftInverse_of_not_isUnit h.left_inv
      (h.not_isUnit_Mz h.pos) hlam
  have hΩ'_surj : ∀ ω ∈ Ω',
      LinearMap.range ((L - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B) = ⊤ := by
    rintro _ ⟨lam, hlam, rfl⟩
    have hne : lam ≠ 0 := fun hlam0 ↦ hlam (hlam0 ▸ h0)
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(-lam) • Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) (Mz y), ?_⟩
    change (L - lam⁻¹ • (1 : B →L[ℂ] B))
      ((-lam) • Ring.inverse (Mz - lam • (1 : B →L[ℂ] B)) (Mz y)) = y
    have hrel : (L - lam⁻¹ • (1 : B →L[ℂ] B)) = (-lam⁻¹) • (1 - lam • L) := by
      ext x
      simp only [sub_apply, smul_apply, one_apply_eq_self]
      simp only [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hne, neg_smul, one_smul,
        sub_neg_eq_add]
      abel
    rw [hrel, smul_apply, map_smul, smul_smul,
      mul_neg, neg_mul, neg_neg, inv_mul_cancel₀ hne, one_smul,
      ← comp_sub_smul_of_left_inv h.left_inv lam, ContinuousLinearMap.comp_apply,
      sub_smul_ringInverse_apply hlam (Mz y)]
    exact DFunLike.congr_fun h.left_inv y
  have hΩ'_dense : (⨆ ω ∈ Ω',
      LinearMap.ker ((L - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B)).topologicalClosure = ⊤ := by
    rw [eq_top_iff, ← resolventSpan_eq_top_of_sot_tendsto_zero h.left_inv hsot, resolventSpan_def]
    refine Submodule.topologicalClosure_mono ?_
    refine iSup₂_le fun lam hlam ↦ ?_
    have hne : lam ≠ 0 := fun hlam0 ↦ hlam (hlam0 ▸ h0)
    rintro _ ⟨hker, hhker, rfl⟩
    refine Submodule.mem_iSup_of_mem lam⁻¹ (Submodule.mem_iSup_of_mem ⟨lam, hlam, rfl⟩ ?_)
    exact (kerEquivKerSubInv h.left_inv hlam hne ⟨hker, hhker⟩).2
  have hΩ'_rank : ∀ ω ∈ Ω',
      Module.rank ℂ (LinearMap.ker ((L - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B)) = (n : Cardinal) := by
    rintro _ ⟨lam, hlam, rfl⟩
    have hne : lam ≠ 0 := fun hlam0 ↦ hlam (hlam0 ▸ h0)
    rw [ContinuousLinearMap.toLinearMap_one, ← (kerEquivKerSubInv h.left_inv hlam hne).rank_eq]
    exact h.rank_ker_eq
  exact isCowenDouglas_iff.mpr
    ⟨hΩ'_open, hΩ'_conn, h.pos, hΩ'_spec, hΩ'_surj, hΩ'_dense, hΩ'_rank⟩

end CowenDouglasTheorem

end Papers.arxiv_2505_05649

end
