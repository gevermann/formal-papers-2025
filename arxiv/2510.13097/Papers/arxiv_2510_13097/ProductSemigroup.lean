module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Li, Le Zhang, "Enhanced dissipation and
   Taylor dispersion by a parallel shear flow in an infinite cylinder with unbounded cross
   section", arXiv:2510.13097 (v1), https://arxiv.org/abs/2510.13097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.FubiniTensor.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2510_13097.Defs
public import TauCeti.Analysis.Semigroups.Generator.Basic

import PaperLib.Analysis.Semigroups.Constructions
import TauCeti.Analysis.InnerProductSpace.L2.Product

/-!
# Coordinate Product Contraction Semigroups and Iterated Fubini Decay

This module formalizes Section 4 (`lines 2161–2227`) of `arXiv:2510.13097v1` under standard Lean
axioms:
1. Elementary rank-1 coordinate products `prodCoordLp` on `boxOpens Ω` and span density
   (`eq_zero_of_forall_inner_prodCoordLp_eq_zero`, `dense_span_prodCoordLp_of_dense`).
2. Coordinate Fubini splitting `coordSplitIsometry`, operator lifting `liftCoordCLM`, the Fubini
   operator-norm bound `norm_liftCoordCLM_le`, and pairwise commutativity `liftCoordCLM_comm`.
3. Complex-linear upgrade `semigroupComplexCLM`, product contraction semigroup
   `productContractionSemigroup`, iterated Fubini exponential decay bounds
   (`norm_productContractionSemigroup_realOperator_apply_le_prod`,
   `norm_productContractionSemigroup_realOperator_apply_le`), and the sum-of-coordinates
   infinitesimal generator formula `productContractionSemigroup_generator_prodCoordLp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13097

open Filter MeasureTheory Set TopologicalSpace TauCeti.Semigroups
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

private abbrev CoordLp {d : ℕ} (Ω : Fin d → Opens ℝ) (j : Fin d) :=
  Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))

private abbrev BoxLp {d : ℕ} (Ω : Fin d → Opens ℝ) :=
  Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))))

/-! ### Section 1: Elementary rank-1 coordinate products and span density -/

private lemma measurePreserving_toLp_symm_boxOpens {d : ℕ} (Ω : Fin d → Opens ℝ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))))
      (Measure.pi fun j : Fin d ↦ volume.restrict (Ω j : Set ℝ)) := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hpre : e.symm ⁻¹' (Set.univ.pi fun j : Fin d ↦ (Ω j : Set ℝ)) =
      (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))) := by ext y; simp [e, mem_boxOpens_iff]
  have hvol : (volume : Measure (Fin d → ℝ)).restrict (Set.univ.pi fun j ↦ (Ω j : Set ℝ)) =
      Measure.pi fun j : Fin d ↦ volume.restrict (Ω j : Set ℝ) :=
    Measure.restrict_pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ)) fun j ↦ (Ω j : Set ℝ)
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).restrict_preimage_emb e.symm.measurableEmbedding (Set.univ.pi fun j ↦ (Ω j : Set ℝ))
  rwa [hpre, hvol] at hmp

private def piToBoxIsometry {d : ℕ} (Ω : Fin d → Opens ℝ) :
    Lp ℂ 2 (Measure.pi fun j : Fin d ↦ volume.restrict (Ω j : Set ℝ)) ≃ₗᵢ[ℂ] BoxLp Ω :=
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  let hsymm := measurePreserving_toLp_symm_boxOpens Ω
  Lp.compMeasurePreservingₗᵢEquiv ℂ hsymm (hsymm.symm e.symm)
    (EventuallyEq.of_eq (funext e.symm_apply_apply))

private def piFinSuccAboveIsometry {n : ℕ} (μ : Fin (n + 1) → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    (j : Fin (n + 1)) :
    Lp ℂ 2 ((μ j).prod (Measure.pi fun i : Fin n ↦ μ (j.succAbove i))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.pi μ) :=
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  let hmp := MeasureTheory.measurePreserving_piFinSuccAbove μ j
  Lp.compMeasurePreservingₗᵢEquiv ℂ hmp (hmp.symm e)
    (EventuallyEq.of_eq (funext e.apply_symm_apply))

private lemma coeFn_piFinSuccAboveIsometry_prodMul {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (j : Fin (n + 1)) (g : Lp ℂ 2 (μ j))
    (w : Lp ℂ 2 (Measure.pi fun i : Fin n ↦ μ (j.succAbove i))) {φ : (Fin n → ℝ) → ℂ}
    (hw : ⇑w =ᵐ[Measure.pi fun i : Fin n ↦ μ (j.succAbove i)] φ) :
    ⇑(piFinSuccAboveIsometry μ j (Lp.prodMul g w)) =ᵐ[Measure.pi μ]
      fun x : Fin (n + 1) → ℝ ↦ g (x j) * φ (fun i ↦ x (j.succAbove i)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  let hmp := MeasureTheory.measurePreserving_piFinSuccAbove μ j
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp (hmp.symm e)
    (EventuallyEq.of_eq (funext e.apply_symm_apply)) (Lp.prodMul g w),
    hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul g w),
    hmp.quasiMeasurePreserving.tendsto_ae.eventually
      (TauCeti.ae_of_ae_snd (α := ℝ) (μ := μ j) hw)] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx1 hx2; dsimp only [piFinSuccAboveIsometry]
  rw [hx1, hx2, hx3]; rfl

private lemma pi_fin_zero_univ_eq_one (μ : Fin 0 → Measure ℝ) [∀ j, SigmaFinite (μ j)] :
    (Measure.pi μ) Set.univ = 1 := by
  rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ ↦ Set.univ by ext; simp, Measure.pi_pi]
  simp

private def prodCoordPi :
    {d : ℕ} → {μ : Fin d → Measure ℝ} → [∀ j, SigmaFinite (μ j)] →
      (∀ j : Fin d, Lp ℂ 2 (μ j)) → Lp ℂ 2 (Measure.pi μ)
  | 0, μ, _, _ => indicatorConstLp 2 MeasurableSet.univ
      (by rw [pi_fin_zero_univ_eq_one]; exact ENNReal.one_ne_top) (1 : ℂ)
  | n + 1, μ, _, f => piFinSuccAboveIsometry μ 0
      (Lp.prodMul (f 0) (prodCoordPi fun i : Fin n ↦ f ((0 : Fin (n + 1)).succAbove i)))

private lemma coeFn_prodCoordPi :
    ∀ {d : ℕ} {μ : Fin d → Measure ℝ} [∀ j, SigmaFinite (μ j)] (f : ∀ j : Fin d, Lp ℂ 2 (μ j)),
      ⇑(prodCoordPi f) =ᵐ[Measure.pi μ] fun x : Fin d → ℝ ↦ ∏ j : Fin d, f j (x j)
  | 0, μ, _, _ => by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
        (hμs := by rw [pi_fin_zero_univ_eq_one (μ := μ)]; exact ENNReal.one_ne_top)
        (c := (1 : ℂ))] with x hx
      simpa [prodCoordPi] using hx
  | n + 1, μ, _, f => by
      filter_upwards [coeFn_piFinSuccAboveIsometry_prodMul μ 0 (f 0) _
        (coeFn_prodCoordPi fun i : Fin n ↦ f ((0 : Fin (n + 1)).succAbove i))] with x hx
      simpa only [prodCoordPi, Fin.prod_univ_succAbove _ 0] using hx

private lemma norm_prodCoordPi :
    ∀ {d : ℕ} {μ : Fin d → Measure ℝ} [∀ j, SigmaFinite (μ j)] (f : ∀ j : Fin d, Lp ℂ 2 (μ j)),
      ‖prodCoordPi f‖ = ∏ j : Fin d, ‖f j‖
  | 0, μ, _, _ => by
      dsimp only [prodCoordPi]
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), Measure.real,
        pi_fin_zero_univ_eq_one (μ := μ)]; simp
  | n + 1, _, _, f => by
      dsimp only [prodCoordPi]
      rw [LinearIsometryEquiv.norm_map, Lp.norm_prodMul, norm_prodCoordPi,
        Fin.prod_univ_succAbove _ 0]

private lemma inner_prodCoordPi :
    ∀ {d : ℕ} {μ : Fin d → Measure ℝ} [∀ j, SigmaFinite (μ j)] (f g : ∀ j : Fin d, Lp ℂ 2 (μ j)),
      ⟪prodCoordPi f, prodCoordPi g⟫_ℂ = ∏ j : Fin d, ⟪f j, g j⟫_ℂ
  | 0, _, _, f, g => by
      have hn : ‖prodCoordPi f‖ = 1 := by simpa using norm_prodCoordPi f
      rw [show prodCoordPi g = prodCoordPi f from rfl, inner_self_eq_norm_sq_to_K, hn]; simp
  | n + 1, _, _, f, g => by
      dsimp only [prodCoordPi]
      rw [LinearIsometryEquiv.inner_map_map, Lp.inner_prodMul, inner_prodCoordPi,
        Fin.prod_univ_succAbove _ 0]

private lemma continuous_prodCoordPi :
    ∀ {d : ℕ} {μ : Fin d → Measure ℝ} [∀ j, SigmaFinite (μ j)],
      Continuous (prodCoordPi (d := d) (μ := μ))
  | 0, _, _ => continuous_const
  | n + 1, μ, _ => by
      have htail : Continuous fun f : ∀ j : Fin (n + 1), Lp ℂ 2 (μ j) ↦
          prodCoordPi fun i : Fin n ↦ f ((0 : Fin (n + 1)).succAbove i) :=
        continuous_prodCoordPi.comp
          (continuous_pi fun i : Fin n ↦ continuous_apply ((0 : Fin (n + 1)).succAbove i))
      have hmul : Continuous fun f : ∀ j : Fin (n + 1), Lp ℂ 2 (μ j) ↦
          Lp.prodMul (f 0) (prodCoordPi fun i : Fin n ↦ f ((0 : Fin (n + 1)).succAbove i)) :=
        ((Lp.prodMulL (𝕜 := ℂ) (μ := μ 0)
          (ν := Measure.pi fun i : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove i))).continuous₂.comp
          ((continuous_apply 0).prodMk htail)).congr fun _ ↦ Lp.prodMulL_apply _ _
      exact (piFinSuccAboveIsometry μ 0).continuous.comp hmul

private lemma eq_zero_of_forall_inner_prodCoordPi_eq_zero :
    ∀ {d : ℕ} {μ : Fin d → Measure ℝ} [∀ j, SigmaFinite (μ j)] {h : Lp ℂ 2 (Measure.pi μ)},
      (∀ f : (∀ j : Fin d, Lp ℂ 2 (μ j)), ⟪prodCoordPi f, h⟫_ℂ = 0) → h = 0
  | 0, μ, _, h, horth => by
      let f₀ : ∀ j : Fin 0, Lp ℂ 2 (μ j) := fun j ↦ j.elim0
      let u₀ : Lp ℂ 2 (Measure.pi μ) := prodCoordPi f₀
      let c : ℂ := h Fin.elim0
      have h_eq : h = c • u₀ := Lp.ext <| by
        filter_upwards [Lp.coeFn_smul c u₀, coeFn_prodCoordPi f₀] with x hx1 hx2
        rw [hx1, Pi.smul_apply, hx2]; simp [c, Subsingleton.elim x Fin.elim0]
      have h0 : ⟪u₀, h⟫_ℂ = 0 := horth f₀
      rw [h_eq, inner_smul_right, inner_prodCoordPi] at h0
      rw [h_eq, show c = 0 by simpa using h0, zero_smul]
  | n + 1, μ, _, h, horth => by
      let e₀ := piFinSuccAboveIsometry μ 0
      suffices h' : e₀.symm h = 0 by rw [← map_zero e₀.symm] at h'; exact e₀.symm.injective h'
      refine MeasureTheory.L2.eq_zero_of_forall_inner_prodMul_eq_zero fun g₀ w ↦ ?_
      let E := Lp ℂ 2 (Measure.pi fun i : Fin n ↦ μ ((0 : Fin (n + 1)).succAbove i))
      let v : E := (InnerProductSpace.toDual ℂ E).symm
        ((innerSL ℂ (e₀.symm h)).comp (Lp.prodMulL (𝕜 := ℂ) g₀))
      have hv_inner : ∀ u : E, ⟪u, v⟫_ℂ = ⟪Lp.prodMul g₀ u, e₀.symm h⟫_ℂ := fun u ↦ by
        rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, Lp.prodMulL_apply, inner_conj_symm]
      have hv : v = 0 := eq_zero_of_forall_inner_prodCoordPi_eq_zero fun f' ↦ by
        rw [hv_inner, ← e₀.inner_map_eq_flip]
        let f : ∀ k : Fin (n + 1), Lp ℂ 2 (μ k) := Fin.insertNth 0 g₀ f'
        have hf0 : f 0 = g₀ := Fin.insertNth_apply_same (α := fun k ↦ Lp ℂ 2 (μ k)) 0 g₀ f'
        have hft : (fun i : Fin n ↦ f ((0 : Fin (n + 1)).succAbove i)) = f' :=
          funext (Fin.insertNth_apply_succAbove (α := fun k ↦ Lp ℂ 2 (μ k)) 0 g₀ f')
        change ⟪e₀ (Lp.prodMul g₀ (prodCoordPi f')), h⟫_ℂ = 0
        rw [← hf0, ← hft]; exact horth f
      rw [← hv_inner, hv, inner_zero_right]

section ProdCoordLp

variable {d : ℕ} (Ω : Fin d → Opens ℝ)

/-- Elementary rank-1 coordinate product `(y ↦ ∏ j, f j (y j))` on `boxOpens Ω`. -/
def prodCoordLp (f : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  piToBoxIsometry Ω (prodCoordPi f)

/-- Almost-everywhere pointwise formula for `prodCoordLp Ω f` on `boxOpens Ω`. -/
theorem coeFn_prodCoordLp (f : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    ∀ᵐ y ∂volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))),
      prodCoordLp Ω f y = ∏ j : Fin d, f j (y j) := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  let hsymm := measurePreserving_toLp_symm_boxOpens Ω
  have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hsymm (hsymm.symm e.symm)
    (EventuallyEq.of_eq (funext e.symm_apply_apply)) (prodCoordPi f)
  filter_upwards [h1, hsymm.quasiMeasurePreserving.ae_eq_comp (coeFn_prodCoordPi f)] with y hy1 hy2
  exact hy1.trans hy2

/-- Norm multiplicativity of `prodCoordLp Ω f` across `Fin d`. -/
@[simp]
theorem norm_prodCoordLp (f : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    ‖prodCoordLp Ω f‖ = ∏ j : Fin d, ‖f j‖ := by
  rw [prodCoordLp, LinearIsometryEquiv.norm_map, norm_prodCoordPi]

/-- Inner-product multiplicativity of `prodCoordLp Ω` across `Fin d`. -/
@[simp]
theorem inner_prodCoordLp (f g : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    ⟪prodCoordLp Ω f, prodCoordLp Ω g⟫_ℂ = ∏ j : Fin d, ⟪f j, g j⟫_ℂ := by
  rw [prodCoordLp, prodCoordLp, LinearIsometryEquiv.inner_map_map, inner_prodCoordPi]

/-- Joint continuity of `f ↦ prodCoordLp Ω f`. -/
theorem continuous_prodCoordLp : Continuous (prodCoordLp Ω) :=
  (piToBoxIsometry Ω).continuous.comp continuous_prodCoordPi

end ProdCoordLp

/-- Any vector in `Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))))`
orthogonal to all elementary rank-1 coordinate products `prodCoordLp Ω f` vanishes. -/
theorem eq_zero_of_forall_inner_prodCoordLp_eq_zero {d : ℕ} {Ω : Fin d → Opens ℝ}
    {h : Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (horth : ∀ f : (∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))),
      ⟪prodCoordLp Ω f, h⟫_ℂ = 0) : h = 0 := by
  suffices h' : (piToBoxIsometry Ω).symm h = 0 by
    exact (piToBoxIsometry Ω).symm.injective (by simpa using h')
  refine eq_zero_of_forall_inner_prodCoordPi_eq_zero fun f ↦ ?_
  rw [← (piToBoxIsometry Ω).inner_map_eq_flip]; exact horth f

/-! ### Section 2: Coordinate Fubini splitting, operator lifting, and commutativity -/

/-- Canonical `ℂ`-linear isometric Fubini splitting isolating the `j`-th coordinate factor
`Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))` of `boxOpens Ω` in dimension `n + 1`. -/
def coordSplitIsometry {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ) (j : Fin (n + 1)) :
    HilbertTensor ℂ (Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)))
        (Lp ℂ 2 (Measure.pi fun i : Fin n ↦ volume.restrict (Ω (j.succAbove i) : Set ℝ))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  ((HilbertTensor.fubiniIsometry ℂ (volume.restrict (Ω j : Set ℝ))
    (Measure.pi fun i : Fin n ↦ volume.restrict (Ω (j.succAbove i) : Set ℝ))).trans
    (piFinSuccAboveIsometry (fun k ↦ volume.restrict (Ω k : Set ℝ)) j)).trans (piToBoxIsometry Ω)

private lemma coordSplitIsometry_tmul_prodCoordPi {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (j : Fin (n + 1)) (f : ∀ k : Fin (n + 1), CoordLp Ω k) (g : CoordLp Ω j) :
    coordSplitIsometry Ω j
        (HilbertTensor.tmul ℂ g (prodCoordPi fun i : Fin n ↦ f (j.succAbove i))) =
      prodCoordLp Ω (Function.update f j g) := by
  change piToBoxIsometry Ω (piFinSuccAboveIsometry _ j (HilbertTensor.fubiniIsometry ℂ _ _ _)) = _
  rw [HilbertTensor.fubiniIsometry_tmul, prodCoordLp]; congr 1; refine Lp.ext ?_
  filter_upwards [coeFn_piFinSuccAboveIsometry_prodMul (fun k ↦ volume.restrict (Ω k : Set ℝ)) j g _
    (coeFn_prodCoordPi fun i : Fin n ↦ f (j.succAbove i)),
    coeFn_prodCoordPi (Function.update f j g)] with x hx1 hx2
  rw [hx1, hx2, Fin.prod_univ_succAbove _ j, Function.update_self]
  exact congrArg (g (x j) * ·)
    (Finset.prod_congr rfl fun i _ ↦ by rw [Function.update_of_ne (Fin.succAbove_ne j i)])

private lemma coordSplitIsometry_symm_prodCoordLp {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (j : Fin (n + 1)) (f : ∀ k : Fin (n + 1), CoordLp Ω k) :
    (coordSplitIsometry Ω j).symm (prodCoordLp Ω f) =
      HilbertTensor.tmul ℂ (f j) (prodCoordPi fun i : Fin n ↦ f (j.succAbove i)) :=
  (coordSplitIsometry Ω j).injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply, coordSplitIsometry_tmul_prodCoordPi,
      Function.update_eq_self]

section DensityAndLift

variable {d : ℕ} (Ω : Fin d → Opens ℝ)

/-- Continuous `ℂ`-linear map `g ↦ prodCoordLp Ω (Function.update f j g)` updating slot `j`. -/
def prodCoordUpdateCLM (f : ∀ k : Fin d, Lp ℂ 2 (volume.restrict (Ω k : Set ℝ))) (j : Fin d) :
    Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  match d, Ω, f, j with
  | 0, _, _, j => j.elim0
  | _ + 1, Ω, f, j =>
      (coordSplitIsometry Ω j).toLinearIsometry.toContinuousLinearMap.comp
        (HilbertTensor.tmulLeft ℂ (prodCoordPi fun i ↦ f (j.succAbove i)))

@[simp]
theorem prodCoordUpdateCLM_apply (f : ∀ k : Fin d, Lp ℂ 2 (volume.restrict (Ω k : Set ℝ)))
    (j : Fin d) (g : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    prodCoordUpdateCLM Ω f j g = prodCoordLp Ω (Function.update f j g) := by
  rcases d with _ | n; · exact j.elim0
  simp only [prodCoordUpdateCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    HilbertTensor.tmulLeft_apply, coordSplitIsometry_tmul_prodCoordPi]

/-- Additivity of `prodCoordLp` in the `j`-th coordinate. -/
theorem prodCoordLp_update_add (f : ∀ k : Fin d, Lp ℂ 2 (volume.restrict (Ω k : Set ℝ)))
    (j : Fin d) (g₁ g₂ : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    prodCoordLp Ω (Function.update f j (g₁ + g₂)) =
      prodCoordLp Ω (Function.update f j g₁) + prodCoordLp Ω (Function.update f j g₂) := by
  simpa only [prodCoordUpdateCLM_apply] using map_add (prodCoordUpdateCLM Ω f j) g₁ g₂

/-- Scalar-multiplication linearity of `prodCoordLp` in the `j`-th coordinate. -/
theorem prodCoordLp_update_smul (f : ∀ k : Fin d, Lp ℂ 2 (volume.restrict (Ω k : Set ℝ)))
    (j : Fin d) (c : ℂ) (g : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    prodCoordLp Ω (Function.update f j (c • g)) = c • prodCoordLp Ω (Function.update f j g) := by
  simpa only [prodCoordUpdateCLM_apply] using map_smul (prodCoordUpdateCLM Ω f j) c g

/-- Vanishing of `prodCoordLp` when the `j`-th coordinate is updated to `0`. -/
@[simp]
theorem prodCoordLp_update_zero (f : ∀ k : Fin d, Lp ℂ 2 (volume.restrict (Ω k : Set ℝ)))
    (j : Fin d) : prodCoordLp Ω (Function.update f j 0) = 0 := by
  simpa only [prodCoordUpdateCLM_apply] using map_zero (prodCoordUpdateCLM Ω f j)

/-- If `D j` is dense in `Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))` for every `j : Fin d`, then the
`ℂ`-linear span of `{ prodCoordLp Ω f | ∀ j, f j ∈ D j }` is dense on `boxOpens Ω`. -/
theorem dense_span_prodCoordLp_of_dense
    {D : ∀ j : Fin d, Set (Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)))} (hD : ∀ j, Dense (D j)) :
    Dense (Submodule.span ℂ
      { u | ∃ f : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)),
        (∀ j, f j ∈ D j) ∧ prodCoordLp Ω f = u } :
      Set (Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))))) := by
  let S : Submodule ℂ (BoxLp Ω) :=
    Submodule.span ℂ { u | ∃ f, (∀ j, f j ∈ D j) ∧ prodCoordLp Ω f = u }
  have htop : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
    refine (Submodule.eq_bot_iff _).mpr fun h hh ↦ ?_
    have hstep : ∀ (k : ℕ), k ≤ d → ∀ f : (∀ j : Fin d, CoordLp Ω j),
        (∀ j : Fin d, k ≤ j.val → f j ∈ D j) → ⟪prodCoordLp Ω f, h⟫_ℂ = 0 := by
      intro k; induction k with
      | zero =>
          exact fun _ f hf ↦ (Submodule.mem_orthogonal S h).mp hh (prodCoordLp Ω f)
            (Submodule.subset_span ⟨f, fun j ↦ hf j (Nat.zero_le _), rfl⟩)
      | succ k ih =>
          intro hk f hf
          let j₀ : Fin d := ⟨k, hk⟩
          let ψ : CoordLp Ω j₀ → ℂ := fun g ↦ ⟪prodCoordUpdateCLM Ω f j₀ g, h⟫_ℂ
          have hψ_cont : Continuous ψ :=
            Continuous.inner (prodCoordUpdateCLM Ω f j₀).continuous continuous_const
          have hψ_D : D j₀ ⊆ { g | ψ g = 0 } := fun g hg ↦ by
            change ⟪prodCoordUpdateCLM Ω f j₀ g, h⟫_ℂ = 0; rw [prodCoordUpdateCLM_apply]
            refine ih (Nat.le_of_succ_le hk) (Function.update f j₀ g) fun j hj ↦ ?_
            rcases eq_or_ne j j₀ with rfl | hjj₀
            · simpa using hg
            · rw [Function.update_of_ne hjj₀]
              exact hf j (Nat.succ_le_of_lt
                (lt_of_le_of_ne hj (fun heq ↦ hjj₀ (Fin.ext heq.symm))))
          have hmem : f j₀ ∈ closure (D j₀) := by rw [(hD j₀).closure_eq]; trivial
          have hzero : ψ (f j₀) = 0 :=
            closure_minimal hψ_D (isClosed_eq hψ_cont continuous_const) hmem
          simpa only [ψ, prodCoordUpdateCLM_apply, Function.update_eq_self] using hzero
    exact eq_zero_of_forall_inner_prodCoordLp_eq_zero fun f ↦
      hstep d le_rfl f fun j hj ↦ absurd j.isLt (not_lt_of_ge hj)
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

/-- The `ℂ`-linear span of all elementary rank-1 coordinate products `prodCoordLp Ω f` is dense. -/
theorem dense_span_prodCoordLp :
    Dense (Submodule.span ℂ
      { u | ∃ f : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)), prodCoordLp Ω f = u } :
      Set (Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))))) := by
  simpa using dense_span_prodCoordLp_of_dense Ω (D := fun _ ↦ Set.univ) (fun _ ↦ dense_univ)

private lemma clm_ext_of_prodCoordLp {A B : BoxLp Ω →L[ℂ] BoxLp Ω}
    (h : ∀ f : (∀ j : Fin d, CoordLp Ω j), A (prodCoordLp Ω f) = B (prodCoordLp Ω f)) : A = B := by
  let S : Submodule ℂ (BoxLp Ω) := Submodule.span ℂ { u | ∃ f, prodCoordLp Ω f = u }
  have hS : ∀ u ∈ S, A u = B u := fun u hu ↦
    Submodule.span_induction (by rintro _ ⟨f, rfl⟩; exact h f) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun c x _ hx ↦ by rw [map_smul, map_smul, hx]) hu
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hmem : u ∈ closure (S : Set _) := by rw [(dense_span_prodCoordLp Ω).closure_eq]; trivial
  exact closure_minimal (fun w hw ↦ hS w hw) (isClosed_eq A.continuous B.continuous) hmem

/-- Lift a bounded `ℂ`-linear operator `T` on the `j`-th factor to `boxOpens Ω` via
`coordSplitIsometry` and `HilbertTensor.mapL T (.id ℂ _)`. -/
def liftCoordCLM (j : Fin d)
    (T : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)) →L[ℂ] Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℂ]
      Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  match d, Ω, j, T with
  | 0, _, j, _ => j.elim0
  | n + 1, Ω, j, T =>
      (coordSplitIsometry Ω j).toLinearIsometry.toContinuousLinearMap.comp
        ((HilbertTensor.mapL T
          (.id ℂ (Lp ℂ 2 (Measure.pi fun i : Fin n ↦
            volume.restrict (Ω (j.succAbove i) : Set ℝ))))).comp
          (coordSplitIsometry Ω j).symm.toLinearIsometry.toContinuousLinearMap)

/-- Coordinate Fubini operator-norm bound (`‖liftCoordCLM Ω j T‖ ≤ ‖T‖`). -/
theorem norm_liftCoordCLM_le (j : Fin d)
    (T : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)) →L[ℂ] Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    ‖liftCoordCLM Ω j T‖ ≤ ‖T‖ := by
  rcases d with _ | n; · exact j.elim0
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u ↦ ?_
  let E := Lp ℂ 2 (Measure.pi fun i : Fin n ↦ volume.restrict (Ω (j.succAbove i) : Set ℝ))
  have hmap : ‖HilbertTensor.mapL T (.id ℂ E)‖ ≤ ‖T‖ :=
    (HilbertTensor.norm_mapL_le T (.id ℂ E)).trans <|
      (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg T)).trans_eq
        (mul_one ‖T‖)
  dsimp only [liftCoordCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [(coordSplitIsometry Ω j).norm_map]
  refine ((HilbertTensor.mapL T (.id ℂ E)).le_opNorm _).trans ?_
  rw [(coordSplitIsometry Ω j).symm.norm_map]
  exact mul_le_mul_of_nonneg_right hmap (norm_nonneg u)

/-- Action of `liftCoordCLM Ω j T` on `prodCoordLp Ω f`. -/
@[simp]
theorem liftCoordCLM_prodCoordLp (j : Fin d)
    (T : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)) →L[ℂ] Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)))
    (f : ∀ k : Fin d, Lp ℂ 2 (volume.restrict (Ω k : Set ℝ))) :
    liftCoordCLM Ω j T (prodCoordLp Ω f) = prodCoordLp Ω (Function.update f j (T (f j))) := by
  rcases d with _ | n; · exact j.elim0
  simp only [liftCoordCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    coordSplitIsometry_symm_prodCoordLp, HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply,
    coordSplitIsometry_tmul_prodCoordPi]

/-- Lifting the identity operator on coordinate `j` yields the identity operator on `boxOpens Ω`. -/
@[simp]
theorem liftCoordCLM_id (j : Fin d) :
    liftCoordCLM Ω j (.id ℂ (Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)))) =
      .id ℂ (Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  clm_ext_of_prodCoordLp Ω fun _ ↦ by simp [Function.update_eq_self]

/-- Lifting a composition at the same coordinate `j` equals the composition of the lifts. -/
theorem liftCoordCLM_comp_same (j : Fin d)
    (T₁ T₂ : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)) →L[ℂ] Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    liftCoordCLM Ω j (T₁.comp T₂) = (liftCoordCLM Ω j T₁).comp (liftCoordCLM Ω j T₂) :=
  clm_ext_of_prodCoordLp Ω fun _ ↦ by simp

/-- Lifted coordinate operators at distinct coordinates `j ≠ l` commute pairwise. -/
theorem liftCoordCLM_comm {j l : Fin d} (hjl : j ≠ l)
    (T₁ : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)) →L[ℂ] Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)))
    (T₂ : Lp ℂ 2 (volume.restrict (Ω l : Set ℝ)) →L[ℂ] Lp ℂ 2 (volume.restrict (Ω l : Set ℝ))) :
    (liftCoordCLM Ω j T₁).comp (liftCoordCLM Ω l T₂) =
      (liftCoordCLM Ω l T₂).comp (liftCoordCLM Ω j T₁) := by
  refine clm_ext_of_prodCoordLp Ω fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, liftCoordCLM_prodCoordLp,
    Function.update_of_ne hjl, Function.update_of_ne hjl.symm]
  rw [Function.update_comm hjl.symm]

end DensityAndLift

/-! ### Section 3: Product contraction semigroup, iterated Fubini decay, and generator action -/

section ComplexUpgrade

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- Upgrade a real contraction semigroup `S` on a complex normed space `E` satisfying complex
homogeneity `hlin` at nonnegative time `t` to a continuous `ℂ`-linear map `E →L[ℂ] E`. -/
def semigroupComplexCLM (S : ContractionSemigroup E)
    (hlin : ∀ (t : ℝ≥0) (c : ℂ) (x : E), S t (c • x) = c • S t x) (t : ℝ≥0) : E →L[ℂ] E where
  toLinearMap := { toFun := S t, map_add' := map_add (S t), map_smul' := hlin t }
  cont := (S t).continuous

@[simp]
theorem semigroupComplexCLM_apply (S : ContractionSemigroup E)
    (hlin : ∀ (t : ℝ≥0) (c : ℂ) (x : E), S t (c • x) = c • S t x) (t : ℝ≥0) (x : E) :
    semigroupComplexCLM S hlin t x = S t x := by rfl

/-- The operator norm of `semigroupComplexCLM S hlin t` equals `‖S t‖`. -/
@[simp]
theorem norm_semigroupComplexCLM (S : ContractionSemigroup E)
    (hlin : ∀ (t : ℝ≥0) (c : ℂ) (x : E), S t (c • x) = c • S t x) (t : ℝ≥0) :
    ‖semigroupComplexCLM S hlin t‖ = ‖S t‖ :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (S t)) fun x ↦ (S t).le_opNorm x)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦
      (semigroupComplexCLM S hlin t).le_opNorm x)

end ComplexUpgrade

private def coordListCLM {d : ℕ} (Ω : Fin d → Opens ℝ)
    (A : ∀ j : Fin d, CoordLp Ω j →L[ℂ] CoordLp Ω j) (L : List (Fin d)) : BoxLp Ω →L[ℂ] BoxLp Ω :=
  (L.map fun j ↦ liftCoordCLM Ω j (A j)).foldr ContinuousLinearMap.comp (.id ℂ _)

private lemma norm_coordListCLM_le {d : ℕ} (Ω : Fin d → Opens ℝ)
    (A : ∀ j : Fin d, CoordLp Ω j →L[ℂ] CoordLp Ω j) :
    ∀ L : List (Fin d), ‖coordListCLM Ω A L‖ ≤ (L.map fun j ↦ ‖A j‖).prod
  | [] => by simpa [coordListCLM] using ContinuousLinearMap.norm_id_le
  | j :: tl => by
      have hcons : coordListCLM Ω A (j :: tl) =
          (liftCoordCLM Ω j (A j)).comp (coordListCLM Ω A tl) := rfl
      rw [hcons, List.map_cons, List.prod_cons]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        mul_le_mul (norm_liftCoordCLM_le Ω j (A j)) (norm_coordListCLM_le Ω A tl)
          (norm_nonneg _) (norm_nonneg (A j))

private lemma coordListCLM_prodCoordLp {d : ℕ} (Ω : Fin d → Opens ℝ)
    (A : ∀ j : Fin d, CoordLp Ω j →L[ℂ] CoordLp Ω j) (f : ∀ j : Fin d, CoordLp Ω j) :
    ∀ {L : List (Fin d)}, L.Nodup → coordListCLM Ω A L (prodCoordLp Ω f) =
      prodCoordLp Ω (fun j ↦ if j ∈ L then A j (f j) else f j)
  | [], _ => by simp [coordListCLM]
  | k :: tl, hnd => by
      obtain ⟨hk, htl⟩ := List.nodup_cons.mp hnd
      have hcons : coordListCLM Ω A (k :: tl) =
          (liftCoordCLM Ω k (A k)).comp (coordListCLM Ω A tl) := rfl
      rw [hcons, ContinuousLinearMap.comp_apply, coordListCLM_prodCoordLp Ω A f htl,
        liftCoordCLM_prodCoordLp]
      congr 1; funext j; rcases eq_or_ne j k with rfl | hjk
      · simp [hk]
      · simp [List.mem_cons, hjk]

private def hybridCoord {d : ℕ} {Ω : Fin d → Opens ℝ} (a b : ∀ j : Fin d, CoordLp Ω j) (k : ℕ) :
    ∀ j : Fin d, CoordLp Ω j :=
  fun j ↦ if j.val < k then a j else b j

private lemma prodCoordLp_sub_eq_sum {d : ℕ} (Ω : Fin d → Opens ℝ)
    (a b : ∀ j : Fin d, CoordLp Ω j) :
    prodCoordLp Ω b - prodCoordLp Ω a =
      ∑ j₀ : Fin d, prodCoordLp Ω (Function.update (hybridCoord a b j₀.val) j₀ (b j₀ - a j₀)) := by
  have hterm : ∀ j₀ : Fin d,
      prodCoordLp Ω (hybridCoord a b j₀.val) - prodCoordLp Ω (hybridCoord a b (j₀.val + 1)) =
        prodCoordLp Ω (Function.update (hybridCoord a b j₀.val) j₀ (b j₀ - a j₀)) := fun j₀ ↦ by
    have hb₀ : hybridCoord a b j₀.val = Function.update (hybridCoord a b j₀.val) j₀ (b j₀) := by
      rw [← show hybridCoord a b j₀.val j₀ = b j₀ by simp [hybridCoord], Function.update_eq_self]
    have ha₀ : hybridCoord a b (j₀.val + 1) =
        Function.update (hybridCoord a b j₀.val) j₀ (a j₀) := by
      funext j; rcases eq_or_ne j j₀ with rfl | h
      · simp [hybridCoord]
      · have hiff : (j.val < j₀.val + 1) ↔ (j.val < j₀.val) :=
          ⟨fun hlt ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun heq ↦ h (Fin.ext heq)),
            Nat.lt_succ_of_lt⟩
        simp [Function.update_of_ne h, hybridCoord, hiff]
    have hsub := (map_sub (prodCoordUpdateCLM Ω (hybridCoord a b j₀.val) j₀) (b j₀) (a j₀)).symm
    simp only [prodCoordUpdateCLM_apply] at hsub
    rwa [← hb₀, ← ha₀] at hsub
  calc prodCoordLp Ω b - prodCoordLp Ω a
      = prodCoordLp Ω (hybridCoord a b 0) - prodCoordLp Ω (hybridCoord a b d) := by
          rw [show hybridCoord a b 0 = b from rfl,
            show hybridCoord a b d = a by funext j; simp [hybridCoord, j.isLt]]
    _ = ∑ k ∈ Finset.range d,
          (prodCoordLp Ω (hybridCoord a b k) - prodCoordLp Ω (hybridCoord a b (k + 1))) :=
        (Finset.sum_range_sub' (fun k ↦ prodCoordLp Ω (hybridCoord a b k)) d).symm
    _ = ∑ j₀ : Fin d,
          (prodCoordLp Ω (hybridCoord a b j₀.val) - prodCoordLp Ω (hybridCoord a b (j₀.val + 1))) :=
        (Fin.sum_univ_eq_sum_range _ d).symm
    _ = _ := Finset.sum_congr rfl fun j₀ _ ↦ hterm j₀

section ProductSemigroup

variable {d : ℕ} (Ω : Fin d → Opens ℝ)
  (S : ∀ j : Fin d, ContractionSemigroup (Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))))
  (hlin : ∀ (j : Fin d) (t : ℝ≥0) (c : ℂ) (x : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))),
    S j t (c • x) = c • S j t x)

/-- Product operator on `boxOpens Ω` composing lifted coordinate semigroup operators. -/
def productSemigroupCLM (t : ℝ≥0) :
    Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℂ]
      Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  coordListCLM Ω (fun j ↦ semigroupComplexCLM (S j) (hlin j) t) (List.finRange d)

/-- Action of `productSemigroupCLM Ω S hlin t` on `prodCoordLp Ω f`. -/
@[simp]
theorem productSemigroupCLM_prodCoordLp (t : ℝ≥0)
    (f : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    productSemigroupCLM Ω S hlin t (prodCoordLp Ω f) = prodCoordLp Ω (fun j ↦ S j t (f j)) := by
  dsimp only [productSemigroupCLM]
  rw [coordListCLM_prodCoordLp Ω _ f (List.nodup_finRange d)]
  congr 1; funext j; simp [List.mem_finRange]

/-- At time `0`, `productSemigroupCLM` equals the identity continuous `ℂ`-linear map. -/
@[simp]
theorem productSemigroupCLM_zero :
    productSemigroupCLM Ω S hlin 0 =
      .id ℂ (Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  refine clm_ext_of_prodCoordLp Ω fun f ↦ ?_
  rw [productSemigroupCLM_prodCoordLp, ContinuousLinearMap.id_apply]
  congr 1; funext j; simp [← ContractionSemigroup.toStronglyContinuousSemigroup_apply]

/-- Semigroup law for `productSemigroupCLM`: evaluating at `s + t` equals composing `s` and `t`. -/
theorem productSemigroupCLM_add (s t : ℝ≥0) :
    productSemigroupCLM Ω S hlin (s + t) =
      (productSemigroupCLM Ω S hlin s).comp (productSemigroupCLM Ω S hlin t) :=
  clm_ext_of_prodCoordLp Ω fun f ↦ by
    simp only [ContinuousLinearMap.comp_apply, productSemigroupCLM_prodCoordLp,
      ← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      StronglyContinuousSemigroup.map_add_apply]

/-- Iterated Fubini operator-norm bound `‖productSemigroupCLM Ω S hlin t‖ ≤ ∏ j, ‖S j t‖`. -/
theorem norm_productSemigroupCLM_le (t : ℝ≥0) :
    ‖productSemigroupCLM Ω S hlin t‖ ≤ ∏ j : Fin d, ‖S j t‖ := by
  calc ‖productSemigroupCLM Ω S hlin t‖
      ≤ ((List.finRange d).map fun j ↦ ‖semigroupComplexCLM (S j) (hlin j) t‖).prod :=
        norm_coordListCLM_le Ω _ (List.finRange d)
    _ = ((List.finRange d).map fun j ↦ ‖S j t‖).prod := by simp
    _ = ∏ j : Fin d, ‖S j t‖ := (Fin.prod_univ_def fun j ↦ ‖S j t‖).symm

/-- Contraction bound `‖productSemigroupCLM Ω S hlin t‖ ≤ 1`. -/
theorem norm_productSemigroupCLM_le_one (t : ℝ≥0) : ‖productSemigroupCLM Ω S hlin t‖ ≤ 1 :=
  (norm_productSemigroupCLM_le Ω S hlin t).trans
    (Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg (S j t)) fun j _ ↦ (S j).contracting t)

private lemma norm_restrictScalars_productSemigroupCLM_le_one (t : ℝ≥0) :
    ‖(productSemigroupCLM Ω S hlin t).restrictScalars ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    ((productSemigroupCLM Ω S hlin t).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (norm_productSemigroupCLM_le_one Ω S hlin t) (norm_nonneg u))

private lemma continuousAt_zero_productSemigroupCLM_span {u : BoxLp Ω}
    (hu : u ∈ (Submodule.span ℂ { w | ∃ f : ∀ j : Fin d, CoordLp Ω j, prodCoordLp Ω f = w } :
      Set (BoxLp Ω))) :
    ContinuousAt (fun t : ℝ≥0 ↦ ((productSemigroupCLM Ω S hlin t).restrictScalars ℝ) u) 0 := by
  refine Submodule.span_induction ?_ (by simpa using continuousAt_const)
    (fun x y _ _ hx hy ↦ (hx.add hy).congr (Eventually.of_forall fun _ ↦ (map_add _ x y).symm))
    (fun c x _ hx ↦ (hx.const_smul c).congr
      (Eventually.of_forall fun t ↦ (map_smul (productSemigroupCLM Ω S hlin t) c x).symm)) hu
  rintro _ ⟨f, rfl⟩
  have hcoord : ContinuousAt (fun t : ℝ≥0 ↦ fun j : Fin d ↦ S j t (f j)) 0 :=
    continuousAt_pi.mpr fun j ↦ (S j).continuousAt_zero (f j)
  exact ((continuous_prodCoordLp Ω).continuousAt.comp hcoord).congr
    (Eventually.of_forall fun t ↦ (productSemigroupCLM_prodCoordLp Ω S hlin t f).symm)

private def productSCSemigroup : StronglyContinuousSemigroup (BoxLp Ω) :=
  StronglyContinuousSemigroup.ofDense
    (fun t ↦ (productSemigroupCLM Ω S hlin t).restrictScalars ℝ) (by ext u; simp)
    (fun s t ↦ by ext u; simp [productSemigroupCLM_add])
    ⟨1, zero_lt_one, 1, fun t _ ↦ norm_restrictScalars_productSemigroupCLM_le_one Ω S hlin t⟩
    (dense_span_prodCoordLp Ω) (fun _ hu ↦ continuousAt_zero_productSemigroupCLM_span Ω S hlin hu)

private lemma productSCSemigroup_apply (t : ℝ≥0) :
    productSCSemigroup Ω S hlin t = (productSemigroupCLM Ω S hlin t).restrictScalars ℝ := by
  rw [productSCSemigroup, StronglyContinuousSemigroup.ofDense_apply]

/-- Product contraction semigroup on `boxOpens Ω` assembled from 1D contraction semigroups `S j`. -/
def productContractionSemigroup :
    ContractionSemigroup
      (Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))))) where
  toStronglyContinuousSemigroup := productSCSemigroup Ω S hlin
  contracting t := by
    change ‖productSCSemigroup Ω S hlin t‖ ≤ 1
    rw [productSCSemigroup_apply]
    exact norm_restrictScalars_productSemigroupCLM_le_one Ω S hlin t

/-- At nonnegative time `t`, `productContractionSemigroup` evaluates as
`(productSemigroupCLM Ω S hlin t).restrictScalars ℝ`. -/
@[simp]
theorem productContractionSemigroup_apply (t : ℝ≥0) :
    productContractionSemigroup Ω S hlin t =
      (productSemigroupCLM Ω S hlin t).restrictScalars ℝ := by
  rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply, productContractionSemigroup,
    productSCSemigroup_apply]

/-- Action of `productContractionSemigroup` at `t : ℝ≥0` on `prodCoordLp Ω f`. -/
theorem productContractionSemigroup_apply_prodCoordLp (t : ℝ≥0)
    (f : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    productContractionSemigroup Ω S hlin t (prodCoordLp Ω f) =
      prodCoordLp Ω (fun j ↦ S j t (f j)) := by simp

/-- Action of the real-time operator of `productContractionSemigroup` on `prodCoordLp Ω f`. -/
theorem productContractionSemigroup_realOperator_prodCoordLp (t : ℝ)
    (f : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :
    (productContractionSemigroup Ω S hlin).toStronglyContinuousSemigroup.realOperator t
        (prodCoordLp Ω f) =
      prodCoordLp Ω (fun j ↦ (S j).toStronglyContinuousSemigroup.realOperator t (f j)) := by
  simp only [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    productContractionSemigroup_apply_prodCoordLp]

/-- Complex homogeneity of `productContractionSemigroup Ω S hlin` at every time `t : ℝ≥0`. -/
theorem productContractionSemigroup_isComplexLinear (t : ℝ≥0) (c : ℂ)
    (x : Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    productContractionSemigroup Ω S hlin t (c • x) =
      c • productContractionSemigroup Ω S hlin t x := by
  rw [productContractionSemigroup_apply]
  exact map_smul (productSemigroupCLM Ω S hlin t) c x

/-- Explicit iterated Fubini exponential decay estimate across all dimensions `d : ℕ`. -/
theorem norm_productContractionSemigroup_realOperator_apply_le_prod
    {C₁ c₂ r : Fin d → ℝ} (hC₁ : ∀ j, 0 < C₁ j)
    (hdecay : ∀ (j : Fin d) (t : ℝ), 0 ≤ t → ∀ x : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)),
      ‖(S j).toStronglyContinuousSemigroup.realOperator t x‖ ≤
        C₁ j * Real.exp (-c₂ j * r j * t) * ‖x‖)
    {t : ℝ} (ht : 0 ≤ t)
    (g₀ : Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖(productContractionSemigroup Ω S hlin).toStronglyContinuousSemigroup.realOperator t g₀‖ ≤
      (∏ j : Fin d, C₁ j) * Real.exp (-(∑ j : Fin d, c₂ j * r j) * t) * ‖g₀‖ := by
  have hop : ∀ j : Fin d, ‖S j t.toNNReal‖ ≤ C₁ j * Real.exp (-c₂ j * r j * t) := fun j ↦ by
    rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      ← StronglyContinuousSemigroup.realOperator_def]
    exact ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (hC₁ j).le (Real.exp_nonneg _)) (hdecay j t ht)
  have hprod : ∏ j : Fin d, ‖S j t.toNNReal‖ ≤
      (∏ j : Fin d, C₁ j) * Real.exp (-(∑ j : Fin d, c₂ j * r j) * t) := by
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hop j).trans_eq ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    simp only [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  rw [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, productContractionSemigroup_apply]
  exact ((productSemigroupCLM Ω S hlin t.toNNReal).le_opNorm g₀).trans
    ((mul_le_mul_of_nonneg_right (norm_productSemigroupCLM_le Ω S hlin t.toNNReal)
      (norm_nonneg g₀)).trans (mul_le_mul_of_nonneg_right hprod (norm_nonneg g₀)))

private lemma tendsto_genQuot_prodCoordLp {f : ∀ j : Fin d, CoordLp Ω j}
    (hf : ∀ j : Fin d, f j ∈ (S j).toStronglyContinuousSemigroup.domain) :
    Tendsto (fun t : ℝ ↦ (1 / t) •
        ((productContractionSemigroup Ω S hlin).toStronglyContinuousSemigroup.realOperator t
          (prodCoordLp Ω f) - prodCoordLp Ω f)) (𝓝[>] 0)
      (𝓝 (∑ j : Fin d, prodCoordLp Ω (Function.update f j
        ((S j).toStronglyContinuousSemigroup.generator
          ⟨f j, (S j).toStronglyContinuousSemigroup.generator_domain.symm ▸ hf j⟩)))) := by
  let b : ℝ → ∀ j : Fin d, CoordLp Ω j :=
    fun t j ↦ (S j).toStronglyContinuousSemigroup.realOperator t (f j)
  let g : ∀ j : Fin d, CoordLp Ω j := fun j ↦ (S j).toStronglyContinuousSemigroup.generator
    ⟨f j, (S j).toStronglyContinuousSemigroup.generator_domain.symm ▸ hf j⟩
  have hsum : Tendsto (fun t : ℝ ↦ ∑ j₀ : Fin d, prodCoordLp Ω
        (Function.update (hybridCoord f (b t) j₀.val) j₀ ((1 / t) • (b t j₀ - f j₀))))
      (𝓝[>] 0) (𝓝 (∑ j₀ : Fin d, prodCoordLp Ω (Function.update f j₀ (g j₀)))) := by
    refine tendsto_finsetSum Finset.univ fun j₀ _ ↦
      ((continuous_prodCoordLp Ω).tendsto (Function.update f j₀ (g j₀))).comp
        (tendsto_pi_nhds.mpr fun j ↦ ?_)
    rcases eq_or_ne j j₀ with rfl | hjj₀
    · simpa only [Function.update_self] using
        (S j).toStronglyContinuousSemigroup.generator_tendsto ⟨f j, hf j⟩
    · simp only [Function.update_of_ne hjj₀, hybridCoord]; split_ifs with hlt
      · exact tendsto_const_nhds
      · exact (((S j).toStronglyContinuousSemigroup.continuous_realOperator_apply (f j)).tendsto'
          0 (f j) ((S j).toStronglyContinuousSemigroup.realOperator_zero_apply (f j))).mono_left
          nhdsWithin_le_nhds
  refine hsum.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [productContractionSemigroup_realOperator_prodCoordLp Ω S hlin,
    prodCoordLp_sub_eq_sum Ω f (b t), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  rw [← prodCoordUpdateCLM_apply, ← prodCoordUpdateCLM_apply]
  exact map_smul ((prodCoordUpdateCLM Ω (hybridCoord f (b t) j₀.val) j₀).restrictScalars ℝ)
    (1 / t) (b t j₀ - f j₀)

/-- If every factor `f j` lies in `(S j).domain`, then `prodCoordLp Ω f` lies in the product
semigroup's generator domain. -/
theorem prodCoordLp_mem_productContractionSemigroup_domain
    {f : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))}
    (hf : ∀ j : Fin d, f j ∈ (S j).toStronglyContinuousSemigroup.domain) :
    prodCoordLp Ω f ∈
      (productContractionSemigroup Ω S hlin).toStronglyContinuousSemigroup.domain :=
  ((productContractionSemigroup Ω S hlin).toStronglyContinuousSemigroup.mem_domain_iff_tendsto
    (prodCoordLp Ω f)).mpr ⟨_, tendsto_genQuot_prodCoordLp Ω S hlin hf⟩

/-- Sum-of-coordinates action of the generator of `productContractionSemigroup` on `prodCoordLp`. -/
theorem productContractionSemigroup_generator_prodCoordLp
    {f : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))}
    (hf : ∀ j : Fin d, f j ∈ (S j).toStronglyContinuousSemigroup.domain) :
    (productContractionSemigroup Ω S hlin).toStronglyContinuousSemigroup.generator
        ⟨prodCoordLp Ω f,
          (productContractionSemigroup Ω S hlin).toStronglyContinuousSemigroup.generator_domain.symm
            ▸ prodCoordLp_mem_productContractionSemigroup_domain Ω S hlin hf⟩ =
      ∑ j : Fin d, prodCoordLp Ω (Function.update f j
        ((S j).toStronglyContinuousSemigroup.generator
          ⟨f j, (S j).toStronglyContinuousSemigroup.generator_domain.symm ▸ hf j⟩)) :=
  (productContractionSemigroup Ω S hlin).toStronglyContinuousSemigroup.generator_eq_of_tendsto
    (prodCoordLp_mem_productContractionSemigroup_domain Ω S hlin hf)
    (tendsto_genQuot_prodCoordLp Ω S hlin hf)

end ProductSemigroup

/-- Iterated Fubini exponential decay bound in dimension `d ≥ 1`, with constants `C > 0` and `c > 0`
depending only on `C₁` and `c₂` (independent of `S`, `r`, `t`, and `g₀`). -/
theorem norm_productContractionSemigroup_realOperator_apply_le {d : ℕ} (hd : 1 ≤ d)
    (Ω : Fin d → Opens ℝ) {C₁ c₂ : Fin d → ℝ} (hC₁ : ∀ j, 0 < C₁ j) (hc₂ : ∀ j, 0 < c₂ j) :
    ∃ C > 0, ∃ c > 0,
      ∀ (S : ∀ j : Fin d, ContractionSemigroup (Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))))
        (hlin : ∀ (j : Fin d) (t : ℝ≥0) (z : ℂ)
          (x : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))), S j t (z • x) = z • S j t x)
        {r : Fin d → ℝ}, (∀ j, 0 ≤ r j) →
        (∀ (j : Fin d) (t : ℝ), 0 ≤ t → ∀ x : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)),
          ‖(S j).toStronglyContinuousSemigroup.realOperator t x‖ ≤
            C₁ j * Real.exp (-c₂ j * r j * t) * ‖x‖) →
        ∀ {t : ℝ}, 0 ≤ t →
          ∀ g₀ : Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))),
            ‖(productContractionSemigroup Ω S hlin).toStronglyContinuousSemigroup.realOperator
                t g₀‖ ≤ C * Real.exp (-c * (∑ j : Fin d, r j) * t) * ‖g₀‖ := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let C : ℝ := ∏ j : Fin d, C₁ j
  let c : ℝ := Finset.univ.inf' hne c₂
  have hC : 0 < C := Finset.prod_pos fun j _ ↦ hC₁ j
  refine ⟨C, hC, c, (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hc₂ j,
    fun S hlin {r} hr hdecay {t} ht g₀ ↦ ?_⟩
  have hsum : c * ∑ j : Fin d, r j ≤ ∑ j : Fin d, c₂ j * r j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le c₂ (Finset.mem_univ j)) (hr j)
  have hexp : Real.exp (-(∑ j : Fin d, c₂ j * r j) * t) ≤
      Real.exp (-c * (∑ j : Fin d, r j) * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)
  exact (norm_productContractionSemigroup_realOperator_apply_le_prod Ω S hlin hC₁ hdecay ht
    g₀).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC.le) (norm_nonneg g₀))

end Papers.arxiv_2510_13097
