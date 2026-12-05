module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debapratim Banerjee and Debabrata Jana, "Overlap distribution of spherical spin glass models with
general eigenvalue distribution of the interaction matrix", arXiv:2511.18439 (source dated
2025-11-23; September 2025 manuscript), https://arxiv.org/abs/2511.18439. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.SymmetrizedDirichlet.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Dirichlet.Density
public import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Dirichlet.Factorization

/-!
# Two-Spike Lukacs–Beta–Rademacher Factorization of the Uniform Sphere

This module formalizes the two-spike decomposition of the uniform sphere distribution into
independent Rademacher signs, a `Beta(1 / 2, 1 / 2)` split ratio, and a
`Dirichlet(1, 1 / 2, ..., 1 / 2)` radial vector, together with the exponentially tilted rescaled
`Beta(1 / 2, 1 / 2)` conditional density used in the overlap limit
proof of Banerjee and Jana (`arXiv:2511.18439`).

## Main declarations

- `Papers.arxiv_2511_18439.sphereRadFactor`,
  `Papers.arxiv_2511_18439.sphereRadFactor_def`,
  `Papers.arxiv_2511_18439.isProbabilityMeasure_sphereRadFactor`:
  product probability measure of i.i.d. Rademacher signs, `Beta(1 / 2, 1 / 2)`, and
  `Dirichlet(1, 1 / 2, ..., 1 / 2)`.
- `Papers.arxiv_2511_18439.recombineSpikeDirichlet`,
  `Papers.arxiv_2511_18439.recombineSpikeDirichlet_def`,
  `Papers.arxiv_2511_18439.recombineSpikeDirichlet_zero`,
  `Papers.arxiv_2511_18439.recombineSpikeDirichlet_one`,
  `Papers.arxiv_2511_18439.recombineSpikeDirichlet_add_two`,
  `Papers.arxiv_2511_18439.sum_recombineSpikeDirichlet`,
  `Papers.arxiv_2511_18439.measurable_recombineSpikeDirichlet`:
  recombination of a `Beta(1 / 2, 1 / 2)` ratio and a `Dirichlet(1, 1 / 2, ..., 1 / 2)` vector
  into squared sphere coordinates.
- `Papers.arxiv_2511_18439.sphereOfRadBetaDir`,
  `Papers.arxiv_2511_18439.sphereOfRadBetaDir_def`,
  `Papers.arxiv_2511_18439.sphereOfRadBetaDir_apply`,
  `Papers.arxiv_2511_18439.measurable_sphereOfRadBetaDir`,
  `Papers.arxiv_2511_18439.map_sphereOfRadBetaDir_eq_uniformSphereMeasure`,
  `Papers.arxiv_2511_18439.integral_uniformSphereMeasure_eq_sphereRadFactor`:
  two-spike factorization pushing `sphereRadFactor m` forward to the coordinate law of
  `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 2)))`.
- `Papers.arxiv_2511_18439.betaHalf_tilt_rescale_eq_withDensity`:
  normalized Lebesgue density on `Set.Ioo 0 r₀` of the tilted rescaled `Beta(1 / 2, 1 / 2)`
  conditional law.

## Source correspondence

`maintex.tex` (`arXiv:2511.18439`):
- Section 4 (`\label{eq:densityfinale}`, lines 354–391):
  `sphereRadFactor`, `recombineSpikeDirichlet`, `sphereOfRadBetaDir`,
  `map_sphereOfRadBetaDir_eq_uniformSphereMeasure`,
  `integral_uniformSphereMeasure_eq_sphereRadFactor`,
  `betaHalf_tilt_rescale_eq_withDensity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2511_18439

/-! ### Two-Spike Lukacs–Beta–Rademacher Factorization of the Uniform Sphere -/

section TwoSpikeFactorization

/-- Product probability measure factoring `uniformSphereMeasure` on `EuclideanSpace ℝ (Fin (m + 2))`
into i.i.d. Rademacher signs, a `Beta(1 / 2, 1 / 2)` split weight `u`, and a
`Dirichlet(1, 1/2, ..., 1/2)` vector `(r₀, η₃², ..., η_{m+2}²)`. -/
def sphereRadFactor (m : ℕ) :
    Measure ((Fin (m + 2) → ℝ) × ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
  (Measure.pi fun _ ↦ rademacherMeasure).prod
    ((betaMeasure (1 / 2) (1 / 2)).prod
      (dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)))))

/-- Unfolding identity for `sphereRadFactor`. -/
theorem sphereRadFactor_def (m : ℕ) :
    sphereRadFactor m =
      (Measure.pi fun _ ↦ rademacherMeasure).prod
        ((betaMeasure (1 / 2) (1 / 2)).prod
          (dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ))))) := rfl

private theorem finCons_one_half_pos (m : ℕ) (i : Fin (m + 1)) :
    0 < Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)) i := by
  refine Fin.cases ?_ (fun _ ↦ ?_) i <;> norm_num

/-- `sphereRadFactor m` is a probability measure for every `m : ℕ`. -/
instance isProbabilityMeasure_sphereRadFactor (m : ℕ) :
    IsProbabilityMeasure (sphereRadFactor m) := by
  rw [sphereRadFactor_def]
  have : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have : IsProbabilityMeasure
      (dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)))) :=
    isProbabilityMeasure_dirichletMeasure (finCons_one_half_pos m)
  infer_instance

/-- Recombine a `Beta(1 / 2, 1 / 2)` split ratio `u` and a `Dirichlet(1, 1 / 2, ..., 1 / 2)`
vector `d` into the vector of squared sphere coordinates `((1 - u) * d 0, u * d 0, d 1, ..., d m)`.
-/
def recombineSpikeDirichlet {m : ℕ} (u : ℝ) (d : EuclideanSpace ℝ (Fin (m + 1))) :
    Fin (m + 2) → ℝ :=
  fun i ↦ match i with
    | ⟨0, _⟩ => (1 - u) * d 0
    | ⟨1, _⟩ => u * d 0
    | ⟨k + 2, hk⟩ => d ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩

/-- Unfolding identity for `recombineSpikeDirichlet`. -/
theorem recombineSpikeDirichlet_def {m : ℕ} (u : ℝ) (d : EuclideanSpace ℝ (Fin (m + 1))) :
    recombineSpikeDirichlet u d =
      fun i ↦ match i with
        | ⟨0, _⟩ => (1 - u) * d 0
        | ⟨1, _⟩ => u * d 0
        | ⟨k + 2, hk⟩ => d ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩ := rfl

/-- The `0`-th coordinate of `recombineSpikeDirichlet u d` is `(1 - u) * d 0`. -/
@[simp]
theorem recombineSpikeDirichlet_zero {m : ℕ} (u : ℝ) (d : EuclideanSpace ℝ (Fin (m + 1))) :
    recombineSpikeDirichlet u d 0 = (1 - u) * d 0 := rfl

/-- The `1`-st coordinate of `recombineSpikeDirichlet u d` is `u * d 0`. -/
@[simp]
theorem recombineSpikeDirichlet_one {m : ℕ} (u : ℝ) (d : EuclideanSpace ℝ (Fin (m + 1))) :
    recombineSpikeDirichlet u d 1 = u * d 0 := by
  have h1 : (1 : Fin (m + 2)) = ⟨1, Nat.one_lt_succ_succ m⟩ := Fin.ext (Fin.val_one _)
  rw [h1]
  rfl

/-- The `(k + 2)`-th coordinate of `recombineSpikeDirichlet u d` is `d (k + 1)`. -/
@[simp]
theorem recombineSpikeDirichlet_add_two {m : ℕ} (u : ℝ) (d : EuclideanSpace ℝ (Fin (m + 1)))
    (k : ℕ) (hk : k + 2 < m + 2) :
    recombineSpikeDirichlet u d ⟨k + 2, hk⟩ = d ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩ := rfl

/-- Total coordinate sum of `recombineSpikeDirichlet u d` equals `∑ i, d i`. -/
@[simp]
theorem sum_recombineSpikeDirichlet {m : ℕ} (u : ℝ) (d : EuclideanSpace ℝ (Fin (m + 1))) :
    ∑ i, recombineSpikeDirichlet u d i = ∑ i, d i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : recombineSpikeDirichlet u d 0 = (1 - u) * d 0 := recombineSpikeDirichlet_zero u d
  have h1 : recombineSpikeDirichlet u d (Fin.succ 0) = u * d 0 := by
    simp [Fin.succ_zero_eq_one]
  have htail :
      (∑ k : Fin m, recombineSpikeDirichlet u d k.succ.succ) = ∑ k : Fin m, d k.succ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.val + 2 < m + 2 := by omega
    have hkk : k.succ.succ = ⟨k.val + 2, hk⟩ := Fin.ext rfl
    rw [hkk, recombineSpikeDirichlet_add_two]
    rfl
  rw [h0, h1, htail]
  ring

/-- `recombineSpikeDirichlet` is measurable in `(u, d)`. -/
@[fun_prop]
theorem measurable_recombineSpikeDirichlet {m : ℕ} :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      recombineSpikeDirichlet q.1 q.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  rcases i with ⟨_ | _ | k, hk⟩
  · have h0 : (⟨0, hk⟩ : Fin (m + 2)) = 0 := rfl
    simp only [h0, recombineSpikeDirichlet_zero]
    exact (measurable_const.sub measurable_fst).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable).comp
        measurable_snd)
  · have h1 : (⟨1, hk⟩ : Fin (m + 2)) = 1 := Fin.ext (Fin.val_one _).symm
    simp only [h1, recombineSpikeDirichlet_one]
    exact measurable_fst.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable).comp
        measurable_snd)
  · simp only [recombineSpikeDirichlet_add_two]
    exact ((EuclideanSpace.proj (𝕜 := ℝ)
      (⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩ : Fin (m + 1))).continuous.measurable).comp
      measurable_snd

/-- Reconstruct a point of `Fin (m + 2) → ℝ` on the unit sphere from Rademacher signs `s`, a
`Beta(1 / 2, 1 / 2)` split `u`, and a `Dirichlet(1, 1 / 2, ..., 1 / 2)` vector `d`. -/
def sphereOfRadBetaDir {m : ℕ}
    (p : (Fin (m + 2) → ℝ) × ℝ × EuclideanSpace ℝ (Fin (m + 1))) : Fin (m + 2) → ℝ :=
  fun i ↦ p.1 i * Real.sqrt (recombineSpikeDirichlet p.2.1 p.2.2 i)

/-- Unfolding identity for `sphereOfRadBetaDir`. -/
theorem sphereOfRadBetaDir_def {m : ℕ}
    (p : (Fin (m + 2) → ℝ) × ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    sphereOfRadBetaDir p = fun i ↦ p.1 i * Real.sqrt (recombineSpikeDirichlet p.2.1 p.2.2 i) :=
  rfl

/-- Coordinate evaluation of `sphereOfRadBetaDir`. -/
@[simp]
theorem sphereOfRadBetaDir_apply {m : ℕ}
    (p : (Fin (m + 2) → ℝ) × ℝ × EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 2)) :
    sphereOfRadBetaDir p i = p.1 i * Real.sqrt (recombineSpikeDirichlet p.2.1 p.2.2 i) := rfl

/-- `sphereOfRadBetaDir` is measurable. -/
@[fun_prop]
theorem measurable_sphereOfRadBetaDir {m : ℕ} :
    Measurable (sphereOfRadBetaDir (m := m)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have h1 : Measurable (fun p : (Fin (m + 2) → ℝ) × ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable (fun p : (Fin (m + 2) → ℝ) × ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      recombineSpikeDirichlet p.2.1 p.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_recombineSpikeDirichlet.comp measurable_snd)
  exact h1.mul h2.sqrt

private theorem map_recombineSpikeDirichlet_eq_dirichlet (m : ℕ) :
    ((betaMeasure (1 / 2) (1 / 2)).prod
        (dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ))))).map
      (fun q ↦ WithLp.toLp 2 (recombineSpikeDirichlet q.1 q.2)) =
      dirichletMeasure (fun _ : Fin (m + 2) ↦ (1 / 2 : ℝ)) := by
  let μhalf : Measure ℝ := gammaMeasure (1 / 2 : ℝ) 1
  let μone : Measure ℝ := gammaMeasure (1 : ℝ) 1
  let μtail : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μhalf
  have : IsProbabilityMeasure μhalf := isProbabilityMeasure_gammaMeasure (by norm_num) one_pos
  have : IsProbabilityMeasure μone := isProbabilityMeasure_gammaMeasure one_pos one_pos
  have : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have hmp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ μhalf) 0
  have hmp2 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μhalf) 0
  let e_split : (Fin (m + 2) → ℝ) ≃ᵐ (ℝ × ℝ) × (Fin m → ℝ) :=
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0))).trans
      MeasurableEquiv.prodAssoc.symm
  have hmp_split : MeasurePreserving e_split
      (Measure.pi fun _ : Fin (m + 2) ↦ μhalf) ((μhalf.prod μhalf).prod μtail) :=
    (measurePreserving_prodAssoc μhalf μhalf μtail).symm.comp
      (((MeasurePreserving.id μhalf).prod hmp2).comp hmp1)
  have hbeta_swap : (μhalf.prod μhalf).map (fun q : ℝ × ℝ ↦ (q.2 / (q.1 + q.2), q.1 + q.2)) =
      (betaMeasure (1 / 2) (1 / 2)).prod μone := by
    rw [← Measure.prod_swap (μ := μhalf) (ν := μhalf),
      Measure.map_map (by fun_prop) measurable_swap]
    have hfn : ((fun q : ℝ × ℝ ↦ (q.2 / (q.1 + q.2), q.1 + q.2)) ∘ Prod.swap) =
        fun q : ℝ × ℝ ↦ (q.1 / (q.1 + q.2), q.1 + q.2) := by
      funext q
      simp [add_comm]
    rw [hfn, map_div_add_prod_gammaMeasure (a := 1 / 2) (b := 1 / 2) (r := 1)
      (by norm_num) (by norm_num) one_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
  have hcons_mp : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm)
      (μone.prod μtail) (Measure.pi fun i : Fin (m + 1) ↦
        gammaMeasure (Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)) i) 1) := by
    have hfam : (fun i : Fin (m + 1) ↦
        gammaMeasure (Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)) i) 1) =
        Fin.cons (α := fun _ ↦ Measure ℝ) μone (fun _ : Fin m ↦ μhalf) := by
      funext i
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> rfl
    have hcons_prob : ∀ i : Fin (m + 1), IsProbabilityMeasure
        (Fin.cons (α := fun _ ↦ Measure ℝ) μone (fun _ : Fin m ↦ μhalf) i) := by
      intro i
      refine Fin.cases ?_ (fun _ ↦ ?_) i
      · rw [Fin.cons_zero]; infer_instance
      · rw [Fin.cons_succ]; infer_instance
    rw [hfam]
    exact (measurePreserving_piFinSuccAbove
      (Fin.cons (α := fun _ ↦ Measure ℝ) μone (fun _ : Fin m ↦ μhalf)) 0).symm
  have hcons_norm :
      (μone.prod μtail).map
        (dirichletNormalize ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm) =
        dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ))) := by
    rw [← Measure.map_map measurable_dirichletNormalize
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm.measurable,
      hcons_mp.map_eq, map_dirichletNormalize_pi_gammaMeasure (finCons_one_half_pos m) one_pos]
  let Φ₁ : (ℝ × ℝ) × (Fin m → ℝ) → (ℝ × ℝ) × (Fin m → ℝ) :=
    Prod.map (fun q : ℝ × ℝ ↦ (q.2 / (q.1 + q.2), q.1 + q.2)) id
  let Φ₂ : (ℝ × ℝ) × (Fin m → ℝ) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) :=
    (Prod.map id
      (dirichletNormalize ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm)) ∘
      MeasurableEquiv.prodAssoc
  have hΦ₁_meas : Measurable Φ₁ := by fun_prop
  have hΦ₂_meas : Measurable Φ₂ := by fun_prop
  have hlaw_Φ : ((Measure.pi fun _ : Fin (m + 2) ↦ μhalf).map (Φ₂ ∘ Φ₁ ∘ e_split)) =
      (betaMeasure (1 / 2) (1 / 2)).prod
        (dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)))) := by
    rw [← Measure.map_map hΦ₂_meas (hΦ₁_meas.comp hmp_split.measurable),
      ← Measure.map_map hΦ₁_meas hmp_split.measurable, hmp_split.map_eq,
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id, hbeta_swap,
      ← Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable,
      (measurePreserving_prodAssoc (betaMeasure (1 / 2) (1 / 2)) μone μtail).map_eq,
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hcons_norm]
  have htoLp_meas : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      WithLp.toLp 2 (recombineSpikeDirichlet q.1 q.2)) :=
    (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm.continuous.measurable.comp
      measurable_recombineSpikeDirichlet
  rw [← hlaw_Φ, Measure.map_map htoLp_meas (by fun_prop),
    ← map_dirichletNormalize_pi_gammaMeasure (ι := Fin (m + 2)) (fun _ ↦ by norm_num) one_pos]
  refine Measure.map_congr ?_
  filter_upwards [ae_pos_pi_gammaMeasure (fun _ : Fin (m + 2) ↦ (1 / 2 : ℝ)) (fun _ ↦ 1)]
    with x hx
  have h01_pos : 0 < x 0 + x 1 := add_pos (hx 0) (hx 1)
  have hsum_pos : 0 < ∑ i : Fin (m + 2), x i :=
    Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
  have hcons_sum :
      ∑ i : Fin (m + 1),
        Fin.cons (x 0 + x 1) (fun k : Fin m ↦ x k.succ.succ) i = ∑ i : Fin (m + 2), x i := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
    ring
  have hcons_eq :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
          (x 0 + x 1, fun k : Fin m ↦ x k.succ.succ) =
        Fin.cons (x 0 + x 1) (fun k : Fin m ↦ x k.succ.succ) :=
    MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons (x 0 + x 1) (fun k ↦ x k.succ.succ)
  have hsplit_eq : e_split x = ((x 0, x 1), fun k : Fin m ↦ x k.succ.succ) := by
    simp [e_split, MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  have hprod_eq (u v : ℝ) (w : Fin m → ℝ) :
      MeasurableEquiv.prodAssoc ((u, v), w) = (u, (v, w)) := rfl
  ext i
  simp only [Function.comp_apply, hsplit_eq, Φ₁, Φ₂, Prod.map_apply, id_eq,
    hprod_eq, hcons_eq, dirichletNormalize_apply]
  rcases i with ⟨_ | _ | k, hk⟩
  · have h0 : (⟨0, hk⟩ : Fin (m + 2)) = 0 := rfl
    rw [h0, recombineSpikeDirichlet_zero, dirichletNormalize_apply, hcons_sum, Fin.cons_zero]
    field_simp [h01_pos.ne', hsum_pos.ne']
    ring
  · have h1 : (⟨1, hk⟩ : Fin (m + 2)) = 1 := Fin.ext (Fin.val_one _).symm
    rw [h1, recombineSpikeDirichlet_one, dirichletNormalize_apply, hcons_sum, Fin.cons_zero]
    field_simp [h01_pos.ne', hsum_pos.ne']
  · rw [recombineSpikeDirichlet_add_two, dirichletNormalize_apply, hcons_sum]
    have hsucc : (⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩ : Fin (m + 1)) =
        Fin.succ ⟨k, by omega⟩ := Fin.ext rfl
    rw [hsucc, Fin.cons_succ]
    rfl

/-- Pushing `sphereRadFactor m` forward under `sphereOfRadBetaDir` gives the coordinate law of
`uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 2)))`. -/
theorem map_sphereOfRadBetaDir_eq_uniformSphereMeasure (m : ℕ) :
    (sphereRadFactor m).map sphereOfRadBetaDir =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 2)))).map (fun σ i ↦ σ.val i) := by
  let μS : Measure (Fin (m + 2) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  let μD : Measure (EuclideanSpace ℝ (Fin (m + 2))) :=
    dirichletMeasure (fun _ : Fin (m + 2) ↦ (1 / 2 : ℝ))
  have : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have : IsProbabilityMeasure
      (dirichletMeasure (Fin.cons (1 : ℝ) (fun _ : Fin m ↦ (1 / 2 : ℝ)))) :=
    isProbabilityMeasure_dirichletMeasure (finCons_one_half_pos m)
  have : IsProbabilityMeasure μD := isProbabilityMeasure_dirichletMeasure (fun _ ↦ by norm_num)
  have htoLp_meas : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      WithLp.toLp 2 (recombineSpikeDirichlet q.1 q.2)) :=
    (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm.continuous.measurable.comp
      measurable_recombineSpikeDirichlet
  have hsign_meas : Measurable (fun p : (Fin (m + 2) → ℝ) × EuclideanSpace ℝ (Fin (m + 2)) ↦
      fun i ↦ p.1 i * Real.sqrt (p.2 i)) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact ((measurable_pi_apply i).comp measurable_fst).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd).sqrt)
  have hcomp : sphereOfRadBetaDir =
      (fun p : (Fin (m + 2) → ℝ) × EuclideanSpace ℝ (Fin (m + 2)) ↦
        fun i ↦ p.1 i * Real.sqrt (p.2 i)) ∘
        Prod.map id (fun q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
          WithLp.toLp 2 (recombineSpikeDirichlet q.1 q.2)) := rfl
  rw [sphereRadFactor_def, hcomp, ← Measure.map_map hsign_meas (measurable_id.prodMap htoLp_meas),
    ← Measure.map_prod_map _ _ measurable_id htoLp_meas, Measure.map_id,
    map_recombineSpikeDirichlet_eq_dirichlet m, ← symmDirichletMeasure_def,
    symmDirichletMeasure_half_eq_map_uniformSphereMeasure]

/-- Transferring an integral over `uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 2)))` to an
integral over `sphereRadFactor m` via `sphereOfRadBetaDir`. -/
theorem integral_uniformSphereMeasure_eq_sphereRadFactor {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin (m + 2) → ℝ) → E} (hg : StronglyMeasurable g) :
    ∫ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
        g (fun i ↦ σ.val i) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 2))) =
      ∫ p, g (sphereOfRadBetaDir p) ∂sphereRadFactor m := by
  have hcoord : Measurable (fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
      fun i ↦ σ.val i) :=
    measurable_pi_iff.mpr fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp
        continuous_subtype_val.measurable
  rw [← integral_map_of_stronglyMeasurable hcoord hg,
    ← map_sphereOfRadBetaDir_eq_uniformSphereMeasure m,
    integral_map_of_stronglyMeasurable measurable_sphereOfRadBetaDir hg]

private theorem rescale_betaHalf_eq_withDensity {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (betaMeasure (1 / 2) (1 / 2)).map (fun u ↦ r₀ * u) =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (if x ∈ Set.Ioo 0 r₀ then
          (1 / beta (1 / 2) (1 / 2)) / Real.sqrt (x * (r₀ - x))
        else 0) := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun u ↦ r₀ * u
      invFun := fun x ↦ r₀⁻¹ * x
      left_inv := fun u ↦ by simp [hr₀.ne']
      right_inv := fun x ↦ by simp [hr₀.ne']
      measurable_toFun := show Measurable (fun u : ℝ ↦ r₀ * u) from by fun_prop
      measurable_invFun := show Measurable (fun x : ℝ ↦ r₀⁻¹ * x) from by fun_prop }
  have he_map : (betaMeasure (1 / 2) (1 / 2)).map (fun u ↦ r₀ * u) =
      (betaMeasure (1 / 2) (1 / 2)).map e := rfl
  have hvol : (volume : Measure ℝ).map e = ENNReal.ofReal r₀⁻¹ • volume := by
    have hv := Real.map_volume_mul_left hr₀.ne'
    rw [abs_of_pos (inv_pos.mpr hr₀)] at hv
    exact hv
  rw [he_map, betaMeasure_eq_withDensity_ofReal,
    MeasurableEquiv.map_withDensity e volume, hvol, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  have he_symm : e.symm x = r₀⁻¹ * x := rfl
  simp only [Pi.smul_apply, smul_eq_mul, he_symm]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr₀.le)]
  congr 1
  have hmem_iff : (0 < r₀⁻¹ * x ∧ r₀⁻¹ * x < 1) ↔ x ∈ Set.Ioo 0 r₀ := by
    rw [Set.mem_Ioo, inv_mul_eq_div, lt_div_iff₀ hr₀, zero_mul, div_lt_one hr₀]
  by_cases hx : x ∈ Set.Ioo 0 r₀
  · have hx' : 0 < r₀⁻¹ * x ∧ r₀⁻¹ * x < 1 := hmem_iff.mpr hx
    rw [ite_eq_left hx, betaPDFReal, ite_eq_left hx']
    have hx0 : 0 < x := hx.1
    have hxr : 0 < r₀ - x := sub_pos.mpr hx.2
    have hpow1 : (r₀⁻¹ * x) ^ ((1 / 2 : ℝ) - 1) = Real.sqrt r₀ / Real.sqrt x := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (inv_nonneg.mpr hr₀.le), Real.sqrt_inv,
        inv_mul_eq_div, inv_div]
    have hpow2 : (1 - r₀⁻¹ * x) ^ ((1 / 2 : ℝ) - 1) = Real.sqrt r₀ / Real.sqrt (r₀ - x) := by
      have hsub : 1 - r₀⁻¹ * x = (r₀ - x) / r₀ := by field_simp [hr₀.ne']
      rw [hsub, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_div hxr.le, inv_div]
    rw [hpow1, hpow2, Real.sqrt_mul hx0.le (r₀ - x)]
    have hsq : Real.sqrt r₀ * Real.sqrt r₀ = r₀ := Real.mul_self_sqrt hr₀.le
    calc
      r₀⁻¹ * (1 / beta (1 / 2) (1 / 2) * (Real.sqrt r₀ / Real.sqrt x) *
          (Real.sqrt r₀ / Real.sqrt (r₀ - x)))
          = r₀⁻¹ * (Real.sqrt r₀ * Real.sqrt r₀) *
              ((1 / beta (1 / 2) (1 / 2)) / (Real.sqrt x * Real.sqrt (r₀ - x))) := by ring
      _ = _ := by rw [hsq, inv_mul_cancel₀ hr₀.ne', one_mul]
  · have hx' : ¬(0 < r₀⁻¹ * x ∧ r₀⁻¹ * x < 1) := mt hmem_iff.mp hx
    rw [ite_eq_right hx, betaPDFReal, ite_eq_right hx', mul_zero]

/-- Tilting `Beta(1 / 2, 1 / 2)` by `u ↦ -a * r₀ * u` and rescaling by `u ↦ r₀ * u` (`0 < r₀`)
produces Lebesgue measure on `Set.Ioo 0 r₀` with normalized density proportional to
`exp (-a * x) / √(x * (r₀ - x))`. -/
theorem betaHalf_tilt_rescale_eq_withDensity {r₀ : ℝ} (hr₀ : 0 < r₀) (a : ℝ) :
    ((betaMeasure (1 / 2) (1 / 2)).tilted (fun u ↦ -a * r₀ * u)).map (fun u ↦ r₀ * u) =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (if x ∈ Set.Ioo 0 r₀ then
          (Real.exp (-a * x) / Real.sqrt (x * (r₀ - x))) /
            ∫ y in Set.Ioo 0 r₀, Real.exp (-a * y) / Real.sqrt (y * (r₀ - y))
        else 0) := by
  have : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have hpot : (fun u ↦ -a * r₀ * u) = (fun x ↦ -a * x) ∘ (fun u ↦ r₀ * u) := by
    funext u
    simp only [Function.comp_apply]
    ring
  let g₀ : ℝ → ℝ := fun x ↦
    if x ∈ Set.Ioo 0 r₀ then (1 / beta (1 / 2) (1 / 2)) / Real.sqrt (x * (r₀ - x)) else 0
  have hg₀_meas : Measurable g₀ :=
    Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
  have hg₀_nonneg : ∀ x, 0 ≤ g₀ x := fun x ↦ by
    dsimp only [g₀]
    split_ifs with hx
    · have hβ : 0 < beta (1 / 2) (1 / 2) := beta_pos (by norm_num) (by norm_num)
      positivity
    · exact le_rfl
  have hresc : (betaMeasure (1 / 2) (1 / 2)).map (fun u ↦ r₀ * u) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (g₀ x)) :=
    rescale_betaHalf_eq_withDensity hr₀
  rw [hpot, Measure.map_tilted _ (by fun_prop) (by fun_prop), hresc,
    tilted_withDensity hg₀_meas.ennreal_ofReal.aemeasurable (by fun_prop)]
  let μr : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (g₀ x)
  have hμr_prob : IsProbabilityMeasure μr := by
    change IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g₀ x))
    rw [← hresc]
    infer_instance
  have h_exp_int : Integrable (fun x ↦ Real.exp (-a * x)) μr := by
    have hbdd : ∀ᵐ x ∂μr, ‖Real.exp (-a * x)‖ ≤ Real.exp (|a| * r₀) := by
      have hae : ∀ᵐ x ∂μr, x ∈ Set.Ioo 0 r₀ := by
        change ∀ᵐ x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (g₀ x)), x ∈ Set.Ioo 0 r₀
        rw [← hresc]
        exact (ae_map_iff (measurable_const_mul r₀).aemeasurable
          (measurableSet_Ioo (a := (0 : ℝ)) (b := r₀))).2
          ((ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)).mono fun u hu ↦
            ⟨mul_pos hr₀ hu.1, by nlinarith [hr₀, hu.2]⟩)
      filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hle : -a * x ≤ |a| * r₀ := by
        calc -a * x ≤ |(-a * x)| := le_abs_self _
          _ = |a| * x := by rw [abs_mul, abs_neg, abs_of_pos hx.1]
          _ ≤ |a| * r₀ := mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg a)
      exact hle
    exact Integrable.of_bound
      ((measurable_exp.comp (measurable_const_mul (-a))).aestronglyMeasurable)
      (Real.exp (|a| * r₀)) hbdd
  have hZ_pos : 0 < ∫ y, Real.exp (-a * y) ∂μr := integral_exp_pos h_exp_int
  have hZ_eq : ∫ y, Real.exp (-a * y) ∂μr =
      (1 / beta (1 / 2) (1 / 2)) *
        ∫ y in Set.Ioo 0 r₀, Real.exp (-a * y) / Real.sqrt (y * (r₀ - y)) := by
    change ∫ y, Real.exp (-a * y) ∂volume.withDensity (fun x ↦ ENNReal.ofReal (g₀ x)) = _
    rw [integral_withDensity_ofReal hg₀_meas.aemeasurable (ae_of_all _ hg₀_nonneg)]
    have hfun : (fun y ↦ g₀ y • Real.exp (-a * y)) =
        (Set.Ioo 0 r₀).indicator (fun y ↦
          (1 / beta (1 / 2) (1 / 2)) * (Real.exp (-a * y) / Real.sqrt (y * (r₀ - y)))) := by
      funext y
      by_cases hy : y ∈ Set.Ioo 0 r₀
      · simp only [g₀, ite_eq_left hy, smul_eq_mul, Set.indicator_of_mem hy]
        ring
      · rw [Set.indicator_of_notMem hy]
        dsimp only [g₀]
        rw [ite_eq_right hy, zero_smul]
    rw [hfun, integral_indicator measurableSet_Ioo, integral_const_mul]
  have hβ0_pos : 0 < beta (1 / 2) (1 / 2) :=
    beta_pos (by norm_num) (by norm_num)
  have hβ_pos : 0 < (1 / beta (1 / 2) (1 / 2)) := one_div_pos.mpr hβ0_pos
  have hI_pos : 0 < ∫ y in Set.Ioo 0 r₀, Real.exp (-a * y) / Real.sqrt (y * (r₀ - y)) := by
    rw [hZ_eq] at hZ_pos
    exact pos_of_mul_pos_right hZ_pos hβ_pos.le
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_mul (hg₀_nonneg x)]
  congr 1
  change g₀ x * (Real.exp (-a * x) / ∫ y, Real.exp (-a * y) ∂μr) = _
  rw [hZ_eq]
  by_cases hx : x ∈ Set.Ioo 0 r₀
  · dsimp only [g₀]
    rw [ite_eq_left hx, ite_eq_left hx]
    field_simp [hβ0_pos.ne', hI_pos.ne']
  · dsimp only [g₀]
    rw [ite_eq_right hx, zero_mul, ite_eq_right hx]

end TwoSpikeFactorization

end Papers.arxiv_2511_18439
