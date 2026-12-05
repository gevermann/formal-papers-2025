module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, Gustavo Posta, and Imre Péter
   Tóth, "Spectral Gap for the Stochastic Exchange Model", arXiv:2504.13533 (v2),
   https://arxiv.org/abs/2504.13533, DOI: https://doi.org/10.1016/j.spa.2025.104769. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_13533.Simplex

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Binary exchange collisions, pair averaging, Kac generator, and Dirichlet form

This module constructs the dynamics of the stochastic exchange model on the `N`-particle energy
simplex `S_{N,E}` with respect to the uniform simplex measure `σ_{N,E}` under standard Lean
axioms: the uniform binary energy-repartition map `exchangeCollision` and its measure invariance,
the pair-exclusion σ-algebra `coordExcludePairSigma` and orthogonal conditional expectation
operator `pairAvgOp` together with its interval-integral representation, the pair jump-rate
multiplication operator `pairRateMulOp`, the Kac walk generator `kacGenerator`, and the Dirichlet
form `dirichletForm` with its exact energy-scaling identity.

## Main declarations

* `Papers.«arxiv-2504.13533».exchangeCollision`: uniform binary energy-repartition map.
* `Papers.«arxiv-2504.13533».map_exchangeCollision_uniformSimplexMeasure`: measure invariance of
  `σ_{N,E}` under randomized binary exchange collisions.
* `Papers.«arxiv-2504.13533».coordExcludePairSigma`: σ-algebra of coordinates outside `{i, j}`.
* `Papers.«arxiv-2504.13533».pairAvgOp`: conditional expectation operator `[f]^{(i,j)}`.
* `Papers.«arxiv-2504.13533».coeFn_pairAvgOp_eq_intervalIntegral`: uniform collision-average
  representation of `[f]^{(i,j)}`.
* `Papers.«arxiv-2504.13533».pairRateMulOp`: bounded multiplication by `(η i + η j) ^ γ`.
* `Papers.«arxiv-2504.13533».kacGenerator`: the Kac walk generator `L_{γ,N,E}`.
* `Papers.«arxiv-2504.13533».dirichletForm`: the Dirichlet form `E_{γ,N,E}`.
* `Papers.«arxiv-2504.13533».dirichletForm_scale`: energy-scaling identity (`\label{scaling}`).

## Source correspondence

From `arXiv:2504.13533v2` (`SESGv2.tex`, Section 1):
* Uniform binary collision and pair averaging `[f]^{(i,j)}` -> `exchangeCollision`,
  `map_exchangeCollision_uniformSimplexMeasure`, `pairAvgOp`,
  `coeFn_pairAvgOp_eq_intervalIntegral`.
* Kac generator `L_{γ,N,E}` and Dirichlet form `E_{γ,N,E}` -> `pairRateMulOp`, `kacGenerator`,
  `dirichletForm`, `dirichletForm_eq_sum_integral_bilin`, `dirichletForm_eq_sum_integral`.
* Scaling law `\label{scaling}` -> `pairAvgOp_scaleOp`, `dirichletForm_scale`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2504_13533

/-! ### Uniform binary exchange collisions -/

section ExchangeCollision

/-- Uniform binary energy-repartition map for particles `i` and `j` with fraction `α`:
assigns `α * (η i + η j)` to `i`, `(1 - α) * (η i + η j)` to `j`, and leaves other
coordinates unchanged. -/
def exchangeCollision {N : ℕ} (i j : Fin N) (α : ℝ) (η : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k ↦
    if k = i then α * (η i + η j) else if k = j then (1 - α) * (η i + η j) else η k

/-- Coordinate `i` after `exchangeCollision i j α` equals `α * (η i + η j)`. -/
@[simp]
theorem exchangeCollision_apply_self_left {N : ℕ} (i j : Fin N) (α : ℝ)
    (η : EuclideanSpace ℝ (Fin N)) : exchangeCollision i j α η i = α * (η i + η j) := by
  simp [exchangeCollision]

/-- Coordinate `j` after `exchangeCollision i j α` equals `(1 - α) * (η i + η j)` when `i ≠ j`. -/
@[simp]
theorem exchangeCollision_apply_self_right {N : ℕ} {i j : Fin N} (hij : i ≠ j) (α : ℝ)
    (η : EuclideanSpace ℝ (Fin N)) : exchangeCollision i j α η j = (1 - α) * (η i + η j) := by
  simp [exchangeCollision, hij.symm]

/-- Any coordinate outside `{i, j}` is unchanged by `exchangeCollision i j α`. -/
@[simp]
theorem exchangeCollision_apply_of_ne {N : ℕ} {i j k : Fin N} (hki : k ≠ i) (hkj : k ≠ j)
    (α : ℝ) (η : EuclideanSpace ℝ (Fin N)) : exchangeCollision i j α η k = η k := by
  simp [exchangeCollision, hki, hkj]

/-- `exchangeCollision` commutes with scalar multiplication of the energy configuration. -/
theorem exchangeCollision_smul {N : ℕ} (i j : Fin N) (α c : ℝ) (η : EuclideanSpace ℝ (Fin N)) :
    exchangeCollision i j α (c • η) = c • exchangeCollision i j α η := by
  ext k
  rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj <;>
    simp [exchangeCollision, *] <;> ring

/-- Joint continuity of `exchangeCollision i j` in `(α, η)`. -/
@[fun_prop]
theorem continuous_exchangeCollision {N : ℕ} (i j : Fin N) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ exchangeCollision i j p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  by_cases hki : k = i
  · simp only [hki, ↓reduceIte]
    exact continuous_fst.mul
      (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp continuous_snd).add
        ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp continuous_snd))
  · by_cases hkj : k = j
    · simp only [hki, ↓reduceIte]; simp only [hkj, ↓reduceIte]
      exact (continuous_const.sub continuous_fst).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp continuous_snd).add
          ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp continuous_snd))
    · simp only [hki, hkj, ↓reduceIte]
      exact (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).comp continuous_snd

/-- Joint measurability of `exchangeCollision i j` in `(α, η)`. -/
@[fun_prop]
theorem measurable_exchangeCollision {N : ℕ} (i j : Fin N) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ exchangeCollision i j p.1 p.2) :=
  (continuous_exchangeCollision i j).measurable

private noncomputable def rawExchange {N : ℕ} (i j : Fin N) (x : Fin N → ℝ) (α : ℝ) :
    Fin N → ℝ :=
  Function.update (Function.update x i (α * (x i + x j))) j ((1 - α) * (x i + x j))

private lemma measurable_rawExchange {N : ℕ} (i j : Fin N) :
    Measurable (fun p : (Fin N → ℝ) × ℝ ↦ rawExchange i j p.1 p.2) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simp only [rawExchange, Function.update_self]; fun_prop
  · by_cases hki : k = i
    · subst hki
      simp only [rawExchange, Function.update_of_ne hkj, Function.update_self]; fun_prop
    · simp only [rawExchange, Function.update_of_ne hkj, Function.update_of_ne hki]; fun_prop

private lemma sum_rawExchange {N : ℕ} {i j : Fin N} (hij : i ≠ j) (x : Fin N → ℝ) (α : ℝ) :
    ∑ k, rawExchange i j x α k = ∑ k, x k := by
  rw [← Finset.add_sum_erase Finset.univ (rawExchange i j x α) (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (rawExchange i j x α)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) x
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hi : rawExchange i j x α i = α * (x i + x j) := by
    simp [rawExchange, Function.update_of_ne hij]
  have hj : rawExchange i j x α j = (1 - α) * (x i + x j) := by simp [rawExchange]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, rawExchange i j x α k =
      ∑ k ∈ (Finset.univ.erase i).erase j, x k :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp [rawExchange, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
        (Finset.mem_erase.mp hk).1]
  rw [hi, hj, hrest]; ring

private lemma dirichletNormalize_rawExchange {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (x : Fin N → ℝ) (α : ℝ) :
    dirichletNormalize (rawExchange i j x α) =
      exchangeCollision i j α (dirichletNormalize x) := by
  ext k
  rw [dirichletNormalize_apply, sum_rawExchange hij]
  by_cases hki : k = i
  · simp only [rawExchange, hki, Function.update_of_ne hij, Function.update_self,
      exchangeCollision_apply_self_left, dirichletNormalize_apply]; ring
  · by_cases hkj : k = j
    · simp only [rawExchange, hkj, Function.update_self,
        exchangeCollision_apply_self_right hij, dirichletNormalize_apply]; ring
    · simp only [rawExchange, Function.update_of_ne hkj, Function.update_of_ne hki,
        exchangeCollision_apply_of_ne hki hkj, dirichletNormalize_apply]

private lemma map_rawExchange_pi_gamma {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    ((Measure.pi fun _ : Fin N ↦ gammaMeasure 1 1).prod (betaMeasure 1 1)).map
        (fun p ↦ rawExchange i j p.1 p.2) =
      Measure.pi fun _ : Fin N ↦ gammaMeasure 1 1 := by
  let γ : Measure ℝ := gammaMeasure 1 1
  have _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure one_pos one_pos
  have _ : IsProbabilityMeasure (betaMeasure 1 1) := isProbabilityMeasureBeta one_pos one_pos
  let μ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ γ
  let q : Fin N → Prop := fun k ↦ k = i ∨ k = j
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ) q
  let e2 : {k : Fin N // q k} ≃ Fin 2 :=
    { toFun := fun k ↦ if k.1 = i then 0 else 1
      invFun := ![⟨i, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩]
      left_inv := fun ⟨k, hk⟩ ↦ by
        dsimp only; split_ifs with hki
        · subst hki; rfl
        · have hkj : k = j := hk.resolve_left hki; subst hkj; rfl
      right_inv := fun k ↦ by fin_cases k <;> simp [hij.symm] }
  let pairEquiv : ({k : Fin N // q k} → ℝ) ≃ᵐ ℝ × ℝ :=
    { toFun := fun y ↦ (y ⟨i, Or.inl rfl⟩, y ⟨j, Or.inr rfl⟩)
      invFun := fun p k ↦ if k.1 = i then p.1 else p.2
      left_inv := fun y ↦ by
        funext ⟨k, hk⟩; dsimp only; split_ifs with hki
        · subst hki; rfl
        · have hkj : k = j := hk.resolve_left hki; subst hkj; rfl
      right_inv := fun ⟨_, _⟩ ↦ by simp [hij.symm]
      measurable_toFun := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      measurable_invFun := by
        change Measurable fun p : ℝ × ℝ ↦ fun k : {k : Fin N // q k} ↦
          if k.1 = i then p.1 else p.2
        refine measurable_pi_iff.mpr fun k ↦ ?_; split_ifs <;> fun_prop }
  let E : (Fin N → ℝ) ≃ᵐ (ℝ × ℝ) × ({k : Fin N // ¬q k} → ℝ) :=
    split.trans (MeasurableEquiv.prodCongr pairEquiv (MeasurableEquiv.refl _))
  let μRest := Measure.pi fun _ : {k : Fin N // ¬q k} ↦ γ
  have hpair_mp : MeasurePreserving pairEquiv
      (Measure.pi fun _ : {k : Fin N // q k} ↦ γ) (γ.prod γ) := by
    have hcomp : ⇑((MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) e2).trans
        MeasurableEquiv.finTwoArrow) = pairEquiv := by
      funext y
      have h0 : (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) e2) y 0 = y ⟨i, Or.inl rfl⟩ := by
        simpa [e2] using MeasurableEquiv.piCongrLeft_apply_apply
          (β := fun _ : Fin 2 ↦ ℝ) e2 y ⟨i, Or.inl rfl⟩
      have h1 : (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) e2) y 1 = y ⟨j, Or.inr rfl⟩ := by
        simpa [e2, hij.symm] using MeasurableEquiv.piCongrLeft_apply_apply
          (β := fun _ : Fin 2 ↦ ℝ) e2 y ⟨j, Or.inr rfl⟩
      exact Prod.ext h0 h1
    rw [← hcomp]
    exact (measurePreserving_finTwoArrow γ).comp
      (measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ γ) e2)
  have hE_mp : MeasurePreserving E μ ((γ.prod γ).prod μRest) :=
    (hpair_mp.prod (MeasurePreserving.id μRest)).comp (measurePreserving_piEquivPiSubtypeProd _ q)
  have hdiv_add :=
    map_div_add_prod_gammaMeasure (a := 1) (b := 1) (r := 1) one_pos one_pos one_pos
  have h12 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h12] at hdiv_add
  have hsum_gamma : (γ.prod γ).map (fun z : ℝ × ℝ ↦ z.1 + z.2) = gammaMeasure 2 1 := by
    have h := congrArg (Measure.map Prod.snd) hdiv_add
    rw [Measure.map_map measurable_snd (by fun_prop)] at h
    simpa [Function.comp_def, Measure.map_snd_prod, measure_univ, one_smul] using h
  have hbg : ((betaMeasure 1 1).prod (gammaMeasure 2 1)).map
      (fun z : ℝ × ℝ ↦ (z.1 * z.2, (1 - z.1) * z.2)) = γ.prod γ := by
    have h := congrArg (Measure.map (fun z : ℝ × ℝ ↦ (z.1 * z.2, (1 - z.1) * z.2))) hdiv_add
    rw [← h, Measure.map_map (by fun_prop) (by fun_prop)]
    refine (Measure.map_congr ?_).trans Measure.map_id
    have hpos : ∀ᵐ z ∂(γ.prod γ), 0 < z.1 ∧ 0 < z.2 := by
      change ∀ᵐ z ∂(γ.prod γ), z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
      filter_upwards [ae_pos_gammaMeasure (1 : ℝ) 1] with u hu
      filter_upwards [ae_pos_gammaMeasure (1 : ℝ) 1] with v hv
      exact ⟨hu, hv⟩
    filter_upwards [hpos] with ⟨u, v⟩ ⟨hu, hv⟩
    have huv : u + v ≠ 0 := (add_pos hu hv).ne'
    ext <;> simp only [Function.comp_apply, id_eq] <;> [field_simp; (field_simp; ring)]
  have hstep : (((γ.prod γ).prod μRest).prod (betaMeasure 1 1)).map
      (fun w : ((ℝ × ℝ) × ({k // ¬q k} → ℝ)) × ℝ ↦
        ((w.2 * (w.1.1.1 + w.1.1.2), (1 - w.2) * (w.1.1.1 + w.1.1.2)), w.1.2)) =
      (γ.prod γ).prod μRest := by
    let φ1 : ((ℝ × ℝ) × ({k // ¬q k} → ℝ)) × ℝ → (ℝ × ({k // ¬q k} → ℝ)) × ℝ :=
      Prod.map (Prod.map (fun z : ℝ × ℝ ↦ z.1 + z.2) id) id
    let φ2 : (ℝ × ({k // ¬q k} → ℝ)) × ℝ → ℝ × (ℝ × ({k // ¬q k} → ℝ)) := Prod.swap
    let φ3 : ℝ × (ℝ × ({k // ¬q k} → ℝ)) → (ℝ × ℝ) × ({k // ¬q k} → ℝ) :=
      (MeasurableEquiv.prodAssoc).symm
    let φ4 : (ℝ × ℝ) × ({k // ¬q k} → ℝ) → (ℝ × ℝ) × ({k // ¬q k} → ℝ) :=
      Prod.map (fun z : ℝ × ℝ ↦ (z.1 * z.2, (1 - z.1) * z.2)) id
    have hm1 : (((γ.prod γ).prod μRest).prod (betaMeasure 1 1)).map φ1 =
        ((gammaMeasure 2 1).prod μRest).prod (betaMeasure 1 1) := by
      rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
        ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id, hsum_gamma]
    have hm3 : ((betaMeasure 1 1).prod ((gammaMeasure 2 1).prod μRest)).map φ3 =
        ((betaMeasure 1 1).prod (gammaMeasure 2 1)).prod μRest :=
      (MeasureTheory.measurePreserving_prodAssoc (betaMeasure 1 1) (gammaMeasure 2 1)
        μRest).symm.map_eq
    have hc : φ4 ∘ φ3 ∘ φ2 ∘ φ1 =
        (fun w : ((ℝ × ℝ) × ({k // ¬q k} → ℝ)) × ℝ ↦
          ((w.2 * (w.1.1.1 + w.1.1.2), (1 - w.2) * (w.1.1.1 + w.1.1.2)), w.1.2)) := rfl
    rw [← hc, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), hm1, Measure.prod_swap, hm3,
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id, hbg]
  have hEprod : (μ.prod (betaMeasure 1 1)).map (Prod.map E id) =
      ((γ.prod γ).prod μRest).prod (betaMeasure 1 1) := by
    rw [← Measure.map_prod_map _ _ E.measurable measurable_id, Measure.map_id, hE_mp.map_eq]
  have hE_apply : ∀ y : Fin N → ℝ, E y = ((y i, y j), fun k : {k // ¬q k} ↦ y k.1) :=
    fun _ ↦ Prod.ext (Prod.ext rfl rfl) rfl
  have htotal : (μ.prod (betaMeasure 1 1)).map (fun p ↦ E.symm ((p.2 * (p.1 i + p.1 j),
      (1 - p.2) * (p.1 i + p.1 j)), fun k ↦ p.1 k.1)) = μ := by
    have hc1 : (fun w : ((ℝ × ℝ) × ({k // ¬q k} → ℝ)) × ℝ ↦
        ((w.2 * (w.1.1.1 + w.1.1.2), (1 - w.2) * (w.1.1.1 + w.1.1.2)), w.1.2)) ∘ Prod.map E id =
        (fun p : (Fin N → ℝ) × ℝ ↦
          ((p.2 * (p.1 i + p.1 j), (1 - p.2) * (p.1 i + p.1 j)), fun k ↦ p.1 k.1)) := by
      funext ⟨x, α⟩; simp only [Function.comp_apply, Prod.map_apply, id_eq, hE_apply]
    have hc2 : (fun p : (Fin N → ℝ) × ℝ ↦ E.symm ((p.2 * (p.1 i + p.1 j),
        (1 - p.2) * (p.1 i + p.1 j)), fun k ↦ p.1 k.1)) =
        ⇑E.symm ∘ (fun p : (Fin N → ℝ) × ℝ ↦
          ((p.2 * (p.1 i + p.1 j), (1 - p.2) * (p.1 i + p.1 j)), fun k ↦ p.1 k.1)) := rfl
    rw [hc2, ← Measure.map_map E.symm.measurable (by fun_prop), ← hc1,
      ← Measure.map_map (by fun_prop) (E.measurable.prodMap measurable_id), hEprod, hstep,
      ← hE_mp.map_eq, Measure.map_map E.symm.measurable E.measurable]; simp
  convert htotal using 2
  funext ⟨x, α⟩
  apply E.injective
  rw [MeasurableEquiv.apply_symm_apply, hE_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun ⟨k, hk⟩ ↦ ?_)
  · simp [rawExchange, Function.update_of_ne hij]
  · simp [rawExchange]
  · have hki : k ≠ i := fun h ↦ hk (Or.inl h)
    have hkj : k ≠ j := fun h ↦ hk (Or.inr h)
    simp [rawExchange, hki, hkj]

/-- Randomized binary collision with `α ~ betaMeasure 1 1` (uniform on `[0, 1]`) preserves the
uniform simplex measure `uniformSimplexMeasure N E`. -/
theorem map_exchangeCollision_uniformSimplexMeasure {N : ℕ} {E : ℝ} {i j : Fin N} (hij : i ≠ j) :
    ((uniformSimplexMeasure N E).prod (betaMeasure 1 1)).map
        (fun p ↦ exchangeCollision i j p.2 p.1) =
      uniformSimplexMeasure N E := by
  have _ : IsProbabilityMeasure (betaMeasure 1 1) := isProbabilityMeasureBeta one_pos one_pos
  have hmeas_ex : Measurable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      exchangeCollision i j p.2 p.1) :=
    (measurable_exchangeCollision i j).comp measurable_swap
  have hdir : ((dirichletMeasure (fun _ : Fin N ↦ (1 : ℝ))).prod (betaMeasure 1 1)).map
      (fun p ↦ exchangeCollision i j p.2 p.1) =
      dirichletMeasure (fun _ : Fin N ↦ (1 : ℝ)) := by
    have _ : Nonempty (Fin N) := ⟨i⟩
    have h1 := congrArg (Measure.map dirichletNormalize) (map_rawExchange_pi_gamma hij)
    rw [Measure.map_map measurable_dirichletNormalize (measurable_rawExchange i j),
      ← dirichletMeasure_of_pos (fun _ : Fin N ↦ one_pos)] at h1
    have hcomp : dirichletNormalize ∘ (fun p : (Fin N → ℝ) × ℝ ↦ rawExchange i j p.1 p.2) =
        (fun p ↦ exchangeCollision i j p.2 p.1) ∘ Prod.map dirichletNormalize id := by
      funext ⟨x, α⟩; exact dirichletNormalize_rawExchange hij x α
    rw [hcomp, ← Measure.map_map hmeas_ex (measurable_dirichletNormalize.prodMap measurable_id),
      ← Measure.map_prod_map _ _ measurable_dirichletNormalize measurable_id,
      Measure.map_id, ← dirichletMeasure_of_pos (fun _ : Fin N ↦ one_pos)] at h1
    exact h1
  have hs : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ exchangeCollision i j p.2 p.1) ∘
      Prod.map (fun x : EuclideanSpace ℝ (Fin N) ↦ ((N : ℝ) * E) • x) id =
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ((N : ℝ) * E) • x) ∘
        (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ exchangeCollision i j p.2 p.1) := by
    funext ⟨x, α⟩; exact exchangeCollision_smul i j α ((N : ℝ) * E) x
  rw [uniformSimplexMeasure_def, ← Measure.map_id (μ := betaMeasure 1 1),
    Measure.map_prod_map _ _ (continuous_const_smul _).measurable measurable_id,
    Measure.map_map hmeas_ex ((continuous_const_smul _).measurable.prodMap measurable_id),
    hs, ← Measure.map_map (continuous_const_smul _).measurable hmeas_ex, hdir]

end ExchangeCollision

/-! ### Pair-exclusion σ-algebra and pair-averaging operator -/

section PairAvg

/-- The σ-algebra generated by all particle energies except `i` and `j`. -/
@[instance_reducible]
def coordExcludePairSigma (N : ℕ) (i j : Fin N) : MeasurableSpace (EuclideanSpace ℝ (Fin N)) :=
  MeasurableSpace.comap (fun η (k : {k : Fin N // k ≠ i ∧ k ≠ j}) ↦ η k.1) inferInstance

/-- `coordExcludePairSigma N i j` is a sub-σ-algebra of the Borel σ-algebra on
`EuclideanSpace ℝ (Fin N)`. -/
theorem coordExcludePairSigma_le (N : ℕ) (i j : Fin N) :
    coordExcludePairSigma N i j ≤
      (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin N))) :=
  Measurable.comap_le <| measurable_pi_iff.mpr fun k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k.1).measurable

/-- The pair-averaging operator `[f]^{(i,j)}` on `EnergySpace N E`, defined as orthogonal
projection onto `coordExcludePairSigma N i j`-measurable `L²` functions. -/
def pairAvgOp (N : ℕ) (E : ℝ) (i j : Fin N) : EnergySpace N E →L[ℝ] EnergySpace N E :=
  (lpMeas ℝ ℝ (coordExcludePairSigma N i j) 2 (uniformSimplexMeasure N E)).subtypeL.comp
    (condExpL2 ℝ ℝ (coordExcludePairSigma_le N i j))

/-- `pairAvgOp N E i j f` agrees a.e. with conditional expectation given
`coordExcludePairSigma N i j`. -/
theorem coeFn_pairAvgOp_ae_eq_condExp (N : ℕ) (E : ℝ) (i j : Fin N) (f : EnergySpace N E) :
    (pairAvgOp N E i j f : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[uniformSimplexMeasure N E]
      (uniformSimplexMeasure N E)[(f : EuclideanSpace ℝ (Fin N) → ℝ) |
        coordExcludePairSigma N i j] := by
  have h := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) (coordExcludePairSigma_le N i j)
  simpa [pairAvgOp, Lp.toLp_coeFn] using h

/-- `pairAvgOp N E i j` fixes any `coordExcludePairSigma N i j`-a.e.-strongly-measurable `L²`
function. -/
theorem pairAvgOp_eq_self_of_aestronglyMeasurable (N : ℕ) (E : ℝ) (i j : Fin N)
    {f : EnergySpace N E}
    (hf : AEStronglyMeasurable[coordExcludePairSigma N i j]
      (f : EuclideanSpace ℝ (Fin N) → ℝ) (uniformSimplexMeasure N E)) :
    pairAvgOp N E i j f = f := by
  ext1
  exact (coeFn_pairAvgOp_ae_eq_condExp N E i j f).trans
    (condExp_of_aestronglyMeasurable' (coordExcludePairSigma_le N i j) hf
      ((Lp.memLp f).integrable one_le_two))

/-- `pairAvgOp N E i j` is symmetric. -/
theorem pairAvgOp_symm (N : ℕ) (E : ℝ) (i j : Fin N) (f g : EnergySpace N E) :
    ⟪pairAvgOp N E i j f, g⟫_ℝ = ⟪f, pairAvgOp N E i j g⟫_ℝ := by
  simpa only [pairAvgOp, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype] using
    (inner_condExpL2_left_eq_right (E := ℝ) (𝕜 := ℝ) (coordExcludePairSigma_le N i j)
      (f := f) (g := g))

/-- `pairAvgOp N E i j` is symmetric as a linear map. -/
theorem pairAvgOp_isSymmetric (N : ℕ) (E : ℝ) (i j : Fin N) :
    (pairAvgOp N E i j).toLinearMap.IsSymmetric :=
  pairAvgOp_symm N E i j

/-- `pairAvgOp N E i j` is idempotent. -/
theorem pairAvgOp_idem (N : ℕ) (E : ℝ) (i j : Fin N) (f : EnergySpace N E) :
    pairAvgOp N E i j (pairAvgOp N E i j f) = pairAvgOp N E i j f :=
  pairAvgOp_eq_self_of_aestronglyMeasurable N E i j
    (aestronglyMeasurable_condExpL2 (coordExcludePairSigma_le N i j) f)

/-- `pairAvgOp N E i j` fixes the constant `1` function. -/
@[simp]
theorem pairAvgOp_constOne (N : ℕ) (E : ℝ) (i j : Fin N) :
    pairAvgOp N E i j (constOne N E) = constOne N E :=
  pairAvgOp_eq_self_of_aestronglyMeasurable N E i j
    ⟨fun _ ↦ 1, @stronglyMeasurable_const _ _ (coordExcludePairSigma N i j) _ _,
      coeFn_constOne N E⟩

/-- Bilinear projection identity for `pairAvgOp`:
`⟪f, g - pairAvgOp N E i j g⟫_ℝ = ⟪f - pairAvgOp N E i j f, g - pairAvgOp N E i j g⟫_ℝ`. -/
theorem inner_sub_pairAvgOp_eq (N : ℕ) (E : ℝ) (i j : Fin N) (f g : EnergySpace N E) :
    ⟪f, g - pairAvgOp N E i j g⟫_ℝ =
      ⟪f - pairAvgOp N E i j f, g - pairAvgOp N E i j g⟫_ℝ := by
  have horth : ⟪pairAvgOp N E i j f, g - pairAvgOp N E i j g⟫_ℝ = 0 := by
    rw [inner_sub_right, pairAvgOp_symm N E i j f (pairAvgOp N E i j g), pairAvgOp_idem,
      ← pairAvgOp_symm, sub_self]
  calc
    ⟪f, g - pairAvgOp N E i j g⟫_ℝ
      = ⟪(f - pairAvgOp N E i j f) + pairAvgOp N E i j f, g - pairAvgOp N E i j g⟫_ℝ := by simp
    _ = ⟪f - pairAvgOp N E i j f, g - pairAvgOp N E i j g⟫_ℝ := by
        rw [inner_add_left, horth, add_zero]

/-- Orthogonality of the fluctuation `f - [f]^{(i,j)}` and `[f]^{(i,j)}` gives
`⟪f, f - pairAvgOp N E i j f⟫_ℝ = ‖f - pairAvgOp N E i j f‖ ^ 2`. -/
theorem inner_pairAvgOp_sub_self (N : ℕ) (E : ℝ) (i j : Fin N) (f : EnergySpace N E) :
    ⟪f, f - pairAvgOp N E i j f⟫_ℝ = ‖f - pairAvgOp N E i j f‖ ^ 2 := by
  rw [inner_sub_pairAvgOp_eq, real_inner_self_eq_norm_sq]

private lemma coordExcludePairSigma_fin_two {i j : Fin 2} (hij : i ≠ j) :
    coordExcludePairSigma 2 i j = ⊥ := by
  have hempty : IsEmpty {k : Fin 2 // k ≠ i ∧ k ≠ j} :=
    ⟨fun ⟨k, hki, hkj⟩ ↦ by fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all⟩
  have hsub : Subsingleton ({k : Fin 2 // k ≠ i ∧ k ≠ j} → ℝ) := inferInstance
  ext s
  constructor
  · rintro ⟨t, -, rfl⟩
    by_cases ht : ∃ x : {k : Fin 2 // k ≠ i ∧ k ≠ j} → ℝ, x ∈ t
    · obtain ⟨x, hx⟩ := ht
      have huniv : ((fun (η : EuclideanSpace ℝ (Fin 2))
          (k : {k : Fin 2 // k ≠ i ∧ k ≠ j}) ↦ η k.1) ⁻¹' t) = Set.univ := by
        ext η
        simp [Subsingleton.elim (fun k : {k : Fin 2 // k ≠ i ∧ k ≠ j} ↦ η k.1) x, hx]
      rw [huniv]; exact @MeasurableSet.univ _ ⊥
    · have hemptyset : ((fun (η : EuclideanSpace ℝ (Fin 2))
          (k : {k : Fin 2 // k ≠ i ∧ k ≠ j}) ↦ η k.1) ⁻¹' t) = ∅ := by
        ext η; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact fun hmem ↦ ht ⟨_, hmem⟩
      rw [hemptyset]; exact @MeasurableSet.empty _ ⊥
  · intro hs
    rcases (@MeasurableSpace.measurableSet_bot_iff _ s).mp hs with rfl | rfl
    · exact ⟨∅, MeasurableSet.empty, rfl⟩
    · exact ⟨Set.univ, MeasurableSet.univ, rfl⟩

/-- On two particles (`N = 2`), `pairAvgOp 2 E i j` projects onto constants:
`pairAvgOp 2 E i j f = ⟪f, constOne 2 E⟫_ℝ • constOne 2 E`. -/
theorem pairAvgOp_fin_two (E : ℝ) {i j : Fin 2} (hij : i ≠ j) (f : EnergySpace 2 E) :
    pairAvgOp 2 E i j f = ⟪f, constOne 2 E⟫_ℝ • constOne 2 E := by
  have _ : IsProbabilityMeasure (uniformSimplexMeasure 2 E) :=
    isProbabilityMeasure_uniformSimplexMeasure (by omega) E
  have hbot : coordExcludePairSigma 2 i j = ⊥ := coordExcludePairSigma_fin_two hij
  have hbot_eq :
      (uniformSimplexMeasure 2 E)[(f : EuclideanSpace ℝ (Fin 2) → ℝ) |
        coordExcludePairSigma 2 i j] =
      fun _ ↦ ∫ η, f η ∂uniformSimplexMeasure 2 E := by
    rw [hbot, condExp_bot]
  ext1
  refine (coeFn_pairAvgOp_ae_eq_condExp 2 E i j f).trans ?_
  filter_upwards [coeFn_constOne 2 E,
    Lp.coeFn_smul ⟪f, constOne 2 E⟫_ℝ (constOne 2 E)] with η h1 hsm
  rw [congrFun hbot_eq η, ← inner_constOne_eq_integral E f, hsm, Pi.smul_apply, smul_eq_mul, h1,
    mul_one]

private noncomputable def pairRecon {N : ℕ} (E : ℝ) (i j : Fin N)
    (z : {k : Fin N // k ≠ i ∧ k ≠ j} → ℝ) (α : ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k ↦
    if hk1 : k = i then α * ((N : ℝ) * E - ∑ l, z l)
    else if hk2 : k = j then (1 - α) * ((N : ℝ) * E - ∑ l, z l)
    else z ⟨k, hk1, hk2⟩

private lemma continuous_pairRecon {N : ℕ} (E : ℝ) (i j : Fin N) :
    Continuous (fun p : ({k : Fin N // k ≠ i ∧ k ≠ j} → ℝ) × ℝ ↦
      pairRecon E i j p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  by_cases hk1 : k = i
  · simp only [hk1, ↓reduceDIte]
    exact continuous_snd.mul (continuous_const.sub
      (continuous_finsetSum _ fun l _ ↦ (continuous_apply l).comp continuous_fst))
  · by_cases hk2 : k = j
    · simp only [hk1, ↓reduceDIte]; simp only [hk2, ↓reduceDIte]
      exact (continuous_const.sub continuous_snd).mul (continuous_const.sub
        (continuous_finsetSum _ fun l _ ↦ (continuous_apply l).comp continuous_fst))
    · simp only [hk1, hk2, ↓reduceDIte]
      exact (continuous_apply _).comp continuous_fst

private lemma sum_excludePair_add_pair {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (η : EuclideanSpace ℝ (Fin N)) :
    η i + η j + ∑ k : {k : Fin N // k ≠ i ∧ k ≠ j}, η k.1 = ∑ k, η k := by
  classical
  have hsplit := (Fintype.sum_subtype_add_sum_subtype (fun k ↦ k = i ∨ k = j) fun k ↦ η k).symm
  let e1 : Bool ≃ {k : Fin N // k = i ∨ k = j} :=
    { toFun := fun b ↦ if b then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
      invFun := fun k ↦ decide (k.1 = i)
      left_inv := fun b ↦ by cases b <;> simp [hij.symm]
      right_inv := fun ⟨k, hk⟩ ↦ by
        by_cases hki : k = i
        · subst hki; simp
        · have hkj : k = j := hk.resolve_left hki; subst hkj; simp [hki] }
  have h1 : ∑ k : {k : Fin N // k = i ∨ k = j}, η k.1 = η i + η j := by
    rw [← e1.sum_comp, Fintype.sum_bool]; simp [e1]
  let e2 : {k : Fin N // ¬(k = i ∨ k = j)} ≃ {k : Fin N // k ≠ i ∧ k ≠ j} :=
    { toFun := fun k ↦ ⟨k.1, not_or.mp k.2⟩
      invFun := fun k ↦ ⟨k.1, not_or.mpr k.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h2 : ∑ k : {k : Fin N // ¬(k = i ∨ k = j)}, η k.1 =
      ∑ k : {k : Fin N // k ≠ i ∧ k ≠ j}, η k.1 :=
    Fintype.sum_equiv e2 _ _ (fun _ ↦ rfl)
  rw [hsplit, h1, h2]

private lemma pairRecon_eq_exchangeCollision {N : ℕ} (hN : 1 ≤ N) {E : ℝ} {i j : Fin N}
    (hij : i ≠ j) {η : EuclideanSpace ℝ (Fin N)} (hη : η ∈ energySimplex N E) (α : ℝ) :
    pairRecon E i j (fun k ↦ η k.1) α = exchangeCollision i j α η := by
  have htotal : (N : ℝ) * E - ∑ k : {k : Fin N // k ≠ i ∧ k ≠ j}, η k.1 = η i + η j := by
    have h1 := sum_of_mem_energySimplex hN hη
    have h2 := sum_excludePair_add_pair hij η
    linarith
  ext k
  by_cases hk1 : k = i
  · simp [pairRecon, exchangeCollision, hk1, htotal]
  · by_cases hk2 : k = j
    · simp [pairRecon, exchangeCollision, hk2, htotal]
    · simp [pairRecon, exchangeCollision, hk1, hk2]

/-- The pair-averaging conditional expectation `[f]^{(i,j)}` equals the uniform binary
collision average `η ↦ ∫ α in (0 : ℝ)..1, f (exchangeCollision i j α η)` almost everywhere. -/
theorem coeFn_pairAvgOp_eq_intervalIntegral {N : ℕ} (hN : 2 ≤ N) {E : ℝ} (hE : 0 < E)
    {i j : Fin N} (hij : i ≠ j) (f : EnergySpace N E) :
    (pairAvgOp N E i j f : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[uniformSimplexMeasure N E]
      fun η ↦ ∫ α in (0 : ℝ)..1, (f : EuclideanSpace ℝ (Fin N) → ℝ)
        (exchangeCollision i j α η) := by
  let μ := uniformSimplexMeasure N E
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSimplexMeasure (by omega) E
  have _ : IsProbabilityMeasure (betaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasureBeta one_pos one_pos
  let g : EuclideanSpace ℝ (Fin N) → ℝ := f
  let excl : EuclideanSpace ℝ (Fin N) → ({k : Fin N // k ≠ i ∧ k ≠ j} → ℝ) := fun η k ↦ η k.1
  let G : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun η ↦ ∫ α in (0 : ℝ)..1, g (exchangeCollision i j α η)
  have hbeta_eq : betaMeasure (1 : ℝ) 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    rw [betaMeasure_one_one, uniformMeasure_eq_smul]; norm_num
  have hG_beta : ∀ η, G η = ∫ α, g (exchangeCollision i j α η) ∂betaMeasure 1 1 := fun η ↦ by
    dsimp only [G]; rw [intervalIntegral.integral_of_le zero_le_one, hbeta_eq]
  let Φ : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) :=
    fun p ↦ exchangeCollision i j p.2 p.1
  have hΦ_meas : Measurable Φ := (measurable_exchangeCollision i j).comp measurable_swap
  have hmp_Φ : MeasurePreserving Φ (μ.prod (betaMeasure 1 1)) μ :=
    ⟨hΦ_meas, map_exchangeCollision_uniformSimplexMeasure hij⟩
  have hg_int : Integrable g μ := (Lp.memLp f).integrable one_le_two
  have hG_int : Integrable G μ :=
    (hmp_Φ.integrable_comp_of_integrable hg_int).integral_prod_left.congr
      (Filter.Eventually.of_forall fun η ↦ (hG_beta η).symm)
  have hG_meas : AEStronglyMeasurable[coordExcludePairSigma N i j] G μ := by
    let H : ({k : Fin N // k ≠ i ∧ k ≠ j} → ℝ) → ℝ :=
      fun z ↦ ∫ α, g (pairRecon E i j z α) ∂betaMeasure 1 1
    have hH_sm : StronglyMeasurable H :=
      ((Lp.stronglyMeasurable f).comp_measurable
        (continuous_pairRecon E i j).measurable).integral_prod_right'
    refine ⟨H ∘ excl, hH_sm.comp_measurable (measurable_iff_comap_le.mpr le_rfl), ?_⟩
    filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega) hE] with η hη
    rw [Function.comp_apply, hG_beta]
    refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
    dsimp only [excl]; rw [pairRecon_eq_exchangeCollision (by omega) hij hη α]
  have hset : ∀ s : Set (EuclideanSpace ℝ (Fin N)),
      MeasurableSet[coordExcludePairSigma N i j] s → μ s < ∞ →
        ∫ η in s, G η ∂μ = ∫ η in s, g η ∂μ := by
    intro s hs _; obtain ⟨t, ht, rfl⟩ := hs
    have hsm : MeasurableSet (excl ⁻¹' t) := coordExcludePairSigma_le N i j _ ⟨t, ht, rfl⟩
    have hexcl_col : ∀ η α, excl (Φ (η, α)) = excl η := fun η α ↦ by
      funext ⟨k, hki, hkj⟩; simp [excl, Φ, exchangeCollision_apply_of_ne hki hkj]
    have h_ind_eq : ∀ η α, (excl ⁻¹' t).indicator g (Φ (η, α)) =
        (excl ⁻¹' t).indicator (fun _ ↦ g (Φ (η, α))) η := fun η α ↦ by
      by_cases hη : excl η ∈ t
      · simp [Set.indicator_of_mem, Set.mem_preimage, hη, hexcl_col]
      · simp [Set.indicator_of_notMem, Set.mem_preimage, hη, hexcl_col]
    rw [← integral_indicator hsm, ← integral_indicator hsm]
    have hind_int : Integrable ((excl ⁻¹' t).indicator g ∘ Φ) (μ.prod (betaMeasure 1 1)) :=
      hmp_Φ.integrable_comp_of_integrable (hg_int.indicator hsm)
    calc ∫ η, (excl ⁻¹' t).indicator G η ∂μ
        = ∫ η, ∫ α, (excl ⁻¹' t).indicator g (Φ (η, α)) ∂betaMeasure 1 1 ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
          by_cases hη : η ∈ excl ⁻¹' t
          · simp only [Set.indicator_of_mem hη, hG_beta]
            exact integral_congr_ae (Filter.Eventually.of_forall fun α ↦ by
              dsimp only; rw [h_ind_eq, Set.indicator_of_mem hη])
          · simp only [Set.indicator_of_notMem hη]
            have h0 : ∀ α, (excl ⁻¹' t).indicator g (Φ (η, α)) = 0 := fun α ↦ by
              rw [h_ind_eq, Set.indicator_of_notMem hη]
            simp_rw [h0, integral_zero]
      _ = ∫ p, (excl ⁻¹' t).indicator g (Φ p) ∂(μ.prod (betaMeasure 1 1)) :=
          (integral_prod _ hind_int).symm
      _ = ∫ η, (excl ⁻¹' t).indicator g η ∂((μ.prod (betaMeasure 1 1)).map Φ) :=
          (integral_map hΦ_meas.aemeasurable
            (hmp_Φ.map_eq.symm ▸ (hg_int.indicator hsm).aestronglyMeasurable)).symm
      _ = ∫ η, (excl ⁻¹' t).indicator g η ∂μ := by rw [hmp_Φ.map_eq]
  exact (coeFn_pairAvgOp_ae_eq_condExp N E i j f).trans
    (ae_eq_condExp_of_forall_setIntegral_eq (coordExcludePairSigma_le N i j) hg_int
      (fun s _ _ ↦ hG_int.integrableOn) hset hG_meas).symm

/-- `scaleOp` commutes with `pairAvgOp`. -/
theorem pairAvgOp_scaleOp (N : ℕ) {E E' : ℝ} (hN : 2 ≤ N) (hE : 0 < E) (hE' : 0 < E')
    {i j : Fin N} (hij : i ≠ j) (f : EnergySpace N E') :
    pairAvgOp N E i j (scaleOp N hE f) =
      scaleOp N hE (pairAvgOp N E' i j f) := by
  let μ := uniformSimplexMeasure N E
  have _ := isProbabilityMeasureBeta one_pos one_pos
  have hmp_s := measurePreserving_scale N (E' := E') hE
  have hmp_Φ : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      exchangeCollision i j p.2 p.1) (μ.prod (betaMeasure 1 1)) μ :=
    ⟨(measurable_exchangeCollision i j).comp measurable_swap,
      map_exchangeCollision_uniformSimplexMeasure hij⟩
  have hbeta_eq : betaMeasure (1 : ℝ) 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    rw [betaMeasure_one_one, uniformMeasure_eq_smul]; norm_num
  have hae_scale_ae : ∀ᵐ η ∂μ, ∀ᵐ α ∂betaMeasure 1 1,
      (scaleOp N hE f) (exchangeCollision i j α η) =
        f ((E' / E) • exchangeCollision i j α η) :=
    Measure.ae_ae_of_ae_prod
      (hmp_Φ.quasiMeasurePreserving.ae (coeFn_scaleOp N hE f))
  have hae_avg' : ∀ᵐ η ∂μ,
      (pairAvgOp N E' i j f) ((E' / E) • η) =
        ∫ α in (0 : ℝ)..1, (f : _ → ℝ) (exchangeCollision i j α ((E' / E) • η)) :=
    hmp_s.quasiMeasurePreserving.ae (coeFn_pairAvgOp_eq_intervalIntegral hN hE' hij f)
  ext1; refine (coeFn_pairAvgOp_eq_intervalIntegral hN hE hij _).trans ?_
  refine Filter.EventuallyEq.trans ?_
    (coeFn_scaleOp N hE (pairAvgOp N E' i j f)).symm
  filter_upwards [hae_scale_ae, hae_avg'] with η h1 h2
  rw [h2, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← hbeta_eq]
  refine integral_congr_ae (h1.mono fun α hα ↦ ?_); dsimp only; rw [hα, exchangeCollision_smul]

end PairAvg

/-! ### Pair rate multiplication, Kac generator, and Dirichlet form -/

section GeneratorAndDirichletForm

/-- Essential upper bound `(2 * N * E) ^ γ` for the pair rate weight `(η i + η j) ^ γ`. -/
theorem ae_abs_pairSum_rpow_le {γ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hγ : 0 ≤ γ) {E : ℝ}
    (hE : 0 < E) (i j : Fin N) :
    ∀ᵐ η ∂uniformSimplexMeasure N E, |(η i + η j) ^ γ| ≤ (2 * (N : ℝ) * E) ^ γ := by
  filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure hN hE] with η hη
  have hη' := mem_energySimplex_iff.mp hη
  have h0 : 0 ≤ η i + η j := add_nonneg (hη'.1 i) (hη'.1 j)
  have hle : η i + η j ≤ 2 * (N : ℝ) * E := by
    have hi := coord_le_of_mem_energySimplex hη i
    have hj := coord_le_of_mem_energySimplex hη j
    linarith
  rw [abs_of_nonneg (Real.rpow_nonneg h0 γ)]; exact Real.rpow_le_rpow h0 hle hγ

/-- Multiplication by the pair jump rate weight `(η i + η j) ^ γ` on `EnergySpace N E`. -/
def pairRateMulOp (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (i j : Fin N) : EnergySpace N E →L[ℝ] EnergySpace N E :=
  mulBoundedOp (uniformSimplexMeasure N E) (fun η ↦ (η i + η j) ^ γ)
    ((2 * (N : ℝ) * E) ^ γ) (Real.rpow_nonneg (by positivity) γ)
    (by fun_prop) (ae_abs_pairSum_rpow_le hN hγ hE i j)

/-- Pointwise a.e. action of `pairRateMulOp`. -/
theorem coeFn_pairRateMulOp (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (i j : Fin N) (f : EnergySpace N E) :
    (pairRateMulOp γ N E hN hγ hE i j f : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[uniformSimplexMeasure N E] fun η ↦ (η i + η j) ^ γ * f η :=
  coeFn_mulBoundedOp _ _ _ _ _ _ f

/-- `pairRateMulOp` is symmetric on `EnergySpace N E`. -/
theorem pairRateMulOp_isSymmetric (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (i j : Fin N) : (pairRateMulOp γ N E hN hγ hE i j).toLinearMap.IsSymmetric :=
  mulBoundedOp_isSymmetric _ _ _ _ _ _

/-- For `i ≠ j`, `pairRateMulOp` commutes with `pairAvgOp N E i j`, because
`η i + η j = N * E - ∑ k ∉ {i, j}, η k` is a.e. `coordExcludePairSigma N i j`-measurable. -/
theorem pairRateMulOp_comm_pairAvgOp (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 1 ≤ N) (hγ : 0 ≤ γ)
    (hE : 0 < E) {i j : Fin N} (hij : i ≠ j) :
    (pairRateMulOp γ N E hN hγ hE i j).comp (pairAvgOp N E i j) =
      (pairAvgOp N E i j).comp (pairRateMulOp γ N E hN hγ hE i j) := by
  let μ := uniformSimplexMeasure N E
  let excl : EuclideanSpace ℝ (Fin N) → ({k : Fin N // k ≠ i ∧ k ≠ j} → ℝ) := fun η k ↦ η k.1
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ (η i + η j) ^ γ
  let w' : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun η ↦ ((N : ℝ) * E - ∑ k : {k : Fin N // k ≠ i ∧ k ≠ j}, η k.1) ^ γ
  have hw'_meas : Measurable[coordExcludePairSigma N i j] w' := by
    have hcoord (k : {k : Fin N // k ≠ i ∧ k ≠ j}) :
        Measurable[coordExcludePairSigma N i j] (fun η : EuclideanSpace ℝ (Fin N) ↦ η k.1) :=
      (measurable_pi_apply k).comp (measurable_iff_comap_le (f := excl).mpr le_rfl)
    exact (measurable_const.sub (Finset.measurable_sum _ fun k _ ↦ hcoord k)).pow_const γ
  have hww' : w =ᵐ[μ] w' := by
    filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure hN hE] with η hη
    have hsum := sum_of_mem_energySimplex hN hη; have hsplit := sum_excludePair_add_pair hij η
    have heq : η i + η j = (N : ℝ) * E - ∑ k : {k : Fin N // k ≠ i ∧ k ≠ j}, η k.1 := by linarith
    simp only [w, w', heq]
  have hw_aesm : AEStronglyMeasurable[coordExcludePairSigma N i j] w μ :=
    hw'_meas.stronglyMeasurable.aestronglyMeasurable.congr hww'.symm
  ext1 f; ext1
  have h1 := coeFn_pairRateMulOp γ N E hN hγ hE i j (pairAvgOp N E i j f)
  have h2 := coeFn_pairAvgOp_ae_eq_condExp N E i j f
  have h3 := coeFn_pairAvgOp_ae_eq_condExp N E i j (pairRateMulOp γ N E hN hγ hE i j f)
  have h4 : μ[(pairRateMulOp γ N E hN hγ hE i j f : _ → ℝ) | coordExcludePairSigma N i j] =ᵐ[μ]
      μ[fun η ↦ w η * f η | coordExcludePairSigma N i j] :=
    condExp_congr_ae (coeFn_pairRateMulOp γ N E hN hγ hE i j f)
  have h5 : μ[fun η ↦ w η * f η | coordExcludePairSigma N i j] =ᵐ[μ]
      fun η ↦ w η * μ[(f : _ → ℝ) | coordExcludePairSigma N i j] η :=
    condExp_mul_of_aestronglyMeasurable_left hw_aesm
      (((Lp.memLp (pairRateMulOp γ N E hN hγ hE i j f)).integrable one_le_two).congr
        (coeFn_pairRateMulOp γ N E hN hγ hE i j f))
      ((Lp.memLp f).integrable one_le_two)
  refine h1.trans ?_
  filter_upwards [h2, h3, h4, h5] with η hη2 hη3 hη4 hη5
  simp only [ContinuousLinearMap.comp_apply]; rw [hη2, ← hη5, ← hη4, ← hη3]

/-- The Kac walk generator `L_{γ,N,E}` on `EnergySpace N E`. -/
def kacGenerator (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E) :
    EnergySpace N E →L[ℝ] EnergySpace N E :=
  (-(N : ℝ) / (Nat.choose N 2 : ℝ)) •
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
      (pairRateMulOp γ N E (by omega) hγ hE p.1 p.2).comp
        (ContinuousLinearMap.id ℝ (EnergySpace N E) - pairAvgOp N E p.1 p.2)

/-- `kacGenerator` annihilates the constant `1` function. -/
@[simp]
theorem kacGenerator_constOne (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E) :
    kacGenerator γ N E hN hγ hE (constOne N E) = 0 := by
  simp [kacGenerator, ContinuousLinearMap.comp_apply]

/-- The Dirichlet form `E_{γ,N,E}(f, g) = -⟪f, L_{γ,N,E} g⟫_ℝ` on `EnergySpace N E`. -/
def dirichletForm (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (f g : EnergySpace N E) : ℝ := -⟪f, kacGenerator γ N E hN hγ hE g⟫_ℝ

/-- Unfolding lemma for `dirichletForm`. -/
theorem dirichletForm_def (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (f g : EnergySpace N E) :
    dirichletForm γ N E hN hγ hE f g = -⟪f, kacGenerator γ N E hN hγ hE g⟫_ℝ := by
  rw [dirichletForm]

/-- Bilinear integral representation of `dirichletForm`: `E_{γ,N,E}(f, g)` equals
`(N / choose N 2) * ∑_{i < j} ∫ (η i + η j)^γ (f - [f]^{(i,j)}) (g - [g]^{(i,j)})`. -/
theorem dirichletForm_eq_sum_integral_bilin (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (hE : 0 < E) (f g : EnergySpace N E) :
    dirichletForm γ N E hN hγ hE f g =
      ((N : ℝ) / (Nat.choose N 2 : ℝ)) *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
          ∫ η, (η p.1 + η p.2) ^ γ *
            ((f - pairAvgOp N E p.1 p.2 f) η * (g - pairAvgOp N E p.1 p.2 g) η)
            ∂uniformSimplexMeasure N E := by
  rw [dirichletForm, kacGenerator]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, inner_smul_right, inner_sum, neg_mul, neg_neg, neg_div]
  congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
  let M := pairRateMulOp γ N E (by omega) hγ hE p.1 p.2
  let P := pairAvgOp N E p.1 p.2
  have hcomm : M (g - P g) - P (M (g - P g)) = M (g - P g) := by
    have hidem : P (g - P g) = 0 := by simp [P, pairAvgOp_idem]
    have hcomm_apply := DFunLike.congr_fun
      (pairRateMulOp_comm_pairAvgOp γ N E (by omega) hγ hE hij) (g - P g)
    simp only [ContinuousLinearMap.comp_apply] at hcomm_apply
    rw [← hcomm_apply, hidem, map_zero, sub_zero]
  have hsym_proj : ⟪f, M (g - P g)⟫_ℝ = ⟪f - P f, M (g - P g)⟫_ℝ := calc
    ⟪f, M (g - P g)⟫_ℝ = ⟪f, M (g - P g) - P (M (g - P g))⟫_ℝ := by rw [hcomm]
    _ = ⟪f - P f, M (g - P g) - P (M (g - P g))⟫_ℝ := inner_sub_pairAvgOp_eq N E p.1 p.2 f _
    _ = ⟪f - P f, M (g - P g)⟫_ℝ := by rw [hcomm]
  rw [hsym_proj]
  change ⟪f - P f, mulBoundedOp (uniformSimplexMeasure N E) _ _ _ _ _ (g - P g)⟫_ℝ = _
  rw [inner_mulBoundedOp_eq_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Integral representation of `dirichletForm γ N E ... f f`:
`E_{γ,N,E}(f, f) = (N / choose N 2) * ∑_{i < j} ∫ (η i + η j)^γ (f - [f]^{(i,j)})^2`. -/
theorem dirichletForm_eq_sum_integral (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (hE : 0 < E) (f : EnergySpace N E) :
    dirichletForm γ N E hN hγ hE f f =
      ((N : ℝ) / (Nat.choose N 2 : ℝ)) *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
          ∫ η, (η p.1 + η p.2) ^ γ * (f η - (pairAvgOp N E p.1 p.2 f) η) ^ 2
            ∂uniformSimplexMeasure N E := by
  rw [dirichletForm_eq_sum_integral_bilin]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f (pairAvgOp N E p.1 p.2 f)] with η hη
  rw [hη, Pi.sub_apply]; ring

/-- `dirichletForm` is symmetric. -/
theorem dirichletForm_symm (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (f g : EnergySpace N E) :
    dirichletForm γ N E hN hγ hE f g = dirichletForm γ N E hN hγ hE g f := by
  rw [dirichletForm_eq_sum_integral_bilin, dirichletForm_eq_sum_integral_bilin]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- `kacGenerator` is symmetric on `EnergySpace N E`. -/
theorem kacGenerator_isSymmetric (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E) :
    (kacGenerator γ N E hN hγ hE).toLinearMap.IsSymmetric := by
  intro f g
  have h := dirichletForm_symm γ N E hN hγ hE f g
  rw [dirichletForm_def, dirichletForm_def] at h
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm]; linarith

/-- `dirichletForm` is nonnegative on the diagonal. -/
theorem dirichletForm_nonneg (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (f : EnergySpace N E) : 0 ≤ dirichletForm γ N E hN hγ hE f f := by
  rw [dirichletForm_eq_sum_integral]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ integral_nonneg_of_ae ?_)
  filter_upwards [ae_pos_uniformSimplexMeasure (by omega) hE] with η hη
  exact mul_nonneg (Real.rpow_nonneg (add_pos (hη p.1) (hη p.2)).le γ) (sq_nonneg _)

/-- Left scalar homogeneity of `dirichletForm`. -/
theorem dirichletForm_smul_left (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (c : ℝ) (f g : EnergySpace N E) :
    dirichletForm γ N E hN hγ hE (c • f) g = c * dirichletForm γ N E hN hγ hE f g := by
  simp only [dirichletForm, inner_smul_left, RCLike.conj_to_real]; ring

/-- Right scalar homogeneity of `dirichletForm`. -/
theorem dirichletForm_smul_right (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (c : ℝ) (f g : EnergySpace N E) :
    dirichletForm γ N E hN hγ hE f (c • g) = c * dirichletForm γ N E hN hγ hE f g := by
  simp only [dirichletForm, map_smul, inner_smul_right]; ring

/-- Left zero vanishing of `dirichletForm`. -/
@[simp]
theorem dirichletForm_zero_left (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (g : EnergySpace N E) : dirichletForm γ N E hN hγ hE 0 g = 0 := by
  simp [dirichletForm]

/-- Right zero vanishing of `dirichletForm`. -/
@[simp]
theorem dirichletForm_zero_right (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (f : EnergySpace N E) : dirichletForm γ N E hN hγ hE f 0 = 0 := by
  simp [dirichletForm]

/-- Energy-scaling law for the Dirichlet form (equation `\label{scaling}`):
for `f ∈ EnergySpace N E'`,
`E_{γ,N,E}(U f, U f) = (E / E') ^ γ * E_{γ,N,E'}(f, f)`. -/
theorem dirichletForm_scale (γ : ℝ) (N : ℕ) {E E' : ℝ} (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (hE' : 0 < E') (f : EnergySpace N E') :
    dirichletForm γ N E hN hγ hE (scaleOp N hE f)
        (scaleOp N hE f) =
      (E / E') ^ γ * dirichletForm γ N E' hN hγ hE' f f := by
  let μ := uniformSimplexMeasure N E; let μ' := uniformSimplexMeasure N E'
  have hmp_s := measurePreserving_scale N (E' := E') hE
  let U := scaleOp N (E' := E') hE
  rw [dirichletForm_eq_sum_integral, dirichletForm_eq_sum_integral, mul_left_comm]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
  have hcomm := pairAvgOp_scaleOp N hN hE hE' hij f
  have hsub_ae : (fun η ↦ ((U f) η - (pairAvgOp N E p.1 p.2 (U f)) η) ^ 2) =ᵐ[μ]
      fun η ↦ (f ((E' / E) • η) - (pairAvgOp N E' p.1 p.2 f) ((E' / E) • η)) ^ 2 := by
    filter_upwards [coeFn_scaleOp N hE f,
      coeFn_scaleOp N hE (pairAvgOp N E' p.1 p.2 f)] with η h1 h2
    rw [hcomm, h1, h2]
  have hweight_ae : (fun η : EuclideanSpace ℝ (Fin N) ↦ (η p.1 + η p.2) ^ γ) =ᵐ[μ]
      fun η ↦ (E / E') ^ γ * (((E' / E) • η) p.1 + ((E' / E) • η) p.2) ^ γ := by
    filter_upwards [ae_pos_uniformSimplexMeasure (by omega) hE] with η hη
    have hpos1 : 0 ≤ E / E' := (div_pos hE hE').le
    have hpos2 : 0 ≤ ((E' / E) • η) p.1 + ((E' / E) • η) p.2 := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (div_pos hE' hE).le (hη p.1).le)
        (mul_nonneg (div_pos hE' hE).le (hη p.2).le)
    rw [← Real.mul_rpow hpos1 hpos2]
    congr 1; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hE.ne', hE'.ne']
  have hcongr : (fun η ↦ (η p.1 + η p.2) ^ γ * ((U f) η - (pairAvgOp N E p.1 p.2 (U f)) η) ^ 2)
      =ᵐ[μ] fun η ↦ (E / E') ^ γ *
        ((((E' / E) • η) p.1 + ((E' / E) • η) p.2) ^ γ *
          (f ((E' / E) • η) - (pairAvgOp N E' p.1 p.2 f) ((E' / E) • η)) ^ 2) := by
    filter_upwards [hweight_ae, hsub_ae] with η hw hs; rw [hw, hs, mul_assoc]
  rw [integral_congr_ae hcongr, integral_const_mul]; congr 1
  have hmeas : AEStronglyMeasurable (fun η : EuclideanSpace ℝ (Fin N) ↦
      (η p.1 + η p.2) ^ γ * (f η - (pairAvgOp N E' p.1 p.2 f) η) ^ 2) μ' :=
    (((PiLp.continuous_apply 2 _ p.1).add
      (PiLp.continuous_apply 2 _ p.2)).measurable.pow_const γ).aestronglyMeasurable.mul
      (((Lp.aestronglyMeasurable f).sub
        (Lp.aestronglyMeasurable (pairAvgOp N E' p.1 p.2 f))).pow 2)
  have hmeas_map : AEStronglyMeasurable (fun η : EuclideanSpace ℝ (Fin N) ↦
      (η p.1 + η p.2) ^ γ * (f η - (pairAvgOp N E' p.1 p.2 f) η) ^ 2)
      (μ.map (fun η ↦ (E' / E) • η)) := by rw [hmp_s.map_eq]; exact hmeas
  have hmap := integral_map hmp_s.measurable.aemeasurable hmeas_map
  rw [hmp_s.map_eq] at hmap; exact hmap.symm

end GeneratorAndDirichletForm

end Papers.arxiv_2504_13533
