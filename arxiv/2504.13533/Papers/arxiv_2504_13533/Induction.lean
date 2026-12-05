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

public import Papers.arxiv_2504_13533.Generator
public import Papers.arxiv_2504_13533.ReducedForm
public import Papers.arxiv_2504_13533.ScalingGap
public import Papers.arxiv_2504_13533.Simplex
public import Papers.arxiv_2504_13533.Slice

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Conditional Dirichlet forms and the inductive spectral gap reduction

This module formalizes the inductive reduction of the `N`-particle Dirichlet form `E_{γ,N}` to the
`(N - 1)`-particle spectral gap `Δ_{γ,N-1}` and the reduced Dirichlet form `G_{γ,N}` under
standard Lean axioms: coordinate slice insertion `insertAt` and slice restriction `sliceFunc` /
`sliceLp`, the conditional Dirichlet form `condDirichletForm`, the averaging decomposition
identity, the slice identification with the `(N - 1)`-particle Dirichlet form at energy per
particle `(N - t) / (N - 1)`, the main inductive lower bound comparing `E_{γ,N}` against
`G_{γ,N}`, and the resulting inductive spectral gap inequality.

## Main declarations

* `Papers.«arxiv-2504.13533».insertAt`: coordinate-`k` slice insertion placing `t` in slot `k`.
* `Papers.«arxiv-2504.13533».sliceFunc`: pointwise restriction of a function to the constant-`η_k`
  slice `S_{N-1, (N - t) / (N - 1)}`.
* `Papers.«arxiv-2504.13533».sliceLp`: `L²`-class restriction of `f : EnergySpace N 1` to the
  constant-`η_k` slice.
* `Papers.«arxiv-2504.13533».condDirichletForm`: conditional Dirichlet form `E_{γ,N}(f, f | t)`.
* `Papers.«arxiv-2504.13533».dirichletForm_eq_avg_condDirichletForm`: averaging decomposition
  identity expressing `E_{γ,N}(f, f)` as the scaled average of integrated conditional Dirichlet
  forms.
* `Papers.«arxiv-2504.13533».condDirichletForm_eq_slice`: slice identification relating
  `E_{γ,N}(f, f | t)` to `E_{γ, N-1, (N-t)/(N-1)}(g_t, g_t)`.
* `Papers.«arxiv-2504.13533».dirichletForm_ge_reducedForm`: main inductive lower bound
  `(N / (N - 1)) * Δ_{γ,N-1} * G_{γ,N}(f, f) ≤ E_{γ,N}(f, f)`.
* `Papers.«arxiv-2504.13533».spectralGap_inductive_step`: inductive spectral gap inequality
  `Δ_{γ,N-1} * (N / (N - 1)) * Γ_{γ,N} ≤ Δ_{γ,N}`.

## Source correspondence

From `arXiv:2504.13533v2` (`SESGv2.tex`, Section 2):
* Conditional Dirichlet form `\label{cdir}` -> `condDirichletForm`, `condDirichletForm_def`.
* Decomposition identity `\label{rec}` -> `dirichletForm_eq_avg_condDirichletForm`.
* Slice identification `\label{rec2}` -> `condDirichletForm_eq_slice`.
* Slice projection invariance and gap estimate (`\label{rec3}`, `\label{rec2B}`) ->
  `condDirichletForm_sub_coordProjOp_ae`, `condDirichletForm_ge_sliceWeight_mul_norm_sq_ae`,
  `dirichletForm_ge_avg_integral_sub_sq`.
* Theorem `\label{thm1}` (`\label{ind1}`) -> `dirichletForm_ge_reducedForm`.
* Inductive spectral gap inequality `\label{red1}` -> `spectralGap_inductive_step`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2504_13533

/-! ### Private measure, algebraic, and pair-operator helpers -/

section PrivateHelpers

private theorem integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs_int, hfs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact ⟨hfa.add hfs_int, by rw [integral_add hfa hfs_int, hfs_eq]⟩

private theorem choose_two_cast (n : ℕ) :
    (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases n with _ | m
  · simp
  · have heven : Even ((m + 1) * m) := by
      simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (m + 1)
    have h2 : 2 * Nat.choose (m + 1) 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' heven.two_dvd
    have hcast : (2 : ℝ) * (Nat.choose (m + 1) 2 : ℝ) = ((m : ℝ) + 1) * (m : ℝ) := by
      exact_mod_cast h2
    push_cast
    linarith

private theorem sliceEnergy_pos {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t < (N : ℝ)) :
    0 < ((N : ℝ) - t) / ((N : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  exact div_pos (by linarith) (by linarith)

private theorem integral_scale_one {M : ℕ} {E : ℝ}
    {F : EuclideanSpace ℝ (Fin M) → ℝ}
    (hF : AEStronglyMeasurable F (uniformSimplexMeasure M E)) :
    ∫ ζ, F ζ ∂uniformSimplexMeasure M E =
      ∫ ξ, F (E • ξ) ∂uniformSimplexMeasure M 1 := by
  have hmp := measurePreserving_scale M (E' := E) one_pos
  have hmap := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hF)
  rw [hmp.map_eq] at hmap
  simpa only [div_one] using hmap

private theorem exchangeCollision_swap {N : ℕ} {i j : Fin N} (hij : i ≠ j) (α : ℝ)
    (η : EuclideanSpace ℝ (Fin N)) :
    exchangeCollision j i α η = exchangeCollision i j (1 - α) η := by
  ext m
  by_cases hmi : m = i
  · subst hmi
    rw [exchangeCollision_apply_self_right hij.symm, exchangeCollision_apply_self_left, add_comm]
  · by_cases hmj : m = j
    · subst hmj
      rw [exchangeCollision_apply_self_left, exchangeCollision_apply_self_right hij]
      ring
    · rw [exchangeCollision_apply_of_ne hmj hmi, exchangeCollision_apply_of_ne hmi hmj]

private theorem integrable_pairRate_mul_sub_sq {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (i j : Fin N) (f : EnergySpace N 1) :
    Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦
        (η i + η j) ^ γ * (f η - (pairAvgOp N 1 i j f) η) ^ 2)
      (uniformSimplexMeasure N 1) := by
  let d : EnergySpace N 1 := f - pairAvgOp N 1 i j f
  have hmem := memLp_mul_of_ae_abs_le (uniformSimplexMeasure N 1)
    (fun η : EuclideanSpace ℝ (Fin N) ↦ (η i + η j) ^ γ) ((2 * (N : ℝ) * 1) ^ γ)
    (by fun_prop) (ae_abs_pairSum_rpow_le (by omega) hγ one_pos i j) d
  refine (hmem.integrable_mul (Lp.memLp d)).congr ?_
  filter_upwards [Lp.coeFn_sub f (pairAvgOp N 1 i j f)] with η hη
  dsimp only [d, Pi.mul_apply] at hη ⊢; rw [hη, Pi.sub_apply]; ring

private theorem integrable_sliceWeight_mul_sq {γ : ℝ} {N : ℕ} (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (k : Fin N) (g : EnergySpace N 1) :
    Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ sliceWeight γ N (η k) * g η ^ 2)
      (uniformSimplexMeasure N 1) := by
  have hmem := memLp_mul_of_ae_abs_le (uniformSimplexMeasure N 1)
    (fun η : EuclideanSpace ℝ (Fin N) ↦ sliceWeight γ N (η k)) (((N : ℝ) / ((N : ℝ) - 1)) ^ γ)
    ((measurable_sliceWeight γ N).comp (PiLp.continuous_apply 2 _ k).measurable)
    (ae_abs_sliceWeight_le hγ hN k) g
  exact (hmem.integrable_mul (Lp.memLp g)).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

private theorem integrable_sliceWeight_mul_sub_coordProjOp_sq {γ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hγ : 0 ≤ γ) (k : Fin N) (f : EnergySpace N 1) :
    Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦
        sliceWeight γ N (η k) * (f η - (coordProjOp N k f) η) ^ 2)
      (uniformSimplexMeasure N 1) := by
  refine (integrable_sliceWeight_mul_sq hN hγ k (f - coordProjOp N k f)).congr ?_
  filter_upwards [Lp.coeFn_sub f (coordProjOp N k f)] with η hη
  rw [hη, Pi.sub_apply]

end PrivateHelpers

/-! ### Coordinate slice insertion and slice restrictions -/

section SliceRestriction

/-- Coordinate-`k` slice insertion `EuclideanSpace ℝ (Fin (N - 1)) → EuclideanSpace ℝ (Fin N)`
placing `t` in slot `k` and the coordinates of `ζ` in the remaining slots via
`insertCoordEquiv`. -/
def insertAt (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (t : ℝ)
    (ζ : EuclideanSpace ℝ (Fin (N - 1))) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun j ↦
    if hj : j = k then t
    else ζ ((insertCoordEquiv (by omega) k).symm ⟨j, hj⟩)

/-- Evaluating `insertAt` at the distinguished coordinate `k` recovers `t`. -/
@[simp]
theorem insertAt_apply_self (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (t : ℝ)
    (ζ : EuclideanSpace ℝ (Fin (N - 1))) :
    insertAt N hN k t ζ k = t := by
  simp [insertAt]

/-- Evaluating `insertAt` at a coordinate `j ≠ k` reads the corresponding coordinate of `ζ`. -/
theorem insertAt_apply_ne {N : ℕ} {hN : 2 ≤ N} {k : Fin N} {t : ℝ}
    {ζ : EuclideanSpace ℝ (Fin (N - 1))} {j : Fin N} (hj : j ≠ k) :
    insertAt N hN k t ζ j = ζ ((insertCoordEquiv (by omega) k).symm ⟨j, hj⟩) := by
  simp [insertAt, hj]

/-- Evaluating `insertAt` at the image of `i : Fin (N - 1)` under `insertCoordEquiv` recovers
`ζ i`. -/
@[simp]
theorem insertAt_apply_insertCoordEquiv (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (t : ℝ)
    (ζ : EuclideanSpace ℝ (Fin (N - 1))) (i : Fin (N - 1)) :
    insertAt N hN k t ζ (insertCoordEquiv (by omega) k i).1 = ζ i := by
  rw [insertAt_apply_ne (insertCoordEquiv (by omega) k i).2, Equiv.symm_apply_apply]

/-- `insertAt N hN k t` is continuous. -/
@[fun_prop]
theorem continuous_insertAt (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (t : ℝ) :
    Continuous (insertAt N hN k t) := by
  unfold insertAt
  refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
  by_cases hj : j = k
  · simpa [hj] using continuous_const
  · simp only [hj, ↓reduceDIte]
    exact PiLp.continuous_apply 2 (fun _ : Fin (N - 1) ↦ ℝ) _

/-- `insertAt N hN k t` is measurable. -/
@[fun_prop]
theorem measurable_insertAt (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (t : ℝ) :
    Measurable (insertAt N hN k t) :=
  (continuous_insertAt N hN k t).measurable

/-- Relation between `sliceMapAt` and `insertAt`: `sliceMapAt` scales `ξ` by
`(N - t) / (N - 1)` before inserting `t` at slot `k`. -/
theorem sliceMapAt_eq_insertAt_smul (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (N - 1))) :
    sliceMapAt N hN k t ξ =
      insertAt N hN k t ((((N : ℝ) - t) / ((N : ℝ) - 1)) • ξ) := by
  ext j
  by_cases hj : j = k
  · subst hj; simp
  · rw [sliceMapAt_apply_ne hj, insertAt_apply_ne hj, PiLp.smul_apply, smul_eq_mul]

/-- Binary exchange collisions on `Fin (N - 1)` commute with `insertAt`. -/
theorem exchangeCollision_insertAt (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (t : ℝ)
    (i' j' : Fin (N - 1)) (α : ℝ) (ζ : EuclideanSpace ℝ (Fin (N - 1))) :
    exchangeCollision (insertCoordEquiv (by omega) k i').1
        (insertCoordEquiv (by omega) k j').1 α (insertAt N hN k t ζ) =
      insertAt N hN k t (exchangeCollision i' j' α ζ) := by
  let e := insertCoordEquiv (by omega : 1 ≤ N) k
  ext m
  by_cases hmk : m = k
  · subst hmk
    rw [exchangeCollision_apply_of_ne (e i').2.symm (e j').2.symm, insertAt_apply_self,
      insertAt_apply_self]
  · let m' : Fin (N - 1) := e.symm ⟨m, hmk⟩
    have hm_eq : m = (e m').1 := by simp [m']
    by_cases hmi' : m' = i'
    · have hmi : m = (e i').1 := by rw [hm_eq, hmi']
      rw [hmi, exchangeCollision_apply_self_left, insertAt_apply_insertCoordEquiv,
        insertAt_apply_insertCoordEquiv, insertAt_apply_insertCoordEquiv,
        exchangeCollision_apply_self_left]
    · have hmi : m ≠ (e i').1 := fun h ↦ hmi' <| by
        have hsub : (⟨m, hmk⟩ : {x : Fin N // x ≠ k}) = e i' := Subtype.ext h
        simp [m', hsub]
      by_cases hmj' : m' = j'
      · have hij' : i' ≠ j' := fun h ↦ hmi' (hmj'.trans h.symm)
        have hij : (e i').1 ≠ (e j').1 := fun h ↦ hij' (e.injective (Subtype.ext h))
        have hmj : m = (e j').1 := by rw [hm_eq, hmj']
        rw [hmj, exchangeCollision_apply_self_right hij, insertAt_apply_insertCoordEquiv,
          insertAt_apply_insertCoordEquiv, insertAt_apply_insertCoordEquiv,
          exchangeCollision_apply_self_right hij']
      · have hmj : m ≠ (e j').1 := fun h ↦ hmj' <| by
          have hsub : (⟨m, hmk⟩ : {x : Fin N // x ≠ k}) = e j' := Subtype.ext h
          simp [m', hsub]
        rw [exchangeCollision_apply_of_ne hmi hmj, insertAt_apply_ne hmk, insertAt_apply_ne hmk]
        change ζ m' = exchangeCollision i' j' α ζ m'
        rw [exchangeCollision_apply_of_ne hmi' hmj']

/-- Restriction of a function on `ℝ^N` to the constant-`η_k = t` slice `S_{N-1, (N-t)/(N-1)}`,
defined by precomposition with `insertAt N hN k t`. -/
def sliceFunc (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) : EuclideanSpace ℝ (Fin (N - 1)) → ℝ :=
  fun ζ ↦ f (insertAt N hN k t ζ)

/-- Unfolding lemma for `sliceFunc`. -/
theorem sliceFunc_def (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    sliceFunc N hN k t f = fun ζ ↦ f (insertAt N hN k t ζ) := by
  funext ζ
  rw [sliceFunc]

/-- Pointwise evaluation of `sliceFunc`. -/
@[simp]
theorem sliceFunc_apply (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (ζ : EuclideanSpace ℝ (Fin (N - 1))) :
    sliceFunc N hN k t f ζ = f (insertAt N hN k t ζ) := by
  rw [sliceFunc]

/-- For any `f : EnergySpace N 1`, almost every coordinate-`k` slice restriction
`sliceFunc N hN k t f` belongs to `L²(σ_{N-1, (N - t) / (N - 1)})`. -/
theorem memLp_sliceFunc_ae {N : ℕ} (hN : 2 ≤ N) (k : Fin N) (f : EnergySpace N 1) :
    ∀ᵐ t ∂marginalMeasure N,
      MemLp (sliceFunc N hN k t f) 2
        (uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1))) := by
  filter_upwards [ae_mem_Ioo_marginalMeasure hN, memLp_sliceMapAt_ae hN k f] with t ht hmem
  have hEt : 0 < ((N : ℝ) - t) / ((N : ℝ) - 1) := sliceEnergy_pos hN ht.2
  have hmp := measurePreserving_scale (N - 1) (E' := 1) hEt
  have hcomp := hmem.comp_measurePreserving hmp
  have heq : (fun ξ ↦ f (sliceMapAt N hN k t ξ)) ∘
      (fun ζ : EuclideanSpace ℝ (Fin (N - 1)) ↦
        (1 / (((N : ℝ) - t) / ((N : ℝ) - 1))) • ζ) = sliceFunc N hN k t f := by
    funext ζ
    simp only [Function.comp_apply, sliceFunc_apply, sliceMapAt_eq_insertAt_smul, smul_smul,
      mul_one_div_cancel hEt.ne', one_smul]
  rwa [heq] at hcomp

/-- The `L²`-class restriction of `f : EnergySpace N 1` to the constant-`η_k = t` slice
`S_{N-1, (N - t) / (N - 1)}` (returning `0` on the null set of slices where `sliceFunc` is not
square-integrable). -/
def sliceLp (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (f : EnergySpace N 1) (t : ℝ) :
    EnergySpace (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1)) :=
  @dite _ _ (Classical.propDecidable _)
    (fun h : MemLp (sliceFunc N hN k t f) 2
        (uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1))) ↦
      h.toLp (sliceFunc N hN k t f))
    (fun _ ↦ 0)

/-- Evaluation of `sliceLp` when the slice restriction is in `L²`. -/
theorem sliceLp_of_memLp {N : ℕ} (hN : 2 ≤ N) (k : Fin N) (f : EnergySpace N 1) {t : ℝ}
    (hmem : MemLp (sliceFunc N hN k t f) 2
      (uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1)))) :
    sliceLp N hN k f t = hmem.toLp (sliceFunc N hN k t f) := by
  simp [sliceLp, hmem]

/-- Pointwise a.e. representative of `sliceLp` on a square-integrable slice. -/
theorem coeFn_sliceLp_of_memLp {N : ℕ} (hN : 2 ≤ N) (k : Fin N) (f : EnergySpace N 1) {t : ℝ}
    (hmem : MemLp (sliceFunc N hN k t f) 2
      (uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1)))) :
    (sliceLp N hN k f t : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
      =ᵐ[uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1))]
      sliceFunc N hN k t f := by
  rw [sliceLp_of_memLp hN k f hmem]
  exact hmem.coeFn_toLp

/-- For a.e. `t` under `marginalMeasure N`, `sliceLp N hN k f t` agrees a.e. with
`sliceFunc N hN k t f`. -/
theorem coeFn_sliceLp_ae {N : ℕ} (hN : 2 ≤ N) (k : Fin N) (f : EnergySpace N 1) :
    ∀ᵐ t ∂marginalMeasure N,
      (sliceLp N hN k f t : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
        =ᵐ[uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1))]
        sliceFunc N hN k t f := by
  filter_upwards [memLp_sliceFunc_ae hN k f] with t hmem
  exact coeFn_sliceLp_of_memLp hN k f hmem

end SliceRestriction

/-! ### Symmetry and coordinate-projection invariance of `pairAvgOp` -/

section PairAvgProperties

/-- `pairAvgOp N E i j` is symmetric in the particle indices `i` and `j`. -/
theorem pairAvgOp_comm {N : ℕ} (hN : 2 ≤ N) {E : ℝ} (hE : 0 < E) {i j : Fin N} (hij : i ≠ j)
    (f : EnergySpace N E) :
    pairAvgOp N E i j f = pairAvgOp N E j i f := by
  ext1
  refine (coeFn_pairAvgOp_eq_intervalIntegral hN hE hij f).trans ?_
  refine Filter.EventuallyEq.trans ?_
    (coeFn_pairAvgOp_eq_intervalIntegral hN hE hij.symm f).symm
  filter_upwards with η
  have hcomp : ∫ α in (0 : ℝ)..1, (f : EuclideanSpace ℝ (Fin N) → ℝ)
      (exchangeCollision i j (1 - α) η) =
      ∫ u in (0 : ℝ)..1, (f : EuclideanSpace ℝ (Fin N) → ℝ) (exchangeCollision i j u η) := by
    have h := intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ (f : EuclideanSpace ℝ (Fin N) → ℝ) (exchangeCollision i j u η))
      (a := (0 : ℝ)) (b := 1) 1
    simpa only [sub_self, sub_zero] using h
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun α _ ↦ ?_
  rw [exchangeCollision_swap hij α η]

/-- When `k ∉ {i, j}`, `pairAvgOp N 1 i j` fixes `coordProjOp N k f`. -/
theorem pairAvgOp_coordProjOp_of_ne {N : ℕ} (hN : 2 ≤ N) {i j k : Fin N} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (f : EnergySpace N 1) :
    pairAvgOp N 1 i j (coordProjOp N k f) = coordProjOp N k f := by
  let μ := uniformSimplexMeasure N 1
  have _ : IsProbabilityMeasure (betaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasureBeta one_pos one_pos
  have hbeta_eq : betaMeasure (1 : ℝ) 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    rw [betaMeasure_one_one, uniformMeasure_eq_smul]; norm_num
  let φ : MarginalSpace N := sliceAvgOp N hN k f
  have hPk_coe : (coordProjOp N k f : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun η ↦ φ (η k) := by
    have hfac : coordProjOp N k f = coordEmbed N hN k φ :=
      (DFunLike.congr_fun (coordEmbed_comp_sliceAvgOp N hN k) f).symm
    rw [hfac]
    exact coeFn_coordEmbed N hN k φ
  have hmp_Φ : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ exchangeCollision i j p.2 p.1)
      (μ.prod (betaMeasure 1 1)) μ :=
    ⟨(measurable_exchangeCollision i j).comp measurable_swap,
      map_exchangeCollision_uniformSimplexMeasure hij⟩
  have hae_col : ∀ᵐ η ∂μ, ∀ᵐ α ∂betaMeasure 1 1,
      (coordProjOp N k f) (exchangeCollision i j α η) = φ (η k) := by
    have h1 := Measure.ae_ae_of_ae_prod (hmp_Φ.quasiMeasurePreserving.ae hPk_coe)
    filter_upwards [h1] with η hη
    filter_upwards [hη] with α hα
    rw [hα, exchangeCollision_apply_of_ne hik.symm hjk.symm]
  ext1
  refine (coeFn_pairAvgOp_eq_intervalIntegral hN one_pos hij (coordProjOp N k f)).trans ?_
  filter_upwards [hae_col, hPk_coe] with η hcol hη
  rw [intervalIntegral.integral_of_le zero_le_one, ← hbeta_eq, integral_congr_ae hcol,
    integral_const, probReal_univ, one_smul, hη]

end PairAvgProperties

/-! ### Conditional Dirichlet form `\label{cdir}` and decomposition `\label{rec}` -/

section CondDirichletForm

/-- The conditional Dirichlet form `E_{γ,N}(f, f | t)` with particle `k` frozen at energy `t`
(equation `\label{cdir}`). -/
def condDirichletForm (γ : ℝ) (N : ℕ) (hN : 3 ≤ N) (k : Fin N)
    (f : EnergySpace N 1) (t : ℝ) : ℝ :=
  (((N - 1 : ℕ) : ℝ) / (Nat.choose (N - 1) 2 : ℝ)) *
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
        (fun p ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k),
      ∫ ζ, (insertAt N (by omega) k t ζ p.1 + insertAt N (by omega) k t ζ p.2) ^ γ *
          (f (insertAt N (by omega) k t ζ) -
            (pairAvgOp N 1 p.1 p.2 f) (insertAt N (by omega) k t ζ)) ^ 2
        ∂uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1))

/-- Unfolding lemma for `condDirichletForm`. -/
theorem condDirichletForm_def (γ : ℝ) (N : ℕ) (hN : 3 ≤ N) (k : Fin N)
    (f : EnergySpace N 1) (t : ℝ) :
    condDirichletForm γ N hN k f t =
      (((N - 1 : ℕ) : ℝ) / (Nat.choose (N - 1) 2 : ℝ)) *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
            (fun p ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k),
          ∫ ζ, (insertAt N (by omega) k t ζ p.1 + insertAt N (by omega) k t ζ p.2) ^ γ *
              (f (insertAt N (by omega) k t ζ) -
                (pairAvgOp N 1 p.1 p.2 f) (insertAt N (by omega) k t ζ)) ^ 2
            ∂uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1)) := by
  rw [condDirichletForm]

/-- `condDirichletForm` can equivalently be written as an integral over the unit simplex
`S_{N-1, 1}` via `sliceMapAt`. -/
theorem condDirichletForm_eq_sliceMapAt (γ : ℝ) (N : ℕ) (hN : 3 ≤ N) (k : Fin N)
    (f : EnergySpace N 1) (t : ℝ) :
    condDirichletForm γ N hN k f t =
      (((N - 1 : ℕ) : ℝ) / (Nat.choose (N - 1) 2 : ℝ)) *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
            (fun p ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k),
          ∫ ξ, (sliceMapAt N (by omega) k t ξ p.1 + sliceMapAt N (by omega) k t ξ p.2) ^ γ *
              (f (sliceMapAt N (by omega) k t ξ) -
                (pairAvgOp N 1 p.1 p.2 f) (sliceMapAt N (by omega) k t ξ)) ^ 2
            ∂uniformSimplexMeasure (N - 1) 1 := by
  rw [condDirichletForm_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hins : Measurable (insertAt N (by omega) k t) := measurable_insertAt N (by omega) k t
  have hmeas : AEStronglyMeasurable
      (fun ζ : EuclideanSpace ℝ (Fin (N - 1)) ↦
        (insertAt N (by omega) k t ζ p.1 + insertAt N (by omega) k t ζ p.2) ^ γ *
          (f (insertAt N (by omega) k t ζ) -
            (pairAvgOp N 1 p.1 p.2 f) (insertAt N (by omega) k t ζ)) ^ 2)
      (uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1))) := by
    have h1 : Measurable (fun ζ : EuclideanSpace ℝ (Fin (N - 1)) ↦
        (insertAt N (by omega) k t ζ p.1 + insertAt N (by omega) k t ζ p.2) ^ γ) :=
      (((PiLp.continuous_apply 2 _ p.1).measurable.comp hins).add
        ((PiLp.continuous_apply 2 _ p.2).measurable.comp hins)).pow_const γ
    have h2 : StronglyMeasurable (fun ζ : EuclideanSpace ℝ (Fin (N - 1)) ↦
        (f (insertAt N (by omega) k t ζ) -
          (pairAvgOp N 1 p.1 p.2 f) (insertAt N (by omega) k t ζ)) ^ 2) :=
      (((Lp.stronglyMeasurable f).comp_measurable hins).sub
        ((Lp.stronglyMeasurable (pairAvgOp N 1 p.1 p.2 f)).comp_measurable hins)).pow 2
    exact h1.stronglyMeasurable.aestronglyMeasurable.mul h2.aestronglyMeasurable
  rw [integral_scale_one hmeas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [sliceMapAt_eq_insertAt_smul]

/-- `condDirichletForm` is integrable with respect to `marginalMeasure N`. -/
theorem integrable_condDirichletForm (γ : ℝ) (N : ℕ) (hN : 3 ≤ N) (hγ : 0 ≤ γ) (k : Fin N)
    (f : EnergySpace N 1) :
    Integrable (condDirichletForm γ N hN k f) (marginalMeasure N) := by
  have hmp := measurePreserving_sliceMapAt (by omega : 2 ≤ N) k
  have hsum_int : Integrable
      (fun t ↦ (((N - 1 : ℕ) : ℝ) / (Nat.choose (N - 1) 2 : ℝ)) *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
            (fun p ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k),
          ∫ ξ, (sliceMapAt N (by omega) k t ξ p.1 + sliceMapAt N (by omega) k t ξ p.2) ^ γ *
              (f (sliceMapAt N (by omega) k t ξ) -
                (pairAvgOp N 1 p.1 p.2 f) (sliceMapAt N (by omega) k t ξ)) ^ 2
            ∂uniformSimplexMeasure (N - 1) 1)
      (marginalMeasure N) := by
    refine Integrable.const_mul ((integral_finset_sum_fun _ fun p _ ↦ ?_).1) _
    exact (hmp.integrable_comp_of_integrable
      (integrable_pairRate_mul_sub_sq (by omega) hγ p.1 p.2 f)).integral_prod_left
  refine hsum_int.congr ?_
  exact Filter.Eventually.of_forall fun t ↦ (condDirichletForm_eq_sliceMapAt γ N hN k f t).symm

/-- `condDirichletForm` is nonnegative for every `t < N`. -/
theorem condDirichletForm_nonneg (γ : ℝ) (N : ℕ) (hN : 3 ≤ N) (k : Fin N)
    (f : EnergySpace N 1) {t : ℝ} (ht : t < (N : ℝ)) :
    0 ≤ condDirichletForm γ N hN k f t := by
  rw [condDirichletForm_def]
  have hEt : 0 < ((N : ℝ) - t) / ((N : ℝ) - 1) := sliceEnergy_pos (by omega) ht
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp ↦ integral_nonneg_of_ae ?_)
  have hp' := (Finset.mem_filter.mp hp).2
  filter_upwards [ae_pos_uniformSimplexMeasure (by omega : 1 ≤ N - 1) hEt] with ζ hζ
  rw [insertAt_apply_ne hp'.2.1, insertAt_apply_ne hp'.2.2]
  exact mul_nonneg (Real.rpow_nonneg (add_pos (hζ _) (hζ _)).le γ) (sq_nonneg _)

/-- Averaging decomposition identity (equation `\label{rec}`):
`E_{γ,N}(f, f) = (N / (N - 1)) * ((1 / N) * ∑ k, ∫ E_{γ,N}(f, f | t) dν_N(t))`. -/
theorem dirichletForm_eq_avg_condDirichletForm (γ : ℝ) (N : ℕ) (hN : 3 ≤ N) (hγ : 0 ≤ γ)
    (f : EnergySpace N 1) :
    dirichletForm γ N 1 (by omega) hγ one_pos f f =
      ((N : ℝ) / ((N : ℝ) - 1)) *
        ((1 / (N : ℝ)) *
          ∑ k : Fin N, ∫ t, condDirichletForm γ N hN k f t ∂marginalMeasure N) := by
  let I : Fin N × Fin N → ℝ := fun p ↦
    ∫ η, (η p.1 + η p.2) ^ γ * (f η - (pairAvgOp N 1 p.1 p.2 f) η) ^ 2
      ∂uniformSimplexMeasure N 1
  have hk_eval : ∀ k : Fin N,
      ∫ t, condDirichletForm γ N hN k f t ∂marginalMeasure N =
        (((N - 1 : ℕ) : ℝ) / (Nat.choose (N - 1) 2 : ℝ)) *
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
              (fun p ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k), I p := by
    intro k
    have hmp := measurePreserving_sliceMapAt (by omega : 2 ≤ N) k
    have hae : condDirichletForm γ N hN k f =ᵐ[marginalMeasure N]
        fun t ↦ (((N - 1 : ℕ) : ℝ) / (Nat.choose (N - 1) 2 : ℝ)) *
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
              (fun p ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k),
            ∫ ξ, (sliceMapAt N (by omega) k t ξ p.1 + sliceMapAt N (by omega) k t ξ p.2) ^ γ *
                (f (sliceMapAt N (by omega) k t ξ) -
                  (pairAvgOp N 1 p.1 p.2 f) (sliceMapAt N (by omega) k t ξ)) ^ 2
              ∂uniformSimplexMeasure (N - 1) 1 :=
      Filter.Eventually.of_forall fun t ↦ condDirichletForm_eq_sliceMapAt γ N hN k f t
    have hint_p : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
        (fun p ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k),
        Integrable (fun t ↦ ∫ ξ,
          (sliceMapAt N (by omega) k t ξ p.1 + sliceMapAt N (by omega) k t ξ p.2) ^ γ *
            (f (sliceMapAt N (by omega) k t ξ) -
              (pairAvgOp N 1 p.1 p.2 f) (sliceMapAt N (by omega) k t ξ)) ^ 2
          ∂uniformSimplexMeasure (N - 1) 1) (marginalMeasure N) := fun p _ ↦
      (hmp.integrable_comp_of_integrable
        (integrable_pairRate_mul_sub_sq (by omega) hγ p.1 p.2 f)).integral_prod_left
    rw [integral_congr_ae hae, integral_const_mul, (integral_finset_sum_fun _ hint_p).2]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (integral_eq_integral_sliceMapAt (by omega) k
      (integrable_pairRate_mul_sub_sq (by omega) hγ p.1 p.2 f)).symm
  have hsum_swap :
      ∑ k : Fin N,
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
            (fun p ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k), I p =
      ((N - 2 : ℕ) : ℝ) *
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2), I p := by
    have hfilter_eq : ∀ k : Fin N,
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
            (fun p ↦ p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k), I p =
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
            if p.1 ≠ k ∧ p.2 ≠ k then I p else 0 := by
      intro k
      rw [← Finset.sum_filter, Finset.filter_filter]
    simp_rw [hfilter_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.univ : Finset (Fin N)).filter (fun k ↦ p.1 ≠ k ∧ p.2 ≠ k) =
        (Finset.univ.erase p.1).erase p.2 := by
      ext k
      simp [Finset.mem_erase, ne_comm, and_comm]
    rw [hfilt,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ p.2⟩),
      Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin]
    rfl
  rw [dirichletForm_eq_sum_integral]
  simp_rw [hk_eval]
  rw [← Finset.mul_sum, hsum_swap]
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have hcast1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [choose_two_cast N, choose_two_cast (N - 1), hcast1, hcast2]
  have hsub2 : ((N : ℝ) - 1) - 1 = (N : ℝ) - 2 := by ring
  rw [hsub2]
  change _ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2), I p = _
  field_simp [hN0, hN1, hN2]

end CondDirichletForm

/-! ### Slice identification `\label{rec2}` -/

section SliceIdentification

/-- Slice identification for `pairAvgOp`: for `i' ≠ j'` in `Fin (N - 1)`, restricting
`pairAvgOp N 1 (e i') (e j') f` to the constant-`η_k = t` slice agrees a.e. with
`pairAvgOp (N - 1) ((N - t) / (N - 1)) i' j' (sliceLp N _ k f t)` for a.e. `t`. -/
private theorem ae_slice_pairAvgOp_eq {N : ℕ} (hN : 3 ≤ N) (k : Fin N)
    {i' j' : Fin (N - 1)} (hij' : i' ≠ j') (f : EnergySpace N 1) :
    ∀ᵐ t ∂marginalMeasure N, 0 < ((N : ℝ) - t) / ((N : ℝ) - 1) →
      (fun ζ : EuclideanSpace ℝ (Fin (N - 1)) ↦
          (pairAvgOp N 1 (insertCoordEquiv (by omega) k i').1
            (insertCoordEquiv (by omega) k j').1 f) (insertAt N (by omega) k t ζ))
        =ᵐ[uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1))]
        (pairAvgOp (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1)) i' j'
          (sliceLp N (by omega) k f t) : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) := by
  let e := insertCoordEquiv (by omega : 1 ≤ N) k
  let i : Fin N := (e i').1
  let j : Fin N := (e j').1
  have hij : i ≠ j := fun h ↦ hij' (e.injective (Subtype.ext h))
  have _ : IsProbabilityMeasure (betaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasureBeta one_pos one_pos
  have hbeta_eq : betaMeasure (1 : ℝ) 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    rw [betaMeasure_one_one, uniformMeasure_eq_smul]; norm_num
  have hmp_sl := measurePreserving_sliceMapAt (by omega : 2 ≤ N) k
  have hP_ae : ∀ᵐ t ∂marginalMeasure N, ∀ᵐ ξ ∂uniformSimplexMeasure (N - 1) 1,
      (pairAvgOp N 1 i j f) (sliceMapAt N (by omega) k t ξ) =
        ∫ α in (0 : ℝ)..1, (f : EuclideanSpace ℝ (Fin N) → ℝ)
          (exchangeCollision i j α (sliceMapAt N (by omega) k t ξ)) :=
    Measure.ae_ae_of_ae_prod (hmp_sl.quasiMeasurePreserving.ae
      (coeFn_pairAvgOp_eq_intervalIntegral (by omega) one_pos hij f))
  filter_upwards [hP_ae, coeFn_sliceLp_ae (by omega) k f] with t ht_P ht_g ht
  let E := ((N : ℝ) - t) / ((N : ℝ) - 1)
  let σ := uniformSimplexMeasure (N - 1) E
  let g : EnergySpace (N - 1) E := sliceLp N (by omega) k f t
  have hmp_sc := measurePreserving_scale (N - 1) (E' := 1) ht
  have hP_ins : ∀ᵐ ζ ∂σ,
      (pairAvgOp N 1 i j f) (insertAt N (by omega) k t ζ) =
        ∫ α in (0 : ℝ)..1, sliceFunc N (by omega) k t f (exchangeCollision i' j' α ζ) := by
    filter_upwards [hmp_sc.quasiMeasurePreserving.ae ht_P] with ζ hζ
    have hsm : sliceMapAt N (by omega) k t ((1 / E) • ζ) = insertAt N (by omega) k t ζ := by
      rw [sliceMapAt_eq_insertAt_smul, smul_smul, mul_one_div_cancel ht.ne', one_smul]
    rw [hsm] at hζ
    rw [hζ]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [exchangeCollision_insertAt, sliceFunc_apply]
  have hmp_Φ : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦ exchangeCollision i' j' p.2 p.1)
      (σ.prod (betaMeasure 1 1)) σ :=
    ⟨(measurable_exchangeCollision i' j').comp measurable_swap,
      map_exchangeCollision_uniformSimplexMeasure hij'⟩
  have hcol_g : ∀ᵐ ζ ∂σ, ∀ᵐ α ∂betaMeasure 1 1,
      g (exchangeCollision i' j' α ζ) =
        sliceFunc N (by omega) k t f (exchangeCollision i' j' α ζ) :=
    Measure.ae_ae_of_ae_prod (hmp_Φ.quasiMeasurePreserving.ae ht_g)
  have hP_g := coeFn_pairAvgOp_eq_intervalIntegral (by omega : 2 ≤ N - 1) ht hij' g
  filter_upwards [hP_ins, hcol_g, hP_g] with ζ h1 h2 h3
  rw [h1, h3, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← hbeta_eq]
  exact (integral_congr_ae h2).symm

/-- Slice identification (equation `\label{rec2}`): for a.e. `t` under `marginalMeasure N`,
`condDirichletForm γ N hN k f t` equals the `(N - 1)`-particle Dirichlet form of
`sliceLp N _ k f t` at energy per particle `(N - t) / (N - 1)`. -/
theorem condDirichletForm_eq_slice (γ : ℝ) (N : ℕ) (hN : 3 ≤ N) (hγ : 0 ≤ γ) (k : Fin N)
    (f : EnergySpace N 1) :
    ∀ᵐ t ∂marginalMeasure N, ∀ ht : 0 < ((N : ℝ) - t) / ((N : ℝ) - 1),
      condDirichletForm γ N hN k f t =
        dirichletForm γ (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1)) (by omega) hγ ht
          (sliceLp N (by omega) k f t) (sliceLp N (by omega) k f t) := by
  let e := insertCoordEquiv (by omega : 1 ≤ N) k
  have hpair_all : ∀ᵐ t ∂marginalMeasure N,
      ∀ p' : Fin (N - 1) × Fin (N - 1), p'.1 ≠ p'.2 →
        0 < ((N : ℝ) - t) / ((N : ℝ) - 1) →
          (fun ζ : EuclideanSpace ℝ (Fin (N - 1)) ↦
              (pairAvgOp N 1 (e p'.1).1 (e p'.2).1 f) (insertAt N (by omega) k t ζ))
            =ᵐ[uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1))]
            (pairAvgOp (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1)) p'.1 p'.2
              (sliceLp N (by omega) k f t) : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) := by
    rw [ae_all_iff]
    intro p'
    by_cases hp' : p'.1 ≠ p'.2
    · filter_upwards [ae_slice_pairAvgOp_eq hN k hp' f] with t ht
      intro _
      exact ht
    · exact Filter.Eventually.of_forall fun _ h ↦ (hp' h).elim
  filter_upwards [coeFn_sliceLp_ae (by omega) k f, hpair_all] with t ht_g ht_pair ht
  let E := ((N : ℝ) - t) / ((N : ℝ) - 1)
  let σ := uniformSimplexMeasure (N - 1) E
  let g : EnergySpace (N - 1) E := sliceLp N (by omega) k f t
  rw [condDirichletForm_def, dirichletForm_eq_sum_integral]
  congr 1
  let φ : Fin (N - 1) × Fin (N - 1) → Fin N × Fin N := fun p' ↦
    if (e p'.1).1 < (e p'.2).1 then ((e p'.1).1, (e p'.2).1) else ((e p'.2).1, (e p'.1).1)
  let ψ : Fin N × Fin N → Fin (N - 1) × Fin (N - 1) := fun p ↦
    if h : p.1 ≠ k ∧ p.2 ≠ k then
      let a := e.symm ⟨p.1, h.1⟩
      let b := e.symm ⟨p.2, h.2⟩
      if a < b then (a, b) else (b, a)
    else (⟨0, by omega⟩, ⟨0, by omega⟩)
  symm
  refine Finset.sum_nbij' φ ψ ?_ ?_ ?_ ?_ ?_
  · intro p' hp'
    have hlt : p'.1 < p'.2 := (Finset.mem_filter.mp hp').2
    have hne : (e p'.1).1 ≠ (e p'.2).1 := fun h ↦ hlt.ne (e.injective (Subtype.ext h))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
    split_ifs with h
    · exact ⟨h, (e p'.1).2, (e p'.2).2⟩
    · exact ⟨lt_of_le_of_ne (not_lt.mp h) hne.symm, (e p'.2).2, (e p'.1).2⟩
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, h1k, h2k⟩
    have hab : e.symm ⟨p.1, h1k⟩ ≠ e.symm ⟨p.2, h2k⟩ := fun h ↦
      hlt.ne (congrArg Subtype.val (e.symm.injective h))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ψ]
    split_ifs with h1 h2
    · exact h2
    · exact lt_of_le_of_ne (not_lt.mp h2) hab.symm
    · exact (h1 ⟨h1k, h2k⟩).elim
  · intro p' hp'
    rcases p' with ⟨a', b'⟩
    have hlt : a' < b' := (Finset.mem_filter.mp hp').2
    dsimp only [φ, ψ]
    by_cases h : (e a').1 < (e b').1
    · simp only [h, ↓reduceIte]
      split_ifs with h1
      · simp only [Subtype.coe_eta, Equiv.symm_apply_apply, hlt, ↓reduceIte]
      · exact (h1 ⟨(e a').2, (e b').2⟩).elim
    · simp only [h, ↓reduceIte]
      split_ifs with h1
      · simp only [Subtype.coe_eta, Equiv.symm_apply_apply, not_lt_of_gt hlt, ↓reduceIte]
      · exact (h1 ⟨(e b').2, (e a').2⟩).elim
  · intro p hp
    rcases p with ⟨a, b⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, h1k, h2k⟩
    dsimp only [φ, ψ]
    split_ifs with h1 h2 h3 h4
    · simp only [Equiv.apply_symm_apply]
    · simp only [Equiv.apply_symm_apply] at h3; exact (h3 hlt).elim
    · simp only [Equiv.apply_symm_apply] at h4; exact (not_lt_of_gt hlt h4).elim
    · simp only [Equiv.apply_symm_apply]
    · exact (h1 ⟨h1k, h2k⟩).elim
    · exact (h1 ⟨h1k, h2k⟩).elim
  · intro p' hp'
    have hlt : p'.1 < p'.2 := (Finset.mem_filter.mp hp').2
    have hne : (e p'.1).1 ≠ (e p'.2).1 := fun h ↦ hlt.ne (e.injective (Subtype.ext h))
    have hP_eq := ht_pair p' hlt.ne ht
    dsimp only [φ]
    split_ifs with h
    · refine integral_congr_ae ?_
      filter_upwards [ht_g, hP_eq] with ζ hg_eq hP
      simp only [sliceFunc_apply] at hg_eq
      rw [insertAt_apply_insertCoordEquiv, insertAt_apply_insertCoordEquiv, hg_eq, hP]
    · have hcomm := pairAvgOp_comm (by omega : 2 ≤ N) one_pos hne f
      refine integral_congr_ae ?_
      filter_upwards [ht_g, hP_eq] with ζ hg_eq hP
      simp only [sliceFunc_apply] at hg_eq
      rw [insertAt_apply_insertCoordEquiv, insertAt_apply_insertCoordEquiv, add_comm (ζ p'.2),
        ← hcomm, hg_eq, hP]

end SliceIdentification

/-! ### Theorem `\label{thm1}` (`\label{ind1}`) and inductive step `\label{red1}` -/

section InductiveReduction

/-- Subtracting `coordProjOp N k f` does not change `condDirichletForm γ N hN k f t` for
a.e. `t` under `marginalMeasure N`. -/
theorem condDirichletForm_sub_coordProjOp_ae (γ : ℝ) (N : ℕ) (hN : 3 ≤ N)
    (k : Fin N) (f : EnergySpace N 1) :
    ∀ᵐ t ∂marginalMeasure N,
      condDirichletForm γ N hN k f t =
        condDirichletForm γ N hN k (f - coordProjOp N k f) t := by
  let fk : EnergySpace N 1 := f - coordProjOp N k f
  have hmp := measurePreserving_sliceMapAt (by omega : 2 ≤ N) k
  have hpair_eq : ∀ p : Fin N × Fin N, p.1 < p.2 → p.1 ≠ k → p.2 ≠ k →
      ∀ᵐ t ∂marginalMeasure N, ∀ᵐ ξ ∂uniformSimplexMeasure (N - 1) 1,
        f (sliceMapAt N (by omega) k t ξ) -
            (pairAvgOp N 1 p.1 p.2 f) (sliceMapAt N (by omega) k t ξ) =
          fk (sliceMapAt N (by omega) k t ξ) -
            (pairAvgOp N 1 p.1 p.2 fk) (sliceMapAt N (by omega) k t ξ) := by
    intro p hlt h1k h2k
    have heq_Lp : fk - pairAvgOp N 1 p.1 p.2 fk = f - pairAvgOp N 1 p.1 p.2 f := by
      dsimp only [fk]
      rw [map_sub, pairAvgOp_coordProjOp_of_ne (by omega) hlt.ne h1k h2k f]
      abel
    have hae_μ : (fun η ↦ f η - (pairAvgOp N 1 p.1 p.2 f) η) =ᵐ[uniformSimplexMeasure N 1]
        fun η ↦ fk η - (pairAvgOp N 1 p.1 p.2 fk) η := by
      filter_upwards [Lp.coeFn_sub f (pairAvgOp N 1 p.1 p.2 f),
        Lp.coeFn_sub fk (pairAvgOp N 1 p.1 p.2 fk)] with η h1 h2
      have h3 : (fk - pairAvgOp N 1 p.1 p.2 fk) η = (f - pairAvgOp N 1 p.1 p.2 f) η :=
        congrArg (fun u : EnergySpace N 1 ↦ u η) heq_Lp
      simp only [Pi.sub_apply] at h1 h2
      linarith
    exact Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae hae_μ)
  have hall : ∀ᵐ t ∂marginalMeasure N,
      ∀ p : Fin N × Fin N, p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k →
        ∀ᵐ ξ ∂uniformSimplexMeasure (N - 1) 1,
          f (sliceMapAt N (by omega) k t ξ) -
              (pairAvgOp N 1 p.1 p.2 f) (sliceMapAt N (by omega) k t ξ) =
            fk (sliceMapAt N (by omega) k t ξ) -
              (pairAvgOp N 1 p.1 p.2 fk) (sliceMapAt N (by omega) k t ξ) := by
    rw [ae_all_iff]
    intro p
    by_cases hp : p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k
    · filter_upwards [hpair_eq p hp.1 hp.2.1 hp.2.2] with t ht
      intro _
      exact ht
    · exact Filter.Eventually.of_forall fun _ h ↦ (hp h).elim
  filter_upwards [hall] with t ht_all
  rw [condDirichletForm_eq_sliceMapAt γ N hN k f t,
    condDirichletForm_eq_sliceMapAt γ N hN k fk t]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ integral_congr_ae ?_
  filter_upwards [ht_all p (Finset.mem_filter.mp hp).2] with ξ hξ
  rw [hξ]

private theorem ae_sliceMapAt_sub_coordProjOp {N : ℕ} (hN : 2 ≤ N) (k : Fin N)
    (f : EnergySpace N 1) :
    ∀ᵐ t ∂marginalMeasure N, ∀ᵐ ξ ∂uniformSimplexMeasure (N - 1) 1,
      (f - coordProjOp N k f) (sliceMapAt N hN k t ξ) =
        f (sliceMapAt N hN k t ξ) - (coordProjOp N k f) (sliceMapAt N hN k t ξ) :=
  Measure.ae_ae_of_ae_prod ((measurePreserving_sliceMapAt hN k).quasiMeasurePreserving.ae
    (Lp.coeFn_sub f (coordProjOp N k f)))

/-- For a.e. `t` under `marginalMeasure N`, the slice restriction of `f - P_k f` is orthogonal to
constants on `S_{N-1, (N - t) / (N - 1)}`. -/
theorem ae_inner_sliceLp_sub_coordProjOp_constOne {N : ℕ} (hN : 2 ≤ N) (k : Fin N)
    (f : EnergySpace N 1) :
    ∀ᵐ t ∂marginalMeasure N,
      ⟪sliceLp N hN k (f - coordProjOp N k f) t,
        constOne (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1))⟫_ℝ = 0 := by
  let fk : EnergySpace N 1 := f - coordProjOp N k f
  filter_upwards [coeFn_sliceLp_ae hN k fk,
    ae_integral_sliceMapAt_sub_coordProjOp_eq_zero hN k f,
    ae_sliceMapAt_sub_coordProjOp hN k f] with t ht_g ht_zero ht_sub
  rw [inner_constOne_eq_integral, integral_congr_ae ht_g]
  have hmeas : AEStronglyMeasurable (sliceFunc N hN k t fk)
      (uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1))) :=
    ((Lp.stronglyMeasurable fk).comp_measurable
      (measurable_insertAt N hN k t)).aestronglyMeasurable
  rw [integral_scale_one hmeas]
  have hcongr : (fun ξ ↦ sliceFunc N hN k t fk ((((N : ℝ) - t) / ((N : ℝ) - 1)) • ξ))
      =ᵐ[uniformSimplexMeasure (N - 1) 1]
      fun ξ ↦ f (sliceMapAt N hN k t ξ) - (coordProjOp N k f) (sliceMapAt N hN k t ξ) := by
    filter_upwards [ht_sub] with ξ hξ
    rw [sliceFunc_apply, ← sliceMapAt_eq_insertAt_smul, hξ]
  rw [integral_congr_ae hcongr, ht_zero]

/-- For a.e. `t` under `marginalMeasure N`, the squared `L²`-norm of `sliceLp` of `f - P_k f`
equals the slice integral of `(f - P_k f)^2` against `σ_{N-1, 1}`. -/
theorem ae_norm_sq_sliceLp_sub_coordProjOp {N : ℕ} (hN : 2 ≤ N) (k : Fin N)
    (f : EnergySpace N 1) :
    ∀ᵐ t ∂marginalMeasure N,
      ‖sliceLp N hN k (f - coordProjOp N k f) t‖ ^ 2 =
        ∫ ξ, (f (sliceMapAt N hN k t ξ) - (coordProjOp N k f) (sliceMapAt N hN k t ξ)) ^ 2
          ∂uniformSimplexMeasure (N - 1) 1 := by
  let fk : EnergySpace N 1 := f - coordProjOp N k f
  filter_upwards [coeFn_sliceLp_ae hN k fk,
    ae_sliceMapAt_sub_coordProjOp hN k f] with t ht_g ht_sub
  change ‖sliceLp N hN k fk t‖ ^ 2 = _
  rw [norm_sq_eq_integral_sq, integral_congr_ae (ht_g.mono fun _ h ↦ congrArg (· ^ 2) h)]
  have hmeas : AEStronglyMeasurable (fun ζ ↦ sliceFunc N hN k t fk ζ ^ 2)
      (uniformSimplexMeasure (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1))) :=
    (((Lp.stronglyMeasurable fk).comp_measurable
      (measurable_insertAt N hN k t)).pow 2).aestronglyMeasurable
  rw [integral_scale_one hmeas]
  refine integral_congr_ae (ht_sub.mono fun ξ hξ ↦ ?_)
  dsimp only; rw [sliceFunc_apply, ← sliceMapAt_eq_insertAt_smul, hξ]

/-- Slice-wise spectral gap estimate: for a.e. `t` under `marginalMeasure N`,
`w^{(γ)}_N(t) * Δ_{γ,N-1,1} * ‖sliceLp(f - P_k f, t)‖^2 ≤ E_{γ,N}(f, f | t)`. -/
theorem condDirichletForm_ge_sliceWeight_mul_norm_sq_ae (γ : ℝ) (N : ℕ) (hN : 3 ≤ N) (hγ : 0 ≤ γ)
    (k : Fin N) (f : EnergySpace N 1) :
    ∀ᵐ t ∂marginalMeasure N,
      sliceWeight γ N t * spectralGap γ (N - 1) 1 (by omega) hγ one_pos *
          ‖sliceLp N (by omega) k (f - coordProjOp N k f) t‖ ^ 2 ≤
        condDirichletForm γ N hN k f t := by
  let fk : EnergySpace N 1 := f - coordProjOp N k f
  filter_upwards [ae_mem_Ioo_marginalMeasure (by omega : 2 ≤ N),
    condDirichletForm_sub_coordProjOp_ae γ N hN k f,
    condDirichletForm_eq_slice γ N hN hγ k fk,
    ae_inner_sliceLp_sub_coordProjOp_constOne (by omega) k f] with t ht hsub hslice horth
  have hEt : 0 < ((N : ℝ) - t) / ((N : ℝ) - 1) := sliceEnergy_pos (by omega) ht.2
  have hgap := spectralGap_mul_norm_sq_le γ (N - 1) (((N : ℝ) - t) / ((N : ℝ) - 1))
    (by omega) hγ hEt horth
  have hscale := spectralGap_scaling γ (N - 1) (by omega) hγ hEt one_pos
  rw [div_one, ← sliceWeight_def γ N t] at hscale
  rw [hsub, hslice hEt, ← hscale]
  exact hgap

/-- Theorem `\label{thm1}` (equation `\label{ind1}`): for all `3 ≤ N`, `γ ∈ [0, 1]`, and
`f : EnergySpace N 1` (in particular for unit-norm zero-mean functions),
`((N / (N - 1)) * Δ_{γ,N-1,1}) * G_{γ,N}(f, f) ≤ E_{γ,N}(f, f)`. -/
theorem dirichletForm_ge_reducedForm {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1) :
    ((N : ℝ) / ((N : ℝ) - 1) * spectralGap γ (N - 1) 1 (by omega) hγ.1 one_pos) *
        reducedForm γ N (by omega) hγ.1 f f ≤
      dirichletForm γ N 1 (by omega) hγ.1 one_pos f f := by
  have hk_bound : ∀ k : Fin N,
      spectralGap γ (N - 1) 1 (by omega) hγ.1 one_pos *
          ∫ η, sliceWeight γ N (η k) * (f η - (coordProjOp N k f) η) ^ 2
            ∂uniformSimplexMeasure N 1 ≤
        ∫ t, condDirichletForm γ N hN k f t ∂marginalMeasure N := by
    intro k
    have hmp := measurePreserving_sliceMapAt (by omega : 2 ≤ N) k
    have hint_η := integrable_sliceWeight_mul_sub_coordProjOp_sq (by omega) hγ.1 k f
    have hint_t : Integrable
        (fun t ↦ ∫ ξ, sliceWeight γ N ((sliceMapAt N (by omega) k t ξ) k) *
            (f (sliceMapAt N (by omega) k t ξ) -
              (coordProjOp N k f) (sliceMapAt N (by omega) k t ξ)) ^ 2
          ∂uniformSimplexMeasure (N - 1) 1)
        (marginalMeasure N) :=
      (hmp.integrable_comp_of_integrable hint_η).integral_prod_left
    rw [integral_eq_integral_sliceMapAt (by omega) k hint_η, ← integral_const_mul]
    refine integral_mono_ae (hint_t.const_mul _)
      (integrable_condDirichletForm γ N hN hγ.1 k f) ?_
    filter_upwards [condDirichletForm_ge_sliceWeight_mul_norm_sq_ae γ N hN hγ.1 k f,
      ae_norm_sq_sliceLp_sub_coordProjOp (by omega) k f] with t hle hnorm
    simp only [sliceMapAt_apply_self, integral_const_mul]
    rw [hnorm] at hle; linarith
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hfac_nonneg : 0 ≤ (N : ℝ) / ((N : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have hinv_nonneg : 0 ≤ 1 / (N : ℝ) := by positivity
  rw [dirichletForm_eq_avg_condDirichletForm γ N hN hγ.1 f, reducedForm_self_eq]
  have hrhs_eq :
      ((N : ℝ) / ((N : ℝ) - 1) * spectralGap γ (N - 1) 1 (by omega) hγ.1 one_pos) *
          ((1 / (N : ℝ)) * ∑ k : Fin N,
            ∫ η, sliceWeight γ N (η k) * (f η - (coordProjOp N k f) η) ^ 2
              ∂uniformSimplexMeasure N 1) =
        ((N : ℝ) / ((N : ℝ) - 1)) *
          ((1 / (N : ℝ)) * ∑ k : Fin N,
            spectralGap γ (N - 1) 1 (by omega) hγ.1 one_pos *
              ∫ η, sliceWeight γ N (η k) * (f η - (coordProjOp N k f) η) ^ 2
                ∂uniformSimplexMeasure N 1) := by
    rw [← Finset.mul_sum]; ring
  rw [hrhs_eq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hk_bound k) hinv_nonneg)
    hfac_nonneg

/-- Expanded form of Theorem `\label{thm1}` (equation `\label{rec2B}`):
`((N / (N - 1)) * Δ_{γ,N-1,1}) * ((1 / N) * ∑ k, ∫ w^{(γ)}_N(η_k) * (f^2 - (P_k f)^2))`
is bounded above by `E_{γ,N}(f, f)`. -/
theorem dirichletForm_ge_avg_integral_sub_sq {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : EnergySpace N 1) :
    ((N : ℝ) / ((N : ℝ) - 1) * spectralGap γ (N - 1) 1 (by omega) hγ.1 one_pos) *
        ((1 / (N : ℝ)) * ∑ k : Fin N,
          ∫ η, sliceWeight γ N (η k) * (f η ^ 2 - (coordProjOp N k f) η ^ 2)
            ∂uniformSimplexMeasure N 1) ≤
      dirichletForm γ N 1 (by omega) hγ.1 one_pos f f := by
  have hred := dirichletForm_ge_reducedForm hN hγ f
  rw [reducedForm_self_eq] at hred
  refine le_trans (le_of_eq ?_) hred
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hN2 : 2 ≤ N := by omega
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN2
  have hC : 0 ≤ ((N : ℝ) / ((N : ℝ) - 1)) ^ γ :=
    Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) γ
  have hsub := integral_mul_sub_coordProjOp_sq N k (sliceWeight γ N)
    (((N : ℝ) / ((N : ℝ) - 1)) ^ γ) hC (measurable_sliceWeight γ N)
    (ae_abs_sliceWeight_le hγ.1 hN2 k) f
  rw [hsub, ← integral_sub (integrable_sliceWeight_mul_sq hN2 hγ.1 k f)
    (integrable_sliceWeight_mul_sq hN2 hγ.1 k (coordProjOp N k f))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Inductive spectral gap inequality (equation `\label{red1}`):
for all `3 ≤ N` and `γ ∈ [0, 1]`,
`Δ_{γ,N-1,1} * (N / (N - 1)) * Γ_{γ,N} ≤ Δ_{γ,N,1}`. -/
theorem spectralGap_inductive_step {γ : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    spectralGap γ (N - 1) 1 (by omega) hγ.1 one_pos * ((N : ℝ) / ((N : ℝ) - 1)) *
        reducedGap γ N (by omega) hγ.1 ≤
      spectralGap γ N 1 (by omega) hγ.1 one_pos := by
  refine le_spectralGap_of_forall γ N 1 (by omega) hγ.1 one_pos fun f hnorm hperp ↦ ?_
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hgap_nonneg : 0 ≤ (N : ℝ) / ((N : ℝ) - 1) *
      spectralGap γ (N - 1) 1 (by omega) hγ.1 one_pos :=
    mul_nonneg (div_nonneg (by linarith) (by linarith))
      (spectralGap_nonneg γ (N - 1) 1 (by omega) hγ.1 one_pos)
  have hred_le : reducedGap γ N (by omega) hγ.1 ≤ reducedForm γ N (by omega) hγ.1 f f :=
    reducedGap_le_reducedForm_of_norm_eq_one (by omega) hγ.1 hnorm hperp
  calc spectralGap γ (N - 1) 1 (by omega) hγ.1 one_pos * ((N : ℝ) / ((N : ℝ) - 1)) *
          reducedGap γ N (by omega) hγ.1
      = ((N : ℝ) / ((N : ℝ) - 1) * spectralGap γ (N - 1) 1 (by omega) hγ.1 one_pos) *
          reducedGap γ N (by omega) hγ.1 := by ring
    _ ≤ ((N : ℝ) / ((N : ℝ) - 1) * spectralGap γ (N - 1) 1 (by omega) hγ.1 one_pos) *
          reducedForm γ N (by omega) hγ.1 f f :=
        mul_le_mul_of_nonneg_left hred_le hgap_nonneg
    _ ≤ dirichletForm γ N 1 (by omega) hγ.1 one_pos f f :=
        dirichletForm_ge_reducedForm hN hγ f

end InductiveReduction

end Papers.arxiv_2504_13533
