module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliezer da Silva, Arto Klami, Diego
   Mesquita, Iñigo Urteaga, "On the Identifiability of Tensor Ranks via Prior Predictive
   Matching", arXiv:2510.14523 (v2), https://arxiv.org/abs/2510.14523. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.Covariance
public import PaperLib.Order.MobiusInversion.SubsetInclusion
public import PaperLib.Probability.Moments.ConditionalCovariance

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Probability.Moments.Covariance

/-!
# General Framework for Tensor Rank Identifiability via Prior Predictive Matching

Formalizes Section 2 and Appendix A.1 of *On the Identifiability of Tensor Ranks via Prior
Predictive Matching* (`arXiv:2510.14523v2`), covering:

* Multi-index exact-sharing sets (`sharedModes`, `IsExactSharing`).
* The conditional observation model (`rateSigmaAlg`, `IsCondObsTensor`), showing that marginal
  means match rate means and distinct-entry observable covariances equal rate covariances.
* Total covariances and pure interaction terms (`pureTerm`) connected by Boolean-lattice Möbius
  inversion.
* The general i.i.d. factor-product expectation, second-moment, and exponent-counting
  decomposition (`rateOfFactors`, `general_rateMean`, `general_rateCov_eq_sum_nonempty`).
* The log-linear system (`LogLinearSystem`, `ReducedLogLinearSystem`) and the principle of
  rank identifiability (`identifiable_of_reduced_injective`,
  `nonidentifiable_of_kernel_nonzero_rank`, `exists_reduced_eq_one_of_identifiable`,
  `identifiable_iff_exists_reduced_injective`).

## Main declarations

* `Papers.arxiv_2510_14523.TensorIndex`, `sharedModes`, `IsExactSharing`,
  `exists_pair_sharedModes`.
* `Papers.arxiv_2510_14523.rateSigmaAlg`, `IsCondObsTensor`, `obsMean_eq_rateMean`,
  `obsCov_eq_rateCov`, `obsVar_eq_rateVar_add_expectedCondVar`.
* `Papers.arxiv_2510_14523.pureTerm`, `cov_eq_sum_pureTerm_iff`,
  `cov_eq_sum_nonempty_pureTerm_iff`.
* `Papers.arxiv_2510_14523.IsFactorPrior`, `rateOfFactors`, `general_rateMean`,
  `general_rateCov_eq_sum_nonempty`.
* `Papers.arxiv_2510_14523.LogLinearSystem`, `ReducedLogLinearSystem`,
  `identifiable_of_reduced_injective`, `nonidentifiable_of_kernel_nonzero_rank`,
  `exists_reduced_eq_one_of_identifiable`, `identifiable_iff_exists_reduced_injective`.

## Source correspondence

* Section 2, Definition `def:setting`: `IsCondObsTensor`, `IsFactorPrior`, `rateOfFactors`.
* Section 2, Definition `def:covariances`: `sharedModes`, `IsExactSharing`, `pureTerm`,
  `cov_eq_sum_nonempty_pureTerm_iff`.
* Section 2, Proposition `prop:polynomial_moments` & Appendix A.1, Lemma `lem:counting`:
  `general_rateMean`, `general_rateCov_eq_sum_nonempty`.
* Section 2, Definition `def:log_linear_system` & Proposition `prop:identifiability`:
  `LogLinearSystem`, `ReducedLogLinearSystem`, `identifiable_of_reduced_injective`,
  `nonidentifiable_of_kernel_nonzero_rank`, `exists_reduced_eq_one_of_identifiable`,
  `identifiable_iff_exists_reduced_injective`.
* Appendix A.1, observation covariance identity: `obsMean_eq_rateMean`, `obsCov_eq_rateCov`.
-/

public section

namespace Papers.arxiv_2510_14523

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Multi-indices and exact-sharing mode sets -/

section SharedModes

/-- Multi-index type for an order-`M` tensor with mode dimensions `N : Fin M → ℕ`. -/
abbrev TensorIndex {M : ℕ} (N : Fin M → ℕ) : Type :=
  (m : Fin M) → Fin (N m)

/-- The set of modes on which two tensor multi-indices `i` and `j` agree:
`S(i, j) = {k | i_k = j_k}`. -/
def sharedModes {M : ℕ} {N : Fin M → ℕ} (i j : TensorIndex N) : Finset (Fin M) :=
  Finset.univ.filter (fun m ↦ i m = j m)

theorem sharedModes_def {M : ℕ} {N : Fin M → ℕ} (i j : TensorIndex N) :
    sharedModes i j = Finset.univ.filter (fun m ↦ i m = j m) := by rfl

@[simp, grind =]
theorem mem_sharedModes_iff {M : ℕ} {N : Fin M → ℕ} (i j : TensorIndex N) (m : Fin M) :
    m ∈ sharedModes i j ↔ i m = j m := by
  simp [sharedModes_def]

/-- Symmetry of `sharedModes`. -/
theorem sharedModes_symm {M : ℕ} {N : Fin M → ℕ} (i j : TensorIndex N) :
    sharedModes i j = sharedModes j i := by
  ext m; simp [eq_comm]

/-- `sharedModes i j = Finset.univ` if and only if `i = j`. -/
@[simp]
theorem sharedModes_eq_univ_iff {M : ℕ} {N : Fin M → ℕ} (i j : TensorIndex N) :
    sharedModes i j = Finset.univ ↔ i = j := by
  simp [Finset.ext_iff, funext_iff]

/-- If `sharedModes i j ≠ Finset.univ`, then `i ≠ j`. -/
theorem ne_of_sharedModes_ne_univ {M : ℕ} {N : Fin M → ℕ} {i j : TensorIndex N}
    (h : sharedModes i j ≠ Finset.univ) : i ≠ j :=
  fun heq ↦ h ((sharedModes_eq_univ_iff i j).mpr heq)

/-- If `S ⊂ Finset.univ` and `sharedModes i j = S`, then `i ≠ j`. -/
theorem ne_of_sharedModes_ssubset {M : ℕ} {N : Fin M → ℕ} {i j : TensorIndex N}
    {S : Finset (Fin M)} (hS : S ⊂ Finset.univ) (hij : sharedModes i j = S) : i ≠ j :=
  ne_of_sharedModes_ne_univ (by rw [hij]; exact hS.ne)

/-- Predicate stating that multi-indices `i, j` share exactly the mode subset `S`. -/
def IsExactSharing {M : ℕ} {N : Fin M → ℕ} (S : Finset (Fin M))
    (i j : TensorIndex N) : Prop :=
  sharedModes i j = S

theorem isExactSharing_def {M : ℕ} {N : Fin M → ℕ} (S : Finset (Fin M))
    (i j : TensorIndex N) : IsExactSharing S i j ↔ sharedModes i j = S := by rfl

@[simp, grind =]
theorem isExactSharing_iff {M : ℕ} {N : Fin M → ℕ} {S : Finset (Fin M)}
    {i j : TensorIndex N} : IsExactSharing S i j ↔ ∀ m : Fin M, i m = j m ↔ m ∈ S := by
  simp [isExactSharing_def, Finset.ext_iff]

/-- Whenever every mode dimension is at least `2`, every subset `S : Finset (Fin M)` is realized
as the exact shared-mode set of a pair of multi-indices. -/
theorem exists_pair_sharedModes {M : ℕ} {N : Fin M → ℕ} (hN : ∀ m, 2 ≤ N m)
    (S : Finset (Fin M)) : ∃ i j : TensorIndex N, IsExactSharing S i j := by
  classical
  refine ⟨fun m ↦ ⟨0, by have := hN m; omega⟩,
    fun m ↦ if m ∈ S then ⟨0, by have := hN m; omega⟩ else ⟨1, by have := hN m; omega⟩, ?_⟩
  rw [isExactSharing_iff]
  intro m
  by_cases hm : m ∈ S
  · simp [hm]
  · simp [hm]

end SharedModes

/-! ### 2. Conditional observation model and covariance reduction -/

section ObservationModel

/-- The `σ`-algebra generated by the random rate tensor `η`. -/
@[instance_reducible]
noncomputable def rateSigmaAlg {Ω : Type*} {M : ℕ} {N : Fin M → ℕ}
    (η : TensorIndex N → Ω → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω i ↦ η i ω) inferInstance

theorem rateSigmaAlg_def {Ω : Type*} {M : ℕ} {N : Fin M → ℕ}
    (η : TensorIndex N → Ω → ℝ) :
    rateSigmaAlg η = MeasurableSpace.comap (fun ω i ↦ η i ω) inferInstance := by rfl

/-- If each entry `η i` is measurable, then `rateSigmaAlg η` is a sub-`σ`-algebra of the
ambient measurable space on `Ω`. -/
theorem rateSigmaAlg_le {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {N : Fin M → ℕ}
    {η : TensorIndex N → Ω → ℝ} (hη : ∀ i, Measurable (η i)) :
    rateSigmaAlg η ≤ ‹MeasurableSpace Ω› :=
  Measurable.comap_le (measurable_pi_iff.mpr hη)

/-- Conditional observation tensor model (Definition `def:setting`): given a rate tensor `η`,
the observations `Y i` are conditionally independent given `η`, with conditional mean `η i`
and conditional variance `φ (η i)`. -/
structure IsCondObsTensor {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} {N : Fin M → ℕ}
    (η Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ) : Prop where
  measurable_rate : ∀ i, Measurable (η i)
  measurable_obs : ∀ i, Measurable (Y i)
  memLp_rate : ∀ i, MemLp (η i) 2 P
  memLp_obs : ∀ i, MemLp (Y i) 2 P
  condIndep : iCondIndepFun (rateSigmaAlg η) (rateSigmaAlg_le measurable_rate) Y P
  condExp_eq_rate : ∀ i, P[Y i | rateSigmaAlg η] =ᵐ[P] η i
  condVar_eq : ∀ i, Var[Y i; P | rateSigmaAlg η] =ᵐ[P] fun ω ↦ φ (η i ω)

/-- Under conditional independence `CondIndepFun m hm f g P` of square-integrable real random
variables `f, g`, the conditional expectation of their product factors a.e. as the product of
their conditional expectations. -/
theorem condExp_mul_ae_eq_mul_of_condIndepFun {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {hm : m ≤ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_mem : MemLp f 2 P) (hg_mem : MemLp g 2 P)
    (hfg : CondIndepFun m hm f g P) :
    P[f * g | m] =ᵐ[P] P[f | m] * P[g | m] := by
  have hfg_int : Integrable (f * g) P := hf_mem.integrable_mul hg_mem
  have hf_int : Integrable f P := hf_mem.integrable one_le_two
  have hg_int : Integrable g P := hg_mem.integrable one_le_two
  have hker := (condIndepFun_iff_map_prod_eq_prod_map_map hf_meas hg_meas).mp hfg
  have hker_ae : ∀ᵐ ω ∂P,
      (condExpKernel P m).map (fun x ↦ (f x, g x)) ω =
        ((condExpKernel P m).map f ω).prod ((condExpKernel P m).map g ω) := by
    have htrim : (fun ω ↦ (condExpKernel P m).map (fun x ↦ (f x, g x)) ω) =ᵐ[P.trim hm]
        fun ω ↦ ((condExpKernel P m).map f ω).prod ((condExpKernel P m).map g ω) := by
      filter_upwards [hker] with ω hω
      simpa [Kernel.prod_apply] using hω
    exact ae_eq_of_ae_eq_trim htrim
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm hfg_int,
    condExp_ae_eq_integral_condExpKernel hm hf_int,
    condExp_ae_eq_integral_condExpKernel hm hg_int,
    hker_ae] with ω hCEfg hCEf hCEg hMap
  simp only [Pi.mul_apply] at hCEfg ⊢
  rw [hCEfg, hCEf, hCEg]
  have hprod_eq : ∫ y, f y * g y ∂(condExpKernel P m ω) =
      ∫ p : ℝ × ℝ, p.1 * p.2 ∂((condExpKernel P m).map (fun x ↦ (f x, g x)) ω) := by
    rw [Kernel.map_apply _ (hf_meas.prodMk hg_meas)]
    exact (integral_map (hf_meas.prodMk hg_meas).aemeasurable
      (measurable_fst.mul measurable_snd).aestronglyMeasurable).symm
  have hleft : ∫ y, f y ∂(condExpKernel P m ω) =
      ∫ x : ℝ, x ∂((condExpKernel P m).map f ω) := by
    rw [Kernel.map_apply _ hf_meas]
    exact (integral_map hf_meas.aemeasurable aestronglyMeasurable_id).symm
  have hright : ∫ y, g y ∂(condExpKernel P m ω) =
      ∫ x : ℝ, x ∂((condExpKernel P m).map g ω) := by
    rw [Kernel.map_apply _ hg_meas]
    exact (integral_map hg_meas.aemeasurable aestronglyMeasurable_id).symm
  rw [hprod_eq, hMap, integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y), hleft, hright]

/-- Marginal expectation of every observation equals the marginal expectation of its rate. -/
theorem IsCondObsTensor.obsMean_eq_rateMean {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {N : Fin M → ℕ}
    {η Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (h : IsCondObsTensor P η Y φ) (i : TensorIndex N) :
    ∫ ω, Y i ω ∂P = ∫ ω, η i ω ∂P := by
  have hm := rateSigmaAlg_le h.measurable_rate
  have hint := integral_condExp (μ := P) (m := rateSigmaAlg η) (f := Y i) hm
  rw [← hint]
  exact integral_congr_ae (h.condExp_eq_rate i)

/-- Under `IsCondObsTensor`, conditional covariance between distinct entries `i ≠ j` vanishes a.e.,
so their observable covariance equals the covariance of the latent rates:
`Cov(Y_i, Y_j) = Cov(η_i, η_j)`. -/
theorem IsCondObsTensor.obsCov_eq_rateCov {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {N : Fin M → ℕ} {η Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (h : IsCondObsTensor P η Y φ) {i j : TensorIndex N} (hij : i ≠ j) :
    cov[Y i, Y j; P] = cov[η i, η j; P] := by
  have hm := rateSigmaAlg_le h.measurable_rate
  have hCI : CondIndepFun (rateSigmaAlg η) hm (Y i) (Y j) P := h.condIndep.condIndepFun hij
  have hmul : P[Y i * Y j | rateSigmaAlg η] =ᵐ[P]
      P[Y i | rateSigmaAlg η] * P[Y j | rateSigmaAlg η] :=
    condExp_mul_ae_eq_mul_of_condIndepFun
      (h.measurable_obs i) (h.measurable_obs j) (h.memLp_obs i) (h.memLp_obs j) hCI
  have hcc0 : cov[Y i, Y j; P | rateSigmaAlg η] =ᵐ[P] 0 := by
    filter_upwards [condCov_ae_eq_condExp_mul_sub_mul_condExp hm (h.memLp_obs i) (h.memLp_obs j),
      hmul] with ω hcc hprod
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.mul_apply] at hcc hprod ⊢
    rw [hcc, hprod, sub_self]
  have htot := integral_condCov_add_covariance_condExp hm (h.memLp_obs i) (h.memLp_obs j)
  have hint0 : P[cov[Y i, Y j; P | rateSigmaAlg η]] = 0 := by
    rw [integral_congr_ae hcc0]
    simp
  rw [hint0, zero_add] at htot
  rw [← htot]
  exact TauCeti.covariance_congr_ae (h.condExp_eq_rate i) (h.condExp_eq_rate j)

/-- Law of total variance for `IsCondObsTensor`:
`Var(Y_i) = E[φ(η_i)] + Var(η_i)`. -/
theorem IsCondObsTensor.obsVar_eq_rateVar_add_expectedCondVar {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {N : Fin M → ℕ}
    {η Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (h : IsCondObsTensor P η Y φ) (i : TensorIndex N) :
    Var[Y i; P] = (∫ ω, φ (η i ω) ∂P) + Var[η i; P] := by
  have hm := rateSigmaAlg_le h.measurable_rate
  have htot := integral_condCov_add_covariance_condExp hm (h.memLp_obs i) (h.memLp_obs i)
  rw [condCov_self, covariance_self (h.measurable_obs i).aemeasurable] at htot
  have h1 : P[Var[Y i; P | rateSigmaAlg η]] = ∫ ω, φ (η i ω) ∂P :=
    integral_congr_ae (h.condVar_eq i)
  have h2 : cov[P[Y i | rateSigmaAlg η], P[Y i | rateSigmaAlg η]; P] = Var[η i; P] := by
    rw [TauCeti.covariance_congr_ae (h.condExp_eq_rate i) (h.condExp_eq_rate i),
      covariance_self (h.measurable_rate i).aemeasurable]
  rw [← htot, h1, h2]

end ObservationModel

/-! ### 3. Pure interaction terms and Möbius inversion -/

section MobiusPureTerms

/-- Helper: for `T ⊆ S`, `(-1 : ℝ) ^ (S.card - T.card) = (-1 : ℝ) ^ (S.card + T.card)`. -/
theorem neg_one_pow_card_sub_eq_add {α : Type*} {S T : Finset α} (hTS : T ⊆ S) :
    (-1 : ℝ) ^ (S.card - T.card) = (-1 : ℝ) ^ (S.card + T.card) := by
  have hle : T.card ≤ S.card := Finset.card_le_card hTS
  have h2 : (-1 : ℝ) ^ (2 * T.card) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℝ) ^ (S.card - T.card)
      = (-1 : ℝ) ^ (S.card - T.card) * (-1 : ℝ) ^ (2 * T.card) := by rw [h2, mul_one]
    _ = (-1 : ℝ) ^ (S.card - T.card + 2 * T.card) := (pow_add _ _ _).symm
    _ = (-1 : ℝ) ^ (S.card + T.card) := by
      rw [show S.card - T.card + 2 * T.card = S.card + T.card by omega]

/-- Pure interaction term `v_S` obtained from total covariances `C : Finset α → ℝ`
via Boolean-lattice inclusion-exclusion (Möbius inversion):
`v_S = ∑_{T ⊆ S} (-1)^{|S| - |T|} C_T`. -/
def pureTerm {α : Type*} (C : Finset α → ℝ) (S : Finset α) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * C T

theorem pureTerm_def {α : Type*} (C : Finset α → ℝ) (S : Finset α) :
    pureTerm C S = ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * C T := by rfl

@[simp]
theorem pureTerm_empty {α : Type*} (C : Finset α → ℝ) :
    pureTerm C ∅ = C ∅ := by
  simp [pureTerm_def]

@[simp]
theorem pureTerm_singleton {α : Type*} (C : Finset α → ℝ) (a : α) :
    pureTerm C {a} = C {a} - C ∅ := by
  classical
  have hps : ({a} : Finset α).powerset = {∅, {a}} := by
    rw [show ({a} : Finset α) = insert a ∅ from rfl, Finset.powerset_insert,
      Finset.powerset_empty]
    ext T
    simp
  rw [pureTerm_def, hps]
  have hne : (∅ : Finset α) ≠ {a} := (Finset.singleton_ne_empty a).symm
  rw [Finset.sum_pair hne]
  simp only [Finset.card_singleton, Finset.card_empty, tsub_zero, tsub_self, pow_one, pow_zero,
    one_mul]
  ring

theorem pureTerm_pair {α : Type*} [DecidableEq α] (C : Finset α → ℝ) {a b : α} (hab : a ≠ b) :
    pureTerm C ({a, b} : Finset α) = C {a, b} - C {a} - C {b} + C ∅ := by
  have hpb : ({b} : Finset α).powerset = {∅, {b}} := by
    rw [show ({b} : Finset α) = insert b ∅ from rfl, Finset.powerset_insert,
      Finset.powerset_empty]
    ext T
    simp
  rw [pureTerm_def, Finset.powerset_insert, hpb]
  have hne0b : (∅ : Finset α) ≠ {b} := (Finset.singleton_ne_empty b).symm
  have hneaa : ({a} : Finset α) ≠ {a, b} := fun h ↦ by
    have hb : b ∈ ({a} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    exact hab (Finset.mem_singleton.mp hb).symm
  have hdisj : Disjoint ({∅, {b}} : Finset (Finset α)) (Finset.image (insert a) {∅, {b}}) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
    have haT : a ∈ insert a U := Finset.mem_insert_self a U
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT1
    rcases hT1 with h1 | h1
    · rw [h1] at haT; exact Finset.notMem_empty a haT
    · rw [h1] at haT; exact hab (Finset.mem_singleton.mp haT)
  have him : Finset.image (insert a) ({∅, {b}} : Finset (Finset α)) = {{a}, {a, b}} := by
    ext T
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨U, rfl | rfl, rfl⟩
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨∅, Or.inl rfl, rfl⟩
      · exact ⟨{b}, Or.inr rfl, rfl⟩
  rw [Finset.sum_union hdisj, him, Finset.sum_pair hne0b, Finset.sum_pair hneaa]
  have hc2 : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
  simp only [hc2, Finset.card_empty, Finset.card_singleton, tsub_zero, tsub_self,
    show 2 - 1 = 1 by rfl, pow_zero, pow_one, one_mul, neg_one_sq]
  ring

theorem pureTerm_eq_sum_add {α : Type*} (C : Finset α → ℝ) (S : Finset α) :
    pureTerm C S = ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card + T.card) * C T := by
  rw [pureTerm_def]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [neg_one_pow_card_sub_eq_add (Finset.mem_powerset.mp hT)]

/-- General Boolean-lattice Möbius inversion equivalence over `Finset α`:
`∀ S, C S = ∑ T ∈ S.powerset, v T` iff `∀ S, v S = pureTerm C S`. -/
theorem cov_eq_sum_pureTerm_iff {α : Type*} (C v : Finset α → ℝ) :
    (∀ S, C S = ∑ T ∈ S.powerset, v T) ↔ (∀ S, v S = pureTerm C S) := by
  have hmob := Finset.sum_powerset_mobius_iff (R := ℝ) v C
  simp only [smul_eq_mul] at hmob
  refine hmob.trans ⟨fun h S ↦ ?_, fun h S ↦ ?_⟩
  · rw [h S, pureTerm_eq_sum_add]
  · rw [← pureTerm_eq_sum_add, h S]

/-- Nonempty-subset Möbius inversion equivalence (Definition `def:covariances`), assuming
`v ∅ = 0`: `C_S = ∑_{∅ ≠ T ⊆ S} v_T` iff `v_S = pureTerm C S` for all `S` (which in turn forces
`C ∅ = 0`). -/
theorem cov_eq_sum_nonempty_pureTerm_iff {α : Type*} {C v : Finset α → ℝ}
    (hv0 : v ∅ = 0) :
    (∀ S, C S = ∑ T ∈ S.powerset.filter Finset.Nonempty, v T) ↔
      (∀ S, v S = pureTerm C S) := by
  have hsum : ∀ S : Finset α,
      ∑ T ∈ S.powerset, v T = ∑ T ∈ S.powerset.filter Finset.Nonempty, v T := by
    intro S
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset Finset.Nonempty v]
    have hnot : (∑ T ∈ S.powerset.filter (fun T ↦ ¬ T.Nonempty), v T) = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [Finset.mem_filter] at hT
      rw [Finset.not_nonempty_iff_eq_empty.mp hT.2, hv0]
    rw [hnot, add_zero]
  constructor
  · intro h
    refine (cov_eq_sum_pureTerm_iff C v).mp fun S ↦ ?_
    rw [hsum S, h S]
  · intro h S
    have hfull := (cov_eq_sum_pureTerm_iff C v).mpr h S
    rw [hsum S] at hfull
    exact hfull

/-- Recovering `v_S = pureTerm C S` directly from a representation
`∀ S, C S = ∑_{∅ ≠ T ⊆ S} v_T` on nonempty `S`. -/
theorem pureTerm_of_eq_sum_nonempty {α : Type*} {C v : Finset α → ℝ}
    (h : ∀ S, C S = ∑ T ∈ S.powerset.filter Finset.Nonempty, v T)
    {S : Finset α} (hS : S.Nonempty) : pureTerm C S = v S := by
  let v' : Finset α → ℝ := fun T ↦ if T.Nonempty then v T else 0
  have hv'0 : v' ∅ = 0 := by simp [v']
  have h' : ∀ T, C T = ∑ U ∈ T.powerset.filter Finset.Nonempty, v' U := by
    intro T
    rw [h T]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [Finset.mem_filter] at hU
    simp [v', hU.2]
  have hmob := ((cov_eq_sum_nonempty_pureTerm_iff hv'0).mp h') S
  simpa [v', hS] using hmob.symm

end MobiusPureTerms

/-! ### 4. General factor-product expectation and exponent-counting lemma -/

section FactorProductMoments

/-- Prior assumption for a generic factorized tensor model
`η_i = ∑_{β ∈ K} ∏_{p ∈ ιP} θ p (idxMap p i β)`:
entries `θ p a` are measurable, square-integrable, mutually independent across `(p, a)`,
with group-specific mean `μ p` and variance `σSq p`. -/
structure IsFactorPrior {Ω ιP : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ιA : ιP → Type*) (θ : (p : ιP) → ιA p → Ω → ℝ)
    (μ σSq : ιP → ℝ) : Prop where
  measurable : ∀ p a, Measurable (θ p a)
  memLp : ∀ p a, MemLp (θ p a) 2 P
  indep : iIndepFun (fun (pa : Σ p : ιP, ιA p) ↦ θ pa.1 pa.2) P
  mean_eq : ∀ p a, ∫ ω, θ p a ω ∂P = μ p
  var_eq : ∀ p a, Var[θ p a; P] = σSq p

/-- Generic rate tensor constructed from latent factor entries `θ`, latent domain `K`, and
index projection `idxMap`. -/
def rateOfFactors {Ω ιP K : Type*} [Fintype ιP] [Fintype K]
    {M : ℕ} {N : Fin M → ℕ} {ιA : ιP → Type*}
    (θ : (p : ιP) → ιA p → Ω → ℝ)
    (idxMap : (p : ιP) → TensorIndex N → K → ιA p)
    (i : TensorIndex N) (ω : Ω) : ℝ :=
  ∑ β : K, ∏ p : ιP, θ p (idxMap p i β) ω

theorem rateOfFactors_def {Ω ιP K : Type*} [Fintype ιP] [Fintype K]
    {M : ℕ} {N : Fin M → ℕ} {ιA : ιP → Type*}
    (θ : (p : ιP) → ιA p → Ω → ℝ)
    (idxMap : (p : ιP) → TensorIndex N → K → ιA p)
    (i : TensorIndex N) (ω : Ω) :
    rateOfFactors θ idxMap i ω = ∑ β : K, ∏ p : ιP, θ p (idxMap p i β) ω := by rfl

section FactorProductHelpers

variable {Ω ιP : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ιA : ιP → Type*}
  {θ : (p : ιP) → ιA p → Ω → ℝ} {μ σSq : ιP → ℝ}

private lemma memLp_finset_prod_factors (hθ : IsFactorPrior P ιA θ μ σSq)
    (s : Finset ιP) (a : (p : ιP) → ιA p) :
    MemLp (fun ω ↦ ∏ p ∈ s, θ p (a p) ω) 2 P := by
  classical
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∏ p ∈ s, θ p (a p) ω) P :=
    (Finset.measurable_fun_prod s fun p _ ↦ hθ.measurable p (a p)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hsq : (fun ω ↦ (∏ q ∈ insert p s, θ q (a q) ω) ^ 2) =
        fun ω ↦ (θ p (a p) ω ^ 2) * (∏ q ∈ s, θ q (a q) ω) ^ 2 := by
      ext ω
      rw [Finset.prod_insert hp, mul_pow]
    rw [hsq]
    let T₁ : Finset (Σ q : ιP, ιA q) := {⟨p, a p⟩}
    let T₂ : Finset (Σ q : ιP, ιA q) := s.image (fun q ↦ ⟨q, a q⟩)
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨q, hqs, hqp⟩
      have hq : q = p := congr_arg Sigma.fst hqp
      exact hp (hq ▸ hqs)
    have hind := hθ.indep.indepFun_finset T₁ T₂ hdisj (fun pa ↦ hθ.measurable pa.1 pa.2)
    have hf : (fun ω ↦ θ p (a p) ω ^ 2) =
        (fun f : T₁ → ℝ ↦ f ⟨⟨p, a p⟩, Finset.mem_singleton_self _⟩ ^ 2) ∘
          (fun ω (x : T₁) ↦ θ x.1.1 x.1.2 ω) := by
      ext ω; rfl
    have hg : (fun ω ↦ (∏ q ∈ s, θ q (a q) ω) ^ 2) =
        (fun f : T₂ → ℝ ↦
          (∏ q ∈ s.attach, f ⟨⟨q.1, a q.1⟩, Finset.mem_image_of_mem _ q.2⟩) ^ 2) ∘
          (fun ω (x : T₂) ↦ θ x.1.1 x.1.2 ω) := by
      ext ω
      simp only [Function.comp_apply]
      congr 1
      exact (Finset.prod_attach s (fun q ↦ θ q (a q) ω)).symm
    have hmf : Measurable (fun f : T₁ → ℝ ↦ f ⟨⟨p, a p⟩, Finset.mem_singleton_self _⟩ ^ 2) :=
      (measurable_pi_apply _).pow_const 2
    have hmg : Measurable (fun f : T₂ → ℝ ↦
        (∏ q ∈ s.attach, f ⟨⟨q.1, a q.1⟩, Finset.mem_image_of_mem _ q.2⟩) ^ 2) :=
      (Finset.measurable_fun_prod s.attach fun q _ ↦
        measurable_pi_apply
          (⟨⟨q.1, a q.1⟩, Finset.mem_image_of_mem _ q.2⟩ : T₂)).pow_const 2
    have hind' : IndepFun (fun ω ↦ θ p (a p) ω ^ 2)
        (fun ω ↦ (∏ q ∈ s, θ q (a q) ω) ^ 2) P := by
      rw [hf, hg]
      exact hind.comp hmf hmg
    exact hind'.integrable_mul ((hθ.memLp p (a p)).integrable_sq)
      (ih (Finset.measurable_fun_prod s fun q _ ↦ hθ.measurable q (a q)).aestronglyMeasurable)

private lemma integral_finset_prod_factors (hθ : IsFactorPrior P ιA θ μ σSq)
    (s : Finset ιP) (a : (p : ιP) → ιA p) :
    ∫ ω, ∏ p ∈ s, θ p (a p) ω ∂P = ∏ p ∈ s, μ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprod : (fun ω ↦ ∏ q ∈ insert p s, θ q (a q) ω) =
        fun ω ↦ θ p (a p) ω * ∏ q ∈ s, θ q (a q) ω := by
      ext ω; rw [Finset.prod_insert hp]
    rw [hprod, Finset.prod_insert hp]
    let T₁ : Finset (Σ q : ιP, ιA q) := {⟨p, a p⟩}
    let T₂ : Finset (Σ q : ιP, ιA q) := s.image (fun q ↦ ⟨q, a q⟩)
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨q, hqs, hqp⟩
      have hq : q = p := congr_arg Sigma.fst hqp
      exact hp (hq ▸ hqs)
    have hind := hθ.indep.indepFun_finset T₁ T₂ hdisj (fun pa ↦ hθ.measurable pa.1 pa.2)
    have hf : (fun ω ↦ θ p (a p) ω) =
        (fun f : T₁ → ℝ ↦ f ⟨⟨p, a p⟩, Finset.mem_singleton_self _⟩) ∘
          (fun ω (x : T₁) ↦ θ x.1.1 x.1.2 ω) := rfl
    have hg : (fun ω ↦ ∏ q ∈ s, θ q (a q) ω) =
        (fun f : T₂ → ℝ ↦
          ∏ q ∈ s.attach, f ⟨⟨q.1, a q.1⟩, Finset.mem_image_of_mem _ q.2⟩) ∘
          (fun ω (x : T₂) ↦ θ x.1.1 x.1.2 ω) := by
      ext ω
      simp only [Function.comp_apply]
      exact (Finset.prod_attach s (fun q ↦ θ q (a q) ω)).symm
    have hmf : Measurable (fun f : T₁ → ℝ ↦ f ⟨⟨p, a p⟩, Finset.mem_singleton_self _⟩) :=
      measurable_pi_apply _
    have hmg : Measurable (fun f : T₂ → ℝ ↦
        ∏ q ∈ s.attach, f ⟨⟨q.1, a q.1⟩, Finset.mem_image_of_mem _ q.2⟩) :=
      Finset.measurable_fun_prod s.attach fun q _ ↦
        measurable_pi_apply
          (⟨⟨q.1, a q.1⟩, Finset.mem_image_of_mem _ q.2⟩ : T₂)
    have hind' : IndepFun (fun ω ↦ θ p (a p) ω) (fun ω ↦ ∏ q ∈ s, θ q (a q) ω) P := by
      rw [hf, hg]
      exact hind.comp hmf hmg
    rw [hind'.integral_fun_mul_eq_mul_integral (hθ.measurable p (a p)).aestronglyMeasurable
      (Finset.measurable_fun_prod s fun q _ ↦ hθ.measurable q (a q)).aestronglyMeasurable,
      hθ.mean_eq p (a p), ih]

private lemma integral_finset_prod_pair_factors [∀ p, DecidableEq (ιA p)]
    (hθ : IsFactorPrior P ιA θ μ σSq)
    (s : Finset ιP) (a b : (p : ιP) → ιA p) :
    ∫ ω, ∏ p ∈ s, (θ p (a p) ω * θ p (b p) ω) ∂P =
      ∏ p ∈ s, (if a p = b p then μ p ^ 2 + σSq p else μ p ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprod : (fun ω ↦ ∏ q ∈ insert p s, (θ q (a q) ω * θ q (b q) ω)) =
        fun ω ↦ (θ p (a p) ω * θ p (b p) ω) * ∏ q ∈ s, (θ q (a q) ω * θ q (b q) ω) := by
      ext ω; rw [Finset.prod_insert hp]
    rw [hprod, Finset.prod_insert hp]
    let T₁ : Finset (Σ q : ιP, ιA q) := {⟨p, a p⟩, ⟨p, b p⟩}
    let T₂ : Finset (Σ q : ιP, ιA q) := s.biUnion (fun q ↦ {⟨q, a q⟩, ⟨q, b q⟩})
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_biUnion] at hx2
      rcases hx2 with ⟨q, hqs, hxq⟩
      have hfst1 : x.1 = p := by
        simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl <;> rfl
      have hfst2 : x.1 = q := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxq
        rcases hxq with rfl | rfl <;> rfl
      exact hp (hfst1 ▸ hfst2 ▸ hqs)
    have hind := hθ.indep.indepFun_finset T₁ T₂ hdisj (fun pa ↦ hθ.measurable pa.1 pa.2)
    have hf : (fun ω ↦ θ p (a p) ω * θ p (b p) ω) =
        (fun f : T₁ → ℝ ↦
          f ⟨⟨p, a p⟩, Finset.mem_insert_self _ _⟩ *
            f ⟨⟨p, b p⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) ∘
          (fun ω (x : T₁) ↦ θ x.1.1 x.1.2 ω) := rfl
    have hg : (fun ω ↦ ∏ q ∈ s, (θ q (a q) ω * θ q (b q) ω)) =
        (fun f : T₂ → ℝ ↦
          ∏ q ∈ s.attach,
            f ⟨⟨q.1, a q.1⟩, Finset.mem_biUnion.mpr ⟨q.1, q.2, Finset.mem_insert_self _ _⟩⟩ *
            f ⟨⟨q.1, b q.1⟩, Finset.mem_biUnion.mpr
              ⟨q.1, q.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩) ∘
          (fun ω (x : T₂) ↦ θ x.1.1 x.1.2 ω) := by
      ext ω
      simp only [Function.comp_apply]
      exact (Finset.prod_attach s (fun q ↦ θ q (a q) ω * θ q (b q) ω)).symm
    have hmf : Measurable (fun f : T₁ → ℝ ↦
        f ⟨⟨p, a p⟩, Finset.mem_insert_self _ _⟩ *
          f ⟨⟨p, b p⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) :=
      (measurable_pi_apply _).mul (measurable_pi_apply _)
    have hmg : Measurable (fun f : T₂ → ℝ ↦
        ∏ q ∈ s.attach,
          f ⟨⟨q.1, a q.1⟩, Finset.mem_biUnion.mpr ⟨q.1, q.2, Finset.mem_insert_self _ _⟩⟩ *
          f ⟨⟨q.1, b q.1⟩, Finset.mem_biUnion.mpr
            ⟨q.1, q.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩) :=
      Finset.measurable_fun_prod s.attach fun q _ ↦
        (measurable_pi_apply
          (⟨⟨q.1, a q.1⟩, Finset.mem_biUnion.mpr
            ⟨q.1, q.2, Finset.mem_insert_self _ _⟩⟩ : T₂)).mul
          (measurable_pi_apply
            (⟨⟨q.1, b q.1⟩, Finset.mem_biUnion.mpr
              ⟨q.1, q.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩ : T₂))
    have hind' : IndepFun (fun ω ↦ θ p (a p) ω * θ p (b p) ω)
        (fun ω ↦ ∏ q ∈ s, (θ q (a q) ω * θ q (b q) ω)) P := by
      rw [hf, hg]
      exact hind.comp hmf hmg
    have hm1 : AEStronglyMeasurable (fun ω ↦ θ p (a p) ω * θ p (b p) ω) P :=
      ((hθ.measurable p (a p)).mul (hθ.measurable p (b p))).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun ω ↦ ∏ q ∈ s, (θ q (a q) ω * θ q (b q) ω)) P :=
      (Finset.measurable_fun_prod s fun q _ ↦
        (hθ.measurable q (a q)).mul (hθ.measurable q (b q))).aestronglyMeasurable
    rw [hind'.integral_fun_mul_eq_mul_integral hm1 hm2, ih]
    congr 1
    by_cases hab : a p = b p
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hab)), ← hab]
      have hvar := variance_eq_sub (hθ.memLp p (a p))
      rw [hθ.var_eq p (a p), hθ.mean_eq p (a p)] at hvar
      have hsq : ∫ ω, θ p (a p) ω * θ p (a p) ω ∂P = ∫ ω, (θ p (a p) ^ 2) ω ∂P := by
        congr 1; ext ω; simp [sq]
      rw [hsq]
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hab h))]
      have hne : (⟨p, a p⟩ : Σ q : ιP, ιA q) ≠ ⟨p, b p⟩ := by
        intro heq
        injection heq with _ h2
        exact hab h2
      have hind_ab := hθ.indep.indepFun hne
      rw [hind_ab.integral_fun_mul_eq_mul_integral
        (hθ.measurable p (a p)).aestronglyMeasurable
        (hθ.measurable p (b p)).aestronglyMeasurable,
        hθ.mean_eq p (a p), hθ.mean_eq p (b p), sq]

end FactorProductHelpers

/-- Measurability of `rateOfFactors` for every multi-index `i`. -/
theorem measurable_rateOfFactors {Ω ιP K : Type*} [MeasurableSpace Ω]
    [Fintype ιP] [Fintype K] {M : ℕ} {N : Fin M → ℕ} {ιA : ιP → Type*}
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : (p : ιP) → ιA p → Ω → ℝ} {μ σSq : ιP → ℝ}
    (hθ : IsFactorPrior P ιA θ μ σSq)
    (idxMap : (p : ιP) → TensorIndex N → K → ιA p) (i : TensorIndex N) :
    Measurable (rateOfFactors θ idxMap i) := by
  unfold rateOfFactors
  exact Finset.measurable_sum _ fun β _ ↦ Finset.measurable_prod _ fun p _ ↦
    hθ.measurable p (idxMap p i β)

/-- Square-integrability (`MemLp 2`) of `rateOfFactors` for every multi-index `i`. -/
theorem memLp_rateOfFactors {Ω ιP K : Type*} [MeasurableSpace Ω]
    [Fintype ιP] [Fintype K] {M : ℕ} {N : Fin M → ℕ}
    {ιA : ιP → Type*}
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : (p : ιP) → ιA p → Ω → ℝ} {μ σSq : ιP → ℝ}
    (hθ : IsFactorPrior P ιA θ μ σSq)
    (idxMap : (p : ιP) → TensorIndex N → K → ιA p) (i : TensorIndex N) :
    MemLp (rateOfFactors θ idxMap i) 2 P := by
  rw [show rateOfFactors θ idxMap i = fun ω ↦ ∑ β : K, ∏ p : ιP, θ p (idxMap p i β) ω by
    ext ω; rw [rateOfFactors_def]]
  exact memLp_finsetSum Finset.univ fun β _ ↦
    memLp_finset_prod_factors hθ Finset.univ (fun p ↦ idxMap p i β)

/-- Mean of `rateOfFactors` (Proposition `prop:polynomial_moments`, first-moment part):
`E[η_i] = |K| * ∏_p μ_p`. -/
theorem general_rateMean {Ω ιP K : Type*} [MeasurableSpace Ω]
    [Fintype ιP] [Fintype K] {M : ℕ} {N : Fin M → ℕ}
    {ιA : ιP → Type*}
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : (p : ιP) → ιA p → Ω → ℝ} {μ σSq : ιP → ℝ}
    (hθ : IsFactorPrior P ιA θ μ σSq)
    (idxMap : (p : ιP) → TensorIndex N → K → ιA p) (i : TensorIndex N) :
    ∫ ω, rateOfFactors θ idxMap i ω ∂P = (Fintype.card K : ℝ) * ∏ p : ιP, μ p := by
  simp_rw [rateOfFactors_def]
  rw [integral_finsetSum]
  · simp_rw [integral_finset_prod_factors hθ Finset.univ]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro β _
    exact (memLp_finset_prod_factors hθ Finset.univ _).integrable one_le_two

/-- **Exponent-counting and polynomial covariance decomposition**
(Proposition `prop:polynomial_moments` and Appendix A.1 Lemma `lem:counting`):
For any generic factorized rate tensor `η_i = ∑_{β ∈ K} ∏_p θ^{(p)}_{idxMap p i β}` and any
pair of multi-indices `(i, j)`,
`Cov(η_i, η_j) = ∑_{∅ ≠ T ⊆ ιP} count(T, i, j) * (∏_{p ∈ T} σ_p^2) * (∏_{p ∉ T} μ_p^2)`,
where `count(T, i, j)` is the number of `(β, β') ∈ K × K` satisfying
`∀ p ∈ T, idxMap p i β = idxMap p j β'`. -/
theorem general_rateCov_eq_sum_nonempty {Ω ιP K : Type*} [MeasurableSpace Ω]
    [Fintype ιP] [Fintype K] [DecidableEq ιP] {M : ℕ} {N : Fin M → ℕ}
    {ιA : ιP → Type*} [∀ p, DecidableEq (ιA p)]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : (p : ιP) → ιA p → Ω → ℝ} {μ σSq : ιP → ℝ}
    (hθ : IsFactorPrior P ιA θ μ σSq)
    (idxMap : (p : ιP) → TensorIndex N → K → ιA p) (i j : TensorIndex N) :
    cov[rateOfFactors θ idxMap i, rateOfFactors θ idxMap j; P] =
      ∑ T ∈ (Finset.univ : Finset ιP).powerset.filter Finset.Nonempty,
        ((∑ β : K, ∑ β' : K, if ∀ p ∈ T, idxMap p i β = idxMap p j β' then (1 : ℝ) else 0) *
          (∏ p ∈ T, σSq p) * ∏ p ∈ Finset.univ \ T, μ p ^ 2) := by
  have hmi := memLp_rateOfFactors hθ idxMap i
  have hmj := memLp_rateOfFactors hθ idxMap j
  rw [covariance_eq_sub hmi hmj, general_rateMean hθ idxMap i, general_rateMean hθ idxMap j]
  have hprod_expand :
      P[rateOfFactors θ idxMap i * rateOfFactors θ idxMap j] =
        ∑ β : K, ∑ β' : K,
          ∏ p : ιP, (if idxMap p i β = idxMap p j β' then μ p ^ 2 + σSq p else μ p ^ 2) := by
    have hfun : (fun ω ↦ (rateOfFactors θ idxMap i * rateOfFactors θ idxMap j) ω) =
        fun ω ↦ ∑ β : K, ∑ β' : K,
          ∏ p : ιP, θ p (idxMap p i β) ω * θ p (idxMap p j β') ω := by
      ext ω
      simp only [Pi.mul_apply, rateOfFactors_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β' _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
    change ∫ ω, (rateOfFactors θ idxMap i * rateOfFactors θ idxMap j) ω ∂P = _
    rw [hfun, integral_finsetSum]
    · refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun β' _ ↦ ?_
        exact integral_finset_prod_pair_factors hθ Finset.univ
          (fun p ↦ idxMap p i β) (fun p ↦ idxMap p j β')
      · intro β' _
        have hmem1 := memLp_finset_prod_factors hθ Finset.univ (fun p ↦ idxMap p i β)
        have hmem2 := memLp_finset_prod_factors hθ Finset.univ (fun p ↦ idxMap p j β')
        have hmul_eq : (fun ω ↦ ∏ p : ιP, θ p (idxMap p i β) ω * θ p (idxMap p j β') ω) =
            (fun ω ↦ ∏ p : ιP, θ p (idxMap p i β) ω) *
              (fun ω ↦ ∏ p : ιP, θ p (idxMap p j β') ω) := by
          ext ω; simp [Finset.prod_mul_distrib]
        rw [hmul_eq]
        exact hmem1.integrable_mul hmem2
    · intro β _
      refine integrable_finsetSum _ fun β' _ ↦ ?_
      have hmem1 := memLp_finset_prod_factors hθ Finset.univ (fun p ↦ idxMap p i β)
      have hmem2 := memLp_finset_prod_factors hθ Finset.univ (fun p ↦ idxMap p j β')
      have hmul_eq : (fun ω ↦ ∏ p : ιP, θ p (idxMap p i β) ω * θ p (idxMap p j β') ω) =
          (fun ω ↦ ∏ p : ιP, θ p (idxMap p i β) ω) *
            (fun ω ↦ ∏ p : ιP, θ p (idxMap p j β') ω) := by
        ext ω; simp [Finset.prod_mul_distrib]
      rw [hmul_eq]
      exact hmem1.integrable_mul hmem2
  rw [hprod_expand]
  have hite : ∀ β β' : K,
      (∏ p : ιP, if idxMap p i β = idxMap p j β' then μ p ^ 2 + σSq p else μ p ^ 2) =
        ∑ T ∈ (Finset.univ : Finset ιP).powerset,
          (if ∀ p ∈ T, idxMap p i β = idxMap p j β' then (1 : ℝ) else 0) *
            (∏ p ∈ T, σSq p) * ∏ p ∈ Finset.univ \ T, μ p ^ 2 := by
    intro β β'
    have hsplit : ∀ p : ιP,
        (if idxMap p i β = idxMap p j β' then μ p ^ 2 + σSq p else μ p ^ 2) =
          (if idxMap p i β = idxMap p j β' then σSq p else 0) + μ p ^ 2 := by
      intro p; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hT : ∀ p ∈ T, idxMap p i β = idxMap p j β'
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hT)), one_mul]
      congr 1
      exact Finset.prod_congr rfl fun p hp ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hT p hp)))
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hT h)), zero_mul, zero_mul]
      push Not at hT
      rcases hT with ⟨p, hpT, hpne⟩
      rw [Finset.prod_eq_zero hpT (ite_eq_right_iff.mpr (fun h ↦ False.elim (hpne h))), zero_mul]
  simp_rw [hite]
  have hswap :
      (∑ β : K, ∑ β' : K, ∑ T ∈ (Finset.univ : Finset ιP).powerset,
        (if ∀ p ∈ T, idxMap p i β = idxMap p j β' then (1 : ℝ) else 0) *
          (∏ p ∈ T, σSq p) * ∏ p ∈ Finset.univ \ T, μ p ^ 2) =
      (∑ T ∈ (Finset.univ : Finset ιP).powerset,
        (∑ β : K, ∑ β' : K, if ∀ p ∈ T, idxMap p i β = idxMap p j β' then (1 : ℝ) else 0) *
          (∏ p ∈ T, σSq p) * ∏ p ∈ Finset.univ \ T, μ p ^ 2) := by
    trans ∑ β : K, ∑ T ∈ (Finset.univ : Finset ιP).powerset, ∑ β' : K,
        (if ∀ p ∈ T, idxMap p i β = idxMap p j β' then (1 : ℝ) else 0) *
          (∏ p ∈ T, σSq p) * ∏ p ∈ Finset.univ \ T, μ p ^ 2
    · exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      simp_rw [← Finset.sum_mul]
  rw [hswap, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ιP).powerset
    Finset.Nonempty]
  have hempty :
      (∑ T ∈ (Finset.univ : Finset ιP).powerset.filter (fun T ↦ ¬ T.Nonempty),
        (∑ β : K, ∑ β' : K, if ∀ p ∈ T, idxMap p i β = idxMap p j β' then (1 : ℝ) else 0) *
          (∏ p ∈ T, σSq p) * ∏ p ∈ Finset.univ \ T, μ p ^ 2) =
      ((Fintype.card K : ℝ) * ∏ p : ιP, μ p) * ((Fintype.card K : ℝ) * ∏ p : ιP, μ p) := by
    have hfilt : (Finset.univ : Finset ιP).powerset.filter (fun T ↦ ¬ T.Nonempty) = {∅} := by
      ext T
      simp [Finset.not_nonempty_iff_eq_empty]
    rw [hfilt, Finset.sum_singleton]
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.prod_empty,
      Finset.sdiff_empty, Finset.prod_pow]
    ring
  rw [hempty, add_sub_cancel_right]

/-- Rate variance as a polynomial in `(r_p, μ_p^2, σ_p^2)` (Proposition `prop:polynomial_moments`):
specialization of `general_rateCov_eq_sum_nonempty` to `i = j`. -/
theorem general_rateVar_eq_sum_nonempty {Ω ιP K : Type*} [MeasurableSpace Ω]
    [Fintype ιP] [Fintype K] [DecidableEq ιP] {M : ℕ} {N : Fin M → ℕ}
    {ιA : ιP → Type*} [∀ p, DecidableEq (ιA p)]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : (p : ιP) → ιA p → Ω → ℝ} {μ σSq : ιP → ℝ}
    (hθ : IsFactorPrior P ιA θ μ σSq)
    (idxMap : (p : ιP) → TensorIndex N → K → ιA p) (i : TensorIndex N) :
    Var[rateOfFactors θ idxMap i; P] =
      ∑ T ∈ (Finset.univ : Finset ιP).powerset.filter Finset.Nonempty,
        ((∑ β : K, ∑ β' : K, if ∀ p ∈ T, idxMap p i β = idxMap p i β' then (1 : ℝ) else 0) *
          (∏ p ∈ T, σSq p) * ∏ p ∈ Finset.univ \ T, μ p ^ 2) := by
  rw [← covariance_self (measurable_rateOfFactors hθ idxMap i).aemeasurable]
  exact general_rateCov_eq_sum_nonempty hθ idxMap i i

end FactorProductMoments

/-! ### 5. The log-linear system and principle of rank identifiability -/

section LogLinearIdentifiability

/-- A log-linear moment system `A *ᵥ (Sum.elim x_r x_nuis) = b` (Definition `def:log_linear_system`)
separating the `R` log-rank variables `x_r : Fin R → ℝ` from `K` nuisance log-moment variables
`x_nuis : Fin K → ℝ`. -/
structure LogLinearSystem (m R K : ℕ) where
  /-- Design matrix `A` with `R` rank columns followed by `K` nuisance columns. -/
  A : Matrix (Fin m) (Fin R ⊕ Fin K) ℝ
  /-- Vector of unknown log-ranks `x_r = (log r_1, ..., log r_R)`. -/
  logRanks : Fin R → ℝ
  /-- Vector of unknown nuisance log-moments `log(μ_p^2), log(σ_p^2)`. -/
  logNuisance : Fin K → ℝ
  /-- Estimable log-moment vector `b`. -/
  rhs : Fin m → ℝ
  /-- The linear equation `A *ᵥ x = b`. -/
  eq_rhs : A *ᵥ Sum.elim logRanks logNuisance = rhs

/-- A reduced log-linear system obtained by applying a left elimination matrix `elim` satisfying
`elim * A_nuis = 0`, leaving a reduced system `A_red *ᵥ x_r = elim *ᵥ b`. -/
structure ReducedLogLinearSystem {m R K : ℕ} (sys : LogLinearSystem m R K) (m' : ℕ) where
  /-- Row-combination elimination matrix. -/
  elim : Matrix (Fin m') (Fin m) ℝ
  /-- All nuisance columns vanish after applying `elim`. -/
  elim_nuisance : ∀ i : Fin m', ∀ k : Fin K, (elim * sys.A) i (Sum.inr k) = 0

/-- The reduced rank-only matrix `A_red` of a `ReducedLogLinearSystem`. -/
def ReducedLogLinearSystem.reducedMatrix {m R K m' : ℕ} {sys : LogLinearSystem m R K}
    (red : ReducedLogLinearSystem sys m') : Matrix (Fin m') (Fin R) ℝ :=
  Matrix.of fun i j ↦ (red.elim * sys.A) i (Sum.inl j)

theorem ReducedLogLinearSystem.reducedMatrix_def {m R K m' : ℕ} {sys : LogLinearSystem m R K}
    (red : ReducedLogLinearSystem sys m') :
    red.reducedMatrix = Matrix.of fun i j ↦ (red.elim * sys.A) i (Sum.inl j) := by rfl

@[simp, grind =]
theorem ReducedLogLinearSystem.reducedMatrix_apply {m R K m' : ℕ} {sys : LogLinearSystem m R K}
    (red : ReducedLogLinearSystem sys m') (i : Fin m') (j : Fin R) :
    red.reducedMatrix i j = (red.elim * sys.A) i (Sum.inl j) := by rfl

/-- The reduced right-hand side `b_red = elim *ᵥ rhs`. -/
def ReducedLogLinearSystem.reducedRhs {m R K m' : ℕ} {sys : LogLinearSystem m R K}
    (red : ReducedLogLinearSystem sys m') : Fin m' → ℝ :=
  red.elim *ᵥ sys.rhs

theorem ReducedLogLinearSystem.reducedRhs_def {m R K m' : ℕ} {sys : LogLinearSystem m R K}
    (red : ReducedLogLinearSystem sys m') : red.reducedRhs = red.elim *ᵥ sys.rhs := by rfl

@[simp, grind =]
theorem ReducedLogLinearSystem.reducedRhs_apply {m R K m' : ℕ} {sys : LogLinearSystem m R K}
    (red : ReducedLogLinearSystem sys m') (i : Fin m') :
    red.reducedRhs i = (red.elim *ᵥ sys.rhs) i := by rfl

/-- The reduced equation `A_red *ᵥ logRanks = b_red` holds for any `ReducedLogLinearSystem`. -/
theorem ReducedLogLinearSystem.reduced_eq {m R K m' : ℕ} {sys : LogLinearSystem m R K}
    (red : ReducedLogLinearSystem sys m') :
    red.reducedMatrix *ᵥ sys.logRanks = red.reducedRhs := by
  ext i
  rw [reducedRhs_apply, ← sys.eq_rhs, Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hzero : (∑ k : Fin K, (red.elim * sys.A) i (Sum.inr k) * sys.logNuisance k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [red.elim_nuisance i k, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [reducedMatrix_apply]

/-- **Principle of Rank Identifiability — Sufficiency** (Proposition `prop:identifiability`):
If the reduced matrix `A_red` has injective `mulVec` (equivalently full column rank `R`), then
`x_r` is uniquely determined from `b` (and in fact by `b_red`), and so are the ranks
`r_p = exp(x_r p)`. -/
theorem identifiable_of_reduced_injective {m R K m' : ℕ} {sys : LogLinearSystem m R K}
    (red : ReducedLogLinearSystem sys m')
    (hinj : Function.Injective red.reducedMatrix.mulVec)
    {x_r' : Fin R → ℝ} {x_nuis' : Fin K → ℝ}
    (hsol : sys.A *ᵥ Sum.elim x_r' x_nuis' = sys.rhs) :
    x_r' = sys.logRanks ∧ (∀ p : Fin R, Real.exp (x_r' p) = Real.exp (sys.logRanks p)) := by
  let sys' : LogLinearSystem m R K := ⟨sys.A, x_r', x_nuis', sys.rhs, hsol⟩
  let red' : ReducedLogLinearSystem sys' m' := ⟨red.elim, red.elim_nuisance⟩
  have h1 := red'.reduced_eq
  have h2 := red.reduced_eq
  have hmat : red'.reducedMatrix = red.reducedMatrix := by
    ext i j
    rw [ReducedLogLinearSystem.reducedMatrix_apply, ReducedLogLinearSystem.reducedMatrix_apply]
  have hrhs : red'.reducedRhs = red.reducedRhs := by
    rw [ReducedLogLinearSystem.reducedRhs_def, ReducedLogLinearSystem.reducedRhs_def]
  rw [hmat, hrhs, ← h2] at h1
  have hxeq := hinj h1
  exact ⟨hxeq, fun p ↦ congrArg Real.exp (congrFun hxeq p)⟩

/-- **Principle of Rank Identifiability — Necessity** (Proposition `prop:identifiability`):
If a nonzero rank-perturbation `(v, w)` lies in `ker A` (`A *ᵥ Sum.elim v w = 0` with `v ≠ 0`),
then the ranks are not uniquely identifiable from `A *ᵥ x = b`: shifting `(logRanks, logNuisance)`
by `(v, w)` yields a distinct log-rank vector with the same right-hand side `b`, and no
elimination matrix can produce an injective reduced matrix `A_red`. -/
theorem nonidentifiable_of_kernel_nonzero_rank {m R K : ℕ} (sys : LogLinearSystem m R K)
    {v : Fin R → ℝ} {w : Fin K → ℝ} (hv : v ≠ 0)
    (hker : sys.A *ᵥ Sum.elim v w = 0) :
    (∃ x_r' : Fin R → ℝ, ∃ x_nuis' : Fin K → ℝ,
      x_r' ≠ sys.logRanks ∧ sys.A *ᵥ Sum.elim x_r' x_nuis' = sys.rhs) ∧
    (∀ m' (red : ReducedLogLinearSystem sys m'),
      ¬ Function.Injective red.reducedMatrix.mulVec) := by
  constructor
  · refine ⟨sys.logRanks + v, sys.logNuisance + w, ?_, ?_⟩
    · intro heq
      apply hv
      ext p
      have hp := congrFun heq p
      simp only [Pi.add_apply] at hp
      simp only [Pi.zero_apply]
      linarith
    · have hsum : Sum.elim (sys.logRanks + v) (sys.logNuisance + w) =
          Sum.elim sys.logRanks sys.logNuisance + Sum.elim v w := by
        ext x; cases x <;> rfl
      rw [hsum, Matrix.mulVec_add, sys.eq_rhs, hker, add_zero]
  · intro m' red hinj
    have hmul : red.reducedMatrix *ᵥ v = 0 := by
      ext i
      have hrow : (red.elim *ᵥ (sys.A *ᵥ Sum.elim v w)) i = 0 := by
        rw [hker, Matrix.mulVec_zero, Pi.zero_apply]
      rw [Matrix.mulVec_mulVec] at hrow
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr] at hrow
      have hzero : (∑ k : Fin K, (red.elim * sys.A) i (Sum.inr k) * w k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [red.elim_nuisance i k, zero_mul]
      rw [hzero, add_zero] at hrow
      simpa only [Matrix.mulVec, dotProduct, ReducedLogLinearSystem.reducedMatrix_apply,
        Pi.zero_apply] using hrow
    have hmul0 : red.reducedMatrix *ᵥ (0 : Fin R → ℝ) = 0 := Matrix.mulVec_zero _
    exact hv (hinj (hmul.trans hmul0.symm))

/-- **Principle of Rank Identifiability — Converse** (Proposition `prop:identifiability`):
if `sys.logRanks` is uniquely determined by `sys.A *ᵥ Sum.elim x_r' x_nuis' = sys.rhs`, then
there exists an elimination matrix `elim : Matrix (Fin R) (Fin m) ℝ` eliminating all nuisance
columns and yielding `red.reducedMatrix = 1` (hence injective `mulVec`). -/
theorem exists_reduced_eq_one_of_identifiable {m R K : ℕ} (sys : LogLinearSystem m R K)
    (huniq : ∀ (x_r' : Fin R → ℝ) (x_nuis' : Fin K → ℝ),
      sys.A *ᵥ Sum.elim x_r' x_nuis' = sys.rhs → x_r' = sys.logRanks) :
    ∃ (red : ReducedLogLinearSystem sys R),
      red.reducedMatrix = 1 ∧ Function.Injective red.reducedMatrix.mulVec := by
  have hker : ∀ (v : Fin R → ℝ) (w : Fin K → ℝ),
      sys.A *ᵥ Sum.elim v w = 0 → v = 0 := by
    intro v w hvw
    by_contra hv
    rcases (nonidentifiable_of_kernel_nonzero_rank sys hv hvw).1 with
      ⟨x_r', x_nuis', hne, hsol⟩
    exact hne (huniq x_r' x_nuis' hsol)
  let Ar : Matrix (Fin m) (Fin R) ℝ := Matrix.of fun i j ↦ sys.A i (Sum.inl j)
  let Anuis : Matrix (Fin m) (Fin K) ℝ := Matrix.of fun i k ↦ sys.A i (Sum.inr k)
  have hsplit : ∀ (v : Fin R → ℝ) (w : Fin K → ℝ),
      sys.A *ᵥ Sum.elim v w = Ar *ᵥ v + Anuis *ᵥ w := by
    intro v w; ext i
    simp [Ar, Anuis, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  let Q : Submodule ℝ (Fin m → ℝ) := LinearMap.range Anuis.mulVecLin
  let T : (Fin R → ℝ) →ₗ[ℝ] ((Fin m → ℝ) ⧸ Q) := Q.mkQ.comp Ar.mulVecLin
  have hkerT : LinearMap.ker T = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hv
    rcases hv with ⟨w, hw⟩
    have hvw : sys.A *ᵥ Sum.elim v (-w) = 0 := by
      rw [hsplit]
      change Ar.mulVecLin v + Anuis.mulVecLin (-w) = 0
      rw [map_neg, hw, add_neg_cancel]
    exact hker v (-w) hvw
  obtain ⟨L, hLT⟩ := LinearMap.exists_leftInverse_of_injective T hkerT
  let elimLin : (Fin m → ℝ) →ₗ[ℝ] (Fin R → ℝ) := L.comp Q.mkQ
  let elimMat : Matrix (Fin R) (Fin m) ℝ := LinearMap.toMatrix' elimLin
  have helim_nuis : ∀ i : Fin R, ∀ k : Fin K, (elimMat * sys.A) i (Sum.inr k) = 0 := by
    intro i k
    have hcol : (elimMat *ᵥ (Anuis *ᵥ Pi.single k 1)) i = 0 := by
      rw [LinearMap.toMatrix'_mulVec]
      have hmem : Anuis.mulVecLin (Pi.single k 1) ∈ Q := ⟨Pi.single k 1, rfl⟩
      have hq : Q.mkQ (Anuis *ᵥ Pi.single k 1) = 0 :=
        (Submodule.Quotient.mk_eq_zero Q).mpr hmem
      change (L (Q.mkQ (Anuis *ᵥ Pi.single k 1))) i = 0
      rw [hq, map_zero, Pi.zero_apply]
    have hmul : (elimMat * sys.A) i (Sum.inr k) =
        (elimMat *ᵥ (Anuis *ᵥ Pi.single k 1)) i := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun row _ ↦ ?_
      have hrow : (Anuis *ᵥ Pi.single k 1) row = sys.A row (Sum.inr k) := by
        simp only [Matrix.mulVec, dotProduct, Anuis, Matrix.of_apply]
        rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        simp
      rw [hrow]
    exact hmul.trans hcol
  let red : ReducedLogLinearSystem sys R := ⟨elimMat, helim_nuis⟩
  have hred_eq : red.reducedMatrix = 1 := by
    ext i j
    have hAr : ∀ row : Fin m, (Ar *ᵥ Pi.single j 1) row = sys.A row (Sum.inl j) := by
      intro row
      simp only [Matrix.mulVec, dotProduct, Ar, Matrix.of_apply]
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
    have hred_single : ∀ row : Fin R,
        (red.reducedMatrix *ᵥ Pi.single j 1) row = red.reducedMatrix row j := by
      intro row
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
    have hmul_j : (red.reducedMatrix *ᵥ Pi.single j 1) i =
        ((1 : Matrix (Fin R) (Fin R) ℝ) *ᵥ Pi.single j 1) i := by
      have hLHS : red.reducedMatrix *ᵥ Pi.single j 1 = elimMat *ᵥ (Ar *ᵥ Pi.single j 1) := by
        ext row
        rw [hred_single row, ReducedLogLinearSystem.reducedMatrix_apply, Matrix.mul_apply,
          Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hAr r]
      rw [hLHS, LinearMap.toMatrix'_mulVec]
      change (L.comp T) (Pi.single j 1) i = _
      rw [hLT, LinearMap.id_apply, Matrix.one_mulVec]
    rw [hred_single i, Matrix.one_mulVec] at hmul_j
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using hmul_j
  refine ⟨red, hred_eq, ?_⟩
  rw [hred_eq]
  intro x y hxy
  simpa [Matrix.one_mulVec] using hxy

/-- **Principle of Rank Identifiability — Full Equivalence** (Proposition `prop:identifiability`):
the log-ranks `sys.logRanks` are uniquely determined by `sys.A *ᵥ Sum.elim x_r' x_nuis' = sys.rhs`
if and only if there exists a nuisance-eliminating reduced system `red : ReducedLogLinearSystem
sys m'` whose reduced design matrix `red.reducedMatrix` has injective `mulVec`. -/
theorem identifiable_iff_exists_reduced_injective {m R K : ℕ} (sys : LogLinearSystem m R K) :
    (∀ (x_r' : Fin R → ℝ) (x_nuis' : Fin K → ℝ),
      sys.A *ᵥ Sum.elim x_r' x_nuis' = sys.rhs →
        x_r' = sys.logRanks ∧
          (∀ p : Fin R, Real.exp (x_r' p) = Real.exp (sys.logRanks p))) ↔
    (∃ (m' : ℕ) (red : ReducedLogLinearSystem sys m'),
      Function.Injective red.reducedMatrix.mulVec) := by
  constructor
  · intro h
    rcases exists_reduced_eq_one_of_identifiable sys (fun x_r' x_nuis' hsol ↦
      (h x_r' x_nuis' hsol).1) with ⟨red, -, hinj⟩
    exact ⟨R, red, hinj⟩
  · rintro ⟨m', red, hinj⟩ x_r' x_nuis' hsol
    exact identifiable_of_reduced_injective red hinj hsol

end LogLinearIdentifiability

end Papers.arxiv_2510_14523
