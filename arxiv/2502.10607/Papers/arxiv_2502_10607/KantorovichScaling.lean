module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kaiwen Shi,
"Time-parameterized Optimal Transport", arXiv:2502.10607,
https://arxiv.org/abs/2502.10607. Original paper copyright (c) 2025 Kaiwen Shi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2502_10607/README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import TauCeti.Data.Matrix.EntropicTransport

/-!
# Discrete Monge–Kantorovich Optimal Transport and Marginal Scaling Invariance

This module formalizes the foundational discrete optimal transport results from Section 1 and the
marginal-scaling invariance lemma from Section 4 of Kaiwen Shi, *Time-parameterized Optimal
Transport* (`arXiv:2502.10607`). All declarations are scoped in `namespace Papers.arxiv_2502_10607`.

Working over arbitrary finite index types `ι` and `κ`:

1. **Transport polytope and matrix-vector marginal formulation**: Equivalence of
   `Matrix.HasMarginals P a b` with the all-ones matrix-vector equations `P *ᵥ 1 = a` and
   `Pᵀ *ᵥ 1 = b`, equivalence of `Matrix.transportPolytope a b` with
   `MeasureTheory.IsDiscreteCoupling a b P`, compactness, convexity, outer-product feasibility,
   and the exact nonemptiness criterion `(∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧ ∑ i, a i = ∑ j, b j`.
2. **Kantorovich optimal transport cost**: Definition of `kantorovichValue C a b` as the infimum of
   the Frobenius inner product `⟪C, P⟫_ℝ` over `Matrix.transportPolytope a b`, lower boundedness,
   existence of optimal plans (`IsMinOn` and `IsLeast`), and optimality characterizations.
3. **Discrete Monge problem, pushforward, and Kantorovich relaxation**: Fiber-sum characterization
   of the pushforward equation `(MeasureTheory.finiteProbMeasure x a).map T =
   MeasureTheory.finiteProbMeasure y b` along maps satisfying `T (x i) = y (σ i)` for injective
   target points `y`, the induced Monge coupling matrix `mongePlan a σ`, evaluation of its
   Frobenius cost `⟪C, mongePlan a σ⟫_ℝ = ∑ i, C i (σ i) * a i` (and `∑ i, C i (σ i)` for
   `a = 1`), the Kantorovich relaxation bound, and an explicit `Fin 1` to `Fin 2` witness where
   the Kantorovich polytope is nonempty while no deterministic Monge plan is feasible.
4. **Finite `p`-Wasserstein distance connection**: Identification of the Kantorovich optimal cost
   for ground cost `C i j = dist (x i) (y j) ^ p` (`0 < p`) with the `p`-th power of the real
   `p`-Wasserstein distance `(TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p`, and
   recovery of `W_p` via the `1 / p` power.
5. **Marginal scaling invariance**: Preservation of `Matrix.transportPolytope`, equivalence of
   `IsMinOn` optimality between `(a, b)` and `(c⁻¹ • a, c⁻¹ • b)` for all `0 < c`, and
   homogeneity of `kantorovichValue`.

## Main declarations

- `hasMarginals_iff_mulVec_one`, `mem_transportPolytope_iff_mulVec_one`,
  `mem_transportPolytope_iff_isDiscreteCoupling`, `isCompact_transportPolytope`,
  `convex_transportPolytope`, `vecMulVec_mem_transportPolytope`,
  `nonempty_transportPolytope_of_isWeightVec`, `nonempty_transportPolytope_iff`.
- `kantorovichValue`, `kantorovichValue_def`, `bddBelow_image_inner_transportPolytope`,
  `exists_isMinOn_transportPolytope`, `exists_isLeast_image_transportPolytope`,
  `isLeast_image_transportPolytope`, `kantorovichValue_le_of_mem`,
  `kantorovichValue_eq_of_isMinOn`, `isMinOn_transportPolytope_iff_eq_kantorovichValue`.
- `map_finiteProbMeasure_of_measurableSingletonClass`,
  `finiteProbMeasure_comp_eq_iff_fiber_sum`, `map_finiteProbMeasure_eq_iff_fiber_sum`,
  `map_finiteProbMeasure_eq_iff_fiber_sum_of_measurable`.
- `mongePlan`, `mongePlan_def`, `mongePlan_apply`, `mongePlan_apply_eq`, `mongePlan_apply_ne`,
  `mongePlan_mem_transportPolytope_iff`,
  `map_finiteProbMeasure_eq_iff_mongePlan_mem_transportPolytope`, `inner_mongePlan`,
  `inner_mongePlan_one`, `kantorovichValue_le_sum_of_mongePlan_mem`,
  `nonempty_transportPolytope_and_forall_mongePlan_notMem_finOne_finTwo`.
- `kantorovichValue_dist_rpow_eq_wassersteinEDist_rpow`,
  `kantorovichValue_dist_rpow_one_div_eq_wassersteinEDist`.
- `smul_mem_transportPolytope`, `inv_smul_mem_transportPolytope_iff`,
  `isMinOn_inv_smul_transportPolytope_iff`, `isMinOn_inv_smul_transportPolytope`,
  `inv_smul_mem_and_isMinOn_transportPolytope`, `kantorovichValue_inv_smul`,
  `kantorovichValue_smul`.

## Source correspondence

- Section 1:
  - Discrete measures and Monge pushforward condition (eq. (1)):
    `map_finiteProbMeasure_eq_iff_fiber_sum`,
    `map_finiteProbMeasure_eq_iff_fiber_sum_of_measurable`.
  - Monge objective, relaxation to coupling plans, and mass-splitting necessity (eq. (2)):
    `mongePlan`, `inner_mongePlan`, `inner_mongePlan_one`,
    `kantorovichValue_le_sum_of_mongePlan_mem`,
    `nonempty_transportPolytope_and_forall_mongePlan_notMem_finOne_finTwo`.
  - Transport polytope `U(a, b)` in matrix-vector form (eq. (3)):
    `hasMarginals_iff_mulVec_one`, `mem_transportPolytope_iff_mulVec_one`,
    `mem_transportPolytope_iff_isDiscreteCoupling`, `isCompact_transportPolytope`,
    `convex_transportPolytope`, `nonempty_transportPolytope_iff`.
  - Kantorovich problem `L_c(a, b)` and attainment (eq. (4)):
    `kantorovichValue`, `exists_isMinOn_transportPolytope`,
    `exists_isLeast_image_transportPolytope`,
    `isMinOn_transportPolytope_iff_eq_kantorovichValue`.
  - `p`-Wasserstein distance on metric/pseudometric spaces (eq. (5)):
    `kantorovichValue_dist_rpow_eq_wassersteinEDist_rpow`,
    `kantorovichValue_dist_rpow_one_div_eq_wassersteinEDist`.
- Section 4:
  - Marginal scaling invariance of optimal transport plans:
    `smul_mem_transportPolytope`, `inv_smul_mem_transportPolytope_iff`,
    `isMinOn_inv_smul_transportPolytope_iff`, `isMinOn_inv_smul_transportPolytope`,
    `inv_smul_mem_and_isMinOn_transportPolytope`, `kantorovichValue_inv_smul`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2502_10607

open Matrix

/-! ### 1. Transport polytope and matrix-vector marginal formulation -/

section TransportPolytope

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A matrix `P` has row sums `a` and column sums `b` if and only if `P *ᵥ 1 = a` and
`Pᵀ *ᵥ 1 = b`, where `1` is the all-ones vector. -/
@[grind =]
theorem hasMarginals_iff_mulVec_one (P : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    P.HasMarginals a b ↔ P *ᵥ 1 = a ∧ Pᵀ *ᵥ 1 = b := by
  rw [hasMarginals_def]
  simp [funext_iff, mulVec, dotProduct]

/-- Membership in `Matrix.transportPolytope a b` expressed in the matrix-vector form
`(∀ i j, 0 ≤ P i j) ∧ P *ᵥ 1 = a ∧ Pᵀ *ᵥ 1 = b`. -/
theorem mem_transportPolytope_iff_mulVec_one (P : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    P ∈ transportPolytope a b ↔ (∀ i j, 0 ≤ P i j) ∧ P *ᵥ 1 = a ∧ Pᵀ *ᵥ 1 = b := by
  rw [mem_transportPolytope, hasMarginals_iff_mulVec_one]

/-- A matrix `P` belongs to `Matrix.transportPolytope a b` if and only if `P` satisfies
`MeasureTheory.IsDiscreteCoupling a b P`. -/
theorem mem_transportPolytope_iff_isDiscreteCoupling (P : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    P ∈ transportPolytope a b ↔ MeasureTheory.IsDiscreteCoupling a b P := by
  rw [mem_transportPolytope, hasMarginals_def, MeasureTheory.isDiscreteCoupling_iff a b P]

/-- The transport polytope `Matrix.transportPolytope a b` is compact. -/
theorem isCompact_transportPolytope (a : ι → ℝ) (b : κ → ℝ) :
    IsCompact (transportPolytope a b) := by
  have h : transportPolytope a b = {P | (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b} :=
    Set.ext fun _ ↦ mem_transportPolytope
  rw [h]
  exact isCompact_setOf_nonneg_hasMarginals a b

/-- The transport polytope `Matrix.transportPolytope a b` is convex. -/
theorem convex_transportPolytope (a : ι → ℝ) (b : κ → ℝ) :
    Convex ℝ (transportPolytope a b) := by
  have h : transportPolytope a b = {P | (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b} :=
    Set.ext fun _ ↦ mem_transportPolytope
  rw [h]
  exact convex_setOf_nonneg_hasMarginals a b

/-- For probability weight vectors `a` and `b`, the independent outer-product plan
`Matrix.vecMulVec a b` belongs to `Matrix.transportPolytope a b`. -/
theorem vecMulVec_mem_transportPolytope {a : ι → ℝ} {b : κ → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    vecMulVec a b ∈ transportPolytope a b := by
  have h : (vecMulVec a b : ι → κ → ℝ) = fun i j ↦ a i * b j := by
    ext i j
    exact vecMulVec_apply a b i j
  rw [mem_transportPolytope_iff_isDiscreteCoupling, h]
  exact MeasureTheory.isDiscreteCoupling_mul ha hb

/-- The transport polytope `Matrix.transportPolytope a b` is nonempty whenever `a` and `b` are
probability weight vectors. -/
theorem nonempty_transportPolytope_of_isWeightVec {a : ι → ℝ} {b : κ → ℝ}
    (ha : MeasureTheory.IsWeightVec a) (hb : MeasureTheory.IsWeightVec b) :
    (transportPolytope a b).Nonempty :=
  ⟨vecMulVec a b, vecMulVec_mem_transportPolytope ha hb⟩

/-- Necessary and sufficient condition for `Matrix.transportPolytope a b` to be nonempty: `a` and
`b` are entrywise nonnegative and have equal total mass `∑ i, a i = ∑ j, b j`. -/
theorem nonempty_transportPolytope_iff (a : ι → ℝ) (b : κ → ℝ) :
    (transportPolytope a b).Nonempty ↔
      (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧ ∑ i, a i = ∑ j, b j := by
  constructor
  · rintro ⟨P, hP⟩
    rw [mem_transportPolytope] at hP
    obtain ⟨hP0, hPm⟩ := hP
    have hPm' := (hasMarginals_def P a b).1 hPm
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, hPm.sum_eq⟩
    · rw [← hPm'.1 i]
      exact Finset.sum_nonneg fun j _ ↦ hP0 i j
    · rw [← hPm'.2 j]
      exact Finset.sum_nonneg fun i _ ↦ hP0 i j
  · rintro ⟨ha, hb, hmass⟩
    by_cases hApos : 0 < ∑ i, a i
    · refine ⟨of fun i j ↦ a i * (b j * (∑ k, a k)⁻¹), ?_⟩
      rw [mem_transportPolytope]
      exact ⟨fun i j ↦ by
        simp only [of_apply]
        exact mul_nonneg (ha i) (mul_nonneg (hb j) (inv_nonneg.2 hApos.le)),
        hasMarginals_mul_mul_inv hmass hApos.ne'⟩
    · have hA0 : ∑ i, a i = 0 :=
        le_antisymm (not_lt.1 hApos) (Finset.sum_nonneg fun i _ ↦ ha i)
      have hb0 : ∑ j, b j = 0 := hmass.symm.trans hA0
      refine ⟨0, (mem_transportPolytope (P := 0)).2 ⟨fun _ _ ↦ le_rfl,
        (hasMarginals_def (0 : Matrix ι κ ℝ) a b).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩⟩
      · have hle : a i ≤ ∑ k, a k := Finset.single_le_sum (fun k _ ↦ ha k) (Finset.mem_univ i)
        simp only [Matrix.zero_apply, Finset.sum_const_zero]
        exact (le_antisymm (hA0 ▸ hle) (ha i)).symm
      · have hle : b j ≤ ∑ k, b k := Finset.single_le_sum (fun k _ ↦ hb k) (Finset.mem_univ j)
        simp only [Matrix.zero_apply, Finset.sum_const_zero]
        exact (le_antisymm (hb0 ▸ hle) (hb j)).symm

end TransportPolytope

/-! ### 2. Kantorovich optimal transport cost -/

section KantorovichValue

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The **Kantorovich optimal transport cost** `L_C(a, b)` for cost matrix `C` and marginals `a`
and `b`, defined as the infimum of the Frobenius inner product `⟪C, P⟫_ℝ` over
`P ∈ Matrix.transportPolytope a b`. -/
def kantorovichValue (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) : ℝ :=
  sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' transportPolytope a b)

/-- Definitional equation for `kantorovichValue`. -/
theorem kantorovichValue_def (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    kantorovichValue C a b = sInf ((fun P ↦ ⟪C, P⟫_ℝ) '' transportPolytope a b) :=
  rfl

private lemma continuous_inner_const_left (C : Matrix ι κ ℝ) :
    Continuous fun P : Matrix ι κ ℝ ↦ ⟪C, P⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul]
  fun_prop

/-- The set of transport costs `(fun P ↦ ⟪C, P⟫_ℝ) '' Matrix.transportPolytope a b` is bounded
below. -/
theorem bddBelow_image_inner_transportPolytope (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    BddBelow ((fun P ↦ ⟪C, P⟫_ℝ) '' transportPolytope a b) :=
  ((isCompact_transportPolytope a b).image (continuous_inner_const_left C)).bddBelow

/-- Whenever `Matrix.transportPolytope a b` is nonempty, there exists an optimal transport plan
`P ∈ Matrix.transportPolytope a b` minimizing `Q ↦ ⟪C, Q⟫_ℝ` on `Matrix.transportPolytope a b`. -/
theorem exists_isMinOn_transportPolytope (C : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (h : (transportPolytope a b).Nonempty) :
    ∃ P ∈ transportPolytope a b, IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) P :=
  (isCompact_transportPolytope a b).exists_isMinOn h (continuous_inner_const_left C).continuousOn

/-- Whenever `Matrix.transportPolytope a b` is nonempty, there exists a plan
`P ∈ Matrix.transportPolytope a b` whose Frobenius cost `⟪C, P⟫_ℝ` is the least element of
`(fun Q ↦ ⟪C, Q⟫_ℝ) '' Matrix.transportPolytope a b`. -/
theorem exists_isLeast_image_transportPolytope (C : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (h : (transportPolytope a b).Nonempty) :
    ∃ P ∈ transportPolytope a b,
      IsLeast ((fun Q ↦ ⟪C, Q⟫_ℝ) '' transportPolytope a b) ⟪C, P⟫_ℝ := by
  obtain ⟨P, hP, hmin⟩ := exists_isMinOn_transportPolytope C h
  refine ⟨P, hP, ⟨P, hP, rfl⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact isMinOn_iff.1 hmin Q hQ

/-- Whenever `Matrix.transportPolytope a b` is nonempty, `kantorovichValue C a b` is the least
element of `(fun Q ↦ ⟪C, Q⟫_ℝ) '' Matrix.transportPolytope a b`. -/
theorem isLeast_image_transportPolytope (C : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (h : (transportPolytope a b).Nonempty) :
    IsLeast ((fun Q ↦ ⟪C, Q⟫_ℝ) '' transportPolytope a b) (kantorovichValue C a b) := by
  obtain ⟨P, _, hleast⟩ := exists_isLeast_image_transportPolytope C h
  rwa [kantorovichValue_def, hleast.csInf_eq]

/-- Every feasible plan `P ∈ Matrix.transportPolytope a b` has cost at least
`kantorovichValue C a b`. -/
theorem kantorovichValue_le_of_mem (C : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    {P : Matrix ι κ ℝ} (hP : P ∈ transportPolytope a b) :
    kantorovichValue C a b ≤ ⟪C, P⟫_ℝ :=
  csInf_le (bddBelow_image_inner_transportPolytope C a b) ⟨P, hP, rfl⟩

/-- If `P ∈ Matrix.transportPolytope a b` minimizes `Q ↦ ⟪C, Q⟫_ℝ` on
`Matrix.transportPolytope a b`, then `kantorovichValue C a b = ⟪C, P⟫_ℝ`. -/
theorem kantorovichValue_eq_of_isMinOn {C P : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hP : P ∈ transportPolytope a b)
    (hmin : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) P) :
    kantorovichValue C a b = ⟪C, P⟫_ℝ :=
  IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, by
    rintro _ ⟨Q, hQ, rfl⟩
    exact isMinOn_iff.1 hmin Q hQ⟩

/-- A feasible plan `P ∈ Matrix.transportPolytope a b` minimizes `Q ↦ ⟪C, Q⟫_ℝ` on
`Matrix.transportPolytope a b` if and only if its Frobenius cost equals
`kantorovichValue C a b`. -/
theorem isMinOn_transportPolytope_iff_eq_kantorovichValue (C : Matrix ι κ ℝ) {P : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hP : P ∈ transportPolytope a b) :
    IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) P ↔
      ⟪C, P⟫_ℝ = kantorovichValue C a b := by
  refine ⟨fun hmin ↦ (kantorovichValue_eq_of_isMinOn hP hmin).symm, fun heq ↦ ?_⟩
  rw [isMinOn_iff]
  intro Q hQ
  rw [heq]
  exact kantorovichValue_le_of_mem C hQ

end KantorovichValue

/-! ### 3. Discrete Monge problem, pushforward, and Kantorovich relaxation -/

section MongePushforward

open MeasureTheory

/-- On a measurable space with measurable singletons, pushing `MeasureTheory.finiteProbMeasure x a`
forward along any map `T : X → Y` shifts the support points from `x` to `T ∘ x` without requiring
global measurability of `T`. -/
@[simp, grind =]
theorem map_finiteProbMeasure_of_measurableSingletonClass {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (x : ι → X) (a : ι → ℝ) (T : X → Y) :
    (finiteProbMeasure x a).map T = finiteProbMeasure (T ∘ x) a := by
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_finiteProbMeasure x a T) hs,
    finiteProbMeasure_apply_of_measurableSingletonClass, finiteProbMeasure_apply _ _ hs]
  rfl

/-- For injective target points `y : κ → Y` on a measurable space with measurable singletons and
nonnegative weight vectors `a` and `b`, `MeasureTheory.finiteProbMeasure (y ∘ σ) a` equals
`MeasureTheory.finiteProbMeasure y b` if and only if each target weight `b j` equals the fiber sum
of `a` over `{i | σ i = j}`. -/
theorem finiteProbMeasure_comp_eq_iff_fiber_sum {ι κ Y : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {y : κ → Y} (hy : Function.Injective y)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) (σ : ι → κ) :
    finiteProbMeasure (y ∘ σ) a = finiteProbMeasure y b ↔
      ∀ j, b j = ∑ i ∈ (by classical exact Finset.univ.filter fun i ↦ σ i = j), a i := by
  classical
  constructor
  · intro h j
    have hj := congrArg (fun μ : Measure Y ↦ μ {y j}) h
    simp only [finiteProbMeasure_apply_of_measurableSingletonClass, Set.indicator_apply,
      Set.mem_singleton_iff, Function.comp_apply, hy.eq_iff, Pi.one_apply] at hj
    have hL : (∑ i : ι, ENNReal.ofReal (a i) * if σ i = j then 1 else 0) =
        ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i ↦ σ i = j), a i) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ha i), Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hR : (∑ k : κ, ENNReal.ofReal (b k) * if k = j then 1 else 0) =
        ENNReal.ofReal (b j) := by
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp
    rw [hL, hR] at hj
    have hreal := congrArg ENNReal.toReal hj
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ ha i),
      ENNReal.toReal_ofReal (hb j), eq_comm] at hreal
  · intro hfib
    rw [finiteProbMeasure_def, finiteProbMeasure_def]
    symm
    calc
      ∑ j : κ, ENNReal.ofReal (b j) • Measure.dirac (y j)
          = ∑ j : κ, ∑ i ∈ Finset.univ.filter (fun i ↦ σ i = j),
              ENNReal.ofReal (a i) • Measure.dirac (y (σ i)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hfib j, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ha i), Finset.sum_smul]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
      _ = ∑ i : ι, ENNReal.ofReal (a i) • Measure.dirac ((y ∘ σ) i) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- **Fiber-sum characterization of discrete Monge pushforwards.** On measurable spaces `X` and `Y`
with measurable singletons, if `y : κ → Y` is injective, `a` and `b` are nonnegative, and `T` maps
each `x i` to `y (σ i)`, then `(MeasureTheory.finiteProbMeasure x a).map T =
MeasureTheory.finiteProbMeasure y b` if and only if each `b j` equals the fiber sum of `a` over
`{i | σ i = j}`. -/
theorem map_finiteProbMeasure_eq_iff_fiber_sum {ι κ X Y : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (x : ι → X) {y : κ → Y} (hy : Function.Injective y) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) {T : X → Y} {σ : ι → κ} (hT : ∀ i, T (x i) = y (σ i)) :
    (finiteProbMeasure x a).map T = finiteProbMeasure y b ↔
      ∀ j, b j = ∑ i ∈ (by classical exact Finset.univ.filter fun i ↦ σ i = j), a i := by
  have hcomp : T ∘ x = y ∘ σ := funext hT
  rw [map_finiteProbMeasure_of_measurableSingletonClass, hcomp,
    finiteProbMeasure_comp_eq_iff_fiber_sum hy ha hb σ]

/-- **Fiber-sum characterization of measurable Monge pushforwards.** On an arbitrary measurable
space `X` and a target space `Y` with measurable singletons, if `T : X → Y` is measurable, `y` is
injective, `a` and `b` are nonnegative, and `∀ i, T (x i) = y (σ i)`, then
`(MeasureTheory.finiteProbMeasure x a).map T = MeasureTheory.finiteProbMeasure y b` holds if and
only if each `b j` equals the fiber sum of `a` over `{i | σ i = j}`. -/
theorem map_finiteProbMeasure_eq_iff_fiber_sum_of_measurable {ι κ X Y : Type*}
    [Fintype ι] [Fintype κ] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (x : ι → X) {y : κ → Y} (hy : Function.Injective y) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) {T : X → Y} (hTm : Measurable T) {σ : ι → κ}
    (hT : ∀ i, T (x i) = y (σ i)) :
    (finiteProbMeasure x a).map T = finiteProbMeasure y b ↔
      ∀ j, b j = ∑ i ∈ (by classical exact Finset.univ.filter fun i ↦ σ i = j), a i := by
  have hcomp : T ∘ x = y ∘ σ := funext hT
  rw [map_finiteProbMeasure x a hTm, hcomp, finiteProbMeasure_comp_eq_iff_fiber_sum hy ha hb σ]

end MongePushforward

section MongePlanDefs

variable {ι κ : Type*}

/-- The coupling matrix induced by source weights `a : ι → ℝ` and a deterministic assignment
`σ : ι → κ`, placing entry `a i` at column `σ i` and `0` elsewhere in row `i`. -/
def mongePlan (a : ι → ℝ) (σ : ι → κ) : Matrix ι κ ℝ :=
  by classical exact of fun i j ↦ if σ i = j then a i else 0

/-- Definitional equation for `mongePlan`. -/
theorem mongePlan_def (a : ι → ℝ) (σ : ι → κ) :
    mongePlan a σ = by classical exact of fun i j ↦ if σ i = j then a i else 0 :=
  rfl

@[simp, grind =]
theorem mongePlan_apply [DecidableEq κ] (a : ι → ℝ) (σ : ι → κ) (i : ι) (j : κ) :
    mongePlan a σ i j = if σ i = j then a i else 0 := by
  rw [mongePlan_def, of_apply]
  split_ifs <;> rfl

/-- Evaluating `mongePlan a σ` on the assigned target `j = σ i` yields `a i`. -/
theorem mongePlan_apply_eq (a : ι → ℝ) (σ : ι → κ) {i : ι} {j : κ} (h : σ i = j) :
    mongePlan a σ i j = a i := by
  classical
  simp [mongePlan_apply, h]

/-- Evaluating `mongePlan a σ` off the assigned target (`σ i ≠ j`) yields `0`. -/
theorem mongePlan_apply_ne (a : ι → ℝ) (σ : ι → κ) {i : ι} {j : κ} (h : σ i ≠ j) :
    mongePlan a σ i j = 0 := by
  classical
  simp [mongePlan_apply, h]

end MongePlanDefs

section MongeRelaxation

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- For a nonnegative source vector `a`, the induced Monge coupling `mongePlan a σ` lies in
`Matrix.transportPolytope a b` if and only if each target weight `b j` equals the fiber sum of `a`
over `{i | σ i = j}`. -/
theorem mongePlan_mem_transportPolytope_iff {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (b : κ → ℝ)
    (σ : ι → κ) :
    mongePlan a σ ∈ transportPolytope a b ↔
      ∀ j, (by classical exact ∑ i ∈ Finset.univ.filter (fun i ↦ σ i = j), a i) = b j := by
  classical
  rw [mem_transportPolytope, hasMarginals_def]
  have hnonneg : ∀ i j, 0 ≤ mongePlan a σ i j := fun i j ↦ by
    rw [mongePlan_apply]
    split_ifs
    · exact ha i
    · exact le_rfl
  have hrow : ∀ i, ∑ j, mongePlan a σ i j = a i := fun i ↦ by
    simp [mongePlan_apply]
  have hcol : ∀ j, ∑ i, mongePlan a σ i j =
      ∑ i ∈ Finset.univ.filter (fun i ↦ σ i = j), a i := fun j ↦ by
    simp [mongePlan_apply, Finset.sum_filter]
  simp only [hnonneg, implies_true, hrow, hcol, true_and]

/-- Under injective target support points `y`, nonnegative weights `a` and `b`, and
`∀ i, T (x i) = y (σ i)`, the pushforward equation `(MeasureTheory.finiteProbMeasure x a).map T =
MeasureTheory.finiteProbMeasure y b` is equivalent to `mongePlan a σ ∈
Matrix.transportPolytope a b`. -/
theorem map_finiteProbMeasure_eq_iff_mongePlan_mem_transportPolytope {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (x : ι → X) {y : κ → Y} (hy : Function.Injective y) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) {T : X → Y} {σ : ι → κ} (hT : ∀ i, T (x i) = y (σ i)) :
    (MeasureTheory.finiteProbMeasure x a).map T = MeasureTheory.finiteProbMeasure y b ↔
      mongePlan a σ ∈ transportPolytope a b := by
  rw [map_finiteProbMeasure_eq_iff_fiber_sum x hy ha hb hT,
    mongePlan_mem_transportPolytope_iff ha b σ]
  exact forall_congr' fun _ ↦ eq_comm

/-- The Frobenius inner product of a cost matrix `C` with `mongePlan a σ` equals the weighted Monge
transport cost `∑ i, C i (σ i) * a i`. -/
@[grind =]
theorem inner_mongePlan (C : Matrix ι κ ℝ) (a : ι → ℝ) (σ : ι → κ) :
    ⟪C, mongePlan a σ⟫_ℝ = ∑ i, C i (σ i) * a i := by
  classical
  rw [frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mongePlan_apply]

/-- For unit source weights `a = 1`, the Frobenius inner product of `C` with `mongePlan 1 σ`
reduces to the unweighted Monge sum `∑ i, C i (σ i)`. -/
theorem inner_mongePlan_one (C : Matrix ι κ ℝ) (σ : ι → κ) :
    ⟪C, mongePlan 1 σ⟫_ℝ = ∑ i, C i (σ i) := by
  rw [inner_mongePlan]
  simp

/-- **Kantorovich relaxation bound.** Whenever `mongePlan a σ` belongs to
`Matrix.transportPolytope a b`, the Kantorovich optimal cost `kantorovichValue C a b` is at most
the Monge transport cost `∑ i, C i (σ i) * a i`. -/
theorem kantorovichValue_le_sum_of_mongePlan_mem (C : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    {σ : ι → κ} (hσ : mongePlan a σ ∈ transportPolytope a b) :
    kantorovichValue C a b ≤ ∑ i, C i (σ i) * a i := by
  rw [← inner_mongePlan]
  exact kantorovichValue_le_of_mem C hσ

/-- **Infeasibility of Monge maps without mass splitting.** Between the unit source vector
`![1] : Fin 1 → ℝ` and the split target vector `![1 / 2, 1 / 2] : Fin 2 → ℝ`, the Kantorovich
transport polytope is nonempty, whereas `mongePlan ![1] σ` fails to belong to the transport
polytope for every map `σ : Fin 1 → Fin 2`. -/
theorem nonempty_transportPolytope_and_forall_mongePlan_notMem_finOne_finTwo :
    (transportPolytope (![1] : Fin 1 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ)).Nonempty ∧
      ∀ σ : Fin 1 → Fin 2,
        mongePlan (![1] : Fin 1 → ℝ) σ ∉
          transportPolytope (![1] : Fin 1 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
  constructor
  · rw [nonempty_transportPolytope_iff]
    refine ⟨fun i ↦ by fin_cases i; norm_num, fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    simp [Fin.sum_univ_two]
    norm_num
  · intro σ hmem
    have hcol := ((hasMarginals_def _ _ _).1 ((mem_transportPolytope.1 hmem).2)).2
    have h01 : σ 0 = 0 ∨ σ 0 = 1 := by omega
    rcases h01 with h0 | h0
    · have h1 := hcol 1
      rw [Fin.sum_univ_one] at h1
      norm_num [mongePlan_apply, h0] at h1
    · have h1 := hcol 0
      rw [Fin.sum_univ_one] at h1
      norm_num [mongePlan_apply, h0] at h1

end MongeRelaxation

/-! ### 4. Connection to the finite `p`-Wasserstein distance -/

section Wasserstein

variable {ι κ X : Type*} [Fintype ι] [Fintype κ]
  [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma sum_ofReal_mul_edist_rpow (x : ι → X) (y : κ → X) {W : Matrix ι κ ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {p : ℝ} (hp : 0 < p) :
    (∑ i, ∑ j, ENNReal.ofReal (W i j) * edist (x i) (y j) ^ (ENNReal.ofReal p).toReal) =
      ENNReal.ofReal ⟪of fun i j ↦ dist (x i) (y j) ^ p, W⟫_ℝ := by
  rw [ENNReal.toReal_ofReal hp.le, frobenius_real_inner_eq_sum_mul]
  simp only [edist_dist, of_apply]
  have hcell_nonneg : ∀ i j, 0 ≤ dist (x i) (y j) ^ p * W i j :=
    fun i j ↦ mul_nonneg (Real.rpow_nonneg dist_nonneg p) (hW i j)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hcell_nonneg i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hcell_nonneg i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    ENNReal.ofReal (W i j) * ENNReal.ofReal (dist (x i) (y j)) ^ p
        = ENNReal.ofReal (W i j) * ENNReal.ofReal (dist (x i) (y j) ^ p) := by
          rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
    _ = ENNReal.ofReal (W i j * dist (x i) (y j) ^ p) :=
          (ENNReal.ofReal_mul (hW i j)).symm
    _ = ENNReal.ofReal (dist (x i) (y j) ^ p * W i j) := by rw [mul_comm]

/-- **Kantorovich–Wasserstein identity (`p`-th power form).** For probability weight vectors `a`
and `b` and `0 < p`, the Kantorovich optimal cost for ground cost `C i j = dist (x i) (y j) ^ p`
equals the `p`-th power of the real `p`-Wasserstein distance between
`MeasureTheory.finiteProbMeasure x a` and `MeasureTheory.finiteProbMeasure y b`. -/
theorem kantorovichValue_dist_rpow_eq_wassersteinEDist_rpow (x : ι → X) (y : κ → X)
    {a : ι → ℝ} {b : κ → ℝ} (ha : MeasureTheory.IsWeightVec a)
    (hb : MeasureTheory.IsWeightVec b) {p : ℝ} (hp : 0 < p) :
    kantorovichValue (of fun i j ↦ dist (x i) (y j) ^ p) a b =
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (MeasureTheory.finiteProbMeasure x a)
        (MeasureTheory.finiteProbMeasure y b)).toReal ^ p := by
  set C : Matrix ι κ ℝ := of fun i j ↦ dist (x i) (y j) ^ p
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hq : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hC_nonneg : ∀ {Q : Matrix ι κ ℝ}, (∀ i j, 0 ≤ Q i j) → 0 ≤ ⟪C, Q⟫_ℝ := fun {Q} hQ ↦ by
    rw [frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by simp only [C, of_apply]; exact Real.rpow_nonneg dist_nonneg p) (hQ i j)
  obtain ⟨W, hW, heq⟩ :=
    MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq hq0 hq x y ha hb
  let P : Matrix ι κ ℝ := of W
  have hP_mem : P ∈ transportPolytope a b :=
    (mem_transportPolytope_iff_isDiscreteCoupling P a b).2 hW
  have hP_val : (TauCeti.wassersteinEDist q
      (MeasureTheory.finiteProbMeasure x a)
      (MeasureTheory.finiteProbMeasure y b)).toReal ^ p = ⟪C, P⟫_ℝ := by
    have hsum := sum_ofReal_mul_edist_rpow x y (W := P) hW.nonneg hp
    have heq' : TauCeti.wassersteinEDist q
        (MeasureTheory.finiteProbMeasure x a)
        (MeasureTheory.finiteProbMeasure y b) ^ q.toReal = ENNReal.ofReal ⟪C, P⟫_ℝ :=
      heq.trans hsum
    have hreal := congrArg ENNReal.toReal heq'
    rwa [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp.le,
      ENNReal.toReal_ofReal (hC_nonneg (Q := P) fun i j ↦ hW.nonneg i j)] at hreal
  have hmin : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) P := by
    rw [isMinOn_iff]
    intro Q hQ
    have hQd : MeasureTheory.IsDiscreteCoupling a b Q :=
      (mem_transportPolytope_iff_isDiscreteCoupling Q a b).1 hQ
    have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      hq0 hq x y hQd
    rw [sum_ofReal_mul_edist_rpow x y hQd.nonneg hp] at hle
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp.le,
      ENNReal.toReal_ofReal (hC_nonneg hQd.nonneg), hP_val] at hreal
    exact hreal
  exact (kantorovichValue_eq_of_isMinOn hP_mem hmin).trans hP_val.symm

/-- **Kantorovich–Wasserstein identity (`1 / p`-power form).** For probability weight vectors `a`
and `b` and `0 < p`, raising the Kantorovich optimal cost for ground cost
`C i j = dist (x i) (y j) ^ p` to the power `1 / p` recovers the real `p`-Wasserstein distance
between `MeasureTheory.finiteProbMeasure x a` and `MeasureTheory.finiteProbMeasure y b`. -/
theorem kantorovichValue_dist_rpow_one_div_eq_wassersteinEDist (x : ι → X) (y : κ → X)
    {a : ι → ℝ} {b : κ → ℝ} (ha : MeasureTheory.IsWeightVec a)
    (hb : MeasureTheory.IsWeightVec b) {p : ℝ} (hp : 0 < p) :
    (kantorovichValue (of fun i j ↦ dist (x i) (y j) ^ p) a b) ^ (1 / p) =
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (MeasureTheory.finiteProbMeasure x a)
        (MeasureTheory.finiteProbMeasure y b)).toReal := by
  rw [kantorovichValue_dist_rpow_eq_wassersteinEDist_rpow x y ha hb hp,
    ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]

end Wasserstein

/-! ### 5. Marginal scaling invariance -/

section Scaling

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Scaling a feasible transport plan `P ∈ Matrix.transportPolytope a b` by a nonnegative scalar
`0 ≤ c` yields a feasible plan in `Matrix.transportPolytope (c • a) (c • b)`. -/
theorem smul_mem_transportPolytope {c : ℝ} (hc : 0 ≤ c) {P : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} (hP : P ∈ transportPolytope a b) :
    c • P ∈ transportPolytope (c • a) (c • b) := by
  rw [mem_transportPolytope] at hP ⊢
  exact ⟨fun i j ↦ mul_nonneg hc (hP.1 i j), hP.2.smul c⟩

/-- For any positive scalar `0 < c`, `c⁻¹ • P` belongs to
`Matrix.transportPolytope (c⁻¹ • a) (c⁻¹ • b)` if and only if `P` belongs to
`Matrix.transportPolytope a b`. -/
@[grind =]
theorem inv_smul_mem_transportPolytope_iff {c : ℝ} (hc : 0 < c) (P : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    c⁻¹ • P ∈ transportPolytope (c⁻¹ • a) (c⁻¹ • b) ↔ P ∈ transportPolytope a b := by
  refine ⟨fun h ↦ ?_, smul_mem_transportPolytope (inv_nonneg.2 hc.le)⟩
  have h' := smul_mem_transportPolytope hc.le h
  simpa [smul_inv_smul₀ hc.ne'] using h'

private lemma frobenius_real_inner_smul_right (r : ℝ) (A B : Matrix ι κ ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Marginal scaling invariance of optimal transport plans (equivalence).** For any positive
scalar `0 < c`, `c⁻¹ • P` minimizes `Q ↦ ⟪C, Q⟫_ℝ` on
`Matrix.transportPolytope (c⁻¹ • a) (c⁻¹ • b)` if and only if `P` minimizes `Q ↦ ⟪C, Q⟫_ℝ` on
`Matrix.transportPolytope a b`. -/
theorem isMinOn_inv_smul_transportPolytope_iff (C P : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {c : ℝ} (hc : 0 < c) :
    IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope (c⁻¹ • a) (c⁻¹ • b)) (c⁻¹ • P) ↔
      IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) P := by
  have hcinv : 0 < c⁻¹ := inv_pos.2 hc
  constructor
  · intro hmin
    rw [isMinOn_iff] at hmin ⊢
    intro Q hQ
    have hQ' : c⁻¹ • Q ∈ transportPolytope (c⁻¹ • a) (c⁻¹ • b) :=
      smul_mem_transportPolytope hcinv.le hQ
    have hle := hmin (c⁻¹ • Q) hQ'
    rw [frobenius_real_inner_smul_right, frobenius_real_inner_smul_right] at hle
    exact le_of_mul_le_mul_left hle hcinv
  · intro hmin
    rw [isMinOn_iff] at hmin ⊢
    intro Q' hQ'
    have hQ : c • Q' ∈ transportPolytope a b := by
      simpa [smul_inv_smul₀ hc.ne'] using smul_mem_transportPolytope hc.le hQ'
    have hle := hmin (c • Q') hQ
    rw [frobenius_real_inner_smul_right] at hle
    calc
      ⟪C, c⁻¹ • P⟫_ℝ = c⁻¹ * ⟪C, P⟫_ℝ := frobenius_real_inner_smul_right c⁻¹ C P
      _ ≤ c⁻¹ * (c * ⟪C, Q'⟫_ℝ) := mul_le_mul_of_nonneg_left hle hcinv.le
      _ = ⟪C, Q'⟫_ℝ := inv_mul_cancel_left₀ hc.ne' _

/-- **Marginal scaling invariance of optimal transport plans.** If `P` minimizes `Q ↦ ⟪C, Q⟫_ℝ` on
`Matrix.transportPolytope a b` and `0 < c`, then `c⁻¹ • P` minimizes `Q ↦ ⟪C, Q⟫_ℝ` on
`Matrix.transportPolytope (c⁻¹ • a) (c⁻¹ • b)`. -/
theorem isMinOn_inv_smul_transportPolytope {C P : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hmin : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) P) :
    IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope (c⁻¹ • a) (c⁻¹ • b)) (c⁻¹ • P) :=
  (isMinOn_inv_smul_transportPolytope_iff C P a b hc).2 hmin

/-- If `P ∈ Matrix.transportPolytope a b` is an optimal transport plan between `a` and `b` and
`0 < c`, then `c⁻¹ • P` belongs to `Matrix.transportPolytope (c⁻¹ • a) (c⁻¹ • b)` and is optimal
between `c⁻¹ • a` and `c⁻¹ • b`. -/
theorem inv_smul_mem_and_isMinOn_transportPolytope {C P : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    {c : ℝ} (hc : 0 < c) (hP : P ∈ transportPolytope a b)
    (hmin : IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope a b) P) :
    c⁻¹ • P ∈ transportPolytope (c⁻¹ • a) (c⁻¹ • b) ∧
      IsMinOn (fun Q ↦ ⟪C, Q⟫_ℝ) (transportPolytope (c⁻¹ • a) (c⁻¹ • b)) (c⁻¹ • P) :=
  ⟨smul_mem_transportPolytope (inv_nonneg.2 hc.le) hP,
    isMinOn_inv_smul_transportPolytope hc hmin⟩

/-- For `0 < c` and a nonempty transport polytope `Matrix.transportPolytope a b`, scaling the
marginals by `c⁻¹` scales `kantorovichValue` by `c⁻¹`. -/
theorem kantorovichValue_inv_smul (C : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ} {c : ℝ}
    (hc : 0 < c) (hne : (transportPolytope a b).Nonempty) :
    kantorovichValue C (c⁻¹ • a) (c⁻¹ • b) = c⁻¹ * kantorovichValue C a b := by
  obtain ⟨P, hP, hmin⟩ := exists_isMinOn_transportPolytope C hne
  obtain ⟨hP', hmin'⟩ := inv_smul_mem_and_isMinOn_transportPolytope hc hP hmin
  rw [kantorovichValue_eq_of_isMinOn hP' hmin', kantorovichValue_eq_of_isMinOn hP hmin,
    frobenius_real_inner_smul_right]

/-- For `0 ≤ c` and a nonempty transport polytope `Matrix.transportPolytope a b`, scaling the
marginals by `c` scales `kantorovichValue` by `c`. -/
theorem kantorovichValue_smul (C : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hne : (transportPolytope a b).Nonempty) :
    kantorovichValue C (c • a) (c • b) = c * kantorovichValue C a b := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp only [zero_smul, zero_mul]
    have h0 : (0 : Matrix ι κ ℝ) ∈ transportPolytope 0 0 :=
      (mem_transportPolytope (P := 0)).2 ⟨fun _ _ ↦ le_rfl,
        (hasMarginals_def (0 : Matrix ι κ ℝ) 0 0).2 ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩⟩
    refine (kantorovichValue_eq_of_isMinOn h0 ?_).trans (inner_zero_right C)
    rw [isMinOn_iff]
    intro Q hQ
    have hQ0 := (mem_transportPolytope.1 hQ).1
    have hQrow := ((hasMarginals_def Q 0 0).1 (mem_transportPolytope.1 hQ).2).1
    have hQeq : Q = 0 := by
      ext i j
      have hle : Q i j ≤ ∑ k, Q i k :=
        Finset.single_le_sum (fun k _ ↦ hQ0 i k) (Finset.mem_univ j)
      rw [hQrow i, Pi.zero_apply] at hle
      exact le_antisymm hle (hQ0 i j)
    rw [hQeq]
  · simpa [inv_inv] using kantorovichValue_inv_smul C (inv_pos.2 hcpos) hne

end Scaling

end Papers.arxiv_2502_10607
