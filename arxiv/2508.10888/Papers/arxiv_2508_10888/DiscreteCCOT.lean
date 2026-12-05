module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mary Chriselda Antony Oliver, Emmanuel
   Hartman, Tom Needham, "Conic Formulations of Transport Metrics for Unbalanced Measure
   Networks and Hypernetworks", arXiv:2508.10888 (v2), https://arxiv.org/abs/2508.10888. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_10888/README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2508_10888.Defs

import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Discrete Semi-Couplings, Finite-Support Reduction, and Constrained Polytopes

Formalizes the discrete semi-coupling setup and polytope reduction of Section 5.5 in
`CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`) under standard Lean
axioms: discrete semi-couplings (`IsDiscreteSemiCoupling`), non-finitely-supported measure witness
(`exists_measureSemiCoupling_not_finitelySupported`), finite-support `CCOT` reduction and
attainment (`ccotDist_sq_eq_min_discrete`), the constrained polytope `Γ̄_d`
(`IsConstrainedDiscreteTuple`), and nonemptiness of its relative interior
(`exists_isRelInteriorConstrainedTuple`).

## Formalization Notes

- In Lemma 9 (`\label{def:tuple_constraints}`, `CGW_arXiv_revised.tex`, lines 1628, 1643–1658,
  1663, 1701–1722, `arXiv:2508.10888v2`), the text writes
  `Γ_d(μ_X, μ_X') × Γ_d(μ_Y, μ_Y')` instead of `Γ_d(μ_X, μ_Y) × Γ_d(μ_X', μ_Y')`, sums over the
  outer free index in the zero-slice guards of items 3–6 (and upper index `m` instead of `n'` in
  item 6), writes strict `>` at line 1663 (corrected to `≥` at line 1727), and leaves zeroed rows
  unchanged in Step 2 even when the corresponding `Ω^δ` slice is nonzero. We formalize `Γ̄_d`
  (`IsConstrainedDiscreteTuple`) on `Γ_d(μ_X, μ_Y) × Γ_d(μ_X', μ_Y')` with the complementary slice
  sums, and distribute mass proportionally to the positive `Ω^δ` slice in Step 2
  (`exists_constrainedTuple_ge_objective`, `exists_max_discreteCCOTObjective_on_constrained`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix NNReal Topology

universe u u' v v'

/-! ### 1. Discrete Semi-Couplings, Measure Embedding, and Non-Finite Support -/

section Sec1
variable {n m : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (A B : Matrix (Fin n) (Fin m) ℝ)

/-- Discrete semi-coupling `(A, B) ∈ Γ_d(a, b)` with `A, B ≥ 0`, row sums `≤ a`, col sums `≤ b`. -/
@[expose] def IsDiscreteSemiCoupling : Prop :=
  (∀ i k, 0 ≤ A i k ∧ 0 ≤ B i k) ∧ (∀ i, ∑ k, A i k ≤ a i) ∧ (∀ k, ∑ i, B i k ≤ b k)
theorem isDiscreteSemiCoupling_def : IsDiscreteSemiCoupling a b A B =
    ((∀ i k, 0 ≤ A i k ∧ 0 ≤ B i k) ∧ (∀ i, ∑ k, A i k ≤ a i) ∧ (∀ k, ∑ i, B i k ≤ b k)) := by rfl
variable {a b A B} in
@[grind =] theorem isDiscreteSemiCoupling_iff : IsDiscreteSemiCoupling a b A B ↔
    (∀ i k, 0 ≤ A i k ∧ 0 ≤ B i k) ∧ (∀ i, ∑ k, A i k ≤ a i) ∧ (∀ k, ∑ i, B i k ≤ b k) := by rfl
section Projections
variable {a b A B}
theorem IsDiscreteSemiCoupling.nonneg_left (h : IsDiscreteSemiCoupling a b A B)
    (i : Fin n) (k : Fin m) : 0 ≤ A i k := (h.1 i k).1
theorem IsDiscreteSemiCoupling.nonneg_right (h : IsDiscreteSemiCoupling a b A B)
    (i : Fin n) (k : Fin m) : 0 ≤ B i k := (h.1 i k).2
theorem IsDiscreteSemiCoupling.row_sum_le (h : IsDiscreteSemiCoupling a b A B)
    (i : Fin n) : ∑ k, A i k ≤ a i := h.2.1 i
theorem IsDiscreteSemiCoupling.col_sum_le (h : IsDiscreteSemiCoupling a b A B)
    (k : Fin m) : ∑ i, B i k ≤ b k := h.2.2 k
theorem IsDiscreteSemiCoupling.transpose_swap (h : IsDiscreteSemiCoupling a b A B) :
    IsDiscreteSemiCoupling b a Bᵀ Aᵀ :=
  ⟨fun k i ↦ ⟨h.nonneg_right i k, h.nonneg_left i k⟩, h.col_sum_le, h.row_sum_le⟩
end Projections
theorem isDiscreteSemiCoupling_zero {a : Fin n → ℝ} {b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) : IsDiscreteSemiCoupling a b 0 0 :=
  ⟨fun _ _ ↦ ⟨le_rfl, le_rfl⟩, fun i ↦ by simpa using ha i, fun k ↦ by simpa using hb k⟩
/-- Compactness of the discrete semi-coupling polytope `Γ_d(a, b)`. -/
theorem isCompact_isDiscreteSemiCoupling :
    IsCompact {p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ |
      IsDiscreteSemiCoupling a b p.1 p.2} := by
  refine ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc (b := a _)).prod
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_Icc (b := b _))).of_isClosed_subset ?_ fun ⟨A, B⟩ hAB ↦
    ⟨fun i _ k _ ↦ ⟨hAB.nonneg_left i k, (Finset.single_le_sum (fun r _ ↦ hAB.nonneg_left i r)
        (Finset.mem_univ k)).trans (hAB.row_sum_le i)⟩,
     fun i _ k _ ↦ ⟨hAB.nonneg_right i k, (Finset.single_le_sum (fun r _ ↦ hAB.nonneg_right r k)
        (Finset.mem_univ i)).trans (hAB.col_sum_le k)⟩⟩
  simp only [isDiscreteSemiCoupling_def, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ (isClosed_le continuous_const
    (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop))).inter
    ((isClosed_iInter fun i ↦ isClosed_le (f := fun p : Matrix _ _ ℝ × Matrix _ _ ℝ ↦ ∑ k, p.1 i k)
      (by fun_prop) continuous_const).inter (isClosed_iInter fun k ↦ isClosed_le
        (f := fun p : Matrix _ _ ℝ × Matrix _ _ ℝ ↦ ∑ i, p.2 i k) (by fun_prop) continuous_const))
end Sec1

private lemma dirac_sum_apply {X ι : Type*} [MeasurableSpace X] (s : Finset ι) (x : ι → X)
    (a : ι → ℝ) {E : Set X} (hE : MeasurableSet E) :
    (∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (x i)) E =
      ∑ i ∈ s, ENNReal.ofReal (a i) * E.indicator 1 (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE, ih,
      Finset.sum_insert hi]

private lemma dirac_prod_sum_apply {X Y ιX ιY : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ιX) (t : Finset ιY) (x : ιX → X) (y : ιY → Y) (A : ιX → ιY → ℝ)
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    (∑ i ∈ s, ∑ k ∈ t, ENNReal.ofReal (A i k) • Measure.dirac (x i, y k)) E =
      ∑ i ∈ s, ∑ k ∈ t, ENNReal.ofReal (A i k) * E.indicator 1 (x i, y k) := by
  simp_rw [← Finset.sum_product']
  simpa only [Finset.sum_product'] using dirac_sum_apply (s ×ˢ t) (fun p ↦ (x p.1, y p.2))
    (fun p ↦ A p.1 p.2) hE

private lemma isFiniteMeasure_dirac_sum {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (x : ι → X) (a : ι → ℝ) :
    IsFiniteMeasure (∑ i : ι, ENNReal.ofReal (a i) • Measure.dirac (x i)) :=
  ⟨by rw [dirac_sum_apply Finset.univ x a MeasurableSet.univ]; simp⟩

/-- Total real mass of a finite non-negative Dirac combination. -/
theorem real_univ_dirac_sum {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (x : ι → X) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : ι, ENNReal.ofReal (a i) • Measure.dirac (x i)).real Set.univ = ∑ i : ι, a i := by
  rw [Measure.real, dirac_sum_apply Finset.univ x a MeasurableSet.univ]
  simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ha i),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ ha i)]

section DiscreteToMeasure
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n m : ℕ}
/-- Canonical measure pair `(γ₀, γ₁)` associated to a discrete semi-coupling `(A, B)`. -/
def discreteToMeasureSemiCoupling (x : Fin n → X) (y : Fin m → Y) (x₀ : X) (y₀ : Y)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (A B : Matrix (Fin n) (Fin m) ℝ) :
    Measure (X × Y) × Measure (X × Y) :=
  ((∑ i, ∑ k, ENNReal.ofReal (A i k) • Measure.dirac (x i, y k)) +
      ∑ i, ENNReal.ofReal (a i - ∑ k, A i k) • Measure.dirac (x i, y₀),
    (∑ i, ∑ k, ENNReal.ofReal (B i k) • Measure.dirac (x i, y k)) +
      ∑ k, ENNReal.ofReal (b k - ∑ i, B i k) • Measure.dirac (x₀, y k))
theorem discreteToMeasureSemiCoupling_def (x : Fin n → X) (y : Fin m → Y) (x₀ : X) (y₀ : Y)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (A B : Matrix (Fin n) (Fin m) ℝ) :
    discreteToMeasureSemiCoupling x y x₀ y₀ a b A B =
      ((∑ i, ∑ k, ENNReal.ofReal (A i k) • Measure.dirac (x i, y k)) +
          ∑ i, ENNReal.ofReal (a i - ∑ k, A i k) • Measure.dirac (x i, y₀),
        (∑ i, ∑ k, ENNReal.ofReal (B i k) • Measure.dirac (x i, y k)) +
          ∑ k, ENNReal.ofReal (b k - ∑ i, B i k) • Measure.dirac (x₀, y k)) := by rfl

private lemma discreteToMeasure_snd_eq_map_swap (x : Fin n → X) (y : Fin m → Y) (x₀ : X) (y₀ : Y)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (A B : Matrix (Fin n) (Fin m) ℝ) :
    (discreteToMeasureSemiCoupling x y x₀ y₀ a b A B).2 =
      (discreteToMeasureSemiCoupling y x y₀ x₀ b a Bᵀ Aᵀ).1.map Prod.swap := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_swap hs, discreteToMeasureSemiCoupling_def,
    discreteToMeasureSemiCoupling_def, add_apply, add_apply, dirac_prod_sum_apply _ _ x y B hs,
    dirac_prod_sum_apply _ _ y x Bᵀ (measurable_swap hs),
    dirac_sum_apply _ (fun k ↦ (x₀, y k)) _ hs,
    dirac_sum_apply _ (fun k ↦ (y k, x₀)) _ (measurable_swap hs), Finset.sum_comm]; rfl

private lemma map_fst_discreteToMeasure (x : Fin n → X) (y : Fin m → Y) (x₀ : X) (y₀ : Y)
    {a : Fin n → ℝ} {b : Fin m → ℝ} {A B : Matrix (Fin n) (Fin m) ℝ}
    (hAB : IsDiscreteSemiCoupling a b A B) :
    (discreteToMeasureSemiCoupling x y x₀ y₀ a b A B).1.map Prod.fst =
      ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [discreteToMeasureSemiCoupling_def, Measure.map_apply measurable_fst hs, add_apply,
    dirac_prod_sum_apply _ _ x y A (measurable_fst hs),
    dirac_sum_apply _ (fun i ↦ (x i, y₀)) _ (measurable_fst hs), dirac_sum_apply _ x a hs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i ∈ s <;> simp [hi, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
    hAB.nonneg_left i k), ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ ↦ hAB.nonneg_left i k)
      (sub_nonneg.2 (hAB.row_sum_le i))]

/-- Every discrete semi-coupling `(A, B) ∈ Γ_d(a, b)` embeds into `Γ(μ_X, μ_Y)`. -/
theorem isHeteroSemiCoupling_discreteToMeasureSemiCoupling (x : Fin n → X) (y : Fin m → Y)
    (x₀ : X) (y₀ : Y) {a : Fin n → ℝ} {b : Fin m → ℝ} {A B : Matrix (Fin n) (Fin m) ℝ}
    (hAB : IsDiscreteSemiCoupling a b A B) :
    IsHeteroSemiCoupling (discreteToMeasureSemiCoupling x y x₀ y₀ a b A B).1
      (discreteToMeasureSemiCoupling x y x₀ y₀ a b A B).2
      (∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i))
      (∑ k, ENNReal.ofReal (b k) • Measure.dirac (y k)) :=
  ⟨map_fst_discreteToMeasure x y x₀ y₀ hAB, by
    rw [discreteToMeasure_snd_eq_map_swap, Measure.map_map measurable_snd measurable_swap]
    exact map_fst_discreteToMeasure y x y₀ x₀ hAB.transpose_swap⟩

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
private lemma real_snd_singleton {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] (η : Measure (U × V)) (u : U)
    (v : V) : η.real {(u, v)} = (η.map Prod.swap).real {(v, u)} := by
  simp only [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton _),
    show Prod.swap ⁻¹' ({(v, u)} : Set (V × U)) = {(u, v)} by ext ⟨_, _⟩; simp [and_comm]]

private lemma le_singleton_fst {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] {p q : ℕ}
    (u : Fin p → U) (v : Fin q → V) (u₀ : U) (v₀ : V) {c : Fin p → ℝ} {d : Fin q → ℝ}
    {M N : Matrix (Fin p) (Fin q) ℝ} (hMN : IsDiscreteSemiCoupling c d M N) (r : Fin p)
    (s : Fin q) :
    M r s ≤ (discreteToMeasureSemiCoupling u v u₀ v₀ c d M N).1.real {(u r, v s)} := by
  have := isFiniteMeasure_dirac_sum u c
  have := (isHeteroSemiCoupling_discreteToMeasureSemiCoupling u v u₀ v₀ hMN).isFiniteMeasure_fst
  rw [← ENNReal.toReal_ofReal (hMN.nonneg_left r s), Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (le_trans (le_trans (le_of_eq (by simp))
    ((Finset.single_le_sum (f := fun t ↦ ENNReal.ofReal (M r t) • Measure.dirac (u r, v t))
      (fun _ _ ↦ bot_le) (Finset.mem_univ s)) {(u r, v s)})) ?_)
  exact ((Finset.single_le_sum (f := fun a ↦ ∑ t, ENNReal.ofReal (M a t) •
    Measure.dirac (u a, v t)) (fun _ _ ↦ bot_le) (Finset.mem_univ r)) {(u r, v s)}).trans
    (by rw [discreteToMeasureSemiCoupling_def, add_apply]; exact le_self_add)

/-- Pointwise lower bound `A i k ≤ γ₀.real {(x i, y k)}` and `B i k ≤ γ₁.real {(x i, y k)}`. -/
theorem le_singleton_discreteToMeasureSemiCoupling (x : Fin n → X) (y : Fin m → Y) (x₀ : X)
    (y₀ : Y) {a : Fin n → ℝ} {b : Fin m → ℝ} {A B : Matrix (Fin n) (Fin m) ℝ}
    (hAB : IsDiscreteSemiCoupling a b A B) (i : Fin n) (k : Fin m) :
    A i k ≤ (discreteToMeasureSemiCoupling x y x₀ y₀ a b A B).1.real {(x i, y k)} ∧
      B i k ≤ (discreteToMeasureSemiCoupling x y x₀ y₀ a b A B).2.real {(x i, y k)} := by
  refine ⟨le_singleton_fst x y x₀ y₀ hAB i k, ?_⟩
  rw [discreteToMeasure_snd_eq_map_swap, real_snd_singleton]
  simpa [Measure.map_map measurable_swap measurable_swap] using
    le_singleton_fst y x y₀ x₀ hAB.transpose_swap k i

private lemma singleton_eq_fst {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] {p q : ℕ}
    {u : Fin p → U} {v : Fin q → V} {u₀ : U} {v₀ : V} (hu : Function.Injective u)
    (hv : Function.Injective v) (hv₀ : v₀ ∉ Set.range v) {c : Fin p → ℝ} {d : Fin q → ℝ}
    {M N : Matrix (Fin p) (Fin q) ℝ} (hMN : IsDiscreteSemiCoupling c d M N) (r : Fin p)
    (s : Fin q) :
    (discreteToMeasureSemiCoupling u v u₀ v₀ c d M N).1.real {(u r, v s)} = M r s := by
  have hS : MeasurableSet ({(u r, v s)} : Set (U × V)) := measurableSet_singleton _
  rw [Measure.real, discreteToMeasureSemiCoupling_def, add_apply]
  have h1 : (∑ i, ∑ k, ENNReal.ofReal (M i k) • Measure.dirac (u i, v k)) {(u r, v s)} =
      ENNReal.ofReal (M r s) := by
    rw [dirac_prod_sum_apply _ _ _ _ (fun i k ↦ M i k) hS,
      Finset.sum_eq_single r (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [show (u a, v b) ≠ (u r, v s) from fun h ↦ ha (hu (congrArg Prod.fst h))])
        (by simp),
      Finset.sum_eq_single s (fun b _ hb ↦ by
        simp [show (u r, v b) ≠ (u r, v s) from fun h ↦ hb (hv (congrArg Prod.snd h))])
        (by simp)]
    simp
  have h2 :
      (∑ i, ENNReal.ofReal (c i - ∑ k, M i k) • Measure.dirac (u i, v₀)) {(u r, v s)} = 0 := by
    rw [dirac_sum_apply _ (fun t ↦ (u t, v₀)) _ hS]
    exact Finset.sum_eq_zero fun a _ ↦ by
      simp [show (u a, v₀) ≠ (u r, v s) from fun h ↦ hv₀ ⟨s, (congrArg Prod.snd h).symm⟩]
  rw [h1, h2, add_zero, ENNReal.toReal_ofReal (hMN.nonneg_left r s)]

/-- On distinct support atoms with slack points outside `range x` and `range y`, the singleton
masses of `discreteToMeasureSemiCoupling` recover `(A, B)` entrywise. -/
theorem singleton_discreteToMeasureSemiCoupling_eq {x : Fin n → X} {y : Fin m → Y}
    {x₀ : X} {y₀ : Y} (hx : Function.Injective x) (hy : Function.Injective y)
    (hx₀ : x₀ ∉ Set.range x) (hy₀ : y₀ ∉ Set.range y)
    {a : Fin n → ℝ} {b : Fin m → ℝ} {A B : Matrix (Fin n) (Fin m) ℝ}
    (hAB : IsDiscreteSemiCoupling a b A B) (i : Fin n) (k : Fin m) :
    (discreteToMeasureSemiCoupling x y x₀ y₀ a b A B).1.real {(x i, y k)} = A i k ∧
      (discreteToMeasureSemiCoupling x y x₀ y₀ a b A B).2.real {(x i, y k)} = B i k := by
  refine ⟨singleton_eq_fst hx hy hy₀ hAB i k, ?_⟩
  rw [discreteToMeasure_snd_eq_map_swap, real_snd_singleton]
  simpa [Measure.map_map measurable_swap measurable_swap] using
    singleton_eq_fst hy hx hx₀ hAB.transpose_swap k i
end DiscreteToMeasure

/-- Properness of the discrete semi-coupling subset on `[0, 1]` with `μ_X = μ_Y = δ_0`. -/
theorem exists_measureSemiCoupling_not_finitelySupported :
    let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    let μX : Measure (Set.Icc (0 : ℝ) 1) := Measure.dirac p₀
    let μY : Measure (Set.Icc (0 : ℝ) 1) := Measure.dirac p₀
    ∃ γ₀ γ₁ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1),
      IsHeteroSemiCoupling γ₀ γ₁ μX μY ∧
      γ₀ ({(p₀, p₀)} : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1))ᶜ = 1 ∧
      γ₁ ({(p₀, p₀)} : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1))ᶜ = 1 ∧
      (∀ F : Finset (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1),
        γ₀ (F : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) = 0 ∧
          γ₁ (F : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) = 0) ∧
      γ₀.support.Infinite ∧ γ₁.support.Infinite := by
  intro p₀ μX μY; let volI : Measure unitInterval := volume
  have hat : ∀ γ : Measure (unitInterval × unitInterval), IsProbabilityMeasure γ →
      (∀ q, γ {q} = 0) → γ ({(p₀, p₀)} : Set (unitInterval × unitInterval))ᶜ = 1 ∧
        (∀ F : Finset (unitInterval × unitInterval), γ F = 0) ∧ γ.support.Infinite :=
    fun γ _ hs ↦ by
      have hF : ∀ F : Finset (unitInterval × unitInterval), γ F = 0 := fun F ↦
        le_antisymm (le_trans (measure_mono fun p hp ↦ Set.mem_iUnion₂.2 ⟨p, hp, rfl⟩)
          ((measure_biUnion_finset_le (μ := γ) F (fun q ↦ {q})).trans_eq (by simp [hs]))) bot_le
      refine ⟨by rw [measure_compl (measurableSet_singleton _) (measure_ne_top γ _), measure_univ,
          hs _, tsub_zero], hF, fun hfin ↦ (one_ne_zero (α := ℝ≥0∞)) ?_⟩
      rw [← measure_univ (μ := γ), ← union_compl_self γ.support]
      exact measure_union_null (hfin.coe_toFinset ▸ hF hfin.toFinset) Measure.measure_compl_support
  obtain ⟨hc₀, hF₀, hinf₀⟩ := hat (μX.prod volI) inferInstance fun ⟨u, v⟩ ↦ by
    rw [← singleton_prod_singleton, Measure.prod_prod, measure_singleton v, mul_zero]
  obtain ⟨hc₁, hF₁, hinf₁⟩ := hat (volI.prod μY) inferInstance fun ⟨u, v⟩ ↦ by
    rw [← singleton_prod_singleton, Measure.prod_prod, measure_singleton u, zero_mul]
  exact ⟨μX.prod volI, volI.prod μY, ⟨by simp [volI], by simp [volI]⟩, hc₀, hc₁,
    fun F ↦ ⟨hF₀ F, hF₁ F⟩, hinf₀, hinf₁⟩

/-! ### 2. Discrete Distortion Tensor, Objective, and Finite-Support `CCOT` Reduction -/

section Sec2Defs
variable {n m n' m' : ℕ}
section Tensor
variable (δ : ℝ) (Ω : ℝ → ℝ) (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
  (x : Fin n → HX.Carrier) (y : Fin m → HY.Carrier)
  (x' : Fin n' → HX.Carrier') (y' : Fin m' → HY.Carrier')
/-- Discrete distortion kernel tensor `Ω^δ_{ijkl}`. -/
@[expose] def discreteCostTensor (i : Fin n) (j : Fin n') (k : Fin m) (l : Fin m') : ℝ :=
  Ω (|HX.ω (x i, x' j) - HY.ω (y k, y' l)| / (2 * δ))
theorem discreteCostTensor_def : discreteCostTensor δ Ω HX HY x y x' y' =
    fun i j k l ↦ Ω (|HX.ω (x i, x' j) - HY.ω (y k, y' l)| / (2 * δ)) := by rfl
@[grind =] theorem discreteCostTensor_apply (i : Fin n) (j : Fin n') (k : Fin m)
    (l : Fin m') : discreteCostTensor δ Ω HX HY x y x' y' i j k l =
    Ω (|HX.ω (x i, x' j) - HY.ω (y k, y' l)| / (2 * δ)) := by rfl
end Tensor
section Objective
variable (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
  (A B : Matrix (Fin n) (Fin m) ℝ) (A' B' : Matrix (Fin n') (Fin m') ℝ)
/-- Discrete `CCOT` affinity objective `∑_{i,j,k,l} Ωd_{ijkl} √(A_{ik} B_{ik} A'_{jl} B'_{jl})`. -/
@[expose] def discreteCCOTObjective : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, Ωd i j k l * Real.sqrt (A i k * B i k * (A' j l * B' j l))
theorem discreteCCOTObjective_def : discreteCCOTObjective Ωd A B A' B' =
    ∑ i, ∑ j, ∑ k, ∑ l, Ωd i j k l * Real.sqrt (A i k * B i k * (A' j l * B' j l)) := by rfl
theorem discreteCCOTObjective_nonneg {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ}
    (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l) (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) : 0 ≤ discreteCCOTObjective Ωd A B A' B' :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hΩd i j k l) (Real.sqrt_nonneg _)
theorem continuous_discreteCCOTObjective :
    Continuous fun q : (Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ) ×
        (Matrix (Fin n') (Fin m') ℝ × Matrix (Fin n') (Fin m') ℝ) ↦
      discreteCCOTObjective Ωd q.1.1 q.1.2 q.2.1 q.2.2 := by
  simp only [discreteCCOTObjective_def]; fun_prop
end Objective
/-- Discrete `CCOT` quadratic loss over matrix pairs `(A, B)` and `(A', B')`. -/
def discreteCCOTLoss (δ : ℝ) (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (a' : Fin n' → ℝ) (b' : Fin m' → ℝ)
    (A B : Matrix (Fin n) (Fin m) ℝ) (A' B' : Matrix (Fin n') (Fin m') ℝ) : ℝ :=
  4 * δ ^ 2 * ((∑ i, a i) * (∑ j, a' j) + (∑ k, b k) * (∑ l, b' l) -
    2 * discreteCCOTObjective Ωd A B A' B')
theorem discreteCCOTLoss_def (δ : ℝ) (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (a' : Fin n' → ℝ) (b' : Fin m' → ℝ)
    (A B : Matrix (Fin n) (Fin m) ℝ) (A' B' : Matrix (Fin n') (Fin m') ℝ) :
    discreteCCOTLoss δ Ωd a b a' b' A B A' B' =
      4 * δ ^ 2 * ((∑ i, a i) * (∑ j, a' j) + (∑ k, b k) * (∑ l, b' l) -
        2 * discreteCCOTObjective Ωd A B A' B') := by rfl
/-- Minimizing `discreteCCOTLoss` over `Γ_d(a, b) × Γ_d(a', b')` is equivalent to maximizing
`discreteCCOTObjective`. -/
theorem isDiscreteCCOTMinimizer_iff_maximizer {δ : ℝ} (hδ : 0 < δ)
    (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (a' : Fin n' → ℝ) (b' : Fin m' → ℝ)
    (A₀ B₀ : Matrix (Fin n) (Fin m) ℝ) (A₀' B₀' : Matrix (Fin n') (Fin m') ℝ) :
    (∀ A B A' B', IsDiscreteSemiCoupling a b A B → IsDiscreteSemiCoupling a' b' A' B' →
        discreteCCOTLoss δ Ωd a b a' b' A₀ B₀ A₀' B₀' ≤
          discreteCCOTLoss δ Ωd a b a' b' A B A' B') ↔
      (∀ A B A' B', IsDiscreteSemiCoupling a b A B → IsDiscreteSemiCoupling a' b' A' B' →
        discreteCCOTObjective Ωd A B A' B' ≤ discreteCCOTObjective Ωd A₀ B₀ A₀' B₀') := by
  simp_rw [discreteCCOTLoss_def, mul_le_mul_iff_right₀ (by positivity : 0 < 4 * δ ^ 2)]
  constructor <;> intro h A B A' B' hAB hAB' <;> linarith [h A B A' B' hAB hAB']
end Sec2Defs

private lemma dirac_sum_image_compl {Z : Type*} {n0 : ℕ} [MeasurableSpace Z]
    [DecidableEq Z] [MeasurableSingletonClass Z] (z : Fin n0 → Z) (c : Fin n0 → ℝ) :
    (∑ i : Fin n0, ENNReal.ofReal (c i) • Measure.dirac (z i))
      ((Finset.univ.image z : Finset Z) : Set Z)ᶜ = 0 := by
  rw [dirac_sum_apply Finset.univ z c (Finset.measurableSet _).compl]
  exact Finset.sum_eq_zero fun i _ ↦ by simp

private lemma prodHellingerPairing_eq_discrete_sum {X₁ Y₁ X₂ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace Y₁] [MeasurableSpace X₂] [MeasurableSpace Y₂]
    [MeasurableSingletonClass X₁] [MeasurableSingletonClass Y₁]
    [MeasurableSingletonClass X₂] [MeasurableSingletonClass Y₂]
    {n m n' m' : ℕ} {x : Fin n → X₁} {y : Fin m → Y₁} {x' : Fin n' → X₂} {y' : Fin m' → Y₂}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hx' : Function.Injective x') (hy' : Function.Injective y')
    (a : Fin n → ℝ) (b : Fin m → ℝ) (a' : Fin n' → ℝ) (b' : Fin m' → ℝ)
    {μX : Measure X₁} {μY : Measure Y₁} {μX' : Measure X₂} {μY' : Measure Y₂}
    (hμX : μX = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i))
    (hμY : μY = ∑ k, ENNReal.ofReal (b k) • Measure.dirac (y k))
    (hμX' : μX' = ∑ j, ENNReal.ofReal (a' j) • Measure.dirac (x' j))
    (hμY' : μY' = ∑ l, ENNReal.ofReal (b' l) • Measure.dirac (y' l))
    {γ₀ γ₁ : Measure (X₁ × Y₁)} {γ₀' γ₁' : Measure (X₂ × Y₂)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ μX μY) (hγ' : IsHeteroSemiCoupling γ₀' γ₁' μX' μY')
    {Φ : (X₁ × Y₁) × (X₂ × Y₂) → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ q, 0 ≤ Φ q) :
    prodHellingerPairing Φ γ₀ γ₁ γ₀' γ₁' =
      discreteCCOTObjective (fun i j k l ↦ Φ ((x i, y k), (x' j, y' l)))
        (Matrix.of fun i k ↦ γ₀.real {(x i, y k)}) (Matrix.of fun i k ↦ γ₁.real {(x i, y k)})
        (Matrix.of fun j l ↦ γ₀'.real {(x' j, y' l)})
        (Matrix.of fun j l ↦ γ₁'.real {(x' j, y' l)}) := by
  classical
  have : IsFiniteMeasure μX := hμX ▸ isFiniteMeasure_dirac_sum x a
  have : IsFiniteMeasure μY := hμY ▸ isFiniteMeasure_dirac_sum y b
  have : IsFiniteMeasure μX' := hμX' ▸ isFiniteMeasure_dirac_sum x' a'
  have : IsFiniteMeasure μY' := hμY' ▸ isFiniteMeasure_dirac_sum y' b'
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  have := hγ'.isFiniteMeasure_fst; have := hγ'.isFiniteMeasure_snd
  let SX := Finset.univ.image x; let SY := Finset.univ.image y
  let SX' := Finset.univ.image x'; let SY' := Finset.univ.image y'
  let S := (SX ×ˢ SY) ×ˢ (SX' ×ˢ SY'); let μ := γ₀.prod γ₀'; let ν := γ₁.prod γ₁'; let σ := μ + ν
  let f := fun q ↦ Φ q * Real.sqrt (μ.rnDeriv σ q).toReal * Real.sqrt (ν.rnDeriv σ q).toReal
  let A₀ : Set ((X₁ × Y₁) × (X₂ × Y₂)) :=
    ((SX : Set X₁)ᶜ ×ˢ univ) ×ˢ univ ∪ univ ×ˢ ((SX' : Set X₂)ᶜ ×ˢ univ)
  let A₁ : Set ((X₁ × Y₁) × (X₂ × Y₂)) :=
    (univ ×ˢ (SY : Set Y₁)ᶜ) ×ˢ univ ∪ univ ×ˢ (univ ×ˢ (SY' : Set Y₂)ᶜ)
  have hA₀ : MeasurableSet A₀ := (((Finset.measurableSet SX).compl.prod .univ).prod .univ).union
    (MeasurableSet.univ.prod ((Finset.measurableSet SX').compl.prod .univ))
  have hA₁ : MeasurableSet A₁ :=
    ((MeasurableSet.univ.prod (Finset.measurableSet SY).compl).prod .univ).union
      (MeasurableSet.univ.prod (MeasurableSet.univ.prod (Finset.measurableSet SY').compl))
  have hμA₀ : μ A₀ = 0 := measure_union_null
    (by rw [Measure.prod_prod, show ((SX : Set X₁)ᶜ ×ˢ (univ : Set Y₁)) =
        Prod.fst ⁻¹' (SX : Set X₁)ᶜ by ext; simp, ← Measure.map_apply measurable_fst
        (Finset.measurableSet SX).compl, hγ.fst_eq, hμX, dirac_sum_image_compl, zero_mul])
    (by rw [Measure.prod_prod, show ((SX' : Set X₂)ᶜ ×ˢ (univ : Set Y₂)) =
        Prod.fst ⁻¹' (SX' : Set X₂)ᶜ by ext; simp, ← Measure.map_apply measurable_fst
        (Finset.measurableSet SX').compl, hγ'.fst_eq, hμX', dirac_sum_image_compl, mul_zero])
  have hνA₁ : ν A₁ = 0 := measure_union_null
    (by rw [Measure.prod_prod, show ((univ : Set X₁) ×ˢ (SY : Set Y₁)ᶜ) =
        Prod.snd ⁻¹' (SY : Set Y₁)ᶜ by ext; simp, ← Measure.map_apply measurable_snd
        (Finset.measurableSet SY).compl, hγ.snd_eq, hμY, dirac_sum_image_compl, zero_mul])
    (by rw [Measure.prod_prod, show ((univ : Set X₂) ×ˢ (SY' : Set Y₂)ᶜ) =
        Prod.snd ⁻¹' (SY' : Set Y₂)ᶜ by ext; simp, ← Measure.map_apply measurable_snd
        (Finset.measurableSet SY').compl, hγ'.snd_eq, hμY', dirac_sum_image_compl, mul_zero])
  have hf_ae : f =ᵐ[σ] (S : Set ((X₁ × Y₁) × (X₂ × Y₂))).indicator f := by
    filter_upwards [(setLIntegral_eq_zero_iff' hA₀ (Measure.measurable_rnDeriv _ _).aemeasurable).1
        (by rw [Measure.setLIntegral_rnDeriv (Measure.le_add_right le_rfl).absolutelyContinuous,
          hμA₀]),
      (setLIntegral_eq_zero_iff' hA₁ (Measure.measurable_rnDeriv _ _).aemeasurable).1
        (by rw [Measure.setLIntegral_rnDeriv (Measure.le_add_left le_rfl).absolutelyContinuous,
          hνA₁])] with q hq0 hq1
    by_cases hqS : q ∈ (S : Set ((X₁ × Y₁) × (X₂ × Y₂)))
    · rw [indicator_of_mem hqS]
    · rw [indicator_of_notMem hqS]
      have hmem : q ∈ A₀ ∨ q ∈ A₁ := by
        simp only [S, Finset.coe_product, mem_prod, Finset.mem_coe, not_and_or, A₀, A₁, mem_union,
          mem_compl_iff, mem_univ, and_true, true_and] at hqS ⊢; tauto
      rcases hmem with h0 | h1 <;> [have hz := hq0 h0; have hz := hq1 h1] <;>
        exact show Φ q * √(μ.rnDeriv (μ + ν) q).toReal *
          √(ν.rnDeriv (μ + ν) q).toReal = 0 by simp [hz]
  have hint_fin : ∀ (T : Finset ((X₁ × Y₁) × (X₂ × Y₂))),
      ∫ p in (T : Set _), f p ∂σ = ∑ p ∈ T, σ.real {p} * f p := fun T ↦ by
    suffices h : IntegrableOn f (T : Set _) σ ∧ ∫ p in (T : Set _), f p ∂σ =
        ∑ p ∈ T, σ.real {p} * f p from h.2
    induction T using Finset.induction_on with
    | empty => rw [Finset.coe_empty]; exact ⟨integrableOn_empty, by simp⟩
    | @insert c T hc ih =>
      rw [Finset.coe_insert, ← singleton_union]
      refine ⟨(integrableOn_singleton (μ := σ) (f := f)).union ih.1, ?_⟩
      rw [Measure.restrict_union (disjoint_singleton_left.2 hc) (Finset.measurableSet T),
        integral_add_measure (integrableOn_singleton (μ := σ) (f := f)) ih.1,
        Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
        Finset.sum_insert hc, ih.2, Measure.real]
  rw [prodHellingerPairing_eq_hellingerPairing_prod hΦ_meas hΦ_nn, hellingerPairing_def]
  change ∫ q, f q ∂σ = _
  rw [integral_congr_ae hf_ae, integral_indicator (Finset.measurableSet S), hint_fin S,
    show S = (SX ×ˢ SY) ×ˢ (SX' ×ˢ SY') from rfl, Finset.sum_product,
    show SX ×ˢ SY = Finset.univ.image (fun p : Fin n × Fin m ↦ (x p.1, y p.2)) by
      ext ⟨_, _⟩; simp [SX, SY],
    show SX' ×ˢ SY' = Finset.univ.image (fun q : Fin n' × Fin m' ↦ (x' q.1, y' q.2)) by
      ext ⟨_, _⟩; simp [SX', SY'],
    Finset.sum_image fun _ _ _ _ h ↦ Prod.ext (hx (congrArg Prod.fst h)) (hy (congrArg Prod.snd h))]
  trans ∑ p : Fin n × Fin m, ∑ q : Fin n' × Fin m',
      σ.real {((x p.1, y p.2), (x' q.1, y' q.2))} * f ((x p.1, y p.2), (x' q.1, y' q.2))
  · exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_image fun _ _ _ _ h ↦
      Prod.ext (hx' (congrArg Prod.fst h)) (hy' (congrArg Prod.snd h))
  simp only [Fintype.sum_prod_type]
  rw [discreteCCOTObjective_def, Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.of_apply]; set q : (X₁ × Y₁) × (X₂ × Y₂) := ((x i, y k), (x' j, y' l))
  have hsing : ∀ (η : Measure ((X₁ × Y₁) × (X₂ × Y₂))) [IsFiniteMeasure η], η ≪ σ →
      η.real {q} = (η.rnDeriv σ q).toReal * σ.real {q} := fun η _ hη ↦ by
    have h1 := congrArg (· {q}) (Measure.withDensity_rnDeriv_eq η σ hη)
    rw [withDensity_apply _ (measurableSet_singleton q), lintegral_singleton] at h1
    simp only [Measure.real, ← h1, ENNReal.toReal_mul]
  have hμq : μ.real {q} = γ₀.real {(x i, y k)} * γ₀'.real {(x' j, y' l)} := by
    simp [Measure.real, μ, q, ← singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
  have hνq : ν.real {q} = γ₁.real {(x i, y k)} * γ₁'.real {(x' j, y' l)} := by
    simp [Measure.real, ν, q, ← singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
  calc σ.real {q} * f q = Φ q * (σ.real {q} * √(μ.rnDeriv σ q).toReal *
        √(ν.rnDeriv σ q).toReal) := by dsimp only [f]; ring
    _ = Φ q * √(μ.real {q} * ν.real {q}) := by
        rw [hsing μ (Measure.le_add_right le_rfl).absolutelyContinuous,
          hsing ν (Measure.le_add_left le_rfl).absolutelyContinuous,
          Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg),
          Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
        linear_combination -Φ q * (Real.sqrt (μ.rnDeriv σ q).toReal *
          Real.sqrt (ν.rnDeriv σ q).toReal) *
          Real.mul_self_sqrt (measureReal_nonneg (μ := σ) (s := {q}))
    _ = Φ q * √(γ₀.real {(x i, y k)} * γ₁.real {(x i, y k)} *
          (γ₀'.real {(x' j, y' l)} * γ₁'.real {(x' j, y' l)})) := by rw [hμq, hνq]; congr 2; ring

private lemma row_sum_le_of_map_fst {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] {p q : ℕ}
    {u : Fin p → U} {v : Fin q → V} (hu : Function.Injective u) (hv : Function.Injective v)
    {c : Fin p → ℝ} (hc : ∀ r, 0 ≤ c r) {μU : Measure U}
    (hμU : μU = ∑ r, ENNReal.ofReal (c r) • Measure.dirac (u r))
    {η : Measure (U × V)} [IsFiniteMeasure η] (hη : η.map Prod.fst = μU) (r : Fin p) :
    ∑ s : Fin q, η.real {(u r, v s)} ≤ c r := by
  have hle : (∑ s : Fin q, η {(u r, v s)}) ≤ ENNReal.ofReal (c r) := by
    rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦ by simp [hv.ne hne])
      (fun _ _ ↦ measurableSet_singleton _)]
    refine (measure_mono (t := Prod.fst ⁻¹' {u r}) fun z hz ↦ ?_).trans ?_
    · rcases mem_iUnion₂.1 hz with ⟨s, _, hs⟩; rw [mem_singleton_iff.1 hs]; rfl
    · rw [← Measure.map_apply measurable_fst (measurableSet_singleton _), hη, hμU,
        dirac_sum_apply _ u c (measurableSet_singleton _),
        Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [hu.ne hr']) (by simp)]; simp
  simp only [Measure.real, ← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top η _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (hc r))

private lemma isDiscreteSemiCoupling_of_measure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] {n m : ℕ}
    {x : Fin n → X} {y : Fin m → Y} (hx : Function.Injective x) (hy : Function.Injective y)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    {μX : Measure X} {μY : Measure Y}
    (hμX : μX = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i))
    (hμY : μY = ∑ k, ENNReal.ofReal (b k) • Measure.dirac (y k))
    {γ₀ γ₁ : Measure (X × Y)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ μX μY) :
    IsDiscreteSemiCoupling a b (Matrix.of fun i k ↦ γ₀.real {(x i, y k)})
      (Matrix.of fun i k ↦ γ₁.real {(x i, y k)}) := by
  have : IsFiniteMeasure μX := hμX ▸ isFiniteMeasure_dirac_sum x a
  have : IsFiniteMeasure μY := hμY ▸ isFiniteMeasure_dirac_sum y b
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  refine ⟨fun _ _ ↦ ⟨measureReal_nonneg, measureReal_nonneg⟩,
    fun i ↦ by simpa using row_sum_le_of_map_fst hx hy ha hμX hγ.fst_eq i, fun k ↦ ?_⟩
  have hswap := hγ.swap; have : IsFiniteMeasure (γ₁.map Prod.swap) := hswap.isFiniteMeasure_fst
  have hcol : ∑ i, γ₁.real {(x i, y k)} = ∑ i, (γ₁.map Prod.swap).real {(y k, x i)} :=
    Finset.sum_congr rfl fun i _ ↦ real_snd_singleton γ₁ (x i) (y k)
  simpa only [Matrix.of_apply, hcol] using row_sum_le_of_map_fst hy hx hb hμY hswap.fst_eq k

/-- Embedding a discrete semi-coupling pair increases `prodHellingerPairing` over the discrete
objective. -/
theorem discreteCCOTObjective_le_prodHellinger
    {X₁ Y₁ X₂ Y₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace Y₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₂] [MeasurableSingletonClass X₁]
    [MeasurableSingletonClass Y₁] [MeasurableSingletonClass X₂] [MeasurableSingletonClass Y₂]
    {n m n' m' : ℕ} {x : Fin n → X₁} {y : Fin m → Y₁} {x' : Fin n' → X₂} {y' : Fin m' → Y₂}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hx' : Function.Injective x') (hy' : Function.Injective y')
    (a : Fin n → ℝ) (b : Fin m → ℝ) (a' : Fin n' → ℝ) (b' : Fin m' → ℝ)
    {μX : Measure X₁} {μY : Measure Y₁} {μX' : Measure X₂} {μY' : Measure Y₂}
    (hμX : μX = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i))
    (hμY : μY = ∑ k, ENNReal.ofReal (b k) • Measure.dirac (y k))
    (hμX' : μX' = ∑ j, ENNReal.ofReal (a' j) • Measure.dirac (x' j))
    (hμY' : μY' = ∑ l, ENNReal.ofReal (b' l) • Measure.dirac (y' l))
    (x₀ : X₁) (y₀ : Y₁) (x₀' : X₂) (y₀' : Y₂)
    {A B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
    (hAB : IsDiscreteSemiCoupling a b A B) (hAB' : IsDiscreteSemiCoupling a' b' A' B')
    {Φ : (X₁ × Y₁) × (X₂ × Y₂) → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ q, 0 ≤ Φ q) :
    let g := discreteToMeasureSemiCoupling x y x₀ y₀ a b A B
    let g' := discreteToMeasureSemiCoupling x' y' x₀' y₀' a' b' A' B'
    IsHeteroSemiCoupling g.1 g.2 μX μY ∧ IsHeteroSemiCoupling g'.1 g'.2 μX' μY' ∧
      discreteCCOTObjective (fun i j k l ↦ Φ ((x i, y k), (x' j, y' l))) A B A' B' ≤
        prodHellingerPairing Φ g.1 g.2 g'.1 g'.2 := by
  intro g g'
  have hg := hμX ▸ hμY ▸ isHeteroSemiCoupling_discreteToMeasureSemiCoupling x y x₀ y₀ hAB
  have hg' := hμX' ▸ hμY' ▸ isHeteroSemiCoupling_discreteToMeasureSemiCoupling x' y' x₀' y₀' hAB'
  refine ⟨hg, hg', ?_⟩
  rw [prodHellingerPairing_eq_discrete_sum hx hy hx' hy' a b a' b' hμX hμY hμX' hμY' hg hg'
      hΦ_meas hΦ_nn, discreteCCOTObjective_def, discreteCCOTObjective_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (hΦ_nn _)
  have h1 := le_singleton_discreteToMeasureSemiCoupling x y x₀ y₀ hAB i k
  have h2 := le_singleton_discreteToMeasureSemiCoupling x' y' x₀' y₀' hAB' j l
  exact mul_le_mul (mul_le_mul h1.1 h1.2 (hAB.nonneg_right i k) measureReal_nonneg)
    (mul_le_mul h2.1 h2.2 (hAB'.nonneg_right j l) measureReal_nonneg)
    (mul_nonneg (hAB'.nonneg_left j l) (hAB'.nonneg_right j l))
    (mul_nonneg measureReal_nonneg measureReal_nonneg)

/-- Finite-dimensional reduction and attainment of `ccotDist` between finitely supported measure
hypernetworks on distinct support atoms. -/
theorem ccotDist_sq_eq_min_discrete {n m n' m' : ℕ} {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
    {x : Fin n → HX.Carrier} {y : Fin m → HY.Carrier}
    {x' : Fin n' → HX.Carrier'} {y' : Fin m' → HY.Carrier'}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hx' : Function.Injective x') (hy' : Function.Injective y')
    {a : Fin n → ℝ} {b : Fin m → ℝ} {a' : Fin n' → ℝ} {b' : Fin m' → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) (ha' : ∀ j, 0 ≤ a' j) (hb' : ∀ l, 0 ≤ b' l)
    (hμX : HX.μ = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i))
    (hμY : HY.μ = ∑ k, ENNReal.ofReal (b k) • Measure.dirac (y k))
    (hμX' : HX.μ' = ∑ j, ENNReal.ofReal (a' j) • Measure.dirac (x' j))
    (hμY' : HY.μ' = ∑ l, ENNReal.ofReal (b' l) • Measure.dirac (y' l)) :
    ccotDist δ Ω HX HY ^ 2 = sInf {r : ℝ | ∃ A B A' B',
        IsDiscreteSemiCoupling a b A B ∧ IsDiscreteSemiCoupling a' b' A' B' ∧
          discreteCCOTLoss δ (discreteCostTensor δ Ω HX HY x y x' y')
            a b a' b' A B A' B' = r} ∧
      ∃ A B : Matrix (Fin n) (Fin m) ℝ, ∃ A' B' : Matrix (Fin n') (Fin m') ℝ,
        IsDiscreteSemiCoupling a b A B ∧ IsDiscreteSemiCoupling a' b' A' B' ∧
        (∀ C D C' D', IsDiscreteSemiCoupling a b C D → IsDiscreteSemiCoupling a' b' C' D' →
          discreteCCOTObjective (discreteCostTensor δ Ω HX HY x y x' y') C D C' D' ≤
            discreteCCOTObjective (discreteCostTensor δ Ω HX HY x y x' y') A B A' B') ∧
        (∀ C D C' D', IsDiscreteSemiCoupling a b C D → IsDiscreteSemiCoupling a' b' C' D' →
          discreteCCOTLoss δ (discreteCostTensor δ Ω HX HY x y x' y') a b a' b' A B A' B' ≤
            discreteCCOTLoss δ (discreteCostTensor δ Ω HX HY x y x' y') a b a' b' C D C' D') ∧
        ccotDist δ Ω HX HY ^ 2 =
          4 * δ ^ 2 * (HX.μ.real Set.univ * HX.μ'.real Set.univ +
            HY.μ.real Set.univ * HY.μ'.real Set.univ -
            2 * discreteCCOTObjective (discreteCostTensor δ Ω HX HY x y x' y') A B A' B') ∧
        ccotDist δ Ω HX HY =
          2 * δ * Real.sqrt (HX.μ.real Set.univ * HX.μ'.real Set.univ +
            HY.μ.real Set.univ * HY.μ'.real Set.univ -
            2 * discreteCCOTObjective (discreteCostTensor δ Ω HX HY x y x' y') A B A' B') := by
  set Ωd := discreteCostTensor δ Ω HX HY x y x' y'
  have hmX : HX.μ.real Set.univ = ∑ i, a i := hμX ▸ real_univ_dirac_sum x a ha
  have hmY : HY.μ.real Set.univ = ∑ k, b k := hμY ▸ real_univ_dirac_sum y b hb
  have hmX' : HX.μ'.real Set.univ = ∑ j, a' j := hμX' ▸ real_univ_dirac_sum x' a' ha'
  have hmY' : HY.μ'.real Set.univ = ∑ l, b' l := hμY' ▸ real_univ_dirac_sum y' b' hb'
  obtain ⟨⟨⟨A, B⟩, ⟨A', B'⟩⟩, ⟨hAB, hAB'⟩, hmaxK⟩ := ((isCompact_isDiscreteSemiCoupling a b).prod
    (isCompact_isDiscreteSemiCoupling a' b')).exists_isMaxOn
    ⟨((0, 0), (0, 0)), isDiscreteSemiCoupling_zero ha hb, isDiscreteSemiCoupling_zero ha' hb'⟩
    (continuous_discreteCCOTObjective Ωd).continuousOn
  have hmax : ∀ C D C' D', IsDiscreteSemiCoupling a b C D → IsDiscreteSemiCoupling a' b' C' D' →
      discreteCCOTObjective Ωd C D C' D' ≤ discreteCCOTObjective Ωd A B A' B' :=
    fun C D C' D' hCD hCD' ↦ isMaxOn_iff.1 hmaxK ((C, D), (C', D')) ⟨hCD, hCD'⟩
  have hmin := (isDiscreteCCOTMinimizer_iff_maximizer hδ Ωd a b a' b' A B A' B').2 hmax
  have hΩd_eq : (fun i j k l ↦ ccotDistortionKernel δ Ω HX HY ((x i, y k), (x' j, y' l))) = Ωd :=
    funext fun i ↦ funext fun j ↦ funext fun k ↦ funext fun l ↦
      (ccotDistortionKernel_apply ..).trans (discreteCostTensor_apply ..).symm
  have hbounds : (∀ C D C' D', IsDiscreteSemiCoupling a b C D → IsDiscreteSemiCoupling a' b' C' D' →
        ccotDist δ Ω HX HY ^ 2 ≤ discreteCCOTLoss δ Ωd a b a' b' C D C' D') ∧
      discreteCCOTLoss δ Ωd a b a' b' A B A' B' ≤ ccotDist δ Ω HX HY ^ 2 := by
    by_cases hemp : IsEmpty HX.Carrier ∨ IsEmpty HY.Carrier ∨
        IsEmpty HX.Carrier' ∨ IsEmpty HY.Carrier'
    · have h_eq : ∀ C D C' D',
          ccotDist δ Ω HX HY ^ 2 = discreteCCOTLoss δ Ωd a b a' b' C D C' D' := fun C D C' D' ↦ by
        have hobj0 : discreteCCOTObjective Ωd C D C' D' = 0 := by
          rw [discreteCCOTObjective_def]
          rcases hemp with h | h | h | h
          · have : IsEmpty (Fin n) := Function.isEmpty x; simp
          · have : IsEmpty (Fin m) := Function.isEmpty y; simp
          · have : IsEmpty (Fin n') := Function.isEmpty x'; simp
          · have : IsEmpty (Fin m') := Function.isEmpty y'; simp
        have hdist : ccotDist δ Ω HX HY = 2 * |δ| * Real.sqrt
            (HX.μ.real Set.univ * HX.μ'.real Set.univ +
              HY.μ.real Set.univ * HY.μ'.real Set.univ) := by
          rcases hemp with h | h | h | h
          · have hμ0 : HX.μ = 0 := Subsingleton.elim HX.μ 0
            rw [ccotDist_eq_of_prod_zero_left δ hΩ (Or.inl hμ0), hμ0]; simp [Measure.real]
          · have hμ0 : HY.μ = 0 := Subsingleton.elim HY.μ 0
            rw [ccotDist_eq_of_prod_zero_right δ hΩ (Or.inl hμ0), hμ0]; simp [Measure.real]
          · have hμ0 : HX.μ' = 0 := Subsingleton.elim HX.μ' 0
            rw [ccotDist_eq_of_prod_zero_left δ hΩ (Or.inr hμ0), hμ0]; simp [Measure.real]
          · have hμ0 : HY.μ' = 0 := Subsingleton.elim HY.μ' 0
            rw [ccotDist_eq_of_prod_zero_right δ hΩ (Or.inr hμ0), hμ0]; simp [Measure.real]
        have hsq : ccotDist δ Ω HX HY ^ 2 =
            4 * δ ^ 2 * (HX.μ.real Set.univ * HX.μ'.real Set.univ +
              HY.μ.real Set.univ * HY.μ'.real Set.univ) := by
          rw [hdist, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]; ring
        rw [hsq, discreteCCOTLoss_def, hobj0, hmX, hmY, hmX', hmY']; ring
      exact ⟨fun C D C' D' _ _ ↦ (h_eq C D C' D').le, (h_eq A B A' B').ge⟩
    · push Not at hemp
      obtain ⟨hX, hY, hX', hY'⟩ := hemp
      have : Nonempty HX.Carrier := hX
      have : Nonempty HY.Carrier := hY
      have : Nonempty HX.Carrier' := hX'
      have : Nonempty HY.Carrier' := hY'
      obtain ⟨x₀⟩ := hX; obtain ⟨y₀⟩ := hY; obtain ⟨x₀'⟩ := hX'; obtain ⟨y₀'⟩ := hY'
      refine ⟨fun C D C' D' hCD hCD' ↦ ?_,
        le_ccotDist_sq_of_forall δ Ω HX HY fun γ₀ γ₁ γ₀' γ₁' hγ hγ' ↦ ?_⟩
      · obtain ⟨hg, hg', hobj_le⟩ := discreteCCOTObjective_le_prodHellinger hx hy hx' hy' a b a' b'
          hμX hμY hμX' hμY' x₀ y₀ x₀' y₀' hCD hCD' (measurable_ccotDistortionKernel δ HX HY hΩ)
          (fun q ↦ by rw [ccotDistortionKernel_apply]; exact hΩ.nonneg _)
        refine (ccotDist_sq_le_ccotLoss δ Ω hg hg').trans ?_
        rw [ccotLoss_eq_prodHellingerPairing δ hΩ hg hg', discreteCCOTLoss_def, hmX, hmY, hmX',
          hmY']
        have h4 : 0 ≤ 4 * δ ^ 2 := by positivity
        rw [hΩd_eq] at hobj_le; nlinarith
      · rw [ccotLoss_eq_prodHellingerPairing δ hΩ hγ hγ',
          prodHellingerPairing_eq_discrete_sum hx hy hx' hy' a b a' b' hμX hμY hμX' hμY' hγ hγ'
            (measurable_ccotDistortionKernel δ HX HY hΩ)
            (fun q ↦ by rw [ccotDistortionKernel_apply]; exact hΩ.nonneg _), hΩd_eq]
        have hle := hmin _ _ _ _ (isDiscreteSemiCoupling_of_measure hx hy ha hb hμX hμY hγ)
          (isDiscreteSemiCoupling_of_measure hx' hy' ha' hb' hμX' hμY' hγ')
        simp only [discreteCCOTLoss_def, ← hmX, ← hmY, ← hmX', ← hmY'] at hle ⊢; linarith
  obtain ⟨hupper, hlower⟩ := hbounds
  have heq_sq := le_antisymm (hupper A B A' B' hAB hAB') hlower
  have hformula : ccotDist δ Ω HX HY ^ 2 = 4 * δ ^ 2 * (HX.μ.real Set.univ *
      HX.μ'.real Set.univ + HY.μ.real Set.univ * HY.μ'.real Set.univ -
      2 * discreteCCOTObjective Ωd A B A' B') := by
    rw [heq_sq, discreteCCOTLoss_def, hmX, hmY, hmX', hmY']
  refine ⟨le_antisymm (le_csInf ⟨_, A, B, A', B', hAB, hAB', rfl⟩
        fun _ ⟨_, _, _, _, hCD, hCD', hr⟩ ↦ hr ▸ hupper _ _ _ _ hCD hCD')
      (heq_sq ▸ csInf_le ⟨0, fun _ ⟨_, _, _, _, hCD, hCD', hr⟩ ↦
          hr ▸ (sq_nonneg _).trans (hupper _ _ _ _ hCD hCD')⟩ ⟨A, B, A', B', hAB, hAB', rfl⟩),
    A, B, A', B', hAB, hAB', hmax, hmin, hformula, ?_⟩
  rw [← Real.sqrt_sq (ccotDist_nonneg δ Ω HX HY), hformula,
    show (4 * δ ^ 2 : ℝ) = (2 * δ) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

/-! ### 3. Constrained Block Polytopes and Two-Step Attainment Reduction -/

section Sec3Defs
variable {n m n' m' : ℕ} (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
  (a : Fin n → ℝ) (b : Fin m → ℝ) (a' : Fin n' → ℝ) (b' : Fin m' → ℝ)

/-- Constrained first-block polytope `C_A` for `A : Matrix (Fin n) (Fin m) ℝ`. -/
@[expose] def blockSetA : Set (Matrix (Fin n) (Fin m) ℝ) :=
  {A | (∀ i k, 0 ≤ A i k) ∧ (∀ i k, (∑ j, ∑ l, Ωd i j k l = 0) → A i k = 0) ∧
    (∀ i, ∑ k, A i k = if ∑ k, ∑ j, ∑ l, Ωd i j k l = 0 then 0 else a i)}
/-- Constrained second-block polytope `C_B` for `B : Matrix (Fin n) (Fin m) ℝ`. -/
@[expose] def blockSetB : Set (Matrix (Fin n) (Fin m) ℝ) :=
  {B | (∀ i k, 0 ≤ B i k) ∧ (∀ i k, (∑ j, ∑ l, Ωd i j k l = 0) → B i k = 0) ∧
    (∀ k, ∑ i, B i k = if ∑ i, ∑ j, ∑ l, Ωd i j k l = 0 then 0 else b k)}
/-- Constrained third-block polytope `C_{A'}` for `A' : Matrix (Fin n') (Fin m') ℝ`. -/
@[expose] def blockSetA' : Set (Matrix (Fin n') (Fin m') ℝ) :=
  {A' | (∀ j l, 0 ≤ A' j l) ∧ (∀ j l, (∑ i, ∑ k, Ωd i j k l = 0) → A' j l = 0) ∧
    (∀ j, ∑ l, A' j l = if ∑ l, ∑ i, ∑ k, Ωd i j k l = 0 then 0 else a' j)}
/-- Constrained fourth-block polytope `C_{B'}` for `B' : Matrix (Fin n') (Fin m') ℝ`. -/
@[expose] def blockSetB' : Set (Matrix (Fin n') (Fin m') ℝ) :=
  {B' | (∀ j l, 0 ≤ B' j l) ∧ (∀ j l, (∑ i, ∑ k, Ωd i j k l = 0) → B' j l = 0) ∧
    (∀ l, ∑ j, B' j l = if ∑ j, ∑ i, ∑ k, Ωd i j k l = 0 then 0 else b' l)}

section MemSets
variable {Ωd a b a' b'} {A B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
@[grind =] theorem mem_blockSetA_iff : A ∈ blockSetA Ωd a ↔ (∀ i k, 0 ≤ A i k) ∧
    (∀ i k, (∑ j, ∑ l, Ωd i j k l = 0) → A i k = 0) ∧
    (∀ i, ∑ k, A i k = if ∑ k, ∑ j, ∑ l, Ωd i j k l = 0 then 0 else a i) := by rfl
@[grind =] theorem mem_blockSetB_iff : B ∈ blockSetB Ωd b ↔ (∀ i k, 0 ≤ B i k) ∧
    (∀ i k, (∑ j, ∑ l, Ωd i j k l = 0) → B i k = 0) ∧
    (∀ k, ∑ i, B i k = if ∑ i, ∑ j, ∑ l, Ωd i j k l = 0 then 0 else b k) := by rfl
@[grind =] theorem mem_blockSetA'_iff : A' ∈ blockSetA' Ωd a' ↔ (∀ j l, 0 ≤ A' j l) ∧
    (∀ j l, (∑ i, ∑ k, Ωd i j k l = 0) → A' j l = 0) ∧
    (∀ j, ∑ l, A' j l = if ∑ l, ∑ i, ∑ k, Ωd i j k l = 0 then 0 else a' j) := by rfl
@[grind =] theorem mem_blockSetB'_iff : B' ∈ blockSetB' Ωd b' ↔ (∀ j l, 0 ≤ B' j l) ∧
    (∀ j l, (∑ i, ∑ k, Ωd i j k l = 0) → B' j l = 0) ∧
    (∀ l, ∑ j, B' j l = if ∑ j, ∑ i, ∑ k, Ωd i j k l = 0 then 0 else b' l) := by rfl
end MemSets

/-- Constrained discrete semi-coupling subset `Γ̄_d ⊆ Γ_d(a, b) × Γ_d(a', b')`. -/
@[expose] def IsConstrainedDiscreteTuple (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) : Prop :=
  IsDiscreteSemiCoupling a b A B ∧ IsDiscreteSemiCoupling a' b' A' B' ∧
    (∀ i k, (∑ j, ∑ l, Ωd i j k l = 0) → A i k = 0 ∧ B i k = 0) ∧
    (∀ j l, (∑ i, ∑ k, Ωd i j k l = 0) → A' j l = 0 ∧ B' j l = 0) ∧
    (∀ i, ∑ k, A i k = if ∑ k, ∑ j, ∑ l, Ωd i j k l = 0 then 0 else a i) ∧
    (∀ k, ∑ i, B i k = if ∑ i, ∑ j, ∑ l, Ωd i j k l = 0 then 0 else b k) ∧
    (∀ j, ∑ l, A' j l = if ∑ l, ∑ i, ∑ k, Ωd i j k l = 0 then 0 else a' j) ∧
    (∀ l, ∑ j, B' j l = if ∑ j, ∑ i, ∑ k, Ωd i j k l = 0 then 0 else b' l)

theorem isConstrainedDiscreteTuple_def (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) :
    IsConstrainedDiscreteTuple Ωd a b a' b' A B A' B' =
      (IsDiscreteSemiCoupling a b A B ∧ IsDiscreteSemiCoupling a' b' A' B' ∧
        (∀ i k, (∑ j, ∑ l, Ωd i j k l = 0) → A i k = 0 ∧ B i k = 0) ∧
        (∀ j l, (∑ i, ∑ k, Ωd i j k l = 0) → A' j l = 0 ∧ B' j l = 0) ∧
        (∀ i, ∑ k, A i k = if ∑ k, ∑ j, ∑ l, Ωd i j k l = 0 then 0 else a i) ∧
        (∀ k, ∑ i, B i k = if ∑ i, ∑ j, ∑ l, Ωd i j k l = 0 then 0 else b k) ∧
        (∀ j, ∑ l, A' j l = if ∑ l, ∑ i, ∑ k, Ωd i j k l = 0 then 0 else a' j) ∧
        (∀ l, ∑ j, B' j l = if ∑ j, ∑ i, ∑ k, Ωd i j k l = 0 then 0 else b' l)) := by rfl

section ConstrainedMem
variable {Ωd a b a' b'}
@[grind =] theorem isConstrainedDiscreteTuple_iff {A B : Matrix (Fin n) (Fin m) ℝ}
    {A' B' : Matrix (Fin n') (Fin m') ℝ} :
    IsConstrainedDiscreteTuple Ωd a b a' b' A B A' B' ↔
      IsDiscreteSemiCoupling a b A B ∧ IsDiscreteSemiCoupling a' b' A' B' ∧
        (∀ i k, (∑ j, ∑ l, Ωd i j k l = 0) → A i k = 0 ∧ B i k = 0) ∧
        (∀ j l, (∑ i, ∑ k, Ωd i j k l = 0) → A' j l = 0 ∧ B' j l = 0) ∧
        (∀ i, ∑ k, A i k = if ∑ k, ∑ j, ∑ l, Ωd i j k l = 0 then 0 else a i) ∧
        (∀ k, ∑ i, B i k = if ∑ i, ∑ j, ∑ l, Ωd i j k l = 0 then 0 else b k) ∧
        (∀ j, ∑ l, A' j l = if ∑ l, ∑ i, ∑ k, Ωd i j k l = 0 then 0 else a' j) ∧
        (∀ l, ∑ j, B' j l = if ∑ j, ∑ i, ∑ k, Ωd i j k l = 0 then 0 else b' l) := by rfl

/-- Product decomposition of `Γ̄_d` into `blockSetA × blockSetB × blockSetA' × blockSetB'`. -/
theorem isConstrainedDiscreteTuple_iff_mem_blockSets
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) (ha' : ∀ j, 0 ≤ a' j) (hb' : ∀ l, 0 ≤ b' l)
    {A B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ} :
    IsConstrainedDiscreteTuple Ωd a b a' b' A B A' B' ↔
      A ∈ blockSetA Ωd a ∧ B ∈ blockSetB Ωd b ∧
        A' ∈ blockSetA' Ωd a' ∧ B' ∈ blockSetB' Ωd b' :=
  ⟨fun ⟨hAB, hAB', h0AB, h0AB', hsA, hsB, hsA', hsB'⟩ ↦
      ⟨⟨hAB.nonneg_left, fun i k h ↦ (h0AB i k h).1, hsA⟩,
       ⟨hAB.nonneg_right, fun i k h ↦ (h0AB i k h).2, hsB⟩,
       ⟨hAB'.nonneg_left, fun j l h ↦ (h0AB' j l h).1, hsA'⟩,
       ⟨hAB'.nonneg_right, fun j l h ↦ (h0AB' j l h).2, hsB'⟩⟩,
    fun ⟨⟨hAn, hA0, hsA⟩, ⟨hBn, hB0, hsB⟩, ⟨hA'n, hA'0, hsA'⟩, ⟨hB'n, hB'0, hsB'⟩⟩ ↦
      ⟨⟨fun i k ↦ ⟨hAn i k, hBn i k⟩, fun i ↦ by rw [hsA i]; split_ifs <;> [exact ha i; rfl],
        fun k ↦ by rw [hsB k]; split_ifs <;> [exact hb k; rfl]⟩,
       ⟨fun j l ↦ ⟨hA'n j l, hB'n j l⟩, fun j ↦ by rw [hsA' j]; split_ifs <;> [exact ha' j; rfl],
        fun l ↦ by rw [hsB' l]; split_ifs <;> [exact hb' l; rfl]⟩,
       fun i k h ↦ ⟨hA0 i k h, hB0 i k h⟩, fun j l h ↦ ⟨hA'0 j l h, hB'0 j l h⟩,
       hsA, hsB, hsA', hsB'⟩⟩
end ConstrainedMem
end Sec3Defs

private def rowConstrainedSet {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (c : Fin p → ℝ) :
    Set (Matrix (Fin p) (Fin q) ℝ) :=
  {M | (∀ u v, 0 ≤ M u v) ∧ (∀ u v, W u v = 0 → M u v = 0) ∧
    (∀ u, ∑ v, M u v = if ∑ v, W u v = 0 then 0 else c u)}

private lemma isCompact_rowConstrainedSet {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ)
    (c : Fin p → ℝ) : IsCompact (rowConstrainedSet W c) := by
  refine (isCompact_univ_pi fun u ↦ isCompact_univ_pi fun _ : Fin q ↦
      isCompact_Icc (a := 0) (b := max 0 (c u))).of_isClosed_subset ?_
      fun M ⟨hMn, _, hMs⟩ u _ v _ ↦ ⟨hMn u v,
        (Finset.single_le_sum (fun r _ ↦ hMn u r) (Finset.mem_univ v)).trans <| by
          rw [hMs u]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]⟩
  simp only [rowConstrainedSet, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ by
        by_cases hW : W u v = 0
        · exact isClosed_iInter fun _ ↦ isClosed_eq
            (f := fun M : Matrix (Fin p) (Fin q) ℝ ↦ M u v) (by fun_prop) continuous_const
        · exact isClosed_iInter fun h ↦ absurd h hW).inter
      (isClosed_iInter fun u ↦ isClosed_eq
        (f := fun M : Matrix (Fin p) (Fin q) ℝ ↦ ∑ v, M u v) (by fun_prop) continuous_const))

private def projectRowConstrained {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (c : Fin p → ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  let M₁ : Matrix (Fin p) (Fin q) ℝ := Matrix.of fun u v ↦ if W u v = 0 then 0 else M u v
  Matrix.of fun u v ↦
    if 0 < ∑ r, M₁ u r then c u * M₁ u v / ∑ r, M₁ u r
    else if ∑ r, W u r = 0 then 0 else c u * W u v / ∑ r, W u r

private lemma projectRowConstrained_spec {p q : ℕ} {W : Matrix (Fin p) (Fin q) ℝ}
    (hW : ∀ u v, 0 ≤ W u v) {c : Fin p → ℝ} (hc : ∀ u, 0 ≤ c u)
    {M : Matrix (Fin p) (Fin q) ℝ} (hMn : ∀ u v, 0 ≤ M u v) (hMs : ∀ u, ∑ v, M u v ≤ c u) :
    let M₂ := projectRowConstrained W c M
    M₂ ∈ rowConstrainedSet W c ∧ (∀ u v, W u v ≠ 0 → M u v ≤ M₂ u v) ∧
      (M = 0 → ∀ u v, 0 < W u v → 0 < c u → 0 < M₂ u v) := by
  intro M₂
  let M₁ : Matrix (Fin p) (Fin q) ℝ := Matrix.of fun u v ↦ if W u v = 0 then 0 else M u v
  have hM₁_nn : ∀ u v, 0 ≤ M₁ u v := fun u v ↦ by
    dsimp [M₁]; split_ifs <;> [exact le_rfl; exact hMn u v]
  have hM₁_le : ∀ u v, M₁ u v ≤ M u v := fun u v ↦ by
    dsimp [M₁]; split_ifs <;> [exact hMn u v; exact le_rfl]
  have hW0 : ∀ u, ∑ r, W u r = 0 ↔ ∀ r, W u r = 0 := fun u ↦ by
    simp [Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hW u r]
  refine ⟨⟨fun u v ↦ ?_, fun u v h0 ↦ ?_, fun u ↦ ?_⟩, fun u v hne ↦ ?_, fun h0 u v hWp hcp ↦ ?_⟩
  · change 0 ≤ if 0 < ∑ r, M₁ u r then c u * M₁ u v / ∑ r, M₁ u r
      else if ∑ r, W u r = 0 then 0 else c u * W u v / ∑ r, W u r
    split_ifs with h1 _
    · exact div_nonneg (mul_nonneg (hc u) (hM₁_nn u v)) h1.le
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hc u) (hW u v)) (Finset.sum_nonneg fun r _ ↦ hW u r)
  · change (if 0 < ∑ r, M₁ u r then c u * M₁ u v / ∑ r, M₁ u r
      else if ∑ r, W u r = 0 then 0 else c u * W u v / ∑ r, W u r) = 0
    have hM₁0 : M₁ u v = 0 := by dsimp [M₁]; simp [h0]
    split_ifs <;> simp [h0, hM₁0]
  · change (∑ v, if 0 < ∑ r, M₁ u r then c u * M₁ u v / ∑ r, M₁ u r
      else if ∑ r, W u r = 0 then 0 else c u * W u v / ∑ r, W u r) =
      if ∑ v, W u v = 0 then 0 else c u
    by_cases h1 : 0 < ∑ r, M₁ u r
    · have hW_ne : ∑ r, W u r ≠ 0 := fun h0 ↦ h1.ne' <| Finset.sum_eq_zero fun r _ ↦ by
        simp [M₁, (hW0 u).1 h0 r]
      simp [h1, hW_ne, ← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ (c u) h1.ne']
    · by_cases h2 : ∑ r, W u r = 0
      · simp [h1, h2]
      · simp [h1, h2, ← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ (c u) h2]
  · have hM₁_eq : M₁ u v = M u v := by dsimp [M₁]; simp [hne]
    have hW_ne : ∑ r, W u r ≠ 0 := fun h0 ↦ hne ((hW0 u).1 h0 v)
    change M u v ≤ if 0 < ∑ r, M₁ u r then c u * M₁ u v / ∑ r, M₁ u r
      else if ∑ r, W u r = 0 then 0 else c u * W u v / ∑ r, W u r
    by_cases h1 : 0 < ∑ r, M₁ u r
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd h1 h), ← hM₁_eq, le_div_iff₀ h1, mul_comm (M₁ u v)]
      exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun r _ ↦ hM₁_le u r).trans (hMs u))
        (hM₁_nn u v)
    · have hMv0 : M u v = 0 := hM₁_eq ▸ (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        hM₁_nn u r).1 (le_antisymm (not_lt.1 h1) (Finset.sum_nonneg fun r _ ↦ hM₁_nn u r))
        v (Finset.mem_univ v)
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h h1), ite_eq_right_iff.2 (fun h ↦ absurd h hW_ne),
        hMv0]
      exact div_nonneg (mul_nonneg (hc u) (hW u v)) (Finset.sum_nonneg fun r _ ↦ hW u r)
  · have hWs : 0 < ∑ r, W u r :=
      lt_of_lt_of_le hWp (Finset.single_le_sum (fun r _ ↦ hW u r) (Finset.mem_univ v))
    have hM₁_s : ∑ r, M₁ u r = 0 := Finset.sum_eq_zero fun r _ ↦ by simp [M₁, h0]
    change 0 < if 0 < ∑ r, M₁ u r then c u * M₁ u v / ∑ r, M₁ u r
      else if ∑ r, W u r = 0 then 0 else c u * W u v / ∑ r, W u r
    split_ifs with h1 h2
    · linarith
    · exact absurd h2 hWs.ne'
    · exact div_pos (mul_pos hcp hWp) hWs

private lemma transpose_image_rowConstrainedSet {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    (c : Fin q → ℝ) :
    (fun M : Matrix (Fin q) (Fin p) ℝ ↦ Mᵀ) '' rowConstrainedSet W c =
      {B : Matrix (Fin p) (Fin q) ℝ | (∀ u v, 0 ≤ B u v) ∧ (∀ u v, W v u = 0 → B u v = 0) ∧
        (∀ v, ∑ u, B u v = if ∑ u, W v u = 0 then 0 else c v)} := by
  ext B; exact ⟨fun ⟨M, hM, hMB⟩ ↦ hMB ▸ ⟨fun u v ↦ hM.1 v u, fun u v h ↦ hM.2.1 v u h, hM.2.2⟩,
    fun hB ↦ ⟨Bᵀ, ⟨fun v u ↦ hB.1 u v, fun v u h ↦ hB.2.1 u v h, hB.2.2⟩, rfl⟩⟩

section CompactBlocks
variable {n m n' m' : ℕ} (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
theorem isCompact_blockSetA (a : Fin n → ℝ) : IsCompact (blockSetA Ωd a) :=
  isCompact_rowConstrainedSet (Matrix.of fun i k ↦ ∑ j, ∑ l, Ωd i j k l) a
theorem isCompact_blockSetB (b : Fin m → ℝ) : IsCompact (blockSetB Ωd b) :=
  (show blockSetB Ωd b = (fun M : Matrix (Fin m) (Fin n) ℝ ↦ Mᵀ) ''
      rowConstrainedSet (Matrix.of fun k i ↦ ∑ j, ∑ l, Ωd i j k l) b by
    rw [transpose_image_rowConstrainedSet]; rfl) ▸
    (isCompact_rowConstrainedSet _ _).image (by fun_prop)
theorem isCompact_blockSetA' (a' : Fin n' → ℝ) : IsCompact (blockSetA' Ωd a') :=
  isCompact_rowConstrainedSet (Matrix.of fun j l ↦ ∑ i, ∑ k, Ωd i j k l) a'
theorem isCompact_blockSetB' (b' : Fin m' → ℝ) : IsCompact (blockSetB' Ωd b') :=
  (show blockSetB' Ωd b' = (fun M : Matrix (Fin m') (Fin n') ℝ ↦ Mᵀ) ''
      rowConstrainedSet (Matrix.of fun l j ↦ ∑ i, ∑ k, Ωd i j k l) b' by
    rw [transpose_image_rowConstrainedSet]; rfl) ▸
    (isCompact_rowConstrainedSet _ _).image (by fun_prop)
end CompactBlocks

/-- Two-step projection onto `Γ̄_d`: every `(A, B, A', B') ∈ Γ_d(a, b) × Γ_d(a', b')` is
dominated in `discreteCCOTObjective` by an element of `IsConstrainedDiscreteTuple`. -/
theorem exists_constrainedTuple_ge_objective {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} {b : Fin m → ℝ} {a' : Fin n' → ℝ} {b' : Fin m' → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) (ha' : ∀ j, 0 ≤ a' j) (hb' : ∀ l, 0 ≤ b' l)
    {A B : Matrix (Fin n) (Fin m) ℝ} {A' B' : Matrix (Fin n') (Fin m') ℝ}
    (hAB : IsDiscreteSemiCoupling a b A B) (hAB' : IsDiscreteSemiCoupling a' b' A' B') :
    ∃ Ah Bh : Matrix (Fin n) (Fin m) ℝ, ∃ Ah' Bh' : Matrix (Fin n') (Fin m') ℝ,
      IsConstrainedDiscreteTuple Ωd a b a' b' Ah Bh Ah' Bh' ∧
      discreteCCOTObjective Ωd A B A' B' ≤ discreteCCOTObjective Ωd Ah Bh Ah' Bh' := by
  let W : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i k ↦ ∑ j, ∑ l, Ωd i j k l
  let W' : Matrix (Fin n') (Fin m') ℝ := Matrix.of fun j l ↦ ∑ i, ∑ k, Ωd i j k l
  have hW : ∀ i k, 0 ≤ W i k := fun i k ↦ by
    change 0 ≤ ∑ j, ∑ l, Ωd i j k l
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦ hΩd i j k l
  have hW' : ∀ j l, 0 ≤ W' j l := fun j l ↦ by
    change 0 ≤ ∑ i, ∑ k, Ωd i j k l
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hΩd i j k l
  have hA := projectRowConstrained_spec hW ha hAB.nonneg_left hAB.row_sum_le
  have hB := projectRowConstrained_spec (fun k i ↦ hW i k) hb hAB.transpose_swap.nonneg_left
    hAB.transpose_swap.row_sum_le
  have hA' := projectRowConstrained_spec hW' ha' hAB'.nonneg_left hAB'.row_sum_le
  have hB' := projectRowConstrained_spec (fun l j ↦ hW' j l) hb' hAB'.transpose_swap.nonneg_left
    hAB'.transpose_swap.row_sum_le
  have hmem : IsConstrainedDiscreteTuple Ωd a b a' b' (projectRowConstrained W a A)
      (projectRowConstrained Wᵀ b Bᵀ)ᵀ (projectRowConstrained W' a' A')
      (projectRowConstrained W'ᵀ b' B'ᵀ)ᵀ :=
    (isConstrainedDiscreteTuple_iff_mem_blockSets ha hb ha' hb').2 ⟨hA.1,
      (show blockSetB Ωd b = (fun M : Matrix (Fin m) (Fin n) ℝ ↦ Mᵀ) '' rowConstrainedSet Wᵀ b by
        rw [transpose_image_rowConstrainedSet]; rfl) ▸ ⟨_, hB.1, rfl⟩, hA'.1,
      (show blockSetB' Ωd b' = (fun M : Matrix (Fin m') (Fin n') ℝ ↦ Mᵀ) ''
        rowConstrainedSet W'ᵀ b' by rw [transpose_image_rowConstrainedSet]; rfl) ▸ ⟨_, hB'.1, rfl⟩⟩
  refine ⟨_, _, _, _, hmem, Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_⟩
  rcases (hΩd i j k l).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hWik : W i k ≠ 0 := (lt_of_lt_of_le hpos <|
        (Finset.single_le_sum (fun l' _ ↦ hΩd i j k l') (Finset.mem_univ l)).trans
          (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun l' _ ↦ hΩd i j' k l')
            (Finset.mem_univ j))).ne'
    have hW'jl : W' j l ≠ 0 := (lt_of_lt_of_le hpos <|
        (Finset.single_le_sum (fun k' _ ↦ hΩd i j k' l) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k' _ ↦ hΩd i' j k' l)
            (Finset.mem_univ i))).ne'
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| mul_le_mul
      (mul_le_mul (hA.2.1 i k hWik) (hB.2.1 k i hWik)
        (hAB.nonneg_right i k) (hmem.1.nonneg_left i k))
      (mul_le_mul (hA'.2.1 j l hW'jl) (hB'.2.1 l j hW'jl)
        (hAB'.nonneg_right j l) (hmem.2.1.nonneg_left j l))
      (mul_nonneg (hAB'.nonneg_left j l) (hAB'.nonneg_right j l))
      (mul_nonneg (hmem.1.nonneg_left i k) (hmem.1.nonneg_right i k))) hpos.le

/-- `discreteCCOTObjective` attains its global maximum over `Γ_d(a, b) × Γ_d(a', b')` in
`Γ̄_d`. -/
theorem exists_max_discreteCCOTObjective_on_constrained {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} {b : Fin m → ℝ} {a' : Fin n' → ℝ} {b' : Fin m' → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) (ha' : ∀ j, 0 ≤ a' j) (hb' : ∀ l, 0 ≤ b' l) :
    ∃ A B : Matrix (Fin n) (Fin m) ℝ, ∃ A' B' : Matrix (Fin n') (Fin m') ℝ,
      IsConstrainedDiscreteTuple Ωd a b a' b' A B A' B' ∧
      ∀ C D C' D', IsDiscreteSemiCoupling a b C D → IsDiscreteSemiCoupling a' b' C' D' →
        discreteCCOTObjective Ωd C D C' D' ≤ discreteCCOTObjective Ωd A B A' B' := by
  obtain ⟨A₀, B₀, A₀', B₀', h0, _⟩ := exists_constrainedTuple_ge_objective hΩd ha hb ha' hb'
    (isDiscreteSemiCoupling_zero ha hb) (isDiscreteSemiCoupling_zero ha' hb')
  have h0m := (isConstrainedDiscreteTuple_iff_mem_blockSets ha hb ha' hb').1 h0
  obtain ⟨⟨⟨A, B⟩, ⟨A', B'⟩⟩, hABm, hmaxS⟩ :=
    (((isCompact_blockSetA Ωd a).prod (isCompact_blockSetB Ωd b)).prod
      ((isCompact_blockSetA' Ωd a').prod (isCompact_blockSetB' Ωd b'))).exists_isMaxOn
      ⟨((A₀, B₀), (A₀', B₀')), ⟨h0m.1, h0m.2.1⟩, ⟨h0m.2.2.1, h0m.2.2.2⟩⟩
      (continuous_discreteCCOTObjective Ωd).continuousOn
  refine ⟨A, B, A', B', (isConstrainedDiscreteTuple_iff_mem_blockSets ha hb ha' hb').2
    ⟨hABm.1.1, hABm.1.2, hABm.2.1, hABm.2.2⟩, fun C D C' D' hCD hCD' ↦ ?_⟩
  obtain ⟨Ch, Dh, Ch', Dh', hCh, hle⟩ :=
    exists_constrainedTuple_ge_objective hΩd ha hb ha' hb' hCD hCD'
  have hCm := (isConstrainedDiscreteTuple_iff_mem_blockSets ha hb ha' hb').1 hCh
  exact hle.trans (isMaxOn_iff.1 hmaxS ((Ch, Dh), (Ch', Dh'))
    ⟨⟨hCm.1, hCm.2.1⟩, ⟨hCm.2.2.1, hCm.2.2.2⟩⟩)


section RelInterior
variable {n m n' m' : ℕ} (Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ)
  (a : Fin n → ℝ) (b : Fin m → ℝ) (a' : Fin n' → ℝ) (b' : Fin m' → ℝ)

/-- Relative interior of `Γ̄_d` (`IsRelInteriorConstrainedTuple`). -/
@[expose] def IsRelInteriorConstrainedTuple (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) : Prop :=
  IsConstrainedDiscreteTuple Ωd a b a' b' A B A' B' ∧
    (∀ i k, 0 < ∑ j, ∑ l, Ωd i j k l → 0 < a i → 0 < A i k) ∧
    (∀ i k, 0 < ∑ j, ∑ l, Ωd i j k l → 0 < b k → 0 < B i k) ∧
    (∀ j l, 0 < ∑ i, ∑ k, Ωd i j k l → 0 < a' j → 0 < A' j l) ∧
    (∀ j l, 0 < ∑ i, ∑ k, Ωd i j k l → 0 < b' l → 0 < B' j l)
theorem isRelInteriorConstrainedTuple_def (A B : Matrix (Fin n) (Fin m) ℝ)
    (A' B' : Matrix (Fin n') (Fin m') ℝ) :
    IsRelInteriorConstrainedTuple Ωd a b a' b' A B A' B' =
      (IsConstrainedDiscreteTuple Ωd a b a' b' A B A' B' ∧
        (∀ i k, 0 < ∑ j, ∑ l, Ωd i j k l → 0 < a i → 0 < A i k) ∧
        (∀ i k, 0 < ∑ j, ∑ l, Ωd i j k l → 0 < b k → 0 < B i k) ∧
        (∀ j l, 0 < ∑ i, ∑ k, Ωd i j k l → 0 < a' j → 0 < A' j l) ∧
        (∀ j l, 0 < ∑ i, ∑ k, Ωd i j k l → 0 < b' l → 0 < B' j l)) := by rfl
variable {Ωd a b a' b'} in
@[grind =] theorem isRelInteriorConstrainedTuple_iff {A B : Matrix (Fin n) (Fin m) ℝ}
    {A' B' : Matrix (Fin n') (Fin m') ℝ} :
    IsRelInteriorConstrainedTuple Ωd a b a' b' A B A' B' ↔
      IsConstrainedDiscreteTuple Ωd a b a' b' A B A' B' ∧
        (∀ i k, 0 < ∑ j, ∑ l, Ωd i j k l → 0 < a i → 0 < A i k) ∧
        (∀ i k, 0 < ∑ j, ∑ l, Ωd i j k l → 0 < b k → 0 < B i k) ∧
        (∀ j l, 0 < ∑ i, ∑ k, Ωd i j k l → 0 < a' j → 0 < A' j l) ∧
        (∀ j l, 0 < ∑ i, ∑ k, Ωd i j k l → 0 < b' l → 0 < B' j l) := by rfl
end RelInterior

/-- Nonemptiness of `IsRelInteriorConstrainedTuple` for nonnegative marginals and `Ωd`. -/
theorem exists_isRelInteriorConstrainedTuple {n m n' m' : ℕ}
    {Ωd : Fin n → Fin n' → Fin m → Fin m' → ℝ} (hΩd : ∀ i j k l, 0 ≤ Ωd i j k l)
    {a : Fin n → ℝ} {b : Fin m → ℝ} {a' : Fin n' → ℝ} {b' : Fin m' → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) (ha' : ∀ j, 0 ≤ a' j) (hb' : ∀ l, 0 ≤ b' l) :
    ∃ A B : Matrix (Fin n) (Fin m) ℝ, ∃ A' B' : Matrix (Fin n') (Fin m') ℝ,
      IsRelInteriorConstrainedTuple Ωd a b a' b' A B A' B' := by
  let W : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i k ↦ ∑ j, ∑ l, Ωd i j k l
  let W' : Matrix (Fin n') (Fin m') ℝ := Matrix.of fun j l ↦ ∑ i, ∑ k, Ωd i j k l
  have hW : ∀ i k, 0 ≤ W i k := fun i k ↦ by
    change 0 ≤ ∑ j, ∑ l, Ωd i j k l
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦ hΩd i j k l
  have hW' : ∀ j l, 0 ≤ W' j l := fun j l ↦ by
    change 0 ≤ ∑ i, ∑ k, Ωd i j k l
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hΩd i j k l
  have hA := projectRowConstrained_spec hW ha (fun _ _ ↦ le_rfl) (fun i ↦ by simpa using ha i)
  have hB := projectRowConstrained_spec (fun k i ↦ hW i k) hb (fun _ _ ↦ le_rfl)
    (fun k ↦ by simpa using hb k)
  have hA' := projectRowConstrained_spec hW' ha' (fun _ _ ↦ le_rfl) (fun j ↦ by simpa using ha' j)
  have hB' := projectRowConstrained_spec (fun l j ↦ hW' j l) hb' (fun _ _ ↦ le_rfl)
    (fun l ↦ by simpa using hb' l)
  refine ⟨_, _, _, _, (isConstrainedDiscreteTuple_iff_mem_blockSets ha hb ha' hb').2 ⟨hA.1,
      (show blockSetB Ωd b = (fun M : Matrix (Fin m) (Fin n) ℝ ↦ Mᵀ) '' rowConstrainedSet Wᵀ b by
        rw [transpose_image_rowConstrainedSet]; rfl) ▸ ⟨_, hB.1, rfl⟩, hA'.1,
      (show blockSetB' Ωd b' = (fun M : Matrix (Fin m') (Fin n') ℝ ↦ Mᵀ) ''
        rowConstrainedSet W'ᵀ b' by rw [transpose_image_rowConstrainedSet]; rfl) ▸ ⟨_, hB'.1, rfl⟩⟩,
    fun _ _ ↦ hA.2.2 rfl _ _, fun _ _ ↦ hB.2.2 rfl _ _,
    fun _ _ ↦ hA'.2.2 rfl _ _, fun _ _ ↦ hB'.2.2 rfl _ _⟩


end Papers.arxiv_2508_10888
