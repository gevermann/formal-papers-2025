module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassima Ait Sadi, Rezki Chemlal,
   "Irrational eigenvalues of D-Dimensional Cellular automata", arXiv:2509.00933,
   https://arxiv.org/abs/2509.00933. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_2509_00933.BlockingSpectral
import Mathlib.FieldTheory.Finite.Basic

/-!
# Five-Dimensional Surjective Fully-Blocking Automaton `F5`

This module constructs the surjective, radius-`1`, five-dimensional cellular automaton `F5` over the
finite alphabet `Alpha5 = ZMod 5 × (Step4 → ZMod 5) × ZMod 5`, together with:

* Proof that `F5` is a surjective cellular automaton admitting a `1^5` fully blocking pattern `w5`
  (hence `IsAlmostEquicontinuousCA F5` and `∀ n, 0 < μ (periodicTraceSet F5 n)`).
* Exact product-measure decomposition `measurePreserving_assemble5` of `uniformBernoulliMeasure 5
  Alpha5` into independent tag, edge-color, and bit Bernoulli fields.
* Exact linear layer propagation `linCoeff5` and top-layer recurrence `layerCoeff5` for forward
  iterates of the bit field at the origin.
* Conditional `μ_bit`-nullness of `{bit | assemble5 (tc, bit) ∈ periodicTraceSet F5 0}` on the
  percolating-support event `good5`.

Together, these results construct the 5D witness `F5` illustrating the gap in the Section 3.2
(lines 611--612) step `∀ n, 0 < μ (Q_n) → 0 < μ (⋂ n, Q_n)` of `arXiv:2509.00933`.

## Main declarations

* `Papers.arxiv_2509_00933.Step4`, `Papers.arxiv_2509_00933.stepVec`,
  `Papers.arxiv_2509_00933.Alpha5`, `Papers.arxiv_2509_00933.F5`,
  `Papers.arxiv_2509_00933.w5`.
* `Papers.arxiv_2509_00933.isCellularAutomaton_F5`, `Papers.arxiv_2509_00933.surjective_F5`,
  `Papers.arxiv_2509_00933.isFullyBlockingPattern_w5`,
  `Papers.arxiv_2509_00933.isAlmostEquicontinuousCA_F5`,
  `Papers.arxiv_2509_00933.measure_periodicTraceSet_pos_F5`.
* `Papers.arxiv_2509_00933.assemble5`, `Papers.arxiv_2509_00933.measurePreserving_assemble5`.
* `Papers.arxiv_2509_00933.bitIter5`, `Papers.arxiv_2509_00933.linCoeff5`,
  `Papers.arxiv_2509_00933.layerCoeff5`, `Papers.arxiv_2509_00933.good5`,
  `Papers.arxiv_2509_00933.measure_bit_periodicTraceSet_eq_zero_of_mem_good5`.

## Source correspondence

Supports the higher-dimensional analysis of Section 3.2, Proposition 19 (lines 585--613) of
`Some_spectrale_properties_of_D_dimensional_CA.tex` (`arXiv:2509.00933`).

## Formalization Notes

See `README.md#formalization-notes` Item 4 for the Section 3.2 overlapping-shell and
higher-dimensional `⋂ n, Q_n` scope notes.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_00933

section HighDimAutomatonDef

/-- Sixteen spatial step directions `{-1, +1}^4` in the transverse four-dimensional hyperplane. -/
abbrev Step4 : Type := Fin 4 → Bool

/-- Directed lattice step `(1, ±1, ±1, ±1, ±1) ∈ ℤ^5` indexed by `s : Step4`. -/
def stepVec (s : Step4) : Fin 5 → ℤ :=
  Fin.cons (1 : ℤ) fun i : Fin 4 ↦ if s i then 1 else -1

/-- Definitional unfolding of `stepVec`. -/
theorem stepVec_def (s : Step4) :
    stepVec s = Fin.cons (1 : ℤ) fun i : Fin 4 ↦ if s i then 1 else -1 := rfl

/-- The time-like coordinate `0` of `stepVec s` is `1`. -/
@[simp]
theorem stepVec_zero (s : Step4) : stepVec s 0 = 1 := rfl

/-- Spatial coordinate `i.succ` of `stepVec s` is `1` if `s i` and `-1` otherwise. -/
@[simp]
theorem stepVec_succ (s : Step4) (i : Fin 4) :
    stepVec s i.succ = if s i then 1 else -1 := rfl

/-- Every directed step `stepVec s` lies in the radius-1 symmetric cube `symBox 5 1`. -/
theorem stepVec_mem_symBox (s : Step4) : stepVec s ∈ symBox 5 1 := by
  rw [mem_symBox_iff, latticeNorm_le_iff]
  refine Fin.cases (by simp) (fun i ↦ ?_)
  cases h : s i <;> simp [h]

/-- Distinct `Step4` directions yield distinct lattice vectors `stepVec s`. -/
theorem stepVec_injective : Injective stepVec := by
  intro s₁ s₂ h
  funext i
  have hi := congrFun h i.succ
  simp only [stepVec_succ] at hi
  cases h₁ : s₁ i <;> cases h₂ : s₂ i <;> simp [h₁, h₂] at hi ⊢

/-- Finite alphabet `ZMod 5 × (Step4 → ZMod 5) × ZMod 5` for the 5D automaton `F5`:
`tag = 0` denotes a frozen wall site, `tag ≠ 0` denotes an active site carrying random edge weights
`col : Step4 → ZMod 5` and a mutable linear bit `bit : ZMod 5`. -/
abbrev Alpha5 : Type := ZMod 5 × (Step4 → ZMod 5) × ZMod 5

/-- Radius-1 local rule for the 5D automaton `F5`. -/
def localRule5 (u : symBox 5 1 → Alpha5) : Alpha5 :=
  let c := u ⟨0, mem_symBox_iff.mpr (by simp)⟩
  if c.1 = 0 then c
  else
    (c.1, c.2.1, c.2.2 + ∑ s : Step4,
      let nb := u ⟨stepVec s, stepVec_mem_symBox s⟩
      if nb.1 = 0 then 0 else c.2.1 s * nb.2.2)

/-- Radius-1 five-dimensional cellular automaton `F5` over `Alpha5`. -/
def F5 : ((Fin 5 → ℤ) → Alpha5) → ((Fin 5 → ℤ) → Alpha5) :=
  caOfLocalRule (d := 5) 1 localRule5

/-- Definitional unfolding of `F5`. -/
theorem F5_def : F5 = caOfLocalRule (d := 5) 1 localRule5 := rfl

/-- `F5` fixes any wall site `x v` with tag `(x v).1 = 0`. -/
theorem F5_apply_of_tag_eq_zero {x : (Fin 5 → ℤ) → Alpha5} {v : Fin 5 → ℤ} (h : (x v).1 = 0) :
    F5 x v = x v := by
  simp only [F5_def, caOfLocalRule_apply, localRule5, add_zero, h, ↓reduceIte]

/-- Evaluation of `F5` at an active site `(x v).1 ≠ 0`. -/
theorem F5_apply_of_tag_ne_zero {x : (Fin 5 → ℤ) → Alpha5} {v : Fin 5 → ℤ} (h : (x v).1 ≠ 0) :
    F5 x v =
      ((x v).1, (x v).2.1, (x v).2.2 + ∑ s : Step4,
        if (x (v + stepVec s)).1 = 0 then 0 else (x v).2.1 s * (x (v + stepVec s)).2.2) := by
  simp only [F5_def, caOfLocalRule_apply, localRule5, add_zero, h, ↓reduceIte]

/-- `F5` is a cellular automaton on `(Fin 5 → ℤ) → Alpha5`. -/
theorem isCellularAutomaton_F5 : IsCellularAutomaton F5 :=
  isCellularAutomaton_caOfLocalRule 1 localRule5

/-- The `1^5` constant wall pattern `(0, 0, 0)` on `rectBox (fun _ : Fin 5 ↦ 1)`. -/
def w5 : rectBox (fun _ : Fin 5 ↦ 1) → Alpha5 := fun _ ↦ (0, 0, 0)

/-- Definitional unfolding of `w5`. -/
theorem w5_def : w5 = (fun _ : rectBox (fun _ : Fin 5 ↦ 1) ↦ ((0, 0, 0) : Alpha5)) := rfl

/-- Forward iterates of `F5` fix any wall site `(x v).1 = 0`. -/
theorem F5_iterate_apply_of_tag_eq_zero (n : ℕ) {x : (Fin 5 → ℤ) → Alpha5} {v : Fin 5 → ℤ}
    (h : (x v).1 = 0) : F5^[n] x v = x v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', F5_apply_of_tag_eq_zero (ih ▸ h), ih]

/-- `w5` is a fully blocking `1^5` pattern for `F5`. -/
theorem isFullyBlockingPattern_w5 : IsFullyBlockingPattern F5 (fun _ ↦ 1) w5 := by
  rw [isFullyBlockingPattern_iff]
  intro x hx y hy n j hj
  have hxj := (mem_patternCylinder_iff.mp hx) ⟨j, hj⟩
  have hyj := (mem_patternCylinder_iff.mp hy) ⟨j, hj⟩
  rw [zero_add] at hxj hyj
  rw [F5_iterate_apply_of_tag_eq_zero n (by simp [hxj, w5]),
    F5_iterate_apply_of_tag_eq_zero n (by simp [hyj, w5]), hxj, hyj]

/-- By Theorem 6 (`isAlmostEquicontinuousCA_of_exists_fullyBlockingPattern`), `F5` is almost
equicontinuous. -/
theorem isAlmostEquicontinuousCA_F5 : IsAlmostEquicontinuousCA F5 :=
  isAlmostEquicontinuousCA_of_exists_fullyBlockingPattern (r := 1) (k := 1) le_rfl w5
    isFullyBlockingPattern_w5

/-- For every `n : ℕ`, `periodicTraceSet F5 n` has strictly positive uniform Bernoulli measure. -/
theorem measure_periodicTraceSet_pos_F5 (n : ℕ) :
    0 < uniformBernoulliMeasure 5 Alpha5 (periodicTraceSet F5 n) :=
  measure_periodicTraceSet_pos_of_fullyBlocking isCellularAutomaton_F5 (fun _ ↦ Nat.zero_lt_one)
    isFullyBlockingPattern_w5 n

private def tailStep (s : Step4) : Fin 4 → ℤ := fun i ↦ if s i then 1 else -1

private def preLayer5 (R : ℕ) (y : (Fin 5 → ℤ) → Alpha5) : ℕ → (Fin 4 → ℤ) → Alpha5
  | 0, u => y (Fin.cons ((R : ℤ) + 1) u)
  | k + 1, u =>
    let c := y (Fin.cons ((R : ℤ) - (k : ℤ)) u)
    if c.1 = 0 then c
    else
      (c.1, c.2.1, c.2.2 - ∑ s : Step4,
        let nb := preLayer5 R y k (u + tailStep s)
        if nb.1 = 0 then 0 else c.2.1 s * nb.2.2)

private lemma cons_add_stepVec (a : ℤ) (u : Fin 4 → ℤ) (s : Step4) :
    Fin.cons a u + stepVec s = Fin.cons (a + 1) (u + tailStep s) := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [stepVec]
  · simp [stepVec, tailStep]

private lemma exists_preimage_on_symBox_F5 (y : (Fin 5 → ℤ) → Alpha5) (R : ℕ) :
    ∃ x : (Fin 5 → ℤ) → Alpha5, ∀ v ∈ symBox 5 R, F5 x v = y v := by
  let x : (Fin 5 → ℤ) → Alpha5 := fun v ↦
    if v 0 ≤ (R : ℤ) then preLayer5 R y (((R : ℤ) - v 0 + 1).toNat) (Fin.tail v) else y v
  refine ⟨x, fun v hv ↦ ?_⟩
  have hv0 : v 0 ≤ (R : ℤ) := by
    have h := (latticeNorm_le_iff.mp (mem_symBox_iff.mp hv)) 0; omega
  let k : ℕ := ((R : ℤ) - v 0).toNat
  have hk_eq : (R : ℤ) - (k : ℤ) = v 0 := by omega
  have htoNat : ((R : ℤ) - v 0 + 1).toNat = k + 1 := by omega
  have hv_cons : Fin.cons ((R : ℤ) - (k : ℤ)) (Fin.tail v) = v := by
    rw [hk_eq, Fin.cons_self_tail]
  have hxv : x v = preLayer5 R y (k + 1) (Fin.tail v) := by
    simp only [x, hv0, ↓reduceIte, htoNat]
  have hnb : ∀ s : Step4, x (v + stepVec s) = preLayer5 R y k (Fin.tail v + tailStep s) := by
    intro s
    have hadd : v + stepVec s = Fin.cons (v 0 + 1) (Fin.tail v + tailStep s) := by
      conv_lhs => rw [← Fin.cons_self_tail v]
      exact cons_add_stepVec (v 0) (Fin.tail v) s
    have htail : Fin.tail (v + stepVec s) = Fin.tail v + tailStep s := by
      rw [hadd, Fin.tail_cons]
    have h0 : (v + stepVec s) 0 = v 0 + 1 := by simp
    by_cases hle : v 0 + 1 ≤ (R : ℤ)
    · have hto : ((R : ℤ) - (v 0 + 1) + 1).toNat = k := by omega
      simp only [x, h0, hle, ↓reduceIte, hto, htail]
    · have hvR : v 0 = (R : ℤ) := by omega
      have hk0 : k = 0 := by omega
      simp only [x, h0, hle, ↓reduceIte, hk0, preLayer5]
      rw [hadd, hvR]
  by_cases htag : (y v).1 = 0
  · have hxv_eq : x v = y v := by
      rw [hxv, preLayer5, hv_cons, ite_eq_left htag]
    rw [F5_apply_of_tag_eq_zero (hxv_eq ▸ htag), hxv_eq]
  · have hxv_eq : x v =
        ((y v).1, (y v).2.1, (y v).2.2 - ∑ s : Step4,
          let nb := preLayer5 R y k (Fin.tail v + tailStep s)
          if nb.1 = 0 then 0 else (y v).2.1 s * nb.2.2) := by
      rw [hxv, preLayer5, hv_cons, ite_eq_right htag]
    have hxtag : (x v).1 ≠ 0 := by rw [hxv_eq]; exact htag
    rw [F5_apply_of_tag_ne_zero hxtag]
    have h1 : (x v).1 = (y v).1 := by rw [hxv_eq]
    have h2 : (x v).2.1 = (y v).2.1 := by rw [hxv_eq]
    have h3 : (x v).2.2 = (y v).2.2 - ∑ s : Step4,
        if (x (v + stepVec s)).1 = 0 then 0 else (y v).2.1 s * (x (v + stepVec s)).2.2 := by
      rw [hxv_eq]
      simp only [hnb]
    rw [h1, h2, h3, sub_add_cancel]

/-- `F5` is surjective on `(Fin 5 → ℤ) → Alpha5`. -/
theorem surjective_F5 : Surjective F5 := by
  have hclosed : IsClosed (Set.range F5) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image isCellularAutomaton_F5.1).isClosed
  have hdense : Dense (Set.range F5) := by
    refine dense_iff_inter_open.mpr fun U hUo ⟨y, hyU⟩ ↦ ?_
    obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hUo y hyU
    let R : ℕ := I.sup latticeNorm
    obtain ⟨x, hx⟩ := exists_preimage_on_symBox_F5 y R
    refine ⟨F5 x, hpi fun i hi ↦ ?_, ⟨x, rfl⟩⟩
    rw [hx i (mem_symBox_iff.mpr (Finset.le_sup (f := latticeNorm) hi))]
    exact (hu i hi).2
  intro y
  have hy : y ∈ Set.range F5 := by rw [← hclosed.closure_eq, hdense.closure_eq]; trivial
  exact hy

end HighDimAutomatonDef

section ProductDecomposition

/-- Coordinatewise assembly of independent tag, edge-color, and bit fields into a configuration of
`F5`. -/
def assemble5
    (p : (((Fin 5 → ℤ) → ZMod 5) × ((Fin 5 → ℤ) → Step4 → ZMod 5)) × ((Fin 5 → ℤ) → ZMod 5))
    (v : Fin 5 → ℤ) : Alpha5 :=
  (p.1.1 v, p.1.2 v, p.2 v)

/-- Definitional unfolding of `assemble5`. -/
theorem assemble5_def
    (p : (((Fin 5 → ℤ) → ZMod 5) × ((Fin 5 → ℤ) → Step4 → ZMod 5)) × ((Fin 5 → ℤ) → ZMod 5))
    (v : Fin 5 → ℤ) : assemble5 p v = (p.1.1 v, p.1.2 v, p.2 v) := rfl

/-- Product Bernoulli measure on the tag and edge-color fields of `F5`. -/
noncomputable def μTC5 :
    Measure (((Fin 5 → ℤ) → ZMod 5) × ((Fin 5 → ℤ) → Step4 → ZMod 5)) :=
  (uniformBernoulliMeasure 5 (ZMod 5)).prod (uniformBernoulliMeasure 5 (Step4 → ZMod 5))

/-- Definitional unfolding of `μTC5`. -/
theorem μTC5_def :
    μTC5 = (uniformBernoulliMeasure 5 (ZMod 5)).prod
      (uniformBernoulliMeasure 5 (Step4 → ZMod 5)) := rfl

/-- `μTC5` is a probability measure. -/
theorem isProbabilityMeasure_μTC5 : IsProbabilityMeasure μTC5 := by
  let _ := instIsProbabilityMeasureUniformBernoulli 5 (ZMod 5)
  let _ := instIsProbabilityMeasureUniformBernoulli 5 (Step4 → ZMod 5)
  rw [μTC5_def]
  infer_instance

/-- `assemble5` is measurable for the product σ-algebras. -/
theorem measurable_assemble5 : Measurable assemble5 :=
  measurable_pi_iff.mpr fun v ↦
    ((measurable_pi_apply v).comp (measurable_fst.comp measurable_fst)).prodMk <|
      ((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst)).prodMk <|
        (measurable_pi_apply v).comp measurable_snd

private lemma measurableSet_pi_singleton_aux {ι A : Type*} [Finite ι] [MeasurableSpace A]
    [MeasurableSingletonClass A] (w : ι → A) : MeasurableSet ({w} : Set (ι → A)) := by
  rw [← Set.univ_pi_singleton]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (w i)

/-- `assemble5` pushes `μTC5.prod (uniformBernoulliMeasure 5 (ZMod 5))` forward to
`uniformBernoulliMeasure 5 Alpha5`. -/
theorem measurePreserving_assemble5 :
    MeasurePreserving assemble5 (μTC5.prod (uniformBernoulliMeasure 5 (ZMod 5)))
      (uniformBernoulliMeasure 5 Alpha5) := by
  let _ := instIsProbabilityMeasureUniformBernoulli 5 (ZMod 5)
  let _ := instIsProbabilityMeasureUniformBernoulli 5 (Step4 → ZMod 5)
  let _ := instIsProbabilityMeasureUniformBernoulli 5 Alpha5
  let _ := isProbabilityMeasure_μTC5
  refine ⟨measurable_assemble5,
    Measure.ext_of_generateFrom_of_iUnion (measurableCylinders _) (fun _ ↦ Set.univ)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (by ext; simp)
      (fun _ ↦ univ_mem_measurableCylinders _) (fun _ ↦ measure_ne_top _ _) fun c hc ↦ ?_⟩
  rw [Measure.map_apply measurable_assemble5 (MeasurableSet.of_mem_measurableCylinders hc)]
  obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders c).mp hc
  classical
  let W : Finset (I → Alpha5) := S.toFinset
  have hcyl : MeasureTheory.cylinder (α := fun _ ↦ Alpha5) I S =
      ⋃ w ∈ W, MeasureTheory.cylinder (α := fun _ ↦ Alpha5) I {w} := by
    ext x
    simp only [MeasureTheory.mem_cylinder, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, W,
      Set.mem_toFinset]
    exact ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw⟩
  have hdisj : (W : Set (I → Alpha5)).PairwiseDisjoint
      fun w ↦ MeasureTheory.cylinder (α := fun _ ↦ Alpha5) I {w} := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  have hmeas_cyl (w : I → Alpha5) :
      MeasurableSet (MeasureTheory.cylinder (α := fun _ ↦ Alpha5) I {w}) :=
    (measurableSet_pi_singleton_aux w).cylinder
  rw [hcyl, Set.preimage_iUnion₂, measure_biUnion_finset (fun w₁ hw₁ w₂ hw₂ hne ↦
    (hdisj hw₁ hw₂ hne).preimage assemble5) (fun w _ ↦ measurable_assemble5 (hmeas_cyl w)),
    measure_biUnion_finset hdisj (fun w _ ↦ hmeas_cyl w)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hpre : assemble5 ⁻¹' MeasureTheory.cylinder (α := fun _ ↦ Alpha5) I {w} =
      (MeasureTheory.cylinder (α := fun _ ↦ ZMod 5) I {fun u ↦ (w u).1} ×ˢ
        MeasureTheory.cylinder (α := fun _ ↦ Step4 → ZMod 5) I {fun u ↦ (w u).2.1}) ×ˢ
        MeasureTheory.cylinder (α := fun _ ↦ ZMod 5) I {fun u ↦ (w u).2.2} := by
    ext ⟨⟨tag, col⟩, bit⟩
    simp only [Set.mem_preimage, MeasureTheory.mem_cylinder, Set.mem_singleton_iff, Set.mem_prod,
      funext_iff, Finset.restrict_def, assemble5, Prod.ext_iff, forall_and, and_assoc]
  rw [hpre, Measure.prod_prod, μTC5_def, Measure.prod_prod,
    uniformBernoulliMeasure_cylinder_singleton, uniformBernoulliMeasure_cylinder_singleton,
    uniformBernoulliMeasure_cylinder_singleton, uniformBernoulliMeasure_cylinder_singleton,
    ← mul_pow, ← mul_pow]
  congr 1
  have hne1 : (Fintype.card (ZMod 5) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hne2 : (Fintype.card (Step4 → ZMod 5) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl hne1),
    ← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (ENNReal.mul_ne_top hne1 hne2))]
  congr 1
  simp only [Fintype.card_prod, Nat.cast_mul, mul_assoc]

end ProductDecomposition

section LinearLayerPropagation

/-- Forward iterate of the bit component under `F5` for fixed tag field `tag` and edge-color field
`col`. -/
def bitIter5 (tag : (Fin 5 → ℤ) → ZMod 5) (col : (Fin 5 → ℤ) → Step4 → ZMod 5)
    (bit : (Fin 5 → ℤ) → ZMod 5) : ℕ → (Fin 5 → ℤ) → ZMod 5
  | 0, v => bit v
  | t + 1, v =>
    if tag v = 0 then bitIter5 tag col bit t v
    else bitIter5 tag col bit t v + ∑ s : Step4,
      if tag (v + stepVec s) = 0 then 0 else col v s * bitIter5 tag col bit t (v + stepVec s)

/-- `F5^[t]` preserves the tag and edge-color fields and updates the bit field via `bitIter5`. -/
theorem F5_iterate_assemble5 (tag : (Fin 5 → ℤ) → ZMod 5) (col : (Fin 5 → ℤ) → Step4 → ZMod 5)
    (bit : (Fin 5 → ℤ) → ZMod 5) (t : ℕ) :
    F5^[t] (assemble5 ((tag, col), bit)) = assemble5 ((tag, col), bitIter5 tag col bit t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', ih]
    funext v
    by_cases h : tag v = 0
    · rw [F5_apply_of_tag_eq_zero h]
      simp only [assemble5, bitIter5, h, ↓reduceIte]
    · rw [F5_apply_of_tag_ne_zero h]
      simp only [assemble5, bitIter5, h, ↓reduceIte]
      rfl

/-- Linear coefficient of `bit w` in `bitIter5 tag col bit t 0` (valid whenever `tag 0 ≠ 0`). -/
def linCoeff5 (tag : (Fin 5 → ℤ) → ZMod 5) (col : (Fin 5 → ℤ) → Step4 → ZMod 5) :
    ℕ → (Fin 5 → ℤ) → ZMod 5
  | 0, w => if w = 0 ∧ tag 0 ≠ 0 then 1 else 0
  | t + 1, w =>
    if tag w = 0 then 0
    else linCoeff5 tag col t w + ∑ s : Step4,
      linCoeff5 tag col t (w - stepVec s) * col (w - stepVec s) s

/-- `linCoeff5` vanishes at every frozen wall site `tag w = 0`. -/
theorem linCoeff5_eq_zero_of_tag_eq_zero (tag : (Fin 5 → ℤ) → ZMod 5)
    (col : (Fin 5 → ℤ) → Step4 → ZMod 5) (t : ℕ) {w : Fin 5 → ℤ} (h : tag w = 0) :
    linCoeff5 tag col t w = 0 := by
  cases t with
  | zero =>
    by_cases hw : w = 0
    · subst hw; simp [linCoeff5, h]
    · simp [linCoeff5, hw]
  | succ t => simp [linCoeff5, h]

/-- Support bound for `linCoeff5`: nonzero entries lie in `symBox 5 t` with `0 ≤ w 0 ≤ t`. -/
theorem linCoeff5_support (tag : (Fin 5 → ℤ) → ZMod 5) (col : (Fin 5 → ℤ) → Step4 → ZMod 5)
    (t : ℕ) {w : Fin 5 → ℤ} (h : linCoeff5 tag col t w ≠ 0) :
    w ∈ symBox 5 t ∧ 0 ≤ w 0 ∧ w 0 ≤ (t : ℤ) := by
  induction t generalizing w with
  | zero =>
    have hw : w = 0 := by
      by_contra hne; exact h (by simp [linCoeff5, hne])
    subst hw; simp [mem_symBox_iff]
  | succ t ih =>
    by_cases htag : tag w = 0
    · exact absurd (linCoeff5_eq_zero_of_tag_eq_zero tag col (t + 1) htag) h
    · simp only [linCoeff5, htag, ↓reduceIte] at h
      by_cases h1 : linCoeff5 tag col t w ≠ 0
      · obtain ⟨hbox, h0, hle⟩ := ih h1
        refine ⟨mem_symBox_iff.mpr ((mem_symBox_iff.mp hbox).trans (Nat.le_succ t)), h0, ?_⟩
        omega
      · push Not at h1
        rw [h1, zero_add] at h
        obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        have hprev : linCoeff5 tag col t (w - stepVec s) ≠ 0 := left_ne_zero_of_mul hs
        obtain ⟨hbox, h0, hle⟩ := ih hprev
        have hw_eq : w = (w - stepVec s) + stepVec s := (sub_add_cancel w (stepVec s)).symm
        have hnorm : latticeNorm w ≤ t + 1 := by
          rw [hw_eq]
          exact (latticeNorm_add_le _ _).trans
            (Nat.add_le_add (mem_symBox_iff.mp hbox) (mem_symBox_iff.mp (stepVec_mem_symBox s)))
        have hw0 : w 0 = (w - stepVec s) 0 + 1 := by simp
        exact ⟨mem_symBox_iff.mpr hnorm, by omega, by omega⟩

private lemma symBox_mono_five {a b : ℕ} (hab : a ≤ b) : symBox 5 a ⊆ symBox 5 b := fun _ hv ↦
  mem_symBox_iff.mpr ((mem_symBox_iff.mp hv).trans hab)

private lemma sum_linCoeff5_mul_bitIter5 (tag : (Fin 5 → ℤ) → ZMod 5)
    (col : (Fin 5 → ℤ) → Step4 → ZMod 5) (bit : (Fin 5 → ℤ) → ZMod 5) (k : ℕ) :
    ∀ t : ℕ, ∑ w ∈ symBox 5 t, linCoeff5 tag col t w * bitIter5 tag col bit k w =
      ∑ w ∈ symBox 5 (t + k), linCoeff5 tag col (t + k) w * bit w := by
  induction k with
  | zero => intro t; simp [bitIter5]
  | succ k ih =>
    intro t
    have hstep :
        ∑ u ∈ symBox 5 t, linCoeff5 tag col t u * bitIter5 tag col bit (k + 1) u =
          ∑ w ∈ symBox 5 (t + 1), linCoeff5 tag col (t + 1) w * bitIter5 tag col bit k w := by
      have h1 :
          ∑ u ∈ symBox 5 t, linCoeff5 tag col t u * bitIter5 tag col bit (k + 1) u =
            (∑ u ∈ symBox 5 t, linCoeff5 tag col t u * bitIter5 tag col bit k u) +
              ∑ s : Step4, ∑ u ∈ symBox 5 t,
                if tag (u + stepVec s) = 0 then 0
                else linCoeff5 tag col t u * col u s * bitIter5 tag col bit k (u + stepVec s) := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : tag u = 0
        · rw [linCoeff5_eq_zero_of_tag_eq_zero tag col t hu, zero_mul, zero_mul, zero_add]
          symm
          exact Finset.sum_eq_zero fun s _ ↦ by
            by_cases hs : tag (u + stepVec s) = 0
            · simp only [hs, ↓reduceIte]
            · simp only [hs, ↓reduceIte, zero_mul]
        · rw [bitIter5, ite_eq_right hu, mul_add, Finset.mul_sum]
          refine congrArg (linCoeff5 tag col t u * bitIter5 tag col bit k u + ·)
            (Finset.sum_congr rfl fun s _ ↦ ?_)
          by_cases hs : tag (u + stepVec s) = 0
          · rw [ite_eq_left hs, ite_eq_left hs, mul_zero]
          · rw [ite_eq_right hs, ite_eq_right hs, mul_assoc]
      have h2a :
          ∑ u ∈ symBox 5 t, linCoeff5 tag col t u * bitIter5 tag col bit k u =
            ∑ w ∈ symBox 5 (t + 1),
              if tag w = 0 then 0 else linCoeff5 tag col t w * bitIter5 tag col bit k w := by
        rw [← Finset.sum_subset (symBox_mono_five (Nat.le_succ t)) fun w _ hw ↦ by
          have hc0 : linCoeff5 tag col t w = 0 := by
            by_contra hne
            exact hw (linCoeff5_support tag col t hne).1
          rw [hc0, zero_mul, ite_self]]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : tag u = 0
        · rw [linCoeff5_eq_zero_of_tag_eq_zero tag col t hu, zero_mul, ite_eq_left hu]
        · rw [ite_eq_right hu]
      have h2b (s : Step4) :
          (∑ u ∈ symBox 5 t,
            if tag (u + stepVec s) = 0 then 0
            else linCoeff5 tag col t u * col u s * bitIter5 tag col bit k (u + stepVec s)) =
          ∑ w ∈ symBox 5 (t + 1),
            if tag w = 0 then 0
            else linCoeff5 tag col t (w - stepVec s) * col (w - stepVec s) s *
              bitIter5 tag col bit k w := by
        let Ts : Finset (Fin 5 → ℤ) :=
          (symBox 5 (t + 1)).filter fun w ↦ w - stepVec s ∈ symBox 5 t
        have hsub_Ts :
            (∑ w ∈ Ts,
              if tag w = 0 then 0
              else linCoeff5 tag col t (w - stepVec s) * col (w - stepVec s) s *
                bitIter5 tag col bit k w) =
            ∑ w ∈ symBox 5 (t + 1),
              if tag w = 0 then 0
              else linCoeff5 tag col t (w - stepVec s) * col (w - stepVec s) s *
                bitIter5 tag col bit k w := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot ↦ ?_
          have hw_not_box : w - stepVec s ∉ symBox 5 t := fun hm ↦
            hnot (Finset.mem_filter.mpr ⟨hw, hm⟩)
          have hc0 : linCoeff5 tag col t (w - stepVec s) = 0 := by
            by_contra hne
            exact hw_not_box (linCoeff5_support tag col t hne).1
          by_cases htw : tag w = 0
          · rw [ite_eq_left htw]
          · rw [ite_eq_right htw, hc0, zero_mul, zero_mul]
        rw [← hsub_Ts]
        refine Finset.sum_nbij' (fun u ↦ u + stepVec s) (fun w ↦ w - stepVec s)
          (fun u hu ↦ Finset.mem_filter.mpr ⟨mem_symBox_iff.mpr <|
            (latticeNorm_add_le u (stepVec s)).trans <|
              Nat.add_le_add (mem_symBox_iff.mp hu) (mem_symBox_iff.mp (stepVec_mem_symBox s)),
            by simpa only [add_sub_cancel_right] using hu⟩)
          (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
          (fun _ _ ↦ add_sub_cancel_right _ _)
          (fun _ _ ↦ sub_add_cancel _ _)
          (fun u _ ↦ by
            have hsub : (u + stepVec s) - stepVec s = u := add_sub_cancel_right u (stepVec s)
            rw [hsub])
      rw [h1, h2a]
      simp_rw [h2b]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : tag w = 0
      · rw [linCoeff5_eq_zero_of_tag_eq_zero tag col (t + 1) hw, zero_mul, ite_eq_left hw,
          zero_add]
        exact Finset.sum_eq_zero fun s _ ↦ ite_eq_left hw
      · dsimp only [linCoeff5]
        conv_rhs => rw [ite_eq_right hw]
        rw [ite_eq_right hw, add_mul, Finset.sum_mul,
          Finset.sum_congr rfl fun s _ ↦ ite_eq_right hw]
    rw [hstep, ih (t + 1), show t + 1 + k = t + (k + 1) by omega]

/-- Exact linear representation of `bitIter5 tag col bit t 0` when the origin is active
(`tag 0 ≠ 0`). -/
theorem bitIter5_zero_eq_sum_linCoeff5 {tag : (Fin 5 → ℤ) → ZMod 5}
    (col : (Fin 5 → ℤ) → Step4 → ZMod 5) (bit : (Fin 5 → ℤ) → ZMod 5) (htag0 : tag 0 ≠ 0)
    (t : ℕ) :
    bitIter5 tag col bit t 0 = ∑ w ∈ symBox 5 t, linCoeff5 tag col t w * bit w := by
  have h := sum_linCoeff5_mul_bitIter5 tag col bit t 0
  have hsym0 : symBox 5 0 = {0} := by
    ext v; simp [mem_symBox_iff]
  rw [hsym0, Finset.sum_singleton, zero_add] at h
  simpa [linCoeff5, htag0] using h

/-- Pure top-layer recurrence `layerCoeff5` tracking the leading `w 0 = t` slice of `linCoeff5`. -/
def layerCoeff5 (tag : (Fin 5 → ℤ) → ZMod 5) (col : (Fin 5 → ℤ) → Step4 → ZMod 5) :
    ℕ → (Fin 5 → ℤ) → ZMod 5
  | 0, w => if w = 0 ∧ tag 0 ≠ 0 then 1 else 0
  | t + 1, w =>
    if tag w = 0 then 0
    else ∑ s : Step4, layerCoeff5 tag col t (w - stepVec s) * col (w - stepVec s) s

/-- Support of `layerCoeff5`: nonzero entries lie in `symBox 5 t` on the hyperplane `w 0 = t`. -/
theorem layerCoeff5_support (tag : (Fin 5 → ℤ) → ZMod 5) (col : (Fin 5 → ℤ) → Step4 → ZMod 5)
    (t : ℕ) {w : Fin 5 → ℤ} (h : layerCoeff5 tag col t w ≠ 0) :
    w ∈ symBox 5 t ∧ w 0 = (t : ℤ) := by
  induction t generalizing w with
  | zero =>
    have hw : w = 0 := by by_contra hne; exact h (by simp [layerCoeff5, hne])
    subst hw; simp [mem_symBox_iff]
  | succ t ih =>
    by_cases htag : tag w = 0
    · exact absurd (by simp [layerCoeff5, htag]) h
    · simp only [layerCoeff5, htag, ↓reduceIte] at h
      obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨hbox, hw0⟩ := ih (left_ne_zero_of_mul hs)
      have hw_eq : w = (w - stepVec s) + stepVec s := (sub_add_cancel w (stepVec s)).symm
      have hnorm : latticeNorm w ≤ t + 1 := by
        rw [hw_eq]
        exact (latticeNorm_add_le _ _).trans
          (Nat.add_le_add (mem_symBox_iff.mp hbox) (mem_symBox_iff.mp (stepVec_mem_symBox s)))
      have hw0' : w 0 = (w - stepVec s) 0 + 1 := by simp
      exact ⟨mem_symBox_iff.mpr hnorm, by omega⟩

/-- On the top hyperplane `w 0 = t`, `linCoeff5` coincides exactly with `layerCoeff5`. -/
theorem linCoeff5_eq_layerCoeff5 (tag : (Fin 5 → ℤ) → ZMod 5) (col : (Fin 5 → ℤ) → Step4 → ZMod 5)
    (t : ℕ) {w : Fin 5 → ℤ} (hw0 : w 0 = (t : ℤ)) :
    linCoeff5 tag col t w = layerCoeff5 tag col t w := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    by_cases htag : tag w = 0
    · simp [linCoeff5, layerCoeff5, htag]
    · simp only [linCoeff5, layerCoeff5, htag, ↓reduceIte]
      have hstay : linCoeff5 tag col t w = 0 := by
        by_contra hne
        have hle := (linCoeff5_support tag col t hne).2.2
        omega
      rw [hstay, zero_add]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ih (by simp [hw0])]

end LinearLayerPropagation

section ConditionalBitNullness

/-- Event of `(tag, col)` pairs for which every layer `t : ℕ` contains a site `w ∈ symBox 5 t` on
the top hyperplane `w 0 = t` with nonzero `layerCoeff5`. -/
def good5 : Set (((Fin 5 → ℤ) → ZMod 5) × ((Fin 5 → ℤ) → Step4 → ZMod 5)) :=
  {tc | ∀ t : ℕ, ∃ w ∈ symBox 5 t, w 0 = (t : ℤ) ∧ layerCoeff5 tc.1 tc.2 t w ≠ 0}

/-- Definitional unfolding of `good5`. -/
theorem good5_def :
    good5 = {tc | ∀ t : ℕ, ∃ w ∈ symBox 5 t, w 0 = (t : ℤ) ∧ layerCoeff5 tc.1 tc.2 t w ≠ 0} := rfl

/-- Membership characterization of `good5`. -/
@[simp, grind =]
theorem mem_good5_iff {tc : ((Fin 5 → ℤ) → ZMod 5) × ((Fin 5 → ℤ) → Step4 → ZMod 5)} :
    tc ∈ good5 ↔ ∀ t : ℕ, ∃ w ∈ symBox 5 t, w 0 = (t : ℤ) ∧ layerCoeff5 tc.1 tc.2 t w ≠ 0 :=
  Iff.rfl

private lemma measure_bit_period_eq_zero {tag : (Fin 5 → ℤ) → ZMod 5}
    {col : (Fin 5 → ℤ) → Step4 → ZMod 5} (hgood : (tag, col) ∈ good5) (m p : ℕ) (hp : 0 < p) :
    uniformBernoulliMeasure 5 (ZMod 5)
      {bit | ∀ t ≥ m, bitIter5 tag col bit (t + p) 0 = bitIter5 tag col bit t 0} = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ := instIsProbabilityMeasureUniformBernoulli 5 (ZMod 5)
  have htag0 : tag 0 ≠ 0 := by
    obtain ⟨w, _, _, hw⟩ := hgood 0
    by_contra h0; exact hw (by simp [layerCoeff5, h0])
  let A : Set ((Fin 5 → ℤ) → ZMod 5) :=
    {bit | ∀ t ≥ m, bitIter5 tag col bit (t + p) 0 = bitIter5 tag col bit t 0}
  have hle : ∀ k : ℕ, uniformBernoulliMeasure 5 (ZMod 5) A ≤ (5 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    cases k with
    | zero => simp [prob_le_one]
    | succ k' =>
      let K : ℕ := k' + 1
      let tOf : Fin K → ℕ := fun j ↦ m + (j.1 + 1) * p
      have hex : ∀ j : Fin K, ∃ w ∈ symBox 5 (tOf j),
          w 0 = (tOf j : ℤ) ∧ linCoeff5 tag col (tOf j) w ≠ 0 := fun j ↦ by
        obtain ⟨w, hbox, hw0, hlay⟩ := hgood (tOf j)
        exact ⟨w, hbox, hw0, (linCoeff5_eq_layerCoeff5 tag col (tOf j) hw0).symm ▸ hlay⟩
      choose wOf hwBox hw0 hwCoeff using hex
      let Tmax : ℕ := tOf ⟨k', Nat.lt_succ_self k'⟩
      let S : Finset (Fin 5 → ℤ) := symBox 5 Tmax
      let W : Finset (Fin 5 → ℤ) := Finset.univ.image wOf
      have hwInj : Injective wOf := by
        intro j₁ j₂ heq
        have h0 := congrFun heq 0
        rw [hw0 j₁, hw0 j₂] at h0
        have ht : tOf j₁ = tOf j₂ := Int.ofNat.inj h0
        have hj : j₁.1 = j₂.1 := by
          dsimp only [tOf] at ht
          have hmul : (j₁.1 + 1) * p = (j₂.1 + 1) * p := by omega
          exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hp hmul)
        exact Fin.ext hj
      have hWcard : W.card = K := by
        rw [Finset.card_image_of_injective _ hwInj, Finset.card_univ, Fintype.card_fin]
      have hWsub : W ⊆ S := by
        intro v hv
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
        have htle : tOf j ≤ Tmax := by
          dsimp only [Tmax, tOf]
          have : j.1 ≤ k' := Nat.lt_succ_iff.mp j.2
          exact Nat.add_le_add_left (Nat.mul_le_mul_right p (Nat.add_le_add_right this 1)) m
        exact symBox_mono_five htle (hwBox j)
      let B : Finset (S → ZMod 5) := Finset.univ.filter fun b ↦
        ∀ j : Fin K,
          (∑ u ∈ symBox 5 (tOf j), linCoeff5 tag col (tOf j) u *
              if hu : u ∈ S then b ⟨u, hu⟩ else 0) =
          (∑ u ∈ symBox 5 (m + j.1 * p), linCoeff5 tag col (m + j.1 * p) u *
              if hu : u ∈ S then b ⟨u, hu⟩ else 0)
      have hAsub : A ⊆ ⋃ b ∈ B, MeasureTheory.cylinder (α := fun _ ↦ ZMod 5) S {b} := by
        intro bit hbit
        refine Set.mem_iUnion₂.mpr ⟨S.restrict bit, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
        have htj : (m + j.1 * p) + p = tOf j := by dsimp only [tOf]; ring
        have hstep := hbit (m + j.1 * p) (Nat.le_add_right m _)
        rw [htj, bitIter5_zero_eq_sum_linCoeff5 col bit htag0,
          bitIter5_zero_eq_sum_linCoeff5 col bit htag0] at hstep
        have hsub1 : symBox 5 (tOf j) ⊆ S := symBox_mono_five (by
          dsimp only [Tmax, tOf]
          have : j.1 ≤ k' := Nat.lt_succ_iff.mp j.2
          exact Nat.add_le_add_left (Nat.mul_le_mul_right p (Nat.add_le_add_right this 1)) m)
        have hsub2 : symBox 5 (m + j.1 * p) ⊆ S := symBox_mono_five (by
          dsimp only [Tmax, tOf]
          have : j.1 ≤ k' := Nat.lt_succ_iff.mp j.2
          have : j.1 * p ≤ (k' + 1) * p := Nat.mul_le_mul_right p (by omega)
          exact Nat.add_le_add_left this m)
        have hL : (∑ u ∈ symBox 5 (tOf j), linCoeff5 tag col (tOf j) u *
            if hu : u ∈ S then S.restrict bit ⟨u, hu⟩ else 0) =
            ∑ u ∈ symBox 5 (tOf j), linCoeff5 tag col (tOf j) u * bit u :=
          Finset.sum_congr rfl fun u hu ↦ by simp [hsub1 hu]
        have hR : (∑ u ∈ symBox 5 (m + j.1 * p), linCoeff5 tag col (m + j.1 * p) u *
            if hu : u ∈ S then S.restrict bit ⟨u, hu⟩ else 0) =
            ∑ u ∈ symBox 5 (m + j.1 * p), linCoeff5 tag col (m + j.1 * p) u * bit u :=
          Finset.sum_congr rfl fun u hu ↦ by simp [hsub2 hu]
        rw [hL, hR, hstep]
      have hBinj : Set.InjOn (fun (b : S → ZMod 5) (u : (S \ W : Finset (Fin 5 → ℤ))) ↦
          b ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩) (B : Set (S → ZMod 5)) := by
        intro b₁ hb₁ b₂ hb₂ heq
        have hrest : ∀ u (hu : u ∈ S), u ∉ W → b₁ ⟨u, hu⟩ = b₂ ⟨u, hu⟩ := fun u hu hnot ↦
          congrFun heq ⟨u, Finset.mem_sdiff.mpr ⟨hu, hnot⟩⟩
        have hW_eq : ∀ n : ℕ, ∀ (hn : n < K),
            b₁ ⟨wOf ⟨n, hn⟩, hWsub (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩ =
              b₂ ⟨wOf ⟨n, hn⟩, hWsub (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩ := by
          intro n
          induction n using Nat.strongRecOn with
          | ind n ih =>
            intro hn
            let j : Fin K := ⟨n, hn⟩
            have hlt_eq : ∀ u (hu : u ∈ S), u 0 ≤ (tOf j : ℤ) → u ≠ wOf j →
                b₁ ⟨u, hu⟩ = b₂ ⟨u, hu⟩ := by
              intro u hu hu0 hune
              by_cases huW : u ∈ W
              · obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp huW
                have hj'_ne : j' ≠ j := fun h ↦ hune (congrArg wOf h)
                have hj'_lt : j'.1 < n := by
                  rw [hw0 j'] at hu0
                  have htle : tOf j' ≤ tOf j := Int.ofNat_le.mp hu0
                  dsimp only [tOf, j] at htle
                  have hmul : (j'.1 + 1) * p ≤ (n + 1) * p := by omega
                  have hle' : j'.1 + 1 ≤ n + 1 := Nat.le_of_mul_le_mul_right hmul hp
                  have hne' : j'.1 ≠ n := fun h ↦ hj'_ne (Fin.ext h)
                  omega
                exact ih j'.1 hj'_lt j'.2
              · exact hrest u hu huW
            have hE1 := (Finset.mem_filter.mp hb₁).2 j
            have hE2 := (Finset.mem_filter.mp hb₂).2 j
            have hR_eq :
                (∑ u ∈ symBox 5 (m + j.1 * p), linCoeff5 tag col (m + j.1 * p) u *
                    if hu : u ∈ S then b₁ ⟨u, hu⟩ else 0) =
                (∑ u ∈ symBox 5 (m + j.1 * p), linCoeff5 tag col (m + j.1 * p) u *
                    if hu : u ∈ S then b₂ ⟨u, hu⟩ else 0) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases hc : linCoeff5 tag col (m + j.1 * p) u = 0
              · simp [hc]
              · have hu0 : u 0 ≤ ((m + j.1 * p : ℕ) : ℤ) :=
                  (linCoeff5_support tag col _ hc).2.2
                have hu0_lt : u 0 < (tOf j : ℤ) := by
                  dsimp only [tOf]
                  have hlt_nat : m + j.1 * p < m + (j.1 + 1) * p := by
                    rw [Nat.add_mul, one_mul]; omega
                  exact lt_of_le_of_lt hu0 (by exact_mod_cast hlt_nat)
                have hune : u ≠ wOf j := fun h ↦ by
                  rw [h, hw0 j] at hu0_lt; exact lt_irrefl _ hu0_lt
                split_ifs with huS
                · rw [hlt_eq u huS hu0_lt.le hune]
                · rfl
            have hL_eq :
                (∑ u ∈ symBox 5 (tOf j), linCoeff5 tag col (tOf j) u *
                    if hu : u ∈ S then b₁ ⟨u, hu⟩ else 0) =
                (∑ u ∈ symBox 5 (tOf j), linCoeff5 tag col (tOf j) u *
                    if hu : u ∈ S then b₂ ⟨u, hu⟩ else 0) :=
              hE1.trans (hR_eq.trans hE2.symm)
            rw [← Finset.add_sum_erase _ _ (hwBox j), ← Finset.add_sum_erase _ _ (hwBox j)] at hL_eq
            have herase_eq :
                (∑ u ∈ (symBox 5 (tOf j)).erase (wOf j), linCoeff5 tag col (tOf j) u *
                    if hu : u ∈ S then b₁ ⟨u, hu⟩ else 0) =
                (∑ u ∈ (symBox 5 (tOf j)).erase (wOf j), linCoeff5 tag col (tOf j) u *
                    if hu : u ∈ S then b₂ ⟨u, hu⟩ else 0) := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hune : u ≠ wOf j := (Finset.mem_erase.mp hu).1
              by_cases hc : linCoeff5 tag col (tOf j) u = 0
              · simp [hc]
              · have hu0 : u 0 ≤ (tOf j : ℤ) := (linCoeff5_support tag col _ hc).2.2
                split_ifs with huS
                · rw [hlt_eq u huS hu0 hune]
                · rfl
            rw [herase_eq] at hL_eq
            have hterm := add_right_cancel hL_eq
            have hwS : wOf j ∈ S := hWsub (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            simp only [hwS, ↓reduceDIte] at hterm
            exact mul_left_cancel₀ (hwCoeff j) hterm
        funext ⟨u, hu⟩
        by_cases huW : u ∈ W
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp huW
          exact hW_eq j.1 j.2
        · exact hrest u hu huW
      have hBcard : B.card ≤ 5 ^ (S.card - K) := by
        have hle_card :
            B.card ≤ (Finset.univ : Finset ((S \ W : Finset (Fin 5 → ℤ)) → ZMod 5)).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hBinj
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe,
          Finset.card_sdiff_of_subset hWsub, hWcard] at hle_card
        exact hle_card
      have hKS : K ≤ S.card := by rw [← hWcard]; exact Finset.card_le_card hWsub
      calc uniformBernoulliMeasure 5 (ZMod 5) A
          ≤ uniformBernoulliMeasure 5 (ZMod 5)
              (⋃ b ∈ B, MeasureTheory.cylinder (α := fun _ ↦ ZMod 5) S {b}) := measure_mono hAsub
        _ ≤ ∑ b ∈ B, uniformBernoulliMeasure 5 (ZMod 5)
              (MeasureTheory.cylinder (α := fun _ ↦ ZMod 5) S {b}) := measure_biUnion_finset_le _ _
        _ = (B.card : ℝ≥0∞) * (5 : ℝ≥0∞)⁻¹ ^ S.card := by
            simp [uniformBernoulliMeasure_cylinder_singleton, ZMod.card]
        _ ≤ ((5 ^ (S.card - K) : ℕ) : ℝ≥0∞) * (5 : ℝ≥0∞)⁻¹ ^ S.card :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hBcard) (by simp)
        _ = (5 : ℝ≥0∞)⁻¹ ^ K := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show S.card = (S.card - K) + K by omega,
              Nat.add_sub_cancel, pow_add, ← mul_assoc, ← mul_pow,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
  have hzero : uniformBernoulliMeasure 5 (ZMod 5) A ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) hle
  exact le_antisymm hzero bot_le

/-- For every `(tag, col) ∈ good5`, the fiber `{bit | assemble5 ((tag, col), bit) ∈
periodicTraceSet F5 0}` has `uniformBernoulliMeasure 5 (ZMod 5)` measure `0`. -/
theorem measure_bit_periodicTraceSet_eq_zero_of_mem_good5
    {tc : ((Fin 5 → ℤ) → ZMod 5) × ((Fin 5 → ℤ) → Step4 → ZMod 5)} (hgood : tc ∈ good5) :
    uniformBernoulliMeasure 5 (ZMod 5)
      {bit | assemble5 (tc, bit) ∈ periodicTraceSet F5 0} = 0 := by
  have hsub : {bit | assemble5 (tc, bit) ∈ periodicTraceSet F5 0} ⊆
      ⋃ p : ℕ × {q : ℕ // 0 < q},
        {bit | ∀ t ≥ p.1, bitIter5 tc.1 tc.2 bit (t + p.2.1) 0 = bitIter5 tc.1 tc.2 bit t 0} := by
    intro bit hbit
    obtain ⟨m, q, hq, hper⟩ := mem_periodicTraceSet_iff.mp hbit
    refine Set.mem_iUnion.mpr ⟨(m, ⟨q, hq⟩), fun t ht ↦ ?_⟩
    have h0 := hper t ht 0 (mem_symBox_iff.mpr (by simp))
    rw [F5_iterate_assemble5, F5_iterate_assemble5] at h0
    exact congrArg (fun a : Alpha5 ↦ a.2.2) h0
  refine measure_mono_null hsub (measure_iUnion_null fun ⟨m, ⟨q, hq⟩⟩ ↦ ?_)
  exact measure_bit_period_eq_zero hgood m q hq

end ConditionalBitNullness

end Papers.arxiv_2509_00933
