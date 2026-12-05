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

public import Papers.arxiv_2509_00933.TopologyDynamics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hedlund's Measure-Preservation Theorem for $D$-Dimensional Cellular Automata

This module establishes the uniform Bernoulli measure identities on `(Fin d → ℤ) → A`,
Moore's Garden-of-Eden preinjectivity theorem, the balanced local-preimage characterization,
and Hedlund's equivalence `MeasurePreserving F μ μ ↔ Function.Surjective F` for $D$-dimensional
cellular automata over finite nonempty discrete alphabets (`arXiv:2509.00933`).

## Main declarations

* `Papers.arxiv_2509_00933.uniformAlphabetMeasure_singleton`,
  `Papers.arxiv_2509_00933.uniformBernoulliMeasure_cylinder`,
  `Papers.arxiv_2509_00933.uniformBernoulliMeasure_patternCylinder`,
  `Papers.arxiv_2509_00933.uniformBernoulliMeasure_map_restrict`,
  `Papers.arxiv_2509_00933.uniformBernoulliMeasure_cylinder_singleton`,
  `Papers.arxiv_2509_00933.isOpenPosMeasure_uniformBernoulliMeasure`:
  cylinder measure formulas and positivity on nonempty open sets.
* `Papers.arxiv_2509_00933.surjective_of_measurePreserving_continuous`,
  `Papers.arxiv_2509_00933.IsCellularAutomaton.surjective_of_measurePreserving`,
  `Papers.arxiv_2509_00933.IsPreinjective`,
  `Papers.arxiv_2509_00933.caOfLocalRule_isPreinjective_of_surjective`,
  `Papers.arxiv_2509_00933.IsCellularAutomaton.isPreinjective_of_surjective`:
  Hedlund forward direction and Moore's Garden-of-Eden theorem.
* `Papers.arxiv_2509_00933.caBoxMap`,
  `Papers.arxiv_2509_00933.natCard_preimage_caBoxMap_eq_of_isPreinjective`,
  `Papers.arxiv_2509_00933.caOfLocalRule_measurePreserving_of_isPreinjective`,
  `Papers.arxiv_2509_00933.IsCellularAutomaton.measurePreserving_of_surjective`,
  `Papers.arxiv_2509_00933.hedlund_measurePreserving_iff_surjective`:
  balanced finite-box counts and full Hedlund equivalence.

## Source correspondence

Intro (lines 88–90) and Section 2.3 (lines 243–247) of
`Some_spectrale_properties_of_D_dimensional_CA.tex` (`arXiv:2509.00933`).

## Formalization Notes

None (implicit `Nonempty A`, `DiscreteTopology A`, `MeasurableSingletonClass A` made explicit).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_00933

section UniformBernoulli

private lemma uniformAlphabetMeasure_eq (A : Type*) [MeasurableSpace A] :
    uniformAlphabetMeasure A = ProbabilityTheory.uniformOn Set.univ := rfl

private lemma uniformBernoulliMeasure_eq (d : ℕ) (A : Type*) [MeasurableSpace A] :
    uniformBernoulliMeasure d A = Measure.infinitePi fun _ : Fin d → ℤ ↦ uniformAlphabetMeasure A :=
  rfl

private lemma borelSpace_alphabet {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A] : BorelSpace A :=
  ⟨le_antisymm (fun _ _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete _))
    (MeasurableSpace.generateFrom_le fun s _ ↦ s.toFinite.measurableSet)⟩

/-- Every singleton `{a}` has mass `(Fintype.card A)⁻¹` under `uniformAlphabetMeasure A`. -/
@[simp]
theorem uniformAlphabetMeasure_singleton {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (a : A) :
    uniformAlphabetMeasure A {a} = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  rw [uniformAlphabetMeasure_eq, ProbabilityTheory.uniformOn_univ, Measure.count_singleton, one_div]

/-- Under `uniformBernoulliMeasure d A`, any full-shift cylinder on `U` has measure
`(Fintype.card A : ℝ≥0∞)⁻¹ ^ U.card`. -/
theorem uniformBernoulliMeasure_cylinder {d : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (U : Finset (Fin d → ℤ)) (x : (Fin d → ℤ) → A) :
    uniformBernoulliMeasure d A (SymbolicDynamics.FullShift.cylinder U x) =
      (Fintype.card A : ℝ≥0∞)⁻¹ ^ U.card := by
  let _ := instIsProbabilityMeasureUniformAlphabet A
  rw [uniformBernoulliMeasure_eq, SymbolicDynamics.FullShift.cylinder_eq_set_pi,
    Measure.infinitePi_pi _ fun i _ ↦ measurableSet_singleton (x i)]
  simp [uniformAlphabetMeasure_singleton]

/-- Under `uniformBernoulliMeasure d A`, any shifted pattern cylinder `patternCylinder w i` has
measure `(Fintype.card A : ℝ≥0∞)⁻¹ ^ (rectBox k).card`. -/
theorem uniformBernoulliMeasure_patternCylinder {d : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {k : Fin d → ℕ}
    (w : rectBox k → A) (i : Fin d → ℤ) :
    uniformBernoulliMeasure d A (patternCylinder w i) =
      (Fintype.card A : ℝ≥0∞)⁻¹ ^ (rectBox k).card := by
  obtain ⟨x₀, hx₀⟩ := patternCylinder_eq_cylinder w i
  rw [hx₀, uniformBernoulliMeasure_cylinder, Finset.card_map]

/-- Pushing forward `uniformBernoulliMeasure d A` along `Finset.restrict U` yields the finite
product of `uniformAlphabetMeasure A` over `U`. -/
theorem uniformBernoulliMeasure_map_restrict {d : ℕ} {A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace A] (U : Finset (Fin d → ℤ)) :
    (uniformBernoulliMeasure d A).map U.restrict =
      Measure.pi fun _ : U ↦ uniformAlphabetMeasure A := by
  let _ := instIsProbabilityMeasureUniformAlphabet A
  rw [uniformBernoulliMeasure_eq, Measure.infinitePi_map_restrict]

private lemma measurableSet_pi_singleton {ι : Type*} {A : Type*} [Finite ι] [MeasurableSpace A]
    [MeasurableSingletonClass A] (w : ι → A) : MeasurableSet ({w} : Set (ι → A)) := by
  rw [← Set.univ_pi_singleton]; exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (w i)

/-- Under `uniformBernoulliMeasure d A`, a point cylinder `MeasureTheory.cylinder U {w}` has
measure `(Fintype.card A : ℝ≥0∞)⁻¹ ^ U.card`. -/
theorem uniformBernoulliMeasure_cylinder_singleton {d : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (U : Finset (Fin d → ℤ)) (w : U → A) :
    uniformBernoulliMeasure d A (MeasureTheory.cylinder U {w}) =
      (Fintype.card A : ℝ≥0∞)⁻¹ ^ U.card := by
  let _ := instIsProbabilityMeasureUniformAlphabet A
  rw [uniformBernoulliMeasure_eq, Measure.infinitePi_cylinder _ (measurableSet_pi_singleton w),
    Measure.pi_singleton]
  simp [uniformAlphabetMeasure_singleton]

/-- `uniformBernoulliMeasure d A` assigns positive measure to every nonempty open set. -/
theorem isOpenPosMeasure_uniformBernoulliMeasure (d : ℕ) (A : Type*)
    [Finite A] [Nonempty A] [TopologicalSpace A] [MeasurableSpace A]
    [MeasurableSingletonClass A] :
    (uniformBernoulliMeasure d A).IsOpenPosMeasure := by
  let _ := Fintype.ofFinite A
  refine ⟨fun U hUo ⟨x, hxU⟩ ↦ ?_⟩
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hUo x hxU
  have hsub : SymbolicDynamics.FullShift.cylinder I x ⊆ U := fun y hy ↦
    hpi fun i hi ↦ (SymbolicDynamics.FullShift.mem_cylinder.mp hy i hi).symm ▸ (hu i hi).2
  have hpos : (Fintype.card A : ℝ≥0∞)⁻¹ ^ I.card ≠ 0 :=
    pow_ne_zero I.card (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  rw [← uniformBernoulliMeasure_cylinder I x] at hpos
  exact fun hU0 ↦ hpos (le_antisymm (hU0 ▸ measure_mono hsub) bot_le)

end UniformBernoulli

section HedlundForward

/-- Any continuous self-map of `(Fin d → ℤ) → A` preserving `uniformBernoulliMeasure d A` is
surjective. -/
theorem surjective_of_measurePreserving_continuous {d : ℕ} {A : Type*}
    [Finite A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hcont : Continuous F)
    (hmp : MeasurePreserving F (uniformBernoulliMeasure d A) (uniformBernoulliMeasure d A)) :
    Function.Surjective F := by
  let _ : BorelSpace A := borelSpace_alphabet
  let _ : (uniformBernoulliMeasure d A).IsOpenPosMeasure :=
    isOpenPosMeasure_uniformBernoulliMeasure d A
  have hopen : IsOpen (Set.range F)ᶜ := (isCompact_range hcont).isClosed.isOpen_compl
  have hnull : uniformBernoulliMeasure d A (Set.range F)ᶜ = 0 := by
    rw [← hmp.measure_preimage hopen.measurableSet.nullMeasurableSet,
      show F ⁻¹' (Set.range F)ᶜ = ∅ by ext x; simp, measure_empty]
  rw [← Set.range_eq_univ]
  exact Set.compl_empty_iff.mp (hopen.eq_empty_of_measure_zero hnull)

/-- Forward direction of Hedlund's theorem: any measure-preserving cellular automaton over a finite
nonempty discrete alphabet is surjective. -/
theorem IsCellularAutomaton.surjective_of_measurePreserving {d : ℕ} {A : Type*}
    [Finite A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hmp : MeasurePreserving F (uniformBernoulliMeasure d A) (uniformBernoulliMeasure d A)) :
    Function.Surjective F :=
  surjective_of_measurePreserving_continuous hF.1 hmp

end HedlundForward

section BoxCombinatorics

private def collarBox (d L r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-(r : ℤ)) ((L + r : ℕ) : ℤ)

private lemma mem_collarBox_iff {d L r : ℕ} {v : Fin d → ℤ} :
    v ∈ collarBox d L r ↔ ∀ s : Fin d, -(r : ℤ) ≤ v s ∧ v s < ((L + r : ℕ) : ℤ) := by
  simp [collarBox]

private lemma card_collarBox (d L r : ℕ) : (collarBox d L r).card = (L + 2 * r) ^ d := by
  simp only [collarBox, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]; congr 1; omega

private lemma rectBox_subset_collarBox (d L r : ℕ) :
    rectBox (fun _ : Fin d ↦ L) ⊆ collarBox d L r := fun _ hv ↦
  mem_collarBox_iff.mpr fun s ↦ by have := mem_rectBox_iff.mp hv s; omega

private lemma add_notMem_rectBox_of_notMem_collarBox {d L r : ℕ} {m u : Fin d → ℤ}
    (hm : m ∉ collarBox d L r) (hu : u ∈ symBox d r) :
    m + u ∉ rectBox (fun _ : Fin d ↦ L) := fun hmu ↦ hm <| mem_collarBox_iff.mpr fun s ↦ by
  have := mem_rectBox_iff.mp hmu s; have := (latticeNorm_le_iff.mp (mem_symBox_iff.mp hu)) s
  simp only [Pi.add_apply] at *; omega

private def innerBox (d S r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico ((2 * r : ℕ) : ℤ) ((S - 2 * r : ℕ) : ℤ)

private lemma mem_innerBox_iff {d S r : ℕ} {v : Fin d → ℤ} :
    v ∈ innerBox d S r ↔ ∀ s : Fin d, (2 * r : ℤ) ≤ v s ∧ v s < ((S - 2 * r : ℕ) : ℤ) := by
  simp [innerBox]

private lemma innerBox_subset_rectBox {d S r : ℕ} :
    innerBox d S r ⊆ rectBox (fun _ : Fin d ↦ S) := fun _ hv ↦
  mem_rectBox_iff.mpr fun s ↦ by have := mem_innerBox_iff.mp hv s; omega

private lemma symBox_mono {d a b : ℕ} (hab : a ≤ b) : symBox d a ⊆ symBox d b := fun _ hv ↦
  mem_symBox_iff.mpr ((mem_symBox_iff.mp hv).trans hab)

private def blockEquiv (d K c : ℕ) (hc : 0 < c) :
    rectBox (fun _ : Fin d ↦ K) × rectBox (fun _ : Fin d ↦ c) ≃
      rectBox (fun _ : Fin d ↦ K * c) where
  toFun p := ⟨fun s ↦ (c : ℤ) * p.1.1 s + p.2.1 s, mem_rectBox_iff.mpr fun s ↦ by
    have h1 := mem_rectBox_iff.mp p.1.2 s; have h2 := mem_rectBox_iff.mp p.2.2 s
    have hmul : (c : ℤ) * (p.1.1 s + 1) ≤ (c : ℤ) * K :=
      mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg c)
    have hkmul : (c : ℤ) * K = ((K * c : ℕ) : ℤ) := by push_cast; ring
    exact ⟨add_nonneg (mul_nonneg (Int.natCast_nonneg c) h1.1) h2.1, by linarith⟩⟩
  invFun v :=
    let hc0 : (0 : ℤ) < c := Int.natCast_pos.mpr hc
    (⟨fun s ↦ v.1 s / (c : ℤ), mem_rectBox_iff.mpr fun s ↦ by
      have hv := mem_rectBox_iff.mp v.2 s
      refine ⟨Int.ediv_nonneg hv.1 hc0.le, ?_⟩; by_contra hle
      have hmul : (K : ℤ) * c ≤ (v.1 s / (c : ℤ)) * c :=
        mul_le_mul_of_nonneg_right (not_lt.mp hle) hc0.le
      have hdiv : (v.1 s / (c : ℤ)) * c ≤ v.1 s := by
        have := Int.mul_ediv_add_emod (v.1 s) c; have := Int.emod_nonneg (v.1 s) hc0.ne'; linarith
      have hkmul : (K : ℤ) * c = ((K * c : ℕ) : ℤ) := by push_cast; ring
      omega⟩,
     ⟨fun s ↦ v.1 s % (c : ℤ), mem_rectBox_iff.mpr fun s ↦
      ⟨Int.emod_nonneg _ hc0.ne', Int.emod_lt_of_pos _ hc0⟩⟩)
  left_inv p := by
    have hc0 : (0 : ℤ) < c := Int.natCast_pos.mpr hc
    ext s <;> have h2 := mem_rectBox_iff.mp p.2.2 s <;> dsimp only
    · rw [Int.mul_add_ediv_left _ _ hc0.ne', Int.ediv_eq_zero_of_lt h2.1 h2.2, add_zero]
    · rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt h2.1 h2.2]
  right_inv v := by ext s; dsimp only; rw [Int.mul_ediv_add_emod]

private def symToRectEquiv (d M : ℕ) :
    symBox d M ≃ rectBox (fun _ : Fin d ↦ 2 * M + 1) where
  toFun v := ⟨fun s ↦ v.1 s + (M : ℤ), mem_rectBox_iff.mpr fun s ↦ by
    have := (latticeNorm_le_iff.mp (mem_symBox_iff.mp v.2)) s; omega⟩
  invFun v := ⟨fun s ↦ v.1 s - (M : ℤ), mem_symBox_iff.mpr (latticeNorm_le_iff.mpr fun s ↦ by
    have := mem_rectBox_iff.mp v.2 s; omega)⟩
  left_inv _ := by ext s; dsimp; omega
  right_inv _ := by ext s; dsimp; omega

private lemma boundary_diff_le (d x y : ℕ) (hd : 0 < d) :
    (x + y) ^ d - x ^ d ≤ d * y * (x + y) ^ (d - 1) := by
  refine Nat.le_induction (by simp) (fun m hm ih ↦ ?_) d hd
  have hmul : x * x ^ m ≤ x * (x + y) ^ m :=
    Nat.mul_le_mul_left x (Nat.pow_le_pow_left (Nat.le_add_right x y) m)
  have hstep : (x + y) ^ (m + 1) - x ^ (m + 1) = x * ((x + y) ^ m - x ^ m) + y * (x + y) ^ m := by
    rw [pow_succ', pow_succ', add_mul, add_comm (x * (x + y) ^ m), Nat.add_sub_assoc hmul,
      ← Nat.mul_sub_left_distrib, add_comm]
  rw [hstep]
  refine (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_add_right x y) ih) _).trans_eq ?_
  calc (x + y) * (m * y * (x + y) ^ (m - 1)) + y * (x + y) ^ m
      = m * y * ((x + y) * (x + y) ^ (m - 1)) + y * (x + y) ^ m := by ring
    _ = (m + 1) * y * (x + y) ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]; ring

private lemma contradiction_of_nat_pow_le_boundary {d a : ℕ} (c_len r_val : ℕ) {lo hi : ℕ}
    (hd : 0 < d) (ha : 1 ≤ a) (hlo_hi : lo < hi)
    (h : ∀ K : ℕ, 1 ≤ K →
      hi ^ (K ^ d) ≤ lo ^ (K ^ d) * a ^ ((K * c_len + 2 * r_val) ^ d - (K * c_len) ^ d)) :
    False := by
  let θ : ℝ := (lo : ℝ) / (hi : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hhi_pos : 0 < hi := lt_of_le_of_lt (Nat.zero_le _) hlo_hi
  have hθ1 : θ < 1 := (div_lt_one (Nat.cast_pos.mpr hhi_pos)).mpr (Nat.cast_lt.mpr hlo_hi)
  let C : ℕ := d * (2 * r_val) * (c_len + 2 * r_val) ^ (d - 1)
  have hlim : Tendsto (fun K : ℕ ↦ θ ^ K * (a : ℝ) ^ C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const ((a : ℝ) ^ C)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 1 zero_lt_one)
  let K : ℕ := max K₀ 1; have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hdiff : (K * c_len + 2 * r_val) ^ d - (K * c_len) ^ d ≤ C * K ^ (d - 1) := by
    have hinc : K * c_len + 2 * r_val ≤ K * (c_len + 2 * r_val) := by
      have := Nat.le_mul_of_pos_left (2 * r_val) hK1; linarith
    exact (boundary_diff_le d (K * c_len) (2 * r_val) hd).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hinc (d - 1))).trans_eq
        (by dsimp [C]; rw [mul_pow]; ring))
  have hkR : (hi : ℝ) ^ (K ^ d) ≤ (lo : ℝ) ^ (K ^ d) *
      (a : ℝ) ^ ((K * c_len + 2 * r_val) ^ d - (K * c_len) ^ d) := by exact_mod_cast h K hK1
  have hpos : (0 : ℝ) < (hi : ℝ) ^ (K ^ d) := by positivity
  have hdiv := div_le_div_of_nonneg_right hkR hpos.le
  rw [div_self hpos.ne', mul_div_right_comm, ← div_pow] at hdiv
  have hpow_le : (a : ℝ) ^ ((K * c_len + 2 * r_val) ^ d - (K * c_len) ^ d) ≤
      (a : ℝ) ^ (C * K ^ (d - 1)) := pow_le_pow_right₀ (Nat.one_le_cast.mpr ha) hdiff
  have hKd : K ^ d = K * K ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have hprod_le : θ ^ (K ^ d) * (a : ℝ) ^ ((K * c_len + 2 * r_val) ^ d - (K * c_len) ^ d) ≤
      (θ ^ K * (a : ℝ) ^ C) ^ (K ^ (d - 1)) :=
    (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hθ0 _)).trans_eq
      (by rw [hKd, pow_mul, pow_mul, mul_pow])
  have hlt1 : (θ ^ K * (a : ℝ) ^ C) ^ (K ^ (d - 1)) < 1 :=
    pow_lt_one₀ (by positivity) (hK₀ K (le_max_left K₀ 1))
      (pow_ne_zero _ (Nat.pos_iff_ne_zero.mp hK1))
  exact not_lt_of_ge (hdiv.trans (by simpa [θ] using hprod_le)) hlt1

end BoxCombinatorics

section PreinjectivityAndGardenOfEden

/-- A map `F` on `(Fin d → ℤ) → A` is **preinjective** if any two configurations agreeing outside
a finite set of sites and having the same `F`-image must be equal. -/
def IsPreinjective {d : ℕ} {A : Type*}
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) : Prop :=
  ∀ x y : (Fin d → ℤ) → A, {i : Fin d → ℤ | x i ≠ y i}.Finite → F x = F y → x = y

/-- Definitional unfolding of `IsPreinjective`. -/
theorem isPreinjective_def {d : ℕ} {A : Type*}
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) :
    IsPreinjective F =
      (∀ x y : (Fin d → ℤ) → A, {i : Fin d → ℤ | x i ≠ y i}.Finite → F x = F y → x = y) := rfl

/-- Characterization of `IsPreinjective`. -/
@[simp, grind =]
theorem isPreinjective_iff {d : ℕ} {A : Type*}
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} :
    IsPreinjective F ↔
      ∀ x y : (Fin d → ℤ) → A, {i : Fin d → ℤ | x i ≠ y i}.Finite → F x = F y → x = y :=
  Iff.rfl

/-- Moore's Garden-of-Eden theorem for local-rule cellular automata: every surjective
`caOfLocalRule r f` over a finite nonempty alphabet is preinjective. -/
theorem caOfLocalRule_isPreinjective_of_surjective {d r : ℕ} {A : Type*} [Finite A]
    [Nonempty A] (f : (symBox d r → A) → A)
    (hsurj : Function.Surjective (caOfLocalRule r f)) :
    IsPreinjective (caOfLocalRule r f) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact fun x y _ hxy ↦ Finite.injective_iff_surjective.mpr hsurj hxy
  · intro x₁ x₂ hfin hFeq; by_contra hne
    rcases subsingleton_or_nontrivial A with _ | hnt
    · exact hne (funext fun i ↦ Subsingleton.elim _ _)
    let R : ℕ := hfin.toFinset.sup latticeNorm; let S : ℕ := 2 * R + 4 * r + 1
    let off : Fin d → ℤ := fun _ ↦ (R + 2 * r : ℤ)
    let y₁ := SymbolicDynamics.FullShift.shift (-off) x₁
    let y₂ := SymbolicDynamics.FullShift.shift (-off) x₂
    have hy_Feq : caOfLocalRule r f y₁ = caOfLocalRule r f y₂ := by
      simp only [y₁, y₂, caOfLocalRule_def, SymbolicDynamics.FullShift.slidingBlockCode_shift]
      rw [← caOfLocalRule_def, hFeq]
    have hy_diff_in : ∀ v : Fin d → ℤ, y₁ v ≠ y₂ v → v ∈ innerBox d S r := fun v hv ↦ by
      have hxdiff : x₁ (v - off) ≠ x₂ (v - off) := by simpa [y₁, y₂, sub_eq_neg_add] using hv
      have hs := fun s ↦ (latticeNorm_le_iff.mp
        (Finset.le_sup (f := latticeNorm) (hfin.mem_toFinset.mpr hxdiff))) s
      refine mem_innerBox_iff.mpr fun s ↦ by have := hs s; dsimp [off, S] at *; omega
    let p₁ : rectBox (fun _ : Fin d ↦ S) → A := fun v ↦ y₁ v.1
    let p₂ : rectBox (fun _ : Fin d ↦ S) → A := fun v ↦ y₂ v.1
    have hp_ne : p₁ ≠ p₂ := fun heq ↦ hne <| funext fun i ↦ by
      by_cases hi : x₁ i = x₂ i
      · exact hi
      · have hyeq : y₁ (i + off) ≠ y₂ (i + off) := by simpa [y₁, y₂, add_assoc] using hi
        simpa [p₁, p₂, y₁, y₂, add_assoc] using
          congrFun heq ⟨i + off, innerBox_subset_rectBox (hy_diff_in (i + off) hyeq)⟩
    have hSpos : 0 < S := by dsimp [S]; omega
    let M : ℕ := (Fintype.card A) ^ (S ^ d)
    have hM_gt : 1 < M := one_lt_pow₀ Fintype.one_lt_card (pow_ne_zero d hSpos.ne')
    refine contradiction_of_nat_pow_le_boundary S r hd (Fintype.card_pos (α := A))
      (Nat.sub_lt (lt_trans zero_lt_one hM_gt) zero_lt_one) fun K _ ↦ ?_
    let eK := blockEquiv d K S hSpos
    let block : (collarBox d (K * S) r → A) →
        rectBox (fun _ : Fin d ↦ K) → (rectBox (fun _ : Fin d ↦ S) → A) :=
      fun v q j ↦ v ⟨(eK (q, j)).1, rectBox_subset_collarBox d (K * S) r (eK (q, j)).2⟩
    let Good := {v : collarBox d (K * S) r → A // ∀ q, block v q ≠ p₂}
    let outMap : Good → (rectBox (fun _ : Fin d ↦ K * S) → A) := fun v m ↦
      f fun u ↦ v.1 ⟨m.1 + u.1, mem_collarBox_iff.mpr fun s ↦ by
        have := mem_rectBox_iff.mp m.2 s
        have := (latticeNorm_le_iff.mp (mem_symBox_iff.mp u.2)) s
        simp only [Pi.add_apply]; omega⟩
    have hout_surj : Function.Surjective outMap := fun target ↦ by
      let Y : (Fin d → ℤ) → A := fun m ↦
        if hm : m ∈ rectBox (fun _ : Fin d ↦ K * S) then target ⟨m, hm⟩ else Classical.arbitrary A
      obtain ⟨z, hz⟩ := hsurj Y
      let bz : rectBox (fun _ : Fin d ↦ K) → (rectBox (fun _ : Fin d ↦ S) → A) :=
        fun q j ↦ z (eK (q, j)).1
      let z' : (Fin d → ℤ) → A := fun i ↦
        if hi : i ∈ rectBox (fun _ : Fin d ↦ K * S) then
          let qj := eK.symm ⟨i, hi⟩; if bz qj.1 = p₂ then p₁ qj.2 else z i
        else z i
      have hz'_good : ∀ q, block (fun v ↦ z' v.1) q ≠ p₂ := fun q hq ↦ by
        have heq : block (fun v ↦ z' v.1) q = if bz q = p₂ then p₁ else bz q := funext fun j ↦ by
          simp only [block, z', (eK (q, j)).2, ↓reduceDIte, Subtype.coe_eta,
            Equiv.symm_apply_apply]
          split_ifs <;> rfl
        rw [heq] at hq; split_ifs at hq with hbz <;> [exact hp_ne hq; exact hbz hq]
      refine ⟨⟨fun v ↦ z' v.1, hz'_good⟩, funext fun m ↦ ?_⟩
      rw [show outMap ⟨fun v ↦ z' v.1, hz'_good⟩ m = caOfLocalRule r f z' m.1 by
        simp [outMap, caOfLocalRule_apply],
        ← show Y m.1 = target m by simp only [Y, m.2, ↓reduceDIte], ← congrFun hz m.1]
      obtain ⟨⟨q, m₀⟩, hqm₀⟩ : ∃ p, eK p = m := ⟨eK.symm m, eK.apply_symm_apply m⟩
      have hm_coord : ∀ s : Fin d, m.1 s = (S : ℤ) * q.1 s + m₀.1 s := fun s ↦ by
        rw [← hqm₀]; rfl
      by_cases hint : ∀ s : Fin d, (r : ℤ) ≤ m₀.1 s ∧ m₀.1 s < ((S - r : ℕ) : ℤ)
      · have hmu_mem : ∀ u : symBox d r, m₀.1 + u.1 ∈ rectBox (fun _ : Fin d ↦ S) := fun u ↦
          mem_rectBox_iff.mpr fun s ↦ by
            have := hint s; have := (latticeNorm_le_iff.mp (mem_symBox_iff.mp u.2)) s
            simp only [Pi.add_apply]; omega
        have heK_add : ∀ u : symBox d r, (eK (q, ⟨m₀.1 + u.1, hmu_mem u⟩)).1 = m.1 + u.1 :=
          fun u ↦ by
            ext s; change (S : ℤ) * q.1 s + (m₀.1 s + u.1 s) = m.1 s + u.1 s; rw [hm_coord]; ring
        have hz'_val : ∀ u : symBox d r, z' (m.1 + u.1) =
            if bz q = p₂ then y₁ (m₀.1 + u.1) else z (m.1 + u.1) := fun u ↦ by
          have hi := heK_add u ▸ (eK (q, ⟨m₀.1 + u.1, hmu_mem u⟩)).2
          have hsym : eK.symm ⟨m.1 + u.1, hi⟩ = (q, ⟨m₀.1 + u.1, hmu_mem u⟩) :=
            eK.symm_apply_eq.mpr (Subtype.ext (heK_add u).symm)
          dsimp [z']; rw [dite_eq_left hi, hsym]
        by_cases hrep : bz q = p₂
        · have h1 : caOfLocalRule r f z' m.1 = caOfLocalRule r f y₁ m₀.1 := by
            simp only [caOfLocalRule_apply]; congr 1; funext u; rw [hz'_val u, ite_eq_left hrep]
          have h2 : caOfLocalRule r f z m.1 = caOfLocalRule r f y₂ m₀.1 := by
            simp only [caOfLocalRule_apply]; congr 1; funext u
            simpa [bz, heK_add u, p₂] using congrFun hrep ⟨m₀.1 + u.1, hmu_mem u⟩
          rw [h1, h2, hy_Feq]
        · simp only [caOfLocalRule_apply]; congr 1; funext u; rw [hz'_val u, ite_eq_right hrep]
      · push Not at hint; simp only [caOfLocalRule_apply]; congr 1; funext u; dsimp [z']
        split_ifs with hi hbz <;> try rfl
        let qj' := eK.symm ⟨m.1 + u.1, hi⟩
        have hq'j : eK qj' = ⟨m.1 + u.1, hi⟩ := eK.apply_symm_apply _
        change p₁ qj'.2 = z (m.1 + u.1)
        have hzj : z (m.1 + u.1) = p₂ qj'.2 := by
          change bz qj'.1 = p₂ at hbz; rw [← hbz]; dsimp [bz]; rw [Prod.mk.eta, hq'j]
        rw [hzj]; by_contra hpne; obtain ⟨s₀, hs₀⟩ := hint
        have hm0_bd := mem_rectBox_iff.mp m₀.2 s₀
        have hu_bd : -(r : ℤ) ≤ u.1 s₀ ∧ u.1 s₀ ≤ r := by
          have := (latticeNorm_le_iff.mp (mem_symBox_iff.mp u.2)) s₀; omega
        have hj_bd := mem_innerBox_iff.mp (hy_diff_in qj'.2.1 hpne) s₀
        have hcoord : (S : ℤ) * qj'.1.1 s₀ + qj'.2.1 s₀ = (S : ℤ) * q.1 s₀ + m₀.1 s₀ + u.1 s₀ := by
          have h := congrFun (congrArg Subtype.val hq'j) s₀
          change (S : ℤ) * qj'.1.1 s₀ + qj'.2.1 s₀ = m.1 s₀ + u.1 s₀ at h; rwa [hm_coord s₀] at h
        have hS2r : ((S - 2 * r : ℕ) : ℤ) = (S : ℤ) - 2 * r := by dsimp [S]; omega
        have hSr : ((S - r : ℕ) : ℤ) = (S : ℤ) - r := by dsimp [S]; omega
        have hq_eq : qj'.1.1 s₀ = q.1 s₀ := by
          by_contra hne'; rcases lt_or_gt_of_ne hne' with h | h
          · have hmul := mul_le_mul_of_nonneg_left (show qj'.1.1 s₀ + 1 ≤ q.1 s₀ by omega)
              (Int.natCast_nonneg S)
            rw [mul_add, mul_one] at hmul; linarith
          · have hmul := mul_le_mul_of_nonneg_left (show q.1 s₀ + 1 ≤ qj'.1.1 s₀ by omega)
              (Int.natCast_nonneg S)
            rw [mul_add, mul_one] at hmul; linarith
        have hjm : qj'.2.1 s₀ = m₀.1 s₀ + u.1 s₀ := by rw [hq_eq] at hcoord; linarith
        have := hs₀ (by omega); omega
    let collarDiff := collarBox d (K * S) r \ rectBox (fun _ : Fin d ↦ K * S)
    let pack (pair : (rectBox (fun _ : Fin d ↦ K) →
        {p : rectBox (fun _ : Fin d ↦ S) → A // p ≠ p₂}) × (collarDiff → A))
        (x : collarBox d (K * S) r) : A :=
      if hx : x.1 ∈ rectBox (fun _ : Fin d ↦ K * S) then
        let qj := eK.symm ⟨x.1, hx⟩; (pair.1 qj.1).1 qj.2
      else pair.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hpack : ∀ pair q, block (pack pair) q = (pair.1 q).1 := fun pair q ↦ funext fun j ↦ by
      simp only [block, pack, (eK (q, j)).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    let goodEquiv : Good ≃
        (rectBox (fun _ : Fin d ↦ K) → {p : rectBox (fun _ : Fin d ↦ S) → A // p ≠ p₂}) ×
          (collarDiff → A) :=
      { toFun := fun v ↦ (fun q ↦ ⟨block v.1 q, v.2 q⟩, fun x ↦ v.1 ⟨x.1, Finset.sdiff_subset x.2⟩)
        invFun := fun pair ↦ ⟨pack pair, fun q ↦ hpack pair q ▸ (pair.1 q).2⟩
        left_inv := fun v ↦ by
          ext x; dsimp [pack]; split_ifs with hx
          · have h1 : (eK (eK.symm ⟨x.1, hx⟩)).1 = x.1 :=
              congrArg Subtype.val (eK.apply_symm_apply ⟨x.1, hx⟩)
            exact congrArg v.1 (Subtype.ext h1)
          · rfl
        right_inv := fun pair ↦ by
          ext q j
          · exact congrFun (hpack pair q) j
          · dsimp [pack]; rw [dite_eq_right (Finset.mem_sdiff.mp q.2).2] }
    have hcard_le := Fintype.card_le_of_surjective outMap hout_surj
    have hgood_card : Fintype.card Good =
        (M - 1) ^ (K ^ d) * (Fintype.card A) ^ ((K * S + 2 * r) ^ d - (K * S) ^ d) := by
      rw [Fintype.card_congr goodEquiv, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun]
      have hcomp : Fintype.card {p : rectBox (fun _ : Fin d ↦ S) → A // p ≠ p₂} = M - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_coe, card_rectBox]; simp [M]
      have hdiff : Fintype.card collarDiff = (K * S + 2 * r) ^ d - (K * S) ^ d := by
        rw [Fintype.card_coe, Finset.card_sdiff_of_subset (rectBox_subset_collarBox d (K * S) r),
          card_collarBox, card_rectBox]; simp
      simp [hcomp, hdiff]
    have htarget_card : Fintype.card (rectBox (fun _ : Fin d ↦ K * S) → A) = M ^ (K ^ d) := by
      simp only [Fintype.card_fun, Fintype.card_coe, card_rectBox, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, M, ← pow_mul, mul_pow, mul_comm (S ^ d)]
    simpa only [hgood_card, htarget_card] using hcard_le

/-- Moore's Garden-of-Eden theorem: every surjective cellular automaton over a finite nonempty
discrete alphabet is preinjective. -/
theorem IsCellularAutomaton.isPreinjective_of_surjective {d : ℕ} {A : Type*} [Finite A]
    [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hF : IsCellularAutomaton F) (hsurj : Function.Surjective F) :
    IsPreinjective F := by
  obtain ⟨r, f, rfl⟩ := (isCellularAutomaton_iff_exists_caOfLocalRule F).mp hF
  exact caOfLocalRule_isPreinjective_of_surjective f hsurj

end PreinjectivityAndGardenOfEden

section BalancedOfPreinjective

/-- Induced finite-box map from `symBox d (N + r) → A` to `symBox d N → A` determined by a local
rule `f : (symBox d r → A) → A`. -/
def caBoxMap {d : ℕ} {A : Type*} (N r : ℕ) (f : (symBox d r → A) → A)
    (z : symBox d (N + r) → A) (u : symBox d N) : A :=
  f fun v : symBox d r ↦ z ⟨u.1 + v.1, mem_symBox_iff.mpr <|
    (latticeNorm_add_le u.1 v.1).trans
      (Nat.add_le_add (mem_symBox_iff.mp u.2) (mem_symBox_iff.mp v.2))⟩

/-- Definitional unfolding of `caBoxMap`. -/
theorem caBoxMap_def {d : ℕ} {A : Type*} (N r : ℕ) (f : (symBox d r → A) → A)
    (z : symBox d (N + r) → A) (u : symBox d N) :
    caBoxMap N r f z u = f fun v : symBox d r ↦ z ⟨u.1 + v.1, mem_symBox_iff.mpr <|
      (latticeNorm_add_le u.1 v.1).trans
        (Nat.add_le_add (mem_symBox_iff.mp u.2) (mem_symBox_iff.mp v.2))⟩ := rfl

/-- Pointwise evaluation of `caBoxMap`. -/
@[simp, grind =]
theorem caBoxMap_apply {d : ℕ} {A : Type*} (N r : ℕ) (f : (symBox d r → A) → A)
    (z : symBox d (N + r) → A) (u : symBox d N) :
    caBoxMap N r f z u = f fun v : symBox d r ↦ z ⟨u.1 + v.1, mem_symBox_iff.mpr <|
      (latticeNorm_add_le u.1 v.1).trans
        (Nat.add_le_add (mem_symBox_iff.mp u.2) (mem_symBox_iff.mp v.2))⟩ := rfl

private lemma caBoxMap_restrict_shift {d : ℕ} {A : Type*} (N r : ℕ) (f : (symBox d r → A) → A)
    (x : (Fin d → ℤ) → A) (t : Fin d → ℤ) :
    (fun u : symBox d N ↦ caOfLocalRule r f x (t + u.1)) =
      caBoxMap N r f (fun v : symBox d (N + r) ↦ x (t + v.1)) := by
  funext u; simp only [caOfLocalRule_apply, caBoxMap_apply, add_assoc]

/-- Every preinjective local-rule cellular automaton is **balanced**: for every `N : ℕ` and every
pattern `w : symBox d N → A`, the number of preimages of `w` under `caBoxMap N r f` equals
`Fintype.card A ^ ((symBox d (N + r)).card - (symBox d N).card)`. -/
theorem natCard_preimage_caBoxMap_eq_of_isPreinjective {d r : ℕ} {A : Type*} [Fintype A]
    [Nonempty A] (f : (symBox d r → A) → A) (hpre : IsPreinjective (caOfLocalRule r f)) (N : ℕ)
    (w : symBox d N → A) :
    Nat.card {z : symBox d (N + r) → A // caBoxMap N r f z = w} =
      Fintype.card A ^ ((symBox d (N + r)).card - (symBox d N).card) := by
  classical
  let target : ℕ := Fintype.card A ^ ((symBox d (N + r)).card - (symBox d N).card)
  let cnt (w₀ : symBox d N → A) : ℕ :=
    Fintype.card {z : symBox d (N + r) → A // caBoxMap N r f z = w₀}
  have hle_sum : ∀ w₀ : symBox d N → A, cnt w₀ ≤ target := by
    intro w₀
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hbox_inj : Function.Injective (caBoxMap N r f) := fun z₁ z₂ hz ↦ by
        let x₁ : (Fin 0 → ℤ) → A := fun _ ↦ z₁ ⟨0, mem_symBox_iff.mpr (by simp)⟩
        let x₂ : (Fin 0 → ℤ) → A := fun _ ↦ z₂ ⟨0, mem_symBox_iff.mpr (by simp)⟩
        have hsub (z : symBox 0 (N + r) → A) :
            (fun _ : symBox 0 r ↦ z ⟨0, mem_symBox_iff.mpr (by simp)⟩) =
              fun u ↦ z ⟨0 + u.1, by simp⟩ := funext fun u ↦ congrArg z (Subsingleton.elim _ _)
        have hF : caOfLocalRule r f x₁ = caOfLocalRule r f x₂ := by
          ext i; rw [Subsingleton.elim i 0]
          have h0 := congrFun hz ⟨0, mem_symBox_iff.mpr (by simp)⟩
          simpa only [caBoxMap_apply, caOfLocalRule_apply, x₁, x₂, hsub] using h0
        have hx := congrFun (hpre x₁ x₂ (Set.toFinite _) hF) 0
        funext v; exact (Subsingleton.elim v ⟨0, mem_symBox_iff.mpr (by simp)⟩).symm ▸ hx
      exact (Fintype.card_le_one_iff.mpr fun z₁ z₂ ↦
        Subtype.ext (hbox_inj (z₁.2.trans z₂.2.symm))).trans (by simp [target])
    · by_contra hgt
      have hcnt_ge : target + 1 ≤ cnt w₀ := Nat.lt_of_not_ge hgt
      let T : ℕ := 2 * (N + r) + 1; let S : ℕ := 2 * N + 1
      have hTpos : 0 < T := by dsimp [T]; omega
      let tileEquiv (K : ℕ) :=
        ((Equiv.refl (rectBox (fun _ : Fin d ↦ K))).prodCongr (symToRectEquiv d (N + r))).trans
          (blockEquiv d K T hTpos)
      refine contradiction_of_nat_pow_le_boundary T r hd (Fintype.card_pos (α := A))
        (Nat.lt_succ_self target) fun K _ ↦ ?_
      let eK := tileEquiv K
      let center : rectBox (fun _ : Fin d ↦ K) → Fin d → ℤ :=
        fun q s ↦ (T : ℤ) * q.1 s + ((N + r : ℕ) : ℤ)
      have heK_eq : ∀ q j, (eK (q, j)).1 = center q + j.1 := fun q j ↦ by
        ext s; change (T : ℤ) * q.1 s + (j.1 s + ((N + r : ℕ) : ℤ)) =
          ((T : ℤ) * q.1 s + ((N + r : ℕ) : ℤ)) + j.1 s; ring
      let Pre := {u : rectBox (fun _ : Fin d ↦ K * T) → A //
        ∀ q, caBoxMap N r f (fun j ↦ u (eK (q, j))) = w₀}
      let tileEmb : rectBox (fun _ : Fin d ↦ K) × symBox d N ↪ Fin d → ℤ :=
        ⟨fun p ↦ (eK (p.1, ⟨p.2.1, symBox_mono (Nat.le_add_right N r) p.2.2⟩)).1,
          fun _ _ hp ↦ by
            rcases Prod.mk.inj (eK.injective (Subtype.ext hp)) with ⟨h1, h2⟩
            exact Prod.ext h1 (Subtype.ext (congrArg (fun x : symBox d (N + r) ↦ x.1) h2))⟩
      let innerTiles : Finset (Fin d → ℤ) := Finset.univ.map tileEmb
      have hinner_sub : innerTiles ⊆ collarBox d (K * T) r := fun v hv ↦ by
        rw [Finset.mem_map] at hv; obtain ⟨p, _, rfl⟩ := hv
        exact rectBox_subset_collarBox d (K * T) r (eK _).2
      let rem := collarBox d (K * T) r \ innerTiles
      let a₀ : A := Classical.arbitrary A
      let extend : Pre → (Fin d → ℤ) → A := fun u v ↦
        if hv : v ∈ rectBox (fun _ : Fin d ↦ K * T) then u.1 ⟨v, hv⟩ else a₀
      let outRem : Pre → (rem → A) := fun u m ↦ caOfLocalRule r f (extend u) m.1
      have hout_inj : Function.Injective outRem := fun u₁ u₂ hu ↦ by
        have hFeq : caOfLocalRule r f (extend u₁) = caOfLocalRule r f (extend u₂) := by
          ext m
          by_cases hm_col : m ∈ collarBox d (K * T) r
          · by_cases hm_in : m ∈ innerTiles
            · rw [Finset.mem_map] at hm_in; obtain ⟨⟨q, j⟩, _, hqj⟩ := hm_in
              have hqj' : (eK (q, ⟨j.1, symBox_mono (Nat.le_add_right N r) j.2⟩)).1 = m := hqj
              rw [← hqj', heK_eq]
              have eval_u (u : Pre) : caOfLocalRule r f (extend u) (center q + j.1) = w₀ j := by
                rw [congrFun (caBoxMap_restrict_shift N r f (extend u) (center q)) j, ← u.2 q]
                congr 2; funext v; dsimp [extend]; rw [← heK_eq q v, dite_eq_left (eK (q, v)).2]
              rw [eval_u u₁, eval_u u₂]
            · exact congrFun hu ⟨m, Finset.mem_sdiff.mpr ⟨hm_col, hm_in⟩⟩
          · simp only [caOfLocalRule_apply]; congr 1; funext δ
            simp only [extend, add_notMem_rectBox_of_notMem_collarBox hm_col δ.2, ↓reduceDIte]
        have hfin : {v : Fin d → ℤ | extend u₁ v ≠ extend u₂ v}.Finite :=
          (rectBox (fun _ : Fin d ↦ K * T)).finite_toSet.subset fun v hv ↦ by
            by_contra hv'
            have hnv : v ∉ rectBox (fun _ : Fin d ↦ K * T) := Finset.mem_coe.not.mp hv'
            exact hv (by dsimp [extend]; rw [dite_eq_right hnv, dite_eq_right hnv])
        have hext := hpre (extend u₁) (extend u₂) hfin hFeq
        ext v; simpa only [extend, v.2, ↓reduceDIte] using congrFun hext v.1
      have hpre_equiv : Pre ≃
          (rectBox (fun _ : Fin d ↦ K) → {z : symBox d (N + r) → A // caBoxMap N r f z = w₀}) :=
        { toFun := fun u q ↦ ⟨fun j ↦ u.1 (eK (q, j)), u.2 q⟩
          invFun := fun g ↦ ⟨fun v ↦ (g (eK.symm v).1).1 (eK.symm v).2, fun q ↦ by
            have hq : (fun j ↦ (g (eK.symm (eK (q, j))).1).1 (eK.symm (eK (q, j))).2) =
                (g q).1 := by funext j; rw [Equiv.symm_apply_apply]
            exact hq ▸ (g q).2⟩
          left_inv := fun u ↦ by ext v; simp
          right_inv := fun g ↦ by ext q j; simp }
      have hpre_card : Fintype.card Pre = cnt w₀ ^ (K ^ d) := by
        rw [Fintype.card_congr hpre_equiv]; simp [cnt]
      have hrem_card : Fintype.card rem =
          K ^ d * (T ^ d - S ^ d) + ((K * T + 2 * r) ^ d - (K * T) ^ d) := by
        dsimp [rem, innerTiles]
        rw [Fintype.card_coe, Finset.card_sdiff_of_subset hinner_sub, card_collarBox,
          Finset.card_map, Finset.card_univ, Fintype.card_prod]
        simp only [Fintype.card_coe, card_rectBox, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, card_symBox]
        have h1 : K ^ d * S ^ d ≤ K ^ d * T ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show S ≤ T by dsimp [S, T]; omega) d)
        have h3 : K ^ d * T ^ d ≤ (K * T + 2 * r) ^ d := by
          rw [← mul_pow]; exact Nat.pow_le_pow_left (Nat.le_add_right _ _) d
        change (K * T + 2 * r) ^ d - K ^ d * S ^ d = _
        rw [Nat.mul_sub_left_distrib, mul_pow K T d]; omega
      have hinj_card := Fintype.card_le_of_injective outRem hout_inj
      rw [hpre_card, Fintype.card_fun, hrem_card, pow_add, mul_comm (K ^ d), pow_mul] at hinj_card
      have htarget_eq : (Fintype.card A ^ (T ^ d - S ^ d)) ^ (K ^ d) = target ^ (K ^ d) := by
        dsimp [target, T, S]; rw [card_symBox, card_symBox]
      rw [htarget_eq] at hinj_card
      exact (Nat.pow_le_pow_left hcnt_ge (K ^ d)).trans hinj_card
  have hsum_eq : ∑ w₀ : symBox d N → A, cnt w₀ = ∑ _w₀ : symBox d N → A, target := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (caBoxMap N r f))]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_coe,
      target, ← pow_add]
    rw [Nat.add_sub_of_le (Finset.card_le_card (symBox_mono (Nat.le_add_right N r)))]
  rw [Nat.card_eq_fintype_card]
  exact (Finset.sum_eq_sum_iff_of_le fun w₀ _ ↦ hle_sum w₀).mp hsum_eq w (Finset.mem_univ w)

end BalancedOfPreinjective

section HedlundCharacterization

/-- A preinjective local-rule cellular automaton over a finite nonempty discrete alphabet preserves
`uniformBernoulliMeasure d A`. -/
theorem caOfLocalRule_measurePreserving_of_isPreinjective {d r : ℕ} {A : Type*} [Finite A]
    [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (f : (symBox d r → A) → A)
    (hpre : IsPreinjective (caOfLocalRule r f)) :
    MeasurePreserving (caOfLocalRule r f) (uniformBernoulliMeasure d A)
      (uniformBernoulliMeasure d A) := by
  classical
  let _ := Fintype.ofFinite A
  let _ := instIsProbabilityMeasureUniformBernoulli d A
  have hmeas : Measurable (caOfLocalRule r f) := by
    let _ : BorelSpace A := borelSpace_alphabet
    exact (SymbolicDynamics.FullShift.continuous_slidingBlockCode_of_discrete
      (symBox d r) f).measurable
  refine ⟨hmeas, Measure.ext_of_generateFrom_of_iUnion (measurableCylinders _) (fun _ ↦ Set.univ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (by ext; simp)
    (fun _ ↦ univ_mem_measurableCylinders _) (fun _ ↦ measure_ne_top _ _) fun c hc ↦ ?_⟩
  rw [Measure.map_apply hmeas (MeasurableSet.of_mem_measurableCylinders hc)]
  obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders c).mp hc
  let N : ℕ := I.sup latticeNorm
  have hIN : I ⊆ symBox d N := fun v hv ↦ mem_symBox_iff.mpr (Finset.le_sup (f := latticeNorm) hv)
  let S' : Set (symBox d N → A) := (Finset.restrict₂ (π := fun _ ↦ A) hIN) ⁻¹' S
  have hcyl_eq : MeasureTheory.cylinder I S =
      MeasureTheory.cylinder (α := fun _ ↦ A) (symBox d N) S' := by
    ext x; simp [MeasureTheory.mem_cylinder, Finset.restrict₂_def, Finset.restrict_def, S']
  let W : Finset (symBox d N → A) := S'.toFinset
  have hcyl_union : MeasureTheory.cylinder (α := fun _ ↦ A) (symBox d N) S' =
      ⋃ w ∈ W, MeasureTheory.cylinder (α := fun _ ↦ A) (symBox d N) {w} := by
    ext x; simp only [MeasureTheory.mem_cylinder, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop, W, Set.mem_toFinset]
    exact ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw⟩
  have hdisj : (W : Set (symBox d N → A)).PairwiseDisjoint
      fun w ↦ MeasureTheory.cylinder (α := fun _ ↦ A) (symBox d N) {w} := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  have hmeas_cyl (w : symBox d N → A) :
      MeasurableSet (MeasureTheory.cylinder (α := fun _ ↦ A) (symBox d N) {w}) :=
    (measurableSet_pi_singleton w).cylinder
  have hsingle (w : symBox d N → A) :
      uniformBernoulliMeasure d A
          (caOfLocalRule r f ⁻¹' MeasureTheory.cylinder (α := fun _ ↦ A) (symBox d N) {w}) =
        uniformBernoulliMeasure d A (MeasureTheory.cylinder (α := fun _ ↦ A) (symBox d N) {w}) := by
    let Z : Finset (symBox d (N + r) → A) := Finset.univ.filter fun z ↦ caBoxMap N r f z = w
    have hpre_eq : caOfLocalRule r f ⁻¹' MeasureTheory.cylinder (α := fun _ ↦ A) (symBox d N) {w} =
        ⋃ z ∈ Z, MeasureTheory.cylinder (α := fun _ ↦ A) (symBox d (N + r)) {z} := by
      ext x; simp only [Set.mem_preimage, MeasureTheory.mem_cylinder, Set.mem_singleton_iff,
        Set.mem_iUnion, exists_prop, Z, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsh := caBoxMap_restrict_shift N r f x 0; simp only [zero_add] at hsh
      change (fun u : symBox d N ↦ caOfLocalRule r f x u.1) = w ↔ _; rw [hsh]
      exact ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨z, hz, hxz⟩ ↦ by rw [← hxz] at hz; exact hz⟩
    have hz_disj : (Z : Set (symBox d (N + r) → A)).PairwiseDisjoint
        fun z ↦ MeasureTheory.cylinder (α := fun _ ↦ A) (symBox d (N + r)) {z} :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
    rw [hpre_eq, measure_biUnion_finset hz_disj fun z _ ↦ (measurableSet_pi_singleton z).cylinder]
    simp_rw [uniformBernoulliMeasure_cylinder_singleton]
    have hZ_card : Z.card = Fintype.card A ^ ((symBox d (N + r)).card - (symBox d N).card) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact natCard_preimage_caBoxMap_eq_of_isPreinjective f hpre N w
    rw [Finset.sum_const, nsmul_eq_mul, hZ_card]
    have hmn : (symBox d N).card ≤ (symBox d (N + r)).card :=
      Finset.card_le_card (symBox_mono (Nat.le_add_right N r))
    push_cast; nth_rw 2 [← Nat.sub_add_cancel hmn]
    rw [pow_add, ← mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
      one_pow, one_mul]
  rw [hcyl_eq, hcyl_union, Set.preimage_iUnion₂,
    measure_biUnion_finset (fun _ hw₁ _ hw₂ hne ↦ (hdisj hw₁ hw₂ hne).preimage _)
      fun w _ ↦ (hmeas_cyl w).preimage hmeas,
    measure_biUnion_finset hdisj fun w _ ↦ hmeas_cyl w]
  exact Finset.sum_congr rfl fun w _ ↦ hsingle w

/-- Reverse direction of Hedlund's theorem: every surjective cellular automaton over a finite
nonempty discrete alphabet preserves `uniformBernoulliMeasure d A`. -/
theorem IsCellularAutomaton.measurePreserving_of_surjective {d : ℕ} {A : Type*} [Finite A]
    [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hF : IsCellularAutomaton F) (hsurj : Function.Surjective F) :
    MeasurePreserving F (uniformBernoulliMeasure d A) (uniformBernoulliMeasure d A) := by
  obtain ⟨r, f, rfl⟩ := (isCellularAutomaton_iff_exists_caOfLocalRule F).mp hF
  exact caOfLocalRule_measurePreserving_of_isPreinjective f
    (caOfLocalRule_isPreinjective_of_surjective f hsurj)

/-- **Hedlund's theorem**: a $D$-dimensional cellular automaton over a finite nonempty discrete
alphabet preserves `uniformBernoulliMeasure d A` if and only if it is surjective. -/
theorem hedlund_measurePreserving_iff_surjective {d : ℕ} {A : Type*} [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F) :
    MeasurePreserving F (uniformBernoulliMeasure d A) (uniformBernoulliMeasure d A) ↔
      Function.Surjective F :=
  ⟨hF.surjective_of_measurePreserving, hF.measurePreserving_of_surjective⟩

end HedlundCharacterization

end Papers.arxiv_2509_00933
