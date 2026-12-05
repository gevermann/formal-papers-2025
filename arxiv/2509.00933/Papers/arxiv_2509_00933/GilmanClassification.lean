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

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.MeasureTheory.Constructions.CylinderDifferentiation
public import Papers.arxiv_2509_00933.HedlundTheorem
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Gilman's Measurable Equicontinuity Classification for 1D Cellular Automata

This module formalizes Gilman's 1D measurable equicontinuity classification under the uniform
Bernoulli measure `uniformBernoulliMeasure 1 A` (Section 2.3.1 of `arXiv:2509.00933`):

1. **Strong mixing and ergodicity of nonzero lattice shifts**: every nonzero shift
   `SymbolicDynamics.FullShift.shift v` (`v ≠ 0`) preserves `uniformBernoulliMeasure d A`, is
   strongly mixing and hence ergodic, and visits any positive-measure measurable set at arbitrarily
   large iterates for almost every configuration.
2. **Measurability and class implications**: `bernoulliEqClass F a b x` is measurable for every
   continuous `F`, every topological equicontinuity point is `μ`-equicontinuous, and existence of a
   `μ`-equicontinuous point (or topological equicontinuity point) rules out almost expansivity.
3. **Gilman's dichotomy**: if a 1D cellular automaton `F` is not almost expansive with respect to
   `uniformBernoulliMeasure 1 A`, then `μ`-almost every configuration (and in particular at least
   one configuration) is `μ`-equicontinuous. The proof combines two-sided shift recurrence of a
   positive-measure trace class `B_{[-m,m]}(x₀)`, the cone-of-dependence wall lemma
   `caOfLocalRule_iterate_eq_of_wall`, and martingale cylinder differentiation via
   `MeasureTheory.ae_tendsto_cylinderDensityRatio_rnDeriv_of_ac` along `Dynamics.intNatEquiv`.
4. **Gilman's partition proposition**: every 1D cellular automaton over a finite nonempty discrete
   alphabet belongs to a unique class among `.classA`, `.classB`, and `.classC`, illustrated by
   concrete witnesses for `.classA` (the identity automaton) and `.classC` (the unit shift over any
   nontrivial alphabet).

## Main declarations

* `Papers.arxiv_2509_00933.measurePreserving_shift_uniformBernoulli`,
  `Papers.arxiv_2509_00933.isStronglyMixing_shift_uniformBernoulli`,
  `Papers.arxiv_2509_00933.ergodic_shift_uniformBernoulli`,
  `Papers.arxiv_2509_00933.ae_eventually_shift_mem_of_measure_pos`.
* `Papers.arxiv_2509_00933.measurableSet_bernoulliEqClass`,
  `Papers.arxiv_2509_00933.isMuEquicontinuousPt_of_mem_equicontinuityPts`,
  `Papers.arxiv_2509_00933.not_isAlmostExpansive_of_exists_isMuEquicontinuousPt`,
  `Papers.arxiv_2509_00933.not_isAlmostExpansive_of_equicontinuityPts_nonempty`.
* `Papers.arxiv_2509_00933.ae_tendsto_symCylinder1D_density_of_mem`,
  `Papers.arxiv_2509_00933.ae_isMuEquicontinuousPt_of_not_isAlmostExpansive`,
  `Papers.arxiv_2509_00933.exists_isMuEquicontinuousPt_of_not_isAlmostExpansive`.
* `Papers.arxiv_2509_00933.gilmanClass_pairwise_disjoint`,
  `Papers.arxiv_2509_00933.gilmanClass_exhaustive`,
  `Papers.arxiv_2509_00933.gilman_classification_existsUnique`,
  `Papers.arxiv_2509_00933.inGilmanClass_id_classA`,
  `Papers.arxiv_2509_00933.inGilmanClass_shift_classC`.

## Source correspondence

Corresponds to Section 2.3.1, Definition 7 (lines 260--265), Definition 8 (lines 266--276), and
Proposition 9 (lines 277--286) of `Some_spectrale_properties_of_D_dimensional_CA.tex`
(`arXiv:2509.00933`).

## Formalization Notes

None (standard finiteness, nonemptiness, discreteness, and measurable-singleton hypotheses on `A`
are stated explicitly).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_00933

section ShiftMixingAndErgodicity

private lemma uniformBernoulliMeasure_eq (d : ℕ) (A : Type*) [MeasurableSpace A] :
    uniformBernoulliMeasure d A = Measure.infinitePi fun _ : Fin d → ℤ ↦ uniformAlphabetMeasure A :=
  rfl

private lemma borelSpace_alphabet {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A] : BorelSpace A :=
  ⟨le_antisymm (fun _ _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete _))
    (MeasurableSpace.generateFrom_le fun s _ ↦ s.toFinite.measurableSet)⟩

private lemma shift_iterate {d : ℕ} {A : Type*} (v : Fin d → ℤ) (n : ℕ) :
    (SymbolicDynamics.FullShift.shift (A := A) v)^[n] =
      SymbolicDynamics.FullShift.shift (n • v) := by
  induction n with
  | zero =>
    ext x i
    simp [SymbolicDynamics.FullShift.shift_apply]
  | succ n ih =>
    rw [Function.iterate_succ', ih]
    ext x i
    simp only [Function.comp_apply, SymbolicDynamics.FullShift.shift_apply, succ_nsmul, add_assoc]

/-- Every lattice shift `SymbolicDynamics.FullShift.shift v` preserves
`uniformBernoulliMeasure d A`. -/
theorem measurePreserving_shift_uniformBernoulli {d : ℕ} {A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace A] (v : Fin d → ℤ) :
    MeasurePreserving (SymbolicDynamics.FullShift.shift v)
      (uniformBernoulliMeasure d A) (uniformBernoulliMeasure d A) := by
  let _ := instIsProbabilityMeasureUniformAlphabet A
  have hmeas : Measurable (SymbolicDynamics.FullShift.shift (A := A) v) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (v + i)
  refine ⟨hmeas, ?_⟩
  rw [uniformBernoulliMeasure_eq]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Fin d → ℤ ↦ uniformAlphabetMeasure A) (fun _ _ h ↦ add_left_cancel h)

/-- Every nonzero lattice shift `SymbolicDynamics.FullShift.shift v` (`v ≠ 0`) is strongly mixing
for `uniformBernoulliMeasure d A`. -/
theorem isStronglyMixing_shift_uniformBernoulli {d : ℕ} {A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace A] {v : Fin d → ℤ} (hv : v ≠ 0) :
    IsStronglyMixing (SymbolicDynamics.FullShift.shift v) (uniformBernoulliMeasure d A) := by
  classical
  let _ := instIsProbabilityMeasureUniformAlphabet A
  let _ := instIsProbabilityMeasureUniformBernoulli d A
  have hcoord : ∃ s₀ : Fin d, v s₀ ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨s₀, hs₀⟩ := hcoord
  have hmp : MeasurePreserving (SymbolicDynamics.FullShift.shift (A := A) v)
      (uniformBernoulliMeasure d A) (uniformBernoulliMeasure d A) :=
    measurePreserving_shift_uniformBernoulli v
  have hindep : ProbabilityTheory.iIndepFun (fun k (x : (Fin d → ℤ) → A) ↦ x k)
      (uniformBernoulliMeasure d A) := by
    rw [uniformBernoulliMeasure_eq]
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  refine IsStronglyMixing.of_generateFrom_isSetSemiring hmp
    (isSetSemiring_measurableCylinders (α := fun _ : Fin d → ℤ ↦ A))
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm ?_
  intro E F hE hF
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders E).mp hE
  obtain ⟨J, U, hU, rfl⟩ := (mem_measurableCylinders F).mp hF
  let MI : ℕ := I.sup latticeNorm
  let MJ : ℕ := J.sup latticeNorm
  refine tendsto_atTop_of_eventually_const (i₀ := MI + MJ + 1) fun n hn ↦ ?_
  let Z : (Fin d → ℤ) → ((Fin d → ℤ) → A) → A := fun k x ↦ x k
  have hdisj : Disjoint (↑(I.image (n • v + ·)) : Set (Fin d → ℤ)) (↑J : Set (Fin d → ℤ)) := by
    rw [Set.disjoint_left]
    intro k hk hj
    rw [Finset.mem_coe, Finset.mem_image] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    have hi_le : (i s₀).natAbs ≤ MI :=
      (latticeNorm_le_iff.mp (Finset.le_sup (f := latticeNorm) hi)) s₀
    have hj_le : ((n • v + i) s₀).natAbs ≤ MJ :=
      (latticeNorm_le_iff.mp (Finset.le_sup (f := latticeNorm) (Finset.mem_coe.mp hj))) s₀
    have hv_pos : 0 < (v s₀).natAbs := Int.natAbs_pos.mpr hs₀
    have hmul : ((n • v) s₀).natAbs = n * (v s₀).natAbs := by
      simp [Pi.smul_apply, Int.natAbs_mul]
    have hsub : (n • v) s₀ = (n • v + i) s₀ - i s₀ := by
      simp [Pi.add_apply]
    have htri : ((n • v) s₀).natAbs ≤ ((n • v + i) s₀).natAbs + (i s₀).natAbs := by
      rw [hsub]
      exact Int.natAbs_sub_le _ _
    have hle_mul : n ≤ n * (v s₀).natAbs := Nat.le_mul_of_pos_right n hv_pos
    omega
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    hindep (fun k ↦ measurable_pi_apply k) hdisj
  have hF_meas : MeasurableSet[TauCeti.Probability.blockSigma Z ↑J] (cylinder J U) := by
    rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
    exact ⟨U, hU, rfl⟩
  have hE_meas : MeasurableSet[TauCeti.Probability.blockSigma Z ↑(I.image (n • v + ·))]
      ((SymbolicDynamics.FullShift.shift (A := A) v)^[n] ⁻¹' cylinder I S) := by
    have hmap : Measurable[TauCeti.Probability.blockSigma Z ↑(I.image (n • v + ·))]
        (fun x : (Fin d → ℤ) → A ↦ fun i : I ↦ Z (n • v + i.1) x) :=
      @Measurable.of_eval _ _ _
        (TauCeti.Probability.blockSigma Z ↑(I.image (n • v + ·))) _ _
        fun i ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem (n • v + ·) i.2))
    have hpre : (SymbolicDynamics.FullShift.shift (A := A) v)^[n] ⁻¹' cylinder I S =
        (fun x : (Fin d → ℤ) → A ↦ fun i : I ↦ Z (n • v + i.1) x) ⁻¹' S := by
      ext x
      simp [cylinder, Finset.restrict_def, Z, shift_iterate,
        SymbolicDynamics.FullShift.shift_apply]
    rw [hpre]
    exact hmap hS
  have hinter_eq :
      uniformBernoulliMeasure d A
          ((SymbolicDynamics.FullShift.shift (A := A) v)^[n] ⁻¹' cylinder I S ∩ cylinder J U) =
        uniformBernoulliMeasure d A (cylinder I S) *
          uniformBernoulliMeasure d A (cylinder J U) := by
    rw [(ProbabilityTheory.Indep_iff _ _ _).mp hind _ _ hE_meas hF_meas,
      (hmp.iterate n).measure_preimage hS.cylinder.nullMeasurableSet]
  rw [probReal_univ, mul_one]
  simp only [Measure.real, hinter_eq, ENNReal.toReal_mul]

/-- Every nonzero lattice shift `SymbolicDynamics.FullShift.shift v` (`v ≠ 0`) is ergodic for
`uniformBernoulliMeasure d A`. -/
theorem ergodic_shift_uniformBernoulli {d : ℕ} {A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace A] {v : Fin d → ℤ} (hv : v ≠ 0) :
    Ergodic (SymbolicDynamics.FullShift.shift v) (uniformBernoulliMeasure d A) :=
  (isStronglyMixing_shift_uniformBernoulli hv).ergodic

/-- For an ergodic probability-preserving transformation `T` and any measurable set `E` of positive
measure, the set of points entering `E` at some iterate `k ≥ N` has measure `1`. -/
theorem ae_eventually_shift_mem_of_measure_pos {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {E : Set X} (hE : MeasurableSet E) (hE_pos : 0 < μ E) (N : ℕ) :
    μ (⋃ k : ℕ, ⋃ (_ : N ≤ k), T^[k] ⁻¹' E) = 1 := by
  let S : Set X := ⋃ k : ℕ, ⋃ (_ : N ≤ k), T^[k] ⁻¹' E
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ (hT.measurable.iterate k) hE
  have hpre_sub : T ⁻¹' S ⊆ S := by
    intro x hx
    simp only [S, Set.mem_preimage, Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨k, hk, hkx⟩ := hx
    refine ⟨k + 1, Nat.le_succ_of_le hk, ?_⟩
    simpa only [Function.iterate_succ_apply] using hkx
  have hS_pos : 0 < μ S := by
    have hsub : T^[N] ⁻¹' E ⊆ S :=
      Set.subset_iUnion_of_subset N (Set.subset_iUnion_of_subset le_rfl Subset.rfl)
    have hN : μ (T^[N] ⁻¹' E) = μ E :=
      (hT.toMeasurePreserving.iterate N).measure_preimage hE.nullMeasurableSet
    exact hE_pos.trans_le (hN ▸ measure_mono hsub)
  rcases hT.ae_empty_or_univ_of_preimage_ae_le hS_meas.nullMeasurableSet
      hpre_sub.eventuallySubset with h0 | h1
  · have hS0 : μ S = 0 := by rw [measure_congr h0, measure_empty]
    exact absurd hS0 hS_pos.ne'
  · rw [measure_congr h1, measure_univ]

end ShiftMixingAndErgodicity

section MeasurabilityAndImplications

/-- For a continuous map `F` on `(Fin 1 → ℤ) → A` over a finite discrete alphabet with measurable
singletons, Gilman's forward-trace equivalence class `bernoulliEqClass F a b x` is measurable. -/
theorem measurableSet_bernoulliEqClass {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} (hF : Continuous F) (a b : ℤ)
    (x : (Fin 1 → ℤ) → A) :
    MeasurableSet (bernoulliEqClass F a b x) := by
  let _ : BorelSpace A := borelSpace_alphabet
  have hFm : Measurable F := hF.measurable
  have heq : bernoulliEqClass F a b x =
      ⋂ n : ℕ, ⋂ i : ℤ, ⋂ (_ : a ≤ i), ⋂ (_ : i ≤ b),
        (fun y : (Fin 1 → ℤ) → A ↦ F^[n] y (fun _ ↦ i)) ⁻¹' {F^[n] x (fun _ ↦ i)} := by
    ext y
    simp only [mem_bernoulliEqClass_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      ((measurable_pi_apply (fun _ : Fin 1 ↦ i)).comp (hFm.iterate n))
        (measurableSet_singleton _)

/-- Exact measure of `symCylinder1D n x` under `uniformBernoulliMeasure 1 A`. -/
theorem uniformBernoulliMeasure_symCylinder1D {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (n : ℕ) (x : (Fin 1 → ℤ) → A) :
    uniformBernoulliMeasure 1 A (symCylinder1D n x) =
      (Fintype.card A : ℝ≥0∞)⁻¹ ^ (2 * n + 1) := by
  rw [symCylinder1D_def, uniformBernoulliMeasure_cylinder, card_symBox, pow_one]

/-- Every symmetric 1D cylinder `symCylinder1D n x` has strictly positive real measure under
`uniformBernoulliMeasure 1 A`. -/
theorem uniformBernoulliMeasure_real_symCylinder1D_pos {A : Type*} [Finite A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (n : ℕ) (x : (Fin 1 → ℤ) → A) :
    0 < (uniformBernoulliMeasure 1 A).real (symCylinder1D n x) := by
  let _ := Fintype.ofFinite A
  rw [measureReal_def, uniformBernoulliMeasure_symCylinder1D]
  exact ENNReal.toReal_pos
    (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))

/-- Every topological equicontinuity point of `F` is a `μ`-equicontinuous point for
`uniformBernoulliMeasure 1 A`. -/
theorem isMuEquicontinuousPt_of_mem_equicontinuityPts {A : Type*} [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} {x : (Fin 1 → ℤ) → A}
    (hx : x ∈ equicontinuityPts F) :
    IsMuEquicontinuousPt F (uniformBernoulliMeasure 1 A) x := by
  rw [isMuEquicontinuousPt_def]
  intro m _
  obtain ⟨δ, hδ, hball⟩ :=
    mem_equicontinuityPts_iff.mp hx ((2 : ℝ)⁻¹ ^ m) (pow_pos (by norm_num) m)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hsub : symCylinder1D n x ⊆ bernoulliEqClass F (-(m : ℤ)) m x := by
    intro y hy
    have hdist : caDist x y < δ := by
      refine lt_trans (caDist_lt_inv_two_pow_iff.mpr fun v hv ↦ ?_) hN
      have hv0 : (v 0).natAbs ≤ n := ((latticeNorm_le_iff.mp hv) 0).trans hn
      have hveq : v = fun _ ↦ v 0 := funext fun s ↦ by fin_cases s; rfl
      rw [hveq]
      exact (mem_symCylinder1D_iff.mp hy (v 0) (by omega) (by omega)).symm
    rw [mem_bernoulliEqClass_iff]
    intro k i hlo hhi
    have hfk := caDist_lt_inv_two_pow_iff.mp (hball y hdist k) (fun _ ↦ i)
      (latticeNorm_le_iff.mpr fun _ ↦ by omega)
    exact hfk.symm
  rw [Set.inter_eq_left.mpr hsub,
    div_self (uniformBernoulliMeasure_real_symCylinder1D_pos n x).ne']

/-- If `F` admits a `μ`-equicontinuous point, then `F` is not almost expansive with respect to `μ`.
-/
theorem not_isAlmostExpansive_of_exists_isMuEquicontinuousPt {A : Type*} [MeasurableSpace A]
    {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} {μ : Measure ((Fin 1 → ℤ) → A)}
    (h : ∃ x, IsMuEquicontinuousPt F μ x) : ¬ IsAlmostExpansive F μ := by
  intro hexp
  obtain ⟨x, hx⟩ := h
  rw [isAlmostExpansive_def] at hexp
  obtain ⟨m, hm, hzero⟩ := hexp
  rw [isMuEquicontinuousPt_def] at hx
  have hlim := hx m hm
  have hconst : (fun n : ℕ ↦
      μ.real (symCylinder1D n x ∩ bernoulliEqClass F (-(m : ℤ)) m x) /
        μ.real (symCylinder1D n x)) = fun _ ↦ (0 : ℝ) := by
    funext n
    have hμ0 : μ (symCylinder1D n x ∩ bernoulliEqClass F (-(m : ℤ)) m x) = 0 :=
      le_antisymm ((measure_mono Set.inter_subset_right).trans (hzero x).le) bot_le
    simp [measureReal_def, hμ0]
  rw [hconst] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- If `F` admits a topological equicontinuity point, then `F` is not almost expansive for
`uniformBernoulliMeasure 1 A`. -/
theorem not_isAlmostExpansive_of_equicontinuityPts_nonempty {A : Type*} [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} (h : (equicontinuityPts F).Nonempty) :
    ¬ IsAlmostExpansive F (uniformBernoulliMeasure 1 A) :=
  let ⟨x, hx⟩ := h
  not_isAlmostExpansive_of_exists_isMuEquicontinuousPt
    ⟨x, isMuEquicontinuousPt_of_mem_equicontinuityPts hx⟩

end MeasurabilityAndImplications

section GilmanDichotomy

private lemma intNatEquiv_lt_two_mul_add_one (z : ℤ) (n : ℕ) :
    Dynamics.intNatEquiv z < 2 * n + 1 ↔ -(n : ℤ) ≤ z ∧ z ≤ n := by
  match z with
  | Int.ofNat 0 =>
    change 0 < 2 * n + 1 ↔ -(n : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ n
    omega
  | Int.ofNat (k + 1) =>
    change 2 * k + 1 < 2 * n + 1 ↔ -(n : ℤ) ≤ ((k + 1 : ℕ) : ℤ) ∧ ((k + 1 : ℕ) : ℤ) ≤ n
    omega
  | Int.negSucc k =>
    change 2 * k + 2 < 2 * n + 1 ↔ -(n : ℤ) ≤ Int.negSucc k ∧ Int.negSucc k ≤ n
    omega

private lemma intNatEquiv_symm_bounds (m n : ℕ) :
    m < 2 * n + 1 ↔ -(n : ℤ) ≤ Dynamics.intNatEquiv.symm m ∧ Dynamics.intNatEquiv.symm m ≤ n := by
  simpa only [Equiv.apply_symm_apply] using
    intNatEquiv_lt_two_mul_add_one (Dynamics.intNatEquiv.symm m) n

private def indexEquiv1D : (Fin 1 → ℤ) ≃ ℕ :=
  (Equiv.funUnique (Fin 1) ℤ).trans Dynamics.intNatEquiv

private lemma indexEquiv1D_symm_eq (m : ℕ) :
    indexEquiv1D.symm m = fun _ : Fin 1 ↦ Dynamics.intNatEquiv.symm m :=
  funext fun s ↦ by fin_cases s; rfl

private def configEquiv1D (A : Type*) [MeasurableSpace A] : ((Fin 1 → ℤ) → A) ≃ᵐ (ℕ → A) where
  toFun x m := x (indexEquiv1D.symm m)
  invFun y v := y (indexEquiv1D v)
  left_inv x := funext fun v ↦ congrArg x (indexEquiv1D.symm_apply_apply v)
  right_inv y := funext fun m ↦ congrArg y (indexEquiv1D.apply_symm_apply m)
  measurable_toFun := Measurable.of_eval fun m ↦ measurable_pi_apply (indexEquiv1D.symm m)
  measurable_invFun := Measurable.of_eval fun v ↦ measurable_pi_apply (indexEquiv1D v)

private lemma configEquiv1D_preimage_cylinder {A : Type*} [MeasurableSpace A] (n : ℕ)
    (x : (Fin 1 → ℤ) → A) :
    configEquiv1D A ⁻¹' PiNat.cylinder (configEquiv1D A x) (2 * n + 1) = symCylinder1D n x := by
  ext y
  rw [Set.mem_preimage, PiNat.mem_cylinder_iff, mem_symCylinder1D_iff]
  constructor
  · intro h i hlo hhi
    have hlt : Dynamics.intNatEquiv i < 2 * n + 1 :=
      (intNatEquiv_lt_two_mul_add_one i n).mpr ⟨hlo, hhi⟩
    simpa [configEquiv1D, indexEquiv1D_symm_eq] using h (Dynamics.intNatEquiv i) hlt
  · intro h m hm
    have hbd := (intNatEquiv_symm_bounds m n).mp hm
    simpa [configEquiv1D, indexEquiv1D_symm_eq] using h (Dynamics.intNatEquiv.symm m) hbd.1 hbd.2

/-- Lebesgue density along symmetric 1D cylinders: for any finite measure `μ` on `(Fin 1 → ℤ) → A`
over a finite alphabet with measurable singletons and any measurable set `S`, the cylinder density
ratio `μ.real (symCylinder1D n x ∩ S) / μ.real (symCylinder1D n x)` converges to `1` for `μ`-almost
every `x ∈ S`. -/
theorem ae_tendsto_symCylinder1D_density_of_mem {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure ((Fin 1 → ℤ) → A)) [IsFiniteMeasure μ]
    {S : Set ((Fin 1 → ℤ) → A)} (hS : MeasurableSet S) :
    ∀ᵐ x ∂μ, x ∈ S →
      Tendsto (fun n : ℕ ↦ μ.real (symCylinder1D n x ∩ S) / μ.real (symCylinder1D n x))
        atTop (𝓝 1) := by
  let _ : DiscreteMeasurableSpace A := ⟨fun s ↦ s.toFinite.measurableSet⟩
  let Φ : ((Fin 1 → ℤ) → A) ≃ᵐ (ℕ → A) := configEquiv1D A
  let ν : Measure (ℕ → A) := μ.map Φ
  let T : Set (ℕ → A) := Φ.symm ⁻¹' S
  let νT : Measure (ℕ → A) := ν.restrict T
  have hT : MeasurableSet T := Φ.symm.measurable hS
  have hmap_restrict : (μ.restrict S).map Φ = νT := by
    ext B hB
    rw [Measure.map_apply Φ.measurable hB, Measure.restrict_apply (Φ.measurable hB),
      Measure.restrict_apply hB, Measure.map_apply Φ.measurable (hB.inter hT)]
    congr 1
    ext x
    simp [T]
  have hmp : MeasurePreserving Φ (μ.restrict S) νT := ⟨Φ.measurable, hmap_restrict⟩
  have h_ac : νT ≪ ν := Measure.restrict_le_self.absolutelyContinuous
  have hdiff := MeasureTheory.ae_tendsto_cylinderDensityRatio_rnDeriv_of_ac νT ν h_ac
  have hrn : νT.rnDeriv ν =ᵐ[νT] T.indicator 1 :=
    h_ac.ae_le (Measure.rnDeriv_restrict_self ν hT)
  have hlim_νT : ∀ᵐ y ∂νT, Tendsto (fun m : ℕ ↦ cylinderDensityRatio νT ν m y) atTop (𝓝 1) := by
    filter_upwards [hdiff, hrn, ae_restrict_mem hT] with y hy_lim hy_rn hyT
    have hy1 : (νT.rnDeriv ν y).toReal = 1 := by
      rw [hy_rn, Set.indicator_of_mem hyT, Pi.one_apply, ENNReal.toReal_one]
    rwa [hy1] at hy_lim
  have hsubseq : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun n hn ↦ by omega⟩
  have hlim_sub : ∀ᵐ y ∂νT,
      Tendsto (fun n : ℕ ↦ cylinderDensityRatio νT ν (2 * n + 1) y) atTop (𝓝 1) := by
    filter_upwards [hlim_νT] with y hy
    exact hy.comp hsubseq
  have hlim_pull : ∀ᵐ x ∂(μ.restrict S),
      Tendsto (fun n : ℕ ↦ cylinderDensityRatio νT ν (2 * n + 1) (Φ x)) atTop (𝓝 1) :=
    hmp.quasiMeasurePreserving.ae hlim_sub
  rw [ae_restrict_iff' hS] at hlim_pull
  filter_upwards [hlim_pull] with x hx hxS
  refine (hx hxS).congr fun n ↦ ?_
  have hcyl_meas : MeasurableSet (PiNat.cylinder (Φ x) (2 * n + 1)) := by
    rw [← PiNat.wordCylinder_reverse_res]
    exact PiNat.measurableSet_wordCylinder _
  have hnum : νT (PiNat.cylinder (Φ x) (2 * n + 1)) = μ (symCylinder1D n x ∩ S) := by
    rw [← hmap_restrict, Measure.map_apply Φ.measurable hcyl_meas,
      Measure.restrict_apply (Φ.measurable hcyl_meas), configEquiv1D_preimage_cylinder]
  have hden : ν (PiNat.cylinder (Φ x) (2 * n + 1)) = μ (symCylinder1D n x) := by
    rw [Measure.map_apply Φ.measurable hcyl_meas, configEquiv1D_preimage_cylinder]
  simp only [cylinderDensityRatio_apply, measureReal_def, hnum, hden]

private lemma wall_subset_bernoulliEqClass {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {r m₀ m a b : ℕ} {f : (symBox 1 r → A) → A} (hrm : r ≤ m) (hNa : m₀ + m + 1 ≤ a)
    (hNb : m₀ + m + 1 ≤ b) {x₀ : (Fin 1 → ℤ) → A}
    {u : Finset.Icc (-(a : ℤ) + (m : ℤ) + 1) ((b : ℤ) - (m : ℤ) - 1) → A}
    {x y : (Fin 1 → ℤ) → A}
    (hxL : SymbolicDynamics.FullShift.shift (fun _ : Fin 1 ↦ -(a : ℤ)) x ∈
      bernoulliEqClass (caOfLocalRule r f) (-(m : ℤ)) m x₀)
    (hxR : SymbolicDynamics.FullShift.shift (fun _ : Fin 1 ↦ (b : ℤ)) x ∈
      bernoulliEqClass (caOfLocalRule r f) (-(m : ℤ)) m x₀)
    (hxI : ∀ i : Finset.Icc (-(a : ℤ) + (m : ℤ) + 1) ((b : ℤ) - (m : ℤ) - 1),
      x (fun _ ↦ i.1) = u i)
    (hyL : SymbolicDynamics.FullShift.shift (fun _ : Fin 1 ↦ -(a : ℤ)) y ∈
      bernoulliEqClass (caOfLocalRule r f) (-(m : ℤ)) m x₀)
    (hyR : SymbolicDynamics.FullShift.shift (fun _ : Fin 1 ↦ (b : ℤ)) y ∈
      bernoulliEqClass (caOfLocalRule r f) (-(m : ℤ)) m x₀)
    (hyI : ∀ i : Finset.Icc (-(a : ℤ) + (m : ℤ) + 1) ((b : ℤ) - (m : ℤ) - 1),
      y (fun _ ↦ i.1) = u i) :
    y ∈ bernoulliEqClass (caOfLocalRule r f) (-(m₀ : ℤ)) m₀ x := by
  let F := caOfLocalRule r f
  have hF : IsCellularAutomaton F := isCellularAutomaton_caOfLocalRule r f
  let I : Set (Fin 1 → ℤ) := {v | -(a : ℤ) + (m : ℤ) < v 0 ∧ v 0 < (b : ℤ) - (m : ℤ)}
  let W : Set (Fin 1 → ℤ) :=
    {v | (-(a : ℤ) - (m : ℤ) ≤ v 0 ∧ v 0 ≤ -(a : ℤ) + (m : ℤ)) ∨
      ((b : ℤ) - (m : ℤ) ≤ v 0 ∧ v 0 ≤ (b : ℤ) + (m : ℤ))}
  have hstep : ∀ v ∈ I, ∀ w ∈ symBox 1 r, v + w ∈ I ∪ W := by
    intro v hv w hw
    have hw0 : (w 0).natAbs ≤ r := (latticeNorm_le_iff.mp (mem_symBox_iff.mp hw)) 0
    have hv0 : -(a : ℤ) + (m : ℤ) < v 0 ∧ v 0 < (b : ℤ) - (m : ℤ) := hv
    have hsum_lo : -(a : ℤ) - (m : ℤ) ≤ (v + w) 0 := by simp only [Pi.add_apply]; omega
    have hsum_hi : (v + w) 0 ≤ (b : ℤ) + (m : ℤ) := by simp only [Pi.add_apply]; omega
    by_cases hL : (v + w) 0 ≤ -(a : ℤ) + (m : ℤ)
    · exact Or.inr (Or.inl ⟨hsum_lo, hL⟩)
    · by_cases hR : (b : ℤ) - (m : ℤ) ≤ (v + w) 0
      · exact Or.inr (Or.inr ⟨hR, hsum_hi⟩)
      · exact Or.inl ⟨lt_of_not_ge hL, lt_of_not_ge hR⟩
  have hI : ∀ v ∈ I, y v = x v := by
    intro v hv
    have hmem : v 0 ∈ Finset.Icc (-(a : ℤ) + (m : ℤ) + 1) ((b : ℤ) - (m : ℤ) - 1) := by
      rw [Finset.mem_Icc]
      have hv0 : -(a : ℤ) + (m : ℤ) < v 0 ∧ v 0 < (b : ℤ) - (m : ℤ) := hv
      omega
    have hveq : v = fun _ ↦ v 0 := funext fun s ↦ by fin_cases s; rfl
    rw [hveq, hyI ⟨v 0, hmem⟩, hxI ⟨v 0, hmem⟩]
  have hW : ∀ n : ℕ, ∀ w ∈ W, F^[n] y w = F^[n] x w := by
    have hwall (t : ℤ)
        (hxT : SymbolicDynamics.FullShift.shift (fun _ : Fin 1 ↦ t) x ∈
          bernoulliEqClass F (-(m : ℤ)) m x₀)
        (hyT : SymbolicDynamics.FullShift.shift (fun _ : Fin 1 ↦ t) y ∈
          bernoulliEqClass F (-(m : ℤ)) m x₀)
        (n : ℕ) (w : Fin 1 → ℤ) (hlo : t - (m : ℤ) ≤ w 0) (hhi : w 0 ≤ t + (m : ℤ)) :
        F^[n] y w = F^[n] x w := by
      let j : ℤ := w 0 - t
      have hw_add : w = (fun _ : Fin 1 ↦ t) + (fun _ : Fin 1 ↦ j) := by
        ext s; fin_cases s; simp [j]
      have hy0 := mem_bernoulliEqClass_iff.mp hyT n j (by omega) (by omega)
      have hx0 := mem_bernoulliEqClass_iff.mp hxT n j (by omega) (by omega)
      rw [hF.shift_iterate, SymbolicDynamics.FullShift.shift_apply, ← hw_add] at hy0 hx0
      exact hy0.trans hx0.symm
    intro n w hw
    rcases hw with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · exact hwall (-(a : ℤ)) hxL hyL n w hlo hhi
    · exact hwall (b : ℤ) hxR hyR n w hlo hhi
  rw [mem_bernoulliEqClass_iff]
  intro n i hlo hhi
  have hiI : (fun _ : Fin 1 ↦ i) ∈ I := by
    change -(a : ℤ) + (m : ℤ) < i ∧ i < (b : ℤ) - (m : ℤ)
    omega
  exact caOfLocalRule_iterate_eq_of_wall hstep hI hW n hiI

private lemma ae_exists_iterate_mem_of_ergodic {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {E : Set X} (hE : MeasurableSet E) (hE_pos : 0 < μ E) (N : ℕ) :
    ∀ᵐ x ∂μ, ∃ k : ℕ, N ≤ k ∧ T^[k] x ∈ E := by
  have hmeas : MeasurableSet (⋃ k : ℕ, ⋃ (_ : N ≤ k), T^[k] ⁻¹' E) :=
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ (hT.measurable.iterate k) hE
  have hcompl : μ (⋃ k : ℕ, ⋃ (_ : N ≤ k), T^[k] ⁻¹' E)ᶜ = 0 :=
    (prob_compl_eq_zero_iff hmeas).mpr (ae_eventually_shift_mem_of_measure_pos hT hE hE_pos N)
  filter_upwards [mem_ae_iff.mpr hcompl] with x hx
  simpa only [Set.mem_iUnion, Set.mem_preimage, exists_prop] using hx

/-- **Gilman's dichotomy (almost-everywhere form)**: if a 1D cellular automaton `F` is not almost
expansive with respect to `uniformBernoulliMeasure 1 A`, then `μ`-almost every configuration is a
`μ`-equicontinuous point of `F`. -/
theorem ae_isMuEquicontinuousPt_of_not_isAlmostExpansive {A : Type*} [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hnot : ¬ IsAlmostExpansive F (uniformBernoulliMeasure 1 A)) :
    ∀ᵐ x ∂(uniformBernoulliMeasure 1 A),
      IsMuEquicontinuousPt F (uniformBernoulliMeasure 1 A) x := by
  let _ := instIsProbabilityMeasureUniformBernoulli 1 A
  let μ := uniformBernoulliMeasure 1 A
  obtain ⟨r, f, rfl⟩ := (isCellularAutomaton_iff_exists_caOfLocalRule F).mp hF
  simp_rw [isMuEquicontinuousPt_def, ae_all_iff]
  intro m₀ hm₀
  let m : ℕ := max r m₀
  have hm_pos : 0 < m := lt_of_lt_of_le hm₀ (le_max_right r m₀)
  have hrm : r ≤ m := le_max_left r m₀
  have hx₀_ex : ∃ x₀, 0 < μ (bernoulliEqClass (caOfLocalRule r f) (-(m : ℤ)) m x₀) := by
    by_contra! hall
    exact hnot ⟨m, hm_pos, fun x ↦ le_antisymm (hall x) bot_le⟩
  obtain ⟨x₀, hx₀_pos⟩ := hx₀_ex
  let E : Set ((Fin 1 → ℤ) → A) := bernoulliEqClass (caOfLocalRule r f) (-(m : ℤ)) m x₀
  have hE_meas : MeasurableSet E := measurableSet_bernoulliEqClass hF.1 (-(m : ℤ)) m x₀
  let vR : Fin 1 → ℤ := fun _ ↦ (1 : ℤ)
  let vL : Fin 1 → ℤ := fun _ ↦ (-1 : ℤ)
  have hvR : vR ≠ 0 := fun h ↦ by simpa [vR] using congrFun h 0
  have hvL : vL ≠ 0 := fun h ↦ by simpa [vL] using congrFun h 0
  let TR := SymbolicDynamics.FullShift.shift (A := A) vR
  let TL := SymbolicDynamics.FullShift.shift (A := A) vL
  have hTR_erg : Ergodic TR μ := ergodic_shift_uniformBernoulli hvR
  have hTL_erg : Ergodic TL μ := ergodic_shift_uniformBernoulli hvL
  let N : ℕ := m₀ + m + 1
  have hL_ae := ae_exists_iterate_mem_of_ergodic hTL_erg hE_meas hx₀_pos N
  have hR_ae := ae_exists_iterate_mem_of_ergodic hTR_erg hE_meas hx₀_pos N
  let S (a b : ℕ) (u : Finset.Icc (-(a : ℤ) + (m : ℤ) + 1) ((b : ℤ) - (m : ℤ) - 1) → A) :
      Set ((Fin 1 → ℤ) → A) :=
    (TL^[a] ⁻¹' E) ∩ (TR^[b] ⁻¹' E) ∩ {y | ∀ i, y (fun _ ↦ i.1) = u i}
  have hS_meas (a b : ℕ) (u : Finset.Icc (-(a : ℤ) + (m : ℤ) + 1) ((b : ℤ) - (m : ℤ) - 1) → A) :
      MeasurableSet (S a b u) := by
    have hpat : MeasurableSet {y : (Fin 1 → ℤ) → A | ∀ i, y (fun _ ↦ i.1) = u i} := by
      have heq : {y : (Fin 1 → ℤ) → A | ∀ i, y (fun _ ↦ i.1) = u i} =
          ⋂ i : Finset.Icc (-(a : ℤ) + (m : ℤ) + 1) ((b : ℤ) - (m : ℤ) - 1),
            (fun y : (Fin 1 → ℤ) → A ↦ y (fun _ ↦ i.1)) ⁻¹' {u i} := by
        ext y
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply _) (measurableSet_singleton _)
    exact (((hTL_erg.measurable.iterate a) hE_meas).inter
      ((hTR_erg.measurable.iterate b) hE_meas)).inter hpat
  have hTL_eq (a : ℕ) :
      TL^[a] = SymbolicDynamics.FullShift.shift (A := A) (fun _ : Fin 1 ↦ -(a : ℤ)) := by
    rw [shift_iterate]; congr 1; ext s; simp [vL]
  have hTR_eq (b : ℕ) :
      TR^[b] = SymbolicDynamics.FullShift.shift (A := A) (fun _ : Fin 1 ↦ (b : ℤ)) := by
    rw [shift_iterate]; congr 1; ext s; simp [vR]
  have hS_ae : ∀ᵐ x ∂μ, ∀ (a b : ℕ), N ≤ a → N ≤ b →
      ∀ u : Finset.Icc (-(a : ℤ) + (m : ℤ) + 1) ((b : ℤ) - (m : ℤ) - 1) → A,
        x ∈ S a b u →
          Tendsto (fun n : ℕ ↦
              μ.real (symCylinder1D n x ∩ S a b u) / μ.real (symCylinder1D n x))
            atTop (𝓝 1) := by
    simp_rw [ae_all_iff]
    exact fun a b _ _ u ↦ ae_tendsto_symCylinder1D_density_of_mem μ (hS_meas a b u)
  filter_upwards [hL_ae, hR_ae, hS_ae] with x ⟨a, ha, hxL⟩ ⟨b, hb, hxR⟩ hxS
  let u : Finset.Icc (-(a : ℤ) + (m : ℤ) + 1) ((b : ℤ) - (m : ℤ) - 1) → A :=
    fun i ↦ x (fun _ ↦ i.1)
  have hsub : S a b u ⊆ bernoulliEqClass (caOfLocalRule r f) (-(m₀ : ℤ)) m₀ x := by
    intro y hy
    exact wall_subset_bernoulliEqClass hrm ha hb (by simpa only [hTL_eq] using hxL)
      (by simpa only [hTR_eq] using hxR) (fun _ ↦ rfl)
      (by simpa only [hTL_eq, Set.mem_preimage] using hy.1.1)
      (by simpa only [hTR_eq, Set.mem_preimage] using hy.1.2) hy.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hxS a b ha hb u ⟨⟨hxL, hxR⟩, fun _ ↦ rfl⟩)
    tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
  · exact div_le_div_of_nonneg_right
      (measureReal_mono (Set.inter_subset_inter_right _ hsub))
      (uniformBernoulliMeasure_real_symCylinder1D_pos n x).le
  · exact (div_le_one (uniformBernoulliMeasure_real_symCylinder1D_pos n x)).mpr
      (measureReal_mono Set.inter_subset_left)

/-- **Gilman's dichotomy (existential form)**: if a 1D cellular automaton `F` is not almost
expansive with respect to `uniformBernoulliMeasure 1 A`, then `F` admits a `μ`-equicontinuous
point. -/
theorem exists_isMuEquicontinuousPt_of_not_isAlmostExpansive {A : Type*} [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hnot : ¬ IsAlmostExpansive F (uniformBernoulliMeasure 1 A)) :
    ∃ x, IsMuEquicontinuousPt F (uniformBernoulliMeasure 1 A) x := by
  let _ := instIsProbabilityMeasureUniformBernoulli 1 A
  exact (ae_isMuEquicontinuousPt_of_not_isAlmostExpansive hF hnot).exists

end GilmanDichotomy

section GilmanPartition

/-- Mutual disjointness of Gilman's three classes `.classA`, `.classB`, and `.classC` under
`uniformBernoulliMeasure 1 A`. -/
theorem gilmanClass_pairwise_disjoint {A : Type*} [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)) {c₁ c₂ : GilmanClass} (hne : c₁ ≠ c₂) :
    ¬ (InGilmanClass F (uniformBernoulliMeasure 1 A) c₁ ∧
        InGilmanClass F (uniformBernoulliMeasure 1 A) c₂) := by
  rintro ⟨h₁, h₂⟩
  cases c₁ <;> cases c₂
  · exact hne rfl
  · exact (inGilmanClass_classA_iff.mp h₁).ne_empty (inGilmanClass_classB_iff.mp h₂).1
  · exact not_isAlmostExpansive_of_equicontinuityPts_nonempty h₁ h₂
  · exact (inGilmanClass_classA_iff.mp h₂).ne_empty (inGilmanClass_classB_iff.mp h₁).1
  · exact hne rfl
  · exact not_isAlmostExpansive_of_exists_isMuEquicontinuousPt h₁.2 h₂
  · exact not_isAlmostExpansive_of_equicontinuityPts_nonempty h₂ h₁
  · exact not_isAlmostExpansive_of_exists_isMuEquicontinuousPt h₂.2 h₁
  · exact hne rfl

/-- Exhaustiveness of Gilman's three classes for every 1D cellular automaton over a finite nonempty
discrete alphabet with respect to `uniformBernoulliMeasure 1 A`. -/
theorem gilmanClass_exhaustive {A : Type*} [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} (hF : IsCellularAutomaton F) :
    InGilmanClass F (uniformBernoulliMeasure 1 A) .classA ∨
      InGilmanClass F (uniformBernoulliMeasure 1 A) .classB ∨
      InGilmanClass F (uniformBernoulliMeasure 1 A) .classC := by
  by_cases hA : (equicontinuityPts F).Nonempty
  · exact Or.inl hA
  · by_cases hC : IsAlmostExpansive F (uniformBernoulliMeasure 1 A)
    · exact Or.inr (Or.inr hC)
    · exact Or.inr (Or.inl ⟨Set.not_nonempty_iff_eq_empty.mp hA,
        exists_isMuEquicontinuousPt_of_not_isAlmostExpansive hF hC⟩)

/-- Gilman's classification: every 1D cellular automaton over a finite nonempty discrete alphabet
belongs to a unique Gilman class with respect to `uniformBernoulliMeasure 1 A`. -/
theorem gilman_classification_existsUnique {A : Type*} [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} (hF : IsCellularAutomaton F) :
    ∃! c : GilmanClass, InGilmanClass F (uniformBernoulliMeasure 1 A) c := by
  have huniq : ∀ c₁ c₂ : GilmanClass,
      InGilmanClass F (uniformBernoulliMeasure 1 A) c₁ →
      InGilmanClass F (uniformBernoulliMeasure 1 A) c₂ → c₁ = c₂ := by
    intro c₁ c₂ h₁ h₂
    by_contra hne
    exact gilmanClass_pairwise_disjoint F hne ⟨h₁, h₂⟩
  rcases gilmanClass_exhaustive hF with hA | hB | hC
  · exact ⟨.classA, hA, fun c hc ↦ huniq c .classA hc hA⟩
  · exact ⟨.classB, hB, fun c hc ↦ huniq c .classB hc hB⟩
  · exact ⟨.classC, hC, fun c hc ↦ huniq c .classC hc hC⟩

/-- Non-vacuity witness for `.classA`: the identity cellular automaton on `(Fin 1 → ℤ) → A`
belongs to Gilman's class `𝒜`. -/
theorem inGilmanClass_id_classA (A : Type*) [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] :
    IsCellularAutomaton (id : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)) ∧
      InGilmanClass (id : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A))
        (uniformBernoulliMeasure 1 A) .classA := by
  refine ⟨⟨continuous_id, fun _ _ ↦ rfl⟩, ?_⟩
  rw [inGilmanClass_classA_iff]
  refine ⟨fun _ ↦ Classical.arbitrary A, ?_⟩
  rw [mem_equicontinuityPts_iff]
  intro ε hε
  refine ⟨ε, hε, fun y hy n ↦ ?_⟩
  simpa only [Function.iterate_id, id_eq] using hy

/-- Non-vacuity witness for `.classC`: over any nontrivial finite discrete alphabet, the unit shift
`SymbolicDynamics.FullShift.shift (fun _ ↦ 1)` is a cellular automaton in Gilman's class `𝒞`. -/
theorem inGilmanClass_shift_classC (A : Type*) [Finite A] [Nontrivial A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A] :
    IsCellularAutomaton
        (SymbolicDynamics.FullShift.shift (A := A) (fun _ : Fin 1 ↦ (1 : ℤ))) ∧
      InGilmanClass
        (SymbolicDynamics.FullShift.shift (A := A) (fun _ : Fin 1 ↦ (1 : ℤ)))
        (uniformBernoulliMeasure 1 A) .classC := by
  classical
  let _ := Fintype.ofFinite A
  let T := SymbolicDynamics.FullShift.shift (A := A) (fun _ : Fin 1 ↦ (1 : ℤ))
  refine ⟨⟨SymbolicDynamics.FullShift.continuous_shift _, fun i x ↦ ?_⟩, ?_⟩
  · ext j
    simp only [SymbolicDynamics.FullShift.shift_apply]
    congr 1
    abel
  · rw [inGilmanClass_classC_iff, isAlmostExpansive_def]
    refine ⟨1, Nat.one_pos, fun x ↦ ?_⟩
    have hle (N : ℕ) :
        uniformBernoulliMeasure 1 A (bernoulliEqClass T (-1) 1 x) ≤
          (Fintype.card A : ℝ≥0∞)⁻¹ ^ N := by
      let U : Finset (Fin 1 → ℤ) :=
        (Finset.range N).image fun k : ℕ ↦ (fun _ : Fin 1 ↦ (k : ℤ))
      have hU_card : U.card = N := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range N
        · intro k₁ k₂ hk
          have h0 := congrFun hk 0
          exact Int.ofNat.inj h0
      have hsub : bernoulliEqClass T (-1) 1 x ⊆ SymbolicDynamics.FullShift.cylinder U x := by
        intro y hy
        rw [SymbolicDynamics.FullShift.mem_cylinder]
        intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨k, _, rfl⟩ := hv
        have hk := mem_bernoulliEqClass_iff.mp hy k 0 (by omega) (by omega)
        have hTk : T^[k] = SymbolicDynamics.FullShift.shift (A := A) (fun _ : Fin 1 ↦ (k : ℤ)) := by
          rw [shift_iterate]
          congr 1
          ext s
          simp
        have hadd : (fun _ : Fin 1 ↦ (k : ℤ)) + (fun _ : Fin 1 ↦ (0 : ℤ)) =
            fun _ : Fin 1 ↦ (k : ℤ) := by ext; simp
        rw [hTk, SymbolicDynamics.FullShift.shift_apply, SymbolicDynamics.FullShift.shift_apply,
          hadd] at hk
        exact hk
      calc
        uniformBernoulliMeasure 1 A (bernoulliEqClass T (-1) 1 x)
            ≤ uniformBernoulliMeasure 1 A (SymbolicDynamics.FullShift.cylinder U x) :=
              measure_mono hsub
        _ = (Fintype.card A : ℝ≥0∞)⁻¹ ^ N := by
              rw [uniformBernoulliMeasure_cylinder, hU_card]
    have hlt1 : (Fintype.card A : ℝ≥0∞)⁻¹ < 1 := by
      rw [ENNReal.inv_lt_one]
      exact Nat.one_lt_cast.mpr Fintype.one_lt_card
    have htend : Tendsto (fun N : ℕ ↦ (Fintype.card A : ℝ≥0∞)⁻¹ ^ N) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
    exact le_antisymm (ge_of_tendsto' htend hle) bot_le

end GilmanPartition

end Papers.arxiv_2509_00933
