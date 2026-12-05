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

public import Papers.arxiv_2509_00933.BlockingTheorems
public import Papers.arxiv_2509_00933.ErgodicResults

/-!
# Blocking-Pattern Ergodic Spectral Obstructions and Counterexample Witnesses

This module formalizes the blocking-pattern ergodic spectral results of Section 3.2 (Proposition
19, lines 585--613) of `arXiv:2509.00933`, together with compiling counterexamples witnessing
statement and proof discrepancies in Section 3.2:

* Disjoint-block protective shell inclusion `blockingShellCylinder_subset_periodicTraceSet` and
  positivity `measure_periodicTraceSet_pos_of_fullyBlocking` (`0 < μ (Q_n)` for all `n` in every
  dimension `d`).
* Shift-invariance and zero--one law for `⋂ n, periodicTraceSet F n`
  (`preimage_shift_iInter_periodicTraceSet_eq`, `measure_iInter_periodicTraceSet_eq_zero_or_one`).
* Unconditional spectral obstructions for surjective cellular automata with a fully blocking
  pattern in dimension `d ≤ 1` (`not_irrational_of_fullyBlocking_dim_one`,
  `not_irrational_of_fullyBlocking_of_dim_le_one`), and general-dimension obstructions whenever
  `0 < μ (⋂ n, Q_n)` (`not_irrational_of_measure_iInter_periodicTraceSet_pos_unconditional`,
  `not_irrational_of_measure_iInter_periodicTraceSet_ne_zero`,
  `not_irrational_of_measure_iInter_periodicTraceSet_pos`).
* Compiling counterexamples on genuine surjective cellular automata witnessing discrepancies in
  Definition 13 (lines 412--413), Lemma 14 proof (lines 478--482), and Proposition 19 proof
  (lines 593--600).

## Main declarations

* `Papers.arxiv_2509_00933.blockingShellCylinder_subset_periodicTraceSet`,
  `Papers.arxiv_2509_00933.measure_blockingShellCylinder_pos`,
  `Papers.arxiv_2509_00933.measure_periodicTraceSet_pos_of_fullyBlocking`.
* `Papers.arxiv_2509_00933.preimage_shift_iInter_periodicTraceSet_eq`,
  `Papers.arxiv_2509_00933.measure_iInter_periodicTraceSet_eq_zero_or_one`,
  `Papers.arxiv_2509_00933.not_irrational_of_fullyBlocking_dim_one`,
  `Papers.arxiv_2509_00933.not_irrational_of_fullyBlocking_of_dim_le_one`,
  `Papers.arxiv_2509_00933.not_irrational_of_measure_iInter_periodicTraceSet_pos_unconditional`,
  `Papers.arxiv_2509_00933.not_irrational_of_measure_iInter_periodicTraceSet_ne_zero`,
  `Papers.arxiv_2509_00933.not_irrational_of_measure_iInter_periodicTraceSet_pos`.
* `Papers.arxiv_2509_00933.boundedPeriod_unboundedPreperiod_counterexample`,
  `Papers.arxiv_2509_00933.overlappingShell_empty_counterexample`,
  `Papers.arxiv_2509_00933.pointwiseProgression_ne_periodicTraceSet_counterexample`.

## Source correspondence

Corresponds to Section 3.2, Proposition 19 (lines 585--613), together with counterexample witnesses
for Definition 13 (lines 412--413), Lemma 14 (lines 478--482), and Proposition 19 (lines 593--600)
of `Some_spectrale_properties_of_D_dimensional_CA.tex` (`arXiv:2509.00933`).

## Implementation notes

* Definition 13 (lines 412--413): `pointwiseProgression_ne_periodicTraceSet_counterexample`
  separates single arithmetic-progression equality from eventual periodicity.
* Lemma 14 proof (lines 478--482): `boundedPeriod_unboundedPreperiod_counterexample` shows that
  bounding the eventual period by `k` does not uniformly bound the preperiod.
* Proposition 19 proof (lines 593--612): `overlappingShell_empty_counterexample` shows that the
  overlapping shell construction `τ(w, n)` can be empty (repaired via `blockingShellCylinder`), and
  line 612 concludes conditional on non-vanishing on `⋂ n, Q_n`. Proposition 19 is proved
  unconditionally for `d ≤ 1` and in arbitrary dimension `d` whenever `0 < μ (⋂ n, Q_n)`; the 5D
  witness `F5` in `Papers.arxiv_2509_00933.HighDimAutomaton` satisfies `∀ n, 0 < μ (Q_n)`
  (`measure_periodicTraceSet_pos_F5`) and has `μ_bit`-null periodic trace on the event `good5`
  (`measure_bit_periodicTraceSet_eq_zero_of_mem_good5`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_00933

private lemma borelSpace_alphabet {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A] : BorelSpace A :=
  ⟨le_antisymm (fun _ _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete _))
    (MeasurableSpace.generateFrom_le fun s _ ↦ s.toFinite.measurableSet)⟩

private lemma iterate_add_eq_of_isPeriodicPt {X : Type*} {F : X → X} {x : X} {m p : ℕ}
    (hper : Function.IsPeriodicPt F p (F^[m] x)) : ∀ t ≥ m, F^[t + p] x = F^[t] x := fun t ht ↦ by
  rw [show t + p = (t - m) + (p + m) by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, hper.eq, ← Function.iterate_add_apply,
    show (t - m) + m = t by omega]

section BlockingCollarMeasure

variable {d : ℕ} {A : Type*}

private lemma exists_isSpatiallyPeriodic_eq_on_shift_rectBox (x : (Fin d → ℤ) → A)
    (off : Fin d → ℤ) (P : ℕ) (hP : 0 < P) :
    ∃ y : (Fin d → ℤ) → A, IsSpatiallyPeriodic y ∧
      ∀ j : Fin d → ℤ, j + off ∈ rectBox (fun _ : Fin d ↦ P) → x j = y j := by
  let w : rectBox (fun _ : Fin d ↦ P) → A := fun j ↦ x (j.1 - off)
  obtain ⟨q, hq_pos, hq_eq⟩ := isSpatiallyPeriodic_periodicExtend (fun _ ↦ P) (fun _ ↦ hP) w
  refine ⟨SymbolicDynamics.FullShift.shift off (periodicExtend (fun _ ↦ P) (fun _ ↦ hP) w),
    ⟨q, hq_pos, fun s ↦ by
      rw [← SymbolicDynamics.FullShift.shift_add, add_comm, SymbolicDynamics.FullShift.shift_add,
        hq_eq s]⟩,
    fun j hj ↦ ?_⟩
  exact (by
    dsimp; rw [add_comm off j, periodicExtend_eq_on_rectBox _ _ w ⟨j + off, hj⟩]
    simp [w] : _ = x j).symm

/-- Disjoint-block protective shell inclusion: for `0 < k` and a fully blocking pattern `w` on
`rectBox (fun _ ↦ k)`, every configuration in `blockingShellCylinder k (n + 1) (max 1 r) w` lies
in `periodicTraceSet (caOfLocalRule r f) n`. -/
theorem blockingShellCylinder_subset_periodicTraceSet [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {r k : ℕ} (hk : 0 < k) {f : (symBox d r → A) → A}
    {w : rectBox (fun _ : Fin d ↦ k) → A}
    (hw : IsFullyBlockingPattern (caOfLocalRule r f) (fun _ ↦ k) w) (n : ℕ) :
    blockingShellCylinder k (n + 1) (max 1 r) w ⊆ periodicTraceSet (caOfLocalRule r f) n := by
  intro x hx
  have htk : r ≤ max 1 r * k := (le_max_right 1 r).trans (Nat.le_mul_of_pos_right _ hk)
  obtain ⟨m, p, hp, hper⟩ :=
    eventuallyPeriodic_trace_of_mem_blockingShellCylinder hk htk (Nat.succ_pos n) hw hx
  refine ⟨m, p, hp, fun s hs v hv ↦ hper s hs v fun u ↦ ?_⟩
  have hvu := (latticeNorm_le_iff.mp (mem_symBox_iff.mp hv)) u
  have hbounds : -(n : ℤ) ≤ v u ∧ v u ≤ (n : ℤ) ∧ (1 : ℤ) ≤ k := by omega
  have hsub : ((n + 1 - 1 : ℕ) : ℤ) = (n : ℤ) := by omega
  have hsucc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
  exact ⟨by nlinarith, by nlinarith⟩

/-- Every disjoint-block shell cylinder `blockingShellCylinder k M t w` with `0 < k` has strictly
positive uniform Bernoulli measure. -/
theorem measure_blockingShellCylinder_pos [Finite A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {k M t : ℕ} (hk : 0 < k) (w : rectBox (fun _ : Fin d ↦ k) → A) :
    0 < uniformBernoulliMeasure d A (blockingShellCylinder k M t w) := by
  let _ := isOpenPosMeasure_uniformBernoulliMeasure d A
  refine (isOpen_blockingShellCylinder k M t w).measure_pos _
    ⟨periodicExtend (fun _ ↦ k) (fun _ ↦ hk) w, Set.mem_iInter.mpr fun ⟨q, _⟩ ↦ ?_⟩
  split_ifs
  · intro ⟨j, hj⟩; rw [periodicExtend_def]; congr 1; ext s
    have hjs := mem_rectBox_iff.mp hj s; simp only [Pi.add_apply]
    rw [mul_comm (q s) (k : ℤ), Int.mul_add_emod_self_left, Int.emod_eq_of_lt hjs.1 hjs.2]
  · exact Set.mem_univ _

private lemma isFullyBlockingPattern_tile {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hcomm : ∀ (i : Fin d → ℤ) (x : (Fin d → ℤ) → A),
      F (SymbolicDynamics.FullShift.shift i x) = SymbolicDynamics.FullShift.shift i (F x))
    {k m : Fin d → ℕ} (hk : ∀ s, 0 < k s) {w : rectBox k → A} (hw : IsFullyBlockingPattern F k w) :
    IsFullyBlockingPattern F (fun s ↦ m s * k s)
      (fun v : rectBox (fun s ↦ m s * k s) ↦ periodicExtend k hk w v.1) := by
  rw [isFullyBlockingPattern_iff]; intro x hx y hy s j hj
  let q : Fin d → ℤ := fun a ↦ (j a / (k a : ℤ)) * (k a : ℤ)
  let u : Fin d → ℤ := fun a ↦ j a % (k a : ℤ)
  have hqu : q + u = j := funext fun a ↦ by
    simp only [Pi.add_apply, q, u, mul_comm _ (k a : ℤ)]; exact Int.mul_ediv_add_emod _ _
  have hu_box : u ∈ rectBox k := mem_rectBox_iff.mpr fun a ↦
    ⟨Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (hk a).ne'),
     Int.emod_lt_of_pos _ (Nat.cast_pos.mpr (hk a))⟩
  let W : rectBox (fun a ↦ m a * k a) → A := fun v ↦ periodicExtend k hk w v.1
  have hmem : ∀ z ∈ patternCylinder W 0, z ∈ patternCylinder w q := fun z hz ⟨u', hu'⟩ ↦ by
    have hqu'_box : q + u' ∈ rectBox (fun a ↦ m a * k a) := mem_rectBox_iff.mpr fun a ↦ by
      have hjs := mem_rectBox_iff.mp hj a; have hu's := mem_rectBox_iff.mp hu' a
      have hka : (0 : ℤ) < k a := Nat.cast_pos.mpr (hk a)
      have hq0 : 0 ≤ j a / (k a : ℤ) := Int.ediv_nonneg hjs.1 hka.le
      have hq_lt : j a / (k a : ℤ) < (m a : ℤ) :=
        (Int.ediv_lt_iff_lt_mul hka).mpr (by simpa only [Nat.cast_mul, mul_comm] using hjs.2)
      simp only [Pi.add_apply, q, Nat.cast_mul]
      exact ⟨add_nonneg (mul_nonneg hq0 hka.le) hu's.1, by nlinarith⟩
    have hzW := hz ⟨q + u', hqu'_box⟩; rw [zero_add] at hzW
    rw [hzW]; dsimp only [W]; rw [periodicExtend_def]; congr 1; ext a
    have hu's := mem_rectBox_iff.mp hu' a; simp only [Pi.add_apply, q]
    rw [mul_comm _ (k a : ℤ), Int.mul_add_emod_self_left, Int.emod_eq_of_lt hu's.1 hu's.2]
  rw [← hqu]
  exact IsFullyBlockingPattern.eq_on_translate hcomm hw q (hmem x hx) (hmem y hy) s hu_box

/-- Any cellular automaton admitting a fully blocking pattern of positive box dimensions satisfies
`0 < uniformBernoulliMeasure d A (periodicTraceSet F n)` for every `n : ℕ`. -/
theorem measure_periodicTraceSet_pos_of_fullyBlocking [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    {k : Fin d → ℕ} (hk : ∀ s : Fin d, 0 < k s) {w : rectBox k → A}
    (hw : IsFullyBlockingPattern F k w) (n : ℕ) :
    0 < uniformBernoulliMeasure d A (periodicTraceSet F n) := by
  obtain ⟨r, f, rfl⟩ := (isCellularAutomaton_iff_exists_caOfLocalRule F).mp hF
  let K : ℕ := ∏ s : Fin d, k s; have hK : 0 < K := Finset.prod_pos fun s _ ↦ hk s
  have hmk : (fun s : Fin d ↦ (K / k s) * k s) = fun _ ↦ K := funext fun s ↦
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem k (Finset.mem_univ s))
  exact lt_of_lt_of_le (measure_blockingShellCylinder_pos hK _) (measure_mono
    (blockingShellCylinder_subset_periodicTraceSet hK
      (hmk ▸ isFullyBlockingPattern_tile hF.2 hk (m := fun s ↦ K / k s) hw) n))

private lemma shift_iterate_apply (v : Fin d → ℤ) (n : ℕ) (x : (Fin d → ℤ) → A) :
    (SymbolicDynamics.FullShift.shift v)^[n] x =
      SymbolicDynamics.FullShift.shift (fun s ↦ (n : ℤ) * v s) x := by
  induction n with
  | zero => ext _; simp [SymbolicDynamics.FullShift.shift_apply,
      show (fun _ : Fin d ↦ (0 : ℤ)) = 0 from rfl]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← SymbolicDynamics.FullShift.shift_add]
    congr 1; ext _; simp only [Pi.add_apply]; push_cast; ring

private lemma mem_iInter_periodicTraceSet_shift [TopologicalSpace A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hF : IsCellularAutomaton F) (v : Fin d → ℤ) {x : (Fin d → ℤ) → A}
    (hx : x ∈ ⋂ n : ℕ, periodicTraceSet F n) :
    SymbolicDynamics.FullShift.shift v x ∈ ⋂ n : ℕ, periodicTraceSet F n := by
  refine Set.mem_iInter.mpr fun n ↦ ?_
  obtain ⟨m, p, hp, hper⟩ := mem_periodicTraceSet_iff.mp (Set.mem_iInter.mp hx (n + latticeNorm v))
  refine ⟨m, p, hp, fun t ht u hu ↦ ?_⟩
  rw [hF.shift_iterate, hF.shift_iterate, SymbolicDynamics.FullShift.shift_apply,
    SymbolicDynamics.FullShift.shift_apply]
  exact hper t ht (v + u) (mem_symBox_iff.mpr <| (latticeNorm_add_le v u).trans
    (by rw [add_comm]; exact Nat.add_le_add_right (mem_symBox_iff.mp hu) _))

/-- The intersection `⋂ n, periodicTraceSet F n` is invariant under every lattice shift. -/
theorem preimage_shift_iInter_periodicTraceSet_eq [TopologicalSpace A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F) (v : Fin d → ℤ) :
    SymbolicDynamics.FullShift.shift v ⁻¹' (⋂ n : ℕ, periodicTraceSet F n) =
      ⋂ n : ℕ, periodicTraceSet F n := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_iInter_periodicTraceSet_shift hF v hx⟩
  have hneg := mem_iInter_periodicTraceSet_shift hF (-v) hx
  have hcancel : SymbolicDynamics.FullShift.shift (-v) (SymbolicDynamics.FullShift.shift v x) = x :=
    by ext u; simp [SymbolicDynamics.FullShift.shift_apply]
  rwa [hcancel] at hneg

end BlockingCollarMeasure

section BlockingSpectralObstructions

variable {d : ℕ} {A : Type*} [Finite A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Zero--one law for `⋂ n, periodicTraceSet F n`: in any positive dimension `0 < d`, the set of
configurations with eventually periodic traces on all central boxes has uniform Bernoulli measure
`0` or `1`. -/
theorem measure_iInter_periodicTraceSet_eq_zero_or_one
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F) (hd : 0 < d) :
    uniformBernoulliMeasure d A (⋂ n : ℕ, periodicTraceSet F n) = 0 ∨
      uniformBernoulliMeasure d A (⋂ n : ℕ, periodicTraceSet F n) = 1 := by
  let _ := instIsProbabilityMeasureUniformBernoulli d A
  let v : Fin d → ℤ := Pi.single ⟨0, hd⟩ (1 : ℤ)
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h ⟨0, hd⟩
  have hErg := ergodic_shift_uniformBernoulli (A := A) hv
  have hmeas : MeasurableSet (⋂ n : ℕ, periodicTraceSet F n) :=
    MeasurableSet.iInter fun n ↦ measurableSet_periodicTraceSet hF.1 n
  have hae : SymbolicDynamics.FullShift.shift v ⁻¹' (⋂ n : ℕ, periodicTraceSet F n) =ᵐ[
      uniformBernoulliMeasure d A] ⋂ n : ℕ, periodicTraceSet F n := by
    rw [preimage_shift_iInter_periodicTraceSet_eq hF v]
  rcases hErg.measure_self_or_compl_eq_zero hmeas.nullMeasurableSet hae with h0 | hc0
  · exact Or.inl h0
  · right
    have hsum := measure_add_measure_compl (μ := uniformBernoulliMeasure d A) hmeas
    rwa [hc0, add_zero, measure_univ] at hsum

/-- Unconditional spectral obstruction in dimension `1`: every surjective one-dimensional cellular
automaton admitting a fully blocking pattern of positive length satisfies `μ (Q_n) = 1` for every
`n : ℕ`, and hence has no irrational measurable eigenvalues. -/
theorem not_irrational_of_fullyBlocking_dim_one
    {F : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {k : Fin 1 → ℕ} (hk : ∀ s : Fin 1, 0 < k s)
    {w : rectBox k → A} (hw : IsFullyBlockingPattern F k w) {α : ℝ} {g : ((Fin 1 → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure 1 A) α g) : ¬ Irrational α := by
  let _ := Fintype.ofFinite A
  let _ : BorelSpace A := borelSpace_alphabet
  let _ := instIsProbabilityMeasureUniformBernoulli 1 A
  obtain ⟨r, f, rfl⟩ := (isCellularAutomaton_iff_exists_caOfLocalRule F).mp hF
  let t : ℕ := max 1 r; let Lvec : Fin 1 → ℕ := fun s ↦ t * k s; let L : ℕ := Lvec 0
  have hrL : r ≤ L := (le_max_right 1 r).trans (Nat.le_mul_of_pos_right t (hk 0))
  let W : rectBox Lvec → A := fun v ↦ periodicExtend k hk w v.1
  have hW_blk := isFullyBlockingPattern_tile hF.2 hk (m := fun _ ↦ t) hw
  have hE_meas : MeasurableSet (patternCylinder W 0) := (isOpen_patternCylinder W 0).measurableSet
  have hE_pos : 0 < uniformBernoulliMeasure 1 A (patternCylinder W 0) := by
    rw [uniformBernoulliMeasure_patternCylinder]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))
  have hR_erg := ergodic_shift_uniformBernoulli (d := 1) (A := A) (v := fun _ ↦ (1 : ℤ))
    (fun h ↦ by simpa using congrFun h 0)
  have hL_erg := ergodic_shift_uniformBernoulli (d := 1) (A := A) (v := fun _ ↦ (-1 : ℤ))
    (fun h ↦ by simpa using congrFun h 0)
  refine not_irrational_of_forall_measure_periodicTraceSet_eq_one hF hsurj (fun n ↦ ?_) heig
  have hae_hit (v : Fin 1 → ℤ) (hErg : Ergodic (SymbolicDynamics.FullShift.shift v)
      (uniformBernoulliMeasure 1 A)) (N : ℕ) :
      ∀ᵐ x ∂uniformBernoulliMeasure 1 A,
        ∃ m : ℕ, N ≤ m ∧ (SymbolicDynamics.FullShift.shift v)^[m] x ∈ patternCylinder W 0 := by
    have hm := MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ : N ≤ m ↦
      (hErg.measurable.iterate m) hE_meas
    have hc : uniformBernoulliMeasure 1 A (⋃ m, ⋃ _ : N ≤ m,
        (SymbolicDynamics.FullShift.shift v)^[m] ⁻¹' patternCylinder W 0)ᶜ = 0 :=
      (prob_compl_eq_zero_iff hm).mpr
        (ae_eventually_shift_mem_of_measure_pos hErg hE_meas hE_pos N)
    filter_upwards [mem_ae_iff.mpr hc] with x hx
    simpa only [Set.mem_iUnion, Set.mem_preimage, exists_prop] using hx
  have hae_Qn : ∀ᵐ x ∂uniformBernoulliMeasure 1 A, x ∈ periodicTraceSet (caOfLocalRule r f) n := by
    filter_upwards [hae_hit _ hR_erg (n + 1), hae_hit _ hL_erg (n + 1 + L)] with x
      ⟨b, hb, hjR⟩ ⟨a, ha, hjL⟩
    have hxR_cyl : x ∈ patternCylinder W (fun _ ↦ (b : ℤ)) := fun ⟨u, hu⟩ ↦ by
      rw [shift_iterate_apply] at hjR
      simpa only [zero_add, SymbolicDynamics.FullShift.shift_apply, mul_one] using hjR ⟨u, hu⟩
    have hxL_cyl : x ∈ patternCylinder W (fun _ ↦ -(a : ℤ)) := fun ⟨u, hu⟩ ↦ by
      rw [shift_iterate_apply] at hjL
      simpa only [zero_add, SymbolicDynamics.FullShift.shift_apply, mul_neg_one] using hjL ⟨u, hu⟩
    obtain ⟨y, hy_sp, hxy_rect⟩ := exists_isSpatiallyPeriodic_eq_on_shift_rectBox x
      (fun _ ↦ (a : ℤ)) (a + b + L) (by omega)
    have hxy_seg (m : Fin 1 → ℤ) (hlo : -(a : ℤ) ≤ m 0) (hhi : m 0 < (b : ℤ) + L) : x m = y m :=
      hxy_rect m (mem_rectBox_iff.mpr fun s ↦ by
        rw [Subsingleton.elim s 0]; simp only [Pi.add_apply]; omega)
    let I : Set (Fin 1 → ℤ) := {m | -(a : ℤ) + L ≤ m 0 ∧ m 0 < b}
    let Wall : Set (Fin 1 → ℤ) :=
      {m | (-(a : ℤ) ≤ m 0 ∧ m 0 < -(a : ℤ) + L) ∨ ((b : ℤ) ≤ m 0 ∧ m 0 < (b : ℤ) + L)}
    have hstep : ∀ m ∈ I, ∀ u ∈ symBox 1 r, m + u ∈ I ∪ Wall := fun m hm u hu ↦ by
      have hu0 := (latticeNorm_le_iff.mp (mem_symBox_iff.mp hu)) 0
      have hmu : (m + u) 0 = m 0 + u 0 := rfl
      by_cases h1 : m 0 + u 0 < -(a : ℤ) + L
      · exact Or.inr (Or.inl ⟨by dsimp [I] at hm; omega, hmu.symm ▸ h1⟩)
      · by_cases h2 : (b : ℤ) ≤ m 0 + u 0
        · exact Or.inr (Or.inr ⟨hmu.symm ▸ h2, by dsimp [I] at hm; omega⟩)
        · exact Or.inl ⟨by omega, by omega⟩
    have hW_side (c : ℤ) (hxc : x ∈ patternCylinder W (fun _ ↦ c))
        (hc1 : -(a : ℤ) ≤ c) (hc2 : c ≤ b) (s : ℕ) {z : Fin 1 → ℤ}
        (hz1 : c ≤ z 0) (hz2 : z 0 < c + L) :
        (caOfLocalRule r f)^[s] x z = (caOfLocalRule r f)^[s] y z := by
      have hyc : y ∈ patternCylinder W (fun _ ↦ c) := fun ⟨u, hu⟩ ↦ by
        rw [← hxc ⟨u, hu⟩]; have := mem_rectBox_iff.mp hu 0
        exact (hxy_seg _ (by simp only [Pi.add_apply]; omega)
          (by simp only [Pi.add_apply]; omega)).symm
      have hz_box : z - (fun _ : Fin 1 ↦ c) ∈ rectBox Lvec :=
        mem_rectBox_iff.mpr fun u ↦ by rw [Subsingleton.elim u 0]; simp only [Pi.sub_apply]; omega
      simpa only [add_sub_cancel] using IsFullyBlockingPattern.eq_on_translate hF.2 hW_blk
        (fun _ ↦ c) hxc hyc s hz_box
    have hW_eq : ∀ s : ℕ, ∀ z ∈ Wall, (caOfLocalRule r f)^[s] x z = (caOfLocalRule r f)^[s] y z :=
      fun s _ hz ↦ hz.elim (fun ⟨h1, h2⟩ ↦ hW_side (-(a : ℤ)) hxL_cyl le_rfl (by omega) s h1 h2)
        (fun ⟨h1, h2⟩ ↦ hW_side (b : ℤ) hxR_cyl (by omega) le_rfl s h1 h2)
    have hI_eq : ∀ m ∈ I, x m = y m := fun m hm ↦
      hxy_seg m (by dsimp [I] at hm; omega) (by dsimp [I] at hm; omega)
    obtain ⟨m₀, p, hp, hy_per⟩ := isEventuallyPeriodic_of_isSpatiallyPeriodic hF.2 hy_sp
    refine ⟨m₀, p, hp, fun s hs v hv ↦ ?_⟩
    have hvI : v ∈ I := by
      have hv0 := (latticeNorm_le_iff.mp (mem_symBox_iff.mp hv)) 0; dsimp [I]; omega
    have hwall := fun t ↦ caOfLocalRule_iterate_eq_of_wall hstep hI_eq hW_eq t hvI
    rw [hwall (s + p), iterate_add_eq_of_isPeriodicPt hy_per s hs, ← hwall s]
  have hsum := measure_add_measure_compl (μ := uniformBernoulliMeasure 1 A)
    (measurableSet_periodicTraceSet hF.1 n)
  rw [show uniformBernoulliMeasure 1 A (periodicTraceSet (caOfLocalRule r f) n)ᶜ = 0 from
    ae_iff.mp hae_Qn, add_zero, measure_univ] at hsum; exact hsum

/-- Unconditional spectral obstruction for `d ≤ 1`: every surjective cellular automaton in
dimension `d ≤ 1` admitting a fully blocking pattern of positive box dimensions has no irrational
measurable eigenvalues. -/
theorem not_irrational_of_fullyBlocking_of_dim_le_one (hd : d ≤ 1)
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {k : Fin d → ℕ} (hk : ∀ s : Fin d, 0 < k s)
    {w : rectBox k → A} (hw : IsFullyBlockingPattern F k w) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g) : ¬ Irrational α := by
  let _ := instIsProbabilityMeasureUniformBernoulli d A
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · refine not_irrational_of_forall_measure_periodicTraceSet_eq_one hF hsurj (fun n ↦ ?_) heig
    rw [periodicTraceSet_eq_univ_dim_zero hF n, measure_univ]
  · exact not_irrational_of_fullyBlocking_dim_one hF hsurj hk hw heig

/-- Unconditional spectral obstruction from `0 < μ (⋂ n, Q_n)` in arbitrary dimension `d`: by the
shift-ergodicity zero--one law, `0 < μ (⋂ n, Q_n)` implies `μ (Q_n) = 1` for all `n` and rules out
any irrational measurable eigenvalue without any non-vanishing hypothesis on `g`. -/
theorem not_irrational_of_measure_iInter_periodicTraceSet_pos_unconditional
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    (hpos : 0 < uniformBernoulliMeasure d A (⋂ n : ℕ, periodicTraceSet F n)) : ¬ Irrational α := by
  let _ := instIsProbabilityMeasureUniformBernoulli d A
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine not_irrational_of_forall_measure_periodicTraceSet_eq_one hF hsurj (fun n ↦ ?_) heig
    rw [periodicTraceSet_eq_univ_dim_zero hF n, measure_univ]
  · have h1 : uniformBernoulliMeasure d A (⋂ n : ℕ, periodicTraceSet F n) = 1 :=
      (measure_iInter_periodicTraceSet_eq_zero_or_one hF hd).resolve_left hpos.ne'
    refine not_irrational_of_forall_measure_periodicTraceSet_eq_one hF hsurj (fun n ↦ ?_) heig
    exact le_antisymm (prob_le_one (s := periodicTraceSet F n))
      (h1 ▸ measure_mono (Set.iInter_subset (periodicTraceSet F) n))

/-- Spectral obstruction when `0 < μ ((⋂ n, Q_n) ∩ {x | g x ≠ 0})`: `g` cannot correspond to an
irrational measurable eigenvalue of a surjective cellular automaton `F`. -/
theorem not_irrational_of_measure_iInter_periodicTraceSet_ne_zero
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    (hpos : 0 < uniformBernoulliMeasure d A ((⋂ n : ℕ, periodicTraceSet F n) ∩ {x | g x ≠ 0})) :
    ¬ Irrational α :=
  not_irrational_of_measure_iInter_periodicTraceSet_pos_unconditional hF hsurj heig
    (lt_of_lt_of_le hpos (measure_mono Set.inter_subset_left))

/-- Spectral obstruction when `0 < μ (⋂ n, Q_n)` and `g` is everywhere nonzero on `⋂ n, Q_n`. -/
theorem not_irrational_of_measure_iInter_periodicTraceSet_pos
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (hsurj : Function.Surjective F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsMeasurableEigenvalue F (uniformBernoulliMeasure d A) α g)
    (hpos : 0 < uniformBernoulliMeasure d A (⋂ n : ℕ, periodicTraceSet F n))
    (hne : ∀ x ∈ ⋂ n : ℕ, periodicTraceSet F n, g x ≠ 0) : ¬ Irrational α :=
  not_irrational_of_measure_iInter_periodicTraceSet_ne_zero hF hsurj heig
    (by rwa [Set.inter_eq_left.mpr fun x hx ↦ hne x hx])

end BlockingSpectralObstructions

section SourceErrataWitnesses

private lemma shift_one_surj_ca :
    let F : ((Fin 1 → ℤ) → Fin 2) → ((Fin 1 → ℤ) → Fin 2) :=
      SymbolicDynamics.FullShift.shift (fun _ : Fin 1 ↦ (1 : ℤ))
    IsCellularAutomaton F ∧ Function.Surjective F :=
  ⟨⟨continuous_pi fun i ↦ continuous_apply ((fun _ ↦ (1 : ℤ)) + i), fun i y ↦ by
      rw [← SymbolicDynamics.FullShift.shift_add, add_comm, SymbolicDynamics.FullShift.shift_add]⟩,
    fun y ↦ ⟨SymbolicDynamics.FullShift.shift (fun _ ↦ (-1 : ℤ)) y, funext fun i ↦ by
      simp only [SymbolicDynamics.FullShift.shift_apply]; congr 1; ext _; simp⟩⟩

/-- Counterexample showing bounded period does not imply uniform preperiod: for the surjective 1D
left shift `F = shift 1` over `Fin 2` and every `k ≥ 1`, the configuration
`x = Function.update 0 (fun _ ↦ k) 1` lies in `Q_0(k)` (preperiod `k + 1`, period `1`), yet for
every `p > 0` we have `F^[k + p] x 0 = 0 ≠ 1 = F^[k] x 0`. -/
theorem boundedPeriod_unboundedPreperiod_counterexample {k : ℕ} (hk : 1 ≤ k) :
    let F : ((Fin 1 → ℤ) → Fin 2) → ((Fin 1 → ℤ) → Fin 2) :=
      SymbolicDynamics.FullShift.shift (fun _ : Fin 1 ↦ (1 : ℤ))
    let x : (Fin 1 → ℤ) → Fin 2 := Function.update (fun _ ↦ 0) (fun _ ↦ (k : ℤ)) 1
    IsCellularAutomaton F ∧ Function.Surjective F ∧ x ∈ periodicTraceSetBounded F 0 k ∧
      ∀ p : ℕ, 0 < p → ¬ (∀ N : ℕ, ∀ v ∈ symBox 1 0, F^[k + N * p] x v = F^[k] x v) := by
  intro F x
  have hne {a b : ℕ} (h : a ≠ b) : (fun _ : Fin 1 ↦ (a : ℤ)) ≠ fun _ ↦ (b : ℤ) :=
    fun heq ↦ h (by have := congrFun heq 0; omega)
  refine ⟨shift_one_surj_ca.1, shift_one_surj_ca.2, ⟨k + 1, 1, le_rfl, hk, fun t ht v hv ↦ ?_⟩,
    fun p hp hall ↦ ?_⟩
  · obtain rfl : v = 0 := latticeNorm_eq_zero_iff.mp (Nat.le_zero.mp (mem_symBox_iff.mp hv))
    simp only [F, shift_iterate_apply, SymbolicDynamics.FullShift.shift_apply, mul_one, add_zero,
      x, Function.update_of_ne (hne (by omega : t + 1 ≠ k)),
      Function.update_of_ne (hne (by omega : t ≠ k))]
  · have h1 := hall 1 0 (mem_symBox_iff.mpr (by simp))
    simp only [F, shift_iterate_apply, SymbolicDynamics.FullShift.shift_apply, mul_one, add_zero,
      x, Function.update_of_ne (hne (by omega : k + 1 * p ≠ k)), Function.update_self] at h1
    exact absurd h1 (by decide)

/-- Counterexample showing an overlapping blocking shell can be empty: for the surjective radius-`1`
cellular automaton `id` over `Fin 2` and the valid non-constant fully blocking pattern `w = (0, 1)`
of width `2`, placing `w` at every `i : Fin 1 → ℤ` with `n ≤ ‖i‖ ≤ n + 1` yields the empty set for
every `n : ℕ`. -/
theorem overlappingShell_empty_counterexample (n : ℕ) :
    let F : ((Fin 1 → ℤ) → Fin 2) → ((Fin 1 → ℤ) → Fin 2) :=
      caOfLocalRule 1 fun u ↦ u ⟨0, mem_symBox_iff.mpr (by simp)⟩
    let w : rectBox (fun _ : Fin 1 ↦ 2) → Fin 2 := fun j ↦ if j.1 0 = 0 then 0 else 1
    IsCellularAutomaton F ∧ Function.Surjective F ∧ IsFullyBlockingPattern F (fun _ ↦ 2) w ∧
      {x : (Fin 1 → ℤ) → Fin 2 | ∀ i : Fin 1 → ℤ,
        n ≤ latticeNorm i → latticeNorm i ≤ n + 1 → x ∈ patternCylinder w i} = ∅ := by
  intro F w
  have hFid : F = id := by ext x m; simp [F, caOfLocalRule_apply]
  refine ⟨isCellularAutomaton_caOfLocalRule 1 _, hFid ▸ Function.surjective_id, ?_, ?_⟩
  · rw [hFid, isFullyBlockingPattern_iff]; intro x hx y hy _ j hj
    simpa only [Function.iterate_id, id_eq, zero_add] using (hx ⟨j, hj⟩).trans (hy ⟨j, hj⟩).symm
  · ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hx
    have hnorm (m : ℕ) : latticeNorm (fun _ : Fin 1 ↦ (m : ℤ)) = m :=
      le_antisymm (latticeNorm_le_iff.mpr fun _ ↦ by simp)
        (by simpa using (latticeNorm_le_iff.mp le_rfl :
          ∀ s, ((fun _ : Fin 1 ↦ (m : ℤ)) s).natAbs ≤ _) 0)
    have hA := hx (fun _ ↦ (n : ℤ)) (by rw [hnorm]) (by rw [hnorm]; exact Nat.le_succ n)
      ⟨fun _ ↦ 1, mem_rectBox_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
    have hB := hx (fun _ ↦ ((n + 1 : ℕ) : ℤ)) (by rw [hnorm]; exact Nat.le_succ n) (by rw [hnorm])
      ⟨0, mem_rectBox_iff.mpr fun _ ↦ ⟨le_rfl, by norm_num⟩⟩
    rw [show (fun _ : Fin 1 ↦ (n : ℤ)) + (fun _ ↦ 1) = (fun _ ↦ ((n + 1 : ℕ) : ℤ)) + 0 by
      ext _; simp, hB] at hA
    dsimp [w] at hA; exact absurd hA (by decide)

/-- Counterexample separating arithmetic-progression equality from eventual periodicity: for the
surjective 1D left shift `F = shift 1` over `Fin 2`, there exists a configuration `x` satisfying
`∃ m p, 0 < p ∧ ∀ i, ∀ v ∈ symBox 1 0, F^[m + i * p] x v = F^[m] x v` (with `m = 0, p = 2`) whose
central trace `t ↦ F^[t] x 0` is not eventually periodic (`x ∉ periodicTraceSet F 0`). -/
theorem pointwiseProgression_ne_periodicTraceSet_counterexample :
    let F : ((Fin 1 → ℤ) → Fin 2) → ((Fin 1 → ℤ) → Fin 2) :=
      SymbolicDynamics.FullShift.shift (fun _ : Fin 1 ↦ (1 : ℤ))
    IsCellularAutomaton F ∧ Function.Surjective F ∧ ∃ x : (Fin 1 → ℤ) → Fin 2,
      (∃ m p : ℕ, 0 < p ∧ ∀ i : ℕ, ∀ v ∈ symBox 1 0, F^[m + i * p] x v = F^[m] x v) ∧
      x ∉ periodicTraceSet F 0 := by
  classical
  intro F
  let x : (Fin 1 → ℤ) → Fin 2 := fun v ↦
    if ∃ k : ℕ, v 0 = ((2 * (k * k) + 1 : ℕ) : ℤ) then 1 else 0
  have hx_even (n : ℕ) : x (fun _ ↦ ((2 * n : ℕ) : ℤ)) = 0 := by
    dsimp [x]; split_ifs with h
    · obtain ⟨k, hk⟩ := h; omega
    · rfl
  refine ⟨shift_one_surj_ca.1, shift_one_surj_ca.2, x, ⟨0, 2, by norm_num, fun i v hv ↦ ?_⟩,
    fun ⟨m, p, hp, hper⟩ ↦ ?_⟩
  · obtain rfl : v = 0 := latticeNorm_eq_zero_iff.mp (Nat.le_zero.mp (mem_symBox_iff.mp hv))
    simp only [F, zero_add, shift_iterate_apply, SymbolicDynamics.FullShift.shift_apply, mul_one,
      add_zero]
    rw [show x (fun _ ↦ ((i * 2 : ℕ) : ℤ)) = 0 by simpa only [mul_comm 2 i] using hx_even i,
      show x (fun _ ↦ ((0 : ℕ) : ℤ)) = 0 by simpa using hx_even 0]
  · let k : ℕ := m + p + 1; let t : ℕ := 2 * (k * k) + 1
    have hstep := hper t (by have := Nat.le_mul_self k; dsimp [t, k] at *; omega)
      0 (mem_symBox_iff.mpr (by simp))
    simp only [F, shift_iterate_apply, SymbolicDynamics.FullShift.shift_apply, mul_one,
      add_zero] at hstep
    rw [show x (fun _ ↦ (t : ℤ)) = 1 by
      simp only [x, show ∃ j : ℕ, (t : ℤ) = ((2 * (j * j) + 1 : ℕ) : ℤ) from ⟨k, rfl⟩,
        ↓reduceIte]] at hstep
    dsimp [x] at hstep; split_ifs at hstep with hex
    · obtain ⟨j, hj⟩ := hex; have hjeq : t + p = 2 * (j * j) + 1 := by omega
      have hkj : k < j := by
        by_contra hle; push Not at hle; have := Nat.mul_le_mul hle hle; dsimp [t] at hjeq; omega
      have hgap := Nat.mul_le_mul hkj hkj; dsimp [t, k] at hjeq hgap; nlinarith
    · exact absurd hstep (by decide)

end SourceErrataWitnesses

end Papers.arxiv_2509_00933
