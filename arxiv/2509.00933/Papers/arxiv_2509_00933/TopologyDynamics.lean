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

public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Perfect
public import Papers.arxiv_2509_00933.Defs

/-!
# Topological Space Properties, Curtis–Hedlund–Lyndon Bridge, and Spatial Periodicity

This module establishes the foundational topological and dynamical results of Section 2 of
`arXiv:2509.00933`:

* Compactness, total disconnectedness, Baire property, and perfectness of the $D$-dimensional
  configuration space `(Fin d → ℤ) → A`.
* The Curtis–Hedlund–Lyndon characterization `IsCellularAutomaton F ↔ ∃ r f, F = caOfLocalRule r f`
  via `PaperLib.Dynamics.SymbolicDynamics.SlidingBlock`, together with cone-of-dependence wall
  and translate-blocking lemmas.
* Density and eventual temporal periodicity of spatially periodic configurations, and eventual
  periodicity of central traces at equicontinuity points.

## Main declarations

* `Papers.arxiv_2509_00933.compactSpace_config`,
  `Papers.arxiv_2509_00933.totallyDisconnectedSpace_config`,
  `Papers.arxiv_2509_00933.baireSpace_config`,
  `Papers.arxiv_2509_00933.perfectSpace_config`.
* `Papers.arxiv_2509_00933.isCellularAutomaton_iff_exists_caOfLocalRule`,
  `Papers.arxiv_2509_00933.caOfLocalRule_iterate_eq_of_wall`.
* `Papers.arxiv_2509_00933.dense_isSpatiallyPeriodic`,
  `Papers.arxiv_2509_00933.isEventuallyPeriodic_of_isSpatiallyPeriodic`,
  `Papers.arxiv_2509_00933.eventuallyPeriodic_trace_of_equicontinuityPt`.

## Source correspondence

Corresponds to Section 2 (`Some_spectrale_properties_of_D_dimensional_CA.tex`, `arXiv:2509.00933`).

## Formalization Notes

None in this module (the implicit assumptions `0 < d` and `Nontrivial A` for `PerfectSpace` are
stated explicitly).
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2509_00933

section SpaceTopology

variable {d : ℕ} {A : Type*}

/-- Configuration space `(Fin d → ℤ) → A` over a finite discrete alphabet is compact. -/
theorem compactSpace_config [Finite A] [TopologicalSpace A] :
    CompactSpace ((Fin d → ℤ) → A) :=
  inferInstance

/-- Configuration space `(Fin d → ℤ) → A` over a discrete alphabet is totally disconnected. -/
theorem totallyDisconnectedSpace_config [TopologicalSpace A] [DiscreteTopology A] :
    TotallyDisconnectedSpace ((Fin d → ℤ) → A) :=
  inferInstance

/-- Configuration space `(Fin d → ℤ) → A` is a Baire space over a finite Hausdorff alphabet. -/
theorem baireSpace_config [Finite A] [TopologicalSpace A] [T2Space A] :
    BaireSpace ((Fin d → ℤ) → A) :=
  inferInstance

/-- When `0 < d` and `A` has at least two elements, `(Fin d → ℤ) → A` has no isolated points
(`PerfectSpace`). -/
theorem perfectSpace_config (hd : 0 < d) [Nontrivial A] [TopologicalSpace A] :
    PerfectSpace ((Fin d → ℤ) → A) := by
  rw [perfectSpace_iff_forall_not_isolated]
  intro x
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
  intro U hU
  obtain ⟨V, hVU, hVopen, hVx⟩ := mem_nhds_iff.mp hU
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hVopen x hVx
  let N : ℕ := I.sup latticeNorm + 1
  let site : Fin d → ℤ := Pi.single ⟨0, hd⟩ (N : ℤ)
  have hsite_not_mem : site ∉ I := by
    intro hmem
    have hle : latticeNorm site ≤ I.sup latticeNorm := Finset.le_sup (f := latticeNorm) hmem
    have hcoord := (latticeNorm_le_iff.mp hle) ⟨0, hd⟩
    simp only [site, Pi.single_eq_same, Int.natAbs_natCast] at hcoord
    omega
  obtain ⟨b, hb⟩ := exists_ne (x site)
  let y : (Fin d → ℤ) → A := Function.update x site b
  refine ⟨y, hVU (hpi fun i hi ↦ ?_), fun hyx ↦ hb ?_⟩
  · have hine : i ≠ site := fun heq ↦ hsite_not_mem (heq ▸ hi)
    dsimp [y]
    rw [Function.update_of_ne hine]
    exact (hu i hi).2
  · have hsite := congrFun hyx site
    simpa only [y, Function.update_self] using hsite

/-- Every `patternCylinder w i` is open when `A` is discrete. -/
theorem isOpen_patternCylinder [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {k : Fin d → ℕ} (w : rectBox k → A) (i : Fin d → ℤ) :
    IsOpen (patternCylinder w i) := by
  obtain ⟨x₀, hx₀⟩ := patternCylinder_eq_cylinder w i
  rw [hx₀]
  exact SymbolicDynamics.FullShift.isOpen_cylinder _ x₀

/-- Every `patternCylinder w i` is closed when `A` is discrete (hence T1). -/
theorem isClosed_patternCylinder [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {k : Fin d → ℕ} (w : rectBox k → A) (i : Fin d → ℤ) :
    IsClosed (patternCylinder w i) := by
  obtain ⟨x₀, hx₀⟩ := patternCylinder_eq_cylinder w i
  rw [hx₀]
  exact SymbolicDynamics.FullShift.isClosed_cylinder _ x₀

/-- `symBox`-cylinder `SymbolicDynamics.FullShift.cylinder (symBox d n) x` is clopen. -/
theorem isClopen_symBox_cylinder [TopologicalSpace A] [DiscreteTopology A]
    (n : ℕ) (x : (Fin d → ℤ) → A) :
    IsClopen (SymbolicDynamics.FullShift.cylinder (symBox d n) x) :=
  ⟨SymbolicDynamics.FullShift.isClosed_cylinder _ _,
    SymbolicDynamics.FullShift.isOpen_cylinder _ _⟩

/-- Open ball of radius `(2 : ℝ)⁻¹ ^ n` around `x` in `caMetricSpace` is the `symBox d n` cylinder.
-/
theorem ball_inv_two_pow_eq_cylinder [TopologicalSpace A] [DiscreteTopology A]
    (x : (Fin d → ℤ) → A) (n : ℕ) :
    @Metric.ball ((Fin d → ℤ) → A) (caMetricSpace d A).toPseudoMetricSpace x ((2 : ℝ)⁻¹ ^ n) =
      SymbolicDynamics.FullShift.cylinder (symBox d n) x := by
  ext y
  rw [@Metric.mem_ball _ (caMetricSpace d A).toPseudoMetricSpace, dist_eq_caDist, caDist_comm,
    caDist_lt_inv_two_pow_iff, SymbolicDynamics.FullShift.mem_cylinder]
  simp only [mem_symBox_iff, eq_comm]

/-- A pattern cylinder at shift `i` is nonempty whenever `A` is nonempty. -/
theorem patternCylinder_nonempty [Nonempty A] {k : Fin d → ℕ} (w : rectBox k → A)
    (i : Fin d → ℤ) : (patternCylinder w i).Nonempty := by
  classical
  let a₀ : A := Classical.arbitrary A
  refine ⟨fun v ↦ if hv : v - i ∈ rectBox k then w ⟨v - i, hv⟩ else a₀, fun ⟨j, hj⟩ ↦ ?_⟩
  simp [add_sub_cancel_left, hj]

end SpaceTopology

section CellularAutomatonBridge

variable {d : ℕ} {A : Type*}

/-- Every local rule `f : (symBox d r → A) → A` defines a cellular automaton when `A` is discrete.
-/
theorem isCellularAutomaton_caOfLocalRule [TopologicalSpace A] [DiscreteTopology A]
    (r : ℕ) (f : (symBox d r → A) → A) :
    IsCellularAutomaton (caOfLocalRule r f) :=
  ⟨SymbolicDynamics.FullShift.continuous_slidingBlockCode_of_discrete (symBox d r) f,
    fun i x ↦ SymbolicDynamics.FullShift.slidingBlockCode_shift (symBox d r) f i x⟩

/-- Curtis–Hedlund–Lyndon characterization for $D$-dimensional cellular automata with symmetric
radius box `symBox d r`. -/
theorem isCellularAutomaton_iff_exists_caOfLocalRule [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) :
    IsCellularAutomaton F ↔
      ∃ (r : ℕ) (f : (symBox d r → A) → A), F = caOfLocalRule r f := by
  refine ⟨fun ⟨hcont, heq⟩ ↦ ?_, fun ⟨r, f, hF⟩ ↦ hF ▸ isCellularAutomaton_caOfLocalRule r f⟩
  obtain ⟨U, fU, hFU⟩ :=
    (SymbolicDynamics.FullShift.continuous_and_shift_comm_iff_exists_slidingBlockCode F).mp
      ⟨hcont, heq⟩
  let r : ℕ := U.sup latticeNorm
  let f : (symBox d r → A) → A := fun w ↦
    fU fun u ↦ w ⟨u.1, mem_symBox_iff.mpr (Finset.le_sup (f := latticeNorm) u.2)⟩
  refine ⟨r, f, ?_⟩
  rw [hFU]
  ext x m
  rfl

/-- Iterates of a cellular automaton are cellular automata. -/
theorem isCellularAutomaton_iterate [TopologicalSpace A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F) (n : ℕ) :
    IsCellularAutomaton (F^[n]) :=
  ⟨hF.1.iterate n, fun i x ↦ Function.Commute.iterate_left (hF.2 i) n x⟩

/-- Iterates of a cellular automaton commute with all lattice shifts. -/
theorem IsCellularAutomaton.shift_iterate [TopologicalSpace A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsCellularAutomaton F)
    (n : ℕ) (i : Fin d → ℤ) (x : (Fin d → ℤ) → A) :
    F^[n] (SymbolicDynamics.FullShift.shift i x) = SymbolicDynamics.FullShift.shift i (F^[n] x) :=
  Function.Commute.iterate_left (hF.2 i) n x

private lemma shift_comm_iterate {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hcomm : ∀ (i : Fin d → ℤ) (x : (Fin d → ℤ) → A),
      F (SymbolicDynamics.FullShift.shift i x) = SymbolicDynamics.FullShift.shift i (F x))
    (n : ℕ) (i : Fin d → ℤ) (x : (Fin d → ℤ) → A) :
    F^[n] (SymbolicDynamics.FullShift.shift i x) = SymbolicDynamics.FullShift.shift i (F^[n] x) :=
  Function.Commute.iterate_left (hcomm i) n x

/-- If `F` commutes with shifts and `w` is `(k, r_b, p)`-blocking, then any translate `w` at `t`
fixes `F^[n]` on `t +ᵥ offsetBox p r_b`. -/
theorem IsBlockingPattern.eq_on_translate {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hcomm : ∀ (i : Fin d → ℤ) (x : (Fin d → ℤ) → A),
      F (SymbolicDynamics.FullShift.shift i x) = SymbolicDynamics.FullShift.shift i (F x))
    {k r_b p : Fin d → ℕ} {w : rectBox k → A} (hw : IsBlockingPattern F k r_b p w)
    (t : Fin d → ℤ) {x y : (Fin d → ℤ) → A}
    (hx : x ∈ patternCylinder w t) (hy : y ∈ patternCylinder w t)
    (n : ℕ) {j : Fin d → ℤ} (hj : j ∈ offsetBox p r_b) :
    F^[n] x (t + j) = F^[n] y (t + j) := by
  have hx0 : SymbolicDynamics.FullShift.shift t x ∈ patternCylinder w 0 := by
    intro ⟨u, hu⟩
    rw [zero_add, SymbolicDynamics.FullShift.shift_apply]
    exact hx ⟨u, hu⟩
  have hy0 : SymbolicDynamics.FullShift.shift t y ∈ patternCylinder w 0 := by
    intro ⟨u, hu⟩
    rw [zero_add, SymbolicDynamics.FullShift.shift_apply]
    exact hy ⟨u, hu⟩
  have hblk := hw.2 _ hx0 _ hy0 n j hj
  rwa [shift_comm_iterate hcomm n t x, shift_comm_iterate hcomm n t y,
    SymbolicDynamics.FullShift.shift_apply, SymbolicDynamics.FullShift.shift_apply] at hblk

/-- Specialization of `IsBlockingPattern.eq_on_translate` to a fully blocking pattern `w`. -/
theorem IsFullyBlockingPattern.eq_on_translate {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hcomm : ∀ (i : Fin d → ℤ) (x : (Fin d → ℤ) → A),
      F (SymbolicDynamics.FullShift.shift i x) = SymbolicDynamics.FullShift.shift i (F x))
    {k : Fin d → ℕ} {w : rectBox k → A} (hw : IsFullyBlockingPattern F k w)
    (t : Fin d → ℤ) {x y : (Fin d → ℤ) → A}
    (hx : x ∈ patternCylinder w t) (hy : y ∈ patternCylinder w t)
    (n : ℕ) {j : Fin d → ℤ} (hj : j ∈ rectBox k) :
    F^[n] x (t + j) = F^[n] y (t + j) := by
  have hj' : j ∈ offsetBox (0 : Fin d → ℕ) k := by
    simpa only [mem_offsetBox_iff, mem_rectBox_iff, Pi.zero_apply, Nat.cast_zero, zero_add] using hj
  exact IsBlockingPattern.eq_on_translate hcomm hw t hx hy n hj'

/-- **Cone-of-dependence wall lemma**: for `F = caOfLocalRule r f`, if `x` and `y` agree on an
interior region `I` and have identical forward orbits for all time on a protective collar `W`, and
every radius-`r` neighbor of a site in `I` lies in `I ∪ W`, then `(F^[n] x)` and `(F^[n] y)`
agree on `I` for all `n : ℕ`. -/
theorem caOfLocalRule_iterate_eq_of_wall {r : ℕ} {f : (symBox d r → A) → A}
    {I W : Set (Fin d → ℤ)} {x y : (Fin d → ℤ) → A}
    (hstep : ∀ m ∈ I, ∀ u ∈ symBox d r, m + u ∈ I ∪ W)
    (hI : ∀ m ∈ I, x m = y m)
    (hW : ∀ n : ℕ, ∀ w ∈ W, (caOfLocalRule r f)^[n] x w = (caOfLocalRule r f)^[n] y w)
    (n : ℕ) {m : Fin d → ℤ} (hm : m ∈ I) :
    (caOfLocalRule r f)^[n] x m = (caOfLocalRule r f)^[n] y m := by
  induction n generalizing m with
  | zero => exact hI m hm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', caOfLocalRule_apply,
      caOfLocalRule_apply]
    congr 1
    funext u
    rcases hstep m hm u.1 u.2 with hm' | hm'
    · exact ih hm'
    · exact hW n (m + u.1) hm'

end CellularAutomatonBridge

section SpatiallyPeriodic

variable {d : ℕ} {A : Type*}

/-- Canonical spatially periodic configuration repeating a finite box pattern `w : rectBox p → A`
with positive coordinate periods `p : Fin d → ℕ`. -/
def periodicExtend (p : Fin d → ℕ) (hp : ∀ s : Fin d, 0 < p s) (w : rectBox p → A) :
    (Fin d → ℤ) → A :=
  fun v ↦ w ⟨fun s ↦ v s % (p s : ℤ), mem_rectBox_iff.mpr fun s ↦
    ⟨Int.emod_nonneg (v s) (Int.ofNat_ne_zero.mpr (hp s).ne'),
     Int.emod_lt_of_pos (v s) (Nat.cast_pos.mpr (hp s))⟩⟩

/-- Definitional unfolding of `periodicExtend`. -/
theorem periodicExtend_def (p : Fin d → ℕ) (hp : ∀ s : Fin d, 0 < p s) (w : rectBox p → A)
    (v : Fin d → ℤ) :
    periodicExtend p hp w v =
      w ⟨fun s ↦ v s % (p s : ℤ), mem_rectBox_iff.mpr fun s ↦
        ⟨Int.emod_nonneg (v s) (Int.ofNat_ne_zero.mpr (hp s).ne'),
         Int.emod_lt_of_pos (v s) (Nat.cast_pos.mpr (hp s))⟩⟩ := rfl

/-- `periodicExtend p hp w` agrees with `w` on `rectBox p`. -/
theorem periodicExtend_eq_on_rectBox (p : Fin d → ℕ) (hp : ∀ s : Fin d, 0 < p s)
    (w : rectBox p → A) (v : rectBox p) :
    periodicExtend p hp w v.1 = w v := by
  unfold periodicExtend
  congr 1
  ext s
  have hv := mem_rectBox_iff.mp v.2 s
  exact Int.emod_eq_of_lt hv.1 hv.2

/-- `periodicExtend p hp w` is spatially periodic with period vector `p`. -/
theorem isSpatiallyPeriodic_periodicExtend (p : Fin d → ℕ) (hp : ∀ s : Fin d, 0 < p s)
    (w : rectBox p → A) : IsSpatiallyPeriodic (periodicExtend p hp w) := by
  refine ⟨p, hp, fun s ↦ funext fun v ↦ ?_⟩
  rw [SymbolicDynamics.FullShift.shift_apply, periodicExtend_def, periodicExtend_def]
  congr 1
  ext t
  by_cases hts : t = s
  · subst hts
    simp [Pi.single_eq_same, add_comm]
  · simp [Pi.single_eq_of_ne hts]

/-- The set of spatially periodic configurations is dense in `(Fin d → ℤ) → A`. -/
theorem dense_isSpatiallyPeriodic [TopologicalSpace A] :
    Dense {x : (Fin d → ℤ) → A | IsSpatiallyPeriodic x} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hU x hxU
  let N : ℕ := I.sup latticeNorm
  let p : Fin d → ℕ := fun _ ↦ 2 * N + 1
  have hp : ∀ s : Fin d, 0 < p s := fun _ ↦ by dsimp [p]; omega
  let off : Fin d → ℤ := fun _ ↦ (N : ℤ)
  let w : rectBox p → A := fun v ↦ x (v.1 - off)
  let y : (Fin d → ℤ) → A := SymbolicDynamics.FullShift.shift off (periodicExtend p hp w)
  have hy_per : IsSpatiallyPeriodic y := by
    obtain ⟨q, hq_pos, hq_eq⟩ := isSpatiallyPeriodic_periodicExtend p hp w
    refine ⟨q, hq_pos, fun s ↦ ?_⟩
    change SymbolicDynamics.FullShift.shift (Pi.single s (q s : ℤ))
        (SymbolicDynamics.FullShift.shift off (periodicExtend p hp w)) =
      SymbolicDynamics.FullShift.shift off (periodicExtend p hp w)
    rw [← SymbolicDynamics.FullShift.shift_add, add_comm,
      SymbolicDynamics.FullShift.shift_add, hq_eq s]
  refine ⟨y, ?_, hy_per⟩
  refine hpi fun i hi ↦ ?_
  have hi_le : latticeNorm i ≤ N := Finset.le_sup (f := latticeNorm) hi
  have hi_box : i + off ∈ rectBox p := by
    rw [mem_rectBox_iff]
    intro s
    have hcoord := (latticeNorm_le_iff.mp hi_le) s
    dsimp [off, p]
    omega
  have hy_eq : y i = x i := by
    dsimp [y]
    rw [add_comm off i, periodicExtend_eq_on_rectBox p hp w ⟨i + off, hi_box⟩]
    dsimp [w]
    simp only [add_sub_cancel_right]
  rw [hy_eq]
  exact (hu i hi).2

/-- Every spatially periodic configuration is eventually periodic under any shift-commuting map
over a finite alphabet `A`. -/
theorem isEventuallyPeriodic_of_isSpatiallyPeriodic [Finite A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hcomm : ∀ (i : Fin d → ℤ) (x : (Fin d → ℤ) → A),
      F (SymbolicDynamics.FullShift.shift i x) = SymbolicDynamics.FullShift.shift i (F x))
    {x : (Fin d → ℤ) → A} (hx : IsSpatiallyPeriodic x) :
    IsEventuallyPeriodic F x := by
  obtain ⟨p, hp_pos, hp_eq⟩ := hx
  let S : Set ((Fin d → ℤ) → A) :=
    {z | ∀ s : Fin d, SymbolicDynamics.FullShift.shift (Pi.single s (p s : ℤ)) z = z}
  let restr : S → (rectBox p → A) := fun z j ↦ z.1 j.1
  have hrestr_inj : Function.Injective restr := by
    intro z₁ z₂ h12
    ext v
    have hshift_mod : ∀ (z : (Fin d → ℤ) → A),
        (∀ s : Fin d, SymbolicDynamics.FullShift.shift (Pi.single s (p s : ℤ)) z = z) →
        ∀ (k : Fin d → ℤ), z k = z (fun s ↦ k s % (p s : ℤ)) := by
      intro z hz k
      have step : ∀ (t : Fin d → ℤ) (s : Fin d) (q : ℤ),
          z (t + q • Pi.single s (p s : ℤ)) = z t := by
        intro t s q
        induction q using Int.induction_on with
        | zero => simp
        | succ a ih =>
          have hadd : t + ((a : ℤ) + 1) • Pi.single s (p s : ℤ) =
              Pi.single s (p s : ℤ) + (t + (a : ℤ) • Pi.single s (p s : ℤ)) := by
            ext u; simp [add_smul]; ring
          rw [hadd]
          have hzs := congrFun (hz s) (t + (a : ℤ) • Pi.single s (p s : ℤ))
          rw [SymbolicDynamics.FullShift.shift_apply] at hzs
          exact hzs.trans ih
        | pred a ih =>
          have hsub : Pi.single s (p s : ℤ) + (t + (-(a : ℤ) - 1) • Pi.single s (p s : ℤ)) =
              t + (-(a : ℤ)) • Pi.single s (p s : ℤ) := by
            ext u; simp [sub_smul]; ring
          have hzs := congrFun (hz s) (t + (-(a : ℤ) - 1) • Pi.single s (p s : ℤ))
          rw [SymbolicDynamics.FullShift.shift_apply, hsub] at hzs
          exact hzs.symm.trans ih
      have hdecomp : k = (fun s ↦ k s % (p s : ℤ)) +
          ∑ s : Fin d, (k s / (p s : ℤ)) • Pi.single s (p s : ℤ) := by
        ext s
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single s]
        · rw [Pi.single_eq_same, add_comm, mul_comm]
          exact (Int.mul_ediv_add_emod (k s) (p s : ℤ)).symm
        · intro t _ hts
          rw [Pi.single_eq_of_ne hts.symm, mul_zero]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      conv_lhs => rw [hdecomp]
      let base : Fin d → ℤ := fun s ↦ k s % (p s : ℤ)
      have hfold : ∀ (T : Finset (Fin d)),
          z (base + ∑ s ∈ T, (k s / (p s : ℤ)) • Pi.single s (p s : ℤ)) = z base := by
        intro T
        classical
        induction T using Finset.induction with
        | empty => simp
        | @insert s T hs ih =>
          rw [Finset.sum_insert hs, ← add_assoc, add_right_comm base]
          rw [step _ s _, ih]
      exact hfold Finset.univ
    have hv_box : (fun s ↦ v s % (p s : ℤ)) ∈ rectBox p :=
      mem_rectBox_iff.mpr fun s ↦
        ⟨Int.emod_nonneg (v s) (Int.ofNat_ne_zero.mpr (hp_pos s).ne'),
         Int.emod_lt_of_pos (v s) (Nat.cast_pos.mpr (hp_pos s))⟩
    rw [hshift_mod z₁.1 z₁.2 v, hshift_mod z₂.1 z₂.2 v]
    exact congrFun h12 ⟨fun s ↦ v s % (p s : ℤ), hv_box⟩
  have hS_fin : Finite S := Finite.of_injective restr hrestr_inj
  have hS_inv : ∀ n : ℕ, F^[n] x ∈ S := fun n s ↦ by
    rw [← shift_comm_iterate hcomm n, hp_eq s]
  let seq : ℕ → S := fun n ↦ ⟨F^[n] x, hS_inv n⟩
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  have hle_or : m < n ∨ n < m := Nat.lt_or_gt_of_ne hne
  rcases hle_or with hmn | hnm
  · refine ⟨m, n - m, Nat.sub_pos_of_lt hmn, ?_⟩
    change F^[n - m] (F^[m] x) = F^[m] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn.le]
    exact congrArg Subtype.val heq.symm
  · refine ⟨n, m - n, Nat.sub_pos_of_lt hnm, ?_⟩
    change F^[m - n] (F^[n] x) = F^[n] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hnm.le]
    exact congrArg Subtype.val heq

/-- At any equicontinuity point `x` of a shift-commuting map `F` over a finite discrete alphabet,
for every `N : ℕ`, the central trace `t ↦ (F^[t] x)|_{symBox d N}` is eventually periodic. -/
theorem eventuallyPeriodic_trace_of_equicontinuityPt [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hcomm : ∀ (i : Fin d → ℤ) (x : (Fin d → ℤ) → A),
      F (SymbolicDynamics.FullShift.shift i x) = SymbolicDynamics.FullShift.shift i (F x))
    {x : (Fin d → ℤ) → A} (hx : x ∈ equicontinuityPts F) (N : ℕ) :
    ∃ m p : ℕ, 0 < p ∧ ∀ t ≥ m, ∀ v : Fin d → ℤ,
      v ∈ symBox d N → F^[t + p] x v = F^[t] x v := by
  obtain ⟨δ, hδ, hball⟩ := mem_equicontinuityPts_iff.mp hx ((2 : ℝ)⁻¹ ^ N) (pow_pos (by norm_num) N)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hopen : IsOpen (SymbolicDynamics.FullShift.cylinder (symBox d n) x) :=
    SymbolicDynamics.FullShift.isOpen_cylinder _ _
  have hne : (SymbolicDynamics.FullShift.cylinder (symBox d n) x).Nonempty := ⟨x, fun _ _ ↦ rfl⟩
  obtain ⟨y, hy_cyl, hy_sp⟩ := dense_isSpatiallyPeriodic.inter_open_nonempty _ hopen hne
  have hxy_dist : caDist x y < δ := by
    refine lt_trans (caDist_lt_inv_two_pow_iff.mpr fun v hv ↦ ?_) hn
    exact ((SymbolicDynamics.FullShift.mem_cylinder.mp hy_cyl) v (mem_symBox_iff.mpr hv)).symm
  have hfor := hball y hxy_dist
  obtain ⟨m, p, hp_pos, hy_per⟩ := isEventuallyPeriodic_of_isSpatiallyPeriodic hcomm hy_sp
  refine ⟨m, p, hp_pos, fun t ht v hv ↦ ?_⟩
  have h1 := caDist_lt_inv_two_pow_iff.mp (hfor (t + p)) v (mem_symBox_iff.mp hv)
  have h2 := caDist_lt_inv_two_pow_iff.mp (hfor t) v (mem_symBox_iff.mp hv)
  have hy_step : F^[t + p] y = F^[t] y := by
    rw [show t + p = (t - m) + (p + m) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, hy_per.eq, ← Function.iterate_add_apply,
      show (t - m) + m = t by omega]
  rw [h1, hy_step, ← h2]

end SpatiallyPeriodic

end Papers.arxiv_2509_00933
