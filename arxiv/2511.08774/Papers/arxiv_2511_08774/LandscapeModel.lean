module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2511_08774.LinearTests

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Dry Areas and Landscape Evolution Model (Sections 1, 4.2, and 4.3)

Formalization in Lean with standard axioms of the dry-area extension of the characteristic
representation (Section 4.2.2, Figure `curve2.png`), the literal-text erratum
`erratum_dry_area_tildeU_empty`, and the landscape evolution PDE formulations, time-lagged
particle discretization, parameter tables (`tab_param_landscape`, `tab_param_num_landscape`),
incoming-flow property, and non-vacuity witnesses (Sections 1 and 4.3) from R. Bailo, J. Binard,
P. Degond, P. Noble, *A Particle method for stationary transport equations*.

## Main declarations

* **Dry areas & piecewise characteristic solution**:
  `Papers.arxiv_2511_08774.erratum_dry_area_tildeU_empty`,
  `Papers.arxiv_2511_08774.dryAreaUnion`, `Papers.arxiv_2511_08774.IsDryArea`,
  `Papers.arxiv_2511_08774.isOpen_dryAreaUnion`,
  `Papers.arxiv_2511_08774.isOpen_of_isDryArea`,
  `Papers.arxiv_2511_08774.charSolWithDryAreas`,
  `Papers.arxiv_2511_08774.charSolWithDryAreas_solves_transport`.
* **Landscape evolution PDE systems**:
  `Papers.arxiv_2511_08774.landscapeVel`, `Papers.arxiv_2511_08774.tiltedLandscapeVel`,
  `Papers.arxiv_2511_08774.IsLandscapeSol`,
  `Papers.arxiv_2511_08774.IsQuasiStationaryLandscapeSol`,
  `Papers.arxiv_2511_08774.IsStationaryFluidSedimentSol`,
  `Papers.arxiv_2511_08774.IsTimeLaggedLandscapeStep`.
* **Landscape parameters, incoming velocity & witnesses**:
  `Papers.arxiv_2511_08774.landscapeLx`, `Papers.arxiv_2511_08774.landscapeLy`,
  `Papers.arxiv_2511_08774.landscapeV`, `Papers.arxiv_2511_08774.landscapeM`,
  `Papers.arxiv_2511_08774.landscapeN`, `Papers.arxiv_2511_08774.landscapeRhoS`,
  `Papers.arxiv_2511_08774.landscapeCSat`, `Papers.arxiv_2511_08774.landscapeE`,
  `Papers.arxiv_2511_08774.landscapeS`, `Papers.arxiv_2511_08774.landscapeTheta`,
  `Papers.arxiv_2511_08774.landscapeH0`, `Papers.arxiv_2511_08774.landscapeC0`,
  `Papers.arxiv_2511_08774.landscapeDt`, `Papers.arxiv_2511_08774.KeParam`,
  `Papers.arxiv_2511_08774.landscape_init_velocity_eq`,
  `Papers.arxiv_2511_08774.landscape_init_velocity_hasIncomingBound`,
  `Papers.arxiv_2511_08774.landscape_flat_equilibrium_sol`,
  `Papers.arxiv_2511_08774.landscape_param_init_step_witness`.

## Source correspondence

Formalizes the dry-area definition and solution extension from Section 4.2.2, the full and
quasi-stationary landscape evolution systems `(eq_landscape_model)` and `(div-h)` from Section 1,
and the tilted stationary system `(syst_statio_method_part)`, explicit time-lagged discretization
`(syst_statio_method_part_discr_time)`, and Tables `tab_param_landscape` and
`tab_param_num_landscape` from Section 4.3 of `arXiv:2511.08774v1`.

## Formalization Notes

1. `erratum_dry_area_tildeU_empty`: Section 4.2.2 literally defines dry areas as connected
   components of $\widetilde{U}_\ell \setminus \overline{\Phi(\Omega_\ell)}$, which is empty
   because $\widetilde{U}_\ell = \Phi(\Omega_\ell) \subseteq \overline{\Phi(\Omega_\ell)}$; the
   intended set of dry points is `dryAreaUnion = U \ closure (Φ(Ω_ℓ))` (consistent with Figure
   `curve2.png`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology
open scoped ContDiff Interval Real

namespace Papers.arxiv_2511_08774

open TauCeti

/-! ### 1. Dry Areas and Piecewise Characteristic Solution (Section 4.2.2) -/

section DryAreas

/-- **Erratum counterexample for the dry-area definition in Section 4.2.2**: since
$\widetilde{U}_\ell = \Phi(\Omega_\ell)$, the literal set difference
$\widetilde{U}_\ell \setminus \overline{\Phi(\Omega_\ell)}$ is empty. -/
theorem erratum_dry_area_tildeU_empty {d : ℕ} {hd : 2 ≤ d} (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (ℓ : ℝ) :
    (charFlow hd U a '' omegaTube d ℓ) \
        closure (charFlow hd U a '' omegaTube d ℓ) = ∅ :=
  sdiff_eq_empty.mpr subset_closure

/-- Repaired union of all dry areas $D := U \setminus \overline{\Phi(\Omega_\ell)}$ in the
domain $U$ (Section 4.2.2, Figure `curve2.png`). -/
def dryAreaUnion {d : ℕ} (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (ℓ : ℝ) : Set (CoordinateSpace d) :=
  U \ closure (charFlow hd U a '' omegaTube d ℓ)

lemma dryAreaUnion_def {d : ℕ} (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (ℓ : ℝ) :
    dryAreaUnion hd U a ℓ = U \ closure (charFlow hd U a '' omegaTube d ℓ) := by
  unfold dryAreaUnion; rfl

@[simp, grind =]
lemma mem_dryAreaUnion_iff {d : ℕ} {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    {a : CoordinateSpace d → CoordinateSpace d} {ℓ : ℝ} {x : CoordinateSpace d} :
    x ∈ dryAreaUnion hd U a ℓ ↔
      x ∈ U ∧ x ∉ closure (charFlow hd U a '' omegaTube d ℓ) := by
  unfold dryAreaUnion; exact mem_sdiff _

lemma dryAreaUnion_subset {d : ℕ} (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (ℓ : ℝ) :
    dryAreaUnion hd U a ℓ ⊆ U := by
  rw [dryAreaUnion_def]; exact sdiff_subset

lemma disjoint_image_dryAreaUnion {d : ℕ} (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (ℓ : ℝ) :
    Disjoint (charFlow hd U a '' omegaTube d ℓ) (dryAreaUnion hd U a ℓ) := by
  rw [Set.disjoint_left]
  intro x hx hxD
  rw [mem_dryAreaUnion_iff] at hxD
  exact hxD.2 (subset_closure hx)

lemma isOpen_dryAreaUnion {d : ℕ} {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    (a : CoordinateSpace d → CoordinateSpace d) (ℓ : ℝ) :
    IsOpen (dryAreaUnion hd U a ℓ) := by
  rw [dryAreaUnion_def]
  exact hU.sdiff isClosed_closure

/-- A dry area is a connected component of `dryAreaUnion hd U a ℓ`. -/
def IsDryArea {d : ℕ} (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (ℓ : ℝ) (C : Set (CoordinateSpace d)) : Prop :=
  ∃ x ∈ dryAreaUnion hd U a ℓ, C = connectedComponentIn (dryAreaUnion hd U a ℓ) x

lemma isDryArea_def {d : ℕ} (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (ℓ : ℝ) (C : Set (CoordinateSpace d)) :
    IsDryArea hd U a ℓ C =
      (∃ x ∈ dryAreaUnion hd U a ℓ, C = connectedComponentIn (dryAreaUnion hd U a ℓ) x) := by
  unfold IsDryArea; rfl

@[simp, grind =]
lemma isDryArea_iff {d : ℕ} {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    {a : CoordinateSpace d → CoordinateSpace d} {ℓ : ℝ} {C : Set (CoordinateSpace d)} :
    IsDryArea hd U a ℓ C ↔
      ∃ x ∈ dryAreaUnion hd U a ℓ, C = connectedComponentIn (dryAreaUnion hd U a ℓ) x := by
  unfold IsDryArea; exact Iff.rfl

lemma subset_dryAreaUnion_of_isDryArea {d : ℕ} {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    {a : CoordinateSpace d → CoordinateSpace d} {ℓ : ℝ} {C : Set (CoordinateSpace d)}
    (hC : IsDryArea hd U a ℓ C) :
    C ⊆ dryAreaUnion hd U a ℓ := by
  obtain ⟨_, _, rfl⟩ := hC
  exact connectedComponentIn_subset _ _

lemma isOpen_of_isDryArea {d : ℕ} {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} {ℓ : ℝ} {C : Set (CoordinateSpace d)}
    (hC : IsDryArea hd U a ℓ C) :
    IsOpen C := by
  obtain ⟨_, _, rfl⟩ := hC
  exact (isOpen_dryAreaUnion hU a ℓ).connectedComponentIn

/-- Piecewise extension of the characteristic solution `charSolRep ∘ Φ⁻¹` on
$\Phi(\Omega_\ell)$ by `0` outside $\Phi(\Omega_\ell)$ (in particular on `dryAreaUnion`). -/
def charSolWithDryAreas {d : ℕ} {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    {ℓ : ℝ} (hΩ : omegaTube d ℓ ⊆ charDomain hd U a) (x : CoordinateSpace d) : ℝ :=
  let _ := Classical.dec (x ∈ charFlow hd U a '' omegaTube d ℓ)
  let Φ_eph := charPartialHomeomorph hU ha hinc (isOpen_omegaTube ℓ) hΩ
  if x ∈ charFlow hd U a '' omegaTube d ℓ then
    charSolRep hd U a g S a₀ (Φ_eph.symm x).1 (Φ_eph.symm x).2
  else 0

lemma charSolWithDryAreas_eq_of_mem {d : ℕ} {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    {ℓ : ℝ} (hΩ : omegaTube d ℓ ⊆ charDomain hd U a) {x : CoordinateSpace d}
    (hx : x ∈ charFlow hd U a '' omegaTube d ℓ) :
    charSolWithDryAreas hU ha hinc g S a₀ hΩ x =
      charSolRep hd U a g S a₀
        ((charPartialHomeomorph hU ha hinc (isOpen_omegaTube ℓ) hΩ).symm x).1
        ((charPartialHomeomorph hU ha hinc (isOpen_omegaTube ℓ) hΩ).symm x).2 := by
  unfold charSolWithDryAreas; dsimp only; split_ifs; rfl

lemma charSolWithDryAreas_eq_zero_of_notMem {d : ℕ} {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    {ℓ : ℝ} (hΩ : omegaTube d ℓ ⊆ charDomain hd U a) {x : CoordinateSpace d}
    (hx : x ∉ charFlow hd U a '' omegaTube d ℓ) :
    charSolWithDryAreas hU ha hinc g S a₀ hΩ x = 0 := by
  unfold charSolWithDryAreas; dsimp only; split_ifs; rfl

lemma charSolWithDryAreas_eq_zero_on_dryAreaUnion {d : ℕ} {hd : 2 ≤ d}
    {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    (g : CoordinateSpace (d - 1) → ℝ) (S a₀ : CoordinateSpace d → ℝ)
    {ℓ : ℝ} (hΩ : omegaTube d ℓ ⊆ charDomain hd U a) :
    EqOn (charSolWithDryAreas hU ha hinc g S a₀ hΩ) 0 (dryAreaUnion hd U a ℓ) := by
  intro x hx
  have hdisj := (disjoint_image_dryAreaUnion hd U a ℓ).notMem_of_mem_right hx
  exact charSolWithDryAreas_eq_zero_of_notMem hU ha hinc g S a₀ hΩ hdisj

private lemma fderivDivergence_congr_of_eventuallyEq {d : ℕ}
    {v₁ v₂ : CoordinateSpace d → CoordinateSpace d} {x : CoordinateSpace d}
    (h : v₁ =ᶠ[𝓝 x] v₂) :
    MeasureTheory.fderivDivergence v₁ x = MeasureTheory.fderivDivergence v₂ x := by
  rw [MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (fun y ↦ v₁ y j) =ᶠ[𝓝 x] fun y ↦ v₂ y j :=
    h.mono fun _ hy ↦ congrArg (fun z : CoordinateSpace d ↦ z j) hy
  rw [hj.fderiv_eq]

private lemma fderivDivergence_const_lm {d : ℕ} (v₀ : CoordinateSpace d)
    (x : CoordinateSpace d) :
    MeasureTheory.fderivDivergence (fun _ : CoordinateSpace d ↦ v₀) x = 0 := by
  rw [MeasureTheory.fderivDivergence_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [fderiv_const_apply]; rfl

/-- **Dry-area transport extension** (Section 4.2.2): on $V = \Phi(\Omega_\ell)$,
`charSolWithDryAreas` belongs to $C^m(V)$, satisfies $\mathrm{div}(u{\bf a}) + a_0 u = S$, and
satisfies $u(0, \xi) = g(\xi)$; on the open dry union $D = U \setminus \overline{V}$, it vanishes
identically (hence is $C^\infty$ on $D$) and solves $\mathrm{div}(u{\bf a}) + a_0 u = S$ whenever
$S|_D = 0$. -/
theorem charSolWithDryAreas_solves_transport {d : ℕ} {hd : 2 ≤ d}
    {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {m : ℕ} (hm : 1 ≤ m) {a : CoordinateSpace d → CoordinateSpace d}
    (ha : ContDiffOn ℝ ((m : ℕ∞) + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {g : CoordinateSpace (d - 1) → ℝ} (hg : ContDiff ℝ m g)
    {S a₀ : CoordinateSpace d → ℝ} (hS : ContDiffOn ℝ m S U) (ha₀ : ContDiffOn ℝ m a₀ U)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hΩ : omegaTube d ℓ ⊆ charDomain hd U a) :
    have ha1 : ContDiffOn ℝ 1 a U :=
      ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (m : ℕ∞) + 1))
    let V := charFlow hd U a '' omegaTube d ℓ
    let D := dryAreaUnion hd U a ℓ
    let u := charSolWithDryAreas hU ha1 hinc g S a₀ hΩ
    (ContDiffOn ℝ m u V ∧
      (∀ x ∈ V, MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x) ∧
      (∀ ξ : CoordinateSpace (d - 1), u (toCoord hd 0 ξ) = g ξ)) ∧
    (ContDiffOn ℝ ⊤ u D ∧ EqOn u 0 D ∧
      ((∀ x ∈ D, S x = 0) →
        ∀ x ∈ D, MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x)) := by
  intro ha1 V D u
  have hprop := prop_caract_domain hU hm ha hinc hg hS ha₀ hℓ hΩ
  let Φ_eph := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  let u₀ : CoordinateSpace d → ℝ :=
    fun x ↦ charSolRep hd U a g S a₀ (Φ_eph.symm x).1 (Φ_eph.symm x).2
  have hu_eq : EqOn u u₀ V := fun x hx ↦ charSolWithDryAreas_eq_of_mem hU ha1 hinc g S a₀ hΩ hx
  have hV_open : IsOpen V := isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  have hu_cdV : ContDiffOn ℝ m u V := hprop.2.1.congr hu_eq
  have hu_pdeV : ∀ x ∈ V, MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x :=
    fun x hx ↦ by
      have hev : (fun y ↦ u y • a y) =ᶠ[𝓝 x] fun y ↦ u₀ y • a y := by
        filter_upwards [hV_open.mem_nhds hx] with y hy
        rw [hu_eq hy]
      rw [fderivDivergence_congr_of_eventuallyEq hev, hu_eq hx]
      exact hprop.2.2.1 x hx
  have hu_bc : ∀ ξ : CoordinateSpace (d - 1), u (toCoord hd 0 ξ) = g ξ := fun ξ ↦ by
    have h0 : toCoord hd 0 ξ ∈ V := ⟨(0, ξ), by simp [hℓ], charFlow_zero U a ξ⟩
    rw [hu_eq h0]
    exact hprop.2.2.2.1 ξ
  have hu_zeroD : EqOn u 0 D := charSolWithDryAreas_eq_zero_on_dryAreaUnion hU ha1 hinc g S a₀ hΩ
  have hu_cdD : ContDiffOn ℝ ⊤ u D := (contDiffOn_const (c := (0 : ℝ))).congr hu_zeroD
  have hu_pdeD : (∀ x ∈ D, S x = 0) →
      ∀ x ∈ D, MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x := by
    intro hSD x hx
    have hD_open : IsOpen D := isOpen_dryAreaUnion hU a ℓ
    have hev : (fun y ↦ u y • a y) =ᶠ[𝓝 x] fun _ ↦ (0 : CoordinateSpace d) := by
      filter_upwards [hD_open.mem_nhds hx] with y hy
      rw [hu_zeroD hy, Pi.zero_apply, zero_smul]
    rw [fderivDivergence_congr_of_eventuallyEq hev, fderivDivergence_const_lm, hu_zeroD hx,
      Pi.zero_apply, mul_zero, add_zero, hSD x hx]
  exact ⟨⟨hu_cdV, hu_pdeV, hu_bc⟩, ⟨hu_cdD, hu_zeroD, hu_pdeD⟩⟩

end DryAreas

/-! ### 2. Landscape Evolution PDE Systems and Discretization (Sections 1 and 4.3) -/

section LandscapeSystems

/-- Fluid velocity ${\bf v}(x) = -V \nabla(h + z)(x)$ from Section 1. -/
def landscapeVel (V : ℝ) (h z : CoordinateSpace 2 → ℝ) (x : CoordinateSpace 2) :
    CoordinateSpace 2 :=
  (-V) • gradient (fun y ↦ h y + z y) x

lemma landscapeVel_def (V : ℝ) (h z : CoordinateSpace 2 → ℝ) :
    landscapeVel V h z = fun x ↦ (-V) • gradient (fun y ↦ h y + z y) x := by
  unfold landscapeVel; rfl

@[simp]
lemma landscapeVel_apply (V : ℝ) (h z : CoordinateSpace 2 → ℝ) (x : CoordinateSpace 2) :
    landscapeVel V h z x = (-V) • gradient (fun y ↦ h y + z y) x := by
  unfold landscapeVel; rfl

/-- Tilted-plane fluid velocity $v(x) = V (\tan \theta, 0) - V \nabla(h + z)(x)$ from
Section 4.3 `(syst_statio_method_part)`. -/
def tiltedLandscapeVel (V θ : ℝ) (h z : CoordinateSpace 2 → ℝ) (x : CoordinateSpace 2) :
    CoordinateSpace 2 :=
  V • coord2 (Real.tan θ) 0 - V • gradient (fun y ↦ h y + z y) x

lemma tiltedLandscapeVel_def (V θ : ℝ) (h z : CoordinateSpace 2 → ℝ) :
    tiltedLandscapeVel V θ h z =
      fun x ↦ V • coord2 (Real.tan θ) 0 - V • gradient (fun y ↦ h y + z y) x := by
  unfold tiltedLandscapeVel; rfl

@[simp]
lemma tiltedLandscapeVel_apply (V θ : ℝ) (h z : CoordinateSpace 2 → ℝ) (x : CoordinateSpace 2) :
    tiltedLandscapeVel V θ h z x =
      V • coord2 (Real.tan θ) 0 - V • gradient (fun y ↦ h y + z y) x := by
  unfold tiltedLandscapeVel; rfl

lemma tiltedLandscapeVel_zero_angle (V : ℝ) (h z : CoordinateSpace 2 → ℝ)
    (x : CoordinateSpace 2) :
    tiltedLandscapeVel V 0 h z x = landscapeVel V h z x := by
  rw [tiltedLandscapeVel_apply, landscapeVel_apply, Real.tan_zero, coord2_zero, smul_zero,
    zero_sub, neg_smul]

/-- Full time-dependent landscape evolution PDE system `(eq_landscape_model)` on `(0, ∞) × Ω`
(Section 1):
1. $\partial_t h + \mathrm{div}(h {\bf v}) = r$,
2. $\partial_t (hc) + \mathrm{div}(ch {\bf v}) = \rho_s e (h/H)^m (|{\bf v}|/V)^n -
   \rho_s s (c / c_{\mathrm{sat}})$,
3. $\partial_t z = K \Delta z - e (h/H)^m (|{\bf v}|/V)^n + s (c / c_{\mathrm{sat}})$,
with ${\bf v} = -V \nabla(h + z)$ and $\Delta z = \mathrm{div}(\nabla z)$. -/
def IsLandscapeSol (V H m n ρs e s cSat K : ℝ) (Ω : Set (CoordinateSpace 2))
    (r h c z : ℝ → CoordinateSpace 2 → ℝ) : Prop :=
  ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    let v := landscapeVel V (h t) (z t)
    HasDerivAt (fun τ ↦ h τ x)
      (r t x - MeasureTheory.fderivDivergence (fun y ↦ h t y • v y) x) t ∧
    HasDerivAt (fun τ ↦ h τ x * c τ x)
      (ρs * e * (h t x / H) ^ m * (‖v x‖ / V) ^ n - ρs * s * (c t x / cSat) -
        MeasureTheory.fderivDivergence (fun y ↦ (c t y * h t y) • v y) x) t ∧
    HasDerivAt (fun τ ↦ z τ x)
      (K * MeasureTheory.fderivDivergence (fun y ↦ gradient (z t) y) x -
        e * (h t x / H) ^ m * (‖v x‖ / V) ^ n + s * (c t x / cSat)) t

lemma isLandscapeSol_def (V H m n ρs e s cSat K : ℝ) (Ω : Set (CoordinateSpace 2))
    (r h c z : ℝ → CoordinateSpace 2 → ℝ) :
    IsLandscapeSol V H m n ρs e s cSat K Ω r h c z =
      (∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
        let v := landscapeVel V (h t) (z t)
        HasDerivAt (fun τ ↦ h τ x)
          (r t x - MeasureTheory.fderivDivergence (fun y ↦ h t y • v y) x) t ∧
        HasDerivAt (fun τ ↦ h τ x * c τ x)
          (ρs * e * (h t x / H) ^ m * (‖v x‖ / V) ^ n - ρs * s * (c t x / cSat) -
            MeasureTheory.fderivDivergence (fun y ↦ (c t y * h t y) • v y) x) t ∧
        HasDerivAt (fun τ ↦ z τ x)
          (K * MeasureTheory.fderivDivergence (fun y ↦ gradient (z t) y) x -
            e * (h t x / H) ^ m * (‖v x‖ / V) ^ n + s * (c t x / cSat)) t) := by
  unfold IsLandscapeSol; rfl

@[simp, grind =]
lemma isLandscapeSol_iff {V H m n ρs e s cSat K : ℝ} {Ω : Set (CoordinateSpace 2)}
    {r h c z : ℝ → CoordinateSpace 2 → ℝ} :
    IsLandscapeSol V H m n ρs e s cSat K Ω r h c z ↔
      ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
        let v := landscapeVel V (h t) (z t)
        HasDerivAt (fun τ ↦ h τ x)
          (r t x - MeasureTheory.fderivDivergence (fun y ↦ h t y • v y) x) t ∧
        HasDerivAt (fun τ ↦ h τ x * c τ x)
          (ρs * e * (h t x / H) ^ m * (‖v x‖ / V) ^ n - ρs * s * (c t x / cSat) -
            MeasureTheory.fderivDivergence (fun y ↦ (c t y * h t y) • v y) x) t ∧
        HasDerivAt (fun τ ↦ z τ x)
          (K * MeasureTheory.fderivDivergence (fun y ↦ gradient (z t) y) x -
            e * (h t x / H) ^ m * (‖v x‖ / V) ^ n + s * (c t x / cSat)) t := by
  unfold IsLandscapeSol; exact Iff.rfl

/-- Quasi-stationary landscape evolution system `(div-h)` + $\partial_t z$ on `(0, ∞) × Ω`
(Section 1). -/
def IsQuasiStationaryLandscapeSol (V H m n ρs e s cSat K : ℝ) (Ω : Set (CoordinateSpace 2))
    (r h c z : ℝ → CoordinateSpace 2 → ℝ) : Prop :=
  ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    let v := landscapeVel V (h t) (z t)
    MeasureTheory.fderivDivergence (fun y ↦ h t y • v y) x = r t x ∧
    MeasureTheory.fderivDivergence (fun y ↦ (c t y * h t y) • v y) x =
      ρs * e * (h t x / H) ^ m * (‖v x‖ / V) ^ n - ρs * s * (c t x / cSat) ∧
    HasDerivAt (fun τ ↦ z τ x)
      (K * MeasureTheory.fderivDivergence (fun y ↦ gradient (z t) y) x -
        e * (h t x / H) ^ m * (‖v x‖ / V) ^ n + s * (c t x / cSat)) t

lemma isQuasiStationaryLandscapeSol_def (V H m n ρs e s cSat K : ℝ)
    (Ω : Set (CoordinateSpace 2)) (r h c z : ℝ → CoordinateSpace 2 → ℝ) :
    IsQuasiStationaryLandscapeSol V H m n ρs e s cSat K Ω r h c z =
      (∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
        let v := landscapeVel V (h t) (z t)
        MeasureTheory.fderivDivergence (fun y ↦ h t y • v y) x = r t x ∧
        MeasureTheory.fderivDivergence (fun y ↦ (c t y * h t y) • v y) x =
          ρs * e * (h t x / H) ^ m * (‖v x‖ / V) ^ n - ρs * s * (c t x / cSat) ∧
        HasDerivAt (fun τ ↦ z τ x)
          (K * MeasureTheory.fderivDivergence (fun y ↦ gradient (z t) y) x -
            e * (h t x / H) ^ m * (‖v x‖ / V) ^ n + s * (c t x / cSat)) t) := by
  unfold IsQuasiStationaryLandscapeSol; rfl

@[simp, grind =]
lemma isQuasiStationaryLandscapeSol_iff {V H m n ρs e s cSat K : ℝ}
    {Ω : Set (CoordinateSpace 2)} {r h c z : ℝ → CoordinateSpace 2 → ℝ} :
    IsQuasiStationaryLandscapeSol V H m n ρs e s cSat K Ω r h c z ↔
      ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
        let v := landscapeVel V (h t) (z t)
        MeasureTheory.fderivDivergence (fun y ↦ h t y • v y) x = r t x ∧
        MeasureTheory.fderivDivergence (fun y ↦ (c t y * h t y) • v y) x =
          ρs * e * (h t x / H) ^ m * (‖v x‖ / V) ^ n - ρs * s * (c t x / cSat) ∧
        HasDerivAt (fun τ ↦ z τ x)
          (K * MeasureTheory.fderivDivergence (fun y ↦ gradient (z t) y) x -
            e * (h t x / H) ^ m * (‖v x‖ / V) ^ n + s * (c t x / cSat)) t := by
  unfold IsQuasiStationaryLandscapeSol; exact Iff.rfl

/-- Inclined-plane stationary fluid-sediment system `(syst_statio_method_part)` on
`[0, ∞) × Ω` (Section 4.3). -/
def IsStationaryFluidSedimentSol (V θ H m n ρs e s cSat K : ℝ) (Ω : Set (CoordinateSpace 2))
    (r h c z : ℝ → CoordinateSpace 2 → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Ω,
    let v := tiltedLandscapeVel V θ (h t) (z t)
    MeasureTheory.fderivDivergence (fun y ↦ h t y • v y) x = r t x ∧
    MeasureTheory.fderivDivergence (fun y ↦ (c t y * h t y) • v y) x =
      ρs * e * (h t x / H) ^ m * (‖v x‖ / V) ^ n - ρs * s * (c t x / cSat) ∧
    HasDerivWithinAt (fun τ ↦ z τ x)
      (K * MeasureTheory.fderivDivergence (fun y ↦ gradient (z t) y) x -
        e * (h t x / H) ^ m * (‖v x‖ / V) ^ n + s * (c t x / cSat)) (Ici (0 : ℝ)) t

lemma isStationaryFluidSedimentSol_def (V θ H m n ρs e s cSat K : ℝ)
    (Ω : Set (CoordinateSpace 2)) (r h c z : ℝ → CoordinateSpace 2 → ℝ) :
    IsStationaryFluidSedimentSol V θ H m n ρs e s cSat K Ω r h c z =
      (∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Ω,
        let v := tiltedLandscapeVel V θ (h t) (z t)
        MeasureTheory.fderivDivergence (fun y ↦ h t y • v y) x = r t x ∧
        MeasureTheory.fderivDivergence (fun y ↦ (c t y * h t y) • v y) x =
          ρs * e * (h t x / H) ^ m * (‖v x‖ / V) ^ n - ρs * s * (c t x / cSat) ∧
        HasDerivWithinAt (fun τ ↦ z τ x)
          (K * MeasureTheory.fderivDivergence (fun y ↦ gradient (z t) y) x -
            e * (h t x / H) ^ m * (‖v x‖ / V) ^ n + s * (c t x / cSat)) (Ici (0 : ℝ)) t) := by
  unfold IsStationaryFluidSedimentSol; rfl

@[simp, grind =]
lemma isStationaryFluidSedimentSol_iff {V θ H m n ρs e s cSat K : ℝ}
    {Ω : Set (CoordinateSpace 2)} {r h c z : ℝ → CoordinateSpace 2 → ℝ} :
    IsStationaryFluidSedimentSol V θ H m n ρs e s cSat K Ω r h c z ↔
      ∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Ω,
        let v := tiltedLandscapeVel V θ (h t) (z t)
        MeasureTheory.fderivDivergence (fun y ↦ h t y • v y) x = r t x ∧
        MeasureTheory.fderivDivergence (fun y ↦ (c t y * h t y) • v y) x =
          ρs * e * (h t x / H) ^ m * (‖v x‖ / V) ^ n - ρs * s * (c t x / cSat) ∧
        HasDerivWithinAt (fun τ ↦ z τ x)
          (K * MeasureTheory.fderivDivergence (fun y ↦ gradient (z t) y) x -
            e * (h t x / H) ^ m * (‖v x‖ / V) ^ n + s * (c t x / cSat)) (Ici (0 : ℝ)) t := by
  unfold IsStationaryFluidSedimentSol; exact Iff.rfl

/-- Explicit time-lagged discretization step `(syst_statio_method_part_discr_time)` from
`(h_i, c_i, z_i)` and source `r_{i+1}` to `(h_{i+1}, c_{i+1}, z_{i+1})` on `Ω` (Section 4.3). -/
def IsTimeLaggedLandscapeStep (V θ H m n ρs e s cSat K dt : ℝ)
    (Ω : Set (CoordinateSpace 2))
    (hPrev cPrev zPrev rNext hNext cNext zNext : CoordinateSpace 2 → ℝ) : Prop :=
  ∀ x ∈ Ω,
    let vPrev := tiltedLandscapeVel V θ hPrev zPrev
    MeasureTheory.fderivDivergence (fun y ↦ hNext y • vPrev y) x = rNext x ∧
    MeasureTheory.fderivDivergence (fun y ↦ (cNext y * hNext y) • vPrev y) x =
      ρs * e * (hPrev x / H) ^ m * (‖vPrev x‖ / V) ^ n - ρs * s * (cPrev x / cSat) ∧
    zNext x = zPrev x + dt * K * MeasureTheory.fderivDivergence (fun y ↦ gradient zPrev y) x -
      e * dt * (hPrev x / H) ^ m * (‖vPrev x‖ / V) ^ n + s * dt * (cPrev x / cSat)

lemma isTimeLaggedLandscapeStep_def (V θ H m n ρs e s cSat K dt : ℝ)
    (Ω : Set (CoordinateSpace 2))
    (hPrev cPrev zPrev rNext hNext cNext zNext : CoordinateSpace 2 → ℝ) :
    IsTimeLaggedLandscapeStep V θ H m n ρs e s cSat K dt Ω
        hPrev cPrev zPrev rNext hNext cNext zNext =
      (∀ x ∈ Ω,
        let vPrev := tiltedLandscapeVel V θ hPrev zPrev
        MeasureTheory.fderivDivergence (fun y ↦ hNext y • vPrev y) x = rNext x ∧
        MeasureTheory.fderivDivergence (fun y ↦ (cNext y * hNext y) • vPrev y) x =
          ρs * e * (hPrev x / H) ^ m * (‖vPrev x‖ / V) ^ n - ρs * s * (cPrev x / cSat) ∧
        zNext x = zPrev x + dt * K * MeasureTheory.fderivDivergence (fun y ↦ gradient zPrev y) x -
          e * dt * (hPrev x / H) ^ m * (‖vPrev x‖ / V) ^ n + s * dt * (cPrev x / cSat)) := by
  unfold IsTimeLaggedLandscapeStep; rfl

@[simp, grind =]
lemma isTimeLaggedLandscapeStep_iff {V θ H m n ρs e s cSat K dt : ℝ}
    {Ω : Set (CoordinateSpace 2)}
    {hPrev cPrev zPrev rNext hNext cNext zNext : CoordinateSpace 2 → ℝ} :
    IsTimeLaggedLandscapeStep V θ H m n ρs e s cSat K dt Ω
        hPrev cPrev zPrev rNext hNext cNext zNext ↔
      ∀ x ∈ Ω,
        let vPrev := tiltedLandscapeVel V θ hPrev zPrev
        MeasureTheory.fderivDivergence (fun y ↦ hNext y • vPrev y) x = rNext x ∧
        MeasureTheory.fderivDivergence (fun y ↦ (cNext y * hNext y) • vPrev y) x =
          ρs * e * (hPrev x / H) ^ m * (‖vPrev x‖ / V) ^ n - ρs * s * (cPrev x / cSat) ∧
        zNext x = zPrev x + dt * K * MeasureTheory.fderivDivergence (fun y ↦ gradient zPrev y) x -
          e * dt * (hPrev x / H) ^ m * (‖vPrev x‖ / V) ^ n + s * dt * (cPrev x / cSat) := by
  unfold IsTimeLaggedLandscapeStep; exact Iff.rfl

end LandscapeSystems

/-! ### 3. Landscape Parameters, Incoming Flow, and Non-Vacuity Witnesses -/

section LandscapeParametersAndWitnesses

/-- Domain length $L_x = 40\text{ cm} = 2/5\text{ m}$ from Table `tab_param_landscape`. -/
def landscapeLx : ℝ := 2 / 5
/-- Domain width $L_y = 10\text{ cm} = 1/10\text{ m}$ from Table `tab_param_landscape`. -/
def landscapeLy : ℝ := 1 / 10
/-- Characteristic water speed $V = 1\text{ m/s}$ from Table `tab_param_landscape`. -/
def landscapeV : ℝ := 1
/-- Friction exponent on fluid height $m = 1.6 = 8/5$ from Table `tab_param_landscape`. -/
def landscapeM : ℝ := 8 / 5
/-- Friction exponent on fluid velocity $n = 3.2 = 16/5$ from Table `tab_param_landscape`. -/
def landscapeN : ℝ := 16 / 5
/-- Sediment volumetric mass density $\rho_s = 2.17 \times 10^6\text{ g/m}^3$. -/
def landscapeRhoS : ℝ := 2170000
/-- Saturation sediment concentration $c_{\mathrm{sat}} = 3.17 \times 10^5\text{ g/m}^3$. -/
def landscapeCSat : ℝ := 317000
/-- Erosion speed $e = 0.5\text{ mm/hour} = 1 / (2000 \cdot 3600)\text{ m/s}$. -/
def landscapeE : ℝ := (1 / 2000 : ℝ) / 3600
/-- Sedimentation speed $s = e / 2000$ from Table `tab_param_landscape`. -/
def landscapeS : ℝ := landscapeE / 2000
/-- Plane inclination angle $\theta = 39^\circ$ from Table `tab_param_landscape`. -/
def landscapeTheta : ℝ := paramTheta
/-- Inbound boundary water height $h_0 = 0.5\text{ mm} = 1/2000\text{ m}$. -/
def landscapeH0 : ℝ := 1 / 2000
/-- Inbound boundary sediment concentration $c_0 = 317\text{ g/m}^3$. -/
def landscapeC0 : ℝ := 317
/-- Grid count in the $x$-direction $N_x = 400$ from Table `tab_param_num_landscape`. -/
def landscapeNx : ℕ := 400
/-- Grid count in the $y$-direction $N_y = 100$ from Table `tab_param_num_landscape`. -/
def landscapeNy : ℕ := 100
/-- Time step $dt = 4.5\text{ s} = 9/2\text{ s}$ from Table `tab_param_num_landscape`. -/
def landscapeDt : ℝ := 9 / 2
/-- Kernel diameter $h = L_y / 4$ from Table `tab_param_num_landscape`. -/
def landscapeH : ℝ := landscapeLy / 4
/-- Transverse boundary particle spacing $\varepsilon = h / 10$. -/
def landscapeEps : ℝ := landscapeH / 10
/-- Longitudinal discretization step $\Delta s = 0.005\text{ s} = 1/200\text{ s}$. -/
def landscapeDs : ℝ := 1 / 200
/-- Reference creep constant $K_e = 5 \times 10^{-4} / 3600\text{ m}^2\text{s}^{-1}$. -/
def KeParam : ℝ := (5e-4 : ℝ) / 3600

lemma landscapeTheta_def : landscapeTheta = paramTheta := by unfold landscapeTheta; rfl

lemma landscape_params_pos :
    0 < landscapeLx ∧ 0 < landscapeLy ∧ 0 < landscapeV ∧ 0 < landscapeM ∧ 0 < landscapeN ∧
      0 < landscapeRhoS ∧ 0 < landscapeCSat ∧ 0 < landscapeE ∧ 0 < landscapeS ∧
      0 < Real.tan landscapeTheta ∧ 0 < landscapeH0 ∧ 0 < landscapeC0 ∧
      0 < landscapeDt ∧ 0 < landscapeH ∧ 0 < landscapeEps ∧ 0 < landscapeDs ∧ 0 < KeParam := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold landscapeLx; norm_num
  · unfold landscapeLy; norm_num
  · unfold landscapeV; norm_num
  · unfold landscapeM; norm_num
  · unfold landscapeN; norm_num
  · unfold landscapeRhoS; norm_num
  · unfold landscapeCSat; norm_num
  · unfold landscapeE; norm_num
  · unfold landscapeS landscapeE; norm_num
  · rw [landscapeTheta_def]; exact tan_paramTheta_pos
  · unfold landscapeH0; norm_num
  · unfold landscapeC0; norm_num
  · unfold landscapeDt; norm_num
  · unfold landscapeH landscapeLy; norm_num
  · unfold landscapeEps landscapeH landscapeLy; norm_num
  · unfold landscapeDs; norm_num
  · unfold KeParam; norm_num

lemma landscape_final_time_eq : 1000 * landscapeDt / 3600 = 5 / 4 := by
  unfold landscapeDt; norm_num

lemma landscape_c0_div_cSat : landscapeC0 / landscapeCSat = 1 / 1000 := by
  unfold landscapeC0 landscapeCSat; norm_num

/-- **Constant-elevation initial velocity (Section 4.3)**: if the initial surface elevation
`h₀ + z₀` is constant (`∀ x, h₀ x + z₀ x = c₀`), then
`tiltedLandscapeVel V θ h₀ z₀ x = V • coord2 (Real.tan θ) 0` and has zero divergence everywhere. -/
theorem landscape_init_velocity_eq (V θ c₀ : ℝ) {h₀ z₀ : CoordinateSpace 2 → ℝ}
    (hconst : ∀ x : CoordinateSpace 2, h₀ x + z₀ x = c₀) :
    (∀ x, tiltedLandscapeVel V θ h₀ z₀ x = V • coord2 (Real.tan θ) 0) ∧
      (∀ x, MeasureTheory.fderivDivergence (tiltedLandscapeVel V θ h₀ z₀) x = 0) := by
  have hfun : (fun y : CoordinateSpace 2 ↦ h₀ y + z₀ y) = fun _ ↦ c₀ := funext hconst
  have hvel : ∀ x, tiltedLandscapeVel V θ h₀ z₀ x = V • coord2 (Real.tan θ) 0 := fun x ↦ by
    rw [tiltedLandscapeVel_apply, hfun, gradient_fun_const, smul_zero, sub_zero]
  refine ⟨hvel, fun x ↦ ?_⟩
  rw [show tiltedLandscapeVel V θ h₀ z₀ = fun _ ↦ V • coord2 (Real.tan θ) 0 from funext hvel,
    fderivDivergence_const_lm]

/-- **Incoming-flow condition for constant-elevation initialization**: when `0 < V`,
`0 < θ < π / 2`, and `h₀ + z₀` is constant, `tiltedLandscapeVel V θ h₀ z₀` satisfies
`HasIncomingBound` with `α = β = V * Real.tan θ`. -/
theorem landscape_init_velocity_hasIncomingBound {V θ : ℝ} (c₀ : ℝ) (hV : 0 < V)
    (hθ0 : 0 < θ) (hθ1 : θ < π / 2) {h₀ z₀ : CoordinateSpace 2 → ℝ}
    (hconst : ∀ x : CoordinateSpace 2, h₀ x + z₀ x = c₀) :
    HasIncomingBound (by norm_num : 2 ≤ 2) (tiltedLandscapeVel V θ h₀ z₀)
      (V * Real.tan θ) (V * Real.tan θ) := by
  have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  have hvel := (landscape_init_velocity_eq V θ c₀ hconst).1
  rw [hasIncomingBound_iff]
  refine ⟨mul_pos hV htan, fun ξ ↦ ?_⟩
  rw [hvel, coord2_smul, mul_zero, firstCoord_coord2, norm_coord2_zero,
    abs_of_pos (mul_pos hV htan)]
  exact ⟨le_rfl, le_rfl⟩

/-- **Flat-plane equilibrium witness** for `IsStationaryFluidSedimentSol`: constant fluid height
`h₀`, flat topography `z ≡ 0`, zero water source `r ≡ 0`, and equilibrium concentration
`cEq = cSat * (e / s) * (h₀ / H)^m * (tan θ)^n` satisfy `IsStationaryFluidSedimentSol`. -/
theorem landscape_flat_equilibrium_sol {V θ H m n ρs e s cSat K h₀ : ℝ}
    (hV : 0 < V) (hθ0 : 0 ≤ θ) (hθ1 : θ < π / 2) (hs : s ≠ 0) (hcSat : cSat ≠ 0) :
    let cEq := cSat * (e / s) * (h₀ / H) ^ m * (Real.tan θ) ^ n
    IsStationaryFluidSedimentSol V θ H m n ρs e s cSat K (omegaRect landscapeLx landscapeLy)
      (fun _ _ ↦ 0) (fun _ _ ↦ h₀) (fun _ _ ↦ cEq) (fun _ _ ↦ 0) := by
  intro cEq t _ x _
  dsimp only
  have htan_nonneg : 0 ≤ Real.tan θ :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ0 hθ1.le
  have hvel : tiltedLandscapeVel V θ (fun _ ↦ h₀) (fun _ ↦ (0 : ℝ)) =
      fun _ ↦ coord2 (V * Real.tan θ) 0 := by
    ext y
    rw [tiltedLandscapeVel_apply, show (fun w : CoordinateSpace 2 ↦ h₀ + (0 : ℝ)) = fun _ ↦ h₀
        from by ext; ring,
      gradient_fun_const, smul_zero, sub_zero, coord2_smul, mul_zero]
  have hgrad0 : (fun y : CoordinateSpace 2 ↦ gradient (fun _ : CoordinateSpace 2 ↦ (0 : ℝ)) y) =
      fun _ ↦ 0 := by ext y; rw [gradient_fun_const]
  rw [hvel, fderivDivergence_const_lm, fderivDivergence_const_lm, hgrad0, fderivDivergence_const_lm]
  have hnorm_v : ‖coord2 (V * Real.tan θ) 0‖ / V = Real.tan θ := by
    rw [norm_coord2_zero, abs_of_nonneg (mul_nonneg hV.le htan_nonneg),
      mul_div_cancel_left₀ _ hV.ne']
  rw [hnorm_v]
  have hzero1 : ρs * e * (h₀ / H) ^ m * Real.tan θ ^ n - ρs * s * (cEq / cSat) = 0 := by
    dsimp only [cEq]; field_simp [hs, hcSat]; ring
  have hzero2 : K * 0 - e * (h₀ / H) ^ m * Real.tan θ ^ n + s * (cEq / cSat) = 0 := by
    dsimp only [cEq]; field_simp [hs, hcSat]; ring
  refine ⟨rfl, hzero1.symm, ?_⟩
  rw [hzero2]
  exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt

/-- **Flat-plane zero-slope equilibrium witness** for both `IsLandscapeSol` and
`IsQuasiStationaryLandscapeSol`. -/
theorem landscape_flat_zeroAngle_sol {V H m n ρs e s cSat K h₀ : ℝ}
    (hs : s ≠ 0) (hcSat : cSat ≠ 0) :
    let cEq := cSat * (e / s) * (h₀ / H) ^ m * (0 : ℝ) ^ n
    IsLandscapeSol V H m n ρs e s cSat K (omegaRect landscapeLx landscapeLy)
        (fun _ _ ↦ 0) (fun _ _ ↦ h₀) (fun _ _ ↦ cEq) (fun _ _ ↦ 0) ∧
      IsQuasiStationaryLandscapeSol V H m n ρs e s cSat K (omegaRect landscapeLx landscapeLy)
        (fun _ _ ↦ 0) (fun _ _ ↦ h₀) (fun _ _ ↦ cEq) (fun _ _ ↦ 0) := by
  intro cEq
  have hvel : landscapeVel V (fun _ ↦ h₀) (fun _ ↦ (0 : ℝ)) = fun _ ↦ (0 : CoordinateSpace 2) := by
    ext y
    rw [landscapeVel_apply, show (fun w : CoordinateSpace 2 ↦ h₀ + (0 : ℝ)) = fun _ ↦ h₀
        from by ext; ring,
      gradient_fun_const, smul_zero]
  have hgrad0 : (fun y : CoordinateSpace 2 ↦ gradient (fun _ : CoordinateSpace 2 ↦ (0 : ℝ)) y) =
      fun _ ↦ 0 := by ext y; rw [gradient_fun_const]
  have hnorm0 : ‖(0 : CoordinateSpace 2)‖ / V = 0 := by rw [norm_zero, zero_div]
  have hzero1 : ρs * e * (h₀ / H) ^ m * (0 : ℝ) ^ n - ρs * s * (cEq / cSat) = 0 := by
    dsimp only [cEq]; field_simp [hs, hcSat]; ring
  have hzero2 : K * 0 - e * (h₀ / H) ^ m * (0 : ℝ) ^ n + s * (cEq / cSat) = 0 := by
    dsimp only [cEq]; field_simp [hs, hcSat]; ring
  refine ⟨fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_⟩
  · dsimp only
    rw [hvel, fderivDivergence_const_lm, fderivDivergence_const_lm, hgrad0,
      fderivDivergence_const_lm, hnorm0, hzero1, hzero2, sub_zero]
    exact ⟨hasDerivAt_const t h₀, hasDerivAt_const t (h₀ * cEq), hasDerivAt_const t (0 : ℝ)⟩
  · dsimp only
    rw [hvel, fderivDivergence_const_lm, fderivDivergence_const_lm, hgrad0,
      fderivDivergence_const_lm, hnorm0, hzero1, hzero2]
    exact ⟨rfl, rfl, hasDerivAt_const t (0 : ℝ)⟩

/-- **Concrete non-vacuity witness for `IsTimeLaggedLandscapeStep`**: starting from the
Section 4.3 uniform initialization `h₀ ≡ landscapeH0`, `c₀ ≡ landscapeC0`, `z₀ ≡ 0` with zero
water source `r₁ ≡ 0`, characteristic height `H = landscapeH0`, and creep constant `K = KeParam`
(Tables `tab_param_landscape`, `tab_param_num_landscape`), there exist `(c₁, z₁)` solving
`IsTimeLaggedLandscapeStep` on `omegaRect landscapeLx landscapeLy` with inflow concentration
`c₁ (0, y) = landscapeC0`. -/
theorem landscape_param_init_step_witness :
    let Ω := omegaRect landscapeLx landscapeLy
    let h₀ : CoordinateSpace 2 → ℝ := fun _ ↦ landscapeH0
    let c₀ : CoordinateSpace 2 → ℝ := fun _ ↦ landscapeC0
    let z₀ : CoordinateSpace 2 → ℝ := fun _ ↦ 0
    let r₁ : CoordinateSpace 2 → ℝ := fun _ ↦ 0
    let h₁ : CoordinateSpace 2 → ℝ := fun _ ↦ landscapeH0
    ∃ c₁ z₁ : CoordinateSpace 2 → ℝ,
      (∀ y : ℝ, c₁ (coord2 0 y) = landscapeC0) ∧
      IsTimeLaggedLandscapeStep landscapeV landscapeTheta landscapeH0 landscapeM landscapeN
        landscapeRhoS landscapeE landscapeS landscapeCSat KeParam landscapeDt Ω
        h₀ c₀ z₀ r₁ h₁ c₁ z₁ := by
  intro Ω h₀ c₀ z₀ r₁ h₁
  have hp := landscape_params_pos
  have hH0 : landscapeH0 ≠ 0 := hp.2.2.2.2.2.2.2.2.2.2.1.ne'
  have hV : landscapeV ≠ 0 := hp.2.2.1.ne'
  have htan : Real.tan landscapeTheta ≠ 0 := hp.2.2.2.2.2.2.2.2.2.1.ne'
  let v₀ : CoordinateSpace 2 := coord2 (landscapeV * Real.tan landscapeTheta) 0
  let Bc : ℝ := landscapeRhoS * landscapeE * (landscapeH0 / landscapeH0) ^ landscapeM *
    (‖v₀‖ / landscapeV) ^ landscapeN - landscapeRhoS * landscapeS * (landscapeC0 / landscapeCSat)
  let z₁Val : ℝ := -landscapeE * landscapeDt * (landscapeH0 / landscapeH0) ^ landscapeM *
    (‖v₀‖ / landscapeV) ^ landscapeN + landscapeS * landscapeDt * (landscapeC0 / landscapeCSat)
  let c₁ : CoordinateSpace 2 → ℝ :=
    fun p ↦ landscapeC0 + (Bc / (landscapeH0 * landscapeV * Real.tan landscapeTheta)) * firstCoord p
  let z₁ : CoordinateSpace 2 → ℝ := fun _ ↦ z₁Val
  refine ⟨c₁, z₁, fun y ↦ by dsimp only [c₁]; rw [firstCoord_coord2, mul_zero, add_zero],
    fun x _ ↦ ?_⟩
  dsimp only
  have hvel : tiltedLandscapeVel landscapeV landscapeTheta h₀ z₀ = fun _ ↦ v₀ := by
    ext y
    rw [(landscape_init_velocity_eq landscapeV landscapeTheta landscapeH0
        (fun w ↦ by dsimp only [h₀, z₀]; ring)).1 y,
      coord2_smul, mul_zero]
  have hgrad0 : (fun y : CoordinateSpace 2 ↦ gradient z₀ y) = fun _ ↦ 0 := by
    ext y; dsimp only [z₀]; rw [gradient_fun_const]
  have hconst1 : (fun y ↦ h₁ y • v₀) = fun _ ↦ landscapeH0 • v₀ := rfl
  rw [hvel, hconst1, fderivDivergence_const_lm, hgrad0, fderivDivergence_const_lm]
  refine ⟨rfl, ?_, by dsimp only [z₁, z₀, z₁Val]; ring⟩
  let u : CoordinateSpace 2 → ℝ := fun y ↦ c₁ y * h₁ y
  change MeasureTheory.fderivDivergence (fun y ↦ u y • v₀) x = Bc
  have hu_cd : DifferentiableAt ℝ u x :=
    ((contDiff_const.add (contDiff_const.mul
      (contDiff_firstCoord (by norm_num : 2 ≤ 2)))).mul contDiff_const).differentiable
      one_ne_zero x
  rw [fderivDivergence_smul_at hu_cd (differentiableAt_const _), fderivDivergence_const_lm,
    mul_zero, add_zero]
  let π₀ : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by norm_num⟩ : Fin 2)
  have hu_lin : u = fun y ↦ landscapeC0 * landscapeH0 +
      (Bc / (landscapeV * Real.tan landscapeTheta)) * π₀ y := by
    ext y
    dsimp only [u, c₁, h₁, π₀]
    change (landscapeC0 + Bc / (landscapeH0 * landscapeV * Real.tan landscapeTheta) *
      firstCoord y) * landscapeH0 =
      landscapeC0 * landscapeH0 + Bc / (landscapeV * Real.tan landscapeTheta) * y ⟨0, by norm_num⟩
    rw [firstCoord_apply (by norm_num : 2 ≤ 2) y]
    field_simp [hH0]
  have hd : HasFDerivAt u ((Bc / (landscapeV * Real.tan landscapeTheta)) • π₀) x := by
    rw [hu_lin]
    simpa using (π₀.hasFDerivAt.const_mul (Bc / (landscapeV * Real.tan landscapeTheta))).const_add
      (landscapeC0 * landscapeH0)
  rw [hd.fderiv, smul_apply, smul_eq_mul]
  change (Bc / (landscapeV * Real.tan landscapeTheta)) * (v₀ ⟨0, by norm_num⟩) = Bc
  rw [← firstCoord_apply (by norm_num : 2 ≤ 2) v₀]
  dsimp only [v₀]
  rw [firstCoord_coord2, div_mul_cancel₀ _ (mul_ne_zero hV htan)]

end LandscapeParametersAndWitnesses

end Papers.arxiv_2511_08774

end
