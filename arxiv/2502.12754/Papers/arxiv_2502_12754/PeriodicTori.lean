module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen-Thi Dang, Nihar Gargava, Jialun Li,
   "Density of shapes of periodic tori in the cubic case", arXiv:2502.12754,
   https://arxiv.org/abs/2502.12754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2502_12754.CubicOrders

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.RingTheory.Discriminant
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Periodic Tori, Period Lattices, and the Cubic Order Correspondence

Under standard Lean axioms, this module formalizes periodic diagonal orbits in
$\mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$ and
$M \backslash \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$, the equivalence between
compactness of an $A$-orbit and full lattice rank of its period subgroup, and the Section 2.2
correspondence from orders in totally real cubic fields to periodic tori (`arXiv:2502.12754`).

## Main declarations

- `Papers.arxiv_2502_12754.weylOrbitPeriods`, `Papers.arxiv_2502_12754.sl3OrbitPeriods`,
  `Papers.arxiv_2502_12754.IsPeriodicWeylTorus`, `Papers.arxiv_2502_12754.IsPeriodicSL3Torus`,
  `Papers.arxiv_2502_12754.isPeriodicWeylTorus_orbit_iff_isCompact`,
  `Papers.arxiv_2502_12754.isPeriodicSL3Torus_orbit_iff_isCompact`,
  `Papers.arxiv_2502_12754.weylTorusShape`, `Papers.arxiv_2502_12754.sl3TorusShape`
- `Papers.arxiv_2502_12754.orderBasisMatrix`, `Papers.arxiv_2502_12754.IsOrientedOrderBasis`,
  `Papers.arxiv_2502_12754.exists_oriented_order_basis`,
  `Papers.arxiv_2502_12754.errata_eq_def_hy_det_ne_one`,
  `Papers.arxiv_2502_12754.orderBasisSL3`, `Papers.arxiv_2502_12754.orderUnitGL3`,
  `Papers.arxiv_2502_12754.order_gamma_inter_sl3`
- `Papers.arxiv_2502_12754.cubicOrderWeylOrbit`, `Papers.arxiv_2502_12754.cubicOrderSL3Orbit`,
  `Papers.arxiv_2502_12754.weylTorusShape_cubicOrderWeylOrbit`,
  `Papers.arxiv_2502_12754.sl3TorusShape_cubicOrderSL3Orbit`

## Source correspondence

- `shape-density-periodic-tori.tex` (`arXiv:2502.12754`):
  - Section 1 (lines 135–150) & Section 2.2 (lines 410–413): `weylOrbitPeriods`, `sl3OrbitPeriods`,
    `IsPeriodicWeylTorus`, `IsPeriodicSL3Torus`, `isPeriodicWeylTorus_orbit_iff_isCompact`,
    `isPeriodicSL3Torus_orbit_iff_isCompact`, `weylTorusShape`, `sl3TorusShape`.
  - Section 2.2, Equation (`\label{eq-def-h_y}`, lines 379–387) & Lemma 2.5
    (`\label{lem:order-gamma}`, lines 390–409): `orderBasisMatrix`, `det_orderBasisMatrix_sq`,
    `IsOrientedOrderBasis`, `exists_oriented_order_basis`, `orderBasisSL3`, `orderUnitGL3`,
    `order_gamma_inter_sl3`.
  - Lemma 2.6 (lines 414–423), Remark 2.7(4) (`\label{reit:positive_units}`, lines 437–442), and
    Section 5.4 (lines 1318–1320): `cubicOrderWeylOrbit`, `weylOrbitPeriods_cubicOrderWeylOrbit`,
    `weylTorusShape_cubicOrderWeylOrbit`, `cubicOrderSL3Orbit`,
    `sl3OrbitPeriods_cubicOrderSL3Orbit`, `sl3TorusShape_cubicOrderSL3Orbit`.

## Formalization Notes

- **Equation (`\label{eq-def-h_y}`, lines 381–383, `arXiv:2502.12754`)**: Line 383 writes
  $\det(\sigma(y_1), \sigma(y_2), \sigma(y_3)) = \mathrm{disc}(\mathcal{O})$ and line 381 scales by
  $\mathrm{disc}(\mathcal{O})^{-1/3}$. Since $\mathrm{disc}(\mathcal{O}) = (\det B_y)^2 \ge 21$
  (`det_orderBasisMatrix_sq`, `twenty_one_le_discr_of_cubic`), an oriented basis satisfies
  $\det B_y = \sqrt{\mathrm{disc}(\mathcal{O})}$, so $\det(\mathrm{disc}(\mathcal{O})^{-1/3} B_y) =
  \mathrm{disc}(\mathcal{O})^{-1/2} < 1 \ne 1$ (`errata_eq_def_hy_det_ne_one`). The unimodular
  matrix is $h_y = (\det B_y)^{-1/3} B_y = \mathrm{disc}(\mathcal{O})^{-1/6} B_y \in
  \mathrm{SL}(3, \mathbb{R})$ (`orderBasisSL3`), leaving $h_y^{-1} \Psi(x) h_y = B_y^{-1} \Psi(x)
  B_y$ and all downstream results unchanged.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_12754

open Dynamics Function Matrix Module NumberField Set Topology
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped MatrixGroups NumberField nonZeroDivisors

/-! ### 1. Period subgroups, discreteness, compactness equivalence, and torus shapes -/

/-- Period subgroup $\mathrm{P}(F) = \{v \in \mathfrak{a} \mid \forall z \in F,\, \exp(v) z = z\}$
of $F \subseteq M \backslash \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$. -/
def weylOrbitPeriods (F : Set WeylChamberSpace) : Submodule ℤ CartanSubspace :=
  AddSubgroup.toIntSubmodule
    { carrier := {v : CartanSubspace | ∀ z ∈ F, cartanExp v • z = z}
      zero_mem' := fun z _ ↦ by rw [cartanExp_zero, one_smul]
      add_mem' := fun {u v} hu hv z hz ↦ by rw [cartanExp_add, mul_smul, hv z hz, hu z hz]
      neg_mem' := fun {v} hv z hz ↦ by
        rw [cartanExp_neg]; exact inv_smul_eq_iff.mpr (hv z hz).symm }
@[simp, grind =] theorem mem_weylOrbitPeriods_iff {F : Set WeylChamberSpace} {v : CartanSubspace} :
    v ∈ weylOrbitPeriods F ↔ ∀ z ∈ F, cartanExp v • z = z := by rw [weylOrbitPeriods]; rfl
theorem mem_weylOrbitPeriods_orbit_iff {z₀ : WeylChamberSpace}
    {v : CartanSubspace} :
    v ∈ weylOrbitPeriods (MulAction.orbit posDiagSubgroup z₀) ↔ cartanExp v • z₀ = z₀ := by
  rw [mem_weylOrbitPeriods_iff]
  refine ⟨fun h ↦ h z₀ (MulAction.mem_orbit_self z₀), fun h _ ⟨a, ha⟩ ↦ ?_⟩
  subst ha; dsimp only; rw [← mul_smul, posDiag_mul_comm, mul_smul, h]

/-- Period subgroup $\mathrm{P}(F) = \{v \in \mathfrak{a} \mid \forall x \in F,\, \exp(v) x = x\}$
of $F \subseteq \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$. -/
def sl3OrbitPeriods (F : Set SL3Quotient) : Submodule ℤ CartanSubspace :=
  AddSubgroup.toIntSubmodule
    { carrier := {v : CartanSubspace | ∀ x ∈ F, cartanExp v • x = x}
      zero_mem' := fun x _ ↦ by rw [cartanExp_zero, one_smul]
      add_mem' := fun {u v} hu hv x hx ↦ by rw [cartanExp_add, mul_smul, hv x hx, hu x hx]
      neg_mem' := fun {v} hv x hx ↦ by
        rw [cartanExp_neg]; exact inv_smul_eq_iff.mpr (hv x hx).symm }
@[simp, grind =] theorem mem_sl3OrbitPeriods_iff {F : Set SL3Quotient} {v : CartanSubspace} :
    v ∈ sl3OrbitPeriods F ↔ ∀ x ∈ F, cartanExp v • x = x := by rw [sl3OrbitPeriods]; rfl
theorem mem_sl3OrbitPeriods_orbit_iff {x₀ : SL3Quotient} {v : CartanSubspace} :
    v ∈ sl3OrbitPeriods (MulAction.orbit posDiagSubgroup x₀) ↔ cartanExp v • x₀ = x₀ := by
  rw [mem_sl3OrbitPeriods_iff]
  refine ⟨fun h ↦ h x₀ (MulAction.mem_orbit_self x₀), fun h _ ⟨a, ha⟩ ↦ ?_⟩
  subst ha; dsimp only; rw [← mul_smul, posDiag_mul_comm, mul_smul, h]

private lemma sl3OrbitPeriods_orbit_le_weylOrbitPeriods (x₀ : SL3Quotient) :
    sl3OrbitPeriods (MulAction.orbit posDiagSubgroup x₀) ≤
      weylOrbitPeriods (MulAction.orbit posDiagSubgroup (toWeylChamberSpace x₀)) := fun _ hv ↦ by
  rw [mem_weylOrbitPeriods_orbit_iff, posDiag_smul_toWeylChamberSpace]
  exact congrArg toWeylChamberSpace (mem_sl3OrbitPeriods_orbit_iff.mp hv)

/-- Every $A$-orbit in `WeylChamberSpace` has a discrete period subgroup in $\mathfrak{a}$. -/
theorem discreteTopology_weylOrbitPeriods_orbit (z₀ : WeylChamberSpace) :
    DiscreteTopology (weylOrbitPeriods (MulAction.orbit posDiagSubgroup z₀)) := by
  obtain ⟨g, rfl⟩ := surjective_weylMk z₀
  let P := weylOrbitPeriods (MulAction.orbit posDiagSubgroup (weylMk g))
  have : DiscreteTopology (specialLinearIntSubgroup 3) :=
    discreteTopology_specialLinearIntSubgroup 3
  let f (m : signDiagSubgroup) (v : CartanSubspace) : SL(3, ℝ) :=
    g⁻¹ * ((m : SL(3, ℝ)) * (cartanExp v : SL(3, ℝ))) * g
  have hf_cont (m : signDiagSubgroup) : Continuous (f m) := (continuous_const.mul
    (continuous_const.mul (continuous_subtype_val.comp continuous_cartanExp))).mul continuous_const
  have hexU : ∀ m : signDiagSubgroup, ∃ U : Set CartanSubspace,
      IsOpen U ∧ (0 : CartanSubspace) ∈ U ∧
        ∀ v ∈ U, f m v ∈ specialLinearIntSubgroup 3 → v = 0 := fun m ↦ by
    by_cases hm0 : f m 0 ∈ specialLinearIntSubgroup 3
    · obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp
        (isOpen_discrete ({(⟨f m 0, hm0⟩ : specialLinearIntSubgroup 3)} :
          Set (specialLinearIntSubgroup 3)))
      have hf0W : f m 0 ∈ W := by
        change (⟨f m 0, hm0⟩ : specialLinearIntSubgroup 3) ∈ Subtype.val ⁻¹' W; rw [hW_eq]; rfl
      refine ⟨f m ⁻¹' W, hW_open.preimage (hf_cont m), hf0W, fun v hvW hfv ↦ ?_⟩
      have hmem : (⟨f m v, hfv⟩ : specialLinearIntSubgroup 3) ∈ Subtype.val ⁻¹' W := hvW
      rw [hW_eq, Set.mem_singleton_iff] at hmem
      have heq : f m v = f m 0 := congrArg Subtype.val hmem
      dsimp only [f] at heq; rw [cartanExp_zero, Subgroup.coe_one, mul_one] at heq
      have hmul : (m : SL(3, ℝ)) * (cartanExp v : SL(3, ℝ)) = (m : SL(3, ℝ)) * 1 := by
        simpa [mul_assoc] using congrArg (fun x ↦ g * x * g⁻¹) heq
      exact cartanExp_injective (Subtype.ext (by
        rw [cartanExp_zero, Subgroup.coe_one]; exact mul_left_cancel hmul))
    · exact ⟨f m ⁻¹' (specialLinearIntSubgroup 3 : Set SL(3, ℝ))ᶜ,
        (isClosed_specialLinearIntSubgroup 3).isOpen_compl.preimage (hf_cont m), hm0,
        fun _ hv hfv ↦ (hv hfv).elim⟩
  choose U hU_open h0U hU_zero using hexU; refine ⟨eq_bot_of_singletons_open fun p₀ : P ↦ ?_⟩
  have hopen : IsOpen ((fun x : P ↦ x.1 - p₀.1) ⁻¹' (⋂ m, U m)) :=
    (isOpen_iInter_of_finite hU_open).preimage (continuous_subtype_val.sub continuous_const)
  have hset : ((fun x : P ↦ x.1 - p₀.1) ⁻¹' (⋂ m, U m)) = {p₀} := by
    ext x; simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ Subtype.ext (sub_eq_zero.mp ?_), fun hx ↦ hx ▸ fun m ↦ by simpa using h0U m⟩
    rcases weylMk_eq_iff.mp (posDiag_smul_weylMk (cartanExp (x.1 - p₀.1)) g ▸
      mem_weylOrbitPeriods_orbit_iff.mp (P.sub_mem x.2 p₀.2)) with ⟨m, γ, hγ⟩
    refine hU_zero m (x.1 - p₀.1) (hx m) ((mem_specialLinearIntSubgroup_iff _).mpr ⟨γ, ?_⟩)
    dsimp only [f]
    rw [show g⁻¹ * ((m : SL(3, ℝ)) * (cartanExp (x.1 - p₀.1) : SL(3, ℝ))) * g =
      g⁻¹ * ((m : SL(3, ℝ)) * ((cartanExp (x.1 - p₀.1) : SL(3, ℝ)) * g)) by group, hγ]; group
  rwa [hset] at hopen
/-- Discrete topology instance on `weylOrbitPeriods` of any $A$-orbit. -/
instance instDiscreteTopologyWeylOrbitPeriodsOrbit (z₀ : WeylChamberSpace) :
    DiscreteTopology (weylOrbitPeriods (MulAction.orbit posDiagSubgroup z₀)) :=
  discreteTopology_weylOrbitPeriods_orbit z₀

/-- Every $A$-orbit in `SL3Quotient` has a discrete period subgroup in $\mathfrak{a}$. -/
theorem discreteTopology_sl3OrbitPeriods_orbit (x₀ : SL3Quotient) :
    DiscreteTopology (sl3OrbitPeriods (MulAction.orbit posDiagSubgroup x₀)) :=
  let hmem := fun y : sl3OrbitPeriods (MulAction.orbit posDiagSubgroup x₀) ↦
    sl3OrbitPeriods_orbit_le_weylOrbitPeriods x₀ y.2
  DiscreteTopology.of_continuous_injective
    (f := fun y ↦ (⟨y.1, hmem y⟩ :
      weylOrbitPeriods (MulAction.orbit posDiagSubgroup (toWeylChamberSpace x₀))))
    (continuous_subtype_val.subtype_mk hmem) (fun _ _ hab ↦ Subtype.ext (congrArg
      (Subtype.val : weylOrbitPeriods
        (MulAction.orbit posDiagSubgroup (toWeylChamberSpace x₀)) → CartanSubspace) hab))
/-- Discrete topology instance on `sl3OrbitPeriods` of any $A$-orbit. -/
instance instDiscreteTopologySL3OrbitPeriodsOrbit (x₀ : SL3Quotient) :
    DiscreteTopology (sl3OrbitPeriods (MulAction.orbit posDiagSubgroup x₀)) :=
  discreteTopology_sl3OrbitPeriods_orbit x₀

/-- A subset $F \subseteq M \backslash \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$ is a
*periodic torus* if $F$ is an $A$-orbit whose period subgroup is a discrete full lattice. -/
def IsPeriodicWeylTorus (F : Set WeylChamberSpace) : Prop :=
  (∃ z₀ : WeylChamberSpace, F = MulAction.orbit posDiagSubgroup z₀) ∧
    ∃ h : DiscreteTopology (weylOrbitPeriods F), @IsZLattice ℝ _ _ _ _ (weylOrbitPeriods F) h
theorem isPeriodicWeylTorus_def (F : Set WeylChamberSpace) :
    IsPeriodicWeylTorus F = ((∃ z₀ : WeylChamberSpace, F = MulAction.orbit posDiagSubgroup z₀) ∧
      ∃ h : DiscreteTopology (weylOrbitPeriods F), @IsZLattice ℝ _ _ _ _ (weylOrbitPeriods F) h) :=
  by rw [IsPeriodicWeylTorus]
@[simp, grind =] theorem isPeriodicWeylTorus_orbit_iff {z₀ : WeylChamberSpace} :
    IsPeriodicWeylTorus (MulAction.orbit posDiagSubgroup z₀) ↔
      IsZLattice ℝ (weylOrbitPeriods (MulAction.orbit posDiagSubgroup z₀)) :=
  ⟨fun ⟨_, _, hL⟩ ↦ ⟨hL.span_top⟩, fun hL ↦ ⟨⟨z₀, rfl⟩, inferInstance, hL⟩⟩

/-- A subset $F \subseteq \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$ is a *periodic
torus* if $F$ is an $A$-orbit whose period subgroup is a discrete full lattice. -/
def IsPeriodicSL3Torus (F : Set SL3Quotient) : Prop :=
  (∃ x₀ : SL3Quotient, F = MulAction.orbit posDiagSubgroup x₀) ∧
    ∃ h : DiscreteTopology (sl3OrbitPeriods F), @IsZLattice ℝ _ _ _ _ (sl3OrbitPeriods F) h
theorem isPeriodicSL3Torus_def (F : Set SL3Quotient) :
    IsPeriodicSL3Torus F = ((∃ x₀ : SL3Quotient, F = MulAction.orbit posDiagSubgroup x₀) ∧
      ∃ h : DiscreteTopology (sl3OrbitPeriods F), @IsZLattice ℝ _ _ _ _ (sl3OrbitPeriods F) h) :=
  by rw [IsPeriodicSL3Torus]
@[simp, grind =] theorem isPeriodicSL3Torus_orbit_iff {x₀ : SL3Quotient} :
    IsPeriodicSL3Torus (MulAction.orbit posDiagSubgroup x₀) ↔
      IsZLattice ℝ (sl3OrbitPeriods (MulAction.orbit posDiagSubgroup x₀)) :=
  ⟨fun ⟨_, _, hL⟩ ↦ ⟨hL.span_top⟩, fun hL ↦ ⟨⟨x₀, rfl⟩, inferInstance, hL⟩⟩

private lemma span_eq_top_of_bounded_dist {P : Submodule ℤ CartanSubspace} {R : ℝ} (hR : 0 ≤ R)
    (hdist : ∀ v : CartanSubspace, ∃ p ∈ P, ‖v - p‖ ≤ R) :
    Submodule.span ℝ (P : Set CartanSubspace) = ⊤ := by
  let W : Submodule ℝ CartanSubspace := Submodule.span ℝ (P : Set CartanSubspace)
  have horth : Wᗮ = ⊥ := (Submodule.eq_bot_iff Wᗮ).mpr fun u hu ↦ by
    by_contra hu0; have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let t : ℝ := (R + 1) / ‖u‖; obtain ⟨p, hpP, hpR⟩ := hdist (t • u)
    have hinner : @inner ℝ CartanSubspace _ (t • u) p = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span hpP) (Wᗮ.smul_mem t hu)
    have hpyth : ‖t • u‖ ^ 2 ≤ ‖t • u - p‖ ^ 2 := by
      rw [norm_sub_sq_real, hinner]; nlinarith [sq_nonneg ‖p‖]
    have htu_norm : ‖t • u‖ = R + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hnorm)]
      exact div_mul_cancel₀ (R + 1) hnorm.ne'
    rw [htu_norm] at hpyth; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hpR 2]
  have hsup := W.isCompl_orthogonal.sup_eq_top; rwa [horth, sup_bot_eq] at hsup

private lemma isZLattice_periods_iff_isCompact_orbit {X : Type*} [TopologicalSpace X] [T2Space X]
    [MulAction posDiagSubgroup X] [ContinuousSMul posDiagSubgroup X] (x₀ : X)
    (P : Submodule ℤ CartanSubspace) [DiscreteTopology P]
    (hP : ∀ v : CartanSubspace, v ∈ P ↔ cartanExp v • x₀ = x₀) :
    IsZLattice ℝ P ↔ IsCompact (MulAction.orbit posDiagSubgroup x₀) := by
  let φ : CartanSubspace → X := fun v ↦ cartanExp v • x₀
  have hφ_cont : Continuous φ := continuous_cartanExp.smul continuous_const
  constructor
  · intro _; classical
    let b₀ := Module.Free.chooseBasis ℤ P; let ι := Module.Free.ChooseBasisIndex ℤ P
    let B : Module.Basis ι ℝ CartanSubspace := b₀.ofZLatticeBasis ℝ P
    let cube : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    let g : (ι → ℝ) → CartanSubspace := fun t ↦ ∑ i, t i • B i
    have hg_sum : ∀ s : Finset ι, Continuous (fun t : ι → ℝ ↦ ∑ i ∈ s, t i • B i) :=
      Finset.induction continuous_const fun i s hi ih ↦ by
        have hadd : Continuous (fun t : ι → ℝ ↦ t i • B i + ∑ j ∈ s, t j • B j) :=
          ((continuous_apply i).smul continuous_const).add ih
        simpa only [Finset.sum_insert hi] using hadd
    have horbit_eq : MulAction.orbit posDiagSubgroup x₀ = (φ ∘ g) '' cube := by
      ext y; simp only [MulAction.mem_orbit_iff, Set.mem_image, Function.comp_apply]
      refine ⟨?_, fun ⟨t, _, ht⟩ ↦ ht ▸ ⟨cartanExp (g t), rfl⟩⟩
      rintro ⟨a, rfl⟩; obtain ⟨v, rfl⟩ := cartanExp_surjective a
      let t : ι → ℝ := fun i ↦ Int.fract (B.repr v i)
      let p : CartanSubspace := ∑ i, ⌊B.repr v i⌋ • (b₀ i : CartanSubspace)
      have hp : p ∈ P := Submodule.sum_mem P fun i _ ↦ P.smul_mem _ (b₀ i).2
      have hv_eq : g t + p = v := by
        calc g t + p = ∑ i, (Int.fract (B.repr v i) + (⌊B.repr v i⌋ : ℝ)) • B i := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [add_smul, Int.cast_smul_eq_zsmul, b₀.ofZLatticeBasis_apply ℝ P i]
          _ = ∑ i, (B.repr v i) • B i := Finset.sum_congr rfl fun _ _ ↦ by rw [Int.fract_add_floor]
          _ = v := B.sum_repr v
      refine ⟨t, fun _ _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      dsimp only [φ]; rw [← hv_eq, cartanExp_add, mul_smul, (hP p).mp hp]
    rw [horbit_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (hφ_cont.comp (hg_sum Finset.univ))
  · intro hcomp; let F := MulAction.orbit posDiagSubgroup x₀
    have : CompactSpace F := isCompact_iff_compactSpace.mp hcomp
    have : Nonempty F := ⟨⟨x₀, MulAction.mem_orbit_self x₀⟩⟩
    let φ₀ : CartanSubspace → F := fun v ↦ ⟨φ v, cartanExp v, rfl⟩
    have hφ₀_cont : Continuous φ₀ := hφ_cont.subtype_mk _
    have hφ₀_surj : Surjective φ₀ := fun ⟨_, a, ha⟩ ↦
      let ⟨v, hv⟩ := cartanExp_surjective a; ⟨v, Subtype.ext (hv ▸ ha)⟩
    have hsmul_mem (w : CartanSubspace) (z : F) : cartanExp w • z.1 ∈ F := by
      rcases z.2 with ⟨a, ha⟩; exact ⟨cartanExp w * a, by dsimp only at ha ⊢; rw [mul_smul, ha]⟩
    let τ (w : CartanSubspace) : F ≃ₜ F :=
      { toFun := fun z ↦ ⟨cartanExp w • z.1, hsmul_mem w z⟩
        invFun := fun z ↦ ⟨cartanExp (-w) • z.1, hsmul_mem (-w) z⟩
        left_inv := fun z ↦ Subtype.ext <| by
          dsimp only; rw [← mul_smul, ← cartanExp_add, neg_add_cancel, cartanExp_zero, one_smul]
        right_inv := fun z ↦ Subtype.ext <| by
          dsimp only; rw [← mul_smul, ← cartanExp_add, add_neg_cancel, cartanExp_zero, one_smul]
        continuous_toFun := (continuous_const.smul continuous_subtype_val).subtype_mk (hsmul_mem w)
        continuous_invFun :=
          (continuous_const.smul continuous_subtype_val).subtype_mk (hsmul_mem (-w)) }
    have hτ_apply (w b : CartanSubspace) : τ w (φ₀ b) = φ₀ (w + b) := by
      apply Subtype.ext; change cartanExp w • (cartanExp b • x₀) = cartanExp (w + b) • x₀
      rw [cartanExp_add, mul_smul]
    let C : ℕ → Set F := fun n ↦ φ₀ '' Metric.closedBall (0 : CartanSubspace) n
    have hC_closed (n : ℕ) : IsClosed (C n) :=
      ((isCompact_closedBall (0 : CartanSubspace) n).image hφ₀_cont).isClosed
    have hC_univ : (⋃ n : ℕ, C n) = Set.univ := Set.eq_univ_of_forall fun z ↦ by
      obtain ⟨v, rfl⟩ := hφ₀_surj z; obtain ⟨n, hn⟩ := exists_nat_ge ‖v‖
      exact Set.mem_iUnion.mpr ⟨n, v, Metric.mem_closedBall.mpr (by simpa using hn), rfl⟩
    obtain ⟨N, z₁, hz₁⟩ := nonempty_interior_of_iUnion_of_closed hC_closed hC_univ
    obtain ⟨v₁, rfl⟩ := hφ₀_surj z₁
    have hcov : (Set.univ : Set F) ⊆ ⋃ w : CartanSubspace, (τ w) '' interior (C N) := fun z _ ↦ by
      obtain ⟨v, rfl⟩ := hφ₀_surj z
      exact Set.mem_iUnion.mpr ⟨v - v₁, φ₀ v₁, hz₁, by rw [hτ_apply, sub_add_cancel]⟩
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
      (fun w : CartanSubspace ↦ (τ w) '' interior (C N))
      (fun w ↦ (τ w).isOpenMap _ isOpen_interior) hcov
    let R : ℝ := (∑ w ∈ S, ‖w‖) + N
    have hR : 0 ≤ R := add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg N)
    refine ⟨span_eq_top_of_bounded_dist hR fun v ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hS (Set.mem_univ (φ₀ v))) with ⟨w, hwS, y, hyU, hy_eq⟩
    rcases interior_subset hyU with ⟨b, hbB, rfl⟩
    have hexp_eq : cartanExp (w + b) • x₀ = cartanExp v • x₀ :=
      congrArg Subtype.val ((hτ_apply w b).symm.trans hy_eq)
    refine ⟨v - (w + b), ?_, ?_⟩
    · rw [hP, cartanExp_sub, posDiag_mul_comm, mul_smul, ← hexp_eq, inv_smul_smul]
    · have hb_norm : ‖b‖ ≤ N := by simpa using Metric.mem_closedBall.mp hbB
      have hw_norm : ‖w‖ ≤ ∑ u ∈ S, ‖u‖ := Finset.single_le_sum (fun u _ ↦ norm_nonneg u) hwS
      rw [sub_sub_cancel]; linarith [norm_add_le w b]

/-- An $A$-orbit in `WeylChamberSpace` has a full discrete period lattice iff it is compact. -/
theorem isPeriodicWeylTorus_orbit_iff_isCompact (z₀ : WeylChamberSpace) :
    IsPeriodicWeylTorus (MulAction.orbit posDiagSubgroup z₀) ↔
      IsCompact (MulAction.orbit posDiagSubgroup z₀) :=
  isPeriodicWeylTorus_orbit_iff.trans <| isZLattice_periods_iff_isCompact_orbit z₀
    (weylOrbitPeriods (MulAction.orbit posDiagSubgroup z₀)) fun _ ↦ mem_weylOrbitPeriods_orbit_iff

/-- An $A$-orbit in `SL3Quotient` has a full discrete period lattice iff it is compact. -/
theorem isPeriodicSL3Torus_orbit_iff_isCompact (x₀ : SL3Quotient) :
    IsPeriodicSL3Torus (MulAction.orbit posDiagSubgroup x₀) ↔
      IsCompact (MulAction.orbit posDiagSubgroup x₀) := by
  have : ContinuousSMul posDiagSubgroup SL3Quotient :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  exact isPeriodicSL3Torus_orbit_iff.trans <| isZLattice_periods_iff_isCompact_orbit x₀
    (sl3OrbitPeriods (MulAction.orbit posDiagSubgroup x₀)) fun _ ↦ mem_sl3OrbitPeriods_orbit_iff

/-- Shape $[\mathrm{P}(F)] \in \mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$ of a
periodic torus $F$ in `WeylChamberSpace`. -/
def weylTorusShape (F : Set WeylChamberSpace) (hF : IsPeriodicWeylTorus F) :
    SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 :=
  @cartanLatticeShape (weylOrbitPeriods F) hF.2.choose hF.2.choose_spec
/-- Rewrites `weylTorusShape` as `cartanLatticeShape L` when `weylOrbitPeriods F = L`. -/
theorem weylTorusShape_eq_cartanLatticeShape {F : Set WeylChamberSpace} (hF : IsPeriodicWeylTorus F)
    (L : Submodule ℤ CartanSubspace) [DiscreteTopology L] [IsZLattice ℝ L]
    (hEq : weylOrbitPeriods F = L) : weylTorusShape F hF = cartanLatticeShape L := by
  rw [weylTorusShape]; subst hEq; rfl

/-- Shape $[\mathrm{P}(F)] \in \mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$ of a
periodic torus $F$ in `SL3Quotient`. -/
def sl3TorusShape (F : Set SL3Quotient) (hF : IsPeriodicSL3Torus F) :
    SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 :=
  @cartanLatticeShape (sl3OrbitPeriods F) hF.2.choose hF.2.choose_spec
/-- Rewrites `sl3TorusShape` as `cartanLatticeShape L` when `sl3OrbitPeriods F = L`. -/
theorem sl3TorusShape_eq_cartanLatticeShape {F : Set SL3Quotient} (hF : IsPeriodicSL3Torus F)
    (L : Submodule ℤ CartanSubspace) [DiscreteTopology L] [IsZLattice ℝ L]
    (hEq : sl3OrbitPeriods F = L) : sl3TorusShape F hF = cartanLatticeShape L := by
  rw [sl3TorusShape]; subst hEq; rfl

/-! ### 2. Oriented basis matrices, unimodular normalization, and integral unit representation -/

private lemma cartanExp_coe_eq_diagonal (v : CartanSubspace) :
    ((cartanExp v : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun k ↦ Real.exp ((v : EuclideanSpace ℝ (Fin 3)) k)) := by
  ext r s; exact cartanExp_coe_apply v r s
private lemma sl3_coe_eq_diagonal {g : SL(3, ℝ)}
    (hg : ∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) :
    (g : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal (fun k ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) k k) :=
  Matrix.ext fun i j ↦ if hij : i = j then hij ▸ by simp
    else (hg i j hij).trans (Matrix.diagonal_apply_ne _ hij).symm
private lemma sl3_diag_prod_eq_one {g : SL(3, ℝ)}
    (hg : ∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) :
    (g : Matrix (Fin 3) (Fin 3) ℝ) 0 0 * (g : Matrix (Fin 3) (Fin 3) ℝ) 1 1 *
      (g : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by
  have hd : (g : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := g.2
  rwa [sl3_coe_eq_diagonal hg, Matrix.det_diagonal, Fin.prod_univ_three] at hd
private lemma sl3_diag_ne_zero {g : SL(3, ℝ)}
    (hg : ∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) (i : Fin 3) :
    (g : Matrix (Fin 3) (Fin 3) ℝ) i i ≠ 0 := by
  have hprod : ∏ k : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℝ) k k ≠ 0 := by
    rw [Fin.prod_univ_three, sl3_diag_prod_eq_one hg]; exact one_ne_zero
  exact (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
private lemma sl3_inv_coe_eq_diagonal' {g : SL(3, ℝ)}
    (hg : ∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) :
    ((g⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun k ↦ ((g : Matrix (Fin 3) (Fin 3) ℝ) k k)⁻¹) := by
  have hmul : (g : Matrix (Fin 3) (Fin 3) ℝ) *
      Matrix.diagonal (fun k ↦ ((g : Matrix (Fin 3) (Fin 3) ℝ) k k)⁻¹) = 1 := by
    nth_rw 1 [sl3_coe_eq_diagonal hg]; rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j; · subst hij; simp [sl3_diag_ne_zero hg i]
    · simp [hij]
  have hl : ((g⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    exact_mod_cast congrArg Subtype.val (inv_mul_cancel g)
  calc ((g⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ)
      = ((g⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) * ((g : Matrix (Fin 3) (Fin 3) ℝ) *
          Matrix.diagonal (fun k ↦ ((g : Matrix (Fin 3) (Fin 3) ℝ) k k)⁻¹)) := by
        rw [hmul, Matrix.mul_one]
    _ = Matrix.diagonal (fun k ↦ ((g : Matrix (Fin 3) (Fin 3) ℝ) k k)⁻¹) := by
        rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
private def allDiagSubgroup : Subgroup SL(3, ℝ) where
  carrier := {g : SL(3, ℝ) | ∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0}
  one_mem' := fun i j hij ↦ by simp [hij]
  mul_mem' := fun {g h} hg hh i j hij ↦ by
    change ((g : Matrix (Fin 3) (Fin 3) ℝ) * (h : Matrix (Fin 3) (Fin 3) ℝ)) i j = 0
    rw [sl3_coe_eq_diagonal hg, sl3_coe_eq_diagonal hh, Matrix.diagonal_mul_diagonal]; simp [hij]
  inv_mem' := fun {g} hg i j hij ↦ by rw [sl3_inv_coe_eq_diagonal' hg]; simp [hij]
private lemma exists_signDiag_of_prod_eq_one {d : Fin 3 → ℝ} (hprod : d 0 * d 1 * d 2 = 1) :
    ∃ m : signDiagSubgroup,
      ∀ i : Fin 3, ((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) i i * |d i| = d i := by
  have hne : ∀ i : Fin 3, d i ≠ 0 := fun i ↦ by
    have hp : ∏ k : Fin 3, d k ≠ 0 := by rw [Fin.prod_univ_three, hprod]; exact one_ne_zero
    exact (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
  let ε : Fin 3 → ℝ := fun i ↦ if 0 < d i then 1 else -1
  have hε_sign : ∀ i : Fin 3, ε i = 1 ∨ ε i = -1 := fun i ↦ by dsimp only [ε]; split_ifs <;> simp
  have hε_mul : ∀ i : Fin 3, ε i * |d i| = d i := fun i ↦ by
    dsimp only [ε]; rcases (hne i).lt_or_gt with hlt | hgt
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hlt.not_gt h).elim), abs_of_neg hlt]; ring
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hgt).elim), abs_of_pos hgt, one_mul]
  have hε_prod : ε 0 * ε 1 * ε 2 = 1 := by
    have h1 : (ε 0 * |d 0|) * (ε 1 * |d 1|) * (ε 2 * |d 2|) = 1 := by
      rwa [hε_mul 0, hε_mul 1, hε_mul 2]
    have h2 : |d 0| * |d 1| * |d 2| = 1 := by rw [← abs_mul, ← abs_mul, hprod, abs_one]
    linear_combination h1 - (ε 0 * ε 1 * ε 2) * h2
  refine ⟨mkSignDiag ε hε_sign hε_prod, fun i ↦ ?_⟩
  rw [mkSignDiag_coe_apply, Matrix.diagonal_apply_eq]; exact hε_mul i

/-- An element of $\mathrm{SL}(3, \mathbb{R})$ lies in $M A$ (`signDiagSubgroup ⊔ posDiagSubgroup`)
if and only if it is diagonal. -/
theorem mem_signDiag_sup_posDiag_iff {g : SL(3, ℝ)} :
    g ∈ signDiagSubgroup ⊔ posDiagSubgroup ↔
      ∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0 := by
  have hle : signDiagSubgroup ⊔ posDiagSubgroup ≤ allDiagSubgroup :=
    sup_le (fun _ hx ↦ (mem_signDiagSubgroup_iff.mp hx).1)
      (fun _ hx ↦ (mem_posDiagSubgroup_iff.mp hx).1)
  refine ⟨fun hg ↦ hle hg, fun hg ↦ ?_⟩
  let d : Fin 3 → ℝ := fun i ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) i i
  have hdet : d 0 * d 1 * d 2 = 1 := sl3_diag_prod_eq_one hg
  obtain ⟨m, hm_mul⟩ := exists_signDiag_of_prod_eq_one hdet
  let a : posDiagSubgroup := mkPosDiag (fun i ↦ |d i|)
    (fun i ↦ abs_pos.mpr (sl3_diag_ne_zero hg i)) (by rw [← abs_mul, ← abs_mul, hdet, abs_one])
  have hma : (m : SL(3, ℝ)) * (a : SL(3, ℝ)) = g := by
    apply SpecialLinearGroup.ext; intro i j
    change (((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) *
      ((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ)) i j = (g : Matrix (Fin 3) (Fin 3) ℝ) i j
    have ha_eq : ((a : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal (fun k ↦ |d k|) := by ext r s; exact mkPosDiag_coe_apply _ _ _ r s
    rw [sl3_coe_eq_diagonal (mem_signDiagSubgroup_iff.mp m.2).1, ha_eq, sl3_coe_eq_diagonal hg,
      Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j; · subst hij; simp [d, hm_mul i]
    · simp [hij]
  exact hma ▸ mul_mem (Subgroup.mem_sup_left m.2) (Subgroup.mem_sup_right a.2)

private lemma eq_one_of_isUnit_cast_pos {n : ℤ} (hu : IsUnit n) (hpos : 0 < (n : ℝ)) : n = 1 := by
  rcases Int.isUnit_iff.mp hu with rfl | rfl; · rfl
  norm_num at hpos
private lemma cubicDiagEmbed_eq_diagonal {K : Type*} [Field K] (σ : Fin 3 ≃ (K →+* ℝ)) (x : K) :
    cubicDiagEmbed σ x = Matrix.diagonal (fun k ↦ σ k x) := Matrix.ext (cubicDiagEmbed_apply σ x)

section OrderBasis
variable {K : Type*} [Field K] [NumberField K]

private lemma realEmbed_sum_zsmul (τ : K →+* ℝ) {O : NumberFieldOrder K} {ι : Type*}
    (s : Finset ι) (c : ι → ℤ) (v : ι → O.toSubalgebra) :
    τ (((∑ k ∈ s, c k • v k : O.toSubalgebra) : K)) = ∑ k ∈ s, (c k : ℝ) * τ (v k : K) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih => rw [Finset.sum_cons, Finset.sum_cons, Subalgebra.coe_add, map_add,
      SetLike.val_smul_of_tower, zsmul_eq_mul, map_mul, map_intCast, ih]

/-- Column matrix $(\sigma(b_0), \sigma(b_1), \sigma(b_2))$ of a $\mathbb{Z}$-basis $b$ of `O`. -/
def orderBasisMatrix (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ σ i (b j : K)
@[simp, grind =] theorem orderBasisMatrix_apply (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (i j : Fin 3) :
    orderBasisMatrix σ b i j = σ i (b j : K) := by rw [orderBasisMatrix]
theorem orderBasisMatrix_def (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) :
    orderBasisMatrix σ b = fun i j ↦ σ i (b j : K) := by ext i j; exact orderBasisMatrix_apply ..

/-- The squared determinant of `orderBasisMatrix σ b` equals `O.discr`. -/
theorem det_orderBasisMatrix_sq (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) :
    (orderBasisMatrix σ b).det ^ 2 = (O.discr : ℝ) := by
  let bℚ : Module.Basis (Fin 3) ℚ K := b.localizationLocalization ℚ ℤ⁰ K
  have hK : Module.finrank ℚ K = 3 := by rw [Module.finrank_eq_card_basis bℚ, Fintype.card_fin]
  let φ : Fin 3 → (K →ₐ[ℚ] ℂ) := fun i ↦ (Complex.ofRealHom.comp (σ i)).toRatAlgHom
  have hφ_bij : Bijective φ := by rw [Fintype.bijective_iff_injective_and_card]; exact
    ⟨fun i j hij ↦ σ.injective (RingHom.ext fun x ↦
      Complex.ofReal_injective (AlgHom.congr_fun hij x)),
      by rw [Fintype.card_fin, AlgHom.card ℚ K ℂ, hK]⟩
  let eℂ : Fin 3 ≃ (K →ₐ[ℚ] ℂ) := Equiv.ofBijective φ hφ_bij
  have hdiscrℚ : Algebra.discr ℚ bℚ = (O.discr : ℚ) := by
    rw [Algebra.discr_localizationLocalization ℤ ℤ⁰ K b, O.discr_eq_discr b, eq_intCast]
  apply Complex.ofReal_injective
  have hdiscrℂ := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bℚ eℂ
  rw [hdiscrℚ, eq_ratCast, Rat.cast_intCast] at hdiscrℂ
  have hmat : Algebra.embeddingsMatrixReindex ℚ ℂ bℚ eℂ =
      (orderBasisMatrix σ b)ᵀ.map Complex.ofRealHom := by
    ext i j; simp [Algebra.embeddingsMatrixReindex, bℚ, eℂ, φ, orderBasisMatrix_apply]
  rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose] at hdiscrℂ
  simpa using hdiscrℂ.symm
private lemma det_orderBasisMatrix_ne_zero (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) : (orderBasisMatrix σ b).det ≠ 0 := fun h0 ↦
  O.discr_ne_zero (Int.cast_eq_zero.mp
    ((det_orderBasisMatrix_sq σ b).symm.trans (by rw [h0, zero_pow two_ne_zero])))

/-- A $\mathbb{Z}$-basis $b$ of `O` is *oriented* if `(orderBasisMatrix σ b).det > 0`. -/
def IsOrientedOrderBasis (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) : Prop := 0 < (orderBasisMatrix σ b).det
@[simp, grind =] theorem isOrientedOrderBasis_iff (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) :
    IsOrientedOrderBasis σ b ↔ 0 < (orderBasisMatrix σ b).det := by rw [IsOrientedOrderBasis]

/-- Every order `O` in a cubic field with three real embeddings admits an oriented `ℤ`-basis. -/
theorem exists_oriented_order_basis (hK : Module.finrank ℚ K = 3) (σ : Fin 3 ≃ (K →+* ℝ))
    (O : NumberFieldOrder K) :
    ∃ b : Module.Basis (Fin 3) ℤ O.toSubalgebra, IsOrientedOrderBasis σ b := by
  let b₀ := Module.Free.chooseBasis ℤ O.toSubalgebra
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ O.toSubalgebra) = 3 := by
    rw [← Module.finrank_eq_card_basis (b₀.localizationLocalization ℚ ℤ⁰ K), hK]
  let b₁ : Module.Basis (Fin 3) ℤ O.toSubalgebra := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  rcases (det_orderBasisMatrix_ne_zero σ b₁).lt_or_gt with hneg | hpos
  · let b₂ : Module.Basis (Fin 3) ℤ O.toSubalgebra := b₁.reindex (Equiv.swap (0 : Fin 3) 1)
    have hswap : (orderBasisMatrix σ b₂).det = -(orderBasisMatrix σ b₁).det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [b₂, orderBasisMatrix_apply, Module.Basis.reindex_apply]
      rw [show (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 by decide,
        show (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 by decide,
        show (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 by decide]; ring
    exact ⟨b₂, (isOrientedOrderBasis_iff σ b₂).mpr (by linarith)⟩
  · exact ⟨b₁, hpos⟩

/-- Scaling `orderBasisMatrix σ b` by `(O.discr : ℝ) ^ (-1/3)` gives determinant `< 1`. -/
theorem errata_eq_def_hy_det_lt_one [IsTotallyReal K] (hK : Module.finrank ℚ K = 3)
    (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    (((O.discr : ℝ) ^ (-(1 / 3 : ℝ))) • orderBasisMatrix σ b).det < 1 := by
  have h21 : (21 : ℝ) ≤ (O.discr : ℝ) := by exact_mod_cast O.twenty_one_le_discr_of_cubic hK
  have hD_pos : 0 < (O.discr : ℝ) := by linarith
  have hpow3 : (((O.discr : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3) = ((O.discr : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num; exact Real.rpow_neg_one _
  have hdet_eq : (((O.discr : ℝ) ^ (-(1 / 3 : ℝ))) • orderBasisMatrix σ b).det =
      ((O.discr : ℝ))⁻¹ * (orderBasisMatrix σ b).det := by
    rw [Matrix.det_smul, Fintype.card_fin, hpow3]
  have hpos : 0 < ((O.discr : ℝ))⁻¹ * (orderBasisMatrix σ b).det := mul_pos (inv_pos.mpr hD_pos) hb
  have hsq_lt : (((O.discr : ℝ))⁻¹ * (orderBasisMatrix σ b).det) ^ 2 < 1 := by
    rw [mul_pow, det_orderBasisMatrix_sq σ b, inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos hD_pos)]
    nlinarith
  rw [hdet_eq]; nlinarith
/-- Equation `eq-def-h_y` errata: scaling by `(O.discr : ℝ) ^ (-1/3)` gives determinant `≠ 1`. -/
theorem errata_eq_def_hy_det_ne_one [IsTotallyReal K] (hK : Module.finrank ℚ K = 3)
    (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    (((O.discr : ℝ) ^ (-(1 / 3 : ℝ))) • orderBasisMatrix σ b).det ≠ 1 :=
  (errata_eq_def_hy_det_lt_one hK σ b hb).ne

/-- Unimodular basis matrix $h_b = \mathrm{disc}(\mathcal{O})^{-1/6} B_b \in
\mathrm{SL}(3, \mathbb{R})$ of an oriented $\mathbb{Z}$-basis $b$ of $\mathcal{O}$. -/
def orderBasisSL3 (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) : SL(3, ℝ) :=
  ⟨((O.discr : ℝ) ^ (-(1 / 6 : ℝ))) • orderBasisMatrix σ b, by
    have hdet_pos : 0 < (orderBasisMatrix σ b).det := hb
    rw [Matrix.det_smul, Fintype.card_fin, ← det_orderBasisMatrix_sq σ b,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hdet_pos.le, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul hdet_pos.le]
    norm_num; rw [Real.rpow_neg_one, inv_mul_cancel₀ hdet_pos.ne']⟩
theorem orderBasisSL3_coe (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    (orderBasisSL3 σ b hb : Matrix (Fin 3) (Fin 3) ℝ) =
      ((O.discr : ℝ) ^ (-(1 / 6 : ℝ))) • orderBasisMatrix σ b := by rw [orderBasisSL3]
@[simp, grind =] theorem orderBasisSL3_coe_apply (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) (i j : Fin 3) :
    (orderBasisSL3 σ b hb : Matrix (Fin 3) (Fin 3) ℝ) i j =
      (O.discr : ℝ) ^ (-(1 / 6 : ℝ)) * σ i (b j : K) := by rw [orderBasisSL3]; rfl
/-- Expresses `orderBasisSL3 σ b hb` via `(det B_b)^{-1/3} • B_b`. -/
theorem orderBasisSL3_coe_eq_det_rpow (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    (orderBasisSL3 σ b hb : Matrix (Fin 3) (Fin 3) ℝ) =
      ((orderBasisMatrix σ b).det ^ (-(1 / 3 : ℝ))) • orderBasisMatrix σ b := by
  have hdet_pos : 0 < (orderBasisMatrix σ b).det := hb
  rw [orderBasisSL3_coe, ← det_orderBasisMatrix_sq σ b, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hdet_pos.le]; norm_num

/-- Two oriented `ℤ`-bases have `orderBasisSL3` matrices differing on the right by `SL(3, ℤ)`. -/
theorem exists_sl3_int_mul_orderBasisSL3 (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b₁ b₂ : Module.Basis (Fin 3) ℤ O.toSubalgebra)
    (hb₁ : IsOrientedOrderBasis σ b₁) (hb₂ : IsOrientedOrderBasis σ b₂) :
    ∃ γ : SL(3, ℤ), orderBasisSL3 σ b₂ hb₂ =
      orderBasisSL3 σ b₁ hb₁ * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ := by
  let M : Matrix (Fin 3) (Fin 3) ℤ := b₁.toMatrix b₂
  have hB_mul : orderBasisMatrix σ b₂ = orderBasisMatrix σ b₁ * M.map (Int.cast : ℤ → ℝ) := by
    ext i j; rw [Matrix.mul_apply, orderBasisMatrix_apply]
    have hσ := congrArg (fun x : O.toSubalgebra ↦ σ i (x : K)) (b₁.sum_repr (b₂ j))
    rw [realEmbed_sum_zsmul] at hσ; rw [← hσ]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [orderBasisMatrix_apply, Matrix.map_apply, M, Module.Basis.toMatrix_apply]; ring
  have hdet_unit : IsUnit M.det := isUnit_iff_exists_inv.mpr ⟨(b₂.toMatrix b₁).det, by
    rw [← Matrix.det_mul, b₁.toMatrix_mul_toMatrix_flip b₂, Matrix.det_one]⟩
  have hdet_pos : 0 < (M.det : ℝ) := by
    have hdetℝ := congrArg Matrix.det hB_mul
    have hmap_det : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) M).symm
    rw [Matrix.det_mul, hmap_det] at hdetℝ; exact pos_of_mul_pos_right (hdetℝ ▸ hb₂) hb₁.le
  refine ⟨⟨M, eq_one_of_isUnit_cast_pos hdet_unit hdet_pos⟩, ?_⟩; apply SpecialLinearGroup.ext
  intro i j; change (orderBasisSL3 σ b₂ hb₂ : Matrix (Fin 3) (Fin 3) ℝ) i j =
    ((orderBasisSL3 σ b₁ hb₁ : Matrix (Fin 3) (Fin 3) ℝ) * M.map (Int.cast : ℤ → ℝ)) i j
  rw [orderBasisSL3_coe, orderBasisSL3_coe, Matrix.smul_mul, ← hB_mul]
/-- The coset of `orderBasisSL3` in `SL3Quotient` is independent of the oriented basis. -/
theorem quotientMk_orderBasisSL3_eq (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b₁ b₂ : Module.Basis (Fin 3) ℤ O.toSubalgebra)
    (hb₁ : IsOrientedOrderBasis σ b₁) (hb₂ : IsOrientedOrderBasis σ b₂) :
    (QuotientGroup.mk (orderBasisSL3 σ b₁ hb₁) : SL3Quotient) =
      QuotientGroup.mk (orderBasisSL3 σ b₂ hb₂) := by
  obtain ⟨γ, hγ⟩ := exists_sl3_int_mul_orderBasisSL3 σ b₁ b₂ hb₁ hb₂
  rw [hγ, QuotientGroup.eq]; exact (mem_specialLinearIntSubgroup_iff _).mpr ⟨γ, by group⟩
/-- The double coset `weylMk (orderBasisSL3 σ b hb)` is independent of the oriented basis. -/
theorem weylMk_orderBasisSL3_eq (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b₁ b₂ : Module.Basis (Fin 3) ℤ O.toSubalgebra)
    (hb₁ : IsOrientedOrderBasis σ b₁) (hb₂ : IsOrientedOrderBasis σ b₂) :
    weylMk (orderBasisSL3 σ b₁ hb₁) = weylMk (orderBasisSL3 σ b₂ hb₂) := by
  rw [weylMk_def, weylMk_def, quotientMk_orderBasisSL3_eq σ b₁ b₂ hb₁ hb₂]

/-- Group homomorphism $\gamma_b : \mathcal{O}^\times \to \mathrm{GL}(3, \mathbb{Z})$ of unit
multiplication in basis $b$. -/
def orderUnitGL3 {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) : O.toSubalgebraˣ →* GL (Fin 3) ℤ :=
  Units.map (((LinearMap.toMatrixAlgEquiv b).toRingHom.comp
    (Algebra.lmul ℤ O.toSubalgebra).toRingHom).toMonoidHom)
@[simp, grind =] theorem orderUnitGL3_coe_apply {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (u : O.toSubalgebraˣ) (i j : Fin 3) :
    (orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ) i j = b.repr ((u : O.toSubalgebra) * b j) i := by
  rw [orderUnitGL3]; simp [LinearMap.toMatrixAlgEquiv_apply]
private lemma isUnit_det_orderUnitGL3 {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (u : O.toSubalgebraˣ) :
    IsUnit (orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ).det :=
  isUnit_iff_exists_inv.mpr ⟨(((orderUnitGL3 b u)⁻¹ : GL (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ).det, by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]⟩

/-- Intertwining relation $B_b \gamma_b(u) = \Psi_\sigma(u) B_b$. -/
theorem orderBasisMatrix_mul_orderUnitGL3 (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (u : O.toSubalgebraˣ) :
    orderBasisMatrix σ b * (orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) =
      cubicDiagEmbed σ (u : K) * orderBasisMatrix σ b := by
  ext i j
  rw [cubicDiagEmbed_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_apply, orderBasisMatrix_apply]
  have hσ := congrArg (fun x : O.toSubalgebra ↦ σ i (x : K))
    (b.sum_repr ((u : O.toSubalgebra) * b j))
  rw [realEmbed_sum_zsmul, Subalgebra.coe_mul, map_mul (σ i)] at hσ; rw [← hσ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [orderBasisMatrix_apply, Matrix.map_apply, orderUnitGL3_coe_apply]; ring
/-- Intertwining relation $h_b \gamma_b(u) = \Psi_\sigma(u) h_b$ for `orderBasisSL3`. -/
theorem orderBasisSL3_mul_orderUnitGL3 (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b)
    (u : O.toSubalgebraˣ) :
    (orderBasisSL3 σ b hb : Matrix (Fin 3) (Fin 3) ℝ) *
        (orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) =
      cubicDiagEmbed σ (u : K) * (orderBasisSL3 σ b hb : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [orderBasisSL3_coe, Matrix.smul_mul, orderBasisMatrix_mul_orderUnitGL3, Matrix.mul_smul]
private lemma order_unit_conj_coe (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b)
    (γ : SL(3, ℤ)) (u : O.toSubalgebraˣ)
    (hγu : (γ : Matrix (Fin 3) (Fin 3) ℤ) = (orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ)) :
    (((orderBasisSL3 σ b hb : SL(3, ℝ)) *
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * (orderBasisSL3 σ b hb)⁻¹ :
          SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) = cubicDiagEmbed σ (u : K) := by
  let h := orderBasisSL3 σ b hb; let γR := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  have hγR : (γR : Matrix (Fin 3) (Fin 3) ℝ) =
      (orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) := by
    ext i j; simpa [γR] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ (M i j : ℝ)) hγu
  have hinv_r : (h : Matrix (Fin 3) (Fin 3) ℝ) * ((h⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) =
      1 := by exact_mod_cast congrArg Subtype.val (mul_inv_cancel h)
  change ((h : Matrix (Fin 3) (Fin 3) ℝ) * (γR : Matrix (Fin 3) (Fin 3) ℝ)) *
    ((h⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) = cubicDiagEmbed σ (u : K)
  rw [hγR, orderBasisSL3_mul_orderUnitGL3, Matrix.mul_assoc, hinv_r, Matrix.mul_one]

/-- The determinant of $\gamma_b(u)$ equals $\sigma_0(u) \sigma_1(u) \sigma_2(u)$. -/
theorem det_orderUnitGL3_cast (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (u : O.toSubalgebraˣ) :
    ((orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ).det : ℝ) =
      σ 0 (u : K) * σ 1 (u : K) * σ 2 (u : K) := by
  have hdet := congrArg Matrix.det (orderBasisMatrix_mul_orderUnitGL3 σ b u)
  have hmap_det : ((orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ)).det =
      ((orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ).det : ℝ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℝ)
      (orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ)).symm
  rw [Matrix.det_mul, Matrix.det_mul, hmap_det, cubicDiagEmbed_eq_diagonal, Matrix.det_diagonal,
    Fin.prod_univ_three] at hdet
  exact mul_right_cancel₀ (det_orderBasisMatrix_ne_zero σ b) (by linarith)
private lemma exists_order_elem_of_diag_mul_basis (σ : Fin 3 ≃ (K →+* ℝ))
    {O : NumberFieldOrder K} (b : Module.Basis (Fin 3) ℤ O.toSubalgebra)
    (d : Fin 3 → ℝ) (β : Matrix (Fin 3) (Fin 3) ℤ)
    (hrel : Matrix.diagonal d * orderBasisMatrix σ b =
      orderBasisMatrix σ b * β.map (Int.cast : ℤ → ℝ)) :
    ∃ x : O.toSubalgebra, ∀ i : Fin 3, σ i (x : K) = d i := by
  let c₁ : Fin 3 → ℤ := fun j ↦ b.repr 1 j
  let x : O.toSubalgebra := ∑ k : Fin 3, (∑ j : Fin 3, β k j * c₁ j) • b k; refine ⟨x, fun i ↦ ?_⟩
  have h1 : ∑ j : Fin 3, c₁ j • b j = 1 := b.sum_repr 1
  have hσ1 := congrArg (fun z : O.toSubalgebra ↦ σ i (z : K)) h1
  rw [realEmbed_sum_zsmul, OneMemClass.coe_one, map_one] at hσ1
  have hx : σ i (x : K) = ∑ k : Fin 3, (∑ j : Fin 3, (β k j : ℝ) * (c₁ j : ℝ)) * σ i (b k : K) := by
    dsimp only [x]; rw [realEmbed_sum_zsmul]; exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
  rw [hx]
  calc ∑ k : Fin 3, (∑ j : Fin 3, (β k j : ℝ) * (c₁ j : ℝ)) * σ i (b k : K)
      = ∑ j : Fin 3, (∑ k : Fin 3, orderBasisMatrix σ b i k * (β k j : ℝ)) * (c₁ j : ℝ) := by
        simp_rw [Finset.sum_mul, orderBasisMatrix_apply]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j : Fin 3, (orderBasisMatrix σ b * β.map (Int.cast : ℤ → ℝ)) i j * (c₁ j : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_apply]; simp
    _ = ∑ j : Fin 3, (Matrix.diagonal d * orderBasisMatrix σ b) i j * (c₁ j : ℝ) := by rw [← hrel]
    _ = d i * ∑ j : Fin 3, (c₁ j : ℝ) * σ i (b j : K) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Matrix.diagonal_mul, orderBasisMatrix_apply]; ring
    _ = d i := by rw [hσ1, mul_one]
private lemma diag_mul_orderBasisMatrix_of_conj (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b)
    (g : SL(3, ℝ)) (γ : SL(3, ℤ))
    (hg_eq : g = orderBasisSL3 σ b hb * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ *
      (orderBasisSL3 σ b hb)⁻¹)
    (hg0 : ∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) :
    Matrix.diagonal (fun i ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) i i) * orderBasisMatrix σ b =
      orderBasisMatrix σ b * (γ : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) := by
  have hc_pos : 0 < (O.discr : ℝ) ^ (-(1 / 6 : ℝ)) :=
    Real.rpow_pos_of_pos (by rw [← det_orderBasisMatrix_sq σ b]; exact sq_pos_of_pos hb) _
  have hgh : g * orderBasisSL3 σ b hb =
      orderBasisSL3 σ b hb * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ := by
    rw [hg_eq]; group
  have hmat : (g : Matrix (Fin 3) (Fin 3) ℝ) * (orderBasisSL3 σ b hb : Matrix (Fin 3) (Fin 3) ℝ) =
      (orderBasisSL3 σ b hb : Matrix (Fin 3) (Fin 3) ℝ) *
        (γ : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) := congrArg Subtype.val hgh
  nth_rw 1 [sl3_coe_eq_diagonal hg0] at hmat
  rw [orderBasisSL3_coe, Matrix.mul_smul, Matrix.smul_mul] at hmat
  exact smul_right_injective _ hc_pos.ne' hmat

/-- Lemma 2.5 (`lem:order-gamma`): $\gamma \in \mathrm{SL}(3, \mathbb{Z})$ satisfies
$h_b \gamma h_b^{-1} \in M A$ iff $\gamma = \gamma_b(u)$ for some $u \in \mathcal{O}^\times$. -/
theorem order_gamma_inter_sl3 (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) (γ : SL(3, ℤ)) :
    (orderBasisSL3 σ b hb : SL(3, ℝ)) *
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * (orderBasisSL3 σ b hb)⁻¹ ∈
        signDiagSubgroup ⊔ posDiagSubgroup ↔
      ∃ u : O.toSubalgebraˣ,
        (γ : Matrix (Fin 3) (Fin 3) ℤ) = (orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ) := by
  let h : SL(3, ℝ) := orderBasisSL3 σ b hb
  let γR : SL(3, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  constructor
  · intro hmem; let g : SL(3, ℝ) := h * γR * h⁻¹
    have hg0 : ∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0 :=
      mem_signDiag_sup_posDiag_iff.mp hmem
    let d : Fin 3 → ℝ := fun i ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) i i
    have hrel₁ := diag_mul_orderBasisMatrix_of_conj σ b hb g γ rfl hg0
    have hginv_eq : g⁻¹ = h * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹ * h⁻¹ := by
      rw [map_inv]; simp [g, γR, mul_assoc]
    have hrel₂ := diag_mul_orderBasisMatrix_of_conj σ b hb g⁻¹ γ⁻¹ hginv_eq
      (allDiagSubgroup.inv_mem hg0)
    have hdiag_inv : (fun i ↦ ((g⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) i i) =
        fun i ↦ (d i)⁻¹ := by ext i; rw [sl3_inv_coe_eq_diagonal' hg0, Matrix.diagonal_apply_eq]
    rw [hdiag_inv] at hrel₂
    obtain ⟨x, hx⟩ := exists_order_elem_of_diag_mul_basis σ b d γ.1 hrel₁
    obtain ⟨y, hy⟩ := exists_order_elem_of_diag_mul_basis σ b (fun i ↦ (d i)⁻¹) (γ⁻¹).1 hrel₂
    have hxy : x * y = 1 := Subtype.ext <| (σ 0).injective <| by
      rw [Subalgebra.coe_mul, map_mul, OneMemClass.coe_one, map_one, hx 0, hy 0,
        mul_inv_cancel₀ (sl3_diag_ne_zero hg0 0)]
    let u : O.toSubalgebraˣ := ⟨x, y, hxy, mul_comm y x ▸ hxy⟩; refine ⟨u, ?_⟩
    have hdiag_u : cubicDiagEmbed σ (u : K) = Matrix.diagonal d := by
      ext i j; rw [cubicDiagEmbed_apply]
      by_cases hij : i = j; · subst hij; simp [u, hx i]
      · simp [hij]
    have heq_mul : (h : Matrix (Fin 3) (Fin 3) ℝ) *
          (γ : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) =
        (h : Matrix (Fin 3) (Fin 3) ℝ) *
          (orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) := by
      rw [orderBasisSL3_coe, Matrix.smul_mul, Matrix.smul_mul, ← hrel₁, ← hdiag_u,
        ← orderBasisMatrix_mul_orderUnitGL3 σ b u]
    have hinv_h : ((h⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) *
        (h : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      exact_mod_cast congrArg Subtype.val (inv_mul_cancel h)
    have hleft : (γ : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) =
        (orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) := by
      calc (γ : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ)
          = ((h⁻¹ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) * ((h : Matrix (Fin 3) (Fin 3) ℝ) *
              (γ : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ)) := by
            rw [← Matrix.mul_assoc, hinv_h, Matrix.one_mul]
        _ = (orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) := by
            rw [heq_mul, ← Matrix.mul_assoc, hinv_h, Matrix.one_mul]
    ext i j; have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) hleft
    exact Int.cast_injective (by simpa only [Matrix.map_apply] using hij)
  · rintro ⟨u, hγu⟩
    exact mem_signDiag_sup_posDiag_iff.mpr fun i j hij ↦ by
      rw [order_unit_conj_coe σ b hb γ u hγu, cubicDiagEmbed_apply, Matrix.diagonal_apply_ne _ hij]

/-! ### 3. Periodic tori and shapes attached to totally real cubic orders -/

/-- The $A$-orbit $F_{\mathcal{O}} = A \cdot M h_b \mathrm{SL}(3, \mathbb{Z})$ in `WeylChamberSpace`
attached to an oriented $\mathbb{Z}$-basis $b$ of a cubic order $\mathcal{O}$. -/
def cubicOrderWeylOrbit (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    Set WeylChamberSpace := MulAction.orbit posDiagSubgroup (weylMk (orderBasisSL3 σ b hb))
theorem cubicOrderWeylOrbit_def (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    cubicOrderWeylOrbit σ b hb = MulAction.orbit posDiagSubgroup (weylMk (orderBasisSL3 σ b hb)) :=
  by rw [cubicOrderWeylOrbit]
/-- `cubicOrderWeylOrbit` is independent of the choice of oriented $\mathbb{Z}$-basis. -/
theorem cubicOrderWeylOrbit_eq (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b₁ b₂ : Module.Basis (Fin 3) ℤ O.toSubalgebra)
    (hb₁ : IsOrientedOrderBasis σ b₁) (hb₂ : IsOrientedOrderBasis σ b₂) :
    cubicOrderWeylOrbit σ b₁ hb₁ = cubicOrderWeylOrbit σ b₂ hb₂ := by
  rw [cubicOrderWeylOrbit_def, cubicOrderWeylOrbit_def, weylMk_orderBasisSL3_eq σ b₁ b₂ hb₁ hb₂]

/-- The $A$-orbit $A \cdot h_b \mathrm{SL}(3, \mathbb{Z})$ in `SL3Quotient` attached to an oriented
$\mathbb{Z}$-basis $b$ of a cubic order $\mathcal{O}$. -/
def cubicOrderSL3Orbit (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) : Set SL3Quotient :=
  MulAction.orbit posDiagSubgroup (QuotientGroup.mk (orderBasisSL3 σ b hb))
theorem cubicOrderSL3Orbit_def (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    cubicOrderSL3Orbit σ b hb =
      MulAction.orbit posDiagSubgroup (QuotientGroup.mk (orderBasisSL3 σ b hb)) := by
  rw [cubicOrderSL3Orbit]
/-- `cubicOrderSL3Orbit` is independent of the choice of oriented $\mathbb{Z}$-basis. -/
theorem cubicOrderSL3Orbit_eq (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b₁ b₂ : Module.Basis (Fin 3) ℤ O.toSubalgebra)
    (hb₁ : IsOrientedOrderBasis σ b₁) (hb₂ : IsOrientedOrderBasis σ b₂) :
    cubicOrderSL3Orbit σ b₁ hb₁ = cubicOrderSL3Orbit σ b₂ hb₂ := by
  rw [cubicOrderSL3Orbit_def, cubicOrderSL3Orbit_def, quotientMk_orderBasisSL3_eq σ b₁ b₂ hb₁ hb₂]

section CubicOrderTori
variable [IsTotallyReal K]

/-- Lemma 2.6: the period lattice of `cubicOrderWeylOrbit` equals $\psi_\sigma(\mathcal{O}^\times)$
(`cubicOrderCartanLattice σ O`). -/
theorem weylOrbitPeriods_cubicOrderWeylOrbit (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    weylOrbitPeriods (cubicOrderWeylOrbit σ b hb) = cubicOrderCartanLattice σ O := by
  let h := orderBasisSL3 σ b hb; ext v
  rw [cubicOrderWeylOrbit_def, mem_weylOrbitPeriods_orbit_iff, posDiag_smul_weylMk, weylMk_eq_iff,
    mem_cubicOrderCartanLattice_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨m, γ, hγ⟩
    have hconj_eq : h * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * h⁻¹ =
        (m : SL(3, ℝ)) * (cartanExp v : SL(3, ℝ)) := by dsimp only [h]; rw [← hγ]; group
    obtain ⟨u, hγu⟩ := (order_gamma_inter_sl3 σ b hb γ).mp (hconj_eq ▸
      mul_mem (Subgroup.mem_sup_left m.2) (Subgroup.mem_sup_right (cartanExp v).2))
    refine ⟨u, ?_⟩; apply Subtype.ext; ext i
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i i)
      (hconj_eq ▸ order_unit_conj_coe σ b hb γ u hγu :
        (((m : SL(3, ℝ)) * (cartanExp v : SL(3, ℝ)) : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) =
          cubicDiagEmbed σ (u : K))
    obtain ⟨hm0, hms⟩ := mem_signDiagSubgroup_iff.mp m.2
    change (((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) *
      ((cartanExp v : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ)) i i =
        cubicDiagEmbed σ (u : K) i i at hentry
    rw [sl3_coe_eq_diagonal hm0, cartanExp_coe_eq_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, cubicDiagEmbed_apply, Matrix.diagonal_apply_eq] at hentry
    have habs_m : |((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) i i| = 1 := by
      rcases hms i with hs | hs <;> simp [hs]
    rw [cubicLogEmbed_apply, ← hentry, abs_mul, habs_m, one_mul, abs_of_pos (Real.exp_pos _),
      Real.log_exp]
  · rintro ⟨u₀, rfl⟩
    let u : O.toSubalgebraˣ :=
      if (orderUnitGL3 b u₀ : Matrix (Fin 3) (Fin 3) ℤ).det = 1 then u₀ else -u₀
    have hlog_u : cubicLogEmbed σ u = cubicLogEmbed σ u₀ := by
      dsimp only [u]; split_ifs; · rfl
      · rw [show (-u₀ : O.toSubalgebraˣ) = (-1 : O.toSubalgebraˣ) * u₀ by ext; simp,
          cubicLogEmbed_mul, cubicLogEmbed_neg_one, zero_add]
    have hdet_u : (orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ).det = 1 := by
      dsimp only [u]; split_ifs with h1; · exact h1
      · rcases Int.isUnit_iff.mp (isUnit_det_orderUnitGL3 b u₀) with hpos1 | hneg1
        · exact (h1 hpos1).elim
        · apply Int.cast_injective (α := ℝ); rw [det_orderUnitGL3_cast σ b (-u₀)]
          have hcast := det_orderUnitGL3_cast σ b u₀
          rw [hneg1, Int.cast_neg, Int.cast_one] at hcast
          have hneg_val : ((-u₀ : O.toSubalgebraˣ) : K) = -(u₀ : K) := rfl
          simp only [hneg_val, map_neg, Int.cast_one]; linarith
    let γ : SL(3, ℤ) := ⟨(orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ), hdet_u⟩
    have hprod_u : σ 0 (u : K) * σ 1 (u : K) * σ 2 (u : K) = 1 := by
      have hc := det_orderUnitGL3_cast σ b u; rwa [hdet_u, Int.cast_one, eq_comm] at hc
    obtain ⟨m, hm_mul⟩ := exists_signDiag_of_prod_eq_one (d := fun i ↦ σ i (u : K)) hprod_u
    have hu_ne : ∀ i : Fin 3, σ i (u : K) ≠ 0 := fun i ↦
      (((Units.map O.toSubalgebra.val.toMonoidHom u).isUnit).map (σ i)).ne_zero
    have hma_eq : (m : SL(3, ℝ)) * (cartanExp (cubicLogEmbed σ u₀) : SL(3, ℝ)) =
        h * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * h⁻¹ := by
      apply SpecialLinearGroup.ext; intro i j
      rw [order_unit_conj_coe σ b hb γ u rfl, cubicDiagEmbed_apply]
      change (((m : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) *
        ((cartanExp (cubicLogEmbed σ u₀) : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ)) i j =
          Matrix.diagonal (fun k ↦ σ k (u : K)) i j
      rw [sl3_coe_eq_diagonal (mem_signDiagSubgroup_iff.mp m.2).1, cartanExp_coe_eq_diagonal,
        Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← hlog_u,
          cubicLogEmbed_apply, Real.exp_log (abs_pos.mpr (hu_ne i)), hm_mul i]
      · simp [hij]
    exact ⟨m, γ, by dsimp only [h] at hma_eq ⊢; rw [← mul_assoc, hma_eq]; group⟩

/-- `cubicOrderWeylOrbit` is a periodic torus in `WeylChamberSpace`. -/
theorem isPeriodicWeylTorus_cubicOrderWeylOrbit (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    IsPeriodicWeylTorus (cubicOrderWeylOrbit σ b hb) := by
  rw [cubicOrderWeylOrbit_def, isPeriodicWeylTorus_orbit_iff]; refine ⟨?_⟩
  rw [← cubicOrderWeylOrbit_def, weylOrbitPeriods_cubicOrderWeylOrbit σ b hb]
  exact IsZLattice.span_top (K := ℝ) (L := cubicOrderCartanLattice σ O)
/-- `cubicOrderWeylOrbit` is compact in `WeylChamberSpace`. -/
theorem isCompact_cubicOrderWeylOrbit (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    IsCompact (cubicOrderWeylOrbit σ b hb) := by
  have hper := isPeriodicWeylTorus_cubicOrderWeylOrbit σ b hb
  rwa [cubicOrderWeylOrbit_def, isPeriodicWeylTorus_orbit_iff_isCompact,
    ← cubicOrderWeylOrbit_def] at hper
/-- Lemma 2.6: the shape of `cubicOrderWeylOrbit` equals `cubicOrderUnitShape σ O`. -/
theorem weylTorusShape_cubicOrderWeylOrbit (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b)
    (hF : IsPeriodicWeylTorus (cubicOrderWeylOrbit σ b hb) :=
      isPeriodicWeylTorus_cubicOrderWeylOrbit σ b hb) :
    weylTorusShape (cubicOrderWeylOrbit σ b hb) hF = cubicOrderUnitShape σ O := by
  rw [cubicOrderUnitShape_def]; exact weylTorusShape_eq_cartanLatticeShape hF
    (cubicOrderCartanLattice σ O) (weylOrbitPeriods_cubicOrderWeylOrbit σ b hb)
/-- Every totally real cubic order yields a compact periodic torus in `WeylChamberSpace` of shape
`cubicOrderUnitShape σ O`. -/
theorem exists_periodicWeylTorus_with_shape (hK : Module.finrank ℚ K = 3)
    (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) :
    ∃ (F : Set WeylChamberSpace) (hF : IsPeriodicWeylTorus F),
      IsCompact F ∧ weylTorusShape F hF = cubicOrderUnitShape σ O :=
  let ⟨b, hb⟩ := exists_oriented_order_basis hK σ O
  ⟨cubicOrderWeylOrbit σ b hb, isPeriodicWeylTorus_cubicOrderWeylOrbit σ b hb,
    isCompact_cubicOrderWeylOrbit σ b hb, weylTorusShape_cubicOrderWeylOrbit σ b hb⟩

/-- Remark 2.7(4): the period lattice of `cubicOrderSL3Orbit` equals
$\psi_\sigma(\mathcal{O}^{\times,+})$ (`cubicOrderPosCartanLattice σ O`). -/
theorem sl3OrbitPeriods_cubicOrderSL3Orbit (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    sl3OrbitPeriods (cubicOrderSL3Orbit σ b hb) = cubicOrderPosCartanLattice σ O := by
  let h := orderBasisSL3 σ b hb; ext v
  rw [cubicOrderSL3Orbit_def, mem_sl3OrbitPeriods_orbit_iff, mem_cubicOrderPosCartanLattice_iff]
  constructor
  · intro hv
    change QuotientGroup.mk ((cartanExp v : SL(3, ℝ)) * h) = (QuotientGroup.mk h : SL3Quotient)
      at hv
    rcases (mem_specialLinearIntSubgroup_iff _).mp (QuotientGroup.eq.mp hv) with ⟨γ, hγ₀⟩
    have hconj : h * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹ * h⁻¹ =
        (cartanExp v : SL(3, ℝ)) := by
      have hmul : (cartanExp v : SL(3, ℝ)) * h =
          h * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹ := by
        rw [map_inv]; exact eq_mul_inv_of_mul_eq (eq_mul_of_inv_mul_eq hγ₀.symm).symm
      rw [← hmul]; group
    obtain ⟨u, hγu⟩ := (order_gamma_inter_sl3 σ b hb γ⁻¹).mp
      (hconj ▸ Subgroup.mem_sup_right (cartanExp v).2)
    have hmat : ((cartanExp v : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) =
        cubicDiagEmbed σ (u : K) := hconj ▸ order_unit_conj_coe σ b hb γ⁻¹ u hγu
    have hu_eq : ∀ i : Fin 3, σ i (u : K) = Real.exp ((v : EuclideanSpace ℝ (Fin 3)) i) := fun i ↦
      by simpa [cartanExp_coe_apply, cubicDiagEmbed_apply] using
        (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i i) hmat).symm
    refine ⟨u, (mem_totallyPosOrderUnits_iff σ O).mpr fun i ↦ hu_eq i ▸ Real.exp_pos _, ?_⟩
    apply Subtype.ext; ext i; rw [cubicLogEmbed_apply, hu_eq i, abs_of_pos (Real.exp_pos _),
      Real.log_exp]
  · rintro ⟨u, hu_pos, rfl⟩; rw [mem_totallyPosOrderUnits_iff] at hu_pos
    have hdet_pos : 0 < ((orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ).det : ℝ) := by
      rw [det_orderUnitGL3_cast]; exact mul_pos (mul_pos (hu_pos 0) (hu_pos 1)) (hu_pos 2)
    let γ : SL(3, ℤ) := ⟨(orderUnitGL3 b u : Matrix (Fin 3) (Fin 3) ℤ),
      eq_one_of_isUnit_cast_pos (isUnit_det_orderUnitGL3 b u) hdet_pos⟩
    have hexp_eq : (cartanExp (cubicLogEmbed σ u) : SL(3, ℝ)) =
        h * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * h⁻¹ := by
      apply SpecialLinearGroup.ext; intro i j
      rw [order_unit_conj_coe σ b hb γ u rfl, cartanExp_coe_apply, cubicDiagEmbed_apply]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, cubicLogEmbed_apply, abs_of_pos (hu_pos i),
          Real.exp_log (hu_pos i)]
      · simp [hij]
    change QuotientGroup.mk ((cartanExp (cubicLogEmbed σ u) : SL(3, ℝ)) * h) =
      (QuotientGroup.mk h : SL3Quotient)
    exact QuotientGroup.eq.mpr
      ((mem_specialLinearIntSubgroup_iff _).mpr ⟨γ⁻¹, by rw [map_inv, hexp_eq]; group⟩)

/-- `cubicOrderSL3Orbit` is a periodic torus in `SL3Quotient`. -/
theorem isPeriodicSL3Torus_cubicOrderSL3Orbit (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    IsPeriodicSL3Torus (cubicOrderSL3Orbit σ b hb) := by
  rw [cubicOrderSL3Orbit_def, isPeriodicSL3Torus_orbit_iff]; refine ⟨?_⟩
  rw [← cubicOrderSL3Orbit_def, sl3OrbitPeriods_cubicOrderSL3Orbit σ b hb]
  exact IsZLattice.span_top (K := ℝ) (L := cubicOrderPosCartanLattice σ O)
/-- `cubicOrderSL3Orbit` is compact in `SL3Quotient`. -/
theorem isCompact_cubicOrderSL3Orbit (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b) :
    IsCompact (cubicOrderSL3Orbit σ b hb) := by
  have hper := isPeriodicSL3Torus_cubicOrderSL3Orbit σ b hb
  rwa [cubicOrderSL3Orbit_def, isPeriodicSL3Torus_orbit_iff_isCompact,
    ← cubicOrderSL3Orbit_def] at hper
/-- The shape of `cubicOrderSL3Orbit` in `SL3Quotient` equals `cubicOrderPosUnitShape σ O`. -/
theorem sl3TorusShape_cubicOrderSL3Orbit (σ : Fin 3 ≃ (K →+* ℝ)) {O : NumberFieldOrder K}
    (b : Module.Basis (Fin 3) ℤ O.toSubalgebra) (hb : IsOrientedOrderBasis σ b)
    (hF : IsPeriodicSL3Torus (cubicOrderSL3Orbit σ b hb) :=
      isPeriodicSL3Torus_cubicOrderSL3Orbit σ b hb) :
    sl3TorusShape (cubicOrderSL3Orbit σ b hb) hF = cubicOrderPosUnitShape σ O := by
  rw [cubicOrderPosUnitShape_def]; exact sl3TorusShape_eq_cartanLatticeShape hF
    (cubicOrderPosCartanLattice σ O) (sl3OrbitPeriods_cubicOrderSL3Orbit σ b hb)
/-- Every totally real cubic order yields a compact periodic torus in `SL3Quotient` of shape
`cubicOrderPosUnitShape σ O`. -/
theorem exists_periodicSL3Torus_with_shape (hK : Module.finrank ℚ K = 3)
    (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K) :
    ∃ (F : Set SL3Quotient) (hF : IsPeriodicSL3Torus F),
      IsCompact F ∧ sl3TorusShape F hF = cubicOrderPosUnitShape σ O :=
  let ⟨b, hb⟩ := exists_oriented_order_basis hK σ O
  ⟨cubicOrderSL3Orbit σ b hb, isPeriodicSL3Torus_cubicOrderSL3Orbit σ b hb,
    isCompact_cubicOrderSL3Orbit σ b hb, sl3TorusShape_cubicOrderSL3Orbit σ b hb⟩
end CubicOrderTori
end OrderBasis
end Papers.arxiv_2502_12754
