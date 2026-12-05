module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, "A Symmetric-Key Cryptosystem
   Based on the Burnside Ring of a Compact Lie Group", arXiv:2510.10901 (v1),
   https://arxiv.org/abs/2510.10901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_10901/README.md.
-/

public import Papers.arxiv_2510_10901.BasicDegrees
public import PaperLib.Analysis.BrouwerDegree.Basic

import PaperLib.Dynamics.FixedPoints.RegularApproximation

/-!
# Appendix A Foundations: Orthogonal $O(2)$-Representations, Recurrence `eq:RF-0`, and Uniqueness

This module provides the foundational definitions and recurrence derivations for the
$O(2)$-equivariant Brouwer degree (`main.tex:322-420`):
- `IsOrthogonalO2Rep`, `fixedRestrictionO2`, `fixedSliceO2`, `fixedBrouwerDegreeO2`, and
  `EquivariantDegreeMapO2`;
- `SatisfiesBurnsideRecurrenceO2` (`eq:RF-0`), equivalence with closed mark equations
  (`satisfiesBurnsideRecurrenceO2_iff_markO2`), and
  `equivariantDegreeO2_unique_of_recurrence`;
- Derived `(G3)` Normalization, `(G4)` Existence, `(G5)` Multiplicativity from closed marks, and
  `eq:RF-1` characterizations (`basicDegreeO2_pnat_eq_of_mark_fixed_dim`,
  `neg_basisO2_eq_of_mark_trivial_dim`).
-/

@[expose] public section

namespace Papers.arxiv_2510_10901

open Complex Metric Real
open scoped Pointwise

/-! ### Orthogonal $O(2)$-representations, fixed-point restrictions, and `eq:RF-0` -/

/-- A normed real $O(2)$-representation is orthogonal if every $g \in O(2)$ acts by linear
isometries (`‖g • v‖ = ‖v‖`, `main.tex:323`). -/
def IsOrthogonalO2Rep (V : Type*) [NormedAddCommGroup V]
    [DistribMulAction O2 V] : Prop :=
  ∀ (g : O2) (v : V), ‖g • v‖ = ‖v‖

/-- Unfolding lemma for `IsOrthogonalO2Rep`. -/
theorem isOrthogonalO2Rep_def (V : Type*) [NormedAddCommGroup V] [DistribMulAction O2 V] :
    IsOrthogonalO2Rep V = ∀ (g : O2) (v : V), ‖g • v‖ = ‖v‖ := rfl

/-- Characterization of `IsOrthogonalO2Rep`. -/
@[simp, grind =]
theorem isOrthogonalO2Rep_iff {V : Type*} [NormedAddCommGroup V] [DistribMulAction O2 V] :
    IsOrthogonalO2Rep V ↔ ∀ (g : O2) (v : V), ‖g • v‖ = ‖v‖ := Iff.rfl

/-- The trivial representation `TrivialRepSpace` is orthogonal. -/
theorem isOrthogonalO2Rep_trivialRepSpace : IsOrthogonalO2Rep TrivialRepSpace :=
  fun _ _ ↦ rfl

/-- Each $m$-folded irreducible representation `FoldedRepSpace m` is orthogonal. -/
theorem isOrthogonalO2Rep_foldedRepSpace (m : ℕ+) :
    IsOrthogonalO2Rep (FoldedRepSpace m) :=
  fun g v ↦ foldedRepO2_orthogonal m g v.toComplex

/-- The antipodal pair `(-id, Metric.ball 0 1)` on any orthogonal $O(2)$-representation is an
admissible $O(2)$-pair (`Dynamics.IsAdmissibleGPair`). -/
theorem isAdmissibleGPair_neg_id_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction O2 V] (horth : IsOrthogonalO2Rep V) :
    Dynamics.IsAdmissibleGPair O2 (fun v : V ↦ -v) (Metric.ball 0 1) := by
  rw [Dynamics.isAdmissibleGPair_iff]
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_, ?_, continuous_neg.continuousOn, ?_⟩
  · rw [PaperLib.MulAction.isInvariantSet_iff]
    intro g x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rwa [horth g x]
  · rw [MulAction.isEquivariant_iff]
    intro g x
    exact (smul_neg g x).symm
  · intro x hx
    rw [frontier_ball (0 : V) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    intro hneg
    have hx0 : x = 0 := neg_eq_zero.mp hneg
    rw [hx0, norm_zero] at hx
    norm_num at hx

/-- Restriction $f^H : V^H \to V^H$ of an $O(2)$-equivariant self-map $f : V \to V$ to the
$H$-fixed submodule `Dynamics.fixedSubmodule ℝ H V` (`main.tex:379-380`). -/
def fixedRestrictionO2 {V : Type*} [AddCommMonoid V] [Module ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {f : V → V} (hf : MulAction.IsEquivariant O2 f) (H : Subgroup O2) :
    Dynamics.fixedSubmodule ℝ H V → Dynamics.fixedSubmodule ℝ H V :=
  fun y ↦ ⟨f y.1, hf.mapsTo_fixedSubmodule H y.2⟩

/-- Evaluation of `fixedRestrictionO2 hf H` on `y : Dynamics.fixedSubmodule ℝ H V`. -/
@[simp]
theorem fixedRestrictionO2_apply {V : Type*} [AddCommMonoid V] [Module ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {f : V → V} (hf : MulAction.IsEquivariant O2 f) (H : Subgroup O2)
    (y : Dynamics.fixedSubmodule ℝ H V) :
    fixedRestrictionO2 hf H y = ⟨f y.1, hf.mapsTo_fixedSubmodule H y.2⟩ := rfl

/-- Fixed-point slice $\Omega^H = \{y \in V^H \mid (y : V) \in \Omega\}$ (`main.tex:380`). -/
def fixedSliceO2 {V : Type*} [AddCommMonoid V] [Module ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    (Ω : Set V) (H : Subgroup O2) : Set (Dynamics.fixedSubmodule ℝ H V) :=
  {y : Dynamics.fixedSubmodule ℝ H V | (y : V) ∈ Ω}

/-- Membership characterization of `fixedSliceO2`. -/
@[simp]
theorem mem_fixedSliceO2_iff {V : Type*} [AddCommMonoid V] [Module ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    (Ω : Set V) (H : Subgroup O2) (y : Dynamics.fixedSubmodule ℝ H V) :
    y ∈ fixedSliceO2 Ω H ↔ (y : V) ∈ Ω := Iff.rfl

/-- Fixed-point slice of the empty set is empty. -/
@[simp]
theorem fixedSliceO2_empty {V : Type*} [AddCommMonoid V] [Module ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] (H : Subgroup O2) :
    fixedSliceO2 (∅ : Set V) H = ∅ := rfl

/-- Brouwer degree $\deg(f^H, \Omega^H)$ at the origin in $V^H$ (`main.tex:375, 379`). -/
noncomputable def fixedBrouwerDegreeO2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {f : V → V} (hf : MulAction.IsEquivariant O2 f) (Ω : Set V) (H : Subgroup O2) : ℤ :=
  TauCeti.brouwerDegree (fixedRestrictionO2 hf H) (fixedSliceO2 Ω H) 0

/-- Definitional unfolding of `fixedBrouwerDegreeO2`. -/
theorem fixedBrouwerDegreeO2_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {f : V → V} (hf : MulAction.IsEquivariant O2 f) (Ω : Set V) (H : Subgroup O2) :
    fixedBrouwerDegreeO2 hf Ω H =
      TauCeti.brouwerDegree (fixedRestrictionO2 hf H) (fixedSliceO2 Ω H) 0 := rfl

/-- Type of an $O(2)$-equivariant degree map `deg : M^{O(2)} → A(O(2))` on finite-dimensional
continuous $O(2)$-representations (`main.tex:334`). -/
abbrev EquivariantDegreeMapO2 : Type _ :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V],
    (V → V) → Set V → BurnsideRingO2

/-- **Property `(G6)` Recurrence Formula (`eq:RF-0`, `main.tex:371-381`)** written in cleared
integer form (multiplying both sides by $|W(H)| \in \{1, 2\}$). -/
def SatisfiesBurnsideRecurrenceO2 (deg : EquivariantDegreeMapO2) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    (_horth : IsOrthogonalO2Rep V) {f : V → V} {Ω : Set V}
    (hadm : Dynamics.IsAdmissibleGPair O2 f Ω),
    let d := deg f Ω
    coeffO2 d (OrbitType.mk ⊤) = fixedBrouwerDegreeO2 hadm.isEquivariant Ω ⊤ ∧
    2 * coeffO2 d (OrbitType.mk SO2) =
      fixedBrouwerDegreeO2 hadm.isEquivariant Ω SO2 - coeffO2 d (OrbitType.mk ⊤) ∧
    ∀ k : ℕ+,
      2 * coeffO2 d (OrbitType.mk (dihedralSubgroupO2 k)) =
        fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 k) -
          coeffO2 d (OrbitType.mk ⊤) -
          ∑ m ∈ (dihedralSupport d).filter (fun m : ℕ+ ↦ (k : ℕ) ∣ (m : ℕ) ∧ m ≠ k),
            2 * coeffO2 d (OrbitType.mk (dihedralSubgroupO2 m))

private lemma dihedral_mark_sum_split (d : BurnsideRingO2) (k : ℕ+) :
    2 * coeffO2 d (OrbitType.mk (dihedralSubgroupO2 k)) +
        ∑ m ∈ (dihedralSupport d).filter (fun m : ℕ+ ↦ (k : ℕ) ∣ (m : ℕ) ∧ m ≠ k),
          2 * coeffO2 d (OrbitType.mk (dihedralSubgroupO2 m)) =
      ∑ m ∈ dihedralSupport d,
        coeffO2 d (OrbitType.mk (dihedralSubgroupO2 m)) *
          (if (k : ℕ) ∣ (m : ℕ) then 2 else 0) := by
  classical
  have hite :
      (∑ m ∈ dihedralSupport d,
        coeffO2 d (OrbitType.mk (dihedralSubgroupO2 m)) *
          (if (k : ℕ) ∣ (m : ℕ) then 2 else 0)) =
      ∑ m ∈ (dihedralSupport d).filter (fun m : ℕ+ ↦ (k : ℕ) ∣ (m : ℕ)),
        2 * coeffO2 d (OrbitType.mk (dihedralSubgroupO2 m)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  rw [hite]
  by_cases hk : k ∈ dihedralSupport d
  · have hmem : k ∈ (dihedralSupport d).filter (fun m : ℕ+ ↦ (k : ℕ) ∣ (m : ℕ)) :=
      Finset.mem_filter.mpr ⟨hk, dvd_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m
    simp only [Finset.mem_erase, Finset.mem_filter, ne_eq]
    tauto
  · have hk0 : coeffO2 d (OrbitType.mk (dihedralSubgroupO2 k)) = 0 := by
      rwa [mem_dihedralSupport_iff, not_not] at hk
    rw [hk0, mul_zero, zero_add]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hm, hd, _⟩ ↦ ⟨hm, hd⟩, fun ⟨hm, hd⟩ ↦ ⟨hm, hd, fun heq ↦ hk (heq ▸ hm)⟩⟩

/-- Pointwise equivalence between the Burnside recurrence equations (`eq:RF-0`) and the closed
mark equations for a single element `d : BurnsideRingO2`. -/
theorem burnsideRecurrenceO2_iff_markO2_at (d : BurnsideRingO2) (mTop mSO2 : ℤ) (mD : ℕ+ → ℤ) :
    (coeffO2 d (OrbitType.mk ⊤) = mTop ∧
      2 * coeffO2 d (OrbitType.mk SO2) = mSO2 - coeffO2 d (OrbitType.mk ⊤) ∧
      ∀ k : ℕ+, 2 * coeffO2 d (OrbitType.mk (dihedralSubgroupO2 k)) = mD k -
        coeffO2 d (OrbitType.mk ⊤) -
        ∑ m ∈ (dihedralSupport d).filter (fun m : ℕ+ ↦ (k : ℕ) ∣ (m : ℕ) ∧ m ≠ k),
          2 * coeffO2 d (OrbitType.mk (dihedralSubgroupO2 m))) ↔
    (markO2 (OrbitType.mk ⊤) d = mTop ∧
      markO2 (OrbitType.mk SO2) d = mSO2 ∧
      ∀ k : ℕ+, markO2 (OrbitType.mk (dihedralSubgroupO2 k)) d = mD k) := by
  simp only [markO2_top_eq, markO2_SO2_eq, markO2_dihedral_eq]
  constructor
  · rintro ⟨htop, hSO2, hD⟩
    refine ⟨htop, by linarith, fun k ↦ ?_⟩
    have hdk := hD k
    rw [← dihedral_mark_sum_split d k]
    linarith
  · rintro ⟨htop, hSO2, hD⟩
    refine ⟨htop, by linarith, fun k ↦ ?_⟩
    have hdk := hD k
    rw [← dihedral_mark_sum_split d k] at hdk
    linarith

/-- Equivalence between `SatisfiesBurnsideRecurrenceO2` (`eq:RF-0`) and the closed mark equations
$\Phi_H(\deg(f, \Omega)) = \deg(f^H, \Omega^H)$ for all $H \in \Phi_0^{\mathrm{closed}}(O(2))$. -/
theorem satisfiesBurnsideRecurrenceO2_iff_markO2 (deg : EquivariantDegreeMapO2) :
    SatisfiesBurnsideRecurrenceO2 deg ↔
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
        (_horth : IsOrthogonalO2Rep V) {f : V → V} {Ω : Set V}
        (hadm : Dynamics.IsAdmissibleGPair O2 f Ω),
        markO2 (OrbitType.mk ⊤) (deg f Ω) =
          fixedBrouwerDegreeO2 hadm.isEquivariant Ω ⊤ ∧
        markO2 (OrbitType.mk SO2) (deg f Ω) =
          fixedBrouwerDegreeO2 hadm.isEquivariant Ω SO2 ∧
        ∀ k : ℕ+,
          markO2 (OrbitType.mk (dihedralSubgroupO2 k)) (deg f Ω) =
            fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 k) := by
  constructor
  · intro hrec V _ _ _ _ _ _ horth f Ω hadm
    exact (burnsideRecurrenceO2_iff_markO2_at (deg f Ω) _ _ _).mp (hrec horth hadm)
  · intro hmark V _ _ _ _ _ _ horth f Ω hadm
    exact (burnsideRecurrenceO2_iff_markO2_at (deg f Ω) _ _ _).mpr (hmark horth hadm)

/-- **Uniqueness (`thm:GpropDeg`, `main.tex:334`)**: any two $O(2)$-equivariant degree
assignments satisfying the Burnside recurrence formula `eq:RF-0` coincide identically on every
admissible $O(2)$-pair. -/
theorem equivariantDegreeO2_unique_of_recurrence
    {deg₁ deg₂ : EquivariantDegreeMapO2}
    (h₁ : SatisfiesBurnsideRecurrenceO2 deg₁) (h₂ : SatisfiesBurnsideRecurrenceO2 deg₂)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    (horth : IsOrthogonalO2Rep V) {f : V → V} {Ω : Set V}
    (hadm : Dynamics.IsAdmissibleGPair O2 f Ω) :
    deg₁ f Ω = deg₂ f Ω := by
  refine markO2_injective fun oL hoL ↦ ?_
  obtain ⟨htop₁, hSO2₁, hD₁⟩ := (satisfiesBurnsideRecurrenceO2_iff_markO2 deg₁).mp h₁ horth hadm
  obtain ⟨htop₂, hSO2₂, hD₂⟩ := (satisfiesBurnsideRecurrenceO2_iff_markO2 deg₂).mp h₂ horth hadm
  rcases mem_closedFiniteWeylOrbitTypes_iff.mp hoL with rfl | rfl | ⟨k, rfl⟩
  · rw [htop₁, htop₂]
  · rw [hSO2₁, hSO2₂]
  · rw [hD₁ k, hD₂ k]

/-- Pointwise Normalization `(G3)` derived from closed mark equations. -/
theorem deg_id_eq_basisO2_of_mark_eq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {Ω : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 id Ω) (h0 : (0 : V) ∈ Ω)
    {d : BurnsideRingO2}
    (htop : markO2 (OrbitType.mk ⊤) d = fixedBrouwerDegreeO2 hadm.isEquivariant Ω ⊤)
    (hSO2 : markO2 (OrbitType.mk SO2) d = fixedBrouwerDegreeO2 hadm.isEquivariant Ω SO2)
    (hD : ∀ k : ℕ+, markO2 (OrbitType.mk (dihedralSubgroupO2 k)) d =
      fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 k)) :
    d = basisO2 := by
  have hbrouwer (H : Subgroup O2) : fixedBrouwerDegreeO2 hadm.isEquivariant Ω H = 1 := by
    have hrest : fixedRestrictionO2 hadm.isEquivariant H = id := rfl
    have hopen : IsOpen (fixedSliceO2 Ω H) := hadm.isOpen.preimage continuous_subtype_val
    have hmem0 : (0 : Dynamics.fixedSubmodule ℝ H V) ∈ fixedSliceO2 Ω H := h0
    rw [fixedBrouwerDegreeO2, hrest]
    exact TauCeti.brouwerDegree_id_of_mem hopen hmem0
  refine markO2_injective fun oL hoL ↦ ?_
  rcases mem_closedFiniteWeylOrbitTypes_iff.mp hoL with rfl | rfl | ⟨k, rfl⟩
  · rw [htop, hbrouwer ⊤, markO2_basisO2]
  · rw [hSO2, hbrouwer SO2, markO2_basisO2]
  · rw [hD k, hbrouwer (dihedralSubgroupO2 k), markO2_basisO2]

/-- **Property `(G3)` Normalization (`main.tex:353-357`)**: for any open bounded $O(2)$-invariant
neighborhood $\Omega$ of $0$, $\deg(\mathrm{id}, \Omega) = (O(2))$. -/
theorem deg_id_eq_basisO2_of_recurrence {deg : EquivariantDegreeMapO2}
    (hrec : SatisfiesBurnsideRecurrenceO2 deg)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    (horth : IsOrthogonalO2Rep V) {Ω : Set V}
    (hadm : Dynamics.IsAdmissibleGPair O2 id Ω) (h0 : (0 : V) ∈ Ω) :
    deg id Ω = basisO2 := by
  obtain ⟨htop, hSO2, hD⟩ := (satisfiesBurnsideRecurrenceO2_iff_markO2 deg).mp hrec horth hadm
  exact deg_id_eq_basisO2_of_mark_eq hadm h0 htop hSO2 hD

private lemma exists_zero_in_fixedSlice_of_fixedBrouwerDegree_ne_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {f : V → V} {Ω : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 f Ω) (H : Subgroup O2)
    (hdeg : fixedBrouwerDegreeO2 hadm.isEquivariant Ω H ≠ 0) :
    ∃ x ∈ Ω, f x = 0 ∧ H ≤ MulAction.stabilizer O2 x := by
  obtain ⟨y, hyΩ, hfy⟩ := TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg
  refine ⟨y.1, hyΩ, congrArg Subtype.val hfy, fun g hg ↦ ?_⟩
  exact (Dynamics.mem_fixedSubmodule_iff.mp y.2) g hg

private lemma conjugate_zero_stabilizer {V : Type*} [NormedAddCommGroup V]
    [DistribMulAction O2 V] {f : V → V} {Ω : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 f Ω)
    {H K : Subgroup O2} (hHK : OrbitType.mk H = OrbitType.mk K)
    (hex : ∃ x ∈ Ω, f x = 0 ∧ K ≤ MulAction.stabilizer O2 x) :
    ∃ x ∈ Ω, f x = 0 ∧ H ≤ MulAction.stabilizer O2 x := by
  obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.mp hHK
  obtain ⟨x, hxΩ, hfx, hstab⟩ := hex
  refine ⟨g⁻¹ • x,
    (PaperLib.MulAction.isInvariantSet_iff.mp hadm.isInvariant) g⁻¹ hxΩ, ?_, ?_⟩
  · rw [MulAction.isEquivariant_iff.mp hadm.isEquivariant, hfx, smul_zero]
  · intro h hh
    have hconj : MulAut.conj g h ∈ MulAut.conj g • H :=
      Subgroup.smul_mem_pointwise_smul h (MulAut.conj g) H hh
    rw [hg] at hconj
    have hfix : (g * h * g⁻¹) • x = x := hstab hconj
    change h • (g⁻¹ • x) = g⁻¹ • x
    calc
      h • (g⁻¹ • x) = g⁻¹ • ((g * h * g⁻¹) • x) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • x := by rw [hfix]

/-- Pointwise Existence `(G4)` derived from the Burnside recurrence equations on
`d : BurnsideRingO2`. -/
theorem exists_zero_and_le_stabilizer_of_recurrence_at
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {f : V → V} {Ω : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 f Ω) {d : BurnsideRingO2}
    (htop : coeffO2 d (OrbitType.mk ⊤) = fixedBrouwerDegreeO2 hadm.isEquivariant Ω ⊤)
    (hSO2 : 2 * coeffO2 d (OrbitType.mk SO2) =
      fixedBrouwerDegreeO2 hadm.isEquivariant Ω SO2 - coeffO2 d (OrbitType.mk ⊤))
    (hD : ∀ k : ℕ+, 2 * coeffO2 d (OrbitType.mk (dihedralSubgroupO2 k)) =
      fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 k) -
        coeffO2 d (OrbitType.mk ⊤) -
        ∑ m ∈ (dihedralSupport d).filter (fun m : ℕ+ ↦ (k : ℕ) ∣ (m : ℕ) ∧ m ≠ k),
          2 * coeffO2 d (OrbitType.mk (dihedralSubgroupO2 m)))
    {H : Subgroup O2} (hH : OrbitType.mk H ∈ closedFiniteWeylOrbitTypes)
    (hcoeff : coeffO2 d (OrbitType.mk H) ≠ 0) :
    ∃ x ∈ Ω, f x = 0 ∧ H ≤ MulAction.stabilizer O2 x := by
  have hex_top : coeffO2 d (OrbitType.mk ⊤) ≠ 0 →
      ∃ x ∈ Ω, f x = 0 ∧ (⊤ : Subgroup O2) ≤ MulAction.stabilizer O2 x := by
    intro htop_ne
    rw [htop] at htop_ne
    exact exists_zero_in_fixedSlice_of_fixedBrouwerDegree_ne_zero hadm ⊤ htop_ne
  rcases mem_closedFiniteWeylOrbitTypes_iff.mp hH with htop_eq | hSO2_eq | ⟨k, hk_eq⟩
  · obtain ⟨x, hxΩ, hfx, hstab⟩ := hex_top (htop_eq ▸ hcoeff)
    exact ⟨x, hxΩ, hfx, le_top.trans hstab⟩
  · have hSO2_ne : coeffO2 d (OrbitType.mk SO2) ≠ 0 := hSO2_eq ▸ hcoeff
    have hor : fixedBrouwerDegreeO2 hadm.isEquivariant Ω SO2 ≠ 0 ∨
        coeffO2 d (OrbitType.mk ⊤) ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hSO2_ne
      linarith
    rcases hor with hbrouwer | htop_ne
    · exact conjugate_zero_stabilizer hadm hSO2_eq
        (exists_zero_in_fixedSlice_of_fixedBrouwerDegree_ne_zero hadm SO2 hbrouwer)
    · obtain ⟨x, hxΩ, hfx, hstab⟩ := hex_top htop_ne
      exact ⟨x, hxΩ, hfx, le_top.trans hstab⟩
  · have hk_ne : coeffO2 d (OrbitType.mk (dihedralSubgroupO2 k)) ≠ 0 := hk_eq ▸ hcoeff
    let S : Finset ℕ+ := dihedralSupport d
    let N : ℕ := S.sup (fun m : ℕ+ ↦ (m : ℕ)) + 1
    have hD_ind : ∀ n : ℕ, ∀ m : ℕ+, N - (m : ℕ) = n →
        coeffO2 d (OrbitType.mk (dihedralSubgroupO2 m)) ≠ 0 →
        ∃ x ∈ Ω, f x = 0 ∧ dihedralSubgroupO2 m ≤ MulAction.stabilizer O2 x := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro m hd hm_ne
        have hmS : m ∈ S := mem_dihedralSupport_iff.mpr hm_ne
        have hm_lt : (m : ℕ) < N := Nat.lt_succ_of_le (Finset.le_sup hmS)
        have hdm := hD m
        by_cases hbrouwer : fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 m) ≠ 0
        · exact exists_zero_in_fixedSlice_of_fixedBrouwerDegree_ne_zero hadm
            (dihedralSubgroupO2 m) hbrouwer
        · push Not at hbrouwer
          by_cases htop_ne : coeffO2 d (OrbitType.mk ⊤) ≠ 0
          · obtain ⟨x, hxΩ, hfx, hstab⟩ := hex_top htop_ne
            exact ⟨x, hxΩ, hfx, le_top.trans hstab⟩
          · push Not at htop_ne
            have hsum_ne :
                (∑ x ∈ (dihedralSupport d).filter
                    (fun x : ℕ+ ↦ (m : ℕ) ∣ (x : ℕ) ∧ x ≠ m),
                  2 * coeffO2 d (OrbitType.mk (dihedralSubgroupO2 x))) ≠ 0 := by
              intro hsum0
              apply hm_ne
              linarith
            obtain ⟨x, hx_filt, hx_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
            simp only [Finset.mem_filter] at hx_filt
            have hx_coeff : coeffO2 d (OrbitType.mk (dihedralSubgroupO2 x)) ≠ 0 :=
              right_ne_zero_of_mul hx_term
            have hle : (m : ℕ) ≤ (x : ℕ) := Nat.le_of_dvd x.pos hx_filt.2.1
            have hlt : (m : ℕ) < (x : ℕ) :=
              lt_of_le_of_ne hle (fun heq ↦ hx_filt.2.2 (PNat.coe_injective heq.symm))
            obtain ⟨y, hyΩ, hfy, hstab⟩ := ih (N - (x : ℕ)) (by omega) x rfl hx_coeff
            have hsub_dm : dihedralSubgroupO2 m ≤ dihedralSubgroupO2 x := by
              rintro a ⟨z, hz, rfl | rfl⟩
              · rcases hx_filt.2.1 with ⟨q, hq⟩
                exact rotHom_mem_dihedralSubgroupO2_iff.mpr (by rw [hq, pow_mul, hz, one_pow])
              · rcases hx_filt.2.1 with ⟨q, hq⟩
                exact rotHom_mul_kappa_mem_dihedralSubgroupO2_iff.mpr
                  (by rw [hq, pow_mul, hz, one_pow])
            exact ⟨y, hyΩ, hfy, hsub_dm.trans hstab⟩
    exact conjugate_zero_stabilizer hadm hk_eq (hD_ind (N - (k : ℕ)) k rfl hk_ne)

/-- **Property `(G4)` Existence (`main.tex:362-363`)**:
if $n_H = \mathrm{coeff}^H(\deg(f, \Omega)) \neq 0$ for some closed finite-Weyl subgroup $H$,
then there exists $x \in \Omega$ with $f(x) = 0$ and $H \le G_x$. -/
theorem exists_zero_and_le_stabilizer_of_recurrence {deg : EquivariantDegreeMapO2}
    (hrec : SatisfiesBurnsideRecurrenceO2 deg)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    (horth : IsOrthogonalO2Rep V) {f : V → V} {Ω : Set V}
    (hadm : Dynamics.IsAdmissibleGPair O2 f Ω)
    {H : Subgroup O2} (hH : OrbitType.mk H ∈ closedFiniteWeylOrbitTypes)
    (hcoeff : coeffO2 (deg f Ω) (OrbitType.mk H) ≠ 0) :
    ∃ x ∈ Ω, f x = 0 ∧ H ≤ MulAction.stabilizer O2 x := by
  obtain ⟨htop, hSO2, hD⟩ := hrec horth hadm
  exact exists_zero_and_le_stabilizer_of_recurrence_at hadm htop hSO2 hD hH hcoeff

/-- **Property `(G5)` Multiplicativity (`main.tex:364-370`)**: if every closed mark $\Phi_H$
($H \in \Phi_0^{\mathrm{closed}}(O(2))$) splits multiplicatively, then
$\deg_{12} = \deg_1 \cdot \deg_2$ in $A(O(2))$. -/
theorem satisfiesMultiplicativity_of_markO2 {deg₁ deg₂ deg₁₂ : BurnsideRingO2}
    (hmark : ∀ oH ∈ closedFiniteWeylOrbitTypes, markO2 oH deg₁₂ = markO2 oH deg₁ * markO2 oH deg₂) :
    deg₁₂ = deg₁ * deg₂ :=
  markO2_injective fun oH hoH ↦ by rw [hmark oH hoH, markO2_mul hoH]

/-- **Equation `eq:RF-1` (`main.tex:418`) for $m \in \mathbb{N}_+$**:
any $d \in A(O(2))$ whose closed marks equal $(-1)^{\dim_{\mathbb{R}} \mathcal{V}_m^H}$
for all $H \in \Phi_0^{\mathrm{closed}}(O(2))$ coincides with
$\deg_{\mathcal{V}_m} = (O(2)) - (D_m)$. -/
theorem basicDegreeO2_pnat_eq_of_mark_fixed_dim (m : ℕ+) (d : BurnsideRingO2)
    (htop : markO2 (OrbitType.mk ⊤) d =
      (-1 : ℤ) ^ Module.finrank ℝ
        (Dynamics.fixedSubmodule ℝ (⊤ : Subgroup O2) (FoldedRepSpace m)))
    (hSO2 : markO2 (OrbitType.mk SO2) d =
      (-1 : ℤ) ^ Module.finrank ℝ
        (Dynamics.fixedSubmodule ℝ SO2 (FoldedRepSpace m)))
    (hD : ∀ k : ℕ+, markO2 (OrbitType.mk (dihedralSubgroupO2 k)) d =
      (-1 : ℤ) ^ Module.finrank ℝ
        (Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) (FoldedRepSpace m))) :
    d = basicDegreeO2 (m : ℕ) := by
  refine markO2_injective fun oH hoH ↦ ?_
  rcases mem_closedFiniteWeylOrbitTypes_iff.mp hoH with rfl | rfl | ⟨k, rfl⟩
  · rw [htop, finrank_fixedSubmodule_foldedRepSpace_top, pow_zero, basicDegreeO2_pnat,
      map_sub, markO2_basisO2, markO2_top_basisDihedral, sub_zero]
  · rw [hSO2, finrank_fixedSubmodule_foldedRepSpace_SO2, pow_zero, basicDegreeO2_pnat,
      map_sub, markO2_basisO2, markO2_SO2_basisDihedral, sub_zero]
  · rw [hD k, markO2_basicDegreeO2_dihedral]

/-- **Equation `eq:RF-1` (`main.tex:418`) for $\mathcal{V}_0 \simeq \mathbb{R}$**:
closed marks all equal to $(-1)^1 = -1$ uniquely determine $-(O(2)) = -\deg_{\mathcal{V}_0}$. -/
theorem neg_basisO2_eq_of_mark_trivial_dim (d : BurnsideRingO2)
    (htop : markO2 (OrbitType.mk ⊤) d = (-1 : ℤ) ^ (1 : ℕ))
    (hSO2 : markO2 (OrbitType.mk SO2) d = (-1 : ℤ) ^ (1 : ℕ))
    (hD : ∀ k : ℕ+, markO2 (OrbitType.mk (dihedralSubgroupO2 k)) d = (-1 : ℤ) ^ (1 : ℕ)) :
    d = -basicDegreeO2 0 := by
  refine markO2_injective fun oH hoH ↦ ?_
  rcases mem_closedFiniteWeylOrbitTypes_iff.mp hoH with rfl | rfl | ⟨k, rfl⟩
  · rw [htop, basicDegreeO2_zero, map_neg, markO2_basisO2]; norm_num
  · rw [hSO2, basicDegreeO2_zero, map_neg, markO2_basisO2]; norm_num
  · rw [hD k, basicDegreeO2_zero, map_neg, markO2_basisO2]; norm_num

end Papers.arxiv_2510_10901
