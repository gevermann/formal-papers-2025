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

public import Papers.arxiv_2510_10901.EquivariantDegreeO2Cutoff
public import Mathlib.Analysis.Normed.Lp.ProdLp

import PaperLib.Dynamics.FixedPoints.BorsukParity
import PaperLib.Dynamics.FixedPoints.RegularApproximation
import Papers.arxiv_2510_10901.Z2BrouwerParity

/-!
# Construction and Axioms `(G1)`–`(G6)` of the $O(2)$-Equivariant Brouwer Degree `degO2`

This module constructs `degO2 : EquivariantDegreeMapO2` valued in `BurnsideRingO2` for all
finite-dimensional continuous $O(2)$-representations, establishes all axioms `(G1)`–`(G6)`
(`thm:GpropDeg` existence and uniqueness under `eq:RF-0`), proves conjugation invariance and
Cartesian/`WithLp` product multiplicativity `(G5)`, and computes
`degO2 (-id) B(V_m) = basicDegreeO2 m` and `degO2 (-id) B(V_0) = -basisO2`.
-/

@[expose] public section

namespace MulAction
export PaperLib.MulAction (IsInvariantSet)
end MulAction

namespace Papers.arxiv_2510_10901

open Complex Metric Real
open scoped ENNReal Pointwise

/-! ### Construction of `degO2` and closed mark formulas -/

/-- The $O(2)$-equivariant Brouwer degree `degO2 f Ω : BurnsideRingO2` for admissible $O(2)$-pairs
`(f, Ω)` on finite-dimensional continuous $O(2)$-representations (`0` outside admissible pairs). -/
noncomputable def degO2 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    (f : V → V) (Ω : Set V) : BurnsideRingO2 := by
  classical
  exact if hf : Dynamics.IsAdmissibleGPair O2 f Ω then
    let K := Classical.choose (exists_cutoff_fixedSubmodule_dihedral_eq_top (V := V))
    ofMarksO2
      (fixedBrouwerDegreeO2 hf.isEquivariant Ω ⊤)
      (fixedBrouwerDegreeO2 hf.isEquivariant Ω SO2)
      (fun k ↦ fixedBrouwerDegreeO2 hf.isEquivariant Ω (dihedralSubgroupO2 k))
      K
  else 0

/-- Outside admissible $O(2)$-pairs, `degO2 f Ω = 0`. -/
theorem degO2_of_not_isAdmissibleGPair {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {f : V → V} {Ω : Set V} (hf : ¬ Dynamics.IsAdmissibleGPair O2 f Ω) :
    degO2 f Ω = 0 := by
  classical
  simp only [degO2, hf, ↓reduceDIte]

/-- Closed mark of `degO2 f Ω` at `(O(2))`. -/
theorem markO2_degO2_top {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {f : V → V} {Ω : Set V} (hf : Dynamics.IsAdmissibleGPair O2 f Ω) :
    markO2 (OrbitType.mk ⊤) (degO2 f Ω) = fixedBrouwerDegreeO2 hf.isEquivariant Ω ⊤ := by
  classical
  simp only [degO2, hf, ↓reduceDIte]
  exact markO2_top_ofMarksO2 _ _ _ _

/-- Closed mark of `degO2 f Ω` at `(SO(2))`. -/
theorem markO2_degO2_SO2 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {f : V → V} {Ω : Set V} (hf : Dynamics.IsAdmissibleGPair O2 f Ω) :
    markO2 (OrbitType.mk SO2) (degO2 f Ω) = fixedBrouwerDegreeO2 hf.isEquivariant Ω SO2 := by
  classical
  simp only [degO2, hf, ↓reduceDIte]
  exact markO2_SO2_ofMarksO2 (two_dvd_fixedBrouwerDegreeO2_SO2_sub_top hf) _ _

/-- Closed mark of `degO2 f Ω` at `(D_k)`. -/
theorem markO2_degO2_dihedral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {f : V → V} {Ω : Set V} (hf : Dynamics.IsAdmissibleGPair O2 f Ω) (k : ℕ+) :
    markO2 (OrbitType.mk (dihedralSubgroupO2 k)) (degO2 f Ω) =
      fixedBrouwerDegreeO2 hf.isEquivariant Ω (dihedralSubgroupO2 k) := by
  classical
  simp only [degO2, hf, ↓reduceDIte]
  exact markO2_dihedral_ofMarksO2 _
    (fun m ↦ two_dvd_fixedBrouwerDegreeO2_dihedral_sub_top hf m)
    (fun m hm ↦ fixedBrouwerDegreeO2_dihedral_eq_top_of_cutoff
      (Classical.choose_spec (exists_cutoff_fixedSubmodule_dihedral_eq_top (V := V)))
      hf.isEquivariant Ω hm)
    k

/-- **Property `(G6)` (`eq:RF-0`)**: `degO2` satisfies the Burnside recurrence formula. -/
theorem satisfiesBurnsideRecurrenceO2_degO2 : SatisfiesBurnsideRecurrenceO2 degO2 :=
  (satisfiesBurnsideRecurrenceO2_iff_markO2 degO2).mpr <| by
    intro _ _ _ _ _ _ _ _ _ _ hadm
    exact ⟨markO2_degO2_top hadm, markO2_degO2_SO2 hadm, markO2_degO2_dihedral hadm⟩

/-- `degO2 f ∅ = 0` for every $O(2)$-equivariant map $f$. -/
theorem degO2_empty {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {f : V → V} (hf : MulAction.IsEquivariant O2 f) :
    degO2 f ∅ = 0 := by
  have hadm := Dynamics.isAdmissibleGPair_empty hf
  refine markO2_injective fun oH hoH ↦ ?_
  rw [map_zero]
  rcases mem_closedFiniteWeylOrbitTypes_iff.mp hoH with rfl | rfl | ⟨k, rfl⟩
  · rw [markO2_degO2_top hadm, fixedBrouwerDegreeO2_def, fixedSliceO2_empty]; simp
  · rw [markO2_degO2_SO2 hadm, fixedBrouwerDegreeO2_def, fixedSliceO2_empty]; simp
  · rw [markO2_degO2_dihedral hadm k, fixedBrouwerDegreeO2_def, fixedSliceO2_empty]; simp

/-! ### Axioms `(G1)` Additivity, `(G2)` Homotopy, `(G3)` Normalization, `(G4)` Existence -/

private lemma isAdmissibleGPair_of_subset_disjoint_cover {V : Type*}
    [NormedAddCommGroup V] [DistribMulAction O2 V]
    {f : V → V} {Ω Ω₁ Ω₂ : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 f Ω)
    (hO₁ : IsOpen Ω₁) (hO₂ : IsOpen Ω₂) (hI₁ : MulAction.IsInvariantSet O2 Ω₁)
    (hdisj : Disjoint Ω₁ Ω₂) (h₁ : Ω₁ ⊆ Ω)
    (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂) :
    Dynamics.IsAdmissibleGPair O2 f Ω₁ := by
  refine ⟨hO₁, hadm.isBounded.subset h₁, hI₁, hadm.isEquivariant,
    hadm.continuousOn.mono (closure_mono h₁), fun x hx hfx ↦ ?_⟩
  by_cases hxΩ : x ∈ Ω
  · rcases hcov ⟨hxΩ, hfx⟩ with hx₁ | hx₂
    · exact hx.2 (hO₁.interior_eq.symm ▸ hx₁)
    · exact Set.disjoint_left.mp (hdisj.closure_left hO₂) hx.1 hx₂
  · exact hadm.ne_zero_on_frontier x ⟨closure_mono h₁ hx.1, hadm.isOpen.interior_eq.symm ▸ hxΩ⟩ hfx

private lemma fixedBrouwerDegreeO2_add_of_disjoint {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {f : V → V} {Ω Ω₁ Ω₂ : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 f Ω)
    (hO₁ : IsOpen Ω₁) (hO₂ : IsOpen Ω₂) (hdisj : Disjoint Ω₁ Ω₂) (h₁ : Ω₁ ⊆ Ω) (h₂ : Ω₂ ⊆ Ω)
    (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂) (H : Subgroup O2) :
    fixedBrouwerDegreeO2 hadm.isEquivariant Ω H =
      fixedBrouwerDegreeO2 hadm.isEquivariant Ω₁ H +
        fixedBrouwerDegreeO2 hadm.isEquivariant Ω₂ H := by
  have hadmH := hadm.isAdmissiblePair_restrictFixedSubmodule H
  refine Dynamics.tauCeti_brouwerDegree_add_of_disjoint hadmH.isOpen hadmH.isBounded
    hadmH.continuousOn (Dynamics.isOpen_fixedSubmoduleDomain hO₁)
    (Dynamics.isOpen_fixedSubmoduleDomain hO₂) (hdisj.preimage _)
    (Set.preimage_mono h₁) (Set.preimage_mono h₂) ?_
  rintro ⟨x, ⟨hx_cl, hx_not⟩, hfx⟩
  have hfx' : f x.1 = 0 := congrArg Subtype.val hfx
  by_cases hxΩ : x.1 ∈ Ω
  · exact hx_not (hcov ⟨hxΩ, hfx'⟩)
  · exact hadm.ne_zero_on_frontier x.1
      ⟨Dynamics.closure_fixedSubmoduleDomain_subset H Ω hx_cl,
        hadm.isOpen.interior_eq.symm ▸ hxΩ⟩ hfx'

/-- **Property `(G1)` Additivity (`main.tex:341-345`)**: if `Ω₁, Ω₂ ⊆ Ω` are disjoint open
$O(2)$-invariant subsets containing all zeros of `f` in `Ω`, then
`degO2 f Ω = degO2 f Ω₁ + degO2 f Ω₂`. -/
theorem degO2_additivity {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {f : V → V} {Ω Ω₁ Ω₂ : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 f Ω)
    (hO₁ : IsOpen Ω₁) (hO₂ : IsOpen Ω₂)
    (hI₁ : MulAction.IsInvariantSet O2 Ω₁) (hI₂ : MulAction.IsInvariantSet O2 Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂) (h₁ : Ω₁ ⊆ Ω) (h₂ : Ω₂ ⊆ Ω)
    (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂) :
    degO2 f Ω = degO2 f Ω₁ + degO2 f Ω₂ := by
  have hadm₁ := isAdmissibleGPair_of_subset_disjoint_cover hadm hO₁ hO₂ hI₁ hdisj h₁ hcov
  have hadm₂ := isAdmissibleGPair_of_subset_disjoint_cover hadm hO₂ hO₁ hI₂ hdisj.symm h₂
    (Set.union_comm Ω₁ Ω₂ ▸ hcov)
  refine markO2_injective fun oH hoH ↦ ?_
  rw [map_add]
  rcases mem_closedFiniteWeylOrbitTypes_iff.mp hoH with rfl | rfl | ⟨k, rfl⟩
  · rw [markO2_degO2_top hadm, markO2_degO2_top hadm₁, markO2_degO2_top hadm₂]
    exact fixedBrouwerDegreeO2_add_of_disjoint hadm hO₁ hO₂ hdisj h₁ h₂ hcov ⊤
  · rw [markO2_degO2_SO2 hadm, markO2_degO2_SO2 hadm₁, markO2_degO2_SO2 hadm₂]
    exact fixedBrouwerDegreeO2_add_of_disjoint hadm hO₁ hO₂ hdisj h₁ h₂ hcov SO2
  · rw [markO2_degO2_dihedral hadm k, markO2_degO2_dihedral hadm₁ k,
      markO2_degO2_dihedral hadm₂ k]
    exact fixedBrouwerDegreeO2_add_of_disjoint hadm hO₁ hO₂ hdisj h₁ h₂ hcov (dihedralSubgroupO2 k)

/-- **Excision** for `degO2`: if `Ω₀ ⊆ Ω` is open and $O(2)$-invariant and contains all zeros of
`f` in `Ω`, then `degO2 f Ω = degO2 f Ω₀`. -/
theorem degO2_excision {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {f : V → V} {Ω Ω₀ : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 f Ω)
    (hO₀ : IsOpen Ω₀) (hI₀ : MulAction.IsInvariantSet O2 Ω₀) (hsub : Ω₀ ⊆ Ω)
    (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₀) :
    degO2 f Ω = degO2 f Ω₀ := by
  rw [degO2_additivity hadm hO₀ isOpen_empty hI₀
    (PaperLib.MulAction.isInvariantSet_iff.mpr fun _ _ h ↦ h)
    (Set.disjoint_empty Ω₀) hsub (Set.empty_subset _) (by simpa using hcov),
    degO2_empty hadm.isEquivariant, add_zero]

private lemma fixedBrouwerDegreeO2_homotopy_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {h : ℝ → V → V} {Ω : Set V} (hhom : Dynamics.IsAdmissibleGHomotopy O2 h Ω)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (H : Subgroup O2) :
    fixedBrouwerDegreeO2
        (hhom.admissible_at (Set.left_mem_Icc.mpr zero_le_one)).isEquivariant Ω H =
      fixedBrouwerDegreeO2 (hhom.admissible_at ht).isEquivariant Ω H := by
  have h0 := hhom.admissible_at (Set.left_mem_Icc.mpr zero_le_one)
  let E := Dynamics.fixedSubmodule ℝ H V
  let U : Set E := fixedSliceO2 Ω H
  let τ : ℝ → ℝ := fun s ↦ max 0 (min 1 s) * t
  have hτ_mem : ∀ s : ℝ, τ s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
    ⟨mul_nonneg (le_max_left 0 _) ht.1,
      (mul_le_of_le_one_left ht.1 (max_le zero_le_one (min_le_left 1 s))).trans ht.2⟩
  have hτ_eq : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → τ s = s * t := fun hs ↦ by
    simp only [τ, (max_eq_right (le_min zero_le_one hs.1)).trans (min_eq_right hs.2)]
  let G : ℝ × E → E := fun q ↦
    ⟨h (τ q.1) q.2.1,
      (hhom.admissible_at (hτ_mem q.1)).isEquivariant.mapsTo_fixedSubmodule H q.2.2⟩
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1 ×ˢ closure U) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have hcomp : ContinuousOn (fun q : ℝ × E ↦ (τ q.1, q.2.1))
        (Set.Icc (0 : ℝ) 1 ×ˢ closure U) :=
      ((continuous_const.max (continuous_const.min continuous_fst)).mul
        continuous_const).continuousOn.prodMk
        (continuous_subtype_val.comp continuous_snd).continuousOn
    exact hhom.continuousOn_uncurry.comp hcomp fun q hq ↦
      ⟨hτ_mem q.1, Dynamics.closure_fixedSubmoduleDomain_subset H Ω hq.2⟩
  have hG_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier U, G (s, x) ≠ 0 := by
    intro s _ x hx hGx
    exact (hhom.admissible_at (hτ_mem s)).ne_zero_on_frontier x.1
      (Dynamics.frontier_fixedSubmoduleDomain_subset h0.isOpen hx) (congrArg Subtype.val hGx)
  have hhomB := TauCeti.brouwerDegree_eq_of_homotopyOn
    (Dynamics.isOpen_fixedSubmoduleDomain h0.isOpen)
    (Dynamics.isBounded_fixedSubmoduleDomain h0.isBounded) hG_cont hG_ne
  have hG0 : (fun x ↦ G (0, x)) = fixedRestrictionO2 h0.isEquivariant H := by
    ext x
    change h (τ 0) x.1 = h 0 x.1
    rw [hτ_eq (Set.left_mem_Icc.mpr zero_le_one), zero_mul]
  have hG1 : (fun x ↦ G (1, x)) = fixedRestrictionO2 (hhom.admissible_at ht).isEquivariant H := by
    ext x
    change h (τ 1) x.1 = h t x.1
    rw [hτ_eq (Set.right_mem_Icc.mpr zero_le_one), one_mul]
  rw [hG0, hG1] at hhomB
  exact hhomB

/-- **Property `(G2)` Homotopy Invariance (`main.tex:346-352`)**: `degO2 (h t) Ω` is constant
along any admissible $O(2)$-homotopy `h` on `Ω` for `t ∈ [0, 1]`. -/
theorem degO2_homotopy {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {h : ℝ → V → V} {Ω : Set V} (hhom : Dynamics.IsAdmissibleGHomotopy O2 h Ω)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    degO2 (h t₁) Ω = degO2 (h t₂) Ω := by
  have h_eq_zero : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1), degO2 (h t) Ω = degO2 (h 0) Ω := by
    intro t ht
    have hadm0 := hhom.admissible_at (Set.left_mem_Icc.mpr zero_le_one)
    have hadmt := hhom.admissible_at ht
    refine markO2_injective fun oH hoH ↦ ?_
    rcases mem_closedFiniteWeylOrbitTypes_iff.mp hoH with rfl | rfl | ⟨k, rfl⟩
    · rw [markO2_degO2_top hadmt, markO2_degO2_top hadm0]
      exact (fixedBrouwerDegreeO2_homotopy_zero hhom ht ⊤).symm
    · rw [markO2_degO2_SO2 hadmt, markO2_degO2_SO2 hadm0]
      exact (fixedBrouwerDegreeO2_homotopy_zero hhom ht SO2).symm
    · rw [markO2_degO2_dihedral hadmt k, markO2_degO2_dihedral hadm0 k]
      exact (fixedBrouwerDegreeO2_homotopy_zero hhom ht (dihedralSubgroupO2 k)).symm
  rw [h_eq_zero ht₁, h_eq_zero ht₂]

/-- **Property `(G3)` Normalization (`main.tex:353-357`)**: for any open bounded $O(2)$-invariant
neighborhood $\Omega$ of $0$, $\deg_{O(2)}(\mathrm{id}, \Omega) = (O(2))$. -/
theorem degO2_normalization {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {Ω : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 id Ω) (h0 : (0 : V) ∈ Ω) :
    degO2 id Ω = basisO2 :=
  deg_id_eq_basisO2_of_mark_eq hadm h0
    (markO2_degO2_top hadm) (markO2_degO2_SO2 hadm) (markO2_degO2_dihedral hadm)

/-- **Property `(G4)` Existence (`main.tex:362-363`)**:
if $\mathrm{coeff}^H(\deg_{O(2)}(f, \Omega)) \neq 0$ for some closed finite-Weyl subgroup $H$,
then there exists $x \in \Omega$ with $f(x) = 0$ and $H \le G_x$. -/
theorem degO2_existence {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {f : V → V} {Ω : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 f Ω)
    {H : Subgroup O2} (hH : OrbitType.mk H ∈ closedFiniteWeylOrbitTypes)
    (hcoeff : coeffO2 (degO2 f Ω) (OrbitType.mk H) ≠ 0) :
    ∃ x ∈ Ω, f x = 0 ∧ H ≤ MulAction.stabilizer O2 x := by
  obtain ⟨htop, hSO2, hD⟩ := (burnsideRecurrenceO2_iff_markO2_at (degO2 f Ω) _ _ _).mpr
    ⟨markO2_degO2_top hadm, markO2_degO2_SO2 hadm, markO2_degO2_dihedral hadm⟩
  exact exists_zero_and_le_stabilizer_of_recurrence_at hadm htop hSO2 hD hH hcoeff

/-! ### Conjugation invariance, `(G5)` Multiplicativity, and basic degrees -/

private lemma isEquivariant_symm_of_equiv {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [DistribMulAction O2 V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [DistribMulAction O2 V₂]
    (Φ : V₁ ≃L[ℝ] V₂) (hΦ : MulAction.IsEquivariant O2 Φ) :
    MulAction.IsEquivariant O2 Φ.symm :=
  MulAction.isEquivariant_iff.mpr fun g y ↦ Φ.injective <| by
    rw [Φ.apply_symm_apply, MulAction.isEquivariant_iff.mp hΦ g (Φ.symm y), Φ.apply_symm_apply]

private lemma isAdmissibleGPair_conj_equivariantCLE {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [DistribMulAction O2 V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [DistribMulAction O2 V₂]
    (Φ : V₁ ≃L[ℝ] V₂) (hΦ : MulAction.IsEquivariant O2 Φ) {f : V₁ → V₁} {Ω : Set V₁}
    (hadm : Dynamics.IsAdmissibleGPair O2 f Ω) :
    Dynamics.IsAdmissibleGPair O2 (Φ ∘ f ∘ Φ.symm) (Φ '' Ω) := by
  have hΦs := isEquivariant_symm_of_equiv Φ hΦ
  rw [Dynamics.isAdmissibleGPair_iff]
  refine ⟨Φ.toHomeomorph.isOpen_image.mpr hadm.isOpen,
    Φ.toContinuousLinearMap.lipschitzWith.isBounded_image hadm.isBounded, ?_, ?_, ?_, ?_⟩
  · rw [PaperLib.MulAction.isInvariantSet_iff]
    rintro g _ ⟨x, hx, rfl⟩
    refine ⟨g • x, (PaperLib.MulAction.isInvariantSet_iff.mp hadm.isInvariant) g hx, ?_⟩
    exact MulAction.isEquivariant_iff.mp hΦ g x
  · rw [MulAction.isEquivariant_iff]
    intro g y
    change Φ (f (Φ.symm (g • y))) = g • Φ (f (Φ.symm y))
    rw [MulAction.isEquivariant_iff.mp hΦs g y, MulAction.isEquivariant_iff.mp hadm.isEquivariant,
      MulAction.isEquivariant_iff.mp hΦ]
  · have hcl : closure (Φ '' Ω) = Φ.toHomeomorph '' closure Ω :=
      (Φ.toHomeomorph.image_closure Ω).symm
    rw [hcl]
    exact Φ.continuous.comp_continuousOn <| hadm.continuousOn.comp
      Φ.symm.continuous.continuousOn fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx
  · have hfr : frontier (Φ '' Ω) = Φ.toHomeomorph '' frontier Ω :=
      (Φ.toHomeomorph.image_frontier Ω).symm
    rw [hfr]
    rintro _ ⟨x, hx, rfl⟩ hzero
    exact hadm.ne_zero_on_frontier x hx (Φ.injective (by simpa using hzero))

private lemma isAdmissibleGPair_conj_equivariantCLE_iff {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [DistribMulAction O2 V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [DistribMulAction O2 V₂]
    (Φ : V₁ ≃L[ℝ] V₂) (hΦ : MulAction.IsEquivariant O2 Φ) (f : V₁ → V₁) (Ω : Set V₁) :
    Dynamics.IsAdmissibleGPair O2 (Φ ∘ f ∘ Φ.symm) (Φ '' Ω) ↔
      Dynamics.IsAdmissibleGPair O2 f Ω := by
  refine ⟨fun hadm' ↦ ?_, isAdmissibleGPair_conj_equivariantCLE Φ hΦ⟩
  have hΦs := isEquivariant_symm_of_equiv Φ hΦ
  have h1 := isAdmissibleGPair_conj_equivariantCLE Φ.symm hΦs hadm'
  have himg : Φ.symm '' (Φ '' Ω) = Ω := by
    ext x
    simp
  have hfun : (Φ.symm ∘ (Φ ∘ f ∘ Φ.symm) ∘ Φ.symm.symm) = f := by
    ext x
    simp
  rwa [himg, hfun] at h1

/-- Conjugation invariance of `degO2` under an $O(2)$-equivariant continuous linear equivalence
`Φ : V₁ ≃L[ℝ] V₂`. -/
theorem degO2_congr_equivariantCLE {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [DistribMulAction O2 V₁] [SMulCommClass O2 ℝ V₁] [ContinuousSMul O2 V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [DistribMulAction O2 V₂] [SMulCommClass O2 ℝ V₂] [ContinuousSMul O2 V₂]
    (Φ : V₁ ≃L[ℝ] V₂) (hΦ : MulAction.IsEquivariant O2 Φ) (f : V₁ → V₁) (Ω : Set V₁) :
    degO2 (Φ ∘ f ∘ Φ.symm) (Φ '' Ω) = degO2 f Ω := by
  by_cases hadm : Dynamics.IsAdmissibleGPair O2 f Ω
  · have hadm' := (isAdmissibleGPair_conj_equivariantCLE_iff Φ hΦ f Ω).mpr hadm
    have hΦs := isEquivariant_symm_of_equiv Φ hΦ
    have hfixed (H : Subgroup O2) :
        fixedBrouwerDegreeO2 hadm'.isEquivariant (Φ '' Ω) H =
          fixedBrouwerDegreeO2 hadm.isEquivariant Ω H := by
      let ΦH : Dynamics.fixedSubmodule ℝ H V₁ ≃L[ℝ] Dynamics.fixedSubmodule ℝ H V₂ :=
        { toFun := fun y ↦ ⟨Φ y.1, hΦ.mapsTo_fixedSubmodule H y.2⟩
          invFun := fun y ↦ ⟨Φ.symm y.1, hΦs.mapsTo_fixedSubmodule H y.2⟩
          left_inv := fun y ↦ Subtype.ext (Φ.symm_apply_apply y.1)
          right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1)
          map_add' := fun u v ↦ Subtype.ext (Φ.map_add u.1 v.1)
          map_smul' := fun r v ↦ Subtype.ext (Φ.map_smul r v.1)
          continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
      have himg : ΦH '' fixedSliceO2 Ω H = fixedSliceO2 (Φ '' Ω) H := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.1, hx, rfl⟩
        · rintro ⟨x, hx, hxy⟩
          refine ⟨⟨x, ?_⟩, hx, Subtype.ext hxy⟩
          have hfx := (Φ.symm_apply_apply x).symm.trans (congrArg Φ.symm hxy)
          rw [hfx]
          exact hΦs.mapsTo_fixedSubmodule H y.2
      have hmap : ΦH ∘ fixedRestrictionO2 hadm.isEquivariant H ∘ ΦH.symm =
          fixedRestrictionO2 hadm'.isEquivariant H := by
        ext y
        rfl
      have hconj := TauCeti.brouwerDegree_conj_continuousLinearEquiv ΦH
        (fixedRestrictionO2 hadm.isEquivariant H) (fixedSliceO2 Ω H) 0
      rw [himg, hmap, map_zero] at hconj
      exact hconj
    refine markO2_injective fun oH hoH ↦ ?_
    rcases mem_closedFiniteWeylOrbitTypes_iff.mp hoH with rfl | rfl | ⟨k, rfl⟩
    · rw [markO2_degO2_top hadm', markO2_degO2_top hadm, hfixed ⊤]
    · rw [markO2_degO2_SO2 hadm', markO2_degO2_SO2 hadm, hfixed SO2]
    · rw [markO2_degO2_dihedral hadm' k, markO2_degO2_dihedral hadm k,
        hfixed (dihedralSubgroupO2 k)]
  · have hadm' : ¬ Dynamics.IsAdmissibleGPair O2 (Φ ∘ f ∘ Φ.symm) (Φ '' Ω) := by
      rwa [isAdmissibleGPair_conj_equivariantCLE_iff Φ hΦ f Ω]
    rw [degO2_of_not_isAdmissibleGPair hadm', degO2_of_not_isAdmissibleGPair hadm]

private lemma isAdmissibleGPair_prodMap {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [DistribMulAction O2 V₁]
    [NormedAddCommGroup V₂] [DistribMulAction O2 V₂]
    {f₁ : V₁ → V₁} {Ω₁ : Set V₁} (hf₁ : Dynamics.IsAdmissibleGPair O2 f₁ Ω₁)
    {f₂ : V₂ → V₂} {Ω₂ : Set V₂} (hf₂ : Dynamics.IsAdmissibleGPair O2 f₂ Ω₂) :
    Dynamics.IsAdmissibleGPair O2 (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) := by
  rw [Dynamics.isAdmissibleGPair_iff]
  refine ⟨hf₁.isOpen.prod hf₂.isOpen, hf₁.isBounded.prod hf₂.isBounded, ?_, ?_, ?_, ?_⟩
  · rw [PaperLib.MulAction.isInvariantSet_iff]
    rintro g ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    exact ⟨(PaperLib.MulAction.isInvariantSet_iff.mp hf₁.isInvariant) g hx₁,
      (PaperLib.MulAction.isInvariantSet_iff.mp hf₂.isInvariant) g hx₂⟩
  · rw [MulAction.isEquivariant_iff]
    rintro g ⟨x₁, x₂⟩
    exact Prod.ext (MulAction.isEquivariant_iff.mp hf₁.isEquivariant g x₁)
      (MulAction.isEquivariant_iff.mp hf₂.isEquivariant g x₂)
  · rw [closure_prod_eq]
    exact hf₁.continuousOn.prodMap hf₂.continuousOn
  · rw [frontier_prod_eq]
    rintro ⟨x₁, x₂⟩ (⟨_, hx₂⟩ | ⟨hx₁, _⟩) hzero
    · exact hf₂.ne_zero_on_frontier x₂ hx₂ (congrArg Prod.snd hzero)
    · exact hf₁.ne_zero_on_frontier x₁ hx₁ (congrArg Prod.fst hzero)

/-- **Property `(G5)` Multiplicativity on Cartesian products (`main.tex:364-370`)**:
`degO2 (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = degO2 f₁ Ω₁ * degO2 f₂ Ω₂`. -/
theorem degO2_multiplicativity_prod {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [DistribMulAction O2 V₁] [SMulCommClass O2 ℝ V₁] [ContinuousSMul O2 V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [DistribMulAction O2 V₂] [SMulCommClass O2 ℝ V₂] [ContinuousSMul O2 V₂]
    {f₁ : V₁ → V₁} {Ω₁ : Set V₁} (hf₁ : Dynamics.IsAdmissibleGPair O2 f₁ Ω₁)
    {f₂ : V₂ → V₂} {Ω₂ : Set V₂} (hf₂ : Dynamics.IsAdmissibleGPair O2 f₂ Ω₂) :
    degO2 (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = degO2 f₁ Ω₁ * degO2 f₂ Ω₂ := by
  have hadm₁₂ := isAdmissibleGPair_prodMap hf₁ hf₂
  have hfixed (H : Subgroup O2) :
      fixedBrouwerDegreeO2 hadm₁₂.isEquivariant (Ω₁ ×ˢ Ω₂) H =
        fixedBrouwerDegreeO2 hf₁.isEquivariant Ω₁ H *
          fixedBrouwerDegreeO2 hf₂.isEquivariant Ω₂ H := by
    let eH : Dynamics.fixedSubmodule ℝ H (V₁ × V₂) ≃L[ℝ]
        Dynamics.fixedSubmodule ℝ H V₁ × Dynamics.fixedSubmodule ℝ H V₂ :=
      { toFun := fun y ↦
          (⟨y.1.1, Dynamics.mem_fixedSubmodule_iff.mpr fun g hg ↦
              congrArg Prod.fst ((Dynamics.mem_fixedSubmodule_iff.mp y.2) g hg)⟩,
           ⟨y.1.2, Dynamics.mem_fixedSubmodule_iff.mpr fun g hg ↦
              congrArg Prod.snd ((Dynamics.mem_fixedSubmodule_iff.mp y.2) g hg)⟩)
        invFun := fun y ↦
          ⟨(y.1.1, y.2.1), Dynamics.mem_fixedSubmodule_iff.mpr fun g hg ↦
              Prod.ext ((Dynamics.mem_fixedSubmodule_iff.mp y.1.2) g hg)
                ((Dynamics.mem_fixedSubmodule_iff.mp y.2.2) g hg)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun :=
          ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        continuous_invFun :=
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
    have himg : eH '' fixedSliceO2 (Ω₁ ×ˢ Ω₂) H = fixedSliceO2 Ω₁ H ×ˢ fixedSliceO2 Ω₂ H := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · rintro ⟨hx₁, hx₂⟩
        exact ⟨eH.symm y, ⟨hx₁, hx₂⟩, eH.apply_symm_apply y⟩
    have hmap : eH ∘ fixedRestrictionO2 hadm₁₂.isEquivariant H ∘ eH.symm =
        Prod.map (fixedRestrictionO2 hf₁.isEquivariant H)
          (fixedRestrictionO2 hf₂.isEquivariant H) := by
      ext y <;> rfl
    have hadm₁H := hf₁.isAdmissiblePair_restrictFixedSubmodule H
    have hadm₂H := hf₂.isAdmissiblePair_restrictFixedSubmodule H
    have hprod := Dynamics.tauCeti_brouwerDegree_prodMap hadm₁H.isOpen hadm₁H.isBounded
      hadm₁H.continuousOn hadm₁H.notMem_image_frontier hadm₂H.isOpen hadm₂H.isBounded
      hadm₂H.continuousOn hadm₂H.notMem_image_frontier
    have hconj := TauCeti.brouwerDegree_conj_continuousLinearEquiv eH
      (fixedRestrictionO2 hadm₁₂.isEquivariant H) (fixedSliceO2 (Ω₁ ×ˢ Ω₂) H) 0
    rw [himg, hmap, map_zero] at hconj
    rw [fixedBrouwerDegreeO2_def, ← hconj]
    exact hprod
  refine satisfiesMultiplicativity_of_markO2 fun oH hoH ↦ ?_
  rcases mem_closedFiniteWeylOrbitTypes_iff.mp hoH with rfl | rfl | ⟨k, rfl⟩
  · rw [markO2_degO2_top hadm₁₂, markO2_degO2_top hf₁, markO2_degO2_top hf₂, hfixed ⊤]
  · rw [markO2_degO2_SO2 hadm₁₂, markO2_degO2_SO2 hf₁, markO2_degO2_SO2 hf₂, hfixed SO2]
  · rw [markO2_degO2_dihedral hadm₁₂ k, markO2_degO2_dihedral hf₁ k,
      markO2_degO2_dihedral hf₂ k, hfixed (dihedralSubgroupO2 k)]

/-- Continuity of a group/monoid action on `WithLp p (V₁ × V₂)` induced from the factors. -/
scoped instance instContinuousSMulWithLpProd {G : Type*} {p : ℝ≥0∞} {V₁ V₂ : Type*}
    [TopologicalSpace G] [TopologicalSpace V₁] [TopologicalSpace V₂]
    [SMul G V₁] [SMul G V₂] [ContinuousSMul G V₁] [ContinuousSMul G V₂] :
    ContinuousSMul G (WithLp p (V₁ × V₂)) where
  continuous_smul := by
    have hfun : (fun q : G × WithLp p (V₁ × V₂) ↦ q.1 • q.2) =
        WithLp.toLp p ∘ (fun q : G × (V₁ × V₂) ↦ q.1 • q.2) ∘
          Prod.map id (WithLp.ofLp (p := p)) := rfl
    rw [hfun]
    exact (WithLp.prod_continuous_toLp p V₁ V₂).comp
      (continuous_smul.comp (continuous_id.prodMap (WithLp.prod_continuous_ofLp p V₁ V₂)))

/-- **Property `(G5)` Multiplicativity on `WithLp 2 (V₁ × V₂)` product domains**:
the degree of `WithLp.map 2 (Prod.map f₁ f₂)` on
`(WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂) ⁻¹' (Ω₁ ×ˢ Ω₂)`
equals `degO2 f₁ Ω₁ * degO2 f₂ Ω₂`. -/
theorem degO2_multiplicativity_withLp_prod {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [DistribMulAction O2 V₁] [SMulCommClass O2 ℝ V₁] [ContinuousSMul O2 V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [DistribMulAction O2 V₂] [SMulCommClass O2 ℝ V₂] [ContinuousSMul O2 V₂]
    {f₁ : V₁ → V₁} {Ω₁ : Set V₁} (hf₁ : Dynamics.IsAdmissibleGPair O2 f₁ Ω₁)
    {f₂ : V₂ → V₂} {Ω₂ : Set V₂} (hf₂ : Dynamics.IsAdmissibleGPair O2 f₂ Ω₂) :
    degO2 (WithLp.map 2 (Prod.map f₁ f₂))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂) ⁻¹' (Ω₁ ×ˢ Ω₂)) =
      degO2 f₁ Ω₁ * degO2 f₂ Ω₂ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂
  have he_symm : MulAction.IsEquivariant O2 e.symm :=
    MulAction.isEquivariant_iff.mpr fun _ _ ↦ rfl
  have himg : e.symm '' (Ω₁ ×ˢ Ω₂) = e ⁻¹' (Ω₁ ×ˢ Ω₂) :=
    e.symm.toEquiv.image_eq_preimage_symm (Ω₁ ×ˢ Ω₂)
  have hmap : (e.symm ∘ Prod.map f₁ f₂ ∘ e.symm.symm) = WithLp.map 2 (Prod.map f₁ f₂) := by
    ext x
    rfl
  rw [← himg, ← hmap, degO2_congr_equivariantCLE e.symm he_symm]
  exact degO2_multiplicativity_prod hf₁ hf₂

private lemma isOrthogonalO2Rep_of_isInvariantSet_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {r : ℝ} (hr : 0 < r) (hinv : MulAction.IsInvariantSet O2 (Metric.ball (0 : V) r)) :
    IsOrthogonalO2Rep V := by
  have hle : ∀ (g : O2) (v : V), ‖g • v‖ ≤ ‖v‖ := by
    intro g v
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖g • v‖ := (norm_nonneg v).trans_lt hlt
    let t : ℝ := r / ‖g • v‖
    have ht_pos : 0 < t := div_pos hr hpos
    have hw_mem : t • v ∈ Metric.ball (0 : V) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
        div_mul_eq_mul_div, div_lt_iff₀ hpos]
      exact mul_lt_mul_of_pos_left hlt hr
    have hgw_mem := (PaperLib.MulAction.isInvariantSet_iff.mp hinv) g hw_mem
    rw [Metric.mem_ball, dist_zero_right, smul_comm, norm_smul, Real.norm_of_nonneg ht_pos.le,
      div_mul_cancel₀ _ hpos.ne'] at hgw_mem
    exact lt_irrefl r hgw_mem
  intro g v
  exact le_antisymm (hle g v) (by simpa using hle g⁻¹ (g • v))

/-- **Property `(G5)` Multiplicativity on Hilbert-sum balls `Metric.ball 0 r` in
`WithLp 2 (V₁ × V₂)`** when `0` is the sole zero on `Metric.closedBall 0 r`. -/
theorem degO2_multiplicativity_withLp_ball {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [DistribMulAction O2 V₁] [SMulCommClass O2 ℝ V₁] [ContinuousSMul O2 V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [DistribMulAction O2 V₂] [SMulCommClass O2 ℝ V₂] [ContinuousSMul O2 V₂]
    {r : ℝ} (hr : 0 < r)
    {f₁ : V₁ → V₁} (hf₁ : Dynamics.IsAdmissibleGPair O2 f₁ (Metric.ball 0 r))
    (hf₁_zero : ∀ x₁ ∈ Metric.closedBall 0 r \ {0}, f₁ x₁ ≠ 0)
    {f₂ : V₂ → V₂} (hf₂ : Dynamics.IsAdmissibleGPair O2 f₂ (Metric.ball 0 r))
    (hf₂_zero : ∀ x₂ ∈ Metric.closedBall 0 r \ {0}, f₂ x₂ ≠ 0) :
    degO2 (WithLp.map 2 (Prod.map f₁ f₂)) (Metric.ball (0 : WithLp 2 (V₁ × V₂)) r) =
      degO2 f₁ (Metric.ball 0 r) * degO2 f₂ (Metric.ball 0 r) := by
  have horth₁ := isOrthogonalO2Rep_of_isInvariantSet_ball hr hf₁.isInvariant
  have horth₂ := isOrthogonalO2Rep_of_isInvariantSet_ball hr hf₂.isInvariant
  have horth₁₂ : IsOrthogonalO2Rep (WithLp 2 (V₁ × V₂)) := fun g x ↦ by
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2,
      show (g • x).fst = g • x.fst from rfl, show (g • x).snd = g • x.snd from rfl,
      horth₁ g x.fst, horth₂ g x.snd]
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂
  let F : WithLp 2 (V₁ × V₂) → WithLp 2 (V₁ × V₂) := WithLp.map 2 (Prod.map f₁ f₂)
  let B₂ : Set (WithLp 2 (V₁ × V₂)) := Metric.ball 0 r
  let W : Set (WithLp 2 (V₁ × V₂)) := Metric.ball 0 (r / 2)
  let P₂ : Set (WithLp 2 (V₁ × V₂)) := e ⁻¹' (Metric.ball 0 r ×ˢ Metric.ball 0 r)
  have he_symm : MulAction.IsEquivariant O2 e.symm :=
    MulAction.isEquivariant_iff.mpr fun _ _ ↦ rfl
  have hadm_prod := isAdmissibleGPair_prodMap hf₁ hf₂
  have hadm_P₂ : Dynamics.IsAdmissibleGPair O2 F P₂ := by
    have himg : e.symm '' (Metric.ball 0 r ×ˢ Metric.ball 0 r) = P₂ :=
      e.symm.toEquiv.image_eq_preimage_symm _
    have hmap : (e.symm ∘ Prod.map f₁ f₂ ∘ e.symm.symm) = F := by ext x; rfl
    rw [← himg, ← hmap]
    exact isAdmissibleGPair_conj_equivariantCLE e.symm he_symm hadm_prod
  have hB₂P₂ : B₂ ⊆ P₂ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact ⟨Metric.mem_ball.mpr (by
        rw [dist_zero_right]; exact (WithLp.norm_fst_le V₁ x).trans_lt hx),
      Metric.mem_ball.mpr (by
        rw [dist_zero_right]; exact (WithLp.norm_snd_le V₁ x).trans_lt hx)⟩
  have hzero_sole : ∀ x : WithLp 2 (V₁ × V₂), ‖x.fst‖ ≤ r → ‖x.snd‖ ≤ r → F x = 0 → x = 0 := by
    intro x hx₁ hx₂ hFx
    have hx₁_zero : x.fst = 0 := by
      by_contra hne
      exact hf₁_zero x.fst ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx₁), hne⟩
        (congrArg WithLp.fst hFx)
    have hx₂_zero : x.snd = 0 := by
      by_contra hne
      exact hf₂_zero x.snd ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx₂), hne⟩
        (congrArg WithLp.snd hFx)
    exact e.injective (Prod.ext hx₁_zero hx₂_zero)
  have hadm_B₂ : Dynamics.IsAdmissibleGPair O2 F B₂ := by
    refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_, hadm_P₂.isEquivariant,
      hadm_P₂.continuousOn.mono (closure_mono hB₂P₂), fun x hx hFx ↦ ?_⟩
    · rw [PaperLib.MulAction.isInvariantSet_iff]
      intro g x hx
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      rwa [horth₁₂ g x]
    · have hxs : x ∈ Metric.sphere (0 : WithLp 2 (V₁ × V₂)) r := frontier_ball_subset_sphere hx
      have hx_norm : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hxs
      have hx0 : x = 0 := hzero_sole x
        ((WithLp.norm_fst_le V₁ x).trans hx_norm.le)
        ((WithLp.norm_snd_le V₁ x).trans hx_norm.le) hFx
      rw [hx0, norm_zero] at hx_norm
      exact hr.ne hx_norm
  have hinv_W : MulAction.IsInvariantSet O2 W := by
    rw [PaperLib.MulAction.isInvariantSet_iff]
    intro g x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rwa [horth₁₂ g x]
  have hWB₂ : W ⊆ B₂ := Metric.ball_subset_ball (half_le_self hr.le)
  have hWP₂ : W ⊆ P₂ := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact ⟨Metric.mem_ball.mpr (by
        rw [dist_zero_right]
        exact (WithLp.norm_fst_le V₁ x).trans_lt (hx.trans (half_lt_self hr))),
      Metric.mem_ball.mpr (by
        rw [dist_zero_right]
        exact (WithLp.norm_snd_le V₁ x).trans_lt (hx.trans (half_lt_self hr)))⟩
  have hcov_B₂ : {x : WithLp 2 (V₁ × V₂) | x ∈ B₂ ∧ F x = 0} ⊆ W := fun x ⟨hx, hFx⟩ ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx0 := hzero_sole x ((WithLp.norm_fst_le V₁ x).trans hx.le)
      ((WithLp.norm_snd_le V₁ x).trans hx.le) hFx
    rw [hx0]
    exact Metric.mem_ball_self (half_pos hr)
  have hcov_P₂ : {x : WithLp 2 (V₁ × V₂) | x ∈ P₂ ∧ F x = 0} ⊆ W := fun x ⟨hx, hFx⟩ ↦ by
    have hx₁ : ‖x.fst‖ ≤ r := by
      have := hx.1
      rw [Metric.mem_ball, dist_zero_right] at this
      exact this.le
    have hx₂ : ‖x.snd‖ ≤ r := by
      have := hx.2
      rw [Metric.mem_ball, dist_zero_right] at this
      exact this.le
    rw [hzero_sole x hx₁ hx₂ hFx]
    exact Metric.mem_ball_self (half_pos hr)
  rw [degO2_excision hadm_B₂ Metric.isOpen_ball hinv_W hWB₂ hcov_B₂,
    ← degO2_excision hadm_P₂ Metric.isOpen_ball hinv_W hWP₂ hcov_P₂]
  exact degO2_multiplicativity_withLp_prod hf₁ hf₂

private lemma fixedBrouwerDegreeO2_neg_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    (horth : IsOrthogonalO2Rep V) (H : Subgroup O2) :
    fixedBrouwerDegreeO2 (isAdmissibleGPair_neg_id_ball horth).isEquivariant
        (Metric.ball 0 1) H =
      (-1 : ℤ) ^ Module.finrank ℝ (Dynamics.fixedSubmodule ℝ H V) := by
  have hrest :
      fixedRestrictionO2 (isAdmissibleGPair_neg_id_ball horth).isEquivariant H =
        fun y : Dynamics.fixedSubmodule ℝ H V ↦ -y := rfl
  have hslice :
      fixedSliceO2 (Metric.ball (0 : V) 1) H =
        Metric.ball (0 : Dynamics.fixedSubmodule ℝ H V) 1 := by
    ext y
    simp only [mem_fixedSliceO2_iff, Metric.mem_ball, dist_zero_right]
    rfl
  rw [fixedBrouwerDegreeO2_def, hrest, hslice]
  exact brouwerDegree_neg_unit_ball_eq_neg_one_pow_finrank

/-- Evaluation of `degO2` on `(-id, B(V_m))`:
$\deg_{O(2)}(-\mathrm{id}, B(\mathcal{V}_m)) = \deg_{\mathcal{V}_m} = (O(2)) - (D_m)$ (`m : ℕ+`). -/
theorem degO2_neg_ball_foldedRepSpace (m : ℕ+) :
    degO2 (fun v : FoldedRepSpace m ↦ -v) (Metric.ball 0 1) = basicDegreeO2 (m : ℕ) := by
  have hadm := isAdmissibleGPair_neg_id_ball (isOrthogonalO2Rep_foldedRepSpace m)
  refine basicDegreeO2_pnat_eq_of_mark_fixed_dim m _ ?_ ?_ fun k ↦ ?_
  · rw [markO2_degO2_top hadm,
      fixedBrouwerDegreeO2_neg_unit_ball (isOrthogonalO2Rep_foldedRepSpace m)]
  · rw [markO2_degO2_SO2 hadm,
      fixedBrouwerDegreeO2_neg_unit_ball (isOrthogonalO2Rep_foldedRepSpace m)]
  · rw [markO2_degO2_dihedral hadm k,
      fixedBrouwerDegreeO2_neg_unit_ball (isOrthogonalO2Rep_foldedRepSpace m)]

/-- Evaluation of `degO2` on `(-id, B(V_0))`:
$\deg_{O(2)}(-\mathrm{id}, B(\mathcal{V}_0)) = -(O(2))$. -/
theorem degO2_neg_ball_trivialRepSpace :
    degO2 (fun v : TrivialRepSpace ↦ -v) (Metric.ball 0 1) = -basisO2 := by
  have hadm := isAdmissibleGPair_neg_id_ball isOrthogonalO2Rep_trivialRepSpace
  rw [← basicDegreeO2_zero]
  refine neg_basisO2_eq_of_mark_trivial_dim _ ?_ ?_ fun k ↦ ?_
  · rw [markO2_degO2_top hadm, fixedBrouwerDegreeO2_neg_unit_ball isOrthogonalO2Rep_trivialRepSpace,
      finrank_fixedSubmodule_trivialRepSpace]
  · rw [markO2_degO2_SO2 hadm, fixedBrouwerDegreeO2_neg_unit_ball isOrthogonalO2Rep_trivialRepSpace,
      finrank_fixedSubmodule_trivialRepSpace]
  · rw [markO2_degO2_dihedral hadm k,
      fixedBrouwerDegreeO2_neg_unit_ball isOrthogonalO2Rep_trivialRepSpace,
      finrank_fixedSubmodule_trivialRepSpace]

end Papers.arxiv_2510_10901
