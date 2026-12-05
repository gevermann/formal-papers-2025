module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Martínez-Montejano, Héctor Méndez,
   Yajaida N. Velázquez-Inzunza, "The hyperspace {\omega}(f) when f is a transitive dendrite
   mapping", arXiv:2502.02778, https://arxiv.org/abs/2502.02778v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.OmegaLimit
public import PaperLib.Topology.Connected.DendriteFreeArc
public import PaperLib.Topology.Hyperspace.VietorisClosure

import PaperLib.Topology.Hyperspace.Hausdorff
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Hyperspace of $\omega$-Limit Sets and Topological Disconnectedness Results

This module defines the hyperspace $\omega(f)$ of all $\omega$-limit sets of a continuous self-map
$f : X \to X$ on a compact Hausdorff space $X$ inside the Vietoris/Hausdorff hyperspace
`TopologicalSpace.NonemptyCompacts X` (`Papers.arxiv_2502_02778.omegaHyperspace`), and proves the
general structural results from Sections 1–3 of `arXiv:2502.02778` (Martínez-Montejano, Méndez,
and Velázquez-Inzunza, 2025):

1. Empty interior of $\omega(f)$ whenever $X$ has no isolated points.
2. Total separatedness (and hence total disconnectedness) of $\omega(f)$ on any dendrite $D$ when
   every nondegenerate arc interior $(a, b)$ contains a point with $\omega(c, f) = D$.
3. Total separatedness and total disconnectedness of $\omega(f)$ for positively topologically
   transitive maps on dendrites where every arc contains a free arc, on dendrites with closed
   endpoint set, and on $[0, 1]$.

## Main declarations

- `Papers.arxiv_2502_02778.omegaLimitCompact`,
  `Papers.arxiv_2502_02778.omegaHyperspace`: compact $\omega$-limit set and the hyperspace
  $\omega(f) \subseteq \mathcal{K}(X)$.
- `Papers.arxiv_2502_02778.interior_omegaHyperspace_eq_empty`: empty interior theorem for
  spaces without isolated points.
- `Papers.arxiv_2502_02778.totallySeparatedSpace_omegaHyperspace`,
  `Papers.arxiv_2502_02778.totallyDisconnectedSpace_omegaHyperspace`: total separatedness and
  total disconnectedness under dense full-$\omega$-limit points on arc interiors.
- `Papers.arxiv_2502_02778.totallySeparatedSpace_omegaHyperspace_of_freeArc`,
  `Papers.arxiv_2502_02778.totallyDisconnectedSpace_omegaHyperspace_of_freeArc`: corollary for
  transitive maps on dendrites in which every arc contains a free arc.
- `Papers.arxiv_2502_02778.totallySeparatedSpace_omegaHyperspace_of_isClosed_endPoints`,
  `Papers.arxiv_2502_02778.totallyDisconnectedSpace_omegaHyperspace_of_isClosed_endPoints`:
  corollary for transitive maps on dendrites with closed endpoint set.
- `Papers.arxiv_2502_02778.totallySeparatedSpace_omegaHyperspace_unitInterval`,
  `Papers.arxiv_2502_02778.totallyDisconnectedSpace_omegaHyperspace_unitInterval`: corollary for
  transitive maps on `[0, 1]`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Section 1 definition of $\omega(f)$ (`main.tex:192`):
  `Papers.arxiv_2502_02778.omegaLimitCompact`,
  `Papers.arxiv_2502_02778.omegaHyperspace`.
- Section 2 background results (`main.tex:204-244`): proved in
  `PaperLib.Dynamics.Topological.OmegaLimit`,
  `PaperLib.Topology.Connected.Dendrite`, and
  `PaperLib.Topology.Hyperspace.VietorisClosure`.
- Theorem 3.1 (`main.tex:258-268`):
  `Papers.arxiv_2502_02778.interior_omegaHyperspace_eq_empty`.
- Theorem 3.2 (`main.tex:272-317`):
  `Papers.arxiv_2502_02778.totallySeparatedSpace_omegaHyperspace`,
  `Papers.arxiv_2502_02778.totallyDisconnectedSpace_omegaHyperspace`.
- Corollary 3.3 (`main.tex:321-332`):
  `Papers.arxiv_2502_02778.totallySeparatedSpace_omegaHyperspace_of_freeArc`,
  `Papers.arxiv_2502_02778.totallyDisconnectedSpace_omegaHyperspace_of_freeArc`.
- Corollary 3.4 (`main.tex:334-354`):
  `Papers.arxiv_2502_02778.totallySeparatedSpace_omegaHyperspace_of_isClosed_endPoints`,
  `Papers.arxiv_2502_02778.totallyDisconnectedSpace_omegaHyperspace_of_isClosed_endPoints`.
- Corollary 3.5 (`main.tex:359-361`):
  `Papers.arxiv_2502_02778.totallySeparatedSpace_omegaHyperspace_unitInterval`,
  `Papers.arxiv_2502_02778.totallyDisconnectedSpace_omegaHyperspace_unitInterval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Topology TopologicalSpace Dynamics PaperLib.Dynamics

section HyperspaceDefinition

variable {X : Type*} [TopologicalSpace X]

/-- The hyperspace $\omega(f) \subseteq 2^X$ of all $\omega$-limit sets of a map $f : X \to X$. -/
def omegaHyperspace (f : X → X) : Set (NonemptyCompacts X) :=
  {A : NonemptyCompacts X | ∃ x : X, (A : Set X) = discreteOmegaLimit f x}

lemma omegaHyperspace_def (f : X → X) :
    omegaHyperspace f = {A : NonemptyCompacts X | ∃ x : X, (A : Set X) = discreteOmegaLimit f x} :=
  (rfl)

@[simp, grind =]
lemma mem_omegaHyperspace_iff {f : X → X} {A : NonemptyCompacts X} :
    A ∈ omegaHyperspace f ↔ ∃ x : X, (A : Set X) = discreteOmegaLimit f x :=
  Iff.rfl

private lemma nonempty_discreteOmegaLimit_of_compact [CompactSpace X] (f : X → X) (x : X) :
    (discreteOmegaLimit f x).Nonempty := by
  rw [discreteOmegaLimit_eq_iInter_closure]
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun N ↦ closure ((fun n : ℕ ↦ f^[n] x) '' Set.Ici N))
    (fun N ↦ closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.le_succ N))))
    (fun N ↦ ⟨f^[N] x, subset_closure ⟨N, Set.mem_Ici.mpr le_rfl, rfl⟩⟩)
    isClosed_closure.isCompact (fun _ ↦ isClosed_closure)

/-- The $\omega$-limit set `Dynamics.discreteOmegaLimit f x` packaged as an element of
`TopologicalSpace.NonemptyCompacts X` on a compact space. -/
def omegaLimitCompact [CompactSpace X] (f : X → X) (x : X) : NonemptyCompacts X :=
  ⟨⟨discreteOmegaLimit f x, isCompact_discreteOmegaLimit f x⟩,
    nonempty_discreteOmegaLimit_of_compact f x⟩

lemma omegaLimitCompact_def [CompactSpace X] (f : X → X) (x : X) :
    omegaLimitCompact f x =
      ⟨⟨discreteOmegaLimit f x, isCompact_discreteOmegaLimit f x⟩,
        nonempty_discreteOmegaLimit_of_compact f x⟩ :=
  (rfl)

@[simp, grind =]
lemma coe_omegaLimitCompact [CompactSpace X] (f : X → X) (x : X) :
    (omegaLimitCompact f x : Set X) = discreteOmegaLimit f x := by
  rw [omegaLimitCompact_def]
  rfl

lemma omegaLimitCompact_mem_omegaHyperspace [CompactSpace X] (f : X → X) (x : X) :
    omegaLimitCompact f x ∈ omegaHyperspace f :=
  ⟨x, coe_omegaLimitCompact f x⟩

lemma omegaHyperspace_eq_range [CompactSpace X] (f : X → X) :
    omegaHyperspace f = Set.range (omegaLimitCompact f) := by
  ext A
  simp only [mem_omegaHyperspace_iff, Set.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, SetLike.coe_injective ((coe_omegaLimitCompact f x).trans hx.symm)⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, (congrArg SetLike.coe hx).symm.trans (coe_omegaLimitCompact f x)⟩⟩

end HyperspaceDefinition

section EmptyInteriorTheorem

private lemma exists_mem_open_sdiff_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) {W : Set X} (hWo : IsOpen W) (hWne : W.Nonempty)
    {S : Set X} (hS : S.Finite) : (W \ S).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
  have hW_fin : W.Finite := hS.subset hempty
  obtain ⟨w, hwW⟩ := hWne
  have hSw_closed : IsClosed (W \ {w}) := (hW_fin.sdiff (t := {w})).isClosed
  have hsing_eq : ({w} : Set X) = W \ (W \ {w}) := by
    ext z
    simp only [mem_singleton_iff, mem_sdiff, not_and, not_not]
    exact ⟨by rintro rfl; exact ⟨hwW, fun _ ↦ rfl⟩, fun ⟨hzW, hz⟩ ↦ hz hzW⟩
  exact hno w (hsing_eq ▸ hWo.sdiff hSw_closed)

private lemma exists_inj_fin_mem_open {X : Type*} [TopologicalSpace X] [T1Space X]
    (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) {k : ℕ} (U : Fin k → Set X)
    (hUo : ∀ j, IsOpen (U j)) (hUne : ∀ j, (U j).Nonempty) :
    ∃ x : Fin k → X, Function.Injective x ∧ ∀ j, x j ∈ U j := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨x₀, hx₀_inj, hx₀_mem⟩ :=
      ih (fun j ↦ U j.castSucc) (fun j ↦ hUo j.castSucc) (fun j ↦ hUne j.castSucc)
    obtain ⟨y, hyU, hy_not⟩ := exists_mem_open_sdiff_finite hno (hUo (Fin.last k))
      (hUne (Fin.last k)) (Set.finite_range x₀)
    let x : Fin (k + 1) → X := Fin.snoc x₀ y
    refine ⟨x, fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
      · rfl
      · exfalso
        have : y = x₀ j' := by simpa [x] using hij
        exact hy_not ⟨j', this.symm⟩
      · exfalso
        have : x₀ i' = y := by simpa [x] using hij
        exact hy_not ⟨i', this⟩
      · have : x₀ i' = x₀ j' := by simpa [x] using hij
        exact congrArg Fin.castSucc (hx₀_inj this)
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa [x] using hyU
      · simpa [x] using hx₀_mem j'

private lemma minimalPeriod_eq_of_mem_forwardOrbit {X : Type*} {f : X → X} {u z : X}
    {p : ℕ} (hp : 1 ≤ p) (hu : Function.IsPeriodicPt f p u)
    (hz : z ∈ forwardOrbit f u) :
    Function.minimalPeriod f z = Function.minimalPeriod f u := by
  obtain ⟨m, rfl⟩ := mem_forwardOrbit_iff.mp hz
  have hP_pos : 0 < Function.minimalPeriod f u := hu.minimalPeriod_pos hp
  have hP_per : Function.IsPeriodicPt f (Function.minimalPeriod f u) u :=
    Function.isPeriodicPt_minimalPeriod f u
  have hper_iff : ∀ q : ℕ, Function.IsPeriodicPt f q (f^[m] u) ↔ Function.IsPeriodicPt f q u := by
    intro q
    constructor
    · intro hqz
      let P := Function.minimalPeriod f u
      let N := m + 1
      have hm_le : m ≤ N * P :=
        Nat.le_trans (Nat.le_succ m) (by simpa [N] using Nat.le_mul_of_pos_right (m + 1) hP_pos)
      have hNP_per : Function.IsPeriodicPt f (N * P) u := hP_per.const_mul N
      have h1 : f^[N * P - m + (q + m)] u = f^[N * P - m + m] u := by
        simpa only [Function.iterate_add_apply] using congrArg (f^[N * P - m]) hqz
      have hsub1 : N * P - m + (q + m) = q + N * P := by omega
      have hsub2 : N * P - m + m = N * P := Nat.sub_add_cancel hm_le
      rw [hsub1, hsub2, Function.iterate_add_apply, hNP_per.eq] at h1
      exact h1
    · intro hqu
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
        Nat.add_comm q m, Function.iterate_add_apply, hqu.eq]
  have hm_per : Function.IsPeriodicPt f p (f^[m] u) := (hper_iff p).mpr hu
  have hm_pos : 0 < Function.minimalPeriod f (f^[m] u) := hm_per.minimalPeriod_pos hp
  have hdvd1 : Function.minimalPeriod f (f^[m] u) ∣ Function.minimalPeriod f u :=
    Function.IsPeriodicPt.minimalPeriod_dvd ((hper_iff _).mpr hP_per)
  have hdvd2 : Function.minimalPeriod f u ∣ Function.minimalPeriod f (f^[m] u) :=
    Function.IsPeriodicPt.minimalPeriod_dvd
      ((hper_iff _).mp (Function.isPeriodicPt_minimalPeriod f (f^[m] u)))
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- If $X$ is a compact Hausdorff space with no isolated points and $f : X \to X$ is continuous,
then the hyperspace $\omega(f) \subseteq 2^X$ has empty interior. -/
theorem interior_omegaHyperspace_eq_empty {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {f : X → X} (hf : Continuous f) :
    interior (omegaHyperspace f) = ∅ := by
  by_contra hne
  obtain ⟨A, hA_int⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨W, ⟨k, hk, U, hUo, rfl⟩, hAW, hW_sub⟩ :=
    NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis.exists_subset_of_mem_open hA_int
      isOpen_interior
  have hW_omega : NonemptyCompacts.vietorisBasic U ⊆ omegaHyperspace f :=
    hW_sub.trans interior_subset
  rw [NonemptyCompacts.mem_vietorisBasic_iff] at hAW
  have hUne : ∀ j, (U j).Nonempty := fun j ↦ (hAW.2 j).mono inter_subset_right
  obtain ⟨x, hx_inj, hx_mem⟩ := exists_inj_fin_mem_open hno U hUo hUne
  let j₀ : Fin k := ⟨0, hk⟩
  let B_set : Set X := Set.range x
  have hB_fin : B_set.Finite := Set.finite_range x
  let B : NonemptyCompacts X := ⟨⟨B_set, hB_fin.isCompact⟩, ⟨x j₀, mem_range_self j₀⟩⟩
  have hBW : B ∈ NonemptyCompacts.vietorisBasic U := by
    rw [NonemptyCompacts.mem_vietorisBasic_iff]
    refine ⟨?_, fun j ↦ ⟨x j, mem_range_self j, hx_mem j⟩⟩
    rintro _ ⟨j, rfl⟩
    exact mem_iUnion.mpr ⟨j, hx_mem j⟩
  obtain ⟨p_x, hB_omega⟩ := (hW_omega hBW)
  change B_set = discreteOmegaLimit f p_x at hB_omega
  obtain ⟨z, pz, hpz, hz_per, hB_orb⟩ :=
    (finite_discreteOmegaLimit_iff hf).mp (hB_omega ▸ hB_fin)
  have hB_card : Nat.card B_set = k := by
    change Nat.card (Set.range x) = k
    rw [Nat.card_range_of_injective hx_inj, Nat.card_fin]
  have hmin_z : Function.minimalPeriod f z = k := by
    rw [← card_forwardOrbit_eq_minimalPeriod_of_isPeriodicPt hpz hz_per, ← hB_orb, ← hB_omega,
      hB_card]
  obtain ⟨y, hyU, hy_not_B⟩ := exists_mem_open_sdiff_finite hno (hUo j₀) (hUne j₀) hB_fin
  let C_set : Set X := insert y B_set
  have hC_fin : C_set.Finite := hB_fin.insert y
  let C : NonemptyCompacts X := ⟨⟨C_set, hC_fin.isCompact⟩, ⟨y, mem_insert y B_set⟩⟩
  have hCW : C ∈ NonemptyCompacts.vietorisBasic U := by
    rw [NonemptyCompacts.mem_vietorisBasic_iff]
    refine ⟨?_, fun j ↦ ⟨x j, mem_insert_of_mem y (mem_range_self j), hx_mem j⟩⟩
    rintro w (rfl | ⟨j, rfl⟩)
    · exact mem_iUnion.mpr ⟨j₀, hyU⟩
    · exact mem_iUnion.mpr ⟨j, hx_mem j⟩
  obtain ⟨p_y, hC_omega⟩ := (hW_omega hCW)
  change C_set = discreteOmegaLimit f p_y at hC_omega
  obtain ⟨u, pu, hpu, hu_per, hC_orb⟩ :=
    (finite_discreteOmegaLimit_iff hf).mp (hC_omega ▸ hC_fin)
  have hC_card : Nat.card C_set = k + 1 := by
    change Nat.card ↥(insert y B_set) = k + 1
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hy_not_B hB_fin, ← Nat.card_coe_set_eq,
      hB_card]
  have hmin_u : Function.minimalPeriod f u = k + 1 := by
    rw [← card_forwardOrbit_eq_minimalPeriod_of_isPeriodicPt hpu hu_per, ← hC_orb, ← hC_omega,
      hC_card]
  have hz_in_orb : z ∈ forwardOrbit f u := by
    rw [← hC_orb, ← hC_omega]
    refine mem_insert_of_mem y ?_
    rw [hB_omega, hB_orb]
    exact mem_forwardOrbit_self f z
  have heq_min := minimalPeriod_eq_of_mem_forwardOrbit hpu hu_per hz_in_orb
  omega

end EmptyInteriorTheorem

section TotallyDisconnectedOmegaHyperspace

private lemma arcOpenInterior_mono_dendriteArc {D : Type*} [TopologicalSpace D]
    (hD : IsDendrite D) {a b u v : D} (hab : a ≠ b) (huv : u ≠ v)
    (hsub : dendriteArc u v ⊆ dendriteArc a b) :
    arcOpenInterior (dendriteArc u v) ⊆ arcOpenInterior (dendriteArc a b) := by
  have harc_ab := hD.isArcBetween_dendriteArc hab
  have harc_uv := hD.isArcBetween_dendriteArc huv
  obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp harc_ab
  obtain ⟨tu, htu⟩ := hrng ▸ hsub (hD.fst_mem_dendriteArc u v)
  obtain ⟨tv, htv⟩ := hrng ▸ hsub (hD.snd_mem_dendriteArc u v)
  have htu_ne_tv : tu ≠ tv := fun h ↦ huv (htu.symm.trans (h ▸ htv))
  have huv_eq : dendriteArc u v = f '' Icc (min tu tv) (max tu tv) := by
    rcases lt_or_gt_of_ne htu_ne_tv with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact hD.dendriteArc_eq_of_isArcBetween (htu ▸ htv ▸ IsArcBetween.subarc hf hlt)
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact hD.dendriteArc_eq_of_isArcBetween (htu ▸ htv ▸ (IsArcBetween.subarc hf hgt).symm)
  intro c hc
  refine ⟨hsub hc.1, fun hc_end ↦ ?_⟩
  rw [harc_ab.subEndPoints_eq, mem_insert_iff, mem_singleton_iff] at hc_end
  obtain ⟨tc, htc_Icc, htc⟩ := huv_eq ▸ hc.1
  rcases hc_end with rfl | rfl
  · have htc0 : tc = 0 := hf.injective (htc.trans h0.symm)
    rw [htc0] at htc
    have hmin0 : min tu tv = 0 := le_antisymm (htc0 ▸ htc_Icc.1) unitInterval.nonneg'
    have h0_uv : tu = 0 ∨ tv = 0 := by
      rcases min_cases tu tv with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Or.inl (hm.symm.trans hmin0)
      · exact Or.inr (hm.symm.trans hmin0)
    rcases h0_uv with rfl | rfl
    · exact hc.2 (harc_uv.subEndPoints_eq ▸ Or.inl (htc.symm.trans htu))
    · exact hc.2 (harc_uv.subEndPoints_eq ▸ Or.inr (htc.symm.trans htv))
  · have htc1 : tc = 1 := hf.injective (htc.trans h1.symm)
    rw [htc1] at htc
    have hmax1 : max tu tv = 1 := le_antisymm unitInterval.le_one' (htc1 ▸ htc_Icc.2)
    have h1_uv : tu = 1 ∨ tv = 1 := by
      rcases max_cases tu tv with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Or.inl (hm.symm.trans hmax1)
      · exact Or.inr (hm.symm.trans hmax1)
    rcases h1_uv with rfl | rfl
    · exact hc.2 (harc_uv.subEndPoints_eq ▸ Or.inl (htc.symm.trans htu))
    · exact hc.2 (harc_uv.subEndPoints_eq ▸ Or.inr (htc.symm.trans htv))

private lemma exists_clopen_sep_omegaHyperspace {D : Type*} [TopologicalSpace D]
    (hD : IsDendrite D) {f : D → D} (hf : Continuous f)
    (harc : ∀ a b : D, a ≠ b →
      ∃ c ∈ arcOpenInterior (dendriteArc a b), discreteOmegaLimit f c = Set.univ)
    {A B : omegaHyperspace f} {p : D} (hpA : p ∈ (A.1 : Set D)) (hpB : p ∉ (B.1 : Set D)) :
    ∃ U V : Set (omegaHyperspace f), IsOpen U ∧ IsOpen V ∧ B ∈ U ∧ A ∈ V ∧
      U ∪ V = Set.univ ∧ Disjoint U V := by
  have := hD.compactSpace
  have := hD.connectedSpace
  have := hD.t2Space
  have := hD.locallyConnectedSpace
  have hB_closed : IsClosed (B.1 : Set D) := B.1.isCompact.isClosed
  obtain ⟨V₀, hV₀o, hV₀c, hpV₀, hV₀_cl, hfr_fin⟩ :=
    hD.exists_isOpen_isConnected_closure_subset_frontier_finite hB_closed.isOpen_compl hpB
  have hV₀_ne : V₀.Nonempty := ⟨p, hpV₀⟩
  have hV₀_ne_univ : V₀ ≠ Set.univ := fun h_eq ↦ by
    obtain ⟨b, hbB⟩ := B.1.nonempty
    exact (hV₀_cl (subset_closure (h_eq ▸ mem_univ b))) hbB
  have hfr_ne : (frontier V₀).Nonempty := nonempty_frontier_iff.mpr ⟨hV₀_ne, hV₀_ne_univ⟩
  have hr_ex : ∀ a : frontier V₀,
      ∃ r : D, r ∈ arcOpenInterior (dendriteArc p a.1) ∧ discreteOmegaLimit f r = Set.univ :=
    fun a ↦ by
      have hpa : p ≠ a.1 := fun h ↦ by
        have ha_fr : a.1 ∈ closure V₀ \ V₀ := by rw [← hV₀o.frontier_eq]; exact a.2
        exact ha_fr.2 (h ▸ hpV₀)
      exact harc p a.1 hpa
  choose r hr_int hr_omega using hr_ex
  let H : frontier V₀ → Set D := fun a ↦ connectedComponentIn ({r a}ᶜ : Set D) p
  let K : frontier V₀ → Set D := fun a ↦ (closure (H a))ᶜ
  have hpa_ne : ∀ a : frontier V₀, p ≠ a.1 := fun a h ↦ by
    have ha_fr : a.1 ∈ closure V₀ \ V₀ := by rw [← hV₀o.frontier_eq]; exact a.2
    exact ha_fr.2 (h ▸ hpV₀)
  have hpr_ne : ∀ a : frontier V₀, p ≠ r a := fun a h ↦
    (hr_int a).2 ((hD.isArcBetween_dendriteArc (hpa_ne a)).subEndPoints_eq ▸ h ▸ Or.inl rfl)
  have har_ne : ∀ a : frontier V₀, a.1 ≠ r a := fun a h ↦
    (hr_int a).2 ((hD.isArcBetween_dendriteArc (hpa_ne a)).subEndPoints_eq ▸ h ▸ Or.inr rfl)
  have hH_mem : ∀ a : frontier V₀, H a ∈ complComponents ({r a} : Set D) := fun a ↦
    mem_complComponents_iff.mpr ⟨p, hpr_ne a, rfl⟩
  have hH_cl : ∀ a : frontier V₀, closure (H a) = H a ∪ {r a} := fun a ↦
    hD.closure_complComponent_eq (hH_mem a)
  have hH_conn : ∀ a : frontier V₀, IsConnected (closure (H a)) := fun a ↦
    (isConnected_connectedComponentIn_iff.mpr (hpr_ne a)).closure
  have ha_not_clH : ∀ a : frontier V₀, a.1 ∉ closure (H a) := fun a ha_cl ↦ by
    rw [hH_cl a] at ha_cl
    rcases ha_cl with haH | har
    · have hp_not := (hD.mem_connectedComponentIn_compl_singleton_iff (hpr_ne a)).mp haH
      exact hp_not (hr_int a).1
    · exact har_ne a har
  have hK_open : ∀ a : frontier V₀, IsOpen (K a) := fun _ ↦ isClosed_closure.isOpen_compl
  have hK_cl : ∀ a : frontier V₀, closure (K a) = K a ∪ {r a} := fun a ↦ by
    have hK_eq : K a = ({r a}ᶜ : Set D) \ H a := by
      ext z
      simp only [K, hH_cl a, mem_compl_iff, mem_union, mem_singleton_iff, mem_sdiff, not_or]
      tauto
    have hsub : closure (K a) ⊆ K a ∪ {r a} := by
      have hH_open : IsOpen (H a) := isClosed_singleton.isOpen_compl.connectedComponentIn
      have hr_not_H : r a ∉ H a := fun h ↦
        connectedComponentIn_subset ({r a}ᶜ : Set D) p h rfl
      have hK_union_eq : K a ∪ {r a} = (H a)ᶜ := by
        ext z
        by_cases hzr : z = r a <;>
          simp [mem_singleton_iff, hK_eq, mem_sdiff, mem_compl_iff, hzr, hr_not_H]
      rw [hK_union_eq]
      exact hH_open.isClosed_compl.closure_subset_iff.mpr (fun z hzK hzH ↦ by
        rw [hK_eq] at hzK; exact hzK.2 hzH)
    have hK_ne : (K a).Nonempty := ⟨a.1, ha_not_clH a⟩
    have hK_ne_univ : K a ≠ Set.univ := fun h_eq ↦ by
      have hpK : p ∈ K a := h_eq ▸ mem_univ p
      exact hpK (subset_closure (mem_connectedComponentIn (hpr_ne a)))
    obtain ⟨w, hw_fr⟩ := nonempty_frontier_iff.mpr ⟨hK_ne, hK_ne_univ⟩
    rw [(hK_open a).frontier_eq] at hw_fr
    have hwr : w = r a := by
      rcases hsub hw_fr.1 with hwK | hwr
      · exact False.elim (hw_fr.2 hwK)
      · exact hwr
    refine Subset.antisymm hsub (union_subset subset_closure (singleton_subset_iff.mpr ?_))
    exact hwr ▸ hw_fr.1
  have : Finite (frontier V₀) := hfr_fin.to_subtype
  have : Nonempty (frontier V₀) := hfr_ne.to_subtype
  let I : Set D := ⋂ a : frontier V₀, closure (H a)
  have hI_conn : IsConnected I := by
    have hpI : p ∈ I := mem_iInter.mpr fun a ↦
      subset_closure (mem_connectedComponentIn (hpr_ne a))
    refine ⟨⟨p, hpI⟩, ?_⟩
    have hfin_conn : ∀ s : Finset (frontier V₀), s.Nonempty →
        IsConnected (⋂ a ∈ s, closure (H a)) := fun s hs ↦ by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hH_conn a
      | cons a t hat ht_ne ih =>
        have hp_at : p ∈ closure (H a) ∩ ⋂ b ∈ t, closure (H b) := by
          refine ⟨subset_closure (mem_connectedComponentIn (hpr_ne a)), ?_⟩
          exact mem_iInter₂.mpr fun b _ ↦
            subset_closure (mem_connectedComponentIn (hpr_ne b))
        have heq : (⋂ b ∈ Finset.cons a t hat, closure (H b)) =
            closure (H a) ∩ ⋂ b ∈ t, closure (H b) := by
          ext z; simp
        rw [heq]
        exact hD.isConnected_inter (hH_conn a) ih ⟨p, hp_at⟩
    let s₀ : Finset (frontier V₀) := Set.Finite.toFinset (Set.finite_univ)
    have hs₀_ne : s₀.Nonempty := by
      obtain ⟨a⟩ := ‹Nonempty (frontier V₀)›
      exact ⟨a, by simp [s₀]⟩
    have hI_eq : I = ⋂ a ∈ s₀, closure (H a) := by
      ext z; simp [I, s₀]
    exact (hI_eq ▸ hfin_conn s₀ hs₀_ne).isPreconnected
  have hI_sub_V₀ : I ⊆ V₀ := by
    have hI_disj : Disjoint I (frontier V₀) := by
      rw [disjoint_left]
      intro z hzI hzfr
      exact ha_not_clH ⟨z, hzfr⟩ (mem_iInter.mp hzI ⟨z, hzfr⟩)
    have hI_cov : I ⊆ V₀ ∪ (closure V₀)ᶜ := fun z hzI ↦ by
      by_cases hzV₀ : z ∈ V₀
      · exact Or.inl hzV₀
      · refine Or.inr fun hz_cl ↦ ?_
        have hz_fr : z ∈ frontier V₀ := by rw [hV₀o.frontier_eq]; exact ⟨hz_cl, hzV₀⟩
        exact disjoint_left.mp hI_disj hzI hz_fr
    have hpI : p ∈ I := mem_iInter.mpr fun a ↦
      subset_closure (mem_connectedComponentIn (hpr_ne a))
    by_contra hnot
    obtain ⟨z, hzI, hzV₀⟩ := not_subset.mp hnot
    have hz_cc : z ∈ (closure V₀)ᶜ := (hI_cov hzI).resolve_left hzV₀
    obtain ⟨w, _, hwV₀, hw_cc⟩ := hI_conn.isPreconnected V₀ (closure V₀)ᶜ hV₀o
      isClosed_closure.isOpen_compl hI_cov ⟨p, hpI, hpV₀⟩ ⟨z, hzI, hz_cc⟩
    exact hw_cc (subset_closure hwV₀)
  have hB_sub_Union : (B.1 : Set D) ⊆ ⋃ a : frontier V₀, K a := fun z hzB ↦ by
    have hz_not_V₀ : z ∉ V₀ := fun hzV₀ ↦ hV₀_cl (subset_closure hzV₀) hzB
    have hz_not_I : z ∉ I := fun hzI ↦ hz_not_V₀ (hI_sub_V₀ hzI)
    simp only [I, mem_iInter, not_forall] at hz_not_I
    obtain ⟨a, ha⟩ := hz_not_I
    exact mem_iUnion.mpr ⟨a, ha⟩
  let S : Set (frontier V₀) := {a : frontier V₀ | ((B.1 : Set D) ∩ K a).Nonempty}
  have hS_ne : S.Nonempty := by
    obtain ⟨z, hzB⟩ := B.1.nonempty
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hB_sub_Union hzB)
    exact ⟨a, z, hzB, ha⟩
  have : Finite S := Subtype.finite
  let _ : Fintype S := Fintype.ofFinite S
  let m : ℕ := Fintype.card S
  have hm : 0 < m := Fintype.card_pos_iff.mpr hS_ne.to_subtype
  let e := (Fintype.equivFin S).symm
  let U_K : Fin m → Set D := fun j ↦ K (e j).1
  let 𝒰₀ : Set (NonemptyCompacts D) := NonemptyCompacts.vietorisBasic U_K
  have h𝒰₀_open : IsOpen 𝒰₀ := NonemptyCompacts.isOpen_vietorisBasic fun j ↦ hK_open (e j).1
  let U : Set (omegaHyperspace f) := Subtype.val ⁻¹' 𝒰₀
  let V : Set (omegaHyperspace f) := (Subtype.val ⁻¹' closure 𝒰₀)ᶜ
  refine ⟨U, V, h𝒰₀_open.preimage continuous_subtype_val,
    isClosed_closure.isOpen_compl.preimage continuous_subtype_val, ?_, ?_, ?_, ?_⟩
  · change B.1 ∈ 𝒰₀
    rw [NonemptyCompacts.mem_vietorisBasic_iff]
    refine ⟨fun z hzB ↦ ?_, fun j ↦ (e j).2⟩
    obtain ⟨a, haK⟩ := mem_iUnion.mp (hB_sub_Union hzB)
    have haS : a ∈ S := ⟨z, hzB, haK⟩
    refine mem_iUnion.mpr ⟨Fintype.equivFin S ⟨a, haS⟩, ?_⟩
    simpa [U_K, e] using haK
  · change A.1 ∉ closure 𝒰₀
    rw [NonemptyCompacts.closure_vietorisBasic, NonemptyCompacts.mem_vietorisBasic_iff]
    intro hA_cl
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hA_cl.1 hpA)
    have hcl_sub : closure (K (e j).1) ⊆ (H (e j).1)ᶜ := by
      rw [hK_cl (e j).1]
      intro z hz hzH
      rcases hz with hzK | hzr
      · exact hzK (subset_closure hzH)
      · exact connectedComponentIn_subset ({r (e j).1}ᶜ : Set D) p hzH hzr
    exact hcl_sub hj (mem_connectedComponentIn (hpr_ne (e j).1))
  · ext Q
    simp only [mem_union, mem_univ, iff_true, U, V, mem_preimage, mem_compl_iff]
    by_cases hQ_cl : Q.1 ∈ closure 𝒰₀
    · refine Or.inl ?_
      by_contra hQ_not_U
      obtain ⟨q, hqQ, j, hq_sdiff⟩ :=
        NonemptyCompacts.exists_mem_closure_sdiff_of_mem_closure_sdiff_vietorisBasic
          ⟨hQ_cl, hQ_not_U⟩
      have hqr : q = r (e j).1 := by
        rw [hK_cl (e j).1] at hq_sdiff
        exact hq_sdiff.1.resolve_left hq_sdiff.2
      obtain ⟨z, hzQ⟩ := Q.2
      have hQ_closed : IsClosed (Q.1 : Set D) := Q.1.isCompact.isClosed
      have h_orb_sub : forwardOrbit f (r (e j).1) ⊆ (Q.1 : Set D) := by
        rintro _ ⟨n, rfl⟩
        have hmaps : MapsTo f (Q.1 : Set D) (Q.1 : Set D) := by
          rw [hzQ]
          exact fun y hy ↦ (image_discreteOmegaLimit_eq hf z).subset ⟨y, hy, rfl⟩
        exact (hmaps.iterate n) (hqr ▸ hqQ)
      have h_univ_sub : (Set.univ : Set D) ⊆ (Q.1 : Set D) := by
        rw [← hr_omega (e j).1]
        have h_cl_sub : closure (forwardOrbit f (r (e j).1)) ⊆ (Q.1 : Set D) :=
          closure_minimal h_orb_sub hQ_closed
        refine Subset.trans ?_ h_cl_sub
        rw [discreteOmegaLimit_eq_iInter_closure]
        exact (Set.iInter_subset _ 0).trans (by simp [forwardOrbit_def])
      have hpQ : p ∈ (Q.1 : Set D) := h_univ_sub (mem_univ p)
      rw [NonemptyCompacts.closure_vietorisBasic, NonemptyCompacts.mem_vietorisBasic_iff] at hQ_cl
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hQ_cl.1 hpQ)
      have hcl_sub : closure (K (e i).1) ⊆ (H (e i).1)ᶜ := by
        rw [hK_cl (e i).1]
        intro w hw hwH
        rcases hw with hwK | hwr
        · exact hwK (subset_closure hwH)
        · exact connectedComponentIn_subset ({r (e i).1}ᶜ : Set D) p hwH hwr
      exact hcl_sub hi (mem_connectedComponentIn (hpr_ne (e i).1))
    · exact Or.inr hQ_cl
  · rw [disjoint_left]
    intro Q hQU hQV
    exact hQV (subset_closure hQU)

/-- If $D$ is a dendrite and $f : D \to D$ is continuous such that every nondegenerate arc
interior $(a, b)$ contains a point $c$ with $\omega(c, f) = D$, then $\omega(f) \subseteq 2^D$ is
totally separated (any two distinct elements are separated by complementary clopen subsets). -/
theorem totallySeparatedSpace_omegaHyperspace {D : Type*} [TopologicalSpace D]
    (hD : IsDendrite D) {f : D → D} (hf : Continuous f)
    (harc : ∀ a b : D, a ≠ b →
      ∃ c ∈ arcOpenInterior (dendriteArc a b), discreteOmegaLimit f c = Set.univ) :
    TotallySeparatedSpace (omegaHyperspace f) := by
  refine ⟨fun ⟨A, hxA⟩ _ ⟨B, hyB⟩ _ hne ↦ ?_⟩
  have hAB : (A : Set D) ≠ (B : Set D) := fun h ↦ hne (Subtype.ext (SetLike.coe_injective h))
  have hcases : (∃ p ∈ (A : Set D), p ∉ (B : Set D)) ∨
      (∃ p ∈ (B : Set D), p ∉ (A : Set D)) := by
    by_contra hboth
    push Not at hboth
    exact hAB (Subset.antisymm hboth.1 hboth.2)
  rcases hcases with ⟨p, hpA, hpB⟩ | ⟨p, hpB, hpA⟩
  · obtain ⟨U, V, hUo, hVo, hBU, hAV, hcov, hdisj⟩ :=
      exists_clopen_sep_omegaHyperspace hD hf harc (A := ⟨A, hxA⟩) (B := ⟨B, hyB⟩) hpA hpB
    exact ⟨V, U, hVo, hUo, hAV, hBU, hcov.symm ▸ union_comm U V ▸ Subset.rfl, hdisj.symm⟩
  · obtain ⟨U, V, hUo, hVo, hAU, hBV, hcov, hdisj⟩ :=
      exists_clopen_sep_omegaHyperspace hD hf harc (A := ⟨B, hyB⟩) (B := ⟨A, hxA⟩) hpB hpA
    exact ⟨U, V, hUo, hVo, hAU, hBV, hcov.symm ▸ Subset.rfl, hdisj⟩

/-- Corollary of `totallySeparatedSpace_omegaHyperspace`: under the same hypotheses,
`omegaHyperspace f` is `TotallyDisconnectedSpace`. -/
theorem totallyDisconnectedSpace_omegaHyperspace {D : Type*} [TopologicalSpace D]
    (hD : IsDendrite D) {f : D → D} (hf : Continuous f)
    (harc : ∀ a b : D, a ≠ b →
      ∃ c ∈ arcOpenInterior (dendriteArc a b), discreteOmegaLimit f c = Set.univ) :
    TotallyDisconnectedSpace (omegaHyperspace f) :=
  let _ := totallySeparatedSpace_omegaHyperspace hD hf harc
  inferInstance

/-- If $D$ is a dendrite in which every nondegenerate arc contains a free subarc and $f : D \to D$
is a continuous positively topologically transitive map, then $\omega(f)$ is totally separated. -/
theorem totallySeparatedSpace_omegaHyperspace_of_freeArc {D : Type*} [TopologicalSpace D]
    (hD : IsDendrite D)
    (hfree : ∀ a b : D, a ≠ b →
      ∃ u v : D, u ≠ v ∧ dendriteArc u v ⊆ dendriteArc a b ∧ IsFreeArc (dendriteArc u v))
    {f : D → D} (hf : Continuous f) (ht : IsPosTopologicallyTransitive f) :
    TotallySeparatedSpace (omegaHyperspace f) := by
  have := hD.t2Space
  have := hD.secondCountableTopology
  have := hD.compactSpace
  have hdense := IsPosTopologicallyTransitive.dense_discreteOmegaLimit_eq_univ ht hf
  refine totallySeparatedSpace_omegaHyperspace hD hf fun a b hab ↦ ?_
  obtain ⟨u, v, huv, huv_sub, huv_free⟩ := hfree a b hab
  have hint_ne : (arcOpenInterior (dendriteArc u v)).Nonempty := by
    obtain ⟨e⟩ := huv_free.isArcSubset.nonempty_homeomorph_Ioo
    exact ⟨(e.symm ⟨1 / 2, by norm_num, by norm_num⟩).1,
      (e.symm ⟨1 / 2, by norm_num, by norm_num⟩).2⟩
  obtain ⟨c, hc_int, hc_omega⟩ :=
    hdense.inter_open_nonempty _ huv_free.isOpen_arcOpenInterior hint_ne
  exact ⟨c, arcOpenInterior_mono_dendriteArc hD hab huv huv_sub hc_int, hc_omega⟩

/-- If $D$ is a dendrite in which every nondegenerate arc contains a free subarc and $f : D \to D$
is a continuous positively topologically transitive map, then $\omega(f)$ is totally disconnected.
-/
theorem totallyDisconnectedSpace_omegaHyperspace_of_freeArc {D : Type*} [TopologicalSpace D]
    (hD : IsDendrite D)
    (hfree : ∀ a b : D, a ≠ b →
      ∃ u v : D, u ≠ v ∧ dendriteArc u v ⊆ dendriteArc a b ∧ IsFreeArc (dendriteArc u v))
    {f : D → D} (hf : Continuous f) (ht : IsPosTopologicallyTransitive f) :
    TotallyDisconnectedSpace (omegaHyperspace f) :=
  let _ := totallySeparatedSpace_omegaHyperspace_of_freeArc hD hfree hf ht
  inferInstance

/-- If $D$ is a dendrite with closed endpoint set `IsClosed (endPoints D)` and $f : D \to D$ is a
continuous positively topologically transitive map, then $\omega(f)$ is totally separated. -/
theorem totallySeparatedSpace_omegaHyperspace_of_isClosed_endPoints {D : Type*}
    [TopologicalSpace D] (hD : IsDendrite D) (hclosed : IsClosed (endPoints D))
    {f : D → D} (hf : Continuous f) (ht : IsPosTopologicallyTransitive f) :
    TotallySeparatedSpace (omegaHyperspace f) :=
  totallySeparatedSpace_omegaHyperspace_of_freeArc hD
    (fun _ _ hab ↦ hD.exists_isFreeArc_subset_of_isClosed_endPoints hclosed hab) hf ht

/-- If $D$ is a dendrite with closed endpoint set and $f : D \to D$ is continuous and positively
topologically transitive, then $\omega(f)$ is totally disconnected. -/
theorem totallyDisconnectedSpace_omegaHyperspace_of_isClosed_endPoints {D : Type*}
    [TopologicalSpace D] (hD : IsDendrite D) (hclosed : IsClosed (endPoints D))
    {f : D → D} (hf : Continuous f) (ht : IsPosTopologicallyTransitive f) :
    TotallyDisconnectedSpace (omegaHyperspace f) :=
  let _ := totallySeparatedSpace_omegaHyperspace_of_isClosed_endPoints hD hclosed hf ht
  inferInstance

/-- If $f : [0, 1] \to [0, 1]$ is a continuous positively topologically transitive map, then
$\omega(f) \subseteq 2^{[0,1]}$ is totally separated. -/
theorem totallySeparatedSpace_omegaHyperspace_unitInterval {f : unitInterval → unitInterval}
    (hf : Continuous f) (ht : IsPosTopologicallyTransitive f) :
    TotallySeparatedSpace (omegaHyperspace f) :=
  totallySeparatedSpace_omegaHyperspace_of_freeArc isDendrite_unitInterval
    (fun _ _ hab ↦ exists_isFreeArc_subset_unitInterval hab) hf ht

/-- If $f : [0, 1] \to [0, 1]$ is a continuous positively topologically transitive map, then
$\omega(f) \subseteq 2^{[0,1]}$ is totally disconnected. -/
theorem totallyDisconnectedSpace_omegaHyperspace_unitInterval {f : unitInterval → unitInterval}
    (hf : Continuous f) (ht : IsPosTopologicallyTransitive f) :
    TotallyDisconnectedSpace (omegaHyperspace f) :=
  let _ := totallySeparatedSpace_omegaHyperspace_unitInterval hf ht
  inferInstance

end TotallyDisconnectedOmegaHyperspace

end Papers.arxiv_2502_02778
