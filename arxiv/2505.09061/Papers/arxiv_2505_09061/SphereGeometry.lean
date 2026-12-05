module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halyun Jeong, Deanna Needell, Chi-Hao Wu,
   "A federated Kaczmarz algorithm", arXiv:2505.09061v1, https://arxiv.org/abs/2505.09061v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Papers.arxiv_2505_09061.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Unit-Sphere Geometry and Convergence of Classical Randomized Kaczmarz

This module formalizes the geometric domain decompositions and spectral/compactness convergence
theorems from Section 2.2 of *A federated Kaczmarz algorithm* (`arXiv:2505.09061`), together with
the sphere-covering compactness lemma from Section 2.3.

## Main declarations

* `FedKaczmarz.badSphereSet`, `FedKaczmarz.badSubspaceNbhd`, `FedKaczmarz.goodSphereSet`: bad
  direction locus $B_S$, its open spherical $\varepsilon$-neighborhood $B_{S,\varepsilon}$, and
  the compact good sphere complement $\overset{*}{\mathcal{S}}_{S,\varepsilon}$ (`\label{maineq5}`).
* `FedKaczmarz.orthUnitSphere`, `FedKaczmarz.orthHyperplaneNbhd`, `FedKaczmarz.decayDomain`,
  `FedKaczmarz.exists_decayBound_lt_one`, `FedKaczmarz.decayBound`: smooth implicit-function
  openness of $C_{S,\varepsilon}$, compactness of $D_{S,\varepsilon}$, uniform strict decay
  bound $\alpha(S, p, \varepsilon) < 1$, and per-pair pigeonhole witness (`\label{maintheorem1}`).
* `FedKaczmarz.hyperplaneFromNormal`, `FedKaczmarz.unitNormalRKKernel`,
  `FedKaczmarz.classicalRK_converges_of_probMeasuresWithSupport`: spectral variational
  convergence of classical randomized Kaczmarz for every full-support distribution
  (`\label{maincor1}`), alongside `FedKaczmarz.goodSphereSet_eq_empty_of_lt_card` and
  `FedKaczmarz.exists_pos_nonempty_goodSphereSet_of_linearIndependent`.
* `FedKaczmarz.decayDomainIntersect`, `FedKaczmarz.exceptActiveDecayDomain`,
  `FedKaczmarz.fedRKAvg_uniform_decayDomainIntersect_lt_one`,
  `FedKaczmarz.singletonDecayRate`, `FedKaczmarz.fedRKAvg_uniform_exceptActiveDecayDomain_lt_one`:
  singleton-decomposition decay bounds (`\label{maincor2}`).
* `FedKaczmarz.unitSphereSubspaceNbhd`, `FedKaczmarz.avoidingSubspaceSphereSet`,
  `FedKaczmarz.exists_pos_iInter_unitSphereSubspaceNbhd_eq_empty`: empty intersection of small
  spherical neighborhoods of overdetermined client subspaces (`\label{mainlem1}`).

## Source correspondence

`sn-article.tex`:
* `\label{maineq5}`: `FedKaczmarz.badSphereSet`, `FedKaczmarz.badSubspaceNbhd`,
  `FedKaczmarz.goodSphereSet`.
* `\label{maintheorem1}`: `FedKaczmarz.orthUnitSphere`, `FedKaczmarz.orthHyperplaneNbhd`,
  `FedKaczmarz.decayDomain`, `FedKaczmarz.exists_decayBound_lt_one`, `FedKaczmarz.decayBound`,
  `FedKaczmarz.decayBound_spec`.
* `\label{maineq4}`, `\label{maincor1}`: `FedKaczmarz.unitNormalRKKernel`,
  `FedKaczmarz.classicalRK_converges_of_probMeasuresWithSupport`.
* `\label{maincor2}`: `FedKaczmarz.decayDomainIntersect`, `FedKaczmarz.exceptActiveDecayDomain`,
  `FedKaczmarz.singletonDecayRate`, `FedKaczmarz.fedRKAvg_uniform_decayDomainIntersect_lt_one`,
  `FedKaczmarz.fedRKAvg_uniform_exceptActiveDecayDomain_lt_one`.
* `\label{mainlem1}`, `\label{mainlem2}`: `FedKaczmarz.unitSphereSubspaceNbhd`,
  `FedKaczmarz.avoidingSubspaceSphereSet`,
  `FedKaczmarz.exists_pos_iInter_unitSphereSubspaceNbhd_eq_empty`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace ContDiff

namespace Papers.arxiv_2505_09061.FedKaczmarz

/-! ### 1. Linear independence on the sphere and bad-direction neighborhoods (`\label{maineq5}`) -/

section BadSphereLocus

private lemma isClosed_unitSphere (n : ℕ) :
    IsClosed {y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1} :=
  isClosed_eq continuous_norm continuous_const

private lemma isCompact_unitSphere (n : ℕ) :
    IsCompact {y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1} :=
  (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).of_isClosed_subset
    (isClosed_unitSphere n) (fun _ hy ↦ by simpa [Metric.mem_sphere, dist_zero_right] using hy)

private lemma linearIndependent_iff_gramDet_ne_zero {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ι → E) :
    LinearIndependent ℝ v ↔ (Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ).det ≠ 0 := by
  let G : Matrix ι ι ℝ := Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ
  have hmulVec : ∀ (c : ι → ℝ) (i : ι), (G.mulVec c) i = ⟪v i, ∑ j : ι, c j • v j⟫_ℝ := by
    intro c i
    simp only [G, Matrix.mulVec, dotProduct, Matrix.of_apply, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hquad : ∀ c : ι → ℝ, c ⬝ᵥ G.mulVec c = ‖∑ i : ι, c i • v i‖ ^ 2 := by
    intro c
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, hmulVec c i]
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h hdet ↦ ?_, fun h c hsum i ↦ ?_⟩
  · obtain ⟨c, hcne, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hnorm : ‖∑ i : ι, c i • v i‖ = 0 := by
      rw [← sq_eq_zero_iff, ← hquad c, hGc, dotProduct_zero]
    exact hcne (funext (h c (norm_eq_zero.mp hnorm)))
  · by_contra hci
    have hcne : c ≠ 0 := fun hc ↦ hci (congrFun hc i)
    have hGc : G.mulVec c = 0 := funext fun j ↦ by
      rw [hmulVec c j, hsum, inner_zero_right, Pi.zero_apply]
    exact h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hcne, hGc⟩)

/-- Bad-direction locus `B_S = {x ∈ S^{n-1} : dim(span{x - P_{C_s} x}_{s ∈ S}) < |S|}`. -/
def badSphereSet {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧
    Module.finrank ℝ (Submodule.span ℝ ((fun s ↦ subspaceResidual (C s) x) '' (S : Set (Fin M))))
      < S.card}

/-- Definitional expansion of `FedKaczmarz.badSphereSet`. -/
theorem badSphereSet_def {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) :
    badSphereSet C S = {x | ‖x‖ = 1 ∧
      Module.finrank ℝ
          (Submodule.span ℝ ((fun s ↦ subspaceResidual (C s) x) '' (S : Set (Fin M)))) <
        S.card} := by rfl

/-- Membership criterion for `FedKaczmarz.badSphereSet`. -/
@[simp, grind =]
theorem mem_badSphereSet_iff {M n : ℕ} {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {S : Finset (Fin M)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ badSphereSet C S ↔ ‖x‖ = 1 ∧
      Module.finrank ℝ
          (Submodule.span ℝ ((fun s ↦ subspaceResidual (C s) x) '' (S : Set (Fin M)))) <
        S.card := by rfl

/-- When `S = ∅`, `badSphereSet C ∅` is empty. -/
@[simp]
theorem badSphereSet_empty {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    badSphereSet C ∅ = ∅ := by
  ext x
  simp

/-- A unit vector `x ∉ badSphereSet C S` yields a linearly independent residual family
`{x - P_{C_s} x}_{s ∈ S}`. -/
theorem linearIndependent_subspaceResidual_iff_notMem_badSphereSet {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {S : Finset (Fin M)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    LinearIndependent ℝ (fun s : ↥S ↦ subspaceResidual (C s.1) x) ↔ x ∉ badSphereSet C S := by
  have himg : (fun s ↦ subspaceResidual (C s) x) '' (S : Set (Fin M)) =
      Set.range (fun s : ↥S ↦ subspaceResidual (C s.1) x) := by
    ext v
    simp [Set.mem_image, Set.mem_range]
  have hle : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (fun s : ↥S ↦ subspaceResidual (C s.1) x))) ≤ S.card := by
    refine (finrank_span_le_card (R := ℝ)
      (Set.range (fun s : ↥S ↦ subspaceResidual (C s.1) x))).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_coe])
  rw [mem_badSphereSet_iff, himg]
  refine ⟨fun hli hbad ↦ ?_, fun hnot ↦ ?_⟩
  · have heq := finrank_span_eq_card hli
    rw [Fintype.card_coe] at heq
    exact hbad.2.ne heq
  · push Not at hnot
    have heq : Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun s : ↥S ↦ subspaceResidual (C s.1) x))) =
        Fintype.card ↥S := by
      rw [Fintype.card_coe]
      exact le_antisymm hle (hnot hx)
    exact linearIndependent_iff_card_eq_finrank_span.mpr heq.symm

/-- Every unit vector outside `badSphereSet C S` avoids every subspace `C s` (`s ∈ S`). -/
theorem notMem_subspace_of_notMem_badSphereSet {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {S : Finset (Fin M)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) (hnot : x ∉ badSphereSet C S)
    {s : Fin M} (hs : s ∈ S) :
    x ∉ C s := by
  have hli := (linearIndependent_subspaceResidual_iff_notMem_badSphereSet hx).mpr hnot
  have hne : subspaceResidual (C s) x ≠ 0 := hli.ne_zero ⟨s, hs⟩
  rwa [← subspaceResidual_eq_zero_iff]

/-- Whenever `n < S.card`, `badSphereSet C S` covers the entire unit sphere. -/
theorem badSphereSet_eq_sphere_of_lt_card {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) {S : Finset (Fin M)}
    (hlt : n < S.card) :
    badSphereSet C S = {x | ‖x‖ = 1} := by
  ext x
  simp only [mem_badSphereSet_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro _
  have hdim : Module.finrank ℝ
      (Submodule.span ℝ ((fun s ↦ subspaceResidual (C s) x) '' (S : Set (Fin M)))) ≤ n := by
    calc Module.finrank ℝ
          (Submodule.span ℝ ((fun s ↦ subspaceResidual (C s) x) '' (S : Set (Fin M))))
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
      _ = n := finrank_euclideanSpace_fin
  exact lt_of_le_of_lt hdim hlt

/-- For a singleton client subset `{s}`, `badSphereSet C {s}` equals `C s ∩ S^{n-1}`. -/
theorem badSphereSet_singleton {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin M) :
    badSphereSet C {s} = {x | ‖x‖ = 1 ∧ x ∈ C s} := by
  ext x
  simp only [mem_badSphereSet_iff, Set.mem_ofPred_eq, Finset.coe_singleton, Set.image_singleton,
    Finset.card_singleton, Nat.lt_one_iff, Submodule.finrank_eq_zero,
    Submodule.span_singleton_eq_bot, subspaceResidual_eq_zero_iff]

/-- `badSphereSet C S` is a closed subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_badSphereSet {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M)) :
    IsClosed (badSphereSet C S) := by
  classical
  let detFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (Matrix.of fun i j : ↥S ↦ ⟪subspaceResidual (C i.1) x, subspaceResidual (C j.1) x⟫_ℝ).det
  have hcont_entry : ∀ i j : ↥S, Continuous fun x ↦
      ⟪subspaceResidual (C i.1) x, subspaceResidual (C j.1) x⟫_ℝ := fun i j ↦
    (continuous_subspaceResidual (C i.1)).inner (continuous_subspaceResidual (C j.1))
  have hcont_mat : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      Matrix.of fun i j : ↥S ↦ ⟪subspaceResidual (C i.1) x, subspaceResidual (C j.1) x⟫_ℝ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hcont_entry i j
  have hcont_det : Continuous detFn := hcont_mat.matrix_det
  have heq : badSphereSet C S =
      {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1} ∩ detFn ⁻¹' {0} := by
    ext x
    simp only [mem_badSphereSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hbad⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hdet⟩ ↦ ⟨hx, ?_⟩⟩
    · by_contra hne
      have hli := (linearIndependent_iff_gramDet_ne_zero _).mpr hne
      exact ((linearIndependent_subspaceResidual_iff_notMem_badSphereSet hx).mp hli) ⟨hx, hbad⟩
    · by_contra hnot
      have hli := (linearIndependent_subspaceResidual_iff_notMem_badSphereSet hx).mpr
        fun h ↦ hnot h.2
      exact (linearIndependent_iff_gramDet_ne_zero _).mp hli hdet
  rw [heq]
  exact (isClosed_unitSphere n).inter (isClosed_singleton.preimage hcont_det)

/-- `badSphereSet C S` is compact. -/
theorem isCompact_badSphereSet {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M)) :
    IsCompact (badSphereSet C S) :=
  (isCompact_unitSphere n).of_isClosed_subset (isClosed_badSphereSet C S) (fun _ hx ↦ hx.1)

/-- Open `ε`-neighborhood `B_{S,ε} = {x ∈ S^{n-1} : ∃ z ∈ badSphereSet C S, dist x z < ε}`. -/
def badSubspaceNbhd {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ ∃ z ∈ badSphereSet C S, dist x z < ε}

/-- Definitional expansion of `FedKaczmarz.badSubspaceNbhd`. -/
theorem badSubspaceNbhd_def {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (ε : ℝ) :
    badSubspaceNbhd C S ε = {x | ‖x‖ = 1 ∧ ∃ z ∈ badSphereSet C S, dist x z < ε} := by rfl

/-- Membership criterion for `FedKaczmarz.badSubspaceNbhd`. -/
@[simp, grind =]
theorem mem_badSubspaceNbhd_iff {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {S : Finset (Fin M)} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ badSubspaceNbhd C S ε ↔ ‖x‖ = 1 ∧ ∃ z ∈ badSphereSet C S, dist x z < ε := by rfl

/-- For `S = ∅`, `badSubspaceNbhd C ∅ ε = ∅`. -/
@[simp]
theorem badSubspaceNbhd_empty {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    badSubspaceNbhd C ∅ ε = ∅ := by
  ext x
  simp

/-- When `0 < ε`, `badSphereSet C S ⊆ badSubspaceNbhd C S ε`. -/
theorem badSphereSet_subset_badSubspaceNbhd_of_pos {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    {ε : ℝ} (hε : 0 < ε) :
    badSphereSet C S ⊆ badSubspaceNbhd C S ε :=
  fun x hx ↦ ⟨hx.1, x, hx, by simpa using hε⟩

/-- Good-direction sphere complement `S^{n-1} \ badSubspaceNbhd C S ε`. -/
def goodSphereSet {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1} \ badSubspaceNbhd C S ε

/-- Definitional expansion of `FedKaczmarz.goodSphereSet`. -/
theorem goodSphereSet_def {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (ε : ℝ) :
    goodSphereSet C S ε = {x | ‖x‖ = 1} \ badSubspaceNbhd C S ε := by rfl

/-- Membership criterion for `FedKaczmarz.goodSphereSet`. -/
@[simp, grind =]
theorem mem_goodSphereSet_iff {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {S : Finset (Fin M)} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ goodSphereSet C S ε ↔ ‖x‖ = 1 ∧ ∀ z ∈ badSphereSet C S, ε ≤ dist x z := by
  simp only [goodSphereSet, Set.mem_sdiff, Set.mem_ofPred_eq, mem_badSubspaceNbhd_iff, not_and,
    not_exists, not_lt]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun _ ↦ h⟩⟩

/-- For `S = ∅`, `goodSphereSet C ∅ ε` is the full unit sphere. -/
@[simp]
theorem goodSphereSet_empty {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    goodSphereSet C ∅ ε = {x | ‖x‖ = 1} := by
  simp [goodSphereSet]

/-- `goodSphereSet C S ε` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_goodSphereSet {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M)) (ε : ℝ) :
    IsClosed (goodSphereSet C S ε) := by
  have heq : goodSphereSet C S ε =
      {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1} ∩
        (⋃ z ∈ badSphereSet C S, Metric.ball z ε)ᶜ := by
    ext x
    simp only [mem_goodSphereSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_iUnion, Metric.mem_ball, exists_prop, not_exists, not_and, not_lt]
  rw [heq]
  exact (isClosed_unitSphere n).inter
    (isOpen_biUnion fun z _ ↦ Metric.isOpen_ball).isClosed_compl

/-- `goodSphereSet C S ε` is compact. -/
theorem isCompact_goodSphereSet {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M)) (ε : ℝ) :
    IsCompact (goodSphereSet C S ε) :=
  (isCompact_unitSphere n).of_isClosed_subset
    (isClosed_goodSphereSet C S ε) (fun _ hx ↦ hx.1)

/-- For `0 < ε`, every point in `goodSphereSet C S ε` lies outside `badSphereSet C S` and thus has
linearly independent residuals and avoids every subspace `C s` (`s ∈ S`). -/
theorem linearIndependent_subspaceResidual_of_mem_goodSphereSet {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {S : Finset (Fin M)} {ε : ℝ}
    (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ goodSphereSet C S ε) :
    LinearIndependent ℝ (fun s : ↥S ↦ subspaceResidual (C s.1) x) := by
  have hx' := mem_goodSphereSet_iff.mp hx
  refine (linearIndependent_subspaceResidual_iff_notMem_badSphereSet hx'.1).mpr fun hbad ↦ ?_
  have hle := hx'.2 x hbad
  rw [dist_self] at hle
  linarith

/-- For `0 < ε`, every point in `goodSphereSet C S ε` avoids `C s` for all `s ∈ S`. -/
theorem notMem_subspace_of_mem_goodSphereSet {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {S : Finset (Fin M)} {ε : ℝ}
    (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ goodSphereSet C S ε)
    {s : Fin M} (hs : s ∈ S) :
    x ∉ C s := by
  have hli := linearIndependent_subspaceResidual_of_mem_goodSphereSet hε hx
  exact (subspaceResidual_eq_zero_iff).not.mp (hli.ne_zero ⟨s, hs⟩)

/-- Whenever `n < S.card` and `0 < ε`, `goodSphereSet C S ε = ∅`. -/
theorem goodSphereSet_eq_empty_of_lt_card {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) {S : Finset (Fin M)} {ε : ℝ}
    (hε : 0 < ε) (hlt : n < S.card) :
    goodSphereSet C S ε = ∅ := by
  ext x
  simp only [mem_goodSphereSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx
  push Not
  refine ⟨x, ?_, by simpa using hε⟩
  rw [badSphereSet_eq_sphere_of_lt_card C hlt]
  exact hx

end BadSphereLocus

/-! ### 2. Orthogonal unit fibers and implicit-function neighborhood theorem
(`\label{maintheorem1}`) -/

section TechnicalTheorem

/-- Fiber `{y ∈ S^{n-1} : ∀ s ∈ S, ⟪subspaceResidual (C s) x, y⟫ = 0}` of unit vectors
orthogonal to all subspace residuals of `x` on `S`. -/
def orthUnitSphere {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ‖y‖ = 1 ∧ ∀ s ∈ S, ⟪subspaceResidual (C s) x, y⟫_ℝ = 0}

/-- Definitional expansion of `FedKaczmarz.orthUnitSphere`. -/
theorem orthUnitSphere_def {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (x : EuclideanSpace ℝ (Fin n)) :
    orthUnitSphere C S x =
      {y | ‖y‖ = 1 ∧ ∀ s ∈ S, ⟪subspaceResidual (C s) x, y⟫_ℝ = 0} := by rfl

/-- Membership criterion for `FedKaczmarz.orthUnitSphere`. -/
@[simp, grind =]
theorem mem_orthUnitSphere_iff {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {S : Finset (Fin M)}
    {x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ orthUnitSphere C S x ↔ ‖y‖ = 1 ∧ ∀ s ∈ S, ⟪subspaceResidual (C s) x, y⟫_ℝ = 0 := by rfl

/-- `orthUnitSphere C S x` is closed. -/
theorem isClosed_orthUnitSphere {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (orthUnitSphere C S x) := by
  have heq : orthUnitSphere C S x =
      {y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1} ∩
        ⋂ s ∈ S, (fun y ↦ ⟪subspaceResidual (C s) x, y⟫_ℝ) ⁻¹' {0} := by
    ext y
    simp
  rw [heq]
  refine (isClosed_unitSphere n).inter (isClosed_biInter fun s _ ↦ isClosed_singleton.preimage ?_)
  exact continuous_const.inner continuous_id

/-- `orthUnitSphere C S x` is compact. -/
theorem isCompact_orthUnitSphere {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsCompact (orthUnitSphere C S x) :=
  (isCompact_unitSphere n).of_isClosed_subset
    (isClosed_orthUnitSphere C S x) (fun _ hy ↦ hy.1)

/-- Open orthogonal neighborhood `C_{S, ε}` of pairs `(x, y) ∈ goodSphereSet C S ε × S^{n-1}`
within distance `< ε` of `orthUnitSphere C S x`. -/
def orthHyperplaneNbhd {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | p.1 ∈ goodSphereSet C S ε ∧ ‖p.2‖ = 1 ∧
    ∃ yStar ∈ orthUnitSphere C S p.1, dist p.2 yStar < ε}

/-- Definitional expansion of `FedKaczmarz.orthHyperplaneNbhd`. -/
theorem orthHyperplaneNbhd_def {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M)) (ε : ℝ) :
    orthHyperplaneNbhd C S ε = {p | p.1 ∈ goodSphereSet C S ε ∧ ‖p.2‖ = 1 ∧
      ∃ yStar ∈ orthUnitSphere C S p.1, dist p.2 yStar < ε} := by rfl

/-- Membership criterion for `FedKaczmarz.orthHyperplaneNbhd`. -/
@[simp, grind =]
theorem mem_orthHyperplaneNbhd_iff {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {S : Finset (Fin M)} {ε : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} :
    (x, y) ∈ orthHyperplaneNbhd C S ε ↔
      x ∈ goodSphereSet C S ε ∧ ‖y‖ = 1 ∧ ∃ yStar ∈ orthUnitSphere C S x, dist y yStar < ε := by
  rfl

/-- Decay domain `D_{S,\varepsilon} = (\overset{*}{\mathcal{S}}_{S,\varepsilon} \times S^{n-1})
\setminus C_{S,\varepsilon}`. -/
def decayDomain {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (goodSphereSet C S ε ×ˢ {y | ‖y‖ = 1}) \ orthHyperplaneNbhd C S ε

/-- Definitional expansion of `FedKaczmarz.decayDomain`. -/
theorem decayDomain_def {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (ε : ℝ) :
    decayDomain C S ε = (goodSphereSet C S ε ×ˢ {y | ‖y‖ = 1}) \ orthHyperplaneNbhd C S ε := by
  rfl

/-- Membership criterion for `FedKaczmarz.decayDomain`. -/
@[simp, grind =]
theorem mem_decayDomain_iff {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {S : Finset (Fin M)} {ε : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} :
    (x, y) ∈ decayDomain C S ε ↔
      x ∈ goodSphereSet C S ε ∧ ‖y‖ = 1 ∧ ∀ yStar ∈ orthUnitSphere C S x, ε ≤ dist y yStar := by
  simp only [decayDomain, Set.mem_sdiff, Set.mem_prod, Set.mem_ofPred_eq,
    mem_orthHyperplaneNbhd_iff, not_and, not_exists, not_lt]
  exact ⟨fun ⟨⟨hx, hy⟩, h⟩ ↦ ⟨hx, hy, h hx hy⟩, fun ⟨hx, hy, h⟩ ↦ ⟨⟨hx, hy⟩, fun _ _ ↦ h⟩⟩

private def orthFiberSubspace {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    (x₀ y_star : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ ((Submodule.span ℝ
    (Set.range fun s : ↥S ↦ subspaceResidual (C s.1) x₀) :
      Set (EuclideanSpace ℝ (Fin n))) ∪ {y_star})

private def orthFiberMap {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    (x₀ y_star : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      (↥S → ℝ) × ↥(orthFiberSubspace C S x₀ y_star)ᗮ × ℝ :=
  fun p ↦
    (fun s ↦ ⟪subspaceResidual (C s.1) p.1, p.2⟫_ℝ,
      (orthFiberSubspace C S x₀ y_star)ᗮ.orthogonalProjectionOnto p.2, ‖p.2‖ ^ 2 - 1)

private lemma finrank_orthFiberSubspace_orthogonal {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    {ε : ℝ} (hε : 0 < ε) {x₀ y_star : EuclideanSpace ℝ (Fin n)}
    (hx₀_good : x₀ ∈ goodSphereSet C S ε) (hy_star : y_star ∈ orthUnitSphere C S x₀) :
    S.card + Module.finrank ℝ (orthFiberSubspace C S x₀ y_star)ᗮ + 1 = n := by
  let E := EuclideanSpace ℝ (Fin n)
  have hli := linearIndependent_subspaceResidual_of_mem_goodSphereSet hε hx₀_good
  let V : Submodule ℝ E := Submodule.span ℝ (Set.range fun s : ↥S ↦ subspaceResidual (C s.1) x₀)
  let W : Submodule ℝ E := orthFiberSubspace C S x₀ y_star
  have hy_star_orth : y_star ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨s, rfl⟩
      exact (mem_orthUnitSphere_iff.mp hy_star).2 s.1 s.2
    | zero => exact inner_zero_left _
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul a _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  have hy_star_not_V : y_star ∉ (V : Set E) := by
    intro hmem
    have h0 := (Submodule.mem_orthogonal V y_star).mp hy_star_orth y_star hmem
    rw [real_inner_self_eq_norm_sq, (mem_orthUnitSphere_iff.mp hy_star).1, one_pow] at h0
    norm_num at h0
  let fam : Option ↥S → E :=
    fun o ↦ Option.casesOn' o y_star (fun s : ↥S ↦ subspaceResidual (C s.1) x₀)
  have hW_eq : W = Submodule.span ℝ (Set.range fam) := by
    rw [show W = Submodule.span ℝ ((V : Set E) ∪ {y_star}) from rfl, Submodule.span_union,
      Submodule.span_eq]
    have hset : Set.range fam =
        insert y_star (Set.range fun s : ↥S ↦ subspaceResidual (C s.1) x₀) := by
      ext z
      simp only [Set.mem_range, Option.exists, Option.casesOn'_none, Option.casesOn'_coe,
        Set.mem_insert_iff, fam]
      tauto
    rw [hset, Submodule.span_insert]
    exact sup_comm _ _
  have hli_W : LinearIndependent ℝ fam := by
    refine LinearIndependent.option hli ?_
    change y_star ∉ V
    exact hy_star_not_V
  have hfin_W : Module.finrank ℝ W = S.card + 1 := by
    rw [hW_eq, finrank_span_eq_card hli_W, Fintype.card_option, Fintype.card_coe]
  have hsum := Submodule.finrank_add_finrank_orthogonal W
  rw [hfin_W, finrank_euclideanSpace_fin] at hsum
  change S.card + Module.finrank ℝ Wᗮ + 1 = n
  omega

private lemma contDiffOn_orthFiberMap {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    (x₀ y_star : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ⊤ (orthFiberMap C S x₀ y_star) Set.univ := by
  let E := EuclideanSpace ℝ (Fin n)
  let U₀ := (orthFiberSubspace C S x₀ y_star)ᗮ
  have h1 : ContDiff ℝ ⊤
      (fun p : E × E ↦ fun s : ↥S ↦ ⟪subspaceResidual (C s.1) p.1, p.2⟫_ℝ) :=
    contDiff_pi.mpr fun s ↦ by
      let T : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (C s.1).starProjection
      have heq : (fun p : E × E ↦ ⟪subspaceResidual (C s.1) p.1, p.2⟫_ℝ) =
          fun p : E × E ↦ ⟪T p.1, p.2⟫_ℝ := by
        ext p
        rw [subspaceResidual_def]
        rfl
      rw [heq]
      exact (T.comp (ContinuousLinearMap.fst ℝ E E)).contDiff.inner ℝ
        (ContinuousLinearMap.snd ℝ E E).contDiff
  have h2 : ContDiff ℝ ⊤ (fun p : E × E ↦ U₀.orthogonalProjectionOnto p.2) :=
    (U₀.orthogonalProjectionOnto.comp (ContinuousLinearMap.snd ℝ E E)).contDiff
  have h3 : ContDiff ℝ ⊤ (fun p : E × E ↦ ‖p.2‖ ^ 2 - 1) := by
    have hsq : (fun p : E × E ↦ ‖p.2‖ ^ 2 - 1) = fun p ↦ ⟪p.2, p.2⟫_ℝ - 1 := by
      ext p
      rw [real_inner_self_eq_norm_sq]
    rw [hsq]
    exact ((ContinuousLinearMap.snd ℝ E E).contDiff.inner ℝ
      (ContinuousLinearMap.snd ℝ E E).contDiff).sub contDiff_const
  exact (h1.prodMk (h2.prodMk h3)).contDiffOn

private lemma orthFiberMap_self_eq_zero {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    {x₀ y_star : EuclideanSpace ℝ (Fin n)} (hy_star : y_star ∈ orthUnitSphere C S x₀) :
    orthFiberMap C S x₀ y_star (x₀, y_star) = 0 := by
  let W := orthFiberSubspace C S x₀ y_star
  refine Prod.ext (funext fun s ↦ (mem_orthUnitSphere_iff.mp hy_star).2 s.1 s.2)
    (Prod.ext ?_ ?_)
  · change Wᗮ.orthogonalProjectionOnto y_star = 0
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact Submodule.le_orthogonal_orthogonal W (Submodule.subset_span (Or.inr rfl))
  · change ‖y_star‖ ^ 2 - 1 = 0
    rw [(mem_orthUnitSphere_iff.mp hy_star).1, one_pow, sub_self]

private lemma isInvertible_fderiv_orthFiberMap {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    {x₀ y_star : EuclideanSpace ℝ (Fin n)}
    (hfin_U₀ : S.card + Module.finrank ℝ (orthFiberSubspace C S x₀ y_star)ᗮ + 1 = n) :
    (fderiv ℝ (orthFiberMap C S x₀ y_star) (x₀, y_star) ∘L ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).IsInvertible := by
  let E := EuclideanSpace ℝ (Fin n)
  let V : Submodule ℝ E := Submodule.span ℝ (Set.range fun s : ↥S ↦ subspaceResidual (C s.1) x₀)
  let U₀ : Submodule ℝ E := (orthFiberSubspace C S x₀ y_star)ᗮ
  let F := orthFiberMap C S x₀ y_star
  let L₁ : E →L[ℝ] (↥S → ℝ) := ContinuousLinearMap.pi fun s : ↥S ↦
    innerSL ℝ (subspaceResidual (C s.1) x₀)
  let L₂ : E →L[ℝ] ↥U₀ := U₀.orthogonalProjectionOnto
  let L₃ : E →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ y_star
  let L : E →L[ℝ] ((↥S → ℝ) × ↥U₀ × ℝ) := L₁.prod (L₂.prod L₃)
  have hLy_fderiv : HasFDerivAt (fun y : E ↦ F (x₀, y)) L y_star := by
    have hd1 : HasFDerivAt (fun y : E ↦ fun s : ↥S ↦ ⟪subspaceResidual (C s.1) x₀, y⟫_ℝ)
        L₁ y_star := by
      change HasFDerivAt (fun y ↦ L₁ y) L₁ y_star
      exact L₁.hasFDerivAt
    have hd2 : HasFDerivAt (fun y : E ↦ U₀.orthogonalProjectionOnto y) L₂ y_star :=
      L₂.hasFDerivAt
    have hd3 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 - 1) L₃ y_star := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have heq : (fun h : E ↦ ‖y_star + h‖ ^ 2 - 1 - (‖y_star‖ ^ 2 - 1) - L₃ h) =
          fun h : E ↦ ‖h‖ ^ 2 := by
        ext h
        have hsq := norm_add_sq_real y_star h
        have hL3 : L₃ h = 2 * ⟪y_star, h⟫_ℝ := rfl
        linarith
      rw [heq, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with h hh
      have hnorm : ‖h‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hh
      rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
      exact mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg h)
    exact hd1.prodMk (hd2.prodMk hd3)
  have hF_fderiv : fderiv ℝ F (x₀, y_star) ∘L ContinuousLinearMap.inr ℝ E E = L := by
    have hdiff : DifferentiableAt ℝ F (x₀, y_star) :=
      ((contDiffOn_orthFiberMap C S x₀ y_star).contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by simp)
    have hcomp := hdiff.hasFDerivAt.comp y_star
      ((hasFDerivAt_const x₀ y_star).prodMk (ContinuousLinearMap.id ℝ E).hasFDerivAt)
    have hinr : (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E) =
        ContinuousLinearMap.inr ℝ E E := by
      ext h <;> rfl
    rw [hinr] at hcomp
    exact hcomp.unique hLy_fderiv
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro h hLh
    have h1 : ∀ s : ↥S, ⟪subspaceResidual (C s.1) x₀, h⟫_ℝ = 0 :=
      fun s ↦ congrFun (congrArg Prod.fst hLh) s
    have h2 : U₀.orthogonalProjectionOnto h = 0 := congrArg (Prod.fst ∘ Prod.snd) hLh
    have h3 : ⟪y_star, h⟫_ℝ = 0 := by
      have hval : (2 : ℝ) * ⟪y_star, h⟫_ℝ = 0 := congrArg (Prod.snd ∘ Prod.snd) hLh
      linarith
    have hh_W : h ∈ U₀ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem z hz =>
        rcases hz with hzV | hzy
        · have hmem_V : ∀ v ∈ V, ⟪v, h⟫_ℝ = 0 := fun v hv ↦ by
            induction hv using Submodule.span_induction with
            | mem u hu => rcases hu with ⟨s, rfl⟩; exact h1 s
            | zero => exact inner_zero_left _
            | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
            | smul c _ _ ha => rw [inner_smul_left, ha, mul_zero]
          exact hmem_V z hzV
        · rw [Set.mem_singleton_iff.mp hzy]
          exact h3
      | zero => exact inner_zero_left _
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c _ _ ha => rw [inner_smul_left, ha, mul_zero]
    have hh_orth : h ∈ U₀ᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp h2
    have hself : ⟪h, h⟫_ℝ = 0 := (Submodule.mem_orthogonal U₀ h).mp hh_orth h hh_W
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((real_inner_self_eq_norm_sq h).symm.trans hself))
  have hfin_eq : Module.finrank ℝ E = Module.finrank ℝ ((↥S → ℝ) × ↥U₀ × ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_prod, Module.finrank_pi,
      Module.finrank_self, Fintype.card_coe]
    exact hfin_U₀.symm
  have hL_surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hL_inj
  have : CompleteSpace ↥U₀ := U₀.isClosed_of_finiteDimensional.completeSpace_coe
  let eL : E ≃L[ℝ] ((↥S → ℝ) × ↥U₀ × ℝ) :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hL_inj, hL_surj⟩).toContinuousLinearEquivOfContinuous
      L.continuous
  rw [hF_fderiv]
  exact ⟨eL, ContinuousLinearMap.ext fun _ ↦ rfl⟩

private lemma exists_ball_subset_orthHyperplaneNbhd {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    {ε : ℝ} (hε : 0 < ε) (p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (hp₀ : p₀ ∈ orthHyperplaneNbhd C S ε) :
    ∃ δ > 0, (goodSphereSet C S ε ×ˢ {y | ‖y‖ = 1}) ∩
      (Metric.ball p₀.1 δ ×ˢ Metric.ball p₀.2 δ) ⊆ orthHyperplaneNbhd C S ε := by
  classical
  rcases p₀ with ⟨x₀, y₀⟩
  obtain ⟨hx₀_good, _, y_star, hy_star, hdist0⟩ := mem_orthHyperplaneNbhd_iff.mp hp₀
  have hfin_U₀ := finrank_orthFiberSubspace_orthogonal C S hε hx₀_good hy_star
  let U₀ := (orthFiberSubspace C S x₀ y_star)ᗮ
  have : CompleteSpace ↥U₀ := U₀.isClosed_of_finiteDimensional.completeSpace_coe
  let F := orthFiberMap C S x₀ y_star
  have hF_smooth := contDiffOn_orthFiberMap C S x₀ y_star
  have hF_zero := orthFiberMap_self_eq_zero C S hy_star
  have hL_inv := isInvertible_fderiv_orthFiberMap C S hfin_U₀
  obtain ⟨V₀, W₀, g, hV₀_open, hW₀_open, hx₀_V₀, hxy_W₀, _, hg_smooth, hg₀, hgraph⟩ :=
    implicitFunction_local_graph isOpen_univ hF_smooth (Set.mem_univ (x₀, y_star)) hF_zero hL_inv
  have hg_cont : ContinuousAt g x₀ :=
    hg_smooth.continuousOn.continuousAt (hV₀_open.mem_nhds hx₀_V₀)
  have hpair_cont : ContinuousAt (fun x ↦ (x, g x)) x₀ := continuousAt_id.prodMk hg_cont
  have hpre_W : ∀ᶠ x in nhds x₀, (x, g x) ∈ W₀ :=
    hpair_cont (hW₀_open.mem_nhds (by simpa [hg₀] using hxy_W₀))
  have hV_ev : ∀ᶠ x in nhds x₀, x ∈ V₀ := hV₀_open.mem_nhds hx₀_V₀
  let η : ℝ := (ε - dist y₀ y_star) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hball_mem : Metric.ball y_star η ∈ nhds (g x₀) := by
    rw [hg₀]
    exact Metric.ball_mem_nhds y_star hη_pos
  have hball_ev : ∀ᶠ x in nhds x₀, dist (g x) y_star < η := hg_cont.tendsto hball_mem
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp (hpre_W.and (hV_ev.and hball_ev))
  let δ := min δ₁ η
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hη_pos
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨x, y⟩ ⟨⟨hx_good, hy_norm⟩, hball_x, hball_y⟩
  have hx_dist : dist x x₀ < δ₁ := (Metric.mem_ball.mp hball_x).trans_le (min_le_left _ _)
  have hy_dist : dist y y₀ < η := (Metric.mem_ball.mp hball_y).trans_le (min_le_right _ _)
  obtain ⟨hxW₀, hxV₀, hgx_dist⟩ := hδ₁_sub hx_dist
  have hFx0 : F (x, g x) = 0 := (hgraph (x, g x) hxW₀).mpr ⟨hxV₀, rfl⟩
  have hgx_mem : g x ∈ orthUnitSphere C S x := by
    rw [mem_orthUnitSphere_iff]
    refine ⟨?_, fun s hs ↦ ?_⟩
    · have h3 : ‖g x‖ ^ 2 - 1 = 0 := congrArg (Prod.snd ∘ Prod.snd) hFx0
      nlinarith [norm_nonneg (g x)]
    · exact congrFun (congrArg Prod.fst hFx0) ⟨s, hs⟩
  refine mem_orthHyperplaneNbhd_iff.mpr ⟨hx_good, hy_norm, g x, hgx_mem, ?_⟩
  calc dist y (g x) ≤ dist y y₀ + dist y₀ y_star + dist y_star (g x) :=
        dist_triangle4 y y₀ y_star (g x)
    _ = dist y y₀ + dist y₀ y_star + dist (g x) y_star := by rw [dist_comm y_star (g x)]
    _ < η + dist y₀ y_star + η := by linarith
    _ = ε := by dsimp only [η]; ring

/-- Openness of `orthHyperplaneNbhd`: for `0 < ε`, the set `orthHyperplaneNbhd C S ε` equals
`(goodSphereSet C S ε ×ˢ {y | ‖y‖ = 1}) ∩ O` for some open ambient set `O`. -/
theorem exists_isOpen_inter_eq_orthHyperplaneNbhd {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ O : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      IsOpen O ∧ orthHyperplaneNbhd C S ε = (goodSphereSet C S ε ×ˢ {y | ‖y‖ = 1}) ∩ O := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hloc : ∀ p ∈ orthHyperplaneNbhd C S ε,
      ∃ δ > 0, (goodSphereSet C S ε ×ˢ {y | ‖y‖ = 1}) ∩
        (Metric.ball p.1 δ ×ˢ Metric.ball p.2 δ) ⊆ orthHyperplaneNbhd C S ε :=
    exists_ball_subset_orthHyperplaneNbhd C S hε
  choose δ hδpos hδsub using hloc
  have hopen_ball : ∀ x : E, ∀ r : ℝ, IsOpen (Metric.ball x r) := fun x r ↦ by
    rw [show Metric.ball x r = {z : E | ‖z - x‖ < r} from by
      ext z; simp [Metric.mem_ball, dist_eq_norm]]
    exact isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  let O : Set (E × E) :=
    ⋃ p ∈ orthHyperplaneNbhd C S ε, Metric.ball p.1 (δ p ‹_›) ×ˢ Metric.ball p.2 (δ p ‹_›)
  have hO_open : IsOpen O :=
    isOpen_iUnion fun p ↦ isOpen_iUnion fun hp ↦
      (hopen_ball p.1 (δ p hp)).prod (hopen_ball p.2 (δ p hp))
  refine ⟨O, hO_open, ?_⟩
  ext q
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, O, Set.mem_iUnion,
    Metric.mem_ball]
  refine ⟨fun hq ↦ ⟨⟨hq.1, hq.2.1⟩, q, hq, by simpa using hδpos q hq,
    by simpa using hδpos q hq⟩, ?_⟩
  rintro ⟨hq_sph, p, hp, hq1, hq2⟩
  exact hδsub p hp ⟨hq_sph, hq1, hq2⟩

/-- For `0 < ε`, the decay domain `decayDomain C S ε` is closed. -/
theorem isClosed_decayDomain {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    {ε : ℝ} (hε : 0 < ε) :
    IsClosed (decayDomain C S ε) := by
  obtain ⟨O, hO_open, hO_eq⟩ := exists_isOpen_inter_eq_orthHyperplaneNbhd C S hε
  have hprod : IsClosed (goodSphereSet C S ε ×ˢ {y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1}) :=
    (isClosed_goodSphereSet C S ε).prod (isClosed_unitSphere n)
  have hdiff : decayDomain C S ε =
      (goodSphereSet C S ε ×ˢ {y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1}) ∩ Oᶜ := by
    ext p
    rw [decayDomain_def, hO_eq]
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [hdiff]
  exact hprod.inter hO_open.isClosed_compl

/-- For `0 < ε`, the decay domain `decayDomain C S ε` is compact. -/
theorem isCompact_decayDomain {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    {ε : ℝ} (hε : 0 < ε) :
    IsCompact (decayDomain C S ε) := by
  refine ((isCompact_goodSphereSet C S ε).prod (isCompact_unitSphere n)).of_isClosed_subset
    (isClosed_decayDomain C S hε) (fun _ hp ↦ hp.1)

/-- Pointwise strict inequality `fedRKAvg C S p x y < 1` on `decayDomain C S ε` for `0 < ε` and
`p ∈ probMeasuresWithSupport S`. -/
theorem fedRKAvg_lt_one_of_mem_decayDomain {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) {S : Finset (Fin M)}
    {p : PMF (Fin M)} (hp : p ∈ probMeasuresWithSupport S) {ε : ℝ} (hε : 0 < ε)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : (x, y) ∈ decayDomain C S ε) :
    fedRKAvg C S p x y < 1 := by
  obtain ⟨hx_good, hy_norm, hy_away⟩ := mem_decayDomain_iff.mp hxy
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, probMeasuresWithSupport_empty] at hp
    exact hp
  have hy_not_orth : y ∉ orthUnitSphere C S x := fun hyo ↦ by
    have hle := hy_away y hyo
    rw [dist_self] at hle
    linarith
  rw [mem_orthUnitSphere_iff] at hy_not_orth
  push Not at hy_not_orth
  obtain ⟨s₀, hs₀, hinner₀⟩ := hy_not_orth hy_norm
  have hx_not_Cs₀ : x ∉ C s₀ := notMem_subspace_of_mem_goodSphereSet hε hx_good hs₀
  have hres₀_ne : subspaceResidual (C s₀) x ≠ 0 :=
    (subspaceResidual_eq_zero_iff).not.mpr hx_not_Cs₀
  have hdrop₀ : ‖orthHyperplaneProj (subspaceResidual (C s₀) x) y‖ ^ 2 < 1 := by
    rw [norm_sq_orthHyperplaneProj, hy_norm, one_pow]
    have hpos_div : 0 < ⟪subspaceResidual (C s₀) x, y⟫_ℝ ^ 2 / ‖subspaceResidual (C s₀) x‖ ^ 2 :=
      div_pos (sq_pos_of_ne_zero hinner₀) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hres₀_ne))
    linarith
  have hp₀ : 0 < (p s₀).toReal := apply_pos_of_mem_probMeasuresWithSupport hp hs₀
  have hterm₀ : (p s₀).toReal * ‖orthHyperplaneProj (subspaceResidual (C s₀) x) y‖ ^ 2 <
      (p s₀).toReal * 1 := mul_lt_mul_of_pos_left hdrop₀ hp₀
  have hsum_one : ∑ s ∈ S, (p s).toReal = 1 := by
    have htsum : ∑ s : Fin M, p s = 1 := by
      have h := PMF.tsum_coe p
      rwa [tsum_fintype] at h
    have hsum_univ : ∑ s : Fin M, (p s).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top p _), htsum, ENNReal.toReal_one]
    rw [← hsum_univ]
    refine Finset.sum_subset (Finset.subset_univ S) fun s _ hs ↦ ?_
    have hsupp : p.support = (S : Set (Fin M)) := mem_probMeasuresWithSupport_iff.mp hp
    have hns : s ∉ p.support := fun hmem ↦ hs (by simpa [hsupp] using hmem)
    rw [PMF.mem_support_iff, not_ne_iff] at hns
    simp [hns]
  rw [fedRKAvg_def]
  calc ∑ s ∈ S, (p s).toReal * ‖orthHyperplaneProj (subspaceResidual (C s) x) y‖ ^ 2
      < ∑ s ∈ S, (p s).toReal * 1 := by
        refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨s₀, hs₀, hterm₀⟩
        exact mul_le_mul_of_nonneg_left
          ((norm_sq_orthHyperplaneProj_le _ _).trans_eq (by rw [hy_norm, one_pow]))
          ENNReal.toReal_nonneg
    _ = 1 := by simpa using hsum_one

/-- Uniform strict decay bound on `decayDomain`: for any `ε > 0` and
`p ∈ probMeasuresWithSupport S`, there exists `α(S, p, ε) ∈ [0, 1)` such that
`fedRKAvg C S p x y ≤ α` for all `(x, y) ∈ D_{S, ε}` and every `(x, y) ∈ D_{S, ε}` admits some
`s ∈ S` with `‖orthHyperplaneProj (subspaceResidual (C s) x) y‖^2 ≤ α / (S.card * (p s).toReal)`. -/
theorem exists_decayBound_lt_one {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M))
    {p : PMF (Fin M)} (hp : p ∈ probMeasuresWithSupport S) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧
      (∀ x y : EuclideanSpace ℝ (Fin n), (x, y) ∈ decayDomain C S ε → fedRKAvg C S p x y ≤ α) ∧
      (∀ x y : EuclideanSpace ℝ (Fin n), (x, y) ∈ decayDomain C S ε → ∃ s ∈ S,
        ‖orthHyperplaneProj (subspaceResidual (C s) x) y‖ ^ 2 ≤
          α / ((S.card : ℝ) * (p s).toReal)) := by
  have hpig : ∀ (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)), fedRKAvg C S p x y ≤ α → S.Nonempty →
      ∃ s ∈ S, ‖orthHyperplaneProj (subspaceResidual (C s) x) y‖ ^ 2 ≤
        α / ((S.card : ℝ) * (p s).toReal) := by
    intro α x y hle hSne
    by_contra hall
    push Not at hall
    have hmul : ∀ s ∈ S, α / (S.card : ℝ) <
        (p s).toReal * ‖orthHyperplaneProj (subspaceResidual (C s) x) y‖ ^ 2 := by
      intro s hs
      have hps : 0 < (p s).toReal := apply_pos_of_mem_probMeasuresWithSupport hp hs
      have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
      have h1 := (div_lt_iff₀ (mul_pos hSc hps)).mp (hall s hs)
      rw [div_lt_iff₀ hSc]
      nlinarith
    have hsum := Finset.sum_lt_sum_of_nonempty hSne hmul
    rw [Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSne).ne')] at hsum
    rw [fedRKAvg_def] at hle
    linarith
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, probMeasuresWithSupport_empty] at hp
    exact hp
  by_cases hne : (decayDomain C S ε).Nonempty
  · have hcont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fedRKAvg C S p q.1 q.2) (decayDomain C S ε) := by
      refine (continuousOn_fedRKAvg C S p).mono fun q hq s hs ↦ ?_
      exact notMem_subspace_of_mem_goodSphereSet hε hq.1.1 hs
    obtain ⟨q₀, hq₀, hmax⟩ := (isCompact_decayDomain C S hε).exists_isMaxOn hne hcont
    refine ⟨fedRKAvg C S p q₀.1 q₀.2, fedRKAvg_nonneg _ _ _ _ _,
      fedRKAvg_lt_one_of_mem_decayDomain C hp hε hq₀, fun x y hxy ↦ hmax hxy,
      fun x y hxy ↦ hpig _ x y (hmax hxy) hSne⟩
  · refine ⟨0, le_rfl, zero_lt_one, fun x y hxy ↦ (hne ⟨(x, y), hxy⟩).elim,
      fun x y hxy ↦ (hne ⟨(x, y), hxy⟩).elim⟩

/-- Canonical uniform strict decay bound `α(S, p, ε) ∈ [0, 1)` on `decayDomain C S ε`. -/
def decayBound {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) {p : PMF (Fin M)} (hp : p ∈ probMeasuresWithSupport S)
    {ε : ℝ} (hε : 0 < ε) : ℝ :=
  (exists_decayBound_lt_one C S hp hε).choose

/-- Properties of `FedKaczmarz.decayBound`: `0 ≤ α < 1`, global upper bound on `decayDomain C S ε`,
and per-pair pigeonhole guarantee. -/
theorem decayBound_spec {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) {p : PMF (Fin M)} (hp : p ∈ probMeasuresWithSupport S)
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ decayBound C S hp hε ∧ decayBound C S hp hε < 1 ∧
      (∀ x y : EuclideanSpace ℝ (Fin n), (x, y) ∈ decayDomain C S ε →
        fedRKAvg C S p x y ≤ decayBound C S hp hε) ∧
      (∀ x y : EuclideanSpace ℝ (Fin n), (x, y) ∈ decayDomain C S ε → ∃ s ∈ S,
        ‖orthHyperplaneProj (subspaceResidual (C s) x) y‖ ^ 2 ≤
          decayBound C S hp hε / ((S.card : ℝ) * (p s).toReal)) :=
  (exists_decayBound_lt_one C S hp hε).choose_spec

end TechnicalTheorem

/-! ### 3. Classical randomized Kaczmarz via spectral compactness (`\label{maincor1}`) -/

section ClassicalRKCorollary

/-- Hyperplane `(ℝ ∙ a)ᗮ` orthogonal to `a : EuclideanSpace ℝ (Fin n)`. -/
def hyperplaneFromNormal {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Submodule.span ℝ {a})ᗮ

/-- Definitional expansion of `FedKaczmarz.hyperplaneFromNormal`. -/
theorem hyperplaneFromNormal_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    hyperplaneFromNormal a = (Submodule.span ℝ {a})ᗮ := by rfl

/-- Membership criterion for `FedKaczmarz.hyperplaneFromNormal`. -/
@[simp, grind =]
theorem mem_hyperplaneFromNormal_iff {n : ℕ} {a x : EuclideanSpace ℝ (Fin n)} :
    x ∈ hyperplaneFromNormal a ↔ ⟪a, x⟫_ℝ = 0 := by
  rw [hyperplaneFromNormal_def, Submodule.mem_orthogonal]
  refine ⟨fun h ↦ h a (Submodule.subset_span (Set.mem_singleton a)), fun h z hz ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
  rw [inner_smul_left, RCLike.conj_to_real, h, mul_zero]

/-- For a unit normal `‖a‖ = 1`, `subspaceResidual (hyperplaneFromNormal a) x = ⟪a, x⟫ • a`. -/
theorem subspaceResidual_hyperplaneFromNormal {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    subspaceResidual (hyperplaneFromNormal a) x = ⟪a, x⟫_ℝ • a := by
  have horth : x - ⟪a, x⟫_ℝ • a ∈ hyperplaneFromNormal a := by
    rw [mem_hyperplaneFromNormal_iff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      ha, one_pow, mul_one, sub_self]
  have hmem_orth : ⟪a, x⟫_ℝ • a ∈ (hyperplaneFromNormal a)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [real_inner_smul_right, mul_eq_zero]
    exact Or.inr ((real_inner_comm _ _).trans (mem_hyperplaneFromNormal_iff.mp hz))
  have hdecomp : x = (x - ⟪a, x⟫_ℝ • a) + ⟪a, x⟫_ℝ • a := by abel
  have hproj_zero : (hyperplaneFromNormal a).starProjection (⟪a, x⟫_ℝ • a) = 0 := by
    rw [Submodule.starProjection_apply,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hmem_orth, Submodule.coe_zero]
  have hproj : (hyperplaneFromNormal a).starProjection x = x - ⟪a, x⟫_ℝ • a := by
    conv_lhs => rw [hdecomp]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr horth, hproj_zero, add_zero]
  rw [subspaceResidual_def, hproj]
  abel

/-- On `(ℝ ∙ a)ᗮ` with `‖a‖ = 1` and `x ∉ hyperplaneFromNormal a`, `orthHyperplaneProj` along the
subspace residual agrees with `orthHyperplaneProj a`. -/
theorem orthHyperplaneProj_subspaceResidual_hyperplaneFromNormal {n : ℕ}
    {a x : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ = 1) (hx : x ∉ hyperplaneFromNormal a)
    (y : EuclideanSpace ℝ (Fin n)) :
    orthHyperplaneProj (subspaceResidual (hyperplaneFromNormal a) x) y =
      orthHyperplaneProj a y := by
  rw [subspaceResidual_hyperplaneFromNormal ha x,
    orthHyperplaneProj_smul_left (mem_hyperplaneFromNormal_iff.not.mp hx)]

/-- Nonemptiness of `goodSphereSet` for hyperplane subspaces `a_s⊥` whenever `S` is nonempty and
the unit normals `{a_s}_{s ∈ S}` are linearly independent: there exists `ε > 0` with
`(goodSphereSet C S ε).Nonempty`. -/
theorem exists_pos_nonempty_goodSphereSet_of_linearIndependent {M n : ℕ}
    {a : Fin M → EuclideanSpace ℝ (Fin n)} {S : Finset (Fin M)}
    (ha_norm : ∀ s : Fin M, ‖a s‖ = 1)
    (hli : LinearIndependent ℝ (fun s : ↥S ↦ a s.1)) (hSne : S.Nonempty) :
    ∃ ε > 0, (goodSphereSet (fun s ↦ hyperplaneFromNormal (a s)) S ε).Nonempty := by
  let E := EuclideanSpace ℝ (Fin n)
  let L : E →ₗ[ℝ] EuclideanSpace ℝ ↥S :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun s : ↥S ↦ ⟪a s.1, x⟫_ℝ)
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 (funext fun s ↦ inner_add_right _ _ _)
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (funext fun s ↦ by
        simp [inner_smul_right]) }
  have hker_le : ∀ x ∈ (LinearMap.range L)ᗮ, x = 0 := by
    intro c hc
    have h0 := (Submodule.mem_orthogonal (LinearMap.range L) c).mp hc
      (L (∑ s : ↥S, c s • a s.1)) (LinearMap.mem_range_self L _)
    rw [PiLp.inner_apply] at h0
    have hL_apply : ∀ (v : E) (s : ↥S), (L v) s = ⟪a s.1, v⟫_ℝ := fun _ _ ↦ rfl
    have hinner0 : ⟪∑ s : ↥S, c s • a s.1, ∑ s : ↥S, c s • a s.1⟫_ℝ = 0 := by
      rw [sum_inner, ← h0]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [real_inner_smul_left, RCLike.inner_apply, conj_trivial, hL_apply]
    have hsum0 : ∑ s : ↥S, c s • a s.1 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((real_inner_self_eq_norm_sq _).symm.trans hinner0))
    have hzero := (Fintype.linearIndependent_iff.mp hli) c.ofLp hsum0
    exact WithLp.ofLp_injective 2 (funext hzero)
  have hrange : LinearMap.range L = ⊤ := by
    by_contra hne
    have horth_ne : (LinearMap.range L)ᗮ ≠ ⊥ := fun hbot ↦ by
      have htop : (LinearMap.range L)ᗮᗮ = ⊤ := by rw [hbot, Submodule.bot_orthogonal_eq_top]
      rw [Submodule.orthogonal_orthogonal] at htop
      exact hne htop
    obtain ⟨v, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    exact hv.2 (hker_le v hv.1)
  obtain ⟨v, hv⟩ := LinearMap.range_eq_top.mp hrange (WithLp.toLp 2 (fun _ : ↥S ↦ (1 : ℝ)))
  have hv_ne : v ≠ 0 := by
    intro h0
    obtain ⟨s₀, hs₀⟩ := hSne
    have hs := congrFun (congrArg WithLp.ofLp hv) ⟨s₀, hs₀⟩
    simp [L, h0] at hs
  let x₀ : E := ‖v‖⁻¹ • v
  have hx₀_norm : ‖x₀‖ = 1 := norm_smul_inv_norm hv_ne
  have hx₀_not_bad : x₀ ∉ badSphereSet (fun s ↦ hyperplaneFromNormal (a s)) S := by
    rw [← linearIndependent_subspaceResidual_iff_notMem_badSphereSet hx₀_norm]
    have hres : (fun s : ↥S ↦ subspaceResidual (hyperplaneFromNormal (a s.1)) x₀) =
        fun s : ↥S ↦ ‖v‖⁻¹ • a s.1 := by
      funext s
      rw [subspaceResidual_hyperplaneFromNormal (ha_norm s.1), real_inner_smul_right]
      have hs : ⟪a s.1, v⟫_ℝ = 1 := congrFun (congrArg WithLp.ofLp hv) s
      rw [hs, mul_one]
    rw [hres]
    exact hli.units_smul (fun _ ↦ Units.mk0 ‖v‖⁻¹ (inv_ne_zero (norm_ne_zero_iff.mpr hv_ne)))
  have hnot_mem : x₀ ∉ badSphereSet (fun s ↦ hyperplaneFromNormal (a s)) S := hx₀_not_bad
  obtain ⟨r, hr_pos, hr_disj⟩ := Metric.isOpen_iff.mp
    (isClosed_badSphereSet (fun s ↦ hyperplaneFromNormal (a s)) S).isOpen_compl x₀ hnot_mem
  refine ⟨r, hr_pos, x₀, mem_goodSphereSet_iff.mpr ⟨hx₀_norm, fun z hz ↦ ?_⟩⟩
  by_contra hlt
  push Not at hlt
  rw [dist_comm] at hlt
  exact hr_disj hlt hz

/-- Identity linking the quadratic form `yᵀ (∑ p(s)(I - a_s a_sᵀ)) y` to the squared-norm average
`∑ p(s) ‖(I - a_s a_sᵀ) y‖^2` when every `‖a_s‖ = 1`. -/
theorem inner_sum_orthHyperplaneProj_eq_sum_norm_sq {M n : ℕ}
    {a : Fin M → EuclideanSpace ℝ (Fin n)} (ha_norm : ∀ s : Fin M, ‖a s‖ = 1)
    (p : PMF (Fin M)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪y, ∑ s : Fin M, (p s).toReal • orthHyperplaneProj (a s) y⟫_ℝ =
      ∑ s : Fin M, (p s).toReal * ‖orthHyperplaneProj (a s) y‖ ^ 2 := by
  rw [inner_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [real_inner_smul_right]
  congr 1
  have ha_ne : a s ≠ 0 := fun h0 ↦ by have h := ha_norm s; rw [h0, norm_zero] at h; norm_num at h
  have horth : ⟪a s, orthHyperplaneProj (a s) y⟫_ℝ = 0 := inner_orthHyperplaneProj_self ha_ne y
  have hdecomp : y = orthHyperplaneProj (a s) y + (⟪a s, y⟫_ℝ / ‖a s‖ ^ 2) • a s := by
    rw [orthHyperplaneProj_def]
    abel
  conv_lhs => lhs; rw [hdecomp]
  rw [inner_add_left, real_inner_smul_left, horth, mul_zero, add_zero, real_inner_self_eq_norm_sq]

/-- Markov transition kernel of classical randomized Kaczmarz along unit normals `{a_s}` with
distribution `p`. -/
def unitNormalRKKernel {M n : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin n))
    (p : PMF (Fin M)) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  weightedDiracKernel (fun s ↦ (p s).toReal) (fun s y ↦ orthHyperplaneProj (a s) y)
    fun _ ↦ measurable_orthHyperplaneProj.comp (measurable_const.prodMk measurable_id)

/-- Definitional expansion of `FedKaczmarz.unitNormalRKKernel`. -/
theorem unitNormalRKKernel_def {M n : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin n))
    (p : PMF (Fin M)) :
    unitNormalRKKernel a p =
      weightedDiracKernel (fun s ↦ (p s).toReal) (fun s y ↦ orthHyperplaneProj (a s) y)
        fun _ ↦ measurable_orthHyperplaneProj.comp (measurable_const.prodMk measurable_id) := by
  rfl

/-- Evaluation of `FedKaczmarz.unitNormalRKKernel` as a finite weighted sum of Dirac measures. -/
theorem unitNormalRKKernel_apply {M n : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin n))
    (p : PMF (Fin M)) (y : EuclideanSpace ℝ (Fin n)) :
    unitNormalRKKernel a p y =
      ∑ s : Fin M, ENNReal.ofReal (p s).toReal • Measure.dirac (orthHyperplaneProj (a s) y) := by
  rw [unitNormalRKKernel_def, weightedDiracKernel_apply]

/-- `FedKaczmarz.unitNormalRKKernel` is a Markov kernel. -/
instance isMarkovKernel_unitNormalRKKernel {M n : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin n))
    (p : PMF (Fin M)) :
    IsMarkovKernel (unitNormalRKKernel a p) := by
  refine isMarkovKernel_weightedDiracKernel (fun _ ↦ ENNReal.toReal_nonneg) ?_ _ _
  have htsum : ∑ s : Fin M, p s = 1 := by
    have h := PMF.tsum_coe p
    rwa [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun s _ ↦ PMF.apply_ne_top p s), htsum, ENNReal.toReal_one]

/-- Integrability under `FedKaczmarz.unitNormalRKKernel`. -/
theorem integrable_unitNormalRKKernel {M n : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin n))
    (p : PMF (Fin M)) {F : Type*} [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin n) → F)
    (y : EuclideanSpace ℝ (Fin n)) :
    Integrable f (unitNormalRKKernel a p y) := by
  rw [unitNormalRKKernel_def]
  exact integrable_weightedDiracKernel _ _ f y

/-- One-step expectation formula under `FedKaczmarz.unitNormalRKKernel`. -/
theorem integral_unitNormalRKKernel {M n : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin n))
    (p : PMF (Fin M)) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : EuclideanSpace ℝ (Fin n) → F) (y : EuclideanSpace ℝ (Fin n)) :
    ∫ z, f z ∂(unitNormalRKKernel a p y) =
      ∑ s : Fin M, (p s).toReal • f (orthHyperplaneProj (a s) y) := by
  rw [unitNormalRKKernel_def]
  exact integral_weightedDiracKernel (fun _ ↦ ENNReal.toReal_nonneg) _ _ f y

/-- Almost-everywhere property transfer across one step of `FedKaczmarz.unitNormalRKKernel`. -/
theorem ae_unitNormalRKKernel {M n : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin n))
    (p : PMF (Fin M)) {P : EuclideanSpace ℝ (Fin n) → Prop} (hP : MeasurableSet {z | P z})
    (y : EuclideanSpace ℝ (Fin n))
    (hPy : ∀ s : Fin M, s ∈ p.support → P (orthHyperplaneProj (a s) y)) :
    ∀ᵐ z ∂(unitNormalRKKernel a p y), P z := by
  rw [unitNormalRKKernel_def]
  exact ae_weightedDiracKernel _ _ hP y fun s hs ↦
    hPy s ((PMF.mem_support_iff p s).mpr fun h0 ↦ hs.ne' (by simp [h0]))

/-- Spectral variational convergence of classical randomized Kaczmarz: for any overdetermined
family of unit normals `{a_s}` (`⋂ s, a_s⊥ = {0}`) and any full-support sampling scheme
`p ∈ probMeasuresWithSupport Finset.univ`, the variational spectral maximum
`α = max_{y ∈ S^{n-1}} yᵀ (∑_s p(s) (I - a_s a_sᵀ)) y` agrees with
`max_{y ∈ S^{n-1}} ∑_s p(s) ‖(I - a_s a_sᵀ) y‖^2`, satisfies `0 ≤ α < 1`, and yields
`E[‖Y_k‖^2 | Y_0 = y₀] ≤ α^k ‖y₀‖^2` for all initial vectors `y₀` and steps `k`. -/
theorem classicalRK_converges_of_probMeasuresWithSupport {M n : ℕ} [NeZero n]
    {a : Fin M → EuclideanSpace ℝ (Fin n)} (ha_norm : ∀ s : Fin M, ‖a s‖ = 1)
    (hover : ∀ y : EuclideanSpace ℝ (Fin n), (∀ s : Fin M, ⟪a s, y⟫_ℝ = 0) → y = 0)
    {p : PMF (Fin M)} (hp : p ∈ probMeasuresWithSupport Finset.univ) :
    let α : ℝ := sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦
      ⟪y, ∑ s : Fin M, (p s).toReal • orthHyperplaneProj (a s) y⟫_ℝ) '' {y | ‖y‖ = 1})
    0 ≤ α ∧ α < 1 ∧
      α = sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ s : Fin M, (p s).toReal * ‖orthHyperplaneProj (a s) y‖ ^ 2) '' {y | ‖y‖ = 1}) ∧
      ∀ (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
        Integrable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ ‖w k‖ ^ 2)
            (TauCeti.Probability.markovChainLaw (Measure.dirac y₀) (unitNormalRKKernel a p)) ∧
          ∫ w : ℕ → EuclideanSpace ℝ (Fin n), ‖w k‖ ^ 2
              ∂(TauCeti.Probability.markovChainLaw (Measure.dirac y₀) (unitNormalRKKernel a p)) ≤
            α ^ k * ‖y₀‖ ^ 2 := by
  dsimp only
  let qfun : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ∑ s : Fin M, (p s).toReal * ‖orthHyperplaneProj (a s) y‖ ^ 2
  have hqeq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      ⟪y, ∑ s : Fin M, (p s).toReal • orthHyperplaneProj (a s) y⟫_ℝ) = qfun :=
    funext (inner_sum_orthHyperplaneProj_eq_sum_norm_sq ha_norm p)
  have hsph_comp : IsCompact {y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1} := isCompact_unitSphere n
  have hsph_ne : ({y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1}).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hcont : Continuous qfun := by
    refine continuous_finsetSum Finset.univ fun s _ ↦ Continuous.mul continuous_const ?_
    refine Continuous.pow (Continuous.norm ?_) 2
    have hane : a s ≠ 0 := fun h0 ↦ by have h := ha_norm s; rw [h0, norm_zero] at h; norm_num at h
    exact continuousOn_orthHyperplaneProj.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ hane
  obtain ⟨y_max, hy_max_mem, hy_max_isMax⟩ :=
    hsph_comp.exists_isMaxOn hsph_ne hcont.continuousOn
  have hα_eq : sSup (qfun '' {y | ‖y‖ = 1}) = qfun y_max :=
    le_antisymm
      (csSup_le (hsph_ne.image qfun) (by rintro _ ⟨y, hy, rfl⟩; exact hy_max_isMax hy))
      (le_csSup ((hsph_comp.image hcont).bddAbove) ⟨y_max, hy_max_mem, rfl⟩)
  have hα_nonneg : 0 ≤ qfun y_max :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum_one : ∑ s : Fin M, (p s).toReal = 1 := by
    have htsum : ∑ s : Fin M, p s = 1 := by
      have h := PMF.tsum_coe p
      rwa [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top p _), htsum, ENNReal.toReal_one]
  have hα_lt_one : qfun y_max < 1 := by
    have hy_ne : y_max ≠ 0 := fun h0 ↦ by
      have hm : ‖y_max‖ = 1 := hy_max_mem
      rw [h0, norm_zero] at hm
      norm_num at hm
    have hnot : ¬ (∀ s : Fin M, ⟪a s, y_max⟫_ℝ = 0) := fun hall ↦ hy_ne (hover y_max hall)
    push Not at hnot
    obtain ⟨s₀, hs₀⟩ := hnot
    have hp₀ : 0 < (p s₀).toReal :=
      apply_pos_of_mem_probMeasuresWithSupport hp (Finset.mem_univ s₀)
    have hdrop₀ : ‖orthHyperplaneProj (a s₀) y_max‖ ^ 2 < 1 := by
      rw [norm_sq_orthHyperplaneProj, ha_norm s₀, one_pow, div_one,
        show ‖y_max‖ = 1 from hy_max_mem, one_pow]
      have hpos : 0 < ⟪a s₀, y_max⟫_ℝ ^ 2 := sq_pos_of_ne_zero hs₀
      linarith
    calc qfun y_max = ∑ s : Fin M, (p s).toReal * ‖orthHyperplaneProj (a s) y_max‖ ^ 2 := rfl
      _ < ∑ s : Fin M, (p s).toReal * 1 := by
          refine Finset.sum_lt_sum (fun s _ ↦ mul_le_mul_of_nonneg_left
            ((norm_sq_orthHyperplaneProj_le _ _).trans_eq
              (by rw [show ‖y_max‖ = 1 from hy_max_mem, one_pow]))
            ENNReal.toReal_nonneg) ⟨s₀, Finset.mem_univ s₀, mul_lt_mul_of_pos_left hdrop₀ hp₀⟩
      _ = 1 := by simpa using hsum_one
  refine ⟨?_, ?_, ?_, fun y₀ k ↦ ?_⟩
  · rw [hqeq, hα_eq]; exact hα_nonneg
  · rw [hqeq, hα_eq]; exact hα_lt_one
  · rw [hqeq]
  · have hq_hom : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin n)), qfun (c • y) = c ^ 2 * qfun y := by
      intro c y
      simp only [qfun, orthHyperplaneProj_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h_step_bound : ∀ y : EuclideanSpace ℝ (Fin n),
        ∫ z, ‖z‖ ^ 2 ∂(unitNormalRKKernel a p y) ≤ qfun y_max * ‖y‖ ^ 2 := by
      intro y
      rw [unitNormalRKKernel_def,
        integral_weightedDiracKernel (fun _ ↦ ENNReal.toReal_nonneg) _ _ (fun z ↦ ‖z‖ ^ 2) y]
      have hq_y : ∑ s : Fin M, (p s).toReal • ‖orthHyperplaneProj (a s) y‖ ^ 2 = qfun y := by
        simp only [smul_eq_mul, qfun]
      rw [hq_y]
      by_cases hy0 : y = 0
      · subst hy0
        simp [qfun, orthHyperplaneProj_def]
      · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let u := ‖y‖⁻¹ • y
        have hu_mem : u ∈ {z : EuclideanSpace ℝ (Fin n) | ‖z‖ = 1} := by
          simp [u, norm_smul, inv_mul_cancel₀ hny.ne']
        have hdecomp : y = ‖y‖ • u := by
          simp [u, smul_smul, mul_inv_cancel₀ hny.ne']
        have hle_u : qfun u ≤ qfun y_max := hy_max_isMax hu_mem
        calc qfun y = qfun (‖y‖ • u) := by rw [← hdecomp]
          _ = ‖y‖ ^ 2 * qfun u := hq_hom ‖y‖ u
          _ ≤ ‖y‖ ^ 2 * qfun y_max := mul_le_mul_of_nonneg_left hle_u (sq_nonneg _)
          _ = qfun y_max * ‖y‖ ^ 2 := mul_comm _ _
    have h_ae_le : ∀ y : EuclideanSpace ℝ (Fin n),
        ∀ᵐ z ∂(unitNormalRKKernel a p y), ‖z‖ ≤ 1 * ‖y‖ := by
      intro y
      rw [unitNormalRKKernel_def]
      refine ae_weightedDiracKernel _ _
        (isClosed_le continuous_norm continuous_const).measurableSet y fun s _ ↦ ?_
      rw [one_mul]
      exact norm_orthHyperplaneProj_le (a s) y
    rw [hqeq, hα_eq]
    exact markovChainLaw_integral_norm_sq_le_pow (unitNormalRKKernel a p) zero_le_one h_ae_le
      hα_nonneg h_step_bound y₀ k

end ClassicalRKCorollary

/-! ### 4. Singleton decomposition and subspace covering (`\label{maincor2}`, `\label{mainlem1}`) -/

section SingletonAndCovering

/-- Intersection domain `D'_{S, ε} = ⋂ s ∈ S, D_{{s}, ε}` of singleton decay domains. -/
def decayDomainIntersect {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  ⋂ s ∈ S, decayDomain C {s} ε

/-- Definitional expansion of `FedKaczmarz.decayDomainIntersect`. -/
theorem decayDomainIntersect_def {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M)) (ε : ℝ) :
    decayDomainIntersect C S ε = ⋂ s ∈ S, decayDomain C {s} ε := by rfl

/-- Membership criterion for `FedKaczmarz.decayDomainIntersect`. -/
@[simp, grind =]
theorem mem_decayDomainIntersect_iff {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {S : Finset (Fin M)} {ε : ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    p ∈ decayDomainIntersect C S ε ↔ ∀ s ∈ S, p ∈ decayDomain C {s} ε := by
  simp [decayDomainIntersect]

/-- Active-client filtered domain `E_{S, s, ε} = {(x, y) ∈ D_{{s}, ε} | ∀ s' ∈ S, x ∉ C s'}`. -/
def exceptActiveDecayDomain {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Finset (Fin M)) (s : Fin M) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p ∈ decayDomain C {s} ε | ∀ s' ∈ S, p.1 ∉ C s'}

/-- Definitional expansion of `FedKaczmarz.exceptActiveDecayDomain`. -/
theorem exceptActiveDecayDomain_def {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin M)) (s : Fin M)
    (ε : ℝ) :
    exceptActiveDecayDomain C S s ε = {p ∈ decayDomain C {s} ε | ∀ s' ∈ S, p.1 ∉ C s'} := by rfl

/-- Membership criterion for `FedKaczmarz.exceptActiveDecayDomain`. -/
@[simp, grind =]
theorem mem_exceptActiveDecayDomain_iff {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {S : Finset (Fin M)} {s : Fin M}
    {ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)} :
    (x, y) ∈ exceptActiveDecayDomain C S s ε ↔
      (x, y) ∈ decayDomain C {s} ε ∧ ∀ s' ∈ S, x ∉ C s' := by rfl

/-- Singleton uniform decay bound `α'({s}, ε) ∈ [0, 1)` obtained from `decayBound` on `{s}`
under uniform sampling. -/
def singletonDecayRate {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (s : Fin M) {ε : ℝ} (hε : 0 < ε) : ℝ :=
  decayBound C {s} (uniformFinsetPMF_mem_probMeasuresWithSupport {s} (Finset.singleton_nonempty s))
    hε

/-- `singletonDecayRate C s hε ∈ [0, 1)` bounds `fedRKAvg C {s} u_{{s}} x y` on
`decayDomain C {s} ε`. -/
theorem singletonDecayRate_spec {M n : ℕ} (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (s : Fin M) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ singletonDecayRate C s hε ∧ singletonDecayRate C s hε < 1 ∧
      ∀ x y : EuclideanSpace ℝ (Fin n), (x, y) ∈ decayDomain C {s} ε →
        ‖orthHyperplaneProj (subspaceResidual (C s) x) y‖ ^ 2 ≤ singletonDecayRate C s hε := by
  have hspec := decayBound_spec C {s}
    (uniformFinsetPMF_mem_probMeasuresWithSupport {s} (Finset.singleton_nonempty s)) hε
  refine ⟨hspec.1, hspec.2.1, fun x y hxy ↦ ?_⟩
  have hle := hspec.2.2.1 x y hxy
  rw [fedRKAvg_def, Finset.sum_singleton,
    uniformFinsetPMF_toReal_of_mem (Finset.singleton_nonempty s) (Finset.mem_singleton_self s),
    Finset.card_singleton, Nat.cast_one, inv_one, one_mul] at hle
  exact hle

/-- Uniform strict decay bound for uniform subset sampling `u_S` on the intersection domain
`D'_{S, ε} = ⋂ s ∈ S, D_{{s}, ε}` for nonempty `S` and `ε > 0`. -/
theorem fedRKAvg_uniform_decayDomainIntersect_lt_one {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) {S : Finset (Fin M)}
    (hS : S.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ α' : ℝ, 0 ≤ α' ∧ α' < 1 ∧ ∀ x y : EuclideanSpace ℝ (Fin n),
      (x, y) ∈ decayDomainIntersect C S ε →
      fedRKAvg C S (uniformFinsetPMF S hS) x y ≤ α' := by
  obtain ⟨s₀, hs₀, hs₀_max⟩ :=
    Finset.exists_max_image S (fun s ↦ singletonDecayRate C s hε) hS
  refine ⟨singletonDecayRate C s₀ hε, (singletonDecayRate_spec C s₀ hε).1,
    (singletonDecayRate_spec C s₀ hε).2.1, fun x y hxy ↦ ?_⟩
  have hmem := mem_decayDomainIntersect_iff.mp hxy
  have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  rw [fedRKAvg_def]
  calc ∑ s ∈ S, (uniformFinsetPMF S hS s).toReal *
          ‖orthHyperplaneProj (subspaceResidual (C s) x) y‖ ^ 2
      = ∑ s ∈ S, (S.card : ℝ)⁻¹ * ‖orthHyperplaneProj (subspaceResidual (C s) x) y‖ ^ 2 := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [uniformFinsetPMF_toReal_of_mem hS hs]
    _ ≤ ∑ _s ∈ S, (S.card : ℝ)⁻¹ * singletonDecayRate C s₀ hε := by
        refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hSc.le)
        exact ((singletonDecayRate_spec C s hε).2.2 x y (hmem s hs)).trans (hs₀_max s hs)
    _ = singletonDecayRate C s₀ hε := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hSc.ne', one_mul]

/-- Uniform strict decay bound on the active-client filtered domain `E_{S, s, ε}` for `s ∈ S`
and `ε > 0`: `fedRKAvg C S u_S x y ≤ (|S| - 1)/|S| + α'({s}, ε)/|S| < 1`. -/
theorem fedRKAvg_uniform_exceptActiveDecayDomain_lt_one {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) {S : Finset (Fin M)}
    {s : Fin M} (hs : s ∈ S) {ε : ℝ} (hε : 0 < ε) :
    have hS : S.Nonempty := ⟨s, hs⟩
    let γ : ℝ := ((S.card : ℝ) - 1) / (S.card : ℝ) +
      singletonDecayRate C s hε / (S.card : ℝ)
    γ < 1 ∧ ∀ x y : EuclideanSpace ℝ (Fin n),
      (x, y) ∈ exceptActiveDecayDomain C S s ε →
      fedRKAvg C S (uniformFinsetPMF S hS) x y ≤ γ := by
  have hS : S.Nonempty := ⟨s, hs⟩
  have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hspec := singletonDecayRate_spec C s hε
  dsimp only
  refine ⟨?_, fun x y hxy ↦ ?_⟩
  · have hsum_one : ((S.card : ℝ) - 1) / (S.card : ℝ) + 1 / (S.card : ℝ) = 1 := by
      field_simp [hSc.ne']
      ring
    have hlt : singletonDecayRate C s hε / (S.card : ℝ) < 1 / (S.card : ℝ) :=
      div_lt_div_of_pos_right hspec.2.1 hSc
    linarith
  · obtain ⟨hDs, _⟩ := mem_exceptActiveDecayDomain_iff.mp hxy
    have hy_norm : ‖y‖ = 1 := (mem_decayDomain_iff.mp hDs).2.1
    rw [fedRKAvg_def, ← Finset.add_sum_erase S _ hs]
    have h_s : (uniformFinsetPMF S hS s).toReal *
        ‖orthHyperplaneProj (subspaceResidual (C s) x) y‖ ^ 2 ≤
        singletonDecayRate C s hε / (S.card : ℝ) := by
      rw [uniformFinsetPMF_toReal_of_mem hS hs, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hspec.2.2 x y hDs) hSc.le
    have h_rest : ∑ s' ∈ S.erase s, (uniformFinsetPMF S hS s').toReal *
        ‖orthHyperplaneProj (subspaceResidual (C s') x) y‖ ^ 2 ≤
        ((S.card : ℝ) - 1) / (S.card : ℝ) := by
      calc ∑ s' ∈ S.erase s, (uniformFinsetPMF S hS s').toReal *
              ‖orthHyperplaneProj (subspaceResidual (C s') x) y‖ ^ 2
          ≤ ∑ s' ∈ S.erase s, (S.card : ℝ)⁻¹ * 1 := by
            refine Finset.sum_le_sum fun s' hs' ↦ ?_
            rw [uniformFinsetPMF_toReal_of_mem hS (Finset.mem_of_mem_erase hs')]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hSc.le)
            simpa [hy_norm] using norm_sq_orthHyperplaneProj_le (subspaceResidual (C s') x) y
        _ = ((S.card : ℝ) - 1) / (S.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hs,
              Nat.cast_pred (Finset.card_pos.mpr hS), mul_one, ← div_eq_mul_inv]
    linarith

/-- Open spherical `ε`-neighborhood of `C ∩ S^{n-1}` inside `S^{n-1}`:
`{x ∈ S^{n-1} | ∃ z ∈ C ∩ S^{n-1}, dist x z < ε}`. -/
def unitSphereSubspaceNbhd {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ ∃ z ∈ C, ‖z‖ = 1 ∧ dist x z < ε}

/-- Definitional expansion of `FedKaczmarz.unitSphereSubspaceNbhd`. -/
theorem unitSphereSubspaceNbhd_def {n : ℕ} (C : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    unitSphereSubspaceNbhd C ε = {x | ‖x‖ = 1 ∧ ∃ z ∈ C, ‖z‖ = 1 ∧ dist x z < ε} := by rfl

/-- Membership criterion for `FedKaczmarz.unitSphereSubspaceNbhd`. -/
@[simp, grind =]
theorem mem_unitSphereSubspaceNbhd_iff {n : ℕ} {C : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitSphereSubspaceNbhd C ε ↔ ‖x‖ = 1 ∧ ∃ z ∈ C, ‖z‖ = 1 ∧ dist x z < ε := by rfl

/-- Complement `K_{s, ε} = S^{n-1} \ unitSphereSubspaceNbhd (C s) ε` avoiding the spherical
`ε`-neighborhood of `C s ∩ S^{n-1}`. -/
def avoidingSubspaceSphereSet {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin M) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1} \ unitSphereSubspaceNbhd (C s) ε

/-- Definitional expansion of `FedKaczmarz.avoidingSubspaceSphereSet`. -/
theorem avoidingSubspaceSphereSet_def {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin M) (ε : ℝ) :
    avoidingSubspaceSphereSet C s ε = {x | ‖x‖ = 1} \ unitSphereSubspaceNbhd (C s) ε := by rfl

/-- Membership criterion for `FedKaczmarz.avoidingSubspaceSphereSet`. -/
@[simp, grind =]
theorem mem_avoidingSubspaceSphereSet_iff {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin M} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ avoidingSubspaceSphereSet C s ε ↔ ‖x‖ = 1 ∧ ∀ z ∈ C s, ‖z‖ = 1 → ε ≤ dist x z := by
  simp only [avoidingSubspaceSphereSet, Set.mem_sdiff, Set.mem_ofPred_eq,
    mem_unitSphereSubspaceNbhd_iff, not_and, not_exists, not_lt]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun _ ↦ h⟩⟩

/-- For a singleton `{s}`, `badSubspaceNbhd C {s} ε` equals `unitSphereSubspaceNbhd (C s) ε`. -/
theorem badSubspaceNbhd_singleton {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin M) (ε : ℝ) :
    badSubspaceNbhd C {s} ε = unitSphereSubspaceNbhd (C s) ε := by
  ext x
  simp only [mem_badSubspaceNbhd_iff, badSphereSet_singleton, Set.mem_ofPred_eq,
    mem_unitSphereSubspaceNbhd_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨z, ⟨hzn, hzC⟩, hdist⟩ ↦ ⟨z, hzC, hzn, hdist⟩,
     fun ⟨z, hzC, hzn, hdist⟩ ↦ ⟨z, ⟨hzn, hzC⟩, hdist⟩⟩

/-- For `{s}`, `goodSphereSet C {s} ε` equals `avoidingSubspaceSphereSet C s ε` (`K_{s, ε}`). -/
theorem goodSphereSet_singleton_eq {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin M) (ε : ℝ) :
    goodSphereSet C {s} ε = avoidingSubspaceSphereSet C s ε := by
  rw [goodSphereSet_def, badSubspaceNbhd_singleton, avoidingSubspaceSphereSet_def]

/-- Every point `x ∈ K_{s, ε}` with `0 < ε` lies outside `C s`. -/
theorem notMem_subspace_of_mem_avoidingSubspaceSphereSet {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin M} {ε : ℝ}
    (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ avoidingSubspaceSphereSet C s ε) :
    x ∉ C s := by
  rw [← goodSphereSet_singleton_eq] at hx
  exact notMem_subspace_of_mem_goodSphereSet hε hx (Finset.mem_singleton_self s)

/-- Sphere-covering compactness lemma: if `⨅ s : Fin M, C s = ⊥`, then for some `ε > 0`, no
point of `S^{n-1}` lies within distance `< ε` of every `C s ∩ S^{n-1}`. -/
theorem exists_pos_iInter_unitSphereSubspaceNbhd_eq_empty {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hC : (⨅ s : Fin M, C s) = ⊥) :
    ∃ ε > 0, {x : EuclideanSpace ℝ (Fin n) |
      ‖x‖ = 1 ∧ ∀ s : Fin M, x ∈ unitSphereSubspaceNbhd (C s) ε} = ∅ := by
  by_cases hne : ({x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1}).Nonempty
  · have hloc : ∀ x ∈ ({y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1} :
        Set (EuclideanSpace ℝ (Fin n))),
        ∃ s : Fin M, ∃ r > 0, ∀ y, dist y x < r → y ∉ unitSphereSubspaceNbhd (C s) r := by
      intro x hx
      have hx_ne : x ≠ 0 := fun h0 ↦ by
        have h1 : ‖x‖ = 1 := hx
        rw [h0, norm_zero] at h1
        norm_num at h1
      have hx_not_inf : x ∉ ⨅ s : Fin M, C s := by rw [hC]; exact hx_ne
      rw [Submodule.mem_iInf] at hx_not_inf
      push Not at hx_not_inf
      obtain ⟨s, hs⟩ := hx_not_inf
      let Ks : Set (EuclideanSpace ℝ (Fin n)) := (C s : Set _) ∩ {z | ‖z‖ = 1}
      have hKs_closed : IsClosed Ks :=
        (C s).isClosed_of_finiteDimensional.inter (isClosed_eq continuous_norm continuous_const)
      have hx_not_Ks : x ∉ Ks := fun hmem ↦ hs hmem.1
      obtain ⟨r, hr_pos, hr_disj⟩ := Metric.isOpen_iff.mp hKs_closed.isOpen_compl x hx_not_Ks
      refine ⟨s, r / 2, half_pos hr_pos, fun y hyx hy_nbhd ↦ ?_⟩
      obtain ⟨-, z, hzC, hz_norm, hyz⟩ := mem_unitSphereSubspaceNbhd_iff.mp hy_nbhd
      have hxz : dist z x < r := by
        calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ = dist y z + dist y x := by rw [dist_comm z y]
          _ < r / 2 + r / 2 := add_lt_add hyz hyx
          _ = r := add_halves r
      exact hr_disj hxz ⟨hzC, hz_norm⟩
    choose s_of r_of hr_pos hr_avoid using fun x (hx : x ∈ ({y : EuclideanSpace ℝ (Fin n) |
      ‖y‖ = 1} : Set (EuclideanSpace ℝ (Fin n)))) ↦ hloc x hx
    have hcomp : IsCompact ({y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1} :
        Set (EuclideanSpace ℝ (Fin n))) := isCompact_unitSphere n
    have hcover : {y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1} ⊆
        ⋃ x : ↥({y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1}),
          Metric.ball x.1 (r_of x.1 x.2) := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
    obtain ⟨t, ht_cover⟩ := hcomp.elim_finite_subcover
      (fun x : ↥({y : EuclideanSpace ℝ (Fin n) | ‖y‖ = 1}) ↦ Metric.ball x.1 (r_of x.1 x.2))
      (fun _ ↦ Metric.isOpen_ball) hcover
    have ht_ne : t.Nonempty := by
      obtain ⟨y₀, hy₀⟩ := hne
      have hy_cov := ht_cover hy₀
      rw [Set.mem_iUnion₂] at hy_cov
      obtain ⟨x, hx_t, _⟩ := hy_cov
      exact ⟨x, hx_t⟩
    obtain ⟨x_min, hx_min_t, hx_min⟩ :=
      Finset.exists_min_image t (fun x ↦ r_of x.1 x.2) ht_ne
    let ε := r_of x_min.1 x_min.2
    have hε_pos : 0 < ε := hr_pos x_min.1 x_min.2
    refine ⟨ε, hε_pos, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy hall
    have hy_cov := ht_cover hy
    rw [Set.mem_iUnion₂] at hy_cov
    obtain ⟨x, hx_t, hy_ball⟩ := hy_cov
    have hr_le : ε ≤ r_of x.1 x.2 := hx_min x hx_t
    have hy_nbhd : y ∈ unitSphereSubspaceNbhd (C (s_of x.1 x.2)) (r_of x.1 x.2) := by
      obtain ⟨-, z, hzC, hzn, hyz⟩ := mem_unitSphereSubspaceNbhd_iff.mp (hall (s_of x.1 x.2))
      exact ⟨hy, z, hzC, hzn, hyz.trans_le hr_le⟩
    exact hr_avoid x.1 x.2 y (Metric.mem_ball.mp hy_ball) hy_nbhd
  · refine ⟨1, zero_lt_one, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx _
    exact hne ⟨x, hx⟩

/-- When `[NeZero M]` and `⨅ s : Fin M, C s = ⊥`, there exists `ε > 0` with
`⋂ s : Fin M, unitSphereSubspaceNbhd (C s) ε = ∅`. -/
theorem exists_pos_iInter_unitSphereSubspaceNbhd_eq_empty_neZero {M n : ℕ} [NeZero M]
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hC : (⨅ s : Fin M, C s) = ⊥) :
    ∃ ε > 0, (⋂ s : Fin M, unitSphereSubspaceNbhd (C s) ε) = ∅ := by
  obtain ⟨ε, hε, heq⟩ := exists_pos_iInter_unitSphereSubspaceNbhd_eq_empty C hC
  refine ⟨ε, hε, ?_⟩
  ext x
  simp only [Set.mem_iInter, mem_unitSphereSubspaceNbhd_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  have hmem : x ∈ {y : EuclideanSpace ℝ (Fin n) |
      ‖y‖ = 1 ∧ ∀ s : Fin M, y ∈ unitSphereSubspaceNbhd (C s) ε} :=
    ⟨(h 0).1, h⟩
  rw [heq] at hmem
  exact hmem

end SingletonAndCovering

end Papers.arxiv_2505_09061.FedKaczmarz

end
