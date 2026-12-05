module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Lan Dinh, G. S. Matthijs Jansen, D.
   Russell Luke, "Cyclic Relaxed Douglas-Rachford Splitting for Inconsistent Nonconvex
   Feasibility", arXiv:2502.12285 (v1), https://arxiv.org/abs/2502.12285, DOI:
   https://doi.org/10.1007/s10957-026-02996-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12285.GaugeConvergence
public import Papers.arxiv_2502_12285.Regularity

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Quantitative Convergence, Convex Global Convergence, and Shadow Gaps of Cyclic Relaxed DR

Standing super-regularity assumptions along a finite cycle of nonempty closed subsets, quantitative
pointwise almost $\alpha$-firm nonexpansiveness of two-set and cyclic relaxed Douglas--Rachford
operators (together with a compiled disproof when $\varepsilon_{U_j} \ge 1$), local gauge and
R-linear convergence of cyclic relaxed Douglas--Rachford iterations, unconditional global
convergence in the closed convex case whenever fixed points exist (including inconsistent
feasibility), and shadow-gap convergence and inconsistency certification
(`main.tex`, Section 4, lines 1277--1852).

## Main declarations

- **Standing super-regularity assumptions**: `superRegRelSet`, `superRegRelSet_eq_preimage_inter`,
  `superRegRelSet_univ`, `HasCyclicSuperRegBase`, `HasCyclicSuperRegFull`,
  `image_cyclicRelaxedDROp_superRegRelSet_subset`, `image_cyclicRelaxedDROp_domain_subset`.
- **Violation formulas, almost $\alpha$-fne regularity, and erratum disproof**:
  `twoSetDRViolation`, `cyclicDRViolation`, `relaxedDROp_isPointwiseAlmostAlphaFNEWith`,
  `cyclicRelaxedDROp_isPointwiseAlmostAlphaFNEWith`, `not_relaxedDROp_almostAlphaFNE_at_eps_two`.
- **Local convergence of cyclic relaxed Douglas--Rachford**:
  `cyclicRelaxedDROp_infDist_le_thetaGauge`, `cyclicRelaxedDROp_tendsto_of_sublinearTheta`,
  `cyclicRelaxedDROp_tendsto_of_summableTheta`, `cyclicRelaxedDROp_rLinear_convergence`.
- **Convex-case global convergence**: `hasCyclicSuperRegFull_univ_of_convex`,
  `cyclicRelaxedDROp_convex_singleValued_and_alphaFNE`, `cyclicRelaxedDROp_tendsto_of_convex`.
- **Shadow chains and gap convergence**: `shadowCycleGap`, `IsShadowChain`,
  `exists_isShadowChain_of_isClosed`, `nonempty_iInter_of_shadowCycleGap_eq_zero`,
  `exists_isShadowChain_and_tendsto_shadowCycleGap`,
  `shadowCycleGap_limit_pos_of_iInter_eq_empty`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2502.12285v1`, Section 4):
- Assumption `\label{a:1}` (`\label{a:1,a}`--`\label{a:1,d}`, lines 1280--1292): `superRegRelSet`,
  `superRegRelSet_eq_preimage_inter`, `HasCyclicSuperRegBase`, `HasCyclicSuperRegFull`,
  `image_cyclicRelaxedDROp_superRegRelSet_subset`, `image_cyclicRelaxedDROp_domain_subset`.
- Proposition `\label{lem:Tfirmly.nonep}` and `\eqref{eq:violation.composite}` (lines 1297--1387):
  `twoSetDRViolation`, `cyclicDRViolation`, `relaxedDROp_isPointwiseAlmostAlphaFNEWith`,
  `cyclicRelaxedDROp_isPointwiseAlmostAlphaFNEWith`, `not_relaxedDROp_almostAlphaFNE_at_eps_two`.
- Theorem `\label{theo:convergence.CDRl}` (`\label{theo:convergence.CDRl ii}`, `\eqref{e:msr
  drl}`, `\eqref{eq:CDRl.rate}`,
  lines 1592--1690): `cyclicRelaxedDROp_infDist_le_thetaGauge`,
  `cyclicRelaxedDROp_tendsto_of_sublinearTheta`, `cyclicRelaxedDROp_tendsto_of_summableTheta`,
  `cyclicRelaxedDROp_rLinear_convergence`.
- Convex-case remark (lines 1706--1717): `hasCyclicSuperRegFull_univ_of_convex`,
  `cyclicRelaxedDROp_convex_singleValued_and_alphaFNE`, `cyclicRelaxedDROp_tendsto_of_convex`.
- Corollary `\label{coro:conergence.gap}`, `\eqref{eq:sum.gap}`, and Remark
  `\label{rm:use.of.gap}` (lines 1722--1851): `shadowCycleGap`, `IsShadowChain`,
  `exists_isShadowChain_of_isClosed`, `nonempty_iInter_of_shadowCycleGap_eq_zero`,
  `exists_isShadowChain_and_tendsto_shadowCycleGap`,
  `shadowCycleGap_limit_pos_of_iInter_eq_empty`.

## Formalization Notes

1. **Missing $\varepsilon_{U_j} \in [0, 1)$ bound in Proposition `\label{lem:Tfirmly.nonep}`
   (lines 1297--1321)**: Assumption `\label{a:1}` does not restrict $\varepsilon_{U_j} < 1$,
   whereas the proof invokes Lemma `\label{lem:nonexp.refector.projector}`(ii), which requires
   $\varepsilon_{U_j} \in [0, 1)$. For $\varepsilon_{U_j} = 2 \ge 1$, Cauchy--Schwarz makes every
   subset $2$-super-regular on $\mathbb{E}$, including disconnected sets with multi-valued
   projectors; disproved in `not_relaxedDROp_almostAlphaFNE_at_eps_two` and repaired by requiring
   `∀ j, εU j ∈ Set.Ico (0 : ℝ) 1`.
2. **Closedness of $\mathrm{Fix}\,T \cap \Lambda_1$ in Theorem `\label{theo:convergence.CDRl}`
   (lines 1592--1645)**: Inherited from Proposition `\label{t:metric.subreg.convergence}`
   (`GaugeConvergence.lean`), convergence to $\bar x \in \mathrm{Fix}\,T \cap \Lambda_1$ requires
   `IsClosed (fixSet T ∩ Λ₁)`.
-/

@[expose] public section

open Asymptotics Bornology Filter Metric Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2502_12285

/-! ### Standing cyclic super-regularity assumptions -/

section StandingAssumptions
/-- Super-regularity relative anchor set $\Lambda = P_A^{-1}(A \cap U) \cap U =
\{z \in U \mid P_A(z) \cap (A \cap U) \neq \emptyset\}$. -/
def superRegRelSet {X : Type*} [PseudoMetricSpace X] (A U : Set X) : Set X :=
  {z ∈ U | (NormedSpace.metricProjSet A z ∩ (A ∩ U)).Nonempty}
theorem superRegRelSet_def {X : Type*} [PseudoMetricSpace X] (A U : Set X) :
    superRegRelSet A U = {z ∈ U | (NormedSpace.metricProjSet A z ∩ (A ∩ U)).Nonempty} := rfl
@[simp, grind =]
theorem mem_superRegRelSet_iff {X : Type*} [PseudoMetricSpace X] {A U : Set X} {z : X} :
    z ∈ superRegRelSet A U ↔ z ∈ U ∧ (NormedSpace.metricProjSet A z ∩ (A ∩ U)).Nonempty := Iff.rfl
theorem superRegRelSet_subset {X : Type*} [PseudoMetricSpace X] (A U : Set X) :
    superRegRelSet A U ⊆ U := fun _ hz ↦ hz.1
/-- Agreement of `superRegRelSet A U` with `SetValuedMap.preimage (metricProjSet A) (A ∩ U) ∩ U`. -/
theorem superRegRelSet_eq_preimage_inter {X : Type*} [PseudoMetricSpace X] (A U : Set X) :
    superRegRelSet A U = SetValuedMap.preimage (NormedSpace.metricProjSet A) (A ∩ U) ∩ U := by
  ext z; rw [mem_superRegRelSet_iff, mem_inter_iff, SetValuedMap.mem_preimage_iff, and_comm]
theorem mem_superRegRelSet_of_mem {X : Type*} [PseudoMetricSpace X] {A U : Set X} {x : X}
    (hxA : x ∈ A) (hxU : x ∈ U) : x ∈ superRegRelSet A U :=
  ⟨hxU, ⟨x, NormedSpace.self_mem_metricProjSet hxA, hxA, hxU⟩⟩
/-- In a proper pseudo-metric space, `superRegRelSet A Set.univ = Set.univ` for every nonempty
closed subset `A`. -/
theorem superRegRelSet_univ {X : Type*} [PseudoMetricSpace X] [ProperSpace X] {A : Set X}
    (hne : A.Nonempty) (hcl : IsClosed A) : superRegRelSet A univ = univ := by
  ext z; simp only [mem_superRegRelSet_iff, mem_univ, inter_univ, true_and, iff_true]
  obtain ⟨p, hp⟩ := metricProjSet_nonempty_of_isClosed hcl hne z
  exact ⟨p, hp, NormedSpace.metricProjSet_subset A z hp⟩

section InnerProductAssumptions
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Standing cyclic super-regularity base assumptions (a)--(c) on `m ≥ 2` nonempty closed sets
`A j` with open neighborhoods `U j`, reference points `xRef j ∈ A j`, constants `εU j`, and
reflector domain/anchor inclusions. -/
def HasCyclicSuperRegBase {m : ℕ} (hm : 2 ≤ m) (A U : Fin m → Set E)
    (xRef : Fin m → E) (εU : Fin m → ℝ) : Prop :=
  (∀ j, (A j).Nonempty) ∧ (∀ j, IsClosed (A j)) ∧ (∀ j, xRef j ∈ A j) ∧
    (∀ j, IsEpsSuperRegularOn (A j) (superRegRelSet (A j) (U j)) (U j) (xRef j) (εU j)) ∧
    ∀ j : Fin m,
      SetValuedMap.image (metricReflSet (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)))
        (U (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)) ⊆ U j ∧
      SetValuedMap.image (metricReflSet (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)))
        (superRegRelSet (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j))
          (U (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j))) ⊆
        superRegRelSet (A j) (U j)

theorem hasCyclicSuperRegBase_def {m : ℕ} (hm : 2 ≤ m) (A U : Fin m → Set E)
    (xRef : Fin m → E) (εU : Fin m → ℝ) :
    HasCyclicSuperRegBase hm A U xRef εU =
      ((∀ j, (A j).Nonempty) ∧ (∀ j, IsClosed (A j)) ∧ (∀ j, xRef j ∈ A j) ∧
        (∀ j, IsEpsSuperRegularOn (A j) (superRegRelSet (A j) (U j)) (U j) (xRef j) (εU j)) ∧
        ∀ j : Fin m,
          SetValuedMap.image
            (metricReflSet (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)))
            (U (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)) ⊆ U j ∧
          SetValuedMap.image
            (metricReflSet (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)))
            (superRegRelSet (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j))
              (U (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j))) ⊆
            superRegRelSet (A j) (U j)) := rfl
@[simp, grind =]
theorem hasCyclicSuperRegBase_iff {m : ℕ} {hm : 2 ≤ m} {A U : Fin m → Set E}
    {xRef : Fin m → E} {εU : Fin m → ℝ} :
    HasCyclicSuperRegBase hm A U xRef εU ↔
      (∀ j, (A j).Nonempty) ∧ (∀ j, IsClosed (A j)) ∧ (∀ j, xRef j ∈ A j) ∧
        (∀ j, IsEpsSuperRegularOn (A j) (superRegRelSet (A j) (U j)) (U j) (xRef j) (εU j)) ∧
        ∀ j : Fin m,
          SetValuedMap.image
            (metricReflSet (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)))
            (U (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)) ⊆ U j ∧
          SetValuedMap.image
            (metricReflSet (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)))
            (superRegRelSet (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j))
              (U (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j))) ⊆
            superRegRelSet (A j) (U j) := Iff.rfl

/-- Full standing cyclic super-regularity assumptions (a)--(d), adding two-set relaxed
Douglas--Rachford domain and anchor inclusions along the cycle. -/
def HasCyclicSuperRegFull {m : ℕ} (hm : 2 ≤ m) (A U : Fin m → Set E)
    (xRef : Fin m → E) (εU : Fin m → ℝ) (lam : ℝ) : Prop :=
  HasCyclicSuperRegBase hm A U xRef εU ∧
    ∀ j : Fin m,
      SetValuedMap.image
        (relaxedDROp (A j) (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)) lam)
        (superRegRelSet (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j))
          (U (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j))) ⊆
        superRegRelSet (A j) (U j) ∧
      SetValuedMap.image
        (relaxedDROp (A j) (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)) lam)
        (U (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)) ⊆ U j
theorem hasCyclicSuperRegFull_def {m : ℕ} (hm : 2 ≤ m) (A U : Fin m → Set E)
    (xRef : Fin m → E) (εU : Fin m → ℝ) (lam : ℝ) :
    HasCyclicSuperRegFull hm A U xRef εU lam =
      (HasCyclicSuperRegBase hm A U xRef εU ∧
        ∀ j : Fin m,
          SetValuedMap.image
            (relaxedDROp (A j) (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)) lam)
            (superRegRelSet (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j))
              (U (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j))) ⊆
            superRegRelSet (A j) (U j) ∧
          SetValuedMap.image
            (relaxedDROp (A j) (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)) lam)
            (U (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)) ⊆ U j) := rfl
@[simp, grind =]
theorem hasCyclicSuperRegFull_iff {m : ℕ} {hm : 2 ≤ m} {A U : Fin m → Set E}
    {xRef : Fin m → E} {εU : Fin m → ℝ} {lam : ℝ} :
    HasCyclicSuperRegFull hm A U xRef εU lam ↔
      HasCyclicSuperRegBase hm A U xRef εU ∧
        ∀ j : Fin m,
          SetValuedMap.image
            (relaxedDROp (A j) (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)) lam)
            (superRegRelSet (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j))
              (U (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j))) ⊆
            superRegRelSet (A j) (U j) ∧
          SetValuedMap.image
            (relaxedDROp (A j) (A (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)) lam)
            (U (cyclicNext (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) j)) ⊆ U j := Iff.rfl

private lemma image_chainComp_cyclic_subset {X : Type*} {m : ℕ} (hm₀ : 0 < m)
    {F : Fin m → X → Set X} {S : Fin m → Set X}
    (hF : ∀ j : Fin m, SetValuedMap.image (F j) (S (cyclicNext hm₀ j)) ⊆ S j) :
    SetValuedMap.image (chainComp m F) (S ⟨0, hm₀⟩) ⊆ S ⟨0, hm₀⟩ := by
  intro w hw; obtain ⟨x, hx, hwx⟩ := SetValuedMap.mem_image_iff.mp hw
  obtain ⟨z, hz_last, hz0, hstep⟩ := mem_chainComp_iff.mp hwx
  have hall : ∀ i : Fin (m + 1), z i ∈ S ⟨i.val % m, Nat.mod_lt _ hm₀⟩ := by
    refine Fin.reverseInduction ?_ (fun j ih ↦ ?_)
    · have hmod : (⟨(Fin.last m).val % m, Nat.mod_lt _ hm₀⟩ : Fin m) = ⟨0, hm₀⟩ :=
        Fin.ext (Nat.mod_self m)
      rwa [hz_last, hmod]
    · have hnext : (⟨j.succ.val % m, Nat.mod_lt _ hm₀⟩ : Fin m) = cyclicNext hm₀ j := rfl
      have hcur : (⟨j.castSucc.val % m, Nat.mod_lt _ hm₀⟩ : Fin m) = j :=
        Fin.ext (Nat.mod_eq_of_lt j.isLt)
      rw [hcur]; exact hF j (SetValuedMap.mem_image_iff.mpr ⟨z j.succ, hnext ▸ ih, hstep j⟩)
  have h0 : (⟨(0 : Fin (m + 1)).val % m, Nat.mod_lt _ hm₀⟩ : Fin m) = ⟨0, hm₀⟩ :=
    Fin.ext (Nat.zero_mod m)
  simpa only [hz0, h0] using hall 0

/-- Under `HasCyclicSuperRegFull`, `cyclicRelaxedDROp` maps the first anchor set
`superRegRelSet (A ⟨0, hm₀⟩) (U ⟨0, hm₀⟩)` into itself. -/
theorem image_cyclicRelaxedDROp_superRegRelSet_subset {m : ℕ} {hm : 2 ≤ m}
    {A U : Fin m → Set E} {xRef : Fin m → E} {εU : Fin m → ℝ} {lam : ℝ}
    (hFull : HasCyclicSuperRegFull hm A U xRef εU lam) :
    SetValuedMap.image (cyclicRelaxedDROp (by omega) A lam)
      (superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)) ⊆
        superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩) := by
  rw [cyclicRelaxedDROp_def]
  exact image_chainComp_cyclic_subset (Nat.lt_of_lt_of_le Nat.zero_lt_two hm)
    (S := fun j ↦ superRegRelSet (A j) (U j)) fun j ↦ ((hasCyclicSuperRegFull_iff.mp hFull).2 j).1
/-- Under `HasCyclicSuperRegFull`, `cyclicRelaxedDROp` maps `U ⟨0, hm₀⟩` into `U ⟨0, hm₀⟩`. -/
theorem image_cyclicRelaxedDROp_domain_subset {m : ℕ} {hm : 2 ≤ m}
    {A U : Fin m → Set E} {xRef : Fin m → E} {εU : Fin m → ℝ} {lam : ℝ}
    (hFull : HasCyclicSuperRegFull hm A U xRef εU lam) :
    SetValuedMap.image (cyclicRelaxedDROp (by omega) A lam) (U ⟨0, by omega⟩) ⊆
      U ⟨0, by omega⟩ := by
  rw [cyclicRelaxedDROp_def]
  exact image_chainComp_cyclic_subset (Nat.lt_of_lt_of_le Nat.zero_lt_two hm)
    (S := U) fun j ↦ ((hasCyclicSuperRegFull_iff.mp hFull).2 j).2
end InnerProductAssumptions
end StandingAssumptions

/-! ### Quantitative almost firm nonexpansiveness of two-set and cyclic relaxed DR -/

section AlmostFirmNonexpansiveness

/-- Two-set relaxed Douglas--Rachford violation parameter
$\varepsilon_{1,2} = \frac{1}{2} [(\lambda \sqrt{1 + \tilde{\varepsilon}_1} + 1 - \lambda)^2
(1 + \tilde{\varepsilon}_2) - 1]$. -/
noncomputable def twoSetDRViolation (lam ε₁ ε₂ : ℝ) : ℝ :=
  ((lam * √(1 + reflTildeEps ε₁) + 1 - lam) ^ 2 * (1 + reflTildeEps ε₂) - 1) / 2
theorem twoSetDRViolation_def (lam ε₁ ε₂ : ℝ) : twoSetDRViolation lam ε₁ ε₂ =
    ((lam * √(1 + reflTildeEps ε₁) + 1 - lam) ^ 2 * (1 + reflTildeEps ε₂) - 1) / 2 := rfl
@[simp, grind =] theorem twoSetDRViolation_apply (lam ε₁ ε₂ : ℝ) : twoSetDRViolation lam ε₁ ε₂ =
    ((lam * √(1 + reflTildeEps ε₁) + 1 - lam) ^ 2 * (1 + reflTildeEps ε₂) - 1) / 2 := rfl

theorem twoSetDRViolation_nonneg {lam ε₁ ε₂ : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hε₁ : ε₁ ∈ Ico (0 : ℝ) 1) (hε₂ : ε₂ ∈ Ico (0 : ℝ) 1) :
    0 ≤ twoSetDRViolation lam ε₁ ε₂ := by
  rw [twoSetDRViolation_def]
  have ht1 : 0 ≤ reflTildeEps ε₁ := reflTildeEps_nonneg hε₁.1
  have ht2 : 0 ≤ reflTildeEps ε₂ := reflTildeEps_nonneg hε₂.1
  have hsqrt : 1 ≤ √(1 + reflTildeEps ε₁) :=
    (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
  have hlin : 1 ≤ lam * √(1 + reflTildeEps ε₁) + 1 - lam := by nlinarith [hlam.1]
  have hsq : 1 ≤ (lam * √(1 + reflTildeEps ε₁) + 1 - lam) ^ 2 := by nlinarith
  nlinarith
theorem twoSetDRViolation_zero_eps (lam : ℝ) : twoSetDRViolation lam 0 0 = 0 := by simp

/-- Composite cyclic relaxed Douglas--Rachford violation parameter
$\varepsilon = \prod_{j=0}^{m-1} (1 + \varepsilon_{j,j+1}) - 1$. -/
noncomputable def cyclicDRViolation {m : ℕ} (hm : 0 < m) (lam : ℝ) (εU : Fin m → ℝ) : ℝ :=
  (∏ j : Fin m, (1 + twoSetDRViolation lam (εU j) (εU (cyclicNext hm j)))) - 1
theorem cyclicDRViolation_def {m : ℕ} (hm : 0 < m) (lam : ℝ) (εU : Fin m → ℝ) :
    cyclicDRViolation hm lam εU =
      (∏ j : Fin m, (1 + twoSetDRViolation lam (εU j) (εU (cyclicNext hm j)))) - 1 := rfl
@[simp, grind =]
theorem cyclicDRViolation_apply {m : ℕ} (hm : 0 < m) (lam : ℝ) (εU : Fin m → ℝ) :
    cyclicDRViolation hm lam εU =
      (∏ j : Fin m, (1 + twoSetDRViolation lam (εU j) (εU (cyclicNext hm j)))) - 1 := rfl
theorem cyclicDRViolation_nonneg {m : ℕ} (hm : 0 < m) {lam : ℝ} {εU : Fin m → ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hε : ∀ j, εU j ∈ Ico (0 : ℝ) 1) :
    0 ≤ cyclicDRViolation hm lam εU := by
  classical
  rw [cyclicDRViolation_def, sub_nonneg]
  have hprod : ∀ s : Finset (Fin m),
      1 ≤ ∏ j ∈ s, (1 + twoSetDRViolation lam (εU j) (εU (cyclicNext hm j))) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 : 1 ≤ 1 + twoSetDRViolation lam (εU a) (εU (cyclicNext hm a)) := by
        linarith [twoSetDRViolation_nonneg hlam (hε a) (hε (cyclicNext hm a))]
      nlinarith
  exact hprod Finset.univ
theorem cyclicDRViolation_zero_eps {m : ℕ} (hm : 0 < m) (lam : ℝ) :
    cyclicDRViolation hm lam (fun _ ↦ 0) = 0 := by simp

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Under `HasCyclicSuperRegBase`, `lam ∈ [0, 1]`, and `εU j ∈ [0, 1)`, each two-set relaxed
Douglas--Rachford step `relaxedDROp (A j) (A (cyclicNext hm₀ j)) lam` is pointwise almost
`(1 / 2)`-firmly nonexpansive on `U (cyclicNext hm₀ j)` at all `y ∈ superRegRelSet` with violation
`twoSetDRViolation lam (εU j) (εU (cyclicNext hm₀ j))`. -/
theorem relaxedDROp_isPointwiseAlmostAlphaFNEWith {m : ℕ} {hm : 2 ≤ m}
    {A U : Fin m → Set E} {xRef : Fin m → E} {εU : Fin m → ℝ} {lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hBase : HasCyclicSuperRegBase hm A U xRef εU)
    (hε : ∀ j, εU j ∈ Ico (0 : ℝ) 1) (j : Fin m)
    {y : E} (hy : y ∈ superRegRelSet (A (cyclicNext (by omega) j))
      (U (cyclicNext (by omega) j))) :
    IsPointwiseAlmostAlphaFNEWith (U (cyclicNext (by omega) j)) y (1 / 2)
      (twoSetDRViolation lam (εU j) (εU (cyclicNext (by omega) j)))
      (relaxedDROp (A j) (A (cyclicNext (by omega) j)) lam) := by
  set hm₀ : 0 < m := by omega
  set jNext := cyclicNext hm₀ j
  set viol := twoSetDRViolation lam (εU j) (εU jNext)
  have hviol_nn : 0 ≤ viol := twoSetDRViolation_nonneg hlam (hε j) (hε jNext)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  rw [isPointwiseAlmostAlphaFNEWith_iff_relaxedRescaledOp hhalf (by linarith),
    isPointwiseAlmostNonexpansiveWith_iff]
  intro x hx z'' hz'' u'' hu''
  rw [relaxedRescaledOp_one_half, reflected_relaxedDROp_eq] at hz'' hu''
  obtain ⟨z, hz, z', hz', rfl⟩ := hz''
  obtain ⟨u, hu, u', hu', rfl⟩ := hu''
  obtain ⟨_, _, _, hreg, hrefl⟩ := hasCyclicSuperRegBase_iff.mp hBase
  have hzu : ‖z - u‖ ≤ √(1 + reflTildeEps (εU jNext)) * ‖x - y‖ :=
    isPointwiseAlmostNonexpansiveWith_iff.mp
      ((hreg jNext).isPointwiseAlmostNonexpansiveWith_metricReflSet
        (superRegRelSet_subset _ _) (hε jNext) hy) x hx z hz u hu
  have hz_U : z ∈ U j := (hrefl j).1 (SetValuedMap.mem_image_iff.mpr ⟨x, hx, hz⟩)
  have hu_Λ : u ∈ superRegRelSet (A j) (U j) :=
    (hrefl j).2 (SetValuedMap.mem_image_iff.mpr ⟨y, hy, hu⟩)
  have hz'u' : ‖z' - u'‖ ≤ √(1 + reflTildeEps (εU j)) * ‖z - u‖ :=
    isPointwiseAlmostNonexpansiveWith_iff.mp
      ((hreg j).isPointwiseAlmostNonexpansiveWith_metricReflSet
        (superRegRelSet_subset _ _) (hε j) hu_Λ) z hz_U z' hz' u' hu'
  have h1mlam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hcomb : (lam • z' + (1 - lam) • z) - (lam • u' + (1 - lam) • u) =
      lam • (z' - u') + (1 - lam) • (z - u) := by simp only [smul_sub]; abel
  have htri : ‖(lam • z' + (1 - lam) • z) - (lam • u' + (1 - lam) • u)‖ ≤
      (lam * √(1 + reflTildeEps (εU j)) + 1 - lam) * ‖z - u‖ := by
    calc ‖(lam • z' + (1 - lam) • z) - (lam • u' + (1 - lam) • u)‖
        = ‖lam • (z' - u') + (1 - lam) • (z - u)‖ := by rw [hcomb]
      _ ≤ ‖lam • (z' - u')‖ + ‖(1 - lam) • (z - u)‖ := norm_add_le _ _
      _ = lam * ‖z' - u'‖ + (1 - lam) * ‖z - u‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hlam.1, Real.norm_of_nonneg h1mlam]
      _ ≤ lam * (√(1 + reflTildeEps (εU j)) * ‖z - u‖) + (1 - lam) * ‖z - u‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hz'u' hlam.1) le_rfl
      _ = (lam * √(1 + reflTildeEps (εU j)) + 1 - lam) * ‖z - u‖ := by ring
  have hfac_nn : 0 ≤ lam * √(1 + reflTildeEps (εU j)) + 1 - lam := by
    have hs : 0 ≤ √(1 + reflTildeEps (εU j)) := Real.sqrt_nonneg _
    nlinarith [hlam.1]
  have hcoef : (lam * √(1 + reflTildeEps (εU j)) + 1 - lam) *
      √(1 + reflTildeEps (εU jNext)) = √(1 + viol / (1 / 2)) := by
    rw [← Real.sqrt_sq hfac_nn, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; dsimp only [viol, twoSetDRViolation]; ring
  calc ‖(lam • z' + (1 - lam) • z) - (lam • u' + (1 - lam) • u)‖
      ≤ (lam * √(1 + reflTildeEps (εU j)) + 1 - lam) *
          (√(1 + reflTildeEps (εU jNext)) * ‖x - y‖) :=
        htri.trans (mul_le_mul_of_nonneg_left hzu hfac_nn)
    _ = √(1 + viol / (1 / 2)) * ‖x - y‖ := by rw [← mul_assoc, hcoef]

/-- Under `HasCyclicSuperRegFull`, `lam ∈ [0, 1]`, and `εU j ∈ [0, 1)`, the composite cyclic
relaxed Douglas--Rachford operator `cyclicRelaxedDROp hm₀ A lam` is pointwise almost
`(m / (m + 1))`-firmly nonexpansive on `U ⟨0, hm₀⟩` at all `y ∈ superRegRelSet (A ⟨0, hm₀⟩)
(U ⟨0, hm₀⟩)` with violation `cyclicDRViolation hm₀ lam εU`. -/
theorem cyclicRelaxedDROp_isPointwiseAlmostAlphaFNEWith {m : ℕ} {hm : 2 ≤ m}
    {A U : Fin m → Set E} {xRef : Fin m → E} {εU : Fin m → ℝ} {lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hFull : HasCyclicSuperRegFull hm A U xRef εU lam)
    (hε : ∀ j, εU j ∈ Ico (0 : ℝ) 1)
    {y : E} (hy : y ∈ superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)) :
    IsPointwiseAlmostAlphaFNEWith (U ⟨0, by omega⟩) y ((m : ℝ) / ((m : ℝ) + 1))
      (cyclicDRViolation (by omega) lam εU) (cyclicRelaxedDROp (by omega) A lam) := by
  set hm₀ : 0 < m := by omega
  obtain ⟨hBase, hStep⟩ := hasCyclicSuperRegFull_iff.mp hFull
  let F : Fin m → E → Set E := fun j ↦ relaxedDROp (A j) (A (cyclicNext hm₀ j)) lam
  let U' : Fin m → Set E := fun j ↦ U (cyclicNext hm₀ j)
  let S' : Fin m → Set E := fun j ↦ superRegRelSet (A (cyclicNext hm₀ j)) (U (cyclicNext hm₀ j))
  let ε' : Fin m → ℝ := fun j ↦ twoSetDRViolation lam (εU j) (εU (cyclicNext hm₀ j))
  have hε' : ∀ j, 0 ≤ ε' j := fun j ↦ twoSetDRViolation_nonneg hlam (hε j) (hε (cyclicNext hm₀ j))
  have hF : ∀ j, ∀ z ∈ S' j, IsPointwiseAlmostAlphaFNEWith (U' j) z (1 / 2) (ε' j) (F j) :=
    fun j _ hz ↦ relaxedDROp_isPointwiseAlmostAlphaFNEWith hlam hBase hε j hz
  have hmap : ∀ j : Fin m, (h : j.val + 1 < m) →
      SetValuedMap.image (F ⟨j.val + 1, h⟩) (U' ⟨j.val + 1, h⟩) ⊆ U' j ∧
        SetValuedMap.image (F ⟨j.val + 1, h⟩) (S' ⟨j.val + 1, h⟩) ⊆ S' j := fun j h ↦ by
    have hnext : cyclicNext hm₀ j = ⟨j.val + 1, h⟩ := cyclicNext_of_lt hm₀ h
    dsimp only [U', S', F]; rw [hnext]
    exact ⟨(hStep ⟨j.val + 1, h⟩).2, (hStep ⟨j.val + 1, h⟩).1⟩
  have hchain := (chainComp_isPointwiseAlmostAlphaFNEWith_one_half hm₀ hε' hF hmap).2
  have hlast : cyclicNext hm₀ ⟨m - 1, Nat.sub_lt hm₀ Nat.zero_lt_one⟩ = ⟨0, hm₀⟩ :=
    cyclicNext_of_add_one_eq hm₀ (Nat.sub_add_cancel hm₀)
  have hy' : y ∈ S' ⟨m - 1, Nat.sub_lt hm₀ Nat.zero_lt_one⟩ := by dsimp only [S']; rwa [hlast]
  have hres := hchain y hy'
  dsimp only [U', F, ε'] at hres
  rwa [hlast, ← cyclicDRViolation_def, ← cyclicRelaxedDROp_def] at hres

end InnerProduct

/-- Disproof of two-set relaxed Douglas--Rachford pointwise almost firm nonexpansiveness when
`εU j < 1` is omitted (`εU = 2`): on `EuclideanSpace ℝ (Fin 1)` with `A 0 = {0}`,
`A 1 = {![-1], ![1]}`, `U = univ`, and `lam = 0`, `HasCyclicSuperRegFull` holds, yet
`relaxedDROp (A 0) (A 1) 0` fails `IsPointwiseAlmostAlphaFNEWith` at `y = 0`. -/
theorem not_relaxedDROp_almostAlphaFNE_at_eps_two :
    HasCyclicSuperRegFull (le_rfl : 2 ≤ 2)
      ![({0} : Set (EuclideanSpace ℝ (Fin 1))),
        {WithLp.toLp 2 ![-1], WithLp.toLp 2 ![1]}]
      (fun _ ↦ univ) ![(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 ![1]] (fun _ ↦ 2) 0 ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈
        superRegRelSet ({WithLp.toLp 2 ![-1], WithLp.toLp 2 ![1]} :
          Set (EuclideanSpace ℝ (Fin 1))) univ ∧
      ¬ IsPointwiseAlmostAlphaFNEWith univ (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
          (twoSetDRViolation 0 2 2)
          (relaxedDROp {0} ({WithLp.toLp 2 ![-1], WithLp.toLp 2 ![1]} :
            Set (EuclideanSpace ℝ (Fin 1))) 0) := by
  let ePos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let eNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  let A : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := ![{0}, {eNeg, ePos}]
  let U : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ univ
  let xRef : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, ePos]
  let εU : Fin 2 → ℝ := fun _ ↦ 2
  have hne : ∀ j, (A j).Nonempty := fun j ↦ by
    fin_cases j; exacts [singleton_nonempty 0, insert_nonempty eNeg {ePos}]
  have hcl : ∀ j, IsClosed (A j) := fun j ↦ by
    fin_cases j; exacts [isClosed_singleton, isClosed_singleton.union isClosed_singleton]
  have hxRef : ∀ j, xRef j ∈ A j := fun j ↦ by
    fin_cases j; exacts [mem_singleton 0, mem_insert_of_mem eNeg (mem_singleton ePos)]
  have hreg : ∀ j, IsEpsSuperRegularOn (A j) (superRegRelSet (A j) (U j)) (U j) (xRef j)
      (εU j) := fun j ↦ by
    rw [isEpsSuperRegularOn_iff]
    refine ⟨isOpen_univ, mem_univ _, fun y' _ y _ x v _ _ _ ↦ ?_⟩
    have hcs := real_inner_le_norm (v - (y' - y)) (y - x)
    have hnn : 0 ≤ ‖v - (y' - y)‖ * ‖y - x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    dsimp only [εU]; linarith
  have hFull : HasCyclicSuperRegFull (le_rfl : 2 ≤ 2) A U xRef εU 0 := by
    rw [hasCyclicSuperRegFull_iff, hasCyclicSuperRegBase_iff]
    refine ⟨⟨hne, hcl, hxRef, hreg, fun j ↦ ?_⟩, fun j ↦ ?_⟩
    · rw [superRegRelSet_univ (hne j) (hcl j)]; exact ⟨subset_univ _, subset_univ _⟩
    · rw [superRegRelSet_univ (hne j) (hcl j)]; exact ⟨subset_univ _, subset_univ _⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ superRegRelSet (A 1) (U 1) := by
    rw [superRegRelSet_univ (hne 1) (hcl 1)]; exact mem_univ 0
  refine ⟨hFull, h0_mem, fun hfne ↦ ?_⟩
  have hnorm_pos : ‖ePos‖ = 1 := by
    have hsq : ‖ePos‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; change |(1 : ℝ)| ^ 2 = 1 ^ 2; norm_num
    nlinarith [norm_nonneg ePos]
  have hnorm_neg : ‖eNeg‖ = 1 := by
    have hsq : ‖eNeg‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; change |(-1 : ℝ)| ^ 2 = 1 ^ 2; norm_num
    nlinarith [norm_nonneg eNeg]
  have hp_pos : ePos ∈ NormedSpace.metricProjSet (A 1) 0 := by
    refine (NormedSpace.mem_metricProjSet_iff_forall_dist_le (hne 1)).mpr
      ⟨mem_insert_of_mem eNeg (mem_singleton ePos), fun z hz ↦ ?_⟩
    rcases mem_insert_iff.mp hz with rfl | hsingle
    · simp [dist_zero_left, hnorm_pos, hnorm_neg]
    · rw [mem_singleton_iff.mp hsingle]
  have hp_neg : eNeg ∈ NormedSpace.metricProjSet (A 1) 0 := by
    refine (NormedSpace.mem_metricProjSet_iff_forall_dist_le (hne 1)).mpr
      ⟨mem_insert eNeg {ePos}, fun z hz ↦ ?_⟩
    rcases mem_insert_iff.mp hz with rfl | hsingle
    · exact le_rfl
    · rw [mem_singleton_iff.mp hsingle]; simp [dist_zero_left, hnorm_pos, hnorm_neg]
  have hT0 : relaxedDROp {0} {eNeg, ePos} 0 (0 : EuclideanSpace ℝ (Fin 1)) =
      NormedSpace.metricProjSet (A 1) 0 := relaxedDROp_zero (hcl 0) (hne 0) 0
  have hineq := (isPointwiseAlmostAlphaFNEWith_iff.mp hfne) 0 (mem_univ 0)
    ePos (hT0.symm ▸ hp_pos) eNeg (hT0.symm ▸ hp_neg)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, zero_sub] at hineq
  have h12 : ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 := by norm_num
  rw [h12, one_mul] at hineq
  have hne_pts : ePos ≠ eNeg := by
    intro heq
    have h0 : (1 : ℝ) = -1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    linarith
  linarith [sq_pos_of_pos (norm_sub_pos_iff.mpr hne_pts)]

end AlmostFirmNonexpansiveness

/-! ### Local convergence of cyclic relaxed Douglas--Rachford -/

section CyclicLocalConvergence
private lemma cyclic_alpha_mem_Ioo {m : ℕ} (hm : 0 < m) :
    (m : ℝ) / ((m : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact ⟨div_pos hm_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma cyclic_nhdsSet_fixSet_inter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {hm : 2 ≤ m} {A U : Fin m → Set E} {xRef : Fin m → E} {εU : Fin m → ℝ} {lam : ℝ}
    (hFull : HasCyclicSuperRegFull hm A U xRef εU lam) :
    U ⟨0, by omega⟩ ∈ nhdsSet (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
      superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)) :=
  ((isEpsSuperRegularOn_iff.mp ((hasCyclicSuperRegBase_iff.mp
    (hasCyclicSuperRegFull_iff.mp hFull).1).2.2.2.1 ⟨0, by omega⟩)).1).mem_nhdsSet.mpr
    (inter_subset_right.trans (superRegRelSet_subset _ _))

private lemma cyclic_alphaFNE_on_fixSet_inter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {hm : 2 ≤ m} {A U : Fin m → Set E}
    {xRef : Fin m → E} {εU : Fin m → ℝ} {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hFull : HasCyclicSuperRegFull hm A U xRef εU lam) (hε : ∀ j, εU j ∈ Ico (0 : ℝ) 1) :
    ∀ y ∈ fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
      superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩),
      IsPointwiseAlmostAlphaFNEWith (U ⟨0, by omega⟩) y ((m : ℝ) / ((m : ℝ) + 1))
        (cyclicDRViolation (by omega) lam εU) (cyclicRelaxedDROp (by omega) A lam) :=
  fun _ hy ↦ cyclicRelaxedDROp_isPointwiseAlmostAlphaFNEWith hlam hFull hε hy.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- One-step gauge distance contraction and step-length bound for `cyclicRelaxedDROp` under gauge
metric subregularity. -/
theorem cyclicRelaxedDROp_infDist_le_thetaGauge {m : ℕ} {hm : 2 ≤ m}
    {A U : Fin m → Set E} {xRef : Fin m → E} {εU : Fin m → ℝ} {lam : ℝ} {ρ : ℝ → ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hFull : HasCyclicSuperRegFull hm A U xRef εU lam)
    (hε : ∀ j, εU j ∈ Ico (0 : ℝ) 1)
    (hne : (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
      superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)).Nonempty)
    (hcl : IsClosed (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
      superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)))
    (hρ : IsGaugeFun ρ)
    (hmsr : ∀ x ∈ U ⟨0, by omega⟩ ∩ superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩),
      infDist x (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
        superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)) ≤
        ρ (infDist x (cyclicRelaxedDROp (by omega) A lam x)))
    {x xPlus : E}
    (hx : x ∈ U ⟨0, by omega⟩ ∩ superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩))
    (hxPlus : xPlus ∈ cyclicRelaxedDROp (by omega) A lam x) :
    infDist xPlus (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
        superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)) ≤
      thetaGauge ρ ((m : ℝ) / ((m : ℝ) + 1)) (cyclicDRViolation (by omega) lam εU)
        (infDist x (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
          superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩))) ∧
    ‖xPlus - x‖ ≤ √(((m : ℝ) / ((m : ℝ) + 1)) *
        (1 + cyclicDRViolation (by omega) lam εU) / (1 - (m : ℝ) / ((m : ℝ) + 1))) *
      infDist x (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
        superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)) :=
  infDist_le_thetaGauge_of_mem hne hcl (cyclic_alpha_mem_Ioo (by omega)) hρ
    (cyclic_alphaFNE_on_fixSet_inter hlam hFull hε) hmsr hx hxPlus

/-- Local sublinear convergence of Fejér monotone cyclic relaxed Douglas--Rachford orbits to a
point in `fixSet T ∩ Λ₀` under `HasCyclicSuperRegFull`, `εU j ∈ [0, 1)`, gauge metric
subregularity, and `IsContractionGaugeOn` with iterates tending to `0` on `(0, tBar)`. -/
theorem cyclicRelaxedDROp_tendsto_of_sublinearTheta {m : ℕ} {hm : 2 ≤ m}
    {A U : Fin m → Set E} {xRef : Fin m → E} {εU : Fin m → ℝ} {lam tBar : ℝ} {ρ : ℝ → ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hFull : HasCyclicSuperRegFull hm A U xRef εU lam)
    (hε : ∀ j, εU j ∈ Ico (0 : ℝ) 1)
    (hcl : IsClosed (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
      superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)))
    (hρ : IsGaugeFun ρ)
    (hmsr : ∀ x ∈ U ⟨0, by omega⟩ ∩ superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩),
      infDist x (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
        superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)) ≤
        ρ (infDist x (cyclicRelaxedDROp (by omega) A lam x)))
    (hContr : IsContractionGaugeOn (thetaGauge ρ ((m : ℝ) / ((m : ℝ) + 1))
      (cyclicDRViolation (by omega) lam εU)) tBar)
    (hZero : ∀ t ∈ Ioo 0 tBar, Tendsto (fun k ↦ (thetaGauge ρ ((m : ℝ) / ((m : ℝ) + 1))
      (cyclicDRViolation (by omega) lam εU))^[k] t) atTop (𝓝 0)) :
    ∃ V ∈ nhdsSet (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
        superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)),
      ∀ xSeq : ℕ → E,
        xSeq 0 ∈ V ∩ superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩) →
        (∀ k, xSeq (k + 1) ∈ cyclicRelaxedDROp (by omega) A lam (xSeq k)) →
        Metric.IsFejerMonotone (fixSet (cyclicRelaxedDROp (by omega) A lam)) xSeq →
        (∀ k, infDist (xSeq (k + 1)) (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
            superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)) ≤
          thetaGauge ρ ((m : ℝ) / ((m : ℝ) + 1)) (cyclicDRViolation (by omega) lam εU)
            (infDist (xSeq k) (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
              superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)))) ∧
        ∃ xBar ∈ fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
            superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩),
          Tendsto xSeq atTop (𝓝 xBar) ∧
          (fun k ↦ ‖xSeq k - xBar‖) =O[atTop] fun k ↦
            (thetaGauge ρ ((m : ℝ) / ((m : ℝ) + 1))
              (cyclicDRViolation (by omega) lam εU))^[k]
              (infDist (xSeq 0) (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
                superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩))) :=
  exists_nhdsSet_tendsto_of_sublinearTheta (image_cyclicRelaxedDROp_superRegRelSet_subset hFull)
    hcl (cyclic_nhdsSet_fixSet_inter hFull) (cyclic_alpha_mem_Ioo (by omega)) hρ
    (cyclic_alphaFNE_on_fixSet_inter hlam hFull hε) hmsr hContr hZero

/-- Local convergence of cyclic relaxed Douglas--Rachford orbits (without assuming Fejér
monotonicity) to `fixSet T ∩ Λ₀` with summable tail-sum rate under `HasCyclicSuperRegFull`,
`εU j ∈ [0, 1)`, gauge metric subregularity, and `HasSummableThetaCond`. -/
theorem cyclicRelaxedDROp_tendsto_of_summableTheta {m : ℕ} {hm : 2 ≤ m}
    {A U : Fin m → Set E} {xRef : Fin m → E} {εU : Fin m → ℝ} {lam tBar : ℝ} {ρ : ℝ → ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hFull : HasCyclicSuperRegFull hm A U xRef εU lam)
    (hε : ∀ j, εU j ∈ Ico (0 : ℝ) 1)
    (hcl : IsClosed (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
      superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)))
    (hρ : IsGaugeFun ρ)
    (hmsr : ∀ x ∈ U ⟨0, by omega⟩ ∩ superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩),
      infDist x (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
        superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)) ≤
        ρ (infDist x (cyclicRelaxedDROp (by omega) A lam x)))
    (hSum : HasSummableThetaCond (thetaGauge ρ ((m : ℝ) / ((m : ℝ) + 1))
      (cyclicDRViolation (by omega) lam εU)) tBar) :
    ∃ V ∈ nhdsSet (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
        superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)),
      ∀ xSeq : ℕ → E,
        xSeq 0 ∈ V ∩ superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩) →
        (∀ k, xSeq (k + 1) ∈ cyclicRelaxedDROp (by omega) A lam (xSeq k)) →
        (∀ k, infDist (xSeq (k + 1)) (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
            superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)) ≤
          thetaGauge ρ ((m : ℝ) / ((m : ℝ) + 1)) (cyclicDRViolation (by omega) lam εU)
            (infDist (xSeq k) (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
              superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)))) ∧
        Summable (fun j : ℕ ↦ (thetaGauge ρ ((m : ℝ) / ((m : ℝ) + 1))
          (cyclicDRViolation (by omega) lam εU))^[j]
          (infDist (xSeq 0) (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
            superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)))) ∧
        ∃ xBar ∈ fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
            superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩),
          Tendsto xSeq atTop (𝓝 xBar) ∧
          (∀ k, ‖xSeq k - xBar‖ ≤
            √(((m : ℝ) / ((m : ℝ) + 1)) * (1 + cyclicDRViolation (by omega) lam εU) /
              (1 - (m : ℝ) / ((m : ℝ) + 1))) *
              ∑' j : ℕ, (thetaGauge ρ ((m : ℝ) / ((m : ℝ) + 1))
                (cyclicDRViolation (by omega) lam εU))^[k + j]
                (infDist (xSeq 0) (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
                  superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)))) ∧
          (fun k ↦ ‖xSeq k - xBar‖) =O[atTop] fun k ↦
            ∑' j : ℕ, (thetaGauge ρ ((m : ℝ) / ((m : ℝ) + 1))
              (cyclicDRViolation (by omega) lam εU))^[k + j]
              (infDist (xSeq 0) (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
                superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩))) :=
  exists_nhdsSet_tendsto_of_summableTheta (image_cyclicRelaxedDROp_superRegRelSet_subset hFull)
    hcl (cyclic_nhdsSet_fixSet_inter hFull) (cyclic_alpha_mem_Ioo (by omega)) hρ
    (cyclic_alphaFNE_on_fixSet_inter hlam hFull hε) hmsr hSum

/-- Local R-linear convergence of cyclic relaxed Douglas--Rachford under `HasCyclicSuperRegFull`,
linear metric subregularity with arbitrary `0 < κBar`, and arbitrarily small pointwise almost
`αBar`-firm nonexpansiveness violation on neighborhoods of `fixSet T ∩ Λ₀`. -/
theorem cyclicRelaxedDROp_rLinear_convergence {m : ℕ} {hm : 2 ≤ m}
    {A U : Fin m → Set E} {xRef : Fin m → E} {εU : Fin m → ℝ} {lam αBar κBar : ℝ}
    (hFull : HasCyclicSuperRegFull hm A U xRef εU lam)
    (hcl : IsClosed (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
      superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)))
    (hαBar : αBar ∈ Ioo (0 : ℝ) 1) (hκBar : 0 < κBar)
    (hmsr : ∀ x ∈ U ⟨0, by omega⟩ ∩ superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩),
      infDist x (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
        superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)) ≤
        κBar * infDist x (cyclicRelaxedDROp (by omega) A lam x))
    (ha : ∀ εBar > 0, ∃ Uε ∈ nhdsSet (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
        superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)),
      ∀ y ∈ fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
        superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩),
      IsPointwiseAlmostAlphaFNEWith Uε y αBar εBar (cyclicRelaxedDROp (by omega) A lam)) :
    ∃ κ' ≥ κBar, ∃ εBar > 0, ∃ cBar ∈ Ioo (0 : ℝ) 1,
      cBar = √(1 + εBar - (1 - αBar) / (κ' ^ 2 * αBar)) ∧
      ∃ V ∈ nhdsSet (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
          superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)),
        ∀ xSeq : ℕ → E,
          xSeq 0 ∈ V ∩ superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩) →
          (∀ k, xSeq (k + 1) ∈ cyclicRelaxedDROp (by omega) A lam (xSeq k)) →
          (∀ k, infDist (xSeq (k + 1)) (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
              superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩)) ≤
            cBar * infDist (xSeq k) (fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
              superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩))) ∧
          ∃ xBar ∈ fixSet (cyclicRelaxedDROp (by omega) A lam) ∩
              superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩),
            Tendsto xSeq atTop (𝓝 xBar) ∧
            (∃ C ≥ 0, ∀ k, ‖xSeq k - xBar‖ ≤ C * cBar ^ k) ∧
            (fun k ↦ ‖xSeq k - xBar‖) =O[atTop] (fun k ↦ cBar ^ k) :=
  exists_nhdsSet_rLinear_convergence (image_cyclicRelaxedDROp_superRegRelSet_subset hFull) hcl
    hαBar hκBar (cyclic_nhdsSet_fixSet_inter hFull) hmsr ha
end CyclicLocalConvergence

/-! ### Convex-case global single-valuedness and unconditional convergence -/

private lemma chainComp_nonempty {X : Type*} (m : ℕ) {F : Fin m → X → Set X}
    (hF : ∀ j x, (F j x).Nonempty) (x : X) : (chainComp m F x).Nonempty := by
  induction m with
  | zero => exact singleton_nonempty x
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih (fun i ↦ hF i.succ)
    obtain ⟨z, hz⟩ := hF 0 y
    exact ⟨z, mem_setComp_iff.mpr ⟨y, hy, hz⟩⟩

section ConvexGlobalConvergence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
/-- For nonempty closed convex subsets `A j` in a proper real inner product space, `superRegRelSet`
equals `Set.univ` everywhere, `HasCyclicSuperRegFull` holds globally with `U j = Set.univ` and
`εU j = 0`, and `cyclicDRViolation` vanishes. -/
theorem hasCyclicSuperRegFull_univ_of_convex {m : ℕ} (hm : 2 ≤ m) {A : Fin m → Set E}
    {xRef : Fin m → E} (hA_cl : ∀ j, IsClosed (A j)) (hA_conv : ∀ j, Convex ℝ (A j))
    (hxRef : ∀ j, xRef j ∈ A j) (lam : ℝ) :
    (∀ j, superRegRelSet (A j) univ = univ) ∧
      HasCyclicSuperRegFull hm A (fun _ ↦ univ) xRef (fun _ ↦ 0) lam ∧
      cyclicDRViolation (m := m) (by omega) lam (fun _ ↦ 0) = 0 := by
  have hne : ∀ j, (A j).Nonempty := fun j ↦ ⟨xRef j, hxRef j⟩
  have hrel : ∀ j, superRegRelSet (A j) univ = univ := fun j ↦ superRegRelSet_univ (hne j) (hA_cl j)
  refine ⟨hrel, ?_, cyclicDRViolation_zero_eps _ lam⟩
  rw [hasCyclicSuperRegFull_iff, hasCyclicSuperRegBase_iff]
  refine ⟨⟨hne, hA_cl, hxRef, fun j ↦ isEpsSuperRegularOn_zero_of_convex (hA_conv j) _ (xRef j),
    fun j ↦ ?_⟩, fun j ↦ ?_⟩
  · rw [hrel j]; exact ⟨subset_univ _, subset_univ _⟩
  · rw [hrel j]; exact ⟨subset_univ _, subset_univ _⟩
/-- For nonempty closed convex subsets `A j` and `lam ∈ [0, 1]`, `cyclicRelaxedDROp` is globally
single-valued and `(m / (m + 1))`-firmly nonexpansive (violation `0`) on `Set.univ`. -/
theorem cyclicRelaxedDROp_convex_singleValued_and_alphaFNE {m : ℕ} (hm : 2 ≤ m)
    {A : Fin m → Set E} {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hA_ne : ∀ j, (A j).Nonempty) (hA_cl : ∀ j, IsClosed (A j)) (hA_conv : ∀ j, Convex ℝ (A j)) :
    IsSingleValuedOn (cyclicRelaxedDROp (by omega) A lam) univ ∧
      ∀ y : E, IsPointwiseAlmostAlphaFNEWith univ y ((m : ℝ) / ((m : ℝ) + 1)) 0
        (cyclicRelaxedDROp (by omega) A lam) := by
  let xRef : Fin m → E := fun j ↦ (hA_ne j).choose
  obtain ⟨hrel, hFull, hviol0⟩ :=
    hasCyclicSuperRegFull_univ_of_convex hm hA_cl hA_conv (fun j ↦ (hA_ne j).choose_spec) lam
  have hε0 : ∀ _ : Fin m, (0 : ℝ) ∈ Ico (0 : ℝ) 1 := fun _ ↦ ⟨le_rfl, zero_lt_one⟩
  have hfne : ∀ y : E, IsPointwiseAlmostAlphaFNEWith univ y ((m : ℝ) / ((m : ℝ) + 1)) 0
      (cyclicRelaxedDROp (by omega) A lam) := fun y ↦ by
    have hy : y ∈ superRegRelSet (A ⟨0, by omega⟩) univ := by rw [hrel]; exact mem_univ y
    have h := cyclicRelaxedDROp_isPointwiseAlmostAlphaFNEWith hlam hFull hε0 hy
    rwa [hviol0] at h
  have hα := cyclic_alpha_mem_Ioo (m := m) (by omega)
  have hne_T : ∀ x : E, (cyclicRelaxedDROp (by omega) A lam x).Nonempty := fun x ↦ by
    rw [cyclicRelaxedDROp_apply]
    exact chainComp_nonempty m (fun j z ↦ relaxedDROp_nonempty_of_isClosed
      (hA_cl j) (hA_ne j) (hA_cl (cyclicNext (by omega) j)) (hA_ne (cyclicNext (by omega) j))
      lam z) x
  exact ⟨isSingleValuedOn_iff.mpr fun x hx ↦
    (hfne x).isSingleValuedAt hα.1 hα.2.le hx (hne_T x), hfne⟩
/-- Unconditional global convergence in the closed convex case: whenever `A j` (`j : Fin m`,
`2 ≤ m`) are nonempty, closed, and convex in a proper real inner product space, `lam ∈ [0, 1]`,
and `fixSet (cyclicRelaxedDROp hm₀ A lam)` is nonempty (whether `⋂ j, A j` is empty or nonempty),
every initial point `x₀ : E` generates a unique orbit, and every orbit converges globally to a
fixed point in `fixSet (cyclicRelaxedDROp hm₀ A lam)`. -/
theorem cyclicRelaxedDROp_tendsto_of_convex {m : ℕ} (hm : 2 ≤ m)
    {A : Fin m → Set E} {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hA_ne : ∀ j, (A j).Nonempty) (hA_cl : ∀ j, IsClosed (A j)) (hA_conv : ∀ j, Convex ℝ (A j))
    (hFix : (fixSet (cyclicRelaxedDROp (by omega) A lam)).Nonempty) :
    (∀ x₀ : E, ∃! xSeq : ℕ → E,
      xSeq 0 = x₀ ∧ ∀ k, xSeq (k + 1) ∈ cyclicRelaxedDROp (by omega) A lam (xSeq k)) ∧
    ∀ xSeq : ℕ → E, (∀ k, xSeq (k + 1) ∈ cyclicRelaxedDROp (by omega) A lam (xSeq k)) →
      ∃ xBar ∈ fixSet (cyclicRelaxedDROp (by omega) A lam), Tendsto xSeq atTop (𝓝 xBar) := by
  set α := (m : ℝ) / ((m : ℝ) + 1)
  have hα : α ∈ Ioo (0 : ℝ) 1 := cyclic_alpha_mem_Ioo (m := m) (by omega)
  have hτ : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα.2) hα.1
  obtain ⟨hSV_on, hfne⟩ := cyclicRelaxedDROp_convex_singleValued_and_alphaFNE hm hlam hA_ne hA_cl
    hA_conv
  have hSV : ∀ x : E, IsSingleValuedAt (cyclicRelaxedDROp (by omega) A lam) x :=
    fun x ↦ isSingleValuedOn_iff.mp hSV_on x (mem_univ x)
  let f : E → E := fun x ↦ (hSV x).val
  have hT_eq : ∀ x : E, cyclicRelaxedDROp (by omega) A lam x = {f x} := fun x ↦ (hSV x).eq_singleton
  have hf_nonexp : ∀ x y : E, ‖f x - f y‖ ≤ ‖x - y‖ := fun x y ↦ by
    have h := isPointwiseAlmostNonexpansiveWith_iff.mp
      ((hfne y).to_almostNonexpansive hα (by norm_num)) x (mem_univ x)
      (f x) (by rw [hT_eq]; exact mem_singleton _) (f y) (by rw [hT_eq]; exact mem_singleton _)
    simpa only [add_zero, Real.sqrt_one, one_mul] using h
  have hf_cont : Continuous f := Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun {y} hxy ↦ by
    rw [dist_eq_norm] at hxy ⊢; exact (hf_nonexp y x).trans_lt hxy⟩
  refine ⟨fun x₀ ↦ ?_, fun xSeq hstep ↦ ?_⟩
  · refine ⟨fun k ↦ f^[k] x₀, ⟨rfl, fun k ↦ ?_⟩, fun ySeq ⟨hy0, hystep⟩ ↦ funext fun k ↦ ?_⟩
    · dsimp only; rw [Function.iterate_succ_apply', hT_eq]; exact mem_singleton _
    · induction k with
      | zero => exact hy0
      | succ k ih =>
        have hk := hystep k
        rwa [hT_eq, mem_singleton_iff, ih, ← Function.iterate_succ_apply' f k x₀] at hk
  · have hstep_eq : ∀ k, xSeq (k + 1) = f (xSeq k) := fun k ↦ by
      have hk := hstep k; rwa [hT_eq, mem_singleton_iff] at hk
    have hdesc : ∀ z ∈ fixSet (cyclicRelaxedDROp (by omega) A lam), ∀ k,
        ‖xSeq (k + 1) - z‖ ^ 2 ≤ ‖xSeq k - z‖ ^ 2 - ((1 - α) / α) * ‖xSeq (k + 1) - xSeq k‖ ^ 2 :=
      fun z hz k ↦ by
        have h := isPointwiseAlmostAlphaFNEWith_iff.mp (hfne z) (xSeq k) (mem_univ _)
          (xSeq (k + 1)) (hstep k) z (mem_fixSet_iff.mp hz)
        simpa only [add_zero, one_mul, sub_self, sub_zero] using h
    have hFejer : Metric.IsFejerMonotone (fixSet (cyclicRelaxedDROp (by omega) A lam)) xSeq := by
      rw [Metric.isFejerMonotone_iff]; intro z hz k; rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖xSeq (k + 1) - z‖ ^ 2 ≤ ‖xSeq k - z‖ ^ 2 :=
        (hdesc z hz k).trans (sub_le_self _ (mul_nonneg hτ.le (sq_nonneg _)))
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
    let z₀ : E := hFix.choose
    have hz₀ : z₀ ∈ fixSet (cyclicRelaxedDROp (by omega) A lam) := hFix.choose_spec
    have hb_lim : Tendsto (fun k ↦ ((1 - α) / α) * ‖xSeq (k + 1) - xSeq k‖ ^ 2) atTop (𝓝 0) :=
      (quasi_fejer_additive (u := fun k ↦ ‖xSeq k - z₀‖ ^ 2)
        (b := fun k ↦ ((1 - α) / α) * ‖xSeq (k + 1) - xSeq k‖ ^ 2) (ε := fun _ ↦ 0)
        (fun _ ↦ sq_nonneg _) (fun _ ↦ mul_nonneg hτ.le (sq_nonneg _)) (fun _ ↦ le_rfl)
        (fun k ↦ by linarith [hdesc z₀ hz₀ k]) summable_zero).2.1
    have hsq_lim : Tendsto (fun k ↦ ‖xSeq (k + 1) - xSeq k‖ ^ 2) atTop (𝓝 0) := by
      have hmul := hb_lim.const_mul (α / (1 - α)); rw [mul_zero] at hmul
      refine hmul.congr fun k ↦ ?_
      have h1 : α ≠ 0 := hα.1.ne'; have h2 : 1 - α ≠ 0 := (sub_pos.mpr hα.2).ne'; field_simp
    have hdiff_lim : Tendsto (fun k ↦ ‖xSeq (k + 1) - xSeq k‖) atTop (𝓝 0) :=
      ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hsq_lim).congr fun _ ↦
        Real.sqrt_sq (norm_nonneg _)
    obtain ⟨xBar, -, φ, hφ, hφ_lim⟩ :=
      tendsto_subseq_of_bounded (hFejer.isBounded_range hFix) (fun k ↦ mem_range_self k)
    have hsub_zero : Tendsto (fun n ↦ ‖f (xSeq (φ n)) - xSeq (φ n)‖) atTop (𝓝 0) :=
      (hdiff_lim.comp hφ.tendsto_atTop).congr fun n ↦ by
        dsimp only [Function.comp_apply]; rw [hstep_eq (φ n)]
    have hsub_cont : Tendsto (fun n ↦ ‖f (xSeq (φ n)) - xSeq (φ n)‖) atTop (𝓝 ‖f xBar - xBar‖) :=
      (((hf_cont.tendsto xBar).comp hφ_lim).sub hφ_lim).norm
    have hxBar_fix : xBar ∈ fixSet (cyclicRelaxedDROp (by omega) A lam) := by
      have hfx : f xBar = xBar :=
        sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hsub_cont hsub_zero))
      rw [mem_fixSet_iff, hT_eq, mem_singleton_iff, hfx]
    obtain ⟨l, -, hl_lim⟩ := hFejer.exists_tendsto_dist hxBar_fix
    have hl0 : l = 0 := tendsto_nhds_unique (hl_lim.comp hφ.tendsto_atTop)
      (tendsto_iff_dist_tendsto_zero.mp hφ_lim)
    exact ⟨xBar, hxBar_fix, tendsto_iff_dist_tendsto_zero.mpr (hl0 ▸ hl_lim)⟩
end ConvexGlobalConvergence

/-! ### Shadow chains, gap convergence, and inconsistency certificate -/

section ShadowGap
/-- Cyclic shadow gap $\sum_{i=0}^{m-1} \|s_{i+1} - s_i\|$ along `yShadow : Fin (m + 1) → E`. -/
noncomputable def shadowCycleGap {E : Type*} [SeminormedAddCommGroup E] {m : ℕ}
    (yShadow : Fin (m + 1) → E) : ℝ :=
  ∑ i : Fin m, ‖yShadow i.succ - yShadow i.castSucc‖
theorem shadowCycleGap_def {E : Type*} [SeminormedAddCommGroup E] {m : ℕ}
    (yShadow : Fin (m + 1) → E) :
    shadowCycleGap yShadow = ∑ i : Fin m, ‖yShadow i.succ - yShadow i.castSucc‖ := rfl
@[simp, grind =] theorem shadowCycleGap_apply {E : Type*} [SeminormedAddCommGroup E] {m : ℕ}
    (yShadow : Fin (m + 1) → E) :
    shadowCycleGap yShadow = ∑ i : Fin m, ‖yShadow i.succ - yShadow i.castSucc‖ := rfl
theorem shadowCycleGap_nonneg {E : Type*} [SeminormedAddCommGroup E] {m : ℕ}
    (yShadow : Fin (m + 1) → E) : 0 ≤ shadowCycleGap yShadow :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
/-- Backward projection shadow chain from `y : X` across `(A_0, A_{m-1}, …, A_0)`:
`s (Fin.last m) ∈ P_{A_0}(y)` and `s i.castSucc ∈ P_{A_i}(s i.succ)` for all `i : Fin m`. -/
def IsShadowChain {X : Type*} [PseudoMetricSpace X] {m : ℕ} (hm : 0 < m)
    (A : Fin m → Set X) (y : X) (s : Fin (m + 1) → X) : Prop :=
  s (Fin.last m) ∈ NormedSpace.metricProjSet (A ⟨0, hm⟩) y ∧
    ∀ i : Fin m, s i.castSucc ∈ NormedSpace.metricProjSet (A i) (s i.succ)
theorem isShadowChain_def {X : Type*} [PseudoMetricSpace X] {m : ℕ} (hm : 0 < m)
    (A : Fin m → Set X) (y : X) (s : Fin (m + 1) → X) :
    IsShadowChain hm A y s = (s (Fin.last m) ∈ NormedSpace.metricProjSet (A ⟨0, hm⟩) y ∧
      ∀ i : Fin m, s i.castSucc ∈ NormedSpace.metricProjSet (A i) (s i.succ)) := rfl
@[simp, grind =] theorem isShadowChain_iff {X : Type*} [PseudoMetricSpace X] {m : ℕ} {hm : 0 < m}
    {A : Fin m → Set X} {y : X} {s : Fin (m + 1) → X} :
    IsShadowChain hm A y s ↔ s (Fin.last m) ∈ NormedSpace.metricProjSet (A ⟨0, hm⟩) y ∧
      ∀ i : Fin m, s i.castSucc ∈ NormedSpace.metricProjSet (A i) (s i.succ) := Iff.rfl
/-- Existence of a shadow chain `IsShadowChain hm A y s` for nonempty closed sets in a proper
pseudo-metric space. -/
theorem exists_isShadowChain_of_isClosed {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {m : ℕ} (hm : 0 < m) {A : Fin m → Set X} (hne : ∀ i, (A i).Nonempty)
    (hcl : ∀ i, IsClosed (A i)) (y : X) : ∃ s : Fin (m + 1) → X, IsShadowChain hm A y s := by
  obtain ⟨p, hp⟩ := metricProjSet_nonempty_of_isClosed (hcl ⟨0, hm⟩) (hne ⟨0, hm⟩) y
  obtain ⟨w, hw⟩ := chainComp_nonempty m (F := fun i ↦ NormedSpace.metricProjSet (A i))
    (fun i z ↦ metricProjSet_nonempty_of_isClosed (hcl i) (hne i) z) p
  obtain ⟨s, hlast, -, hstep⟩ := mem_chainComp_iff.mp hw
  exact ⟨s, hlast.symm ▸ hp, hstep⟩
/-- Zero cyclic shadow gap along any shadow chain implies consistency `(⋂ i, A i).Nonempty`. -/
theorem nonempty_iInter_of_shadowCycleGap_eq_zero {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (hm : 0 < m) {A : Fin m → Set E} {y : E} {s : Fin (m + 1) → E}
    (hs : IsShadowChain hm A y s) (hgap : shadowCycleGap s = 0) :
    (⋂ i : Fin m, A i).Nonempty := by
  have hstep_eq : ∀ i : Fin m, s i.succ = s i.castSucc := fun i ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ norm_nonneg _).mp hgap i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hconst : ∀ k : Fin (m + 1), s k = s 0 := Fin.induction rfl fun i ih ↦ (hstep_eq i).trans ih
  refine ⟨s 0, mem_iInter.mpr fun i ↦ ?_⟩
  rw [← hconst i.castSucc]; exact NormedSpace.metricProjSet_subset (A i) (s i.succ) (hs.2 i)

section GapConvergence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

private lemma shadowChain_mem_sets {X : Type*} [PseudoMetricSpace X] {m : ℕ} (hm₀ : 0 < m)
    {A S : Fin m → Set X} {y : X} {s : Fin (m + 1) → X}
    (hy : y ∈ S ⟨0, hm₀⟩) (hs : IsShadowChain hm₀ A y s)
    (hP : ∀ i : Fin m,
      SetValuedMap.image (NormedSpace.metricProjSet (A (cyclicNext hm₀ i)))
        (S (cyclicNext hm₀ i)) ⊆ S i) :
    ∀ j : Fin m, s j.succ ∈ S j := by
  suffices h : ∀ d : ℕ, ∀ j : Fin m, m - 1 - j.val = d → s j.succ ∈ S j from
    fun j ↦ h (m - 1 - j.val) j rfl
  intro d; induction d with
  | zero =>
    intro j hj
    have hj_val : j.val = m - 1 := by have := j.isLt; omega
    have hj_eq : j = ⟨m - 1, Nat.sub_lt hm₀ Nat.zero_lt_one⟩ := Fin.ext hj_val
    have hsucc : j.succ = Fin.last m := Fin.ext (by simp [hj_val]; omega)
    have hnext : cyclicNext hm₀ ⟨m - 1, Nat.sub_lt hm₀ Nat.zero_lt_one⟩ = ⟨0, hm₀⟩ :=
      cyclicNext_of_add_one_eq hm₀ (Nat.sub_add_cancel hm₀)
    rw [hsucc, hj_eq]
    exact hP _ (SetValuedMap.mem_image_iff.mpr ⟨y, hnext.symm ▸ hy, hnext.symm ▸ hs.1⟩)
  | succ d ih =>
    intro j hj
    have hlt : j.val + 1 < m := by omega
    let j' : Fin m := ⟨j.val + 1, hlt⟩
    have hmem : s j'.succ ∈ S j' := ih j' (by dsimp [j']; omega)
    have hnext : cyclicNext hm₀ j = j' := cyclicNext_of_lt hm₀ hlt
    have hcs : j'.castSucc = j.succ := Fin.ext rfl
    rw [← hcs]
    exact hP j (SetValuedMap.mem_image_iff.mpr ⟨s j'.succ, hnext ▸ hmem, hnext ▸ hs.2 j'⟩)

/-- Shadow-chain and cyclic gap convergence: when `ySeq` converges to
`yStar ∈ superRegRelSet (A ⟨0, hm₀⟩) (U ⟨0, hm₀⟩)` under `HasCyclicSuperRegBase`,
`εU j ∈ [0, 1)`, and backward projector inclusions, any sequence of shadow chains `sSeq k` along
`ySeq k` converges componentwise to a shadow chain `sStar` of `yStar`, `shadowCycleGap (sSeq k)`
converges to `g = shadowCycleGap sStar ≥ 0`, and `g = 0` implies `(⋂ i, A i).Nonempty`. -/
theorem exists_isShadowChain_and_tendsto_shadowCycleGap {m : ℕ} {hm : 2 ≤ m}
    {A U : Fin m → Set E} {xRef : Fin m → E} {εU : Fin m → ℝ}
    (hBase : HasCyclicSuperRegBase hm A U xRef εU)
    (hε : ∀ j, εU j ∈ Ico (0 : ℝ) 1)
    (hProj : ∀ i : Fin m,
      SetValuedMap.image (NormedSpace.metricProjSet (A (cyclicNext (by omega) i)))
        (superRegRelSet (A (cyclicNext (by omega) i)) (U (cyclicNext (by omega) i))) ⊆
        superRegRelSet (A i) (U i) ∧
      SetValuedMap.image (NormedSpace.metricProjSet (A (cyclicNext (by omega) i)))
        (U (cyclicNext (by omega) i)) ⊆ U i)
    {ySeq : ℕ → E} {yStar : E} {sSeq : ℕ → Fin (m + 1) → E}
    (hyStar : yStar ∈ superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩))
    (hy_lim : Tendsto ySeq atTop (𝓝 yStar))
    (hsSeq : ∀ k, IsShadowChain (by omega) A (ySeq k) (sSeq k)) :
    ∃ (sStar : Fin (m + 1) → E) (g : ℝ),
      IsShadowChain (by omega) A yStar sStar ∧ g = shadowCycleGap sStar ∧ 0 ≤ g ∧
      (∀ i : Fin (m + 1), Tendsto (fun k ↦ sSeq k i) atTop (𝓝 (sStar i))) ∧
      Tendsto (fun k ↦ shadowCycleGap (sSeq k)) atTop (𝓝 g) ∧
      (g = 0 → (⋂ i : Fin m, A i).Nonempty) := by
  set hm₀ : 0 < m := by omega
  obtain ⟨hne, hcl, -, hreg, -⟩ := hasCyclicSuperRegBase_iff.mp hBase
  obtain ⟨sStar, hsStar⟩ := exists_isShadowChain_of_isClosed hm₀ hne hcl yStar
  have hsStar_Λ : ∀ j : Fin m, sStar j.succ ∈ superRegRelSet (A j) (U j) :=
    shadowChain_mem_sets hm₀ hyStar hsStar fun i ↦ (hProj i).1
  have hU₀_open : IsOpen (U ⟨0, hm₀⟩) := (isEpsSuperRegularOn_iff.mp (hreg ⟨0, hm₀⟩)).1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hy_lim.eventually (hU₀_open.mem_nhds hyStar.1))
  have hsSeq_U : ∀ k ≥ N, ∀ j : Fin m, sSeq k j.succ ∈ U j := fun k hk ↦
    shadowChain_mem_sets hm₀ (hN k hk) (hsSeq k) fun i ↦ (hProj i).2
  have hcomp_lim : ∀ i : Fin (m + 1), Tendsto (fun k ↦ sSeq k i) atTop (𝓝 (sStar i)) := by
    refine Fin.reverseInduction ?_ (fun j ih ↦ ?_)
    · rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat N]
      have hlip := (hreg ⟨0, hm₀⟩).isPointwiseAlmostNonexpansiveWith_metricProjSet
        (superRegRelSet_subset _ _) (hε ⟨0, hm₀⟩) hyStar
      have hbound : ∀ n, ‖sSeq (n + N) (Fin.last m) - sStar (Fin.last m)‖ ≤
          √(1 + projHatEps (εU ⟨0, hm₀⟩)) * ‖ySeq (n + N) - yStar‖ := fun n ↦
        isPointwiseAlmostNonexpansiveWith_iff.mp hlip (ySeq (n + N)) (hN _ (Nat.le_add_left N n))
          _ (hsSeq (n + N)).1 _ hsStar.1
      have hrhs : Tendsto (fun n ↦ √(1 + projHatEps (εU ⟨0, hm₀⟩)) * ‖ySeq (n + N) - yStar‖)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using ((tendsto_add_atTop_iff_nat N).mpr
          (tendsto_iff_norm_sub_tendsto_zero.mp hy_lim)).const_mul _
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs
    · rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat N]
      have hlip := (hreg j).isPointwiseAlmostNonexpansiveWith_metricProjSet
        (superRegRelSet_subset _ _) (hε j) (hsStar_Λ j)
      have hbound : ∀ n, ‖sSeq (n + N) j.castSucc - sStar j.castSucc‖ ≤
          √(1 + projHatEps (εU j)) * ‖sSeq (n + N) j.succ - sStar j.succ‖ := fun n ↦
        isPointwiseAlmostNonexpansiveWith_iff.mp hlip (sSeq (n + N) j.succ)
          (hsSeq_U (n + N) (Nat.le_add_left N n) j) _ ((hsSeq (n + N)).2 j) _ (hsStar.2 j)
      have hrhs : Tendsto
          (fun n ↦ √(1 + projHatEps (εU j)) * ‖sSeq (n + N) j.succ - sStar j.succ‖)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using ((tendsto_add_atTop_iff_nat N).mpr
          (tendsto_iff_norm_sub_tendsto_zero.mp ih)).const_mul _
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs
  have hgap_lim : Tendsto (fun k ↦ shadowCycleGap (sSeq k)) atTop (𝓝 (shadowCycleGap sStar)) := by
    simp only [shadowCycleGap_def]
    have hsum : ∀ s : Finset (Fin m), Tendsto
        (fun k ↦ ∑ i ∈ s, ‖sSeq k i.succ - sSeq k i.castSucc‖) atTop
        (𝓝 (∑ i ∈ s, ‖sStar i.succ - sStar i.castSucc‖)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (((hcomp_lim a.succ).sub (hcomp_lim a.castSucc)).norm).add ih
    exact hsum Finset.univ
  exact ⟨sStar, shadowCycleGap sStar, hsStar, rfl, shadowCycleGap_nonneg sStar, hcomp_lim,
    hgap_lim, fun hg0 ↦ nonempty_iInter_of_shadowCycleGap_eq_zero hm₀ hsStar hg0⟩

/-- Inconsistency certificate via positive limiting shadow gap: under the hypotheses of
`exists_isShadowChain_and_tendsto_shadowCycleGap`, if `⋂ i, A i = ∅`, then the limiting shadow gap
`g` is strictly positive (`0 < g`). -/
theorem shadowCycleGap_limit_pos_of_iInter_eq_empty {m : ℕ} {hm : 2 ≤ m}
    {A U : Fin m → Set E} {xRef : Fin m → E} {εU : Fin m → ℝ}
    (hBase : HasCyclicSuperRegBase hm A U xRef εU)
    (hε : ∀ j, εU j ∈ Ico (0 : ℝ) 1)
    (hProj : ∀ i : Fin m,
      SetValuedMap.image (NormedSpace.metricProjSet (A (cyclicNext (by omega) i)))
        (superRegRelSet (A (cyclicNext (by omega) i)) (U (cyclicNext (by omega) i))) ⊆
        superRegRelSet (A i) (U i) ∧
      SetValuedMap.image (NormedSpace.metricProjSet (A (cyclicNext (by omega) i)))
        (U (cyclicNext (by omega) i)) ⊆ U i)
    {ySeq : ℕ → E} {yStar : E} {sSeq : ℕ → Fin (m + 1) → E}
    (hyStar : yStar ∈ superRegRelSet (A ⟨0, by omega⟩) (U ⟨0, by omega⟩))
    (hy_lim : Tendsto ySeq atTop (𝓝 yStar))
    (hsSeq : ∀ k, IsShadowChain (by omega) A (ySeq k) (sSeq k))
    (hincons : (⋂ i : Fin m, A i) = ∅) :
    ∃ g > 0, Tendsto (fun k ↦ shadowCycleGap (sSeq k)) atTop (𝓝 g) := by
  obtain ⟨_, g, _, _, hg_nn, -, hg_lim, hcons⟩ :=
    exists_isShadowChain_and_tendsto_shadowCycleGap hBase hε hProj hyStar hy_lim hsSeq
  refine ⟨g, lt_of_le_of_ne hg_nn fun hg0 ↦ ?_, hg_lim⟩
  obtain ⟨z, hz⟩ := hcons hg0.symm; rw [hincons] at hz; exact hz
end GapConvergence
end ShadowGap
end Papers.arxiv_2502_12285
