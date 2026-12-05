module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: N. Dinh, M. A. Goberna, D. H. Long, and
M. Volle, "Robust generalized S-Procedure", arXiv:2512.22561 (v1),
https://arxiv.org/abs/2512.22561. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2512.22561/README.md.
-/

public import Papers.arxiv_2512_22561.DualCalculus

/-!
# Dual Characterization of the Robust Generalized $S$-Procedure

Weak*-closedness and closed-convexity characterizations of the robust and deterministic generalized
$S$-procedures from Section 3 of N. Dinh, M. A. Goberna, D. H. Long, and M. Volle,
*Robust generalized S-Procedure*, `arXiv:2512.22561v1`.

Building on `Papers.«arxiv-2512.22561».DualCalculus`, this module proves:

1. The robust dual $S$-procedure characterization: $(\mathrm{i}) \implies (\mathrm{ii}) \implies
   (\mathrm{iii})$, and equivalence under $(H_1)$.
2. The deterministic specialization for $F \colon X \times Y \to \overline{\mathbb{R}}$:
   $(\mathrm{i}) \implies (\mathrm{ii}) \implies (\mathrm{iii})$, and equivalence under $(H_2)$,
   together with the sufficient biconjugate-equality conditions for $(H_1)$ and $(H_2)$ and a
   concrete two-scenario non-vacuity witness on $\mathbb{R} \times \mathbb{R}$.

## Main declarations

- `Papers.«arxiv-2512.22561».IsValidRobustSProcedure.biconjugate`,
  `Papers.«arxiv-2512.22561».isClosedConvexRegarding_conjEpigraphProj_of_biconjugate`,
  `Papers.«arxiv-2512.22561».IsValidRobustSProcedure.isClosedConvexRegarding_conjEpigraphProj`,
  `Papers.«arxiv-2512.22561».isValidRobustSProcedure_of_isClosedConvexRegarding`,
  `Papers.«arxiv-2512.22561».tfae_isValidRobustSProcedure_dual`,
  `Papers.«arxiv-2512.22561».isValidRobustSProcedure_iff_biconjugate`,
  `Papers.«arxiv-2512.22561».isValidRobustSProcedure_iff_isClosedConvexRegarding_conjEpigraphProj`
- `Papers.«arxiv-2512.22561».IsValidSProcedure.biconjugate`,
  `Papers.«arxiv-2512.22561».isClosedRegarding_detConjEpigraphProj_of_biconjugate`,
  `Papers.«arxiv-2512.22561».IsValidSProcedure.isClosedRegarding_detConjEpigraphProj`,
  `Papers.«arxiv-2512.22561».isValidSProcedure_of_isClosedRegarding_detConjEpigraphProj`,
  `Papers.«arxiv-2512.22561».tfae_isValidSProcedure_dual`,
  `Papers.«arxiv-2512.22561».isValidSProcedure_iff_biconjugate`,
  `Papers.«arxiv-2512.22561».isValidSProcedure_iff_isClosedRegarding_detConjEpigraphProj`
- `Papers.«arxiv-2512.22561».inf_iSup_eq_and_ne_top_of_biconjugate_eq`,
  `Papers.«arxiv-2512.22561».inf_eq_and_ne_top_of_biconjugate_eq`
- `Papers.«arxiv-2512.22561».witnessRobustFamily`,
  `Papers.«arxiv-2512.22561».witnessRobustFamily_joint_nonvacuity`

## Source correspondence

- Theorem 3.1 (`\label{thm:3-1}`, `lines 567–610` of `arXiv:2512.22561v1`):
  `Papers.«arxiv-2512.22561».IsValidRobustSProcedure.biconjugate`,
  `Papers.«arxiv-2512.22561».isClosedConvexRegarding_conjEpigraphProj_of_biconjugate`,
  `Papers.«arxiv-2512.22561».IsValidRobustSProcedure.isClosedConvexRegarding_conjEpigraphProj`,
  `Papers.«arxiv-2512.22561».isValidRobustSProcedure_of_isClosedConvexRegarding`,
  `Papers.«arxiv-2512.22561».tfae_isValidRobustSProcedure_dual`,
  `Papers.«arxiv-2512.22561».isValidRobustSProcedure_iff_biconjugate`,
  `Papers.«arxiv-2512.22561».isValidRobustSProcedure_iff_isClosedConvexRegarding_conjEpigraphProj`.
- Corollary 3.2 (`\label{cor:3-1}`, `lines 612–645` of `arXiv:2512.22561v1`):
  `Papers.«arxiv-2512.22561».IsValidSProcedure.biconjugate`,
  `Papers.«arxiv-2512.22561».isClosedRegarding_detConjEpigraphProj_of_biconjugate`,
  `Papers.«arxiv-2512.22561».IsValidSProcedure.isClosedRegarding_detConjEpigraphProj`,
  `Papers.«arxiv-2512.22561».isValidSProcedure_of_isClosedRegarding_detConjEpigraphProj`,
  `Papers.«arxiv-2512.22561».tfae_isValidSProcedure_dual`,
  `Papers.«arxiv-2512.22561».isValidSProcedure_iff_biconjugate`,
  `Papers.«arxiv-2512.22561».isValidSProcedure_iff_isClosedRegarding_detConjEpigraphProj`.
- Remark 1 (`\label{rem:3-1}`, `lines 647–653` of `arXiv:2512.22561v1`):
  `Papers.«arxiv-2512.22561».inf_iSup_eq_and_ne_top_of_biconjugate_eq`,
  `Papers.«arxiv-2512.22561».inf_eq_and_ne_top_of_biconjugate_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22561

/-! ### Dual characterization of the robust generalized $S$-procedure -/

section RobustDualCharacterizationBasic

variable {U X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- If the robust $S_{\{F_u\}_{u \in U}}$-procedure is valid, then the robust
$S_{\{(F_u)^{\ast\ast}\}_{u \in U}}$-procedure is valid. -/
theorem IsValidRobustSProcedure.biconjugate {F : U → X × Y → EReal}
    (h : IsValidRobustSProcedure F) :
    IsValidRobustSProcedure (fun u ↦ rockafellianBiconjugate (F u)) := by
  rw [isValidRobustSProcedure_iff_imp]
  intro hA
  have hAF : StmtRobA F := by
    rw [stmtRobA_iff] at hA ⊢
    intro x
    exact (hA x).trans (iSup_mono fun u ↦ rockafellianBiconjugate_le (F u) (x, 0))
  exact stmtRobB_biconjugate_iff_stmtRobB.2 ((isValidRobustSProcedure_iff.1 h).1 hAF)

/-- If the robust $S_{\{(F_u)^{\ast\ast}\}_{u \in U}}$-procedure is valid, then
$\mathcal{F}^\#$ is weak*-closed convex regarding $\{(0_{X^\ast}, 0)\}$. -/
theorem isClosedConvexRegarding_conjEpigraphProj_of_biconjugate {F : U → X × Y → EReal}
    (h : IsValidRobustSProcedure (fun u ↦ rockafellianBiconjugate (F u))) :
    IsClosedConvexRegarding (conjEpigraphProj F) {((0 : WeakDual ℝ X), (0 : ℝ))} := by
  rw [isClosedConvexRegarding_singleton_iff]
  intro hmem
  have hmem_epi :
      ((0 : WeakDual ℝ X), (0 : ℝ)) ∈
        realEpigraph (primalConjugate (dualConjugate (robustDualObj F))) :=
    closure_convexHull_conjEpigraphProj_subset_realEpigraph F hmem
  have hA : StmtRobA (fun u ↦ rockafellianBiconjugate (F u)) :=
    stmtRobA_biconjugate_iff_zero_mem_realEpigraph.2 hmem_epi
  have hB : StmtRobB F :=
    stmtRobB_biconjugate_iff_stmtRobB.1 ((isValidRobustSProcedure_iff.1 h).1 hA)
  exact stmtRobB_iff_zero_mem_conjEpigraphProj.1 hB

/-- If the robust $S_{\{F_u\}_{u \in U}}$-procedure is valid, then $\mathcal{F}^\#$ is
weak*-closed convex regarding $\{(0_{X^\ast}, 0)\}$. -/
theorem IsValidRobustSProcedure.isClosedConvexRegarding_conjEpigraphProj
    {F : U → X × Y → EReal} (h : IsValidRobustSProcedure F) :
    IsClosedConvexRegarding (conjEpigraphProj F) {((0 : WeakDual ℝ X), (0 : ℝ))} :=
  isClosedConvexRegarding_conjEpigraphProj_of_biconjugate h.biconjugate

end RobustDualCharacterizationBasic

section RobustDualCharacterization

variable {U X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- When $\inf_{x \in X} \sup_{u \in U} F_u(x, 0_Y) =
\inf_{x \in X} \sup_{u \in U} (F_u)^{\ast\ast}(x, 0_Y) \neq +\infty$, if $\mathcal{F}^\#$ is
weak*-closed convex regarding $\{(0_{X^\ast}, 0)\}$, then the robust
$S_{\{F_u\}_{u \in U}}$-procedure is valid. -/
theorem isValidRobustSProcedure_of_isClosedConvexRegarding {F : U → X × Y → EReal}
    (hH1 :
      (⨅ x : X, ⨆ u : U, F u (x, 0)) =
          (⨅ x : X, ⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) ∧
        (⨅ x : X, ⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) ≠ ⊤)
    (hclosed : IsClosedConvexRegarding (conjEpigraphProj F) {((0 : WeakDual ℝ X), (0 : ℝ))}) :
    IsValidRobustSProcedure F := by
  rw [isValidRobustSProcedure_iff_imp]
  intro hA
  rw [stmtRobA_iff] at hA
  have hinf : (0 : EReal) ≤ ⨅ x : X, ⨆ u : U, rockafellianBiconjugate (F u) (x, 0) := by
    rw [← hH1.1]
    exact le_iInf fun x ↦ hA x
  have hAbic : StmtRobA (fun u ↦ rockafellianBiconjugate (F u)) := by
    rw [stmtRobA_iff]
    intro x
    exact hinf.trans (iInf_le (fun x' : X ↦ ⨆ u : U, rockafellianBiconjugate (F u) (x', 0)) x)
  have hmem_epi :
      ((0 : WeakDual ℝ X), (0 : ℝ)) ∈
        realEpigraph (primalConjugate (dualConjugate (robustDualObj F))) :=
    stmtRobA_biconjugate_iff_zero_mem_realEpigraph.1 hAbic
  have hdom : (effectiveDomain (dualConjugate (robustDualObj F))).Nonempty := by
    have hex : ∃ a : X, (⨆ u : U, rockafellianBiconjugate (F u) (a, 0)) ≠ ⊤ := by
      by_contra! hall
      exact hH1.2 (iInf_eq_top.2 hall)
    rcases hex with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [effectiveDomain_dualConjugate_robustDualObj]
    exact lt_top_iff_ne_top.2 ha
  rw [realEpigraph_primalConjugate_dualConjugate_eq_closure_convexHull hdom] at hmem_epi
  rw [isClosedConvexRegarding_singleton_iff] at hclosed
  exact stmtRobB_iff_zero_mem_conjEpigraphProj.2 (hclosed hmem_epi)

/-- When $\inf_{x \in X} \sup_{u \in U} F_u(x, 0_Y) =
\inf_{x \in X} \sup_{u \in U} (F_u)^{\ast\ast}(x, 0_Y) \neq +\infty$, validity of the robust
$S_{\{F_u\}_{u \in U}}$-procedure, validity of the robust
$S_{\{(F_u)^{\ast\ast}\}_{u \in U}}$-procedure, and weak*-closed convexity of $\mathcal{F}^\#$
regarding $\{(0_{X^\ast}, 0)\}$ are equivalent. -/
theorem tfae_isValidRobustSProcedure_dual {F : U → X × Y → EReal}
    (hH1 :
      (⨅ x : X, ⨆ u : U, F u (x, 0)) =
          (⨅ x : X, ⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) ∧
        (⨅ x : X, ⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) ≠ ⊤) :
    List.TFAE
      [IsValidRobustSProcedure F,
       IsValidRobustSProcedure (fun u ↦ rockafellianBiconjugate (F u)),
       IsClosedConvexRegarding (conjEpigraphProj F) {((0 : WeakDual ℝ X), (0 : ℝ))}] := by
  tfae_have 1 → 2 := IsValidRobustSProcedure.biconjugate
  tfae_have 2 → 3 := isClosedConvexRegarding_conjEpigraphProj_of_biconjugate
  tfae_have 3 → 1 := isValidRobustSProcedure_of_isClosedConvexRegarding hH1
  tfae_finish

/-- When $\inf_{x \in X} \sup_{u \in U} F_u(x, 0_Y) =
\inf_{x \in X} \sup_{u \in U} (F_u)^{\ast\ast}(x, 0_Y) \neq +\infty$, the robust
$S_{\{F_u\}_{u \in U}}$-procedure is valid if and only if the robust
$S_{\{(F_u)^{\ast\ast}\}_{u \in U}}$-procedure is valid. -/
theorem isValidRobustSProcedure_iff_biconjugate {F : U → X × Y → EReal}
    (hH1 :
      (⨅ x : X, ⨆ u : U, F u (x, 0)) =
          (⨅ x : X, ⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) ∧
        (⨅ x : X, ⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) ≠ ⊤) :
    IsValidRobustSProcedure F ↔
      IsValidRobustSProcedure (fun u ↦ rockafellianBiconjugate (F u)) :=
  (tfae_isValidRobustSProcedure_dual hH1).out 1 2

/-- When $\inf_{x \in X} \sup_{u \in U} F_u(x, 0_Y) =
\inf_{x \in X} \sup_{u \in U} (F_u)^{\ast\ast}(x, 0_Y) \neq +\infty$, the robust
$S_{\{F_u\}_{u \in U}}$-procedure is valid if and only if $\mathcal{F}^\#$ is weak*-closed convex
regarding $\{(0_{X^\ast}, 0)\}$. -/
theorem isValidRobustSProcedure_iff_isClosedConvexRegarding_conjEpigraphProj
    {F : U → X × Y → EReal}
    (hH1 :
      (⨅ x : X, ⨆ u : U, F u (x, 0)) =
          (⨅ x : X, ⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) ∧
        (⨅ x : X, ⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) ≠ ⊤) :
    IsValidRobustSProcedure F ↔
      IsClosedConvexRegarding (conjEpigraphProj F) {((0 : WeakDual ℝ X), (0 : ℝ))} :=
  (tfae_isValidRobustSProcedure_dual hH1).out 1 3

end RobustDualCharacterization

/-! ### Deterministic specialization -/

section DeterministicDualCharacterizationBasic

variable {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- If the deterministic $S_F$-procedure is valid, then the $S_{F^{\ast\ast}}$-procedure is
valid. -/
theorem IsValidSProcedure.biconjugate {F : X × Y → EReal} (h : IsValidSProcedure F) :
    IsValidSProcedure (rockafellianBiconjugate F) :=
  (isValidRobustSProcedure_const_iff (U := Unit)).1
    (IsValidRobustSProcedure.biconjugate ((isValidRobustSProcedure_const_iff (U := Unit)).2 h))

/-- If the deterministic $S_{F^{\ast\ast}}$-procedure is valid, then the projected conjugate
epigraph of $F$ is weak*-closed regarding $\{(0_{X^\ast}, 0)\}$. -/
theorem isClosedRegarding_detConjEpigraphProj_of_biconjugate {F : X × Y → EReal}
    (h : IsValidSProcedure (rockafellianBiconjugate F)) :
    IsClosedRegarding (detConjEpigraphProj F) {((0 : WeakDual ℝ X), (0 : ℝ))} := by
  have hcc :
      IsClosedConvexRegarding (conjEpigraphProj (fun _ : Unit ↦ F))
        {((0 : WeakDual ℝ X), (0 : ℝ))} :=
    isClosedConvexRegarding_conjEpigraphProj_of_biconjugate
      ((isValidRobustSProcedure_const_iff (U := Unit)).2 h)
  rw [conjEpigraphProj_const_eq] at hcc
  exact (Convex.isClosedConvexRegarding_iff_isClosedRegarding
    (convex_detConjEpigraphProj F)).1 hcc

/-- If the deterministic $S_F$-procedure is valid, then the projected conjugate epigraph of $F$ is
weak*-closed regarding $\{(0_{X^\ast}, 0)\}$. -/
theorem IsValidSProcedure.isClosedRegarding_detConjEpigraphProj {F : X × Y → EReal}
    (h : IsValidSProcedure F) :
    IsClosedRegarding (detConjEpigraphProj F) {((0 : WeakDual ℝ X), (0 : ℝ))} :=
  isClosedRegarding_detConjEpigraphProj_of_biconjugate h.biconjugate

end DeterministicDualCharacterizationBasic

section DeterministicDualCharacterization

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- When $\inf_{x \in X} F(x, 0_Y) = \inf_{x \in X} F^{\ast\ast}(x, 0_Y) \neq +\infty$, if the
projected conjugate epigraph of $F$ is weak*-closed regarding $\{(0_{X^\ast}, 0)\}$, then the
deterministic $S_F$-procedure is valid. -/
theorem isValidSProcedure_of_isClosedRegarding_detConjEpigraphProj {F : X × Y → EReal}
    (hH2 :
      (⨅ x : X, F (x, 0)) = (⨅ x : X, rockafellianBiconjugate F (x, 0)) ∧
        (⨅ x : X, rockafellianBiconjugate F (x, 0)) ≠ ⊤)
    (hclosed : IsClosedRegarding (detConjEpigraphProj F) {((0 : WeakDual ℝ X), (0 : ℝ))}) :
    IsValidSProcedure F := by
  have hH1 :
      (⨅ x : X, ⨆ _ : Unit, F (x, 0)) =
          (⨅ x : X, ⨆ _ : Unit, rockafellianBiconjugate F (x, 0)) ∧
        (⨅ x : X, ⨆ _ : Unit, rockafellianBiconjugate F (x, 0)) ≠ ⊤ := by
    simpa [ciSup_unique] using hH2
  have hcc :
      IsClosedConvexRegarding (conjEpigraphProj (fun _ : Unit ↦ F))
        {((0 : WeakDual ℝ X), (0 : ℝ))} := by
    rw [conjEpigraphProj_const_eq,
      Convex.isClosedConvexRegarding_iff_isClosedRegarding (convex_detConjEpigraphProj F)]
    exact hclosed
  exact (isValidRobustSProcedure_const_iff (U := Unit)).1
    (isValidRobustSProcedure_of_isClosedConvexRegarding hH1 hcc)

/-- When $\inf_{x \in X} F(x, 0_Y) = \inf_{x \in X} F^{\ast\ast}(x, 0_Y) \neq +\infty$, validity of
the $S_F$-procedure, validity of the $S_{F^{\ast\ast}}$-procedure, and weak*-closedness of the
projected conjugate epigraph of $F$ regarding $\{(0_{X^\ast}, 0)\}$ are equivalent. -/
theorem tfae_isValidSProcedure_dual {F : X × Y → EReal}
    (hH2 :
      (⨅ x : X, F (x, 0)) = (⨅ x : X, rockafellianBiconjugate F (x, 0)) ∧
        (⨅ x : X, rockafellianBiconjugate F (x, 0)) ≠ ⊤) :
    List.TFAE
      [IsValidSProcedure F,
       IsValidSProcedure (rockafellianBiconjugate F),
       IsClosedRegarding (detConjEpigraphProj F) {((0 : WeakDual ℝ X), (0 : ℝ))}] := by
  tfae_have 1 → 2 := IsValidSProcedure.biconjugate
  tfae_have 2 → 3 := isClosedRegarding_detConjEpigraphProj_of_biconjugate
  tfae_have 3 → 1 := isValidSProcedure_of_isClosedRegarding_detConjEpigraphProj hH2
  tfae_finish

/-- When $\inf_{x \in X} F(x, 0_Y) = \inf_{x \in X} F^{\ast\ast}(x, 0_Y) \neq +\infty$, the
deterministic $S_F$-procedure is valid if and only if the $S_{F^{\ast\ast}}$-procedure is valid. -/
theorem isValidSProcedure_iff_biconjugate {F : X × Y → EReal}
    (hH2 :
      (⨅ x : X, F (x, 0)) = (⨅ x : X, rockafellianBiconjugate F (x, 0)) ∧
        (⨅ x : X, rockafellianBiconjugate F (x, 0)) ≠ ⊤) :
    IsValidSProcedure F ↔ IsValidSProcedure (rockafellianBiconjugate F) :=
  (tfae_isValidSProcedure_dual hH2).out 1 2

/-- When $\inf_{x \in X} F(x, 0_Y) = \inf_{x \in X} F^{\ast\ast}(x, 0_Y) \neq +\infty$, the
deterministic $S_F$-procedure is valid if and only if the projected conjugate epigraph of $F$ is
weak*-closed regarding $\{(0_{X^\ast}, 0)\}$. -/
theorem isValidSProcedure_iff_isClosedRegarding_detConjEpigraphProj {F : X × Y → EReal}
    (hH2 :
      (⨅ x : X, F (x, 0)) = (⨅ x : X, rockafellianBiconjugate F (x, 0)) ∧
        (⨅ x : X, rockafellianBiconjugate F (x, 0)) ≠ ⊤) :
    IsValidSProcedure F ↔
      IsClosedRegarding (detConjEpigraphProj F) {((0 : WeakDual ℝ X), (0 : ℝ))} :=
  (tfae_isValidSProcedure_dual hH2).out 1 3

end DeterministicDualCharacterization

/-! ### Biconjugate sufficiency for zero-perturbation infimum equality -/

section BiconjugateSufficiency

variable {U X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- If $(F_u)^{\ast\ast}(x, 0_Y) = F_u(x, 0_Y)$ for all $(u, x) \in U \times X$ and
$\sup_{u \in U} F_u(a, 0_Y) \neq +\infty$ for some $a \in X$, then
$\inf_{x \in X} \sup_{u \in U} F_u(x, 0_Y) =
\inf_{x \in X} \sup_{u \in U} (F_u)^{\ast\ast}(x, 0_Y) \neq +\infty$. -/
theorem inf_iSup_eq_and_ne_top_of_biconjugate_eq {F : U → X × Y → EReal}
    (hbic : ∀ (u : U) (x : X), rockafellianBiconjugate (F u) (x, 0) = F u (x, 0))
    (hdom : ∃ a : X, (⨆ u : U, F u (a, 0)) ≠ ⊤) :
    (⨅ x : X, ⨆ u : U, F u (x, 0)) =
        (⨅ x : X, ⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) ∧
      (⨅ x : X, ⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) ≠ ⊤ := by
  have heq : (⨅ x : X, ⨆ u : U, F u (x, 0)) =
      ⨅ x : X, ⨆ u : U, rockafellianBiconjugate (F u) (x, 0) := by
    simp_rw [hbic]
  rcases hdom with ⟨a, ha⟩
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact ne_top_of_le_ne_top ha (iInf_le (fun x : X ↦ ⨆ u : U, F u (x, 0)) a)

/-- If $G^{\ast\ast}(x, 0_Y) = G(x, 0_Y)$ for all $x \in X$ and $G(a, 0_Y) \neq +\infty$ for some
$a \in X$, then $\inf_{x \in X} G(x, 0_Y) = \inf_{x \in X} G^{\ast\ast}(x, 0_Y) \neq +\infty$. -/
theorem inf_eq_and_ne_top_of_biconjugate_eq {G : X × Y → EReal}
    (hbic : ∀ x : X, rockafellianBiconjugate G (x, 0) = G (x, 0))
    (hdom : ∃ a : X, G (a, 0) ≠ ⊤) :
    (⨅ x : X, G (x, 0)) = (⨅ x : X, rockafellianBiconjugate G (x, 0)) ∧
      (⨅ x : X, rockafellianBiconjugate G (x, 0)) ≠ ⊤ := by
  have heq : (⨅ x : X, G (x, 0)) = ⨅ x : X, rockafellianBiconjugate G (x, 0) := by
    simp_rw [hbic]
  rcases hdom with ⟨a, ha⟩
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact ne_top_of_le_ne_top ha (iInf_le (fun x : X ↦ G (x, 0)) a)

end BiconjugateSufficiency

/-! ### Intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- A concrete two-scenario family of Rockafellians on $\mathbb{R} \times \mathbb{R}$ with
nonzero perturbation couplings and effective domain $[0, +\infty) \times \mathbb{R}$. -/
def witnessRobustFamily (u : Fin 2) (p : ℝ × ℝ) : EReal :=
  if u = 0 then
    if 0 ≤ p.1 then ((p.1 + p.2 : ℝ) : EReal) else ⊤
  else
    if 0 ≤ p.1 then ((p.1 + 2 * p.2 + 1 : ℝ) : EReal) else ⊤

theorem witnessRobustFamily_def :
    witnessRobustFamily = fun (u : Fin 2) (p : ℝ × ℝ) ↦
      if u = 0 then
        if 0 ≤ p.1 then ((p.1 + p.2 : ℝ) : EReal) else ⊤
      else
        if 0 ≤ p.1 then ((p.1 + 2 * p.2 + 1 : ℝ) : EReal) else ⊤ := by rfl

@[simp, grind =]
theorem witnessRobustFamily_zero (p : ℝ × ℝ) :
    witnessRobustFamily 0 p = if 0 ≤ p.1 then ((p.1 + p.2 : ℝ) : EReal) else ⊤ := by rfl

@[simp, grind =]
theorem witnessRobustFamily_one (p : ℝ × ℝ) :
    witnessRobustFamily 1 p = if 0 ≤ p.1 then ((p.1 + 2 * p.2 + 1 : ℝ) : EReal) else ⊤ := by
  simp [witnessRobustFamily]

private lemma fin_two_cases (u : Fin 2) : u = 0 ∨ u = 1 := by
  rcases eq_or_ne u 0 with rfl | hu
  · exact Or.inl rfl
  · exact Or.inr (Fin.ext (by have := u.isLt; have := Fin.val_ne_of_ne hu; omega))

private lemma witnessAffine_biconjugate_eq (a b : ℝ) :
    rockafellianBiconjugate (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then ((p.1 + a * p.2 + b : ℝ) : EReal)
        else ⊤) =
      fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then ((p.1 + a * p.2 + b : ℝ) : EReal) else ⊤ := by
  refine rockafellianBiconjugate_eq_of_convex_lsc ?_ ?_ ?_
  · have hset :
        realEpigraph (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then ((p.1 + a * p.2 + b : ℝ) : EReal) else ⊤) =
          {q : (ℝ × ℝ) × ℝ | 0 ≤ q.1.1} ∩ {q : (ℝ × ℝ) × ℝ | q.1.1 + a * q.1.2 + b ≤ q.2} := by
      ext ⟨⟨x, y⟩, r⟩
      simp only [mem_realEpigraph_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hx : 0 ≤ x
      · simp only [hx, ↓reduceIte, true_and]; norm_cast
      · simp [hx]
    rw [hset]
    refine Convex.inter ((convex_Ici (0 : ℝ)).linear_preimage
        ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ))) ?_
    have hlin : IsLinearMap ℝ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 + a * q.1.2 - q.2) :=
      (((LinearMap.fst ℝ ℝ ℝ + a • LinearMap.snd ℝ ℝ ℝ).comp
        (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) - LinearMap.snd ℝ (ℝ × ℝ) ℝ).isLinear
    have heq : {q : (ℝ × ℝ) × ℝ | q.1.1 + a * q.1.2 + b ≤ q.2} =
        {q : (ℝ × ℝ) × ℝ | q.1.1 + a * q.1.2 - q.2 ≤ -b} := by
      ext q; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [heq]; exact convex_halfSpace_le hlin (-b)
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    induction r with
    | bot =>
      have hemp : (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then ((p.1 + a * p.2 + b : ℝ) : EReal) else ⊤) ⁻¹'
          Set.Iic ⊥ = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ⟨x, y⟩ hp ↦ ?_
        rw [Set.mem_preimage, Set.mem_Iic] at hp
        by_cases hx : 0 ≤ x
        · simp only [hx, ↓reduceIte] at hp; exact (EReal.coe_ne_bot _) (le_bot_iff.1 hp)
        · simp [hx] at hp
      rw [hemp]; exact isClosed_empty
    | top =>
      have huniv : (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then ((p.1 + a * p.2 + b : ℝ) : EReal) else ⊤) ⁻¹'
          Set.Iic ⊤ = Set.univ := by ext p; simp
      rw [huniv]; exact isClosed_univ
    | coe c =>
      change IsClosed {p : ℝ × ℝ | (if 0 ≤ p.1 then ((p.1 + a * p.2 + b : ℝ) : EReal) else ⊤) ≤
        (c : EReal)}
      have hset : {p : ℝ × ℝ | (if 0 ≤ p.1 then ((p.1 + a * p.2 + b : ℝ) : EReal) else ⊤) ≤
            (c : EReal)} = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 + a * p.2 + b ≤ c} := by
        ext ⟨x, y⟩
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        by_cases hx : 0 ≤ x
        · simp only [hx, ↓reduceIte, true_and]; norm_cast
        · simp [hx]
      rw [hset]
      exact (isClosed_le continuous_const continuous_fst).inter
        (isClosed_le ((continuous_fst.add (continuous_const.mul continuous_snd)).add
          continuous_const) continuous_const)
  · intro ⟨x, y⟩
    by_cases hx : 0 ≤ x
    · simp only [hx, ↓reduceIte]; exact EReal.coe_ne_bot _
    · simp [hx]

private lemma witnessRobustFamily_biconjugate_eq (u : Fin 2) :
    rockafellianBiconjugate (witnessRobustFamily u) = witnessRobustFamily u := by
  rcases fin_two_cases u with rfl | rfl
  · have h0 : witnessRobustFamily 0 =
        fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then ((p.1 + 1 * p.2 + 0 : ℝ) : EReal) else ⊤ := by
      ext p; simp [witnessRobustFamily_zero]
    rw [h0]; exact witnessAffine_biconjugate_eq 1 0
  · have h1 : witnessRobustFamily 1 =
        fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then ((p.1 + 2 * p.2 + 1 : ℝ) : EReal) else ⊤ := by
      ext p; simp [witnessRobustFamily_one]
    rw [h1]; exact witnessAffine_biconjugate_eq 2 1

/-- The two-scenario family `witnessRobustFamily` simultaneously satisfies zero-perturbation
biconjugate infimum equality and finiteness from above, $(\mathfrak{A})$, $(\mathfrak{B})$ with a
nonzero multiplier (while failing for the zero multiplier), robust $S$-procedure validity,
weak*-closed convexity of $\mathcal{F}^\#$ regarding $\{(0, 0)\}$, and non-degenerate perturbation
couplings in every scenario. -/
theorem witnessRobustFamily_joint_nonvacuity :
    ((⨅ x : ℝ, ⨆ u : Fin 2, witnessRobustFamily u (x, 0)) =
        (⨅ x : ℝ, ⨆ u : Fin 2, rockafellianBiconjugate (witnessRobustFamily u) (x, 0)) ∧
      (⨅ x : ℝ, ⨆ u : Fin 2, rockafellianBiconjugate (witnessRobustFamily u) (x, 0)) ≠ ⊤) ∧
    StmtRobA witnessRobustFamily ∧
    StmtRobB witnessRobustFamily ∧
    (∃ (u : Fin 2) (l : WeakDual ℝ ℝ), l ≠ 0 ∧
      ∀ (x y : ℝ), (0 : EReal) ≤ witnessRobustFamily u (x, y) + (l y : EReal)) ∧
    ¬ (∃ u : Fin 2, ∀ (x y : ℝ),
      (0 : EReal) ≤ witnessRobustFamily u (x, y) + ((0 : WeakDual ℝ ℝ) y : EReal)) ∧
    IsValidRobustSProcedure witnessRobustFamily ∧
    IsClosedConvexRegarding (conjEpigraphProj witnessRobustFamily)
      {((0 : WeakDual ℝ ℝ), (0 : ℝ))} ∧
    (∀ u : Fin 2, witnessRobustFamily u (0, 0) ≠ witnessRobustFamily u (0, 1)) := by
  have hH1 :
      (⨅ x : ℝ, ⨆ u : Fin 2, witnessRobustFamily u (x, 0)) =
          (⨅ x : ℝ, ⨆ u : Fin 2, rockafellianBiconjugate (witnessRobustFamily u) (x, 0)) ∧
        (⨅ x : ℝ, ⨆ u : Fin 2, rockafellianBiconjugate (witnessRobustFamily u) (x, 0)) ≠ ⊤ := by
    refine inf_iSup_eq_and_ne_top_of_biconjugate_eq
      (fun u x ↦ congrFun (witnessRobustFamily_biconjugate_eq u) (x, 0)) ⟨0, ?_⟩
    have hle : (⨆ u : Fin 2, witnessRobustFamily u (0, 0)) ≤ ((1 : ℝ) : EReal) := by
      refine iSup_le fun u ↦ ?_
      rcases fin_two_cases u with rfl | rfl
      · simp
      · simp
    exact ne_top_of_le_ne_top (EReal.coe_ne_top 1) hle
  have hA : StmtRobA witnessRobustFamily := by
    rw [stmtRobA_iff]
    intro x
    refine le_trans ?_ (le_iSup (fun u : Fin 2 ↦ witnessRobustFamily u (x, 0)) 0)
    by_cases hx : 0 ≤ x <;> simp [hx]
  have hBnz : ∃ (u : Fin 2) (l : WeakDual ℝ ℝ), l ≠ 0 ∧
      ∀ (x y : ℝ), (0 : EReal) ≤ witnessRobustFamily u (x, y) + (l y : EReal) := by
    let l : WeakDual ℝ ℝ := StrongDual.toWeakDual (-ContinuousLinearMap.id ℝ ℝ)
    refine ⟨0, l, fun hl ↦ ?_, fun x y ↦ ?_⟩
    · have h1 : (-1 : ℝ) = 0 := congrArg (fun f : WeakDual ℝ ℝ ↦ f 1) hl
      norm_num at h1
    · rw [witnessRobustFamily_zero]
      split_ifs with hx
      · change (0 : EReal) ≤ ((x + y : ℝ) : EReal) + ((-y : ℝ) : EReal)
        rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith
      · rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  have hB : StmtRobB witnessRobustFamily := by
    rcases hBnz with ⟨u, l, -, hl⟩; exact stmtRobB_iff.2 ⟨u, l, hl⟩
  have hno0 : ¬ (∃ u : Fin 2, ∀ (x y : ℝ),
      (0 : EReal) ≤ witnessRobustFamily u (x, y) + ((0 : WeakDual ℝ ℝ) y : EReal)) := by
    rintro ⟨u, hu⟩
    have h0 := hu 0 (-1)
    rcases fin_two_cases u with rfl | rfl
    · simp only [witnessRobustFamily_zero, le_refl, ↓reduceIte, zero_add] at h0
      change (0 : EReal) ≤ ((-1 : ℝ) : EReal) + ((0 : ℝ) : EReal) at h0
      norm_cast at h0
    · simp only [witnessRobustFamily_one, le_refl, ↓reduceIte, zero_add] at h0
      change (0 : EReal) ≤ ((2 * -1 + 1 : ℝ) : EReal) + ((0 : ℝ) : EReal) at h0
      norm_cast at h0
  have hval : IsValidRobustSProcedure witnessRobustFamily :=
    (isValidRobustSProcedure_iff_imp).2 (fun _ ↦ hB)
  have hcoup : ∀ u : Fin 2, witnessRobustFamily u (0, 0) ≠ witnessRobustFamily u (0, 1) := by
    intro u
    rcases fin_two_cases u with rfl | rfl
    · simp only [witnessRobustFamily_zero, le_refl, ↓reduceIte, ne_eq]; norm_cast
    · simp only [witnessRobustFamily_one, le_refl, ↓reduceIte, ne_eq]; norm_cast
  exact ⟨hH1, hA, hB, hBnz, hno0, hval, hval.isClosedConvexRegarding_conjEpigraphProj, hcoup⟩

end NonVacuityWitness

end Papers.arxiv_2512_22561

end

end
