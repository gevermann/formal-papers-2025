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
# Robust Generalized $S$-Procedure with Right-Hand-Side Function in $\Gamma(X)$

Dual characterizations of the robust and deterministic generalized $S$-procedures with a proper
convex lower-semicontinuous right-hand-side function $h \in \Gamma(X)$, from Section 4 of N. Dinh,
M. A. Goberna, D. H. Long, and M. Volle, *Robust generalized S-Procedure*, `arXiv:2512.22561v1`.

Given a real locally convex space $X$, a real topological module $Y$, an uncertainty set $U$, a
family of Rockafellians $F_u \colon X \times Y \to \overline{\mathbb{R}}$ ($u \in U$), and a
right-hand-side function $h \in \Gamma(X)$, Section 4 studies the statements
$$(\mathfrak{A}_h)\quad \sup_{u \in U} F_u(x, 0_Y) \ge h(x) \quad \forall x \in X,$$
$$(\mathfrak{B}_h)\quad \forall a' \in \mathrm{dom}\,h^\ast,\; \exists (\bar{u}, \bar{\mu}) \in
  U \times Y^\ast : (F_{\bar{u}})^\ast(a', \bar{\mu}) \le h^\ast(a'),$$
and characterizes validity $(\mathfrak{A}_h) \Longleftrightarrow (\mathfrak{B}_h)$:

1. **Converse implication and validity reductions**: $(\mathfrak{B}_h) \Longrightarrow
   (\mathfrak{A}_h)$ and $(\mathbb{B}_h) \Longrightarrow (\mathbb{A}_h)$ via Fenchel–Moreau
   biconjugation $h^{\ast\ast} = h$, reducing validity to $(\mathfrak{A}_h) \Longrightarrow
   (\mathfrak{B}_h)$ and $(\mathbb{A}_h) \Longrightarrow (\mathbb{B}_h)$, together with equivalence
   against the primal affine-minorant formulation of $(\mathfrak{B}_h)$.
2. **Robust dual RHS characterization**: under $(H_3)$ (perturbed inf-sup biconjugate equality and
   finiteness from above across $\mathrm{dom}\,h^\ast$) and $(H_4)$ (weak*-closed convexity of
   $\mathcal{F}^\#$ regarding $\mathrm{gph}\,h^\ast$), the robust
   $S_{\{F_u\}_{u \in U}}^h$-procedure is valid.
3. **Deterministic specialization and biconjugate sufficiency**: under $(H_5)$ and $(H_6)$
   (weak*-closedness of the deterministic projected conjugate epigraph regarding
   $\mathrm{gph}\,h^\ast$), the deterministic $S_F^h$-procedure is valid; moreover $(H_5)$ and
   $(H_3)$ hold whenever $F(x, 0_Y) = F^{\ast\ast}(x, 0_Y)$ (respectively $F_u(x, 0_Y) =
   (F_u)^{\ast\ast}(x, 0_Y)$) with a point of finiteness at $y = 0_Y$.

## Main declarations

- `Papers.«arxiv-2512.22561».IsProperConvexLsc.isValidRobustSProcedureRHS_iff_stmtRobBhPrimal`
- `Papers.«arxiv-2512.22561».StmtRobBh.stmtRobAh`,
  `Papers.«arxiv-2512.22561».StmtRobBhPrimal.stmtRobAh`,
  `Papers.«arxiv-2512.22561».IsProperConvexLsc.isValidRobustSProcedureRHS_iff_imp`
- `Papers.«arxiv-2512.22561».StmtDetBh.stmtDetAh`,
  `Papers.«arxiv-2512.22561».IsProperConvexLsc.isValidSProcedureRHS_iff_imp`
- `Papers.«arxiv-2512.22561».isValidRobustSProcedureRHS_of_inf_sub_eq_and_isClosedConvexRegarding`
- `Papers.«arxiv-2512.22561».isValidSProcedureRHS_of_inf_sub_eq_and_isClosedRegarding`
- `Papers.«arxiv-2512.22561».inf_iSup_sub_eq_and_ne_top_of_biconjugate_eq`,
  `Papers.«arxiv-2512.22561».inf_sub_eq_and_ne_top_of_biconjugate_eq`

## Source correspondence

- Section 1 (`lines 253–275`) & Lemma 4.1 (`\label{lem:4-1}`, `lines 668–686`, `759–763` of
  `arXiv:2512.22561v1`):
  `Papers.«arxiv-2512.22561».IsProperConvexLsc.isValidRobustSProcedureRHS_iff_stmtRobBhPrimal`,
  `Papers.«arxiv-2512.22561».StmtRobBh.stmtRobAh`,
  `Papers.«arxiv-2512.22561».StmtRobBhPrimal.stmtRobAh`,
  `Papers.«arxiv-2512.22561».IsProperConvexLsc.isValidRobustSProcedureRHS_iff_imp`,
  `Papers.«arxiv-2512.22561».StmtDetBh.stmtDetAh`,
  `Papers.«arxiv-2512.22561».IsProperConvexLsc.isValidSProcedureRHS_iff_imp`.
- Theorem 4.2 (`\label{thm:4-1}`, `lines 695–745` of `arXiv:2512.22561v1`):
  `Papers.«arxiv-2512.22561».isValidRobustSProcedureRHS_of_inf_sub_eq_and_isClosedConvexRegarding`.
- Corollary 4.3 (`\label{cor:4-1}`, `lines 764–791` of `arXiv:2512.22561v1`):
  `Papers.«arxiv-2512.22561».isValidSProcedureRHS_of_inf_sub_eq_and_isClosedRegarding`.
- Remark 2 (`\label{rem:4-1}`, `lines 793–797` of `arXiv:2512.22561v1`):
  `Papers.«arxiv-2512.22561».inf_sub_eq_and_ne_top_of_biconjugate_eq`,
  `Papers.«arxiv-2512.22561».inf_iSup_sub_eq_and_ne_top_of_biconjugate_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22561

/-! ### Converse implications $(\mathfrak{B}_h) \Longrightarrow (\mathfrak{A}_h)$ and validity -/

section PrimalEquivalence

variable {U X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- For $h \in \Gamma(X)$, validity of the robust $S_{\{F_u\}_{u \in U}}^h$-procedure is equivalent
to $(\mathfrak{A}_h) \Longleftrightarrow (\mathfrak{B}_h)$ in primal affine-minorant form. -/
theorem IsProperConvexLsc.isValidRobustSProcedureRHS_iff_stmtRobBhPrimal
    {F : U → X × Y → EReal} {h : X → EReal} (hh : IsProperConvexLsc h) :
    IsValidRobustSProcedureRHS F h ↔ (StmtRobAh F h ↔ StmtRobBhPrimal F h) := by
  rw [isValidRobustSProcedureRHS_iff, hh.stmtRobBh_iff_stmtRobBhPrimal]

end PrimalEquivalence

section ConverseRobust

variable {U X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- For $h \in \Gamma(X)$ on a real locally convex space $X$, statement $(\mathfrak{B}_h)$ implies
statement $(\mathfrak{A}_h)$. -/
theorem StmtRobBh.stmtRobAh {F : U → X × Y → EReal} {h : X → EReal}
    (hh : IsProperConvexLsc h) : StmtRobBh F h → StmtRobAh F h := by
  intro hB
  rw [stmtRobAh_iff]
  intro x
  rw [← hh.primalBiconjugate_eq, primalBiconjugate_apply]
  refine iSup_le fun a' ↦ ?_
  by_cases ha' : a' ∈ effectiveDomain (primalConjugate h)
  · rcases stmtRobBh_iff.1 hB a' ha' with ⟨u, μ, hμ⟩
    have h1 :
        (a' x : EReal) - primalConjugate h a' ≤
          ((a' x + μ 0 : ℝ) : EReal) - rockafellianConjugate (F u) (a', μ) := by
      simp only [map_zero, add_zero]
      exact EReal.sub_le_sub le_rfl hμ
    have h2 :
        ((a' x + μ 0 : ℝ) : EReal) - rockafellianConjugate (F u) (a', μ) ≤
          rockafellianBiconjugate (F u) (x, 0) :=
      sub_le_rockafellianBiconjugate (F u) (a', μ) (x, 0)
    exact (h1.trans h2).trans
      ((rockafellianBiconjugate_le (F u) (x, 0)).trans
        (le_iSup (fun u' : U ↦ F u' (x, 0)) u))
  · rw [mem_effectiveDomain_iff_ne_top, not_not] at ha'
    rw [ha', EReal.sub_top]
    exact bot_le

/-- For $h \in \Gamma(X)$ on a real locally convex space $X$, the primal affine-minorant form of
$(\mathfrak{B}_h)$ implies $(\mathfrak{A}_h)$. -/
theorem StmtRobBhPrimal.stmtRobAh {F : U → X × Y → EReal} {h : X → EReal}
    (hh : IsProperConvexLsc h) : StmtRobBhPrimal F h → StmtRobAh F h :=
  fun hBp ↦ (hh.stmtRobBh_iff_stmtRobBhPrimal.2 hBp).stmtRobAh hh

/-- For $h \in \Gamma(X)$ on a real locally convex space $X$, the robust
$S_{\{F_u\}_{u \in U}}^h$-procedure is valid if and only if
$(\mathfrak{A}_h) \Longrightarrow (\mathfrak{B}_h)$. -/
theorem IsProperConvexLsc.isValidRobustSProcedureRHS_iff_imp
    {F : U → X × Y → EReal} {h : X → EReal} (hh : IsProperConvexLsc h) :
    IsValidRobustSProcedureRHS F h ↔ (StmtRobAh F h → StmtRobBh F h) := by
  rw [isValidRobustSProcedureRHS_iff]
  exact ⟨Iff.mp, fun h ↦ ⟨h, StmtRobBh.stmtRobAh hh⟩⟩

end ConverseRobust

section ConverseDeterministic

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- For $h \in \Gamma(X)$ on a real locally convex space $X$, deterministic statement
$(\mathbb{B}_h)$ implies statement $(\mathbb{A}_h)$. -/
theorem StmtDetBh.stmtDetAh {G : X × Y → EReal} {h : X → EReal}
    (hh : IsProperConvexLsc h) : StmtDetBh G h → StmtDetAh G h := by
  intro hB
  exact (stmtRobAh_const_iff (U := Unit)).1
    (((stmtRobBh_const_iff (U := Unit)).2 hB).stmtRobAh hh)

/-- For $h \in \Gamma(X)$ on a real locally convex space $X$, the deterministic $S_G^h$-procedure
is valid if and only if $(\mathbb{A}_h) \Longrightarrow (\mathbb{B}_h)$. -/
theorem IsProperConvexLsc.isValidSProcedureRHS_iff_imp
    {G : X × Y → EReal} {h : X → EReal} (hh : IsProperConvexLsc h) :
    IsValidSProcedureRHS G h ↔ (StmtDetAh G h → StmtDetBh G h) := by
  rw [isValidSProcedureRHS_iff]
  exact ⟨Iff.mp, fun h ↦ ⟨h, StmtDetBh.stmtDetAh hh⟩⟩

end ConverseDeterministic

/-! ### Robust dual characterization with right-hand-side function -/

section RobustRHSCharacterization

variable {U X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- On a real locally convex space $X$, if $h \in \Gamma(X)$, for every
$a' \in \mathrm{dom}\,h^\ast$ the linearly tilted zero-perturbation infimum satisfies
$\inf_{x \in X} (\sup_{u \in U} F_u(x, 0_Y) - \langle a', x \rangle) =
\inf_{x \in X} (\sup_{u \in U} (F_u)^{\ast\ast}(x, 0_Y) - \langle a', x \rangle) \neq +\infty$,
and $\mathcal{F}^\#$ is weak*-closed convex regarding $\mathrm{gph}\,h^\ast$, then the robust
$S_{\{F_u\}_{u \in U}}^h$-procedure is valid. -/
theorem isValidRobustSProcedureRHS_of_inf_sub_eq_and_isClosedConvexRegarding
    {F : U → X × Y → EReal} {h : X → EReal}
    (hh : IsProperConvexLsc h)
    (hH3 : ∀ a' ∈ effectiveDomain (primalConjugate h),
      (⨅ x : X, ((⨆ u : U, F u (x, 0)) - (a' x : EReal))) =
          (⨅ x : X, ((⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) - (a' x : EReal))) ∧
        (⨅ x : X, ((⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) - (a' x : EReal))) ≠ ⊤)
    (hH4 : IsClosedConvexRegarding (conjEpigraphProj F) (realGraph (primalConjugate h))) :
    IsValidRobustSProcedureRHS F h := by
  rw [hh.isValidRobustSProcedureRHS_iff_imp]
  intro hAh
  rw [stmtRobBh_iff]
  intro a' ha'
  have hneg_iInf (g : X → EReal) : (⨆ x : X, -g x) = -(⨅ x : X, g x) := by
    refine le_antisymm (iSup_le fun x ↦ EReal.neg_le_neg_iff.2 (iInf_le g x)) ?_
    rw [EReal.neg_le]
    exact le_iInf fun x ↦ EReal.neg_le.2 (le_iSup (fun x' ↦ -g x') x)
  have hq_eq :
      primalConjugate (dualConjugate (robustDualObj F)) a' =
        ⨆ x : X, ((a' x : EReal) - ⨆ u : U, F u (x, 0)) := by
    rw [primalConjugate_apply]
    simp_rw [dualConjugate_robustDualObj_apply, ← EReal.neg_sub_coe]
    rw [hneg_iInf, ← (hH3 a' ha').1, ← hneg_iInf]
  have hq_le : primalConjugate (dualConjugate (robustDualObj F)) a' ≤ primalConjugate h a' := by
    rw [hq_eq, primalConjugate_apply]
    exact iSup_mono fun x ↦ EReal.sub_le_sub le_rfl (stmtRobAh_iff.1 hAh x)
  set r : ℝ := (primalConjugate h a').toReal
  have hr : (r : EReal) = primalConjugate h a' :=
    EReal.coe_toReal (mem_effectiveDomain_iff_ne_top.1 ha') (hh.primalConjugate_ne_bot a')
  have hmem_epi :
      (a', r) ∈ realEpigraph (primalConjugate (dualConjugate (robustDualObj F))) := by
    rw [mem_realEpigraph_iff, hr]
    exact hq_le
  have hdom : (effectiveDomain (dualConjugate (robustDualObj F))).Nonempty := by
    have hex : ∃ x₀ : X,
        ((⨆ u : U, rockafellianBiconjugate (F u) (x₀, 0)) - (a' x₀ : EReal)) ≠ ⊤ := by
      by_contra! hall
      exact (hH3 a' ha').2 (iInf_eq_top.2 hall)
    rcases hex with ⟨x₀, hx₀⟩
    refine ⟨x₀, ?_⟩
    rw [effectiveDomain_dualConjugate_robustDualObj, Set.mem_ofPred_eq]
    refine lt_top_iff_ne_top.2 fun htop ↦ hx₀ ?_
    rw [htop, EReal.top_sub_coe]
  rw [realEpigraph_primalConjugate_dualConjugate_eq_closure_convexHull hdom] at hmem_epi
  have hmem_gph : (a', r) ∈ realGraph (primalConjugate h) :=
    mem_realGraph_iff.2 hr.symm
  have hmem_proj : (a', r) ∈ conjEpigraphProj F :=
    isClosedConvexRegarding_iff_subset.1 hH4 ⟨hmem_epi, hmem_gph⟩
  rcases mem_conjEpigraphProj_iff.1 hmem_proj with ⟨u, μ, hμ⟩
  rw [hr] at hμ
  exact ⟨u, μ, hμ⟩

end RobustRHSCharacterization

/-! ### Deterministic specialization with right-hand-side function -/

section DeterministicRHSCharacterization

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- On a real locally convex space $X$, if $h \in \Gamma(X)$, for every
$a' \in \mathrm{dom}\,h^\ast$ the linearly tilted zero-perturbation infimum satisfies
$\inf_{x \in X} (G(x, 0_Y) - \langle a', x \rangle) =
\inf_{x \in X} (G^{\ast\ast}(x, 0_Y) - \langle a', x \rangle) \neq +\infty$, and the deterministic
projected conjugate epigraph of $G$ is weak*-closed regarding $\mathrm{gph}\,h^\ast$, then the
deterministic $S_G^h$-procedure is valid. -/
theorem isValidSProcedureRHS_of_inf_sub_eq_and_isClosedRegarding
    {G : X × Y → EReal} {h : X → EReal}
    (hh : IsProperConvexLsc h)
    (hH5 : ∀ a' ∈ effectiveDomain (primalConjugate h),
      (⨅ x : X, (G (x, 0) - (a' x : EReal))) =
          (⨅ x : X, (rockafellianBiconjugate G (x, 0) - (a' x : EReal))) ∧
        (⨅ x : X, (rockafellianBiconjugate G (x, 0) - (a' x : EReal))) ≠ ⊤)
    (hH6 : IsClosedRegarding (detConjEpigraphProj G) (realGraph (primalConjugate h))) :
    IsValidSProcedureRHS G h := by
  have hH3 : ∀ a' ∈ effectiveDomain (primalConjugate h),
      (⨅ x : X, ((⨆ _ : Unit, G (x, 0)) - (a' x : EReal))) =
          (⨅ x : X, ((⨆ _ : Unit, rockafellianBiconjugate G (x, 0)) - (a' x : EReal))) ∧
        (⨅ x : X, ((⨆ _ : Unit, rockafellianBiconjugate G (x, 0)) - (a' x : EReal))) ≠ ⊤ := by
    intro a' ha'
    simpa [ciSup_unique] using hH5 a' ha'
  have hH4 :
      IsClosedConvexRegarding (conjEpigraphProj (fun _ : Unit ↦ G))
        (realGraph (primalConjugate h)) := by
    rw [conjEpigraphProj_unique_eq,
      Convex.isClosedConvexRegarding_iff_isClosedRegarding (convex_detConjEpigraphProj G)]
    exact hH6
  exact (isValidRobustSProcedureRHS_unique_iff (U := Unit)).1
    (isValidRobustSProcedureRHS_of_inf_sub_eq_and_isClosedConvexRegarding hh hH3 hH4)

end DeterministicRHSCharacterization

/-! ### Biconjugate sufficiency for tilted zero-perturbation infimum equality -/

section BiconjugateSufficiencyRobust

variable {U X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- If $F_u(x, 0_Y) = (F_u)^{\ast\ast}(x, 0_Y)$ for all $(u, x) \in U \times X$ and
$\sup_{u \in U} F_u(a, 0_Y) \neq +\infty$ for some $a \in X$, then for every
$a' \in \mathrm{dom}\,h^\ast$ one has
$\inf_{x \in X} (\sup_{u \in U} F_u(x, 0_Y) - \langle a', x \rangle) =
\inf_{x \in X} (\sup_{u \in U} (F_u)^{\ast\ast}(x, 0_Y) - \langle a', x \rangle) \neq +\infty$. -/
theorem inf_iSup_sub_eq_and_ne_top_of_biconjugate_eq
    {F : U → X × Y → EReal} {h : X → EReal}
    (hbic : ∀ (u : U) (x : X), F u (x, 0) = rockafellianBiconjugate (F u) (x, 0))
    (hdom : ∃ a : X, (⨆ u : U, F u (a, 0)) ≠ ⊤) :
    ∀ a' ∈ effectiveDomain (primalConjugate h),
      (⨅ x : X, ((⨆ u : U, F u (x, 0)) - (a' x : EReal))) =
          (⨅ x : X, ((⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) - (a' x : EReal))) ∧
        (⨅ x : X, ((⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) - (a' x : EReal))) ≠ ⊤ := by
  rcases hdom with ⟨a, ha⟩
  intro a' _
  have heq :
      (⨅ x : X, ((⨆ u : U, F u (x, 0)) - (a' x : EReal))) =
        ⨅ x : X, ((⨆ u : U, rockafellianBiconjugate (F u) (x, 0)) - (a' x : EReal)) := by
    simp_rw [← hbic]
  refine ⟨heq, ?_⟩
  rw [← heq]
  have hsub : (⨆ u : U, F u (a, 0)) - (a' a : EReal) ≠ ⊤ := by
    induction hFa : (⨆ u : U, F u (a, 0)) with
    | bot => simp
    | top => exact absurd hFa ha
    | coe c =>
      rw [← EReal.coe_sub]
      exact EReal.coe_ne_top _
  exact ne_top_of_le_ne_top hsub (iInf_le (fun x : X ↦ (⨆ u : U, F u (x, 0)) - (a' x : EReal)) a)

end BiconjugateSufficiencyRobust

section BiconjugateSufficiencyDeterministic

variable {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- If $G(x, 0_Y) = G^{\ast\ast}(x, 0_Y)$ for all $x \in X$ and $G(a, 0_Y) \neq +\infty$ for some
$a \in X$, then for every $a' \in \mathrm{dom}\,h^\ast$ one has
$\inf_{x \in X} (G(x, 0_Y) - \langle a', x \rangle) =
\inf_{x \in X} (G^{\ast\ast}(x, 0_Y) - \langle a', x \rangle) \neq +\infty$. -/
theorem inf_sub_eq_and_ne_top_of_biconjugate_eq
    {G : X × Y → EReal} {h : X → EReal}
    (hbic : ∀ x : X, G (x, 0) = rockafellianBiconjugate G (x, 0))
    (hdom : ∃ a : X, G (a, 0) ≠ ⊤) :
    ∀ a' ∈ effectiveDomain (primalConjugate h),
      (⨅ x : X, (G (x, 0) - (a' x : EReal))) =
          (⨅ x : X, (rockafellianBiconjugate G (x, 0) - (a' x : EReal))) ∧
        (⨅ x : X, (rockafellianBiconjugate G (x, 0) - (a' x : EReal))) ≠ ⊤ := by
  rcases hdom with ⟨a, ha⟩
  intro a' _
  have heq :
      (⨅ x : X, (G (x, 0) - (a' x : EReal))) =
        ⨅ x : X, (rockafellianBiconjugate G (x, 0) - (a' x : EReal)) := by
    simp_rw [← hbic]
  refine ⟨heq, ?_⟩
  rw [← heq]
  have hsub : G (a, 0) - (a' a : EReal) ≠ ⊤ := by
    induction hGa : G (a, 0) with
    | bot => simp
    | top => exact absurd hGa ha
    | coe c =>
      rw [← EReal.coe_sub]
      exact EReal.coe_ne_top _
  exact ne_top_of_le_ne_top hsub (iInf_le (fun x : X ↦ G (x, 0) - (a' x : EReal)) a)

end BiconjugateSufficiencyDeterministic

end Papers.arxiv_2512_22561

end

end
