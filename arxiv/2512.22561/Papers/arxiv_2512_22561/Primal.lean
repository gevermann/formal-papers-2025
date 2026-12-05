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

public import Papers.arxiv_2512_22561.ConjugateCalculus

/-!
# Primal Characterization of the Robust Generalized $S$-Procedure

Formalization of Section 2 of N. Dinh, M. A. Goberna, D. H. Long, and M. Volle,
*Robust generalized S-Procedure*, `arXiv:2512.22561v1`.

For a decision set $X$, an uncertainty set $U$, a real locally convex topological vector space $Y$,
and a family of Rockafellians $F_u \colon X \times Y \to \overline{\mathbb{R}}$ ($u \in U$), this
module establishes geometric cone characterizations of the deterministic statements $(\mathbb{A})$
and $(\mathbb{B})$, the primal characterization of the robust $S_{\{F_u\}_{u \in U}}$-procedure,
and its deterministic corollaries via relative closedness and closed-convexity regarding
$\{(0_Y, -1)\}$.

## Main declarations

- **Lemma 2.1**: `Papers.«arxiv-2512.22561».stmtDetA_iff_notMem_posCone`,
  `Papers.«arxiv-2512.22561».stmtDetA_iff_notMem_nonnegCone`,
  `Papers.«arxiv-2512.22561».notMem_posCone_epigraphProj_iff_notMem_nonnegCone`,
  `Papers.«arxiv-2512.22561».tfae_stmtDetA_epigraphProj`
- **Lemma 2.2**: `Papers.«arxiv-2512.22561».stmtDetB_iff_notMem_closure_convexHull_nonnegCone`
- **Theorem 2.3 (repaired equivalence, literal forward direction, conditional literal equivalence,
  and counterexample to literal converse)**:
  `Papers.«arxiv-2512.22561».isValidRobustSProcedure_iff_notMem_sdiff_epigraphProj_iSup`,
  `Papers.«arxiv-2512.22561».IsValidRobustSProcedure.notMem_sdiff_iInter_epigraphProj`,
  `Papers.«arxiv-2512.22561».isValidRobustSProcedure_iff_notMem_sdiff_iInter_of_epigraphProj_eq`,
  `Papers.«arxiv-2512.22561».affineSplitFamily`,
  `Papers.«arxiv-2512.22561».not_iff_iInter_epigraphProj_affineSplitFamily`
- **Corollary 2.4**: `Papers.«arxiv-2512.22561».isValidSProcedure_iff_isClosedConvexRegarding`
- **Corollary 2.5**:
  `Papers.«arxiv-2512.22561».isValidSProcedure_iff_isClosedRegarding_of_convex_closure`
- **Non-degenerate positive witness**: `Papers.«arxiv-2512.22561».witnessPrimal`,
  `Papers.«arxiv-2512.22561».isValidRobustSProcedure_witnessPrimal`,
  `Papers.«arxiv-2512.22561».exists_nonzero_multiplier_witnessPrimal`,
  `Papers.«arxiv-2512.22561».notMem_sdiff_epigraphProj_iSup_witnessPrimal`

## Source correspondence

- Lemma 2.1 (`\label{lem:2-1}`, `lines 319–344`):
  `Papers.«arxiv-2512.22561».stmtDetA_iff_notMem_posCone`,
  `Papers.«arxiv-2512.22561».stmtDetA_iff_notMem_nonnegCone`,
  `Papers.«arxiv-2512.22561».notMem_posCone_epigraphProj_iff_notMem_nonnegCone`,
  `Papers.«arxiv-2512.22561».tfae_stmtDetA_epigraphProj`.
- Lemma 2.2 (`\label{lem:2-2}`, `lines 349–392`):
  `Papers.«arxiv-2512.22561».stmtDetB_iff_notMem_closure_convexHull_nonnegCone`.
- Theorem 2.3 (`\label{thm:2-1}`, `lines 394–453`):
  `Papers.«arxiv-2512.22561».isValidRobustSProcedure_iff_notMem_sdiff_epigraphProj_iSup`,
  `Papers.«arxiv-2512.22561».IsValidRobustSProcedure.notMem_sdiff_iInter_epigraphProj`,
  `Papers.«arxiv-2512.22561».isValidRobustSProcedure_iff_notMem_sdiff_iInter_of_epigraphProj_eq`,
  `Papers.«arxiv-2512.22561».not_iff_iInter_epigraphProj_affineSplitFamily`.
- Corollary 2.4 (`\label{cor:2-1}`, `lines 461–484`):
  `Papers.«arxiv-2512.22561».isValidSProcedure_iff_isClosedConvexRegarding`.
- Corollary 2.5 (`\label{cor:2-2}`, `lines 486–505`):
  `Papers.«arxiv-2512.22561».isValidSProcedure_iff_isClosedRegarding_of_convex_closure`.

## Formalization notes

See `Papers/arxiv-2512.22561/README.md` (`## Formalization Notes`). In the proof of Theorem 2.3
(`2025_03_25_Robust_generalized_S-procedure_DLGV_.tex:415–419` and `438–445` of
`arXiv:2512.22561v1`), setting $G = \sup_{u \in U} F_u$, the paper writes
$\mathcal{G} = \bigcap_{u \in U} \mathcal{F}_u$, where
$\mathcal{G} = \{(y, r) \in Y \times \mathbb{R} : \exists x \in X,\; \sup_{u \in U} F_u(x, y) \le
r\}$ and $\mathcal{F}_u = \{(y, r) \in Y \times \mathbb{R} : \exists x \in X,\; F_u(x, y) \le r\}$.
In general, the projection of an intersection of epigraphs is only contained in the intersection of
their projections: $\mathcal{G} \subseteq \bigcap_{u \in U} \mathcal{F}_u$ (since $\exists x\;
\forall u$ is stronger than $\forall u\; \exists x$). Consequently:

1. Replacing $\mathbb{R}_+ \bigcap_{u \in U} \mathcal{F}_u$ by $\mathbb{R}_+ \mathcal{G}$ yields an
   exact equivalence (`isValidRobustSProcedure_iff_notMem_sdiff_epigraphProj_iSup`).
2. The literal forward implication `(i) → (ii)` holds unconditionally because
   $\mathbb{R}_+ \mathcal{G} \subseteq \mathbb{R}_+ \bigcap_{u \in U} \mathcal{F}_u$
   (`IsValidRobustSProcedure.notMem_sdiff_iInter_epigraphProj`).
3. The literal converse `(ii) → (i)` does not hold in general, even for continuous affine proper
   functions on $X = \mathbb{R}$, $Y = \mathbb{R}$, $U = \{0, 1\}$, as witnessed by
   `affineSplitFamily`: $F_0(x, y) = x$ and $F_1(x, y) = 1 - x$ satisfy
   $\mathcal{F}_0 = \mathcal{F}_1 = \mathbb{R}^2$ (so literal `(ii)` holds), while
   $\sup_u F_u(x, 0) = \max(x, 1 - x) \ge 1/2 > 0$ and neither $F_0$ nor $F_1$ admits a multiplier
   $\lambda \in \mathbb{R}^\ast$ (`not_iff_iInter_epigraphProj_affineSplitFamily`).
4. Whenever $\mathcal{G} = \bigcap_{u \in U} \mathcal{F}_u$ (in particular when $|U| = 1$, as used
   in Corollaries 2.4 and 2.5), the literal equivalence holds
   (`isValidRobustSProcedure_iff_notMem_sdiff_iInter_of_epigraphProj_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22561

/-! ### Cone characterization of statement $(\mathbb{A})$ -/

section ConeCharacterizationA

variable {X Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Statement $(\mathbb{A})$ for $G \colon X \times Y \to \overline{\mathbb{R}}$ holds if and only
if $(0_Y, -1) \notin \mathbb{R}_+^\ast \mathcal{G}$. -/
theorem stmtDetA_iff_notMem_posCone {G : X × Y → EReal} :
    StmtDetA G ↔ ((0 : Y), (-1 : ℝ)) ∉ posCone (epigraphProj G) := by
  rw [← not_iff_not, not_not, stmtDetA_iff, not_forall]
  simp only [not_le, mem_posCone_iff, mem_epigraphProj_iff]
  constructor
  · rintro ⟨x, hx⟩
    cases hG : G (x, 0) with
    | bot =>
      refine ⟨1, zero_lt_one, (0, -1), ⟨x, ?_⟩, one_smul ℝ _⟩
      rw [hG]
      exact bot_le
    | coe r =>
      rw [hG, EReal.coe_neg'] at hx
      have hr : 0 < -r := neg_pos.2 hx
      refine ⟨(-r)⁻¹, inv_pos.2 hr, (0, r), ⟨x, ?_⟩, ?_⟩
      · rw [hG]
      · ext
        · simp
        · simp only [Prod.smul_snd, smul_eq_mul, inv_neg, neg_mul, inv_mul_cancel₀ hx.ne]
    | top =>
      rw [hG] at hx
      exact absurd hx (not_lt_of_ge le_top)
  · rintro ⟨θ, hθ, ⟨y, r⟩, ⟨x, hx⟩, hEq⟩
    have hy : y = 0 := by
      have h1 : θ • y = 0 := congrArg Prod.fst hEq
      exact (smul_eq_zero.1 h1).resolve_left hθ.ne'
    have hr : r < 0 := by
      have h2 : θ * r = -1 := congrArg Prod.snd hEq
      nlinarith
    subst hy
    refine ⟨x, hx.trans_lt ?_⟩
    exact EReal.coe_neg'.2 hr

/-- $(0_Y, -1)$ lies outside $\mathbb{R}_+^\ast \mathcal{G}$ if and only if $(0_Y, -1)$ lies
outside $\mathbb{R}_+ \mathcal{G}$. -/
theorem notMem_posCone_epigraphProj_iff_notMem_nonnegCone {G : X × Y → EReal} :
    ((0 : Y), (-1 : ℝ)) ∉ posCone (epigraphProj G) ↔
      ((0 : Y), (-1 : ℝ)) ∉ nonnegCone (epigraphProj G) := by
  have hne : ((0 : Y), (-1 : ℝ)) ≠ (0 : Y × ℝ) := by
    intro h
    have h2 : (-1 : ℝ) = 0 := congrArg Prod.snd h
    norm_num at h2
  exact not_congr (mem_nonnegCone_iff_mem_posCone_of_ne_zero hne).symm

/-- Statement $(\mathbb{A})$ for $G \colon X \times Y \to \overline{\mathbb{R}}$ holds if and only
if $(0_Y, -1) \notin \mathbb{R}_+ \mathcal{G}$. -/
theorem stmtDetA_iff_notMem_nonnegCone {G : X × Y → EReal} :
    StmtDetA G ↔ ((0 : Y), (-1 : ℝ)) ∉ nonnegCone (epigraphProj G) :=
  stmtDetA_iff_notMem_posCone.trans notMem_posCone_epigraphProj_iff_notMem_nonnegCone

/-- Statement $(\mathbb{A})$, $(0_Y, -1) \notin \mathbb{R}_+^\ast \mathcal{G}$, and
$(0_Y, -1) \notin \mathbb{R}_+ \mathcal{G}$ are mutually equivalent. -/
theorem tfae_stmtDetA_epigraphProj (G : X × Y → EReal) :
    List.TFAE
      [StmtDetA G,
       ((0 : Y), (-1 : ℝ)) ∉ posCone (epigraphProj G),
       ((0 : Y), (-1 : ℝ)) ∉ nonnegCone (epigraphProj G)] := by
  tfae_have 1 ↔ 2 := stmtDetA_iff_notMem_posCone
  tfae_have 2 ↔ 3 := notMem_posCone_epigraphProj_iff_notMem_nonnegCone
  tfae_finish

end ConeCharacterizationA

/-! ### Closed convex cone characterization of statement $(\mathbb{B})$ -/

section ConeCharacterizationB

variable {X Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- On a real locally convex topological vector space $Y$, statement $(\mathbb{B})$ for
$G \colon X \times Y \to \overline{\mathbb{R}}$ holds if and only if
$(0_Y, -1) \notin \overline{\mathrm{co}}(\mathbb{R}_+ \mathcal{G})$. -/
theorem stmtDetB_iff_notMem_closure_convexHull_nonnegCone {G : X × Y → EReal} :
    StmtDetB G ↔ ((0 : Y), (-1 : ℝ)) ∉ closure (convexHull ℝ (nonnegCone (epigraphProj G))) := by
  constructor
  · intro hB
    rw [stmtDetB_iff] at hB
    rcases hB with ⟨l, hl⟩
    let H : Set (Y × ℝ) := {p : Y × ℝ | 0 ≤ p.2 + l p.1}
    have hH_sub : nonnegCone (epigraphProj G) ⊆ H := by
      rintro p hp
      rw [mem_nonnegCone_iff] at hp
      rcases hp with ⟨θ, hθ, ⟨y, r⟩, hyr, rfl⟩
      rw [mem_epigraphProj_iff] at hyr
      rcases hyr with ⟨x, hx⟩
      have h0 : (0 : EReal) ≤ ((r + l y : ℝ) : EReal) := by
        rw [EReal.coe_add]
        exact (hl x y).trans (add_le_add_left hx (l y : EReal))
      have hry : 0 ≤ r + l y := EReal.coe_nonneg.1 h0
      change 0 ≤ θ * r + l (θ • y)
      rw [map_smul, smul_eq_mul, ← mul_add]
      exact mul_nonneg hθ hry
    have hH_conv : Convex ℝ H := by
      rintro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ a b ha hb _
      change 0 ≤ (a * r₁ + b * r₂) + l (a • y₁ + b • y₂)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : 0 ≤ r₁ + l y₁ := h₁
      have h2 : 0 ≤ r₂ + l y₂ := h₂
      nlinarith
    have hH_closed : IsClosed H :=
      isClosed_Ici.preimage (continuous_snd.add ((map_continuous l).comp continuous_fst))
    have hK_sub : closure (convexHull ℝ (nonnegCone (epigraphProj G))) ⊆ H :=
      hH_closed.closure_subset_iff.2 (convexHull_min hH_sub hH_conv)
    intro hmem
    have h01 : 0 ≤ (-1 : ℝ) + l (0 : Y) := hK_sub hmem
    rw [map_zero, add_zero] at h01
    linarith
  · intro hnotMem
    by_cases hne : (epigraphProj G).Nonempty
    · set K : Set (Y × ℝ) := closure (convexHull ℝ (nonnegCone (epigraphProj G)))
      have hK_conv : Convex ℝ K := (convex_convexHull ℝ _).closure
      have hK_closed : IsClosed K := isClosed_closure
      obtain ⟨f, u, hfK, hfu⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hnotMem
      let μ : WeakDual ℝ Y := StrongDual.toWeakDual (f.comp (ContinuousLinearMap.inl ℝ Y ℝ))
      let s : ℝ := f (0, 1)
      have hf_eq : ∀ (y : Y) (r : ℝ), f (y, r) = μ y + r * s := by
        intro y r
        have hdecomp : (y, r) = (y, (0 : ℝ)) + r • ((0 : Y), (1 : ℝ)) := by
          ext <;> simp
        rw [hdecomp, map_add, map_smul, smul_eq_mul]
        rfl
      have h0K : (0 : Y × ℝ) ∈ K :=
        subset_closure (subset_convexHull ℝ _ (zero_mem_nonnegCone_of_nonempty hne))
      have hu_pos : 0 < u := by
        have h0 := hfK 0 h0K
        rwa [map_zero] at h0
      have hs_neg : s < 0 := by
        have h01 := hf_eq 0 (-1)
        rw [map_zero, zero_add, neg_one_mul] at h01
        linarith
      have hle_zero : ∀ (y : Y) (r : ℝ), (y, r) ∈ epigraphProj G → μ y + r * s ≤ 0 := by
        intro y r hyr
        by_contra hnot
        have hpos : 0 < μ y + r * s := lt_of_not_ge hnot
        set θ : ℝ := u / (μ y + r * s)
        have hθ_nonneg : 0 ≤ θ := div_nonneg hu_pos.le hpos.le
        have hθ_mem : θ • (y, r) ∈ K :=
          subset_closure (subset_convexHull ℝ _
            (mem_nonnegCone_iff.2 ⟨θ, hθ_nonneg, (y, r), hyr, rfl⟩))
        have hlt : f (θ • (y, r)) < u := hfK _ hθ_mem
        rw [map_smul, smul_eq_mul, hf_eq y r] at hlt
        have heq : θ * (μ y + r * s) = u := div_mul_cancel₀ u hpos.ne'
        linarith
      have hge_add : ∀ (y : Y) (r : ℝ), (y, r) ∈ epigraphProj G → 0 ≤ r + (s⁻¹ • μ) y := by
        intro y r hyr
        have hle := hle_zero y r hyr
        have hmul : 0 ≤ s⁻¹ * (μ y + r * s) :=
          mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 hs_neg.le) hle
        have hsmul : (s⁻¹ • μ) y = s⁻¹ * μ y := by simp
        have hcalc : s⁻¹ * (μ y + r * s) = r + (s⁻¹ • μ) y := by
          rw [hsmul, mul_add, mul_left_comm, inv_mul_cancel₀ hs_neg.ne, mul_one, add_comm]
        linarith
      rw [stmtDetB_iff]
      refine ⟨s⁻¹ • μ, fun x y ↦ ?_⟩
      cases hG : G (x, y) with
      | top =>
        rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
      | coe r =>
        have hyr : (y, r) ∈ epigraphProj G := mem_epigraphProj_iff.2 ⟨x, hG.le⟩
        rw [← EReal.coe_add]
        exact EReal.coe_nonneg.2 (hge_add y r hyr)
      | bot =>
        exfalso
        let r : ℝ := -((s⁻¹ • μ) y) - 1
        have hyr : (y, r) ∈ epigraphProj G :=
          mem_epigraphProj_iff.2 ⟨x, by rw [hG]; exact bot_le⟩
        have hge := hge_add y r hyr
        have hr_eq : r + (s⁻¹ • μ) y = -1 := by ring
        linarith
    · rw [Set.not_nonempty_iff_eq_empty, epigraphProj_eq_empty_iff,
        effectiveDomain_eq_empty_iff] at hne
      rw [stmtDetB_iff]
      refine ⟨0, fun x y ↦ ?_⟩
      rw [hne (x, y)]
      simp

end ConeCharacterizationB

/-! ### Primal characterization of the robust $S$-procedure -/

section PrimalCharacterization

variable {U X Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- On a real locally convex topological vector space $Y$, the robust
$S_{\{F_u\}_{u \in U}}$-procedure is valid if and only if
$(0_Y, -1) \notin \left(\bigcap_{u \in U} \overline{\mathrm{co}}(\mathbb{R}_+ \mathcal{F}_u)\right)
\setminus \mathbb{R}_+ \mathcal{G}$, where $G = \sup_{u \in U} F_u$. -/
theorem isValidRobustSProcedure_iff_notMem_sdiff_epigraphProj_iSup {F : U → X × Y → EReal} :
    IsValidRobustSProcedure F ↔
      ((0 : Y), (-1 : ℝ)) ∉
        (⋂ u : U, closure (convexHull ℝ (nonnegCone (epigraphProj (F u))))) \
          nonnegCone (epigraphProj (fun p ↦ ⨆ u : U, F u p)) := by
  rw [isValidRobustSProcedure_iff_imp, Set.mem_sdiff, not_and, not_not]
  have hA : StmtRobA F ↔
      ((0 : Y), (-1 : ℝ)) ∉ nonnegCone (epigraphProj (fun p ↦ ⨆ u : U, F u p)) := by
    have hEq : StmtRobA F ↔ StmtDetA (fun p ↦ ⨆ u : U, F u p) := by
      rw [stmtRobA_iff, stmtDetA_iff]
    exact hEq.trans stmtDetA_iff_notMem_nonnegCone
  have hB : StmtRobB F ↔
      ((0 : Y), (-1 : ℝ)) ∉ ⋂ u : U, closure (convexHull ℝ (nonnegCone (epigraphProj (F u)))) := by
    rw [stmtRobB_iff_exists_stmtDetB, Set.mem_iInter, not_forall]
    exact exists_congr fun u ↦ stmtDetB_iff_notMem_closure_convexHull_nonnegCone
  rw [hA, hB]
  exact ⟨fun h hmem ↦ by_contra fun hnot ↦ h hnot hmem,
    fun h hnot hmem ↦ hnot (h hmem)⟩

/-- Validity of the robust $S_{\{F_u\}_{u \in U}}$-procedure implies
$(0_Y, -1) \notin \left(\bigcap_{u \in U} \overline{\mathrm{co}}(\mathbb{R}_+ \mathcal{F}_u)\right)
\setminus \mathbb{R}_+ \bigcap_{u \in U} \mathcal{F}_u$. -/
theorem IsValidRobustSProcedure.notMem_sdiff_iInter_epigraphProj {F : U → X × Y → EReal}
    (h : IsValidRobustSProcedure F) :
    ((0 : Y), (-1 : ℝ)) ∉
      (⋂ u : U, closure (convexHull ℝ (nonnegCone (epigraphProj (F u))))) \
        nonnegCone (⋂ u : U, epigraphProj (F u)) := by
  have hsharp := isValidRobustSProcedure_iff_notMem_sdiff_epigraphProj_iSup.1 h
  intro ⟨hmemInter, hnotMemCone⟩
  apply hsharp
  refine ⟨hmemInter, fun hmemSup ↦ hnotMemCone ?_⟩
  exact nonnegCone_mono (epigraphProj_iSup_subset_iInter F) hmemSup

/-- When $\mathcal{G} = \bigcap_{u \in U} \mathcal{F}_u$ for $G = \sup_{u \in U} F_u$, the robust
$S_{\{F_u\}_{u \in U}}$-procedure is valid if and only if
$(0_Y, -1) \notin \left(\bigcap_{u \in U} \overline{\mathrm{co}}(\mathbb{R}_+ \mathcal{F}_u)\right)
\setminus \mathbb{R}_+ \bigcap_{u \in U} \mathcal{F}_u$. -/
theorem isValidRobustSProcedure_iff_notMem_sdiff_iInter_of_epigraphProj_eq {F : U → X × Y → EReal}
    (heq : epigraphProj (fun p ↦ ⨆ u : U, F u p) = ⋂ u : U, epigraphProj (F u)) :
    IsValidRobustSProcedure F ↔
      ((0 : Y), (-1 : ℝ)) ∉
        (⋂ u : U, closure (convexHull ℝ (nonnegCone (epigraphProj (F u))))) \
          nonnegCone (⋂ u : U, epigraphProj (F u)) := by
  rw [isValidRobustSProcedure_iff_notMem_sdiff_epigraphProj_iSup, heq]

end PrimalCharacterization

/-! ### Counterexample to the intersected-projection converse -/

section AffineSplitCounterexample

/-- Two-scenario continuous affine family on $X = \mathbb{R}$, $Y = \mathbb{R}$,
$U = \mathrm{Fin}\,2$ given by $F_0(x, y) = x$ and $F_1(x, y) = 1 - x$, for which
$\bigcap_{u \in U} \mathcal{F}_u = \mathbb{R}^2$ while the robust $S$-procedure is not valid. -/
def affineSplitFamily (u : Fin 2) (p : ℝ × ℝ) : EReal :=
  if u = 0 then (p.1 : EReal) else ((1 - p.1 : ℝ) : EReal)

theorem affineSplitFamily_def (u : Fin 2) (p : ℝ × ℝ) :
    affineSplitFamily u p = if u = 0 then (p.1 : EReal) else ((1 - p.1 : ℝ) : EReal) := (rfl)

@[simp, grind =]
theorem affineSplitFamily_zero (p : ℝ × ℝ) :
    affineSplitFamily 0 p = (p.1 : EReal) := (rfl)

@[simp, grind =]
theorem affineSplitFamily_one (p : ℝ × ℝ) :
    affineSplitFamily 1 p = ((1 - p.1 : ℝ) : EReal) := (rfl)

/-- Both Rockafellians in `affineSplitFamily` belong to $\Gamma(\mathbb{R} \times \mathbb{R})$. -/
theorem isProperConvexLsc_affineSplitFamily (u : Fin 2) :
    IsProperConvexLsc (affineSplitFamily u) := by
  rw [isProperConvexLsc_iff]
  match u with
  | 0 =>
    refine ⟨⟨(0, 0), EReal.coe_ne_top _⟩, fun p ↦ EReal.coe_ne_bot _, ?_, ?_⟩
    · rintro ⟨⟨x₁, y₁⟩, r₁⟩ h₁ ⟨⟨x₂, y₂⟩, r₂⟩ h₂ a b ha hb _
      simp only [mem_realEpigraph_iff, affineSplitFamily_zero, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
      nlinarith
    · exact (continuous_coe_real_ereal.comp continuous_fst).lowerSemicontinuous
  | 1 =>
    refine ⟨⟨(0, 0), EReal.coe_ne_top _⟩, fun p ↦ EReal.coe_ne_bot _, ?_, ?_⟩
    · rintro ⟨⟨x₁, y₁⟩, r₁⟩ h₁ ⟨⟨x₂, y₂⟩, r₂⟩ h₂ a b ha hb _
      simp only [mem_realEpigraph_iff, affineSplitFamily_one, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
      nlinarith
    · exact (continuous_coe_real_ereal.comp
        (continuous_const.sub continuous_fst)).lowerSemicontinuous

/-- Statement $(\mathfrak{A})$ holds for `affineSplitFamily` since $\max(x, 1 - x) \ge 0$ for
every $x \in \mathbb{R}$. -/
theorem stmtRobA_affineSplitFamily : StmtRobA affineSplitFamily := by
  rw [stmtRobA_iff]
  intro x
  by_cases hx : 0 ≤ x
  · exact (EReal.coe_nonneg.2 hx).trans
      (le_iSup (fun u : Fin 2 ↦ affineSplitFamily u (x, 0)) 0)
  · have h1x : 0 ≤ 1 - x := by linarith
    exact (EReal.coe_nonneg.2 h1x).trans
      (le_iSup (fun u : Fin 2 ↦ affineSplitFamily u (x, 0)) 1)

/-- Statement $(\mathfrak{B})$ fails for `affineSplitFamily` because neither $F_0(\cdot, 0)$ nor
$F_1(\cdot, 0)$ is nonnegative on $\mathbb{R}$. -/
theorem not_stmtRobB_affineSplitFamily : ¬ StmtRobB affineSplitFamily := by
  rw [stmtRobB_iff]
  rintro ⟨u, l, hl⟩
  match u with
  | 0 =>
    have h := hl (-1) 0
    simp only [affineSplitFamily_zero, map_zero, EReal.coe_zero, add_zero,
      EReal.coe_nonneg] at h
    linarith
  | 1 =>
    have h := hl 2 0
    simp only [affineSplitFamily_one, map_zero, EReal.coe_zero, add_zero,
      EReal.coe_nonneg] at h
    linarith

/-- The robust $S$-procedure is not valid for `affineSplitFamily`. -/
theorem not_isValidRobustSProcedure_affineSplitFamily :
    ¬ IsValidRobustSProcedure affineSplitFamily := by
  rw [isValidRobustSProcedure_iff]
  intro h
  exact not_stmtRobB_affineSplitFamily (h.1 stmtRobA_affineSplitFamily)

/-- Each scenario in `affineSplitFamily` has projected epigraph equal to all of
$\mathbb{R} \times \mathbb{R}$. -/
theorem epigraphProj_affineSplitFamily (u : Fin 2) :
    epigraphProj (affineSplitFamily u) = Set.univ := by
  ext ⟨y, r⟩
  simp only [mem_epigraphProj_iff, Set.mem_univ, iff_true]
  match u with
  | 0 => exact ⟨r, by simp⟩
  | 1 => exact ⟨1 - r, by simp⟩

/-- For `affineSplitFamily`, $(0, -1)$ does not belong to
$\left(\bigcap_u \overline{\mathrm{co}}(\mathbb{R}_+ \mathcal{F}_u)\right) \setminus
\mathbb{R}_+ \bigcap_u \mathcal{F}_u$. -/
theorem notMem_sdiff_iInter_affineSplitFamily :
    ((0 : ℝ), (-1 : ℝ)) ∉
      (⋂ u : Fin 2, closure (convexHull ℝ (nonnegCone (epigraphProj (affineSplitFamily u))))) \
        nonnegCone (⋂ u : Fin 2, epigraphProj (affineSplitFamily u)) := by
  intro ⟨_, hnot⟩
  apply hnot
  have hEq : (⋂ u : Fin 2, epigraphProj (affineSplitFamily u)) = Set.univ := by
    simp [epigraphProj_affineSplitFamily]
  rw [hEq]
  exact subset_nonnegCone Set.univ (Set.mem_univ _)

/-- `affineSplitFamily` refutes the converse implication from
$(0, -1) \notin \left(\bigcap_u \overline{\mathrm{co}}(\mathbb{R}_+ \mathcal{F}_u)\right)
\setminus \mathbb{R}_+ \bigcap_u \mathcal{F}_u$ to validity of the robust $S$-procedure. -/
theorem not_iff_iInter_epigraphProj_affineSplitFamily :
    ¬ (IsValidRobustSProcedure affineSplitFamily ↔
        ((0 : ℝ), (-1 : ℝ)) ∉
          (⋂ u : Fin 2,
            closure (convexHull ℝ (nonnegCone (epigraphProj (affineSplitFamily u))))) \
            nonnegCone (⋂ u : Fin 2, epigraphProj (affineSplitFamily u))) := by
  intro hiff
  exact not_isValidRobustSProcedure_affineSplitFamily
    (hiff.2 notMem_sdiff_iInter_affineSplitFamily)

end AffineSplitCounterexample

/-! ### Deterministic $S_F$-procedure characterizations -/

section DeterministicPrimal

variable {X Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- On a real locally convex topological vector space $Y$, the deterministic $S_F$-procedure is
valid if and only if $\mathbb{R}_+ \mathcal{F}$ is closed convex regarding $\{(0_Y, -1)\}$. -/
theorem isValidSProcedure_iff_isClosedConvexRegarding {F : X × Y → EReal} :
    IsValidSProcedure F ↔
      IsClosedConvexRegarding (nonnegCone (epigraphProj F)) {((0 : Y), (-1 : ℝ))} := by
  rw [← isValidRobustSProcedure_const_iff (U := Unit),
    isValidRobustSProcedure_iff_notMem_sdiff_epigraphProj_iSup,
    epigraphProj_const_iSup_eq, Set.iInter_const, Set.mem_sdiff, not_and, not_not,
    isClosedConvexRegarding_singleton_iff]

/-- On a real locally convex topological vector space $Y$, when
$\overline{\mathbb{R}_+ \mathcal{F}}$ is convex, the deterministic $S_F$-procedure is valid if and
only if $\mathbb{R}_+ \mathcal{F}$ is closed regarding $\{(0_Y, -1)\}$. -/
theorem isValidSProcedure_iff_isClosedRegarding_of_convex_closure {F : X × Y → EReal}
    (hconv : Convex ℝ (closure (nonnegCone (epigraphProj F)))) :
    IsValidSProcedure F ↔
      IsClosedRegarding (nonnegCone (epigraphProj F)) {((0 : Y), (-1 : ℝ))} :=
  isValidSProcedure_iff_isClosedConvexRegarding.trans
    (isClosedConvexRegarding_iff_isClosedRegarding_of_convex_closure hconv)

end DeterministicPrimal

/-! ### Non-degenerate intended-domain positive witness -/

section PositiveWitness

/-- Concrete two-scenario family on $X = \mathbb{R}$, $Y = \mathbb{R}$, $U = \mathrm{Fin}\,2$ with
nonzero perturbation coupling: $F_0(x, y) = x - 1 + y$ and $F_1(x, y) = x^2 - y$. Scenario $0$
fails $(\mathbb{B})$ while scenario $1$ attains $(\mathbb{B})$ via the nonzero multiplier
$\lambda = \mathrm{id}_{\mathbb{R}}$. -/
def witnessPrimal (u : Fin 2) (p : ℝ × ℝ) : EReal :=
  if u = 0 then ((p.1 - 1 + p.2 : ℝ) : EReal) else ((p.1 ^ 2 - p.2 : ℝ) : EReal)

theorem witnessPrimal_def (u : Fin 2) (p : ℝ × ℝ) :
    witnessPrimal u p =
      if u = 0 then ((p.1 - 1 + p.2 : ℝ) : EReal) else ((p.1 ^ 2 - p.2 : ℝ) : EReal) := (rfl)

@[simp, grind =]
theorem witnessPrimal_zero (p : ℝ × ℝ) :
    witnessPrimal 0 p = ((p.1 - 1 + p.2 : ℝ) : EReal) := (rfl)

@[simp, grind =]
theorem witnessPrimal_one (p : ℝ × ℝ) :
    witnessPrimal 1 p = ((p.1 ^ 2 - p.2 : ℝ) : EReal) := (rfl)

/-- Both Rockafellians in `witnessPrimal` belong to $\Gamma(\mathbb{R} \times \mathbb{R})$. -/
theorem isProperConvexLsc_witnessPrimal (u : Fin 2) :
    IsProperConvexLsc (witnessPrimal u) := by
  rw [isProperConvexLsc_iff]
  match u with
  | 0 =>
    refine ⟨⟨(0, 0), EReal.coe_ne_top _⟩, fun p ↦ EReal.coe_ne_bot _, ?_, ?_⟩
    · rintro ⟨⟨x₁, y₁⟩, r₁⟩ h₁ ⟨⟨x₂, y₂⟩, r₂⟩ h₂ a b ha hb _
      simp only [mem_realEpigraph_iff, witnessPrimal_zero, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
      nlinarith
    · exact (continuous_coe_real_ereal.comp
        ((continuous_fst.sub continuous_const).add continuous_snd)).lowerSemicontinuous
  | 1 =>
    refine ⟨⟨(0, 0), EReal.coe_ne_top _⟩, fun p ↦ EReal.coe_ne_bot _, ?_, ?_⟩
    · rintro ⟨⟨x₁, y₁⟩, r₁⟩ h₁ ⟨⟨x₂, y₂⟩, r₂⟩ h₂ a b ha hb _
      simp only [mem_realEpigraph_iff, witnessPrimal_one, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
      have hquad : (a * x₁ + b * x₂) ^ 2 ≤ a * x₁ ^ 2 + b * x₂ ^ 2 := by
        nlinarith [mul_nonneg ha hb, sq_nonneg (x₁ - x₂)]
      nlinarith
    · exact (continuous_coe_real_ereal.comp
        ((continuous_fst.pow 2).sub continuous_snd)).lowerSemicontinuous

/-- Statement $(\mathfrak{A})$ holds for `witnessPrimal`. -/
theorem stmtRobA_witnessPrimal : StmtRobA witnessPrimal := by
  rw [stmtRobA_iff]
  intro x
  have hx : (0 : EReal) ≤ witnessPrimal 1 (x, 0) := by
    simp only [witnessPrimal_one, sub_zero, EReal.coe_nonneg]
    exact sq_nonneg x
  exact hx.trans (le_iSup (fun u : Fin 2 ↦ witnessPrimal u (x, 0)) 1)

/-- Scenario $0$ of `witnessPrimal` does not satisfy $(\mathbb{B})$. -/
theorem not_stmtDetB_witnessPrimal_zero : ¬ StmtDetB (witnessPrimal 0) := by
  rw [stmtDetB_iff]
  rintro ⟨l, hl⟩
  have h := hl 0 0
  simp only [witnessPrimal_zero, add_zero, map_zero, EReal.coe_zero, EReal.coe_nonneg] at h
  linarith

/-- Statement $(\mathfrak{B})$ is attained for `witnessPrimal` at scenario $1$ by the nonzero
multiplier $\lambda = \mathrm{id}_{\mathbb{R}} \in \mathbb{R}^\ast$. -/
theorem exists_nonzero_multiplier_witnessPrimal :
    ∃ (u : Fin 2) (l : WeakDual ℝ ℝ), l ≠ 0 ∧
      ∀ (x y : ℝ), (0 : EReal) ≤ witnessPrimal u (x, y) + (l y : EReal) := by
  let l : WeakDual ℝ ℝ := StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨1, l, ?_, fun x y ↦ ?_⟩
  · intro hl
    have h1 : l 1 = 0 := by rw [hl]; rfl
    change (1 : ℝ) = 0 at h1
    norm_num at h1
  · simp only [witnessPrimal_one, ← EReal.coe_add, EReal.coe_nonneg]
    change 0 ≤ x ^ 2 - y + y
    nlinarith [sq_nonneg x]

/-- Statement $(\mathfrak{B})$ holds for `witnessPrimal`. -/
theorem stmtRobB_witnessPrimal : StmtRobB witnessPrimal := by
  rcases exists_nonzero_multiplier_witnessPrimal with ⟨u, l, _, hl⟩
  exact stmtRobB_iff.2 ⟨u, l, hl⟩

/-- The robust $S$-procedure is valid for `witnessPrimal`. -/
theorem isValidRobustSProcedure_witnessPrimal : IsValidRobustSProcedure witnessPrimal := by
  rw [isValidRobustSProcedure_iff]
  exact ⟨fun _ ↦ stmtRobB_witnessPrimal, fun _ ↦ stmtRobA_witnessPrimal⟩

/-- For `witnessPrimal`, $(0, -1)$ lies outside
$\left(\bigcap_u \overline{\mathrm{co}}(\mathbb{R}_+ \mathcal{F}_u)\right) \setminus
\mathbb{R}_+ \mathcal{G}$, where $G = \sup_u F_u$. -/
theorem notMem_sdiff_epigraphProj_iSup_witnessPrimal :
    ((0 : ℝ), (-1 : ℝ)) ∉
      (⋂ u : Fin 2, closure (convexHull ℝ (nonnegCone (epigraphProj (witnessPrimal u))))) \
        nonnegCone (epigraphProj (fun p ↦ ⨆ u : Fin 2, witnessPrimal u p)) :=
  isValidRobustSProcedure_iff_notMem_sdiff_epigraphProj_iSup.1 isValidRobustSProcedure_witnessPrimal

end PositiveWitness

end Papers.arxiv_2512_22561

end

end
