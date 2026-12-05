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
# Dual Conjugate Calculus and Reformulations for the Robust Generalized $S$-Procedure

Conjugate and epigraph calculus and dual reformulations of $(\mathfrak{A})$, $(\mathfrak{B})$,
$(\mathfrak{A}^{\ast\ast})$, and $(\mathfrak{B}^{\ast\ast})$ from Section 3 of
N. Dinh, M. A. Goberna, D. H. Long, and M. Volle, *Robust generalized S-Procedure*,
`arXiv:2512.22561v1`.

Given a family of Rockafellians $F_u \colon X \times Y \to \overline{\mathbb{R}}$ ($u \in U$)
between real topological modules $X$ and $Y$, with robust primal objective
$p(x) = \sup_{u \in U} F_u(x, 0_Y)$, robust dual objective
$q(x') = \inf_{(u, \mu) \in U \times Y^\ast} (F_u)^\ast(x', \mu)$, and projected conjugate
epigraph $\mathcal{F}^\# = \{(x', s) \in X^\ast \times \mathbb{R} :
\exists (u, \mu) \in U \times Y^\ast,\; (F_u)^\ast(x', \mu) \le s\}$, this module proves:

1. Conjugate and epigraph identities: $q^\ast(x) = \sup_{u \in U} (F_u)^{\ast\ast}(x, 0_Y) \le
   p(x)$, $\overline{\mathrm{co}}\,\mathcal{F}^\# \subseteq \mathrm{epi}\,q^{\ast\ast} \subseteq
   \mathrm{epi}\,p^\ast$, the characterization of $\mathrm{dom}\,q^\ast$, and the equality
   $\mathrm{epi}\,q^{\ast\ast} = \overline{\mathrm{co}}\,\mathcal{F}^\#$ whenever
   $\mathrm{dom}\,q^\ast \neq \emptyset$.
2. Dual reformulations of $(\mathfrak{A})$, $(\mathfrak{B})$, $(\mathfrak{A}^{\ast\ast})$, and
   $(\mathfrak{B}^{\ast\ast})$ as membership of $(0_{X^\ast}, 0)$ in $\mathrm{epi}\,p^\ast$,
   $\mathcal{F}^\#$, and $\mathrm{epi}\,q^{\ast\ast}$.

## Main declarations

- `Papers.«arxiv-2512.22561».dualConjugate_robustDualObj_apply`,
  `Papers.«arxiv-2512.22561».dualConjugate_robustDualObj_le_robustPrimalObj`,
  `Papers.«arxiv-2512.22561».conjEpigraphProj_subset_realEpigraph_biconjugate`,
  `Papers.«arxiv-2512.22561».closure_convexHull_conjEpigraphProj_subset_realEpigraph`,
  `Papers.«arxiv-2512.22561».realEpigraph_biconjugate_subset_realEpigraph_primalConjugate`,
  `Papers.«arxiv-2512.22561».conjEpigraphProj_subset_realEpigraph_primalConjugate`,
  `Papers.«arxiv-2512.22561».effectiveDomain_dualConjugate_robustDualObj`,
  `Papers.«arxiv-2512.22561».realEpigraph_primalConjugate_dualConjugate_eq_closure_convexHull`
- `Papers.«arxiv-2512.22561».stmtRobA_iff_zero_mem_realEpigraph`,
  `Papers.«arxiv-2512.22561».stmtRobB_iff_zero_mem_conjEpigraphProj`,
  `Papers.«arxiv-2512.22561».stmtRobA_biconjugate_iff_zero_mem_realEpigraph`,
  `Papers.«arxiv-2512.22561».stmtRobB_biconjugate_iff_stmtRobB`

## Source correspondence

- Section 3 conjugate & epigraph calculus (`lines 530–541` of `arXiv:2512.22561v1`):
  `Papers.«arxiv-2512.22561».dualConjugate_robustDualObj_apply`,
  `Papers.«arxiv-2512.22561».dualConjugate_robustDualObj_le_robustPrimalObj`,
  `Papers.«arxiv-2512.22561».conjEpigraphProj_subset_realEpigraph_biconjugate`,
  `Papers.«arxiv-2512.22561».closure_convexHull_conjEpigraphProj_subset_realEpigraph`,
  `Papers.«arxiv-2512.22561».realEpigraph_biconjugate_subset_realEpigraph_primalConjugate`,
  `Papers.«arxiv-2512.22561».effectiveDomain_dualConjugate_robustDualObj`,
  `Papers.«arxiv-2512.22561».realEpigraph_primalConjugate_dualConjugate_eq_closure_convexHull`.
- Section 3 dual reformulations (`lines 543–566` of `arXiv:2512.22561v1`):
  `Papers.«arxiv-2512.22561».conjEpigraphProj_subset_realEpigraph_primalConjugate`,
  `Papers.«arxiv-2512.22561».stmtRobA_iff_zero_mem_realEpigraph`,
  `Papers.«arxiv-2512.22561».stmtRobB_iff_zero_mem_conjEpigraphProj`,
  `Papers.«arxiv-2512.22561».stmtRobA_biconjugate_iff_zero_mem_realEpigraph`,
  `Papers.«arxiv-2512.22561».stmtRobB_biconjugate_iff_stmtRobB`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22561

/-! ### Conjugate and epigraph calculus -/

section ConjugateCalculus

variable {U X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The dual conjugate of the robust dual objective $q$ satisfies
$q^\ast(x) = \sup_{u \in U} (F_u)^{\ast\ast}(x, 0_Y)$ for all $x \in X$. -/
theorem dualConjugate_robustDualObj_apply (F : U → X × Y → EReal) (x : X) :
    dualConjugate (robustDualObj F) x = ⨆ u : U, rockafellianBiconjugate (F u) (x, 0) := by
  rw [dualConjugate_apply]
  have hinner (x' : WeakDual ℝ X) :
      ((x' x : EReal) - robustDualObj F x') =
        ⨆ um : U × WeakDual ℝ Y, ((x' x : EReal) - rockafellianConjugate (F um.1) (x', um.2)) := by
    rw [robustDualObj_apply]
    refine le_antisymm
      (EReal.coe_sub_le_comm.1 (le_iInf fun um ↦
        EReal.coe_sub_le_comm.1 (le_iSup (fun um' : U × WeakDual ℝ Y ↦
          ((x' x : EReal) - rockafellianConjugate (F um'.1) (x', um'.2))) um)))
      (iSup_le fun um ↦ EReal.sub_le_sub le_rfl (iInf_le _ um))
  simp_rw [hinner]
  rw [iSup_comm, iSup_prod]
  refine iSup_congr fun u ↦ ?_
  dsimp only
  rw [iSup_comm, rockafellianBiconjugate_apply, iSup_prod]
  refine iSup_congr fun x' ↦ iSup_congr fun μ ↦ ?_
  simp only [map_zero, add_zero]

/-- The dual conjugate of the robust dual objective is bounded above pointwise by the robust
primal objective: $q^\ast(x) \le p(x)$ for all $x \in X$. -/
theorem dualConjugate_robustDualObj_le_robustPrimalObj (F : U → X × Y → EReal) (x : X) :
    dualConjugate (robustDualObj F) x ≤ robustPrimalObj F x := by
  rw [dualConjugate_robustDualObj_apply, robustPrimalObj_apply]
  exact iSup_mono fun u ↦ rockafellianBiconjugate_le (F u) (x, 0)

/-- The projected conjugate epigraph $\mathcal{F}^\#$ is contained in the real epigraph
$\mathrm{epi}\,q^{\ast\ast}$. -/
theorem conjEpigraphProj_subset_realEpigraph_biconjugate (F : U → X × Y → EReal) :
    conjEpigraphProj F ⊆ realEpigraph (primalConjugate (dualConjugate (robustDualObj F))) := by
  rintro ⟨x', s⟩ hx
  rw [mem_conjEpigraphProj_iff] at hx
  rcases hx with ⟨u, μ, hle⟩
  have hq : robustDualObj F x' ≤ (s : EReal) := by
    rw [robustDualObj_apply]
    exact (iInf_le (fun um : U × WeakDual ℝ Y ↦
      rockafellianConjugate (F um.1) (x', um.2)) (u, μ)).trans hle
  rw [mem_realEpigraph_iff]
  exact (primalConjugate_dualConjugate_le (robustDualObj F) x').trans hq

/-- The weak*-closed convex hull $\overline{\mathrm{co}}\,\mathcal{F}^\#$ is contained in
$\mathrm{epi}\,q^{\ast\ast}$. -/
theorem closure_convexHull_conjEpigraphProj_subset_realEpigraph (F : U → X × Y → EReal) :
    closure (convexHull ℝ (conjEpigraphProj F)) ⊆
      realEpigraph (primalConjugate (dualConjugate (robustDualObj F))) :=
  (isClosed_realEpigraph_primalConjugate _).closure_subset_iff.2
    (convexHull_min (conjEpigraphProj_subset_realEpigraph_biconjugate F)
      (convex_realEpigraph_primalConjugate _))

/-- The real epigraph $\mathrm{epi}\,q^{\ast\ast}$ is contained in $\mathrm{epi}\,p^\ast$. -/
theorem realEpigraph_biconjugate_subset_realEpigraph_primalConjugate (F : U → X × Y → EReal) :
    realEpigraph (primalConjugate (dualConjugate (robustDualObj F))) ⊆
      realEpigraph (primalConjugate (robustPrimalObj F)) :=
  realEpigraph_anti (primalConjugate_antitone (dualConjugate_robustDualObj_le_robustPrimalObj F))

/-- The projected conjugate epigraph $\mathcal{F}^\#$ is contained in $\mathrm{epi}\,p^\ast$. -/
theorem conjEpigraphProj_subset_realEpigraph_primalConjugate (F : U → X × Y → EReal) :
    conjEpigraphProj F ⊆ realEpigraph (primalConjugate (robustPrimalObj F)) :=
  (conjEpigraphProj_subset_realEpigraph_biconjugate F).trans
    (realEpigraph_biconjugate_subset_realEpigraph_primalConjugate F)

/-- The effective domain $\mathrm{dom}\,q^\ast$ consists of those $a \in X$ at which
$\sup_{u \in U} (F_u)^{\ast\ast}(a, 0_Y) < +\infty$. -/
theorem effectiveDomain_dualConjugate_robustDualObj (F : U → X × Y → EReal) :
    effectiveDomain (dualConjugate (robustDualObj F)) =
      {a : X | (⨆ u : U, rockafellianBiconjugate (F u) (a, 0)) < ⊤} := by
  ext a
  rw [mem_effectiveDomain_iff, dualConjugate_robustDualObj_apply]
  rfl

end ConjugateCalculus

section EpigraphEquality

variable {U X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- When $\mathrm{dom}\,q^\ast$ is nonempty, the real epigraph $\mathrm{epi}\,q^{\ast\ast}$
equals the weak*-closed convex hull $\overline{\mathrm{co}}\,\mathcal{F}^\#$. -/
theorem realEpigraph_primalConjugate_dualConjugate_eq_closure_convexHull
    {F : U → X × Y → EReal}
    (hdom : (effectiveDomain (dualConjugate (robustDualObj F))).Nonempty) :
    realEpigraph (primalConjugate (dualConjugate (robustDualObj F))) =
      closure (convexHull ℝ (conjEpigraphProj F)) := by
  refine le_antisymm ?_ (closure_convexHull_conjEpigraphProj_subset_realEpigraph F)
  by_cases hemp : conjEpigraphProj F = ∅
  · have htop : ∀ x' : WeakDual ℝ X, robustDualObj F x' = ⊤ := by
      intro x'
      rw [robustDualObj_apply, iInf_eq_top]
      intro um
      by_contra hne
      have hmem : (x', (rockafellianConjugate (F um.1) (x', um.2)).toReal) ∈
          conjEpigraphProj F := by
        rw [mem_conjEpigraphProj_iff]
        exact ⟨um.1, um.2, EReal.le_coe_toReal hne⟩
      rw [hemp] at hmem
      exact hmem
    have hbot : dualConjugate (robustDualObj F) (0 : X) = ⊥ :=
      (dualConjugate_eq_bot_iff).2 htop
    rintro ⟨x', s⟩ hx
    rw [mem_realEpigraph_iff, primalConjugate_def,
      TauCeti.fenchelConjugate_eq_top_of_eq_bot (weakDualPairing X) hbot x'] at hx
    exact absurd hx (not_le_of_gt (EReal.coe_lt_top s))
  · rw [← ne_eq, ← Set.nonempty_iff_ne_empty] at hemp
    rintro ⟨x₀', s₀⟩ hx₀
    by_contra hmem
    have hconv : Convex ℝ (closure (convexHull ℝ (conjEpigraphProj F))) :=
      (convex_convexHull ℝ (conjEpigraphProj F)).closure
    obtain ⟨φ, u, hsep₀, hsepK⟩ :=
      geometric_hahn_banach_point_closed hconv isClosed_closure hmem
    let ℓ : StrongDual ℝ (WeakDual ℝ X) :=
      φ.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ X) ℝ)
    let t : ℝ := φ (0, 1)
    obtain ⟨x₁, hx₁⟩ := WeakDual.exists_forall_apply_eq_apply ℓ
    have hφ (x' : WeakDual ℝ X) (s : ℝ) : φ (x', s) = x' x₁ + t * s := by
      have hdecomp : ((x', s) : WeakDual ℝ X × ℝ) =
          (x', 0) + s • ((0 : WeakDual ℝ X), (1 : ℝ)) := by
        simp
      rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm s t]
      have hinl : φ (x', 0) = ℓ x' := rfl
      rw [hinl, hx₁ x']
    have hx₀_lt : x₀' x₁ + t * s₀ < u := by
      rw [← hφ x₀' s₀]
      exact hsep₀
    have hproj : ∀ (x' : WeakDual ℝ X) (s : ℝ),
        (x', s) ∈ conjEpigraphProj F → u < x' x₁ + t * s := fun x' s hs ↦ by
      rw [← hφ x' s]
      exact hsepK (x', s) (subset_closure (subset_convexHull ℝ _ hs))
    have ht_nonneg : 0 ≤ t := by
      by_contra! ht_neg
      rcases hemp with ⟨⟨x₁', s₁⟩, h₁⟩
      have hup (M : ℝ) (hM : 0 ≤ M) : (x₁', s₁ + M) ∈ conjEpigraphProj F := by
        rw [mem_conjEpigraphProj_iff] at h₁ ⊢
        rcases h₁ with ⟨v, μ, hv⟩
        exact ⟨v, μ, hv.trans (EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right hM))⟩
      set M : ℝ := (|x₁' x₁ + t * s₁ - u| + 1) / (-t)
      have hM : 0 ≤ M := div_nonneg (by positivity) (neg_nonneg.2 ht_neg.le)
      have hu := hproj x₁' (s₁ + M) (hup M hM)
      have hMt : t * M = -(|x₁' x₁ + t * s₁ - u| + 1) := by
        dsimp [M]
        field_simp [ht_neg.ne]
      linarith [le_abs_self (x₁' x₁ + t * s₁ - u)]
    rcases lt_or_eq_of_le ht_nonneg with ht_pos | ht_zero
    · have hdual_le :
          dualConjugate (robustDualObj F) ((-t⁻¹) • x₁) ≤ ((-u / t : ℝ) : EReal) := by
        rw [dualConjugate_le_iff]
        intro x'
        rw [EReal.coe_sub_le_comm, ← EReal.coe_sub, robustDualObj_apply, le_iInf_iff]
        intro um
        have hval : x' ((-t⁻¹) • x₁) - (-u / t) = (u - x' x₁) / t := by
          rw [map_smul, smul_eq_mul]
          field_simp [ht_pos.ne']
          ring
        rw [hval]
        by_contra! hlt
        have hmem_proj : (x', (u - x' x₁) / t) ∈ conjEpigraphProj F := by
          rw [mem_conjEpigraphProj_iff]
          exact ⟨um.1, um.2, hlt.le⟩
        have hu := hproj x' ((u - x' x₁) / t) hmem_proj
        have hcancel : t * ((u - x' x₁) / t) = u - x' x₁ := mul_div_cancel₀ _ ht_pos.ne'
        linarith
      rw [mem_realEpigraph_iff] at hx₀
      have hfy :=
        (sub_le_primalConjugate (dualConjugate (robustDualObj F)) ((-t⁻¹) • x₁) x₀').trans hx₀
      have hsub := le_trans (EReal.sub_le_sub le_rfl hdual_le) hfy
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, map_smul, smul_eq_mul] at hsub
      have hmul := mul_le_mul_of_nonneg_left hsub ht_pos.le
      have hlhs : t * (-t⁻¹ * x₀' x₁ - -u / t) = -x₀' x₁ + u := by
        field_simp [ht_pos.ne']
        ring
      linarith
    · rw [← ht_zero] at hx₀_lt hproj
      simp only [zero_mul, add_zero] at hx₀_lt hproj
      rcases hdom with ⟨a₀, ha₀⟩
      rw [mem_effectiveDomain_iff_ne_top] at ha₀
      set M : ℝ := (dualConjugate (robustDualObj F) a₀).toReal
      have hM : dualConjugate (robustDualObj F) a₀ ≤ (M : EReal) := EReal.le_coe_toReal ha₀
      have hsub_M (x' : WeakDual ℝ X) : ((x' a₀ - M : ℝ) : EReal) ≤ robustDualObj F x' := by
        rw [EReal.coe_sub, EReal.coe_sub_le_comm]
        exact (sub_le_dualConjugate (robustDualObj F) x' a₀).trans hM
      have hdom_x' (x' : WeakDual ℝ X) (hx' : robustDualObj F x' ≠ ⊤) : u < x' x₁ := by
        rw [robustDualObj_apply] at hx'
        have hex : ∃ um : U × WeakDual ℝ Y, rockafellianConjugate (F um.1) (x', um.2) ≠ ⊤ := by
          by_contra! hall
          exact hx' (iInf_eq_top.2 hall)
        rcases hex with ⟨um, hum⟩
        exact hproj x' (rockafellianConjugate (F um.1) (x', um.2)).toReal
          (mem_conjEpigraphProj_iff.2 ⟨um.1, um.2, EReal.le_coe_toReal hum⟩)
      have hshift (k : ℝ) (hk : 0 ≤ k) :
          dualConjugate (robustDualObj F) (a₀ - k • x₁) ≤ ((M - k * u : ℝ) : EReal) := by
        rw [dualConjugate_le_iff]
        intro x'
        by_cases htop : robustDualObj F x' = ⊤
        · rw [htop, EReal.sub_top]
          exact bot_le
        · have hux' := hdom_x' x' htop
          rw [EReal.coe_sub_le_comm, ← EReal.coe_sub]
          refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hsub_M x')
          rw [map_sub, map_smul, smul_eq_mul]
          linarith [mul_le_mul_of_nonneg_left hux'.le hk]
      have hpos : 0 < u - x₀' x₁ := sub_pos.2 hx₀_lt
      set k : ℝ := (|s₀ - (x₀' a₀ - M)| + 1) / (u - x₀' x₁)
      have hk : 0 ≤ k := div_nonneg (by positivity) hpos.le
      rw [mem_realEpigraph_iff] at hx₀
      have hfy :=
        (sub_le_primalConjugate (dualConjugate (robustDualObj F)) (a₀ - k • x₁) x₀').trans hx₀
      have hsub := le_trans (EReal.sub_le_sub le_rfl (hshift k hk)) hfy
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, map_sub, map_smul, smul_eq_mul] at hsub
      have hku : k * (u - x₀' x₁) = |s₀ - (x₀' a₀ - M)| + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith [le_abs_self (s₀ - (x₀' a₀ - M))]

end EpigraphEquality

/-! ### Dual reformulations of $(\mathfrak{A})$ and $(\mathfrak{B})$ -/

section DualReformulationsPrimal

variable {U X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X] [Zero Y]

/-- Statement $(\mathfrak{A})$ holds if and only if $(0_{X^\ast}, 0) \in \mathrm{epi}\,p^\ast$. -/
theorem stmtRobA_iff_zero_mem_realEpigraph {F : U → X × Y → EReal} :
    StmtRobA F ↔
      ((0 : WeakDual ℝ X), (0 : ℝ)) ∈ realEpigraph (primalConjugate (robustPrimalObj F)) := by
  rw [stmtRobA_iff, mem_realEpigraph_iff, primalConjugate_le_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← robustPrimalObj_apply]
  have hzero : ((0 : WeakDual ℝ X) x : EReal) = ((0 : ℝ) : EReal) := rfl
  have hsnd : (((0 : WeakDual ℝ X), (0 : ℝ)).2 : EReal) = ((0 : ℝ) : EReal) := rfl
  rw [hzero, hsnd, EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_self, EReal.coe_zero]

end DualReformulationsPrimal

section DualReformulations

variable {U X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Statement $(\mathfrak{B})$ holds if and only if $(0_{X^\ast}, 0) \in \mathcal{F}^\#$. -/
theorem stmtRobB_iff_zero_mem_conjEpigraphProj {F : U → X × Y → EReal} :
    StmtRobB F ↔ ((0 : WeakDual ℝ X), (0 : ℝ)) ∈ conjEpigraphProj F := by
  rw [stmtRobB_iff, mem_conjEpigraphProj_iff]
  have key : ∀ (u : U) (μ l : WeakDual ℝ Y), (∀ y, l y = -μ y) →
      ((∀ (x : X) (y : Y), (0 : EReal) ≤ F u (x, y) + (l y : EReal)) ↔
        rockafellianConjugate (F u) (0, μ) ≤ ((0 : ℝ) : EReal)) := by
    intro u μ l hμl
    rw [rockafellianConjugate_le_iff, Prod.forall]
    refine forall₂_congr fun x y ↦ ?_
    have hz : ((0 : WeakDual ℝ X) x : ℝ) + μ y = μ y := zero_add (μ y)
    rw [hz]
    generalize F u (x, y) = z
    induction z with
    | bot => simp
    | coe s =>
      simp only [← EReal.coe_zero, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, hμl y]
      constructor <;> intro h <;> linarith
    | top => simp
  refine ⟨fun ⟨u, l, hl⟩ ↦ ⟨u, (-1 : ℝ) • l, (key u ((-1 : ℝ) • l) l fun y ↦ ?_).1 hl⟩,
    fun ⟨u, μ, hμ⟩ ↦ ⟨u, (-1 : ℝ) • μ, (key u μ ((-1 : ℝ) • μ) fun y ↦ ?_).2 hμ⟩⟩
  · simp
  · simp

/-- The biconjugate statement $(\mathfrak{A}^{\ast\ast})$ holds if and only if
$(0_{X^\ast}, 0) \in \mathrm{epi}\,q^{\ast\ast}$. -/
theorem stmtRobA_biconjugate_iff_zero_mem_realEpigraph {F : U → X × Y → EReal} :
    StmtRobA (fun u ↦ rockafellianBiconjugate (F u)) ↔
      ((0 : WeakDual ℝ X), (0 : ℝ)) ∈
        realEpigraph (primalConjugate (dualConjugate (robustDualObj F))) := by
  rw [stmtRobA_iff, mem_realEpigraph_iff, primalConjugate_le_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← dualConjugate_robustDualObj_apply]
  have hzero : ((0 : WeakDual ℝ X) x : EReal) = ((0 : ℝ) : EReal) := rfl
  have hsnd : (((0 : WeakDual ℝ X), (0 : ℝ)).2 : EReal) = ((0 : ℝ) : EReal) := rfl
  rw [hzero, hsnd, EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_self, EReal.coe_zero]

/-- The biconjugate statement $(\mathfrak{B}^{\ast\ast})$ is equivalent to $(\mathfrak{B})$. -/
theorem stmtRobB_biconjugate_iff_stmtRobB {F : U → X × Y → EReal} :
    StmtRobB (fun u ↦ rockafellianBiconjugate (F u)) ↔ StmtRobB F := by
  simp [stmtRobB_iff_zero_mem_conjEpigraphProj, mem_conjEpigraphProj_iff]

end DualReformulations

end Papers.arxiv_2512_22561

end

end
