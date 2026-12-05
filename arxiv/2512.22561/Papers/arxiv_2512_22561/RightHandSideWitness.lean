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

public import Papers.arxiv_2512_22561.RightHandSide

/-!
# Intended-Domain Joint Non-Vacuity Witnesses for Section 4

Concrete non-degenerate witnesses on $\mathbb{R} \times \mathbb{R}$ satisfying all hypotheses and
conclusions of the Section 4 robust and deterministic generalized $S$-procedure characterizations
in `Papers.«arxiv-2512.22561».RightHandSide` from N. Dinh, M. A. Goberna, D. H. Long, and M. Volle,
*Robust generalized S-Procedure*, `arXiv:2512.22561v1`:

- `Papers.«arxiv-2512.22561».witnessRHS`: a non-constant extended-real function in
  $\Gamma(\mathbb{R})$ whose conjugate effective domain is the infinite half-space
  $\{a' \in \mathbb{R}^\ast : a'(1) \le 1\}$.
- `Papers.«arxiv-2512.22561».witnessRHSFamily`: a two-scenario family of Rockafellians on
  $\mathbb{R} \times \mathbb{R}$ with non-convex projected conjugate epigraph $\mathcal{F}^\#$
  such that all hypotheses and conclusions of Theorem 4.2 (`thm:4-1`) and Corollary 4.3 (`cor:4-1`)
  hold simultaneously.

## Main declarations

- `Papers.«arxiv-2512.22561».witnessRHS`, `Papers.«arxiv-2512.22561».witnessRHS_def`,
  `Papers.«arxiv-2512.22561».witnessRHS_of_nonneg`, `Papers.«arxiv-2512.22561».witnessRHS_of_neg`
- `Papers.«arxiv-2512.22561».isProperConvexLsc_witnessRHS`,
  `Papers.«arxiv-2512.22561».effectiveDomain_primalConjugate_witnessRHS`
- `Papers.«arxiv-2512.22561».witnessRHSFamily`, `Papers.«arxiv-2512.22561».witnessRHSFamily_def`,
  `Papers.«arxiv-2512.22561».witnessRHSFamily_zero`,
  `Papers.«arxiv-2512.22561».witnessRHSFamily_one`
- `Papers.«arxiv-2512.22561».witnessRHSFamily_joint_nonvacuity`,
  `Papers.«arxiv-2512.22561».witnessRHS_det_joint_nonvacuity`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22561

/-! ### Intended-domain joint non-vacuity witnesses -/

section NonVacuityWitness

/-- A non-constant extended-real right-hand-side function in $\Gamma(\mathbb{R})$, equal to $x$ on
$[0, +\infty)$ and $+\infty$ on $(-\infty, 0)$. -/
def witnessRHS (x : ℝ) : EReal :=
  have := Classical.propDecidable (0 ≤ x)
  if 0 ≤ x then (x : EReal) else ⊤

theorem witnessRHS_def (x : ℝ) :
    witnessRHS x = if 0 ≤ x then (x : EReal) else ⊤ := (rfl)

@[simp, grind =]
theorem witnessRHS_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    witnessRHS x = (x : EReal) := by
  rw [witnessRHS_def]
  simp [hx]

@[simp, grind =]
theorem witnessRHS_of_neg {x : ℝ} (hx : x < 0) :
    witnessRHS x = ⊤ := by
  rw [witnessRHS_def]
  simp [not_le.2 hx]

/-- `Papers.«arxiv-2512.22561».witnessRHS` belongs to $\Gamma(\mathbb{R})$
(`Papers.«arxiv-2512.22561».IsProperConvexLsc`). -/
theorem isProperConvexLsc_witnessRHS : IsProperConvexLsc witnessRHS := by
  rw [isProperConvexLsc_iff]
  refine ⟨⟨0, ?_⟩, fun x ↦ ?_, ?_, ?_⟩
  · rw [witnessRHS_of_nonneg le_rfl]
    exact EReal.coe_ne_top 0
  · rcases le_or_gt 0 x with hx | hx
    · rw [witnessRHS_of_nonneg hx]
      exact EReal.coe_ne_bot x
    · rw [witnessRHS_of_neg hx]
      exact top_ne_bot
  · have hset :
        realEpigraph witnessRHS =
          {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
      ext ⟨x, r⟩
      simp only [mem_realEpigraph_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rcases le_or_gt 0 x with hx | hx
      · simp only [witnessRHS_of_nonneg hx, hx, true_and]
        exact EReal.coe_le_coe_iff
      · simp [witnessRHS_of_neg hx, not_le.2 hx]
    rw [hset]
    refine Convex.inter ?_ ?_
    · exact (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
    · have hlin : IsLinearMap ℝ (fun p : ℝ × ℝ ↦ p.1 - p.2) :=
        (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear
      have heq : {p : ℝ × ℝ | p.1 ≤ p.2} = {p : ℝ × ℝ | p.1 - p.2 ≤ 0} := by
        ext p
        simp only [Set.mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [heq]
      exact convex_halfSpace_le hlin 0
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    induction r with
    | bot =>
      have hemp : witnessRHS ⁻¹' Set.Iic ⊥ = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
        rw [Set.mem_preimage, Set.mem_Iic, le_bot_iff] at hx
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [witnessRHS_of_nonneg hx0] at hx
          exact EReal.coe_ne_bot x hx
        · rw [witnessRHS_of_neg hx0] at hx
          exact top_ne_bot hx
      rw [hemp]
      exact isClosed_empty
    | top =>
      have huniv : witnessRHS ⁻¹' Set.Iic ⊤ = Set.univ := by
        ext x
        simp
      rw [huniv]
      exact isClosed_univ
    | coe c =>
      change IsClosed {x : ℝ | witnessRHS x ≤ (c : EReal)}
      have hset :
          {x : ℝ | witnessRHS x ≤ (c : EReal)} = Set.Ici (0 : ℝ) ∩ Set.Iic c := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic]
        rcases le_or_gt 0 x with hx | hx
        · simp only [witnessRHS_of_nonneg hx, hx, true_and]
          exact EReal.coe_le_coe_iff
        · simp [witnessRHS_of_neg hx, not_le.2 hx]
      rw [hset]
      exact isClosed_Ici.inter isClosed_Iic

private lemma weakDual_real_apply (a' : WeakDual ℝ ℝ) (x : ℝ) :
    a' x = x * a' 1 := by
  conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul, smul_eq_mul]

private lemma primalConjugate_witnessRHS_of_le {a' : WeakDual ℝ ℝ} (ha' : a' 1 ≤ 1) :
    primalConjugate witnessRHS a' = 0 := by
  refine le_antisymm ?_ ?_
  · rw [primalConjugate_le_iff]
    intro x
    rcases le_or_gt 0 x with hx | hx
    · rw [witnessRHS_of_nonneg hx, weakDual_real_apply, ← EReal.coe_sub, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      nlinarith
    · rw [witnessRHS_of_neg hx, EReal.sub_top]
      exact bot_le
  · have h0 := sub_le_primalConjugate witnessRHS 0 a'
    simpa [witnessRHS_of_nonneg le_rfl] using h0

private lemma primalConjugate_witnessRHS_of_gt {a' : WeakDual ℝ ℝ} (ha' : 1 < a' 1) :
    primalConjugate witnessRHS a' = ⊤ := by
  by_contra hne
  set M : ℝ := max ((primalConjugate witnessRHS a').toReal + 1) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_gt : (primalConjugate witnessRHS a').toReal < M :=
    lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hd_pos : 0 < a' 1 - 1 := sub_pos.2 ha'
  set x : ℝ := M / (a' 1 - 1)
  have hx_nonneg : 0 ≤ x := div_nonneg hM_pos.le hd_pos.le
  have hfy := (sub_le_primalConjugate witnessRHS x a').trans (EReal.le_coe_toReal hne)
  rw [witnessRHS_of_nonneg hx_nonneg, weakDual_real_apply, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hfy
  have hval : x * a' 1 - x = M := by
    have : x * a' 1 - x = x * (a' 1 - 1) := by ring
    rw [this]
    exact div_mul_cancel₀ M hd_pos.ne'
  linarith

/-- The effective domain of `primalConjugate witnessRHS` is the infinite closed half-space
$\{a' \in \mathbb{R}^\ast : a'(1) \le 1\}$. -/
theorem effectiveDomain_primalConjugate_witnessRHS :
    effectiveDomain (primalConjugate witnessRHS) = {a' : WeakDual ℝ ℝ | a' 1 ≤ 1} := by
  ext a'
  rw [mem_effectiveDomain_iff_ne_top, Set.mem_ofPred_eq]
  rcases le_or_gt (a' 1) 1 with h | h
  · simp [primalConjugate_witnessRHS_of_le h, h]
  · simp [primalConjugate_witnessRHS_of_gt h, not_le.2 h]

/-- A two-scenario family of Rockafellians on $\mathbb{R} \times \mathbb{R}$ with non-convex
projected conjugate epigraph $\mathcal{F}^\#$ and non-degenerate perturbation couplings, paired
with `Papers.«arxiv-2512.22561».witnessRHS` to witness the robust and deterministic right-hand-side
$S$-procedure characterizations. -/
def witnessRHSFamily (u : Fin 2) (p : ℝ × ℝ) : EReal :=
  have := Classical.propDecidable (0 ≤ p.1)
  if u = 0 then
    if 0 ≤ p.1 then ((p.1 + p.2 + 1 : ℝ) : EReal) else ⊤
  else
    if 0 ≤ p.1 then ((2 * p.1 + 2 * p.2 - 1 : ℝ) : EReal) else ⊤

theorem witnessRHSFamily_def :
    witnessRHSFamily = fun (u : Fin 2) (p : ℝ × ℝ) ↦
      if u = 0 then
        if 0 ≤ p.1 then ((p.1 + p.2 + 1 : ℝ) : EReal) else ⊤
      else
        if 0 ≤ p.1 then ((2 * p.1 + 2 * p.2 - 1 : ℝ) : EReal) else ⊤ := (rfl)

@[simp, grind =]
theorem witnessRHSFamily_zero (p : ℝ × ℝ) :
    witnessRHSFamily 0 p = if 0 ≤ p.1 then ((p.1 + p.2 + 1 : ℝ) : EReal) else ⊤ := (rfl)

@[simp, grind =]
theorem witnessRHSFamily_one (p : ℝ × ℝ) :
    witnessRHSFamily 1 p = if 0 ≤ p.1 then ((2 * p.1 + 2 * p.2 - 1 : ℝ) : EReal) else ⊤ := by
  rw [witnessRHSFamily_def]
  simp

private lemma fin_two_eq_zero_or_one (u : Fin 2) : u = 0 ∨ u = 1 := by
  rcases eq_or_ne u 0 with rfl | hu
  · exact Or.inl rfl
  · exact Or.inr (Fin.ext (by have := u.isLt; have := Fin.val_ne_of_ne hu; omega))

private lemma witnessRHSFamily_biconjugate_eq (u : Fin 2) :
    rockafellianBiconjugate (witnessRHSFamily u) = witnessRHSFamily u := by
  refine rockafellianBiconjugate_eq_of_convex_lsc ?_ ?_ ?_
  · rcases fin_two_eq_zero_or_one u with rfl | rfl
    · have hset :
          realEpigraph (witnessRHSFamily 0) =
            {q : (ℝ × ℝ) × ℝ | 0 ≤ q.1.1} ∩
              {q : (ℝ × ℝ) × ℝ | q.1.1 + q.1.2 + 1 ≤ q.2} := by
        ext ⟨⟨x, y⟩, r⟩
        simp only [mem_realEpigraph_iff, witnessRHSFamily_zero, Set.mem_inter_iff,
          Set.mem_ofPred_eq]
        by_cases hx : 0 ≤ x
        · simp only [hx, ↓reduceIte, true_and]
          norm_cast
        · simp [hx]
      rw [hset]
      refine Convex.inter ?_ ?_
      · exact (convex_Ici (0 : ℝ)).linear_preimage
          ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ))
      · have hlin :
            IsLinearMap ℝ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 + q.1.2 - q.2) :=
          (((LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).comp
            (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) - LinearMap.snd ℝ (ℝ × ℝ) ℝ).isLinear
        have heq :
            {q : (ℝ × ℝ) × ℝ | q.1.1 + q.1.2 + 1 ≤ q.2} =
              {q : (ℝ × ℝ) × ℝ | q.1.1 + q.1.2 - q.2 ≤ -1} := by
          ext q
          simp only [Set.mem_ofPred_eq]
          constructor <;> intro h <;> linarith
        rw [heq]
        exact convex_halfSpace_le hlin (-1)
    · have hset :
          realEpigraph (witnessRHSFamily 1) =
            {q : (ℝ × ℝ) × ℝ | 0 ≤ q.1.1} ∩
              {q : (ℝ × ℝ) × ℝ | 2 * q.1.1 + 2 * q.1.2 - 1 ≤ q.2} := by
        ext ⟨⟨x, y⟩, r⟩
        simp only [mem_realEpigraph_iff, witnessRHSFamily_one, Set.mem_inter_iff,
          Set.mem_ofPred_eq]
        by_cases hx : 0 ≤ x
        · simp only [hx, ↓reduceIte, true_and]
          norm_cast
        · simp [hx]
      rw [hset]
      refine Convex.inter ?_ ?_
      · exact (convex_Ici (0 : ℝ)).linear_preimage
          ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ))
      · have hlin :
            IsLinearMap ℝ (fun q : (ℝ × ℝ) × ℝ ↦ 2 * q.1.1 + 2 * q.1.2 - q.2) :=
          ((((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • LinearMap.snd ℝ ℝ ℝ).comp
            (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) - LinearMap.snd ℝ (ℝ × ℝ) ℝ).isLinear
        have heq :
            {q : (ℝ × ℝ) × ℝ | 2 * q.1.1 + 2 * q.1.2 - 1 ≤ q.2} =
              {q : (ℝ × ℝ) × ℝ | 2 * q.1.1 + 2 * q.1.2 - q.2 ≤ 1} := by
          ext q
          simp only [Set.mem_ofPred_eq]
          constructor <;> intro h <;> linarith
        rw [heq]
        exact convex_halfSpace_le hlin 1
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    induction r with
    | bot =>
      have hemp : witnessRHSFamily u ⁻¹' Set.Iic ⊥ = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ⟨x, y⟩ hp ↦ ?_
        rw [Set.mem_preimage, Set.mem_Iic] at hp
        rcases fin_two_eq_zero_or_one u with rfl | rfl <;> by_cases hx : 0 ≤ x
        · simp only [witnessRHSFamily_zero, hx, ↓reduceIte] at hp
          exact (EReal.coe_ne_bot _) (le_bot_iff.1 hp)
        · simp [hx] at hp
        · simp only [witnessRHSFamily_one, hx, ↓reduceIte] at hp
          exact (EReal.coe_ne_bot _) (le_bot_iff.1 hp)
        · simp [hx] at hp
      rw [hemp]
      exact isClosed_empty
    | top =>
      have huniv : witnessRHSFamily u ⁻¹' Set.Iic ⊤ = Set.univ := by
        ext p
        simp
      rw [huniv]
      exact isClosed_univ
    | coe c =>
      change IsClosed {p : ℝ × ℝ | witnessRHSFamily u p ≤ (c : EReal)}
      rcases fin_two_eq_zero_or_one u with rfl | rfl
      · have hset :
            {p : ℝ × ℝ | witnessRHSFamily 0 p ≤ (c : EReal)} =
              {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 + p.2 + 1 ≤ c} := by
          ext ⟨x, y⟩
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          by_cases hx : 0 ≤ x
          · simp only [witnessRHSFamily_zero, hx, ↓reduceIte, true_and]
            norm_cast
          · simp [hx]
        rw [hset]
        exact (isClosed_le continuous_const continuous_fst).inter
          (isClosed_le ((continuous_fst.add continuous_snd).add continuous_const) continuous_const)
      · have hset :
            {p : ℝ × ℝ | witnessRHSFamily 1 p ≤ (c : EReal)} =
              {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 2 * p.1 + 2 * p.2 - 1 ≤ c} := by
          ext ⟨x, y⟩
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          by_cases hx : 0 ≤ x
          · simp only [witnessRHSFamily_one, hx, ↓reduceIte, true_and]
            norm_cast
          · simp [hx]
        rw [hset]
        exact (isClosed_le continuous_const continuous_fst).inter
          (isClosed_le (((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd)).sub continuous_const) continuous_const)
  · intro ⟨x, y⟩
    rcases fin_two_eq_zero_or_one u with rfl | rfl <;> by_cases hx : 0 ≤ x
    · simp only [witnessRHSFamily_zero, hx, ↓reduceIte]
      exact EReal.coe_ne_bot _
    · simp [hx]
    · simp only [witnessRHSFamily_one, hx, ↓reduceIte]
      exact EReal.coe_ne_bot _
    · simp [hx]

private lemma realGraph_primalConjugate_witnessRHS_subset_detConjEpigraphProj :
    realGraph (primalConjugate witnessRHS) ⊆ detConjEpigraphProj (witnessRHSFamily 0) := by
  rintro ⟨a', r⟩ hgph
  rw [mem_realGraph_iff] at hgph
  have ha' : a' 1 ≤ 1 := by
    by_contra! hgt
    rw [primalConjugate_witnessRHS_of_gt hgt] at hgph
    exact EReal.coe_ne_top r hgph.symm
  rw [primalConjugate_witnessRHS_of_le ha'] at hgph
  have hr0 : r = 0 := EReal.coe_eq_zero.1 hgph.symm
  subst hr0
  rw [mem_detConjEpigraphProj_iff]
  refine ⟨StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ), ?_⟩
  rw [rockafellianConjugate_le_iff]
  rintro ⟨x, y⟩
  have hμ : (StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ) : WeakDual ℝ ℝ) y = y := rfl
  rw [hμ, witnessRHSFamily_zero, weakDual_real_apply a' x]
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith
  · simp only [hx, ↓reduceIte, EReal.sub_top]
    exact bot_le

/-- `Papers.«arxiv-2512.22561».witnessRHS` and `Papers.«arxiv-2512.22561».witnessRHSFamily`
simultaneously satisfy `IsProperConvexLsc witnessRHS`, non-constancy of `witnessRHS`, infinitude
of `effectiveDomain (primalConjugate witnessRHS)`, tilted zero-perturbation biconjugate infimum
equality and finiteness across `effectiveDomain (primalConjugate witnessRHS)`, weak*-closed
convexity of the non-convex projected conjugate epigraph $\mathcal{F}^\#$ regarding
$\mathrm{gph}\,h^\ast$, $(\mathfrak{A}_h)$ (while scenario $1$ alone violates $(\mathbb{A}_h)$),
$(\mathfrak{B}_h)$, and `IsValidRobustSProcedureRHS`. -/
theorem witnessRHSFamily_joint_nonvacuity :
    IsProperConvexLsc witnessRHS ∧
    witnessRHS 0 ≠ witnessRHS 1 ∧
    (effectiveDomain (primalConjugate witnessRHS)).Infinite ∧
    (∀ a' ∈ effectiveDomain (primalConjugate witnessRHS),
      (⨅ x : ℝ, ((⨆ u : Fin 2, witnessRHSFamily u (x, 0)) - (a' x : EReal))) =
          (⨅ x : ℝ, ((⨆ u : Fin 2,
            rockafellianBiconjugate (witnessRHSFamily u) (x, 0)) - (a' x : EReal))) ∧
        (⨅ x : ℝ, ((⨆ u : Fin 2,
          rockafellianBiconjugate (witnessRHSFamily u) (x, 0)) - (a' x : EReal))) ≠ ⊤) ∧
    IsClosedConvexRegarding (conjEpigraphProj witnessRHSFamily)
      (realGraph (primalConjugate witnessRHS)) ∧
    ¬ Convex ℝ (conjEpigraphProj witnessRHSFamily) ∧
    StmtRobAh witnessRHSFamily witnessRHS ∧
    ¬ StmtDetAh (witnessRHSFamily 1) witnessRHS ∧
    StmtRobBh witnessRHSFamily witnessRHS ∧
    IsValidRobustSProcedureRHS witnessRHSFamily witnessRHS := by
  have hh : IsProperConvexLsc witnessRHS := isProperConvexLsc_witnessRHS
  have hnc : witnessRHS 0 ≠ witnessRHS 1 := by
    rw [witnessRHS_of_nonneg le_rfl, witnessRHS_of_nonneg zero_le_one]
    norm_cast
  have hinf : (effectiveDomain (primalConjugate witnessRHS)).Infinite := by
    rw [effectiveDomain_primalConjugate_witnessRHS]
    let f : ℕ → WeakDual ℝ ℝ := fun n ↦
      StrongDual.toWeakDual ((-(n : ℝ)) • ContinuousLinearMap.id ℝ ℝ)
    have hfn (k : ℕ) : f k 1 = -(k : ℝ) := mul_one (-(k : ℝ))
    have hf_inj : Function.Injective f := by
      intro m n hmn
      have h1 : f m 1 = f n 1 := congrArg (fun φ : WeakDual ℝ ℝ ↦ φ 1) hmn
      rw [hfn, hfn, neg_inj, Nat.cast_inj] at h1
      exact h1
    refine Set.infinite_of_injective_forall_mem hf_inj fun n ↦ ?_
    rw [Set.mem_ofPred_eq, hfn]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hH3 : ∀ a' ∈ effectiveDomain (primalConjugate witnessRHS),
      (⨅ x : ℝ, ((⨆ u : Fin 2, witnessRHSFamily u (x, 0)) - (a' x : EReal))) =
          (⨅ x : ℝ, ((⨆ u : Fin 2,
            rockafellianBiconjugate (witnessRHSFamily u) (x, 0)) - (a' x : EReal))) ∧
        (⨅ x : ℝ, ((⨆ u : Fin 2,
          rockafellianBiconjugate (witnessRHSFamily u) (x, 0)) - (a' x : EReal))) ≠ ⊤ := by
    refine inf_iSup_sub_eq_and_ne_top_of_biconjugate_eq
      (fun u x ↦ (congrFun (witnessRHSFamily_biconjugate_eq u) (x, 0)).symm) ⟨0, ?_⟩
    have hle : (⨆ u : Fin 2, witnessRHSFamily u (0, 0)) ≤ ((1 : ℝ) : EReal) := by
      refine iSup_le fun u ↦ ?_
      rcases fin_two_eq_zero_or_one u with rfl | rfl
      · simp
      · simp only [witnessRHSFamily_one, le_refl, ↓reduceIte]
        norm_cast
    exact ne_top_of_le_ne_top (EReal.coe_ne_top 1) hle
  have hH4 : IsClosedConvexRegarding (conjEpigraphProj witnessRHSFamily)
      (realGraph (primalConjugate witnessRHS)) := by
    rw [isClosedConvexRegarding_iff_subset]
    rintro p ⟨-, hp_gph⟩
    rcases mem_detConjEpigraphProj_iff.1
      (realGraph_primalConjugate_witnessRHS_subset_detConjEpigraphProj hp_gph) with ⟨μ, hμ⟩
    exact mem_conjEpigraphProj_iff.2 ⟨0, μ, hμ⟩
  have hnot_conv : ¬ Convex ℝ (conjEpigraphProj witnessRHSFamily) := by
    intro hconv
    let ι : WeakDual ℝ ℝ := StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)
    let ι₂ : WeakDual ℝ ℝ := StrongDual.toWeakDual ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    have hι (z : ℝ) : ι z = z := rfl
    have hι₂ (z : ℝ) : ι₂ z = 2 * z := rfl
    have hmid_eval (z : ℝ) :
        (((1 / 2 : ℝ) • (ι, (-1 : ℝ)) + (1 / 2 : ℝ) • (ι₂, (1 : ℝ))).1 : WeakDual ℝ ℝ) z =
          (1 / 2) * z + (1 / 2) * (2 * z) := rfl
    have hmid_snd :
        ((1 / 2 : ℝ) • (ι, (-1 : ℝ)) + (1 / 2 : ℝ) • (ι₂, (1 : ℝ))).2 =
          (1 / 2 : ℝ) * (-1) + (1 / 2) * 1 := rfl
    have hp₀ : (ι, (-1 : ℝ)) ∈ conjEpigraphProj witnessRHSFamily := by
      rw [mem_conjEpigraphProj_iff]
      refine ⟨0, ι, rockafellianConjugate_le_iff.2 fun ⟨x, y⟩ ↦ ?_⟩
      rw [witnessRHSFamily_zero]
      by_cases hx : 0 ≤ x
      · simp only [hx, ↓reduceIte, hι, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
      · simp only [hx, ↓reduceIte, EReal.sub_top]
        exact bot_le
    have hp₁ : (ι₂, (1 : ℝ)) ∈ conjEpigraphProj witnessRHSFamily := by
      rw [mem_conjEpigraphProj_iff]
      refine ⟨1, ι₂, rockafellianConjugate_le_iff.2 fun ⟨x, y⟩ ↦ ?_⟩
      rw [witnessRHSFamily_one]
      by_cases hx : 0 ≤ x
      · simp only [hx, ↓reduceIte, hι₂, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
      · simp only [hx, ↓reduceIte, EReal.sub_top]
        exact bot_le
    have hmid := hconv hp₀ hp₁ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    rcases mem_conjEpigraphProj_iff.1 hmid with ⟨u, μ, hμ⟩
    rcases fin_two_eq_zero_or_one u with rfl | rfl
    · have hfy := (sub_le_rockafellianConjugate (witnessRHSFamily 0) (4, 0) _).trans hμ
      rw [hmid_eval 4, hmid_snd, map_zero, add_zero, witnessRHSFamily_zero] at hfy
      simp only [(by norm_num : (0 : ℝ) ≤ 4), ↓reduceIte, ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hfy
      linarith
    · have hfy := (sub_le_rockafellianConjugate (witnessRHSFamily 1) (0, 0) _).trans hμ
      rw [hmid_eval 0, hmid_snd, map_zero, add_zero, witnessRHSFamily_one] at hfy
      simp only [le_refl, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
      linarith
  have hAh : StmtRobAh witnessRHSFamily witnessRHS := by
    rw [stmtRobAh_iff]
    intro x
    refine le_trans ?_ (le_iSup (fun u : Fin 2 ↦ witnessRHSFamily u (x, 0)) 0)
    rcases le_or_gt 0 x with hx | hx
    · simp only [witnessRHS_of_nonneg hx, witnessRHSFamily_zero, hx, ↓reduceIte, add_zero,
        EReal.coe_le_coe_iff]
      linarith
    · simp [witnessRHS_of_neg hx, witnessRHSFamily_zero, not_le.2 hx]
  have hnot_det1 : ¬ StmtDetAh (witnessRHSFamily 1) witnessRHS := by
    intro hdet
    have h0 := stmtDetAh_iff.1 hdet 0
    simp only [witnessRHS_of_nonneg le_rfl, witnessRHSFamily_one, le_refl, ↓reduceIte] at h0
    norm_cast at h0
  have hval : IsValidRobustSProcedureRHS witnessRHSFamily witnessRHS :=
    isValidRobustSProcedureRHS_of_inf_sub_eq_and_isClosedConvexRegarding hh hH3 hH4
  have hBh : StmtRobBh witnessRHSFamily witnessRHS :=
    (isValidRobustSProcedureRHS_iff.1 hval).1 hAh
  exact ⟨hh, hnc, hinf, hH3, hH4, hnot_conv, hAh, hnot_det1, hBh, hval⟩

/-- `Papers.«arxiv-2512.22561».witnessRHS` and `Papers.«arxiv-2512.22561».witnessRHSFamily 0`
simultaneously satisfy `IsProperConvexLsc witnessRHS`, tilted zero-perturbation biconjugate
infimum equality and finiteness across `effectiveDomain (primalConjugate witnessRHS)`,
weak*-closedness of the deterministic projected conjugate epigraph regarding
$\mathrm{gph}\,h^\ast$, $(\mathbb{A}_h)$, $(\mathbb{B}_h)$, and `IsValidSProcedureRHS`. -/
theorem witnessRHS_det_joint_nonvacuity :
    IsProperConvexLsc witnessRHS ∧
    (∀ a' ∈ effectiveDomain (primalConjugate witnessRHS),
      (⨅ x : ℝ, (witnessRHSFamily 0 (x, 0) - (a' x : EReal))) =
          (⨅ x : ℝ, (rockafellianBiconjugate (witnessRHSFamily 0) (x, 0) - (a' x : EReal))) ∧
        (⨅ x : ℝ, (rockafellianBiconjugate (witnessRHSFamily 0) (x, 0) - (a' x : EReal))) ≠ ⊤) ∧
    IsClosedRegarding (detConjEpigraphProj (witnessRHSFamily 0))
      (realGraph (primalConjugate witnessRHS)) ∧
    StmtDetAh (witnessRHSFamily 0) witnessRHS ∧
    StmtDetBh (witnessRHSFamily 0) witnessRHS ∧
    IsValidSProcedureRHS (witnessRHSFamily 0) witnessRHS := by
  have hh : IsProperConvexLsc witnessRHS := isProperConvexLsc_witnessRHS
  have hH5 : ∀ a' ∈ effectiveDomain (primalConjugate witnessRHS),
      (⨅ x : ℝ, (witnessRHSFamily 0 (x, 0) - (a' x : EReal))) =
          (⨅ x : ℝ, (rockafellianBiconjugate (witnessRHSFamily 0) (x, 0) - (a' x : EReal))) ∧
        (⨅ x : ℝ, (rockafellianBiconjugate (witnessRHSFamily 0) (x, 0) - (a' x : EReal))) ≠ ⊤ := by
    refine inf_sub_eq_and_ne_top_of_biconjugate_eq
      (fun x ↦ (congrFun (witnessRHSFamily_biconjugate_eq 0) (x, 0)).symm) ⟨0, ?_⟩
    simp only [witnessRHSFamily_zero, le_refl, ↓reduceIte, add_zero]
    exact EReal.coe_ne_top _
  have hH6 : IsClosedRegarding (detConjEpigraphProj (witnessRHSFamily 0))
      (realGraph (primalConjugate witnessRHS)) :=
    isClosedRegarding_iff_subset.2 fun _ ⟨_, hgph⟩ ↦
      realGraph_primalConjugate_witnessRHS_subset_detConjEpigraphProj hgph
  have hAh : StmtDetAh (witnessRHSFamily 0) witnessRHS := by
    rw [stmtDetAh_iff]
    intro x
    rcases le_or_gt 0 x with hx | hx
    · simp only [witnessRHS_of_nonneg hx, witnessRHSFamily_zero, hx, ↓reduceIte, add_zero,
        EReal.coe_le_coe_iff]
      linarith
    · simp [witnessRHS_of_neg hx, witnessRHSFamily_zero, not_le.2 hx]
  have hval : IsValidSProcedureRHS (witnessRHSFamily 0) witnessRHS :=
    isValidSProcedureRHS_of_inf_sub_eq_and_isClosedRegarding hh hH5 hH6
  have hBh : StmtDetBh (witnessRHSFamily 0) witnessRHS :=
    (isValidSProcedureRHS_iff.1 hval).1 hAh
  exact ⟨hh, hH5, hH6, hAh, hBh, hval⟩

end NonVacuityWitness

end Papers.arxiv_2512_22561

end

end
