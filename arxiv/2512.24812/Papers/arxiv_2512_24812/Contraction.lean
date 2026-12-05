module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Castorrini and Théophile Dolmaire,
   "Four collapsing one-dimensional particles: a dynamical system approach of the spherical
   billiard reduction", arXiv:2512.24812 (v2), https://arxiv.org/abs/2512.24812. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2512_24812.PiecewiseLinear

/-!
# Quadrant Invariance, Switching Discontinuity, and Inverse-Mass Contraction Theory

Forward invariance of the billiard quadrant, non-existence of continuous extensions across the
switching planes $\alpha y - x = 0$ and $\alpha y - z = 0$, Euclidean norm expansion
counterexamples, and global contraction of $\mathfrak{P}_r$ in the four-particle inverse-mass
quadratic form for Roberto Castorrini and Théophile Dolmaire, `arXiv:2512.24812v2` (under standard
Lean axioms).

## Main declarations

- **Quadrant invariance and switching discontinuity**: `piecewiseBToB_mem_openQuadrantCone_iff`,
  `piecewiseBToB_mem_openQuadrantCone_of_coord_one_eq_zero`,
  `piecewiseBToB_mem_openQuadrantCone_of_mem_regularBilliardLocus`,
  `piecewiseBToB_mem_quadrantCone_of_mul_nonpos`, `piecewiseBToB_mem_quadrantCone_of_mem`,
  `sphericalBToB_mem_billiardDomainX_of_mul_nonpos`, `projBToB_mk_eq_of_mem_branchCone`,
  `matAct_bToBMatrix1_ne_bToBMatrix2_of_switching`,
  `euclidCross_bToBMatrix1_bToBMatrix2_switching`,
  `not_exists_continuousOn_quadrantCone_eqOn_piecewiseBToB`,
  `not_exists_continuousOn_posBilliardDomainX_eqOn_sphericalBToB`.
- **Euclidean non-contraction vs. inverse-mass contraction**:
  `lt_norm_piecewiseBToB_counterexample`, `lt_norm_piecewiseBToB_branchOne_counterexample`,
  `not_forall_norm_piecewiseBToB_le`, `invMassNormSq`,
  `norm_sq_mul_two_sub_sqrt_two_le_invMassNormSq`,
  `invMassNormSq_le_norm_sq_mul_two_add_sqrt_two`, `invMassNormSq_matAct_bToBMatrix_one`,
  `invMassNormSq_matAct_bToBMatrix_lt`, `invMassNormSq_matAct_bToBMatrix_le`,
  `invMassNormSq_piecewiseBToB_le`, `invMassNormSq_iterate_piecewiseBToB_le`,
  `norm_iterate_piecewiseBToB_le`, `tendsto_iterate_piecewiseBToB_zero`,
  `piecewiseBToB_eq_self_iff`.

## Source correspondence

- Section 3: Remarks 3.5–3.6 (forward invariance of
  $\{x \geq 0, z \leq 0\}$ and non-existence of continuous extensions across switching
  planes).
- Section 8: global radial contraction, exponential convergence
  $(\mathfrak{P}_r)^n(u) \to 0$, and uniqueness of the origin fixed point for $r \in [0, 1)$.

## Formalization Notes

- **Metric of contraction in Section 8**: In the standard
  Euclidean norm $\|\cdot\|_2$, $\mathfrak{P}_r$ can strictly expand regular vectors (e.g.
  $r = 4/5$, $u = (1, 1, -5) \in \mathrm{branchCone}(4/5, 2)$,
  `lt_norm_piecewiseBToB_counterexample`, `not_forall_norm_piecewiseBToB_le`). Instead, every
  branch matrix $P_s(r)$ and $\mathfrak{P}_r$ is a strict contraction in the canonical
  four-particle inverse-mass quadratic form `invMassNormSq` with factor $(1 + r)/2 < 1$ for
  $r \in (0, 1)$, yielding exponential Euclidean decay $(\mathfrak{P}_r)^n(u) \to 0$ with
  sharp prefactor $1 + \sqrt{2}$ (`norm_iterate_piecewiseBToB_le`,
  `tendsto_iterate_piecewiseBToB_zero`).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix RealInnerProductSpace

namespace Papers.arxiv_2512_24812

noncomputable section

/-! ### Quadrant invariance and switching-surface discontinuity -/

/-- Exact characterization of when `piecewiseBToB r` maps an element of `openQuadrantCone` back
into `openQuadrantCone` (for $0 < r$): precisely away from $\alpha u_1 - u_0 = 0$ and
$\alpha u_1 - u_2 = 0$, including $u_1 = 0$. -/
theorem piecewiseBToB_mem_openQuadrantCone_iff {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ openQuadrantCone) :
    piecewiseBToB r u ∈ openQuadrantCone ↔
      restitutionAlpha r * u 1 - u 0 ≠ 0 ∧ restitutionAlpha r * u 1 - u 2 ≠ 0 := by
  refine ⟨fun hout ↦ ?_, fun hsw ↦ ?_⟩
  · have hu₀ : orientVec u = u := orientVec_eq_self_of_pos hu.1
    have hα : 0 < restitutionAlpha r := restitutionAlpha_pos (by linarith)
    refine ⟨fun hαx ↦ ?_, fun hαz ↦ ?_⟩
    · have hb : branchOf r u = .two := by
        rw [branchOf_def]; dsimp only; rw [hu₀]; split_ifs with h1 h3
        · linarith [h1.2]
        · nlinarith [h3.1, hu.1]
        · rfl
      rw [piecewiseBToB_def] at hout; dsimp only at hout
      rw [hu₀, hb, bToBMatrix_two, matAct_bToBMatrix2, mem_openQuadrantCone_iff,
        vec3Mk_apply_zero, hαx] at hout; simp at hout
    · have hb : branchOf r u = .two := by
        rw [branchOf_def]; dsimp only; rw [hu₀]; split_ifs with h1 h3
        · nlinarith [h1.1, hu.2]
        · linarith [h3.2]
        · rfl
      rw [piecewiseBToB_def] at hout; dsimp only at hout
      rw [hu₀, hb, bToBMatrix_two, matAct_bToBMatrix2, mem_openQuadrantCone_iff,
        vec3Mk_apply_two, hαz] at hout; simp at hout
  · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp ((mem_iUnion_branchCone_iff (by linarith) u).mpr ⟨hu, hsw⟩)
    exact piecewiseBToB_mem_openQuadrantCone_of_mem_branchCone hr hs

/-- Vectors in `openQuadrantCone` on $u_1 = 0$ are mapped into `openQuadrantCone` by
`piecewiseBToB r` for $0 < r$. -/
theorem piecewiseBToB_mem_openQuadrantCone_of_coord_one_eq_zero {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ openQuadrantCone) (hy : u 1 = 0) :
    piecewiseBToB r u ∈ openQuadrantCone :=
  piecewiseBToB_mem_openQuadrantCone_of_mem_branchCone hr
    (mem_branchCone_two_of_coord_one_eq_zero r hu hy)

/-- Every point of `regularBilliardLocus r` is mapped into `openQuadrantCone` by `piecewiseBToB r`
when $0 < r$. -/
theorem piecewiseBToB_mem_openQuadrantCone_of_mem_regularBilliardLocus {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ regularBilliardLocus r) :
    piecewiseBToB r u ∈ openQuadrantCone := by
  rw [← piecewiseBToB_orientVec]
  exact piecewiseBToB_mem_openQuadrantCone_of_mem_branchCone hr
    (orientVec_mem_branchCone_of_mem_regularBilliardLocus (by linarith) hu)

private lemma orientVec_mem_quadrantCone_of_mul_nonpos {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u 0 * u 2 ≤ 0) : orientVec u ∈ quadrantCone := by
  have hdich : (0 ≤ u 0 ∧ u 2 ≤ 0) ∨ (u 0 ≤ 0 ∧ 0 ≤ u 2) := by
    rcases le_or_gt 0 (u 0) with hx | hx <;> rcases le_or_gt (u 2) 0 with hz | hz
    · exact Or.inl ⟨hx, hz⟩
    · exact Or.inr ⟨(by nlinarith : u 0 = 0).le, hz.le⟩
    · exact Or.inr ⟨hx.le, (by nlinarith : u 2 = 0).ge⟩
    · exact Or.inr ⟨hx.le, hz.le⟩
  rw [orientVec_def, mem_quadrantCone_iff]; split_ifs with h
  · simp only [WithLp.ofLp_neg, Pi.neg_apply, Left.nonneg_neg_iff, Left.neg_nonpos_iff]
    rcases hdich with ⟨hx, hz⟩ | ⟨hx, hz⟩
    · rcases h with h0 | ⟨hx0, hz0⟩ | ⟨hx0, hz0, _⟩ <;> exact ⟨by linarith, by linarith⟩
    · exact ⟨hx, hz⟩
  · push Not at h
    rcases hdich with ⟨hx, hz⟩ | ⟨hx, hz⟩
    · exact ⟨hx, hz⟩
    · exact ⟨by linarith [h.1], h.2.1 (by linarith [h.1])⟩

/-- For $0 \leq r$ and any $u \in \mathbb{R}^3$ with $u_0 u_2 \leq 0$, `piecewiseBToB r u` lies in
`quadrantCone`. -/
theorem piecewiseBToB_mem_quadrantCone_of_mul_nonpos {r : ℝ} (hr : 0 ≤ r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u 0 * u 2 ≤ 0) :
    piecewiseBToB r u ∈ quadrantCone :=
  piecewiseBToB_mem_quadrantCone hr (orientVec_mem_quadrantCone_of_mul_nonpos hu)

/-- Forward invariance of `quadrantCone` under `piecewiseBToB r` for $0 \leq r$. -/
theorem piecewiseBToB_mem_quadrantCone_of_mem {r : ℝ} (hr : 0 ≤ r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ quadrantCone) :
    piecewiseBToB r u ∈ quadrantCone :=
  piecewiseBToB_mem_quadrantCone_of_mul_nonpos hr (mul_nonpos_of_nonneg_of_nonpos hu.1 hu.2)

/-- For $0 < r$ and any nonzero $u \neq 0$ with $u_0 u_2 \leq 0$, `sphericalBToB r u` lies in
`billiardDomainX`. -/
theorem sphericalBToB_mem_billiardDomainX_of_mul_nonpos {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu_ne : u ≠ 0) (hu : u 0 * u 2 ≤ 0) :
    sphericalBToB r u ∈ billiardDomainX := by
  have hp := piecewiseBToB_mem_quadrantCone_of_mul_nonpos hr.le hu
  have hc : 0 ≤ ‖piecewiseBToB r u‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  rw [mem_billiardDomainX_iff]
  refine ⟨norm_sphericalBToB hr.ne' hu_ne, Or.inl ?_⟩
  rw [sphericalBToB_def]; exact ⟨mul_nonneg hc hp.1, mul_nonpos_of_nonneg_of_nonpos hc hp.2⟩

/-- On each open branch cone `branchCone r s` ($r \neq 0$), `projBToB r hr` acts linearly via
`bToBMatrix r s`. -/
theorem projBToB_mk_eq_of_mem_branchCone {r : ℝ} (hr : r ≠ 0) {s : BranchSymbol}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ branchCone r s) (hu_ne : u ≠ 0) :
    projBToB r hr (Projectivization.mk ℝ u hu_ne) =
      Projectivization.mk ℝ (matAct (bToBMatrix r s) u)
        (matAct_ne_zero_of_det_ne_zero (det_bToBMatrix_ne_zero hr s) hu_ne) := by
  rw [projBToB_mk]; congr 1; exact piecewiseBToB_eq_matAct_of_mem_branchCone hu

/-- Along the switching plane $\alpha u_1 = u_0$, the branch matrices $P_1$ and $P_2$ disagree at
every point with $u_1 \neq 0$ whenever $r \neq 0$. -/
theorem matAct_bToBMatrix1_ne_bToBMatrix2_of_switching {r : ℝ} (hr : r ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)} (hy : u 1 ≠ 0)
    (hswitch : restitutionAlpha r * u 1 = u 0) :
    matAct (bToBMatrix1 r) u ≠ matAct (bToBMatrix2 r) u := by
  intro heq
  have hcomb : r * ((matAct (bToBMatrix1 r) u) 1 - (matAct (bToBMatrix2 r) u) 1) -
      restitutionAlpha r * ((matAct (bToBMatrix1 r) u) 2 - (matAct (bToBMatrix2 r) u) 2) = 0 := by
    rw [heq]; ring
  rw [matAct_bToBMatrix1, matAct_bToBMatrix2] at hcomb
  simp only [vec3Mk_apply_one, vec3Mk_apply_two, ← hswitch] at hcomb
  have hval : -2 * r ^ 2 * u 1 = 0 := by linear_combination hcomb
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr)) hy hval

/-- At $u_* = (\alpha, 1, -1)$, the cross product $P_1 u_* \wedge P_2 u_*$ has first coordinate
$\frac{3}{2} r^2 (r + 1)$, so $P_1 u_*$ and $P_2 u_*$ are non-collinear whenever $r \neq 0$ and
$r \neq -1$. -/
theorem euclidCross_bToBMatrix1_bToBMatrix2_switching (r : ℝ) :
    let u := vec3Mk (restitutionAlpha r) 1 (-1)
    euclidCross (matAct (bToBMatrix1 r) u) (matAct (bToBMatrix2 r) u) 0 =
      3 / 2 * r ^ 2 * (r + 1) := by
  dsimp only
  rw [matAct_bToBMatrix1, matAct_bToBMatrix2, euclidCross_apply_zero, restitutionAlpha_def]
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]; ring

private lemma continuous_vec3Mk {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun a ↦ vec3Mk (f a) (g a) (h a) := by
  have heq : (fun a ↦ vec3Mk (f a) (g a) (h a)) =
      fun a ↦ f a • basisEx + g a • basisEy + h a • basisEz :=
    funext fun a ↦ by apply vec3_ext <;> simp [basisEx_def, basisEy_def, basisEz_def]
  rw [heq]
  exact ((hf.smul continuous_const).add (hg.smul continuous_const)).add (hh.smul continuous_const)

private lemma continuous_matAct (M : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (matAct M) := by
  have cCoord (i : Fin 3) : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ u i :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have heq : matAct M = fun u ↦ vec3Mk (matAct M u 0) (matAct M u 1) (matAct M u 2) :=
    funext fun u ↦ vec3_eq_vec3Mk (matAct M u)
  rw [heq]
  refine continuous_vec3Mk ?_ ?_ ?_ <;>
    simp only [matAct_apply_zero, matAct_apply_one, matAct_apply_two] <;>
    exact ((continuous_const.mul (cCoord 0)).add (continuous_const.mul (cCoord 1))).add
      (continuous_const.mul (cCoord 2))

private lemma switching_approx_sequences {r : ℝ} (hr : 0 < r) :
    ∃ uPlus uMinus : ℕ → EuclideanSpace ℝ (Fin 3),
      (∀ n, uPlus n ∈ branchCone r .one) ∧ (∀ n, uMinus n ∈ branchCone r .two) ∧
      (∀ n, 0 < (uMinus n) 1) ∧
      Filter.Tendsto uPlus Filter.atTop (nhds (vec3Mk (restitutionAlpha r) 1 (-1))) ∧
      Filter.Tendsto uMinus Filter.atTop (nhds (vec3Mk (restitutionAlpha r) 1 (-1))) := by
  have hα : 0 < restitutionAlpha r := restitutionAlpha_pos (by linarith)
  let eps : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  have heps_pos (n : ℕ) : 0 < eps n := by positivity
  have heps_lt (n : ℕ) : eps n < 1 := by rw [div_lt_one (by positivity)]; linarith
  have heps_lim : Filter.Tendsto eps Filter.atTop (nhds 0) := by
    have heq : eps = (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) ∘ fun n ↦ n + 1 := by
      ext n; simp [eps]; ring_nf
    rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
  let fPlus : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ vec3Mk (restitutionAlpha r) (1 + t) (-1)
  let fMinus : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ vec3Mk (restitutionAlpha r) (1 - t) (-1)
  refine ⟨fPlus ∘ eps, fMinus ∘ eps, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, ?_, ?_⟩
  · rw [mem_branchCone_one_iff]
    simp only [Function.comp_apply, fPlus, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
    exact ⟨hα, by norm_num, by linarith [heps_pos n], by nlinarith [heps_pos n]⟩
  · rw [mem_branchCone_two_iff]
    simp only [Function.comp_apply, fMinus, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
    exact ⟨hα, by norm_num, by nlinarith [heps_pos n], by nlinarith [heps_lt n]⟩
  · simp only [Function.comp_apply, fMinus, vec3Mk_apply_one]; linarith [heps_lt n]
  · have hc : Continuous fPlus :=
      continuous_vec3Mk continuous_const (continuous_const.add continuous_id) continuous_const
    exact (show fPlus 0 = vec3Mk (restitutionAlpha r) 1 (-1) by simp [fPlus]) ▸
      (hc.tendsto 0).comp heps_lim
  · have hc : Continuous fMinus :=
      continuous_vec3Mk continuous_const (continuous_const.sub continuous_id) continuous_const
    exact (show fMinus 0 = vec3Mk (restitutionAlpha r) 1 (-1) by simp [fMinus]) ▸
      (hc.tendsto 0).comp heps_lim

/-- For $0 < r$, `piecewiseBToB r` admits no extension from `⋃ s, branchCone r s` to a map
continuous on `quadrantCone`. -/
theorem not_exists_continuousOn_quadrantCone_eqOn_piecewiseBToB {r : ℝ} (hr : 0 < r) :
    ¬ ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContinuousOn g quadrantCone ∧
          Set.EqOn g (piecewiseBToB r) (⋃ s : BranchSymbol, branchCone r s) := by
  rintro ⟨g, hg_cont, hg_eq⟩
  obtain ⟨uPlus, uMinus, hP1, hM2, _, hPlim, hMlim⟩ := switching_approx_sequences hr
  set uStar := vec3Mk (restitutionAlpha r) 1 (-1)
  have huStar : uStar ∈ quadrantCone :=
    ⟨(restitutionAlpha_pos (by linarith)).le, by norm_num [uStar]⟩
  have hgP : Filter.Tendsto (fun n ↦ matAct (bToBMatrix1 r) (uPlus n)) Filter.atTop
      (nhds (g uStar)) := by
    have heq : (fun n ↦ matAct (bToBMatrix1 r) (uPlus n)) = g ∘ uPlus := by
      ext n; simp [hg_eq (Set.mem_iUnion.mpr ⟨.one, hP1 n⟩),
        piecewiseBToB_eq_matAct_of_mem_branchCone (hP1 n)]
    rw [heq]; exact (hg_cont uStar huStar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within uPlus hPlim
        (Filter.Eventually.of_forall fun n ↦
          openQuadrantCone_subset_quadrantCone (branchCone_subset_openQuadrantCone r .one (hP1 n))))
  have hgM : Filter.Tendsto (fun n ↦ matAct (bToBMatrix2 r) (uMinus n)) Filter.atTop
      (nhds (g uStar)) := by
    have heq : (fun n ↦ matAct (bToBMatrix2 r) (uMinus n)) = g ∘ uMinus := by
      ext n; simp [hg_eq (Set.mem_iUnion.mpr ⟨.two, hM2 n⟩),
        piecewiseBToB_eq_matAct_of_mem_branchCone (hM2 n)]
    rw [heq]; exact (hg_cont uStar huStar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within uMinus hMlim
        (Filter.Eventually.of_forall fun n ↦
          openQuadrantCone_subset_quadrantCone (branchCone_subset_openQuadrantCone r .two (hM2 n))))
  have heq1 := tendsto_nhds_unique hgP (((continuous_matAct (bToBMatrix1 r)).tendsto uStar).comp
    hPlim)
  have heq2 := tendsto_nhds_unique hgM (((continuous_matAct (bToBMatrix2 r)).tendsto uStar).comp
    hMlim)
  exact matAct_bToBMatrix1_ne_bToBMatrix2_of_switching hr.ne' (by simp [uStar]) (by simp [uStar])
    (heq1.symm.trans heq2)

private lemma inv_norm_smul_mem_strictRegularBilliardLocus {r : ℝ} (hr : -1 < r)
    {s : BranchSymbol} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ branchCone r s) (hvy : v 1 ≠ 0) :
    ‖v‖⁻¹ • v ∈ strictRegularBilliardLocus r ∧ ‖v‖⁻¹ • v ∈ posBilliardDomainX := by
  have hv_ne : v ≠ 0 := fun h0 ↦ (branchCone_subset_openQuadrantCone r s hv).1.ne' (by simp [h0])
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hcone := smul_mem_branchCone (inv_pos.mpr hvn) hv
  obtain ⟨hopen, hsw⟩ := (mem_iUnion_branchCone_iff hr _).mp (Set.mem_iUnion.mpr ⟨s, hcone⟩)
  have hnorm1 : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
  exact ⟨⟨⟨(mem_billiardDomainX_iff _).mpr ⟨hnorm1, Or.inl ⟨hopen.1.le, hopen.2.le⟩⟩,
    hopen.1.ne', hopen.2.ne, hsw⟩, mul_ne_zero (inv_ne_zero hvn.ne') hvy⟩,
    (mem_posBilliardDomainX_iff _).mpr ⟨hnorm1, hopen.1.le, hopen.2.le⟩⟩

/-- For $0 < r$, `sphericalBToB r` admits no extension from `strictRegularBilliardLocus r` to a map
continuous on `posBilliardDomainX`. -/
theorem not_exists_continuousOn_posBilliardDomainX_eqOn_sphericalBToB {r : ℝ} (hr : 0 < r) :
    ¬ ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContinuousOn g posBilliardDomainX ∧
          Set.EqOn g (sphericalBToB r) (strictRegularBilliardLocus r) := by
  rintro ⟨g, hg_cont, hg_eq⟩
  obtain ⟨uPlus, uMinus, hP1, hM2, hMy, hPlim, hMlim⟩ := switching_approx_sequences hr
  set uStar := vec3Mk (restitutionAlpha r) 1 (-1)
  have huStar_ne : uStar ≠ 0 := by simp [uStar]
  have huStar_pos : 0 < ‖uStar‖ := norm_pos_iff.mpr huStar_ne
  set xStar := ‖uStar‖⁻¹ • uStar
  have hxStar : xStar ∈ posBilliardDomainX :=
    (mem_posBilliardDomainX_iff _).mpr ⟨by rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr huStar_pos), inv_mul_cancel₀ huStar_pos.ne'],
      mul_nonneg (inv_nonneg.mpr huStar_pos.le) (restitutionAlpha_pos (by linarith)).le,
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr huStar_pos.le) (by norm_num [uStar])⟩
  have hnorm_lim {f : ℕ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
      (hw : w ≠ 0) (hf : Filter.Tendsto f Filter.atTop (nhds w)) :
      Filter.Tendsto (fun n ↦ ‖f n‖⁻¹ • f n) Filter.atTop (nhds (‖w‖⁻¹ • w)) :=
    (hf.norm.inv₀ (norm_ne_zero_iff.mpr hw)).smul hf
  let xPlus : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦ ‖uPlus n‖⁻¹ • uPlus n
  let xMinus : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦ ‖uMinus n‖⁻¹ • uMinus n
  have hxP (n : ℕ) := inv_norm_smul_mem_strictRegularBilliardLocus (by linarith) (hP1 n)
    (hP1 n).2.2.1.ne'
  have hxM (n : ℕ) := inv_norm_smul_mem_strictRegularBilliardLocus (by linarith) (hM2 n)
    (hMy n).ne'
  have hgP_lim : Filter.Tendsto (fun n ↦ ‖matAct (bToBMatrix1 r) (uPlus n)‖⁻¹ •
      matAct (bToBMatrix1 r) (uPlus n)) Filter.atTop (nhds (g xStar)) := by
    have heq : (fun n ↦ ‖matAct (bToBMatrix1 r) (uPlus n)‖⁻¹ •
        matAct (bToBMatrix1 r) (uPlus n)) = g ∘ xPlus := by
      ext n; have hne : uPlus n ≠ 0 := fun h0 ↦ (hP1 n).1.ne' (by simp [h0])
      simp [hg_eq (hxP n).1, xPlus,
        sphericalBToB_smul_of_ne_zero r (inv_ne_zero (norm_ne_zero_iff.mpr hne)),
        sphericalBToB_def, piecewiseBToB_eq_matAct_of_mem_branchCone (hP1 n)]
    rw [heq]; exact (hg_cont xStar hxStar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xPlus (hnorm_lim huStar_ne hPlim)
        (Filter.Eventually.of_forall fun n ↦ (hxP n).2))
  have hgM_lim : Filter.Tendsto (fun n ↦ ‖matAct (bToBMatrix2 r) (uMinus n)‖⁻¹ •
      matAct (bToBMatrix2 r) (uMinus n)) Filter.atTop (nhds (g xStar)) := by
    have heq : (fun n ↦ ‖matAct (bToBMatrix2 r) (uMinus n)‖⁻¹ •
        matAct (bToBMatrix2 r) (uMinus n)) = g ∘ xMinus := by
      ext n; have hne : uMinus n ≠ 0 := fun h0 ↦ (hM2 n).1.ne' (by simp [h0])
      simp [hg_eq (hxM n).1, xMinus,
        sphericalBToB_smul_of_ne_zero r (inv_ne_zero (norm_ne_zero_iff.mpr hne)),
        sphericalBToB_def, piecewiseBToB_eq_matAct_of_mem_branchCone (hM2 n)]
    rw [heq]; exact (hg_cont xStar hxStar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xMinus (hnorm_lim huStar_ne hMlim)
        (Filter.Eventually.of_forall fun n ↦ (hxM n).2))
  set w₁ := matAct (bToBMatrix1 r) uStar; set w₂ := matAct (bToBMatrix2 r) uStar
  have hw₁_ne : w₁ ≠ 0 := matAct_ne_zero_of_det_ne_zero
    (by rw [← bToBMatrix_one]; exact det_bToBMatrix_ne_zero hr.ne' _) huStar_ne
  have hw₂_ne : w₂ ≠ 0 := matAct_ne_zero_of_det_ne_zero
    (by rw [← bToBMatrix_two]; exact det_bToBMatrix_ne_zero hr.ne' _) huStar_ne
  have heq_unit : ‖w₁‖⁻¹ • w₁ = ‖w₂‖⁻¹ • w₂ :=
    (tendsto_nhds_unique hgP_lim (hnorm_lim hw₁_ne
      (((continuous_matAct (bToBMatrix1 r)).tendsto uStar).comp hPlim))).symm.trans
      (tendsto_nhds_unique hgM_lim (hnorm_lim hw₂_ne
        (((continuous_matAct (bToBMatrix2 r)).tendsto uStar).comp hMlim)))
  have hcross_zero : euclidCross (‖w₁‖⁻¹ • w₁) (‖w₂‖⁻¹ • w₂) 0 = 0 := by
    rw [heq_unit, euclidCross_self]; simp
  rw [euclidCross_smul_left, euclidCross_smul_right] at hcross_zero
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, w₁, w₂, uStar] at hcross_zero
  rw [euclidCross_bToBMatrix1_bToBMatrix2_switching r] at hcross_zero
  exact (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw₁_ne))
    (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw₂_ne)) (by positivity))).ne' hcross_zero

/-! ### Euclidean non-contraction vs. four-particle inverse-mass contraction -/

/-- Explicit counterexample in `branchCone (4 / 5) .two`: for $r = 4 / 5 \in (0, 1)$ and
$u = (1, 1, -5)$, $\|\mathfrak{P}_{4/5}(u)\|_2^2 = 104553 / 2500 > 27 = \|u\|_2^2$. -/
theorem lt_norm_piecewiseBToB_counterexample :
    let u := vec3Mk 1 1 (-5)
    (4 / 5 : ℝ) ∈ Set.Ioo 0 1 ∧ u ∈ branchCone (4 / 5) .two ∧
      ‖u‖ < ‖piecewiseBToB (4 / 5) u‖ := by
  dsimp only
  have hcone : vec3Mk 1 1 (-5) ∈ branchCone (4 / 5) .two := by
    rw [mem_branchCone_two_iff, restitutionAlpha_def]; norm_num
  refine ⟨by norm_num, hcone, ?_⟩
  have hsq : ‖vec3Mk 1 1 (-5)‖ ^ 2 < ‖piecewiseBToB (4 / 5) (vec3Mk 1 1 (-5))‖ ^ 2 := by
    rw [piecewiseBToB_eq_matAct_of_mem_branchCone hcone, bToBMatrix_two, matAct_bToBMatrix2,
      norm_sq_eq_sum, norm_sq_eq_sum, restitutionAlpha_def]; norm_num
  nlinarith [norm_nonneg (vec3Mk 1 1 (-5)), norm_nonneg (piecewiseBToB (4 / 5) (vec3Mk 1 1 (-5)))]

/-- Explicit counterexample in `branchCone (9 / 10) .one`: for $r = 9 / 10 \in (0, 1)$ and
$u = (1, 10, -20)$, $\|u\| < \|\mathfrak{P}_{9/10}(u)\|$. -/
theorem lt_norm_piecewiseBToB_branchOne_counterexample :
    let u := vec3Mk 1 10 (-20)
    (9 / 10 : ℝ) ∈ Set.Ioo 0 1 ∧ u ∈ branchCone (9 / 10) .one ∧
      ‖u‖ < ‖piecewiseBToB (9 / 10) u‖ := by
  dsimp only
  have hcone : vec3Mk 1 10 (-20) ∈ branchCone (9 / 10) .one := by
    rw [mem_branchCone_one_iff, restitutionAlpha_def]; norm_num
  refine ⟨by norm_num, hcone, ?_⟩
  have hsq : ‖vec3Mk 1 10 (-20)‖ ^ 2 < ‖piecewiseBToB (9 / 10) (vec3Mk 1 10 (-20))‖ ^ 2 := by
    rw [piecewiseBToB_eq_matAct_of_mem_branchCone hcone, bToBMatrix_one, matAct_bToBMatrix1,
      norm_sq_eq_sum, norm_sq_eq_sum, restitutionAlpha_def]; norm_num
  nlinarith [norm_nonneg (vec3Mk 1 10 (-20)),
    norm_nonneg (piecewiseBToB (9 / 10) (vec3Mk 1 10 (-20)))]

/-- Refutation of uniform Euclidean norm non-expansion on `strictRegularBilliardLocus r` across
$r \in (0, 1)$. -/
theorem not_forall_norm_piecewiseBToB_le :
    ¬ ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ∀ u ∈ strictRegularBilliardLocus r, ‖piecewiseBToB r u‖ ≤ ‖u‖ := by
  intro hall
  obtain ⟨hr, hcone, hlt⟩ := lt_norm_piecewiseBToB_counterexample
  set w := vec3Mk 1 1 (-5)
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (by simp [w])
  obtain ⟨hu_strict, hu_posX⟩ :=
    inv_norm_smul_mem_strictRegularBilliardLocus (by norm_num) hcone (by simp [w])
  have hle := hall (4 / 5) hr (‖w‖⁻¹ • w) hu_strict
  rw [((mem_posBilliardDomainX_iff _).mp hu_posX).1, piecewiseBToB_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), abs_of_pos (inv_pos.mpr hwn)] at hle
  have hmul : ‖piecewiseBToB (4 / 5) w‖ ≤ ‖w‖ := by
    have := mul_le_mul_of_nonneg_left hle hwn.le
    rwa [← mul_assoc, mul_inv_cancel₀ hwn.ne', one_mul, mul_one] at this
  exact not_lt_of_ge hmul hlt

/-- Canonical four-particle inverse-mass quadratic form
$u_0^2 + (u_0 - u_1)^2 + (u_1 - u_2)^2 + u_2^2$ on $\mathbb{R}^3$. -/
def invMassNormSq (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u 0 ^ 2 + (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + u 2 ^ 2

theorem invMassNormSq_def (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq u = u 0 ^ 2 + (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + u 2 ^ 2 := rfl

/-- Expanded quadratic-form representation
$\mathrm{invMassNormSq}(u) = 2(u_0^2 + u_1^2 + u_2^2 - u_0 u_1 - u_1 u_2)$. -/
theorem invMassNormSq_eq_two_mul (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq u = 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - u 0 * u 1 - u 1 * u 2) := by
  rw [invMassNormSq_def]; ring

@[simp, grind =] theorem invMassNormSq_zero : invMassNormSq 0 = 0 := by simp [invMassNormSq]
@[simp, grind =] theorem invMassNormSq_neg (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq (-u) = invMassNormSq u := by rw [invMassNormSq_def, invMassNormSq_def]; simp; ring
@[simp, grind =] theorem invMassNormSq_orientVec (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq (orientVec u) = invMassNormSq u := by rw [orientVec_def]; split_ifs <;> simp
@[simp, grind =] theorem invMassNormSq_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq (c • u) = c ^ 2 * invMassNormSq u := by
  rw [invMassNormSq_def, invMassNormSq_def]; simp; ring
@[simp, grind =] theorem invMassNormSq_revMatrixJ (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq (matAct revMatrixJ u) = invMassNormSq u := by
  rw [vec3_eq_vec3Mk u, matAct_revMatrixJ_vec3Mk, invMassNormSq_def, invMassNormSq_def]; simp; ring
@[simp, grind =] theorem invMassNormSq_particleRev (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq (particleRev u) = invMassNormSq u := by
  rw [vec3_eq_vec3Mk u, particleRev_vec3Mk, invMassNormSq_def, invMassNormSq_def]; simp; ring

/-- Nonnegativity of `invMassNormSq`. -/
theorem invMassNormSq_nonneg (u : EuclideanSpace ℝ (Fin 3)) : 0 ≤ invMassNormSq u := by
  rw [invMassNormSq_def]; positivity

/-- Rational lower bound $\frac{1}{2} \|u\|_2^2 \leq \mathrm{invMassNormSq}(u)$. -/
theorem half_mul_norm_sq_le_invMassNormSq (u : EuclideanSpace ℝ (Fin 3)) :
    1 / 2 * ‖u‖ ^ 2 ≤ invMassNormSq u := by
  rw [invMassNormSq_eq_two_mul, norm_sq_eq_sum]
  have hid : 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - u 0 * u 1 - u 1 * u 2) -
      1 / 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) =
      3 / 2 * (u 0 - 2 / 3 * u 1) ^ 2 + 3 / 2 * (u 2 - 2 / 3 * u 1) ^ 2 + 1 / 6 * u 1 ^ 2 := by ring
  linarith [sq_nonneg (u 0 - 2 / 3 * u 1), sq_nonneg (u 2 - 2 / 3 * u 1), sq_nonneg (u 1)]

/-- Positive definiteness of `invMassNormSq`: `invMassNormSq u = 0 ↔ u = 0`. -/
@[simp, grind =] theorem invMassNormSq_eq_zero_iff (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq u = 0 ↔ u = 0 :=
  ⟨fun h ↦ norm_eq_zero.mp (by nlinarith [half_mul_norm_sq_le_invMassNormSq u, norm_nonneg u]),
    fun h ↦ by simp [h]⟩

/-- Strict positivity of `invMassNormSq u` for $u \neq 0$. -/
theorem invMassNormSq_pos_iff (u : EuclideanSpace ℝ (Fin 3)) : 0 < invMassNormSq u ↔ u ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h, fun hne ↦ lt_of_le_of_ne (invMassNormSq_nonneg u)
    (Ne.symm ((invMassNormSq_eq_zero_iff u).not.mpr hne))⟩

/-- Sharp spectral lower bound $(2 - \sqrt{2}) \|u\|_2^2 \leq \mathrm{invMassNormSq}(u)$. -/
theorem norm_sq_mul_two_sub_sqrt_two_le_invMassNormSq (u : EuclideanSpace ℝ (Fin 3)) :
    (2 - Real.sqrt 2) * ‖u‖ ^ 2 ≤ invMassNormSq u := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hid : Real.sqrt 2 * ((u 0 - Real.sqrt 2 / 2 * u 1) ^ 2 +
      (u 2 - Real.sqrt 2 / 2 * u 1) ^ 2) = invMassNormSq u - (2 - Real.sqrt 2) * ‖u‖ ^ 2 := by
    rw [invMassNormSq_eq_two_mul, norm_sq_eq_sum]
    calc Real.sqrt 2 * ((u 0 - Real.sqrt 2 / 2 * u 1) ^ 2 + (u 2 - Real.sqrt 2 / 2 * u 1) ^ 2)
      _ = Real.sqrt 2 * (u 0 ^ 2 + u 2 ^ 2) - Real.sqrt 2 ^ 2 * (u 0 * u 1 + u 1 * u 2) +
            Real.sqrt 2 * (Real.sqrt 2 ^ 2 / 2) * u 1 ^ 2 := by ring
      _ = _ := by rw [hs2]; ring
  have hnn : 0 ≤ Real.sqrt 2 * ((u 0 - Real.sqrt 2 / 2 * u 1) ^ 2 +
      (u 2 - Real.sqrt 2 / 2 * u 1) ^ 2) := by positivity
  linarith

/-- Sharp spectral upper bound $\mathrm{invMassNormSq}(u) \leq (2 + \sqrt{2}) \|u\|_2^2$. -/
theorem invMassNormSq_le_norm_sq_mul_two_add_sqrt_two (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq u ≤ (2 + Real.sqrt 2) * ‖u‖ ^ 2 := by
  have hlow := norm_sq_mul_two_sub_sqrt_two_le_invMassNormSq (vec3Mk (-u 0) (u 1) (-u 2))
  have hsum : invMassNormSq u + invMassNormSq (vec3Mk (-u 0) (u 1) (-u 2)) = 4 * ‖u‖ ^ 2 := by
    rw [invMassNormSq_eq_two_mul, invMassNormSq_eq_two_mul, norm_sq_eq_sum]; simp; ring
  have hn : ‖vec3Mk (-u 0) (u 1) (-u 2)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]; simp
  rw [hn] at hlow; linarith

/-- Rational upper bound $\mathrm{invMassNormSq}(u) \leq 4 \|u\|_2^2$. -/
theorem invMassNormSq_le_four_mul_norm_sq (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq u ≤ 4 * ‖u‖ ^ 2 := by
  have hs2 : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg 2]
  exact (invMassNormSq_le_norm_sq_mul_two_add_sqrt_two u).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖u‖))

/-- In the elastic limit $r = 1$, every branch matrix $P_s(1)$ is an exact isometry of
`invMassNormSq`. -/
@[simp, grind =] theorem invMassNormSq_matAct_bToBMatrix_one (s : BranchSymbol)
    (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq (matAct (bToBMatrix 1 s) u) = invMassNormSq u := by
  cases s
  · rw [bToBMatrix_one, matAct_bToBMatrix1, invMassNormSq_def, invMassNormSq_def]; simp; ring
  · rw [bToBMatrix_two, matAct_bToBMatrix2, invMassNormSq_def, invMassNormSq_def]; simp; ring
  · rw [bToBMatrix_three, matAct_bToBMatrix3, invMassNormSq_def, invMassNormSq_def]; simp; ring

private lemma three_sq_pos {d1 d2 d3 m01 m02 b12 Q : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hu : u ≠ 0)
    (hid : d1 * d2 * Q = d2 * (d1 * u 0 + m01 * u 1 + m02 * u 2) ^ 2 +
      (d2 * u 1 + b12 * u 2) ^ 2 + d1 * d3 * u 2 ^ 2) : 0 < Q := by
  have hnn : 0 ≤ d1 * d2 * Q := by rw [hid]; positivity
  refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right hnn (mul_pos hd1 hd2)) fun hQ0 ↦ hu ?_
  have hsum : d2 * (d1 * u 0 + m01 * u 1 + m02 * u 2) ^ 2 +
      (d2 * u 1 + b12 * u 2) ^ 2 + d1 * d3 * u 2 ^ 2 = 0 := by rw [← hid, ← hQ0, mul_zero]
  have ht1 : 0 ≤ d2 * (d1 * u 0 + m01 * u 1 + m02 * u 2) ^ 2 := by positivity
  have ht2 : 0 ≤ (d2 * u 1 + b12 * u 2) ^ 2 := by positivity
  have ht3 : 0 ≤ d1 * d3 * u 2 ^ 2 := by positivity
  have hz0 : u 2 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith : d1 * d3 * u 2 ^ 2 = 0)).resolve_left (mul_pos hd1 hd3).ne')
  have hy0 : u 1 = 0 := by
    have hlin := sq_eq_zero_iff.mp (by linarith : (d2 * u 1 + b12 * u 2) ^ 2 = 0)
    rw [hz0, mul_zero, add_zero] at hlin; exact (mul_eq_zero.mp hlin).resolve_left hd2.ne'
  have hx0 : u 0 = 0 := by
    have hsq := (mul_eq_zero.mp (by linarith : d2 * (d1 * u 0 + m01 * u 1 + m02 * u 2) ^ 2 = 0)
      ).resolve_left hd2.ne'
    have hlin := sq_eq_zero_iff.mp hsq
    rw [hy0, hz0, mul_zero, mul_zero, add_zero, add_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left hd1.ne'
  exact vec3_ext hx0 hy0 hz0

private lemma invMassNormSq_bToBMatrix1_sos (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    let d1 := (1 - r) * (1 + 3 * r) / 2
    let d2 := (1 - r) ^ 2 * (3 + 15 * r + 12 * r ^ 2 + 3 * r ^ 2 * (1 - r)) / 8
    let d3 := (1 - r) ^ 3 * (1 + 7 * r + 17 * r ^ 2 + 21 * r ^ 3 + 18 * r ^ 4 + 6 * r ^ 5 +
      2 * r ^ 5 * (1 - r)) / 4
    d1 * d2 * ((1 + r) / 2 * invMassNormSq u - invMassNormSq (matAct (bToBMatrix1 r) u)) =
      d2 * (d1 * u 0 + (-1 / 4 - 5 / 4 * r + 3 / 4 * r ^ 2 + 3 / 4 * r ^ 3) * u 1 +
          (1 / 2 * r - 1 / 2 * r ^ 3) * u 2) ^ 2 +
        (d2 * u 1 + (-1 / 4 - 3 / 4 * r + r ^ 2 + 3 / 2 * r ^ 3 - 7 / 4 * r ^ 4 +
          1 / 4 * r ^ 5) * u 2) ^ 2 + d1 * d3 * u 2 ^ 2 := by
  dsimp only
  rw [matAct_bToBMatrix1, invMassNormSq_def, invMassNormSq_def, restitutionAlpha_def]
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]; ring

private lemma invMassNormSq_bToBMatrix2_sos (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    let d1 := (1 - r) * (1 + 3 * r) / 2
    let d2 := (1 - r) ^ 2 * (1 + 8 * r + 14 * r ^ 2 + 6 * r ^ 3 + 2 * r ^ 4) / 4
    let d3 := (1 - r) ^ 3 * r * (1 + 2 * r + r * (1 - r) + 2 * r ^ 2 * (1 - r)) / 2
    d1 * d2 * ((1 + r) / 2 * invMassNormSq u - invMassNormSq (matAct (bToBMatrix2 r) u)) =
      d2 * (d1 * u 0 + (-r + 1 / 2 * r ^ 2 + 1 / 2 * r ^ 3) * u 1 +
          (-1 / 2 + 1 / 2 * r ^ 2) * u 2) ^ 2 +
        (d2 * u 1 + (-r - 1 / 2 * r ^ 2 + 3 * r ^ 3 - 1 / 2 * r ^ 4 - r ^ 5) * u 2) ^ 2 +
        d1 * d3 * u 2 ^ 2 := by
  dsimp only
  rw [matAct_bToBMatrix2, invMassNormSq_def, invMassNormSq_def, restitutionAlpha_def]
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]; ring

/-- Strict sub-$\frac{1 + r}{2}$ contraction of `invMassNormSq` under every branch matrix $P_s(r)$
for $r \in (0, 1)$ and $u \neq 0$. -/
theorem invMassNormSq_matAct_bToBMatrix_lt {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (s : BranchSymbol)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    invMassNormSq (matAct (bToBMatrix r s) u) < (1 + r) / 2 * invMassNormSq u := by
  have hr0 : 0 < r := hr.1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have h1 {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
      invMassNormSq (matAct (bToBMatrix1 r) v) < (1 + r) / 2 * invMassNormSq v :=
    sub_pos.mp (three_sq_pos (by positivity) (by positivity) (by positivity) hv
      (invMassNormSq_bToBMatrix1_sos r v))
  cases s
  · rw [bToBMatrix_one]; exact h1 hu
  · rw [bToBMatrix_two]
    exact sub_pos.mp (three_sq_pos (by positivity) (by positivity) (by positivity) hu
      (invMassNormSq_bToBMatrix2_sos r u))
  · have h3 : bToBMatrix r .three = revMatrixJ * bToBMatrix r .one * revMatrixJ := by
      rw [revMatrixJ_conj_bToBMatrix, BranchSymbol.swap13_one]
    rw [h3, matAct_mul, matAct_mul, invMassNormSq_revMatrixJ, bToBMatrix_one]
    have hJ := h1 (matAct_ne_zero_of_det_ne_zero (M := revMatrixJ) (by simp) hu)
    rwa [invMassNormSq_revMatrixJ] at hJ

/-- Contraction of `invMassNormSq` under every branch matrix $P_s(r)$ for $r \in [0, 1]$:
$\mathrm{invMassNormSq}(P_s(r) u) \leq \frac{1 + r}{2} \mathrm{invMassNormSq}(u)$. -/
theorem invMassNormSq_matAct_bToBMatrix_le {r : ℝ} (hr : r ∈ Set.Icc 0 1) (s : BranchSymbol)
    (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq (matAct (bToBMatrix r s) u) ≤ (1 + r) / 2 * invMassNormSq u := by
  rcases eq_or_lt_of_le hr.2 with rfl | hr1; · simp
  have hr0 : 0 ≤ r := hr.1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h1 (v : EuclideanSpace ℝ (Fin 3)) :
      invMassNormSq (matAct (bToBMatrix1 r) v) ≤ (1 + r) / 2 * invMassNormSq v :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (by rw [invMassNormSq_bToBMatrix1_sos r v]; positivity) (by positivity))
  cases s
  · rw [bToBMatrix_one]; exact h1 u
  · rw [bToBMatrix_two]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (by rw [invMassNormSq_bToBMatrix2_sos r u]; positivity) (by positivity))
  · have h3 : bToBMatrix r .three = revMatrixJ * bToBMatrix r .one * revMatrixJ := by
      rw [revMatrixJ_conj_bToBMatrix, BranchSymbol.swap13_one]
    rw [h3, matAct_mul, matAct_mul, invMassNormSq_revMatrixJ, bToBMatrix_one]
    have hJ := h1 (matAct revMatrixJ u)
    rwa [invMassNormSq_revMatrixJ] at hJ

/-- Global radial contraction of `piecewiseBToB r` on $\mathbb{R}^3$ in `invMassNormSq` for
$r \in [0, 1]$. -/
theorem invMassNormSq_piecewiseBToB_le {r : ℝ} (hr : r ∈ Set.Icc 0 1)
    (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq (piecewiseBToB r u) ≤ (1 + r) / 2 * invMassNormSq u := by
  rw [piecewiseBToB_def]; dsimp only
  exact (invMassNormSq_matAct_bToBMatrix_le hr _ (orientVec u)).trans_eq
    (by rw [invMassNormSq_orientVec])

/-- Exponential contraction of iterates of `piecewiseBToB r` in `invMassNormSq` ($r \in [0, 1]$). -/
theorem invMassNormSq_iterate_piecewiseBToB_le {r : ℝ} (hr : r ∈ Set.Icc 0 1) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    invMassNormSq ((piecewiseBToB r)^[n] u) ≤ ((1 + r) / 2) ^ n * invMassNormSq u := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (invMassNormSq_piecewiseBToB_le hr _).trans
        (mul_le_mul_of_nonneg_left ih (by linarith [hr.1]))

/-- Explicit Euclidean squared-norm exponential decay bound for iterates of `piecewiseBToB r`
($r \in [0, 1]$) with sharp spectral prefactor $(1 + \sqrt{2})^2$. -/
theorem norm_sq_iterate_piecewiseBToB_le {r : ℝ} (hr : r ∈ Set.Icc 0 1) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    ‖(piecewiseBToB r)^[n] u‖ ^ 2 ≤
      (1 + Real.sqrt 2) ^ 2 * ((1 + r) / 2) ^ n * ‖u‖ ^ 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hcond : (2 - Real.sqrt 2) * (1 + Real.sqrt 2) ^ 2 = 2 + Real.sqrt 2 := by
    calc (2 - Real.sqrt 2) * (1 + Real.sqrt 2) ^ 2
      _ = 2 + 3 * Real.sqrt 2 - Real.sqrt 2 * Real.sqrt 2 ^ 2 := by ring
      _ = 2 + Real.sqrt 2 := by rw [hs2]; ring
  have hchain : (2 - Real.sqrt 2) * ‖(piecewiseBToB r)^[n] u‖ ^ 2 ≤
      (2 - Real.sqrt 2) * ((1 + Real.sqrt 2) ^ 2 * ((1 + r) / 2) ^ n * ‖u‖ ^ 2) := by
    calc (2 - Real.sqrt 2) * ‖(piecewiseBToB r)^[n] u‖ ^ 2
      _ ≤ invMassNormSq ((piecewiseBToB r)^[n] u) := norm_sq_mul_two_sub_sqrt_two_le_invMassNormSq _
      _ ≤ ((1 + r) / 2) ^ n * invMassNormSq u := invMassNormSq_iterate_piecewiseBToB_le hr n u
      _ ≤ ((1 + r) / 2) ^ n * ((2 + Real.sqrt 2) * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (invMassNormSq_le_norm_sq_mul_two_add_sqrt_two u)
          (pow_nonneg (by linarith [hr.1]) n)
      _ = _ := by rw [← hcond]; ring
  exact le_of_mul_le_mul_left hchain (by nlinarith [Real.sqrt_nonneg 2])

/-- Explicit Euclidean norm exponential decay bound for iterates of `piecewiseBToB r`
($r \in [0, 1]$). -/
theorem norm_iterate_piecewiseBToB_le {r : ℝ} (hr : r ∈ Set.Icc 0 1) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    ‖(piecewiseBToB r)^[n] u‖ ≤ (1 + Real.sqrt 2) * Real.sqrt ((1 + r) / 2) ^ n * ‖u‖ := by
  have hrhs : 0 ≤ (1 + Real.sqrt 2) * Real.sqrt ((1 + r) / 2) ^ n * ‖u‖ :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) n)) (norm_nonneg u)
  have hsq := norm_sq_iterate_piecewiseBToB_le hr n u
  have hpow : ((1 + Real.sqrt 2) * Real.sqrt ((1 + r) / 2) ^ n * ‖u‖) ^ 2 =
      (1 + Real.sqrt 2) ^ 2 * ((1 + r) / 2) ^ n * ‖u‖ ^ 2 := by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by linarith [hr.1])]
  rw [← hpow] at hsq; nlinarith [norm_nonneg ((piecewiseBToB r)^[n] u)]

/-- For every $r \in [0, 1)$ and every initial vector $u \in \mathbb{R}^3$, the trajectory
$n \mapsto (\mathfrak{P}_r)^n(u)$ converges to the origin $0 \in \mathbb{R}^3$. -/
theorem tendsto_iterate_piecewiseBToB_zero {r : ℝ} (hr : r ∈ Set.Ico 0 1)
    (u : EuclideanSpace ℝ (Fin 3)) :
    Filter.Tendsto (fun n ↦ (piecewiseBToB r)^[n] u) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hq_lt : Real.sqrt ((1 + r) / 2) < 1 := by
    have hsq : Real.sqrt ((1 + r) / 2) ^ 2 < 1 := by
      rw [Real.sq_sqrt (by linarith [hr.1])]; linarith [hr.2]
    nlinarith [Real.sqrt_nonneg ((1 + r) / 2)]
  have hub : Filter.Tendsto (fun n ↦ (1 + Real.sqrt 2) * Real.sqrt ((1 + r) / 2) ^ n * ‖u‖)
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hq_lt).const_mul
      (1 + Real.sqrt 2)).mul_const ‖u‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_iterate_piecewiseBToB_le ⟨hr.1, hr.2.le⟩ n u) hub

/-- For every $r \in [0, 1)$, the origin $0 \in \mathbb{R}^3$ is the unique fixed point of
`piecewiseBToB r`. -/
theorem piecewiseBToB_eq_self_iff {r : ℝ} (hr : r ∈ Set.Ico 0 1)
    (u : EuclideanSpace ℝ (Fin 3)) : piecewiseBToB r u = u ↔ u = 0 := by
  refine ⟨fun hfix ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hle := invMassNormSq_piecewiseBToB_le ⟨hr.1, hr.2.le⟩ u
  rw [hfix] at hle
  exact (invMassNormSq_eq_zero_iff u).mp (by nlinarith [invMassNormSq_nonneg u, hr.2])


end

end Papers.arxiv_2512_24812
