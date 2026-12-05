module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Usevitch, Jackson Sahleen, "Safety
   for Time-Varying Parameterized Sets Using Control Barrier Function Methods",
   arXiv:2503.12003, https://arxiv.org/abs/2503.12003v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12003.DistanceKKTDefs
public import Papers.arxiv_2503_12003.HessianComposition
public import Papers.arxiv_2503_12003.LogSumExpSet

/-!
# Section III-A: Squared Distance Overapproximation, Convexity, and Optimal Point Uniqueness

This module formalizes the beginning of Section III and Section III-A (`root.tex:239-296`) together
with the Appendix proofs of Lemma 5 and Lemma 6 (`root.tex:606-634`) from James Usevitch and
Jackson Sahleen, *"Safety for Time-Varying Parameterized Sets Using Control Barrier Function
Methods"* (`arXiv:2503.12003v1`):

1. **Properties of the overapproximated minimum squared distance $d_\epsilon^+$
   (`root.tex:245-266`)**:
   - Nonnegativity (`lseMinSqDist_nonneg`), upper bound by feasible pair objective values
     (`lseMinSqDist_le_halfNormSubSq`), equality at optimal pairs
     (`IsLseDistOptimalPair.lseMinSqDist_eq`), and disjointness of the overapproximations
     $(S_E)_\epsilon^+(\bm \lambda_E)$ and $(\overline{S}_j)_\epsilon^+(\bm \lambda_j)$ whenever
     $d_\epsilon^+(\bm \lambda_E, \bm \lambda_j) > 0$
     (`disjoint_lseOverapproxSet_of_lseMinSqDist_pos`).
2. **Lemma 5 (`\label{lem:optimization_problem_is_convex}`, `root.tex:284-287`,
   proof `root.tex:606-614`)**:
   - Convexity of the squared-distance objective $\frac{1}{2}\|\bm z_E - \bm z_j\|_2^2$ on
     $\mathbb{R}^N \times \mathbb{R}^N$ (`convexOn_halfNormSubSq`).
   - Monotonicity and convexity of $LSE_\epsilon^+$ (`lseEpsPlus_mono`, `convexOn_lseEpsPlus`) and
     of compositions $x \mapsto LSE_\epsilon^+(F^1(x, \bm \lambda), \dots, F^q(x, \bm \lambda))$
     with convex component functions (`convexOn_lseEpsPlus_comp`).
   - Convexity of the constraint functions (`convexOn_egoLseConstraint`,
     `convexOn_unsafeLseConstraint`), overapproximated sets (`convex_lseOverapproxSet`), product
     feasible set (`convex_lseDistFeasibleSet`), and optimal solution set
     (`convex_isLseDistOptimalPair_set`).
3. **Lemma 6 (`\label{lem:unique_optimal_point}`, `root.tex:292-295`, proof `root.tex:616-633`)**:
   - Disproof of literal Lemma 6 under disjointness of the original sets
     $S_E(\bm \lambda_E) \cap \overline{S}_j(\bm \lambda_j) = \emptyset$ alone
     (`not_unique_lseDistOptimalPair_of_disjoint_orig_only`), active constraints theorem
     (`egoLseConstraint_active_of_isLseDistOptimalPair`,
     `unsafeLseConstraint_active_of_isLseDistOptimalPair`, `root.tex:617-619`), and repaired
     Lemma 6 (`unique_isLseDistOptimalPair_of_disjoint_overapprox`, `root.tex:620-633`).
-/

public section

namespace Papers.arxiv_2503_12003

open ContDiff Filter Matrix Metric Set Topology

/-! ## 1. Feasible Pairs, Optimal Pairs, and $d_\epsilon^+$ (`root.tex:245-266`) -/

/-- Symmetry of the squared distance objective $\frac{1}{2}\|\bm z_E - \bm z_j\|_2^2$. -/
theorem halfNormSubSq_comm {N : ℕ} (zE zj : EuclideanSpace ℝ (Fin N)) :
    halfNormSubSq zE zj = halfNormSubSq zj zE := by
  simp only [halfNormSubSq_def, norm_sub_rev]

/-- Agreement of the two $LSE_\epsilon^+$ constraint definitions `unsafeLseConstraint` and
`egoLseConstraint`. -/
theorem unsafeLseConstraint_eq_egoLseConstraint {N Mj nFj : ℕ}
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε : ℝ) (zj : EuclideanSpace ℝ (Fin N)) (lamj : EuclideanSpace ℝ (Fin Mj)) :
    unsafeLseConstraint Fj ε zj lamj = egoLseConstraint Fj ε zj lamj := by
  rw [unsafeLseConstraint_def, egoLseConstraint_def]

private lemma bddBelow_image_halfNormSubSq {N : ℕ}
    (s : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :
    BddBelow ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      halfNormSubSq p.1 p.2) '' s) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact halfNormSubSq_nonneg p.1 p.2⟩

/-- The overapproximated minimum squared distance $d_\epsilon^+(\bm \lambda_E, \bm \lambda_j)$ is
always nonnegative (`\label{eq:LSE_min_dist_func}`, `root.tex:255-258`). -/
theorem lseMinSqDist_nonneg {N ME Mj nFE nFj : ℕ}
    (FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ)
    (Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ)
    (ε : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj)) :
    0 ≤ lseMinSqDist FE Fj ε lamE lamj := by
  rw [lseMinSqDist_def]
  exact Real.sInf_nonneg (by rintro _ ⟨p, _, rfl⟩; exact halfNormSubSq_nonneg p.1 p.2)

/-- For any feasible points $\bm z_E \in (S_E)_\epsilon^+(\bm \lambda_E)$ and
$\bm z_j \in (\overline{S}_j)_\epsilon^+(\bm \lambda_j)$, the minimum squared distance
$d_\epsilon^+(\bm \lambda_E, \bm \lambda_j)$ is at most $\frac{1}{2}\|\bm z_E - \bm z_j\|_2^2$
(`\label{eq:LSE_min_dist_func}`, `root.tex:255-258`). -/
theorem lseMinSqDist_le_halfNormSubSq {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {zE zj : EuclideanSpace ℝ (Fin N)}
    (hzE : zE ∈ lseOverapproxSet FE ε lamE) (hzj : zj ∈ lseOverapproxSet Fj ε lamj) :
    lseMinSqDist FE Fj ε lamE lamj ≤ halfNormSubSq zE zj := by
  rw [lseMinSqDist_def]
  exact csInf_le (bddBelow_image_halfNormSubSq _)
    ⟨(zE, zj), mem_lseDistFeasibleSet_iff.mpr ⟨hzE, hzj⟩, rfl⟩

/-- At any optimal pair $(\bm z_E^*, \bm z_j^*)$, the optimal value
$d_\epsilon^+(\bm \lambda_E, \bm \lambda_j)$ equals $\frac{1}{2}\|\bm z_E^* - \bm z_j^*\|_2^2$
(`root.tex:255-258`). -/
theorem IsLseDistOptimalPair.lseMinSqDist_eq {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {zEStar zjStar : EuclideanSpace ℝ (Fin N)}
    (hOpt : IsLseDistOptimalPair FE Fj ε lamE lamj zEStar zjStar) :
    lseMinSqDist FE Fj ε lamE lamj = halfNormSubSq zEStar zjStar := by
  rcases isLseDistOptimalPair_iff.mp hOpt with ⟨hFeas, hMin⟩
  rcases mem_lseDistFeasibleSet_iff.mp hFeas with ⟨hzE, hzj⟩
  refine le_antisymm (lseMinSqDist_le_halfNormSubSq hzE hzj) ?_
  rw [lseMinSqDist_def]
  exact le_csInf ⟨halfNormSubSq zEStar zjStar, ⟨(zEStar, zjStar), hFeas, rfl⟩⟩
    (by rintro _ ⟨p, hp, rfl⟩; exact hMin p hp)

/-- Symmetry of `IsLseDistOptimalPair` upon swapping the ego and unsafe sets. -/
theorem IsLseDistOptimalPair.symm {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {zEStar zjStar : EuclideanSpace ℝ (Fin N)}
    (hOpt : IsLseDistOptimalPair FE Fj ε lamE lamj zEStar zjStar) :
    IsLseDistOptimalPair Fj FE ε lamj lamE zjStar zEStar := by
  rcases isLseDistOptimalPair_iff.mp hOpt with ⟨hFeas, hMin⟩
  rcases mem_lseDistFeasibleSet_iff.mp hFeas with ⟨hzE, hzj⟩
  rw [isLseDistOptimalPair_iff]
  refine ⟨mem_lseDistFeasibleSet_iff.mpr ⟨hzj, hzE⟩, fun p hp ↦ ?_⟩
  rcases mem_lseDistFeasibleSet_iff.mp hp with ⟨hp1, hp2⟩
  rw [halfNormSubSq_comm zjStar zEStar, halfNormSubSq_comm p.1 p.2]
  exact hMin (p.2, p.1) (mem_lseDistFeasibleSet_iff.mpr ⟨hp2, hp1⟩)

/-- If $d_\epsilon^+(\bm \lambda_E, \bm \lambda_j) > 0$, then the overapproximated sets
$(S_E)_\epsilon^+(\bm \lambda_E)$ and $(\overline{S}_j)_\epsilon^+(\bm \lambda_j)$ are disjoint
(`root.tex:255-266`, `431-435`). -/
theorem disjoint_lseOverapproxSet_of_lseMinSqDist_pos {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hpos : 0 < lseMinSqDist FE Fj ε lamE lamj) :
    Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj) := by
  rw [Set.disjoint_left]
  intro z hzE hzJ
  have hle := lseMinSqDist_le_halfNormSubSq hzE hzJ
  rw [halfNormSubSq_self] at hle
  exact not_lt_of_ge hle hpos

/-! ## 2. Lemma 5: Convexity of the Squared Distance Problem (`root.tex:284-287`, `606-614`) -/

/-- The squared distance objective $(\bm z_E, \bm z_j) \mapsto \frac{1}{2}\|\bm z_E - \bm z_j\|_2^2$
is convex on $\mathbb{R}^N \times \mathbb{R}^N$ (`root.tex:255`, `613`). -/
theorem convexOn_halfNormSubSq (N : ℕ) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ halfNormSubSq p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [halfNormSubSq_def, smul_eq_mul]
  have hdiff : (a • p + b • q).1 - (a • p + b • q).2 = a • (p.1 - p.2) + b • (q.1 - q.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_sub]
    abel
  have hnorm : ‖(a • p + b • q).1 - (a • p + b • q).2‖ ≤ a * ‖p.1 - p.2‖ + b * ‖q.1 - q.2‖ := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hnonneg : 0 ≤ (a + b) * (a * ‖p.1 - p.2‖ ^ 2 + b * ‖q.1 - q.2‖ ^ 2) -
      (a * ‖p.1 - p.2‖ + b * ‖q.1 - q.2‖) ^ 2 := by
    have hid : (a + b) * (a * ‖p.1 - p.2‖ ^ 2 + b * ‖q.1 - q.2‖ ^ 2) -
        (a * ‖p.1 - p.2‖ + b * ‖q.1 - q.2‖) ^ 2 = a * b * (‖p.1 - p.2‖ - ‖q.1 - q.2‖) ^ 2 := by
      ring
    rw [hid]
    positivity
  rw [hab, one_mul] at hnonneg
  linarith

private lemma lsePlus_eq_logSumExp_cons {q : ℕ} (x : Fin q → ℝ) :
    lsePlus x = (Finset.univ : Finset (Fin (q + 1))).logSumExp (Fin.cons 0 x) := by
  rw [lsePlus_eq_lse_cons, lse_def, Finset.logSumExp_def]

/-- Monotonicity of $LSE^+$ in each coordinate (`root.tex:607`). -/
theorem lsePlus_mono {q : ℕ} {x y : Fin q → ℝ} (hxy : ∀ i : Fin q, x i ≤ y i) :
    lsePlus x ≤ lsePlus y := by
  rw [lsePlus_eq_logSumExp_cons, lsePlus_eq_logSumExp_cons]
  exact Finset.logSumExp_mono Finset.univ_nonempty fun j _ ↦ Fin.cases le_rfl hxy j

/-- Monotonicity of $LSE_\epsilon^+$ in each coordinate for $\epsilon > 0$ (`root.tex:607`). -/
private theorem lseEpsPlus_mono_aux {q : ℕ} {ε : ℝ} (hε : 0 < ε) {x y : Fin q → ℝ}
    (hxy : ∀ i : Fin q, x i ≤ y i) :
    lseEpsPlus ε x ≤ lseEpsPlus ε y := by
  rw [lseEpsPlus_def, lseEpsPlus_def]
  exact mul_le_mul_of_nonneg_left
    (lsePlus_mono fun i ↦ mul_le_mul_of_nonneg_left (hxy i) hε.le) (inv_nonneg.mpr hε.le)

/-- Convexity of $LSE^+$ on $\mathbb{R}^q$ (`root.tex:607`). -/
theorem convexOn_lsePlus (q : ℕ) :
    ConvexOn ℝ Set.univ (lsePlus : (Fin q → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [lsePlus_eq_logSumExp_cons, smul_eq_mul]
  have hcons :
      Fin.cons (0 : ℝ) (a • x + b • y) = a • Fin.cons (0 : ℝ) x + b • Fin.cons (0 : ℝ) y := by
    ext j; refine Fin.cases (by simp) (fun _ ↦ rfl) j
  rw [hcons]
  exact (Finset.convexOn_univ_logSumExp Finset.univ_nonempty).2
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Convexity of $LSE_\epsilon^+$ on $\mathbb{R}^q$ for $\epsilon > 0$ (`root.tex:607`). -/
theorem convexOn_lseEpsPlus {q : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ Set.univ (lseEpsPlus ε : (Fin q → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [lseEpsPlus_def, smul_eq_mul]
  have hscale : (fun i : Fin q ↦ ε * (a • x + b • y) i) =
      a • (fun i : Fin q ↦ ε * x i) + b • (fun i : Fin q ↦ ε * y i) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hscale]
  have hconv := (convexOn_lsePlus q).2 (Set.mem_univ (fun i ↦ ε * x i))
    (Set.mem_univ (fun i ↦ ε * y i)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (inv_nonneg.mpr hε.le)
  linarith

/-- Composition rule from the proof of Lemma 5 (`root.tex:607-612`): if $\epsilon > 0$ and each
$F^k(\cdot, \bm \lambda)$ is convex on $\mathbb{R}^N$, then
$\bm x \mapsto LSE_\epsilon^+(F^1(\bm x, \bm \lambda), \dots, F^q(\bm x, \bm \lambda))$ is convex on
$\mathbb{R}^N$. -/
theorem convexOn_lseEpsPlus_comp {N M q : ℕ}
    {F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {lam : EuclideanSpace ℝ (Fin M)}
    (hF : ∀ k : Fin q, ConvexOn ℝ Set.univ (fun x ↦ F k x lam)) :
    ConvexOn ℝ Set.univ (fun x ↦ lseEpsPlus ε (fun k ↦ F k x lam)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : lseEpsPlus ε (fun k ↦ F k (a • x + b • y) lam) ≤
      lseEpsPlus ε (a • (fun k ↦ F k x lam) + b • (fun k ↦ F k y lam)) :=
    lseEpsPlus_mono_aux hε fun k ↦ (hF k).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h2 := (convexOn_lseEpsPlus (q := q) hε).2 (Set.mem_univ (fun k ↦ F k x lam))
    (Set.mem_univ (fun k ↦ F k y lam)) ha hb hab
  simp only [smul_eq_mul] at h2
  exact h1.trans h2

/-- Lemma 5 (`root.tex:609-610`): the first inequality constraint function
$\bm z_E \mapsto LSE_\epsilon^+(\bm F_E(\bm z_E, \bm \lambda_E)) -
\frac{\log(n_{F_E} + 1)}{\epsilon}$ is convex on $\mathbb{R}^N$. -/
theorem convexOn_egoLseConstraint {N ME nFE : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {lamE : EuclideanSpace ℝ (Fin ME)}
    (hFE : ∀ i : Fin nFE, ConvexOn ℝ Set.univ (fun zE ↦ FE i zE lamE)) :
    ConvexOn ℝ Set.univ (fun zE ↦ egoLseConstraint FE ε zE lamE) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := (convexOn_lseEpsPlus_comp hε hFE).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [egoLseConstraint_def, smul_eq_mul] at h ⊢
  have hconst : a * (Real.log ((nFE : ℝ) + 1) / ε) + b * (Real.log ((nFE : ℝ) + 1) / ε) =
      Real.log ((nFE : ℝ) + 1) / ε := by rw [← add_mul, hab, one_mul]
  linarith

/-- Lemma 5 (`root.tex:611-612`): the second inequality constraint function
$\bm z_j \mapsto LSE_\epsilon^+(\bm F_j(\bm z_j, \bm \lambda_j)) -
\frac{\log(n_{F_j} + 1)}{\epsilon}$ is convex on $\mathbb{R}^N$. -/
theorem convexOn_unsafeLseConstraint {N Mj nFj : ℕ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hFj : ∀ k : Fin nFj, ConvexOn ℝ Set.univ (fun zj ↦ Fj k zj lamj)) :
    ConvexOn ℝ Set.univ (fun zj ↦ unsafeLseConstraint Fj ε zj lamj) := by
  simp_rw [unsafeLseConstraint_eq_egoLseConstraint]
  exact convexOn_egoLseConstraint hε hFj

private lemma convex_lseOverapproxSet_of_convexOn_constraint {N M q : ℕ}
    {F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {ε : ℝ} {lam : EuclideanSpace ℝ (Fin M)}
    (hConv : ConvexOn ℝ Set.univ (fun x ↦ egoLseConstraint F ε x lam)) :
    Convex ℝ (lseOverapproxSet F ε lam) := by
  intro x hx y hy a b ha hb hab
  rw [← egoLseConstraint_nonpos_iff] at hx hy ⊢
  have h := hConv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h
  nlinarith

/-- Lemma 5 (`root.tex:284-287`, `608-613`): for $\epsilon > 0$ and convex defining functions
$F^k(\cdot, \bm \lambda)$, the overapproximated set $S_\epsilon^+(\bm \lambda)$ is convex. -/
theorem convex_lseOverapproxSet {N M q : ℕ}
    {F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {lam : EuclideanSpace ℝ (Fin M)}
    (hF : ∀ k : Fin q, ConvexOn ℝ Set.univ (fun x ↦ F k x lam)) :
    Convex ℝ (lseOverapproxSet F ε lam) :=
  convex_lseOverapproxSet_of_convexOn_constraint (convexOn_egoLseConstraint hε hF)

/-- Lemma 5 (`\label{lem:optimization_problem_is_convex}`, `root.tex:284-287`, `606-614`): the
feasible set $(S_E)_\epsilon^+(\bm \lambda_E) \times (\overline{S}_j)_\epsilon^+(\bm \lambda_j)$ of
problem `\eqref{eq:LSE_min_dist_func}` is convex. -/
theorem convex_lseDistFeasibleSet {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hFE : ∀ i : Fin nFE, ConvexOn ℝ Set.univ (fun zE ↦ FE i zE lamE))
    (hFj : ∀ k : Fin nFj, ConvexOn ℝ Set.univ (fun zj ↦ Fj k zj lamj)) :
    Convex ℝ (lseDistFeasibleSet FE Fj ε lamE lamj) := by
  rw [lseDistFeasibleSet_def]
  exact (convex_lseOverapproxSet hε hFE).prod (convex_lseOverapproxSet hε hFj)

/-- If the feasible set `lseDistFeasibleSet FE Fj ε lamE lamj` is convex, then the set of optimal
pairs `{p | IsLseDistOptimalPair FE Fj ε lamE lamj p.1 p.2}` is convex (`root.tex:620`). -/
theorem convex_isLseDistOptimalPair_set_of_convex_feasible {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hFeas : Convex ℝ (lseDistFeasibleSet FE Fj ε lamE lamj)) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
      IsLseDistOptimalPair FE Fj ε lamE lamj p.1 p.2} := by
  intro p1 hp1 p2 hp2 a b ha hb hab
  rw [Set.mem_ofPred, isLseDistOptimalPair_iff] at hp1 hp2 ⊢
  refine ⟨hFeas hp1.1 hp2.1 ha hb hab, fun q hq ↦ ?_⟩
  have hobj := (convexOn_halfNormSubSq N).2 (Set.mem_univ p1) (Set.mem_univ p2) ha hb hab
  simp only [smul_eq_mul] at hobj
  have h1 := mul_le_mul_of_nonneg_left (hp1.2 q hq) ha
  have h2 := mul_le_mul_of_nonneg_left (hp2.2 q hq) hb
  have hsum : a * halfNormSubSq q.1 q.2 + b * halfNormSubSq q.1 q.2 = halfNormSubSq q.1 q.2 := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Lemma 5 (`\label{lem:optimization_problem_is_convex}`, `root.tex:284-287`, `620`): when
$\epsilon > 0$ and the component functions of $\bm F_E$ and $\bm F_j$ are convex in $\bm z$, the set
of optimal pairs $(\bm z_E^*, \bm z_j^*)$ to `\eqref{eq:LSE_min_dist_func}` is convex. -/
theorem convex_isLseDistOptimalPair_set {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hFE : ∀ i : Fin nFE, ConvexOn ℝ Set.univ (fun zE ↦ FE i zE lamE))
    (hFj : ∀ k : Fin nFj, ConvexOn ℝ Set.univ (fun zj ↦ Fj k zj lamj)) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
      IsLseDistOptimalPair FE Fj ε lamE lamj p.1 p.2} :=
  convex_isLseDistOptimalPair_set_of_convex_feasible (convex_lseDistFeasibleSet hε hFE hFj)

/-! ## 3. Lemma 6: Active Constraints and Optimal Point Uniqueness (`root.tex:292-295`) -/

/-- Any point $\bm z$ belonging to the intersection
$(S_E)_\epsilon^+(\bm \lambda_E) \cap (\overline{S}_j)_\epsilon^+(\bm \lambda_j)$ yields a diagonal
optimal pair $(\bm z, \bm z)$ with zero objective value. -/
theorem isLseDistOptimalPair_self_of_mem_inter {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {z : EuclideanSpace ℝ (Fin N)}
    (hzE : z ∈ lseOverapproxSet FE ε lamE) (hzj : z ∈ lseOverapproxSet Fj ε lamj) :
    IsLseDistOptimalPair FE Fj ε lamE lamj z z := by
  rw [isLseDistOptimalPair_iff]
  refine ⟨mem_lseDistFeasibleSet_iff.mpr ⟨hzE, hzj⟩, fun p _ ↦ ?_⟩
  rw [halfNormSubSq_self]
  exact halfNormSubSq_nonneg p.1 p.2

private def intervalConstraint1D (a b : ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  ![fun x _ ↦ a - x.ofLp 0, fun x _ ↦ x.ofLp 0 - b]

private lemma mem_paramSublevelSet_intervalConstraint1D_iff {a b : ℝ}
    {lam : EuclideanSpace ℝ (Fin 1)} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ paramSublevelSet (intervalConstraint1D a b) lam ↔ a ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ b := by
  rw [mem_paramSublevelSet_iff, Fin.forall_fin_two]
  simp only [intervalConstraint1D, Matrix.cons_val_zero, Matrix.cons_val_one, sub_nonpos]

private lemma satisfiesStandardConditions_intervalConstraint1D {a b : ℝ} (hab : a < b) :
    SatisfiesStandardConditions (paramSublevelSet (intervalConstraint1D a b))
      (intervalConstraint1D a b) where
  nF_pos := by decide
  set_eq := fun _ ↦ rfl
  convex_set := by
    intro lam x hx y hy u v hu hv huv
    rw [mem_paramSublevelSet_intervalConstraint1D_iff] at hx hy ⊢
    change a ≤ u * x.ofLp 0 + v * y.ofLp 0 ∧ u * x.ofLp 0 + v * y.ofLp 0 ≤ b
    have ha' : a = u * a + v * a := by rw [← add_mul, huv, one_mul]
    have hb' : b = u * b + v * b := by rw [← add_mul, huv, one_mul]
    exact ⟨ha'.trans_le (add_le_add (mul_le_mul_of_nonneg_left hx.1 hu)
      (mul_le_mul_of_nonneg_left hy.1 hv)),
      (add_le_add (mul_le_mul_of_nonneg_left hx.2 hu)
        (mul_le_mul_of_nonneg_left hy.2 hv)).trans_eq hb'.symm⟩
  compact_set := by
    intro lam
    have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous
    rw [Metric.isCompact_iff_isClosed_bounded]
    refine ⟨?_, ?_⟩
    · have hEq : paramSublevelSet (intervalConstraint1D a b) lam =
          {x | a ≤ x.ofLp 0} ∩ {x | x.ofLp 0 ≤ b} := by
        ext x; exact mem_paramSublevelSet_intervalConstraint1D_iff
      rw [hEq]
      exact (isClosed_le continuous_const hproj).inter (isClosed_le hproj continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨|a| + |b|, fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
      rcases mem_paramSublevelSet_intervalConstraint1D_iff.mp hx with ⟨hax, hxb⟩
      rcases abs_cases a with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases b with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases (x.ofLp 0) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  interior_nonempty := by
    intro lam
    have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | a < x.ofLp 0 ∧ x.ofLp 0 < b}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const hproj).inter (isOpen_lt hproj continuous_const)
    have hU_sub : U ⊆ paramSublevelSet (intervalConstraint1D a b) lam := fun x hx ↦
      mem_paramSublevelSet_intervalConstraint1D_iff.mpr ⟨hx.1.le, hx.2.le⟩
    refine ⟨WithLp.toLp 2 (fun _ ↦ (a + b) / 2), interior_maximal hU_sub hU_open ?_⟩
    change a < (a + b) / 2 ∧ (a + b) / 2 < b
    constructor <;> linarith
  convex_fun := by
    intro k lam
    refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
    have hcoord : (u • x + v • y).ofLp 0 = u * x.ofLp 0 + v * y.ofLp 0 := rfl
    fin_cases k
    · simp only [intervalConstraint1D, Fin.zero_eta, Matrix.cons_val_zero, hcoord, smul_eq_mul]
      have hid : u * (a - x.ofLp 0) + v * (a - y.ofLp 0) =
          (u + v) * a - (u * x.ofLp 0 + v * y.ofLp 0) := by ring
      rw [hid, huv, one_mul]
    · simp only [intervalConstraint1D, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        hcoord, smul_eq_mul]
      have hid : u * (x.ofLp 0 - b) + v * (y.ofLp 0 - b) =
          u * x.ofLp 0 + v * y.ofLp 0 - (u + v) * b := by ring
      rw [hid, huv, one_mul]
  contDiff_fun := by
    intro k
    have hL : ContDiff ℝ (1 : ℕ∞ω)
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1.ofLp 0) :=
      ((EuclideanSpace.proj (0 : Fin 1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 1)))).contDiff
    fin_cases k
    · exact contDiff_const.sub hL
    · exact hL.sub contDiff_const
  contDiff_fderiv_x := by
    intro k
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · have hfd : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          fderiv ℝ (fun x ↦ intervalConstraint1D a b 0 x p.2) p.1) = fun _ ↦ -L := by
        ext p v
        have h : HasFDerivAt (fun x ↦ intervalConstraint1D a b 0 x p.2) (-L) p.1 := by
          have h1 := ((-L).hasFDerivAt (x := p.1)).const_add a
          have hfun : (fun x ↦ a + (-L) x) = fun x ↦ intervalConstraint1D a b 0 x p.2 := by
            ext x; simp [intervalConstraint1D, L, sub_eq_add_neg]
          rwa [hfun] at h1
        rw [h.fderiv]
      rw [hfd]; exact contDiff_const
    · have hfd : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          fderiv ℝ (fun x ↦ intervalConstraint1D a b 1 x p.2) p.1) = fun _ ↦ L := by
        ext p v
        have h : HasFDerivAt (fun x ↦ intervalConstraint1D a b 1 x p.2) L p.1 := by
          change HasFDerivAt (fun x ↦ L x - b) L p.1
          exact (L.hasFDerivAt (x := p.1)).sub_const b
        rw [h.fderiv]
      rw [hfd]; exact contDiff_const

private lemma hasFullColumnRank_intervalConstraint1D (a b : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 1)) :
    HasFullColumnRank (spatialJacobianMatrix (intervalConstraint1D a b) x lam) := by
  rw [hasFullColumnRank_iff]
  intro v hv
  have h1 : (spatialJacobianMatrix (intervalConstraint1D a b) x lam *ᵥ v) 1 = 0 := by
    rw [hv, Pi.zero_apply]
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, spatialJacobianMatrix_apply] at h1
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfd :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ intervalConstraint1D a b 1 z lam) L x := by
    simpa [intervalConstraint1D, L] using (L.hasFDerivAt (x := x)).sub_const b
  have hsingle : L (EuclideanSpace.single 0 1) = 1 := by
    simp [L, EuclideanSpace.proj, EuclideanSpace.single]
  rw [hfd.fderiv, hsingle, one_mul] at h1
  ext i; fin_cases i; exact h1

private lemma exp_le_half_of_le_neg_one {u : ℝ} (hu : u ≤ -1) : Real.exp u ≤ 1 / 2 := by
  have h1 : 2 ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos u]

private lemma exp_le_three_halves_of_le_one_third {u : ℝ} (hu : u ≤ 1 / 3) :
    Real.exp u ≤ 3 / 2 := by
  have h1 : 2 / 3 ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos u]

/-- Public disproof of literal Lemma 6 (`\label{lem:unique_optimal_point}`, `root.tex:292-295`):
disjointness of the original sets
$S_E(\bm \lambda_E) \cap \overline{S}_j(\bm \lambda_j) = \emptyset$ alone does not guarantee
uniqueness of the optimal point $(\bm z_E^*, \bm z_j^*)$ to `\eqref{eq:LSE_min_dist_func}`, even
when $S_E$ and $\overline{S}_j$ satisfy Definition 2 (`SatisfiesStandardConditions`) and
Assumption 3 (`HasFullColumnRank`). Specifically, for the disjoint compact intervals
$[-3, -1/6]$ and $[1/6, 3]$ in $\mathbb{R}^1$ and $\epsilon = 1 > 0$, the overapproximations
$(S_E)_\epsilon^+(\bm \lambda_E)$ and $(\overline{S}_j)_\epsilon^+(\bm \lambda_j)$ both contain
the distinct points $z_1 = 0$ and $z_2 = 1/6$, so $(z_1, z_1)$ and $(z_2, z_2)$ are distinct
optimal pairs. -/
theorem not_unique_lseDistOptimalPair_of_disjoint_orig_only :
    ∃ (FE : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Fj : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (lamE lamj : EuclideanSpace ℝ (Fin 1)) (ε : ℝ)
      (z1 z2 : EuclideanSpace ℝ (Fin 1)),
      0 < ε ∧
      SatisfiesStandardConditions (paramSublevelSet FE) FE ∧
      SatisfiesStandardConditions (paramSublevelSet Fj) Fj ∧
      (∀ x lam, HasFullColumnRank (spatialJacobianMatrix FE x lam)) ∧
      (∀ x lam, HasFullColumnRank (spatialJacobianMatrix Fj x lam)) ∧
      Disjoint (paramSublevelSet FE lamE) (paramSublevelSet Fj lamj) ∧
      IsLseDistOptimalPair FE Fj ε lamE lamj z1 z1 ∧
      IsLseDistOptimalPair FE Fj ε lamE lamj z2 z2 ∧
      z1 ≠ z2 := by
  let FE := intervalConstraint1D (-3) (-1 / 6)
  let Fj := intervalConstraint1D (1 / 6) 3
  let z1 : EuclideanSpace ℝ (Fin 1) := 0
  let z2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 6 : ℝ))
  have hmem : ∀ z : EuclideanSpace ℝ (Fin 1), -1 / 6 ≤ z.ofLp 0 → z.ofLp 0 ≤ 1 / 6 →
      z ∈ lseOverapproxSet FE 1 0 ∧ z ∈ lseOverapproxSet Fj 1 0 := by
    intro z hlow hhigh
    have hE0 : Real.exp (FE 0 z 0) ≤ 1 / 2 :=
      exp_le_half_of_le_neg_one (by simp [FE, intervalConstraint1D]; linarith)
    have hE1 : Real.exp (FE 1 z 0) ≤ 3 / 2 :=
      exp_le_three_halves_of_le_one_third (by simp [FE, intervalConstraint1D]; linarith)
    have hj0 : Real.exp (Fj 0 z 0) ≤ 3 / 2 :=
      exp_le_three_halves_of_le_one_third (by simp [Fj, intervalConstraint1D]; linarith)
    have hj1 : Real.exp (Fj 1 z 0) ≤ 1 / 2 :=
      exp_le_half_of_le_neg_one (by simp [Fj, intervalConstraint1D]; linarith)
    constructor
    · rw [mem_lseOverapproxSet_iff, lseEpsPlus_apply, Fin.sum_univ_two]
      simp only [inv_one, one_mul, div_one, Nat.cast_ofNat]
      exact Real.log_le_log (by positivity) (by linarith)
    · rw [mem_lseOverapproxSet_iff, lseEpsPlus_apply, Fin.sum_univ_two]
      simp only [inv_one, one_mul, div_one, Nat.cast_ofNat]
      exact Real.log_le_log (by positivity) (by linarith)
  have hz1 := hmem z1 (by simp [z1]; norm_num) (by simp [z1])
  have hz2 := hmem z2 (by simp [z2]; norm_num) (by simp [z2])
  refine ⟨FE, Fj, 0, 0, 1, z1, z2, zero_lt_one,
    satisfiesStandardConditions_intervalConstraint1D (by norm_num),
    satisfiesStandardConditions_intervalConstraint1D (by norm_num),
    hasFullColumnRank_intervalConstraint1D (-3) (-1 / 6),
    hasFullColumnRank_intervalConstraint1D (1 / 6) 3, ?_,
    isLseDistOptimalPair_self_of_mem_inter hz1.1 hz1.2,
    isLseDistOptimalPair_self_of_mem_inter hz2.1 hz2.2, ?_⟩
  · rw [Set.disjoint_left]
    intro x hxE hxj
    rw [mem_paramSublevelSet_intervalConstraint1D_iff] at hxE hxj
    linarith
  · intro hEq
    have h0 : z1.ofLp 0 = z2.ofLp 0 := congrArg (fun x ↦ x.ofLp 0) hEq
    simp [z1, z2] at h0

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {q : ℕ}
    {f : Fin q → α → ℝ} (hf : ∀ k : Fin q, Continuous (f k)) :
    Continuous (fun z : α ↦ ∑ k : Fin q, f k z) := by
  classical
  have : ∀ s : Finset (Fin q), Continuous (fun z : α ↦ ∑ k ∈ s, f k z) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact this Finset.univ

private lemma continuous_egoLseConstraint {N M q : ℕ}
    {F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {ε : ℝ} {lam : EuclideanSpace ℝ (Fin M)}
    (hF : ∀ k : Fin q, Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ F k z lam)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ egoLseConstraint F ε z lam) := by
  simp_rw [egoLseConstraint_def, lseEpsPlus_apply]
  have hsum : Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦
      1 + ∑ k : Fin q, Real.exp (ε * F k z lam)) :=
    continuous_const.add (continuous_sum_univ fun k ↦
      Real.continuous_exp.comp (continuous_const.mul (hF k)))
  have hlog := hsum.log fun z ↦ by
    have hpos := lseDenom_pos ε (fun k ↦ F k z lam)
    rw [lseDenom_apply] at hpos; exact hpos.ne'
  exact (continuous_const.mul hlog).sub continuous_const

/-- Active first constraint in the proof of Lemma 6 (`root.tex:617-619`): if each
$F_E^i(\cdot, \bm \lambda_E)$ is continuous, the overapproximations
$(S_E)_\epsilon^+(\bm \lambda_E)$ and $(\overline{S}_j)_\epsilon^+(\bm \lambda_j)$ are disjoint,
and $(\bm z_E^*, \bm z_j^*)$ is an optimal pair for `\eqref{eq:LSE_min_dist_func}`, then the first
constraint `\eqref{eq:convexLSE}` is active at $\bm z_E^*$:
$LSE_\epsilon^+(\bm F_E(\bm z_E^*, \bm \lambda_E)) - \frac{\log(n_{F_E} + 1)}{\epsilon} = 0$. -/
theorem egoLseConstraint_active_of_isLseDistOptimalPair {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {zEStar zjStar : EuclideanSpace ℝ (Fin N)}
    (hFE : ∀ i : Fin nFE, Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ FE i z lamE))
    (hDisj : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj))
    (hOpt : IsLseDistOptimalPair FE Fj ε lamE lamj zEStar zjStar) :
    egoLseConstraint FE ε zEStar lamE = 0 := by
  rcases isLseDistOptimalPair_iff.mp hOpt with ⟨hFeas, hMin⟩
  rcases mem_lseDistFeasibleSet_iff.mp hFeas with ⟨hzE, hzj⟩
  by_contra hne
  have hlt : egoLseConstraint FE ε zEStar lamE < 0 :=
    lt_of_le_of_ne (egoLseConstraint_nonpos_iff.mpr hzE) hne
  have hz_ne : zEStar ≠ zjStar := by
    rintro rfl; exact Set.disjoint_left.mp hDisj hzE hzj
  have hdist_pos : 0 < halfNormSubSq zEStar zjStar :=
    lt_of_le_of_ne (halfNormSubSq_nonneg zEStar zjStar)
      (Ne.symm (halfNormSubSq_eq_zero_iff.not.mpr hz_ne))
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ (1 - t) • zEStar + t • zjStar
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hg_cont : Continuous (fun t : ℝ ↦ egoLseConstraint FE ε (γ t) lamE) :=
    (continuous_egoLseConstraint hFE).comp hγ_cont
  have hnhds : (fun t : ℝ ↦ egoLseConstraint FE ε (γ t) lamE) ⁻¹' Set.Iio 0 ∈ nhds (0 : ℝ) :=
    (isOpen_Iio.preimage hg_cont).mem_nhds (by simpa [γ] using hlt)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hball⟩
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hγt_mem : γ t ∈ lseOverapproxSet FE ε lamE :=
    egoLseConstraint_nonpos_iff.mp (le_of_lt (hball ht_ball))
  have hopt_le := hMin (γ t, zjStar) (mem_lseDistFeasibleSet_iff.mpr ⟨hγt_mem, hzj⟩)
  have hdiff : γ t - zjStar = (1 - t) • (zEStar - zjStar) := by
    dsimp [γ]; rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
  have hsq : halfNormSubSq (γ t) zjStar = (1 - t) ^ 2 * halfNormSubSq zEStar zjStar := by
    rw [halfNormSubSq_def, halfNormSubSq_def, hdiff, norm_smul, Real.norm_of_nonneg h1t_pos.le]
    ring
  have h1t_sq_lt : (1 - t) ^ 2 < 1 := by nlinarith
  nlinarith

/-- Active second constraint in the proof of Lemma 6 (`root.tex:617-619`): if each
$F_j^k(\cdot, \bm \lambda_j)$ is continuous, the overapproximations
$(S_E)_\epsilon^+(\bm \lambda_E)$ and $(\overline{S}_j)_\epsilon^+(\bm \lambda_j)$ are disjoint,
and $(\bm z_E^*, \bm z_j^*)$ is an optimal pair for `\eqref{eq:LSE_min_dist_func}`, then the second
constraint `\eqref{eq:convexLSEnumber2}` is active at $\bm z_j^*$:
$LSE_\epsilon^+(\bm F_j(\bm z_j^*, \bm \lambda_j)) - \frac{\log(n_{F_j} + 1)}{\epsilon} = 0$. -/
theorem unsafeLseConstraint_active_of_isLseDistOptimalPair {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {zEStar zjStar : EuclideanSpace ℝ (Fin N)}
    (hFj : ∀ k : Fin nFj, Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ Fj k z lamj))
    (hDisj : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj))
    (hOpt : IsLseDistOptimalPair FE Fj ε lamE lamj zEStar zjStar) :
    unsafeLseConstraint Fj ε zjStar lamj = 0 := by
  rw [unsafeLseConstraint_eq_egoLseConstraint]
  exact egoLseConstraint_active_of_isLseDistOptimalPair hFj hDisj.symm hOpt.symm

/-- Repaired Lemma 6 (`\label{lem:unique_optimal_point}`, `root.tex:292-295`, proof
`root.tex:620-633`): when the overapproximations $(S_E)_\epsilon^+(\bm \lambda_E)$ and
$(\overline{S}_j)_\epsilon^+(\bm \lambda_j)$ are disjoint and both $LSE_\epsilon^+$ constraint
functions `\eqref{eq:convexLSE}` and `\eqref{eq:convexLSEnumber2}` are strictly convex on
$\mathbb{R}^N$ (as established in Corollary 2 under Definition 2 and Assumption 3), any optimal pair
$(\bm z_E^*, \bm z_j^*)$ to `\eqref{eq:LSE_min_dist_func}` is unique. -/
theorem unique_isLseDistOptimalPair_of_disjoint_overapprox {N ME Mj nFE nFj : ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {zE1 zj1 zE2 zj2 : EuclideanSpace ℝ (Fin N)}
    (hFE : ∀ i : Fin nFE, Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ FE i z lamE))
    (hFj : ∀ k : Fin nFj, Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ Fj k z lamj))
    (hStrictE : StrictConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin N) ↦ egoLseConstraint FE ε z lamE))
    (hStrictj : StrictConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin N) ↦ unsafeLseConstraint Fj ε z lamj))
    (hDisj : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj))
    (hOpt1 : IsLseDistOptimalPair FE Fj ε lamE lamj zE1 zj1)
    (hOpt2 : IsLseDistOptimalPair FE Fj ε lamE lamj zE2 zj2) :
    zE1 = zE2 ∧ zj1 = zj2 := by
  have hConvj : ConvexOn ℝ Set.univ (fun z ↦ egoLseConstraint Fj ε z lamj) := by
    simpa only [← unsafeLseConstraint_eq_egoLseConstraint] using hStrictj.convexOn
  have hFeasConv : Convex ℝ (lseDistFeasibleSet FE Fj ε lamE lamj) := by
    rw [lseDistFeasibleSet_def]
    exact (convex_lseOverapproxSet_of_convexOn_constraint hStrictE.convexOn).prod
      (convex_lseOverapproxSet_of_convexOn_constraint hConvj)
  have hOptMid : IsLseDistOptimalPair FE Fj ε lamE lamj
      ((2 : ℝ)⁻¹ • zE1 + (2 : ℝ)⁻¹ • zE2) ((2 : ℝ)⁻¹ • zj1 + (2 : ℝ)⁻¹ • zj2) :=
    convex_isLseDistOptimalPair_set_of_convex_feasible hFeasConv
      (x := (zE1, zj1)) hOpt1 (y := (zE2, zj2)) hOpt2
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ + 2⁻¹ = 1)
  have hE1 := egoLseConstraint_active_of_isLseDistOptimalPair hFE hDisj hOpt1
  have hE2 := egoLseConstraint_active_of_isLseDistOptimalPair hFE hDisj hOpt2
  have hEmid := egoLseConstraint_active_of_isLseDistOptimalPair hFE hDisj hOptMid
  have hj1 := unsafeLseConstraint_active_of_isLseDistOptimalPair hFj hDisj hOpt1
  have hj2 := unsafeLseConstraint_active_of_isLseDistOptimalPair hFj hDisj hOpt2
  have hjmid := unsafeLseConstraint_active_of_isLseDistOptimalPair hFj hDisj hOptMid
  refine ⟨?_, ?_⟩
  · by_contra hneE
    have hlt := hStrictE.2 (Set.mem_univ zE1) (Set.mem_univ zE2) hneE
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ + 2⁻¹ = 1)
    simp only [smul_eq_mul, hE1, hE2, hEmid] at hlt
    linarith
  · by_contra hnej
    have hlt := hStrictj.2 (Set.mem_univ zj1) (Set.mem_univ zj2) hnej
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ + 2⁻¹ = 1)
    simp only [smul_eq_mul, hj1, hj2, hjmid] at hlt
    linarith

/-- Under Definition 2 (`SatisfiesStandardConditions`) and full column rank of the spatial Jacobian
(Assumption 3), the $LSE_\epsilon^+$ constraint function `\eqref{eq:convexLSE}` is strictly convex
on $\mathbb{R}^N$ for every $\epsilon > 0$ (`root.tex:623`, Corollary 2). -/
theorem strictConvexOn_egoLseConstraint_of_standardConditions {N M' nF : ℕ}
    {S : EuclideanSpace ℝ (Fin M') → Set (EuclideanSpace ℝ (Fin N))}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    {ε : ℝ} (hε : 0 < ε) (lam' : EuclideanSpace ℝ (Fin M'))
    (hStd : SatisfiesStandardConditions S F)
    (hRank : ∀ z : EuclideanSpace ℝ (Fin N),
      HasFullColumnRank (spatialJacobianMatrix F z lam')) :
    StrictConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin N) ↦ egoLseConstraint F ε z lam') := by
  have hDiff : ∀ (i : Fin nF) (z : EuclideanSpace ℝ (Fin N)),
      DifferentiableAt ℝ (fun w ↦ F i w lam') z := fun i z ↦
    ((hStd.contDiff_x_two i lam').differentiable (by decide)).differentiableAt
  have hLse : StrictConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin N) ↦ lseEpsPlus ε (fun i ↦ F i z lam')) :=
    strictConvexOn_lseEpsPlus_comp_of_fullColumnRank hε (fun i ↦ hStd.convex_fun i lam')
      hDiff hRank
  refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hLse.2 hx hy hxy ha hb hab
  simp only [egoLseConstraint_def, smul_eq_mul] at hlt ⊢
  have hc : a * (Real.log ((nF : ℝ) + 1) / ε) + b * (Real.log ((nF : ℝ) + 1) / ε) =
      Real.log ((nF : ℝ) + 1) / ε := by
    calc a * (Real.log ((nF : ℝ) + 1) / ε) + b * (Real.log ((nF : ℝ) + 1) / ε)
      _ = (a + b) * (Real.log ((nF : ℝ) + 1) / ε) := by ring
      _ = Real.log ((nF : ℝ) + 1) / ε := by rw [hab, one_mul]
  linarith

/-- **Repaired Lemma 6 under Standing Assumptions 2 and 3** (`\label{lem:unique_optimal_point}`,
`root.tex:292-295`, proof `root.tex:616-633`): if $S_E$ and $\overline{S}_j$ satisfy the standard
conditions of Definition 2 (`SatisfiesStandardConditions`), their spatial Jacobians have full
column rank (Assumption 3), $\epsilon > 0$, and the overapproximated sets
$(S_E)_\epsilon^+(\bm \lambda_E)$ and $(\overline{S}_j)_\epsilon^+(\bm \lambda_j)$ are disjoint,
then any optimal point $(\bm z_E^*, \bm z_j^*)$ to `\eqref{eq:LSE_min_dist_func}` is unique. -/
theorem unique_isLseDistOptimalPair_of_standardConditions {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {zE1 zj1 zE2 zj2 : EuclideanSpace ℝ (Fin N)}
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hRankE : ∀ z : EuclideanSpace ℝ (Fin N),
      HasFullColumnRank (spatialJacobianMatrix FE z lamE))
    (hRankj : ∀ z : EuclideanSpace ℝ (Fin N),
      HasFullColumnRank (spatialJacobianMatrix Fj z lamj))
    (hDisj : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj))
    (hOpt1 : IsLseDistOptimalPair FE Fj ε lamE lamj zE1 zj1)
    (hOpt2 : IsLseDistOptimalPair FE Fj ε lamE lamj zE2 zj2) :
    zE1 = zE2 ∧ zj1 = zj2 := by
  have hContE : ∀ i : Fin nFE, Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ FE i z lamE) :=
    fun i ↦ ((hStdE.contDiff_fun i).comp (contDiff_id.prodMk contDiff_const)).continuous
  have hContj : ∀ k : Fin nFj, Continuous (fun z : EuclideanSpace ℝ (Fin N) ↦ Fj k z lamj) :=
    fun k ↦ ((hStdj.contDiff_fun k).comp (contDiff_id.prodMk contDiff_const)).continuous
  have hStrictE := strictConvexOn_egoLseConstraint_of_standardConditions hε lamE hStdE hRankE
  have hStrictj : StrictConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin N) ↦ unsafeLseConstraint Fj ε z lamj) := by
    simpa only [unsafeLseConstraint_eq_egoLseConstraint] using
      strictConvexOn_egoLseConstraint_of_standardConditions hε lamj hStdj hRankj
  exact unique_isLseDistOptimalPair_of_disjoint_overapprox hContE hContj hStrictE hStrictj
    hDisj hOpt1 hOpt2

/-- Under `SatisfiesStandardConditions` and $\epsilon > 0$, an optimal pair $(\bm z_E^*, \bm z_j^*)$
for Problem `\eqref{eq:LSE_min_dist_func}` exists by compactness of the overapproximated sets
(`root.tex:255-266`). -/
theorem exists_isLseDistOptimalPair_of_standardConditions {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj))
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj) :
    ∃ zEStar zjStar : EuclideanSpace ℝ (Fin N),
      IsLseDistOptimalPair FE Fj ε lamE lamj zEStar zjStar := by
  have hcomp : IsCompact (lseDistFeasibleSet FE Fj ε lamE lamj) := by
    rw [lseDistFeasibleSet_def]
    exact (isCompact_lseOverapproxSet_of_standardConditions hε lamE hStdE).prod
      (isCompact_lseOverapproxSet_of_standardConditions hε lamj hStdj)
  obtain ⟨xE, hxE⟩ := hStdE.interior_nonempty lamE
  obtain ⟨xj, hxj⟩ := hStdj.interior_nonempty lamj
  have hne : (lseDistFeasibleSet FE Fj ε lamE lamj).Nonempty := by
    refine ⟨(xE, xj), mem_lseDistFeasibleSet_iff.mpr ⟨?_, ?_⟩⟩
    · exact paramSublevelSet_subset_lseOverapproxSet FE hε lamE
        (by rw [← hStdE.set_eq lamE]; exact interior_subset hxE)
    · exact paramSublevelSet_subset_lseOverapproxSet Fj hε lamj
        (by rw [← hStdj.set_eq lamj]; exact interior_subset hxj)
  have hobj_cont : Continuous (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      halfNormSubSq p.1 p.2) := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        halfNormSubSq p.1 p.2) = fun p ↦ (2 : ℝ)⁻¹ * ‖p.1 - p.2‖ ^ 2 := by
      ext p; exact halfNormSubSq_def p.1 p.2
    rw [hfun]; fun_prop
  obtain ⟨p, hp_mem, hp_min⟩ := hcomp.exists_isMinOn hne hobj_cont.continuousOn
  exact ⟨p.1, p.2, isLseDistOptimalPair_iff.mpr ⟨hp_mem, fun q hq ↦ hp_min hq⟩⟩

/-- **Upper semicontinuity of $d_\epsilon^+(\bm \lambda_E, \bm \lambda_j)$**: under Definition 2
and Assumption 3 with $N \ge 1$ and $\epsilon > 0$, for every $\eta > 0$ there is a neighborhood
of $(\bm \lambda_E, \bm \lambda_j)$ on which
$d_\epsilon^+(\bm \lambda_E', \bm \lambda_j') < d_\epsilon^+(\bm \lambda_E, \bm \lambda_j) + \eta$.
-/
theorem eventually_lseMinSqDist_lt_add_of_standardConditions {N ME Mj nFE nFj : ℕ} (hN : 0 < N)
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj))
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hRankE : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix FE x lamE))
    (hRankj : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix Fj x lamj))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p in 𝓝 (lamE, lamj),
      lseMinSqDist FE Fj ε p.1 p.2 < lseMinSqDist FE Fj ε lamE lamj + η := by
  obtain ⟨zE, zj, hOpt⟩ :=
    exists_isLseDistOptimalPair_of_standardConditions hε lamE lamj hStdE hStdj
  obtain ⟨xE0, hxE0⟩ :=
    exists_lseEpsPlus_lt_log_succ_div_eps_of_standard hN hε lamE hStdE hRankE
  obtain ⟨xj0, hxj0⟩ :=
    exists_lseEpsPlus_lt_log_succ_div_eps_of_standard hN hε lamj hStdj hRankj
  have hcont_t : Continuous (fun t : ℝ ↦
      halfNormSubSq ((1 - t) • zE + t • xE0) ((1 - t) • zj + t • xj0)) := by
    have hfun : (fun t : ℝ ↦ halfNormSubSq ((1 - t) • zE + t • xE0) ((1 - t) • zj + t • xj0)) =
        fun t ↦ (2 : ℝ)⁻¹ * ‖((1 - t) • zE + t • xE0) - ((1 - t) • zj + t • xj0)‖ ^ 2 := by
      ext t; exact halfNormSubSq_def _ _
    rw [hfun]; fun_prop
  have hnhds0 : (fun t : ℝ ↦ halfNormSubSq ((1 - t) • zE + t • xE0) ((1 - t) • zj + t • xj0)) ⁻¹'
      Set.Iio (halfNormSubSq zE zj + η) ∈ 𝓝 (0 : ℝ) :=
    (isOpen_Iio.preimage hcont_t).mem_nhds (by simpa using hη)
  rcases Metric.mem_nhds_iff.mp hnhds0 with ⟨δ, hδ_pos, hball⟩
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let zEt : EuclideanSpace ℝ (Fin N) := (1 - t) • zE + t • xE0
  let zjt : EuclideanSpace ℝ (Fin N) := (1 - t) • zj + t • xj0
  have hobj_lt : halfNormSubSq zEt zjt < lseMinSqDist FE Fj ε lamE lamj + η := by
    rw [hOpt.lseMinSqDist_eq]; exact hball ht_ball
  have hzE_mem : zE ∈ lseOverapproxSet FE ε lamE :=
    (mem_lseDistFeasibleSet_iff.mp (isLseDistOptimalPair_iff.mp hOpt).1).1
  have hzj_mem : zj ∈ lseOverapproxSet Fj ε lamj :=
    (mem_lseDistFeasibleSet_iff.mp (isLseDistOptimalPair_iff.mp hOpt).1).2
  have hconvE := (convexOn_egoLseConstraint hε (fun i ↦ hStdE.convex_fun i lamE)).2
    (Set.mem_univ zE) (Set.mem_univ xE0) (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (by ring)
  have hconvj := (convexOn_unsafeLseConstraint hε (fun k ↦ hStdj.convex_fun k lamj)).2
    (Set.mem_univ zj) (Set.mem_univ xj0) (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (by ring)
  simp only [smul_eq_mul] at hconvE hconvj
  have hzEt_strict : egoLseConstraint FE ε zEt lamE < 0 := by
    have h1 : egoLseConstraint FE ε zE lamE ≤ 0 := egoLseConstraint_nonpos_iff.mpr hzE_mem
    have h2 : egoLseConstraint FE ε xE0 lamE < 0 := by
      rw [egoLseConstraint_def, sub_neg]; exact hxE0
    nlinarith
  have hzjt_strict : unsafeLseConstraint Fj ε zjt lamj < 0 := by
    have h1 : unsafeLseConstraint Fj ε zj lamj ≤ 0 := unsafeLseConstraint_nonpos_iff.mpr hzj_mem
    have h2 : unsafeLseConstraint Fj ε xj0 lamj < 0 := by
      rw [unsafeLseConstraint_def, sub_neg]; exact hxj0
    nlinarith
  have hcontE_lam : Continuous (fun lE : EuclideanSpace ℝ (Fin ME) ↦
      egoLseConstraint FE ε zEt lE) := by
    have hfun : (fun lE : EuclideanSpace ℝ (Fin ME) ↦ egoLseConstraint FE ε zEt lE) =
        fun lE ↦ lseEpsPlus ε (fun i ↦ FE i zEt lE) - Real.log ((nFE : ℝ) + 1) / ε := by
      ext lE; exact egoLseConstraint_def FE ε zEt lE
    rw [hfun]
    refine ((continuous_lseEpsPlus ε).comp (continuous_pi fun i ↦ ?_)).sub continuous_const
    exact ((hStdE.contDiff_fun i).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hcontj_lam : Continuous (fun lj : EuclideanSpace ℝ (Fin Mj) ↦
      unsafeLseConstraint Fj ε zjt lj) := by
    have hfun : (fun lj : EuclideanSpace ℝ (Fin Mj) ↦ unsafeLseConstraint Fj ε zjt lj) =
        fun lj ↦ lseEpsPlus ε (fun k ↦ Fj k zjt lj) - Real.log ((nFj : ℝ) + 1) / ε := by
      ext lj; exact unsafeLseConstraint_def Fj ε zjt lj
    rw [hfun]
    refine ((continuous_lseEpsPlus ε).comp (continuous_pi fun k ↦ ?_)).sub continuous_const
    exact ((hStdj.contDiff_fun k).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hEvE : ∀ᶠ p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) in 𝓝 (lamE, lamj),
      egoLseConstraint FE ε zEt p.1 < 0 :=
    (isOpen_Iio.preimage (hcontE_lam.comp continuous_fst)).mem_nhds hzEt_strict
  have hEvj : ∀ᶠ p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) in 𝓝 (lamE, lamj),
      unsafeLseConstraint Fj ε zjt p.2 < 0 :=
    (isOpen_Iio.preimage (hcontj_lam.comp continuous_snd)).mem_nhds hzjt_strict
  filter_upwards [hEvE, hEvj] with p hpE hpj
  exact (lseMinSqDist_le_halfNormSubSq (egoLseConstraint_nonpos_iff.mp hpE.le)
    (unsafeLseConstraint_nonpos_iff.mp hpj.le)).trans_lt hobj_lt

end Papers.arxiv_2503_12003
