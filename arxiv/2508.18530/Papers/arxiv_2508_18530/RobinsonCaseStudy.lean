module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh R. Agrawal, Haejoon Lee, Dimitra
   Panagou, "Reformulations of Quadratic Programs for Lipschitz Continuity", arXiv:2508.18530v1,
   https://arxiv.org/abs/2508.18530. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2508_18530.MainTheorem

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Robinson's 4D Counterexample and Box-Extended 12-Constraint System

Formalization of Robinson's 4D parametric quadratic programming counterexample and its
12-constraint box-extended reformulation in Section IV of Devansh R. Agrawal, Haejoon Lee, and
Dimitra Panagou, *Reformulations of Quadratic Programs for Lipschitz Continuity*
(`arXiv:2508.18530v1`), under standard Lean axioms:

- **Robinson's 4D QP and failure of local Lipschitz continuity**:
  `Papers.arxiv_2508_18530.robinsonDomain`, `Papers.arxiv_2508_18530.robinsonDes`,
  `Papers.arxiv_2508_18530.mem_qpMinimizerSet_zero_iff_half_norm_sq`,
  `Papers.arxiv_2508_18530.robinsonRawA`, `Papers.arxiv_2508_18530.robinsonRawB`,
  `Papers.arxiv_2508_18530.robinsonUnitA`, `Papers.arxiv_2508_18530.robinsonUnitB`,
  `Papers.arxiv_2508_18530.paramPolyhedralSet_robinsonUnit_eq`,
  `Papers.arxiv_2508_18530.robinsonFeasibleSol`,
  `Papers.arxiv_2508_18530.holdsSlaterAt_robinsonRaw`,
  `Papers.arxiv_2508_18530.holdsSlaterAt_robinsonUnit`,
  `Papers.arxiv_2508_18530.robinsonQpMinimizerSet_of_nonpos`,
  `Papers.arxiv_2508_18530.robinsonQpMinimizer_of_nonpos`,
  `Papers.arxiv_2508_18530.robinsonQpMinimizerSet_of_pos_le_sq_div_three`,
  `Papers.arxiv_2508_18530.robinsonQpMinimizer_of_pos_le_sq_div_three`,
  `Papers.arxiv_2508_18530.not_locallyLipschitzAt_robinsonQp`.
- **Global SOCP Lipschitz reformulation and non-compactness of the unboxed feasible set**:
  `Papers.arxiv_2508_18530.holdsAssumptionAb_robinsonUnit`,
  `Papers.arxiv_2508_18530.isBoundedLipschitzFeasible_robinsonFeasibleSol`,
  `Papers.arxiv_2508_18530.robinson_socp_lipschitz_reformulation`,
  `Papers.arxiv_2508_18530.not_isCompact_robinsonPolyhedralSet`.
- **12-constraint box-extended system ($\|u\|_\infty \le 5$)**:
  `Papers.arxiv_2508_18530.robinsonBoxUnitA`, `Papers.arxiv_2508_18530.robinsonBoxUnitB`,
  `Papers.arxiv_2508_18530.paramPolyhedralSet_robinsonBoxUnit_eq`,
  `Papers.arxiv_2508_18530.isCompact_robinsonBoxPolyhedralSet`,
  `Papers.arxiv_2508_18530.holdsSlaterAt_robinsonBox`,
  `Papers.arxiv_2508_18530.holdsAssumptionAb_robinsonBox`,
  `Papers.arxiv_2508_18530.contDiff_robinsonBoxUnitA`,
  `Papers.arxiv_2508_18530.contDiff_robinsonBoxUnitB`,
  `Papers.arxiv_2508_18530.abs_qpMinimizer_robinsonRaw_le_four`,
  `Papers.arxiv_2508_18530.not_isActiveConstraintAt_robinsonBox_of_four_le`,
  `Papers.arxiv_2508_18530.qpMinimizer_robinsonBox_eq_robinsonRaw`.

## Main declarations

- `Papers.arxiv_2508_18530.robinsonDomain`, `Papers.arxiv_2508_18530.robinsonDomain_def`,
  `Papers.arxiv_2508_18530.mem_robinsonDomain`,
  `Papers.arxiv_2508_18530.robinsonDes`, `Papers.arxiv_2508_18530.robinsonDes_def`,
  `Papers.arxiv_2508_18530.robinsonDes_apply`,
  `Papers.arxiv_2508_18530.mem_qpMinimizerSet_zero_iff_half_norm_sq`,
  `Papers.arxiv_2508_18530.robinsonRawA`, `Papers.arxiv_2508_18530.robinsonRawA_def`,
  `Papers.arxiv_2508_18530.robinsonRawB`, `Papers.arxiv_2508_18530.robinsonRawB_def`,
  `Papers.arxiv_2508_18530.robinsonUnitA`, `Papers.arxiv_2508_18530.robinsonUnitA_def`,
  `Papers.arxiv_2508_18530.robinsonUnitB`, `Papers.arxiv_2508_18530.robinsonUnitB_def`,
  `Papers.arxiv_2508_18530.paramPolyhedralSet_robinsonUnit_eq`,
  `Papers.arxiv_2508_18530.robinsonFeasibleSol`,
  `Papers.arxiv_2508_18530.robinsonFeasibleSol_def`,
  `Papers.arxiv_2508_18530.holdsSlaterAt_robinsonRaw`,
  `Papers.arxiv_2508_18530.holdsSlaterAt_robinsonUnit`,
  `Papers.arxiv_2508_18530.robinsonQpMinimizerSet_of_nonpos`,
  `Papers.arxiv_2508_18530.robinsonQpMinimizer_of_nonpos`,
  `Papers.arxiv_2508_18530.robinsonQpMinimizerSet_of_pos_le_sq_div_three`,
  `Papers.arxiv_2508_18530.robinsonQpMinimizer_of_pos_le_sq_div_three`,
  `Papers.arxiv_2508_18530.not_locallyLipschitzAt_robinsonQp`,
  `Papers.arxiv_2508_18530.holdsAssumptionAb_robinsonUnit`,
  `Papers.arxiv_2508_18530.isBoundedLipschitzFeasible_robinsonFeasibleSol`,
  `Papers.arxiv_2508_18530.robinson_socp_lipschitz_reformulation`,
  `Papers.arxiv_2508_18530.not_isCompact_robinsonPolyhedralSet`,
  `Papers.arxiv_2508_18530.robinsonBoxUnitA`, `Papers.arxiv_2508_18530.robinsonBoxUnitA_def`,
  `Papers.arxiv_2508_18530.robinsonBoxUnitB`, `Papers.arxiv_2508_18530.robinsonBoxUnitB_def`,
  `Papers.arxiv_2508_18530.paramPolyhedralSet_robinsonBoxUnit_eq`,
  `Papers.arxiv_2508_18530.isCompact_robinsonBoxPolyhedralSet`,
  `Papers.arxiv_2508_18530.holdsSlaterAt_robinsonBox`,
  `Papers.arxiv_2508_18530.holdsAssumptionAb_robinsonBox`,
  `Papers.arxiv_2508_18530.contDiff_robinsonBoxUnitA`,
  `Papers.arxiv_2508_18530.contDiff_robinsonBoxUnitB`,
  `Papers.arxiv_2508_18530.abs_qpMinimizer_robinsonRaw_le_four`,
  `Papers.arxiv_2508_18530.not_isActiveConstraintAt_robinsonBox_of_four_le`,
  `Papers.arxiv_2508_18530.qpMinimizer_robinsonBox_eq_robinsonRaw`.

## Source correspondence

All references below correspond to compiled text in `root.tex`
(`arXiv:2508.18530v1`):

- Section IV `\label{sec:application}` and Equations `\label{eq:robin_raw}`,
  `\label{eq:robinson_constraints}` (lines 858–889): `robinsonDomain`, `robinsonDomain_def`,
  `mem_robinsonDomain`, `robinsonDes`, `robinsonDes_def`, `robinsonDes_apply`,
  `mem_qpMinimizerSet_zero_iff_half_norm_sq`, `robinsonRawA`, `robinsonRawA_def`, `robinsonRawB`,
  `robinsonRawB_def`, `robinsonUnitA`, `robinsonUnitA_def`, `robinsonUnitB`, `robinsonUnitB_def`,
  `paramPolyhedralSet_robinsonUnit_eq`, `robinsonFeasibleSol`, `robinsonFeasibleSol_def`,
  `holdsSlaterAt_robinsonRaw`, `holdsSlaterAt_robinsonUnit`, `robinsonQpMinimizerSet_of_nonpos`,
  `robinsonQpMinimizer_of_nonpos`, `robinsonQpMinimizerSet_of_pos_le_sq_div_three`,
  `robinsonQpMinimizer_of_pos_le_sq_div_three`, `not_locallyLipschitzAt_robinsonQp`,
  `holdsAssumptionAb_robinsonUnit`, `isBoundedLipschitzFeasible_robinsonFeasibleSol`,
  `robinson_socp_lipschitz_reformulation`, `not_isCompact_robinsonPolyhedralSet`,
  `robinsonBoxUnitA`, `robinsonBoxUnitA_def`, `robinsonBoxUnitB`, `robinsonBoxUnitB_def`,
  `paramPolyhedralSet_robinsonBoxUnit_eq`, `isCompact_robinsonBoxPolyhedralSet`,
  `holdsSlaterAt_robinsonBox`, `holdsAssumptionAb_robinsonBox`, `contDiff_robinsonBoxUnitA`,
  `contDiff_robinsonBoxUnitB`, `abs_qpMinimizer_robinsonRaw_le_four`,
  `not_isActiveConstraintAt_robinsonBox_of_four_le`, `qpMinimizer_robinsonBox_eq_robinsonRaw`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_18530

open Set
open scoped NNReal Topology

section Helpers

private abbrev vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
private abbrev vec4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![a, b, c, d]

private lemma norm_vec2 (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [sq_abs]

private lemma inner_vec4 (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    inner ℝ (vec4 a₁ b₁ c₁ d₁) (vec4 a₂ b₂ c₂ d₂) =
      a₁ * a₂ + b₁ * b₂ + c₁ * c₂ + d₁ * d₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [mul_comm, add_assoc]

private lemma norm_vec4 (a b c d : ℝ) :
    ‖vec4 a b c d‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]; simp [sq_abs, add_assoc]

private lemma norm_vec4_coord2 {c : ℝ} (hc : 0 ≤ c) : ‖vec4 0 0 c 0‖ = c := by
  rw [norm_vec4]
  have h : (0 : ℝ) ^ 2 + 0 ^ 2 + c ^ 2 + 0 ^ 2 = c ^ 2 := by ring
  rw [h, Real.sqrt_sq hc]

private lemma norm_inv_sqrt_smul_eq_one {d : ℕ} {s : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hs : 0 < s) (hv : ‖v‖ = Real.sqrt s) : ‖(Real.sqrt s)⁻¹ • v‖ = 1 := by
  have hpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hv, inv_mul_cancel₀ hpos.ne']

private lemma abs_coord_le_norm {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |u j| ≤ ‖u‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u j

private lemma norm_le_sum_abs {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ≤ ∑ j : Fin d, |u j| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  calc
    ∑ j : Fin d, ‖u j‖ ^ 2 = ∑ j : Fin d, |u j| ^ 2 := by simp [Real.norm_eq_abs]
    _ ≤ (∑ j : Fin d, |u j|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma paramPolyhedralSet_eq_of_pos_smul {n m p : ℕ}
    {a a' : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b b' : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ∀ i x, 0 < c i x) (ha : ∀ i x, a' i x = c i x • a i x)
    (hb : ∀ i x, b' i x = c i x * b i x) (x : EuclideanSpace ℝ (Fin n)) :
    paramPolyhedralSet a' b' x = paramPolyhedralSet a b x := by
  ext u; simp only [mem_paramPolyhedralSet, ha, hb, real_inner_smul_left]
  exact forall_congr' fun i ↦ mul_le_mul_iff_of_pos_left (hc i x)

private lemma socp_reformulation_of_unit_eq {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {aUnit aRaw : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {bUnit bRaw : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (heq : ∀ x, paramPolyhedralSet aUnit bUnit x = paramPolyhedralSet aRaw bRaw x)
    (hAb : HoldsAssumptionAb 𝒳 aUnit bUnit π_des)
    (hFeas : IsBoundedLipschitzFeasible 𝒳 aUnit bUnit π_f) :
    (∀ x ∈ 𝒳, qpMinimizerSet (socpFeasibleSet aUnit bUnit π_f x) (π_des x) =
        {socpClosedForm aUnit bUnit π_des π_f x}) ∧
      (∀ x ∈ 𝒳, socpClosedForm aUnit bUnit π_des π_f x ∈ paramPolyhedralSet aRaw bRaw x) ∧
      IsLipschitzMapOn 𝒳 (socpClosedForm aUnit bUnit π_des π_f) ∧
      SolvesLipschitzReformulation 𝒳 aUnit bUnit π_des (socpFeasibleSet aUnit bUnit π_f) ∧
      SolvesLipschitzReformulation 𝒳 aRaw bRaw π_des (socpFeasibleSet aUnit bUnit π_f) := by
  obtain ⟨hsing, hmem, hlip, hsol⟩ := socpClosedForm_unique_feasible_lipschitz hAb hFeas
  refine ⟨hsing, fun x hx ↦ heq x ▸ hmem x hx, hlip, hsol, ?_⟩
  rw [solvesLipschitzReformulation_def] at hsol ⊢
  exact ⟨fun x hx ↦ heq x ▸ hsol.1 x hx, hsol.2⟩

private lemma kkt_coord_polyhedralSet {m p : ℕ}
    {a : Fin p → EuclideanSpace ℝ (Fin m)} {b : Fin p → ℝ}
    {u_des u : EuclideanSpace ℝ (Fin m)} (μ : Fin p → ℝ)
    (hu_feas : ∀ i : Fin p, ∑ j : Fin m, a i j * u j ≤ b i)
    (hμ_nonneg : ∀ i : Fin p, 0 ≤ μ i)
    (h_compl : ∀ i : Fin p, μ i * (∑ j : Fin m, a i j * u j - b i) = 0)
    (h_stat : ∀ j : Fin m, u_des j - u j = ∑ i : Fin p, μ i * a i j) :
    qpMinimizerSet (polyhedralSet a b) u_des = {u} := by
  have hinner : ∀ i : Fin p, inner ℝ (a i) u = ∑ j : Fin m, a i j * u j := fun i ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  have hfeas : u ∈ polyhedralSet a b := mem_polyhedralSet.mpr fun i ↦ (hinner i).symm ▸ hu_feas i
  have hu_min : u ∈ qpMinimizerSet (polyhedralSet a b) u_des := by
    rw [mem_qpMinimizerSet_iff_inner_le (convex_polyhedralSet a b)]
    refine ⟨hfeas, fun w hw ↦ ?_⟩
    have hstat_vec : u_des - u = ∑ i : Fin p, μ i • a i := by ext j; simp [h_stat j]
    rw [hstat_vec, sum_inner]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right]
    have hw_i : inner ℝ (a i) w - b i ≤ 0 := sub_nonpos.mpr (mem_polyhedralSet.mp hw i)
    have hc_i : μ i * (inner ℝ (a i) u - b i) = 0 := hinner i ▸ h_compl i
    have hsplit :
        μ i * (inner ℝ (a i) w - inner ℝ (a i) u) =
          μ i * (inner ℝ (a i) w - b i) - μ i * (inner ℝ (a i) u - b i) := by ring
    rw [hsplit, hc_i, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hμ_nonneg i) hw_i
  have heq := eq_qpMinimizer_of_mem_qpMinimizerSet (isClosed_polyhedralSet a b)
    (convex_polyhedralSet a b) hu_min
  rw [qpMinimizerSet_eq_singleton ⟨u, hfeas⟩ (isClosed_polyhedralSet a b)
    (convex_polyhedralSet a b) u_des, heq]

private lemma qpMinimizer_eq_of_singleton {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_cl : IsClosed S) (hS_cvx : Convex ℝ S) {u_des u : EuclideanSpace ℝ (Fin m)}
    (h : qpMinimizerSet S u_des = {u}) : qpMinimizer S u_des = u :=
  (eq_qpMinimizer_of_mem_qpMinimizerSet hS_cl hS_cvx (h ▸ mem_singleton u)).symm

private lemma isLipschitzMapOn_congr {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {𝒳 : Set X} {f g : X → Y}
    (hg : IsLipschitzMapOn 𝒳 g) (hfg : ∀ x ∈ 𝒳, f x = g x) : IsLipschitzMapOn 𝒳 f := by
  rcases (isLipschitzMapOn_def 𝒳 g).mp hg with ⟨L, hL, h⟩
  exact (isLipschitzMapOn_def 𝒳 f).mpr
    ⟨L, hL, fun x₁ hx₁ x₂ hx₂ ↦ by rw [hfg x₁ hx₁, hfg x₂ hx₂]; exact h x₁ hx₁ x₂ hx₂⟩

private lemma isLipschitzMapOn_const {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (𝒳 : Set X) (c : Y) : IsLipschitzMapOn 𝒳 (fun _ ↦ c) :=
  (isLipschitzMapOn_def 𝒳 _).mpr ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩

private lemma isLipschitzMapOn_coord {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    IsLipschitzMapOn 𝒳 (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) := by
  refine (isLipschitzMapOn_def 𝒳 _).mpr ⟨1, zero_le_one, fun x₁ _ x₂ _ ↦ ?_⟩
  rw [one_mul, Real.norm_eq_abs]; exact abs_coord_le_norm (x₁ - x₂) i

private lemma isLipschitzMapOn_abs {X : Type*} [SeminormedAddCommGroup X] {𝒳 : Set X}
    {f : X → ℝ} (hf : IsLipschitzMapOn 𝒳 f) : IsLipschitzMapOn 𝒳 (fun x ↦ |f x|) := by
  rcases (isLipschitzMapOn_def 𝒳 f).mp hf with ⟨L, hL, h⟩
  refine (isLipschitzMapOn_def 𝒳 _).mpr ⟨L, hL, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [Real.norm_eq_abs]
  exact (abs_abs_sub_abs_le_abs_sub (f x₁) (f x₂)).trans
    (by simpa only [Real.norm_eq_abs] using h x₁ hx₁ x₂ hx₂)

private lemma isLipschitzMapOn_add_real {X : Type*} [SeminormedAddCommGroup X] {𝒳 : Set X}
    {f g : X → ℝ} (hf : IsLipschitzMapOn 𝒳 f) (hg : IsLipschitzMapOn 𝒳 g) :
    IsLipschitzMapOn 𝒳 (fun x ↦ f x + g x) := by
  rcases isLipschitzMapOn_iff_exists_lipschitzOnWith.mp hf with ⟨Kf, hKf⟩
  rcases isLipschitzMapOn_iff_exists_lipschitzOnWith.mp hg with ⟨Kg, hKg⟩
  exact isLipschitzMapOn_iff_exists_lipschitzOnWith.mpr ⟨Kf + Kg, hKf.add hKg⟩

private lemma isLipschitzMapOn_neg_real {X : Type*} [SeminormedAddCommGroup X] {𝒳 : Set X}
    {f : X → ℝ} (hf : IsLipschitzMapOn 𝒳 f) : IsLipschitzMapOn 𝒳 (fun x ↦ -f x) := by
  rcases (isLipschitzMapOn_def 𝒳 f).mp hf with ⟨L, hL, h⟩
  exact (isLipschitzMapOn_def 𝒳 _).mpr ⟨L, hL, fun x₁ hx₁ x₂ hx₂ ↦ by
    simpa only [neg_sub_neg, norm_sub_rev] using h x₂ hx₂ x₁ hx₁⟩

private lemma isLipschitzMapOn_mul_of_bdd {X : Type*} [SeminormedAddCommGroup X] {𝒳 : Set X}
    {f g : X → ℝ} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf_bdd : ∀ x ∈ 𝒳, |f x| ≤ M) (hg_bdd : ∀ x ∈ 𝒳, |g x| ≤ N)
    (hf : IsLipschitzMapOn 𝒳 f) (hg : IsLipschitzMapOn 𝒳 g) :
    IsLipschitzMapOn 𝒳 (fun x ↦ f x * g x) := by
  rcases (isLipschitzMapOn_def 𝒳 f).mp hf with ⟨Lf, hLf, hLf_bound⟩
  rcases (isLipschitzMapOn_def 𝒳 g).mp hg with ⟨Lg, hLg, hLg_bound⟩
  refine (isLipschitzMapOn_def 𝒳 _).mpr ⟨Lf * N + M * Lg, by positivity, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hsplit : f x₁ * g x₁ - f x₂ * g x₂ = (f x₁ - f x₂) * g x₁ + f x₂ * (g x₁ - g x₂) := by ring
  have hdf : |f x₁ - f x₂| ≤ Lf * ‖x₁ - x₂‖ := by
    simpa only [Real.norm_eq_abs] using hLf_bound x₁ hx₁ x₂ hx₂
  have hdg : |g x₁ - g x₂| ≤ Lg * ‖x₁ - x₂‖ := by
    simpa only [Real.norm_eq_abs] using hLg_bound x₁ hx₁ x₂ hx₂
  rw [Real.norm_eq_abs, hsplit]
  calc
    |(f x₁ - f x₂) * g x₁ + f x₂ * (g x₁ - g x₂)|
      ≤ |f x₁ - f x₂| * |g x₁| + |f x₂| * |g x₁ - g x₂| := by
          simpa only [abs_mul] using abs_add_le ((f x₁ - f x₂) * g x₁) (f x₂ * (g x₁ - g x₂))
    _ ≤ (Lf * ‖x₁ - x₂‖) * N + M * (Lg * ‖x₁ - x₂‖) :=
      add_le_add
        (mul_le_mul hdf (hg_bdd x₁ hx₁) (abs_nonneg _) (mul_nonneg hLf (norm_nonneg _)))
        (mul_le_mul (hf_bdd x₂ hx₂) hdg (abs_nonneg _) hM)
    _ = (Lf * N + M * Lg) * ‖x₁ - x₂‖ := by ring

private lemma abs_inv_sqrt_add_sq_le_one {c : ℝ} (hc : 1 ≤ c) (t : ℝ) :
    |(Real.sqrt (c + t ^ 2))⁻¹| ≤ 1 := by
  have h1 : 1 ≤ Real.sqrt (c + t ^ 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h1))]
  exact inv_le_one_of_one_le₀ h1

private lemma isLipschitzMapOn_inv_sqrt_add_sq {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    {c : ℝ} (hc : 1 ≤ c) (i : Fin n) :
    IsLipschitzMapOn 𝒳 (fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt (c + (x i) ^ 2))⁻¹) := by
  refine (isLipschitzMapOn_def 𝒳 _).mpr ⟨1, zero_le_one, fun x₁ _ x₂ _ ↦ ?_⟩
  set s₁ := Real.sqrt (c + (x₁ i) ^ 2)
  set s₂ := Real.sqrt (c + (x₂ i) ^ 2)
  have hs₁_ge : 1 ≤ s₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hs₂_ge : 1 ≤ s₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hs₁_pos : 0 < s₁ := zero_lt_one.trans_le hs₁_ge
  have hs₂_pos : 0 < s₂ := zero_lt_one.trans_le hs₂_ge
  have habs₁ : |x₁ i| ≤ s₁ := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have habs₂ : |x₂ i| ≤ s₂ := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hdiff_prod : (s₂ - s₁) * (s₁ + s₂) = (x₂ i - x₁ i) * (x₁ i + x₂ i) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ c + (x₁ i) ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ c + (x₂ i) ^ 2)]
  have hs_diff : |s₂ - s₁| ≤ |x₁ i - x₂ i| := by
    refine le_of_mul_le_mul_right ?_ (add_pos hs₁_pos hs₂_pos)
    calc
      |s₂ - s₁| * (s₁ + s₂) = |x₁ i - x₂ i| * |x₁ i + x₂ i| := by
        rw [← abs_of_pos (add_pos hs₁_pos hs₂_pos), ← abs_mul, hdiff_prod, abs_mul, abs_sub_comm]
      _ ≤ |x₁ i - x₂ i| * (s₁ + s₂) :=
        mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add habs₁ habs₂)) (abs_nonneg _)
  have hprod_ge : 1 ≤ s₁ * s₂ := one_le_mul_of_one_le_of_one_le hs₁_ge hs₂_ge
  rw [Real.norm_eq_abs, inv_sub_inv hs₁_pos.ne' hs₂_pos.ne', abs_div,
    abs_of_pos (mul_pos hs₁_pos hs₂_pos), one_mul]
  exact ((div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hprod_ge).trans
    ((div_one _).le.trans hs_diff)).trans (abs_coord_le_norm (x₁ - x₂) i)

private lemma isLipschitzMapOn_div_sqrt_add_sq {n : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {num : EuclideanSpace ℝ (Fin n) → ℝ} {c M : ℝ} (hc : 1 ≤ c) (hM : 0 ≤ M) (i₀ : Fin n)
    (hbdd : ∀ x ∈ 𝒳, |num x| ≤ M) (hnum : IsLipschitzMapOn 𝒳 num) :
    IsLipschitzMapOn 𝒳 (fun x ↦ num x * (Real.sqrt (c + (x i₀) ^ 2))⁻¹) :=
  isLipschitzMapOn_mul_of_bdd hM zero_le_one hbdd
    (fun x _ ↦ abs_inv_sqrt_add_sq_le_one hc (x i₀)) hnum
    (isLipschitzMapOn_inv_sqrt_add_sq 𝒳 hc i₀)

private lemma isLipschitzMapOn_piLp {n m : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ j : Fin m, IsLipschitzMapOn 𝒳 (fun x ↦ f x j)) : IsLipschitzMapOn 𝒳 f := by
  choose L hL hbound using fun j ↦ (isLipschitzMapOn_def 𝒳 (fun x ↦ f x j)).mp (hf j)
  refine (isLipschitzMapOn_def 𝒳 f).mpr
    ⟨∑ j : Fin m, L j, Finset.sum_nonneg fun j _ ↦ hL j, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  calc
    ‖f x₁ - f x₂‖ ≤ ∑ j : Fin m, |(f x₁ - f x₂) j| := norm_le_sum_abs (f x₁ - f x₂)
    _ = ∑ j : Fin m, |f x₁ j - f x₂ j| := rfl
    _ ≤ ∑ j : Fin m, L j * ‖x₁ - x₂‖ := Finset.sum_le_sum fun j _ ↦ by
      simpa only [Real.norm_eq_abs] using hbound j x₁ hx₁ x₂ hx₂
    _ = (∑ j : Fin m, L j) * ‖x₁ - x₂‖ := (Finset.sum_mul _ _ _).symm

private lemma contDiff_congr_univ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F}
    (hg : ContDiff ℝ 2 g) (hfg : ∀ x, f x = g x) : ContDiff ℝ 2 f := by
  rwa [show f = g from funext hfg]

private lemma not_isLocallyLipschitzAtWithin_zero_of_parabolic_step {m : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin 2))}
    (h𝒳 : ∀ x : EuclideanSpace ℝ (Fin 2), |x 0| ≤ 2 ∧ |x 1| ≤ 2 → x ∈ 𝒳)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖f (vec2 t (t ^ 2 / 3)) - f (vec2 t 0)‖ = t / 3) :
    ¬ IsLocallyLipschitzAtWithin 𝒳 f 0 := by
  rw [isLocallyLipschitzAtWithin_def]
  rintro ⟨B, hB, hLip⟩
  rcases Metric.mem_nhdsWithin_iff.mp hB with ⟨δ, hδ, hsub⟩
  rcases (isLipschitzMapOn_def B f).mp hLip with ⟨L, hL, hL_bound⟩
  let t : ℝ := min (min (δ / 3) 1) (1 / (2 * (L + 1)))
  have ht_pos : 0 < t := by positivity
  have ht_le_δ3 : t ≤ δ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have ht_le_L : t ≤ 1 / (2 * (L + 1)) := min_le_right _ _
  let x₁ : EuclideanSpace ℝ (Fin 2) := vec2 t (t ^ 2 / 3)
  let x₂ : EuclideanSpace ℝ (Fin 2) := vec2 t 0
  have hx₁_B : x₁ ∈ B := by
    refine hsub ⟨Metric.mem_ball.mpr ?_, h𝒳 x₁ ⟨?_, ?_⟩⟩
    · rw [dist_zero_right]
      calc
        ‖x₁‖ ≤ ∑ j : Fin 2, |x₁ j| := norm_le_sum_abs x₁
        _ = |t| + |t ^ 2 / 3| := by simp [Fin.sum_univ_two, x₁]
        _ = t + t ^ 2 / 3 := by rw [abs_of_pos ht_pos, abs_of_pos (by positivity)]
        _ ≤ 2 * (δ / 3) := by nlinarith
        _ < δ := by linarith
    · change |t| ≤ 2; rw [abs_of_pos ht_pos]; linarith
    · change |t ^ 2 / 3| ≤ 2; rw [abs_of_pos (by positivity)]; nlinarith
  have hx₂_B : x₂ ∈ B := by
    refine hsub ⟨Metric.mem_ball.mpr ?_, h𝒳 x₂ ⟨?_, by simp [x₂]⟩⟩
    · rw [dist_zero_right, norm_vec2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq ht_pos.le]
      linarith
    · change |t| ≤ 2; rw [abs_of_pos ht_pos]; linarith
  have hstep := hL_bound x₁ hx₁_B x₂ hx₂_B
  have hnorm_x : ‖x₁ - x₂‖ = t ^ 2 / 3 := by
    have hdiff : x₁ - x₂ = vec2 0 (t ^ 2 / 3) := by ext j; fin_cases j <;> simp [x₁, x₂]
    rw [hdiff, norm_vec2, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity)]
  rw [hf t ht_pos ht_le_one, hnorm_x] at hstep
  have h1 : 1 ≤ L * t := by nlinarith
  have hpos_L : 0 < 2 * (L + 1) := by positivity
  have h2 := mul_le_mul_of_nonneg_left ht_le_L hpos_L.le
  rw [mul_one_div_cancel hpos_L.ne'] at h2
  nlinarith

end Helpers

/-! ### Robinson's 4D Counterexample and Box-Extended 12-Constraint System -/

section Robinson

/-- Parameter box domain $\mathcal{X} = \{x \in \mathbb{R}^2 \mid \|x\|_\infty \le 2\}$. -/
@[expose] def robinsonDomain : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 2 ∧ |x 1| ≤ 2}

theorem robinsonDomain_def :
    robinsonDomain = {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 2 ∧ |x 1| ≤ 2} :=
  rfl

@[simp, grind =]
theorem mem_robinsonDomain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ robinsonDomain ↔ |x 0| ≤ 2 ∧ |x 1| ≤ 2 :=
  Iff.rfl

/-- Zero target $\pi_{\mathrm{des}}(x) = 0 \in \mathbb{R}^4$ for Robinson's counterexample. -/
@[expose] def robinsonDes (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) := 0

theorem robinsonDes_def (x : EuclideanSpace ℝ (Fin 2)) : robinsonDes x = 0 := rfl

@[simp, grind =]
theorem robinsonDes_apply (x : EuclideanSpace ℝ (Fin 2)) : robinsonDes x = 0 := rfl

/-- Minimizing $\frac{1}{2} \|u\|^2$ over $S \subseteq \mathbb{R}^m$ has the exact same minimizer
set as `qpMinimizerSet S 0`. -/
theorem mem_qpMinimizerSet_zero_iff_half_norm_sq {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ qpMinimizerSet S 0 ↔ u ∈ S ∧ ∀ w ∈ S, (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  rw [mem_qpMinimizerSet]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  rw [sub_zero, sub_zero]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Raw 4-constraint normal vectors of Robinson's counterexample in $\mathbb{R}^4$. -/
@[expose] def robinsonRawA (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  match i with
  | 0 => WithLp.toLp 2 ![0, 1, -1, 0]
  | 1 => WithLp.toLp 2 ![0, -1, -1, 0]
  | 2 => WithLp.toLp 2 ![1, 0, -1, 0]
  | 3 => WithLp.toLp 2 ![-1, 0, -1, -x 0]

theorem robinsonRawA_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    robinsonRawA i x =
      match i with
      | 0 => WithLp.toLp 2 ![0, 1, -1, 0]
      | 1 => WithLp.toLp 2 ![0, -1, -1, 0]
      | 2 => WithLp.toLp 2 ![1, 0, -1, 0]
      | 3 => WithLp.toLp 2 ![-1, 0, -1, -x 0] := rfl

/-- Raw 4-constraint right-hand sides $(-1, -1, -1, -1 - x_1)$ of Robinson's counterexample. -/
@[expose] def robinsonRawB (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match i with | 0 | 1 | 2 => -1 | 3 => -1 - x 1

theorem robinsonRawB_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    robinsonRawB i x = match i with | 0 | 1 | 2 => -1 | 3 => -1 - x 1 := rfl

/-- Unit-row normalized 4-constraint normal vectors of Robinson's counterexample. -/
@[expose] noncomputable def robinsonUnitA (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  match i with
  | 0 => (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![0, 1, -1, 0]
  | 1 => (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![0, -1, -1, 0]
  | 2 => (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, 0, -1, 0]
  | 3 => (Real.sqrt (2 + (x 0) ^ 2))⁻¹ • WithLp.toLp 2 ![-1, 0, -1, -x 0]

theorem robinsonUnitA_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    robinsonUnitA i x =
      match i with
      | 0 => (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![0, 1, -1, 0]
      | 1 => (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![0, -1, -1, 0]
      | 2 => (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, 0, -1, 0]
      | 3 => (Real.sqrt (2 + (x 0) ^ 2))⁻¹ • WithLp.toLp 2 ![-1, 0, -1, -x 0] := rfl

/-- Unit-row normalized 4-constraint right-hand sides of Robinson's counterexample. -/
@[expose] noncomputable def robinsonUnitB (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match i with | 0 | 1 | 2 => -1 / Real.sqrt 2 | 3 => (-1 - x 1) / Real.sqrt (2 + (x 0) ^ 2)

theorem robinsonUnitB_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    robinsonUnitB i x =
      match i with
      | 0 | 1 | 2 => -1 / Real.sqrt 2
      | 3 => (-1 - x 1) / Real.sqrt (2 + (x 0) ^ 2) :=
  rfl

/-- Unit-row normalization preserves the polyhedral feasible set $K(x)$ of Robinson's QP. -/
theorem paramPolyhedralSet_robinsonUnit_eq (x : EuclideanSpace ℝ (Fin 2)) :
    paramPolyhedralSet robinsonUnitA robinsonUnitB x =
      paramPolyhedralSet robinsonRawA robinsonRawB x :=
  paramPolyhedralSet_eq_of_pos_smul
    (c := fun (i : Fin 4) y ↦ match i with
      | 0 | 1 | 2 => (Real.sqrt 2)⁻¹ | 3 => (Real.sqrt (2 + (y 0) ^ 2))⁻¹)
    (fun i y ↦ by fin_cases i <;> dsimp <;> positivity)
    (fun i y ↦ by fin_cases i <;> simp [robinsonUnitA_def, robinsonRawA_def])
    (fun i y ↦ by fin_cases i <;> simp [robinsonUnitB_def, robinsonRawB_def, div_eq_inv_mul]) x

/-- Strictly feasible Lipschitz selection $\pi_{\mathrm{f}}(x) = (0, 0, 2 + |x_1|, 0)^\top$. -/
@[expose] def robinsonFeasibleSol (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, 0, 2 + |x 1|, 0]

theorem robinsonFeasibleSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    robinsonFeasibleSol x = WithLp.toLp 2 ![0, 0, 2 + |x 1|, 0] := rfl

private lemma strict_feasible_robinsonRaw_ray (x : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 2 + |x 1| ≤ R) (i : Fin 4) :
    inner ℝ (robinsonRawA i x) (vec4 0 0 R 0) < robinsonRawB i x := by
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_
  · change inner ℝ (vec4 0 1 (-1) 0) (vec4 0 0 R 0) < -1
    rw [inner_vec4]; linarith [abs_nonneg (x 1)]
  · change inner ℝ (vec4 0 (-1) (-1) 0) (vec4 0 0 R 0) < -1
    rw [inner_vec4]; linarith [abs_nonneg (x 1)]
  · change inner ℝ (vec4 1 0 (-1) 0) (vec4 0 0 R 0) < -1
    rw [inner_vec4]; linarith [abs_nonneg (x 1)]
  · change inner ℝ (vec4 (-1) 0 (-1) (-x 0)) (vec4 0 0 R 0) < -1 - x 1
    rw [inner_vec4]; linarith [le_abs_self (x 1)]

private lemma strict_feasible_robinsonRaw (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    inner ℝ (robinsonRawA i x) (robinsonFeasibleSol x) < robinsonRawB i x :=
  strict_feasible_robinsonRaw_ray x le_rfl i

private lemma strict_feasible_robinsonUnit (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    inner ℝ (robinsonUnitA i x) (robinsonFeasibleSol x) < robinsonUnitB i x := by
  have hraw := strict_feasible_robinsonRaw x i
  fin_cases i <;>
    (dsimp [robinsonUnitA_def, robinsonUnitB_def, robinsonRawA_def, robinsonRawB_def] at hraw ⊢;
      rw [real_inner_smul_left, div_eq_inv_mul]; exact mul_lt_mul_of_pos_left hraw (by positivity))

/-- Slater's condition holds for the raw constraints of Robinson's counterexample at all $x$. -/
theorem holdsSlaterAt_robinsonRaw (x : EuclideanSpace ℝ (Fin 2)) :
    HoldsSlaterAt (fun i ↦ robinsonRawA i x) (fun i ↦ robinsonRawB i x) :=
  (holdsSlaterAt_def _ _).mpr ⟨robinsonFeasibleSol x, strict_feasible_robinsonRaw x⟩

/-- Slater's condition holds for the unit-row normalized constraints of Robinson's QP at all $x$. -/
theorem holdsSlaterAt_robinsonUnit (x : EuclideanSpace ℝ (Fin 2)) :
    HoldsSlaterAt (fun i ↦ robinsonUnitA i x) (fun i ↦ robinsonUnitB i x) :=
  (holdsSlaterAt_def _ _).mpr ⟨robinsonFeasibleSol x, strict_feasible_robinsonUnit x⟩

/-- When $x_1 \le 0$, the unique QP minimizer of Robinson's counterexample is $(0, 0, 1, 0)^\top$.
-/
theorem robinsonQpMinimizerSet_of_nonpos {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 ≤ 0) :
    qpMinimizerSet (paramPolyhedralSet robinsonRawA robinsonRawB x) 0 =
      {WithLp.toLp 2 ![0, 0, 1, 0]} := by
  rw [paramPolyhedralSet_def]
  refine kkt_coord_polyhedralSet
    (fun (i : Fin 4) ↦ match i with | 0 | 1 => 1 / 2 | 2 | 3 => 0) ?_ ?_ ?_ ?_
  · exact forall_fin4 (by simp [Fin.sum_univ_four, robinsonRawA_def, robinsonRawB_def])
      (by simp [Fin.sum_univ_four, robinsonRawA_def, robinsonRawB_def])
      (by simp [Fin.sum_univ_four, robinsonRawA_def, robinsonRawB_def])
      (by simp [Fin.sum_univ_four, robinsonRawA_def, robinsonRawB_def]; linarith)
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> simp [Fin.sum_univ_four, robinsonRawA_def, robinsonRawB_def]
  · exact forall_fin4 (by simp [Fin.sum_univ_four, robinsonRawA_def])
      (by simp [Fin.sum_univ_four, robinsonRawA_def])
      (by simp [Fin.sum_univ_four, robinsonRawA_def]; norm_num)
      (by simp [Fin.sum_univ_four, robinsonRawA_def])

/-- When $x_1 \le 0$, `qpMinimizer` on Robinson's raw feasible set equals $(0, 0, 1, 0)^\top$. -/
theorem robinsonQpMinimizer_of_nonpos {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 ≤ 0) :
    qpMinimizer (paramPolyhedralSet robinsonRawA robinsonRawB x) 0 =
      WithLp.toLp 2 ![0, 0, 1, 0] :=
  qpMinimizer_eq_of_singleton (isClosed_paramPolyhedralSet robinsonRawA robinsonRawB x)
    (convex_paramPolyhedralSet robinsonRawA robinsonRawB x)
    (robinsonQpMinimizerSet_of_nonpos hx1)

/-- When $0 < x_0$ and $0 < x_1 \le \frac{1}{3} x_0^2$, the unique QP minimizer of Robinson's
counterexample is $(0, 0, 1, x_1 / x_0)^\top$. -/
theorem robinsonQpMinimizerSet_of_pos_le_sq_div_three {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hx1_pos : 0 < x 1) (hx1_le : x 1 ≤ (x 0) ^ 2 / 3) :
    qpMinimizerSet (paramPolyhedralSet robinsonRawA robinsonRawB x) 0 =
      {WithLp.toLp 2 ![0, 0, 1, x 1 / x 0]} := by
  rw [paramPolyhedralSet_def]
  have hx0_ne : x 0 ≠ 0 := hx0.ne'
  have hsq_pos : 0 < (x 0) ^ 2 := sq_pos_of_pos hx0
  refine kkt_coord_polyhedralSet
    (fun (i : Fin 4) ↦ match i with
      | 0 | 1 => ((x 0) ^ 2 - 2 * x 1) / (2 * (x 0) ^ 2)
      | 2 | 3 => x 1 / (x 0) ^ 2) ?_ ?_ ?_ ?_
  · refine forall_fin4 (by simp [Fin.sum_univ_four, robinsonRawA_def, robinsonRawB_def])
      (by simp [Fin.sum_univ_four, robinsonRawA_def, robinsonRawB_def])
      (by simp [Fin.sum_univ_four, robinsonRawA_def, robinsonRawB_def]) ?_
    rw [Fin.sum_univ_four]; dsimp [robinsonRawA_def, robinsonRawB_def]
    have hact : (-1 : ℝ) * 0 + 0 * 0 + -1 * 1 + -x 0 * (x 1 / x 0) = -1 - x 1 := by
      field_simp [hx0_ne]; ring
    exact hact.le
  · exact forall_fin4 (div_nonneg (by linarith) (by positivity))
      (div_nonneg (by linarith) (by positivity))
      (div_nonneg hx1_pos.le hsq_pos.le) (div_nonneg hx1_pos.le hsq_pos.le)
  · refine forall_fin4 (by simp [Fin.sum_univ_four, robinsonRawA_def, robinsonRawB_def])
      (by simp [Fin.sum_univ_four, robinsonRawA_def, robinsonRawB_def])
      (by simp [Fin.sum_univ_four, robinsonRawA_def, robinsonRawB_def]) ?_
    rw [Fin.sum_univ_four]; dsimp [robinsonRawA_def, robinsonRawB_def]; field_simp [hx0_ne]; ring
  · refine forall_fin4 (by simp [Fin.sum_univ_four, robinsonRawA_def])
      (by simp [Fin.sum_univ_four, robinsonRawA_def]) ?_ ?_
    · rw [Fin.sum_univ_four, PiLp.zero_apply]; dsimp [robinsonRawA_def]; field_simp [hx0_ne]; ring
    · rw [Fin.sum_univ_four, PiLp.zero_apply]; dsimp [robinsonRawA_def]; field_simp [hx0_ne]; ring

/-- When $0 < x_0$ and $0 < x_1 \le \frac{1}{3} x_0^2$, `qpMinimizer` on Robinson's raw feasible
set equals $(0, 0, 1, x_1 / x_0)^\top$. -/
theorem robinsonQpMinimizer_of_pos_le_sq_div_three {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hx1_pos : 0 < x 1) (hx1_le : x 1 ≤ (x 0) ^ 2 / 3) :
    qpMinimizer (paramPolyhedralSet robinsonRawA robinsonRawB x) 0 =
      WithLp.toLp 2 ![0, 0, 1, x 1 / x 0] :=
  qpMinimizer_eq_of_singleton (isClosed_paramPolyhedralSet robinsonRawA robinsonRawB x)
    (convex_paramPolyhedralSet robinsonRawA robinsonRawB x)
    (robinsonQpMinimizerSet_of_pos_le_sq_div_three hx0 hx1_pos hx1_le)

/-- Robinson's 4D parametric QP solution map fails to be locally Lipschitz at $0$ within
`robinsonDomain`. -/
theorem not_locallyLipschitzAt_robinsonQp :
    ¬ IsLocallyLipschitzAtWithin robinsonDomain
      (fun x ↦ qpMinimizer (paramPolyhedralSet robinsonRawA robinsonRawB x) 0) 0 := by
  refine not_isLocallyLipschitzAtWithin_zero_of_parabolic_step (fun _ h ↦ h) fun t ht_pos _ ↦ ?_
  have h1 : qpMinimizer (paramPolyhedralSet robinsonRawA robinsonRawB (vec2 t (t ^ 2 / 3))) 0 =
      vec4 0 0 1 (t / 3) := by
    rw [robinsonQpMinimizer_of_pos_le_sq_div_three ht_pos
      (by change 0 < t ^ 2 / 3; positivity) le_rfl]
    ext j; revert j; refine forall_fin4 rfl rfl rfl ?_
    change (t ^ 2 / 3) / t = t / 3; field_simp [ht_pos.ne']
  have h2 : qpMinimizer (paramPolyhedralSet robinsonRawA robinsonRawB (vec2 t 0)) 0 =
      vec4 0 0 1 0 := robinsonQpMinimizer_of_nonpos le_rfl
  have hdiff : vec4 0 0 1 (t / 3) - vec4 0 0 1 0 = vec4 0 0 0 (t / 3) := by
    ext j; fin_cases j <;> simp
  rw [h1, h2, hdiff, norm_vec4]
  have hsq : (0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + (t / 3) ^ 2 = (t / 3) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- `(robinsonUnitA, robinsonUnitB, robinsonDes)` satisfies `HoldsAssumptionAb` on
`robinsonDomain`. -/
theorem holdsAssumptionAb_robinsonUnit :
    HoldsAssumptionAb robinsonDomain robinsonUnitA robinsonUnitB robinsonDes := by
  rw [holdsAssumptionAb_def]
  have hx0_lip := isLipschitzMapOn_coord robinsonDomain (0 : Fin 2)
  have hx1_lip := isLipschitzMapOn_coord robinsonDomain (1 : Fin 2)
  have hc2 : (1 : ℝ) ≤ 2 := by norm_num
  have hu2 : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 + 0 ^ 2 = 2 →
      ‖(Real.sqrt 2)⁻¹ • vec4 a b c 0‖ = 1 := fun a b c h ↦
    norm_inv_sqrt_smul_eq_one two_pos (by rw [norm_vec4, h])
  refine ⟨fun x _ ↦ forall_fin4 (hu2 0 1 (-1) (by norm_num))
      (hu2 0 (-1) (-1) (by norm_num)) (hu2 1 0 (-1) (by norm_num))
      (norm_inv_sqrt_smul_eq_one (by positivity) (by rw [norm_vec4]; congr 1; ring)),
    forall_fin4 (isLipschitzMapOn_const _ _) (isLipschitzMapOn_const _ _)
      (isLipschitzMapOn_const _ _) ?_, ?_, isLipschitzMapOn_const robinsonDomain 0⟩
  · refine isLipschitzMapOn_piLp (forall_fin4 ?_ ?_ ?_ ?_)
    · exact isLipschitzMapOn_congr
        (isLipschitzMapOn_div_sqrt_add_sq hc2 zero_le_one 0 (fun _ _ ↦ by norm_num)
          (isLipschitzMapOn_const robinsonDomain (-1)))
        (fun x _ ↦ by simp [robinsonUnitA_def])
    · exact isLipschitzMapOn_congr (isLipschitzMapOn_const robinsonDomain 0)
        (fun x _ ↦ by simp [robinsonUnitA_def])
    · exact isLipschitzMapOn_congr
        (isLipschitzMapOn_div_sqrt_add_sq hc2 zero_le_one 0 (fun _ _ ↦ by norm_num)
          (isLipschitzMapOn_const robinsonDomain (-1)))
        (fun x _ ↦ by simp [robinsonUnitA_def])
    · exact isLipschitzMapOn_congr
        (isLipschitzMapOn_div_sqrt_add_sq hc2 (by norm_num : (0 : ℝ) ≤ 2) 0
          (fun x hx ↦ by rw [abs_neg]; exact (mem_robinsonDomain.mp hx).1)
          (isLipschitzMapOn_neg_real hx0_lip))
        (fun x _ ↦ by simp [robinsonUnitA_def, mul_comm])
  · refine forall_fin4 (isLipschitzMapOn_const _ _) (isLipschitzMapOn_const _ _)
      (isLipschitzMapOn_const _ _) ?_
    exact isLipschitzMapOn_congr
        (isLipschitzMapOn_div_sqrt_add_sq hc2 (by norm_num : (0 : ℝ) ≤ 3) 0
          (fun x hx ↦ by
            have hx1 := abs_le.mp (mem_robinsonDomain.mp hx).2
            rw [abs_le]; exact ⟨by linarith, by linarith⟩)
          (isLipschitzMapOn_add_real (isLipschitzMapOn_const robinsonDomain (-1))
            (isLipschitzMapOn_neg_real hx1_lip)))
        (fun x _ ↦ by simp [robinsonUnitB_def, sub_eq_add_neg, div_eq_mul_inv])

/-- `robinsonFeasibleSol` satisfies `IsBoundedLipschitzFeasible` on `robinsonDomain`. -/
theorem isBoundedLipschitzFeasible_robinsonFeasibleSol :
    IsBoundedLipschitzFeasible robinsonDomain robinsonUnitA robinsonUnitB robinsonFeasibleSol := by
  rw [isBoundedLipschitzFeasible_def]
  refine ⟨fun x _ ↦ ?_, isLipschitzMapOn_piLp (forall_fin4 ?_ ?_ ?_ ?_), 4, by norm_num, ?_⟩
  · rw [paramPolyhedralSet_robinsonUnit_eq, mem_paramPolyhedralSet]
    exact fun i ↦ (strict_feasible_robinsonRaw x i).le
  · exact isLipschitzMapOn_congr (isLipschitzMapOn_const robinsonDomain 0)
      (fun x _ ↦ by simp [robinsonFeasibleSol_def])
  · exact isLipschitzMapOn_congr (isLipschitzMapOn_const robinsonDomain 0)
      (fun x _ ↦ by simp [robinsonFeasibleSol_def])
  · exact isLipschitzMapOn_congr
      (isLipschitzMapOn_add_real (isLipschitzMapOn_const robinsonDomain 2)
        (isLipschitzMapOn_abs (isLipschitzMapOn_coord robinsonDomain 1)))
      (fun x _ ↦ by simp [robinsonFeasibleSol_def])
  · exact isLipschitzMapOn_congr (isLipschitzMapOn_const robinsonDomain 0)
      (fun x _ ↦ by simp [robinsonFeasibleSol_def])
  · intro x hx
    change ‖vec4 0 0 (2 + |x 1|) 0‖ ≤ 4
    rw [norm_vec4_coord2 (by positivity)]; linarith [(mem_robinsonDomain.mp hx).2]

/-- Global SOCP Lipschitz reformulation for Robinson's 4D counterexample via
`robinsonFeasibleSol`. -/
theorem robinson_socp_lipschitz_reformulation :
    (∀ x ∈ robinsonDomain,
      qpMinimizerSet (socpFeasibleSet robinsonUnitA robinsonUnitB robinsonFeasibleSol x)
          (robinsonDes x) =
        {socpClosedForm robinsonUnitA robinsonUnitB robinsonDes robinsonFeasibleSol x}) ∧
      (∀ x ∈ robinsonDomain,
        socpClosedForm robinsonUnitA robinsonUnitB robinsonDes robinsonFeasibleSol x ∈
          paramPolyhedralSet robinsonRawA robinsonRawB x) ∧
      IsLipschitzMapOn robinsonDomain
        (socpClosedForm robinsonUnitA robinsonUnitB robinsonDes robinsonFeasibleSol) ∧
      SolvesLipschitzReformulation robinsonDomain robinsonUnitA robinsonUnitB robinsonDes
        (socpFeasibleSet robinsonUnitA robinsonUnitB robinsonFeasibleSol) ∧
      SolvesLipschitzReformulation robinsonDomain robinsonRawA robinsonRawB robinsonDes
        (socpFeasibleSet robinsonUnitA robinsonUnitB robinsonFeasibleSol) :=
  socp_reformulation_of_unit_eq paramPolyhedralSet_robinsonUnit_eq holdsAssumptionAb_robinsonUnit
    isBoundedLipschitzFeasible_robinsonFeasibleSol

/-- For every $x \in \mathbb{R}^2$, Robinson's unboxed feasible set $K(x)$ is not compact. -/
theorem not_isCompact_robinsonPolyhedralSet (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsCompact (paramPolyhedralSet robinsonRawA robinsonRawB x) := by
  intro hcomp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  let R : ℝ := max (C + 1) (2 + |x 1|)
  have hR_ge_feas : 2 + |x 1| ≤ R := le_max_right _ _
  have hR_gt_C : C < R := lt_of_lt_of_le (by linarith) (le_max_left (C + 1) (2 + |x 1|))
  have hR_nonneg : 0 ≤ R := (by positivity : 0 ≤ 2 + |x 1|).trans hR_ge_feas
  have hu_mem : vec4 0 0 R 0 ∈ paramPolyhedralSet robinsonRawA robinsonRawB x :=
    mem_paramPolyhedralSet.mpr fun i ↦ (strict_feasible_robinsonRaw_ray x hR_ge_feas i).le
  have hnorm_le := hC (vec4 0 0 R 0) hu_mem
  rw [norm_vec4_coord2 hR_nonneg] at hnorm_le; linarith

/-- Box-extended 12-constraint unit-row normal vectors for Robinson's counterexample. -/
@[expose] noncomputable def robinsonBoxUnitA (i : Fin 12) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  if h4 : i.1 < 4 then robinsonUnitA ⟨i.1, h4⟩ x
  else if h8 : i.1 < 8 then EuclideanSpace.single ⟨i.1 - 4, by omega⟩ (1 : ℝ)
  else EuclideanSpace.single ⟨i.1 - 8, by omega⟩ (-1 : ℝ)

theorem robinsonBoxUnitA_def (i : Fin 12) (x : EuclideanSpace ℝ (Fin 2)) :
    robinsonBoxUnitA i x =
      if h4 : i.1 < 4 then robinsonUnitA ⟨i.1, h4⟩ x
      else if h8 : i.1 < 8 then EuclideanSpace.single ⟨i.1 - 4, by omega⟩ (1 : ℝ)
      else EuclideanSpace.single ⟨i.1 - 8, by omega⟩ (-1 : ℝ) := rfl

/-- Box-extended 12-constraint right-hand sides for Robinson's counterexample ($u_{\max} = 5$). -/
@[expose] noncomputable def robinsonBoxUnitB (i : Fin 12) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if h4 : i.1 < 4 then robinsonUnitB ⟨i.1, h4⟩ x else 5

theorem robinsonBoxUnitB_def (i : Fin 12) (x : EuclideanSpace ℝ (Fin 2)) :
    robinsonBoxUnitB i x = if h4 : i.1 < 4 then robinsonUnitB ⟨i.1, h4⟩ x else 5 := rfl

/-- The polyhedral feasible set of `(robinsonBoxUnitA, robinsonBoxUnitB)` equals Robinson's raw
feasible set intersected with $\{u \in \mathbb{R}^4 \mid \forall j,\, |u_j| \le 5\}$. -/
theorem paramPolyhedralSet_robinsonBoxUnit_eq (x : EuclideanSpace ℝ (Fin 2)) :
    paramPolyhedralSet robinsonBoxUnitA robinsonBoxUnitB x =
      paramPolyhedralSet robinsonRawA robinsonRawB x ∩
        {u : EuclideanSpace ℝ (Fin 4) | ∀ j : Fin 4, |u j| ≤ 5} := by
  rw [← paramPolyhedralSet_robinsonUnit_eq x]
  ext u
  simp only [mem_inter_iff, mem_paramPolyhedralSet, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, fun j ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · simpa only [robinsonBoxUnitA_def, robinsonBoxUnitB_def, k.2, ↓reduceDIte] using
        h ⟨k.1, by omega⟩
    · have hjneg := h ⟨j.1 + 8, by omega⟩
      have h4 : ¬ j.1 + 8 < 4 := by omega
      have h8 : ¬ j.1 + 8 < 8 := by omega
      simp only [robinsonBoxUnitA_def, robinsonBoxUnitB_def, h4, h8, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta, EuclideanSpace.inner_single_left, RCLike.conj_to_real] at hjneg
      linarith
    · have hjpos := h ⟨j.1 + 4, by omega⟩
      have h4 : ¬ j.1 + 4 < 4 := by omega
      have h8 : j.1 + 4 < 8 := by omega
      simp only [robinsonBoxUnitA_def, robinsonBoxUnitB_def, h4, h8, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta, EuclideanSpace.inner_single_left, RCLike.conj_to_real] at hjpos
      linarith
  · rintro ⟨hrob, hbox⟩ i
    rw [robinsonBoxUnitA_def, robinsonBoxUnitB_def]
    split_ifs with h4 h8
    · exact hrob ⟨i.1, h4⟩
    · rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
      exact (le_abs_self _).trans (hbox ⟨i.1 - 4, by omega⟩)
    · rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, neg_one_mul]
      exact (neg_le_abs _).trans (hbox ⟨i.1 - 8, by omega⟩)

/-- For every $x \in \mathbb{R}^2$, the box-extended feasible set is compact in $\mathbb{R}^4$. -/
theorem isCompact_robinsonBoxPolyhedralSet (x : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (paramPolyhedralSet robinsonBoxUnitA robinsonBoxUnitB x) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_paramPolyhedralSet robinsonBoxUnitA robinsonBoxUnitB x)
    (isBounded_iff_forall_norm_le.mpr ⟨20, fun u hu ↦ ?_⟩)
  rw [paramPolyhedralSet_robinsonBoxUnit_eq] at hu
  calc
    ‖u‖ ≤ ∑ j : Fin 4, |u j| := norm_le_sum_abs u
    _ ≤ ∑ _ : Fin 4, (5 : ℝ) := Finset.sum_le_sum fun j _ ↦ hu.2 j
    _ = 20 := by norm_num

private lemma abs_robinsonFeasibleSol_lt_five {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ robinsonDomain) (j : Fin 4) : |robinsonFeasibleSol x j| < 5 := by
  have hx1 : |x 1| ≤ 2 := (mem_robinsonDomain.mp hx).2
  fin_cases j
  · simp [robinsonFeasibleSol_def]
  · simp [robinsonFeasibleSol_def]
  · change abs (2 + |x 1|) < 5; rw [abs_of_pos (by positivity)]; linarith
  · simp [robinsonFeasibleSol_def]

/-- On `robinsonDomain`, Slater's condition holds for the 12-constraint box-extended system. -/
theorem holdsSlaterAt_robinsonBox {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ robinsonDomain) :
    HoldsSlaterAt (fun i ↦ robinsonBoxUnitA i x) (fun i ↦ robinsonBoxUnitB i x) := by
  rw [holdsSlaterAt_def]
  refine ⟨robinsonFeasibleSol x, fun i ↦ ?_⟩
  rw [robinsonBoxUnitA_def, robinsonBoxUnitB_def]
  split_ifs with h4 h8
  · exact strict_feasible_robinsonUnit x ⟨i.1, h4⟩
  · rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
    exact (le_abs_self _).trans_lt (abs_robinsonFeasibleSol_lt_five hx ⟨i.1 - 4, by omega⟩)
  · rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, neg_one_mul]
    exact (neg_le_abs _).trans_lt (abs_robinsonFeasibleSol_lt_five hx ⟨i.1 - 8, by omega⟩)

/-- The 12-constraint box-extended system satisfies `HoldsAssumptionAb` on `robinsonDomain`. -/
theorem holdsAssumptionAb_robinsonBox :
    HoldsAssumptionAb robinsonDomain robinsonBoxUnitA robinsonBoxUnitB robinsonDes := by
  rw [holdsAssumptionAb_def]
  have hUnit := holdsAssumptionAb_robinsonUnit
  refine ⟨?_, ?_, ?_, hUnit.lipschitz_des⟩
  · intro x hx i
    rw [robinsonBoxUnitA_def]
    split_ifs with h4 h8
    · exact hUnit.norm_eq_one hx ⟨i.1, h4⟩
    · exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)).1 ⟨i.1 - 4, by omega⟩
    · have hneg :
          EuclideanSpace.single (⟨i.1 - 8, by omega⟩ : Fin 4) (-1 : ℝ) =
            -EuclideanSpace.single (⟨i.1 - 8, by omega⟩ : Fin 4) (1 : ℝ) := by
        ext j; simp only [PiLp.neg_apply, PiLp.single_apply]; split_ifs <;> norm_num
      rw [hneg, norm_neg]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)).1 ⟨i.1 - 8, by omega⟩
  · intro i
    by_cases h4 : i.1 < 4
    · exact isLipschitzMapOn_congr (hUnit.lipschitz_a ⟨i.1, h4⟩)
        (fun x _ ↦ by simp [robinsonBoxUnitA_def, h4])
    · by_cases h8 : i.1 < 8
      · exact isLipschitzMapOn_congr
          (isLipschitzMapOn_const robinsonDomain
            (EuclideanSpace.single (⟨i.1 - 4, by omega⟩ : Fin 4) (1 : ℝ)))
          (fun x _ ↦ by simp [robinsonBoxUnitA_def, h4, h8])
      · exact isLipschitzMapOn_congr
          (isLipschitzMapOn_const robinsonDomain
            (EuclideanSpace.single (⟨i.1 - 8, by omega⟩ : Fin 4) (-1 : ℝ)))
          (fun x _ ↦ by simp [robinsonBoxUnitA_def, h4, h8])
  · intro i
    by_cases h4 : i.1 < 4
    · exact isLipschitzMapOn_congr (hUnit.lipschitz_b ⟨i.1, h4⟩)
        (fun x _ ↦ by simp [robinsonBoxUnitB_def, h4])
    · exact isLipschitzMapOn_congr (isLipschitzMapOn_const robinsonDomain (5 : ℝ))
        (fun x _ ↦ by simp [robinsonBoxUnitB_def, h4])

private lemma contDiff_inv_sqrt_two_add_sq :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (2 + (x 0) ^ 2))⁻¹) := by
  have hx0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℝ)) :=
    contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))
  exact ((contDiff_const.add (hx0.pow 2)).sqrt fun _ ↦ by positivity).inv fun _ ↦ by positivity

private lemma contDiff_robinsonUnitA_aux : ∀ k : Fin 4, ContDiff ℝ 2 (robinsonUnitA k) := by
  refine forall_fin4 contDiff_const contDiff_const contDiff_const ?_
  have hx0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℝ)) :=
    contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))
  exact contDiff_piLp' (p := 2) (forall_fin4
    (contDiff_congr_univ contDiff_inv_sqrt_two_add_sq.neg fun x ↦ by simp [robinsonUnitA_def])
    (contDiff_congr_univ (contDiff_const : ContDiff ℝ 2 fun _ ↦ (0 : ℝ))
      fun x ↦ by simp [robinsonUnitA_def])
    (contDiff_congr_univ contDiff_inv_sqrt_two_add_sq.neg fun x ↦ by simp [robinsonUnitA_def])
    (contDiff_congr_univ (contDiff_inv_sqrt_two_add_sq.mul hx0.neg)
      fun x ↦ by simp [robinsonUnitA_def]))

private lemma contDiff_robinsonUnitB_aux : ∀ k : Fin 4, ContDiff ℝ 2 (robinsonUnitB k) := by
  refine forall_fin4 contDiff_const contDiff_const contDiff_const ?_
  have hx1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 : ℝ)) :=
    contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))
  exact contDiff_congr_univ
    (((contDiff_const : ContDiff ℝ 2 fun _ ↦ (-1 : ℝ)).sub hx1).mul contDiff_inv_sqrt_two_add_sq)
    (fun x ↦ by simp [robinsonUnitB_def, div_eq_mul_inv])

/-- Every row $a_i$ ($i \in \{0, \dots, 11\}$) of `robinsonBoxUnitA` is $C^2$-smooth on
$\mathbb{R}^2$. -/
theorem contDiff_robinsonBoxUnitA (i : Fin 12) : ContDiff ℝ 2 (robinsonBoxUnitA i) := by
  by_cases h4 : i.1 < 4
  · exact contDiff_congr_univ (contDiff_robinsonUnitA_aux ⟨i.1, h4⟩)
      (fun x ↦ by simp [robinsonBoxUnitA_def, h4])
  · by_cases h8 : i.1 < 8
    · exact contDiff_congr_univ
        (contDiff_const : ContDiff ℝ 2 fun _ ↦
          EuclideanSpace.single (⟨i.1 - 4, by omega⟩ : Fin 4) (1 : ℝ))
        (fun x ↦ by simp [robinsonBoxUnitA_def, h4, h8])
    · exact contDiff_congr_univ
        (contDiff_const : ContDiff ℝ 2 fun _ ↦
          EuclideanSpace.single (⟨i.1 - 8, by omega⟩ : Fin 4) (-1 : ℝ))
        (fun x ↦ by simp [robinsonBoxUnitA_def, h4, h8])

/-- Every right-hand side $b_i$ ($i \in \{0, \dots, 11\}$) of `robinsonBoxUnitB` is $C^2$-smooth
on $\mathbb{R}^2$. -/
theorem contDiff_robinsonBoxUnitB (i : Fin 12) : ContDiff ℝ 2 (robinsonBoxUnitB i) := by
  by_cases h4 : i.1 < 4
  · exact contDiff_congr_univ (contDiff_robinsonUnitB_aux ⟨i.1, h4⟩)
      (fun x ↦ by simp [robinsonBoxUnitB_def, h4])
  · exact contDiff_congr_univ (contDiff_const : ContDiff ℝ 2 fun _ ↦ (5 : ℝ))
      (fun x ↦ by simp [robinsonBoxUnitB_def, h4])

/-- For every $x \in \mathrm{robinsonDomain}$ and coordinate $j \in \{0, 1, 2, 3\}$, the raw QP
minimizer $u^*(x) = \mathrm{qpMinimizer}(K(x), 0)$ satisfies $|u^*(x)_j| \le 4 < 5$. -/
theorem abs_qpMinimizer_robinsonRaw_le_four {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ robinsonDomain) (j : Fin 4) :
    |qpMinimizer (paramPolyhedralSet robinsonRawA robinsonRawB x) 0 j| ≤ 4 := by
  have hfeas : robinsonFeasibleSol x ∈ paramPolyhedralSet robinsonRawA robinsonRawB x :=
    mem_paramPolyhedralSet.mpr fun i ↦ (strict_feasible_robinsonRaw x i).le
  have hmin := qpMinimizer_mem_qpMinimizerSet ⟨robinsonFeasibleSol x, hfeas⟩
    (isClosed_paramPolyhedralSet robinsonRawA robinsonRawB x)
    (convex_paramPolyhedralSet robinsonRawA robinsonRawB x) 0
  have hsq := (mem_qpMinimizerSet.mp hmin).2 (robinsonFeasibleSol x) hfeas
  rw [sub_zero, sub_zero] at hsq
  have hnorm_feas : ‖robinsonFeasibleSol x‖ ≤ 4 := by
    change ‖vec4 0 0 (2 + |x 1|) 0‖ ≤ 4
    rw [norm_vec4_coord2 (by positivity)]; linarith [(mem_robinsonDomain.mp hx).2]
  have hle : ‖qpMinimizer (paramPolyhedralSet robinsonRawA robinsonRawB x) 0‖ ≤
      ‖robinsonFeasibleSol x‖ := by simpa only [abs_norm] using sq_le_sq.mp hsq
  exact (abs_coord_le_norm _ j).trans (hle.trans hnorm_feas)

/-- For every $x \in \mathrm{robinsonDomain}$, none of the eight bounding-box constraints
($4 \le i < 12$, i.e., $\pm u_j \le 5$) is active at the raw QP minimizer $u^*(x)$. -/
theorem not_isActiveConstraintAt_robinsonBox_of_four_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ robinsonDomain) {i : Fin 12} (hi : 4 ≤ i.1) :
    ¬ IsActiveConstraintAt (fun k ↦ robinsonBoxUnitA k x) (fun k ↦ robinsonBoxUnitB k x)
      (qpMinimizer (paramPolyhedralSet robinsonRawA robinsonRawB x) 0) i := by
  rw [isActiveConstraintAt_iff, robinsonBoxUnitA_def, robinsonBoxUnitB_def]
  have h4 : ¬ i.1 < 4 := by omega
  simp only [h4, ↓reduceDIte]
  split_ifs with h8
  · rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
    linarith [(abs_le.mp (abs_qpMinimizer_robinsonRaw_le_four hx ⟨i.1 - 4, by omega⟩)).2]
  · rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, neg_one_mul]
    linarith [(abs_le.mp (abs_qpMinimizer_robinsonRaw_le_four hx ⟨i.1 - 8, by omega⟩)).1]

/-- On `robinsonDomain`, adding the inactive box constraints $\|u\|_\infty \le 5$ leaves the QP
minimizer unchanged: `qpMinimizer` on the 12-constraint box-extended feasible set coincides with
`qpMinimizer` on Robinson's original 4-constraint feasible set. -/
theorem qpMinimizer_robinsonBox_eq_robinsonRaw {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ robinsonDomain) :
    qpMinimizer (paramPolyhedralSet robinsonBoxUnitA robinsonBoxUnitB x) 0 =
      qpMinimizer (paramPolyhedralSet robinsonRawA robinsonRawB x) 0 := by
  set u := qpMinimizer (paramPolyhedralSet robinsonRawA robinsonRawB x) 0
  have hfeas : robinsonFeasibleSol x ∈ paramPolyhedralSet robinsonRawA robinsonRawB x :=
    mem_paramPolyhedralSet.mpr fun i ↦ (strict_feasible_robinsonRaw x i).le
  have hu_min_raw := qpMinimizer_mem_qpMinimizerSet ⟨robinsonFeasibleSol x, hfeas⟩
    (isClosed_paramPolyhedralSet robinsonRawA robinsonRawB x)
    (convex_paramPolyhedralSet robinsonRawA robinsonRawB x) 0
  rcases mem_qpMinimizerSet.mp hu_min_raw with ⟨hu_raw, hu_opt⟩
  have hu_box : u ∈ paramPolyhedralSet robinsonBoxUnitA robinsonBoxUnitB x := by
    rw [paramPolyhedralSet_robinsonBoxUnit_eq]
    exact ⟨hu_raw, fun j ↦ (abs_qpMinimizer_robinsonRaw_le_four hx j).trans (by norm_num)⟩
  have hu_min_box : u ∈ qpMinimizerSet (paramPolyhedralSet robinsonBoxUnitA robinsonBoxUnitB x) 0 :=
    mem_qpMinimizerSet.mpr ⟨hu_box, fun w hw ↦
      hu_opt w (by rw [paramPolyhedralSet_robinsonBoxUnit_eq] at hw; exact hw.1)⟩
  exact (eq_qpMinimizer_of_mem_qpMinimizerSet
    (isClosed_paramPolyhedralSet robinsonBoxUnitA robinsonBoxUnitB x)
    (convex_paramPolyhedralSet robinsonBoxUnitA robinsonBoxUnitB x) hu_min_box).symm

end Robinson

end Papers.arxiv_2508_18530
