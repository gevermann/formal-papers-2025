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

public import Papers.arxiv_2508_18530.MainTheorem

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Motivating Counterexamples and Second-Order Cone Reformulation Case Studies

Formalization of the motivating parametric quadratic programming counterexamples and Section IV case
studies (Examples 1 and 2) of Devansh R. Agrawal, Haejoon Lee, and Dimitra Panagou, *Reformulations
of Quadratic Programs for Lipschitz Continuity* (`arXiv:2508.18530v1`), under standard Lean axioms:

- **Example 1**: `Papers.arxiv_2508_18530.ex1Domain`, `Papers.arxiv_2508_18530.ex1Des`,
  `Papers.arxiv_2508_18530.ex1RawA`, `Papers.arxiv_2508_18530.ex1RawB`,
  `Papers.arxiv_2508_18530.ex1UnitA`, `Papers.arxiv_2508_18530.ex1UnitB`,
  `Papers.arxiv_2508_18530.paramPolyhedralSet_ex1Unit_eq`,
  `Papers.arxiv_2508_18530.paramPolyhedralSet_ex1Raw_zero`,
  `Papers.arxiv_2508_18530.areConstraintsLinearlyDependent_ex1RawA_zero`,
  `Papers.arxiv_2508_18530.ex1QpFormula`,
  `Papers.arxiv_2508_18530.ex1QpFormula_mem_qpMinimizerSet_of_ge`,
  `Papers.arxiv_2508_18530.ex1QpFormula_mem_qpMinimizerSet`,
  `Papers.arxiv_2508_18530.qpMinimizer_ex1Raw_eq_of_ge`,
  `Papers.arxiv_2508_18530.qpMinimizer_ex1Raw_eq`,
  `Papers.arxiv_2508_18530.not_continuousWithinAt_ex1Qp`,
  `Papers.arxiv_2508_18530.not_continuousAt_ex1Qp`,
  `Papers.arxiv_2508_18530.ex1FeasibleSol`,
  `Papers.arxiv_2508_18530.holdsAssumptionAb_ex1Unit`,
  `Papers.arxiv_2508_18530.isBoundedLipschitzFeasible_ex1FeasibleSol`,
  `Papers.arxiv_2508_18530.ex1_socp_lipschitz_reformulation`, and
  `Papers.arxiv_2508_18530.ex1_socp_locallyLipschitz_univ`.
- **Example 2**: `Papers.arxiv_2508_18530.ex2Domain`, `Papers.arxiv_2508_18530.ex2Des`,
  `Papers.arxiv_2508_18530.ex2RawA`, `Papers.arxiv_2508_18530.ex2RawB`,
  `Papers.arxiv_2508_18530.ex2UnitA`, `Papers.arxiv_2508_18530.ex2UnitB`,
  `Papers.arxiv_2508_18530.paramPolyhedralSet_ex2Unit_eq`,
  `Papers.arxiv_2508_18530.ex2FeasibleSol`, `Papers.arxiv_2508_18530.holdsSlaterAt_ex2Raw`,
  `Papers.arxiv_2508_18530.holdsSlaterAt_ex2Unit`, `Papers.arxiv_2508_18530.ex2QpFormula`,
  `Papers.arxiv_2508_18530.ex2QpFormula_eq_qpMinimizer`,
  `Papers.arxiv_2508_18530.qpMinimizer_ex2Raw_eq`,
  `Papers.arxiv_2508_18530.not_locallyLipschitzAt_ex2Qp`,
  `Papers.arxiv_2508_18530.holdsAssumptionAb_ex2Unit`,
  `Papers.arxiv_2508_18530.isBoundedLipschitzFeasible_ex2FeasibleSol`,
  `Papers.arxiv_2508_18530.ex2_socp_lipschitz_reformulation`, and
  `Papers.arxiv_2508_18530.ex2_socpClosedForm_eq`.

## Main declarations

- `Papers.arxiv_2508_18530.ex1QpFormula`,
  `Papers.arxiv_2508_18530.ex1QpFormula_mem_qpMinimizerSet_of_ge`,
  `Papers.arxiv_2508_18530.ex1QpFormula_mem_qpMinimizerSet`,
  `Papers.arxiv_2508_18530.not_continuousWithinAt_ex1Qp`,
  `Papers.arxiv_2508_18530.not_continuousAt_ex1Qp`,
  `Papers.arxiv_2508_18530.ex1_socp_lipschitz_reformulation`,
  `Papers.arxiv_2508_18530.ex1_socp_locallyLipschitz_univ`.
- `Papers.arxiv_2508_18530.holdsSlaterAt_ex2Raw`,
  `Papers.arxiv_2508_18530.ex2QpFormula_eq_qpMinimizer`,
  `Papers.arxiv_2508_18530.not_locallyLipschitzAt_ex2Qp`,
  `Papers.arxiv_2508_18530.ex2_socp_lipschitz_reformulation`,
  `Papers.arxiv_2508_18530.ex2_socpClosedForm_eq`.

## Source correspondence

Anchored to `root.tex` (`arXiv:2508.18530v1`):

- `\label{ex:dev_ex}`,
  `\label{eq:feasible_solution_ex1}`: `ex1Domain`, `ex1Des`, `ex1RawA`, `ex1RawB`, `ex1UnitA`,
  `ex1UnitB`, `paramPolyhedralSet_ex1Unit_eq`, `paramPolyhedralSet_ex1Raw_zero`,
  `areConstraintsLinearlyDependent_ex1RawA_zero`, `ex1QpFormula`,
  `ex1QpFormula_mem_qpMinimizerSet_of_ge`, `ex1QpFormula_mem_qpMinimizerSet`,
  `qpMinimizer_ex1Raw_eq_of_ge`, `qpMinimizer_ex1Raw_eq`, `not_continuousWithinAt_ex1Qp`,
  `not_continuousAt_ex1Qp`, `ex1FeasibleSol`, `holdsAssumptionAb_ex1Unit`,
  `isBoundedLipschitzFeasible_ex1FeasibleSol`, `ex1_socp_lipschitz_reformulation`,
  `ex1_socp_locallyLipschitz_univ`.
- `\label{ex:motivation_ex}`, `\label{sec:application}`: `ex2Domain`, `ex2Des`, `ex2RawA`,
  `ex2RawB`, `ex2UnitA`, `ex2UnitB`, `paramPolyhedralSet_ex2Unit_eq`, `ex2FeasibleSol`,
  `holdsSlaterAt_ex2Raw`, `holdsSlaterAt_ex2Unit`, `ex2QpFormula`, `ex2QpFormula_eq_qpMinimizer`,
  `qpMinimizer_ex2Raw_eq`, `not_locallyLipschitzAt_ex2Qp`, `holdsAssumptionAb_ex2Unit`,
  `isBoundedLipschitzFeasible_ex2FeasibleSol`, `ex2_socp_lipschitz_reformulation`,
  `ex2_socpClosedForm_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_18530

open Set
open scoped NNReal Topology

section Helpers

private abbrev vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![a]
private abbrev vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma inner_vec2_left (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (vec2 a b) u = a * u 0 + b * u 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (vec2 a₁ b₁) (vec2 a₂ b₂) = a₁ * a₂ + b₁ * b₂ := by
  rw [inner_vec2_left]; rfl

private lemma norm_vec2 (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [sq_abs]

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

private lemma finset_univ_inf'_fin2 (g : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty g = min (g 0) (g 1) :=
  le_antisymm
    (le_min (Finset.inf'_le g (Finset.mem_univ 0)) (Finset.inf'_le g (Finset.mem_univ 1)))
    (Finset.le_inf' _ _
      (Fin.forall_fin_two.mpr ⟨fun _ ↦ min_le_left _ _, fun _ ↦ min_le_right _ _⟩))

private lemma paramPolyhedralSet_eq_of_pos_smul {n m p : ℕ}
    {a a' : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b b' : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ∀ i x, 0 < c i x) (ha : ∀ i x, a' i x = c i x • a i x)
    (hb : ∀ i x, b' i x = c i x * b i x) (x : EuclideanSpace ℝ (Fin n)) :
    paramPolyhedralSet a' b' x = paramPolyhedralSet a b x := by
  ext u; simp only [mem_paramPolyhedralSet, ha, hb, real_inner_smul_left]
  exact forall_congr' fun i ↦ mul_le_mul_iff_of_pos_left (hc i x)

private lemma holdsSlaterAt_of_pos_smul {m p : ℕ}
    {a a' : Fin p → EuclideanSpace ℝ (Fin m)} {b b' : Fin p → ℝ} {c : Fin p → ℝ}
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a' i = c i • a i) (hb : ∀ i, b' i = c i * b i)
    (h : HoldsSlaterAt a b) : HoldsSlaterAt a' b' := by
  rw [holdsSlaterAt_def] at h ⊢; rcases h with ⟨u, hu⟩
  refine ⟨u, fun i ↦ ?_⟩
  rw [ha i, hb i, real_inner_smul_left]; exact mul_lt_mul_of_pos_left (hu i) (hc i)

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

/-! ### Section 1: Example 1 (Discontinuous QP and SOCP Lipschitz Reformulation) -/

section Example1

/-- Compact parameter domain $\mathcal{X} = \{x \in \mathbb{R}^1 \mid x_0 \in [-2, 2]\}$. -/
@[expose] def ex1Domain : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-2 : ℝ) 2}

theorem ex1Domain_def :
    ex1Domain = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-2 : ℝ) 2} := rfl

@[simp, grind =]
theorem mem_ex1Domain {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ ex1Domain ↔ -2 ≤ x 0 ∧ x 0 ≤ 2 := Iff.rfl

/-- Constant desired target $\pi_{\mathrm{des}}(x) = (-2, 0)^\top$ for Example 1. -/
@[expose] def ex1Des (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2, 0]

theorem ex1Des_def (x : EuclideanSpace ℝ (Fin 1)) : ex1Des x = WithLp.toLp 2 ![-2, 0] := rfl

/-- Raw constraint normals $a_0(x) = (1, 0)^\top$, $a_1(x) = (-1, -x_0)^\top$ for Example 1. -/
@[expose] def ex1RawA (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  match i with | 0 => WithLp.toLp 2 ![1, 0] | 1 => WithLp.toLp 2 ![-1, -x 0]

theorem ex1RawA_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    ex1RawA i x = match i with | 0 => WithLp.toLp 2 ![1, 0] | 1 => WithLp.toLp 2 ![-1, -x 0] := rfl

/-- Raw constraint right-hand sides $b_0(x) = 1$, $b_1(x) = -(1 + x_0)$ for Example 1. -/
@[expose] def ex1RawB (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  match i with | 0 => 1 | 1 => -(1 + x 0)

theorem ex1RawB_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    ex1RawB i x = match i with | 0 => 1 | 1 => -(1 + x 0) := rfl

/-- Unit-row normalized constraint normals for Example 1. -/
@[expose] noncomputable def ex1UnitA (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  match i with
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => (Real.sqrt (1 + (x 0) ^ 2))⁻¹ • WithLp.toLp 2 ![-1, -x 0]

theorem ex1UnitA_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    ex1UnitA i x =
      match i with
      | 0 => WithLp.toLp 2 ![1, 0]
      | 1 => (Real.sqrt (1 + (x 0) ^ 2))⁻¹ • WithLp.toLp 2 ![-1, -x 0] := rfl

/-- Unit-row normalized constraint right-hand sides for Example 1. -/
@[expose] noncomputable def ex1UnitB (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  match i with | 0 => 1 | 1 => -(1 + x 0) / Real.sqrt (1 + (x 0) ^ 2)

theorem ex1UnitB_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    ex1UnitB i x = match i with | 0 => 1 | 1 => -(1 + x 0) / Real.sqrt (1 + (x 0) ^ 2) := rfl

/-- Unit-row normalization preserves the polyhedral feasible set $K(x)$ of Example 1. -/
theorem paramPolyhedralSet_ex1Unit_eq (x : EuclideanSpace ℝ (Fin 1)) :
    paramPolyhedralSet ex1UnitA ex1UnitB x = paramPolyhedralSet ex1RawA ex1RawB x :=
  paramPolyhedralSet_eq_of_pos_smul
    (c := fun (i : Fin 2) y ↦ match i with | 0 => 1 | 1 => (Real.sqrt (1 + (y 0) ^ 2))⁻¹)
    (fun i y ↦ by fin_cases i <;> dsimp <;> positivity)
    (fun i y ↦ by fin_cases i <;> simp [ex1UnitA_def, ex1RawA_def])
    (fun i y ↦ by fin_cases i <;> simp [ex1UnitB_def, ex1RawB_def, div_eq_inv_mul]) x

/-- At $x = 0$, the feasible set $K(0)$ of Example 1 collapses to $\{u \mid u_0 = 1\}$. -/
theorem paramPolyhedralSet_ex1Raw_zero :
    paramPolyhedralSet ex1RawA ex1RawB 0 = {u : EuclideanSpace ℝ (Fin 2) | u 0 = 1} := by
  ext u
  rw [mem_paramPolyhedralSet, Fin.forall_fin_two]
  change inner ℝ (vec2 1 0) u ≤ 1 ∧ inner ℝ (vec2 (-1) (-(0 : ℝ))) u ≤ -(1 + (0 : ℝ)) ↔ u 0 = 1
  rw [inner_vec2_left, inner_vec2_left]
  exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- At $x = 0$, the two constraint normals of Example 1 are linearly dependent. -/
theorem areConstraintsLinearlyDependent_ex1RawA_zero :
    AreConstraintsLinearlyDependent (fun i ↦ ex1RawA i 0) Set.univ := by
  rw [areConstraintsLinearlyDependent_def]
  intro hli
  have hli' : LinearIndependent ℝ (fun i : Fin 2 ↦ ex1RawA i 0) :=
    hli.comp (fun i ↦ ⟨i, trivial⟩) (fun _ _ h ↦ Subtype.mk.inj h)
  have hsum : ∑ i : Fin 2, (1 : ℝ) • ex1RawA i 0 = 0 := by
    rw [Fin.sum_univ_two]; ext j; fin_cases j <;> simp [ex1RawA_def]
  have hzero := (Fintype.linearIndependent_iff.mp hli') (fun _ ↦ (1 : ℝ)) hsum 0
  norm_num at hzero

/-- Piecewise closed-form analytic minimizer $\pi_{\mathrm{qp}}(x)$ for Example 1 on $[-2, 2]$. -/
@[expose] noncomputable def ex1QpFormula (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  if 0 < x 0 ∧ x 0 ≤ 1 / 3 then WithLp.toLp 2 ![1, 1]
  else WithLp.toLp 2
    ![(1 + x 0 - 2 * (x 0) ^ 2) / (1 + (x 0) ^ 2), (3 * x 0 + (x 0) ^ 2) / (1 + (x 0) ^ 2)]

theorem ex1QpFormula_def (x : EuclideanSpace ℝ (Fin 1)) :
    ex1QpFormula x =
      if 0 < x 0 ∧ x 0 ≤ 1 / 3 then WithLp.toLp 2 ![1, 1]
      else WithLp.toLp 2
        ![(1 + x 0 - 2 * (x 0) ^ 2) / (1 + (x 0) ^ 2),
          (3 * x 0 + (x 0) ^ 2) / (1 + (x 0) ^ 2)] := rfl

/-- For every $x \in \mathbb{R}^1$ with $x_0 \ge -3$, the set of QP minimizers of Example 1 is
`{ex1QpFormula x}`. -/
theorem ex1QpFormula_mem_qpMinimizerSet_of_ge {x : EuclideanSpace ℝ (Fin 1)} (hx : -3 ≤ x 0) :
    qpMinimizerSet (paramPolyhedralSet ex1RawA ex1RawB x) (ex1Des x) = {ex1QpFormula x} := by
  rw [paramPolyhedralSet_def, ex1QpFormula_def]
  split_ifs with hbranch
  · rcases hbranch with ⟨hx_pos, hx_third⟩
    refine kkt_coord_polyhedralSet
      (fun (i : Fin 2) ↦ match i with | 0 => (1 - 3 * x 0) / x 0 | 1 => 1 / x 0) ?_ ?_ ?_ ?_
    · exact Fin.forall_fin_two.mpr ⟨by simp [Fin.sum_univ_two, ex1RawA_def, ex1RawB_def],
        by simp [Fin.sum_univ_two, ex1RawA_def, ex1RawB_def]⟩
    · exact Fin.forall_fin_two.mpr ⟨div_nonneg (by linarith) hx_pos.le,
        div_nonneg zero_le_one hx_pos.le⟩
    · exact Fin.forall_fin_two.mpr
        ⟨by rw [Fin.sum_univ_two]; dsimp [ex1RawA_def, ex1RawB_def]; ring,
         by rw [Fin.sum_univ_two]; dsimp [ex1RawA_def, ex1RawB_def]; ring⟩
    · exact Fin.forall_fin_two.mpr
        ⟨by rw [Fin.sum_univ_two]; dsimp [ex1Des_def, ex1RawA_def]; field_simp [hx_pos.ne']; ring,
         by rw [Fin.sum_univ_two]; dsimp [ex1Des_def, ex1RawA_def]; field_simp [hx_pos.ne']; ring⟩
  · have hden : 0 < 1 + (x 0) ^ 2 := by positivity
    have hprod_nonneg : 0 ≤ x 0 * (3 * x 0 - 1) := by
      rcases le_or_gt (x 0) 0 with hx0 | hx0
      · exact mul_nonneg_of_nonpos_of_nonpos hx0 (by linarith)
      · have hx_gt : 1 / 3 < x 0 := lt_of_not_ge fun hle ↦ hbranch ⟨hx0, hle⟩
        exact mul_nonneg hx0.le (by linarith)
    refine kkt_coord_polyhedralSet
      (fun (i : Fin 2) ↦ match i with | 0 => 0 | 1 => (3 + x 0) / (1 + (x 0) ^ 2)) ?_ ?_ ?_ ?_
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [Fin.sum_univ_two]; dsimp [ex1RawA_def, ex1RawB_def]
        rw [one_mul, zero_mul, add_zero, div_le_one hden]; linarith
      · rw [Fin.sum_univ_two]; dsimp [ex1RawA_def, ex1RawB_def]
        have hact : -1 * ((1 + x 0 - 2 * (x 0) ^ 2) / (1 + (x 0) ^ 2)) +
            -x 0 * ((3 * x 0 + (x 0) ^ 2) / (1 + (x 0) ^ 2)) = -(1 + x 0) := by
          field_simp [hden.ne']; ring
        exact hact.le
    · exact Fin.forall_fin_two.mpr ⟨le_rfl, div_nonneg (by linarith) hden.le⟩
    · refine Fin.forall_fin_two.mpr ⟨by simp, ?_⟩
      rw [Fin.sum_univ_two]; dsimp [ex1RawA_def, ex1RawB_def]; field_simp [hden.ne']; ring
    · exact Fin.forall_fin_two.mpr
        ⟨by rw [Fin.sum_univ_two]; dsimp [ex1Des_def, ex1RawA_def]; field_simp [hden.ne']; ring,
         by rw [Fin.sum_univ_two]; dsimp [ex1Des_def, ex1RawA_def]; field_simp [hden.ne']; ring⟩

/-- For every $x \in [-2, 2]$, the set of QP minimizers of Example 1 is `{ex1QpFormula x}`. -/
theorem ex1QpFormula_mem_qpMinimizerSet {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ex1Domain) :
    qpMinimizerSet (paramPolyhedralSet ex1RawA ex1RawB x) (ex1Des x) = {ex1QpFormula x} :=
  ex1QpFormula_mem_qpMinimizerSet_of_ge (by linarith [(mem_ex1Domain.mp hx).1])

/-- For every $x \in \mathbb{R}^1$ with $x_0 \ge -3$, `qpMinimizer` for Example 1 equals
`ex1QpFormula x`. -/
theorem qpMinimizer_ex1Raw_eq_of_ge {x : EuclideanSpace ℝ (Fin 1)} (hx : -3 ≤ x 0) :
    qpMinimizer (paramPolyhedralSet ex1RawA ex1RawB x) (ex1Des x) = ex1QpFormula x :=
  qpMinimizer_eq_of_singleton (isClosed_paramPolyhedralSet ex1RawA ex1RawB x)
    (convex_paramPolyhedralSet ex1RawA ex1RawB x) (ex1QpFormula_mem_qpMinimizerSet_of_ge hx)

/-- On `ex1Domain`, `qpMinimizer` for Example 1 equals `ex1QpFormula`. -/
theorem qpMinimizer_ex1Raw_eq {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ex1Domain) :
    qpMinimizer (paramPolyhedralSet ex1RawA ex1RawB x) (ex1Des x) = ex1QpFormula x :=
  qpMinimizer_ex1Raw_eq_of_ge (by linarith [(mem_ex1Domain.mp hx).1])

/-- The parametric QP solution map of Example 1 is discontinuous at $0$ within $[-2, 2]$. -/
theorem not_continuousWithinAt_ex1Qp :
    ¬ ContinuousWithinAt
      (fun x ↦ qpMinimizer (paramPolyhedralSet ex1RawA ex1RawB x) (ex1Des x)) ex1Domain 0 := by
  rw [Metric.continuousWithinAt_iff]
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := hcont 1 zero_lt_one
  let t : ℝ := min (δ / 2) (1 / 3)
  have ht_pos : 0 < t := by positivity
  have ht_third : t ≤ 1 / 3 := min_le_right _ _
  have ht_lt_δ : t < δ := (min_le_left (δ / 2) (1 / 3)).trans_lt (by linarith)
  have hx_mem : vec1 t ∈ ex1Domain :=
    mem_ex1Domain.mpr ⟨by change -2 ≤ t; linarith, by change t ≤ 2; linarith⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ex1Domain := by simp
  have hx_dist : dist (vec1 t) 0 < δ := by
    rw [dist_zero_right, norm_fin1]; change |t| < δ; rwa [abs_of_pos ht_pos]
  have hlt := hball hx_mem hx_dist
  rw [qpMinimizer_ex1Raw_eq hx_mem, qpMinimizer_ex1Raw_eq h0_mem] at hlt
  have hfx : ex1QpFormula (vec1 t) = vec2 1 1 := by
    rw [ex1QpFormula_def]; split_ifs with h
    · rfl
    · exact absurd ⟨ht_pos, ht_third⟩ h
  have hf0 : ex1QpFormula 0 = vec2 1 0 := by
    rw [ex1QpFormula_def]; ext j; fin_cases j <;> simp
  have hdiff : vec2 1 1 - vec2 1 0 = vec2 0 1 := by ext j; fin_cases j <;> simp
  rw [hfx, hf0, dist_eq_norm, hdiff, norm_vec2] at hlt
  norm_num at hlt

/-- On the full domain $\mathcal{X} = \mathbb{R}$, the parametric QP solution map of Example 1 is
discontinuous at $0$. -/
theorem not_continuousAt_ex1Qp :
    ¬ ContinuousAt
      (fun x ↦ qpMinimizer (paramPolyhedralSet ex1RawA ex1RawB x) (ex1Des x)) 0 :=
  fun h ↦ not_continuousWithinAt_ex1Qp h.continuousWithinAt

/-- Smooth bounded feasible selection $\pi_{\mathrm{f}}(x) = (1 - x_0^2, 1 + 2 x_0)^\top$ for
Example 1. -/
@[expose] def ex1FeasibleSol (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 - (x 0) ^ 2, 1 + 2 * x 0]

theorem ex1FeasibleSol_def (x : EuclideanSpace ℝ (Fin 1)) :
    ex1FeasibleSol x = WithLp.toLp 2 ![1 - (x 0) ^ 2, 1 + 2 * x 0] := rfl

private lemma ex1FeasibleSol_mem_ex1Unit (x : EuclideanSpace ℝ (Fin 1)) :
    ex1FeasibleSol x ∈ paramPolyhedralSet ex1UnitA ex1UnitB x := by
  rw [paramPolyhedralSet_ex1Unit_eq, mem_paramPolyhedralSet, Fin.forall_fin_two]
  change inner ℝ (vec2 1 0) (vec2 (1 - (x 0) ^ 2) (1 + 2 * x 0)) ≤ 1 ∧
    inner ℝ (vec2 (-1) (-x 0)) (vec2 (1 - (x 0) ^ 2) (1 + 2 * x 0)) ≤ -(1 + x 0)
  rw [inner_vec2, inner_vec2]; exact ⟨by nlinarith, by nlinarith⟩

/-- `(ex1UnitA, ex1UnitB, ex1Des)` satisfies `HoldsAssumptionAb` on `ex1Domain`. -/
theorem holdsAssumptionAb_ex1Unit :
    HoldsAssumptionAb ex1Domain ex1UnitA ex1UnitB ex1Des := by
  rw [holdsAssumptionAb_def]
  have hx0_lip := isLipschitzMapOn_coord ex1Domain (0 : Fin 1)
  refine ⟨?_, ?_, ?_, isLipschitzMapOn_const ex1Domain _⟩
  · intro x _ i; fin_cases i
    · change ‖vec2 1 0‖ = 1; rw [norm_vec2]; norm_num
    · exact norm_inv_sqrt_smul_eq_one (by positivity) (by rw [norm_vec2]; congr 1; ring)
  · intro i; fin_cases i
    · exact isLipschitzMapOn_const ex1Domain _
    · refine isLipschitzMapOn_piLp (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact isLipschitzMapOn_congr
          (isLipschitzMapOn_div_sqrt_add_sq le_rfl zero_le_one 0 (fun _ _ ↦ by norm_num)
            (isLipschitzMapOn_const ex1Domain (-1)))
          (fun x _ ↦ by simp [ex1UnitA_def])
      · exact isLipschitzMapOn_congr
          (isLipschitzMapOn_div_sqrt_add_sq le_rfl (by norm_num : (0 : ℝ) ≤ 2) 0
            (fun x hx ↦ by rw [abs_neg]; exact abs_le.mpr (mem_ex1Domain.mp hx))
            (isLipschitzMapOn_neg_real hx0_lip))
          (fun x _ ↦ by simp [ex1UnitA_def, mul_comm])
  · intro i; fin_cases i
    · exact isLipschitzMapOn_const ex1Domain 1
    · exact isLipschitzMapOn_congr
        (isLipschitzMapOn_div_sqrt_add_sq le_rfl (by norm_num : (0 : ℝ) ≤ 3) 0
          (fun x hx ↦ by
            rcases mem_ex1Domain.mp hx with ⟨h1, h2⟩
            rw [abs_neg, abs_le]; exact ⟨by linarith, by linarith⟩)
          (isLipschitzMapOn_neg_real
            (isLipschitzMapOn_add_real (isLipschitzMapOn_const ex1Domain 1) hx0_lip)))
        (fun x _ ↦ by simp [ex1UnitB_def, div_eq_mul_inv])

/-- `ex1FeasibleSol` satisfies `IsBoundedLipschitzFeasible` on `ex1Domain`. -/
theorem isBoundedLipschitzFeasible_ex1FeasibleSol :
    IsBoundedLipschitzFeasible ex1Domain ex1UnitA ex1UnitB ex1FeasibleSol := by
  rw [isBoundedLipschitzFeasible_def]
  have hx0_lip := isLipschitzMapOn_coord ex1Domain (0 : Fin 1)
  have hx0_bdd : ∀ x ∈ ex1Domain, |x 0| ≤ 2 := fun x hx ↦ abs_le.mpr (mem_ex1Domain.mp hx)
  refine ⟨fun x _ ↦ ex1FeasibleSol_mem_ex1Unit x,
    isLipschitzMapOn_piLp (Fin.forall_fin_two.mpr ⟨?_, ?_⟩), 8, by norm_num, ?_⟩
  · exact isLipschitzMapOn_congr
      (isLipschitzMapOn_add_real (isLipschitzMapOn_const ex1Domain 1)
        (isLipschitzMapOn_neg_real
          (isLipschitzMapOn_mul_of_bdd (by norm_num) (by norm_num)
            hx0_bdd hx0_bdd hx0_lip hx0_lip)))
      (fun x _ ↦ by simp [ex1FeasibleSol_def, sq, sub_eq_add_neg])
  · exact isLipschitzMapOn_congr
      (isLipschitzMapOn_add_real (isLipschitzMapOn_const ex1Domain 1)
        (isLipschitzMapOn_mul_of_bdd (M := 2) (N := 2) (by norm_num) (by norm_num)
          (fun _ _ ↦ by norm_num) hx0_bdd (isLipschitzMapOn_const ex1Domain 2) hx0_lip))
      (fun x _ ↦ by simp [ex1FeasibleSol_def])
  · intro x hx
    rcases mem_ex1Domain.mp hx with ⟨h1, h2⟩
    calc
      ‖ex1FeasibleSol x‖ ≤ ∑ j : Fin 2, |ex1FeasibleSol x j| := norm_le_sum_abs _
      _ = |1 - (x 0) ^ 2| + |1 + 2 * x 0| := by simp [Fin.sum_univ_two, ex1FeasibleSol_def]
      _ ≤ 3 + 5 := add_le_add (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
          (abs_le.mpr ⟨by linarith, by linarith⟩)
      _ = 8 := by norm_num

/-- SOCP Lipschitz reformulation for Example 1 via `ex1FeasibleSol`. -/
theorem ex1_socp_lipschitz_reformulation :
    (∀ x ∈ ex1Domain,
      qpMinimizerSet (socpFeasibleSet ex1UnitA ex1UnitB ex1FeasibleSol x) (ex1Des x) =
        {socpClosedForm ex1UnitA ex1UnitB ex1Des ex1FeasibleSol x}) ∧
      (∀ x ∈ ex1Domain,
        socpClosedForm ex1UnitA ex1UnitB ex1Des ex1FeasibleSol x ∈
          paramPolyhedralSet ex1RawA ex1RawB x) ∧
      IsLipschitzMapOn ex1Domain (socpClosedForm ex1UnitA ex1UnitB ex1Des ex1FeasibleSol) ∧
      SolvesLipschitzReformulation ex1Domain ex1UnitA ex1UnitB ex1Des
        (socpFeasibleSet ex1UnitA ex1UnitB ex1FeasibleSol) ∧
      SolvesLipschitzReformulation ex1Domain ex1RawA ex1RawB ex1Des
        (socpFeasibleSet ex1UnitA ex1UnitB ex1FeasibleSol) :=
  socp_reformulation_of_unit_eq paramPolyhedralSet_ex1Unit_eq holdsAssumptionAb_ex1Unit
    isBoundedLipschitzFeasible_ex1FeasibleSol

private lemma contDiff_inv_sqrt_one_add_sq :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (Real.sqrt (1 + (x 0) ^ 2))⁻¹) := by
  have hx0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℝ)) :=
    contDiff_piLp_apply (p := 2) (i := (0 : Fin 1))
  exact ((contDiff_const.add (hx0.pow 2)).sqrt fun _ ↦ by positivity).inv fun _ ↦ by positivity

private lemma contDiff_ex1UnitA (i : Fin 2) : ContDiff ℝ 2 (ex1UnitA i) := by
  fin_cases i
  · exact contDiff_congr_univ (contDiff_const : ContDiff ℝ 2 fun _ ↦ vec2 1 0)
      fun x ↦ by simp [ex1UnitA_def]
  · have hx0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℝ)) :=
      contDiff_piLp_apply (p := 2) (i := (0 : Fin 1))
    refine contDiff_piLp' (p := 2) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · exact contDiff_congr_univ contDiff_inv_sqrt_one_add_sq.neg
        fun x ↦ by simp [ex1UnitA_def]
    · exact contDiff_congr_univ (contDiff_inv_sqrt_one_add_sq.mul hx0.neg)
        fun x ↦ by simp [ex1UnitA_def]

private lemma contDiff_ex1UnitB (i : Fin 2) : ContDiff ℝ 2 (ex1UnitB i) := by
  fin_cases i
  · exact contDiff_congr_univ (contDiff_const : ContDiff ℝ 2 fun _ ↦ (1 : ℝ))
      fun x ↦ by simp [ex1UnitB_def]
  · have hx0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℝ)) :=
      contDiff_piLp_apply (p := 2) (i := (0 : Fin 1))
    exact contDiff_congr_univ
      ((((contDiff_const : ContDiff ℝ 2 fun _ ↦ (1 : ℝ)).add hx0).neg).mul
        contDiff_inv_sqrt_one_add_sq)
      fun x ↦ by simp [ex1UnitB_def, div_eq_mul_inv]

private lemma contDiff_ex1Des : ContDiff ℝ 2 ex1Des :=
  contDiff_congr_univ (contDiff_const : ContDiff ℝ 2 fun _ ↦ vec2 (-2) 0)
    fun x ↦ by simp [ex1Des_def]

private lemma contDiff_ex1FeasibleSol : ContDiff ℝ 2 ex1FeasibleSol := by
  have hx0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℝ)) :=
    contDiff_piLp_apply (p := 2) (i := (0 : Fin 1))
  refine contDiff_piLp' (p := 2) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · exact contDiff_congr_univ ((contDiff_const : ContDiff ℝ 2 fun _ ↦ (1 : ℝ)).sub (hx0.pow 2))
      fun x ↦ by simp [ex1FeasibleSol_def]
  · exact contDiff_congr_univ
      ((contDiff_const : ContDiff ℝ 2 fun _ ↦ (1 : ℝ)).add
        ((contDiff_const : ContDiff ℝ 2 fun _ ↦ (2 : ℝ)).mul hx0))
      fun x ↦ by simp [ex1FeasibleSol_def]

private lemma holdsLocalAssumptionAb_ex1Unit_univ :
    HoldsLocalAssumptionAb (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      ex1UnitA ex1UnitB ex1Des := by
  rw [holdsLocalAssumptionAb_def]
  refine ⟨fun x _ i ↦ ?_,
    fun i ↦ ((contDiff_ex1UnitA i).of_le one_le_two).locallyLipschitz.locallyLipschitzOn,
    fun i ↦ ((contDiff_ex1UnitB i).of_le one_le_two).locallyLipschitz.locallyLipschitzOn,
    (contDiff_ex1Des.of_le one_le_two).locallyLipschitz.locallyLipschitzOn⟩
  fin_cases i
  · change ‖vec2 1 0‖ = 1; rw [norm_vec2]; norm_num
  · exact norm_inv_sqrt_smul_eq_one (by positivity) (by rw [norm_vec2]; congr 1; ring)

/-- On the full domain $\mathcal{X} = \mathbb{R}$, the SOCP reformulation of Example 1 via
`ex1FeasibleSol` admits a unique minimizer belonging to `paramPolyhedralSet ex1RawA ex1RawB x` at
every $x \in \mathbb{R}$ and is locally Lipschitz continuous on $\mathbb{R}$. -/
theorem ex1_socp_locallyLipschitz_univ :
    (∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
      qpMinimizerSet (socpFeasibleSet ex1UnitA ex1UnitB ex1FeasibleSol x) (ex1Des x) =
        {socpClosedForm ex1UnitA ex1UnitB ex1Des ex1FeasibleSol x}) ∧
      (∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
        socpClosedForm ex1UnitA ex1UnitB ex1Des ex1FeasibleSol x ∈
          paramPolyhedralSet ex1RawA ex1RawB x) ∧
      LocallyLipschitzOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        (socpClosedForm ex1UnitA ex1UnitB ex1Des ex1FeasibleSol) := by
  obtain ⟨hsing, hmem, hloc⟩ := locallyLipschitzOn_socpClosedForm
    holdsLocalAssumptionAb_ex1Unit_univ
    (fun x _ ↦ ex1FeasibleSol_mem_ex1Unit x)
    ((contDiff_ex1FeasibleSol.of_le one_le_two).locallyLipschitz.locallyLipschitzOn)
  exact ⟨hsing, fun x hx ↦ paramPolyhedralSet_ex1Unit_eq x ▸ hmem x hx, hloc⟩

end Example1

/-! ### Section 2: Example 2 (Slater-Regular Non-Lipschitz QP and Closed-Form SOCP) -/

section Example2

/-- Parameter box domain $\mathcal{X} = \{x \in \mathbb{R}^2 \mid \|x\|_\infty \le 2\}$. -/
@[expose] def ex2Domain : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 2 ∧ |x 1| ≤ 2}

theorem ex2Domain_def : ex2Domain = {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 2 ∧ |x 1| ≤ 2} := rfl

@[simp, grind =]
theorem mem_ex2Domain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex2Domain ↔ |x 0| ≤ 2 ∧ |x 1| ≤ 2 := Iff.rfl

/-- Zero target $\pi_{\mathrm{des}}(x) = 0$ for Example 2. -/
@[expose] def ex2Des (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := 0

theorem ex2Des_def (x : EuclideanSpace ℝ (Fin 2)) : ex2Des x = 0 := rfl

@[simp, grind =]
theorem ex2Des_apply (x : EuclideanSpace ℝ (Fin 2)) : ex2Des x = 0 := rfl

/-- Raw constraint normals $a_0(x) = (-1, 0)^\top$, $a_1(x) = (-1, -x_0)^\top$ for Example 2. -/
@[expose] def ex2RawA (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  match i with | 0 => WithLp.toLp 2 ![-1, 0] | 1 => WithLp.toLp 2 ![-1, -x 0]

theorem ex2RawA_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ex2RawA i x = match i with | 0 => WithLp.toLp 2 ![-1, 0] | 1 => WithLp.toLp 2 ![-1, -x 0] := rfl

/-- Raw constraint right-hand sides $b_0(x) = -1$, $b_1(x) = -(1 + x_1)$ for Example 2. -/
@[expose] def ex2RawB (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match i with | 0 => -1 | 1 => -(1 + x 1)

theorem ex2RawB_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ex2RawB i x = match i with | 0 => -1 | 1 => -(1 + x 1) := rfl

/-- Unit-row normalized constraint normals for Example 2. -/
@[expose] noncomputable def ex2UnitA (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  match i with
  | 0 => WithLp.toLp 2 ![-1, 0]
  | 1 => (Real.sqrt (1 + (x 0) ^ 2))⁻¹ • WithLp.toLp 2 ![-1, -x 0]

theorem ex2UnitA_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ex2UnitA i x =
      match i with
      | 0 => WithLp.toLp 2 ![-1, 0]
      | 1 => (Real.sqrt (1 + (x 0) ^ 2))⁻¹ • WithLp.toLp 2 ![-1, -x 0] := rfl

/-- Unit-row normalized constraint right-hand sides for Example 2. -/
@[expose] noncomputable def ex2UnitB (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match i with | 0 => -1 | 1 => -(1 + x 1) / Real.sqrt (1 + (x 0) ^ 2)

theorem ex2UnitB_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ex2UnitB i x = match i with | 0 => -1 | 1 => -(1 + x 1) / Real.sqrt (1 + (x 0) ^ 2) := rfl

/-- Unit-row normalization preserves the polyhedral feasible set $K(x)$ of Example 2. -/
theorem paramPolyhedralSet_ex2Unit_eq (x : EuclideanSpace ℝ (Fin 2)) :
    paramPolyhedralSet ex2UnitA ex2UnitB x = paramPolyhedralSet ex2RawA ex2RawB x :=
  paramPolyhedralSet_eq_of_pos_smul
    (c := fun (i : Fin 2) y ↦ match i with | 0 => 1 | 1 => (Real.sqrt (1 + (y 0) ^ 2))⁻¹)
    (fun i y ↦ by fin_cases i <;> dsimp <;> positivity)
    (fun i y ↦ by fin_cases i <;> simp [ex2UnitA_def, ex2RawA_def])
    (fun i y ↦ by fin_cases i <;> simp [ex2UnitB_def, ex2RawB_def, div_eq_inv_mul]) x

/-- Strictly feasible Lipschitz selection $\pi_{\mathrm{f}}(x) = (2 + |x_1|, 0)^\top$ for
Example 2. -/
@[expose] def ex2FeasibleSol (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 + |x 1|, 0]

theorem ex2FeasibleSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex2FeasibleSol x = WithLp.toLp 2 ![2 + |x 1|, 0] := rfl

/-- Slater's condition holds for the raw constraints of Example 2 at every $x \in \mathbb{R}^2$. -/
theorem holdsSlaterAt_ex2Raw (x : EuclideanSpace ℝ (Fin 2)) :
    HoldsSlaterAt (fun i ↦ ex2RawA i x) (fun i ↦ ex2RawB i x) := by
  rw [holdsSlaterAt_def]
  refine ⟨ex2FeasibleSol x, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · change inner ℝ (vec2 (-1) 0) (vec2 (2 + |x 1|) 0) < -1
    rw [inner_vec2]; linarith [abs_nonneg (x 1)]
  · change inner ℝ (vec2 (-1) (-x 0)) (vec2 (2 + |x 1|) 0) < -(1 + x 1)
    rw [inner_vec2]; linarith [le_abs_self (x 1)]

/-- Slater's condition holds for the unit-row normalized constraints of Example 2 at every
$x \in \mathbb{R}^2$. -/
theorem holdsSlaterAt_ex2Unit (x : EuclideanSpace ℝ (Fin 2)) :
    HoldsSlaterAt (fun i ↦ ex2UnitA i x) (fun i ↦ ex2UnitB i x) :=
  holdsSlaterAt_of_pos_smul
    (c := fun (i : Fin 2) ↦ match i with | 0 => 1 | 1 => (Real.sqrt (1 + (x 0) ^ 2))⁻¹)
    (fun i ↦ by fin_cases i <;> dsimp <;> positivity)
    (fun i ↦ by fin_cases i <;> simp [ex2UnitA_def, ex2RawA_def])
    (fun i ↦ by fin_cases i <;> simp [ex2UnitB_def, ex2RawB_def, div_eq_inv_mul])
    (holdsSlaterAt_ex2Raw x)

/-- Analytic QP minimizer formula for Example 2 on $x_1 \le \frac{1}{2} x_0^2$. -/
@[expose] noncomputable def ex2QpFormula (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if x 1 ≤ 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![1, x 1 / x 0]

theorem ex2QpFormula_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex2QpFormula x =
      if x 1 ≤ 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![1, x 1 / x 0] := rfl

/-- Whenever $x_1 \le \frac{1}{2} x_0^2$, the QP minimizer set of Example 2 is `{ex2QpFormula x}`.
-/
theorem ex2QpFormula_eq_qpMinimizer {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≤ (x 0) ^ 2 / 2) :
    qpMinimizerSet (paramPolyhedralSet ex2RawA ex2RawB x) 0 = {ex2QpFormula x} := by
  rw [paramPolyhedralSet_def, ex2QpFormula_def]
  split_ifs with hx1
  · refine kkt_coord_polyhedralSet
      (fun (i : Fin 2) ↦ match i with | 0 => 1 | 1 => 0) ?_ ?_ ?_ ?_
    · exact Fin.forall_fin_two.mpr ⟨by simp [Fin.sum_univ_two, ex2RawA_def, ex2RawB_def],
        by simp [Fin.sum_univ_two, ex2RawA_def, ex2RawB_def]; linarith⟩
    · exact Fin.forall_fin_two.mpr ⟨zero_le_one, le_rfl⟩
    · exact Fin.forall_fin_two.mpr ⟨by simp [Fin.sum_univ_two, ex2RawA_def, ex2RawB_def], by simp⟩
    · exact Fin.forall_fin_two.mpr ⟨by simp [Fin.sum_univ_two, ex2RawA_def],
        by simp [Fin.sum_univ_two, ex2RawA_def]⟩
  · have hx1_pos : 0 < x 1 := lt_of_not_ge hx1
    have hx0_sq_pos : 0 < (x 0) ^ 2 := by linarith
    have hx0_ne : x 0 ≠ 0 := fun h0 ↦ by simp [h0] at hx0_sq_pos
    refine kkt_coord_polyhedralSet
      (fun (i : Fin 2) ↦ match i with
        | 0 => ((x 0) ^ 2 - x 1) / (x 0) ^ 2 | 1 => x 1 / (x 0) ^ 2) ?_ ?_ ?_ ?_
    · refine Fin.forall_fin_two.mpr ⟨by simp [Fin.sum_univ_two, ex2RawA_def, ex2RawB_def], ?_⟩
      rw [Fin.sum_univ_two]; dsimp [ex2RawA_def, ex2RawB_def]
      have hact : -1 * (1 : ℝ) + -x 0 * (x 1 / x 0) = -(1 + x 1) := by field_simp [hx0_ne]; ring
      exact hact.le
    · exact Fin.forall_fin_two.mpr ⟨div_nonneg (by linarith) hx0_sq_pos.le,
        div_nonneg hx1_pos.le hx0_sq_pos.le⟩
    · exact Fin.forall_fin_two.mpr
        ⟨by rw [Fin.sum_univ_two]; dsimp [ex2RawA_def, ex2RawB_def]; ring,
         by rw [Fin.sum_univ_two]; dsimp [ex2RawA_def, ex2RawB_def]; field_simp [hx0_ne]; ring⟩
    · exact Fin.forall_fin_two.mpr
        ⟨by rw [Fin.sum_univ_two, PiLp.zero_apply]; dsimp [ex2RawA_def]; field_simp [hx0_ne]; ring,
         by rw [Fin.sum_univ_two, PiLp.zero_apply]; dsimp [ex2RawA_def]; field_simp [hx0_ne]; ring⟩

/-- Whenever $x_1 \le \frac{1}{2} x_0^2$, `qpMinimizer` on Example 2's raw feasible set equals
`ex2QpFormula x`. -/
theorem qpMinimizer_ex2Raw_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≤ (x 0) ^ 2 / 2) :
    qpMinimizer (paramPolyhedralSet ex2RawA ex2RawB x) 0 = ex2QpFormula x :=
  qpMinimizer_eq_of_singleton (isClosed_paramPolyhedralSet ex2RawA ex2RawB x)
    (convex_paramPolyhedralSet ex2RawA ex2RawB x) (ex2QpFormula_eq_qpMinimizer hx)

/-- The QP solution map of Example 2 fails to be locally Lipschitz at $0$ within `ex2Domain`. -/
theorem not_locallyLipschitzAt_ex2Qp :
    ¬ IsLocallyLipschitzAtWithin ex2Domain
      (fun x ↦ qpMinimizer (paramPolyhedralSet ex2RawA ex2RawB x) 0) 0 := by
  refine not_isLocallyLipschitzAtWithin_zero_of_parabolic_step (fun _ h ↦ h) fun t ht_pos _ ↦ ?_
  have h1 : qpMinimizer (paramPolyhedralSet ex2RawA ex2RawB (vec2 t (t ^ 2 / 3))) 0 =
      vec2 1 (t / 3) := by
    rw [qpMinimizer_ex2Raw_eq (by change t ^ 2 / 3 ≤ t ^ 2 / 2; nlinarith), ex2QpFormula_def]
    have hnot : ¬ (vec2 t (t ^ 2 / 3) 1 ≤ 0) := by change ¬ (t ^ 2 / 3 ≤ 0); nlinarith
    simp only [hnot, ↓reduceIte]
    ext j; fin_cases j
    · rfl
    · change (t ^ 2 / 3) / t = t / 3; field_simp [ht_pos.ne']
  have h2 : qpMinimizer (paramPolyhedralSet ex2RawA ex2RawB (vec2 t 0)) 0 = vec2 1 0 := by
    rw [qpMinimizer_ex2Raw_eq (by change (0 : ℝ) ≤ t ^ 2 / 2; positivity), ex2QpFormula_def]; simp
  have hdiff : vec2 1 (t / 3) - vec2 1 0 = vec2 0 (t / 3) := by ext j; fin_cases j <;> simp
  rw [h1, h2, hdiff, norm_vec2, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity)]

/-- `(ex2UnitA, ex2UnitB, ex2Des)` satisfies `HoldsAssumptionAb` on `ex2Domain`. -/
theorem holdsAssumptionAb_ex2Unit :
    HoldsAssumptionAb ex2Domain ex2UnitA ex2UnitB ex2Des := by
  rw [holdsAssumptionAb_def]
  have hx0_lip := isLipschitzMapOn_coord ex2Domain (0 : Fin 2)
  have hx1_lip := isLipschitzMapOn_coord ex2Domain (1 : Fin 2)
  refine ⟨?_, ?_, ?_, isLipschitzMapOn_const ex2Domain 0⟩
  · intro x _ i; fin_cases i
    · change ‖vec2 (-1) 0‖ = 1; rw [norm_vec2]; norm_num
    · exact norm_inv_sqrt_smul_eq_one (by positivity) (by rw [norm_vec2]; congr 1; ring)
  · intro i; fin_cases i
    · exact isLipschitzMapOn_const ex2Domain _
    · refine isLipschitzMapOn_piLp (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact isLipschitzMapOn_congr
          (isLipschitzMapOn_div_sqrt_add_sq le_rfl zero_le_one 0 (fun _ _ ↦ by norm_num)
            (isLipschitzMapOn_const ex2Domain (-1)))
          (fun x _ ↦ by simp [ex2UnitA_def])
      · exact isLipschitzMapOn_congr
          (isLipschitzMapOn_div_sqrt_add_sq le_rfl (by norm_num : (0 : ℝ) ≤ 2) 0
            (fun x hx ↦ by rw [abs_neg]; exact (mem_ex2Domain.mp hx).1)
            (isLipschitzMapOn_neg_real hx0_lip))
          (fun x _ ↦ by simp [ex2UnitA_def, mul_comm])
  · intro i; fin_cases i
    · exact isLipschitzMapOn_const ex2Domain (-1)
    · exact isLipschitzMapOn_congr
        (isLipschitzMapOn_div_sqrt_add_sq le_rfl (by norm_num : (0 : ℝ) ≤ 3) 0
          (fun x hx ↦ by
            have hx1 := abs_le.mp (mem_ex2Domain.mp hx).2
            rw [abs_neg, abs_le]; exact ⟨by linarith, by linarith⟩)
          (isLipschitzMapOn_neg_real
            (isLipschitzMapOn_add_real (isLipschitzMapOn_const ex2Domain 1) hx1_lip)))
        (fun x _ ↦ by simp [ex2UnitB_def, div_eq_mul_inv])

/-- `ex2FeasibleSol` satisfies `IsBoundedLipschitzFeasible` on `ex2Domain`. -/
theorem isBoundedLipschitzFeasible_ex2FeasibleSol :
    IsBoundedLipschitzFeasible ex2Domain ex2UnitA ex2UnitB ex2FeasibleSol := by
  rw [isBoundedLipschitzFeasible_def]
  refine ⟨?_, isLipschitzMapOn_piLp (Fin.forall_fin_two.mpr ⟨?_, ?_⟩), 4, by norm_num, ?_⟩
  · intro x _
    rw [paramPolyhedralSet_ex2Unit_eq, mem_paramPolyhedralSet, Fin.forall_fin_two]
    change inner ℝ (vec2 (-1) 0) (vec2 (2 + |x 1|) 0) ≤ -1 ∧
      inner ℝ (vec2 (-1) (-x 0)) (vec2 (2 + |x 1|) 0) ≤ -(1 + x 1)
    rw [inner_vec2, inner_vec2]
    exact ⟨by linarith [abs_nonneg (x 1)], by linarith [le_abs_self (x 1)]⟩
  · exact isLipschitzMapOn_congr
      (isLipschitzMapOn_add_real (isLipschitzMapOn_const ex2Domain 2)
        (isLipschitzMapOn_abs (isLipschitzMapOn_coord ex2Domain 1)))
      (fun x _ ↦ by simp [ex2FeasibleSol_def])
  · exact isLipschitzMapOn_congr (isLipschitzMapOn_const ex2Domain 0)
      (fun x _ ↦ by simp [ex2FeasibleSol_def])
  · intro x hx
    change ‖vec2 (2 + |x 1|) 0‖ ≤ 4
    rw [norm_vec2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]
    linarith [(mem_ex2Domain.mp hx).2]

/-- SOCP Lipschitz reformulation for Example 2 via `ex2FeasibleSol`. -/
theorem ex2_socp_lipschitz_reformulation :
    (∀ x ∈ ex2Domain,
      qpMinimizerSet (socpFeasibleSet ex2UnitA ex2UnitB ex2FeasibleSol x) (ex2Des x) =
        {socpClosedForm ex2UnitA ex2UnitB ex2Des ex2FeasibleSol x}) ∧
      (∀ x ∈ ex2Domain,
        socpClosedForm ex2UnitA ex2UnitB ex2Des ex2FeasibleSol x ∈
          paramPolyhedralSet ex2RawA ex2RawB x) ∧
      IsLipschitzMapOn ex2Domain (socpClosedForm ex2UnitA ex2UnitB ex2Des ex2FeasibleSol) ∧
      SolvesLipschitzReformulation ex2Domain ex2UnitA ex2UnitB ex2Des
        (socpFeasibleSet ex2UnitA ex2UnitB ex2FeasibleSol) ∧
      SolvesLipschitzReformulation ex2Domain ex2RawA ex2RawB ex2Des
        (socpFeasibleSet ex2UnitA ex2UnitB ex2FeasibleSol) :=
  socp_reformulation_of_unit_eq paramPolyhedralSet_ex2Unit_eq holdsAssumptionAb_ex2Unit
    isBoundedLipschitzFeasible_ex2FeasibleSol

/-- Exact coordinatewise closed-form SOCP solution for Example 2 at every $x \in \mathbb{R}^2$. -/
theorem ex2_socpClosedForm_eq (x : EuclideanSpace ℝ (Fin 2)) :
    socpClosedForm ex2UnitA ex2UnitB ex2Des ex2FeasibleSol x 0 =
        2 + |x 1| -
          min (1 + |x 1|) ((1 - x 1 + |x 1|) / Real.sqrt (1 + (x 0) ^ 2)) ∧
      socpClosedForm ex2UnitA ex2UnitB ex2Des ex2FeasibleSol x 1 = 0 := by
  set s := Real.sqrt (1 + (x 0) ^ 2)
  have hs_pos : 0 < s := by positivity
  have hrad :
      socpRadius ex2UnitA ex2UnitB ex2FeasibleSol x =
        min (1 + |x 1|) ((1 - x 1 + |x 1|) / s) := by
    rw [socpRadius_def, finset_univ_inf'_fin2]
    congr 1
    · change -1 - inner ℝ (vec2 (-1) 0) (vec2 (2 + |x 1|) 0) = 1 + |x 1|
      rw [inner_vec2]; ring
    · change -(1 + x 1) / s - inner ℝ (s⁻¹ • vec2 (-1) (-x 0)) (vec2 (2 + |x 1|) 0) =
        (1 - x 1 + |x 1|) / s
      rw [real_inner_smul_left, inner_vec2]; field_simp [hs_pos.ne']; ring
  have hv_eq : ex2Des x - ex2FeasibleSol x = vec2 (-(2 + |x 1|)) 0 := by
    ext j; fin_cases j <;> simp [ex2FeasibleSol_def]
  have hv_norm : ‖ex2Des x - ex2FeasibleSol x‖ = 2 + |x 1| := by
    rw [hv_eq, norm_vec2, neg_sq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]
  have hlt : socpRadius ex2UnitA ex2UnitB ex2FeasibleSol x < ‖ex2Des x - ex2FeasibleSol x‖ := by
    rw [hrad, hv_norm]; exact (min_le_left _ _).trans_lt (by linarith)
  have hvec :
      socpClosedForm ex2UnitA ex2UnitB ex2Des ex2FeasibleSol x =
        vec2 (2 + |x 1| - min (1 + |x 1|) ((1 - x 1 + |x 1|) / s)) 0 := by
    rw [socpClosedForm_of_lt_norm_sub hlt, hv_norm, hv_eq, hrad]
    have h2pos : (2 + |x 1| : ℝ) ≠ 0 := by positivity
    ext j; fin_cases j
    · simp only [ex2FeasibleSol_def]
      change 2 + |x 1| +
          (min (1 + |x 1|) ((1 - x 1 + |x 1|) / s) / (2 + |x 1|)) * -(2 + |x 1|) =
        2 + |x 1| - min (1 + |x 1|) ((1 - x 1 + |x 1|) / s)
      field_simp [h2pos]; ring
    · simp [ex2FeasibleSol_def]
  rw [hvec]; exact ⟨rfl, rfl⟩

end Example2

end Papers.arxiv_2508_18530
