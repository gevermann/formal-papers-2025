module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Mokhtari, "A Heuristic Alternating
   Direction Method of Multipliers Framework for Distributed and Centralized Tree-Constrained
   Optimization: Applications to Hop-Constrained Spanning Tree Multicommodity Flow Design",
   arXiv:2508.11078 (2026-03-08), https://arxiv.org/abs/2508.11078. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements, formulations, and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2508_11078/README.md.
-/

public import Papers.arxiv_2508_11078.CentralizedAdmm
public import Papers.arxiv_2508_11078.HopMcfModel

import Mathlib.Tactic.Positivity

/-!
# Centralized and Distributed ADMM for Hop-Constrained Spanning Tree MCF

This module formalizes Sections 3.2, 3.3, and the optimality gap definition in Section 4 of
Yacine Mokhtari, *A Heuristic Alternating Direction Method of Multipliers Framework for Distributed
and Centralized Tree-Constrained Optimization: Applications to Hop-Constrained Spanning Tree
Multicommodity Flow Design* (`arXiv:2508.11078`,
`interacttfssample.tex`):

* **Centralized relaxed MCF subproblems (`\label{eq:objective2}`–`\label{cent-end}`)**:
  `Papers.arxiv_2508_11078.mcfRelaxedSigma`, `Papers.arxiv_2508_11078.convex_mcfRelaxedSigma`,
  `Papers.arxiv_2508_11078.centralMcfPrimalObj`,
  `Papers.arxiv_2508_11078.convexOn_centralMcfPrimalObj`,
  `Papers.arxiv_2508_11078.centralMcf_z_update_iff_mst`,
  `Papers.arxiv_2508_11078.zeroOneArcFlowSet`,
  `Papers.arxiv_2508_11078.thresholdRoundArcFlow`,
  `Papers.arxiv_2508_11078.centralMcf_y_update_iff_threshold`, and
  `Papers.arxiv_2508_11078.centralMcf_fixedPoint_feasible`.
* **Distributed MCF decomposition and consensus (`\label{Q1}`–`\label{dist-end}`)**:
  `Papers.arxiv_2508_11078.distMcfLocalObj`,
  `Papers.arxiv_2508_11078.sum_distMcfLocalObj_eq_mcfObjective`,
  `Papers.arxiv_2508_11078.IsDistMcfIncidentActivation`,
  `Papers.arxiv_2508_11078.distMcfLocalSigma`,
  `Papers.arxiv_2508_11078.convex_distMcfLocalSigma`,
  `Papers.arxiv_2508_11078.distMcfSubproblemObj`,
  `Papers.arxiv_2508_11078.convexOn_distMcfSubproblemObj`,
  `Papers.arxiv_2508_11078.distMcf_consensus_mem_mcfRelaxedSigma`, and
  `Papers.arxiv_2508_11078.distMcf_consensus_fixedPoint_feasible`.
* **Optimality gap and `K_3` witness**:
  `Papers.arxiv_2508_11078.admmOptimalityGap`,
  `Papers.arxiv_2508_11078.admmOptimalityGap_nonneg_of_le`,
  `Papers.arxiv_2508_11078.admmOptimalityGap_eq_zero_iff`, and
  `Papers.arxiv_2508_11078.exists_fin_three_mcf_admm_consensus_witness`.

## Main declarations

* `Papers.arxiv_2508_11078.mcfRelaxedSigma`, `Papers.arxiv_2508_11078.mcfRelaxedSigma_def`,
  `Papers.arxiv_2508_11078.mem_mcfRelaxedSigma_iff`,
  `Papers.arxiv_2508_11078.convex_mcfRelaxedSigma`,
  `Papers.arxiv_2508_11078.centralMcfPrimalObj`,
  `Papers.arxiv_2508_11078.convexOn_centralMcfPrimalObj`,
  `Papers.arxiv_2508_11078.centralMcf_z_update_iff_mst`,
  `Papers.arxiv_2508_11078.zeroOneArcFlowSet`,
  `Papers.arxiv_2508_11078.thresholdRoundArcFlow`,
  `Papers.arxiv_2508_11078.centralMcf_y_update_iff_threshold`,
  `Papers.arxiv_2508_11078.centralMcf_fixedPoint_feasible`.
* `Papers.arxiv_2508_11078.distMcfLocalObj`,
  `Papers.arxiv_2508_11078.sum_distMcfLocalObj_eq_mcfObjective`,
  `Papers.arxiv_2508_11078.IsDistMcfIncidentActivation`,
  `Papers.arxiv_2508_11078.distMcfLocalSigma`,
  `Papers.arxiv_2508_11078.convex_distMcfLocalSigma`,
  `Papers.arxiv_2508_11078.distMcfSubproblemObj`,
  `Papers.arxiv_2508_11078.convexOn_distMcfSubproblemObj`,
  `Papers.arxiv_2508_11078.distMcf_consensus_mem_mcfRelaxedSigma`,
  `Papers.arxiv_2508_11078.distMcf_consensus_fixedPoint_feasible`.
* `Papers.arxiv_2508_11078.admmOptimalityGap`,
  `Papers.arxiv_2508_11078.admmOptimalityGap_nonneg_of_le`,
  `Papers.arxiv_2508_11078.admmOptimalityGap_eq_zero_iff`,
  `Papers.arxiv_2508_11078.exists_fin_three_mcf_admm_consensus_witness`.

## Source correspondence

Formalizes Sections 3.2, 3.3, and 4 of
`interacttfssample.tex` (`arXiv:2508.11078`):
* Section 3.2 (`\label{eq:objective2}`–`\label{cent-end}`, lines 479–545): `mcfRelaxedSigma`,
  `convex_mcfRelaxedSigma`, `centralMcfPrimalObj`, `convexOn_centralMcfPrimalObj`,
  `centralMcf_z_update_iff_mst`, `zeroOneArcFlowSet`, `thresholdRoundArcFlow`,
  `centralMcf_y_update_iff_threshold`, and `centralMcf_fixedPoint_feasible`.
* Section 3.3 (`\label{Q1}`, `\label{dist-start}`–`\label{dist-end}`,
  lines 548–634): `distMcfLocalObj`, `sum_distMcfLocalObj_eq_mcfObjective`,
  `IsDistMcfIncidentActivation`, `distMcfLocalSigma`, `convex_distMcfLocalSigma`,
  `distMcfSubproblemObj`, `convexOn_distMcfSubproblemObj`,
  `distMcf_consensus_mem_mcfRelaxedSigma`, and `distMcf_consensus_fixedPoint_feasible`.
* Section 4 (`\label{gap}`, lines 644–647): `admmOptimalityGap`, `admmOptimalityGap_nonneg_of_le`,
  `admmOptimalityGap_eq_zero_iff`.

## Formalization Notes

* Section 3.2 (`\label{eq:constraint6}`, line 512) writes `u_{ij}^f ∈ [0, 1]` for `(i, j) ∈ ℰ`
  (undirected edge set) instead of `(i, j) ∈ 𝒜` (bidirected arc set), whereas `\Sigma` on line 539
  correctly specifies `u ∈ [0, 1]^{2m|F|}`; `mcfRelaxedSigma` uses `G.Dart` (`2m` directed arcs).
* Section 3.3 (`\label{dist-start}`, line 608) omits the penalty factor `\rho` in front of the
  consensus dual inner product `(\nu_k^i)^T u^i` after dividing dual variables by `\rho`, matching
  Section 2.3.
-/

public section

namespace Papers.arxiv_2508_11078

open scoped BigOperators InnerProductSpace

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Finset ι} {g : ι → E → ℝ}
    (hg : ∀ i ∈ t, ConvexOn ℝ s (g i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, g i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨hs, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp
  | @insert k t' hk ih =>
    have hk' : ConvexOn ℝ s (g k) := hg k (Finset.mem_insert_self k t')
    have iht' : ConvexOn ℝ s (fun x ↦ ∑ i ∈ t', g i x) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert k t', g i x) = fun x ↦ g k x + ∑ i ∈ t', g i x := by
      ext x; exact Finset.sum_insert hk
    rw [hsum]
    exact hk'.add iht'

private lemma convexOn_quad_elem {α E : Type*} [AddCommMonoid α] [Module ℝ α]
    [Fintype E] {s : Set α} (hs : Convex ℝ s) (L : α →ₗ[ℝ] EuclideanSpace ℝ E)
    (c : EuclideanSpace ℝ E) :
    ConvexOn ℝ s (fun x ↦ ‖c - L x‖ ^ 2) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : c - L (a • x + b • y) = a • (c - L x) + b • (c - L y) := by
    have h1 : (a + b) • c = c := by rw [hab, one_smul]
    calc c - L (a • x + b • y) = (a + b) • c - (a • L x + b • L y) := by
          rw [h1, map_add, map_smul, map_smul]
      _ = a • (c - L x) + b • (c - L y) := by
          simp only [add_smul, smul_sub]; abel
  dsimp only
  rw [hlin, smul_eq_mul, smul_eq_mul]
  have hnorm_sum : ‖a • (c - L x) + b • (c - L y)‖ ^ 2 =
      a ^ 2 * ‖c - L x‖ ^ 2 + 2 * a * b * ⟪c - L x, c - L y⟫_ℝ + b ^ 2 * ‖c - L y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  have hinner : 2 * ⟪c - L x, c - L y⟫_ℝ ≤ ‖c - L x‖ ^ 2 + ‖c - L y‖ ^ 2 := by
    have hsq : 0 ≤ ‖(c - L x) - (c - L y)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq; linarith
  have hcross : 2 * a * b * ⟪c - L x, c - L y⟫_ℝ ≤
      a * b * (‖c - L x‖ ^ 2 + ‖c - L y‖ ^ 2) := by
    have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
    calc 2 * a * b * ⟪c - L x, c - L y⟫_ℝ = (a * b) * (2 * ⟪c - L x, c - L y⟫_ℝ) := by ring
      _ ≤ (a * b) * (‖c - L x‖ ^ 2 + ‖c - L y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hinner hab_nn
  have ha_id : a ^ 2 + a * b = a := by
    calc a ^ 2 + a * b = a * (a + b) := by ring
      _ = a := by rw [hab, mul_one]
  have hb_id : b ^ 2 + a * b = b := by
    calc b ^ 2 + a * b = b * (a + b) := by ring
      _ = b := by rw [hab, mul_one]
  nlinarith

/-! ### Centralized Relaxed MCF Subproblems (`\label{eq:objective2}`–`\label{cent-end}`) -/

section CentralizedMcf

/-- Continuous relaxation set `Σ` for centralized MCF ADMM (Section 3.2, line 539), enforcing box
bounds `[0, 1]`, flow conservation, edge activation, and hop limits, while omitting subtour
elimination. -/
def mcfRelaxedSigma {V F : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (O D : F → V) (d : ℕ) :
    Set ((F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset) :=
  { p | (∀ f, p.1 f ∈ unitCube G.Dart) ∧
    p.2 ∈ unitCube G.edgeFinset ∧
    IsMcfFlowConservation G O D p.1 ∧
    IsMcfEdgeActivation G p.1 p.2 ∧
    IsMcfHopBound G d p.1 }

/-- Definitional unfolding of `mcfRelaxedSigma`. -/
theorem mcfRelaxedSigma_def {V F : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (O D : F → V) (d : ℕ) :
    mcfRelaxedSigma G O D d =
      { p | (∀ f, p.1 f ∈ unitCube G.Dart) ∧
        p.2 ∈ unitCube G.edgeFinset ∧
        IsMcfFlowConservation G O D p.1 ∧
        IsMcfEdgeActivation G p.1 p.2 ∧
        IsMcfHopBound G d p.1 } := by
  unfold mcfRelaxedSigma; rfl

/-- Membership characterization for `mcfRelaxedSigma`. -/
@[simp, grind =] theorem mem_mcfRelaxedSigma_iff {V F : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {O D : F → V} {d : ℕ}
    {p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset} :
    p ∈ mcfRelaxedSigma G O D d ↔
      (∀ f, p.1 f ∈ unitCube G.Dart) ∧
        p.2 ∈ unitCube G.edgeFinset ∧
        IsMcfFlowConservation G O D p.1 ∧
        IsMcfEdgeActivation G p.1 p.2 ∧
        IsMcfHopBound G d p.1 := by
  rw [mcfRelaxedSigma_def]; rfl

/-- The continuous MCF relaxation set `mcfRelaxedSigma G O D d` is convex over `ℝ`. -/
theorem convex_mcfRelaxedSigma {V F : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O D : F → V) (d : ℕ) :
    Convex ℝ (mcfRelaxedSigma G O D d) := by
  rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ a b ha hb hab
  rw [mem_mcfRelaxedSigma_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hu₁, hw₁, hflow₁, hact₁, hhop₁⟩
  rcases h₂ with ⟨hu₂, hw₂, hflow₂, hact₂, hhop₂⟩
  refine ⟨fun f ↦ convex_unitCube G.Dart (hu₁ f) (hu₂ f) ha hb hab,
    convex_unitCube G.edgeFinset hw₁ hw₂ ha hb hab, ?_, ?_, ?_⟩
  · intro f i
    have hite : ∀ {P : Prop} [Decidable P] (x y : ℝ),
        (if P then a * x + b * y else 0) = a * (if P then x else 0) + b * (if P then y else 0) :=
      fun x y ↦ by split_ifs <;> ring
    have hlin : dartInflowMinusOutflow G (a • u₁ f + b • u₂ f) i =
        a * dartInflowMinusOutflow G (u₁ f) i + b * dartInflowMinusOutflow G (u₂ f) i := by
      simp only [dartInflowMinusOutflow_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hite, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
    rw [hlin, hflow₁ f i, hflow₂ f i]
    calc a * mcfDemandRhs O D f i + b * mcfDemandRhs O D f i
        = (a + b) * mcfDemandRhs O D f i := by ring
      _ = mcfDemandRhs O D f i := by rw [hab, one_mul]
  · intro f e' e he
    simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Prod.smul_snd, Prod.snd_add]
    calc a * u₁ f e' + b * u₂ f e' + (a * u₁ f e'.symm + b * u₂ f e'.symm)
        = a * (u₁ f e' + u₁ f e'.symm) + b * (u₂ f e' + u₂ f e'.symm) := by ring
      _ ≤ a * w₁ e + b * w₂ e :=
          add_le_add (mul_le_mul_of_nonneg_left (hact₁ f e' e he) ha)
            (mul_le_mul_of_nonneg_left (hact₂ f e' e he) hb)
  · intro f
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ e' : G.Dart, u₁ f e' + b * ∑ e' : G.Dart, u₂ f e'
        ≤ a * (d : ℝ) + b * (d : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (hhop₁ f) ha)
            (mul_le_mul_of_nonneg_left (hhop₂ f) hb)
      _ = (a + b) * (d : ℝ) := by ring
      _ = (d : ℝ) := by rw [hab, one_mul]

/-- Centralized MCF primal subproblem objective:
`∑_{(i,j) ∈ E} c_{ij} w_{ij} + (ρ/2) ‖z_k - w + μ_k‖^2 + (ρ/2) ∑_f ‖y_k^f - u^f + η_k^f‖^2`. -/
noncomputable def centralMcfPrimalObj {V F : Type*} [Fintype V] [Fintype F] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : EuclideanSpace ℝ G.edgeFinset) (ρ : ℝ)
    (zPrev μPrev : EuclideanSpace ℝ G.edgeFinset)
    (yPrev ηPrev : F → EuclideanSpace ℝ G.Dart)
    (p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset) : ℝ :=
  mcfObjective G c p.2 + (ρ / 2) * ‖zPrev - p.2 + μPrev‖ ^ 2 +
    (ρ / 2) * ∑ f : F, ‖yPrev f - p.1 f + ηPrev f‖ ^ 2

/-- Definitional unfolding of `centralMcfPrimalObj`. -/
theorem centralMcfPrimalObj_def {V F : Type*} [Fintype V] [Fintype F] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : EuclideanSpace ℝ G.edgeFinset) (ρ : ℝ)
    (zPrev μPrev : EuclideanSpace ℝ G.edgeFinset)
    (yPrev ηPrev : F → EuclideanSpace ℝ G.Dart)
    (p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset) :
    centralMcfPrimalObj G c ρ zPrev μPrev yPrev ηPrev p =
      mcfObjective G c p.2 + (ρ / 2) * ‖zPrev - p.2 + μPrev‖ ^ 2 +
        (ρ / 2) * ∑ f : F, ‖yPrev f - p.1 f + ηPrev f‖ ^ 2 := by
  unfold centralMcfPrimalObj; rfl

/-- For `0 ≤ ρ`, `centralMcfPrimalObj` is convex on `mcfRelaxedSigma G O D d`. -/
theorem convexOn_centralMcfPrimalObj {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O D : F → V) (d : ℕ)
    (c : EuclideanSpace ℝ G.edgeFinset) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (zPrev μPrev : EuclideanSpace ℝ G.edgeFinset)
    (yPrev ηPrev : F → EuclideanSpace ℝ G.Dart) :
    ConvexOn ℝ (mcfRelaxedSigma G O D d)
      (centralMcfPrimalObj G c ρ zPrev μPrev yPrev ηPrev) := by
  have hconvS := convex_mcfRelaxedSigma G O D d
  have hlin : ConvexOn ℝ (mcfRelaxedSigma G O D d)
      (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
        mcfObjective G c p.2) := by
    refine ⟨hconvS, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    simp only [mcfObjective_def, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hsum : ∑ e : G.edgeFinset, c e * (a * p₁.2 e + b * p₂.2 e) =
        a * ∑ e : G.edgeFinset, c e * p₁.2 e + b * ∑ e : G.edgeFinset, c e * p₂.2 e := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ ↦ by ring)
        (Finset.sum_congr rfl fun e _ ↦ by ring)
    rw [hsum]
  have hquadW : ConvexOn ℝ (mcfRelaxedSigma G O D d)
      (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
        (ρ / 2) * ‖zPrev - p.2 + μPrev‖ ^ 2) := by
    have hrewrite :
        (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
          ‖zPrev - p.2 + μPrev‖ ^ 2) =
        fun p ↦ ‖(zPrev + μPrev) - LinearMap.snd ℝ (F → EuclideanSpace ℝ G.Dart)
          (EuclideanSpace ℝ G.edgeFinset) p‖ ^ 2 := by
      ext p; simp only [LinearMap.snd_apply]; exact congrArg (fun v ↦ ‖v‖ ^ 2) (by abel)
    have hbase : ConvexOn ℝ (mcfRelaxedSigma G O D d)
        (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
          ‖zPrev - p.2 + μPrev‖ ^ 2) := by
      rw [hrewrite]
      exact convexOn_quad_elem hconvS
        (LinearMap.snd ℝ (F → EuclideanSpace ℝ G.Dart) (EuclideanSpace ℝ G.edgeFinset))
        (zPrev + μPrev)
    exact hbase.smul (by positivity)
  have hquadU : ConvexOn ℝ (mcfRelaxedSigma G O D d)
      (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
        (ρ / 2) * ∑ f : F, ‖yPrev f - p.1 f + ηPrev f‖ ^ 2) := by
    have hsumU : ConvexOn ℝ (mcfRelaxedSigma G O D d)
        (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
          ∑ f : F, ‖yPrev f - p.1 f + ηPrev f‖ ^ 2) := by
      refine convexOn_finset_sum hconvS fun f _ ↦ ?_
      have hrewrite :
          (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
            ‖yPrev f - p.1 f + ηPrev f‖ ^ 2) =
          fun p ↦ ‖(yPrev f + ηPrev f) -
            ((LinearMap.proj f).comp (LinearMap.fst ℝ (F → EuclideanSpace ℝ G.Dart)
              (EuclideanSpace ℝ G.edgeFinset))) p‖ ^ 2 := by
        ext p; simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.proj_apply]
        exact congrArg (fun v ↦ ‖v‖ ^ 2) (by abel)
      rw [hrewrite]
      exact convexOn_quad_elem hconvS
        ((LinearMap.proj f).comp (LinearMap.fst ℝ (F → EuclideanSpace ℝ G.Dart)
          (EuclideanSpace ℝ G.edgeFinset)))
        (yPrev f + ηPrev f)
    exact hsumU.smul (by positivity)
  have hrew : centralMcfPrimalObj G c ρ zPrev μPrev yPrev ηPrev =
      fun p ↦ (mcfObjective G c p.2 + (ρ / 2) * ‖zPrev - p.2 + μPrev‖ ^ 2) +
        (ρ / 2) * ∑ f : F, ‖yPrev f - p.1 f + ηPrev f‖ ^ 2 := by
    ext p; exact centralMcfPrimalObj_def G c ρ zPrev μPrev yPrev ηPrev p
  rw [hrew]
  exact (hlin.add hquadW).add hquadU

/-- **Centralized MCF `z`-update MST reduction**: minimizing
`‖z - wNext + μPrev‖^2` over `spanningTreeIndicatorSet G` at `spanningTreeVec G T` is equivalent
to solving the Minimum Spanning Tree problem with edge weights `μPrev - wNext`. -/
theorem centralMcf_z_update_iff_mst {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {T : Finset (Sym2 V)}
    (hT : G.IsSpanningTree (T : Set (Sym2 V))) (wNext μPrev : EuclideanSpace ℝ G.edgeFinset) :
    IsMinOn (fun z ↦ ‖z - wNext + μPrev‖ ^ 2) (spanningTreeIndicatorSet G)
        (spanningTreeVec G T) ↔
      ∀ T' : Finset (Sym2 V), G.IsSpanningTree T' →
        ∑ e ∈ T, (if he : e ∈ G.edgeFinset then (μPrev - wNext) ⟨e, he⟩ else 0) ≤
          ∑ e ∈ T', (if he : e ∈ G.edgeFinset then (μPrev - wNext) ⟨e, he⟩ else 0) :=
  centralized_admm_z_update_iff_mst hT wNext μPrev

/-- Binary `{0, 1}^{2m|F|}` arc-flow set for `\label{Projj2}`. -/
def zeroOneArcFlowSet {V F : Type*} (G : SimpleGraph V) :
    Set (F → EuclideanSpace ℝ G.Dart) :=
  { y | ∀ (f : F) (a : G.Dart), y f a = 0 ∨ y f a = 1 }

/-- Membership characterization for `zeroOneArcFlowSet`. -/
@[simp, grind =] theorem mem_zeroOneArcFlowSet_iff {V F : Type*} {G : SimpleGraph V}
    {y : F → EuclideanSpace ℝ G.Dart} :
    y ∈ zeroOneArcFlowSet G ↔ ∀ (f : F) (a : G.Dart), y f a = 0 ∨ y f a = 1 := by
  unfold zeroOneArcFlowSet; rfl

/-- Component-wise threshold rounding onto `{0, 1}` at `1 / 2` for `\label{Projj2}`. -/
noncomputable def thresholdRoundArcFlow {V F : Type*} {G : SimpleGraph V}
    (uNext ηPrev : F → EuclideanSpace ℝ G.Dart) : F → EuclideanSpace ℝ G.Dart :=
  fun f ↦ WithLp.toLp 2 (fun a ↦ if (1 / 2 : ℝ) ≤ uNext f a - ηPrev f a then 1 else 0)

/-- Coordinate evaluation of `thresholdRoundArcFlow`. -/
@[simp, grind =] theorem thresholdRoundArcFlow_apply {V F : Type*} {G : SimpleGraph V}
    (uNext ηPrev : F → EuclideanSpace ℝ G.Dart) (f : F) (a : G.Dart) :
    thresholdRoundArcFlow uNext ηPrev f a =
      if (1 / 2 : ℝ) ≤ uNext f a - ηPrev f a then 1 else 0 := by
  unfold thresholdRoundArcFlow; rfl

/-- `thresholdRoundArcFlow` always belongs to `zeroOneArcFlowSet G`. -/
theorem thresholdRoundArcFlow_mem_zeroOneArcFlowSet {V F : Type*} {G : SimpleGraph V}
    (uNext ηPrev : F → EuclideanSpace ℝ G.Dart) :
    thresholdRoundArcFlow uNext ηPrev ∈ zeroOneArcFlowSet G := fun f a ↦ by
  simp only [thresholdRoundArcFlow_apply]
  split_ifs <;> simp

private lemma sq_sub_le_zero_one_iff {b t : ℝ} (hb : b = 0 ∨ b = 1) :
    (∀ b' : ℝ, b' = 0 ∨ b' = 1 → (b - t) ^ 2 ≤ (b' - t) ^ 2) ↔
      (b = 1 → 1 / 2 ≤ t) ∧ (b = 0 → t ≤ 1 / 2) := by
  rcases hb with rfl | rfl
  · constructor
    · intro h
      refine ⟨fun h1 ↦ by norm_num at h1, fun _ ↦ ?_⟩
      have h1 := h 1 (Or.inr rfl)
      linarith
    · rintro ⟨-, h0⟩ b' (rfl | rfl)
      · exact le_rfl
      · have hle := h0 rfl
        linarith
  · constructor
    · intro h
      refine ⟨fun _ ↦ ?_, fun h0 ↦ by norm_num at h0⟩
      have h0 := h 0 (Or.inl rfl)
      linarith
    · rintro ⟨h1, -⟩ b' (rfl | rfl)
      · have hle := h1 rfl
        linarith
      · exact le_rfl

/-- **Closed-Form Characterization of `\label{Projj2}`**: `yNext ∈ zeroOneArcFlowSet G` minimizes
`∑ f, ‖y f - uNext f + ηPrev f‖^2` over `{0, 1}` arc flows if and only if each coordinate rounds
`uNext f a - ηPrev f a` at threshold `1 / 2`. -/
theorem centralMcf_y_update_iff_threshold {V F : Type*} [Fintype V] [Fintype F]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {uNext ηPrev yNext : F → EuclideanSpace ℝ G.Dart}
    (hy : yNext ∈ zeroOneArcFlowSet G) :
    IsMinOn (fun y ↦ ∑ f : F, ‖y f - uNext f + ηPrev f‖ ^ 2) (zeroOneArcFlowSet G) yNext ↔
      ∀ (f : F) (a : G.Dart),
        (yNext f a = 1 → 1 / 2 ≤ uNext f a - ηPrev f a) ∧
        (yNext f a = 0 → uNext f a - ηPrev f a ≤ 1 / 2) := by
  classical
  have hnorm : ∀ y : F → EuclideanSpace ℝ G.Dart,
      ∑ f : F, ‖y f - uNext f + ηPrev f‖ ^ 2 =
        ∑ f : F, ∑ a : G.Dart, (y f a - (uNext f a - ηPrev f a)) ^ 2 := fun y ↦ by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.sub_apply]
    ring_nf
  rw [isMinOn_iff]
  simp_rw [hnorm]
  constructor
  · intro hmin f₀ a₀
    refine (sq_sub_le_zero_one_iff (hy f₀ a₀)).mp fun b' hb' ↦ ?_
    let y' : F → EuclideanSpace ℝ G.Dart := fun f ↦
      WithLp.toLp 2 (fun a ↦ if f = f₀ ∧ a = a₀ then b' else yNext f a)
    have hy' : y' ∈ zeroOneArcFlowSet G := fun f a ↦ by
      dsimp only [y']
      split_ifs
      · exact hb'
      · exact hy f a
    have hle := hmin y' hy'
    have houter : ∀ f ∈ Finset.univ, f ≠ f₀ →
        ∑ a : G.Dart, (yNext f a - (uNext f a - ηPrev f a)) ^ 2 =
          ∑ a : G.Dart, (y' f a - (uNext f a - ηPrev f a)) ^ 2 := fun f _ hf ↦
      Finset.sum_congr rfl fun a _ ↦ by simp [y', hf]
    have hf₀_le : ∑ a : G.Dart, (yNext f₀ a - (uNext f₀ a - ηPrev f₀ a)) ^ 2 ≤
        ∑ a : G.Dart, (y' f₀ a - (uNext f₀ a - ηPrev f₀ a)) ^ 2 := by
      have hsplit1 := Finset.add_sum_erase Finset.univ
        (fun f ↦ ∑ a : G.Dart, (yNext f a - (uNext f a - ηPrev f a)) ^ 2) (Finset.mem_univ f₀)
      have hsplit2 := Finset.add_sum_erase Finset.univ
        (fun f ↦ ∑ a : G.Dart, (y' f a - (uNext f a - ηPrev f a)) ^ 2) (Finset.mem_univ f₀)
      have herase : ∑ f ∈ Finset.univ.erase f₀,
          ∑ a : G.Dart, (yNext f a - (uNext f a - ηPrev f a)) ^ 2 =
        ∑ f ∈ Finset.univ.erase f₀,
          ∑ a : G.Dart, (y' f a - (uNext f a - ηPrev f a)) ^ 2 :=
        Finset.sum_congr rfl fun f hf ↦ houter f (Finset.mem_of_mem_erase hf)
          (Finset.ne_of_mem_erase hf)
      linarith
    have ha_split1 := Finset.add_sum_erase Finset.univ
      (fun a : G.Dart ↦ (yNext f₀ a - (uNext f₀ a - ηPrev f₀ a)) ^ 2) (Finset.mem_univ a₀)
    have ha_split2 := Finset.add_sum_erase Finset.univ
      (fun a : G.Dart ↦ (y' f₀ a - (uNext f₀ a - ηPrev f₀ a)) ^ 2) (Finset.mem_univ a₀)
    have ha_erase : ∑ a ∈ Finset.univ.erase a₀,
        (yNext f₀ a - (uNext f₀ a - ηPrev f₀ a)) ^ 2 =
      ∑ a ∈ Finset.univ.erase a₀,
        (y' f₀ a - (uNext f₀ a - ηPrev f₀ a)) ^ 2 :=
      Finset.sum_congr rfl fun a ha ↦ by simp [y', Finset.ne_of_mem_erase ha]
    have ha₀_val : y' f₀ a₀ = b' := by simp [y']
    rw [ha₀_val] at ha_split2
    linarith
  · intro hthr y' hy'
    refine Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
    exact ((sq_sub_le_zero_one_iff (hy f a)).mpr (hthr f a)) (y' f a) (hy' f a)

/-- `thresholdRoundArcFlow uNext ηPrev` achieves the global minimum in `\label{Projj2}`. -/
theorem thresholdRoundArcFlow_isMinOn {V F : Type*} [Fintype V] [Fintype F]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (uNext ηPrev : F → EuclideanSpace ℝ G.Dart) :
    IsMinOn (fun y ↦ ∑ f : F, ‖y f - uNext f + ηPrev f‖ ^ 2) (zeroOneArcFlowSet G)
      (thresholdRoundArcFlow uNext ηPrev) :=
  (centralMcf_y_update_iff_threshold (thresholdRoundArcFlow_mem_zeroOneArcFlowSet uNext ηPrev)).mpr
    fun f a ↦ by
      simp only [thresholdRoundArcFlow_apply]
      split_ifs with h <;> constructor <;> intro hval <;> linarith

/-- **Centralized MCF Fixed-Point Feasibility**: if `(u, w) ∈ mcfRelaxedSigma G O D d`,
`z ∈ spanningTreeIndicatorSet G`, `y ∈ zeroOneArcFlowSet G`, `w = z`, and `u = y`, then `(y, z)`
belongs to `mcfFeasibleSet G O D d` (recovering subtour elimination `\label{eq:MCF_tree_size}`). -/
theorem centralMcf_fixedPoint_feasible {V F : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {O D : F → V} {d : ℕ}
    {u y : F → EuclideanSpace ℝ G.Dart} {w z : EuclideanSpace ℝ G.edgeFinset}
    (hsigma : (u, w) ∈ mcfRelaxedSigma G O D d)
    (hz : z ∈ spanningTreeIndicatorSet G) (hy : y ∈ zeroOneArcFlowSet G)
    (hwz : w = z) (huy : u = y) :
    (y, z) ∈ mcfFeasibleSet G O D d := by
  rw [mem_mcfRelaxedSigma_iff] at hsigma
  rcases hsigma with ⟨-, -, hflow, hact, hhop⟩
  subst hwz huy
  refine ⟨satisfiesSubtourElimination_of_mem_spanningTreeIndicatorSet hz,
    hflow, hact, hhop, hy, fun e ↦ ?_⟩
  rcases hz with ⟨T, _, rfl⟩
  exact spanningTreeVec_zero_or_one G T e

end CentralizedMcf

/-! ### Distributed MCF Decomposition and Consensus (`\label{Q1}`–`\label{dist-end}`) -/

section DistributedMcf

/-- Local agent edge-cost function `f^i(w) = (1 / 2) ∑_{j ∈ N(i)} c_{ij} w_{ij}`. -/
noncomputable def distMcfLocalObj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c w : EuclideanSpace ℝ G.edgeFinset) (i : V) : ℝ :=
  (1 / 2 : ℝ) * ∑ j ∈ G.neighborFinset i,
    if h : s(i, j) ∈ G.edgeFinset then c ⟨s(i, j), h⟩ * w ⟨s(i, j), h⟩ else 0

/-- Definitional unfolding of `distMcfLocalObj`. -/
theorem distMcfLocalObj_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c w : EuclideanSpace ℝ G.edgeFinset) (i : V) :
    distMcfLocalObj G c w i =
      (1 / 2 : ℝ) * ∑ j ∈ G.neighborFinset i,
        if h : s(i, j) ∈ G.edgeFinset then c ⟨s(i, j), h⟩ * w ⟨s(i, j), h⟩ else 0 := by
  unfold distMcfLocalObj; rfl

/-- **Edge-Cost Splitting Identity**: summing `distMcfLocalObj G c w i` over all
vertices `i : V` equals `mcfObjective G c w`. -/
theorem sum_distMcfLocalObj_eq_mcfObjective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c w : EuclideanSpace ℝ G.edgeFinset) :
    ∑ i : V, distMcfLocalObj G c w i = mcfObjective G c w := by
  classical
  let φ : G.edgeFinset → ℝ := fun e ↦ c e * w e
  have hrow : ∀ i : V,
      (∑ j ∈ G.neighborFinset i,
        if h : s(i, j) ∈ G.edgeFinset then φ ⟨s(i, j), h⟩ else 0) =
      ∑ a : G.Dart, if a.fst = i then
        φ ⟨a.edge, SimpleGraph.mem_edgeFinset.mpr a.adj⟩ else 0 := fun i ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j hj ↦ ⟨(i, j), (G.mem_neighborFinset i j).mp hj⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun j₁ _ j₂ _ heq ↦ congrArg (fun a : G.Dart ↦ a.snd) heq)
      (fun a ha ↦ ⟨a.snd, (G.mem_neighborFinset i a.snd).mpr ((Finset.mem_filter.mp ha).2 ▸ a.adj),
        SimpleGraph.Dart.ext _ _ (Prod.ext ((Finset.mem_filter.mp ha).2).symm rfl)⟩)
      (fun j hj ↦ ?_)
    have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp hj
    have he : s(i, j) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    rw [dite_eq_left he]
    rfl
  have hsum_dart : ∑ a : G.Dart, φ ⟨a.edge, SimpleGraph.mem_edgeFinset.mpr a.adj⟩ =
      2 * ∑ e : G.edgeFinset, φ e := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun a : G.Dart ↦ (⟨a.edge, SimpleGraph.mem_edgeFinset.mpr a.adj⟩ : G.edgeFinset))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    let a₀ := edgeCanonicalDart e
    have ha₀_ne : a₀.symm ≠ a₀ := fun heq ↦
      (G.ne_of_adj a₀.adj).symm (congrArg (fun a : G.Dart ↦ a.fst) heq)
    have hfib : Finset.univ.filter
        (fun a : G.Dart ↦ (⟨a.edge, SimpleGraph.mem_edgeFinset.mpr a.adj⟩ : G.edgeFinset) = e) =
        {a₀, a₀.symm} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff,
        Finset.mem_insert, Finset.mem_singleton]
      rw [← edgeCanonicalDart_edge e, SimpleGraph.dart_edge_eq_iff]
    rw [hfib, Finset.sum_pair ha₀_ne.symm]
    have he₀ : (⟨a₀.edge, SimpleGraph.mem_edgeFinset.mpr a₀.adj⟩ : G.edgeFinset) = e :=
      Subtype.ext (edgeCanonicalDart_edge e)
    have he₁ : (⟨a₀.symm.edge, SimpleGraph.mem_edgeFinset.mpr a₀.symm.adj⟩ : G.edgeFinset) = e :=
      Subtype.ext ((SimpleGraph.Dart.edge_symm a₀).trans (edgeCanonicalDart_edge e))
    rw [he₀, he₁]
  dsimp only [φ] at hrow
  simp_rw [distMcfLocalObj_def]
  rw [← Finset.mul_sum]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum_dart, mcfObjective_def, φ]
  ring

/-- Agent `i`'s incident edge-activation constraint `(u_{ij}^f)^i + (u_{ji}^f)^i ≤ (w_{ij})^i`
for all `j ∈ N(i)` and `f ∈ F` (Section 3.3, lines 581–584). -/
def IsDistMcfIncidentActivation {V F : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) (ui : F → EuclideanSpace ℝ G.Dart)
    (wi : EuclideanSpace ℝ G.edgeFinset) : Prop :=
  ∀ (f : F) (j : V) (hj : G.Adj i j),
    ui f ⟨(i, j), hj⟩ + ui f ⟨(j, i), hj.symm⟩ ≤
      wi ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hj⟩

/-- Characterization of `IsDistMcfIncidentActivation`. -/
@[simp, grind =] theorem isDistMcfIncidentActivation_iff {V F : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {i : V}
    {ui : F → EuclideanSpace ℝ G.Dart} {wi : EuclideanSpace ℝ G.edgeFinset} :
    IsDistMcfIncidentActivation G i ui wi ↔
      ∀ (f : F) (j : V) (hj : G.Adj i j),
        ui f ⟨(i, j), hj⟩ + ui f ⟨(j, i), hj.symm⟩ ≤
          wi ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hj⟩ := by
  unfold IsDistMcfIncidentActivation; rfl

/-- Local constraint set `Σ^i` for agent `i ∈ V` in distributed MCF ADMM (`\label{12}`–`\label{QQ}`,
Section 3.3, line 592). -/
def distMcfLocalSigma {V F : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (O D : F → V) (d : ℕ) (i : V) :
    Set ((F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset) :=
  { p | (∀ f, p.1 f ∈ unitCube G.Dart) ∧
    p.2 ∈ unitCube G.edgeFinset ∧
    IsMcfFlowConservation G O D p.1 ∧
    IsDistMcfIncidentActivation G i p.1 p.2 ∧
    IsMcfHopBound G d p.1 }

/-- Membership characterization for `distMcfLocalSigma`. -/
@[simp, grind =] theorem mem_distMcfLocalSigma_iff {V F : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {O D : F → V} {d : ℕ} {i : V}
    {p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset} :
    p ∈ distMcfLocalSigma G O D d i ↔
      (∀ f, p.1 f ∈ unitCube G.Dart) ∧
        p.2 ∈ unitCube G.edgeFinset ∧
        IsMcfFlowConservation G O D p.1 ∧
        IsDistMcfIncidentActivation G i p.1 p.2 ∧
        IsMcfHopBound G d p.1 := by
  unfold distMcfLocalSigma; rfl

/-- Each agent's local constraint set `distMcfLocalSigma G O D d i` is convex over `ℝ`. -/
theorem convex_distMcfLocalSigma {V F : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O D : F → V) (d : ℕ) (i : V) :
    Convex ℝ (distMcfLocalSigma G O D d i) := by
  rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ a b ha hb hab
  rw [mem_distMcfLocalSigma_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hu₁, hw₁, hflow₁, hact₁, hhop₁⟩
  rcases h₂ with ⟨hu₂, hw₂, hflow₂, hact₂, hhop₂⟩
  refine ⟨fun f ↦ convex_unitCube G.Dart (hu₁ f) (hu₂ f) ha hb hab,
    convex_unitCube G.edgeFinset hw₁ hw₂ ha hb hab, ?_, ?_, ?_⟩
  · intro f v
    have hite : ∀ {P : Prop} [Decidable P] (x y : ℝ),
        (if P then a * x + b * y else 0) = a * (if P then x else 0) + b * (if P then y else 0) :=
      fun x y ↦ by split_ifs <;> ring
    have hlin : dartInflowMinusOutflow G (a • u₁ f + b • u₂ f) v =
        a * dartInflowMinusOutflow G (u₁ f) v + b * dartInflowMinusOutflow G (u₂ f) v := by
      simp only [dartInflowMinusOutflow_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hite, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
    rw [hlin, hflow₁ f v, hflow₂ f v]
    calc a * mcfDemandRhs O D f v + b * mcfDemandRhs O D f v
        = (a + b) * mcfDemandRhs O D f v := by ring
      _ = mcfDemandRhs O D f v := by rw [hab, one_mul]
  · intro f j hj
    simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Prod.smul_snd, Prod.snd_add]
    calc a * u₁ f ⟨(i, j), hj⟩ + b * u₂ f ⟨(i, j), hj⟩ +
          (a * u₁ f ⟨(j, i), hj.symm⟩ + b * u₂ f ⟨(j, i), hj.symm⟩)
        = a * (u₁ f ⟨(i, j), hj⟩ + u₁ f ⟨(j, i), hj.symm⟩) +
            b * (u₂ f ⟨(i, j), hj⟩ + u₂ f ⟨(j, i), hj.symm⟩) := by ring
      _ ≤ a * w₁ ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hj⟩ +
            b * w₂ ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hj⟩ :=
          add_le_add (mul_le_mul_of_nonneg_left (hact₁ f j hj) ha)
            (mul_le_mul_of_nonneg_left (hact₂ f j hj) hb)
  · intro f
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ e' : G.Dart, u₁ f e' + b * ∑ e' : G.Dart, u₂ f e'
        ≤ a * (d : ℝ) + b * (d : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (hhop₁ f) ha)
            (mul_le_mul_of_nonneg_left (hhop₂ f) hb)
      _ = (a + b) * (d : ℝ) := by ring
      _ = (d : ℝ) := by rw [hab, one_mul]

/-- Local primal subproblem objective for agent `i` in distributed MCF ADMM (`\label{dist-start}`,
Section 3.3, lines 604–611). -/
noncomputable def distMcfSubproblemObj {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : EuclideanSpace ℝ G.edgeFinset) (ρ : ℝ)
    (zPrev μPrev ξPrev : V → EuclideanSpace ℝ G.edgeFinset)
    (wPrev : V → EuclideanSpace ℝ G.edgeFinset)
    (yPrev ηPrev νPrev uPrev : V → F → EuclideanSpace ℝ G.Dart) (i : V)
    (p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset) : ℝ :=
  distMcfLocalObj G c p.2 i +
    (ρ / 2) * ‖zPrev i - p.2 + μPrev i‖ ^ 2 +
    (ρ / 2) * ∑ f : F, ‖yPrev i f - p.1 f + ηPrev i f‖ ^ 2 +
    (∑ f : F, ⟪νPrev i f, p.1 f⟫_ℝ) +
    ρ * ∑ j ∈ G.neighborFinset i, ∑ f : F,
      ‖p.1 f - (1 / 2 : ℝ) • (uPrev i f + uPrev j f)‖ ^ 2 +
    ⟪ξPrev i, p.2⟫_ℝ +
    ρ * ∑ j ∈ G.neighborFinset i, ‖p.2 - (1 / 2 : ℝ) • (wPrev i + wPrev j)‖ ^ 2

/-- For `0 ≤ ρ`, `distMcfSubproblemObj` is convex on `distMcfLocalSigma G O D d i`. -/
theorem convexOn_distMcfSubproblemObj {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O D : F → V) (d : ℕ)
    (c : EuclideanSpace ℝ G.edgeFinset) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (zPrev μPrev ξPrev wPrev : V → EuclideanSpace ℝ G.edgeFinset)
    (yPrev ηPrev νPrev uPrev : V → F → EuclideanSpace ℝ G.Dart) (i : V) :
    ConvexOn ℝ (distMcfLocalSigma G O D d i)
      (distMcfSubproblemObj G c ρ zPrev μPrev ξPrev wPrev yPrev ηPrev νPrev uPrev i) := by
  have hconvS := convex_distMcfLocalSigma G O D d i
  have h1 : ConvexOn ℝ (distMcfLocalSigma G O D d i)
      (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
        distMcfLocalObj G c p.2 i) := by
    refine ⟨hconvS, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    have hite : ∀ {P : Prop} [Decidable P] (x y : ℝ),
        (if P then a * x + b * y else 0) = a * (if P then x else 0) + b * (if P then y else 0) :=
      fun x y ↦ by split_ifs <;> ring
    simp only [distMcfLocalObj_def, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hsum : ∑ j ∈ G.neighborFinset i,
        (if h : s(i, j) ∈ G.edgeFinset then
          c ⟨s(i, j), h⟩ * (a * p₁.2 ⟨s(i, j), h⟩ + b * p₂.2 ⟨s(i, j), h⟩) else 0) =
        a * ∑ j ∈ G.neighborFinset i,
          (if h : s(i, j) ∈ G.edgeFinset then c ⟨s(i, j), h⟩ * p₁.2 ⟨s(i, j), h⟩ else 0) +
        b * ∑ j ∈ G.neighborFinset i,
          (if h : s(i, j) ∈ G.edgeFinset then c ⟨s(i, j), h⟩ * p₂.2 ⟨s(i, j), h⟩ else 0) := by
      have hterm : ∀ j : V,
          (if h : s(i, j) ∈ G.edgeFinset then
            c ⟨s(i, j), h⟩ * (a * p₁.2 ⟨s(i, j), h⟩ + b * p₂.2 ⟨s(i, j), h⟩) else 0) =
          a * (if h : s(i, j) ∈ G.edgeFinset then c ⟨s(i, j), h⟩ * p₁.2 ⟨s(i, j), h⟩ else 0) +
          b * (if h : s(i, j) ∈ G.edgeFinset then c ⟨s(i, j), h⟩ * p₂.2 ⟨s(i, j), h⟩ else 0) :=
        fun j ↦ by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]; ring_nf; exact le_rfl
  have h2 : ConvexOn ℝ (distMcfLocalSigma G O D d i)
      (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
        (ρ / 2) * ‖zPrev i - p.2 + μPrev i‖ ^ 2) := by
    have hrewrite :
        (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
          ‖zPrev i - p.2 + μPrev i‖ ^ 2) =
        fun p ↦ ‖(zPrev i + μPrev i) - LinearMap.snd ℝ (F → EuclideanSpace ℝ G.Dart)
          (EuclideanSpace ℝ G.edgeFinset) p‖ ^ 2 := by
      ext p; simp only [LinearMap.snd_apply]; exact congrArg (fun v ↦ ‖v‖ ^ 2) (by abel)
    have hbase : ConvexOn ℝ (distMcfLocalSigma G O D d i)
        (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
          ‖zPrev i - p.2 + μPrev i‖ ^ 2) := by
      rw [hrewrite]
      exact convexOn_quad_elem hconvS
        (LinearMap.snd ℝ (F → EuclideanSpace ℝ G.Dart) (EuclideanSpace ℝ G.edgeFinset))
        (zPrev i + μPrev i)
    exact hbase.smul (by positivity)
  have h3 : ConvexOn ℝ (distMcfLocalSigma G O D d i)
      (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
        (ρ / 2) * ∑ f : F, ‖yPrev i f - p.1 f + ηPrev i f‖ ^ 2) := by
    have hsumU : ConvexOn ℝ (distMcfLocalSigma G O D d i)
        (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
          ∑ f : F, ‖yPrev i f - p.1 f + ηPrev i f‖ ^ 2) := by
      refine convexOn_finset_sum hconvS fun f _ ↦ ?_
      have hrewrite :
          (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
            ‖yPrev i f - p.1 f + ηPrev i f‖ ^ 2) =
          fun p ↦ ‖(yPrev i f + ηPrev i f) -
            ((LinearMap.proj f).comp (LinearMap.fst ℝ (F → EuclideanSpace ℝ G.Dart)
              (EuclideanSpace ℝ G.edgeFinset))) p‖ ^ 2 := by
        ext p; simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.proj_apply]
        exact congrArg (fun v ↦ ‖v‖ ^ 2) (by abel)
      rw [hrewrite]
      exact convexOn_quad_elem hconvS
        ((LinearMap.proj f).comp (LinearMap.fst ℝ (F → EuclideanSpace ℝ G.Dart)
          (EuclideanSpace ℝ G.edgeFinset)))
        (yPrev i f + ηPrev i f)
    exact hsumU.smul (by positivity)
  have h4 : ConvexOn ℝ (distMcfLocalSigma G O D d i)
      (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
        ∑ f : F, ⟪νPrev i f, p.1 f⟫_ℝ) := by
    refine ⟨hconvS, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, inner_add_right,
      inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul, le_rfl]
  have h5 : ConvexOn ℝ (distMcfLocalSigma G O D d i)
      (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
        ρ * ∑ j ∈ G.neighborFinset i, ∑ f : F,
          ‖p.1 f - (1 / 2 : ℝ) • (uPrev i f + uPrev j f)‖ ^ 2) := by
    have hsumJF : ConvexOn ℝ (distMcfLocalSigma G O D d i)
        (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
          ∑ j ∈ G.neighborFinset i, ∑ f : F,
            ‖p.1 f - (1 / 2 : ℝ) • (uPrev i f + uPrev j f)‖ ^ 2) := by
      refine convexOn_finset_sum hconvS fun j _ ↦ convexOn_finset_sum hconvS fun f _ ↦ ?_
      have hrewrite :
          (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
            ‖p.1 f - (1 / 2 : ℝ) • (uPrev i f + uPrev j f)‖ ^ 2) =
          fun p ↦ ‖((1 / 2 : ℝ) • (uPrev i f + uPrev j f)) -
            ((LinearMap.proj f).comp (LinearMap.fst ℝ (F → EuclideanSpace ℝ G.Dart)
              (EuclideanSpace ℝ G.edgeFinset))) p‖ ^ 2 := by
        ext p
        simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.proj_apply]
        rw [norm_sub_rev]
      rw [hrewrite]
      exact convexOn_quad_elem hconvS
        ((LinearMap.proj f).comp (LinearMap.fst ℝ (F → EuclideanSpace ℝ G.Dart)
          (EuclideanSpace ℝ G.edgeFinset)))
        ((1 / 2 : ℝ) • (uPrev i f + uPrev j f))
    exact hsumJF.smul hρ
  have h6 : ConvexOn ℝ (distMcfLocalSigma G O D d i)
      (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
        ⟪ξPrev i, p.2⟫_ℝ) := by
    refine ⟨hconvS, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    simp only [Prod.snd_add, Prod.smul_snd, inner_add_right, inner_smul_right, smul_eq_mul, le_rfl]
  have h7 : ConvexOn ℝ (distMcfLocalSigma G O D d i)
      (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
        ρ * ∑ j ∈ G.neighborFinset i, ‖p.2 - (1 / 2 : ℝ) • (wPrev i + wPrev j)‖ ^ 2) := by
    have hsumJ : ConvexOn ℝ (distMcfLocalSigma G O D d i)
        (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
          ∑ j ∈ G.neighborFinset i, ‖p.2 - (1 / 2 : ℝ) • (wPrev i + wPrev j)‖ ^ 2) := by
      refine convexOn_finset_sum hconvS fun j _ ↦ ?_
      have hrewrite :
          (fun p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset ↦
            ‖p.2 - (1 / 2 : ℝ) • (wPrev i + wPrev j)‖ ^ 2) =
          fun p ↦ ‖((1 / 2 : ℝ) • (wPrev i + wPrev j)) -
            LinearMap.snd ℝ (F → EuclideanSpace ℝ G.Dart)
              (EuclideanSpace ℝ G.edgeFinset) p‖ ^ 2 := by
        ext p; simp only [LinearMap.snd_apply]; rw [norm_sub_rev]
      rw [hrewrite]
      exact convexOn_quad_elem hconvS
        (LinearMap.snd ℝ (F → EuclideanSpace ℝ G.Dart) (EuclideanSpace ℝ G.edgeFinset))
        ((1 / 2 : ℝ) • (wPrev i + wPrev j))
    exact hsumJ.smul hρ
  have hrew : distMcfSubproblemObj G c ρ zPrev μPrev ξPrev wPrev yPrev ηPrev νPrev uPrev i =
      fun p ↦ ((((((distMcfLocalObj G c p.2 i +
        (ρ / 2) * ‖zPrev i - p.2 + μPrev i‖ ^ 2) +
        (ρ / 2) * ∑ f : F, ‖yPrev i f - p.1 f + ηPrev i f‖ ^ 2) +
        (∑ f : F, ⟪νPrev i f, p.1 f⟫_ℝ)) +
        ρ * ∑ j ∈ G.neighborFinset i, ∑ f : F,
          ‖p.1 f - (1 / 2 : ℝ) • (uPrev i f + uPrev j f)‖ ^ 2) +
        ⟪ξPrev i, p.2⟫_ℝ) +
        ρ * ∑ j ∈ G.neighborFinset i, ‖p.2 - (1 / 2 : ℝ) • (wPrev i + wPrev j)‖ ^ 2) := by
    ext p; unfold distMcfSubproblemObj; rfl
  rw [hrew]
  exact (((((h1.add h2).add h3).add h4).add h5).add h6).add h7

/-- **Consensus Aggregation from Local `Σ^i` to Global `Σ`**: if all agents agree on a common
iterate `(u, w)` (`∀ i, uᵢ i = u ∧ wᵢ i = w`) and every agent satisfies `(uᵢ i, wᵢ i) ∈ Σ^i`, then
`(u, w) ∈ mcfRelaxedSigma G O D d`. -/
theorem distMcf_consensus_mem_mcfRelaxedSigma {V F : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {O D : F → V} {d : ℕ}
    {uᵢ : V → F → EuclideanSpace ℝ G.Dart} {wᵢ : V → EuclideanSpace ℝ G.edgeFinset}
    {u : F → EuclideanSpace ℝ G.Dart} {w : EuclideanSpace ℝ G.edgeFinset}
    (hcons : ∀ i : V, uᵢ i = u ∧ wᵢ i = w)
    (hloc : ∀ i : V, (uᵢ i, wᵢ i) ∈ distMcfLocalSigma G O D d i) :
    (u, w) ∈ mcfRelaxedSigma G O D d := by
  by_cases hne : Nonempty V
  · obtain ⟨i₀⟩ := hne
    obtain ⟨hu₀, hw₀⟩ := hcons i₀
    have hloc₀ := (mem_distMcfLocalSigma_iff).mp (hloc i₀)
    rcases hloc₀ with ⟨hu_cube, hw_cube, hflow, -, hhop⟩
    rw [hu₀] at hu_cube hflow hhop
    rw [hw₀] at hw_cube
    refine (mem_mcfRelaxedSigma_iff).mpr ⟨hu_cube, hw_cube, hflow, fun f a e hea ↦ ?_, hhop⟩
    have hadj : G.Adj a.fst a.snd := a.adj
    obtain ⟨hui, hwi⟩ := hcons a.fst
    have hact_fst := ((mem_distMcfLocalSigma_iff).mp (hloc a.fst)).2.2.2.1 f a.snd hadj
    rw [hui, hwi] at hact_fst
    have he_eq : (⟨s(a.fst, a.snd), SimpleGraph.mem_edgeFinset.mpr hadj⟩ : G.edgeFinset) = e :=
      Subtype.ext hea.symm
    rw [he_eq] at hact_fst
    exact hact_fst
  · have hV : IsEmpty V := not_nonempty_iff.mp hne
    refine (mem_mcfRelaxedSigma_iff).mpr
      ⟨fun _ a ↦ (hV.false a.fst).elim, fun e ↦ (hV.false e.1.out.1).elim,
        fun _ i ↦ (hV.false i).elim, fun _ a ↦ (hV.false a.fst).elim, fun f ↦ ?_⟩
    have hempty : IsEmpty G.Dart := ⟨fun a ↦ hV.false a.fst⟩
    simp

/-- **Distributed MCF Fixed-Point Feasibility**: at any consensus fixed point where each agent's
`(uᵢ i, wᵢ i) ∈ distMcfLocalSigma G O D d i` coincides with `(zᵢ i, yᵢ i)` for tree-indicator
`zᵢ i` and `{0, 1}` flow `yᵢ i`, every agent's iterate `(yᵢ i, zᵢ i)` is feasible for
`(eq:MCF)`. -/
theorem distMcf_consensus_fixedPoint_feasible {V F : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {O D : F → V} {d : ℕ}
    {uᵢ yᵢ : V → F → EuclideanSpace ℝ G.Dart} {wᵢ zᵢ : V → EuclideanSpace ℝ G.edgeFinset}
    {u : F → EuclideanSpace ℝ G.Dart} {w : EuclideanSpace ℝ G.edgeFinset}
    (hcons : ∀ i : V, uᵢ i = u ∧ wᵢ i = w)
    (hloc : ∀ i : V, (uᵢ i, wᵢ i) ∈ distMcfLocalSigma G O D d i)
    (hwz : ∀ i : V, wᵢ i = zᵢ i) (huy : ∀ i : V, uᵢ i = yᵢ i)
    (hz : ∀ i : V, zᵢ i ∈ spanningTreeIndicatorSet G)
    (hy : ∀ i : V, yᵢ i ∈ zeroOneArcFlowSet G) (i : V) :
    (yᵢ i, zᵢ i) ∈ mcfFeasibleSet G O D d := by
  have hsigma := distMcf_consensus_mem_mcfRelaxedSigma hcons hloc
  obtain ⟨hui, hwi⟩ := hcons i
  rw [← hui, huy i] at hsigma
  rw [← hwi, hwz i] at hsigma
  exact centralMcf_fixedPoint_feasible hsigma (hz i) (hy i) rfl rfl

end DistributedMcf

/-! ### Percentage Optimality Gap and `K_3` Consensus Witness -/

section OptimalityGapAndWitness

/-- Percentage optimality gap `Gap = (ADMM Obj / Gurobi Obj - 1) * 100` (`\label{gap}`, Section 4,
line 645). -/
noncomputable def admmOptimalityGap (admmObj gurobiObj : ℝ) : ℝ :=
  (admmObj / gurobiObj - 1) * 100

/-- Definitional unfolding of `admmOptimalityGap`. -/
theorem admmOptimalityGap_def (admmObj gurobiObj : ℝ) :
    admmOptimalityGap admmObj gurobiObj = (admmObj / gurobiObj - 1) * 100 := by
  unfold admmOptimalityGap; rfl

/-- When `0 < gurobiObj ≤ admmObj`, the percentage optimality gap is nonnegative. -/
theorem admmOptimalityGap_nonneg_of_le {admmObj gurobiObj : ℝ}
    (hpos : 0 < gurobiObj) (hle : gurobiObj ≤ admmObj) :
    0 ≤ admmOptimalityGap admmObj gurobiObj := by
  rw [admmOptimalityGap_def]
  have hdiv : 1 ≤ admmObj / gurobiObj := (one_le_div hpos).mpr hle
  linarith

/-- For `gurobiObj ≠ 0`, `admmOptimalityGap admmObj gurobiObj = 0` holds if and only if
`admmObj = gurobiObj`. -/
theorem admmOptimalityGap_eq_zero_iff {admmObj gurobiObj : ℝ} (hne : gurobiObj ≠ 0) :
    admmOptimalityGap admmObj gurobiObj = 0 ↔ admmObj = gurobiObj := by
  rw [admmOptimalityGap_def, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0), sub_eq_zero,
    div_eq_one_iff_eq hne]

/-- Concrete non-vacuity witness on `K_3` (`⊤ : SimpleGraph (Fin 3)`) verifying the distributed
edge-cost splitting identity, consensus fixed-point feasibility for `(eq:MCF)`, and
zero optimality gap relative to the global optimum `5`. -/
theorem exists_fin_three_mcf_admm_consensus_witness :
    ∃ (y_star : Unit → EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).Dart),
      let G : SimpleGraph (Fin 3) := ⊤
      let O : Unit → Fin 3 := fun _ ↦ 0
      let D : Unit → Fin 3 := fun _ ↦ 2
      let c : EuclideanSpace ℝ G.edgeFinset :=
        edgeWeightVec G (fun e ↦ (SimpleGraph.triangleEdgeCost e : ℝ))
      let z_star : EuclideanSpace ℝ G.edgeFinset :=
        spanningTreeVec G SimpleGraph.suboptSpanningTreeFinThree
      (∑ i : Fin 3, distMcfLocalObj G c z_star i = mcfObjective G c z_star) ∧
      (∀ i : Fin 3, (y_star, z_star) ∈ distMcfLocalSigma G O D 1 i) ∧
      (y_star, z_star) ∈ mcfFeasibleSet G O D 1 ∧
      admmOptimalityGap (mcfObjective G c z_star) 5 = 0 := by
  obtain ⟨y_star, hT_star, hfeas_star, -, -, -⟩ := exists_fin_three_hop_mcf_witness
  let G : SimpleGraph (Fin 3) := ⊤
  let O : Unit → Fin 3 := fun _ ↦ 0
  let D : Unit → Fin 3 := fun _ ↦ 2
  let c : EuclideanSpace ℝ G.edgeFinset :=
    edgeWeightVec G (fun e ↦ (SimpleGraph.triangleEdgeCost e : ℝ))
  let z_star : EuclideanSpace ℝ G.edgeFinset :=
    spanningTreeVec G SimpleGraph.suboptSpanningTreeFinThree
  rcases hfeas_star with ⟨-, hflow, hact, hhop, hy01, hz01⟩
  have hloc : ∀ i : Fin 3, (y_star, z_star) ∈ distMcfLocalSigma G O D 1 i := fun i ↦ by
    refine (mem_distMcfLocalSigma_iff).mpr ⟨fun f a ↦ ?_, fun e ↦ ?_, hflow, fun f j hj ↦ ?_, hhop⟩
    · rcases hy01 f a with h | h <;> simp [h]
    · rcases hz01 e with h | h
      · dsimp only [z_star]; rw [h]; norm_num
      · dsimp only [z_star]; rw [h]; norm_num
    · exact hact f ⟨(i, j), hj⟩ ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hj⟩ rfl
  have hfixed := distMcf_consensus_fixedPoint_feasible (uᵢ := fun _ ↦ y_star)
    (wᵢ := fun _ ↦ z_star) (yᵢ := fun _ ↦ y_star) (zᵢ := fun _ ↦ z_star)
    (fun _ ↦ ⟨rfl, rfl⟩) hloc (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ ⟨SimpleGraph.suboptSpanningTreeFinThree, hT_star, rfl⟩) (fun _ ↦ hy01) 0
  have hcost : mcfObjective G c z_star = 5 := by
    rw [mcfObjective_edgeWeightVec_spanningTreeVec G _ hT_star.1,
      SimpleGraph.suboptSpanningTreeFinThree_def, Finset.sum_pair (by decide)]
    norm_num [SimpleGraph.triangleEdgeCost_apply]
  refine ⟨y_star, sum_distMcfLocalObj_eq_mcfObjective G c z_star, hloc, hfixed, ?_⟩
  rw [hcost, admmOptimalityGap_eq_zero_iff (by norm_num)]

end OptimalityGapAndWitness

end Papers.arxiv_2508_11078

end
