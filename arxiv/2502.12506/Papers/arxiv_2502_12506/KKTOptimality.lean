module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuang-liang Zhang, Yun-cheng Liu, Nan-jing
   Huang, "Approximate solutions in multiobjective interval-valued optimization problems:
   Existence theorems and optimality conditions", arXiv:2502.12506 (v1),
   https://arxiv.org/abs/2502.12506v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeNormalCalculus
public import Papers.arxiv_2502_12506.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# KKT Necessary and Sufficient Optimality Conditions for Approximate Solutions of MIOP

This module formalizes the constraint qualification, normal cone inclusion, and KKT necessary and
sufficient optimality conditions from Section 4 of Zhang, Liu, and Huang (`arXiv:2502.12506v1`):

1. **Active index set and Basic Constraint Qualification**: `activeIndices` and `HoldsBCQ`.
2. **Normal cone inclusion under BCQ**: `clarkeNormalCone_feasibleSet_subset_cone` and
   `mem_clarkeNormalCone_feasibleSet_iff_exists_mul`.
3. **KKT necessary optimality conditions**: `IsApproxKKTPoint`, `kkt_necessary_weakEpsMinimalSet`,
   `IsKKTPoint`, `kkt_necessary_weakMinimalSet`, `kkt_necessary_weakMinimalSet_unconstrained`,
   `IsEpsQuasiKKTPoint`, and `kkt_necessary_weakEpsQuasiMinimalSet`.
4. **Generalized convexity and KKT sufficient condition**: `IsGeneralizedConvexAt` and
   `mem_weakEpsQuasiMinimalSet_of_isEpsQuasiKKTPoint`.

## Main declarations

* `activeIndices`, `HoldsBCQ`, `clarkeNormalCone_feasibleSet_subset_cone`,
  `mem_clarkeNormalCone_feasibleSet_iff_exists_mul`.
* `IsApproxKKTPoint`, `kkt_necessary_weakEpsMinimalSet`, `IsKKTPoint`,
  `kkt_necessary_weakMinimalSet`, `kkt_necessary_weakMinimalSet_unconstrained`.
* `IsEpsQuasiKKTPoint`, `kkt_necessary_weakEpsQuasiMinimalSet`, `IsGeneralizedConvexAt`,
  `mem_weakEpsQuasiMinimalSet_of_isEpsQuasiKKTPoint`.

## Source correspondence

Anchored to `main.tex`:

* `\label{de4.1}` (Definition 4.1) -> `activeIndices`, `HoldsBCQ`.
* `\label{le4.1}` (Lemma 4.1) -> `clarkeNormalCone_feasibleSet_subset_cone`,
  `mem_clarkeNormalCone_feasibleSet_iff_exists_mul`.
* `\label{th4.1}` (Theorem 4.1) -> `IsApproxKKTPoint`, `kkt_necessary_weakEpsMinimalSet`.
* `\label{th4.2}`, `\label{re4.2}` (Theorem 4.2, Remark 4.2) -> `IsKKTPoint`,
  `kkt_necessary_weakMinimalSet`, `kkt_necessary_weakMinimalSet_unconstrained`.
* `\label{co4.1}` (Corollary 4.1) -> `IsEpsQuasiKKTPoint`,
  `kkt_necessary_weakEpsQuasiMinimalSet`.
* `\label{de4.2}`, `\label{th4.3}` (Definition 4.2, Theorem 4.3) -> `IsGeneralizedConvexAt`,
  `mem_weakEpsQuasiMinimalSet_of_isEpsQuasiKKTPoint`.

## Formalization Notes

Remark 4.1(i) (`main.tex:518-519`) states that BCQ at `u_bar` implies nonemptiness of
`activeIndices g u_bar`, which fails at strict interior points (`activeIndices g u_bar = ∅`).
`clarkeNormalCone_feasibleSet_subset_cone` includes `(activeIndices g u_bar).Nonempty`, whereas
`mem_clarkeNormalCone_feasibleSet_iff_exists_mul` and downstream KKT results hold without it
(setting `μ = 0` at interior points). See `README.md#formalization-notes`.

All results are proved unconditionally under standard Lean axioms.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise IntervalCalculus InnerProductSpace

namespace Papers.arxiv_2502_12506

/-! ### Active Constraints and Basic Constraint Qualification (Definition 4.1) -/

section BCQ

variable {H J : Type*}

/-- The active constraint index set `I(u) = {j : J | g j u = 0}` at `u`. -/
def activeIndices (g : J → H → ℝ) (u : H) : Set J := {j : J | g j u = 0}

/-- Definitional unfolding of `activeIndices`. -/
theorem activeIndices_def (g : J → H → ℝ) (u : H) :
    activeIndices g u = {j : J | g j u = 0} := rfl

/-- Membership characterization for `activeIndices`. -/
@[simp, grind =]
theorem mem_activeIndices_iff {g : J → H → ℝ} {u : H} {j : J} :
    j ∈ activeIndices g u ↔ g j u = 0 := Iff.rfl

/-- Basic Constraint Qualification (Definition 4.1): `HoldsBCQ g u_bar` means
`u_bar ∈ feasibleSet g` and there is no nonzero `μ : J → ℝ` supported on
`activeIndices g u_bar` with `μ j ≥ 0` and subgradients `ξ j ∈ ∂^0 g_j(u_bar)` such that
`∑ j : J, μ j • ξ j = 0`. -/
def HoldsBCQ [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]
    (g : J → H → ℝ) (u_bar : H) : Prop :=
  u_bar ∈ feasibleSet g ∧
    ¬ ∃ (μ : J → ℝ) (ξ : J → H),
      (∀ j, 0 ≤ μ j) ∧
      (∃ j, μ j ≠ 0) ∧
      (∀ j, j ∉ activeIndices g u_bar → μ j = 0) ∧
      (∀ j ∈ activeIndices g u_bar, ξ j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) u_bar) ∧
      (∑ j : J, μ j • ξ j) = 0

/-- Definitional unfolding of `HoldsBCQ`. -/
theorem holdsBCQ_def [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]
    (g : J → H → ℝ) (u_bar : H) :
    HoldsBCQ g u_bar ↔
      u_bar ∈ feasibleSet g ∧
        ¬ ∃ (μ : J → ℝ) (ξ : J → H),
          (∀ j, 0 ≤ μ j) ∧
          (∃ j, μ j ≠ 0) ∧
          (∀ j, j ∉ activeIndices g u_bar → μ j = 0) ∧
          (∀ j ∈ activeIndices g u_bar, ξ j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) u_bar) ∧
          (∑ j : J, μ j • ξ j) = 0 :=
  Iff.rfl

/-- If `HoldsBCQ g u_bar` holds, then `u_bar` belongs to `feasibleSet g`. -/
theorem HoldsBCQ.mem_feasibleSet [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]
    {g : J → H → ℝ} {u_bar : H} (h : HoldsBCQ g u_bar) : u_bar ∈ feasibleSet g := h.1

end BCQ

/-! ### Private Helpers for Convex Hulls of Indexed Unions and Exact Penalization -/

section Helpers

private lemma isLocallyLipschitzAt_smul_real {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {x : E} (hf : VariationalAnalysis.IsLocallyLipschitzAt f x)
    (c : ℝ) : VariationalAnalysis.IsLocallyLipschitzAt (c • f) x := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, U, hU, fun y hy z hz ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  calc |c| * |f y - f z| ≤ |c| * (K * ‖y - z‖) :=
        mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)
    _ = (|c| * K) * ‖y - z‖ := by ring

private lemma isLocallyLipschitzAt_finset_sup' {E ι : Type*} [SeminormedAddCommGroup E]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ s.sup' hs (fun i ↦ f i y)) x := by
  classical
  let _ : Nonempty {i : ι // i ∈ s} := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  choose K hK U hU hlip using fun p : {i : ι // i ∈ s} ↦ hf p.1 p.2
  let Kmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : {i : ι // i ∈ s} ↦ K p)
  have hKmax : 0 ≤ Kmax :=
    le_trans (hK ⟨hs.choose, hs.choose_spec⟩) (Finset.le_sup' K (Finset.mem_univ _))
  refine ⟨Kmax, hKmax, ⋂ p : {i : ι // i ∈ s}, U p,
    Filter.iInter_mem.2 fun p ↦ hU p, fun y hy z hz ↦ ?_⟩
  have hstep : ∀ a b : E, (∀ p : {i : ι // i ∈ s}, a ∈ U p) →
      (∀ p : {i : ι // i ∈ s}, b ∈ U p) →
      s.sup' hs (fun i ↦ f i a) - s.sup' hs (fun i ↦ f i b) ≤ Kmax * ‖a - b‖ := by
    intro a b ha hb
    rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro i hi
    let p : {i : ι // i ∈ s} := ⟨i, hi⟩
    have h1 := hlip p a (ha p) b (hb p)
    have hdiff : f i a - f i b ≤ Kmax * ‖a - b‖ :=
      (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' K (Finset.mem_univ p)) (norm_nonneg _)))
    have hle : f i b ≤ s.sup' hs (fun j ↦ f j b) := Finset.le_sup' (fun j ↦ f j b) hi
    linarith
  rw [abs_sub_le_iff]
  refine ⟨hstep y z (Set.mem_iInter.1 hy) (Set.mem_iInter.1 hz), ?_⟩
  rw [norm_sub_rev]
  exact hstep z y (Set.mem_iInter.1 hz) (Set.mem_iInter.1 hy)

private lemma isLocallyLipschitzAt_const_real {E : Type*} [SeminormedAddCommGroup E]
    (c : ℝ) (x : E) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun _ : E ↦ c) x :=
  ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩

private lemma mem_convexHull_biUnion_iff {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Finite ι] (s : Finset ι) (C : ι → Set H)
    (hconv : ∀ i ∈ s, Convex ℝ (C i)) (hne : ∀ i ∈ s, (C i).Nonempty) (x : H) :
    x ∈ convexHull ℝ (⋃ i ∈ s, C i) ↔
      ∃ (w : ι → ℝ) (ξ : ι → H),
        (∀ i, 0 ≤ w i) ∧
        (∀ i ∉ s, w i = 0) ∧
        (∑ i ∈ s, w i = 1) ∧
        (∀ i ∈ s, ξ i ∈ C i) ∧
        x = ∑ i ∈ s, w i • ξ i := by
  let := Fintype.ofFinite ι
  classical
  constructor
  · intro hx
    let M : Set H :=
      {y | ∃ (w : ι → ℝ) (ξ : ι → H),
        (∀ i, 0 ≤ w i) ∧ (∀ i ∉ s, w i = 0) ∧ (∑ i ∈ s, w i = 1) ∧
        (∀ i ∈ s, ξ i ∈ C i) ∧ y = ∑ i ∈ s, w i • ξ i}
    have hM_conv : Convex ℝ M := by
      rintro _ ⟨w₁, ξ₁, hw₁0, hw₁out, hw₁1, hξ₁, rfl⟩
        _ ⟨w₂, ξ₂, hw₂0, hw₂out, hw₂1, hξ₂, rfl⟩ a b ha hb hab
      let w : ι → ℝ := fun i ↦ a * w₁ i + b * w₂ i
      let ξ : ι → H := fun i ↦
        if hi : i ∈ s then
          if hw : w i = 0 then (hne i hi).some
          else ((a * w₁ i) / w i) • ξ₁ i + ((b * w₂ i) / w i) • ξ₂ i
        else 0
      refine ⟨w, ξ, fun i ↦ add_nonneg (mul_nonneg ha (hw₁0 i)) (mul_nonneg hb (hw₂0 i)),
        ?_, ?_, ?_, ?_⟩
      · intro i hi
        dsimp [w]
        rw [hw₁out i hi, hw₂out i hi]
        ring
      · dsimp [w]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁1, hw₂1]
        linarith
      · intro i hi
        dsimp [ξ]
        rw [dite_eq_left hi]
        split_ifs with hw0
        · exact (hne i hi).some_mem
        · have hw_pos : 0 < w i := lt_of_le_of_ne
            (add_nonneg (mul_nonneg ha (hw₁0 i)) (mul_nonneg hb (hw₂0 i))) (Ne.symm hw0)
          refine hconv i hi (hξ₁ i hi) (hξ₂ i hi)
            (div_nonneg (mul_nonneg ha (hw₁0 i)) hw_pos.le)
            (div_nonneg (mul_nonneg hb (hw₂0 i)) hw_pos.le) ?_
          rw [← add_div, div_self hw0]
      · have hterm : ∀ i ∈ s,
            a • (w₁ i • ξ₁ i) + b • (w₂ i • ξ₂ i) = w i • ξ i := by
          intro i hi
          dsimp [ξ]
          rw [dite_eq_left hi]
          split_ifs with hw0
          · have h1 : 0 ≤ a * w₁ i := mul_nonneg ha (hw₁0 i)
            have h2 : 0 ≤ b * w₂ i := mul_nonneg hb (hw₂0 i)
            have ha1 : a * w₁ i = 0 := by dsimp [w] at hw0; linarith
            have hb2 : b * w₂ i = 0 := by dsimp [w] at hw0; linarith
            rw [hw0, zero_smul, smul_smul, smul_smul, ha1, hb2, zero_smul, zero_smul, add_zero]
          · simp only [smul_add, smul_smul, mul_comm (w i), div_mul_cancel₀ _ hw0]
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hterm
    have hsub : (⋃ i ∈ s, C i) ⊆ M := by
      rintro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨i₀, hi₀, hyC⟩ := hy
      let w : ι → ℝ := Function.update 0 i₀ 1
      let ξ : ι → H := fun i ↦
        if i = i₀ then y else if hi : i ∈ s then (hne i hi).some else 0
      refine ⟨w, ξ, fun i ↦ ?_, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_⟩
      · dsimp [w]; by_cases h : i = i₀ <;> simp [h]
      · dsimp [w]
        have hne_i : i ≠ i₀ := fun h ↦ hi (h ▸ hi₀)
        simp [hne_i]
      · dsimp [w]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne_i; simp [hne_i]
        · intro hnot; exact False.elim (hnot hi₀)
      · dsimp [ξ]
        by_cases h : i = i₀
        · subst h; simpa using hyC
        · rw [ite_eq_right h, dite_eq_left hi]
          exact (hne i hi).some_mem
      · rw [Finset.sum_eq_single i₀]
        · simp [w, ξ]
        · intro i _ hne_i; simp [w, hne_i]
        · intro hnot; exact False.elim (hnot hi₀)
    exact convexHull_min hsub hM_conv hx
  · rintro ⟨w, ξ, hw0, _, hw1, hξ, rfl⟩
    exact (convex_convexHull ℝ (⋃ i ∈ s, C i)).sum_mem
      (fun i _ ↦ hw0 i) hw1 (fun i hi ↦ subset_convexHull ℝ _ (Set.mem_biUnion hi (hξ i hi)))

private lemma isLocalMin_add_mul_infDist_of_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [ProperSpace H] {S : Set H} (hS_closed : IsClosed S)
    {Φ : H → ℝ} {L : ℝ} (hL_nonneg : 0 ≤ L) {x : H}
    (hΦ_lip : VariationalAnalysis.IsLocallyLipschitzWithAt L Φ x)
    (hxS : x ∈ S) (hmin : ∀ p ∈ S, Φ x ≤ Φ p) :
    IsLocalMin (fun u : H ↦ Φ u + (L + 1) * Metric.infDist u S) x := by
  have hS_ne : S.Nonempty := ⟨x, hxS⟩
  obtain ⟨_, U, hU_nhds, hU_lip⟩ := hΦ_lip
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.1 hU_nhds
  rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
  refine ⟨Metric.ball x (R / 3), Metric.ball_mem_nhds x (by positivity), fun u hu ↦ ?_⟩
  have hu_norm : ‖u - x‖ < R / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  obtain ⟨p, hpS, hp_dist, _⟩ :=
    VariationalAnalysis.exists_mem_innerFrechetNormalCone_of_isClosed hS_closed hS_ne u
  have hp_inf : ‖u - p‖ ≤ ‖u - x‖ := by
    rw [hp_dist, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hxS
  have hp_norm : ‖p - x‖ < R := by
    have htri : ‖p - x‖ ≤ ‖u - p‖ + ‖u - x‖ := by
      rw [norm_sub_rev u p]
      simpa using norm_add_le (p - u) (u - x)
    linarith
  have hu_U : u ∈ U := hR_sub (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have hp_U : p ∈ U := hR_sub (by rw [Metric.mem_ball, dist_eq_norm]; exact hp_norm)
  have hdiff : Φ p - Φ u ≤ L * ‖p - u‖ := (le_abs_self _).trans (hU_lip p hp_U u hu_U)
  have hinf_eq : Metric.infDist u S = ‖p - u‖ := by rw [← hp_dist, norm_sub_rev]
  have hinf_x : Metric.infDist x S = 0 := Metric.infDist_zero_of_mem hxS
  have hΦ_xp : Φ x ≤ Φ p := hmin p hpS
  have hinf_nonneg : 0 ≤ Metric.infDist u S := Metric.infDist_nonneg
  nlinarith

private lemma clarkeGradSubdiff_smul_norm_sub_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x₀ x : H) {c : ℝ} (hc : 0 ≤ c) :
    VariationalAnalysis.clarkeGradSubdiff (fun u : H ↦ c * ‖u - x₀‖) x ⊆
      Metric.closedBall (0 : H) c := by
  intro g hg
  have hlip : VariationalAnalysis.IsLocallyLipschitzWithAt c
      (fun u : H ↦ c * ‖u - x₀‖) x := by
    refine ⟨hc, Set.univ, Filter.univ_mem, fun y _ z _ ↦ ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    calc |‖y - x₀‖ - ‖z - x₀‖| ≤ ‖(y - x₀) - (z - x₀)‖ := abs_norm_sub_norm_le _ _
      _ = ‖y - z‖ := by rw [sub_sub_sub_cancel_right]
  have hnorm : ‖g‖ ≤ c := hlip.norm_le_of_mem_clarkeGradSubdiff hg
  rwa [Metric.mem_closedBall, dist_zero_right]

private lemma ivf_sup_subdiff_to_weights {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype K] [Nonempty K]
    (F : K → H → NonemptyInterval ℝ) (hF : ∀ k, LocallyLipschitz (F k))
    (cCenter cWidth : K → ℝ) (x : H) {g : H}
    (hg : g ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun u : H ↦ (Finset.univ : Finset (K × Fin 2)).sup' Finset.univ_nonempty
        (fun p : K × Fin 2 ↦
          if p.2 = 0 then (F p.1 u).center + cCenter p.1
          else (F p.1 u).width + cWidth p.1)) x) :
    ∃ (lam : K → ℝ) (ξ : K → H),
      (∀ k, 0 ≤ lam k) ∧ (∑ k : K, lam k = 1) ∧
      (∀ k, ξ k ∈ ivfWeakGenGrad (F k) x) ∧ g = ∑ k : K, lam k • ξ k := by
  classical
  let s : Finset (K × Fin 2) := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let f : K × Fin 2 → H → ℝ := fun p u ↦
    if p.2 = 0 then (F p.1 u).center + cCenter p.1 else (F p.1 u).width + cWidth p.1
  have hf_lip : ∀ p ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f p) x := by
    intro p _
    have hcw := NonemptyInterval.locallyLipschitz_iff_center_and_width.1 (hF p.1)
    by_cases hp : p.2 = 0
    · simp only [f, hp, ↓reduceIte]
      have hc_lip := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hcw.1 x
      have hconst : VariationalAnalysis.IsLocallyLipschitzAt (fun _ : H ↦ cCenter p.1) x :=
        ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩
      exact hc_lip.add hconst
    · simp only [f, hp, ↓reduceIte]
      have hw_lip := VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hcw.2 x
      have hconst : VariationalAnalysis.IsLocallyLipschitzAt (fun _ : H ↦ cWidth p.1) x :=
        ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩
      exact hw_lip.add hconst
  have hsub1 := VariationalAnalysis.clarkeGradSubdiff_finset_sup'_subset hs f hf_lip hg
  let I : Finset (K × Fin 2) := s.filter (fun p ↦ f p x = s.sup' hs (fun q ↦ f q x))
  have hsub2 : convexHull ℝ (⋃ p ∈ I, VariationalAnalysis.clarkeGradSubdiff (f p) x) ⊆
      convexHull ℝ (⋃ p ∈ s, ivfWeakGenGrad (F p.1) x) := by
    refine convexHull_mono (Set.iUnion₂_mono' fun p hp ↦ ⟨p, Finset.mem_of_mem_filter p hp, ?_⟩)
    by_cases hp2 : p.2 = 0
    · have heq : f p = (fun u ↦ (F p.1 u).center) + (fun _ ↦ cCenter p.1) := by
        ext u; simp [f, hp2]
      rw [heq]
      have hadd := VariationalAnalysis.clarkeGradSubdiff_add_subset
        (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
          (NonemptyInterval.locallyLipschitz_iff_center_and_width.1 (hF p.1)).1 x)
        (isLocallyLipschitzAt_const_real (cCenter p.1) x)
      intro v hv
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Set.mem_add.1 (hadd hv)
      rw [VariationalAnalysis.clarkeGradSubdiff_const, Set.mem_singleton_iff] at hv₂
      rw [hv₂, add_zero]
      exact clarkeGradSubdiff_center_subset_ivfWeakGenGrad (F p.1) x hv₁
    · have heq : f p = (fun u ↦ (F p.1 u).width) + (fun _ ↦ cWidth p.1) := by
        ext u; simp [f, hp2]
      rw [heq]
      have hadd := VariationalAnalysis.clarkeGradSubdiff_add_subset
        (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
          (NonemptyInterval.locallyLipschitz_iff_center_and_width.1 (hF p.1)).2 x)
        (isLocallyLipschitzAt_const_real (cWidth p.1) x)
      intro v hv
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Set.mem_add.1 (hadd hv)
      rw [VariationalAnalysis.clarkeGradSubdiff_const, Set.mem_singleton_iff] at hv₂
      rw [hv₂, add_zero]
      exact clarkeGradSubdiff_width_subset_ivfWeakGenGrad (F p.1) x hv₁
  obtain ⟨w, ζ, hw0, _, hw1, hζ, rfl⟩ :=
    (mem_convexHull_biUnion_iff s (fun p ↦ ivfWeakGenGrad (F p.1) x)
      (fun p _ ↦ convex_ivfWeakGenGrad (F p.1) x)
      (fun p _ ↦ nonempty_ivfWeakGenGrad_of_locallyLipschitz (hF p.1) x) g).1 (hsub2 hsub1)
  let lam : K → ℝ := fun k ↦ w (k, 0) + w (k, 1)
  let ξ : K → H := fun k ↦
    if hlam : lam k = 0 then (nonempty_ivfWeakGenGrad_of_locallyLipschitz (hF k) x).some
    else (w (k, 0) / lam k) • ζ (k, 0) + (w (k, 1) / lam k) • ζ (k, 1)
  refine ⟨lam, ξ, fun k ↦ by dsimp [lam]; linarith [hw0 (k, 0), hw0 (k, 1)], ?_, fun k ↦ ?_, ?_⟩
  · have hsum_prod : (∑ p : K × Fin 2, w p) = ∑ k : K, (w (k, 0) + w (k, 1)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_two]
    dsimp [lam]
    rw [← hsum_prod]
    exact hw1
  · dsimp [ξ]
    split_ifs with hlam
    · exact (nonempty_ivfWeakGenGrad_of_locallyLipschitz (hF k) x).some_mem
    · have hlam_pos : 0 < lam k :=
        lt_of_le_of_ne (by dsimp [lam]; linarith [hw0 (k, 0), hw0 (k, 1)]) (Ne.symm hlam)
      refine convex_ivfWeakGenGrad (F k) x (hζ (k, 0) (Finset.mem_univ _))
        (hζ (k, 1) (Finset.mem_univ _))
        (div_nonneg (hw0 (k, 0)) hlam_pos.le) (div_nonneg (hw0 (k, 1)) hlam_pos.le) ?_
      rw [← add_div, div_self hlam]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    dsimp [ξ]
    split_ifs with hlam
    · have h0 : 0 ≤ w (k, 0) := hw0 (k, 0)
      have h1 : 0 ≤ w (k, 1) := hw0 (k, 1)
      have hw00 : w (k, 0) = 0 := by dsimp [lam] at hlam; linarith
      have hw01 : w (k, 1) = 0 := by dsimp [lam] at hlam; linarith
      rw [hlam, hw00, hw01, zero_smul, zero_smul, zero_smul, add_zero]
    · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hlam, mul_div_cancel₀ _ hlam]

end Helpers

/-! ### Normal Cone Inclusion under BCQ (Lemma 4.1) -/

section Lemma4_1

/-- Lemma 4.1 (exact cone form): if BCQ holds at `u_bar ∈ feasibleSet g` with
`activeIndices g u_bar` nonempty, then
`N_S(u_bar) ⊆ {η • ξ | 0 ≤ η ∧ ξ ∈ co{∂^0 g_j(u_bar) : j ∈ I(u_bar)}}`. -/
theorem clarkeNormalCone_feasibleSet_subset_cone {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype J]
    {g : J → H → ℝ} (hg : ∀ j, LocallyLipschitz (g j))
    {u_bar : H} (hbcq : HoldsBCQ g u_bar) (hact : (activeIndices g u_bar).Nonempty) :
    VariationalAnalysis.clarkeNormalCone (feasibleSet g) u_bar ⊆
      {v : H | ∃ (η : ℝ) (ξ : H), 0 ≤ η ∧
        ξ ∈ convexHull ℝ (⋃ j ∈ activeIndices g u_bar,
          VariationalAnalysis.clarkeGradSubdiff (g j) u_bar) ∧ v = η • ξ} := by
  obtain ⟨j₀, hj₀_act⟩ := hact
  have hJ_ne : Nonempty J := ⟨j₀⟩
  let gmax : H → ℝ := fun u ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ g j u)
  have hS_eq : feasibleSet g = {u : H | gmax u ≤ 0} := by
    ext u
    simp [gmax, Finset.sup'_le_iff]
  have hgmax0 : gmax u_bar = 0 := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro j _
      exact hbcq.1 j
    · calc (0 : ℝ) = g j₀ u_bar := hj₀_act.symm
        _ ≤ gmax u_bar := Finset.le_sup' (fun j ↦ g j u_bar) (Finset.mem_univ j₀)
  have hgmax_lip : VariationalAnalysis.IsLocallyLipschitzAt gmax u_bar :=
    isLocallyLipschitzAt_finset_sup' (Finset.univ_nonempty (α := J)) (fun j u ↦ g j u) u_bar
      (fun j _ ↦
        VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hg j) u_bar)
  have h0_notMem : (0 : H) ∉ VariationalAnalysis.clarkeGradSubdiff gmax u_bar := by
    intro h0_mem
    have hsup := VariationalAnalysis.clarkeGradSubdiff_finset_sup'_subset
      (Finset.univ_nonempty (α := J)) (fun j u ↦ g j u)
      (fun j _ ↦
        VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hg j) u_bar)
      h0_mem
    let I_fin : Finset J := Finset.univ.filter (fun j ↦ g j u_bar = gmax u_bar)
    have hI_eq : ∀ j, j ∈ I_fin ↔ j ∈ activeIndices g u_bar := fun j ↦ by
      simp [I_fin, hgmax0]
    obtain ⟨w, ξ, hw0, hw_out, hw1, hξ, hsum0⟩ :=
      (mem_convexHull_biUnion_iff I_fin
        (fun j ↦ VariationalAnalysis.clarkeGradSubdiff (g j) u_bar)
        (fun j _ ↦ VariationalAnalysis.convex_clarkeGradSubdiff (g j) u_bar)
        (fun j _ ↦ (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
          (hg j) u_bar).nonempty_clarkeGradSubdiff) 0).1 hsup
    refine hbcq.2 ⟨w, ξ, hw0, ?_, fun j hj ↦ hw_out j (by rwa [hI_eq]),
      fun j hj ↦ hξ j ((hI_eq j).2 hj), ?_⟩
    · by_contra hall0
      push Not at hall0
      have hzero : ∑ j ∈ I_fin, w j = 0 := Finset.sum_eq_zero fun j _ ↦ hall0 j
      linarith
    · have hsum_split : (∑ j : J, w j • ξ j) = ∑ j ∈ I_fin, w j • ξ j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ I_fin) fun j _ hj_not ↦ ?_
        rw [hw_out j hj_not, zero_smul]
      rw [hsum_split]
      exact hsum0.symm
  rw [hS_eq]
  intro v hv
  obtain ⟨η, ξ, hη, hξ, rfl⟩ :=
    VariationalAnalysis.clarkeNormalCone_sublevel_subset hgmax_lip hgmax0 h0_notMem hv
  refine ⟨η, ξ, hη, ?_, rfl⟩
  have hsub_hull :
      convexHull ℝ (⋃ j ∈ Finset.univ.filter (fun j ↦ g j u_bar = gmax u_bar),
        VariationalAnalysis.clarkeGradSubdiff (g j) u_bar) ⊆
      convexHull ℝ (⋃ j ∈ activeIndices g u_bar,
        VariationalAnalysis.clarkeGradSubdiff (g j) u_bar) := by
    refine convexHull_mono (Set.iUnion₂_mono' fun j hj ↦ ⟨j, ?_, subset_rfl⟩)
    have hj_eq := (Finset.mem_filter.1 hj).2
    rw [mem_activeIndices_iff, hj_eq, hgmax0]
  exact hsub_hull (VariationalAnalysis.clarkeGradSubdiff_finset_sup'_subset
    (Finset.univ_nonempty (α := J)) (fun j u ↦ g j u)
    (fun j _ ↦ VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hg j) u_bar)
    hξ)

/-- Lemma 4.1 (multiplier form, valid at all points satisfying BCQ including interior points
where `I(u_bar) = ∅`): every normal vector `v ∈ N_S(u_bar)` can be written as
`∑ j ∈ I(u_bar), μ j • ξ j` with `μ j ≥ 0` and `ξ j ∈ ∂^0 g_j(u_bar)`. -/
theorem mem_clarkeNormalCone_feasibleSet_iff_exists_mul {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype J]
    {g : J → H → ℝ} (hg : ∀ j, LocallyLipschitz (g j))
    {u_bar : H} (hbcq : HoldsBCQ g u_bar) {v : H}
    (hv : v ∈ VariationalAnalysis.clarkeNormalCone (feasibleSet g) u_bar) :
    ∃ (μ : J → ℝ) (ξ : J → H),
      (∀ j, 0 ≤ μ j) ∧
      (∀ j, j ∉ activeIndices g u_bar → μ j = 0) ∧
      (∀ j ∈ activeIndices g u_bar, ξ j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) u_bar) ∧
      v = ∑ j : J, μ j • ξ j := by
  classical
  rcases (activeIndices g u_bar).eq_empty_or_nonempty with hemp | hact
  · have hnhds : feasibleSet g ∈ 𝓝 u_bar := by
      have hopen_sub : (⋂ j : J, {u : H | g j u < 0}) ⊆ feasibleSet g := by
        intro u hu j
        exact le_of_lt (Set.mem_iInter.1 hu j)
      refine Filter.mem_of_superset (IsOpen.mem_nhds ?_ ?_) hopen_sub
      · exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (hg j).continuous continuous_const
      · rw [Set.mem_iInter]
        intro j
        have hnot_act : g j u_bar ≠ 0 := by
          intro h0
          have : j ∈ activeIndices g u_bar := h0
          rw [hemp] at this
          exact this
        exact lt_of_le_of_ne (hbcq.1 j) hnot_act
    rw [VariationalAnalysis.clarkeNormalCone_eq_singleton_zero_of_mem_nhds hnhds,
      Set.mem_singleton_iff] at hv
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun j hj ↦ ?_, ?_⟩
    · rw [hemp] at hj; exact False.elim hj
    · simp [hv]
  · obtain ⟨η, ζ, hη, hζ, rfl⟩ := clarkeNormalCone_feasibleSet_subset_cone hg hbcq hact hv
    let I_fin : Finset J := Finset.univ.filter (fun j ↦ j ∈ activeIndices g u_bar)
    have hI_eq : (⋃ j ∈ activeIndices g u_bar, VariationalAnalysis.clarkeGradSubdiff (g j) u_bar) =
        ⋃ j ∈ I_fin, VariationalAnalysis.clarkeGradSubdiff (g j) u_bar := by
      ext y; simp [I_fin]
    rw [hI_eq] at hζ
    obtain ⟨w, ξ, hw0, hw_out, _, hξ, rfl⟩ :=
      (mem_convexHull_biUnion_iff I_fin
        (fun j ↦ VariationalAnalysis.clarkeGradSubdiff (g j) u_bar)
        (fun j _ ↦ VariationalAnalysis.convex_clarkeGradSubdiff (g j) u_bar)
        (fun j _ ↦ (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
          (hg j) u_bar).nonempty_clarkeGradSubdiff) ζ).1 hζ
    refine ⟨fun j ↦ η * w j, ξ, fun j ↦ mul_nonneg hη (hw0 j), fun j hj ↦ ?_,
      fun j hj ↦ hξ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩), ?_⟩
    · have hj_not_I : j ∉ I_fin := fun hmem ↦ hj (Finset.mem_filter.1 hmem).2
      dsimp only
      rw [hw_out j hj_not_I, mul_zero]
    · rw [Finset.smul_sum]
      have hsum_eq : (∑ j : J, (η * w j) • ξ j) = ∑ j ∈ I_fin, (η * w j) • ξ j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ I_fin) fun j _ hj_not ↦ ?_
        rw [hw_out j hj_not, mul_zero, zero_smul]
      rw [hsum_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul]

end Lemma4_1

/-! ### KKT Necessary Optimality Conditions (Theorems 4.1–4.2, Remark 4.2, Corollary 4.1) -/

section KKTNecessary

variable {H K J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Approximate KKT condition `(4.1)` of Theorem 4.1 at a point `x_δ ∈ feasibleSet g`. -/
def IsApproxKKTPoint [Fintype K] (F : K → H → NonemptyInterval ℝ)
    (g : J → H → ℝ) (r : ℝ) (x_δ : H) : Prop :=
  x_δ ∈ feasibleSet g ∧
    ∃ (lam : K → ℝ) (μ : J → ℝ) (u_star : K → H) (z_star : J → H) (b : H),
      (∀ k, 0 ≤ lam k) ∧
      (∑ k : K, lam k = 1) ∧
      (∀ j, 0 ≤ μ j) ∧
      (∀ j, μ j * g j x_δ = 0) ∧
      (∀ k, u_star k ∈ ivfWeakGenGrad (F k) x_δ) ∧
      (∀ j ∈ activeIndices g x_δ, z_star j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) x_δ) ∧
      b ∈ Metric.closedBall (0 : H) r ∧
      ∃ I_act : Finset J,
        (∀ j, j ∈ I_act ↔ j ∈ activeIndices g x_δ) ∧
        (∑ k : K, lam k • u_star k) + (∑ j ∈ I_act, μ j • z_star j) + b = 0

/-- KKT condition `(4.2)` of Theorem 4.2 and Remark 4.2(i) at `u_bar ∈ feasibleSet g`. -/
def IsKKTPoint [Fintype K] (F : K → H → NonemptyInterval ℝ)
    (g : J → H → ℝ) (u_bar : H) : Prop :=
  u_bar ∈ feasibleSet g ∧
    ∃ (lam : K → ℝ) (μ : J → ℝ) (u_star : K → H) (z_star : J → H),
      (∀ k, 0 ≤ lam k) ∧
      (∑ k : K, lam k = 1) ∧
      (∀ j, 0 ≤ μ j) ∧
      (∀ j, μ j * g j u_bar = 0) ∧
      (∀ k, u_star k ∈ ivfWeakGenGrad (F k) u_bar) ∧
      (∀ j ∈ activeIndices g u_bar, z_star j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) u_bar) ∧
      ∃ I_act : Finset J,
        (∀ j, j ∈ I_act ↔ j ∈ activeIndices g u_bar) ∧
        (∑ k : K, lam k • u_star k) + (∑ j ∈ I_act, μ j • z_star j) = 0

/-- KKT condition `(4.3)` of Corollary 4.1 for weak `ε`-quasi-minimal solutions at `u_bar`. -/
def IsEpsQuasiKKTPoint [Fintype K] (F : K → H → NonemptyInterval ℝ)
    (g : J → H → ℝ) (ε : K → ℝ) (u_bar : H) : Prop :=
  u_bar ∈ feasibleSet g ∧
    ∃ (lam : K → ℝ) (μ : J → ℝ) (u_star : K → H) (z_star : J → H) (y_star : H),
      (∀ k, 0 ≤ lam k) ∧
      (∑ k : K, lam k = 1) ∧
      (∀ j, 0 ≤ μ j) ∧
      (∀ j, μ j * g j u_bar = 0) ∧
      (∀ k, u_star k ∈ ivfWeakGenGrad (F k) u_bar) ∧
      (∀ j ∈ activeIndices g u_bar, z_star j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) u_bar) ∧
      y_star ∈ Metric.closedBall (0 : H) 1 ∧
      ∃ I_act : Finset J,
        (∀ j, j ∈ I_act ↔ j ∈ activeIndices g u_bar) ∧
        (∑ k : K, lam k • u_star k) + (∑ j ∈ I_act, μ j • z_star j) +
          (∑ k : K, lam k * ε k) • y_star = 0

/-- Theorem 4.1: For `ε ∈ ℝ^K_+ \ {0}`, `u_bar ∈ M(F, S, ε)`, and `δ > 0`, if BCQ holds on
`feasibleClosedBall g u_bar δ`, then there exists `x_δ ∈ feasibleClosedBall g u_bar δ` (with
`‖x_δ - u_bar‖ ≤ δ / 2`) satisfying the approximate KKT condition `(4.1)` with error radius
`r = (1 / δ) * max_{k ∈ K} ε_k`. -/
theorem kkt_necessary_weakEpsMinimalSet [Fintype K] [Nonempty K] [Fintype J]
    {F : K → H → NonemptyInterval ℝ} (hF : ∀ k, LocallyLipschitz (F k))
    {g : J → H → ℝ} (hg : ∀ j, LocallyLipschitz (g j))
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k) (hε_pos : ∃ k, 0 < ε k)
    {u_bar : H} (hu_bar : u_bar ∈ weakEpsMinimalSet F (feasibleSet g) ε hε_nonneg)
    {δ : ℝ} (hδ : 0 < δ)
    (hbcq : ∀ u ∈ feasibleClosedBall g u_bar δ, HoldsBCQ g u) :
    ∃ x_δ ∈ feasibleClosedBall g u_bar δ,
      ‖x_δ - u_bar‖ ≤ δ / 2 ∧
      IsApproxKKTPoint F g ((1 / δ) * (Finset.univ.sup' Finset.univ_nonempty ε)) x_δ := by
  classical
  let s : Finset (K × Fin 2) := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let ψ : K × Fin 2 → H → ℝ := fun p u ↦
    if p.2 = 0 then (F p.1 u).center + (ε p.1 / 2 - (F p.1 u_bar).center)
    else (F p.1 u).width + (ε p.1 / 2 - (F p.1 u_bar).width)
  let φ : H → ℝ := fun u ↦ s.sup' hs (fun p ↦ ψ p u)
  have hφ_nonneg_on : ∀ u ∈ feasibleSet g, 0 ≤ φ u := by
    intro u huS
    by_contra! hlt
    refine hu_bar.2 ⟨u, huS, fun k ↦ ?_⟩
    rw [NonemptyInterval.ltCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
      NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight]
    have h0 : ψ (k, 0) u ≤ φ u := Finset.le_sup' (fun p ↦ ψ p u) (Finset.mem_univ (k, 0))
    have h1 : ψ (k, 1) u ≤ φ u := Finset.le_sup' (fun p ↦ ψ p u) (Finset.mem_univ (k, 1))
    simp only [ψ, ↓reduceIte, one_ne_zero] at h0 h1
    exact ⟨by linarith, by linarith⟩
  let emax : ℝ := Finset.univ.sup' Finset.univ_nonempty ε
  have hemax_pos : 0 < emax := by
    obtain ⟨k₀, hk₀⟩ := hε_pos
    exact lt_of_lt_of_le hk₀ (Finset.le_sup' ε (Finset.mem_univ k₀))
  have hφ_ubar : φ u_bar = (1 / 2) * emax := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro p _
      by_cases hp : p.2 = 0
      · simp only [ψ, hp, ↓reduceIte]
        have hle : ε p.1 ≤ emax := Finset.le_sup' ε (Finset.mem_univ p.1)
        linarith
      · simp only [ψ, hp, ↓reduceIte]
        have hle : ε p.1 ≤ emax := Finset.le_sup' ε (Finset.mem_univ p.1)
        linarith
    · obtain ⟨k₀, _, hk₀_eq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := K)) ε
      calc (1 / 2) * emax = ε k₀ / 2 := by rw [← hk₀_eq]; ring
        _ = ψ (k₀, 0) u_bar := by simp [ψ]
        _ ≤ φ u_bar := Finset.le_sup' (fun p ↦ ψ p u_bar) (Finset.mem_univ (k₀, 0))
  have hS_closed : IsClosed (feasibleSet g) :=
    isClosed_feasibleSet fun j ↦ (hg j).continuous.lowerSemicontinuous
  have hφ_lip_all : ∀ x : H, VariationalAnalysis.IsLocallyLipschitzAt φ x := by
    intro x
    refine isLocallyLipschitzAt_finset_sup' hs ψ x fun p _ ↦ ?_
    have hcw := NonemptyInterval.locallyLipschitz_iff_center_and_width.1 (hF p.1)
    by_cases hp : p.2 = 0
    · simp only [ψ, hp, ↓reduceIte]
      exact (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hcw.1 x).add
        (isLocallyLipschitzAt_const_real _ x)
    · simp only [ψ, hp, ↓reduceIte]
      exact (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hcw.2 x).add
        (isLocallyLipschitzAt_const_real _ x)
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.2 fun x ↦ (hφ_lip_all x).continuousAt
  have hφ_bdd : BddBelow (φ '' feasibleSet g) :=
    ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact hφ_nonneg_on u hu⟩
  obtain ⟨x_δ, hx_δS, _, hx_δ_dist, hx_δ_min⟩ :=
    TauCeti.ekeland_on_isClosed hS_closed
      (hφ_cont.lowerSemicontinuous.lowerSemicontinuousOn (feasibleSet g))
      hφ_bdd (half_pos hemax_pos) (half_pos hδ) hu_bar.1
      (by
        have hinf_nonneg : 0 ≤ sInf (φ '' feasibleSet g) :=
          le_csInf (Set.Nonempty.image φ ⟨u_bar, hu_bar.1⟩)
            (by rintro _ ⟨u, hu, rfl⟩; exact hφ_nonneg_on u hu)
        linarith [hφ_ubar])
  have hx_δ_norm : ‖x_δ - u_bar‖ ≤ δ / 2 := by simpa [dist_eq_norm] using hx_δ_dist
  have hx_δ_ball : x_δ ∈ feasibleClosedBall g u_bar δ :=
    ⟨hx_δS, by rw [dist_eq_norm]; linarith⟩
  let r : ℝ := (1 / δ) * emax
  have hr_nonneg : 0 ≤ r := by positivity
  have hdiv_eq : (emax / 2) / (δ / 2) = r := by dsimp [r]; field_simp
  let Φ : H → ℝ := fun u ↦ φ u + r * ‖u - x_δ‖
  have hΦ_min : ∀ u ∈ feasibleSet g, Φ x_δ ≤ Φ u := by
    intro u huS
    rcases eq_or_ne u x_δ with rfl | hne
    · exact le_rfl
    · have h1 := (hx_δ_min u huS hne).le
      rw [hdiv_eq, dist_eq_norm] at h1
      dsimp [Φ]
      simp only [sub_self, norm_zero, mul_zero, add_zero]
      exact h1
  have hφ_lip_x : VariationalAnalysis.IsLocallyLipschitzAt φ x_δ := hφ_lip_all x_δ
  have hpen_lip_x : VariationalAnalysis.IsLocallyLipschitzAt (fun u : H ↦ r * ‖u - x_δ‖) x_δ := by
    refine ⟨r, hr_nonneg, Set.univ, Filter.univ_mem, fun y _ z _ ↦ ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg hr_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ hr_nonneg
    calc |‖y - x_δ‖ - ‖z - x_δ‖| ≤ ‖(y - x_δ) - (z - x_δ)‖ := abs_norm_sub_norm_le _ _
      _ = ‖y - z‖ := by rw [sub_sub_sub_cancel_right]
  obtain ⟨L, hL_nonneg, hΦ_lip⟩ := hφ_lip_x.add hpen_lip_x
  have hloc_min :
      IsLocalMin (fun u : H ↦ Φ u + (L + 1) * Metric.infDist u (feasibleSet g)) x_δ :=
    isLocalMin_add_mul_infDist_of_isMinOn hS_closed hL_nonneg ⟨hL_nonneg, hΦ_lip⟩ hx_δS hΦ_min
  have h0_sub := VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin hloc_min
  have hinf_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun u : H ↦ Metric.infDist u (feasibleSet g)) x_δ :=
    ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
      simpa [one_mul, dist_eq_norm, Real.dist_eq] using
        (Metric.lipschitz_infDist_pt (feasibleSet g)).dist_le_mul y z⟩
  have heq_pen : (fun u : H ↦ Φ u + (L + 1) * Metric.infDist u (feasibleSet g)) =
      Φ + ((L + 1) • fun u : H ↦ Metric.infDist u (feasibleSet g)) := by ext u; simp
  rw [heq_pen] at h0_sub
  obtain ⟨g₁, hg₁, g₂, hg₂, hsum12⟩ := Set.mem_add.1
    (VariationalAnalysis.clarkeGradSubdiff_add_subset ⟨L, hL_nonneg, hΦ_lip⟩
      (isLocallyLipschitzAt_smul_real hinf_lip (L + 1)) h0_sub)
  rw [VariationalAnalysis.clarkeGradSubdiff_smul hinf_lip (L + 1), Set.mem_smul_set] at hg₂
  obtain ⟨g_inf, hg_inf, rfl⟩ := hg₂
  have hn_cone : (L + 1) • g_inf ∈
      VariationalAnalysis.clarkeNormalCone (feasibleSet g) x_δ :=
    VariationalAnalysis.smul_mem_clarkeNormalCone (by positivity)
      (VariationalAnalysis.clarkeGradSubdiff_infDist_subset_clarkeNormalCone
        ⟨x_δ, hx_δS⟩ hS_closed hx_δS hg_inf)
  obtain ⟨g_φ, hg_φ, b, hb, rfl⟩ := Set.mem_add.1
    (VariationalAnalysis.clarkeGradSubdiff_add_subset hφ_lip_x hpen_lip_x hg₁)
  have hb_ball : b ∈ Metric.closedBall (0 : H) r :=
    clarkeGradSubdiff_smul_norm_sub_subset x_δ x_δ hr_nonneg hb
  obtain ⟨lam, u_star, hlam0, hlam1, hu_star, rfl⟩ :=
    ivf_sup_subdiff_to_weights F hF
      (fun k ↦ ε k / 2 - (F k u_bar).center) (fun k ↦ ε k / 2 - (F k u_bar).width) x_δ hg_φ
  obtain ⟨μ, z_star, hμ0, hμ_out, hz_star, hn_eq⟩ :=
    mem_clarkeNormalCone_feasibleSet_iff_exists_mul hg (hbcq x_δ hx_δ_ball) hn_cone
  refine ⟨x_δ, hx_δ_ball, hx_δ_norm, hx_δS, lam, μ, u_star, z_star, b,
    hlam0, hlam1, hμ0, fun j ↦ ?_, hu_star, hz_star, hb_ball,
    Finset.univ.filter (fun j ↦ j ∈ activeIndices g x_δ), fun j ↦ by simp, ?_⟩
  · by_cases hj : j ∈ activeIndices g x_δ
    · rw [mem_activeIndices_iff.1 hj, mul_zero]
    · rw [hμ_out j hj, zero_mul]
  · have hμ_sum : (∑ j : J, μ j • z_star j) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ activeIndices g x_δ), μ j • z_star j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      rw [hμ_out j (by simpa using hj_not), zero_smul]
    rw [← hμ_sum, ← hn_eq, add_right_comm]
    exact hsum12

/-- Theorem 4.2: If `u_bar ∈ M(F, S)` is a global weak minimal solution of MIOP and BCQ holds at
`u_bar`, then `u_bar` is a KKT point (`IsKKTPoint F g u_bar`). -/
theorem kkt_necessary_weakMinimalSet [Fintype K] [Nonempty K] [Fintype J]
    {F : K → H → NonemptyInterval ℝ} (hF : ∀ k, LocallyLipschitz (F k))
    {g : J → H → ℝ} (hg : ∀ j, LocallyLipschitz (g j))
    {u_bar : H} (hu_bar : u_bar ∈ weakMinimalSet F (feasibleSet g))
    (hbcq : HoldsBCQ g u_bar) :
    IsKKTPoint F g u_bar := by
  classical
  let s : Finset (K × Fin 2) := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let ψ : K × Fin 2 → H → ℝ := fun p u ↦
    if p.2 = 0 then (F p.1 u).center + (-(F p.1 u_bar).center)
    else (F p.1 u).width + (-(F p.1 u_bar).width)
  let φ : H → ℝ := fun u ↦ s.sup' hs (fun p ↦ ψ p u)
  have hφ_nonneg_on : ∀ u ∈ feasibleSet g, 0 ≤ φ u := by
    intro u huS
    by_contra! hlt
    refine hu_bar.2 ⟨u, huS, fun k ↦ ?_⟩
    rw [NonemptyInterval.ltCW_def]
    have h0 : ψ (k, 0) u ≤ φ u := Finset.le_sup' (fun p ↦ ψ p u) (Finset.mem_univ (k, 0))
    have h1 : ψ (k, 1) u ≤ φ u := Finset.le_sup' (fun p ↦ ψ p u) (Finset.mem_univ (k, 1))
    simp only [ψ, ↓reduceIte, one_ne_zero] at h0 h1
    exact ⟨by linarith, by linarith⟩
  have hφ_ubar : φ u_bar = 0 := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro p _
      by_cases hp : p.2 = 0 <;> simp [ψ, hp]
    · exact hφ_nonneg_on u_bar hu_bar.1
  have hS_closed : IsClosed (feasibleSet g) :=
    isClosed_feasibleSet fun j ↦ (hg j).continuous.lowerSemicontinuous
  have hφ_lip : VariationalAnalysis.IsLocallyLipschitzAt φ u_bar := by
    refine isLocallyLipschitzAt_finset_sup' hs ψ u_bar fun p _ ↦ ?_
    have hcw := NonemptyInterval.locallyLipschitz_iff_center_and_width.1 (hF p.1)
    by_cases hp : p.2 = 0
    · simp only [ψ, hp, ↓reduceIte]
      exact (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hcw.1 u_bar).add
        (isLocallyLipschitzAt_const_real _ u_bar)
    · simp only [ψ, hp, ↓reduceIte]
      exact (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hcw.2 u_bar).add
        (isLocallyLipschitzAt_const_real _ u_bar)
  obtain ⟨L, hL_nonneg, hL_lip⟩ := hφ_lip
  have hloc_min :
      IsLocalMin (fun u : H ↦ φ u + (L + 1) * Metric.infDist u (feasibleSet g)) u_bar :=
    isLocalMin_add_mul_infDist_of_isMinOn hS_closed hL_nonneg ⟨hL_nonneg, hL_lip⟩ hu_bar.1
      (fun u hu ↦ by rw [hφ_ubar]; exact hφ_nonneg_on u hu)
  have h0_sub := VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin hloc_min
  have hinf_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun u : H ↦ Metric.infDist u (feasibleSet g)) u_bar :=
    ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
      simpa [one_mul, dist_eq_norm, Real.dist_eq] using
        (Metric.lipschitz_infDist_pt (feasibleSet g)).dist_le_mul y z⟩
  have heq_pen : (fun u : H ↦ φ u + (L + 1) * Metric.infDist u (feasibleSet g)) =
      φ + ((L + 1) • fun u : H ↦ Metric.infDist u (feasibleSet g)) := by ext u; simp
  rw [heq_pen] at h0_sub
  obtain ⟨g_φ, hg_φ, g₂, hg₂, hsum12⟩ := Set.mem_add.1
    (VariationalAnalysis.clarkeGradSubdiff_add_subset ⟨L, hL_nonneg, hL_lip⟩
      (isLocallyLipschitzAt_smul_real hinf_lip (L + 1)) h0_sub)
  rw [VariationalAnalysis.clarkeGradSubdiff_smul hinf_lip (L + 1), Set.mem_smul_set] at hg₂
  obtain ⟨g_inf, hg_inf, rfl⟩ := hg₂
  have hn_cone : (L + 1) • g_inf ∈
      VariationalAnalysis.clarkeNormalCone (feasibleSet g) u_bar :=
    VariationalAnalysis.smul_mem_clarkeNormalCone (by positivity)
      (VariationalAnalysis.clarkeGradSubdiff_infDist_subset_clarkeNormalCone
        ⟨u_bar, hu_bar.1⟩ hS_closed hu_bar.1 hg_inf)
  obtain ⟨lam, u_star, hlam0, hlam1, hu_star, rfl⟩ :=
    ivf_sup_subdiff_to_weights F hF
      (fun k ↦ -(F k u_bar).center) (fun k ↦ -(F k u_bar).width) u_bar hg_φ
  obtain ⟨μ, z_star, hμ0, hμ_out, hz_star, hn_eq⟩ :=
    mem_clarkeNormalCone_feasibleSet_iff_exists_mul hg hbcq hn_cone
  refine ⟨hu_bar.1, lam, μ, u_star, z_star, hlam0, hlam1, hμ0, fun j ↦ ?_, hu_star, hz_star,
    Finset.univ.filter (fun j ↦ j ∈ activeIndices g u_bar), fun j ↦ by simp, ?_⟩
  · by_cases hj : j ∈ activeIndices g u_bar
    · rw [mem_activeIndices_iff.1 hj, mul_zero]
    · rw [hμ_out j hj, zero_mul]
  · have hμ_sum : (∑ j : J, μ j • z_star j) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ activeIndices g u_bar), μ j • z_star j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      rw [hμ_out j (by simpa using hj_not), zero_smul]
    rw [← hμ_sum, ← hn_eq]
    exact hsum12

/-- Remark 4.2(ii): If `u_bar` is an unconstrained weak minimizer of `F` on `H`, then there exists
`λ ∈ ℝ^K_+` with `∑ k, λ_k = 1` such that `0 ∈ ∑ k, λ_k • ∂^0 F_k(u_bar)`. -/
theorem kkt_necessary_weakMinimalSet_unconstrained [Fintype K] [Nonempty K]
    {F : K → H → NonemptyInterval ℝ} (hF : ∀ k, LocallyLipschitz (F k))
    {u_bar : H} (hu_bar : u_bar ∈ weakMinimalSet F Set.univ) :
    ∃ (lam : K → ℝ) (u_star : K → H),
      (∀ k, 0 ≤ lam k) ∧ (∑ k : K, lam k = 1) ∧
      (∀ k, u_star k ∈ ivfWeakGenGrad (F k) u_bar) ∧
      (∑ k : K, lam k • u_star k) = 0 := by
  let g : Empty → H → ℝ := fun e ↦ e.elim
  have hS_univ : feasibleSet g = Set.univ := by ext u; simp
  have hbcq : HoldsBCQ g u_bar :=
    ⟨by rw [hS_univ]; trivial, by rintro ⟨_, _, _, ⟨e, _⟩, _⟩; exact e.elim⟩
  obtain ⟨_, lam, _, u_star, _, hlam0, hlam1, _, _, hu_star, _, I_act, _, hsum⟩ :=
    kkt_necessary_weakMinimalSet hF (fun e ↦ e.elim) (by rwa [hS_univ]) hbcq
  have hI_empty : I_act = ∅ := Finset.eq_empty_of_forall_notMem fun e : Empty ↦ e.elim
  rw [hI_empty, Finset.sum_empty, add_zero] at hsum
  exact ⟨lam, u_star, hlam0, hlam1, hu_star, hsum⟩

/-- Corollary 4.1: For `ε ∈ ℝ^K_+` and `u_bar ∈ QM(F, S, ε)`, if BCQ holds at `u_bar`, then
`u_bar` satisfies the approximate KKT condition `(4.3)` (`IsEpsQuasiKKTPoint F g ε u_bar`). -/
theorem kkt_necessary_weakEpsQuasiMinimalSet [Fintype K] [Nonempty K] [Fintype J]
    {F : K → H → NonemptyInterval ℝ} (hF : ∀ k, LocallyLipschitz (F k))
    {g : J → H → ℝ} (hg : ∀ j, LocallyLipschitz (g j))
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k)
    {u_bar : H} (hu_bar : u_bar ∈ weakEpsQuasiMinimalSet F (feasibleSet g) ε hε_nonneg)
    (hbcq : HoldsBCQ g u_bar) :
    IsEpsQuasiKKTPoint F g ε u_bar := by
  let F_pert : K → H → NonemptyInterval ℝ := fun k u ↦
    F k u + NonemptyInterval.ofZeroRight (ε k * dist u u_bar) (mul_nonneg (hε_nonneg k) dist_nonneg)
  have hF_pert_lip : ∀ k, LocallyLipschitz (F_pert k) := by
    intro k
    have hcw := NonemptyInterval.locallyLipschitz_iff_center_and_width.1 (hF k)
    have hpen_lip : LocallyLipschitz (fun u : H ↦ (ε k / 2) * dist u u_bar) :=
      VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.2 fun (_ : H) ↦
        ⟨ε k / 2, by linarith [hε_nonneg k], Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith [hε_nonneg k])]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.dist_eq, dist_eq_norm] using abs_dist_sub_le y z u_bar)
            (by linarith [hε_nonneg k])⟩
    have hcw_pert : LocallyLipschitz (fun u : H ↦ (F_pert k u).center) ∧
        LocallyLipschitz (fun u : H ↦ (F_pert k u).width) := by
      refine ⟨?_, ?_⟩
      · have heq : (fun u : H ↦ (F_pert k u).center) =
            fun u ↦ (F k u).center + (ε k / 2) * dist u u_bar := by
          ext u
          simp only [F_pert, NonemptyInterval.center_add, NonemptyInterval.center_ofZeroRight]
          ring
        rw [heq]
        exact hcw.1.add hpen_lip
      · have heq : (fun u : H ↦ (F_pert k u).width) =
            fun u ↦ (F k u).width + (ε k / 2) * dist u u_bar := by
          ext u
          simp only [F_pert, NonemptyInterval.width_add, NonemptyInterval.width_ofZeroRight]
          ring
        rw [heq]
        exact hcw.2.add hpen_lip
    exact NonemptyInterval.locallyLipschitz_iff_center_and_width.2 hcw_pert
  have hu_bar_pert : u_bar ∈ weakMinimalSet F_pert (feasibleSet g) :=
    mem_weakEpsQuasiMinimalSet_iff_mem_weakMinimalSet_perturbed.1 hu_bar
  obtain ⟨hu_barS, lam, μ, u_pert, z_star, hlam0, hlam1, hμ0, hμ_comp,
    hu_pert, hz_star, I_act, hI_act, hsum⟩ :=
    kkt_necessary_weakMinimalSet hF_pert_lip hg hu_bar_pert hbcq
  have hpert_split : ∀ k, ∃ (u_k : H) (y_k : H),
      u_k ∈ ivfWeakGenGrad (F k) u_bar ∧
      y_k ∈ Metric.closedBall (0 : H) 1 ∧
      u_pert k = u_k + (ε k) • y_k := by
    intro k
    have hsub : ivfWeakGenGrad (F_pert k) u_bar ⊆
        ivfWeakGenGrad (F k) u_bar + Metric.closedBall (0 : H) (ε k) := by
      have heq : F_pert k = fun u ↦
          F k u + NonemptyInterval.ofZeroRight (ε k * ‖u - u_bar‖)
            (mul_nonneg (hε_nonneg k) (norm_nonneg _)) := by
        funext u
        apply NonemptyInterval.ext_center_width <;>
          simp [F_pert, NonemptyInterval.center_add, NonemptyInterval.width_add,
            NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight, dist_eq_norm]
      rw [heq]
      exact ivfWeakGenGrad_add_ofZeroRight_norm_subset (hF k) u_bar u_bar (hε_nonneg k)
    obtain ⟨u_k, hu_k, b_k, hb_k, hsum_k⟩ := Set.mem_add.1 (hsub (hu_pert k))
    rcases eq_or_lt_of_le (hε_nonneg k) with hε0 | hε_pos
    · have hb0 : b_k = 0 := by
        rw [← hε0, Metric.closedBall_zero, Set.mem_singleton_iff] at hb_k
        exact hb_k
      refine ⟨u_k, 0, hu_k, by simp, ?_⟩
      rw [← hsum_k, hb0, ← hε0, zero_smul]
    · refine ⟨u_k, (ε k)⁻¹ • b_k, hu_k, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hε_pos.le)]
        have hb_norm : ‖b_k‖ ≤ ε k := by simpa [Metric.mem_closedBall, dist_zero_right] using hb_k
        exact (inv_mul_le_iff₀ hε_pos).2 (by simpa using hb_norm)
      · rw [← hsum_k, smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
  choose u_star y_k hu_star hy_k hu_pert_eq using hpert_split
  let r_eps : ℝ := ∑ k : K, lam k * ε k
  have hr_eps_nonneg : 0 ≤ r_eps :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam0 k) (hε_nonneg k)
  let b_tot : H := ∑ k : K, (lam k * ε k) • y_k k
  have hb_tot_norm : ‖b_tot‖ ≤ r_eps := by
    calc ‖b_tot‖ ≤ ∑ k : K, ‖(lam k * ε k) • y_k k‖ := norm_sum_le _ _
      _ = ∑ k : K, (lam k * ε k) * ‖y_k k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hlam0 k) (hε_nonneg k))]
      _ ≤ ∑ k : K, (lam k * ε k) * 1 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hy1 : ‖y_k k‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy_k k
          exact mul_le_mul_of_nonneg_left hy1 (mul_nonneg (hlam0 k) (hε_nonneg k))
      _ = r_eps := by simp [r_eps]
  let y_star : H := if hr0 : r_eps = 0 then 0 else (r_eps)⁻¹ • b_tot
  have hy_star_ball : y_star ∈ Metric.closedBall (0 : H) 1 := by
    dsimp [y_star]
    split_ifs with hr0
    · simp
    · have hr_pos : 0 < r_eps := lt_of_le_of_ne hr_eps_nonneg (Ne.symm hr0)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
      exact (inv_mul_le_iff₀ hr_pos).2 (by simpa using hb_tot_norm)
  have hb_tot_eq : r_eps • y_star = b_tot := by
    dsimp [y_star]
    split_ifs with hr0
    · rw [hr0, zero_smul]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnonneg : ∀ k ∈ (Finset.univ : Finset K), 0 ≤ lam k * ε k :=
        fun k _ ↦ mul_nonneg (hlam0 k) (hε_nonneg k)
      have hk0 : lam k * ε k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hr0 k (Finset.mem_univ k)
      rw [hk0, zero_smul]
    · rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]
  refine ⟨hu_barS, lam, μ, u_star, z_star, y_star,
    hlam0, hlam1, hμ0, hμ_comp, hu_star, hz_star, hy_star_ball, I_act, hI_act, ?_⟩
  have hsplit_sum : (∑ k : K, lam k • u_pert k) =
      (∑ k : K, lam k • u_star k) + b_tot := by
    calc (∑ k : K, lam k • u_pert k)
        = ∑ k : K, (lam k • u_star k + (lam k * ε k) • y_k k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hu_pert_eq k, smul_add, smul_smul]
      _ = (∑ k : K, lam k • u_star k) + b_tot := Finset.sum_add_distrib
  rw [hb_tot_eq, add_right_comm, ← hsplit_sum]
  exact hsum

end KKTNecessary

/-! ### Generalized Convexity and KKT Sufficient Condition (Definition 4.2, Theorem 4.3) -/

section KKTSufficient

variable {H K J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Definition 4.2: `(F, g)` is generalized convex at `u₀ ∈ X₀` on `X₀` if for every `u ∈ X₀`,
every choice of `u_star k ∈ ∂^0 F_k(u₀)` and `z_star j ∈ ∂^0 g_j(u₀)`, there exists `v : H`
satisfying the three directional subgradient inequalities. -/
def IsGeneralizedConvexAt (F : K → H → NonemptyInterval ℝ) (g : J → H → ℝ)
    (X₀ : Set H) (u₀ : H) : Prop :=
  ∀ u ∈ X₀, ∀ (u_star : K → H) (z_star : J → H),
    (∀ k, u_star k ∈ ivfWeakGenGrad (F k) u₀) →
    (∀ j, z_star j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) u₀) →
    ∃ v : H,
      (∀ k, ⟪u_star k, v⟫_ℝ ≤
        (F k u).center - (F k u₀).center + ((F k u).width - (F k u₀).width)) ∧
      (∀ j, ⟪z_star j, v⟫_ℝ ≤ g j u - g j u₀) ∧
      (∀ y_star ∈ Metric.closedBall (0 : H) 1, ⟪y_star, v⟫_ℝ ≤ ‖u - u₀‖)

/-- Theorem 4.3: If `u_bar ∈ S` satisfies the approximate KKT condition `(4.3)`
(`IsEpsQuasiKKTPoint F g ε u_bar`) and `(F, g)` is generalized convex at `u_bar` on `S`, then
`u_bar ∈ QM(F, S, ε)`. -/
theorem mem_weakEpsQuasiMinimalSet_of_isEpsQuasiKKTPoint [Fintype K]
    {F : K → H → NonemptyInterval ℝ}
    {g : J → H → ℝ} (hg : ∀ j, LocallyLipschitz (g j))
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k)
    {u_bar : H} (hkkt : IsEpsQuasiKKTPoint F g ε u_bar)
    (hconv : IsGeneralizedConvexAt F g (feasibleSet g) u_bar) :
    u_bar ∈ weakEpsQuasiMinimalSet F (feasibleSet g) ε hε_nonneg := by
  classical
  obtain ⟨hu_barS, lam, μ, u_star, z_star, y_star,
    hlam0, hlam1, hμ0, _, hu_star, hz_star, hy_star, I_act, hI_act, hsum0⟩ := hkkt
  refine ⟨hu_barS, ?_⟩
  rintro ⟨u', hu'S, hlt⟩
  let z_star' : J → H := fun j ↦
    if hj : j ∈ activeIndices g u_bar then z_star j
    else ((VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (hg j) u_bar).nonempty_clarkeGradSubdiff).some
  have hz_star'_mem : ∀ j, z_star' j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) u_bar := by
    intro j
    dsimp [z_star']
    split_ifs with hj
    · exact hz_star j hj
    · exact ((VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
        (hg j) u_bar).nonempty_clarkeGradSubdiff).some_mem
  obtain ⟨v, hv_F, hv_g, hv_y⟩ := hconv u' hu'S u_star z_star' hu_star hz_star'_mem
  have hinner0 : ⟪(∑ k : K, lam k • u_star k) +
      (∑ j ∈ I_act, μ j • z_star' j) + (∑ k : K, lam k * ε k) • y_star, v⟫_ℝ = 0 := by
    have hsum_eq : (∑ j ∈ I_act, μ j • z_star' j) = ∑ j ∈ I_act, μ j • z_star j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_act : j ∈ activeIndices g u_bar := (hI_act j).1 hj
      dsimp [z_star']
      split_ifs
      rfl
    rw [hsum_eq, hsum0, inner_zero_left]
  rw [inner_add_left, inner_add_left, sum_inner, sum_inner, real_inner_smul_left] at hinner0
  have hF_bound : (∑ k : K, ⟪lam k • u_star k, v⟫_ℝ) ≤
      ∑ k : K, lam k * ((F k u').center - (F k u_bar).center +
        ((F k u').width - (F k u_bar).width)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hv_F k) (hlam0 k)
  have hg_bound : (∑ j ∈ I_act, ⟪μ j • z_star' j, v⟫_ℝ) ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ ?_
    rw [real_inner_smul_left]
    have hj_act : g j u_bar = 0 := mem_activeIndices_iff.1 ((hI_act j).1 hj)
    have hgj : g j u' - g j u_bar ≤ 0 := by linarith [hu'S j]
    exact mul_nonpos_of_nonneg_of_nonpos (hμ0 j) ((hv_g j).trans hgj)
  have hy_bound : (∑ k : K, lam k * ε k) * ⟪y_star, v⟫_ℝ ≤
      ∑ k : K, lam k * ε k * dist u' u_bar := by
    have hr_nonneg : 0 ≤ ∑ k : K, lam k * ε k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam0 k) (hε_nonneg k)
    calc (∑ k : K, lam k * ε k) * ⟪y_star, v⟫_ℝ
        ≤ (∑ k : K, lam k * ε k) * ‖u' - u_bar‖ :=
          mul_le_mul_of_nonneg_left (hv_y y_star hy_star) hr_nonneg
      _ = ∑ k : K, lam k * ε k * dist u' u_bar := by
          rw [Finset.sum_mul, dist_eq_norm]
  have hstrict_k : ∀ k : K,
      (F k u').center + (F k u').width + ε k * dist u' u_bar <
        (F k u_bar).center + (F k u_bar).width := by
    intro k
    have hk := hlt k
    rw [NonemptyInterval.ltCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
      NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight] at hk
    linarith [hk.1, hk.2]
  have hex_lam : ∃ k₀ : K, 0 < lam k₀ := by
    by_contra! hall0
    have hsum_zero : ∑ k : K, lam k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall0 k) (hlam0 k)
    linarith
  obtain ⟨k₀, hk₀_pos⟩ := hex_lam
  have hstrict_sum :
      (∑ k : K, lam k * ((F k u').center + (F k u').width + ε k * dist u' u_bar)) <
        ∑ k : K, lam k * ((F k u_bar).center + (F k u_bar).width) := by
    refine Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hstrict_k k).le (hlam0 k))
      ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left (hstrict_k k₀) hk₀_pos⟩
  have hsum_id :
      (∑ k : K, lam k * ((F k u').center - (F k u_bar).center +
        ((F k u').width - (F k u_bar).width))) +
      (∑ k : K, lam k * ε k * dist u' u_bar) =
      (∑ k : K, lam k * ((F k u').center + (F k u').width + ε k * dist u' u_bar)) -
      (∑ k : K, lam k * ((F k u_bar).center + (F k u_bar).width)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

end KKTSufficient

end Papers.arxiv_2502_12506
