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

public import Papers.arxiv_2502_12506.Existence
public import Papers.arxiv_2502_12506.KKTOptimality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modified `ε`-KKT Points and Sequential Approximate KKT Conditions

This module formalizes modified `ε`-KKT points, the Clarke normal cone intersection rule, and the
sequential approximate KKT necessary optimality conditions from Section 4 of Zhang, Liu, and Huang
(`arXiv:2502.12506v1`):

1. **Modified `ε`-KKT points**: `IsModifiedEpsKKTPoint` and
   `isModifiedEpsKKTPoint_zero_iff_isKKTPoint`.
2. **Clarke normal cone intersection rule**: `clarkeNormalCone_inter_subset_add`.
3. **Sequential approximate KKT necessary conditions**:
   `approx_kkt_necessary_isLocallyWeakMinimal` and
   `approx_kkt_necessary_isLocallyWeakEpsQuasiMinimal`.

## Main declarations

* `IsModifiedEpsKKTPoint`, `isModifiedEpsKKTPoint_zero_iff_isKKTPoint`.
* `clarkeNormalCone_inter_subset_add`.
* `approx_kkt_necessary_isLocallyWeakMinimal`,
  `approx_kkt_necessary_isLocallyWeakEpsQuasiMinimal`.

## Source correspondence

Anchored to `main.tex`:

* `\label{de4.3}`, `\label{re4.3}` (Definition 4.3, Remark 4.3(i)) -> `IsModifiedEpsKKTPoint`,
  `isModifiedEpsKKTPoint_zero_iff_isKKTPoint`.
* `\label{le4.2}` (Lemma 4.2) -> `clarkeNormalCone_inter_subset_add`.
* `\label{th4.4}` (Theorem 4.4) -> `approx_kkt_necessary_isLocallyWeakMinimal`.
* `\label{co4.2}` (Corollary 4.2) -> `approx_kkt_necessary_isLocallyWeakEpsQuasiMinimal`.

## Formalization Notes

None (uses `mem_clarkeNormalCone_feasibleSet_iff_exists_mul` from `KKTOptimality.lean`, handling
interior points `I(y) = ∅` cleanly without Remark 4.1(i); see `README.md#formalization-notes`).

All results are proved unconditionally under standard Lean axioms.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise IntervalCalculus InnerProductSpace

namespace Papers.arxiv_2502_12506

/-! ### Modified `ε`-KKT Points (Definition 4.3, Remark 4.3) -/

section ModifiedKKT

variable {H K J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Definition 4.3: Given `eps ≥ 0`, a feasible point `x₀ ∈ feasibleSet g` is a *modified
`eps`-KKT point* of MIOP if there exist `x_eps : H`, multipliers `lam : K → ℝ` and `μ : J → ℝ`,
and subgradients `u_star k ∈ ∂^0 F_k(x_eps)`, `v_star j ∈ ∂^0 g_j(x_eps)` satisfying
`‖x_eps - x₀‖ ≤ √eps`, `lam ≥ 0`, `∑ k, lam k = 1`, `μ ≥ 0`,
`‖∑ k, lam k • u_star k + ∑ j, μ j • v_star j‖ ≤ √eps`, and `-eps ≤ ∑ j, μ j * g j x₀`. -/
def IsModifiedEpsKKTPoint [Fintype K] [Fintype J] (F : K → H → NonemptyInterval ℝ)
    (g : J → H → ℝ) (eps : ℝ) (x₀ : H) : Prop :=
  x₀ ∈ feasibleSet g ∧
    ∃ (x_eps : H) (lam : K → ℝ) (μ : J → ℝ) (u_star : K → H) (v_star : J → H),
      ‖x_eps - x₀‖ ≤ Real.sqrt eps ∧
      (∀ k, 0 ≤ lam k) ∧
      (∑ k : K, lam k = 1) ∧
      (∀ j, 0 ≤ μ j) ∧
      (∀ k, u_star k ∈ ivfWeakGenGrad (F k) x_eps) ∧
      (∀ j, v_star j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) x_eps) ∧
      ‖(∑ k : K, lam k • u_star k) + (∑ j : J, μ j • v_star j)‖ ≤ Real.sqrt eps ∧
      -eps ≤ ∑ j : J, μ j * g j x₀

omit [FiniteDimensional ℝ H] in
/-- Definitional unfolding of `IsModifiedEpsKKTPoint`. -/
theorem isModifiedEpsKKTPoint_def [Fintype K] [Fintype J] (F : K → H → NonemptyInterval ℝ)
    (g : J → H → ℝ) (eps : ℝ) (x₀ : H) :
    IsModifiedEpsKKTPoint F g eps x₀ ↔
      x₀ ∈ feasibleSet g ∧
        ∃ (x_eps : H) (lam : K → ℝ) (μ : J → ℝ) (u_star : K → H) (v_star : J → H),
          ‖x_eps - x₀‖ ≤ Real.sqrt eps ∧
          (∀ k, 0 ≤ lam k) ∧
          (∑ k : K, lam k = 1) ∧
          (∀ j, 0 ≤ μ j) ∧
          (∀ k, u_star k ∈ ivfWeakGenGrad (F k) x_eps) ∧
          (∀ j, v_star j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) x_eps) ∧
          ‖(∑ k : K, lam k • u_star k) + (∑ j : J, μ j • v_star j)‖ ≤ Real.sqrt eps ∧
          -eps ≤ ∑ j : J, μ j * g j x₀ :=
  Iff.rfl

/-- Remark 4.3(i): For `eps = 0`, a modified `0`-KKT point of MIOP coincides with a KKT point
(`IsKKTPoint F g x₀`). -/
theorem isModifiedEpsKKTPoint_zero_iff_isKKTPoint [Fintype K] [Fintype J]
    {F : K → H → NonemptyInterval ℝ} {g : J → H → ℝ} (hg : ∀ j, LocallyLipschitz (g j))
    {x₀ : H} :
    IsModifiedEpsKKTPoint F g 0 x₀ ↔ IsKKTPoint F g x₀ := by
  classical
  constructor
  · rintro ⟨hx₀S, x_eps, lam, μ, u_star, v_star, hx_dist, hlam0, hlam1, hμ0, hu_star, hv_star,
      hstat, hcomp⟩
    rw [Real.sqrt_zero, norm_le_zero_iff, sub_eq_zero] at hx_dist
    subst hx_dist
    rw [Real.sqrt_zero, norm_le_zero_iff] at hstat
    rw [neg_zero] at hcomp
    have hcomp_each : ∀ j : J, μ j * g j x_eps = 0 := by
      have hnonpos : ∀ j ∈ (Finset.univ : Finset J), μ j * g j x_eps ≤ 0 :=
        fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ0 j) (hx₀S j)
      have hsum0 : ∑ j : J, μ j * g j x_eps = 0 :=
        le_antisymm (Finset.sum_nonpos hnonpos) hcomp
      intro j
      exact (Finset.sum_eq_zero_iff_of_nonpos hnonpos).1 hsum0 j (Finset.mem_univ j)
    refine ⟨hx₀S, lam, μ, u_star, v_star, hlam0, hlam1, hμ0, hcomp_each, hu_star,
      fun j _ ↦ hv_star j, Finset.univ.filter (fun j ↦ j ∈ activeIndices g x_eps),
      fun j ↦ by simp, ?_⟩
    have hsum_act : (∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ activeIndices g x_eps), μ j • v_star j) =
        ∑ j : J, μ j • v_star j := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      have hgj_ne : g j x_eps ≠ 0 := by simpa using hj_not
      have hμj0 : μ j = 0 := (mul_eq_zero.1 (hcomp_each j)).resolve_right hgj_ne
      rw [hμj0, zero_smul]
    rw [hsum_act]
    exact hstat
  · rintro ⟨hx₀S, lam, μ, u_star, z_star, hlam0, hlam1, hμ0, hcomp_each, hu_star, hz_star,
      I_act, hI_act, hstat⟩
    let v_star : J → H := fun j ↦
      if hj : j ∈ activeIndices g x₀ then z_star j
      else ((VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
        (hg j) x₀).nonempty_clarkeGradSubdiff).some
    have hv_star : ∀ j, v_star j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) x₀ := by
      intro j
      dsimp [v_star]
      split_ifs with hj
      · exact hz_star j hj
      · exact ((VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
          (hg j) x₀).nonempty_clarkeGradSubdiff).some_mem
    have hsum_act : (∑ j ∈ I_act, μ j • z_star j) = ∑ j : J, μ j • v_star j := by
      have hcongr : (∑ j ∈ I_act, μ j • z_star j) = ∑ j ∈ I_act, μ j • v_star j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_act : j ∈ activeIndices g x₀ := (hI_act j).1 hj
        dsimp [v_star]
        split_ifs
        rfl
      rw [hcongr]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      have hj_not_act : j ∉ activeIndices g x₀ := fun hmem ↦ hj_not ((hI_act j).2 hmem)
      have hμj0 : μ j = 0 :=
        (mul_eq_zero.1 (hcomp_each j)).resolve_right (mem_activeIndices_iff.not.1 hj_not_act)
      rw [hμj0, zero_smul]
    refine ⟨hx₀S, x₀, lam, μ, u_star, v_star, by simp, hlam0, hlam1, hμ0, hu_star, hv_star,
      ?_, ?_⟩
    · rw [← hsum_act, hstat, norm_zero, Real.sqrt_zero]
    · simp [hcomp_each]

end ModifiedKKT

/-! ### Clarke Normal Cone Intersection Rule (Lemma 4.2) -/

section Lemma4_2

/-- Lemma 4.2: If `S₁` and `S₂` are closed subsets of a finite-dimensional real inner product
space `H`, `u ∈ S₁ ∩ S₂`, and `(-N_{S₁}(u)) ∩ N_{S₂}(u) = {0}`, then
`N_{S₁ ∩ S₂}(u) ⊆ N_{S₁}(u) + N_{S₂}(u)`. -/
theorem clarkeNormalCone_inter_subset_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {S₁ S₂ : Set H}
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) {u : H} (hu₁ : u ∈ S₁) (hu₂ : u ∈ S₂)
    (hqual : (-VariationalAnalysis.clarkeNormalCone S₁ u) ∩
      VariationalAnalysis.clarkeNormalCone S₂ u = {0}) :
    VariationalAnalysis.clarkeNormalCone (S₁ ∩ S₂) u ⊆
      VariationalAnalysis.clarkeNormalCone S₁ u + VariationalAnalysis.clarkeNormalCone S₂ u :=
  VariationalAnalysis.clarkeNormalCone_inter_subset hS₁ hS₂ hu₁ hu₂ hqual.subset

end Lemma4_2

/-! ### Sequential Approximate KKT Conditions (Theorem 4.4, Corollary 4.2) -/

section SequentialApproxKKT

private lemma isLocallyLipschitzAt_smul_real_seq {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {x : E} (hf : VariationalAnalysis.IsLocallyLipschitzAt f x)
    (c : ℝ) : VariationalAnalysis.IsLocallyLipschitzAt (c • f) x := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, U, hU, fun y hy z hz ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  calc |c| * |f y - f z| ≤ |c| * (K * ‖y - z‖) :=
        mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)
    _ = (|c| * K) * ‖y - z‖ := by ring

private lemma isLocallyLipschitzAt_finset_sup'_seq {E ι : Type*} [SeminormedAddCommGroup E]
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

private lemma isLocalMin_add_mul_infDist_on_closed {H : Type*} [NormedAddCommGroup H]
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

private lemma unconstrained_kkt_on_closed {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype K] [Nonempty K]
    {F : K → H → NonemptyInterval ℝ} (hF : ∀ k, LocallyLipschitz (F k))
    {X : Set H} (hX_closed : IsClosed X)
    {y : H} (hy_min : y ∈ weakMinimalSet F X) :
    ∃ (lam : K → ℝ) (u_star : K → H) (n_X : H),
      (∀ k, 0 ≤ lam k) ∧ (∑ k : K, lam k = 1) ∧
      (∀ k, u_star k ∈ ivfWeakGenGrad (F k) y) ∧
      n_X ∈ VariationalAnalysis.clarkeNormalCone X y ∧
      (∑ k : K, lam k • u_star k) + n_X = 0 := by
  classical
  let s : Finset (K × Fin 2) := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let ψ : K × Fin 2 → H → ℝ := fun p u ↦
    if p.2 = 0 then (F p.1 u).center - (F p.1 y).center
    else (F p.1 u).width - (F p.1 y).width
  let φ : H → ℝ := fun u ↦ s.sup' hs (fun p ↦ ψ p u)
  have hφ_nonneg_on : ∀ u ∈ X, 0 ≤ φ u := by
    intro u huX
    by_contra! hlt
    refine hy_min.2 ⟨u, huX, fun k ↦ ?_⟩
    rw [NonemptyInterval.ltCW_def]
    have h0 : ψ (k, 0) u ≤ φ u := Finset.le_sup' (fun p ↦ ψ p u) (Finset.mem_univ (k, 0))
    have h1 : ψ (k, 1) u ≤ φ u := Finset.le_sup' (fun p ↦ ψ p u) (Finset.mem_univ (k, 1))
    simp only [ψ, ↓reduceIte, one_ne_zero] at h0 h1
    exact ⟨by linarith, by linarith⟩
  have hφ_y : φ y = 0 := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro p _
      by_cases hp : p.2 = 0 <;> simp [ψ, hp]
    · exact hφ_nonneg_on y hy_min.1
  have hψ_lip : ∀ p ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (ψ p) y := by
    intro p _
    have hcw := NonemptyInterval.locallyLipschitz_iff_center_and_width.1 (hF p.1)
    by_cases hp : p.2 = 0
    · simp only [ψ, hp, ↓reduceIte]
      have heq : (fun u ↦ (F p.1 u).center - (F p.1 y).center) =
          (fun u ↦ (F p.1 u).center) + (fun _ ↦ -(F p.1 y).center) := by
        ext u; simp [sub_eq_add_neg]
      rw [heq]
      exact (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hcw.1 y).add
        ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩
    · simp only [ψ, hp, ↓reduceIte]
      have heq : (fun u ↦ (F p.1 u).width - (F p.1 y).width) =
          (fun u ↦ (F p.1 u).width) + (fun _ ↦ -(F p.1 y).width) := by
        ext u; simp [sub_eq_add_neg]
      rw [heq]
      exact (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hcw.2 y).add
        ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩
  obtain ⟨L, hL_nonneg, hL_lip⟩ := isLocallyLipschitzAt_finset_sup'_seq hs ψ y hψ_lip
  have hloc_min : IsLocalMin (fun u : H ↦ φ u + (L + 1) * Metric.infDist u X) y :=
    isLocalMin_add_mul_infDist_on_closed hX_closed hL_nonneg ⟨hL_nonneg, hL_lip⟩ hy_min.1
      (fun u hu ↦ by rw [hφ_y]; exact hφ_nonneg_on u hu)
  have h0_sub := VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin hloc_min
  have hinf_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun u : H ↦ Metric.infDist u X) y :=
    ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun a _ b _ ↦ by
      simpa [one_mul, dist_eq_norm, Real.dist_eq] using
        (Metric.lipschitz_infDist_pt X).dist_le_mul a b⟩
  have heq_pen : (fun u : H ↦ φ u + (L + 1) * Metric.infDist u X) =
      φ + ((L + 1) • fun u : H ↦ Metric.infDist u X) := by ext u; simp
  rw [heq_pen] at h0_sub
  obtain ⟨g_φ, hg_φ, g₂, hg₂, hsum12⟩ := Set.mem_add.1
    (VariationalAnalysis.clarkeGradSubdiff_add_subset ⟨L, hL_nonneg, hL_lip⟩
      (isLocallyLipschitzAt_smul_real_seq hinf_lip (L + 1)) h0_sub)
  rw [VariationalAnalysis.clarkeGradSubdiff_smul hinf_lip (L + 1), Set.mem_smul_set] at hg₂
  obtain ⟨g_inf, hg_inf, rfl⟩ := hg₂
  have hn_cone : (L + 1) • g_inf ∈ VariationalAnalysis.clarkeNormalCone X y :=
    VariationalAnalysis.smul_mem_clarkeNormalCone (by positivity)
      (VariationalAnalysis.clarkeGradSubdiff_infDist_subset_clarkeNormalCone
        ⟨y, hy_min.1⟩ hX_closed hy_min.1 hg_inf)
  have hsub1 := VariationalAnalysis.clarkeGradSubdiff_finset_sup'_subset hs ψ hψ_lip hg_φ
  have hsub2 : convexHull ℝ (⋃ p ∈ s.filter (fun p ↦ ψ p y = s.sup' hs (fun q ↦ ψ q y)),
      VariationalAnalysis.clarkeGradSubdiff (ψ p) y) ⊆
      convexHull ℝ (⋃ k : K, ivfWeakGenGrad (F k) y) := by
    refine convexHull_mono
      (Set.iUnion₂_subset fun (p : K × Fin 2) _ ↦ Set.subset_iUnion_of_subset p.1 ?_)
    by_cases hp2 : p.2 = 0
    · have heq : ψ p = (fun u ↦ (F p.1 u).center) + (fun _ ↦ -(F p.1 y).center) := by
        ext u; simp [ψ, hp2]; ring
      rw [heq]
      have hadd := VariationalAnalysis.clarkeGradSubdiff_add_subset
        (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
          (NonemptyInterval.locallyLipschitz_iff_center_and_width.1 (hF p.1)).1 y)
        (by refine ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩ :
          VariationalAnalysis.IsLocallyLipschitzAt (fun _ : H ↦ -(F p.1 y).center) y)
      intro v hv
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Set.mem_add.1 (hadd hv)
      rw [VariationalAnalysis.clarkeGradSubdiff_const, Set.mem_singleton_iff] at hv₂
      rw [hv₂, add_zero]
      exact clarkeGradSubdiff_center_subset_ivfWeakGenGrad (F p.1) y hv₁
    · have heq : ψ p = (fun u ↦ (F p.1 u).width) + (fun _ ↦ -(F p.1 y).width) := by
        ext u; simp [ψ, hp2]; ring
      rw [heq]
      have hadd := VariationalAnalysis.clarkeGradSubdiff_add_subset
        (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
          (NonemptyInterval.locallyLipschitz_iff_center_and_width.1 (hF p.1)).2 y)
        (by refine ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩ :
          VariationalAnalysis.IsLocallyLipschitzAt (fun _ : H ↦ -(F p.1 y).width) y)
      intro v hv
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Set.mem_add.1 (hadd hv)
      rw [VariationalAnalysis.clarkeGradSubdiff_const, Set.mem_singleton_iff] at hv₂
      rw [hv₂, add_zero]
      exact clarkeGradSubdiff_width_subset_ivfWeakGenGrad (F p.1) y hv₁
  let M : Set H :=
    {z | ∃ (lam : K → ℝ) (u_star : K → H),
      (∀ k, 0 ≤ lam k) ∧ (∑ k : K, lam k = 1) ∧
      (∀ k, u_star k ∈ ivfWeakGenGrad (F k) y) ∧ z = ∑ k, lam k • u_star k}
  have hM_conv : Convex ℝ M := by
    rintro _ ⟨w₁, ξ₁, hw₁0, hw₁1, hξ₁, rfl⟩ _ ⟨w₂, ξ₂, hw₂0, hw₂1, hξ₂, rfl⟩ a b ha hb hab
    let w : K → ℝ := fun k ↦ a * w₁ k + b * w₂ k
    let ξ : K → H := fun k ↦
      if hw : w k = 0 then (nonempty_ivfWeakGenGrad_of_locallyLipschitz (hF k) y).some
      else ((a * w₁ k) / w k) • ξ₁ k + ((b * w₂ k) / w k) • ξ₂ k
    refine ⟨w, ξ, fun k ↦ add_nonneg (mul_nonneg ha (hw₁0 k)) (mul_nonneg hb (hw₂0 k)),
      ?_, fun k ↦ ?_, ?_⟩
    · dsimp [w]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁1, hw₂1]
      linarith
    · dsimp [ξ]
      split_ifs with hw0
      · exact (nonempty_ivfWeakGenGrad_of_locallyLipschitz (hF k) y).some_mem
      · have hw_pos : 0 < w k := lt_of_le_of_ne
          (add_nonneg (mul_nonneg ha (hw₁0 k)) (mul_nonneg hb (hw₂0 k))) (Ne.symm hw0)
        refine convex_ivfWeakGenGrad (F k) y (hξ₁ k) (hξ₂ k)
          (div_nonneg (mul_nonneg ha (hw₁0 k)) hw_pos.le)
          (div_nonneg (mul_nonneg hb (hw₂0 k)) hw_pos.le) ?_
        rw [← add_div, div_self hw0]
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [ξ]
      split_ifs with hw0
      · have h1 : 0 ≤ a * w₁ k := mul_nonneg ha (hw₁0 k)
        have h2 : 0 ≤ b * w₂ k := mul_nonneg hb (hw₂0 k)
        have ha1 : a * w₁ k = 0 := by dsimp [w] at hw0; linarith
        have hb2 : b * w₂ k = 0 := by dsimp [w] at hw0; linarith
        rw [hw0, zero_smul, smul_smul, smul_smul, ha1, hb2, zero_smul, zero_smul, add_zero]
      · simp only [smul_add, smul_smul, mul_comm (w k), div_mul_cancel₀ _ hw0]
  have hsub_M : (⋃ k : K, ivfWeakGenGrad (F k) y) ⊆ M := by
    rintro z hz
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hz
    let w : K → ℝ := Function.update 0 k₀ 1
    let ξ : K → H := fun k ↦
      if h : k = k₀ then z else (nonempty_ivfWeakGenGrad_of_locallyLipschitz (hF k) y).some
    refine ⟨w, ξ, fun k ↦ ?_, ?_, fun k ↦ ?_, ?_⟩
    · dsimp [w]; by_cases h : k = k₀ <;> simp [h]
    · dsimp [w]
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ k₀))
    · dsimp [ξ]; split_ifs with h
      · subst h; exact hk₀
      · exact (nonempty_ivfWeakGenGrad_of_locallyLipschitz (hF k) y).some_mem
    · rw [Finset.sum_eq_single k₀]
      · simp [w, ξ]
      · intro k _ hne; simp [w, hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ k₀))
  obtain ⟨lam, u_star, hlam0, hlam1, hu_star, rfl⟩ := convexHull_min hsub_M hM_conv (hsub2 hsub1)
  exact ⟨lam, u_star, (L + 1) • g_inf, hlam0, hlam1, hu_star, hn_cone, hsum12⟩

private lemma pert_ivf_locallyLipschitz {H K : Type*} [NormedAddCommGroup H]
    {F : K → H → NonemptyInterval ℝ} (hF : ∀ k, LocallyLipschitz (F k))
    {c : K → ℝ} (hc : ∀ k, 0 ≤ c k) (y : H) :
    ∀ k, LocallyLipschitz (fun u : H ↦
      F k u + NonemptyInterval.ofZeroRight (c k * dist u y) (mul_nonneg (hc k) dist_nonneg)) := by
  intro k
  have hcw := NonemptyInterval.locallyLipschitz_iff_center_and_width.1 (hF k)
  have hpen : LocallyLipschitz (fun u : H ↦ (c k / 2) * dist u y) :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.2 fun (_ : H) ↦
      ⟨c k / 2, by linarith [hc k], Set.univ, Filter.univ_mem, fun u _ v _ ↦ by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith [hc k])]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq, dist_eq_norm] using abs_dist_sub_le u v y)
          (by linarith [hc k])⟩
  refine NonemptyInterval.locallyLipschitz_iff_center_and_width.2 ⟨?_, ?_⟩
  · have heq : (fun u : H ↦
        (F k u + NonemptyInterval.ofZeroRight (c k * dist u y)
          (mul_nonneg (hc k) dist_nonneg)).center) =
        fun u ↦ (F k u).center + (c k / 2) * dist u y := by
      ext u
      simp only [NonemptyInterval.center_add, NonemptyInterval.center_ofZeroRight]
      ring
    rw [heq]
    exact hcw.1.add hpen
  · have heq : (fun u : H ↦
        (F k u + NonemptyInterval.ofZeroRight (c k * dist u y)
          (mul_nonneg (hc k) dist_nonneg)).width) =
        fun u ↦ (F k u).width + (c k / 2) * dist u y := by
      ext u
      simp only [NonemptyInterval.width_add, NonemptyInterval.width_ofZeroRight]
      ring
    rw [heq]
    exact hcw.2.add hpen

private lemma exists_subseq_weakEpsMinimal_on_ball {H K J : Type*} [NormedAddCommGroup H]
    [Finite K]
    {F : K → H → NonemptyInterval ℝ} (hF : ∀ k, LocallyLipschitz (F k))
    {g : J → H → ℝ} {u_bar : H} {δ' : ℝ} (hδ'_pos : 0 < δ')
    (hX_min : ∀ z ∈ feasibleSet g ∩ Metric.closedBall u_bar δ',
      ¬ ∀ k : K, NonemptyInterval.ltCW (F k z) (F k u_bar))
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i)
    {x : ℕ → H} (hxS : ∀ i, x i ∈ feasibleSet g) (hx_lim : Tendsto x atTop (𝓝 u_bar)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i : ℕ, dist (x (φ i)) u_bar < δ' / 2 ∧
        x (φ i) ∈ weakEpsMinimalSet F (feasibleSet g ∩ Metric.closedBall u_bar δ')
          (fun _ ↦ r i) (fun _ ↦ (hr_pos i).le) := by
  classical
  let X : Set H := feasibleSet g ∩ Metric.closedBall u_bar δ'
  have hcont_c : ∀ k : K, Tendsto (fun n ↦ (F k (x n)).center) atTop (𝓝 (F k u_bar).center) :=
    fun k ↦ ((NonemptyInterval.locallyLipschitz_iff_center_and_width.1 (hF k)).1.continuous.tendsto
      u_bar).comp hx_lim
  have hcont_w : ∀ k : K, Tendsto (fun n ↦ (F k (x n)).width) atTop (𝓝 (F k u_bar).width) :=
    fun k ↦ ((NonemptyInterval.locallyLipschitz_iff_center_and_width.1 (hF k)).2.continuous.tendsto
      u_bar).comp hx_lim
  have hev_ball : ∀ᶠ n in atTop, dist (x n) u_bar < δ' / 2 :=
    hx_lim.eventually (Metric.ball_mem_nhds u_bar (half_pos hδ'_pos))
  have hex_idx : ∀ (m : ℕ) (i : ℕ), ∃ N ≥ m,
      dist (x N) u_bar < δ' / 2 ∧
      x N ∈ weakEpsMinimalSet F X (fun _ ↦ r i) (fun _ ↦ (hr_pos i).le) := by
    intro m i
    have hev_c : ∀ᶠ n in atTop, ∀ k : K,
        |(F k (x n)).center - (F k u_bar).center| < r i / 2 :=
      Filter.eventually_all.2 fun k ↦
        Metric.tendsto_nhds.1 (hcont_c k) (r i / 2) (half_pos (hr_pos i))
    have hev_w : ∀ᶠ n in atTop, ∀ k : K,
        |(F k (x n)).width - (F k u_bar).width| < r i / 2 :=
      Filter.eventually_all.2 fun k ↦
        Metric.tendsto_nhds.1 (hcont_w k) (r i / 2) (half_pos (hr_pos i))
    obtain ⟨N, hNm, hN_ball, hNc, hNw⟩ :=
      (eventually_ge_atTop m |>.and (hev_ball.and (hev_c.and hev_w))).exists
    refine ⟨N, hNm, hN_ball, ⟨⟨hxS N, by rw [Metric.mem_closedBall]; linarith⟩, ?_⟩⟩
    rintro ⟨u', hu'X, hlt⟩
    refine hX_min u' hu'X fun k ↦ ?_
    have hk := hlt k
    rw [NonemptyInterval.ltCW_def] at hk ⊢
    have hkc := hk.1
    have hkw := hk.2
    rw [NonemptyInterval.center_add, NonemptyInterval.center_ofZeroRight] at hkc
    rw [NonemptyInterval.width_add, NonemptyInterval.width_ofZeroRight] at hkw
    have hc_lt : (F k (x N)).center < (F k u_bar).center + r i / 2 :=
      by linarith [(abs_lt.1 (hNc k)).2]
    have hw_lt : (F k (x N)).width < (F k u_bar).width + r i / 2 :=
      by linarith [(abs_lt.1 (hNw k)).2]
    exact ⟨by linarith, by linarith⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex_idx 0 0))
    fun i prev ↦ Classical.choose (hex_idx (prev + 1) (i + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ fun i ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex_idx (φ i + 1) (i + 1))).1, fun i ↦ ?_⟩
  cases i with
  | zero => exact (Classical.choose_spec (hex_idx 0 0)).2
  | succ i => exact (Classical.choose_spec (hex_idx (φ i + 1) (i + 1))).2

private lemma exists_approxKKT_from_weakEpsMinimal {H K J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype K] [Nonempty K] [Fintype J]
    {F : K → H → NonemptyInterval ℝ} (hF : ∀ k, LocallyLipschitz (F k))
    {g : J → H → ℝ} (hg : ∀ j, LocallyLipschitz (g j))
    {u_bar z : H} {δ' r : ℝ} (hr_pos : 0 < r) (hsqrt_r_le : Real.sqrt r ≤ δ' / 4)
    (hS_closed : IsClosed (feasibleSet g))
    (hX_bcq : ∀ y ∈ feasibleSet g ∩ Metric.closedBall u_bar δ', HoldsBCQ g y)
    (hz_dist : dist z u_bar < δ' / 2)
    (hz_min : z ∈ weakEpsMinimalSet F (feasibleSet g ∩ Metric.closedBall u_bar δ')
      (fun _ ↦ r) (fun _ ↦ hr_pos.le)) :
    ∃ y ∈ feasibleSet g,
      ‖z - y‖ ≤ Real.sqrt r ∧
      ∃ (lam : K → ℝ) (μ : J → ℝ) (u_star : K → H) (v_star : J → H),
        (∀ k, 0 ≤ lam k) ∧
        (∑ k : K, lam k = 1) ∧
        (∀ j, 0 ≤ μ j) ∧
        (∀ k, u_star k ∈ ivfWeakGenGrad (F k) y) ∧
        (∀ j, v_star j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) y) ∧
        ‖(∑ k : K, lam k • u_star k) + (∑ j : J, μ j • v_star j)‖ ≤ Real.sqrt r ∧
        (∑ j : J, μ j * g j y) = 0 := by
  classical
  let X : Set H := feasibleSet g ∩ Metric.closedBall u_bar δ'
  have hX_closed : IsClosed X := hS_closed.inter Metric.isClosed_closedBall
  obtain ⟨y, _, hy_dist, hy_qmin⟩ :=
    multiobjective_ivf_ekeland_componentwise_on hX_closed
      (fun k ↦ NonemptyInterval.Continuous.isCWLowerSemicontinuous (hF k).continuous)
      hr_pos hz_min
  let F_pert : K → H → NonemptyInterval ℝ := fun k u ↦
    F k u + NonemptyInterval.ofZeroRight (Real.sqrt r * dist u y)
      (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
  have hy_weakMin_X : y ∈ weakMinimalSet F_pert X :=
    mem_weakEpsQuasiMinimalSet_iff_mem_weakMinimalSet_perturbed.1 hy_qmin
  have hyX : y ∈ X := hy_weakMin_X.1
  have hy_z_norm : ‖z - y‖ ≤ Real.sqrt r := by
    simpa [dist_eq_norm, norm_sub_rev] using hy_dist
  obtain ⟨lam, u_pert, n_X, hlam0, hlam1, hu_pert, hn_X, hsum_X⟩ :=
    unconstrained_kkt_on_closed (pert_ivf_locallyLipschitz hF (fun _ ↦ Real.sqrt_nonneg _) y)
      hX_closed hy_weakMin_X
  have hy_int_ball : Metric.closedBall u_bar δ' ∈ 𝓝 y := by
    refine IsOpen.mem_nhds Metric.isOpen_ball ?_ |> fun h ↦
      Filter.mem_of_superset h Metric.ball_subset_closedBall
    rw [Metric.mem_ball]
    calc dist y u_bar ≤ dist y z + dist z u_bar := dist_triangle _ _ _
      _ = ‖z - y‖ + dist z u_bar := by rw [dist_comm y z, dist_eq_norm]
      _ < δ' := by linarith [Real.sqrt_nonneg r]
  have hn_ball_zero : VariationalAnalysis.clarkeNormalCone (Metric.closedBall u_bar δ') y = {0} :=
    VariationalAnalysis.clarkeNormalCone_eq_singleton_zero_of_mem_nhds hy_int_ball
  have hqual : (-VariationalAnalysis.clarkeNormalCone (feasibleSet g) y) ∩
      VariationalAnalysis.clarkeNormalCone (Metric.closedBall u_bar δ') y ⊆ {0} := by
    rw [hn_ball_zero]
    exact Set.inter_subset_right
  have hn_inter := VariationalAnalysis.clarkeNormalCone_inter_subset
    hS_closed Metric.isClosed_closedBall hyX.1 hyX.2 hqual hn_X
  obtain ⟨n_S, hn_S, n_B, hn_B, rfl⟩ := Set.mem_add.1 hn_inter
  rw [hn_ball_zero, Set.mem_singleton_iff] at hn_B
  rw [hn_B, add_zero] at hsum_X
  obtain ⟨μ, z_star, hμ0, hμ_out, hz_star, hn_S_eq⟩ :=
    mem_clarkeNormalCone_feasibleSet_iff_exists_mul hg (hX_bcq y hyX) hn_S
  have hpert_split : ∀ k, ∃ (u_k : H) (b_k : H),
      u_k ∈ ivfWeakGenGrad (F k) y ∧
      b_k ∈ Metric.closedBall (0 : H) (Real.sqrt r) ∧
      u_pert k = u_k + b_k := by
    intro k
    have hsub : ivfWeakGenGrad (F_pert k) y ⊆
        ivfWeakGenGrad (F k) y + Metric.closedBall (0 : H) (Real.sqrt r) := by
      have heq : F_pert k = fun u ↦
          F k u + NonemptyInterval.ofZeroRight (Real.sqrt r * ‖u - y‖)
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) := by
        funext u
        apply NonemptyInterval.ext_center_width <;>
          simp [F_pert, NonemptyInterval.center_add, NonemptyInterval.width_add,
            NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight, dist_eq_norm]
      rw [heq]
      exact ivfWeakGenGrad_add_ofZeroRight_norm_subset (hF k) y y (Real.sqrt_nonneg _)
    obtain ⟨u_k, hu_k, b_k, hb_k, hsum_k⟩ := Set.mem_add.1 (hsub (hu_pert k))
    exact ⟨u_k, b_k, hu_k, hb_k, hsum_k.symm⟩
  choose u_star b_k hu_star hb_k hu_pert_eq using hpert_split
  let v_star : J → H := fun j ↦
    if hj : j ∈ activeIndices g y then z_star j
    else ((VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (hg j) y).nonempty_clarkeGradSubdiff).some
  have hv_star : ∀ j, v_star j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) y := by
    intro j
    dsimp [v_star]
    split_ifs with hj
    · exact hz_star j hj
    · exact ((VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
        (hg j) y).nonempty_clarkeGradSubdiff).some_mem
  have hn_S_v : n_S = ∑ j : J, μ j • v_star j := by
    rw [hn_S_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ activeIndices g y
    · dsimp [v_star]; simp [hj]
    · rw [hμ_out j hj, zero_smul, zero_smul]
  have hstat_eq : (∑ k : K, lam k • u_star k) + (∑ j : J, μ j • v_star j) =
      -(∑ k : K, lam k • b_k k) := by
    have h1 : (∑ k : K, lam k • u_pert k) =
        (∑ k : K, lam k • u_star k) + ∑ k : K, lam k • b_k k := by
      calc (∑ k : K, lam k • u_pert k)
          = ∑ k : K, (lam k • u_star k + lam k • b_k k) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hu_pert_eq k, smul_add]
        _ = (∑ k : K, lam k • u_star k) + ∑ k : K, lam k • b_k k := Finset.sum_add_distrib
    rw [← hn_S_v]
    rw [h1, add_right_comm] at hsum_X
    exact eq_neg_of_add_eq_zero_left hsum_X
  have hstat_norm : ‖(∑ k : K, lam k • u_star k) + (∑ j : J, μ j • v_star j)‖ ≤
      Real.sqrt r := by
    rw [hstat_eq, norm_neg]
    calc ‖∑ k : K, lam k • b_k k‖
        ≤ ∑ k : K, ‖lam k • b_k k‖ := norm_sum_le _ _
      _ = ∑ k : K, lam k * ‖b_k k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hlam0 k)]
      _ ≤ ∑ k : K, lam k * Real.sqrt r := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hb_norm : ‖b_k k‖ ≤ Real.sqrt r := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hb_k k
          exact mul_le_mul_of_nonneg_left hb_norm (hlam0 k)
      _ = (∑ k : K, lam k) * Real.sqrt r := (Finset.sum_mul _ _ _).symm
      _ = Real.sqrt r := by rw [hlam1, one_mul]
  refine ⟨y, hyX.1, hy_z_norm, lam, μ, u_star, v_star, hlam0, hlam1, hμ0, hu_star, hv_star,
    hstat_norm, ?_⟩
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j ∈ activeIndices g y
  · rw [mem_activeIndices_iff.1 hj, mul_zero]
  · rw [hμ_out j hj, zero_mul]

/-- Theorem 4.4: Let `u_bar ∈ S` be a locally weak minimal solution of MIOP, let BCQ hold on a
neighborhood of `u_bar` in `S`, and let `eps_i > 0`. Then for every sequence `{x_i}` in `S`
converging to `u_bar`, there is a subsequence `{x (φ i)}` of `{x_i}` such that for every `i`,
there exists `y_i ∈ S` with `‖x (φ i) - y_i‖ ≤ √(eps_i)` satisfying the approximate KKT
conditions `(4.6)` and `(4.7)`. -/
theorem approx_kkt_necessary_isLocallyWeakMinimal {H K J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype K] [Nonempty K] [Fintype J]
    {F : K → H → NonemptyInterval ℝ} (hF : ∀ k, LocallyLipschitz (F k))
    {g : J → H → ℝ} (hg : ∀ j, LocallyLipschitz (g j))
    {u_bar : H} (hu_bar : IsLocallyWeakMinimal F (feasibleSet g) u_bar)
    (hbcq_nhds : ∀ᶠ u in 𝓝 u_bar, u ∈ feasibleSet g → HoldsBCQ g u)
    {eps : ℕ → ℝ} (heps_pos : ∀ i, 0 < eps i)
    {x : ℕ → H} (hxS : ∀ i, x i ∈ feasibleSet g) (hx_lim : Tendsto x atTop (𝓝 u_bar)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i : ℕ, ∃ y ∈ feasibleSet g,
        ‖x (φ i) - y‖ ≤ Real.sqrt (eps i) ∧
        ∃ (lam : K → ℝ) (μ : J → ℝ) (u_star : K → H) (v_star : J → H),
          (∀ k, 0 ≤ lam k) ∧
          (∑ k : K, lam k = 1) ∧
          (∀ j, 0 ≤ μ j) ∧
          (∀ k, u_star k ∈ ivfWeakGenGrad (F k) y) ∧
          (∀ j, v_star j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) y) ∧
          ‖(∑ k : K, lam k • u_star k) + (∑ j : J, μ j • v_star j)‖ ≤ Real.sqrt (eps i) ∧
          (∑ j : J, μ j * g j y) = 0 := by
  obtain ⟨_, U₀, hU₀_nhds, hU₀_min⟩ := hu_bar
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem hU₀_nhds hbcq_nhds)
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hδ'_lt : δ' < δ := by dsimp [δ']; linarith
  have hS_closed : IsClosed (feasibleSet g) :=
    isClosed_feasibleSet fun j ↦ (hg j).continuous.lowerSemicontinuous
  have hX_min : ∀ z ∈ feasibleSet g ∩ Metric.closedBall u_bar δ',
      ¬ ∀ k : K, NonemptyInterval.ltCW (F k z) (F k u_bar) := by
    intro z ⟨hzS, hz_ball⟩ hlt
    have hz_U₀ : z ∈ U₀ := (hδ_sub (by
      rw [Metric.mem_ball]
      have hz_le : dist z u_bar ≤ δ' := by simpa [Metric.mem_closedBall] using hz_ball
      linarith)).1
    exact hU₀_min ⟨z, ⟨hzS, hz_U₀⟩, hlt⟩
  have hX_bcq : ∀ y ∈ feasibleSet g ∩ Metric.closedBall u_bar δ', HoldsBCQ g y := by
    intro y ⟨hyS, hy_ball⟩
    exact (hδ_sub (by
      rw [Metric.mem_ball]
      have hy_le : dist y u_bar ≤ δ' := by simpa [Metric.mem_closedBall] using hy_ball
      linarith)).2 hyS
  let r : ℕ → ℝ := fun i ↦ min (eps i) ((δ' / 4) ^ 2)
  have hr_pos : ∀ i, 0 < r i := fun i ↦ lt_min (heps_pos i) (by positivity)
  have hr_le_eps : ∀ i, r i ≤ eps i := fun i ↦ min_le_left _ _
  have hsqrt_r_le : ∀ i, Real.sqrt (r i) ≤ δ' / 4 := by
    intro i
    calc Real.sqrt (r i) ≤ Real.sqrt ((δ' / 4) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = δ' / 4 := Real.sqrt_sq (by positivity)
  obtain ⟨φ, hφ_mono, hφ_prop⟩ :=
    exists_subseq_weakEpsMinimal_on_ball hF hδ'_pos hX_min hr_pos hxS hx_lim
  refine ⟨φ, hφ_mono, fun i ↦ ?_⟩
  obtain ⟨hz_dist, hz_min⟩ := hφ_prop i
  obtain ⟨y, hyS, hy_z_r, lam, μ, u_star, v_star, hlam0, hlam1, hμ0, hu_star, hv_star,
    hstat_r, hcomp⟩ :=
    exists_approxKKT_from_weakEpsMinimal hF hg (hr_pos i) (hsqrt_r_le i) hS_closed hX_bcq
      hz_dist hz_min
  exact ⟨y, hyS, hy_z_r.trans (Real.sqrt_le_sqrt (hr_le_eps i)), lam, μ, u_star, v_star,
    hlam0, hlam1, hμ0, hu_star, hv_star, hstat_r.trans (Real.sqrt_le_sqrt (hr_le_eps i)), hcomp⟩

/-- Corollary 4.2: Let `ε ∈ ℝ^K_+`, let `u_bar ∈ S` be a locally weak `ε`-quasi-minimal solution
of MIOP, let BCQ hold on a neighborhood of `u_bar` in `S`, and let `eps_i > 0`. Then for every
sequence `{x_i}` in `S` converging to `u_bar`, there is a subsequence `{x (φ i)}` such that for
every `i`, there exists `y_i ∈ S` with `‖x (φ i) - y_i‖ ≤ √(eps_i)` satisfying `(4.12)` and
`(4.13)`. -/
theorem approx_kkt_necessary_isLocallyWeakEpsQuasiMinimal {H K J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype K] [Nonempty K] [Fintype J]
    {F : K → H → NonemptyInterval ℝ} (hF : ∀ k, LocallyLipschitz (F k))
    {g : J → H → ℝ} (hg : ∀ j, LocallyLipschitz (g j))
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k)
    {u_bar : H} (hu_bar : IsLocallyWeakEpsQuasiMinimal F (feasibleSet g) ε hε_nonneg u_bar)
    (hbcq_nhds : ∀ᶠ u in 𝓝 u_bar, u ∈ feasibleSet g → HoldsBCQ g u)
    {eps : ℕ → ℝ} (heps_pos : ∀ i, 0 < eps i)
    {x : ℕ → H} (hxS : ∀ i, x i ∈ feasibleSet g) (hx_lim : Tendsto x atTop (𝓝 u_bar)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i : ℕ, ∃ y ∈ feasibleSet g,
        ‖x (φ i) - y‖ ≤ Real.sqrt (eps i) ∧
        ∃ (lam : K → ℝ) (μ : J → ℝ) (u_star : K → H) (v_star : J → H),
          (∀ k, 0 ≤ lam k) ∧
          (∑ k : K, lam k = 1) ∧
          (∀ j, 0 ≤ μ j) ∧
          (∀ k, u_star k ∈ ivfWeakGenGrad (F k) y + Metric.closedBall (0 : H) (ε k)) ∧
          (∀ j, v_star j ∈ VariationalAnalysis.clarkeGradSubdiff (g j) y) ∧
          ‖(∑ k : K, lam k • u_star k) + (∑ j : J, μ j • v_star j)‖ ≤ Real.sqrt (eps i) ∧
          (∑ j : J, μ j * g j y) = 0 := by
  let F_pert : K → H → NonemptyInterval ℝ := fun k u ↦
    F k u + NonemptyInterval.ofZeroRight (ε k * dist u u_bar) (mul_nonneg (hε_nonneg k) dist_nonneg)
  have hu_bar_pert : IsLocallyWeakMinimal F_pert (feasibleSet g) u_bar :=
    isLocallyWeakEpsQuasiMinimal_iff_isLocallyWeakMinimal_perturbed.1 hu_bar
  obtain ⟨φ, hφ_mono, hseq⟩ :=
    approx_kkt_necessary_isLocallyWeakMinimal
      (pert_ivf_locallyLipschitz hF hε_nonneg u_bar) hg hu_bar_pert hbcq_nhds heps_pos hxS hx_lim
  refine ⟨φ, hφ_mono, fun i ↦ ?_⟩
  obtain ⟨y, hyS, hy_dist, lam, μ, u_star, v_star, hlam0, hlam1, hμ0, hu_star, hv_star,
    hstat, hcomp⟩ := hseq i
  refine ⟨y, hyS, hy_dist, lam, μ, u_star, v_star, hlam0, hlam1, hμ0, fun k ↦ ?_, hv_star,
    hstat, hcomp⟩
  have hsub : ivfWeakGenGrad (F_pert k) y ⊆
      ivfWeakGenGrad (F k) y + Metric.closedBall (0 : H) (ε k) := by
    have heq : F_pert k = fun u ↦
        F k u + NonemptyInterval.ofZeroRight (ε k * ‖u - u_bar‖)
          (mul_nonneg (hε_nonneg k) (norm_nonneg _)) := by
      funext u
      apply NonemptyInterval.ext_center_width <;>
        simp [F_pert, NonemptyInterval.center_add, NonemptyInterval.width_add,
          NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight, dist_eq_norm]
    rw [heq]
    exact ivfWeakGenGrad_add_ofZeroRight_norm_subset (hF k) u_bar y (hε_nonneg k)
  exact hsub (hu_star k)

end SequentialApproxKKT

end Papers.arxiv_2502_12506
