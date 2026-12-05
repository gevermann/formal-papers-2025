module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Battistoni, Aris Daniilidis,
   Carlo Alberto De Bernardi, Enrico Miglierina, "Characterization of regularity via variational
   stability of alternating projections sequences", arXiv:2511.07953,
   https://arxiv.org/abs/2511.07953. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07953.Preliminaries

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Forward Regularity Implications: Norm Convergence and Variational Stability

Forward implications from regularity (and nonempty interior intersection) to norm convergence of
alternating projections and variational $d$-stability in a real Hilbert space, formalized under
standard Lean axioms:

1. **Norm convergence under regularity**: for any regular pair `(A, B)` and starting point `a₀`,
   the unperturbed alternating projection sequences `altProjSeqA A B a₀` and `altProjSeqB A B a₀`
   converge in norm to points `a_bar ∈ bestApproxLeft A B` and
   `b_bar = a_bar + displacementVec A B ∈ bestApproxRight A B`.
2. **Uniform convergence of metric projections under Attouch–Wets convergence**: if `C_seq`
   converges to `C` in the Attouch–Wets topology, then `metricProj (C_seq n)` converges uniformly
   to `metricProj C` on every bounded set `K`.
3. **Variational $d$-stability under regularity and boundedness**: if `(A, B)` is regular and the
   best approximation sets `bestApproxLeft A B` and `bestApproxRight A B` are bounded, then
   `(A, B)` is $d$-stable (`IsDStablePair A B`).
4. **Ball-Fejér interior-intersection stability**: if `A` and `B` are closed convex sets such that
   `interior (A ∩ B)` is nonempty, then every perturbed alternating projection sequence under
   Attouch–Wets perturbations converges in norm to a common point of `A ∩ B`, and `(A, B)` is
   $d$-stable without any boundedness assumption on `A ∩ B`.

## Main declarations

- `Papers.arxiv_2511_07953.exists_tendsto_altProjSeq_of_isRegularPair`
- `Papers.arxiv_2511_07953.eventually_norm_metricProj_sub_le_of_attouchWetsTendsto`
- `Papers.arxiv_2511_07953.isDStablePair_of_isRegularPair_of_isBounded`
- `Papers.arxiv_2511_07953.regularPair_converges_and_isDStable_of_isBounded`
- `Papers.arxiv_2511_07953.closedBall_half_subset_of_forall_infDist_lt`
- `Papers.arxiv_2511_07953.eventually_closedBall_subset_of_attouchWetsTendsto`
- `Papers.arxiv_2511_07953.exists_tendsto_pertAltProjSeq_of_interior_inter_nonempty`
- `Papers.arxiv_2511_07953.isDStablePair_of_interior_inter_nonempty`

## Source correspondence

Anchored to `arXiv:2511.07953` (`alternatingBDDM-arxivmay2026.tex`, Section 2.3):
Theorem 2.7(i) (`exists_tendsto_altProjSeq_of_isRegularPair`), Theorem 2.7(ii)
(`isDStablePair_of_isRegularPair_of_isBounded`), bundled Theorem 2.7
(`regularPair_converges_and_isDStable_of_isBounded`), together with uniform projection convergence
under Attouch–Wets convergence (`eventually_norm_metricProj_sub_le_of_attouchWetsTendsto`) and
unconditional $d$-stability for pairs with nonempty interior intersection
(`isDStablePair_of_interior_inter_nonempty`).

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology Bornology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_07953

section Helpers
variable {H : Type*} [NormedAddCommGroup H]

private theorem sub_singleton_eq_add_neg (S : Set H) (c : H) : S - {c} = S + {-c} := by
  ext z; simp [Set.add_singleton, sub_eq_add_neg]

private theorem infDist_sub_singleton (x c : H) (S : Set H) :
    Metric.infDist (x - c) (S - {c}) = Metric.infDist x S := by
  rw [sub_singleton_eq_add_neg, sub_eq_add_neg, infDist_add_singleton]

private theorem infDist_le_boundedHausdorffDist_left {R : ℝ} {A B : Set H}
    (hA : A.Nonempty) (hB : B.Nonempty) {x : H} (hxA : x ∈ A) (hxR : ‖x‖ ≤ R) :
    Metric.infDist x B ≤ boundedHausdorffDist R A B := by
  have hx : x ∈ A ∩ Metric.closedBall 0 R :=
    ⟨hxA, Metric.mem_closedBall.2 (by rwa [dist_zero_right])⟩
  have h1 : Metric.infEDist x B ≤ boundedExcess R A B := by
    rw [boundedExcess_def, setExcess_def]
    exact le_iSup₂ (f := fun z (_ : z ∈ A ∩ Metric.closedBall 0 R) ↦ Metric.infEDist z B) x hx
  have h2 : boundedExcess R A B ≤ boundedHausdorffEDist R A B := by
    rw [boundedHausdorffEDist_def]; exact le_max_left _ _
  rw [Metric.infDist, boundedHausdorffDist_def]
  exact ENNReal.toReal_mono (boundedHausdorffEDist_ne_top hA hB) (h1.trans h2)

private theorem infDist_le_boundedHausdorffDist_right {R : ℝ} {A B : Set H}
    (hA : A.Nonempty) (hB : B.Nonempty) {x : H} (hxB : x ∈ B) (hxR : ‖x‖ ≤ R) :
    Metric.infDist x A ≤ boundedHausdorffDist R A B := by
  have hx : x ∈ B ∩ Metric.closedBall 0 R :=
    ⟨hxB, Metric.mem_closedBall.2 (by rwa [dist_zero_right])⟩
  have h1 : Metric.infEDist x A ≤ boundedExcess R B A := by
    rw [boundedExcess_def, setExcess_def]
    exact le_iSup₂ (f := fun z (_ : z ∈ B ∩ Metric.closedBall 0 R) ↦ Metric.infEDist z A) x hx
  have h2 : boundedExcess R B A ≤ boundedHausdorffEDist R A B := by
    rw [boundedHausdorffEDist_def]; exact le_max_right _ _
  rw [Metric.infDist, boundedHausdorffDist_def]
  exact ENNReal.toReal_mono (boundedHausdorffEDist_ne_top hA hB) (h1.trans h2)

end Helpers

section RayProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem metricProj_add_smul_sub {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (x : H) {s : ℝ} (hs : 0 ≤ s) :
    metricProj C (metricProj C x + s • (x - metricProj C x)) = metricProj C x := by
  symm
  refine (eq_metricProj_iff_inner_le_zero hCne hCcl hCconv).2
    ⟨metricProj_mem hCne hCcl hCconv x, fun c hc ↦ ?_⟩
  rw [add_sub_cancel_left, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hs
    (((eq_metricProj_iff_inner_le_zero hCne hCcl hCconv).1 rfl).2 c hc)

end RayProjection

/-! ### 1. Regularity Implies Norm Convergence of Alternating Projections -/

section NormConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem altProjSeq_step_sq_le {A B : Set H} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (a₀ : H) {e : H} (he : e ∈ bestApproxLeft A B) (n : ℕ) :
    ‖altProjSeqA A B a₀ (n + 1) - e‖ ^ 2 +
      ‖altProjSeqA A B a₀ (n + 1) - (altProjSeqB A B a₀ n - displacementVec A B)‖ ^ 2 +
      ‖altProjSeqA A B a₀ n - (altProjSeqB A B a₀ n - displacementVec A B)‖ ^ 2 ≤
        ‖altProjSeqA A B a₀ n - e‖ ^ 2 := by
  let v := displacementVec A B
  have hBe : metricProj B e = e + v :=
    metricProj_right_of_mem_bestApproxLeft hAne hAconv hBne hBcl hBconv he
  have heF : e + v ∈ bestApproxRight A B := by
    rw [← bestApproxLeft_add_displacementVec_eq_bestApproxRight hAne hAcl hAconv hBne hBcl hBconv]
    exact Set.add_mem_add he (Set.mem_singleton v)
  have hAev : metricProj A (e + v) = e := by
    rw [metricProj_left_of_mem_bestApproxRight hAne hAcl hAconv hBne hBconv heF,
      add_sub_cancel_right]
  have h1 := norm_metricProj_sub_sq_add_le hBne hBcl hBconv (altProjSeqA A B a₀ n) e
  have hb_eq : metricProj B (altProjSeqA A B a₀ n) = altProjSeqB A B a₀ n := by
    rw [altProjSeqB_def, altProjSeqA_def]
  rw [hb_eq, hBe] at h1
  have h2 := norm_metricProj_sub_sq_add_le hAne hAcl hAconv (altProjSeqB A B a₀ n) (e + v)
  have ha_eq : metricProj A (altProjSeqB A B a₀ n) = altProjSeqA A B a₀ (n + 1) := by
    rw [altProjSeqA_succ, hb_eq]
  rw [ha_eq, hAev] at h2
  have hdiff1 : altProjSeqA A B a₀ n - altProjSeqB A B a₀ n - (e - (e + v)) =
      altProjSeqA A B a₀ n - (altProjSeqB A B a₀ n - v) := by abel
  have hdiff2 : ‖altProjSeqB A B a₀ n - altProjSeqA A B a₀ (n + 1) - (e + v - e)‖ =
      ‖altProjSeqA A B a₀ (n + 1) - (altProjSeqB A B a₀ n - v)‖ := by
    rw [← norm_neg]; congr 1; abel
  rw [hdiff1] at h1; rw [hdiff2] at h2
  linarith

/-- If `(A, B)` is a regular pair of nonempty closed convex sets in a real Hilbert space `H`, then
for every initial point `a₀ : H`, the alternating projection sequences `altProjSeqA A B a₀` and
`altProjSeqB A B a₀` converge in norm to points `a_bar ∈ bestApproxLeft A B` and
`b_bar = a_bar + displacementVec A B ∈ bestApproxRight A B`. -/
theorem exists_tendsto_altProjSeq_of_isRegularPair {A B : Set H}
    (hreg : IsRegularPair A B) (a₀ : H) :
    ∃ a_bar ∈ bestApproxLeft A B, ∃ b_bar ∈ bestApproxRight A B,
      b_bar = a_bar + displacementVec A B ∧
      Filter.Tendsto (altProjSeqA A B a₀) Filter.atTop (nhds a_bar) ∧
      Filter.Tendsto (altProjSeqB A B a₀) Filter.atTop (nhds b_bar) := by
  obtain ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hEne, _, hmod⟩ := isRegularPair_iff.1 hreg
  let E := bestApproxLeft A B
  let F := bestApproxRight A B
  let v := displacementVec A B
  let a := altProjSeqA A B a₀
  let b := altProjSeqB A B a₀
  have hfejer : ∀ e ∈ E, Antitone (fun n ↦ ‖a n - e‖) := fun e he ↦
    antitone_nat_of_succ_le fun n ↦ by
      have hsq := altProjSeq_step_sq_le hAne hAcl hAconv hBne hBcl hBconv a₀ he n
      have hnn1 : 0 ≤ ‖a (n + 1) - (b n - v)‖ ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ ‖a n - (b n - v)‖ ^ 2 := sq_nonneg _
      nlinarith [norm_nonneg (a (n + 1) - e), norm_nonneg (a n - e)]
  obtain ⟨e₀, he₀⟩ := hEne
  let s : ℕ → ℝ := fun n ↦ ‖a n - e₀‖ ^ 2
  have hs_anti : Antitone s := fun m n hmn ↦
    pow_le_pow_left₀ (norm_nonneg _) (hfejer e₀ he₀ hmn) 2
  have hs_lim : Tendsto s atTop (nhds (⨅ n, s n)) :=
    tendsto_atTop_ciInf hs_anti ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hs_diff : Tendsto (fun n ↦ s n - s (n + 1)) atTop (nhds 0) := by
    simpa only [sub_self, Function.comp_def] using
      hs_lim.sub (hs_lim.comp (tendsto_add_atTop_nat 1))
  have hgap_sq : Tendsto (fun n ↦ ‖a (n + 1) - (b n - v)‖ ^ 2) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs_diff
      (fun _ ↦ sq_nonneg _) fun n ↦ by
        have hsq := altProjSeq_step_sq_le hAne hAcl hAconv hBne hBcl hBconv a₀ he₀ n
        have hnn : 0 ≤ ‖a n - (b n - v)‖ ^ 2 := sq_nonneg _
        dsimp only [a, b, v, s] at hsq ⊢; linarith
  have hgap : Tendsto (fun n ↦ ‖a (n + 1) - (b n - v)‖) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hgap_sq
    simpa [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hdistE_succ : Tendsto (fun n ↦ infDist (a (n + 1)) E) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hgap ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ_imp⟩ := hmod (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := hgap δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    have ha_mem : a (n + 1) ∈ A := by
      change altProjSeqA A B a₀ (n + 1) ∈ A; rw [altProjSeqA_succ]
      exact metricProj_mem hAne hAcl hAconv _
    have hb_mem : b n - v ∈ B - {v} := by
      refine Set.sub_mem_sub ?_ (Set.mem_singleton v)
      change altProjSeqB A B a₀ n ∈ B; rw [altProjSeqB_def]
      exact metricProj_mem hBne hBcl hBconv _
    have hdA : infDist (a (n + 1)) A = 0 := infDist_zero_of_mem ha_mem
    have hdBv : infDist (a (n + 1)) (B - {v}) ≤ δ := by
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
      exact (infDist_le_dist_of_mem hb_mem).trans (by rw [dist_eq_norm]; exact hlt.le)
    have hle : infDist (a (n + 1)) E ≤ ε / 2 :=
      hδ_imp (a (n + 1)) (max_le (hdA.trans_le hδ.le) hdBv)
    linarith
  have hdistE : Tendsto (fun n ↦ infDist (a n) E) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).1 hdistE_succ
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hdistE
    obtain ⟨N, hN⟩ := hdistE (ε / 2) (half_pos hε)
    have hdN : infDist (a N) E < ε / 2 := by
      have h := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at h
    obtain ⟨e, heE, haNe⟩ := (infDist_lt_iff ⟨e₀, he₀⟩).1 hdN
    rw [dist_eq_norm] at haNe
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hm_le := (hfejer e heE hm).trans_lt haNe
    have hk_le := (hfejer e heE hk).trans_lt haNe
    linarith [norm_sub_le_norm_sub_add_norm_sub (a m) e (a k), norm_sub_rev e (a k)]
  obtain ⟨a_bar, ha_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hEcl : IsClosed E := isClosed_bestApproxLeft hAne hAcl hAconv hBne hBcl hBconv
  have ha_bar_E : a_bar ∈ E := by
    rw [hEcl.mem_iff_infDist_zero ⟨e₀, he₀⟩]
    exact tendsto_nhds_unique
      (((continuous_infDist_pt E).tendsto a_bar).comp ha_lim) hdistE
  have hb_bar_F : a_bar + v ∈ F := by
    change a_bar + v ∈ bestApproxRight A B
    rw [← bestApproxLeft_add_displacementVec_eq_bestApproxRight hAne hAcl hAconv hBne hBcl hBconv]
    exact Set.add_mem_add ha_bar_E (Set.mem_singleton v)
  have hb_lim : Tendsto b atTop (nhds (a_bar + v)) := by
    have hb_eq : b = fun n ↦ metricProj B (a n) := funext fun n ↦ by
      change altProjSeqB A B a₀ n = metricProj B (altProjSeqA A B a₀ n)
      rw [altProjSeqB_def, altProjSeqA_def]
    rw [hb_eq, ← metricProj_right_of_mem_bestApproxLeft hAne hAconv hBne hBcl hBconv ha_bar_E]
    exact ((lipschitzWith_one_metricProj hBne hBcl hBconv).continuous.tendsto a_bar).comp ha_lim
  exact ⟨a_bar, ha_bar_E, a_bar + v, hb_bar_F, rfl, ha_lim, hb_lim⟩

end NormConvergence

/-! ### 2. Uniform Convergence of Projections Under Attouch–Wets Convergence -/

section UniformProjectionConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform convergence of metric projections on bounded sets under Attouch–Wets set convergence:
if `C` and all `C_seq n` are nonempty closed convex sets in a real Hilbert space `H` with
`AttouchWetsTendsto C_seq C`, and `K : Set H` is bounded, then for every `ε > 0`, eventually
`‖metricProj (C_seq n) y - metricProj C y‖ ≤ ε` holds uniformly for all `y ∈ K`. -/
theorem eventually_norm_metricProj_sub_le_of_attouchWetsTendsto
    {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {C_seq : ℕ → Set H}
    (hCseq : ∀ n, (C_seq n).Nonempty ∧ IsClosed (C_seq n) ∧ Convex ℝ (C_seq n))
    (haw : AttouchWetsTendsto C_seq C) {K : Set H} (hKbdd : Bornology.IsBounded K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ y ∈ K, ‖metricProj (C_seq n) y - metricProj C y‖ ≤ ε := by
  obtain ⟨M₀, hM₀⟩ := hKbdd.subset_closedBall (0 : H)
  let M : ℝ := max (max M₀ 0 + ‖metricProj C 0‖) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hy_norm : ∀ y ∈ K, ‖y‖ ≤ M ∧ ‖metricProj C y‖ ≤ M := fun y hy ↦ by
    have hy0 : ‖y‖ ≤ M₀ := by
      have hm := hM₀ hy; rwa [mem_closedBall, dist_zero_right] at hm
    have hyM : ‖y‖ ≤ M :=
      (hy0.trans (le_max_left M₀ 0)).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_max_left _ 1))
    have hpy : ‖metricProj C y‖ ≤ M := by
      have h1 := norm_le_insert' (metricProj C y) (metricProj C 0)
      have h2 : ‖metricProj C y - metricProj C 0‖ ≤ ‖y‖ := by
        simpa using norm_metricProj_sub_le hCne hCcl hCconv y 0
      dsimp [M]; linarith [le_max_left M₀ 0, le_max_left (max M₀ 0 + ‖metricProj C 0‖) 1]
    exact ⟨hyM, hpy⟩
  let R : ℝ := 4 * M + 1
  have hR_pos : 0 < R := by positivity
  let η : ℝ := min (1 / 4) (min (ε / 2) ((ε / 2) ^ 2 / (24 * M)))
  have hη_pos : 0 < η :=
    lt_min (by norm_num)
      (lt_min (half_pos hε) (div_pos (sq_pos_of_pos (half_pos hε)) (by positivity)))
  have hη_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_eps : η ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_sq_bd : η ≤ (ε / 2) ^ 2 / (24 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hbd_lim :=
    (attouchWetsTendsto_iff_boundedHausdorffDist hCne (fun n ↦ (hCseq n).1)).1 haw R hR_pos
  filter_upwards [hbd_lim.eventually (gt_mem_nhds hη_pos)] with n hn y hy
  have hbd_le : boundedHausdorffDist R (C_seq n) C ≤ η := hn.le
  obtain ⟨hyM, hqM⟩ := hy_norm y hy
  obtain ⟨hCn_ne, hCn_cl, hCn_conv⟩ := hCseq n
  let q := metricProj C y
  let q_n := metricProj (C_seq n) y
  let q_tilde := metricProj C q_n
  have hq_mem : q ∈ C := metricProj_mem hCne hCcl hCconv y
  have hqn_mem : q_n ∈ C_seq n := metricProj_mem hCn_ne hCn_cl hCn_conv y
  have hqt_mem : q_tilde ∈ C := metricProj_mem hCne hCcl hCconv q_n
  have hqR : ‖q‖ ≤ R := by dsimp [R]; linarith
  have hq_inf : infDist q (C_seq n) ≤ η :=
    (infDist_le_boundedHausdorffDist_right hCn_ne hCne hq_mem hqR).trans hbd_le
  have hyqn : ‖y - q_n‖ ≤ ‖y - q‖ + η := by
    rw [norm_sub_metricProj_eq_infDist hCn_ne hCn_cl hCn_conv y]
    have htri := infDist_le_infDist_add_dist (x := y) (y := q) (s := C_seq n)
    rw [dist_eq_norm] at htri; linarith
  have hyq_le : ‖y - q‖ ≤ 2 * M := (norm_sub_le y q).trans (by linarith)
  have hqnR : ‖q_n‖ ≤ R := by
    have h1 : ‖q_n‖ ≤ ‖y‖ + ‖y - q_n‖ := by
      simpa [norm_sub_rev] using norm_le_insert' q_n y
    dsimp [R]; linarith
  have hqn_qt : ‖q_n - q_tilde‖ ≤ η := by
    rw [norm_sub_metricProj_eq_infDist hCne hCcl hCconv q_n]
    exact (infDist_le_boundedHausdorffDist_left hCn_ne hCne hqn_mem hqnR).trans hbd_le
  have hyqt : ‖y - q_tilde‖ ≤ ‖y - q‖ + 2 * η :=
    (norm_sub_le_norm_sub_add_norm_sub y q_n q_tilde).trans (by linarith)
  have hmid_mem : (1 / 2 : ℝ) • q_tilde + (1 / 2 : ℝ) • q ∈ C :=
    hCconv hqt_mem hq_mem (by norm_num) (by norm_num) (by norm_num)
  have hmid_dist : ‖y - q‖ ≤ ‖y - ((1 / 2 : ℝ) • q_tilde + (1 / 2 : ℝ) • q)‖ := by
    rw [norm_sub_metricProj_eq_infDist hCne hCcl hCconv y, ← dist_eq_norm]
    exact infDist_le_dist_of_mem hmid_mem
  have hsum_vec : (y - q_tilde) + (y - q) =
      (2 : ℝ) • (y - ((1 / 2 : ℝ) • q_tilde + (1 / 2 : ℝ) • q)) := by
    rw [smul_sub, smul_add, smul_smul, smul_smul]
    norm_num; rw [two_smul]; abel
  have hsum_norm : 2 * ‖y - q‖ ≤ ‖(y - q_tilde) + (y - q)‖ := by
    rw [hsum_vec, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hsub_vec : (y - q_tilde) - (y - q) = -(q_tilde - q) := by abel
  have hpara : ‖(y - q_tilde) + (y - q)‖ ^ 2 + ‖q_tilde - q‖ ^ 2 =
      2 * (‖y - q_tilde‖ ^ 2 + ‖y - q‖ ^ 2) := by
    have hp1 := norm_add_sq_real (y - q_tilde) (y - q)
    have hp2 := norm_sub_sq_real (y - q_tilde) (y - q)
    rw [hsub_vec, norm_neg] at hp2; linarith
  have hqt_sq : ‖q_tilde - q‖ ^ 2 ≤ 16 * M * η + 8 * η ^ 2 := by
    have hsum_sq : 4 * ‖y - q‖ ^ 2 ≤ ‖(y - q_tilde) + (y - q)‖ ^ 2 := by
      nlinarith [norm_nonneg (y - q), norm_nonneg ((y - q_tilde) + (y - q))]
    have huy_sq : ‖y - q_tilde‖ ^ 2 ≤ (‖y - q‖ + 2 * η) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hyqt 2
    nlinarith [hη_pos]
  have hqt_le : ‖q_tilde - q‖ ≤ ε / 2 := by
    have hηM : η ≤ M := hη_quarter.trans (by linarith)
    have h24 : 24 * M * η ≤ (ε / 2) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hη_sq_bd (by positivity : 0 ≤ 24 * M)
      rwa [mul_div_cancel₀ _ (by positivity : 24 * M ≠ 0)] at hmul
    have hsq_le : ‖q_tilde - q‖ ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith [hη_pos]
    nlinarith [norm_nonneg (q_tilde - q), half_pos hε]
  exact (norm_sub_le_norm_sub_add_norm_sub q_n q_tilde q).trans (by linarith)

end UniformProjectionConvergence

/-! ### 3. Regularity With Bounded Best Approximation Sets Implies d-Stability -/

section RegularImpliesDStable
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem eventually_le_two_mul_of_contraction {d : ℕ → ℝ} {N₀ : ℕ} {ε q : ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ k ≥ N₀, d (k + 1) ≤ max (3 * ε / 2) (q * d k + (1 - q) * (ε / 2))) :
    ∀ᶠ k in atTop, d k ≤ 2 * ε := by
  have hind : ∀ m : ℕ, d (N₀ + m) ≤ max (2 * ε) (ε / 2 + q ^ m * d N₀) := by
    intro m; induction m with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      exact le_trans (by linarith) (le_max_right (2 * ε) (ε / 2 + d N₀))
    | succ m ih =>
      rw [← Nat.add_assoc]
      refine (hstep (N₀ + m) (Nat.le_add_right N₀ m)).trans (max_le ?_ ?_)
      · exact le_trans (by linarith) (le_max_left _ _)
      · rcases le_max_iff.1 ih with h1 | h2
        · refine le_trans ?_ (le_max_left _ _)
          nlinarith
        · refine le_trans ?_ (le_max_right _ _)
          have hmul := mul_le_mul_of_nonneg_left h2 hq0
          have hid : q * (ε / 2 + q ^ m * d N₀) + (1 - q) * (ε / 2) =
              ε / 2 + q ^ (m + 1) * d N₀ := by ring
          linarith
  have hpow : Tendsto (fun m ↦ ε / 2 + q ^ m * d N₀) atTop (nhds (ε / 2 + 0 * d N₀)) :=
    tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul tendsto_const_nhds)
  rw [zero_mul, add_zero] at hpow
  have hev := hpow.eventually (gt_mem_nhds (by linarith : ε / 2 < 2 * ε))
  rw [eventually_atTop] at hev ⊢
  obtain ⟨M₁, hM₁⟩ := hev
  refine ⟨N₀ + M₁, fun k hk ↦ ?_⟩
  have hkm : k = N₀ + (k - N₀) := (Nat.add_sub_of_le (by omega)).symm
  rw [hkm]
  exact (hind (k - N₀)).trans (max_le le_rfl (hM₁ (k - N₀) (by omega)).le)

private theorem norm_pertProj_sub_le_sqrt_mul_of_gt {A B A' B' : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAconv : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (hEne : (bestApproxLeft A B).Nonempty)
    (hA'ne : A'.Nonempty) (hA'cl : IsClosed A') (hA'conv : Convex ℝ A')
    (hB'ne : B'.Nonempty) (hB'cl : IsClosed B') (hB'conv : Convex ℝ B')
    {ε δ₀ δ M : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ_le_δ₀ : δ ≤ δ₀) (hδ_le_one : δ ≤ 1)
    (hδ₀_imp : ∀ x : H,
      max (infDist x A) (infDist x (B - {displacementVec A B})) ≤ δ₀ →
        infDist x (bestApproxLeft A B) ≤ ε / 2)
    (hAhd : boundedHausdorffDist (M + ε + 1) A' A ≤ δ / 4)
    (hBhd : boundedHausdorffDist (M + ‖displacementVec A B‖ + ε + 2) B' B ≤ δ / 4)
    {a_k : H} (ha_k : a_k ∈ A')
    (he_norm : ‖metricProj (bestApproxLeft A B) a_k‖ ≤ M)
    (hu_err : ‖metricProj B' (metricProj (bestApproxLeft A B) a_k) -
      (metricProj (bestApproxLeft A B) a_k + displacementVec A B)‖ ≤ δ / 8)
    (hgt : ε < infDist a_k (bestApproxLeft A B)) :
    ‖metricProj B' a_k - metricProj B' (metricProj (bestApproxLeft A B) a_k)‖ ≤
      Real.sqrt (1 - (δ / (2 * ε)) ^ 2) * infDist a_k (bestApproxLeft A B) := by
  let E := bestApproxLeft A B
  let v := displacementVec A B
  have hEcl : IsClosed E := isClosed_bestApproxLeft hAne hAcl hAconv hBne hBcl hBconv
  have hEconv : Convex ℝ E := convex_bestApproxLeft hAne hAconv hBne hBcl hBconv
  let e_k := metricProj E a_k
  let b_k := metricProj B' a_k
  let u_k := metricProj B' e_k
  let d_k := infDist a_k E
  have hd_eq : d_k = ‖a_k - e_k‖ := (norm_sub_metricProj_eq_infDist hEne hEcl hEconv a_k).symm
  have hek_E : e_k ∈ E := metricProj_mem hEne hEcl hEconv a_k
  have hdk_pos : 0 < d_k := hε.trans hgt
  let t : ℝ := ε / d_k
  have ht_pos : 0 < t := div_pos hε hdk_pos
  have ht_lt_one : t < 1 := (div_lt_one hdk_pos).2 hgt
  have ht1_nn : 0 ≤ 1 - t := sub_nonneg.2 ht_lt_one.le
  let x_k : H := (1 - t) • e_k + t • a_k
  let y_k : H := (1 - t) • (e_k + v) + t • b_k
  -- (1) Distance of x_k to E equals ε
  have hxk_eq : x_k = e_k + t • (a_k - e_k) := by
    dsimp [x_k]; rw [sub_smul, one_smul, smul_sub]; abel
  have hproj_xk : metricProj E x_k = e_k := by
    rw [hxk_eq]; exact metricProj_add_smul_sub hEne hEcl hEconv a_k ht_pos.le
  have hdE_xk : infDist x_k E = ε := by
    rw [← norm_sub_metricProj_eq_infDist hEne hEcl hEconv x_k, hproj_xk, hxk_eq,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, ← hd_eq,
      div_mul_cancel₀ _ hdk_pos.ne']
  -- (2) Bound infDist x_k A ≤ δ
  let eHat := metricProj A' e_k
  have hek_R₀ : ‖e_k‖ ≤ M + ε + 1 := by linarith
  have heHat_err : ‖e_k - eHat‖ ≤ δ / 4 := by
    rw [norm_sub_metricProj_eq_infDist hA'ne hA'cl hA'conv e_k]
    exact (infDist_le_boundedHausdorffDist_right hA'ne hAne hek_E.1 hek_R₀).trans hAhd
  let xTilde : H := (1 - t) • eHat + t • a_k
  have hxTilde_mem : xTilde ∈ A' :=
    hA'conv (metricProj_mem hA'ne hA'cl hA'conv e_k) ha_k ht1_nn ht_pos.le (sub_add_cancel 1 t)
  have hxTilde_R₀ : ‖xTilde‖ ≤ M + ε + 1 := by
    have hdiff : xTilde - e_k = (1 - t) • (eHat - e_k) + t • (a_k - e_k) := by
      dsimp [xTilde]; simp only [sub_smul, one_smul, smul_sub]; abel
    have hn1 : ‖(1 - t) • (eHat - e_k)‖ ≤ δ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg ht1_nn, norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans heHat_err
    have hn2 : ‖t • (a_k - e_k)‖ = ε := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, ← hd_eq, div_mul_cancel₀ _ hdk_pos.ne']
    linarith [norm_le_insert' xTilde e_k,
      hdiff ▸ norm_add_le ((1 - t) • (eHat - e_k)) (t • (a_k - e_k))]
  have hxTilde_A : infDist xTilde A ≤ δ / 4 :=
    (infDist_le_boundedHausdorffDist_left hA'ne hAne hxTilde_mem hxTilde_R₀).trans hAhd
  have hxk_xTilde : ‖x_k - xTilde‖ ≤ δ / 4 := by
    have hdiff : x_k - xTilde = (1 - t) • (e_k - eHat) := by
      dsimp [x_k, xTilde]; rw [smul_sub]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht1_nn]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans heHat_err
  have hdA_xk : infDist x_k A ≤ δ := by
    have htri := infDist_le_infDist_add_dist (x := x_k) (y := xTilde) (s := A)
    rw [dist_eq_norm] at htri; linarith
  -- (3) Regularity contrapositive gives infDist x_k (B - {v}) > δ
  have hdBv_xk : δ < infDist x_k (B - {v}) := by
    by_contra hle_Bv; push Not at hle_Bv
    linarith [hδ₀_imp x_k (max_le (hdA_xk.trans hδ_le_δ₀) (hle_Bv.trans hδ_le_δ₀))]
  -- (4) Bound infDist (y_k - v) (B - {v}) ≤ 3 * δ / 8
  let yTilde : H := (1 - t) • u_k + t • b_k
  have hyTilde_mem : yTilde ∈ B' :=
    hB'conv (metricProj_mem hB'ne hB'cl hB'conv e_k) (metricProj_mem hB'ne hB'cl hB'conv a_k)
      ht1_nn ht_pos.le (sub_add_cancel 1 t)
  have hbk_uk_lip : ‖b_k - u_k‖ ≤ d_k := by
    rw [hd_eq]; exact norm_metricProj_sub_le hB'ne hB'cl hB'conv a_k e_k
  have hyTilde_R₁ : ‖yTilde‖ ≤ M + ‖v‖ + ε + 2 := by
    have hdiff : yTilde - u_k = t • (b_k - u_k) := by
      dsimp [yTilde]; rw [sub_smul, one_smul, smul_sub]; abel
    have hn1 : ‖yTilde - u_k‖ ≤ ε := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_mul_of_nonneg_left hbk_uk_lip ht_pos.le).trans_eq
        (div_mul_cancel₀ _ hdk_pos.ne')
    linarith [norm_le_insert' u_k (e_k + v), norm_add_le e_k v, norm_le_insert' yTilde u_k]
  have hyTilde_B : infDist yTilde B ≤ δ / 4 :=
    (infDist_le_boundedHausdorffDist_left hB'ne hBne hyTilde_mem hyTilde_R₁).trans hBhd
  have hyk_yTilde : ‖y_k - yTilde‖ ≤ δ / 8 := by
    have hdiff : y_k - yTilde = (1 - t) • ((e_k + v) - u_k) := by
      dsimp [y_k, yTilde]; rw [smul_sub]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht1_nn, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hu_err
  have hdBv_yk : infDist (y_k - v) (B - {v}) ≤ 3 * δ / 8 := by
    rw [infDist_sub_singleton]
    have htri := infDist_le_infDist_add_dist (x := y_k) (y := yTilde) (s := B)
    rw [dist_eq_norm] at htri; linarith
  -- (5) Lower bound on the firm-nonexpansiveness residual r_k
  have hxy_diff : x_k - (y_k - v) = t • (a_k - (b_k - v)) := by
    dsimp [x_k, y_k]; simp only [smul_add, sub_smul, one_smul, smul_sub]; abel
  have hxy_gt : 5 * δ / 8 < t * ‖a_k - (b_k - v)‖ := by
    have htri := infDist_le_infDist_add_dist (x := x_k) (y := y_k - v) (s := B - {v})
    rw [dist_eq_norm, hxy_diff, norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
    linarith
  have hab_gt : (5 * δ / (8 * ε)) * d_k < ‖a_k - (b_k - v)‖ := by
    have hmul := mul_lt_mul_of_pos_left hxy_gt (div_pos hdk_pos hε)
    have hcancel : (d_k / ε) * (t * ‖a_k - (b_k - v)‖) = ‖a_k - (b_k - v)‖ := by
      dsimp [t]; field_simp [hdk_pos.ne', hε.ne']
    have hcel : (d_k / ε) * (5 * δ / 8) = (5 * δ / (8 * ε)) * d_k := by ring
    linarith
  let r_k := ‖(a_k - b_k) - (e_k - u_k)‖
  have hrk_ge : (δ / (2 * ε)) * d_k ≤ r_k := by
    have hsplit : a_k - (b_k - v) = ((a_k - b_k) - (e_k - u_k)) + ((e_k + v) - u_k) := by abel
    have htri : ‖a_k - (b_k - v)‖ ≤ r_k + ‖u_k - (e_k + v)‖ := by
      rw [hsplit, norm_sub_rev u_k]; exact norm_add_le _ _
    have hδ_scale : δ / 8 < (δ / (8 * ε)) * d_k := by
      have hmul := mul_lt_mul_of_pos_left hgt (by positivity : 0 < δ / (8 * ε))
      have h1 : (δ / (8 * ε)) * ε = δ / 8 := by field_simp [hε.ne']
      linarith
    have hcoef : (5 * δ / (8 * ε)) * d_k - (δ / (8 * ε)) * d_k = (δ / (2 * ε)) * d_k := by ring
    linarith
  -- (6) Firm nonexpansiveness on B' yields strict geometric contraction
  let q := Real.sqrt (1 - (δ / (2 * ε)) ^ 2)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hfirm := norm_metricProj_sub_sq_add_le hB'ne hB'cl hB'conv a_k e_k
  have hbk_sq : ‖b_k - u_k‖ ^ 2 ≤ (q * d_k) ^ 2 := by
    have hr_sq : ((δ / (2 * ε)) * d_k) ^ 2 ≤ r_k ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrk_ge 2
    change ‖b_k - u_k‖ ^ 2 + r_k ^ 2 ≤ ‖a_k - e_k‖ ^ 2 at hfirm
    rw [← hd_eq] at hfirm
    have hq_sq : q ^ 2 = 1 - (δ / (2 * ε)) ^ 2 := by
      apply Real.sq_sqrt
      have h1 : r_k ^ 2 ≤ d_k ^ 2 := by linarith [sq_nonneg ‖b_k - u_k‖]
      have h2 : ((δ / (2 * ε)) * d_k) ^ 2 ≤ d_k ^ 2 := hr_sq.trans h1
      have h3 : (δ / (2 * ε)) ^ 2 * d_k ^ 2 ≤ 1 * d_k ^ 2 := by
        simpa only [mul_pow, one_mul] using h2
      have h4 := le_of_mul_le_mul_right h3 (sq_pos_of_pos hdk_pos)
      linarith
    have halg : d_k ^ 2 - ((δ / (2 * ε)) * d_k) ^ 2 = (q * d_k) ^ 2 := by
      rw [mul_pow, mul_pow, hq_sq]; ring
    linarith
  nlinarith [norm_nonneg (b_k - u_k), mul_nonneg hq0 hdk_pos.le]

/-- If `(A, B)` is a regular pair of nonempty closed convex sets in a real Hilbert space `H` whose
best approximation sets `bestApproxLeft A B` and `bestApproxRight A B` are bounded, then `(A, B)`
is $d$-stable (`IsDStablePair A B`). -/
theorem isDStablePair_of_isRegularPair_of_isBounded {A B : Set H}
    (hreg : IsRegularPair A B)
    (hEbdd : Bornology.IsBounded (bestApproxLeft A B))
    (hFbdd : Bornology.IsBounded (bestApproxRight A B)) :
    IsDStablePair A B := by
  obtain ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hEne, hFne, hmod⟩ := isRegularPair_iff.1 hreg
  let E := bestApproxLeft A B
  let F := bestApproxRight A B
  let v := displacementVec A B
  have hEcl : IsClosed E := isClosed_bestApproxLeft hAne hAcl hAconv hBne hBcl hBconv
  have hEconv : Convex ℝ E := convex_bestApproxLeft hAne hAconv hBne hBcl hBconv
  refine isDStablePair_iff_infDist.2
    ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hEne, hFne,
      fun A_seq B_seq hAs hBs hAaw hBaw a₀ ↦ ?_⟩
  let a' : ℕ → H := fun k ↦ pertAltProjSeqA A_seq B_seq a₀ (k + 1)
  let b' : ℕ → H := fun k ↦ pertAltProjSeqB A_seq B_seq a₀ (k + 1)
  let e_seq : ℕ → H := fun k ↦ metricProj E (a' k)
  let d : ℕ → ℝ := fun k ↦ infDist (a' k) E
  have hd_eq : ∀ k, d k = ‖a' k - e_seq k‖ := fun k ↦
    (norm_sub_metricProj_eq_infDist hEne hEcl hEconv (a' k)).symm
  have hd_lim : Tendsto d atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε₀ hε₀
    let ε : ℝ := ε₀ / 3
    have hε : 0 < ε := by positivity
    obtain ⟨δ₀, hδ₀, hδ₀_imp⟩ := hmod (ε / 2) (half_pos hε)
    let δ : ℝ := min δ₀ (min (ε / 2) 1)
    have hδ : 0 < δ := lt_min hδ₀ (lt_min (half_pos hε) zero_lt_one)
    have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
    have hδ_le_half : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨M₀, hM₀⟩ := hEbdd.subset_closedBall (0 : H)
    let M : ℝ := max M₀ 1
    have hE_norm : ∀ e ∈ E, ‖e‖ ≤ M := fun e he ↦ by
      have hm := hM₀ he; rw [mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left M₀ 1)
    let R₀ : ℝ := M + ε + 1
    let R₁ : ℝ := M + ‖v‖ + ε + 2
    have hR₀_pos : 0 < R₀ := by dsimp [R₀, M]; linarith [le_max_right M₀ 1]
    have hR₁_pos : 0 < R₁ := by dsimp [R₁, M]; linarith [le_max_right M₀ 1, norm_nonneg v]
    have hratio_pos : 0 < δ / (2 * ε) := by positivity
    have hratio_le : δ / (2 * ε) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * ε)]; linarith
    have hrad_pos : 0 < 1 - (δ / (2 * ε)) ^ 2 := by nlinarith
    let q : ℝ := Real.sqrt (1 - (δ / (2 * ε)) ^ 2)
    have hq0 : 0 < q := Real.sqrt_pos.2 hrad_pos
    have hq_sq : q ^ 2 = 1 - (δ / (2 * ε)) ^ 2 := Real.sq_sqrt hrad_pos.le
    have hq1 : q < 1 := by
      have hsq1 : q ^ 2 < 1 ^ 2 := by rw [hq_sq]; nlinarith [sq_pos_of_pos hratio_pos]
      nlinarith
    let α_max : ℝ := min (ε / 8) (min (δ / 8) ((1 - q) * ε / 4))
    have hα_pos : 0 < α_max :=
      lt_min (by positivity) (lt_min (by positivity) (by nlinarith))
    have hα_eps : α_max ≤ ε / 8 := min_le_left _ _
    have hα_δ : α_max ≤ δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have hα_q : α_max ≤ (1 - q) * ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hevA_hd : ∀ᶠ n in atTop, boundedHausdorffDist R₀ (A_seq n) A < δ / 4 :=
      ((attouchWetsTendsto_iff_boundedHausdorffDist hAne
        (fun n ↦ (hAs n).1)).1 hAaw R₀ hR₀_pos).eventually (gt_mem_nhds (by positivity : 0 < δ / 4))
    have hevB_hd : ∀ᶠ n in atTop, boundedHausdorffDist R₁ (B_seq n) B < δ / 4 :=
      ((attouchWetsTendsto_iff_boundedHausdorffDist hBne
        (fun n ↦ (hBs n).1)).1 hBaw R₁ hR₁_pos).eventually (gt_mem_nhds (by positivity : 0 < δ / 4))
    have hevB_proj := eventually_norm_metricProj_sub_le_of_attouchWetsTendsto
      hBne hBcl hBconv hBs hBaw hEbdd hα_pos
    have hevA_proj := eventually_norm_metricProj_sub_le_of_attouchWetsTendsto
      hAne hAcl hAconv hAs hAaw hFbdd hα_pos
    have hev_all := hevA_hd.and (hevB_hd.and (hevB_proj.and hevA_proj))
    rw [eventually_atTop] at hev_all
    obtain ⟨N₀, hN₀⟩ := hev_all
    have hstep : ∀ k ≥ N₀, d (k + 1) ≤ max (3 * ε / 2) (q * d k + (1 - q) * (ε / 2)) := by
      intro k hk
      obtain ⟨hAhd_k, _, _, _⟩ := hN₀ k hk
      obtain ⟨_, hBhd_lt, hBpr_k1, hApr_k1⟩ := hN₀ (k + 1) (Nat.le_succ_of_le hk)
      have hek_E : e_seq k ∈ E := metricProj_mem hEne hEcl hEconv (a' k)
      have hek_v_F : e_seq k + v ∈ F := by
        change e_seq k + v ∈ bestApproxRight A B
        rw [← bestApproxLeft_add_displacementVec_eq_bestApproxRight
          hAne hAcl hAconv hBne hBcl hBconv]
        exact Set.add_mem_add hek_E (Set.mem_singleton v)
      let u_k := metricProj (B_seq (k + 1)) (e_seq k)
      have huk_err : ‖u_k - (e_seq k + v)‖ ≤ α_max := by
        simpa only [metricProj_right_of_mem_bestApproxLeft hAne hAconv hBne hBcl hBconv hek_E]
          using hBpr_k1 (e_seq k) hek_E
      let w_k := metricProj (A_seq (k + 1)) (e_seq k + v)
      have hwk_err : ‖w_k - e_seq k‖ ≤ α_max := by
        have hAev : metricProj A (e_seq k + v) = e_seq k := by
          rw [metricProj_left_of_mem_bestApproxRight hAne hAcl hAconv hBne hBconv hek_v_F,
            add_sub_cancel_right]
        simpa only [hAev] using hApr_k1 (e_seq k + v) hek_v_F
      have hdk1_ub : d (k + 1) ≤ ‖b' k - u_k‖ + 2 * α_max := by
        have ha'k1 : a' (k + 1) = metricProj (A_seq (k + 1)) (b' k) := rfl
        have h1 : d (k + 1) ≤ ‖a' (k + 1) - e_seq k‖ := by
          rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hek_E
        have h2 : ‖a' (k + 1) - w_k‖ ≤ ‖b' k - (e_seq k + v)‖ := by
          rw [ha'k1]
          exact norm_metricProj_sub_le (hAs (k + 1)).1 (hAs (k + 1)).2.1 (hAs (k + 1)).2.2 _ _
        have h3 := norm_sub_le_norm_sub_add_norm_sub (a' (k + 1)) w_k (e_seq k)
        have h4 := norm_sub_le_norm_sub_add_norm_sub (b' k) u_k (e_seq k + v)
        linarith
      rcases le_or_gt (d k) ε with hle | hgt
      · refine le_trans ?_ (le_max_left _ _)
        have hbk_uk_lip : ‖b' k - u_k‖ ≤ d k := by
          rw [hd_eq k]
          exact norm_metricProj_sub_le (hBs (k + 1)).1 (hBs (k + 1)).2.1 (hBs (k + 1)).2.2 _ _
        linarith
      · refine le_trans ?_ (le_max_right _ _)
        have hbk_le := norm_pertProj_sub_le_sqrt_mul_of_gt hAne hAcl hAconv hBne hBcl hBconv hEne
          (hAs k).1 (hAs k).2.1 (hAs k).2.2
          (hBs (k + 1)).1 (hBs (k + 1)).2.1 (hBs (k + 1)).2.2
          hε hδ hδ_le_δ₀ hδ_le_one hδ₀_imp hAhd_k.le hBhd_lt.le
          (metricProj_mem (hAs k).1 (hAs k).2.1 (hAs k).2.2 _)
          (hE_norm (e_seq k) hek_E) (huk_err.trans hα_δ) hgt
        change ‖b' k - u_k‖ ≤ q * d k at hbk_le
        linarith
    have hev2 := eventually_le_two_mul_of_contraction hε hq0.le hq1 hstep
    rw [eventually_atTop] at hev2
    obtain ⟨K₁, hK₁⟩ := hev2
    refine ⟨K₁, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    have h2 := hK₁ k hk
    dsimp [ε] at h2; linarith
  refine ⟨hd_lim, ?_⟩
  suffices hb_succ : Tendsto (fun k ↦ infDist (b' k) F) atTop (nhds 0) by
    exact (tendsto_add_atTop_iff_nat 1).1 hb_succ
  rw [Metric.tendsto_atTop] at hd_lim ⊢
  intro ε hε
  have hevB_proj := eventually_norm_metricProj_sub_le_of_attouchWetsTendsto
    hBne hBcl hBconv hBs hBaw hEbdd (by positivity : 0 < ε / 3)
  rw [eventually_atTop] at hevB_proj
  obtain ⟨N₁, hN₁⟩ := hd_lim (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hevB_proj
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
  have hdk_lt : d k < ε / 3 := by
    have h := hN₁ k ((le_max_left N₁ N₂).trans hk)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at h
  have hBpr := hN₂ (k + 1) (((le_max_right N₁ N₂).trans hk).trans (Nat.le_succ k))
  have hek_E : e_seq k ∈ E := metricProj_mem hEne hEcl hEconv (a' k)
  have hek_v_F : e_seq k + v ∈ F := by
    change e_seq k + v ∈ bestApproxRight A B
    rw [← bestApproxLeft_add_displacementVec_eq_bestApproxRight hAne hAcl hAconv hBne hBcl hBconv]
    exact Set.add_mem_add hek_E (Set.mem_singleton v)
  have h1 : infDist (b' k) F ≤ ‖b' k - (e_seq k + v)‖ := by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hek_v_F
  have h2 : ‖b' k - metricProj (B_seq (k + 1)) (e_seq k)‖ ≤ d k := by
    rw [hd_eq k]
    exact norm_metricProj_sub_le (hBs (k + 1)).1 (hBs (k + 1)).2.1 (hBs (k + 1)).2.2 _ _
  have h3 : ‖metricProj (B_seq (k + 1)) (e_seq k) - (e_seq k + v)‖ ≤ ε / 3 := by
    simpa only [metricProj_right_of_mem_bestApproxLeft hAne hAconv hBne hBcl hBconv hek_E]
      using hBpr (e_seq k) hek_E
  have h4 := norm_sub_le_norm_sub_add_norm_sub (b' k)
    (metricProj (B_seq (k + 1)) (e_seq k)) (e_seq k + v)
  linarith

/-- Combined forward regularity theorem: for any regular pair `(A, B)` of nonempty closed convex
subsets of a real Hilbert space `H`, (i) every unperturbed alternating projection sequence converges
in norm to a best-approximation pair, and (ii) if `bestApproxLeft A B` and `bestApproxRight A B`
are bounded, then `(A, B)` is $d$-stable. -/
theorem regularPair_converges_and_isDStable_of_isBounded {A B : Set H}
    (hreg : IsRegularPair A B) :
    (∀ a₀ : H, ∃ a_bar ∈ bestApproxLeft A B, ∃ b_bar ∈ bestApproxRight A B,
      b_bar = a_bar + displacementVec A B ∧
      Filter.Tendsto (altProjSeqA A B a₀) Filter.atTop (nhds a_bar) ∧
      Filter.Tendsto (altProjSeqB A B a₀) Filter.atTop (nhds b_bar)) ∧
    (Bornology.IsBounded (bestApproxLeft A B) →
      Bornology.IsBounded (bestApproxRight A B) →
      IsDStablePair A B) :=
  ⟨exists_tendsto_altProjSeq_of_isRegularPair hreg,
    isDStablePair_of_isRegularPair_of_isBounded hreg⟩

end RegularImpliesDStable

/-! ### 4. Ball-Fejér Interior-Intersection Stability -/

section InteriorInterStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Ball persistence for convex sets: if `C'` is a nonempty closed convex subset of a real Hilbert
space `H`, `ρ > 0`, and `Metric.infDist w C' < ρ / 2` for every `w ∈ Metric.closedBall q₀ ρ`, then
`Metric.closedBall q₀ (ρ / 2) ⊆ C'`. -/
theorem closedBall_half_subset_of_forall_infDist_lt {C' : Set H}
    (hC'ne : C'.Nonempty) (hC'cl : IsClosed C') (hC'conv : Convex ℝ C')
    {q₀ : H} {ρ : ℝ} (hρ : 0 < ρ)
    (hdist : ∀ w ∈ Metric.closedBall q₀ ρ, Metric.infDist w C' < ρ / 2) :
    Metric.closedBall q₀ (ρ / 2) ⊆ C' := by
  intro x hx
  by_contra hxC'
  let c := metricProj C' x
  have hc_mem : c ∈ C' := metricProj_mem hC'ne hC'cl hC'conv x
  have hxc_ne : x - c ≠ 0 := sub_ne_zero.2 fun heq ↦ hxC' (heq ▸ hc_mem)
  have hxc_pos : 0 < ‖x - c‖ := norm_pos_iff.2 hxc_ne
  let s : ℝ := 1 + (ρ / 2) * ‖x - c‖⁻¹
  have hs_nn : 0 ≤ s := by positivity
  let w : H := c + s • (x - c)
  have hw_eq : w = x + ((ρ / 2) * ‖x - c‖⁻¹) • (x - c) := by
    dsimp [w, s]; rw [add_smul, one_smul]; abel
  have hw_ball : w ∈ Metric.closedBall q₀ ρ := by
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    have hdiff : w - q₀ = (x - q₀) + ((ρ / 2) * ‖x - c‖⁻¹) • (x - c) := by
      rw [hw_eq]; abel
    have hstep_norm : ‖((ρ / 2) * ‖x - c‖⁻¹) • (x - c)‖ = ρ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
        inv_mul_cancel₀ hxc_pos.ne', mul_one]
    rw [hdiff]
    exact (norm_add_le _ _).trans (by linarith)
  have hproj_w : metricProj C' w = c :=
    metricProj_add_smul_sub hC'ne hC'cl hC'conv x hs_nn
  have hinf_w : infDist w C' = ‖x - c‖ + ρ / 2 := by
    rw [← norm_sub_metricProj_eq_infDist hC'ne hC'cl hC'conv w, hproj_w]
    dsimp [w, s]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_nn, add_mul, one_mul, mul_assoc,
      inv_mul_cancel₀ hxc_pos.ne', mul_one]
  linarith [hdist w hw_ball]

/-- Under Attouch–Wets convergence `AttouchWetsTendsto C_seq C` of nonempty closed convex sets, if
`Metric.closedBall q₀ ρ ⊆ C` with `ρ > 0`, then eventually
`Metric.closedBall q₀ (ρ / 2) ⊆ C_seq n`. -/
theorem eventually_closedBall_subset_of_attouchWetsTendsto {C : Set H}
    {C_seq : ℕ → Set H}
    (hCseq : ∀ n, (C_seq n).Nonempty ∧ IsClosed (C_seq n) ∧ Convex ℝ (C_seq n))
    (haw : AttouchWetsTendsto C_seq C) {q₀ : H} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall q₀ ρ ⊆ C) :
    ∀ᶠ n in Filter.atTop, Metric.closedBall q₀ (ρ / 2) ⊆ C_seq n := by
  have hCne : C.Nonempty := ⟨q₀, hball (mem_closedBall_self hρ.le)⟩
  let R : ℝ := ‖q₀‖ + ρ + 1
  have hR_pos : 0 < R := by positivity
  have hbd_lim :=
    (attouchWetsTendsto_iff_boundedHausdorffDist hCne (fun n ↦ (hCseq n).1)).1 haw R hR_pos
  filter_upwards [hbd_lim.eventually (gt_mem_nhds (half_pos hρ))] with n hn
  obtain ⟨hCn_ne, hCn_cl, hCn_conv⟩ := hCseq n
  refine closedBall_half_subset_of_forall_infDist_lt hCn_ne hCn_cl hCn_conv hρ fun w hw ↦ ?_
  have hwC : w ∈ C := hball hw
  have hwR : ‖w‖ ≤ R := by
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_le_insert' w q₀
    dsimp [R]; linarith
  exact (infDist_le_boundedHausdorffDist_right hCn_ne hCne hwC hwR).trans_lt hn

/-- Norm convergence of perturbed alternating projections under nonempty interior intersection: if
`A, B : Set H` are closed sets with `(interior (A ∩ B)).Nonempty`, then for any sequences
`A_seq, B_seq` of nonempty closed convex sets Attouch–Wets converging to `A, B` and any `a₀ : H`,
the perturbed sequences `pertAltProjSeqA A_seq B_seq a₀` and `pertAltProjSeqB A_seq B_seq a₀`
converge in norm to a common point `a_bar ∈ A ∩ B`. -/
theorem exists_tendsto_pertAltProjSeq_of_interior_inter_nonempty {A B : Set H}
    (hAcl : IsClosed A) (hBcl : IsClosed B)
    (hint : (interior (A ∩ B)).Nonempty)
    {A_seq B_seq : ℕ → Set H}
    (hAs : ∀ n, (A_seq n).Nonempty ∧ IsClosed (A_seq n) ∧ Convex ℝ (A_seq n))
    (hBs : ∀ n, (B_seq n).Nonempty ∧ IsClosed (B_seq n) ∧ Convex ℝ (B_seq n))
    (hAaw : AttouchWetsTendsto A_seq A) (hBaw : AttouchWetsTendsto B_seq B) (a₀ : H) :
    ∃ a_bar ∈ A ∩ B,
      Filter.Tendsto (pertAltProjSeqA A_seq B_seq a₀) Filter.atTop (nhds a_bar) ∧
      Filter.Tendsto (pertAltProjSeqB A_seq B_seq a₀) Filter.atTop (nhds a_bar) := by
  obtain ⟨q₀, hq₀⟩ := hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq₀
  obtain ⟨ε₀, hε₀, hball_open⟩ := hq₀
  let ρ : ℝ := ε₀ / 2
  have hρ : 0 < ρ := half_pos hε₀
  have hball_AB : Metric.closedBall q₀ ρ ⊆ A ∩ B :=
    (closedBall_subset_ball (half_lt_self hε₀)).trans hball_open
  let r : ℝ := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hevA := eventually_closedBall_subset_of_attouchWetsTendsto hAs hAaw hρ
    (hball_AB.trans inter_subset_left)
  have hevB := eventually_closedBall_subset_of_attouchWetsTendsto hBs hBaw hρ
    (hball_AB.trans inter_subset_right)
  have hevAB := hevA.and hevB
  rw [eventually_atTop] at hevAB
  obtain ⟨N₀, hN₀⟩ := hevAB
  let a := pertAltProjSeqA A_seq B_seq a₀
  let b := pertAltProjSeqB A_seq B_seq a₀
  -- Step-wise firm nonexpansiveness against every z ∈ closedBall q₀ r for n ≥ N₀
  have hfirm_z : ∀ n ≥ N₀, ∀ z ∈ Metric.closedBall q₀ r,
      ‖a (n + 1) - z‖ ^ 2 + ‖b n - a (n + 1)‖ ^ 2 + ‖a n - b n‖ ^ 2 ≤ ‖a n - z‖ ^ 2 := by
    intro n hn z hz
    obtain ⟨hzA, hzB⟩ := hN₀ n hn
    have hBz : metricProj (B_seq n) z = z :=
      metricProj_eq_self_of_mem (hBs n).1 (hBs n).2.1 (hBs n).2.2 (hzB hz)
    have hAz : metricProj (A_seq n) z = z :=
      metricProj_eq_self_of_mem (hAs n).1 (hAs n).2.1 (hAs n).2.2 (hzA hz)
    have h1 := norm_metricProj_sub_sq_add_le (hBs n).1 (hBs n).2.1 (hBs n).2.2 (a n) z
    have h2 := norm_metricProj_sub_sq_add_le (hAs n).1 (hAs n).2.1 (hAs n).2.2 (b n) z
    change ‖b n - metricProj (B_seq n) z‖ ^ 2 +
      ‖a n - b n - (z - metricProj (B_seq n) z)‖ ^ 2 ≤ ‖a n - z‖ ^ 2 at h1
    change ‖a (n + 1) - metricProj (A_seq n) z‖ ^ 2 +
      ‖b n - a (n + 1) - (z - metricProj (A_seq n) z)‖ ^ 2 ≤ ‖b n - z‖ ^ 2 at h2
    rw [hBz, sub_self, sub_zero] at h1
    rw [hAz, sub_self, sub_zero] at h2
    linarith
  -- Ball-Fejér inequality: 2 * r * ‖a n - a (n + 1)‖ ≤ ‖a n - q₀‖ ^ 2 - ‖a (n + 1) - q₀‖ ^ 2
  have hball_fejer : ∀ n ≥ N₀,
      2 * r * ‖a n - a (n + 1)‖ ≤ ‖a n - q₀‖ ^ 2 - ‖a (n + 1) - q₀‖ ^ 2 := by
    intro n hn
    rcases eq_or_ne (a n - a (n + 1)) 0 with h0 | hne
    · rw [h0, norm_zero, mul_zero, sub_nonneg]
      have hq₀_mem : q₀ ∈ Metric.closedBall q₀ r := mem_closedBall_self hr.le
      have hf := hfirm_z n hn q₀ hq₀_mem
      linarith [sq_nonneg ‖b n - a (n + 1)‖, sq_nonneg ‖a n - b n‖]
    · have hpos : 0 < ‖a n - a (n + 1)‖ := norm_pos_iff.2 hne
      let u : H := ‖a n - a (n + 1)‖⁻¹ • (a n - a (n + 1))
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hpos.ne']
      let z : H := q₀ + r • u
      have hz_mem : z ∈ Metric.closedBall q₀ r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le, hu_norm, mul_one]
      have hf := hfirm_z n hn z hz_mem
      have hle_z : ‖(a (n + 1) - q₀) - r • u‖ ^ 2 ≤ ‖(a n - q₀) - r • u‖ ^ 2 := by
        have heq1 : a (n + 1) - z = (a (n + 1) - q₀) - r • u := by dsimp [z]; abel
        have heq2 : a n - z = (a n - q₀) - r • u := by dsimp [z]; abel
        rw [heq1, heq2] at hf
        linarith [sq_nonneg ‖b n - a (n + 1)‖, sq_nonneg ‖a n - b n‖]
      have hexp1 := norm_sub_sq_real (a (n + 1) - q₀) (r • u)
      have hexp2 := norm_sub_sq_real (a n - q₀) (r • u)
      have hinner_diff : ⟪a n - q₀, r • u⟫ - ⟪a (n + 1) - q₀, r • u⟫ =
          r * ‖a n - a (n + 1)‖ := by
        rw [← inner_sub_left, real_inner_smul_right]
        have hsub : a n - q₀ - (a (n + 1) - q₀) = a n - a (n + 1) := by abel
        rw [hsub]
        dsimp [u]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hpos.ne']
      linarith
  -- Finite length ∑ ‖a n - a (n + 1)‖ < ∞ and Cauchy convergence of a
  have hsum_tail : Summable (fun k ↦ dist (a (N₀ + k)) (a (N₀ + k + 1))) := by
    refine summable_of_sum_range_le (fun _ ↦ dist_nonneg) (c := ‖a N₀ - q₀‖ ^ 2 / (2 * r))
      fun m ↦ ?_
    rw [le_div_iff₀ (by positivity : 0 < 2 * r)]
    have htel : (∑ k ∈ Finset.range m, dist (a (N₀ + k)) (a (N₀ + k + 1))) * (2 * r) ≤
        ‖a N₀ - q₀‖ ^ 2 - ‖a (N₀ + m) - q₀‖ ^ 2 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, dist_eq_norm, ← Nat.add_assoc]
        have hstep := hball_fejer (N₀ + m) (Nat.le_add_right N₀ m)
        have hcomm : ‖a (N₀ + m) - a (N₀ + m + 1)‖ * (2 * r) =
            2 * r * ‖a (N₀ + m) - a (N₀ + m + 1)‖ := mul_comm _ _
        linarith
    linarith [sq_nonneg ‖a (N₀ + m) - q₀‖]
  have hcauchy_tail : CauchySeq (fun k ↦ a (N₀ + k)) :=
    cauchySeq_of_summable_dist hsum_tail
  obtain ⟨a_bar, ha_tail⟩ := cauchySeq_tendsto_of_complete hcauchy_tail
  have ha_lim : Tendsto a atTop (nhds a_bar) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    simpa only [Nat.add_comm] using ha_tail
  -- Gap ‖a n - b n‖ → 0 gives b n → a_bar
  have hab_lim : Tendsto (fun k ↦ a (N₀ + k) - b (N₀ + k)) atTop (nhds 0) := by
    let s : ℕ → ℝ := fun k ↦ ‖a (N₀ + k) - q₀‖ ^ 2
    have hs_anti : Antitone s := antitone_nat_of_succ_le fun k ↦ by
      have hf := hball_fejer (N₀ + k) (Nat.le_add_right N₀ k)
      have hnn : 0 ≤ 2 * r * ‖a (N₀ + k) - a (N₀ + k + 1)‖ := by positivity
      dsimp only [s]; rw [← Nat.add_assoc]; linarith
    have hs_lim : Tendsto s atTop (nhds (⨅ k, s k)) :=
      tendsto_atTop_ciInf hs_anti ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
    have hs_diff : Tendsto (fun k ↦ s k - s (k + 1)) atTop (nhds 0) := by
      simpa only [sub_self, Function.comp_def] using
        hs_lim.sub (hs_lim.comp (tendsto_add_atTop_nat 1))
    have hsq_lim : Tendsto (fun k ↦ ‖a (N₀ + k) - b (N₀ + k)‖ ^ 2) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs_diff
        (fun _ ↦ sq_nonneg _) fun k ↦ by
          have hf := hfirm_z (N₀ + k) (Nat.le_add_right N₀ k) q₀ (mem_closedBall_self hr.le)
          dsimp only [s]; rw [← Nat.add_assoc]
          linarith [sq_nonneg ‖b (N₀ + k) - a (N₀ + k + 1)‖]
    have hnorm_lim : Tendsto (fun k ↦ ‖a (N₀ + k) - b (N₀ + k)‖) atTop (nhds 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      simpa [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm_lim
  have hb_lim : Tendsto b atTop (nhds a_bar) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    have heq : (fun k ↦ b (k + N₀)) = fun k ↦ a (N₀ + k) - (a (N₀ + k) - b (N₀ + k)) :=
      funext fun k ↦ by rw [Nat.add_comm k N₀, sub_sub_cancel]
    rw [heq]
    simpa only [sub_zero] using ha_tail.sub hab_lim
  -- Membership a_bar ∈ A ∩ B via Attouch–Wets convergence
  have hmem_lim : ∀ (S : Set H) (S_seq : ℕ → Set H) (u : ℕ → H),
      S.Nonempty → IsClosed S → AttouchWetsTendsto S_seq S →
      (∀ n, u n ∈ S_seq n) → Tendsto u atTop (nhds a_bar) → a_bar ∈ S := by
    intro S S_seq u hSne hScl hSaw hu_mem hu_lim
    rw [hScl.mem_iff_infDist_zero hSne]
    let R_lim : ℝ := ‖a_bar‖ + 1
    have hbd := (attouchWetsTendsto_iff_boundedHausdorffDist hSne
      (fun n ↦ ⟨u n, hu_mem n⟩)).1 hSaw R_lim (by positivity)
    have hrhs : Tendsto (fun n ↦ boundedHausdorffDist R_lim (S_seq n) S + dist a_bar (u n))
        atTop (nhds 0) := by
      simpa only [add_zero, dist_self] using
        hbd.add ((tendsto_const_nhds (x := a_bar)).dist hu_lim)
    have hev_le : ∀ᶠ n in atTop,
        infDist a_bar S ≤ boundedHausdorffDist R_lim (S_seq n) S + dist a_bar (u n) := by
      filter_upwards [((tendsto_const_nhds (x := a_bar)).dist hu_lim).eventually
        (gt_mem_nhds (by rw [dist_self]; exact zero_lt_one))] with n hn
      have hu_R : ‖u n‖ ≤ R_lim := by
        rw [dist_comm, dist_eq_norm] at hn
        have h1 := norm_le_insert' (u n) a_bar; dsimp [R_lim]; linarith
      have h1 := infDist_le_boundedHausdorffDist_left ⟨u n, hu_mem n⟩ hSne (hu_mem n) hu_R
      have h2 := infDist_le_infDist_add_dist (x := a_bar) (y := u n) (s := S)
      linarith
    exact le_antisymm (ge_of_tendsto hrhs hev_le) infDist_nonneg
  have ha_bar_A : a_bar ∈ A :=
    hmem_lim A A_seq (fun n ↦ a (n + 1)) ⟨q₀, (hball_AB (mem_closedBall_self hρ.le)).1⟩ hAcl hAaw
      (fun n ↦ metricProj_mem (hAs n).1 (hAs n).2.1 (hAs n).2.2 _)
      ((tendsto_add_atTop_iff_nat 1).2 ha_lim)
  have ha_bar_B : a_bar ∈ B :=
    hmem_lim B B_seq b ⟨q₀, (hball_AB (mem_closedBall_self hρ.le)).2⟩ hBcl hBaw
      (fun n ↦ metricProj_mem (hBs n).1 (hBs n).2.1 (hBs n).2.2 _) hb_lim
  exact ⟨a_bar, ⟨ha_bar_A, ha_bar_B⟩, ha_lim, hb_lim⟩

/-- Unconditional $d$-stability under nonempty interior intersection: for any closed convex subsets
`A, B : Set H` of a real Hilbert space `H` with `(interior (A ∩ B)).Nonempty`, the pair `(A, B)` is
$d$-stable (`IsDStablePair A B`), even when `A ∩ B` is unbounded. -/
theorem isDStablePair_of_interior_inter_nonempty {A B : Set H}
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (hint : (interior (A ∩ B)).Nonempty) :
    IsDStablePair A B := by
  have hAB : (A ∩ B).Nonempty := hint.mono interior_subset
  have hAne : A.Nonempty := hAB.mono inter_subset_left
  have hBne : B.Nonempty := hAB.mono inter_subset_right
  have hEeq : bestApproxLeft A B = A ∩ B := bestApproxLeft_eq_inter_of_nonempty hAB hBcl
  have hFeq : bestApproxRight A B = A ∩ B := bestApproxRight_eq_inter_of_nonempty hAB hAcl
  refine isDStablePair_iff_infDist.2
    ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hEeq ▸ hAB, hFeq ▸ hAB,
      fun A_seq B_seq hAs hBs hAaw hBaw a₀ ↦ ?_⟩
  obtain ⟨a_bar, ha_bar, ha_lim, hb_lim⟩ :=
    exists_tendsto_pertAltProjSeq_of_interior_inter_nonempty hAcl hBcl hint hAs hBs hAaw hBaw a₀
  have ha_succ : Tendsto (fun n ↦ pertAltProjSeqA A_seq B_seq a₀ (n + 1)) atTop (nhds a_bar) :=
    (tendsto_add_atTop_iff_nat 1).2 ha_lim
  refine ⟨?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [dist_self] using ha_succ.dist (tendsto_const_nhds (x := a_bar)))
      (fun _ ↦ infDist_nonneg) fun n ↦ ?_
    exact infDist_le_dist_of_mem (hEeq ▸ ha_bar)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [dist_self] using hb_lim.dist (tendsto_const_nhds (x := a_bar)))
      (fun _ ↦ infDist_nonneg) fun n ↦ ?_
    exact infDist_le_dist_of_mem (hFeq ▸ ha_bar)

end InteriorInterStability

end Papers.arxiv_2511_07953
