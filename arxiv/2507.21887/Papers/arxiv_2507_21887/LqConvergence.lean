module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.ConvexComposition
public import Papers.arxiv_2507_21887.GenerationBounds

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# $L^q$-Boundedness and $L^q$-Convergence of Complex Nerman Martingales (Theorem 2.3)

This module completes Subsection 2.4 and Section 4 (Proof of Theorem 2.3, lines 1041–1088) of
Kolesko, Meiners, and Tomic (`arXiv:2507.21887v1`) directly on the full infinite Ulam–Harris tree:

1. **Uniform $L^q$-boundedness (`thm_martingale_Lq_bounded`)**:
   Under **(A1)–(A3)** with $1 < q \le 2$ and $\mathrm{Re}(\lambda) > \alpha / q$,
   $(W_t(\lambda))_{t \ge 0}$ is a uniformly $L^q$-bounded martingale with respect to
   $(\mathcal{F}_t)_{t \ge 0}$.
2. **Martingale closure, almost-sure convergence, and $L^q$ convergence
   (`thm_martingale_convergence_Lq`)**:
   There exists a limiting $L^q$ random matrix $W_\infty(\lambda)$ such that
   $W_t(\lambda) = \mathbf{E}[W_\infty(\lambda) \mid \mathcal{F}_t]$ $P$-a.s. for all $t \ge 0$,
   $W_n(\lambda) \to W_\infty(\lambda)$ $P$-a.s. along $\mathbb{N}$, and
   $W_t(\lambda) \to W_\infty(\lambda)$ in $L^q(P)$ as $t \to \infty$.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace MultitypeBranchingProcess

variable {p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (B : MultitypeBranchingProcess p Ω)

/-- **Theorem 2.3, uniform $L^q$-boundedness (`\label{Thm:martingale convergence L^q}`,
`arXiv:2507.21887v1`, lines 808–813 & 1020–1088)**:
Under Standing Assumptions **(A1)–(A2)** with Malthusian parameter $\alpha > 0$, let
$\lambda \in \mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$ satisfy
$\det(\mathbf{I}_p - \mathcal{L}\boldsymbol{\mu}(\lambda)) = 0$ and $\mathrm{Re}(\lambda) >
\alpha / q$ for some $1 < q \le 2$. If Assumption **(A3)**
(`B.HasFiniteLqOffspringMoment P (resolventPoleOrder (B.laplaceMatrix P) lam) q lam.re`) holds,
then $(W_t(\lambda))_{t \ge 0}$ is a uniformly $L^q$-bounded martingale with respect to
$(\mathcal{F}_t)_{t \ge 0}$:
`∃ B_max ≥ 0, ∀ t : ℝ≥0, MemLp (W_t) (ENNReal.ofReal q) P ∧ ∫ ω, ‖W_t ω‖ ^ q ∂P ≤ B_max`. -/
theorem thm_martingale_Lq_bounded {P : Measure Ω} {α q : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0)
    (hA3 : B.HasFiniteLqOffspringMoment P (resolventPoleOrder (B.laplaceMatrix P) lam) q lam.re)
    (hθ : α / q < lam.re) :
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    B.HasSubcriticalInstantOffspring P ∧
      Martingale (fun t : ℝ≥0 ↦ B.nermanMartingale lam A (t : ℝ)) B.cmjFiltration P ∧
      ∃ B_max : ℝ, 0 ≤ B_max ∧ ∀ t : ℝ≥0,
        MemLp (B.nermanMartingale lam A (t : ℝ)) (ENNReal.ofReal q) P ∧
        ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω‖ ^ q ∂P ≤ B_max := by
  intro A
  let k := resolventPoleOrder (B.laplaceMatrix P) lam
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  have hA1 : B.HasSubcriticalInstantOffspring P :=
    B.hasSubcriticalInstantOffspring_of_isMalthusianParameter hA2
  have hM : Martingale (fun t : ℝ≥0 ↦ B.nermanMartingale lam A (t : ℝ)) B.cmjFiltration P :=
    B.thm_martingale hLaw hA2 hlam hdet0
  obtain ⟨hq₁, hq₂, _⟩ := (B.hasFiniteLqOffspringMoment_def P k q lam.re).mp hA3
  have hq_pos : 0 < q := zero_lt_one.trans hq₁
  obtain ⟨δ, hδ_pos, hα_lt⟩ := exists_delta_gt_malthusian_of_div_lt hq_pos hθ
  obtain ⟨C_δ, hCδ_pos, hnode_le⟩ := B.exists_nodeTerm_rpow_le k lam hq_pos hδ_pos
  have hnode_le' : ∀ (A' : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) (ω : Ω)
      (r' : Fin k) (j' : Fin p),
      ‖(kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω) *
          B.reprodY lam A' u ω) r' j'‖ ^ q ≤
        C_δ * Real.exp (-(q * (lam.re - δ)) * (B.birthTime u ω).toReal) *
          (hsNorm (B.reprodY lam A' u ω)) ^ q := fun A' u ω r' j' ↦ by
    simpa only [neg_mul] using hnode_le A' u ω r' j'
  let ϑ : ℝ := q * (lam.re - δ)
  let C_Y : ℝ := ∫ ω, (hsNorm (B.reprodY lam A [] ω)) ^ q ∂P
  have hCY_nn : 0 ≤ C_Y := integral_nonneg fun _ ↦ Real.rpow_nonneg (hsNorm_nonneg _) q
  let B_entry : ℝ := 16 * C_δ * C_Y *
    ∑ i : Fin p, ∑ l : Fin p, ∑' n : ℕ, ((B.laplaceRealMatrix P ϑ) ^ n) i l
  have hpow_nonneg : ∀ (n : ℕ) (i l : Fin p), 0 ≤ ((B.laplaceRealMatrix P ϑ) ^ n) i l :=
    fun n ↦ by
      induction n with
      | zero => intro i l; rw [pow_zero, Matrix.one_apply]; split_ifs <;> positivity
      | succ n ih =>
        intro i l; rw [pow_succ, Matrix.mul_apply]
        exact sum_nonneg fun m _ ↦ mul_nonneg (ih i m) (B.laplaceRealMatrix_nonneg P ϑ m l)
  have hBentry_nn : 0 ≤ B_entry := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCδ_pos.le) hCY_nn) ?_
    exact sum_nonneg fun i _ ↦ sum_nonneg fun l _ ↦ tsum_nonneg fun n ↦ hpow_nonneg n i l
  let C_0 : ℝ := hsNorm (1 : Matrix (Fin k) (Fin k) ℂ) * hsNorm (stackPoleMatrices A)
  have hC0_nn : 0 ≤ C_0 := mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)
  let B_coord : ℝ := (2 : ℝ) ^ (q - 1) * (C_0 ^ q + B_entry)
  have hBcoord_nn : 0 ≤ B_coord := mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (add_nonneg (Real.rpow_nonneg hC0_nn q) hBentry_nn)
  let N_card : ℕ := Fintype.card (Fin k × Fin p)
  let B_max : ℝ := (N_card : ℝ) ^ q * (N_card : ℝ) * B_coord
  have hBmax_nn : 0 ≤ B_max := mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) q)
    (Nat.cast_nonneg _)) hBcoord_nn
  refine ⟨hA1, hM, B_max, hBmax_nn, fun t ↦ ?_⟩
  have hcoord_le : ∀ (r : Fin k) (j : Fin p),
      Integrable (fun ω ↦ ‖B.nermanMartingale lam A (t : ℝ) ω r j‖ ^ q) P ∧
        ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω r j‖ ^ q ∂P ≤ B_coord := fun r j ↦ by
    have hmd := B.isMartingaleDifference_nermanGenerationDiff hLaw hA2 hlam hdet0 (t : ℝ) r j
    have hdiff_res := fun n : ℕ ↦ B.integral_nermanGenerationDiff_rpow_le hLaw hA2 hlam hdet0
      hA3 hδ_pos hα_lt hCδ_pos hnode_le' (t : ℝ) n r j
    have hpart_le : ∀ N : ℕ,
        ∫ ω, ‖B.nermanGenerationPartialSum lam A r j (t : ℝ) N ω‖ ^ q ∂P ≤ B_entry := fun N ↦ by
      have hint_D : ∀ n < N,
          Integrable (fun ω ↦ ‖B.nermanGenerationDiff lam A r j (t : ℝ) n ω‖ ^ q) P :=
        fun n _ ↦ (hdiff_res n).1
      have hvb : ∫ ω, ‖∑ n ∈ range N, B.nermanGenerationDiff lam A r j (t : ℝ) n ω‖ ^ q ∂P ≤
          4 * ∑ n ∈ range N, ∫ ω, ‖B.nermanGenerationDiff lam A r j (t : ℝ) n ω‖ ^ q ∂P :=
        complex_vonBahrEsseen_martingaleDifference hmd.1 hmd.2 hq₁ hq₂ hint_D
      have hvb' : ∫ ω, ‖B.nermanGenerationPartialSum lam A r j (t : ℝ) N ω‖ ^ q ∂P ≤
          4 * ∑ n ∈ range N, ∫ ω, ‖B.nermanGenerationDiff lam A r j (t : ℝ) n ω‖ ^ q ∂P := by
        simpa only [nermanGenerationPartialSum_def] using hvb
      have hsum_le :
          (∑ n ∈ range N, ∑ i : Fin p, ∑ l : Fin p, ((B.laplaceRealMatrix P ϑ) ^ n) i l) ≤
            ∑ i : Fin p, ∑ l : Fin p, ∑' n : ℕ, ((B.laplaceRealMatrix P ϑ) ^ n) i l := by
        calc (∑ n ∈ range N, ∑ i : Fin p, ∑ l : Fin p, ((B.laplaceRealMatrix P ϑ) ^ n) i l)
            = ∑ i : Fin p, ∑ l : Fin p,
                ∑ n ∈ range N, ((B.laplaceRealMatrix P ϑ) ^ n) i l := by
              rw [sum_comm]
              refine sum_congr rfl fun i _ ↦ ?_
              rw [sum_comm]
          _ ≤ ∑ i : Fin p, ∑ l : Fin p,
                ∑' n : ℕ, ((B.laplaceRealMatrix P ϑ) ^ n) i l :=
              sum_le_sum fun i _ ↦ sum_le_sum fun l _ ↦
                (B.summable_pow_laplaceRealMatrix_of_gt_malthusian hA2 hα_lt i l).2 N
      calc ∫ ω, ‖B.nermanGenerationPartialSum lam A r j (t : ℝ) N ω‖ ^ q ∂P
          ≤ 4 * ∑ n ∈ range N, ∫ ω, ‖B.nermanGenerationDiff lam A r j (t : ℝ) n ω‖ ^ q ∂P := hvb'
        _ ≤ 4 * ∑ n ∈ range N, (4 * C_δ * C_Y *
              ∑ i : Fin p, ∑ l : Fin p, ((B.laplaceRealMatrix P ϑ) ^ n) i l) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun n _ ↦ (hdiff_res n).2) (by norm_num)
        _ = 16 * C_δ * C_Y *
              ∑ n ∈ range N, ∑ i : Fin p, ∑ l : Fin p, ((B.laplaceRealMatrix P ϑ) ^ n) i l := by
            rw [← mul_sum]; ring
        _ ≤ B_entry := mul_le_mul_of_nonneg_left hsum_le
            (mul_nonneg (mul_nonneg (by norm_num) hCδ_pos.le) hCY_nn)
    have hsm_part : ∀ N : ℕ, StronglyMeasurable
        (B.nermanGenerationPartialSum lam A r j (t : ℝ) N) := fun N ↦ by
      rw [show B.nermanGenerationPartialSum lam A r j (t : ℝ) N = fun ω ↦
          ∑ n ∈ range N, B.nermanGenerationDiff lam A r j (t : ℝ) n ω from
        funext (B.nermanGenerationPartialSum_def lam A r j (t : ℝ) N)]
      refine Finset.stronglyMeasurable_fun_sum (range N) fun n _ ↦ ?_
      rw [show B.nermanGenerationDiff lam A r j (t : ℝ) n = fun ω ↦
          ∑' u : {v : List ℕ // v.length = n}, B.nodeInnovationTerm lam A (t : ℝ) u.1 ω r j from
        funext (B.nermanGenerationDiff_def lam A r j (t : ℝ) n)]
      exact StronglyMeasurable.tsum fun u : {v : List ℕ // v.length = n} ↦
        (B.stronglyMeasurable_nodeInnovationTerm_apply_nodeSigma lam A (t : ℝ) u.1 r j).mono
          (B.nodeSigma_le u.1)
    have hpart_lint : ∀ N : ℕ,
        ∫⁻ ω, ‖B.nermanGenerationPartialSum lam A r j (t : ℝ) N ω‖ₑ ^ q ∂P ≤
          ENNReal.ofReal B_entry := fun N ↦ by
      have hint_part : Integrable
          (fun ω ↦ ‖B.nermanGenerationPartialSum lam A r j (t : ℝ) N ω‖ ^ q) P := by
        have hsm_rpow : AEStronglyMeasurable
            (fun ω ↦ ‖B.nermanGenerationPartialSum lam A r j (t : ℝ) N ω‖ ^ q) P :=
          (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_aestronglyMeasurable
            (hsm_part N).aestronglyMeasurable
        refine ((integrable_finsetSum (range N) fun n _ ↦ (hdiff_res n).1).const_mul
            ((N : ℝ) ^ q)).mono' hsm_rpow ?_
        filter_upwards with ω
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q),
          nermanGenerationPartialSum_def]
        calc ‖∑ n ∈ range N, B.nermanGenerationDiff lam A r j (t : ℝ) n ω‖ ^ q
            ≤ (∑ n ∈ range N, ‖B.nermanGenerationDiff lam A r j (t : ℝ) n ω‖) ^ q :=
              Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le _ _) hq_pos.le
          _ ≤ ((range N).card : ℝ) ^ q *
                ∑ n ∈ range N, ‖B.nermanGenerationDiff lam A r j (t : ℝ) n ω‖ ^ q :=
              rpow_finset_sum_le_real (range N) _ (fun _ _ ↦ norm_nonneg _) hq_pos
          _ = (N : ℝ) ^ q * ∑ n ∈ range N, ‖B.nermanGenerationDiff lam A r j (t : ℝ) n ω‖ ^ q := by
              rw [card_range]
      have hlint_eq : ∫⁻ ω, ‖B.nermanGenerationPartialSum lam A r j (t : ℝ) N ω‖ₑ ^ q ∂P =
          ENNReal.ofReal
            (∫ ω, ‖B.nermanGenerationPartialSum lam A r j (t : ℝ) N ω‖ ^ q ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_part
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
        refine lintegral_congr fun ω ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
      rw [hlint_eq]
      exact ENNReal.ofReal_le_ofReal (hpart_le N)
    let tail : Ω → ℂ := fun ω ↦ ∑' u : List ℕ, B.nodeInnovationTerm lam A (t : ℝ) u ω r j
    have hae_part : ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
        B.nermanGenerationPartialSum lam A r j (t : ℝ) N ω = tail ω ∧
        B.nermanMartingale lam A (t : ℝ) ω r j =
          (kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
            stackPoleMatrices A) r j + tail ω := by
      filter_upwards [B.ae_finite_birthTime_le hLaw hA2 (t : ℝ),
        B.nermanMartingale_ae_eq_nermanInnovationSum hLaw hA2 hlam A (t : ℝ)] with ω hfin hW_eq
      let S_ω : Finset (List ℕ) := hfin.toFinset
      have hsupp : ∀ u : List ℕ, u ∉ S_ω → B.nodeInnovationTerm lam A (t : ℝ) u ω = 0 :=
        fun u hu ↦ by
          have hnot : ω ∉ {ω' : Ω | u ∈ B.familyTree ω' ∧
              B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)} :=
            fun hmem ↦ hu (hfin.mem_toFinset.mpr hmem)
          rw [nodeInnovationTerm_def, Set.indicator_of_notMem hnot]
      have hW_tail : B.nermanMartingale lam A (t : ℝ) ω r j =
          (kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
            stackPoleMatrices A) r j + tail ω := by
        rw [hW_eq, nermanInnovationSum_def]
        simp only [t.coe_nonneg, ↓reduceIte, Matrix.add_apply]
        congr 1
        simp_rw [← B.nodeInnovationTerm_def]
        have hts1 : (∑' u : List ℕ, B.nodeInnovationTerm lam A (t : ℝ) u ω) =
            ∑ u ∈ S_ω, B.nodeInnovationTerm lam A (t : ℝ) u ω :=
          tsum_eq_sum hsupp
        have hts2 : tail ω = ∑ u ∈ S_ω, B.nodeInnovationTerm lam A (t : ℝ) u ω r j :=
          tsum_eq_sum fun u hu ↦ by rw [hsupp u hu, Matrix.zero_apply]
        change (∑' u : List ℕ, B.nodeInnovationTerm lam A (t : ℝ) u ω) r j = tail ω
        rw [hts1, hts2, Matrix.sum_apply]
      refine eventually_atTop.mpr ⟨S_ω.sup List.length + 1, fun N hN ↦ ⟨?_, hW_tail⟩⟩
      have hmaps : ∀ u ∈ S_ω, u.length ∈ range N := fun u hu ↦
        mem_range.mpr (Nat.lt_of_le_of_lt (le_sup hu) hN)
      have hfiber := Finset.sum_fiberwise_of_maps_to (s := S_ω) (t := range N) hmaps
        (fun u ↦ B.nodeInnovationTerm lam A (t : ℝ) u ω r j)
      have hgen_eq : ∀ n ∈ range N,
          B.nermanGenerationDiff lam A r j (t : ℝ) n ω =
            ∑ u ∈ S_ω with u.length = n, B.nodeInnovationTerm lam A (t : ℝ) u ω r j := by
        intro n _
        rw [nermanGenerationDiff_def,
          tsum_eq_sum (s := S_ω.subtype fun v ↦ v.length = n) fun u hu ↦ by
            have hu' : u.1 ∉ S_ω := fun hmem ↦ hu (mem_subtype.mpr hmem)
            rw [hsupp u.1 hu', Matrix.zero_apply]]
        exact Finset.sum_subtype_eq_sum_filter
          (fun u ↦ B.nodeInnovationTerm lam A (t : ℝ) u ω r j)
      rw [nermanGenerationPartialSum_def]
      calc ∑ n ∈ range N, B.nermanGenerationDiff lam A r j (t : ℝ) n ω
          = ∑ n ∈ range N, ∑ u ∈ S_ω with u.length = n,
              B.nodeInnovationTerm lam A (t : ℝ) u ω r j := sum_congr rfl hgen_eq
        _ = ∑ u ∈ S_ω, B.nodeInnovationTerm lam A (t : ℝ) u ω r j := hfiber
        _ = tail ω := (tsum_eq_sum fun u hu ↦ by rw [hsupp u hu, Matrix.zero_apply]).symm
    have htail_sm : StronglyMeasurable tail :=
      StronglyMeasurable.tsum fun u ↦
        (B.stronglyMeasurable_nodeInnovationTerm_apply_nodeSigma lam A (t : ℝ) u r j).mono
          (B.nodeSigma_le u)
    have htail_lint : ∫⁻ ω, ‖tail ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal B_entry := by
      have hlim_eq : (fun ω ↦ ‖tail ω‖ₑ ^ q) =ᵐ[P] fun ω ↦
          Filter.liminf (fun N ↦ ‖B.nermanGenerationPartialSum lam A r j (t : ℝ) N ω‖ₑ ^ q)
            atTop := by
        filter_upwards [hae_part] with ω hω
        exact (Tendsto.liminf_eq (tendsto_const_nhds.congr' (hω.mono fun _ h ↦ by rw [h.1]))).symm
      calc ∫⁻ ω, ‖tail ω‖ₑ ^ q ∂P
          = ∫⁻ ω, Filter.liminf (fun N ↦
              ‖B.nermanGenerationPartialSum lam A r j (t : ℝ) N ω‖ₑ ^ q) atTop ∂P :=
            lintegral_congr_ae hlim_eq
        _ ≤ Filter.liminf (fun N ↦
              ∫⁻ ω, ‖B.nermanGenerationPartialSum lam A r j (t : ℝ) N ω‖ₑ ^ q ∂P) atTop :=
            lintegral_liminf_le' fun N ↦
              ((hsm_part N).aestronglyMeasurable.eNorm).pow_const q
        _ ≤ ENNReal.ofReal B_entry := by
            rw [← Filter.liminf_const (f := (atTop : Filter ℕ)) (ENNReal.ofReal B_entry)]
            exact Filter.liminf_le_liminf (Eventually.of_forall hpart_lint)
    obtain ⟨_, hint_tail, _, htail_le⟩ :=
      memLp_of_lintegral_enorm_le hq₁ hBentry_nn htail_sm.aestronglyMeasurable htail_lint
    have hW_sm : AEStronglyMeasurable (fun ω ↦ B.nermanMartingale lam A (t : ℝ) ω r j) P :=
      ((Continuous.matrix_elem continuous_id r j).comp_stronglyMeasurable
        ((B.stronglyAdapted_nermanMartingale lam A t).mono
          (B.cmjFiltration.le t))).aestronglyMeasurable
    have hW_rpow_sm : AEStronglyMeasurable
        (fun ω ↦ ‖B.nermanMartingale lam A (t : ℝ) ω r j‖ ^ q) P :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_aestronglyMeasurable hW_sm
    have hbound_ae : ∀ᵐ ω ∂P, ‖B.nermanMartingale lam A (t : ℝ) ω r j‖ ^ q ≤
        (2 : ℝ) ^ (q - 1) * (C_0 ^ q + ‖tail ω‖ ^ q) := by
      filter_upwards [hae_part] with ω hω
      obtain ⟨_, _, hW_eq⟩ := hω.exists
      rw [hW_eq]
      have h0_le : ‖(kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
          stackPoleMatrices A) r j‖ ≤ C_0 := by
        calc ‖(kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
              stackPoleMatrices A) r j‖
            ≤ hsNorm (kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
                stackPoleMatrices A) := norm_entry_le_hsNorm _ r j
          _ ≤ hsNorm (kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω)) *
                hsNorm (stackPoleMatrices A) := hsNorm_mul_le _ _
          _ = C_0 := by rw [hsNorm_kroneckerRow]
      have h0_rpow : ‖(kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
          stackPoleMatrices A) r j‖ ^ q ≤ C_0 ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) h0_le hq_pos.le
      calc ‖(kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
            stackPoleMatrices A) r j + tail ω‖ ^ q
          ≤ (2 : ℝ) ^ (q - 1) * (‖(kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ)
              (B.ancestorType ω) * stackPoleMatrices A) r j‖ ^ q + ‖tail ω‖ ^ q) :=
            norm_add_rpow_le _ _ hq₁.le
        _ ≤ (2 : ℝ) ^ (q - 1) * (C_0 ^ q + ‖tail ω‖ ^ q) :=
            mul_le_mul_of_nonneg_left (add_le_add h0_rpow le_rfl)
              (Real.rpow_nonneg zero_le_two _)
    have hint_rhs : Integrable (fun ω ↦ (2 : ℝ) ^ (q - 1) * (C_0 ^ q + ‖tail ω‖ ^ q)) P :=
      ((integrable_const (C_0 ^ q)).add hint_tail).const_mul _
    have hint_W : Integrable (fun ω ↦ ‖B.nermanMartingale lam A (t : ℝ) ω r j‖ ^ q) P := by
      refine hint_rhs.mono' hW_rpow_sm ?_
      filter_upwards [hbound_ae] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
      exact hω
    refine ⟨hint_W, ?_⟩
    calc ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω r j‖ ^ q ∂P
        ≤ ∫ ω, (2 : ℝ) ^ (q - 1) * (C_0 ^ q + ‖tail ω‖ ^ q) ∂P :=
          integral_mono_ae hint_W hint_rhs hbound_ae
      _ = (2 : ℝ) ^ (q - 1) * (C_0 ^ q + ∫ ω, ‖tail ω‖ ^ q ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) hint_tail, integral_const]
          simp
      _ ≤ B_coord := by
          dsimp only [B_coord]
          gcongr
  have hW_sm : StronglyMeasurable (B.nermanMartingale lam A (t : ℝ)) :=
    (B.stronglyAdapted_nermanMartingale lam A t).mono (B.cmjFiltration.le t)
  have hpt_mat : ∀ ω, ‖B.nermanMartingale lam A (t : ℝ) ω‖ ^ q ≤
      (N_card : ℝ) ^ q *
        ∑ x : Fin k × Fin p, ‖B.nermanMartingale lam A (t : ℝ) ω x.1 x.2‖ ^ q := fun ω ↦ by
    have hnorm : ‖B.nermanMartingale lam A (t : ℝ) ω‖ ≤
        ∑ x : Fin k × Fin p, ‖B.nermanMartingale lam A (t : ℝ) ω x.1 x.2‖ := by
      refine (l2_opNorm_le_hsNorm _).trans ((hsNorm_le_sum_norm _).trans_eq ?_)
      exact (Fintype.sum_prod_type fun x : Fin k × Fin p ↦
        ‖B.nermanMartingale lam A (t : ℝ) ω x.1 x.2‖).symm
    calc ‖B.nermanMartingale lam A (t : ℝ) ω‖ ^ q
        ≤ (∑ x : Fin k × Fin p, ‖B.nermanMartingale lam A (t : ℝ) ω x.1 x.2‖) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm hq_pos.le
      _ ≤ ((univ : Finset (Fin k × Fin p)).card : ℝ) ^ q *
            ∑ x : Fin k × Fin p, ‖B.nermanMartingale lam A (t : ℝ) ω x.1 x.2‖ ^ q :=
          rpow_finset_sum_le_real univ _ (fun _ _ ↦ norm_nonneg _) hq_pos
      _ = (N_card : ℝ) ^ q *
            ∑ x : Fin k × Fin p, ‖B.nermanMartingale lam A (t : ℝ) ω x.1 x.2‖ ^ q := by
          rw [Finset.card_univ]
  have hint_W_mat : Integrable (fun ω ↦ ‖B.nermanMartingale lam A (t : ℝ) ω‖ ^ q) P := by
    have hsm_rpow : AEStronglyMeasurable (fun ω ↦ ‖B.nermanMartingale lam A (t : ℝ) ω‖ ^ q) P :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_aestronglyMeasurable
        hW_sm.aestronglyMeasurable
    refine ((integrable_finsetSum univ fun (x : Fin k × Fin p) _ ↦
        (hcoord_le x.1 x.2).1).const_mul ((N_card : ℝ) ^ q)).mono' hsm_rpow ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    exact hpt_mat ω
  have hmemLp_W : MemLp (B.nermanMartingale lam A (t : ℝ)) (ENNReal.ofReal q) P := by
    rw [← integrable_norm_rpow_iff hW_sm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
    exact hint_W_mat
  refine ⟨hmemLp_W, ?_⟩
  calc ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω‖ ^ q ∂P
      ≤ ∫ ω, (N_card : ℝ) ^ q *
          ∑ x : Fin k × Fin p, ‖B.nermanMartingale lam A (t : ℝ) ω x.1 x.2‖ ^ q ∂P :=
        integral_mono hint_W_mat
          ((integrable_finsetSum univ fun (x : Fin k × Fin p) _ ↦
            (hcoord_le x.1 x.2).1).const_mul _) hpt_mat
    _ = (N_card : ℝ) ^ q *
          ∑ x : Fin k × Fin p, ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω x.1 x.2‖ ^ q ∂P := by
        rw [integral_const_mul,
          integral_finsetSum _ fun (x : Fin k × Fin p) _ ↦ (hcoord_le x.1 x.2).1]
    _ ≤ (N_card : ℝ) ^ q * ∑ _x : Fin k × Fin p, B_coord :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ (hcoord_le x.1 x.2).2)
          (Real.rpow_nonneg (Nat.cast_nonneg _) q)
    _ = B_max := by simp [B_max, N_card]; ring

/-- **Theorem 2.3 (`\label{Thm:martingale convergence L^q}`, `arXiv:2507.21887v1`,
lines 808–813 & 1020–1088)**:
Under Standing Assumptions **(A1)–(A2)** with Malthusian parameter $\alpha > 0$, let
$\lambda \in \mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$ satisfy
$\det(\mathbf{I}_p - \mathcal{L}\boldsymbol{\mu}(\lambda)) = 0$ and $\mathrm{Re}(\lambda) >
\alpha / q$ for some $1 < q \le 2$. If Assumption **(A3)** holds, then there exists a limiting
random matrix $W_\infty(\lambda) \in L^q(P)$ such that $(W_t(\lambda))_{t \ge 0}$ is uniformly
$L^q$-bounded, closes via $W_t(\lambda) = \mathbf{E}[W_\infty(\lambda) \mid \mathcal{F}_t]$
$P$-a.s. for all $t \ge 0$, converges $P$-a.s. along $\mathbb{N}$, and converges in $L^q(P)$ as
$t \to \infty$. -/
theorem thm_martingale_convergence_Lq {P : Measure Ω} {α q : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0)
    (hA3 : B.HasFiniteLqOffspringMoment P (resolventPoleOrder (B.laplaceMatrix P) lam) q lam.re)
    (hθ : α / q < lam.re) :
    let k := resolventPoleOrder (B.laplaceMatrix P) lam
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    ∃ W_inf : Ω → Matrix (Fin k) (Fin p) ℂ,
      MemLp W_inf (ENNReal.ofReal q) P ∧
      (∃ B_max : ℝ, 0 ≤ B_max ∧ ∀ t : ℝ≥0,
        MemLp (B.nermanMartingale lam A (t : ℝ)) (ENNReal.ofReal q) P ∧
        ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω‖ ^ q ∂P ≤ B_max) ∧
      (∀ t : ℝ≥0, B.nermanMartingale lam A (t : ℝ) =ᵐ[P] P[W_inf | B.cmjFiltration t]) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ B.nermanMartingale lam A (n : ℝ) ω) atTop
        (𝓝 (W_inf ω))) ∧
      Tendsto (fun t : ℝ≥0 ↦ eLpNorm
        (fun ω ↦ B.nermanMartingale lam A (t : ℝ) ω - W_inf ω) (ENNReal.ofReal q) P)
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω - W_inf ω‖ ^ q ∂P)
        atTop (𝓝 0) := by
  intro k A
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  obtain ⟨hq₁, _, _⟩ := (B.hasFiniteLqOffspringMoment_def P k q lam.re).mp hA3
  have hq_pos : 0 < q := zero_lt_one.trans hq₁
  have hp_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq₁
  have hp_ne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨_, hM, B_max, hBmax_nn, hW_bdd⟩ :=
    B.thm_martingale_Lq_bounded hLaw hA2 hlam hdet0 hA3 hθ
  have hM' : Martingale (fun t : ℝ≥0 ↦ B.nermanMartingale lam A (t : ℝ)) B.cmjFiltration P := hM
  have hW_mem : ∀ t : ℝ≥0, MemLp (B.nermanMartingale lam A (t : ℝ)) (ENNReal.ofReal q) P :=
    fun t ↦ (hW_bdd t).1
  have hW_int : ∀ t : ℝ≥0, ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω‖ ^ q ∂P ≤ B_max :=
    fun t ↦ (hW_bdd t).2
  have hM_nat : ∀ n : ℕ,
      StronglyMeasurable[B.discreteCmjFiltration n] (fun ω ↦ B.nermanMartingale lam A (n : ℝ) ω) ∧
      Integrable (fun ω ↦ B.nermanMartingale lam A (n : ℝ) ω) P ∧
      MemLp (fun ω ↦ B.nermanMartingale lam A (n : ℝ) ω) (ENNReal.ofReal q) P ∧
      ∫ ω, ‖B.nermanMartingale lam A (n : ℝ) ω‖ ^ q ∂P ≤ B_max := fun n ↦ by
    have hsm : StronglyMeasurable[B.discreteCmjFiltration n]
        (fun ω ↦ B.nermanMartingale lam A ((n : ℝ≥0) : ℝ) ω) := by
      rw [B.discreteCmjFiltration_apply]; exact hM'.stronglyAdapted (n : ℝ≥0)
    have hint : Integrable (fun ω ↦ B.nermanMartingale lam A ((n : ℝ≥0) : ℝ) ω) P :=
      hM'.integrable (n : ℝ≥0)
    have hmem : MemLp (fun ω ↦ B.nermanMartingale lam A ((n : ℝ≥0) : ℝ) ω) (ENNReal.ofReal q) P :=
      hW_mem (n : ℝ≥0)
    have hbnd : ∫ ω, ‖B.nermanMartingale lam A ((n : ℝ≥0) : ℝ) ω‖ ^ q ∂P ≤ B_max :=
      hW_int (n : ℝ≥0)
    simp only [NNReal.coe_natCast] at hsm hint hmem hbnd
    exact ⟨hsm, hint, hmem, hbnd⟩
  let evalRe (r : Fin k) (j : Fin p) : Matrix (Fin k) (Fin p) ℂ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ (M r j).re
        map_add' := fun M N ↦ by simp
        map_smul' := fun c M ↦ by simp }
      1 fun M ↦ by
        rw [one_mul, Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm (M r j)).trans (Matrix.norm_apply_le_l2_opNorm M r j)
  let evalIm (r : Fin k) (j : Fin p) : Matrix (Fin k) (Fin p) ℂ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ (M r j).im
        map_add' := fun M N ↦ by simp
        map_smul' := fun c M ↦ by simp }
      1 fun M ↦ by
        rw [one_mul, Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm (M r j)).trans (Matrix.norm_apply_le_l2_opNorm M r j)
  let X_re : Fin k → Fin p → ℕ → Ω → ℝ :=
    fun r j n ω ↦ evalRe r j (B.nermanMartingale lam A (n : ℝ) ω)
  let X_im : Fin k → Fin p → ℕ → Ω → ℝ :=
    fun r j n ω ↦ evalIm r j (B.nermanMartingale lam A (n : ℝ) ω)
  have hM_comp : ∀ (L : Matrix (Fin k) (Fin p) ℂ →L[ℝ] ℝ),
      Martingale (fun (n : ℕ) ω ↦ L (B.nermanMartingale lam A (n : ℝ) ω))
        B.discreteCmjFiltration P := fun L ↦ by
    refine ⟨fun n ↦ L.continuous.comp_stronglyMeasurable (hM_nat n).1,
      fun m n hmn ↦ ?_⟩
    symm
    have hint_n : Integrable (fun ω ↦ L (B.nermanMartingale lam A (n : ℝ) ω)) P :=
      L.integrable_comp (hM_nat n).2.1
    have hint_m : Integrable (fun ω ↦ L (B.nermanMartingale lam A (m : ℝ) ω)) P :=
      L.integrable_comp (hM_nat m).2.1
    refine ae_eq_condExp_of_forall_setIntegral_eq (B.discreteCmjFiltration.le m) hint_n
      (fun _ _ _ ↦ hint_m.integrableOn) (fun E hE _ ↦ ?_)
      ((L.continuous.comp_stronglyMeasurable (hM_nat m).1).aestronglyMeasurable)
    have hE' : MeasurableSet[B.cmjFiltration (m : ℝ≥0)] E := by
      rwa [← B.discreteCmjFiltration_apply m]
    have hmn' : (m : ℝ≥0) ≤ (n : ℝ≥0) := Nat.cast_le.mpr hmn
    have hW_ce : P[fun ω ↦ B.nermanMartingale lam A (n : ℝ) ω | B.cmjFiltration (m : ℝ≥0)] =ᵐ[P]
        fun ω ↦ B.nermanMartingale lam A (m : ℝ) ω := by
      simpa only [NNReal.coe_natCast] using hM'.2 (m : ℝ≥0) (n : ℝ≥0) hmn'
    have hW_set : ∫ ω in E, B.nermanMartingale lam A (m : ℝ) ω ∂P =
        ∫ ω in E, B.nermanMartingale lam A (n : ℝ) ω ∂P := by
      rw [setIntegral_congr_ae (B.cmjFiltration.le (m : ℝ≥0) E hE')
          (hW_ce.symm.mono fun _ h _ ↦ h),
        setIntegral_condExp (B.cmjFiltration.le (m : ℝ≥0)) (hM_nat n).2.1 hE']
    have hL : ∫ ω in E, L (B.nermanMartingale lam A (m : ℝ) ω) ∂P =
        L (∫ ω in E, B.nermanMartingale lam A (m : ℝ) ω ∂P) :=
      L.integral_comp_comm ((hM_nat m).2.1.integrableOn (s := E))
    have hR : ∫ ω in E, L (B.nermanMartingale lam A (n : ℝ) ω) ∂P =
        L (∫ ω in E, B.nermanMartingale lam A (n : ℝ) ω ∂P) :=
      L.integral_comp_comm ((hM_nat n).2.1.integrableOn (s := E))
    dsimp only
    rw [hL, hR, hW_set]
  have hX_re : ∀ r j, Martingale (X_re r j) B.discreteCmjFiltration P :=
    fun r j ↦ hM_comp (evalRe r j)
  have hX_im : ∀ r j, Martingale (X_im r j) B.discreteCmjFiltration P :=
    fun r j ↦ hM_comp (evalIm r j)
  let C_nn : ℝ≥0 := ⟨B_max ^ (1 / q), Real.rpow_nonneg hBmax_nn _⟩
  have hC_bdd : ∀ (L : Matrix (Fin k) (Fin p) ℂ →L[ℝ] ℝ)
      (hL : ∀ M, ‖L M‖ ≤ ‖M‖) (n : ℕ),
      eLpNorm (fun ω ↦ L (B.nermanMartingale lam A (n : ℝ) ω)) (ENNReal.ofReal q) P ≤ C_nn := by
    intro L hL n
    have hmem_W := (hM_nat n).2.2.1
    have hsm_L : AEStronglyMeasurable (fun ω ↦ L (B.nermanMartingale lam A (n : ℝ) ω)) P :=
      L.continuous.comp_aestronglyMeasurable hmem_W.aestronglyMeasurable
    have hmem_L : MemLp (fun ω ↦ L (B.nermanMartingale lam A (n : ℝ) ω)) (ENNReal.ofReal q) P :=
      hmem_W.mono hsm_L (Eventually.of_forall fun ω ↦ hL _)
    rw [eLpNorm_ofReal_eq_integral_rpow hq_pos hmem_L]
    have hint_L_le : ∫ ω, ‖L (B.nermanMartingale lam A (n : ℝ) ω)‖ ^ q ∂P ≤ B_max := by
      have hint_Lq := memLp_ofReal_integrable_norm_rpow hq_pos hmem_L
      have hint_Wq := memLp_ofReal_integrable_norm_rpow hq_pos hmem_W
      refine (integral_mono hint_Lq hint_Wq fun ω ↦
        Real.rpow_le_rpow (norm_nonneg _) (hL _) hq_pos.le).trans (hM_nat n).2.2.2
    calc ENNReal.ofReal ((∫ ω, ‖L (B.nermanMartingale lam A (n : ℝ) ω)‖ ^ q ∂P) ^ (1 / q))
        ≤ ENNReal.ofReal (B_max ^ (1 / q)) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) hint_L_le (by positivity))
      _ = (C_nn : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg hBmax_nn _)
  have hre_le : ∀ r j M, ‖evalRe r j M‖ ≤ ‖M‖ := fun r j M ↦ by
    dsimp [evalRe]
    exact (Real.norm_eq_abs _).trans_le
      ((Complex.abs_re_le_norm (M r j)).trans (Matrix.norm_apply_le_l2_opNorm M r j))
  have him_le : ∀ r j M, ‖evalIm r j M‖ ≤ ‖M‖ := fun r j M ↦ by
    dsimp [evalIm]
    exact (Real.norm_eq_abs _).trans_le
      ((Complex.abs_im_le_norm (M r j)).trans (Matrix.norm_apply_le_l2_opNorm M r j))
  have hre_bdd : ∀ r j n, eLpNorm (X_re r j n) (ENNReal.ofReal q) P ≤ C_nn :=
    fun r j n ↦ hC_bdd (evalRe r j) (hre_le r j) n
  have him_bdd : ∀ r j n, eLpNorm (X_im r j n) (ENNReal.ofReal q) P ≤ C_nn :=
    fun r j n ↦ hC_bdd (evalIm r j) (him_le r j) n
  have hX_re_mem : ∀ r j n, MemLp (X_re r j n) (ENNReal.ofReal q) P := fun r j n ↦
    (hM_nat n).2.2.1.mono
      (((hX_re r j).stronglyAdapted n).mono (B.discreteCmjFiltration.le n)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ hre_le r j _)
  have hX_im_mem : ∀ r j n, MemLp (X_im r j n) (ENNReal.ofReal q) P := fun r j n ↦
    (hM_nat n).2.2.1.mono
      (((hX_im r j).stronglyAdapted n).mono (B.discreteCmjFiltration.le n)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ him_le r j _)
  let L_re : Fin k → Fin p → Ω → ℝ :=
    fun r j ↦ B.discreteCmjFiltration.limitProcess (X_re r j) P
  let L_im : Fin k → Fin p → Ω → ℝ :=
    fun r j ↦ B.discreteCmjFiltration.limitProcess (X_im r j) P
  let W_inf : Ω → Matrix (Fin k) (Fin p) ℂ := fun ω r j ↦ ⟨L_re r j ω, L_im r j ω⟩
  have hLre_mem : ∀ r j, MemLp (L_re r j) (ENNReal.ofReal q) P :=
    fun r j ↦ (hX_re r j).memLp_limitProcess_of_eLpNorm_bdd (hre_bdd r j)
  have hLim_mem : ∀ r j, MemLp (L_im r j) (ENNReal.ofReal q) P :=
    fun r j ↦ (hX_im r j).memLp_limitProcess_of_eLpNorm_bdd (him_bdd r j)
  have hW_inf_sm : StronglyMeasurable W_inf := by
    refine stronglyMeasurable_matrix_of_apply fun r j ↦ ?_
    have hlim_re_sm : StronglyMeasurable (L_re r j) :=
      B.discreteCmjFiltration.stronglyMeasurable_limit_process'
    have hlim_im_sm : StronglyMeasurable (L_im r j) :=
      B.discreteCmjFiltration.stronglyMeasurable_limit_process'
    have hEq : (fun ω ↦ W_inf ω r j) =
        fun ω ↦ (L_re r j ω : ℂ) + Complex.I * (L_im r j ω : ℂ) := by
      ext ω; apply Complex.ext <;> simp [W_inf]
    rw [hEq]
    exact (Complex.ofRealCLM.continuous.comp_stronglyMeasurable hlim_re_sm).add
      ((Complex.ofRealCLM.continuous.comp_stronglyMeasurable hlim_im_sm).const_mul Complex.I)
  let N_card : ℕ := Fintype.card (Fin k × Fin p)
  have hW_inf_mem : MemLp W_inf (ENNReal.ofReal q) P := by
    have hint_entry : ∀ r j, Integrable (fun ω ↦ ‖W_inf ω r j‖ ^ q) P := fun r j ↦ by
      have hre_int := memLp_ofReal_integrable_norm_rpow hq_pos (hLre_mem r j)
      have him_int := memLp_ofReal_integrable_norm_rpow hq_pos (hLim_mem r j)
      have hsm_e : AEStronglyMeasurable (fun ω ↦ ‖W_inf ω r j‖ ^ q) P :=
        (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_aestronglyMeasurable
          ((Continuous.matrix_elem continuous_id r j).comp_stronglyMeasurable
            hW_inf_sm).aestronglyMeasurable
      refine ((hre_int.add him_int).const_mul ((2 : ℝ) ^ (q - 1))).mono' hsm_e ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
      simpa [Real.norm_eq_abs, W_inf] using norm_complex_rpow_le_re_add_im_rpow (W_inf ω r j) hq₁
    have hint_W_inf : Integrable (fun ω ↦ ‖W_inf ω‖ ^ q) P := by
      have hsm_W : AEStronglyMeasurable (fun ω ↦ ‖W_inf ω‖ ^ q) P :=
        (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_aestronglyMeasurable
          hW_inf_sm.aestronglyMeasurable
      refine ((integrable_finsetSum univ fun (x : Fin k × Fin p) _ ↦
          hint_entry x.1 x.2).const_mul ((N_card : ℝ) ^ q)).mono' hsm_W ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
      have hnorm : ‖W_inf ω‖ ≤ ∑ x : Fin k × Fin p, ‖W_inf ω x.1 x.2‖ :=
        (l2_opNorm_le_hsNorm _).trans ((hsNorm_le_sum_norm _).trans_eq
          (Fintype.sum_prod_type fun x : Fin k × Fin p ↦ ‖W_inf ω x.1 x.2‖).symm)
      calc ‖W_inf ω‖ ^ q
          ≤ (∑ x : Fin k × Fin p, ‖W_inf ω x.1 x.2‖) ^ q :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm hq_pos.le
        _ ≤ ((N_card : ℝ) ^ q * ∑ x : Fin k × Fin p, ‖W_inf ω x.1 x.2‖ ^ q) := by
            have hrp := rpow_finset_sum_le_real (univ : Finset (Fin k × Fin p))
              (fun x ↦ ‖W_inf ω x.1 x.2‖) (fun _ _ ↦ norm_nonneg _) hq_pos
            simpa only [Finset.card_univ] using hrp
    rw [← integrable_norm_rpow_iff hW_inf_sm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq_pos).ne' hp_ne_top, ENNReal.toReal_ofReal hq_pos.le]
    exact hint_W_inf
  have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := hp_gt1.le
  have hint_W_inf : Integrable W_inf P := hW_inf_mem.integrable h1q
  have hclosed_disc : ∀ N : ℕ,
      B.nermanMartingale lam A (N : ℝ) =ᵐ[P] P[W_inf | B.discreteCmjFiltration N] := fun N ↦ by
    refine ae_eq_condExp_of_forall_setIntegral_eq (B.discreteCmjFiltration.le N) hint_W_inf
      (fun _ _ _ ↦ (hM_nat N).2.1.integrableOn) (fun E hE _ ↦ ?_)
      (hM_nat N).1.aestronglyMeasurable
    ext r j
    apply Complex.ext
    · have hce := (hX_re r j).ae_eq_condExp_limitProcess_of_eLpNorm_bdd hp_gt1 hp_ne_top
        (hre_bdd r j) N
      have hset : ∫ ω in E, X_re r j N ω ∂P = ∫ ω in E, L_re r j ω ∂P := by
        rw [setIntegral_congr_ae (B.discreteCmjFiltration.le N E hE) (hce.mono fun _ h _ ↦ h),
          setIntegral_condExp (B.discreteCmjFiltration.le N)
            ((hLre_mem r j).integrable h1q) hE]
      have hL : ((∫ ω in E, B.nermanMartingale lam A (N : ℝ) ω ∂P) r j).re =
          ∫ ω in E, X_re r j N ω ∂P :=
        ((evalRe r j).integral_comp_comm ((hM_nat N).2.1.integrableOn (s := E))).symm
      have hR : ((∫ ω in E, W_inf ω ∂P) r j).re = ∫ ω in E, L_re r j ω ∂P :=
        ((evalRe r j).integral_comp_comm (hint_W_inf.integrableOn (s := E))).symm
      rw [hL, hR, hset]
    · have hce := (hX_im r j).ae_eq_condExp_limitProcess_of_eLpNorm_bdd hp_gt1 hp_ne_top
        (him_bdd r j) N
      have hset : ∫ ω in E, X_im r j N ω ∂P = ∫ ω in E, L_im r j ω ∂P := by
        rw [setIntegral_congr_ae (B.discreteCmjFiltration.le N E hE) (hce.mono fun _ h _ ↦ h),
          setIntegral_condExp (B.discreteCmjFiltration.le N)
            ((hLim_mem r j).integrable h1q) hE]
      have hL : ((∫ ω in E, B.nermanMartingale lam A (N : ℝ) ω ∂P) r j).im =
          ∫ ω in E, X_im r j N ω ∂P :=
        ((evalIm r j).integral_comp_comm ((hM_nat N).2.1.integrableOn (s := E))).symm
      have hR : ((∫ ω in E, W_inf ω ∂P) r j).im = ∫ ω in E, L_im r j ω ∂P :=
        ((evalIm r j).integral_comp_comm (hint_W_inf.integrableOn (s := E))).symm
      rw [hL, hR, hset]
  have hclosed : ∀ t : ℝ≥0,
      B.nermanMartingale lam A (t : ℝ) =ᵐ[P] P[W_inf | B.cmjFiltration t] := fun t ↦ by
    let N : ℕ := Nat.ceil (t : ℝ)
    have htN : t ≤ (N : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]
      exact Nat.le_ceil (t : ℝ)
    have h1 : B.nermanMartingale lam A (t : ℝ) =ᵐ[P]
        P[B.nermanMartingale lam A (N : ℝ) | B.cmjFiltration t] := by
      simpa only [NNReal.coe_natCast] using (hM'.2 t (N : ℝ≥0) htN).symm
    have h2 : P[B.nermanMartingale lam A (N : ℝ) | B.cmjFiltration t] =ᵐ[P]
        P[P[W_inf | B.cmjFiltration (N : ℝ≥0)] | B.cmjFiltration t] :=
      condExp_congr_ae (by simpa only [discreteCmjFiltration_apply] using hclosed_disc N)
    have h3 : P[P[W_inf | B.cmjFiltration (N : ℝ≥0)] | B.cmjFiltration t] =ᵐ[P]
        P[W_inf | B.cmjFiltration t] :=
      condExp_condExp_of_le (B.cmjFiltration.mono htN) (B.cmjFiltration.le (N : ℝ≥0))
    exact h1.trans (h2.trans h3)
  have hae_conv : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ B.nermanMartingale lam A (n : ℝ) ω) atTop (𝓝 (W_inf ω)) := by
    have hall : ∀ᵐ ω ∂P, ∀ x : Fin k × Fin p,
        Tendsto (fun n : ℕ ↦ X_re x.1 x.2 n ω) atTop (𝓝 (L_re x.1 x.2 ω)) ∧
        Tendsto (fun n : ℕ ↦ X_im x.1 x.2 n ω) atTop (𝓝 (L_im x.1 x.2 ω)) := by
      rw [ae_all_iff]
      intro x
      exact ((hX_re x.1 x.2).ae_tendsto_limitProcess_of_eLpNorm_bdd h1q
        (hre_bdd x.1 x.2)).and
        ((hX_im x.1 x.2).ae_tendsto_limitProcess_of_eLpNorm_bdd h1q (him_bdd x.1 x.2))
    filter_upwards [hall] with ω hω
    have hnorm0 : Tendsto (fun n : ℕ ↦ ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖)
        atTop (𝓝 0) := by
      have hterm0 : ∀ x : Fin k × Fin p,
          Tendsto (fun n : ℕ ↦ ‖B.nermanMartingale lam A (n : ℝ) ω x.1 x.2 -
            W_inf ω x.1 x.2‖) atTop (𝓝 0) := fun x ↦ by
        have hre0 : Tendsto (fun n : ℕ ↦ |X_re x.1 x.2 n ω - L_re x.1 x.2 ω|) atTop (𝓝 0) := by
          simpa using ((hω x).1.sub_const (L_re x.1 x.2 ω)).abs
        have him0 : Tendsto (fun n : ℕ ↦ |X_im x.1 x.2 n ω - L_im x.1 x.2 ω|) atTop (𝓝 0) := by
          simpa using ((hω x).2.sub_const (L_im x.1 x.2 ω)).abs
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hre0.add him0) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        have hre_apply : ∀ M : Matrix (Fin k) (Fin p) ℂ, evalRe x.1 x.2 M = (M x.1 x.2).re :=
          fun _ ↦ rfl
        have him_apply : ∀ M : Matrix (Fin k) (Fin p) ℂ, evalIm x.1 x.2 M = (M x.1 x.2).im :=
          fun _ ↦ rfl
        simpa only [X_re, X_im, hre_apply, him_apply, Complex.sub_re, Complex.sub_im, W_inf] using
          Complex.norm_le_abs_re_add_abs_im (B.nermanMartingale lam A (n : ℝ) ω x.1 x.2 -
            W_inf ω x.1 x.2)
      have hsum0 : Tendsto (fun n : ℕ ↦ ∑ x : Fin k × Fin p,
          ‖B.nermanMartingale lam A (n : ℝ) ω x.1 x.2 - W_inf ω x.1 x.2‖) atTop (𝓝 0) := by
        have hsum' := tendsto_finsetSum (univ : Finset (Fin k × Fin p)) fun x _ ↦ hterm0 x
        simpa only [Finset.sum_const_zero] using hsum'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      exact (l2_opNorm_le_hsNorm _).trans ((hsNorm_le_sum_norm _).trans_eq
        (Fintype.sum_prod_type fun x : Fin k × Fin p ↦
          ‖B.nermanMartingale lam A (n : ℝ) ω x.1 x.2 - W_inf ω x.1 x.2‖).symm)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0
  have hdisc_int : Tendsto
      (fun n : ℕ ↦ ∫ ω, ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ^ q ∂P)
      atTop (𝓝 0) := by
    have hre_int0 : ∀ r j, Tendsto
        (fun n : ℕ ↦ ∫ ω, ‖X_re r j n ω - L_re r j ω‖ ^ q ∂P) atTop (𝓝 0) := fun r j ↦ by
      have hlp := (hX_re r j).tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd hp_gt1 hp_ne_top
        (hre_bdd r j)
      have htoReal : Tendsto
          (fun n : ℕ ↦ ((eLpNorm (X_re r j n - L_re r j) (ENNReal.ofReal q) P).toReal) ^ q)
          atTop (𝓝 0) := by
        have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlp
        simpa [Function.comp_def, Real.zero_rpow hq_pos.ne'] using
          ((continuous_id.rpow_const fun _ ↦ Or.inr hq_pos.le).tendsto 0).comp h1
      refine htoReal.congr fun n ↦ ?_
      have hmem_n := (hX_re_mem r j n).sub (hLre_mem r j)
      rw [eLpNorm_ofReal_eq_integral_rpow hq_pos hmem_n,
        ENNReal.toReal_ofReal (Real.rpow_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) _),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      rfl
    have him_int0 : ∀ r j, Tendsto
        (fun n : ℕ ↦ ∫ ω, ‖X_im r j n ω - L_im r j ω‖ ^ q ∂P) atTop (𝓝 0) := fun r j ↦ by
      have hlp := (hX_im r j).tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd hp_gt1 hp_ne_top
        (him_bdd r j)
      have htoReal : Tendsto
          (fun n : ℕ ↦ ((eLpNorm (X_im r j n - L_im r j) (ENNReal.ofReal q) P).toReal) ^ q)
          atTop (𝓝 0) := by
        have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlp
        simpa [Function.comp_def, Real.zero_rpow hq_pos.ne'] using
          ((continuous_id.rpow_const fun _ ↦ Or.inr hq_pos.le).tendsto 0).comp h1
      refine htoReal.congr fun n ↦ ?_
      have hmem_n := (hX_im_mem r j n).sub (hLim_mem r j)
      rw [eLpNorm_ofReal_eq_integral_rpow hq_pos hmem_n,
        ENNReal.toReal_ofReal (Real.rpow_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) _),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      rfl
    have hrhs0 : Tendsto (fun n : ℕ ↦ (N_card : ℝ) ^ q * ∑ x : Fin k × Fin p,
        (2 : ℝ) ^ (q - 1) * (∫ ω, ‖X_re x.1 x.2 n ω - L_re x.1 x.2 ω‖ ^ q ∂P +
          ∫ ω, ‖X_im x.1 x.2 n ω - L_im x.1 x.2 ω‖ ^ q ∂P)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n : ℕ ↦ ∑ x : Fin k × Fin p,
          (2 : ℝ) ^ (q - 1) * (∫ ω, ‖X_re x.1 x.2 n ω - L_re x.1 x.2 ω‖ ^ q ∂P +
            ∫ ω, ‖X_im x.1 x.2 n ω - L_im x.1 x.2 ω‖ ^ q ∂P)) atTop (𝓝 0) := by
        have hsum' := tendsto_finsetSum (univ : Finset (Fin k × Fin p)) fun x _ ↦
          ((hre_int0 x.1 x.2).add (him_int0 x.1 x.2)).const_mul ((2 : ℝ) ^ (q - 1))
        simpa only [add_zero, mul_zero, Finset.sum_const_zero] using hsum'
      simpa only [mul_zero] using hsum.const_mul ((N_card : ℝ) ^ q)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
      (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) (fun n ↦ ?_)
    have hint_diff : Integrable (fun ω ↦
        ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ^ q) P := by
      simpa only [Pi.sub_apply] using memLp_ofReal_integrable_norm_rpow hq_pos
        ((hM_nat n).2.2.1.sub hW_inf_mem)
    have hint_re_q : ∀ x : Fin k × Fin p,
        Integrable (fun ω ↦ ‖X_re x.1 x.2 n ω - L_re x.1 x.2 ω‖ ^ q) P := fun x ↦
      memLp_ofReal_integrable_norm_rpow hq_pos ((hX_re_mem x.1 x.2 n).sub (hLre_mem x.1 x.2))
    have hint_im_q : ∀ x : Fin k × Fin p,
        Integrable (fun ω ↦ ‖X_im x.1 x.2 n ω - L_im x.1 x.2 ω‖ ^ q) P := fun x ↦
      memLp_ofReal_integrable_norm_rpow hq_pos ((hX_im_mem x.1 x.2 n).sub (hLim_mem x.1 x.2))
    have hpt_diff : ∀ ω, ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ^ q ≤
        (N_card : ℝ) ^ q * ∑ x : Fin k × Fin p, (2 : ℝ) ^ (q - 1) *
          (‖X_re x.1 x.2 n ω - L_re x.1 x.2 ω‖ ^ q +
            ‖X_im x.1 x.2 n ω - L_im x.1 x.2 ω‖ ^ q) := fun ω ↦ by
      have hnorm : ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ≤
          ∑ x : Fin k × Fin p,
            ‖B.nermanMartingale lam A (n : ℝ) ω x.1 x.2 - W_inf ω x.1 x.2‖ :=
        (l2_opNorm_le_hsNorm _).trans ((hsNorm_le_sum_norm _).trans_eq
          (Fintype.sum_prod_type fun x : Fin k × Fin p ↦
            ‖B.nermanMartingale lam A (n : ℝ) ω x.1 x.2 - W_inf ω x.1 x.2‖).symm)
      calc ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ^ q
          ≤ (∑ x : Fin k × Fin p,
              ‖B.nermanMartingale lam A (n : ℝ) ω x.1 x.2 - W_inf ω x.1 x.2‖) ^ q :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm hq_pos.le
        _ ≤ (N_card : ℝ) ^ q * ∑ x : Fin k × Fin p,
              ‖B.nermanMartingale lam A (n : ℝ) ω x.1 x.2 - W_inf ω x.1 x.2‖ ^ q := by
            have hrp := rpow_finset_sum_le_real (univ : Finset (Fin k × Fin p))
              (fun x ↦ ‖B.nermanMartingale lam A (n : ℝ) ω x.1 x.2 - W_inf ω x.1 x.2‖)
              (fun _ _ ↦ norm_nonneg _) hq_pos
            simpa only [Finset.card_univ] using hrp
        _ ≤ (N_card : ℝ) ^ q * ∑ x : Fin k × Fin p, (2 : ℝ) ^ (q - 1) *
              (‖X_re x.1 x.2 n ω - L_re x.1 x.2 ω‖ ^ q +
                ‖X_im x.1 x.2 n ω - L_im x.1 x.2 ω‖ ^ q) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_)
              (Real.rpow_nonneg (Nat.cast_nonneg _) q)
            have hre_apply : ∀ M : Matrix (Fin k) (Fin p) ℂ, evalRe x.1 x.2 M = (M x.1 x.2).re :=
              fun _ ↦ rfl
            have him_apply : ∀ M : Matrix (Fin k) (Fin p) ℂ, evalIm x.1 x.2 M = (M x.1 x.2).im :=
              fun _ ↦ rfl
            simpa only [Real.norm_eq_abs, X_re, X_im, hre_apply, him_apply, Complex.sub_re,
              Complex.sub_im, W_inf] using
              norm_complex_rpow_le_re_add_im_rpow
                (B.nermanMartingale lam A (n : ℝ) ω x.1 x.2 - W_inf ω x.1 x.2) hq₁
    have hint_term : ∀ x : Fin k × Fin p, Integrable (fun ω ↦ (2 : ℝ) ^ (q - 1) *
        (‖X_re x.1 x.2 n ω - L_re x.1 x.2 ω‖ ^ q +
          ‖X_im x.1 x.2 n ω - L_im x.1 x.2 ω‖ ^ q)) P := fun x ↦ by
      simpa only [Pi.add_apply] using
        ((hint_re_q x).add (hint_im_q x)).const_mul ((2 : ℝ) ^ (q - 1))
    have hint_rhs : Integrable (fun ω ↦ (N_card : ℝ) ^ q * ∑ x : Fin k × Fin p,
        (2 : ℝ) ^ (q - 1) * (‖X_re x.1 x.2 n ω - L_re x.1 x.2 ω‖ ^ q +
          ‖X_im x.1 x.2 n ω - L_im x.1 x.2 ω‖ ^ q)) P :=
      (integrable_finsetSum univ fun x _ ↦ hint_term x).const_mul _
    calc ∫ ω, ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ^ q ∂P
        ≤ ∫ ω, (N_card : ℝ) ^ q * ∑ x : Fin k × Fin p, (2 : ℝ) ^ (q - 1) *
            (‖X_re x.1 x.2 n ω - L_re x.1 x.2 ω‖ ^ q +
              ‖X_im x.1 x.2 n ω - L_im x.1 x.2 ω‖ ^ q) ∂P :=
          integral_mono hint_diff hint_rhs hpt_diff
      _ = (N_card : ℝ) ^ q * ∑ x : Fin k × Fin p, (2 : ℝ) ^ (q - 1) *
            (∫ ω, ‖X_re x.1 x.2 n ω - L_re x.1 x.2 ω‖ ^ q ∂P +
              ∫ ω, ‖X_im x.1 x.2 n ω - L_im x.1 x.2 ω‖ ^ q ∂P) := by
          rw [integral_const_mul, integral_finsetSum _ fun x _ ↦ hint_term x]
          congr 1; refine sum_congr rfl fun x _ ↦ ?_
          rw [integral_const_mul, integral_add (hint_re_q x) (hint_im_q x)]
  have hcont_int : Tendsto
      (fun t : ℝ≥0 ↦ ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω - W_inf ω‖ ^ q ∂P)
      atTop (𝓝 0) := by
    have hfloor : Tendsto (fun t : ℝ≥0 ↦ ⌊(t : ℝ)⌋₊) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦
        ⟨(N : ℝ≥0), fun t ht ↦ Nat.le_floor (NNReal.coe_le_coe.mpr ht)⟩
    have hrhs0 : Tendsto (fun t : ℝ≥0 ↦ (2 : ℝ) ^ q *
        ∫ ω, ‖B.nermanMartingale lam A (⌊(t : ℝ)⌋₊ : ℝ) ω - W_inf ω‖ ^ q ∂P)
        atTop (𝓝 0) := by
      simpa using (hdisc_int.comp hfloor).const_mul ((2 : ℝ) ^ q)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
      (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) (fun t ↦ ?_)
    let n : ℕ := ⌊(t : ℝ)⌋₊
    have hnt : (n : ℝ≥0) ≤ t := by
      rw [← NNReal.coe_le_coe]
      exact Nat.floor_le t.coe_nonneg
    have hWn_sm : StronglyMeasurable[B.cmjFiltration t]
        (fun ω ↦ B.nermanMartingale lam A (n : ℝ) ω) := by
      have hsm := (hM_nat n).1
      rw [B.discreteCmjFiltration_apply] at hsm
      exact hsm.mono (B.cmjFiltration.mono hnt)
    have hWn_ce : (fun ω ↦ B.nermanMartingale lam A (n : ℝ) ω) =ᵐ[P]
        P[fun ω ↦ B.nermanMartingale lam A (n : ℝ) ω | B.cmjFiltration t] :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (B.cmjFiltration.le t) hWn_sm
        (hM_nat n).2.1).symm
    have hsub_ce : (fun ω ↦ B.nermanMartingale lam A (t : ℝ) ω -
          B.nermanMartingale lam A (n : ℝ) ω) =ᵐ[P]
        P[fun ω ↦ W_inf ω - B.nermanMartingale lam A (n : ℝ) ω | B.cmjFiltration t] :=
      ((hclosed t).sub hWn_ce).trans
        (condExp_sub hint_W_inf (hM_nat n).2.1 (B.cmjFiltration t)).symm
    have hint_diff_n : Integrable (fun ω ↦
        ‖W_inf ω - B.nermanMartingale lam A (n : ℝ) ω‖ ^ q) P := by
      simpa only [Pi.sub_apply] using memLp_ofReal_integrable_norm_rpow hq_pos
        (hW_inf_mem.sub (hM_nat n).2.2.1)
    have hint_tn : ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω -
          B.nermanMartingale lam A (n : ℝ) ω‖ ^ q ∂P ≤
        ∫ ω, ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ^ q ∂P := by
      have hce_int := integral_norm_condExp_rpow_le (m := B.cmjFiltration t) hq₁.le hint_diff_n
      have hL_eq : ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω -
            B.nermanMartingale lam A (n : ℝ) ω‖ ^ q ∂P =
          ∫ ω, ‖P[fun ω ↦ W_inf ω - B.nermanMartingale lam A (n : ℝ) ω |
            B.cmjFiltration t] ω‖ ^ q ∂P :=
        integral_congr_ae (hsub_ce.mono fun ω h ↦ by dsimp only at h ⊢; rw [h])
      have hR_eq : ∫ ω, ‖W_inf ω - B.nermanMartingale lam A (n : ℝ) ω‖ ^ q ∂P =
          ∫ ω, ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ^ q ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
      exact (hL_eq.le.trans hce_int).trans_eq hR_eq
    have hint_tn_q : Integrable (fun ω ↦
        ‖B.nermanMartingale lam A (t : ℝ) ω - B.nermanMartingale lam A (n : ℝ) ω‖ ^ q) P := by
      simpa only [Pi.sub_apply] using memLp_ofReal_integrable_norm_rpow hq_pos
        ((hW_mem t).sub (hM_nat n).2.2.1)
    have hint_ninf_q : Integrable (fun ω ↦
        ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ^ q) P :=
      hint_diff_n.congr (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
    have hint_tinf_q : Integrable (fun ω ↦
        ‖B.nermanMartingale lam A (t : ℝ) ω - W_inf ω‖ ^ q) P := by
      simpa only [Pi.sub_apply] using memLp_ofReal_integrable_norm_rpow hq_pos
        ((hW_mem t).sub hW_inf_mem)
    calc ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω - W_inf ω‖ ^ q ∂P
        ≤ ∫ ω, (2 : ℝ) ^ (q - 1) *
            (‖B.nermanMartingale lam A (t : ℝ) ω - B.nermanMartingale lam A (n : ℝ) ω‖ ^ q +
              ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ^ q) ∂P := by
          refine integral_mono hint_tinf_q ((hint_tn_q.add hint_ninf_q).const_mul _) fun ω ↦ ?_
          simpa [sub_eq_add_neg, add_assoc] using norm_add_rpow_le
            (B.nermanMartingale lam A (t : ℝ) ω - B.nermanMartingale lam A (n : ℝ) ω)
            (B.nermanMartingale lam A (n : ℝ) ω - W_inf ω) hq₁.le
      _ = (2 : ℝ) ^ (q - 1) *
            (∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω - B.nermanMartingale lam A (n : ℝ) ω‖ ^ q ∂P +
              ∫ ω, ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ^ q ∂P) := by
          rw [integral_const_mul, integral_add hint_tn_q hint_ninf_q]
      _ ≤ (2 : ℝ) ^ (q - 1) *
            (2 * ∫ ω, ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ^ q ∂P) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg zero_le_two _)
      _ = (2 : ℝ) ^ q * ∫ ω, ‖B.nermanMartingale lam A (n : ℝ) ω - W_inf ω‖ ^ q ∂P := by
          rw [← mul_assoc, ← Real.rpow_add_one two_ne_zero, sub_add_cancel]
  have hcont_lp : Tendsto (fun t : ℝ≥0 ↦ eLpNorm
      (fun ω ↦ B.nermanMartingale lam A (t : ℝ) ω - W_inf ω) (ENNReal.ofReal q) P)
      atTop (𝓝 0) := by
    have hrpow : Tendsto (fun t : ℝ≥0 ↦
        (∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω - W_inf ω‖ ^ q ∂P) ^ (1 / q))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div, Real.zero_rpow (inv_ne_zero hq_pos.ne')] using
        ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ 1 / q)).tendsto 0).comp
          hcont_int
    have hofReal : Tendsto (fun t : ℝ≥0 ↦ ENNReal.ofReal
        ((∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω - W_inf ω‖ ^ q ∂P) ^ (1 / q)))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hrpow
    refine hofReal.congr fun t ↦ ?_
    exact (eLpNorm_ofReal_eq_integral_rpow hq_pos ((hW_mem t).sub hW_inf_mem)).symm
  exact ⟨W_inf, hW_inf_mem, ⟨B_max, hBmax_nn, hW_bdd⟩, hclosed, hae_conv, hcont_lp, hcont_int⟩

end MultitypeBranchingProcess

end Papers.arxiv_2507_21887
