module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mootta Prangprakhon, Nimit Nimana,
   "Subgradient Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point
   Constraints", arXiv:2509.01151, https://arxiv.org/abs/2509.01151, DOI:
   https://doi.org/10.1007/s10915-026-03367-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01151.IncrementalSplittingErrata
import Mathlib.Analysis.PSeries

/-!
# Incremental Subgradient Splitting: Repaired Convergence and Metric-Projection Specialization

Repaired convergence analysis of IFSSM for sum-of-ratios nonsmooth fractional programming over
common fixed-point sets (`arXiv:2509.01151`, `PN_FSSM_submitted.tex`, lines 896–1195;
`\label{P-Incremental}`, `\label{incre-lm-1}`, `\label{incre-main-thm}`).

## Main declarations (`namespace Papers.«arxiv-2509.01151»`)
- `norm_sub_sq_le_of_isIFSSMSeq_of_bounds`, `norm_sub_sq_le_of_isIFSSMSeq`,
  `norm_sub_sq_le_succ_of_isIFSSMSeq`, `two_mul_sum_eta_mul_sub_le_of_isIFSSMSeq`,
  `liminf_sumOfRatiosObj_le_of_isIFSSMSeq`.
- `exists_subseq_tendsto_sumOfRatiosSolSet_of_isIFSSMSeq`,
  `isBounded_and_denom_bounds_of_isIFSSMSeq_metricProj`,
  `exists_subseq_tendsto_sumOfRatiosSolSet_of_metricProj`,
  `exists_nonsmooth_twoOperator_isIFSSMSeq_witness`.

## Errata repairs
Factoring $F(z) - F(x_n)$ uses $m > 0$ and $g_i(z) = g_j(z)$ (factor $\mathrm{sumDenom}(g, z)/m$);
while Lemma 15(i) at $n = 0$ requires $x_0 \in \bigcup_j \mathrm{im}(T_j)$, every successor iterate
$x_{n+1}$ lies in $\bigcup_j \mathrm{im}(T_j)$, so Lemma 15(ii), Theorem 16, and Remark 14 hold
without $x_0 \in \bigcup_j \mathrm{im}(T_j)$ via `IsIFSSMSeq.shift_one`; Case 2 extracts a strictly
increasing subsequence from $\nu(n) \to \infty$ per $z \in \bigcap_i \mathrm{Fix}(T_i)$ and
diagonalizes over a minimizing sequence. -/

public section

namespace Papers.arxiv_2509_01151

open Filter Optimization Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Repaired Single-Step and Telescoped IFSSM Inequalities -/

section RepairedStepAndTelescope
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {m : ℕ}

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma sum_weighted_eq_sumDenom_div_mul {f g : Fin m → H → ℝ} {z w : H}
    (hm : 0 < m) (hg_hom : ∀ i j : Fin m, g i z = g j z) :
    (∑ i : Fin m, g i z * (fractionalRatio (f i) (g i) z - fractionalRatio (f i) (g i) w)) =
      (sumDenom g z / (m : ℝ)) * (sumOfRatiosObj f g z - sumOfRatiosObj f g w) := by
  let i₀ : Fin m := ⟨0, hm⟩; have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hg_sum : sumDenom g z = (m : ℝ) * g i₀ z := by
    rw [sumDenom_apply, Finset.sum_congr rfl fun i _ ↦ hg_hom i i₀, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hg_sum, mul_div_cancel_left₀ _ hm_ne, sumOfRatiosObj_apply, sumOfRatiosObj_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hg_hom i i₀]

/-- Repaired single-step IFSSM squared-norm inequality parameterized by subgradient norm bounds
$L_i, E_i \ge 0$ under $m > 0$, $0 < N$, $m + N \le M$, $z \in \mathrm{commonFixedPoints}(T)$ with
$g_i(z) = g_j(z)$, $x_0 \in \bigcup_j \mathrm{im}(T_j)$, $f_i \ge 0$ and $g_i \ge N$ on
$\bigcup_j \mathrm{im}(T_j)$, and bounded `Set.range x`. -/
theorem norm_sub_sq_le_of_isIFSSMSeq_of_bounds {T : Fin m → H → H} {f g : Fin m → H → ℝ}
    {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H} {df dh : Fin m → ℕ → H}
    {L E : Fin m → ℝ} {N M : ℝ} {z : H}
    (hm : 0 < m) (hN : 0 < N) (hM : (m : ℝ) + N ≤ M) (hz : z ∈ commonFixedPoints T)
    (hT : ∀ i, IsFirmlyNonexpansive (T i)) (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_nonneg : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 0 ≤ f i w)
    (hg_lb : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), N ≤ g i w) (hg_hom : ∀ i j, g i z = g j z)
    (hseq : IsIFSSMSeq T f g η x xInner df dh) (hx₀ : x 0 ∈ ⋃ j, Set.range (T j))
    (hx_bdd : Bornology.IsBounded (Set.range x)) (hL_nn : ∀ i, 0 ≤ L i) (hE_nn : ∀ i, 0 ≤ E i)
    (hL : ∀ i n, ∀ u ∈ hilbertSubdiff (f i) (x n) ∪ hilbertSubdiff (f i) (xInner n i.castSucc),
      ‖u‖ ≤ L i)
    (hE : ∀ i n, ∀ w ∈ hilbertSubdiff (-g i) (x n) ∪ hilbertSubdiff (-g i) (xInner n i.castSucc),
      ‖w‖ ≤ E i) (n : ℕ) :
    ‖x (n + 1) - z‖ ^ 2 ≤ ‖x n - z‖ ^ 2 +
        2 * (sumDenom g z / (m : ℝ)) * η n * (sumOfRatiosObj f g z - sumOfRatiosObj f g (x n)) +
        4 * M * (N + 1 / N) *
          ((∑ i, L i) ^ 2 + (∑ i, E i) ^ 2 * ifssmRatioSup f g x ^ 2) * (η n) ^ 2 -
        (1 / 2) * ∑ i : Fin m, ‖xInner n i.succ - xInner n i.castSucc‖ ^ 2 := by
  have hx_mem : ∀ k : ℕ, x k ∈ ⋃ j, Set.range (T j) := hseq.mem_iUnion_range hm hx₀
  have hz_mem : z ∈ ⋃ j, Set.range (T j) :=
    Set.mem_iUnion.mpr ⟨⟨0, hm⟩, Set.mem_iInter.mp (commonFixedPoints_subset_iInter_range T hz) _⟩
  have hH_bdd := bddAbove_ifssmRatioSet hf hx_bdd hN fun i k ↦ hg_lb i (x k) (hx_mem k)
  have hw := norm_ifssm_succ_sub_sq_le_weighted hN hM hz hT hf hg
    (fun i ↦ hf_nonneg i (x n) (hx_mem n)) (fun i ↦ hN.trans_le (hg_lb i (x n) (hx_mem n)))
    (fun i ↦ hN.trans_le (hg_lb i z hz_mem))
    (fun i ↦ abs_fractionalRatio_le_ifssmRatioSup hH_bdd i n)
    hL_nn hE_nn (fun i ↦ hL i n) (fun i ↦ hE i n) hseq
  rw [sum_weighted_eq_sumDenom_div_mul hm hg_hom] at hw; linarith

/-- Canonical parameter-free single-step IFSSM squared-norm inequality using `ifssmSubdiffSup` and
`ifssmRatioSup` whenever `Set.range x` and `Set.range η` are bounded. -/
theorem norm_sub_sq_le_of_isIFSSMSeq {T : Fin m → H → H} {f g : Fin m → H → ℝ}
    {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H} {df dh : Fin m → ℕ → H} {N M : ℝ} {z : H}
    (hm : 0 < m) (hN : 0 < N) (hM : (m : ℝ) + N ≤ M) (hz : z ∈ commonFixedPoints T)
    (hT : ∀ i, IsFirmlyNonexpansive (T i)) (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_nonneg : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 0 ≤ f i w)
    (hg_lb : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), N ≤ g i w) (hg_hom : ∀ i j, g i z = g j z)
    (hseq : IsIFSSMSeq T f g η x xInner df dh) (hx₀ : x 0 ∈ ⋃ j, Set.range (T j))
    (hx_bdd : Bornology.IsBounded (Set.range x)) (hη_bdd : Bornology.IsBounded (Set.range η))
    (n : ℕ) :
    ‖x (n + 1) - z‖ ^ 2 ≤ ‖x n - z‖ ^ 2 +
        2 * (sumDenom g z / (m : ℝ)) * η n * (sumOfRatiosObj f g z - sumOfRatiosObj f g (x n)) +
        4 * M * (N + 1 / N) * ((∑ i, ifssmSubdiffSup (f i) x xInner i) ^ 2 +
          (∑ i, ifssmSubdiffSup (-g i) x xInner i) ^ 2 * ifssmRatioSup f g x ^ 2) * (η n) ^ 2 -
        (1 / 2) * ∑ i : Fin m, ‖xInner n i.succ - xInner n i.castSucc‖ ^ 2 := by
  have hInner_bdd := (isBounded_ifssmInner hT hf hg hN
    (fun i k ↦ hg_lb i (x k) (hseq.mem_iUnion_range hm hx₀ k)) hseq hx_bdd hη_bdd).1
  exact norm_sub_sq_le_of_isIFSSMSeq_of_bounds hm hN hM hz hT hf hg hf_nonneg hg_lb hg_hom hseq
    hx₀ hx_bdd (fun i ↦ ifssmSubdiffSup_nonneg (f i) x xInner i)
    (fun i ↦ ifssmSubdiffSup_nonneg (-g i) x xInner i)
    (fun i k _ hu ↦ norm_le_ifssmSubdiffSup
      (bddAbove_ifssmSubdiffSet (hf i) hx_bdd (hInner_bdd i.castSucc)) k hu)
    (fun i k _ hw ↦ norm_le_ifssmSubdiffSup
      (bddAbove_ifssmSubdiffSet (hg i).neg hx_bdd (hInner_bdd i.castSucc)) k hw) n

/-- Unconditional single-step IFSSM squared-norm inequality at every successor iterate $x_{n+1}$,
requiring no range membership hypothesis on $x_0$. -/
theorem norm_sub_sq_le_succ_of_isIFSSMSeq {T : Fin m → H → H} {f g : Fin m → H → ℝ}
    {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H} {df dh : Fin m → ℕ → H} {N M : ℝ} {z : H}
    (hm : 0 < m) (hN : 0 < N) (hM : (m : ℝ) + N ≤ M) (hz : z ∈ commonFixedPoints T)
    (hT : ∀ i, IsFirmlyNonexpansive (T i)) (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_nonneg : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 0 ≤ f i w)
    (hg_lb : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), N ≤ g i w) (hg_hom : ∀ i j, g i z = g j z)
    (hseq : IsIFSSMSeq T f g η x xInner df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x)) (hη_bdd : Bornology.IsBounded (Set.range η))
    (n : ℕ) :
    ‖x (n + 2) - z‖ ^ 2 ≤ ‖x (n + 1) - z‖ ^ 2 +
        2 * (sumDenom g z / (m : ℝ)) * η (n + 1) *
          (sumOfRatiosObj f g z - sumOfRatiosObj f g (x (n + 1))) +
        4 * M * (N + 1 / N) * ((∑ i, ifssmSubdiffSup (f i) x xInner i) ^ 2 +
          (∑ i, ifssmSubdiffSup (-g i) x xInner i) ^ 2 * ifssmRatioSup f g x ^ 2) *
            (η (n + 1)) ^ 2 -
        (1 / 2) * ∑ i : Fin m, ‖xInner (n + 1) i.succ - xInner (n + 1) i.castSucc‖ ^ 2 := by
  have hfin_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let N₀ : ℝ := min N (Finset.univ.inf' hfin_ne fun i ↦ g i (x 0))
  have hN₀_pos : 0 < N₀ :=
    lt_min hN ((Finset.lt_inf'_iff hfin_ne).mpr fun i _ ↦ hseq.g_init_pos i)
  have hg_all : ∀ (i : Fin m) (k : ℕ), N₀ ≤ g i (x k) := by
    rintro i (_ | k)
    · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    · exact (min_le_left _ _).trans (hg_lb i _ (hseq.mem_iUnion_range_succ hm k))
  have hH_bdd := bddAbove_ifssmRatioSet hf hx_bdd hN₀_pos hg_all
  have hInner_bdd := (isBounded_ifssmInner hT hf hg hN₀_pos hg_all hseq hx_bdd hη_bdd).1
  have hx_mem : x (n + 1) ∈ ⋃ j, Set.range (T j) := hseq.mem_iUnion_range_succ hm n
  have hz_mem : z ∈ ⋃ j, Set.range (T j) :=
    Set.mem_iUnion.mpr ⟨⟨0, hm⟩, Set.mem_iInter.mp (commonFixedPoints_subset_iInter_range T hz) _⟩
  have hw := norm_ifssm_succ_sub_sq_le_weighted hN hM hz hT hf hg
    (fun i ↦ hf_nonneg i (x (n + 1)) hx_mem) (fun i ↦ hN.trans_le (hg_lb i (x (n + 1)) hx_mem))
    (fun i ↦ hN.trans_le (hg_lb i z hz_mem))
    (fun i ↦ abs_fractionalRatio_le_ifssmRatioSup hH_bdd i (n + 1))
    (fun i ↦ ifssmSubdiffSup_nonneg (f i) x xInner i)
    (fun i ↦ ifssmSubdiffSup_nonneg (-g i) x xInner i)
    (fun i _ hu ↦ norm_le_ifssmSubdiffSup
      (bddAbove_ifssmSubdiffSet (hf i) hx_bdd (hInner_bdd i.castSucc)) (n + 1) hu)
    (fun i _ hw ↦ norm_le_ifssmSubdiffSup
      (bddAbove_ifssmSubdiffSet (hg i).neg hx_bdd (hInner_bdd i.castSucc)) (n + 1) hw) hseq
  rw [sum_weighted_eq_sumDenom_div_mul hm hg_hom] at hw; linarith

/-- Telescoped finite-horizon IFSSM objective-residual bound over `Finset.range K`. -/
theorem two_mul_sum_eta_mul_sub_le_of_isIFSSMSeq {T : Fin m → H → H} {f g : Fin m → H → ℝ}
    {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H} {df dh : Fin m → ℕ → H} {N M : ℝ} {z : H}
    (hm : 0 < m) (hN : 0 < N) (hM : (m : ℝ) + N ≤ M) (hz : z ∈ commonFixedPoints T)
    (hT : ∀ i, IsFirmlyNonexpansive (T i)) (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_nonneg : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 0 ≤ f i w)
    (hg_lb : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), N ≤ g i w) (hg_hom : ∀ i j, g i z = g j z)
    (hseq : IsIFSSMSeq T f g η x xInner df dh) (hx₀ : x 0 ∈ ⋃ j, Set.range (T j))
    (hx_bdd : Bornology.IsBounded (Set.range x)) (hη_bdd : Bornology.IsBounded (Set.range η))
    (K : ℕ) :
    2 * (sumDenom g z / (m : ℝ)) *
        ∑ n ∈ Finset.range K, η n * (sumOfRatiosObj f g (x n) - sumOfRatiosObj f g z) ≤
      ‖x 0 - z‖ ^ 2 + 4 * M * (N + 1 / N) * ((∑ i, ifssmSubdiffSup (f i) x xInner i) ^ 2 +
        (∑ i, ifssmSubdiffSup (-g i) x xInner i) ^ 2 * ifssmRatioSup f g x ^ 2) *
          ∑ n ∈ Finset.range K, (η n) ^ 2 := by
  set Cquad : ℝ := 4 * M * (N + 1 / N) * ((∑ i, ifssmSubdiffSup (f i) x xInner i) ^ 2 +
    (∑ i, ifssmSubdiffSup (-g i) x xInner i) ^ 2 * ifssmRatioSup f g x ^ 2)
  suffices hstrong : ‖x K - z‖ ^ 2 + 2 * (sumDenom g z / (m : ℝ)) *
      ∑ n ∈ Finset.range K, η n * (sumOfRatiosObj f g (x n) - sumOfRatiosObj f g z) ≤
      ‖x 0 - z‖ ^ 2 + Cquad * ∑ n ∈ Finset.range K, (η n) ^ 2 by linarith [sq_nonneg ‖x K - z‖]
  induction K with
  | zero => simp
  | succ k ih =>
    have hstep := norm_sub_sq_le_of_isIFSSMSeq hm hN hM hz hT hf hg hf_nonneg hg_lb hg_hom hseq
      hx₀ hx_bdd hη_bdd k
    have hpen_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, ‖xInner k i.succ - xInner k i.castSucc‖ ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [Cquad] at hstep ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]; linarith

end RepairedStepAndTelescope

/-! ### 2. Repaired Objective `liminf` Bound -/

section ObjectiveLiminf
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {m : ℕ}

private lemma sumOfRatiosObj_bounds_of_isIFSSMSeq {T : Fin m → H → H} {f g : Fin m → H → ℝ}
    {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H} {df dh : Fin m → ℕ → H} {N : ℝ}
    (hm : 0 < m) (hN : 0 < N) (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_nonneg : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 0 ≤ f i w)
    (hg_lb : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), N ≤ g i w)
    (hseq : IsIFSSMSeq T f g η x xInner df dh) (hx₀ : x 0 ∈ ⋃ j, Set.range (T j))
    (hx_bdd : Bornology.IsBounded (Set.range x)) (n : ℕ) :
    0 ≤ sumOfRatiosObj f g (x n) ∧ sumOfRatiosObj f g (x n) ≤ (m : ℝ) * ifssmRatioSup f g x := by
  have hx_mem : ∀ k : ℕ, x k ∈ ⋃ j, Set.range (T j) := hseq.mem_iUnion_range hm hx₀
  have hH_bdd := bddAbove_ifssmRatioSet hf hx_bdd hN fun i k ↦ hg_lb i (x k) (hx_mem k)
  have h0 : 0 ≤ sumOfRatiosObj f g (x n) := by
    rw [sumOfRatiosObj_apply]; exact Finset.sum_nonneg fun i _ ↦ fractionalRatio_nonneg
      (hf_nonneg i (x n) (hx_mem n)) (hN.trans_le (hg_lb i (x n) (hx_mem n))).le
  refine ⟨h0, ?_⟩
  rw [sumOfRatiosObj_apply]; refine (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans
    (abs_fractionalRatio_le_ifssmRatioSup hH_bdd i n)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma liminf_sumOfRatiosObj_le_of_isIFSSMSeq_of_mem {T : Fin m → H → H}
    {f g : Fin m → H → ℝ} {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H}
    {df dh : Fin m → ℕ → H} {N M : ℝ} {z : H}
    (hm : 0 < m) (hN : 0 < N) (hM : (m : ℝ) + N ≤ M) (hz : z ∈ commonFixedPoints T)
    (hT : ∀ i, IsFirmlyNonexpansive (T i)) (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_nonneg : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 0 ≤ f i w)
    (hg_lb : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), N ≤ g i w) (hg_hom : ∀ i j, g i z = g j z)
    (hseq : IsIFSSMSeq T f g η x xInner df dh) (hx₀ : x 0 ∈ ⋃ j, Set.range (T j))
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ sumOfRatiosObj f g (x n)) ∧
      Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ sumOfRatiosObj f g (x n)) ∧
      Filter.liminf (fun n ↦ sumOfRatiosObj f g (x n)) atTop ≤ sumOfRatiosObj f g z := by
  have hF_bounds := sumOfRatiosObj_bounds_of_isIFSSMSeq hm hN hf hf_nonneg hg_lb hseq hx₀ hx_bdd
  have hcb_ge : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ sumOfRatiosObj f g (x n)) :=
    (isBoundedUnder_of ⟨(m : ℝ) * ifssmRatioSup f g x, fun n ↦ (hF_bounds n).2⟩).isCobounded_ge
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ sumOfRatiosObj f g (x n)) :=
    isBoundedUnder_of ⟨0, fun n ↦ (hF_bounds n).1⟩
  refine ⟨hcb_ge, hbdd_ge, ?_⟩; by_contra! hgt
  have hη_bdd := hseq.isBounded_range_eta_of_summable_sq hη_sq
  set Llim : ℝ := Filter.liminf (fun n ↦ sumOfRatiosObj f g (x n)) atTop
  set ε : ℝ := (Llim - sumOfRatiosObj f g z) / 2; have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (eventually_lt_of_lt_liminf
    (show sumOfRatiosObj f g z + ε < Llim by dsimp only [ε]; linarith) hbdd_ge)
  have hz_mem : z ∈ ⋃ j, Set.range (T j) :=
    Set.mem_iUnion.mpr ⟨⟨0, hm⟩, Set.mem_iInter.mp (commonFixedPoints_subset_iInter_range T hz) _⟩
  have hgz_pos : 0 < sumDenom g z / (m : ℝ) :=
    div_pos (sumDenom_pos hm fun i ↦ hN.trans_le (hg_lb i z hz_mem)) (Nat.cast_pos.mpr hm)
  set S₀ : ℝ := ∑ n ∈ Finset.range K₀, η n * (sumOfRatiosObj f g (x n) - sumOfRatiosObj f g z)
  set B : ℝ := 4 * M * (N + 1 / N) * ((∑ i, ifssmSubdiffSup (f i) x xInner i) ^ 2 +
    (∑ i, ifssmSubdiffSup (-g i) x xInner i) ^ 2 * ifssmRatioSup f g x ^ 2)
  have hM_pos : 0 < M := by linarith [show (0 : ℝ) < (m : ℝ) from Nat.cast_pos.mpr hm]
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  set C : ℝ := ((‖x 0 - z‖ ^ 2 + B * ∑' n, (η n) ^ 2) / (2 * (sumDenom g z / (m : ℝ))) - S₀) / ε
  have htail_bdd : ∀ k : ℕ, ∑ j ∈ Finset.range k, η (K₀ + j) ≤ C := fun k ↦ by
    have htel := two_mul_sum_eta_mul_sub_le_of_isIFSSMSeq hm hN hM hz hT hf hg hf_nonneg hg_lb
      hg_hom hseq hx₀ hx_bdd hη_bdd (K₀ + k)
    have hsq_le := hη_sq.sum_le_tsum (Finset.range (K₀ + k)) fun _ _ ↦ sq_nonneg _
    have hsplit : ∑ n ∈ Finset.range (K₀ + k),
        η n * (sumOfRatiosObj f g (x n) - sumOfRatiosObj f g z) = S₀ + ∑ j ∈ Finset.range k,
          η (K₀ + j) * (sumOfRatiosObj f g (x (K₀ + j)) - sumOfRatiosObj f g z) :=
      Finset.sum_range_add _ K₀ k
    have htail_lb : ε * ∑ j ∈ Finset.range k, η (K₀ + j) ≤ ∑ j ∈ Finset.range k,
        η (K₀ + j) * (sumOfRatiosObj f g (x (K₀ + j)) - sumOfRatiosObj f g z) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj : ε ≤ sumOfRatiosObj f g (x (K₀ + j)) - sumOfRatiosObj f g z := by
        linarith [hK₀ (K₀ + j) (Nat.le_add_right K₀ j)]
      nlinarith [mul_le_mul_of_nonneg_left hj (hseq.eta_pos (K₀ + j)).le]
    have hsum_upper : S₀ + ε * ∑ j ∈ Finset.range k, η (K₀ + j) ≤
        (‖x 0 - z‖ ^ 2 + B * ∑' n, (η n) ^ 2) / (2 * (sumDenom g z / (m : ℝ))) := by
      rw [le_div_iff₀ (by positivity)]; have hB_mul := mul_le_mul_of_nonneg_left hsq_le hB_nn
      dsimp only [B] at hB_mul ⊢; rw [hsplit] at htel
      nlinarith [show 0 ≤ 2 * (sumDenom g z / (m : ℝ)) by positivity]
    dsimp only [C]; rw [le_div_iff₀ hε_pos]; linarith
  have htail_sum : Summable (fun j : ℕ ↦ η (K₀ + j)) :=
    summable_of_sum_range_le (fun j ↦ (hseq.eta_pos (K₀ + j)).le) htail_bdd
  exact hη_div ((_root_.summable_nat_add_iff K₀).mp
    (htail_sum.congr fun j ↦ congrArg η (Nat.add_comm K₀ j)))

/-- Diminishing-stepsize IFSSM $\liminf$ objective optimality: under $\sum_n \eta_n = \infty$,
$\sum_n \eta_n^2 < \infty$, and the repaired Section 4 hypotheses (requiring no range condition on
$x_0$), $F(x_n)$ satisfies both real `liminf` guards and $\liminf_{n \to \infty} F(x_n) \le F(z)$
whenever $z \in \mathrm{commonFixedPoints}(T)$ and $g_i(z) = g_j(z)$. -/
theorem liminf_sumOfRatiosObj_le_of_isIFSSMSeq {T : Fin m → H → H} {f g : Fin m → H → ℝ}
    {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H} {df dh : Fin m → ℕ → H} {N M : ℝ} {z : H}
    (hm : 0 < m) (hN : 0 < N) (hM : (m : ℝ) + N ≤ M) (hz : z ∈ commonFixedPoints T)
    (hT : ∀ i, IsFirmlyNonexpansive (T i)) (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_nonneg : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 0 ≤ f i w)
    (hg_lb : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), N ≤ g i w) (hg_hom : ∀ i j, g i z = g j z)
    (hseq : IsIFSSMSeq T f g η x xInner df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ sumOfRatiosObj f g (x n)) ∧
      Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ sumOfRatiosObj f g (x n)) ∧
      Filter.liminf (fun n ↦ sumOfRatiosObj f g (x n)) atTop ≤ sumOfRatiosObj f g z := by
  obtain ⟨hseq', hx₀'⟩ := hseq.shift_one hm fun i w hw ↦ hN.trans_le (hg_lb i w hw)
  have hx_bdd' : Bornology.IsBounded (Set.range fun n ↦ x (n + 1)) :=
    hx_bdd.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩)
  have hη_div' : ¬ Summable (fun n ↦ η (n + 1)) :=
    fun h ↦ hη_div ((_root_.summable_nat_add_iff 1).mp h)
  have hη_sq' : Summable (fun n ↦ (η (n + 1)) ^ 2) :=
    (_root_.summable_nat_add_iff (f := fun n ↦ (η n) ^ 2) 1).mpr hη_sq
  obtain ⟨hcb', hbdd', hlim'⟩ := liminf_sumOfRatiosObj_le_of_isIFSSMSeq_of_mem hm hN hM hz hT hf hg
    hf_nonneg hg_lb hg_hom hseq' hx₀' hx_bdd' hη_div' hη_sq'
  have hmap : Filter.map (fun n ↦ sumOfRatiosObj f g (x (n + 1))) atTop =
      Filter.map (fun n ↦ sumOfRatiosObj f g (x n)) atTop := by
    rw [show (fun n ↦ sumOfRatiosObj f g (x (n + 1))) =
        (fun n ↦ sumOfRatiosObj f g (x n)) ∘ (fun n ↦ n + 1) from rfl,
      ← Filter.map_map, Filter.map_add_atTop_eq_nat 1]
  rw [Filter.liminf_nat_add (fun n ↦ sumOfRatiosObj f g (x n)) 1] at hlim'
  exact ⟨by simpa only [Filter.IsCoboundedUnder, hmap] using hcb',
    by simpa only [Filter.IsBoundedUnder, hmap] using hbdd', hlim'⟩

end ObjectiveLiminf

/-! ### 3. Repaired Subsequential Convergence to `sumOfRatiosSolSet` -/

section SubsequentialConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {m : ℕ}

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma tendsto_norm_zero_of_sq {u : ℕ → H}
    (h : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0)) : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
private lemma tendsto_one_div_nat_add_one :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
private lemma exists_strictMono_comp_of_tendsto_atTop {ν : ℕ → ℕ} (n₀ : ℕ)
    (hν : Tendsto ν atTop atTop) :
    ∃ ψ : ℕ → ℕ, (∀ k, n₀ ≤ ψ k) ∧ StrictMono ψ ∧ StrictMono (ν ∘ ψ) := by
  have hex : ∀ M N : ℕ, ∃ k ≥ N, M < ν k := fun M N ↦ by
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hν (M + 1)
    exact ⟨max N K, le_max_left N K, Nat.lt_of_succ_le (hK _ (le_max_right N K))⟩
  let ψ : ℕ → ℕ := fun k ↦ Nat.rec n₀ (fun _ prev ↦ (hex (ν prev) (prev + 1)).choose) k
  have hψ_step : ∀ k, ψ k + 1 ≤ ψ (k + 1) ∧ ν (ψ k) < ν (ψ (k + 1)) := fun k ↦
    (hex (ν (ψ k)) (ψ k + 1)).choose_spec
  refine ⟨ψ, fun k ↦ ?_, strictMono_nat_of_lt_succ fun k ↦ (hψ_step k).1,
    strictMono_nat_of_lt_succ fun k ↦ (hψ_step k).2⟩
  induction k with | zero => exact le_rfl | succ _ ih => exact ih.trans (Nat.le_of_lt (hψ_step _).1)
private lemma continuousAt_sumOfRatiosObj_of_mem_commonFixedPoints {T : Fin m → H → H}
    {f g : Fin m → H → ℝ} {N : ℝ} (hm : 0 < m) (hN : 0 < N)
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hg_lb : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), N ≤ g i w) {w : H} (hw : w ∈ commonFixedPoints T) :
    ContinuousAt (sumOfRatiosObj f g) w := by
  have hw_mem : w ∈ ⋃ j, Set.range (T j) :=
    Set.mem_iUnion.mpr ⟨⟨0, hm⟩, Set.mem_iInter.mp (commonFixedPoints_subset_iInter_range T hw) _⟩
  exact continuousAt_sumOfRatiosObj (fun i ↦ (ConvexOn.continuous_of_univ (hf i)).continuousAt)
    (fun i ↦ (ConcaveOn.continuous_of_univ (hg i)).continuousAt)
    (fun i ↦ (hN.trans_le (hg_lb i w hw_mem)).ne')

omit [FiniteDimensional ℝ H] in
private lemma mem_commonFixedPoints_of_subseq_tendsto_and_inner_diff_zero {T : Fin m → H → H}
    {f g : Fin m → H → ℝ} {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H}
    {df dh : Fin m → ℕ → H} {R : ℝ}
    (hT : ∀ i, IsFirmlyNonexpansive (T i)) (hseq : IsIFSSMSeq T f g η x xInner df dh)
    (hR : ∀ i n, ‖df i n + fractionalRatio (f i) (g i) (x n) • dh i n‖ ≤ R)
    {φ : ℕ → ℕ} {w : H} (hx_lim : Tendsto (x ∘ φ) atTop (𝓝 w))
    (hη_lim : Tendsto (fun k ↦ η (φ k)) atTop (𝓝 0))
    (hdiff_lim : ∀ i : Fin m,
      Tendsto (fun k ↦ ‖xInner (φ k) i.succ - xInner (φ k) i.castSucc‖) atTop (𝓝 0)) :
    w ∈ commonFixedPoints T := by
  have hInner_lim : ∀ j : Fin (m + 1), Tendsto (fun k ↦ xInner (φ k) j) atTop (𝓝 w) := by
    intro j; induction j using Fin.induction with
    | zero => exact hx_lim.congr fun k ↦ (hseq.xInner_zero (φ k)).symm
    | succ i ih =>
      have hsum := ih.add (tendsto_zero_iff_norm_tendsto_zero.mpr (hdiff_lim i))
      rw [add_zero] at hsum; exact hsum.congr fun k ↦ add_sub_cancel _ _
  rw [mem_commonFixedPoints_iff]; intro i
  have hlip : LipschitzWith 1 (T i) :=
    (MonotoneOperator.isRhoFirmlyNonexpansive_one_iff_isFirmlyNonexpansive.mpr
      (hT i)).lipschitzWith_one zero_le_one
  refine MonotoneOperator.isDemiclosedAtZero_iff.mp hlip.isDemiclosedAtZero
    (fun k ↦ xInner (φ k) i.castSucc) w (hInner_lim i.castSucc) ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero
    (g := fun k ↦ η (φ k) * R + ‖xInner (φ k) i.succ - xInner (φ k) i.castSucc‖)
    (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using (hη_lim.mul_const R).add (hdiff_lim i))
  set v : H :=
    ifssmAux (f i) (g i) (η (φ k)) (x (φ k)) (xInner (φ k) i.castSucc) (df i (φ k)) (dh i (φ k))
  have htri : ‖T i (xInner (φ k) i.castSucc) - xInner (φ k) i.castSucc‖ ≤
      ‖T i (xInner (φ k) i.castSucc) - T i v‖ +
        ‖xInner (φ k) i.succ - xInner (φ k) i.castSucc‖ := by
    rw [show T i (xInner (φ k) i.castSucc) - xInner (φ k) i.castSucc =
        (T i (xInner (φ k) i.castSucc) - T i v) + (xInner (φ k) i.succ - xInner (φ k) i.castSucc) by
      rw [hseq.inner_step i (φ k), sub_add_sub_cancel]]
    exact norm_add_le _ _
  have hdist := hlip.dist_le_mul (xInner (φ k) i.castSucc) v
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    norm_xPrev_sub_ifssmAux (f i) (g i) (hseq.eta_pos (φ k)).le] at hdist
  linarith [mul_le_mul_of_nonneg_left (hR i (φ k)) (hseq.eta_pos (φ k)).le]

private lemma exists_commonFixedPoint_subseq_le_of_mem_commonFixedPoints {T : Fin m → H → H}
    {f g : Fin m → H → ℝ} {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H}
    {df dh : Fin m → ℕ → H} {N M : ℝ} {z : H}
    (hm : 0 < m) (hN : 0 < N) (hM : (m : ℝ) + N ≤ M) (hz : z ∈ commonFixedPoints T)
    (hT : ∀ i, IsFirmlyNonexpansive (T i)) (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hf_nonneg : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 0 ≤ f i w)
    (hg_lb : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), N ≤ g i w) (hg_hom : ∀ i j, g i z = g j z)
    (hseq : IsIFSSMSeq T f g η x xInner df dh) (hx₀ : x 0 ∈ ⋃ j, Set.range (T j))
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    ∃ w ∈ commonFixedPoints T, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 w) ∧ sumOfRatiosObj f g w ≤ sumOfRatiosObj f g z := by
  have hη_bdd := hseq.isBounded_range_eta_of_summable_sq hη_sq
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hη_sq.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun n ↦ Real.sqrt_sq (hseq.eta_pos n).le
  have hx_mem : ∀ k : ℕ, x k ∈ ⋃ j, Set.range (T j) := hseq.mem_iUnion_range hm hx₀
  have hz_mem : z ∈ ⋃ j, Set.range (T j) :=
    Set.mem_iUnion.mpr ⟨⟨0, hm⟩, Set.mem_iInter.mp (commonFixedPoints_subset_iInter_range T hz) _⟩
  have hgz_pos : 0 < sumDenom g z / (m : ℝ) :=
    div_pos (sumDenom_pos hm fun i ↦ hN.trans_le (hg_lb i z hz_mem)) (Nat.cast_pos.mpr hm)
  have hInner_bdd := (isBounded_ifssmInner hT hf hg hN
    (fun i k ↦ hg_lb i (x k) (hx_mem k)) hseq hx_bdd hη_bdd).1
  have hH_bdd := bddAbove_ifssmRatioSet hf hx_bdd hN fun i k ↦ hg_lb i (x k) (hx_mem k)
  set Rgrad : ℝ := (∑ i : Fin m, ifssmSubdiffSup (f i) x xInner i) +
    ifssmRatioSup f g x * (∑ i : Fin m, ifssmSubdiffSup (-g i) x xInner i)
  have hRgrad : ∀ i n, ‖df i n + fractionalRatio (f i) (g i) (x n) • dh i n‖ ≤ Rgrad := fun i n ↦ by
    have hdf_i : ‖df i n‖ ≤ ∑ j : Fin m, ifssmSubdiffSup (f j) x xInner j :=
      (norm_le_ifssmSubdiffSup (bddAbove_ifssmSubdiffSet (hf i) hx_bdd (hInner_bdd i.castSucc)) n
        (Or.inr (hseq.df_mem i n))).trans
        (Finset.single_le_sum (f := fun j ↦ ifssmSubdiffSup (f j) x xInner j)
          (fun j _ ↦ ifssmSubdiffSup_nonneg (f j) x xInner j) (Finset.mem_univ i))
    have hdh_i : ‖dh i n‖ ≤ ∑ j : Fin m, ifssmSubdiffSup (-g j) x xInner j :=
      (norm_le_ifssmSubdiffSup (bddAbove_ifssmSubdiffSet (hg i).neg hx_bdd (hInner_bdd i.castSucc))
        n (Or.inr (hseq.dh_mem i n))).trans
        (Finset.single_le_sum (f := fun j ↦ ifssmSubdiffSup (-g j) x xInner j)
          (fun j _ ↦ ifssmSubdiffSup_nonneg (-g j) x xInner j) (Finset.mem_univ i))
    have htri := norm_add_le (df i n) (fractionalRatio (f i) (g i) (x n) • dh i n)
    rw [norm_smul, Real.norm_eq_abs] at htri
    exact htri.trans (add_le_add hdf_i (mul_le_mul
      (abs_fractionalRatio_le_ifssmRatioSup hH_bdd i n) hdh_i (norm_nonneg _)
      (ifssmRatioSup_nonneg f g x)))
  set gz : ℝ := sumDenom g z / (m : ℝ); set a : ℕ → ℝ := fun n ↦ ‖x n - z‖ ^ 2
  set B : ℝ := 4 * M * (N + 1 / N) * ((∑ i, ifssmSubdiffSup (f i) x xInner i) ^ 2 +
    (∑ i, ifssmSubdiffSup (-g i) x xInner i) ^ 2 * ifssmRatioSup f g x ^ 2)
  set Mz : ℝ := max (sumOfRatiosObj f g z) 0
  have hstep_res : ∀ (i : Fin m) (n : ℕ), ‖xInner n i.succ - xInner n i.castSucc‖ ^ 2 ≤
      2 * ((a n - a (n + 1)) + 2 * gz * Mz * η n + B * (η n) ^ 2) := fun i n ↦ by
    have hstep := norm_sub_sq_le_of_isIFSSMSeq hm hN hM hz hT hf hg hf_nonneg hg_lb hg_hom hseq
      hx₀ hx_bdd hη_bdd n
    have hF_nn := (sumOfRatiosObj_bounds_of_isIFSSMSeq hm hN hf hf_nonneg hg_lb hseq hx₀ hx_bdd n).1
    have hsub_le : sumOfRatiosObj f g z - sumOfRatiosObj f g (x n) ≤ Mz := by
      linarith [le_max_left (sumOfRatiosObj f g z) 0]
    have hlin : 2 * gz * η n * (sumOfRatiosObj f g z - sumOfRatiosObj f g (x n)) ≤
        2 * gz * Mz * η n := by
      nlinarith [mul_le_mul_of_nonneg_left hsub_le
        (mul_nonneg (by positivity : 0 ≤ 2 * gz) (hseq.eta_pos n).le)]
    have hsingle : ‖xInner n i.succ - xInner n i.castSucc‖ ^ 2 ≤
        ∑ j : Fin m, ‖xInner n j.succ - xInner n j.castSucc‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin m ↦ ‖xInner n j.succ - xInner n j.castSucc‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    dsimp only [a, gz, B] at hstep hlin ⊢; linarith
  rcases antitoneOn_Ici_or_exists_maingeIndex a with ⟨n₀, hant⟩ | ⟨n₀, -, -, -, hν_top, hν_bounds⟩
  · have hant_shift : Antitone (fun k : ℕ ↦ a (n₀ + k)) := fun p q hpq ↦
      hant (Set.mem_Ici.mpr (Nat.le_add_right n₀ p))
        (Set.mem_Ici.mpr (Nat.le_add_right n₀ q)) (Nat.add_le_add_left hpq n₀)
    have ha_shift_lim := tendsto_atTop_ciInf hant_shift ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
    have ha_lim : Tendsto a atTop (𝓝 (⨅ k : ℕ, a (n₀ + k))) :=
      (tendsto_add_atTop_iff_nat n₀).mp (ha_shift_lim.congr fun k ↦ congrArg a (Nat.add_comm n₀ k))
    have ha_diff_zero : Tendsto (fun n ↦ a n - a (n + 1)) atTop (𝓝 0) := by
      simpa only [sub_self] using ha_lim.sub ((tendsto_add_atTop_iff_nat 1).mpr ha_lim)
    have hinner_zero : ∀ i : Fin m,
        Tendsto (fun n ↦ ‖xInner n i.succ - xInner n i.castSucc‖) atTop (𝓝 0) := fun i ↦
      tendsto_norm_zero_of_sq <| squeeze_zero (fun _ ↦ sq_nonneg _) (hstep_res i) <| by
        simpa using (((ha_diff_zero.add (hη_zero.const_mul (2 * gz * Mz))).add
          (hη_sq.tendsto_atTop_zero.const_mul B)).const_mul 2)
    obtain ⟨hcb, -, hliminf⟩ := liminf_sumOfRatiosObj_le_of_isIFSSMSeq_of_mem hm hN hM hz hT hf hg
      hf_nonneg hg_lb hg_hom hseq hx₀ hx_bdd hη_div hη_sq
    have hfreq : ∀ k K : ℕ, ∃ n ≥ K,
        sumOfRatiosObj f g (x n) < sumOfRatiosObj f g z + 1 / ((k : ℝ) + 1) := fun k K ↦
      Filter.frequently_atTop.mp (frequently_lt_of_liminf_lt hcb
        (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])) K
    let ψ : ℕ → ℕ := fun k ↦
      Nat.rec (hfreq 0 0).choose (fun k prev ↦ (hfreq (k + 1) (prev + 1)).choose) k
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      (hfreq (k + 1) (ψ k + 1)).choose_spec.1
    have hψ_le : ∀ k : ℕ, sumOfRatiosObj f g (x (ψ k)) ≤ sumOfRatiosObj f g z + 1 / (k + 1) := by
      rintro (_ | k); · exact (hfreq 0 0).choose_spec.2.le
      · exact (hfreq (k + 1) (ψ k + 1)).choose_spec.2.le
    obtain ⟨w, -, ξ, hξ_mono, hξ_lim⟩ :=
      hx_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure ⟨ψ k, rfl⟩
    let φ : ℕ → ℕ := ψ ∘ ξ; have hφ_mono : StrictMono φ := hψ_mono.comp hξ_mono
    have hw_fix : w ∈ commonFixedPoints T :=
      mem_commonFixedPoints_of_subseq_tendsto_and_inner_diff_zero hT hseq hRgrad hξ_lim
        (hη_zero.comp hφ_mono.tendsto_atTop) fun i ↦ (hinner_zero i).comp hφ_mono.tendsto_atTop
    have hF_lhs := (continuousAt_sumOfRatiosObj_of_mem_commonFixedPoints hm hN hf hg hg_lb
      hw_fix).tendsto.comp hξ_lim
    have hF_rhs : Tendsto (fun j ↦ sumOfRatiosObj f g z + 1 / ((ξ j : ℝ) + 1)) atTop
        (𝓝 (sumOfRatiosObj f g z)) := by
      simpa using (tendsto_const_nhds (x := sumOfRatiosObj f g z)).add
        (tendsto_one_div_nat_add_one.comp hξ_mono.tendsto_atTop)
    exact ⟨w, hw_fix, φ, hφ_mono, hξ_lim,
      le_of_tendsto_of_tendsto hF_lhs hF_rhs (Eventually.of_forall fun j ↦ hψ_le (ξ j))⟩
  · set ν : ℕ → ℕ := MonotoneOperator.maingeIndex a n₀
    obtain ⟨ψ, hψ_ge, -, hνψ_mono⟩ := exists_strictMono_comp_of_tendsto_atTop n₀ hν_top
    let τ : ℕ → ℕ := fun k ↦ ν (ψ k)
    have hτ_inner : ∀ i : Fin m,
        Tendsto (fun k ↦ ‖xInner (τ k) i.succ - xInner (τ k) i.castSucc‖) atTop (𝓝 0) := fun i ↦ by
      refine tendsto_norm_zero_of_sq (squeeze_zero
        (g := fun k ↦ 2 * (2 * gz * Mz * η (τ k) + B * (η (τ k)) ^ 2))
        (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) ?_)
      · have hup : a (τ k) ≤ a (τ k + 1) := (hν_bounds (ψ k) (hψ_ge k)).2.1
        linarith [hstep_res i (τ k)]
      · dsimp only [τ]; simpa using (((hη_zero.comp hνψ_mono.tendsto_atTop).const_mul
          (2 * gz * Mz)).add ((hη_sq.tendsto_atTop_zero.comp hνψ_mono.tendsto_atTop).const_mul
            B)).const_mul 2
    have hτ_obj : ∀ k : ℕ,
        sumOfRatiosObj f g (x (τ k)) ≤ sumOfRatiosObj f g z + (B / (2 * gz)) * η (τ k) := fun k ↦ by
      have hup : ‖x (τ k) - z‖ ^ 2 ≤ ‖x (τ k + 1) - z‖ ^ 2 := (hν_bounds (ψ k) (hψ_ge k)).2.1
      have hstep := norm_sub_sq_le_of_isIFSSMSeq hm hN hM hz hT hf hg hf_nonneg hg_lb hg_hom hseq
        hx₀ hx_bdd hη_bdd (τ k)
      have hpen_nn : 0 ≤ (1 / 2 : ℝ) *
          ∑ i : Fin m, ‖xInner (τ k) i.succ - xInner (τ k) i.castSucc‖ ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hηk_pos : 0 < η (τ k) := hseq.eta_pos (τ k)
      have hmul : (sumOfRatiosObj f g (x (τ k)) - sumOfRatiosObj f g z) * (2 * gz * η (τ k)) ≤
          B * (η (τ k)) ^ 2 := by dsimp only [gz, B] at hstep ⊢; linarith
      rw [← le_div_iff₀ (mul_pos (by positivity) hηk_pos)] at hmul
      have hsimp : B * (η (τ k)) ^ 2 / (2 * gz * η (τ k)) = (B / (2 * gz)) * η (τ k) := by
        field_simp [hgz_pos.ne', hηk_pos.ne']
      linarith
    obtain ⟨w, -, ξ, hξ_mono, hξ_lim⟩ :=
      hx_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure ⟨τ k, rfl⟩
    let φ : ℕ → ℕ := τ ∘ ξ; have hφ_mono : StrictMono φ := hνψ_mono.comp hξ_mono
    have hw_fix : w ∈ commonFixedPoints T :=
      mem_commonFixedPoints_of_subseq_tendsto_and_inner_diff_zero hT hseq hRgrad hξ_lim
        (hη_zero.comp hφ_mono.tendsto_atTop) fun i ↦ (hτ_inner i).comp hξ_mono.tendsto_atTop
    have hF_lhs := (continuousAt_sumOfRatiosObj_of_mem_commonFixedPoints hm hN hf hg hg_lb
      hw_fix).tendsto.comp hξ_lim
    have hF_rhs : Tendsto (fun j ↦ sumOfRatiosObj f g z + (B / (2 * gz)) * η (φ j)) atTop
        (𝓝 (sumOfRatiosObj f g z)) := by
      simpa using (tendsto_const_nhds (x := sumOfRatiosObj f g z)).add
        ((hη_zero.comp hφ_mono.tendsto_atTop).const_mul (B / (2 * gz)))
    exact ⟨w, hw_fix, φ, hφ_mono, hξ_lim,
      le_of_tendsto_of_tendsto hF_lhs hF_rhs (Eventually.of_forall fun j ↦ hτ_obj (ξ j))⟩

private lemma exists_subseq_tendsto_sumOfRatiosSolSet_of_isIFSSMSeq_of_mem {T : Fin m → H → H}
    {f g : Fin m → H → ℝ} {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H}
    {df dh : Fin m → ℕ → H} {N M : ℝ} (hfix : (commonFixedPoints T).Nonempty)
    (hm : 0 < m) (hN : 0 < N) (hM : (m : ℝ) + N ≤ M) (hT : ∀ i, IsFirmlyNonexpansive (T i))
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hf_nonneg : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 0 ≤ f i w)
    (hg_lb : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), N ≤ g i w)
    (hg_hom : ∀ z ∈ commonFixedPoints T, ∀ i j, g i z = g j z)
    (hseq : IsIFSSMSeq T f g η x xInner df dh) (hx₀ : x 0 ∈ ⋃ j, Set.range (T j))
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    ∃ xStar ∈ sumOfRatiosSolSet T f g, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  have hbdd_val : BddBelow (sumOfRatiosObj f g '' commonFixedPoints T) := by
    refine ⟨0, ?_⟩; rintro _ ⟨z, hz, rfl⟩
    have hz_mem : z ∈ ⋃ j : Fin m, Set.range (T j) :=
      Set.mem_iUnion.mpr ⟨⟨0, hm⟩, Set.mem_iInter.mp (commonFixedPoints_subset_iInter_range T hz) _⟩
    rw [sumOfRatiosObj_apply]; exact Finset.sum_nonneg fun i _ ↦ fractionalRatio_nonneg
      (hf_nonneg i z hz_mem) (hN.trans_le (hg_lb i z hz_mem)).le
  have hmin_seq : ∀ k : ℕ, ∃ z ∈ commonFixedPoints T,
      sumOfRatiosObj f g z < sumOfRatiosOptVal T f g + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hfix.image (sumOfRatiosObj f g))
      (show sInf (sumOfRatiosObj f g '' commonFixedPoints T) <
          sumOfRatiosOptVal T f g + 1 / ((k : ℝ) + 1) by
        rw [← sumOfRatiosOptVal_def]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    exact ⟨z, hz, hlt⟩
  let zSeq : ℕ → H := fun k ↦ (hmin_seq k).choose
  have hcluster : ∀ k : ℕ, ∃ w ∈ commonFixedPoints T, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 w) ∧
        sumOfRatiosObj f g w ≤ sumOfRatiosObj f g (zSeq k) := fun k ↦
    exists_commonFixedPoint_subseq_le_of_mem_commonFixedPoints hm hN hM
      (hmin_seq k).choose_spec.1 hT hf hg hf_nonneg hg_lb (hg_hom _ (hmin_seq k).choose_spec.1)
      hseq hx₀ hx_bdd hη_div hη_sq
  let wSeq : ℕ → H := fun k ↦ (hcluster k).choose
  let φSeq : ℕ → ℕ → ℕ := fun k ↦ (hcluster k).choose_spec.2.choose
  have hwSeq_fix : ∀ k, wSeq k ∈ commonFixedPoints T := fun k ↦ (hcluster k).choose_spec.1
  have hφSeq_mono : ∀ k, StrictMono (φSeq k) := fun k ↦ (hcluster k).choose_spec.2.choose_spec.1
  have hφSeq_lim : ∀ k, Tendsto (x ∘ φSeq k) atTop (𝓝 (wSeq k)) :=
    fun k ↦ (hcluster k).choose_spec.2.choose_spec.2.1
  have hwSeq_le : ∀ k, sumOfRatiosObj f g (wSeq k) ≤
      sumOfRatiosOptVal T f g + 1 / ((k : ℝ) + 1) := fun k ↦
    ((hcluster k).choose_spec.2.choose_spec.2.2).trans (hmin_seq k).choose_spec.2.le
  obtain ⟨xStar, -, ψ, hψ_mono, hxStar_lim⟩ := hx_bdd.isCompact_closure.tendsto_subseq fun k ↦
    isClosed_closure.mem_of_tendsto (hφSeq_lim k)
      (Eventually.of_forall fun p ↦ subset_closure ⟨φSeq k p, rfl⟩)
  have hcfp_closed : IsClosed (commonFixedPoints T) := by
    rw [commonFixedPoints_def]; exact isClosed_iInter fun i ↦
      ((MonotoneOperator.isRhoFirmlyNonexpansive_one_iff_isFirmlyNonexpansive.mpr
        (hT i)).lipschitzWith_one zero_le_one).isDemiclosedAtZero.isClosed_fixedPoints
  have hxStar_fix : xStar ∈ commonFixedPoints T :=
    hcfp_closed.mem_of_tendsto hxStar_lim (Eventually.of_forall fun j ↦ hwSeq_fix (ψ j))
  have hxStar_opt : sumOfRatiosObj f g xStar ≤ sumOfRatiosOptVal T f g := by
    have hrhs : Tendsto (fun j ↦ sumOfRatiosOptVal T f g + 1 / ((ψ j : ℝ) + 1)) atTop
        (𝓝 (sumOfRatiosOptVal T f g)) := by
      simpa using (tendsto_const_nhds (x := sumOfRatiosOptVal T f g)).add
        (tendsto_one_div_nat_add_one.comp hψ_mono.tendsto_atTop)
    exact le_of_tendsto_of_tendsto ((continuousAt_sumOfRatiosObj_of_mem_commonFixedPoints hm hN
      hf hg hg_lb hxStar_fix).tendsto.comp hxStar_lim) hrhs
      (Eventually.of_forall fun j ↦ hwSeq_le (ψ j))
  have hxStar_sol : xStar ∈ sumOfRatiosSolSet T f g := ⟨hxStar_fix, fun _ hu ↦
    hxStar_opt.trans (sumOfRatiosOptVal_le_of_mem_commonFixedPoints hbdd_val hu)⟩
  have hdiag : ∀ j M₀ : ℕ, ∃ n ≥ M₀, ‖x n - wSeq (ψ j)‖ < 1 / ((j : ℝ) + 1) := fun j M₀ ↦ by
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_iff_norm_sub_tendsto_zero.mp (hφSeq_lim (ψ j))).eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))))
    exact ⟨φSeq (ψ j) (max M₀ K₀), (le_max_left M₀ K₀).trans ((hφSeq_mono (ψ j)).id_le _),
      hK₀ _ (le_max_right M₀ K₀)⟩
  let φ : ℕ → ℕ := fun j ↦
    Nat.rec (hdiag 0 0).choose (fun j prev ↦ (hdiag (j + 1) (prev + 1)).choose) j
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
    (hdiag (j + 1) (φ j + 1)).choose_spec.1
  have hφ_dist : ∀ j : ℕ, ‖x (φ j) - wSeq (ψ j)‖ ≤ 1 / ((j : ℝ) + 1) := by
    rintro (_ | j); · exact (hdiag 0 0).choose_spec.2.le
    · exact (hdiag (j + 1) (φ j + 1)).choose_spec.2.le
  have hmaj_lim : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) + ‖wSeq (ψ j) - xStar‖) atTop (𝓝 0) := by
    simpa using tendsto_one_div_nat_add_one.add (tendsto_iff_norm_sub_tendsto_zero.mp hxStar_lim)
  refine ⟨xStar, hxStar_sol, φ, hφ_mono, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hmaj_lim⟩
  dsimp only [Function.comp_apply]
  have htri := norm_add_le (x (φ j) - wSeq (ψ j)) (wSeq (ψ j) - xStar)
  rw [sub_add_sub_cancel] at htri; linarith [hφ_dist j]

/-- Repaired subsequential convergence for IFSSM: under nonempty `commonFixedPoints T`, $m > 0$,
$0 < N$, $m + N \le M$, firmly nonexpansive $T_i$, globally convex $f_i \ge 0$ and concave
$g_i \ge N$ on $\bigcup_j \mathrm{im}(T_j)$, $g_i(z) = g_j(z)$ on `commonFixedPoints T`, bounded
`Set.range x`, $\sum_n \eta_n = \infty$, and $\sum_n \eta_n^2 < \infty$ (requiring no range
condition on $x_0$), $\{x_n\}$ has a subsequence converging to `sumOfRatiosSolSet T f g`. -/
theorem exists_subseq_tendsto_sumOfRatiosSolSet_of_isIFSSMSeq {T : Fin m → H → H}
    {f g : Fin m → H → ℝ} {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H}
    {df dh : Fin m → ℕ → H} {N M : ℝ} (hfix : (commonFixedPoints T).Nonempty)
    (hm : 0 < m) (hN : 0 < N) (hM : (m : ℝ) + N ≤ M) (hT : ∀ i, IsFirmlyNonexpansive (T i))
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hf_nonneg : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 0 ≤ f i w)
    (hg_lb : ∀ i, ∀ w ∈ ⋃ j, Set.range (T j), N ≤ g i w)
    (hg_hom : ∀ z ∈ commonFixedPoints T, ∀ i j, g i z = g j z)
    (hseq : IsIFSSMSeq T f g η x xInner df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    ∃ xStar ∈ sumOfRatiosSolSet T f g, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  obtain ⟨hseq', hx₀'⟩ := hseq.shift_one hm fun i w hw ↦ hN.trans_le (hg_lb i w hw)
  have hx_bdd' : Bornology.IsBounded (Set.range fun n ↦ x (n + 1)) :=
    hx_bdd.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩)
  have hη_div' : ¬ Summable (fun n ↦ η (n + 1)) :=
    fun h ↦ hη_div ((_root_.summable_nat_add_iff 1).mp h)
  have hη_sq' : Summable (fun n ↦ (η (n + 1)) ^ 2) :=
    (_root_.summable_nat_add_iff (f := fun n ↦ (η n) ^ 2) 1).mpr hη_sq
  obtain ⟨xStar, hxStar_sol, φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_sumOfRatiosSolSet_of_isIFSSMSeq_of_mem hfix hm hN hM hT hf hg hf_nonneg
      hg_lb hg_hom hseq' hx₀' hx_bdd' hη_div' hη_sq'
  exact ⟨xStar, hxStar_sol, fun k ↦ φ k + 1,
    fun _ _ hab ↦ Nat.add_lt_add_right (hφ_mono hab) 1, hφ_lim⟩

end SubsequentialConvergence

/-! ### 4. Metric-Projection Specialization and 2D Nonsmooth Multi-Operator Witness -/

section MetricProjSpecialization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {m : ℕ}

/-- Automatic iterate boundedness and positive denominator bounds for
$T_i = \mathrm{metricProj}(C_i)$ on nonempty, bounded, closed, convex $C_i \subseteq H$ ($m > 0$):
every successor iterate $x_{n+1}$ lies in $\bigcup_j C_j$ (hence `Set.range x` is bounded from any
initial point $x_0$), and concave $g_i > 0$ attain uniform $0 < N$ and $M \ge m + N$. -/
theorem isBounded_and_denom_bounds_of_isIFSSMSeq_metricProj {C : Fin m → Set H}
    {f g : Fin m → H → ℝ} {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H}
    {df dh : Fin m → ℕ → H} (hm : 0 < m) (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_closed : ∀ i, IsClosed (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hg : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hg_pos : ∀ i, ∀ w ∈ ⋃ j, C j, 0 < g i w)
    (hseq : IsIFSSMSeq (fun i ↦ metricProj (C i)) f g η x xInner df dh) :
    (∀ i : Fin m, IsFirmlyNonexpansive (metricProj (C i))) ∧
      commonFixedPoints (fun i ↦ metricProj (C i)) = (⋂ i : Fin m, C i) ∧
      (⋃ j : Fin m, Set.range (metricProj (C j))) = (⋃ j : Fin m, C j) ∧
      (∀ n : ℕ, x (n + 1) ∈ ⋃ j : Fin m, C j) ∧ Bornology.IsBounded (Set.range x) ∧
      ∃ N M : ℝ, 0 < N ∧ (m : ℝ) + N ≤ M ∧
        ∀ i : Fin m, ∀ w ∈ ⋃ j : Fin m, C j, N ≤ g i w ∧ g i w ≤ M := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hfp : commonFixedPoints (fun i ↦ metricProj (C i)) = ⋂ i : Fin m, C i := by
    rw [commonFixedPoints_def]; exact Set.iInter_congr fun i ↦
      MonotoneOperator.fixedPoints_metricProj_eq (hC_ne i) (hC_closed i) (hC_conv i)
  have hrange : (⋃ j : Fin m, Set.range (metricProj (C j))) = ⋃ j : Fin m, C j :=
    Set.iUnion_congr fun j ↦
      MonotoneOperator.range_metricProj_eq (hC_ne j) (hC_closed j) (hC_conv j)
  have hx_succ : ∀ n : ℕ, x (n + 1) ∈ ⋃ j : Fin m, C j := fun n ↦ by
    rw [← hrange]; exact hseq.mem_iUnion_range_succ hm n
  have hx_sub : Set.range x ⊆ insert (x 0) (⋃ j : Fin m, C j) := by
    rintro _ ⟨_ | n, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hx_succ n)
  have hU_bdd : Bornology.IsBounded (⋃ j : Fin m, C j) := Bornology.isBounded_iUnion.mpr hC_bdd
  have hU_compact : IsCompact (⋃ j : Fin m, C j) :=
    isCompact_iUnion fun j ↦ Metric.isCompact_of_isClosed_isBounded (hC_closed j) (hC_bdd j)
  have hU_ne : (⋃ j : Fin m, C j).Nonempty := ⟨x 1, hx_succ 0⟩
  have hmin_i : ∀ i : Fin m, ∃ w ∈ ⋃ j : Fin m, C j, IsMinOn (g i) (⋃ j : Fin m, C j) w :=
    fun i ↦ hU_compact.exists_isMinOn hU_ne (ConcaveOn.continuous_of_univ (hg i)).continuousOn
  have hmax_i : ∀ i : Fin m, ∃ w ∈ ⋃ j : Fin m, C j, IsMaxOn (g i) (⋃ j : Fin m, C j) w :=
    fun i ↦ hU_compact.exists_isMaxOn hU_ne (ConcaveOn.continuous_of_univ (hg i)).continuousOn
  let N : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦ g i (hmin_i i).choose
  let M : ℝ := max ((m : ℝ) + N)
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ g i (hmax_i i).choose)
  have hN_pos : 0 < N := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    hg_pos i (hmin_i i).choose (hmin_i i).choose_spec.1
  refine ⟨fun i ↦ MonotoneOperator.isFirmlyNonexpansive_metricProj (C i), hfp, hrange, hx_succ,
    (hU_bdd.insert (x 0)).subset hx_sub, N, M, hN_pos, le_max_left _ _, fun i w hw ↦
      ⟨(Finset.inf'_le _ (Finset.mem_univ i)).trans ((hmin_i i).choose_spec.2 hw),
        ((hmax_i i).choose_spec.2 hw).trans
          ((Finset.le_sup' (fun j : Fin m ↦ g j (hmax_i j).choose) (Finset.mem_univ i)).trans
            (le_max_right _ _))⟩⟩

/-- Subsequential convergence of IFSSM for metric projections $T_i = \mathrm{metricProj}(C_i)$ onto
nonempty, bounded, closed, convex sets $C_i \subseteq H$ ($m > 0$, $\bigcap_i C_i \ne \emptyset$),
discharging boundedness of `Set.range x` and uniform constants $N, M$ automatically from any
initial point $x_0$ with $g_i(x_0) > 0$. -/
theorem exists_subseq_tendsto_sumOfRatiosSolSet_of_metricProj {C : Fin m → Set H}
    {f g : Fin m → H → ℝ} {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H}
    {df dh : Fin m → ℕ → H} (hm : 0 < m) (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_closed : ∀ i, IsClosed (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hinter : (⋂ i, C i).Nonempty)
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hf_nonneg : ∀ i, ∀ w ∈ ⋃ j, C j, 0 ≤ f i w)
    (hg : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hg_pos : ∀ i, ∀ w ∈ ⋃ j, C j, 0 < g i w)
    (hg_hom : ∀ z ∈ ⋂ i, C i, ∀ i j, g i z = g j z)
    (hseq : IsIFSSMSeq (fun i ↦ metricProj (C i)) f g η x xInner df dh)
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    ∃ xStar ∈ sumOfRatiosSolSet (fun i ↦ metricProj (C i)) f g, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  obtain ⟨hT, hfp, hrange, -, hx_bdd, N, M, hN, hM, hg_bounds⟩ :=
    isBounded_and_denom_bounds_of_isIFSSMSeq_metricProj hm hC_ne hC_bdd hC_closed hC_conv hg hg_pos
      hseq
  exact exists_subseq_tendsto_sumOfRatiosSolSet_of_isIFSSMSeq (hfp.symm ▸ hinter) hm hN hM hT hf hg
    (fun i w hw ↦ hf_nonneg i w (hrange ▸ hw)) (fun i w hw ↦ (hg_bounds i w (hrange ▸ hw)).1)
    (fun z hz ↦ hg_hom z (hfp ▸ hz)) hseq hx_bdd hη_div hη_sq

end MetricProjSpecialization

section NonsmoothTwoOperatorWitness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private lemma e2_norm_sq_eq (u : E2) : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]; simp [sq]

/-- Genuine 2D nonsmooth multi-operator IFSSM witness on `EuclideanSpace ℝ (Fin 2)` ($m = 2$,
$C_0 \ne C_1$, $T_i = \mathrm{metricProj}(C_i)$, $f_0(v) = |v_0 - 1/2| + |v_1|$,
$f_1(v) = |v_0| + |v_1 - 1/2|$, $g_i(v) = 4 - v_0^2 - v_1^2$, $N = 1, M = 4$, $\eta_n = 1/(n+2)$,
$x_0 \in (\bigcup_i \mathrm{im}(T_i)) \setminus \mathrm{commonFixedPoints}(T)$). -/
theorem exists_nonsmooth_twoOperator_isIFSSMSeq_witness :
    ∃ (C : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (f g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (η : ℕ → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (xInner : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2))
      (df dh : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2)),
      let T : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun i ↦ metricProj (C i)
      C 0 ≠ C 1 ∧ (∀ i, (C i).Nonempty) ∧ (∀ i, Bornology.IsBounded (C i)) ∧
      (∀ i, IsClosed (C i)) ∧ (∀ i, Convex ℝ (C i)) ∧
      (commonFixedPoints T).Nonempty ∧ (∀ i, IsFirmlyNonexpansive (T i)) ∧
      (∀ v, f 0 v = |v.ofLp 0 - 1 / 2| + |v.ofLp 1|) ∧
      (∀ v, f 1 v = |v.ofLp 0| + |v.ofLp 1 - 1 / 2|) ∧ (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 0 ≤ f i w) ∧ (∀ i, ConcaveOn ℝ Set.univ (g i)) ∧
      (∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 1 ≤ g i w ∧ g i w ≤ 4) ∧
      (∀ z ∈ commonFixedPoints T, ∀ i j, g i z = g j z) ∧ (∀ n : ℕ, η n = 1 / ((n : ℝ) + 2)) ∧
      ¬ Summable η ∧ Summable (fun n ↦ (η n) ^ 2) ∧ IsIFSSMSeq T f g η x xInner df dh ∧
      x 0 ∈ (⋃ j, Set.range (T j)) ∧ x 0 ∉ commonFixedPoints T ∧
      Bornology.IsBounded (Set.range x) ∧
      Filter.liminf (fun n ↦ sumOfRatiosObj f g (x n)) atTop ≤ sumOfRatiosObj f g 0 ∧
      ∃ xStar ∈ sumOfRatiosSolSet T f g, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  let C₀ : Set E2 := {v | v.ofLp 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ v.ofLp 1 = v.ofLp 0}
  let C₁ : Set E2 := {v | v.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ v.ofLp 1 = 0}
  let C : Fin 2 → Set E2 := ![C₀, C₁]; let T : Fin 2 → E2 → E2 := fun i ↦ metricProj (C i)
  let f : Fin 2 → E2 → ℝ :=
    ![fun v ↦ |v.ofLp 0 - 1 / 2| + |v.ofLp 1|, fun v ↦ |v.ofLp 0| + |v.ofLp 1 - 1 / 2|]
  let g : Fin 2 → E2 → ℝ := fun _ v ↦ 4 - (v.ofLp 0) ^ 2 - (v.ofLp 1) ^ 2
  let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have h0_C₀ : (0 : E2) ∈ C₀ := ⟨⟨le_rfl, by norm_num⟩, rfl⟩
  have h0_C₁ : (0 : E2) ∈ C₁ := ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
  have hC_ne : ∀ i : Fin 2, (C i).Nonempty := fun i ↦ by
    fin_cases i <;> [exact ⟨0, h0_C₀⟩; exact ⟨0, h0_C₁⟩]
  have hproj : ∀ j : Fin 2, Continuous fun v : E2 ↦ v.ofLp j := fun j ↦
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  have hC_closed : ∀ i : Fin 2, IsClosed (C i) := fun i ↦ by
    fin_cases i
    · exact (isClosed_Icc.preimage (hproj 0)).inter (isClosed_eq (hproj 1) (hproj 0))
    · exact (isClosed_Icc.preimage (hproj 0)).inter (isClosed_eq (hproj 1) continuous_const)
  have hC_conv : ∀ i : Fin 2, Convex ℝ (C i) := fun i ↦ by
    fin_cases i
    · rintro u ⟨⟨hu0, hu1⟩, hueq⟩ v ⟨⟨hv0, hv1⟩, hveq⟩ a b ha hb hab
      have hb' : b = 1 - a := by linarith
      subst hb'; change (a • u + (1 - a) • v).ofLp 0 ∈ Set.Icc 0 (1 / 2) ∧
        (a • u + (1 - a) • v).ofLp 1 = (a • u + (1 - a) • v).ofLp 0
      simp only [Set.mem_Icc, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hueq, hveq]; exact ⟨⟨by nlinarith, by nlinarith⟩, trivial⟩
    · rintro u ⟨⟨hu0, hu1⟩, hueq⟩ v ⟨⟨hv0, hv1⟩, hveq⟩ a b ha hb hab
      have hb' : b = 1 - a := by linarith
      subst hb'; change (a • u + (1 - a) • v).ofLp 0 ∈ Set.Icc 0 1 ∧
        (a • u + (1 - a) • v).ofLp 1 = 0
      simp only [Set.mem_Icc, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hueq, hveq, mul_zero, add_zero]; exact ⟨⟨by nlinarith, by nlinarith⟩, trivial⟩
  have hball_of_sq : ∀ v : E2, ‖v‖ ^ 2 ≤ 1 ^ 2 → v ∈ Metric.closedBall 0 1 := fun v hsq ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg v), abs_of_nonneg zero_le_one] at habs
  have hC_bdd : ∀ i : Fin 2, Bornology.IsBounded (C i) := fun i ↦ by
    fin_cases i <;> exact (Metric.isBounded_closedBall (x := (0 : E2)) (r := 1)).subset
      fun v ⟨⟨_, _⟩, hve⟩ ↦ hball_of_sq v (by rw [e2_norm_sq_eq, hve]; nlinarith)
  have hC_neq : C 0 ≠ C 1 := by
    intro hbad; have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ C 1 := by
      simp [C, C₁, EuclideanSpace.single]
    rw [← hbad] at hmem; have h := hmem.2; simp [EuclideanSpace.single] at h
  have hinter_eq : (⋂ i : Fin 2, C i) = {0} := by
    ext v; simp only [Set.mem_iInter, Fin.forall_fin_two, C, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨_, hv0⟩, ⟨_, hv1⟩⟩ ↦ PiLp.ext fun j ↦ ?_, fun hv ↦ hv ▸ ⟨h0_C₀, h0_C₁⟩⟩
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
    · simp [hv0.symm, hv1]
    · simp [hv1]
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := by
    have hcoord : ∀ (j : Fin 2) (c : ℝ) (u v : E2) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        |(a • u + b • v).ofLp j - c| ≤ a * |u.ofLp j - c| + b * |v.ofLp j - c| := by
      intro j c u v a b ha hb hab
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlin : a * u.ofLp j + b * v.ofLp j - c = a * (u.ofLp j - c) + b * (v.ofLp j - c) := by
        calc a * u.ofLp j + b * v.ofLp j - c
            = a * u.ofLp j + b * v.ofLp j - (a + b) * c := by rw [hab, one_mul]
          _ = a * (u.ofLp j - c) + b * (v.ofLp j - c) := by ring
      have h := abs_add_le (a * (u.ofLp j - c)) (b * (v.ofLp j - c))
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h; rwa [hlin]
    intro i; refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · change |(a • u + b • v).ofLp 0 - 1 / 2| + |(a • u + b • v).ofLp 1| ≤
        a * (|u.ofLp 0 - 1 / 2| + |u.ofLp 1|) + b * (|v.ofLp 0 - 1 / 2| + |v.ofLp 1|)
      have h0 := hcoord 0 (1 / 2) u v ha hb hab; have h1 := hcoord 1 0 u v ha hb hab
      rw [sub_zero, sub_zero, sub_zero] at h1; linarith
    · change |(a • u + b • v).ofLp 0| + |(a • u + b • v).ofLp 1 - 1 / 2| ≤
        a * (|u.ofLp 0| + |u.ofLp 1 - 1 / 2|) + b * (|v.ofLp 0| + |v.ofLp 1 - 1 / 2|)
      have h0 := hcoord 0 0 u v ha hb hab; have h1 := hcoord 1 (1 / 2) u v ha hb hab
      rw [sub_zero, sub_zero, sub_zero] at h0; linarith
  have hg_conc : ∀ i : Fin 2, ConcaveOn ℝ Set.univ (g i) := fun _ ↦ by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [g, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq] at hb ⊢
    have hdiff : 4 - (a * u.ofLp 0 + (1 - a) * v.ofLp 0) ^ 2 -
        (a * u.ofLp 1 + (1 - a) * v.ofLp 1) ^ 2 - (a * (4 - (u.ofLp 0) ^ 2 - (u.ofLp 1) ^ 2) +
          (1 - a) * (4 - (v.ofLp 0) ^ 2 - (v.ofLp 1) ^ 2)) =
        a * (1 - a) * ((u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2) := by ring
    nlinarith [sq_nonneg (u.ofLp 0 - v.ofLp 0), sq_nonneg (u.ofLp 1 - v.ofLp 1), mul_nonneg ha hb]
  have hg_union : ∀ w ∈ ⋃ j : Fin 2, C j, 1 ≤ g 0 w ∧ g 0 w ≤ 4 := by
    intro w hw; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
    fin_cases j <;> (obtain ⟨⟨_, _⟩, heq⟩ := hj; simp only [g, heq]; constructor <;> nlinarith)
  have hη_pos : ∀ n : ℕ, 0 < η n := fun _ ↦ by dsimp only [η]; positivity
  have hη_div : ¬ Summable η := fun hsum ↦ Real.not_summable_one_div_natCast <|
    (_root_.summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 2).mp
      (hsum.congr fun n ↦ by simp [η])
  have hη_sq : Summable (fun n ↦ (η n) ^ 2) :=
    ((_root_.summable_nat_add_iff 2).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun n ↦ by simp [η]
  let x₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)
  have hx₀_C₁ : x₀ ∈ C 1 := by simp [C, C₁, x₀, EuclideanSpace.single]; norm_num
  have hx₀_union : x₀ ∈ ⋃ j : Fin 2, C j := Set.mem_iUnion.mpr ⟨1, hx₀_C₁⟩
  obtain ⟨x, xInner, df, dh, hx0_eq, hseq⟩ := exists_isIFSSMSeq T hf_conv hg_conc hη_pos
    (x₀ := x₀) (fun _ ↦ by linarith [(hg_union x₀ hx₀_union).1])
  obtain ⟨hT_fne, hfp, hrange, -, hx_bdd, -⟩ :=
    isBounded_and_denom_bounds_of_isIFSSMSeq_metricProj (by decide) hC_ne hC_bdd hC_closed hC_conv
      hg_conc (fun _ w hw ↦ by linarith [(hg_union w hw).1]) hseq
  have h0_cfp : (0 : E2) ∈ commonFixedPoints T := by rw [hfp, hinter_eq]; rfl
  have hx0_not_cfp : x 0 ∉ commonFixedPoints T := by
    rw [hx0_eq, hfp, hinter_eq, Set.mem_singleton_iff]; intro hbad
    have h0 := congrArg (fun v : E2 ↦ v.ofLp 0) hbad; simp [x₀, EuclideanSpace.single] at h0
  have hf_nn : ∀ i : Fin 2, ∀ w ∈ ⋃ j : Fin 2, Set.range (T j), 0 ≤ f i w := fun i w _ ↦ by
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · change 0 ≤ |w.ofLp 0 - 1 / 2| + |w.ofLp 1|; positivity
    · change 0 ≤ |w.ofLp 0| + |w.ofLp 1 - 1 / 2|; positivity
  have hg_bounds_range : ∀ i : Fin 2, ∀ w ∈ ⋃ j : Fin 2, Set.range (T j), 1 ≤ g i w ∧ g i w ≤ 4 :=
    fun _ w hw ↦ hg_union w (hrange ▸ hw)
  have hliminf := (liminf_sumOfRatiosObj_le_of_isIFSSMSeq (by decide) zero_lt_one
    (by norm_num : (2 : ℝ) + 1 ≤ 4) h0_cfp hT_fne hf_conv hg_conc hf_nn
    (fun i w hw ↦ (hg_bounds_range i w hw).1) (fun _ _ ↦ rfl) hseq
    hx_bdd hη_div hη_sq).2.2
  have hconv := exists_subseq_tendsto_sumOfRatiosSolSet_of_isIFSSMSeq ⟨0, h0_cfp⟩ (by decide)
    zero_lt_one (by norm_num : (2 : ℝ) + 1 ≤ 4) hT_fne hf_conv hg_conc hf_nn
    (fun i w hw ↦ (hg_bounds_range i w hw).1) (fun _ _ _ _ ↦ rfl) hseq
    hx_bdd hη_div hη_sq
  exact ⟨C, f, g, η, x, xInner, df, dh, hC_neq, hC_ne, hC_bdd, hC_closed, hC_conv, ⟨0, h0_cfp⟩,
    hT_fne, fun _ ↦ rfl, fun _ ↦ rfl, hf_conv, hf_nn, hg_conc, hg_bounds_range,
    fun _ _ _ _ ↦ rfl, fun _ ↦ rfl, hη_div, hη_sq, hseq, hrange.symm ▸ hx0_eq ▸ hx₀_union,
    hx0_not_cfp, hx_bdd, hliminf, hconv⟩

end NonsmoothTwoOperatorWitness

end Papers.arxiv_2509_01151
