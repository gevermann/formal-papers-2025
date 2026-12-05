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

public import Papers.arxiv_2509_01151.Algorithms

import Mathlib.Analysis.PSeries

/-!
# Incremental Subgradient Splitting: Inner-Sweep Bounds, Weighted Step, and Errata Counterexamples

Inner-sweep boundedness, supremum ratio and subgradient norm functionals, general
heterogeneous-denominator single-step inequality, and counterexamples on `EuclideanSpace ℝ (Fin 1)`
and `EuclideanSpace ℝ (Fin 2)` analyzing Section 4 of `arXiv:2509.01151` (`PN_FSSM_submitted.tex`,
lines 896–1195).

## Main declarations (`namespace Papers.«arxiv-2509.01151»`)
- **Bounds**: `ifssmRatioSup`, `ifssmRatioSup_def`, `ifssmRatioSup_nonneg`,
  `abs_fractionalRatio_le_ifssmRatioSup`, `bddAbove_ifssmRatioSet`, `ifssmSubdiffSup`,
  `ifssmSubdiffSup_def`, `ifssmSubdiffSup_nonneg`, `norm_le_ifssmSubdiffSup`,
  `bddAbove_ifssmSubdiffSet`, `IsIFSSMSeq.isBounded_range_eta_of_summable_sq`,
  `isBounded_ifssmInner`.
- **Step inequalities & counterexamples**: `norm_ifssmInner_succ_sub_sq_le`,
  `norm_ifssm_succ_sub_sq_le_weighted`, `exists_isIFSSMSeq_heterogeneous_denom_counterexample`,
  `exists_isIFSSMSeq_unscaled_sumDenom_lemma15_counterexample`,
  `exists_isIFSSMSeq_iInter_range_domain_counterexample`,
  `exists_isIFSSMSeq_not_mem_iUnion_range_init_lemma15_counterexample`.

## Source correspondence & errata (`PN_FSSM_submitted.tex`)
- `\label{P-Incremental}`, `\label{incremental-algor}`, `\label{inc-assumption}` (lines 900–977);
  `\label{incre-lm-1}`, `\label{incre-eq1}`, `\label{incre-main-thm}` (lines 989–1195).
- **Errata**: (1) summing Eq. `\label{incre-eq8}` yields $2\eta_n \sum_i g_i(z)(f_i(z)/g_i(z) -
  \theta_{i,n})$, requiring $g_i(z)$ independent of $i$; (2) when $g_i(z) = c$, the common factor is
  $c = g(z)/m$ rather than $g(z) = m c$; (3) outer iterates for $n \ge 1$ lie in
  $\bigcup_i \mathrm{im}(T_i)$ rather than $\bigcap_i \mathrm{im}(T_i)$, with inner Cauchy–Schwarz
  factor $m \le M$ absorbed via $N + 1/N \ge 2$; (4) when $x_0 \notin \bigcup_i \mathrm{im}(T_i)$,
  $f_i(x_0) < 0$ can occur and Lemma 15(i) fails strictly at $n = 0$, whereas one-step shifting
  recovers Lemma 15(ii) and Theorem 16 without $x_0 \in \bigcup_i \mathrm{im}(T_i)$.
-/

public section

namespace Papers.arxiv_2509_01151

open Filter Optimization Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Ratio and Inner-Sweep Subgradient Supremum Bounds -/

section RatioAndSubdiffSup

/-- Joint supremum $H = \sup_{i, n} |f_i(x_n)/g_i(x_n)|$ of component ratios along $x$. -/
noncomputable def ifssmRatioSup {H : Type*} {m : ℕ} (f g : Fin m → H → ℝ) (x : ℕ → H) : ℝ :=
  sSup {r : ℝ | ∃ (i : Fin m) (n : ℕ), r = |fractionalRatio (f i) (g i) (x n)|}
theorem ifssmRatioSup_def {H : Type*} {m : ℕ} (f g : Fin m → H → ℝ) (x : ℕ → H) :
    ifssmRatioSup f g x =
      sSup {r : ℝ | ∃ (i : Fin m) (n : ℕ), r = |fractionalRatio (f i) (g i) (x n)|} := by rfl

/-- Nonnegativity $0 \le \mathrm{ifssmRatioSup}(f, g, x)$. -/
theorem ifssmRatioSup_nonneg {H : Type*} {m : ℕ} (f g : Fin m → H → ℝ) (x : ℕ → H) :
    0 ≤ ifssmRatioSup f g x := by
  rw [ifssmRatioSup_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _

/-- Pointwise bound $|f_i(x_n)/g_i(x_n)| \le \mathrm{ifssmRatioSup}(f, g, x)$ under `BddAbove`. -/
theorem abs_fractionalRatio_le_ifssmRatioSup {H : Type*} {m : ℕ} {f g : Fin m → H → ℝ} {x : ℕ → H}
    (hbdd : BddAbove {r : ℝ | ∃ (i : Fin m) (n : ℕ), r = |fractionalRatio (f i) (g i) (x n)|})
    (i : Fin m) (n : ℕ) : |fractionalRatio (f i) (g i) (x n)| ≤ ifssmRatioSup f g x := by
  rw [ifssmRatioSup_def]; exact le_csSup hbdd ⟨i, n, rfl⟩

/-- Supremum subgradient norm across $\bigcup_n (\partial h(x_n) \cup \partial h(x_{n,i}))$. -/
noncomputable def ifssmSubdiffSup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (h : H → ℝ) (x : ℕ → H) (xInner : ℕ → Fin (m + 1) → H) (i : Fin m) : ℝ :=
  sSup (norm '' (⋃ n : ℕ, hilbertSubdiff h (x n) ∪ hilbertSubdiff h (xInner n i.castSucc)))
theorem ifssmSubdiffSup_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
    (h : H → ℝ) (x : ℕ → H) (xInner : ℕ → Fin (m + 1) → H) (i : Fin m) :
    ifssmSubdiffSup h x xInner i =
      sSup (norm '' (⋃ n : ℕ, hilbertSubdiff h (x n) ∪ hilbertSubdiff h (xInner n i.castSucc))) :=
  by rfl
/-- Nonnegativity $0 \le \mathrm{ifssmSubdiffSup}(h, x, x_{\mathrm{Inner}}, i)$. -/
theorem ifssmSubdiffSup_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
    (h : H → ℝ) (x : ℕ → H) (xInner : ℕ → Fin (m + 1) → H) (i : Fin m) :
    0 ≤ ifssmSubdiffSup h x xInner i := by
  rw [ifssmSubdiffSup_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨u, -, rfl⟩; exact norm_nonneg u
/-- Pointwise subgradient norm bound $\|u\| \le \mathrm{ifssmSubdiffSup}(h, x, x_{\mathrm{Inner}},
i)$ for $u \in \partial h(x_n) \cup \partial h(x_{n,i})$ under `BddAbove`. -/
theorem norm_le_ifssmSubdiffSup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
    {h : H → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H} {i : Fin m}
    (hbdd : BddAbove
      (norm '' (⋃ n : ℕ, hilbertSubdiff h (x n) ∪ hilbertSubdiff h (xInner n i.castSucc))))
    (n : ℕ) {u : H} (hu : u ∈ hilbertSubdiff h (x n) ∪ hilbertSubdiff h (xInner n i.castSucc)) :
    ‖u‖ ≤ ifssmSubdiffSup h x xInner i := by
  rw [ifssmSubdiffSup_def]; exact le_csSup hbdd ⟨u, Set.mem_iUnion.mpr ⟨n, hu⟩, rfl⟩
end RatioAndSubdiffSup

section InnerSweepBoundedness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
/-- Square-summable IFSSM step sizes have bounded range `Bornology.IsBounded (Set.range η)`. -/
theorem IsIFSSMSeq.isBounded_range_eta_of_summable_sq {T : Fin m → H → H} {f g : Fin m → H → ℝ}
    {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H} {df dh : Fin m → ℕ → H}
    (hseq : IsIFSSMSeq T f g η x xInner df dh) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    Bornology.IsBounded (Set.range η) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := Real.sqrt (∑' n, (η n) ^ 2))).subset ?_
  rintro _ ⟨n, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right,
    Real.norm_of_nonneg (hseq.eta_pos n).le, ← Real.sqrt_sq (hseq.eta_pos n).le]
  exact Real.sqrt_le_sqrt (hη_sq.le_tsum n fun k _ ↦ sq_nonneg (η k))
/-- Globally convex $f_i$, bounded `Set.range x`, and $g_i(x_n) \ge N > 0$ imply `BddAbove` for the
absolute ratio set along `x` in finite dimensions. -/
theorem bddAbove_ifssmRatioSet [FiniteDimensional ℝ H] {f g : Fin m → H → ℝ} {x : ℕ → H} {N : ℝ}
    (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (f i)) (hx_bdd : Bornology.IsBounded (Set.range x))
    (hN : 0 < N) (hg_lb : ∀ (i : Fin m) (n : ℕ), N ≤ g i (x n)) :
    BddAbove {r : ℝ | ∃ (i : Fin m) (n : ℕ), r = |fractionalRatio (f i) (g i) (x n)|} := by
  let Mf : Fin m → ℝ := fun i ↦ max (ConvexOn.exists_abs_le_of_isBounded (hf i) hx_bdd).choose 0
  refine ⟨(∑ j : Fin m, Mf j) / N, ?_⟩; rintro _ ⟨i, n, rfl⟩
  have hfi : |f i (x n)| ≤ ∑ j : Fin m, Mf j :=
    (((ConvexOn.exists_abs_le_of_isBounded (hf i) hx_bdd).choose_spec (x n) ⟨n, rfl⟩).trans
      (le_max_left _ _)).trans
      (Finset.single_le_sum (f := Mf) (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i))
  have hgi_pos : 0 < g i (x n) := hN.trans_le (hg_lb i n)
  rw [fractionalRatio_apply, abs_div, abs_of_pos hgi_pos]
  exact (div_le_div_of_nonneg_right hfi hgi_pos.le).trans
    (div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) hN (hg_lb i n))
/-- Globally convex $h$ and boundedness of `Set.range x` and `Set.range (xInner · i.castSucc)`
imply `BddAbove` for the subgradient norm image in finite dimensions. -/
theorem bddAbove_ifssmSubdiffSet [FiniteDimensional ℝ H] {h : H → ℝ} {x : ℕ → H}
    {xInner : ℕ → Fin (m + 1) → H} {i : Fin m} (hh : ConvexOn ℝ Set.univ h)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hInner_bdd : Bornology.IsBounded (Set.range fun n ↦ xInner n i.castSucc)) :
    BddAbove (norm '' (⋃ n : ℕ, hilbertSubdiff h (x n) ∪ hilbertSubdiff h (xInner n i.castSucc))) :=
  by
  obtain ⟨R, hR⟩ :=
    ConvexOn.exists_norm_le_of_mem_hilbertSubdiff_of_isBounded hh (hx_bdd.union hInner_bdd)
  refine ⟨R, ?_⟩; rintro _ ⟨u, hu, rfl⟩; rcases Set.mem_iUnion.mp hu with ⟨n, hu_x | hu_in⟩
  · exact hR (x n) (Or.inl ⟨n, rfl⟩) u hu_x
  · exact hR (xInner n i.castSucc) (Or.inr ⟨n, rfl⟩) u hu_in

/-- Firmly nonexpansive $T_i$, globally convex $f_i$, globally concave $g_i$ with $g_i(x_n) \ge N >
0$, `IsIFSSMSeq`, and bounded `Set.range x` and `Set.range η` imply bounded inner sweeps and
positive subgradient bounds $L_i, E_i > 0$ in finite dimensions. -/
theorem isBounded_ifssmInner [FiniteDimensional ℝ H] {T : Fin m → H → H} {f g : Fin m → H → ℝ}
    {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H} {df dh : Fin m → ℕ → H} {N : ℝ}
    (hT : ∀ i : Fin m, IsFirmlyNonexpansive (T i)) (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i : Fin m, ConcaveOn ℝ Set.univ (g i)) (hN : 0 < N)
    (hg_lb : ∀ (i : Fin m) (n : ℕ), N ≤ g i (x n)) (hseq : IsIFSSMSeq T f g η x xInner df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x)) (hη_bdd : Bornology.IsBounded (Set.range η)) :
    (∀ j : Fin (m + 1), Bornology.IsBounded (Set.range fun n ↦ xInner n j)) ∧
      ∃ L E : Fin m → ℝ, (∀ i, 0 < L i) ∧ (∀ i, 0 < E i) ∧
        (∀ i n, ∀ u ∈ hilbertSubdiff (f i) (x n) ∪ hilbertSubdiff (f i) (xInner n i.castSucc),
          ‖u‖ ≤ L i) ∧
        (∀ i n, ∀ w ∈ hilbertSubdiff (-g i) (x n) ∪ hilbertSubdiff (-g i) (xInner n i.castSucc),
          ‖w‖ ≤ E i) := by
  have hH_bdd := bddAbove_ifssmRatioSet hf hx_bdd hN hg_lb
  set Hsup : ℝ := ifssmRatioSup f g x; have hH_nn : 0 ≤ Hsup := ifssmRatioSup_nonneg f g x
  obtain ⟨Mη, hMη⟩ := hη_bdd.exists_norm_le
  have hMη_nn : 0 ≤ Mη := (norm_nonneg (η 0)).trans (hMη (η 0) ⟨0, rfl⟩)
  have hInner_bdd : ∀ j : Fin (m + 1), Bornology.IsBounded (Set.range fun n ↦ xInner n j) := by
    intro j; induction j using Fin.induction with
    | zero => refine hx_bdd.subset ?_; rintro _ ⟨n, rfl⟩; exact ⟨n, (hseq.xInner_zero n).symm⟩
    | succ i ih =>
      obtain ⟨Mx, hMx⟩ := ih.exists_norm_le
      obtain ⟨Rf, hRf⟩ := ConvexOn.exists_norm_le_of_mem_hilbertSubdiff_of_isBounded (hf i) ih
      obtain ⟨Rh, hRh⟩ := ConvexOn.exists_norm_le_of_mem_hilbertSubdiff_of_isBounded (hg i).neg ih
      set Rf' : ℝ := max Rf 0; set Rh' : ℝ := max Rh 0
      set Rstep : ℝ := ‖T i 0‖ + (max Mx 0 + Mη * (Rf' + Hsup * Rh'))
      have hlip : LipschitzWith 1 (T i) :=
        (MonotoneOperator.isRhoFirmlyNonexpansive_one_iff_isFirmlyNonexpansive.mpr
          (hT i)).lipschitzWith_one zero_le_one
      refine (Metric.isBounded_closedBall (x := (0 : H)) (r := Rstep)).subset fun _ ⟨n, h⟩ ↦ h ▸ ?_
      dsimp only; rw [Metric.mem_closedBall, dist_zero_right, hseq.inner_step i n]
      set v : H := ifssmAux (f i) (g i) (η n) (x n) (xInner n i.castSucc) (df i n) (dh i n)
      have hTi_le : ‖T i v‖ ≤ ‖T i 0‖ + ‖v‖ := by
        have hdist := hlip.dist_le_mul v 0
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, sub_zero] at hdist
        have htri := norm_add_le (T i 0) (T i v - T i 0); rw [add_sub_cancel] at htri; linarith
      have hdf_le : ‖df i n‖ ≤ Rf' := (hRf _ ⟨n, rfl⟩ _ (hseq.df_mem i n)).trans (le_max_left _ _)
      have hdh_le : ‖dh i n‖ ≤ Rh' := (hRh _ ⟨n, rfl⟩ _ (hseq.dh_mem i n)).trans (le_max_left _ _)
      have hd_le : ‖df i n + fractionalRatio (f i) (g i) (x n) • dh i n‖ ≤ Rf' + Hsup * Rh' := by
        have htri := norm_add_le (df i n) (fractionalRatio (f i) (g i) (x n) • dh i n)
        rw [norm_smul, Real.norm_eq_abs] at htri
        exact htri.trans (add_le_add hdf_le (mul_le_mul
          (abs_fractionalRatio_le_ifssmRatioSup hH_bdd i n) hdh_le (norm_nonneg _) hH_nn))
      have hη_le : η n ≤ Mη := by
        have := hMη (η n) ⟨n, rfl⟩; rwa [Real.norm_of_nonneg (hseq.eta_pos n).le] at this
      have hdisp : ‖v - xInner n i.castSucc‖ ≤ Mη * (Rf' + Hsup * Rh') := by
        rw [norm_sub_rev, norm_xPrev_sub_ifssmAux (f i) (g i) (hseq.eta_pos n).le]
        exact mul_le_mul hη_le hd_le (norm_nonneg _) hMη_nn
      have htri := norm_add_le (xInner n i.castSucc) (v - xInner n i.castSucc)
      rw [add_sub_cancel] at htri; dsimp only [Rstep]
      linarith [(hMx _ ⟨n, rfl⟩).trans (le_max_left Mx 0)]
  refine ⟨hInner_bdd, fun i ↦ ifssmSubdiffSup (f i) x xInner i + 1,
    fun i ↦ ifssmSubdiffSup (-g i) x xInner i + 1,
    fun i ↦ by linarith [ifssmSubdiffSup_nonneg (f i) x xInner i],
    fun i ↦ by linarith [ifssmSubdiffSup_nonneg (-g i) x xInner i],
    fun i n u hu ↦ (norm_le_ifssmSubdiffSup
      (bddAbove_ifssmSubdiffSet (hf i) hx_bdd (hInner_bdd i.castSucc)) n hu).trans
      (le_add_of_nonneg_right zero_le_one),
    fun i n w hw ↦ (norm_le_ifssmSubdiffSup
      (bddAbove_ifssmSubdiffSet (hg i).neg hx_bdd (hInner_bdd i.castSucc)) n hw).trans
      (le_add_of_nonneg_right zero_le_one)⟩

end InnerSweepBoundedness

/-! ### 2. Exact Inner-Step and General Heterogeneous-Denominator Single-Step Inequalities -/

section WeightedSingleStep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

/-- Exact inner-sweep squared-norm inequality for firmly nonexpansive $T_i$ and $z \in
\mathrm{Fix}(T_i)$. -/
theorem norm_ifssmInner_succ_sub_sq_le {T : Fin m → H → H} {f g : Fin m → H → ℝ} {η : ℕ → ℝ}
    {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H} {df dh : Fin m → ℕ → H} {z : H}
    (i : Fin m) (n : ℕ) (hTi : IsFirmlyNonexpansive (T i)) (hz : z ∈ Function.fixedPoints (T i))
    (hseq : IsIFSSMSeq T f g η x xInner df dh) :
    ‖xInner n i.succ - z‖ ^ 2 ≤
      ‖xInner n i.castSucc - z‖ ^ 2 - ‖xInner n i.succ - xInner n i.castSucc‖ ^ 2 -
        2 * η n * ⟪xInner n i.succ - z,
          df i n + fractionalRatio (f i) (g i) (x n) • dh i n⟫_ℝ := by
  set v : H := ifssmAux (f i) (g i) (η n) (x n) (xInner n i.castSucc) (df i n) (dh i n)
  set d : H := df i n + fractionalRatio (f i) (g i) (x n) • dh i n
  have hsqne := hTi.isCutter.isStronglyQuasiNonexpansive_one v z hz
  rw [one_mul, norm_sub_rev v (T i v), ← hseq.inner_step i n] at hsqne
  have hexp1 : ‖v - z‖ ^ 2 =
      ‖xInner n i.castSucc - z‖ ^ 2 - 2 * ⟪xInner n i.castSucc - z, η n • d⟫_ℝ + ‖η n • d‖ ^ 2 := by
    rw [show v - z = (xInner n i.castSucc - z) - η n • d by
      dsimp only [v, d]; rw [ifssmAux_eq_sub_smul]; abel, norm_sub_sq_real]
  have hexp2 : ‖xInner n i.succ - v‖ ^ 2 = ‖xInner n i.succ - xInner n i.castSucc‖ ^ 2 +
      2 * ⟪xInner n i.succ - xInner n i.castSucc, η n • d⟫_ℝ + ‖η n • d‖ ^ 2 := by
    rw [show xInner n i.succ - v = (xInner n i.succ - xInner n i.castSucc) + η n • d by
      dsimp only [v, d]; rw [ifssmAux_eq_sub_smul]; abel, norm_add_sq_real]
  have hinner_sum : ⟪xInner n i.castSucc - z, η n • d⟫_ℝ +
      ⟪xInner n i.succ - xInner n i.castSucc, η n • d⟫_ℝ = η n * ⟪xInner n i.succ - z, d⟫_ℝ := by
    rw [← inner_add_left, show (xInner n i.castSucc - z) +
        (xInner n i.succ - xInner n i.castSucc) = xInner n i.succ - z by abel,
      real_inner_smul_right]
  linarith

omit [InnerProductSpace ℝ H] in
private lemma norm_zero_sub_last_le_sum : ∀ {k : ℕ} (G : Fin (k + 1) → H),
    ‖G 0 - G (Fin.last k)‖ ≤ ∑ j : Fin k, ‖G j.succ - G j.castSucc‖
  | 0, _ => by simp [Fin.last]
  | k + 1, G => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.succ_castSucc, Fin.succ_last]
    have ih := norm_zero_sub_last_le_sum (fun j : Fin (k + 1) ↦ G j.castSucc)
    simp only [Fin.castSucc_zero] at ih; have htri := norm_add_le (G 0 - G (Fin.last k).castSucc)
      (G (Fin.last k).castSucc - G (Fin.last (k + 1)))
    rw [sub_add_sub_cancel, norm_sub_rev (G (Fin.last k).castSucc)] at htri; linarith
omit [InnerProductSpace ℝ H] in
private lemma norm_zero_sub_add_step_le_sum : ∀ {k : ℕ} (F : Fin (k + 1) → H) (i : Fin k),
    ‖F 0 - F i.castSucc‖ + ‖F i.succ - F i.castSucc‖ ≤ ∑ j : Fin k, ‖F j.succ - F j.castSucc‖
  | 0, _, i => Fin.elim0 i
  | k + 1, F, i => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.succ_castSucc]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h := norm_zero_sub_last_le_sum (fun q : Fin (k + 1) ↦ F q.castSucc)
      simp only [Fin.castSucc_zero] at h; linarith
    · simp only [Fin.succ_castSucc]
      have ih := norm_zero_sub_add_step_le_sum (fun q : Fin (k + 1) ↦ F q.castSucc) j
      simp only [Fin.castSucc_zero] at ih
      linarith [norm_nonneg (F (Fin.last k).succ - F (Fin.last k).castSucc)]
private lemma neg_inner_sub_le_of_mem_hilbertSubdiff [FiniteDimensional ℝ H] {h : H → ℝ}
    {xn xPrev dhxPrev : H} {C : ℝ} (xNext z : H) (hh : ConvexOn ℝ Set.univ h)
    (hdh : dhxPrev ∈ hilbertSubdiff h xPrev)
    (hC : ∀ u ∈ hilbertSubdiff h xn ∪ hilbertSubdiff h xPrev, ‖u‖ ≤ C) :
    -⟪xNext - z, dhxPrev⟫_ℝ ≤ (h z - h xn) + C * (‖xn - xPrev‖ + ‖xNext - xPrev‖) := by
  let uh : H := (ConvexOn.nonempty_hilbertSubdiff hh xn).choose
  have huh_mem : uh ∈ hilbertSubdiff h xn := (ConvexOn.nonempty_hilbertSubdiff hh xn).choose_spec
  have hcs1 : ⟪xPrev - xNext, dhxPrev⟫_ℝ ≤ C * ‖xNext - xPrev‖ := by
    have h := (real_inner_le_norm (xPrev - xNext) dhxPrev).trans
      (mul_le_mul_of_nonneg_left (hC _ (Or.inr hdh)) (norm_nonneg _))
    rwa [norm_sub_rev, mul_comm] at h
  have hcs2 : ⟪uh, xn - xPrev⟫_ℝ ≤ C * ‖xn - xPrev‖ := (real_inner_le_norm uh (xn - xPrev)).trans
    (mul_le_mul_of_nonneg_right (hC _ (Or.inl huh_mem)) (norm_nonneg _))
  have hdecomp : -⟪xNext - z, dhxPrev⟫_ℝ = ⟪dhxPrev, z - xPrev⟫_ℝ + ⟪xPrev - xNext, dhxPrev⟫_ℝ := by
    rw [real_inner_comm (z - xPrev) dhxPrev, ← inner_add_left,
      show (z - xPrev) + (xPrev - xNext) = -(xNext - z) by abel, inner_neg_left]
  have hneg_uh : ⟪uh, xPrev - xn⟫_ℝ = -⟪uh, xn - xPrev⟫_ℝ := by
    rw [show xPrev - xn = -(xn - xPrev) by abel, inner_neg_right]
  linarith [mem_hilbertSubdiff_iff.mp hdh z, mem_hilbertSubdiff_iff.mp huh_mem xPrev]
private lemma sum_fin_succ_sub_castSucc : ∀ {k : ℕ} (ϕ : Fin (k + 1) → ℝ),
    ∑ i : Fin k, (ϕ i.succ - ϕ i.castSucc) = ϕ (Fin.last k) - ϕ 0
  | 0, _ => by simp [Fin.last]
  | k + 1, ϕ => by
    rw [Fin.sum_univ_castSucc]; have ih := sum_fin_succ_sub_castSucc (fun j ↦ ϕ j.castSucc)
    simp only [Fin.castSucc_zero] at ih
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc], ih, Fin.succ_last]; ring
private lemma sq_sum_fin_le_card_mul_sum_sq {k : ℕ} (a : Fin k → ℝ) :
    (∑ i : Fin k, a i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (a i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrow : ∀ i : Fin k, ∑ j : Fin k, (a i - a j) ^ 2 =
      (k : ℝ) * (a i) ^ 2 - (2 * a i) * (∑ j : Fin k, a j) + ∑ j : Fin k, (a j) ^ 2 := fun i ↦ by
    rw [Finset.sum_congr rfl fun j _ ↦ show (a i - a j) ^ 2 =
        (a i) ^ 2 - (2 * a i) * a j + (a j) ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hexp : ∑ i : Fin k, ∑ j : Fin k, (a i - a j) ^ 2 =
      2 * ((k : ℝ) * ∑ i : Fin k, (a i) ^ 2 - (∑ i : Fin k, a i) ^ 2) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-- General heterogeneous-denominator single-step IFSSM inequality on a finite-dimensional real
inner product space under $0 < N$, $m + N \le M$, $z \in \mathrm{commonFixedPoints}(T)$, firmly
nonexpansive $T_i$, globally convex $f_i \ge 0$ at $x_n$, globally concave $g_i > 0$ at $x_n, z$,
$|f_i(x_n)/g_i(x_n)| \le H_0$, and subgradient norm bounds $L_i, E_i \ge 0$. -/
theorem norm_ifssm_succ_sub_sq_le_weighted [FiniteDimensional ℝ H] {T : Fin m → H → H}
    {f g : Fin m → H → ℝ} {η : ℕ → ℝ} {x : ℕ → H} {xInner : ℕ → Fin (m + 1) → H}
    {df dh : Fin m → ℕ → H} {L E : Fin m → ℝ} {N M H₀ : ℝ} {z : H} {n : ℕ}
    (hN : 0 < N) (hM : (m : ℝ) + N ≤ M) (hz : z ∈ commonFixedPoints T)
    (hT : ∀ i : Fin m, IsFirmlyNonexpansive (T i)) (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i : Fin m, ConcaveOn ℝ Set.univ (g i)) (hfn_nn : ∀ i : Fin m, 0 ≤ f i (x n))
    (hgn_pos : ∀ i : Fin m, 0 < g i (x n)) (hgz_pos : ∀ i : Fin m, 0 < g i z)
    (hH₀ : ∀ i : Fin m, |fractionalRatio (f i) (g i) (x n)| ≤ H₀)
    (hL_nn : ∀ i : Fin m, 0 ≤ L i) (hE_nn : ∀ i : Fin m, 0 ≤ E i)
    (hL : ∀ i, ∀ u ∈ hilbertSubdiff (f i) (x n) ∪ hilbertSubdiff (f i) (xInner n i.castSucc),
      ‖u‖ ≤ L i)
    (hE : ∀ i, ∀ w ∈ hilbertSubdiff (-g i) (x n) ∪ hilbertSubdiff (-g i) (xInner n i.castSucc),
      ‖w‖ ≤ E i) (hseq : IsIFSSMSeq T f g η x xInner df dh) :
    ‖x (n + 1) - z‖ ^ 2 ≤ ‖x n - z‖ ^ 2 + 2 * η n * ∑ i : Fin m,
        g i z * (fractionalRatio (f i) (g i) z - fractionalRatio (f i) (g i) (x n)) +
      4 * M * (N + 1 / N) * ((∑ i, L i) ^ 2 + (∑ i, E i) ^ 2 * H₀ ^ 2) * (η n) ^ 2 -
      (1 / 2) * ∑ i : Fin m, ‖xInner n i.succ - xInner n i.castSucc‖ ^ 2 := by
  set S : ℝ := ∑ j : Fin m, ‖xInner n j.succ - xInner n j.castSucc‖
  set Q : ℝ := ∑ j : Fin m, ‖xInner n j.succ - xInner n j.castSucc‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hcomp : ∀ i : Fin m, ‖xInner n i.succ - z‖ ^ 2 - ‖xInner n i.castSucc - z‖ ^ 2 ≤
      -‖xInner n i.succ - xInner n i.castSucc‖ ^ 2 +
        2 * η n * (g i z * (fractionalRatio (f i) (g i) z - fractionalRatio (f i) (g i) (x n))) +
        2 * η n * (L i + E i * H₀) * S := fun i ↦ by
    have hinner :=
      norm_ifssmInner_succ_sub_sq_le i n (hT i) (mem_commonFixedPoints_iff.mp hz i) hseq
    have hS_le : ‖x n - xInner n i.castSucc‖ + ‖xInner n i.succ - xInner n i.castSucc‖ ≤ S := by
      rw [← hseq.xInner_zero n]; exact norm_zero_sub_add_step_le_sum (xInner n) i
    have hdf_S : -⟪xInner n i.succ - z, df i n⟫_ℝ ≤ (f i z - f i (x n)) + L i * S :=
      (neg_inner_sub_le_of_mem_hilbertSubdiff (xInner n i.succ) z (hf i) (hseq.df_mem i n)
        (hL i)).trans (by linarith [mul_le_mul_of_nonneg_left hS_le (hL_nn i)])
    have hdh_est := neg_inner_sub_le_of_mem_hilbertSubdiff (xInner n i.succ) z (hg i).neg
      (hseq.dh_mem i n) (hE i); simp only [Pi.neg_apply] at hdh_est
    have hdh_S : -⟪xInner n i.succ - z, dh i n⟫_ℝ ≤ (g i (x n) - g i z) + E i * S :=
      hdh_est.trans (by linarith [mul_le_mul_of_nonneg_left hS_le (hE_nn i)])
    set θ : ℝ := fractionalRatio (f i) (g i) (x n)
    have hθ_dh : -θ * ⟪xInner n i.succ - z, dh i n⟫_ℝ ≤ θ * (g i (x n) - g i z) + E i * H₀ * S := by
      linarith [mul_le_mul_of_nonneg_left hdh_S (fractionalRatio_nonneg (hfn_nn i) (hgn_pos i).le),
        mul_le_mul_of_nonneg_right ((le_abs_self θ).trans (hH₀ i)) (mul_nonneg (hE_nn i) hS_nn)]
    have hcomb : -⟪xInner n i.succ - z, df i n + θ • dh i n⟫_ℝ ≤
        g i z * (fractionalRatio (f i) (g i) z - θ) + (L i + E i * H₀) * S := by
      rw [inner_add_right, real_inner_smul_right]
      linarith [fractionalRatio_mul_cancel (f := f i) (x := x n) (hgn_pos i).ne',
        sub_mul_fractionalRatio_eq (f := f i) θ (hgz_pos i).ne']
    linarith [mul_le_mul_of_nonneg_left hcomb (mul_nonneg zero_le_two (hseq.eta_pos n).le)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp i
  rw [sum_fin_succ_sub_castSucc (fun j : Fin (m + 1) ↦ ‖xInner n j - z‖ ^ 2),
    ← hseq.outer_step n, hseq.xInner_zero n] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul] at hsum; rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero] at hsum ⊢; linarith
  · set Lsum : ℝ := ∑ i : Fin m, L i; set Esum : ℝ := ∑ i : Fin m, E i
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hcs : S ^ 2 ≤ (m : ℝ) * Q := sq_sum_fin_le_card_mul_sum_sq _
    have hyoung : ∀ A : ℝ, 2 * η n * A * S ≤ 4 * (m : ℝ) * A ^ 2 * (η n) ^ 2 + (1 / 4) * Q :=
      fun A ↦ ((le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ))).mpr
        (by nlinarith [sq_nonneg (4 * (m : ℝ) * A * η n - S)] :
          (2 * η n * A * S) * (4 * (m : ℝ)) ≤
            16 * (m : ℝ) ^ 2 * A ^ 2 * (η n) ^ 2 + (m : ℝ) * Q)).trans_eq
        (by field_simp [hm_real_pos.ne']; ring)
    have hyL := hyoung Lsum; have hyE := hyoung (Esum * H₀); rw [mul_pow Esum H₀ 2] at hyE
    have hN_amgm : 2 ≤ N + 1 / N := sub_nonneg.mp <|
      (div_nonneg (sq_nonneg (N - 1)) hN.le).trans_eq (by field_simp [hN.ne']; ring)
    have hquad_le := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith : 4 * (m : ℝ) ≤ 4 * M * (N + 1 / N))
        (by positivity : 0 ≤ Lsum ^ 2 + Esum ^ 2 * H₀ ^ 2)) (sq_nonneg (η n))
    dsimp only [Q, Lsum, Esum, S] at hsum hyL hyE hquad_le ⊢; linarith

end WeightedSingleStep

/-! ### 3. Concrete Section 4 Errata Counterexamples -/

section ErrataCounterexamples

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private lemma e1_ext {u v : E1} (h : u.ofLp 0 = v.ofLp 0) : u = v := by
  ext i; rw [Subsingleton.elim i 0]; exact h
private lemma e1_single_ofLp (a : ℝ) : (EuclideanSpace.single (0 : Fin 1) a).ofLp 0 = a := by
  simp [EuclideanSpace.single]
private lemma e1_inner_eq (u v : E1) : ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp [mul_comm]
private lemma e1_norm_sq_eq (u : E1) : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e1_inner_eq, sq]
private lemma e1_norm_eq (u : E1) : ‖u‖ = |u.ofLp 0| := by
  have hsq : ‖u‖ ^ 2 = |u.ofLp 0| ^ 2 := by rw [e1_norm_sq_eq, sq_abs]
  have h1 := sq_le_sq.mp hsq.le; have h2 := sq_le_sq.mp hsq.ge
  rw [abs_of_nonneg (norm_nonneg u), abs_abs] at h1 h2; exact le_antisymm h1 h2
private def e1Icc (a b : ℝ) : Set E1 := {v | v.ofLp 0 ∈ Set.Icc a b}

private lemma e1Icc_props {a b : ℝ} (hab : a ≤ b) :
    (e1Icc a b).Nonempty ∧ IsClosed (e1Icc a b) ∧ Convex ℝ (e1Icc a b) ∧
      IsFirmlyNonexpansive (metricProj (e1Icc a b)) ∧
      Function.fixedPoints (metricProj (e1Icc a b)) = e1Icc a b ∧
      Set.range (metricProj (e1Icc a b)) = e1Icc a b ∧
      ∀ x : E1, metricProj (e1Icc a b) x = EuclideanSpace.single 0 (max a (min (x.ofLp 0) b)) := by
  have hne : (e1Icc a b).Nonempty := ⟨EuclideanSpace.single 0 a, by simp [e1Icc, hab]⟩
  have hclosed : IsClosed (e1Icc a b) :=
    isClosed_Icc.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
  have hconv : Convex ℝ (e1Icc a b) := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ r s hr hs hrs; have hs' : s = 1 - r := by linarith
    subst hs'; change r * x.ofLp 0 + (1 - r) * y.ofLp 0 ∈ Set.Icc a b
    exact ⟨by nlinarith, by nlinarith⟩
  have hhier := metricProj_euclidean_hierarchy hne hclosed hconv
  refine ⟨hne, hclosed, hconv, hhier.2.2.1, hhier.2.2.2.2.2.2.2.1, hhier.2.2.2.2.2.2.2.2, ?_⟩
  intro x; symm; rw [eq_metricProj_iff_forall_norm_sub_le hne hclosed hconv]
  set t : ℝ := x.ofLp 0; set p : ℝ := max a (min t b)
  refine ⟨by simpa [e1Icc] using (⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩ :
      p ∈ Set.Icc a b), fun z ⟨hza, hzb⟩ ↦ ?_⟩
  rw [e1_norm_eq, e1_norm_eq, WithLp.ofLp_sub, WithLp.ofLp_sub, Pi.sub_apply, Pi.sub_apply,
    e1_single_ofLp]
  rcases lt_or_ge t a with hta | hat
  · rw [show p = a by dsimp only [p]; rw [min_eq_left (hta.le.trans hab), max_eq_left hta.le],
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rcases le_or_gt t b with htb | hbt
    · rw [show p = t by dsimp only [p]; rw [min_eq_left htb, max_eq_right hat], sub_self, abs_zero]
      exact abs_nonneg _
    · rw [show p = b by dsimp only [p]; rw [min_eq_right hbt.le, max_eq_right hab],
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

private lemma convexOn_e1_abs_sub (c : ℝ) : ConvexOn ℝ Set.univ (fun v : E1 ↦ |v.ofLp 0 - c|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : a * x.ofLp 0 + b * y.ofLp 0 - c = a * (x.ofLp 0 - c) + b * (y.ofLp 0 - c) := by
    calc a * x.ofLp 0 + b * y.ofLp 0 - c
        = a * x.ofLp 0 + b * y.ofLp 0 - (a + b) * c := by rw [hab, one_mul]
      _ = a * (x.ofLp 0 - c) + b * (y.ofLp 0 - c) := by ring
  have h := abs_add_le (a * (x.ofLp 0 - c)) (b * (y.ofLp 0 - c))
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h; rwa [hlin]
private lemma mem_hilbertSubdiff_e1_abs_sub_neg {c : ℝ} {v : E1} (hv : v.ofLp 0 ≤ c) :
    EuclideanSpace.single 0 (-1 : ℝ) ∈ hilbertSubdiff (fun w : E1 ↦ |w.ofLp 0 - c|) v := by
  rw [mem_hilbertSubdiff_iff]; intro y
  rw [e1_inner_eq, WithLp.ofLp_sub, Pi.sub_apply, e1_single_ofLp, abs_of_nonpos (sub_nonpos.mpr hv)]
  linarith [neg_le_abs (y.ofLp 0 - c)]
private lemma mem_hilbertSubdiff_e1_abs_sub_pos {c : ℝ} {v : E1} (hv : c ≤ v.ofLp 0) :
    EuclideanSpace.single 0 (1 : ℝ) ∈ hilbertSubdiff (fun w : E1 ↦ |w.ofLp 0 - c|) v := by
  rw [mem_hilbertSubdiff_iff]; intro y
  rw [e1_inner_eq, WithLp.ofLp_sub, Pi.sub_apply, e1_single_ofLp, abs_of_nonneg (sub_nonneg.mpr hv)]
  linarith [le_abs_self (y.ofLp 0 - c)]
private lemma norm_le_one_of_mem_hilbertSubdiff_e1_abs {v u : E1}
    (hu : u ∈ hilbertSubdiff (fun w : E1 ↦ |w.ofLp 0|) v) : ‖u‖ ≤ 1 := by
  have h1 := mem_hilbertSubdiff_iff.mp hu (v + EuclideanSpace.single 0 1)
  have h2 := mem_hilbertSubdiff_iff.mp hu (v - EuclideanSpace.single 0 1)
  rw [add_sub_cancel_left, e1_inner_eq, e1_single_ofLp, mul_one, WithLp.ofLp_add, Pi.add_apply,
    e1_single_ofLp] at h1
  rw [sub_sub_cancel_left, inner_neg_right, e1_inner_eq, e1_single_ofLp, mul_one, WithLp.ofLp_sub,
    Pi.sub_apply, e1_single_ofLp] at h2
  have habs1 := abs_add_le (v.ofLp 0) 1; have habs2 := abs_sub (v.ofLp 0) 1
  rw [abs_one] at habs1 habs2; rw [e1_norm_eq, abs_le]; constructor <;> linarith
private lemma eq_zero_of_mem_hilbertSubdiff_const {c : ℝ} {v u : E1}
    (hu : u ∈ hilbertSubdiff (fun _ : E1 ↦ c) v) : u = 0 := by
  have h := mem_hilbertSubdiff_iff.mp hu (v + u); rw [add_sub_cancel_left,
    real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg ‖u‖)))
private lemma etaHarmonicScale_props {c : ℝ} (hc : 0 < c) :
    (∀ n : ℕ, 0 < c / ((n : ℝ) + 1)) ∧ ¬ Summable (fun n : ℕ ↦ c / ((n : ℝ) + 1)) ∧
      Summable (fun n : ℕ ↦ (c / ((n : ℝ) + 1)) ^ 2) := by
  refine ⟨fun _ ↦ by positivity, fun hsum ↦ Real.not_summable_one_div_natCast <|
    (_root_.summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).mp <|
      (hsum.mul_left (1 / c)).congr fun n ↦ by
        change (1 / c) * (c / ((n : ℝ) + 1)) = 1 / ((n + 1 : ℕ) : ℝ)
        push_cast; field_simp [hc.ne'],
    (((_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left
      (c ^ 2)).congr fun n ↦ by push_cast; rw [div_pow, mul_one_div]⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` with $m = 2$ and heterogeneous constant
denominators $g_0 = 1$, $g_1 = 2$ ($N = 1$, $M = 3$, $2 + N \le M$): all standing assumptions of
Section 4 hold on $C = [-1/2, 1/2]$ and `sumOfRatiosSolSet T f g = {single 0 (1/2)}` has optimal
value $5/4$, yet the IFSSM trajectory starting at $x_0 = 0 \in C$ with $\eta_n = 1 / (4 (n + 1))$
satisfies $x_n = 0$ for all $n$, refuting subsequential convergence, the $\liminf$ bound, and the
unweighted step inequality for all $K \in \mathbb{R}$. -/
theorem exists_isIFSSMSeq_heterogeneous_denom_counterexample :
    ∃ (T : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f g : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℕ → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (xInner : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1))
      (df dh : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1)) (zStar : EuclideanSpace ℝ (Fin 1)),
      (0 : ℝ) < 1 ∧ (2 : ℝ) + 1 ≤ 3 ∧ (∀ i, IsFirmlyNonexpansive (T i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ (∀ i w, 0 ≤ f i w) ∧
      (∀ i, ConcaveOn ℝ Set.univ (g i)) ∧ (∀ i w, 1 ≤ g i w ∧ g i w ≤ 3) ∧
      zStar ∈ sumOfRatiosSolSet T f g ∧ ¬ Summable η ∧ Summable (fun n ↦ (η n) ^ 2) ∧
      IsIFSSMSeq T f g η x xInner df dh ∧
      x 0 ∈ ⋂ i, Set.range (T i) ∧ Bornology.IsBounded (Set.range x) ∧ (∀ n, x n = 0) ∧
      (¬ ∃ xStar ∈ sumOfRatiosSolSet T f g, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
      sumOfRatiosObj f g zStar < Filter.liminf (fun n ↦ sumOfRatiosObj f g (x n)) atTop ∧
      (∀ K : ℝ, ∃ n : ℕ, ‖x n - zStar‖ ^ 2 +
          2 * sumDenom g zStar * η n * (sumOfRatiosObj f g zStar - sumOfRatiosObj f g (x n)) +
          K * (η n) ^ 2 -
          (1 / 2) * ∑ i : Fin 2, ‖xInner n i.succ - xInner n i.castSucc‖ ^ 2 <
        ‖x (n + 1) - zStar‖ ^ 2) := by
  let C := e1Icc (-1 / 2) (1 / 2); obtain ⟨_, _, _, hC_fne, hC_fp, hC_range, hC_proj⟩ :=
    e1Icc_props (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
  let T : Fin 2 → E1 → E1 := fun _ ↦ metricProj C
  let f : Fin 2 → E1 → ℝ := ![fun v ↦ |v.ofLp 0 - 1|, fun v ↦ |v.ofLp 0 + 1|]
  let g : Fin 2 → E1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 2]; let η : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) / (n + 1)
  obtain ⟨hη_pos, hη_div, hη_sq⟩ := etaHarmonicScale_props (by norm_num : (0 : ℝ) < 1 / 4)
  let x : ℕ → E1 := fun _ ↦ 0; let xInner : ℕ → Fin 3 → E1 := fun n ↦ ![0, .single 0 (η n), 0]
  let df : Fin 2 → ℕ → E1 := ![fun _ ↦ .single 0 (-1), fun _ ↦ .single 0 1]
  let dh : Fin 2 → ℕ → E1 := fun _ _ ↦ 0; let zStar : E1 := EuclideanSpace.single 0 (1 / 2)
  have hcfp : commonFixedPoints T = C := by
    rw [commonFixedPoints_def]; dsimp only [T, C]; rw [hC_fp, Set.iInter_const]
  have hη_le : ∀ n : ℕ, η n ≤ 1 / 4 := fun n ↦
    div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hseq : IsIFSSMSeq T f g η x xInner df dh := by
    refine ⟨hη_pos, fun i ↦ by fin_cases i <;> norm_num [g], fun _ ↦ rfl, ?_, ?_, ?_, fun _ ↦ rfl⟩
    · intro i n; fin_cases i
      · simpa [f, df, xInner] using mem_hilbertSubdiff_e1_abs_sub_neg (c := 1) (v := 0) (by simp)
      · simpa [f, df, xInner, sub_neg_eq_add] using mem_hilbertSubdiff_e1_abs_sub_pos (c := -1)
          (v := EuclideanSpace.single 0 (η n)) (by rw [e1_single_ofLp]; linarith [hη_pos n])
    · intro i n; rw [mem_hilbertSubdiff_iff]; intro y; fin_cases i <;> simp [dh, g]
    · intro i n; have h0 : η n ≤ 1 / 2 := (hη_le n).trans (by norm_num)
      have h1 : -1 / 2 ≤ η n := by linarith [hη_pos n]
      fin_cases i
      · change EuclideanSpace.single 0 (η n) = metricProj (e1Icc (-1 / 2) (1 / 2))
          (ifssmAux (f 0) (g 0) (η n) 0 0 (EuclideanSpace.single 0 (-1)) 0)
        rw [show ifssmAux (f 0) (g 0) (η n) 0 0 (EuclideanSpace.single 0 (-1)) 0 =
            EuclideanSpace.single 0 (η n) from e1_ext (by simp [ifssmAux_def]),
          hC_proj, e1_single_ofLp, min_eq_left h0, max_eq_right h1]
      · change (0 : E1) = metricProj (e1Icc (-1 / 2) (1 / 2))
          (ifssmAux (f 1) (g 1) (η n) 0 (EuclideanSpace.single 0 (η n))
            (EuclideanSpace.single 0 1) 0)
        rw [show ifssmAux (f 1) (g 1) (η n) 0 (EuclideanSpace.single 0 (η n))
            (EuclideanSpace.single 0 1) 0 = 0 from e1_ext (by simp [ifssmAux_def]), hC_proj]
        exact e1_ext (by simp; norm_num)
  have hobj_C : ∀ v ∈ C, sumOfRatiosObj f g v = 3 / 2 - v.ofLp 0 / 2 := by
    intro v ⟨hv1, hv2⟩; rw [sumOfRatiosObj_apply, Fin.sum_univ_two]
    simp only [fractionalRatio_apply, f, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
  have hzStar_C : zStar ∈ C := by
    change zStar.ofLp 0 ∈ Set.Icc (-1 / 2) (1 / 2); rw [e1_single_ofLp]; constructor <;> norm_num
  have h0_C : (0 : E1) ∈ C := by change (0 : E1).ofLp 0 ∈ Set.Icc (-1 / 2) (1 / 2); simp; norm_num
  have hzStar_sol : zStar ∈ sumOfRatiosSolSet T f g := by
    refine ⟨by rwa [hcfp], fun v hv ↦ ?_⟩; rw [hcfp] at hv
    change sumOfRatiosObj f g zStar ≤ sumOfRatiosObj f g v
    rw [hobj_C zStar hzStar_C, hobj_C v hv, e1_single_ofLp]; linarith [hv.2]
  have hF0 : sumOfRatiosObj f g 0 = 3 / 2 := by rw [hobj_C 0 h0_C]; simp
  have hFz : sumOfRatiosObj f g zStar = 5 / 4 := by
    rw [hobj_C zStar hzStar_C, e1_single_ofLp]; norm_num
  refine ⟨T, f, g, η, x, xInner, df, dh, zStar, zero_lt_one, by norm_num, fun _ ↦ hC_fne,
    ?_, fun i _ ↦ by fin_cases i <;> exact abs_nonneg _,
    fun i ↦ by fin_cases i <;> exact concaveOn_const _ convex_univ,
    fun i _ ↦ by fin_cases i <;> norm_num [g], hzStar_sol, hη_div, hη_sq, hseq,
    by rw [Set.mem_iInter]; intro _; dsimp only [T, C, x]; rwa [hC_range],
    (Metric.isBounded_closedBall (x := 0) (r := 0)).subset (by rintro _ ⟨_, rfl⟩; simp [x]),
    fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact convexOn_e1_abs_sub 1
    · simpa [f, sub_neg_eq_add] using convexOn_e1_abs_sub (-1)
  · rintro ⟨xStar, hxStar_sol, φ, -, hφ_lim⟩
    have hxStar_eq : xStar = 0 := tendsto_nhds_unique hφ_lim tendsto_const_nhds
    have hle : sumOfRatiosObj f g xStar ≤ sumOfRatiosObj f g zStar := hxStar_sol.2 (by rwa [hcfp])
    rw [hxStar_eq, hF0, hFz] at hle; norm_num at hle
  · rw [show (fun n : ℕ ↦ sumOfRatiosObj f g (x n)) = fun _ ↦ (3 / 2 : ℝ) from funext fun _ ↦ hF0,
      Filter.liminf_const, hFz]; norm_num
  · intro K; let n : ℕ := Nat.ceil (max K 0); refine ⟨n, ?_⟩
    have hK_le : K ≤ (n : ℝ) := (le_max_left K 0).trans (Nat.le_ceil _)
    have hηn_pos : 0 < η n := hη_pos n
    have hKη : K * η n ≤ 1 / 4 := by
      dsimp only [η]; rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hg_sum : sumDenom g zStar = 3 := by rw [sumDenom_apply, Fin.sum_univ_two]; norm_num [g]
    have hpen_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin 2, ‖xInner n i.succ - xInner n i.castSucc‖ ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    simp only [x, hg_sum, hFz, hF0]; nlinarith [mul_le_mul_of_nonneg_right hKη hηn_pos.le]

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` with $m = 2$ and homogeneous unit denominators
$g_0 = g_1 = 1$ ($N = 1$, $M = 3$, $2 + N \le M$): all repaired assumptions hold on $C = [1/4, 1]$
with subgradient bounds $L_i = E_i = 1 > 0$, yet replacing $2 (g(z)/m) = 2$ by $2 g(z) = 4$
falsifies the single-step inequality at $n = 0$ for $z = \mathrm{single}\, 0\, (1/4)$. -/
theorem exists_isIFSSMSeq_unscaled_sumDenom_lemma15_counterexample :
    ∃ (T : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f g : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℕ → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (xInner : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1))
      (df dh : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1)) (L E : Fin 2 → ℝ)
      (z : EuclideanSpace ℝ (Fin 1)),
      (0 : ℝ) < 1 ∧ (2 : ℝ) + 1 ≤ 3 ∧ (∀ i, IsFirmlyNonexpansive (T i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ (∀ i w, 0 ≤ f i w) ∧
      (∀ i, ConcaveOn ℝ Set.univ (g i)) ∧ (∀ i w, 1 ≤ g i w ∧ g i w ≤ 3) ∧
      (∀ i j w, g i w = g j w) ∧ z ∈ sumOfRatiosSolSet T f g ∧
      ¬ Summable η ∧ Summable (fun n ↦ (η n) ^ 2) ∧ IsIFSSMSeq T f g η x xInner df dh ∧
      x 0 ∈ ⋂ i, Set.range (T i) ∧ Bornology.IsBounded (Set.range x) ∧
      (∀ i, 0 < L i) ∧ (∀ i, 0 < E i) ∧
      (∀ i n, ∀ u ∈ hilbertSubdiff (f i) (x n) ∪ hilbertSubdiff (f i) (xInner n i.castSucc),
        ‖u‖ ≤ L i) ∧
      (∀ i n, ∀ w ∈ hilbertSubdiff (-g i) (x n) ∪ hilbertSubdiff (-g i) (xInner n i.castSucc),
        ‖w‖ ≤ E i) ∧
      ‖x 0 - z‖ ^ 2 +
          2 * sumDenom g z * η 0 * (sumOfRatiosObj f g z - sumOfRatiosObj f g (x 0)) +
          4 * 3 * (1 + 1 / (1 : ℝ)) *
            ((∑ i, L i) ^ 2 + (∑ i, E i) ^ 2 * ifssmRatioSup f g x ^ 2) * (η 0) ^ 2 -
          (1 / 2) * ∑ i : Fin 2, ‖xInner 0 i.succ - xInner 0 i.castSucc‖ ^ 2 <
        ‖x 1 - z‖ ^ 2 := by
  let C := e1Icc (1 / 4) 1
  obtain ⟨_, _, _, hC_fne, hC_fp, hC_range, hC_proj⟩ := e1Icc_props (by norm_num : (1 / 4 : ℝ) ≤ 1)
  let T : Fin 2 → E1 → E1 := fun _ ↦ metricProj C
  let f : Fin 2 → E1 → ℝ := fun _ v ↦ |v.ofLp 0|; let g : Fin 2 → E1 → ℝ := fun _ _ ↦ 1
  let η : ℕ → ℝ := fun n ↦ (1 / 1000 : ℝ) / ((n : ℝ) + 1)
  obtain ⟨hη_pos, hη_div, hη_sq⟩ := etaHarmonicScale_props (by norm_num : (0 : ℝ) < 1 / 1000)
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := fun _ ↦ by
    simpa [f] using convexOn_e1_abs_sub 0
  have hg_conc : ∀ i : Fin 2, ConcaveOn ℝ Set.univ (g i) := fun _ ↦ concaveOn_const 1 convex_univ
  let x₀ : E1 := EuclideanSpace.single 0 1; let z : E1 := EuclideanSpace.single 0 (1 / 4)
  obtain ⟨x, xInner, df, dh, hx0_eq, hseq⟩ :=
    exists_isIFSSMSeq T hf_conv hg_conc hη_pos (x₀ := x₀) (fun _ ↦ zero_lt_one)
  have hcfp : commonFixedPoints T = C := by
    rw [commonFixedPoints_def]; dsimp only [T, C]; rw [hC_fp, Set.iInter_const]
  have hx0_C : x 0 ∈ C := by
    rw [hx0_eq]; change x₀.ofLp 0 ∈ Set.Icc (1 / 4) 1; rw [e1_single_ofLp]; constructor <;> norm_num
  have hx_C : ∀ n : ℕ, x n ∈ C := fun n ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hseq.mem_iUnion_range (by decide)
      (Set.mem_iUnion.mpr ⟨0, by dsimp only [T, C]; rwa [hC_range]⟩) n)
    dsimp only [T, C] at hi; rwa [hC_range] at hi
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun _ ⟨n, h⟩ ↦ h ▸ ?_
    obtain ⟨h1, h2⟩ := hx_C n
    rw [Metric.mem_closedBall, dist_zero_right, e1_norm_eq, abs_of_nonneg (by linarith)]; exact h2
  have hH_le : ifssmRatioSup f g x ≤ 1 := by
    rw [ifssmRatioSup_def]; refine csSup_le ⟨|fractionalRatio (f 0) (g 0) (x 0)|, 0, 0, rfl⟩ ?_
    rintro _ ⟨_, n, rfl⟩; obtain ⟨h1, h2⟩ := hx_C n
    simp only [fractionalRatio_apply, f, g, div_one, abs_abs]
    rw [abs_of_nonneg (by linarith)]; exact h2
  have hdf0_val : ∀ {v u : E1}, 0 < v.ofLp 0 →
      u ∈ hilbertSubdiff (fun w : E1 ↦ |w.ofLp 0|) v → u = EuclideanSpace.single 0 1 :=
    fun {v u} hv hu ↦ by
    let δ : ℝ := v.ofLp 0 / 2
    have h1 := mem_hilbertSubdiff_iff.mp hu (v + EuclideanSpace.single 0 δ)
    have h2 := mem_hilbertSubdiff_iff.mp hu (v - EuclideanSpace.single 0 δ)
    rw [add_sub_cancel_left, e1_inner_eq, e1_single_ofLp, WithLp.ofLp_add, Pi.add_apply,
      e1_single_ofLp, abs_of_pos hv, abs_of_pos (by dsimp only [δ]; linarith)] at h1
    rw [sub_sub_cancel_left, inner_neg_right, e1_inner_eq, e1_single_ofLp, WithLp.ofLp_sub,
      Pi.sub_apply, e1_single_ofLp, abs_of_pos hv, abs_of_pos (by dsimp only [δ]; linarith)] at h2
    exact e1_ext (by rw [e1_single_ofLp]; dsimp only [δ] at h1 h2; nlinarith)
  have hneg_g : ∀ i : Fin 2, -g i = fun _ : E1 ↦ (-1 : ℝ) := fun _ ↦ rfl
  have hxIn00 : xInner 0 0 = EuclideanSpace.single 0 1 := by rw [hseq.xInner_zero 0, hx0_eq]
  have hdf00 : df 0 0 = EuclideanSpace.single 0 1 :=
    hdf0_val (by rw [Fin.castSucc_zero, hxIn00, e1_single_ofLp]; norm_num) (hseq.df_mem 0 0)
  have hdh00 : dh 0 0 = 0 := eq_zero_of_mem_hilbertSubdiff_const (hneg_g 0 ▸ hseq.dh_mem 0 0)
  have hxIn01 : xInner 0 1 = EuclideanSpace.single 0 (999 / 1000) := by
    have h := hseq.inner_step 0 0; rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, hxIn00, hdf00,
      hdh00] at h; rw [h]; dsimp only [T, C, η]; rw [hC_proj]
    exact e1_ext (by simp [ifssmAux_def]; norm_num)
  have hdf10 : df 1 0 = EuclideanSpace.single 0 1 :=
    hdf0_val (by rw [Fin.castSucc_one, hxIn01, e1_single_ofLp]; norm_num) (hseq.df_mem 1 0)
  have hdh10 : dh 1 0 = 0 := eq_zero_of_mem_hilbertSubdiff_const (hneg_g 1 ▸ hseq.dh_mem 1 0)
  have hx1 : x 1 = EuclideanSpace.single 0 (998 / 1000) := by
    have h := hseq.inner_step 1 0; rw [Fin.succ_one_eq_two, Fin.castSucc_one, hxIn01, hdf10,
      hdh10] at h; rw [hseq.outer_step 0]; change xInner 0 2 = _; rw [h]
    dsimp only [T, C, η]; rw [hC_proj]; exact e1_ext (by simp [ifssmAux_def]; norm_num)
  have hz_sol : z ∈ sumOfRatiosSolSet T f g := by
    refine ⟨by rw [hcfp]; change z.ofLp 0 ∈ Set.Icc (1 / 4) 1; rw [e1_single_ofLp]; norm_num,
      fun w hw ↦ ?_⟩; rw [hcfp] at hw; change sumOfRatiosObj f g z ≤ sumOfRatiosObj f g w
    rw [sumOfRatiosObj_apply, sumOfRatiosObj_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [fractionalRatio_apply, f, g, div_one, z, e1_single_ofLp]
    rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith [hw.1])]; linarith [hw.1]
  refine ⟨T, f, g, η, x, xInner, df, dh, fun _ ↦ 1, fun _ ↦ 1, z, zero_lt_one, by norm_num,
    fun _ ↦ hC_fne, hf_conv, fun _ _ ↦ abs_nonneg _, hg_conc, fun _ _ ↦ ⟨le_rfl, by norm_num⟩,
    fun _ _ _ ↦ rfl, hz_sol, hη_div, hη_sq, hseq,
    by rw [Set.mem_iInter]; intro _; dsimp only [T, C]; rwa [hC_range], hx_bdd,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ _ _ hu ↦ by rcases hu with hu | hu <;> exact norm_le_one_of_mem_hilbertSubdiff_e1_abs hu,
    fun i _ _ hw ↦ by rw [hneg_g i] at hw; rcases hw with hw | hw <;>
      (rw [eq_zero_of_mem_hilbertSubdiff_const hw, norm_zero]; exact zero_le_one), ?_⟩
  have hH_sq : ifssmRatioSup f g x ^ 2 ≤ 1 := by nlinarith [ifssmRatioSup_nonneg f g x]
  have hFz : sumOfRatiosObj f g z = 1 / 2 := by
    rw [sumOfRatiosObj_apply, Fin.sum_univ_two]; simp [fractionalRatio_apply, f, g, z]; norm_num
  have hFx0 : sumOfRatiosObj f g (x 0) = 2 := by
    rw [hx0_eq, sumOfRatiosObj_apply, Fin.sum_univ_two]; simp [fractionalRatio_apply, f, g, x₀]
    norm_num
  have hg_sum : sumDenom g z = 2 := by rw [sumDenom_apply, Fin.sum_univ_two]; norm_num [g]
  have hd0 : ‖x 0 - z‖ ^ 2 = (3 / 4) ^ 2 := by
    rw [hx0_eq, e1_norm_sq_eq, WithLp.ofLp_sub, Pi.sub_apply, e1_single_ofLp, e1_single_ofLp]
    norm_num
  have hd1 : ‖x 1 - z‖ ^ 2 = (748 / 1000) ^ 2 := by
    rw [hx1, e1_norm_sq_eq, WithLp.ofLp_sub, Pi.sub_apply, e1_single_ofLp, e1_single_ofLp]; norm_num
  have hpen_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin 2, ‖xInner 0 i.succ - xInner 0 i.castSucc‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Fin.sum_univ_two, hd0, hd1, hg_sum, show η 0 = 1 / 1000 by simp [η], hFz, hFx0]; nlinarith

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` with $m = 2$, $C_0 = [0, 1]$, $C_1 = [-2, 1]$,
and homogeneous denominators $g_0(v) = g_1(v) = 2 v_0 + 1$ ($N = 1$, $M = 3$, $2 + N \le M$):
$f_i \ge 0$ and $1 \le g_i \le 3$ hold on $\bigcap_j \mathrm{im}(T_j) = [0, 1]$ and
$x_0 = 0 \in \bigcap_j \mathrm{im}(T_j)$, yet at $n = 1$ the IFSSM iterate with
$\eta_n = 1 / (n + 1)$ steps to $x_1 = \mathrm{single}\, 0\, (-1) \notin \bigcap_j \mathrm{im}(T_j)$
where $f_i(x_1) = -1 < 0$ and $g_i(x_1) = -1 < 0$. -/
theorem exists_isIFSSMSeq_iInter_range_domain_counterexample :
    ∃ (T : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f g : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℕ → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (xInner : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1))
      (df dh : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1)),
      (0 : ℝ) < 1 ∧ (2 : ℝ) + 1 ≤ 3 ∧
      (∀ i, IsFirmlyNonexpansive (T i)) ∧ (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i, ∀ w ∈ ⋂ j, Set.range (T j), 0 ≤ f i w) ∧ (∀ i, ConcaveOn ℝ Set.univ (g i)) ∧
      (∀ i, ∀ w ∈ ⋂ j, Set.range (T j), 1 ≤ g i w ∧ g i w ≤ 3) ∧
      (∀ i j w, g i w = g j w) ∧ (sumOfRatiosSolSet T f g).Nonempty ∧
      ¬ Summable η ∧ Summable (fun n ↦ (η n) ^ 2) ∧ IsIFSSMSeq T f g η x xInner df dh ∧
      x 0 ∈ ⋂ j, Set.range (T j) ∧ Bornology.IsBounded (Set.range x) ∧
      x 1 ∉ ⋂ j, Set.range (T j) ∧ (∀ i, f i (x 1) < 0) ∧ (∀ i, g i (x 1) < 0) := by
  let C₀ := e1Icc 0 1; let C₁ := e1Icc (-2) 1
  obtain ⟨_, _, _, hC₀_fne, hC₀_fp, hC₀_range, hC₀_proj⟩ := e1Icc_props (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨_, _, _, hC₁_fne, hC₁_fp, hC₁_range, hC₁_proj⟩ := e1Icc_props (by norm_num : (-2 : ℝ) ≤ 1)
  let T : Fin 2 → E1 → E1 := ![metricProj C₀, metricProj C₁]
  let f : Fin 2 → E1 → ℝ := fun _ v ↦ v.ofLp 0; let g : Fin 2 → E1 → ℝ := fun _ v ↦ 2 * v.ofLp 0 + 1
  let η : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  obtain ⟨hη_pos, hη_div, hη_sq⟩ := etaHarmonicScale_props zero_lt_one
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := fun _ ↦
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [f]⟩
  have hg_conc : ∀ i : Fin 2, ConcaveOn ℝ Set.univ (g i) := fun _ ↦ ⟨convex_univ,
    fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [g, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith⟩
  obtain ⟨x, xInner, df, dh, hx0_eq, hseq⟩ :=
    exists_isIFSSMSeq T hf_conv hg_conc hη_pos (x₀ := 0) (fun _ ↦ by simp [g])
  have hinter_range : (⋂ j : Fin 2, Set.range (T j)) = C₀ := by
    ext v; rw [Set.mem_iInter, Fin.forall_fin_two]
    dsimp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, C₀, C₁]; rw [hC₀_range, hC₁_range]
    exact ⟨fun h ↦ h.1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ⟨by linarith, h2⟩⟩⟩
  have hcfp : commonFixedPoints T = C₀ := by
    ext v; rw [mem_commonFixedPoints_iff, Fin.forall_fin_two]
    dsimp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, C₀, C₁]; rw [hC₀_fp, hC₁_fp]
    exact ⟨fun h ↦ h.1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ⟨by linarith, h2⟩⟩⟩
  have hdf_eq : ∀ (i : Fin 2) (n : ℕ), df i n = EuclideanSpace.single 0 1 := fun i n ↦ by
    set w := xInner n i.castSucc
    have h1 := mem_hilbertSubdiff_iff.mp (hseq.df_mem i n) (w + EuclideanSpace.single 0 1)
    have h2 := mem_hilbertSubdiff_iff.mp (hseq.df_mem i n) (w - EuclideanSpace.single 0 1)
    rw [add_sub_cancel_left, e1_inner_eq, e1_single_ofLp, mul_one] at h1
    rw [sub_sub_cancel_left, inner_neg_right, e1_inner_eq, e1_single_ofLp, mul_one] at h2
    simp only [f, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply,
      e1_single_ofLp] at h1 h2; exact e1_ext (by rw [e1_single_ofLp]; linarith)
  have hx1_eq : x 1 = EuclideanSpace.single 0 (-1) := by
    have hθ0 : ∀ i : Fin 2, fractionalRatio (f i) (g i) (x 0) = 0 := fun i ↦ by
      rw [hx0_eq, fractionalRatio_apply]; simp [f, g]
    have hxIn00 : xInner 0 0 = 0 := by rw [hseq.xInner_zero 0, hx0_eq]
    have hxIn01 : xInner 0 1 = 0 := by
      have h := hseq.inner_step 0 0; rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, hxIn00,
        hdf_eq 0 0] at h; rw [h]; dsimp only [T, Matrix.cons_val_zero, C₀]
      rw [hC₀_proj, ifssmAux_def, hθ0 0]; exact e1_ext (by simp)
    have hxIn02 : xInner 0 2 = EuclideanSpace.single 0 (-1) := by
      have h := hseq.inner_step 1 0; rw [Fin.succ_one_eq_two, Fin.castSucc_one, hxIn01,
        hdf_eq 1 0] at h; rw [h]; dsimp only [T, Matrix.cons_val_one, Matrix.cons_val_zero, C₁]
      rw [hC₁_proj, ifssmAux_def, hθ0 1]; exact e1_ext (by simp)
    rw [hseq.outer_step 0]; exact hxIn02
  have h0_sol : (0 : E1) ∈ sumOfRatiosSolSet T f g := by
    refine ⟨by rw [hcfp]; change (0 : E1).ofLp 0 ∈ Set.Icc 0 1; simp, fun w hw ↦ ?_⟩
    rw [hcfp] at hw; change sumOfRatiosObj f g 0 ≤ sumOfRatiosObj f g w
    rw [sumOfRatiosObj_apply, sumOfRatiosObj_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [fractionalRatio_apply, f, g, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, zero_add,
      zero_div, add_zero]
    exact add_nonneg (div_nonneg hw.1 (by linarith [hw.1])) (div_nonneg hw.1 (by linarith [hw.1]))
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 2)).subset fun _ ⟨n, h⟩ ↦ h ▸ ?_
    rw [Metric.mem_closedBall, dist_zero_right, e1_norm_eq]; cases n with
    | zero => rw [hx0_eq]; simp
    | succ k =>
      have hmem : x (k + 1) ∈ Set.range (T 1) := hseq.mem_range_succ (by decide) k
      dsimp only [T, Matrix.cons_val_one, Matrix.cons_val_zero, C₁] at hmem
      rw [hC₁_range] at hmem; rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
  refine ⟨T, f, g, η, x, xInner, df, dh, zero_lt_one, by norm_num,
    fun i ↦ by fin_cases i <;> [exact hC₀_fne; exact hC₁_fne],
    hf_conv, fun _ _ hw ↦ by rw [hinter_range] at hw; exact hw.1, hg_conc,
    fun _ _ hw ↦ by rw [hinter_range] at hw; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩,
    fun _ _ _ ↦ rfl, ⟨0, h0_sol⟩, hη_div, hη_sq, hseq,
    by rw [hinter_range, hx0_eq]; change (0 : E1).ofLp 0 ∈ Set.Icc 0 1; simp,
    hx_bdd, by rw [hinter_range, hx1_eq]; change ¬ (-1 : ℝ) ∈ Set.Icc 0 1; simp,
    fun _ ↦ by rw [hx1_eq]; simp [f], fun _ ↦ by rw [hx1_eq]; simp [g]⟩

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private lemma e2_ext {u v : E2} (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext i; fin_cases i <;> assumption
private lemma e2_inner_eq (u v : E2) : ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
private lemma e2_norm_sq_eq (u : E2) : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e2_inner_eq, sq, sq]
private lemma e2_abs_ofLp_le_norm (u : E2) (i : Fin 2) : |u.ofLp i| ≤ ‖u‖ := by
  have hsq : |u.ofLp i| ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [sq_abs, e2_norm_sq_eq]
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl <;>
      nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
  have h := sq_le_sq.mp hsq; rwa [abs_abs, abs_of_nonneg (norm_nonneg u)] at h

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` with $m = 1$, $N = 1$, $M = 2$ ($1 + N \le M$),
$C = \{v \mid v_0 = 0 \land v_1 \ge 0\}$, $T_0 = \mathrm{metricProj}(C)$, $f_0(v) = v_0$, and
$g_0(v) = \min(1, 1 + 2 v_0 + v_1)$: all standing and repaired hypotheses hold on
$\bigcup_j \mathrm{im}(T_j) = C$ ($f_0 = 0 \ge 0$ and $g_0 = 1 \in [N, M]$ on $C$, bounded
`Set.range x`, $\sum_n \eta_n = \infty$, $\sum_n \eta_n^2 < \infty$), yet starting at
$x_0 = (-1/2, 3/4) \notin \bigcup_j \mathrm{im}(T_j)$ with $g_0(x_0) = 3/4 > 0$ violates Lemma
15(i) strictly at $n = 0$. -/
theorem exists_isIFSSMSeq_not_mem_iUnion_range_init_lemma15_counterexample :
    ∃ (T : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ) (η : ℕ → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (xInner : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (df dh : Fin 1 → ℕ → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) (N M : ℝ),
      0 < N ∧ (1 : ℝ) + N ≤ M ∧ (∀ i, IsFirmlyNonexpansive (T i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ (∀ i, ∀ w ∈ ⋃ j, Set.range (T j), 0 ≤ f i w) ∧
      (∀ i, ConcaveOn ℝ Set.univ (g i)) ∧
      (∀ i, ∀ w ∈ ⋃ j, Set.range (T j), N ≤ g i w ∧ g i w ≤ M) ∧
      (∀ w ∈ commonFixedPoints T, ∀ i j, g i w = g j w) ∧
      z ∈ commonFixedPoints T ∧ z ∈ sumOfRatiosSolSet T f g ∧
      ¬ Summable η ∧ Summable (fun n ↦ (η n) ^ 2) ∧
      IsIFSSMSeq T f g η x xInner df dh ∧ Bornology.IsBounded (Set.range x) ∧
      Bornology.IsBounded (Set.range η) ∧ x 0 ∉ ⋃ j, Set.range (T j) ∧
      ‖x 0 - z‖ ^ 2 +
          2 * (sumDenom g z / (1 : ℝ)) * η 0 * (sumOfRatiosObj f g z - sumOfRatiosObj f g (x 0)) +
          4 * M * (N + 1 / N) * ((∑ i, ifssmSubdiffSup (f i) x xInner i) ^ 2 +
            (∑ i, ifssmSubdiffSup (-g i) x xInner i) ^ 2 * ifssmRatioSup f g x ^ 2) * (η 0) ^ 2 -
          (1 / 2) * ∑ i : Fin 1, ‖xInner 0 i.succ - xInner 0 i.castSucc‖ ^ 2 <
        ‖x 1 - z‖ ^ 2 := by
  let C : Set E2 := {v | v.ofLp 0 = 0 ∧ 0 ≤ v.ofLp 1}
  have hne : C.Nonempty := ⟨0, by simp [C]⟩
  have hclosed : IsClosed C :=
    (isClosed_eq ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)) continuous_const).inter
      (isClosed_Ici.preimage ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)))
  have hconv : Convex ℝ C := fun u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ a b ha hb _ ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hu0, hv0] <;> [ring; positivity]
  have hC_proj : ∀ u : E2, metricProj C u = EuclideanSpace.single 1 (max 0 (u.ofLp 1)) := fun u ↦ by
    symm; rw [eq_metricProj_iff_forall_norm_sub_le hne hclosed hconv]
    refine ⟨by simp [C, EuclideanSpace.single], fun w ⟨hw0, hw1⟩ ↦ ?_⟩
    have hsq : ‖EuclideanSpace.single 1 (max 0 (u.ofLp 1)) - u‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by
      suffices (max 0 (u.ofLp 1) - u.ofLp 1) ^ 2 ≤ (w.ofLp 1 - u.ofLp 1) ^ 2 by
        simpa [e2_norm_sq_eq, EuclideanSpace.single, hw0] using this
      rcases le_or_gt 0 (u.ofLp 1) with hu1 | hu1
      · rw [max_eq_right hu1]; nlinarith [sq_nonneg (w.ofLp 1 - u.ofLp 1)]
      · rw [max_eq_left hu1.le]; nlinarith
    have h := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at h
  let T : Fin 1 → E2 → E2 := fun _ ↦ metricProj C; let f : Fin 1 → E2 → ℝ := fun _ v ↦ v.ofLp 0
  let g : Fin 1 → E2 → ℝ := fun _ v ↦ min 1 (1 + 2 * v.ofLp 0 + v.ofLp 1)
  let η : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  obtain ⟨hη_pos, hη_div, hη_sq⟩ := etaHarmonicScale_props zero_lt_one
  let p₀ : E2 := EuclideanSpace.single 0 (-1 / 2) + EuclideanSpace.single 1 (3 / 4)
  let p₁ : E2 := EuclideanSpace.single 1 (1 / 12); let z : E2 := EuclideanSpace.single 1 300
  let x : ℕ → E2 := fun n ↦ Nat.casesOn n p₀ (fun _ ↦ p₁)
  let xInner : ℕ → Fin 2 → E2 := fun n ↦ ![x n, p₁]
  let df : Fin 1 → ℕ → E2 := fun _ _ ↦ EuclideanSpace.single 0 1
  let dh₀ : E2 := EuclideanSpace.single 0 (-2) + EuclideanSpace.single 1 (-1)
  let dh : Fin 1 → ℕ → E2 := fun _ n ↦ Nat.casesOn n dh₀ (fun _ ↦ 0)
  have hp₀ : p₀.ofLp 0 = -1 / 2 ∧ p₀.ofLp 1 = 3 / 4 := by simp [p₀, EuclideanSpace.single]
  have hp₁ : p₁.ofLp 0 = 0 ∧ p₁.ofLp 1 = 1 / 12 := by simp [p₁, EuclideanSpace.single]
  have hdh₀ : dh₀.ofLp 0 = -2 ∧ dh₀.ofLp 1 = -1 := by simp [dh₀, EuclideanSpace.single]
  have hrange : (⋃ j : Fin 1, Set.range (T j)) = C := by
    dsimp only [T]; rw [Set.iUnion_const, MonotoneOperator.range_metricProj_eq hne hclosed hconv]
  have hcfp : commonFixedPoints T = C := by
    rw [commonFixedPoints_def]; dsimp only [T]
    rw [Set.iInter_const, MonotoneOperator.fixedPoints_metricProj_eq hne hclosed hconv]
  have hf_conv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (f i) := fun _ ↦
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [f]⟩
  have hg_conc : ∀ i : Fin 1, ConcaveOn ℝ Set.univ (g i) := fun _ ↦ by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [g, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; rw [le_min_iff]; refine ⟨?_, ?_⟩
    · nlinarith [min_le_left 1 (1 + 2 * u.ofLp 0 + u.ofLp 1),
        min_le_left 1 (1 + 2 * v.ofLp 0 + v.ofLp 1)]
    · nlinarith [min_le_right 1 (1 + 2 * u.ofLp 0 + u.ofLp 1),
        min_le_right 1 (1 + 2 * v.ofLp 0 + v.ofLp 1)]
  have hp₀_fg : f 0 p₀ = -1 / 2 ∧ g 0 p₀ = 3 / 4 := by
    dsimp only [f, g]; rw [hp₀.1, hp₀.2]; norm_num
  have hp₁_fg : f 0 p₁ = 0 ∧ g 0 p₁ = 1 := by dsimp only [f, g]; rw [hp₁.1, hp₁.2]; norm_num
  have hseq : IsIFSSMSeq T f g η x xInner df dh := by
    refine ⟨hη_pos, fun i ↦ ?_, fun _ ↦ rfl, fun i n ↦ ?_, fun i n ↦ ?_, fun i n ↦ ?_, fun _ ↦ rfl⟩
    · rw [Subsingleton.elim i 0]; change 0 < g 0 p₀; linarith [hp₀_fg.2]
    · rw [Subsingleton.elim i 0, mem_hilbertSubdiff_iff]; intro _; rw [e2_inner_eq]
      simp [df, f, EuclideanSpace.single]
    · rw [Subsingleton.elim i 0, Fin.castSucc_zero]; change dh 0 n ∈ hilbertSubdiff (-g 0) (x n)
      cases n with
      | zero =>
        rw [mem_hilbertSubdiff_iff]; intro y; rw [e2_inner_eq]
        change -g 0 p₀ + (dh₀.ofLp 0 * (y.ofLp 0 - p₀.ofLp 0) +
          dh₀.ofLp 1 * (y.ofLp 1 - p₀.ofLp 1)) ≤ -g 0 y
        rw [hp₀_fg.2, hdh₀.1, hdh₀.2, hp₀.1, hp₀.2]; dsimp only [g]
        linarith [min_le_right 1 (1 + 2 * y.ofLp 0 + y.ofLp 1)]
      | succ _ =>
        rw [mem_hilbertSubdiff_iff]; intro y; change -g 0 p₁ + ⟪(0 : E2), y - p₁⟫_ℝ ≤ -g 0 y
        rw [inner_zero_left, add_zero, hp₁_fg.2]; dsimp only [g]
        linarith [min_le_left 1 (1 + 2 * y.ofLp 0 + y.ofLp 1)]
    · rw [Subsingleton.elim i 0, Fin.succ_zero_eq_one, Fin.castSucc_zero]
      change p₁ = metricProj C (ifssmAux (f 0) (g 0) (η n) (x n) (x n) (df 0 n) (dh 0 n))
      rw [hC_proj]; cases n with
      | zero =>
        have hθ0 : fractionalRatio (f 0) (g 0) p₀ = -2 / 3 := by
          rw [fractionalRatio_apply, hp₀_fg.1, hp₀_fg.2]; norm_num
        change p₁ = EuclideanSpace.single 1
          (max 0 ((ifssmAux (f 0) (g 0) (η 0) p₀ p₀ (df 0 0) dh₀).ofLp 1))
        rw [ifssmAux_def, hθ0, show η 0 = 1 by simp [η]]
        exact e2_ext (by simp [p₁, EuclideanSpace.single])
          (by simp [p₁, p₀, df, dh₀, EuclideanSpace.single]; norm_num)
      | succ k =>
        have hθk : fractionalRatio (f 0) (g 0) p₁ = 0 := by
          rw [fractionalRatio_apply, hp₁_fg.1, hp₁_fg.2]; norm_num
        change p₁ = EuclideanSpace.single 1
          (max 0 ((ifssmAux (f 0) (g 0) (η (k + 1)) p₁ p₁ (df 0 (k + 1)) 0).ofLp 1))
        rw [ifssmAux_def, hθk]
        exact e2_ext (by simp [p₁, EuclideanSpace.single]) (by simp [p₁, df, EuclideanSpace.single])
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    refine (Metric.isBounded_closedBall (x := (0 : E2)) (r := 1)).subset fun _ ⟨n, hn⟩ ↦ hn ▸ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x n‖ ^ 2 ≤ 1 ^ 2 := by
      rw [e2_norm_sq_eq]; cases n <;> simp [x, p₀, p₁, EuclideanSpace.single] <;> norm_num
    have h := sq_le_sq.mp hsq; rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg zero_le_one] at h
  have hf_subdiff_le : ∀ (v u : E2), u ∈ hilbertSubdiff (f 0) v → ‖u‖ ≤ 1 := fun v u hu ↦ by
    have h := mem_hilbertSubdiff_iff.mp hu (v + u)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg u, show f 0 (v + u) - f 0 v = u.ofLp 0 by simp [f],
      (le_abs_self (u.ofLp 0)).trans (e2_abs_ofLp_le_norm u 0)]
  have hg_subdiff_le : ∀ (v u : E2), u ∈ hilbertSubdiff (-g 0) v → ‖u‖ ≤ 3 := fun v u hu ↦ by
    have h := mem_hilbertSubdiff_iff.mp hu (v + u)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
    set A : ℝ := 1 + 2 * v.ofLp 0 + v.ofLp 1; set B : ℝ := 1 + 2 * (v + u).ofLp 0 + (v + u).ofLp 1
    have hAB : A - B = -(2 * u.ofLp 0 + u.ofLp 1) := by
      dsimp only [A, B]; simp only [WithLp.ofLp_add, Pi.add_apply]; ring
    have hdiff : -min 1 B - -min 1 A ≤ 3 * ‖u‖ := by
      have hu0 := (neg_le_abs (u.ofLp 0)).trans (e2_abs_ofLp_le_norm u 0)
      have hu1 := (neg_le_abs (u.ofLp 1)).trans (e2_abs_ofLp_le_norm u 1)
      rcases le_total 1 B with hB | hB <;> [rw [min_eq_left hB]; rw [min_eq_right hB]] <;>
        linarith [min_le_left 1 A, min_le_right 1 A, norm_nonneg u]
    nlinarith [norm_nonneg u, show (-g 0) (v + u) - (-g 0) v = -min 1 B - -min 1 A from rfl]
  have hLf_le : ifssmSubdiffSup (f 0) x xInner 0 ≤ 1 := by
    rw [ifssmSubdiffSup_def]; refine Real.sSup_le (fun _ ⟨u, hu, h⟩ ↦ h ▸ ?_) zero_le_one
    rcases Set.mem_iUnion.mp hu with ⟨_, hux | hux⟩ <;> exact hf_subdiff_le _ u hux
  have hEg_le : ifssmSubdiffSup (-g 0) x xInner 0 ≤ 3 := by
    rw [ifssmSubdiffSup_def]; refine Real.sSup_le (fun _ ⟨u, hu, h⟩ ↦ h ▸ ?_) (by norm_num)
    rcases Set.mem_iUnion.mp hu with ⟨_, hux | hux⟩ <;> exact hg_subdiff_le _ u hux
  have hH_le : ifssmRatioSup f g x ≤ 1 := by
    rw [ifssmRatioSup_def]; refine Real.sSup_le (fun _ ⟨i, n, h⟩ ↦ h ▸ ?_) zero_le_one
    rw [Subsingleton.elim i 0, fractionalRatio_apply]
    cases n <;> [change |f 0 p₀ / g 0 p₀| ≤ 1; change |f 0 p₁ / g 0 p₁| ≤ 1] <;>
      [rw [hp₀_fg.1, hp₀_fg.2]; rw [hp₁_fg.1, hp₁_fg.2]] <;> norm_num
  have hz_C : z ∈ C := by simp [C, z, EuclideanSpace.single]
  have hg_on_C : ∀ w ∈ C, g 0 w = 1 := fun w ⟨hw0, hw1⟩ ↦ by
    dsimp only [g]; rw [hw0, min_eq_left (by linarith)]
  have hobj_C : ∀ w ∈ C, sumOfRatiosObj f g w = 0 := fun w hw ↦ by
    rw [sumOfRatiosObj_apply, Fin.sum_univ_one, fractionalRatio_apply, hg_on_C w hw,
      show f 0 w = 0 from hw.1, zero_div]
  refine ⟨T, f, g, η, x, xInner, df, dh, z, 1, 2, zero_lt_one, by norm_num,
    fun _ ↦ MonotoneOperator.isFirmlyNonexpansive_metricProj C, hf_conv,
    fun i w hw ↦ by rw [Subsingleton.elim i 0]; rw [hrange] at hw; dsimp only [f]; linarith [hw.1],
    hg_conc, fun i w hw ↦ by
      rw [Subsingleton.elim i 0]; rw [hrange] at hw; rw [hg_on_C w hw]; exact ⟨le_rfl, by norm_num⟩,
    fun _ _ i j ↦ by rw [Subsingleton.elim i j], by rwa [hcfp], ⟨by rwa [hcfp], fun w hw ↦ by
      rw [hcfp] at hw; change sumOfRatiosObj f g z ≤ sumOfRatiosObj f g w
      rw [hobj_C z hz_C, hobj_C w hw]⟩,
    hη_div, hη_sq, hseq, hx_bdd, hseq.isBounded_range_eta_of_summable_sq hη_sq, ?_, ?_⟩
  · rw [hrange]; intro hbad; have h0 : p₀.ofLp 0 = 0 := hbad.1; linarith [hp₀.1]
  · have hd0 : ‖x 0 - z‖ ^ 2 = 1432813 / 16 := by
      rw [e2_norm_sq_eq]; simp [x, p₀, z, EuclideanSpace.single]; norm_num
    have hd1 : ‖x 1 - z‖ ^ 2 = 12952801 / 144 := by
      rw [e2_norm_sq_eq]; simp [x, p₁, z, EuclideanSpace.single]; norm_num
    have hg_sum : sumDenom g z = 1 := by rw [sumDenom_apply, Fin.sum_univ_one, hg_on_C z hz_C]
    have hFx0 : sumOfRatiosObj f g (x 0) = -2 / 3 := by
      rw [sumOfRatiosObj_apply, Fin.sum_univ_one, fractionalRatio_apply]
      change f 0 p₀ / g 0 p₀ = -2 / 3; rw [hp₀_fg.1, hp₀_fg.2]; norm_num
    have hquad_le : ((∑ i : Fin 1, ifssmSubdiffSup (f i) x xInner i) ^ 2 +
        (∑ i : Fin 1, ifssmSubdiffSup (-g i) x xInner i) ^ 2 * ifssmRatioSup f g x ^ 2) ≤ 10 := by
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      have h2 : ifssmSubdiffSup (-g 0) x xInner 0 ^ 2 ≤ 9 := by
        nlinarith [ifssmSubdiffSup_nonneg (-g 0) x xInner 0]
      have h3 : ifssmRatioSup f g x ^ 2 ≤ 1 := by nlinarith [ifssmRatioSup_nonneg f g x]
      nlinarith [ifssmSubdiffSup_nonneg (f 0) x xInner 0,
        sq_nonneg (ifssmSubdiffSup (-g 0) x xInner 0), sq_nonneg (ifssmRatioSup f g x)]
    have hpen_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin 1, ‖xInner 0 i.succ - xInner 0 i.castSucc‖ ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hd0, hd1, hg_sum, hobj_C z hz_C, hFx0, show η 0 = 1 by simp [η]]; nlinarith

end ErrataCounterexamples

end Papers.arxiv_2509_01151
