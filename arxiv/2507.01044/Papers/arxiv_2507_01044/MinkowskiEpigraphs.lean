module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01044.MinkowskiSums
public import Papers.arxiv_2507_01044.Notation

/-!
# Truncated Epigraph Convergence and Convex Minorant Minimizers

Formalization of Corollary III.3 and the global minimizer characterization in
Section III of Vivek S. Borkar and Parthe Pandit, *"Asymptotic convexity of wide and shallow neural
networks"* (`arXiv:2507.01044v1`), building on `MinkowskiSums` and `Notation` under standard Lean
axioms:

1. **Corollary III.3**: for compact convex $D \subset E$, continuous
   $q : E \to \mathbb{R}$ on $D$, and $M \ge \sup_{\beta \in D} q(\beta)$,
   $\widetilde{\mathrm{epi}}(q_*) = \mathrm{co}(\widetilde{\mathrm{epi}}(q))
   = \overline{\mathrm{co}}(\widetilde{\mathrm{epi}}(q))$, and
   $\frac{1}{n} (\widetilde{\mathrm{epi}}(q))_n \to \widetilde{\mathrm{epi}}(q_*)$ in the Hausdorff
   metric at rate $O(1/n)$ (`corollary_3_3`).
2. **Global minimizers of the convex minorant**: $\inf_D q_* = \inf_D q$,
   $\mathrm{Argmin}_D(q) \subseteq \mathrm{Argmin}_D(q_*)$, and
   $\mathrm{Argmin}_D(q_*) = \mathrm{co}(\mathrm{Argmin}_D(q))
   = \overline{\mathrm{co}}(\mathrm{Argmin}_D(q))$.

## Source correspondence

* Section III, Corollary III.3 (`\label{mink}`, lines 171–178):
  `truncatedEpigraph_convexMinorant_eq_convexHull`,
  `truncatedEpigraph_convexMinorant_eq_closure_convexHull`,
  `hausdorffDist_scaledMinkowskiSum_truncatedEpigraph_le`,
  `isBigO_hausdorffDist_scaledMinkowskiSum_truncatedEpigraph`,
  `tendsto_hausdorffDist_scaledMinkowskiSum_truncatedEpigraph`,
  `corollary_3_3`.
* Section III, lines 182–185: `sInf_image_convexMinorant_eq`,
  `argminOn_subset_argminOn_convexMinorant`, `argminOn_convexMinorant_eq_convexHull`,
  `argminOn_convexMinorant_eq_closure_convexHull`, `isCompact_argminOn_convexMinorant`.
-/

public section

namespace Papers.arxiv_2507_01044

open Set Filter Topology Pointwise Bornology

/-! ### 1. Corollary III.3 — Truncated Epigraph of the Convex Minorant -/

section TruncatedEpigraphConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isClosed_epigraphOn_convexMinorant {D : Set E} {q : E → ℝ}
    (hD : IsCompact D) (hq : ContinuousOn q D) :
    IsClosed (epigraphOn (convexHull ℝ D) (convexMinorant D q)) := by
  rw [epigraphOn_def]
  simpa only [convexMinorant_def] using
    Convex.isClosed_epigraph_convexEnvelopeOf hD hq.lowerSemicontinuousOn

theorem isClosed_truncatedEpigraph_convexMinorant {D : Set E} {q : E → ℝ} (M : ℝ)
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D) :
    IsClosed (truncatedEpigraph D (convexMinorant D q) M) := by
  have heq : truncatedEpigraph D (convexMinorant D q) M =
      epigraphOn (convexHull ℝ D) (convexMinorant D q) ∩ {p : E × ℝ | p.2 ≤ M} := by
    ext p
    simp [hD_conv.convexHull_eq, and_assoc]
  rw [heq]
  exact (isClosed_epigraphOn_convexMinorant hD hq).inter
    (isClosed_le continuous_snd continuous_const)

/-- **Fundamental Truncated Epigraph Convex-Hull Identity**: for compact convex $D \subseteq E$,
continuous $q : E \to \mathbb{R}$ on $D$, and $M \ge \sup_{\beta \in D} q(\beta)$,
$\widetilde{\mathrm{epi}}(q_*) = \mathrm{co}(\widetilde{\mathrm{epi}}(q))$. -/
theorem truncatedEpigraph_convexMinorant_eq_convexHull {D : Set E} {q : E → ℝ} {M : ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D)
    (hM : ∀ β ∈ D, q β ≤ M) :
    truncatedEpigraph D (convexMinorant D q) M = convexHull ℝ (truncatedEpigraph D q M) := by
  classical
  have hb : BddBelow (q '' D) := hq.lowerSemicontinuousOn.bddBelow_of_isCompact hD
  refine Subset.antisymm (fun ⟨x, y⟩ hp ↦ ?_) ?_
  · rcases mem_truncatedEpigraph_iff.mp hp with ⟨hxD, hqxy, hyM⟩
    obtain ⟨w, p, hw0, hw1, hpD, hwp, hwq⟩ :=
      Convex.exists_caratheodory_convexEnvelopeOf hD hq.lowerSemicontinuousOn
        (subset_convexHull ℝ D hxD)
    let z₀ : E × ℝ := (x, convexMinorant D q x)
    let z₁ : E × ℝ := (x, M)
    have hz₀_mem : z₀ ∈ convexHull ℝ (truncatedEpigraph D q M) := by
      have hz₀_eq : ∑ i, w i • ((p i, q (p i)) : E × ℝ) = z₀ :=
        Prod.ext (by simpa [z₀, Prod.fst_sum] using hwp)
          (by simpa [z₀, Prod.snd_sum, convexMinorant_def] using hwq)
      rw [← hz₀_eq]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw0 i) hw1 fun i _ ↦
        subset_convexHull ℝ _ (mem_truncatedEpigraph_iff.mpr ⟨hpD i, le_rfl, hM (p i) (hpD i)⟩)
    have hz₁_mem : z₁ ∈ convexHull ℝ (truncatedEpigraph D q M) :=
      subset_convexHull ℝ _ (mem_truncatedEpigraph_iff.mpr ⟨hxD, hM x hxD, le_rfl⟩)
    dsimp only at hqxy hyM
    rcases eq_or_lt_of_le (hqxy.trans hyM) with hqM | hqM
    · have hy_eq : y = convexMinorant D q x := le_antisymm (hyM.trans_eq hqM.symm) hqxy
      simpa [z₀, hy_eq] using hz₀_mem
    · let t : ℝ := (y - convexMinorant D q x) / (M - convexMinorant D q x)
      have hden_pos : 0 < M - convexMinorant D q x := sub_pos.mpr hqM
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hqxy) hden_pos.le
      have ht1 : 0 ≤ 1 - t := by
        dsimp only [t]; rw [sub_nonneg, div_le_one hden_pos]; linarith
      have hcomb : (1 - t) • z₀ + t • z₁ = (x, y) := by
        ext
        · change (1 - t) • x + t • x = x
          rw [← add_smul, sub_add_cancel, one_smul]
        · dsimp only [z₀, z₁, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
          have hmul : t * (M - convexMinorant D q x) = y - convexMinorant D q x :=
            div_mul_cancel₀ _ hden_pos.ne'
          linarith
      rw [← hcomb]
      exact (convex_convexHull ℝ _) hz₀_mem hz₁_mem ht1 ht0 (sub_add_cancel 1 t)
  · exact convexHull_min
      (truncatedEpigraph_anti_fun fun _ hz ↦ convexMinorant_le_self hb hz)
      (convex_truncatedEpigraph (convexOn_convexMinorant hD_conv hb))

/-- **Closed Convex-Hull Identity for the Truncated Epigraph**:
$\widetilde{\mathrm{epi}}(q_*) = \overline{\mathrm{co}}(\widetilde{\mathrm{epi}}(q))$. -/
theorem truncatedEpigraph_convexMinorant_eq_closure_convexHull {D : Set E} {q : E → ℝ} {M : ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D)
    (hM : ∀ β ∈ D, q β ≤ M) :
    truncatedEpigraph D (convexMinorant D q) M =
      closure (convexHull ℝ (truncatedEpigraph D q M)) := by
  rw [← truncatedEpigraph_convexMinorant_eq_convexHull hD hD_conv hq hM,
    (isClosed_truncatedEpigraph_convexMinorant M hD hD_conv hq).closure_eq]

theorem isCompact_truncatedEpigraph_convexMinorant {D : Set E} {q : E → ℝ} {M : ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D)
    (hM : ∀ β ∈ D, q β ≤ M) :
    IsCompact (truncatedEpigraph D (convexMinorant D q) M) := by
  rw [truncatedEpigraph_convexMinorant_eq_convexHull hD hD_conv hq hM]
  exact (isCompact_truncatedEpigraph hD hq).convexHull

/-- **Quantitative Hausdorff Bound for Scaled Minkowski Sums of Truncated Epigraphs**
(Corollary III.3):
$d_H(\frac{1}{n} (\widetilde{\mathrm{epi}}(q))_n, \widetilde{\mathrm{epi}}(q_*)) \le
\frac{(\dim(E) + 1)\,\mathrm{diam}(\widetilde{\mathrm{epi}}(q))}{n}$. -/
theorem hausdorffDist_scaledMinkowskiSum_truncatedEpigraph_le {D : Set E} {q : E → ℝ} {M : ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D)
    (hM : ∀ β ∈ D, q β ≤ M) {n : ℕ} (hn : n ≠ 0) :
    Metric.hausdorffDist (scaledMinkowskiSum (truncatedEpigraph D q M) n)
        (truncatedEpigraph D (convexMinorant D q) M) ≤
      (Module.finrank ℝ (E × ℝ) : ℝ) * Metric.diam (truncatedEpigraph D q M) / (n : ℝ) := by
  rw [truncatedEpigraph_convexMinorant_eq_closure_convexHull hD hD_conv hq hM]
  exact hausdorffDist_scaledMinkowskiSum_closure_convexHull_le
    (isCompact_truncatedEpigraph hD hq).isBounded hn

theorem isBigO_hausdorffDist_scaledMinkowskiSum_truncatedEpigraph {D : Set E} {q : E → ℝ} {M : ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D)
    (hM : ∀ β ∈ D, q β ≤ M) :
    (fun n : ℕ ↦ Metric.hausdorffDist (scaledMinkowskiSum (truncatedEpigraph D q M) n)
        (truncatedEpigraph D (convexMinorant D q) M)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  rw [truncatedEpigraph_convexMinorant_eq_closure_convexHull hD hD_conv hq hM]
  exact isBigO_hausdorffDist_scaledMinkowskiSum_closure_convexHull
    (isCompact_truncatedEpigraph hD hq).isBounded

/-- **Hausdorff Convergence of Scaled Minkowski Sums of Truncated Epigraphs**:
$\frac{1}{n} (\widetilde{\mathrm{epi}}(q))_n \to \widetilde{\mathrm{epi}}(q_*)$ in the Hausdorff
metric as $n \to \infty$. -/
theorem tendsto_hausdorffDist_scaledMinkowskiSum_truncatedEpigraph {D : Set E} {q : E → ℝ} {M : ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D)
    (hM : ∀ β ∈ D, q β ≤ M) :
    Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (scaledMinkowskiSum (truncatedEpigraph D q M) n)
        (truncatedEpigraph D (convexMinorant D q) M))
      atTop (𝓝 0) := by
  rw [truncatedEpigraph_convexMinorant_eq_closure_convexHull hD hD_conv hq hM]
  exact tendsto_hausdorffDist_scaledMinkowskiSum_closure_convexHull
    (isCompact_truncatedEpigraph hD hq).isBounded

/-- **Corollary III.3**: for compact convex $D \subseteq E$, continuous
$q : E \to \mathbb{R}$ on $D$, and $M \ge \sup_{\beta \in D} q(\beta)$,
$\widetilde{\mathrm{epi}}(q_*) = \overline{\mathrm{co}}(\widetilde{\mathrm{epi}}(q))$ and
$\frac{1}{n} (\widetilde{\mathrm{epi}}(q))_n \to \widetilde{\mathrm{epi}}(q_*)$ in the Hausdorff
metric as $n \to \infty$. -/
theorem corollary_3_3 {D : Set E} {q : E → ℝ} {M : ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D)
    (hM : ∀ β ∈ D, q β ≤ M) :
    truncatedEpigraph D (convexMinorant D q) M =
        closure (convexHull ℝ (truncatedEpigraph D q M)) ∧
      Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (scaledMinkowskiSum (truncatedEpigraph D q M) n)
          (truncatedEpigraph D (convexMinorant D q) M))
        atTop (𝓝 0) :=
  ⟨truncatedEpigraph_convexMinorant_eq_closure_convexHull hD hD_conv hq hM,
    tendsto_hausdorffDist_scaledMinkowskiSum_truncatedEpigraph hD hD_conv hq hM⟩

end TruncatedEpigraphConvergence

/-! ### 2. Minimizers of the Convex Minorant and Convex-Hull Characterization -/

section MinimizerConvexHull

/-- On a convex domain $D$, $\mathrm{Argmin}_D(q) \subseteq \mathrm{Argmin}_D(q_*)$. -/
theorem argminOn_subset_argminOn_convexMinorant {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hD : Convex ℝ D) (q : E → ℝ) :
    argminOn D q ⊆ argminOn D (convexMinorant D q) := by
  intro x hx
  rcases mem_argminOn_iff.mp hx with ⟨hxD, hxmin⟩
  have hb : BddBelow (q '' D) := ⟨q x, by rintro _ ⟨y, hy, rfl⟩; exact hxmin y hy⟩
  refine mem_argminOn_iff.mpr ⟨hxD, fun y hyD ↦ (convexMinorant_le_self hb hxD).trans ?_⟩
  exact le_convexMinorant_of_convexOn hD (convexOn_const (q x) hD) (fun z hz ↦ hxmin z hz) hyD

/-- At any global minimizer $x \in \mathrm{Argmin}_D(q)$ over a convex set $D$,
$q_*(x) = q(x)$. -/
theorem convexMinorant_eq_of_mem_argminOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hD : Convex ℝ D) {q : E → ℝ} {x : E} (hx : x ∈ argminOn D q) :
    convexMinorant D q x = q x := by
  rcases mem_argminOn_iff.mp hx with ⟨hxD, hxmin⟩
  have hb : BddBelow (q '' D) := ⟨q x, by rintro _ ⟨y, hy, rfl⟩; exact hxmin y hy⟩
  exact le_antisymm (convexMinorant_le_self hb hxD)
    (le_convexMinorant_of_convexOn hD (convexOn_const (q x) hD) (fun z hz ↦ hxmin z hz) hxD)

/-- The convex minorant has the same infimum over a compact convex domain $D$ as $q$:
$\inf_{x \in D} q_*(x) = \inf_{x \in D} q(x)$. -/
theorem sInf_image_convexMinorant_eq {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    {D : Set E} {q : E → ℝ} (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D) :
    sInf (convexMinorant D q '' D) = sInf (q '' D) := by
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · simp
  · obtain ⟨x₀, hx₀D, hmin⟩ := hD.exists_isMinOn hD_ne hq
    have hx₀_arg : x₀ ∈ argminOn D q := mem_argminOn_iff.mpr ⟨hx₀D, fun y hy ↦ hmin hy⟩
    have hx₀_carg : x₀ ∈ argminOn D (convexMinorant D q) :=
      argminOn_subset_argminOn_convexMinorant hD_conv q hx₀_arg
    have hq_inf : IsLeast (q '' D) (q x₀) :=
      ⟨⟨x₀, hx₀D, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
    have hqstar_inf : IsLeast (convexMinorant D q '' D) (q x₀) := by
      rw [← convexMinorant_eq_of_mem_argminOn hD_conv hx₀_arg]
      exact ⟨⟨x₀, hx₀D, rfl⟩,
        by rintro _ ⟨y, hy, rfl⟩; exact (mem_argminOn_iff.mp hx₀_carg).2 y hy⟩
    rw [hqstar_inf.csInf_eq, hq_inf.csInf_eq]

theorem nonempty_argminOn_convexMinorant {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] {D : Set E} {q : E → ℝ}
    (hD : IsCompact D) (hD_ne : D.Nonempty) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D) :
    (argminOn D (convexMinorant D q)).Nonempty :=
  (nonempty_argminOn_of_isCompact hD hD_ne hq).mono
    (argminOn_subset_argminOn_convexMinorant hD_conv q)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Minimizer Convex-Hull Identity**: for compact convex $D \subseteq E$ and continuous
$q : E \to \mathbb{R}$ on $D$,
$\mathrm{Argmin}_D(q_*) = \mathrm{co}(\mathrm{Argmin}_D(q))$. -/
theorem argminOn_convexMinorant_eq_convexHull {D : Set E} {q : E → ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D) :
    argminOn D (convexMinorant D q) = convexHull ℝ (argminOn D q) := by
  classical
  have hb : BddBelow (q '' D) := hq.lowerSemicontinuousOn.bddBelow_of_isCompact hD
  refine Subset.antisymm (fun x hx ↦ ?_)
    (convexHull_min (argminOn_subset_argminOn_convexMinorant hD_conv q)
      (convex_argminOn_of_convexOn (convexOn_convexMinorant hD_conv hb)))
  rcases mem_argminOn_iff.mp hx with ⟨hxD, hxmin⟩
  obtain ⟨x₀, hx₀D, hmin⟩ := hD.exists_isMinOn ⟨x, hxD⟩ hq
  have hx₀_arg : x₀ ∈ argminOn D q := mem_argminOn_iff.mpr ⟨hx₀D, fun y hy ↦ hmin hy⟩
  have hqx_eq : convexMinorant D q x = q x₀ := by
    refine le_antisymm ?_
      (le_convexMinorant_of_convexOn hD_conv (convexOn_const (q x₀) hD_conv)
        (fun z hz ↦ hmin hz) hxD)
    calc
      convexMinorant D q x ≤ convexMinorant D q x₀ := hxmin x₀ hx₀D
      _ = q x₀ := convexMinorant_eq_of_mem_argminOn hD_conv hx₀_arg
  obtain ⟨w, p, hw0, hw1, hpD, hwp, hwq⟩ :=
    Convex.exists_caratheodory_convexEnvelopeOf hD hq.lowerSemicontinuousOn
      (subset_convexHull ℝ D hxD)
  have hsum_zero : ∑ i, w i * (q (p i) - q x₀) = 0 := by
    calc
      ∑ i, w i * (q (p i) - q x₀)
        = (∑ i, w i * q (p i)) - (∑ i, w i) * q x₀ := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 0 := by
          rw [hwq, ← convexMinorant_def, hqx_eq, hw1, one_mul, sub_self]
  have hterm_zero : ∀ i, w i * (q (p i) - q x₀) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw0 j) (sub_nonneg.mpr (hmin (hpD j)))).mp hsum_zero i (Finset.mem_univ i)
  let p' : Fin (Module.finrank ℝ E + 1) → E := fun i ↦ if w i = 0 then x₀ else p i
  have hp'_arg : ∀ i, p' i ∈ argminOn D q := fun i ↦ by
    dsimp only [p']
    split_ifs with hwi
    · exact hx₀_arg
    · have hqpi : q (p i) = q x₀ :=
        sub_eq_zero.mp ((mul_eq_zero.mp (hterm_zero i)).resolve_left hwi)
      exact mem_argminOn_iff.mpr ⟨hpD i, fun y hy ↦ hqpi.le.trans (hmin hy)⟩
  have hwp' : ∑ i, w i • p' i = x := by
    rw [← hwp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [p']
    split_ifs with hwi <;> simp [hwi]
  rw [← hwp']
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw0 i) hw1
    fun i _ ↦ subset_convexHull ℝ _ (hp'_arg i)

/-- **Closed Convex-Hull Minimizer Identity**:
$\mathrm{Argmin}_D(q_*) = \overline{\mathrm{co}}(\mathrm{Argmin}_D(q))$. -/
theorem argminOn_convexMinorant_eq_closure_convexHull {D : Set E} {q : E → ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D) :
    argminOn D (convexMinorant D q) = closure (convexHull ℝ (argminOn D q)) := by
  rw [argminOn_convexMinorant_eq_convexHull hD hD_conv hq,
    (isCompact_argminOn hD hq).convexHull.isClosed.closure_eq]

/-- Compactness of $\mathrm{Argmin}_D(q_*)$ for compact convex $D$ and continuous $q$ on $D$. -/
theorem isCompact_argminOn_convexMinorant {D : Set E} {q : E → ℝ}
    (hD : IsCompact D) (hD_conv : Convex ℝ D) (hq : ContinuousOn q D) :
    IsCompact (argminOn D (convexMinorant D q)) := by
  rw [argminOn_convexMinorant_eq_convexHull hD hD_conv hq]
  exact (isCompact_argminOn hD hq).convexHull

end MinimizerConvexHull

end Papers.arxiv_2507_01044
