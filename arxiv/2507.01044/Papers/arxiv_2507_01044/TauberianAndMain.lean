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

public import Papers.arxiv_2507_01044.CesaroEpigraph
public import Papers.arxiv_2507_01044.MinkowskiEpigraphs
public import Papers.arxiv_2507_01044.Notation
public import Papers.arxiv_2507_01044.TauberianLimits

/-!
# Theorem IV.5 and Asymptotic Convexity of Wide Networks

This module formalizes Theorem IV.5 and equation `(4.1)` of Vivek S. Borkar and
Parthe Pandit, *"Asymptotic convexity of wide and shallow neural networks"*
(`arXiv:2507.01044v1`), building on the Abelian-Tauberian limits in
`Papers.arxiv_2507_01044.TauberianLimits`, under standard Lean axioms:

* **Equation `(4.1)` and finite-width minimizer structure**:
  `phiFinite_minimizer_le_and_tendsto`, Jensen lower bound
  `convexMinorant_sum_kernelFinite_smul_le_phiFinite`, finite minimizer characterization
  `mem_argminOn_phiFinite_gSeq_iff`, and finite-width average containment
  `theorem_4_5_finite_minimizer_averages_mem_argmin_convexMinorant`.
* **Theorem IV.5 — double-limit minimizer convergence and realization**:
  exact double-limit minimizer convergence `theorem_4_5`, fixed-`α` asymptotically optimal sequence
  convergence `theorem_4_5_approx_minimizers`, double-limit approximate-minimizer convergence
  `theorem_4_5_approx_minimizers_double_limit`, surjective realization
  `theorem_4_5_realization_of_mem_argmin_convexMinorant`, asymptotic optimality transfer
  `theorem_4_5_asymptotic_optimality_transfer`, and the non-convex double-well witness
  `nonvacuity_double_well_witness`.

## Source correspondence

* Section IV, Theorem IV.5 and equation `(4.1)` `\label{one}` (lines 245–268):
  `phiFinite_minimizer_le_and_tendsto`, `convexMinorant_sum_kernelFinite_smul_le_phiFinite`,
  `mem_argminOn_phiFinite_gSeq_iff`,
  `theorem_4_5_finite_minimizer_averages_mem_argmin_convexMinorant`, `theorem_4_5`,
  `theorem_4_5_approx_minimizers`, `theorem_4_5_approx_minimizers_double_limit`,
  `theorem_4_5_realization_of_mem_argmin_convexMinorant`,
  `theorem_4_5_asymptotic_optimality_transfer`, `nonvacuity_double_well_witness`.
-/

public section

namespace Papers.arxiv_2507_01044

open Filter Topology Set Finset

variable {p : ℕ}

/-! ### Theorem IV.5 — Asymptotic Minimizer Convergence to $\mathrm{Argmin}_D(g_*)$ -/

/-- The replicated component objective sequence $g_i = g$ for all $i \in \mathbb{Z}$. -/
def gSeq (g : EuclideanSpace ℝ (Fin p) → ℝ) : ℤ → EuclideanSpace ℝ (Fin p) → ℝ := fun _ ↦ g

theorem gSeq_def (g : EuclideanSpace ℝ (Fin p) → ℝ) : gSeq g = fun _ ↦ g := by rfl

@[simp, grind =]
theorem gSeq_apply (g : EuclideanSpace ℝ (Fin p) → ℝ) (i : ℤ) (β : EuclideanSpace ℝ (Fin p)) :
    gSeq g i β = g β := by rfl

/-- **Equation `(4.1)`**: any finite-width minimizer sequence
`Bhat N ∈ Argmin_{B_N}(Φ_N^{α,n})` satisfies `Φ_N^{α,n}(Bhat N) ≤ Φ_N^{α,n}(B) → Φ_∞^{α,n}(B)`
as `N → ∞` for every parameter configuration `B ∈ D^ℤ`. -/
theorem phiFinite_minimizer_le_and_tendsto {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {D : Set (EuclideanSpace ℝ (Fin p))} {g : ℤ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hM : ∀ i : ℤ, ∀ β ∈ D, |g i β| ≤ M)
    {Bhat : ℕ → ℤ → EuclideanSpace ℝ (Fin p)}
    (hBhat : ∀ N : ℕ, Bhat N ∈ argminOn {B' | IsFiniteParamConfigOn D N B'} (phiFinite α N g))
    {B : ℤ → EuclideanSpace ℝ (Fin p)} (hB : IsParamConfigOn D B) :
    (∀ N : ℕ, phiFinite α N g (Bhat N) ≤ phiFinite α N g B) ∧
      Tendsto (fun N : ℕ ↦ phiFinite α N g B) atTop (𝓝 (phiInfinite α g B)) :=
  ⟨fun N ↦ (mem_argminOn_iff.mp (hBhat N)).2 B (hB.isFiniteParamConfigOn N),
    tendsto_phiFinite_atTop hα0 hα1 fun i ↦ hM i (B i) (isParamConfigOn_iff.mp hB i)⟩

/-- **Jensen Lower Bound for the Convex Minorant $g_*$**:
$g_*\left(\sum_{i=-N}^N K_N^\alpha(i) B_i\right) \le \Phi_N^\alpha(B)$. -/
theorem convexMinorant_sum_kernelFinite_smul_le_phiFinite {α : ℝ} (hα0 : 0 ≤ α)
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D) (hD_conv : Convex ℝ D)
    {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ContinuousOn g D) (N : ℕ)
    {B : ℤ → EuclideanSpace ℝ (Fin p)} (hB : IsFiniteParamConfigOn D N B) :
    convexMinorant D g (∑ i ∈ symmIcc N, kernelFinite α N i • B i) ≤
      phiFinite α N (gSeq g) B := by
  have hb : BddBelow (g '' D) := hg.lowerSemicontinuousOn.bddBelow_of_isCompact hD
  calc
    convexMinorant D g (∑ i ∈ symmIcc N, kernelFinite α N i • B i)
      ≤ ∑ i ∈ symmIcc N, kernelFinite α N i * convexMinorant D g (B i) :=
        (convexOn_convexMinorant hD_conv hb).map_sum_le
          (fun i _ ↦ kernelFinite_nonneg hα0 N i) (sum_kernelFinite hα0 N)
          (fun i hi ↦ isFiniteParamConfigOn_iff.mp hB i hi)
    _ ≤ ∑ i ∈ symmIcc N, kernelFinite α N i * g (B i) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (convexMinorant_le_self hb (isFiniteParamConfigOn_iff.mp hB i hi))
          (kernelFinite_nonneg hα0 N i)
    _ = phiFinite α N (gSeq g) B := by rw [phiFinite_def]; simp

/-- **Characterization of Finite-Width Global Minimizers of $\Phi_N^\alpha$**:
for nonempty compact $D$, continuous $g$ on $D$, and $\alpha > 0$, $B$ minimizes $\Phi_N^\alpha$
over `{B' | IsFiniteParamConfigOn D N B'}` iff $B_i \in \mathrm{Argmin}_D(g)$ for all
$i \in \{-N, \dots, N\}$. -/
theorem mem_argminOn_phiFinite_gSeq_iff {α : ℝ} (hα0 : 0 < α)
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D) (hD_ne : D.Nonempty)
    {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ContinuousOn g D) (N : ℕ)
    {B : ℤ → EuclideanSpace ℝ (Fin p)} :
    B ∈ argminOn {B' | IsFiniteParamConfigOn D N B'} (phiFinite α N (gSeq g)) ↔
      IsFiniteParamConfigOn D N B ∧ ∀ i ∈ symmIcc N, B i ∈ argminOn D g := by
  obtain ⟨β₀, hβ₀_arg⟩ := nonempty_argminOn_of_isCompact hD hD_ne hg
  rcases mem_argminOn_iff.mp hβ₀_arg with ⟨hβ₀D, hβ₀min⟩
  have hB₀_mem : IsFiniteParamConfigOn D N (fun _ ↦ β₀) :=
    isFiniteParamConfigOn_iff.mpr fun _ _ ↦ hβ₀D
  have hB₀_val : phiFinite α N (gSeq g) (fun _ ↦ β₀) = g β₀ := by
    simp only [phiFinite_def, gSeq_apply, ← Finset.sum_mul, sum_kernelFinite hα0.le N, one_mul]
  constructor
  · intro hB_arg
    rcases mem_argminOn_iff.mp hB_arg with ⟨hB, hmin⟩
    refine ⟨hB, fun i hi ↦
      mem_argminOn_iff.mpr ⟨isFiniteParamConfigOn_iff.mp hB i hi, fun y hy ↦ ?_⟩⟩
    have hle : phiFinite α N (gSeq g) B ≤ g β₀ := hB₀_val ▸ hmin (fun _ ↦ β₀) hB₀_mem
    have hsum_nonpos : ∑ j ∈ symmIcc N, kernelFinite α N j * (g (B j) - g β₀) ≤ 0 := by
      calc
        ∑ j ∈ symmIcc N, kernelFinite α N j * (g (B j) - g β₀)
          = phiFinite α N (gSeq g) B - (∑ j ∈ symmIcc N, kernelFinite α N j) * g β₀ := by
            simp only [phiFinite_def, gSeq_apply, mul_sub, Finset.sum_sub_distrib,
              ← Finset.sum_mul]
        _ ≤ 0 := by rw [sum_kernelFinite hα0.le N, one_mul]; linarith
    have hsum_nonneg : 0 ≤ ∑ j ∈ symmIcc N, kernelFinite α N j * (g (B j) - g β₀) :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (kernelFinite_nonneg hα0.le N j)
        (sub_nonneg.mpr (hβ₀min (B j) (isFiniteParamConfigOn_iff.mp hB j hj)))
    have hzero : kernelFinite α N i * (g (B i) - g β₀) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ mul_nonneg (kernelFinite_nonneg hα0.le N j)
        (sub_nonneg.mpr (hβ₀min (B j) (isFiniteParamConfigOn_iff.mp hB j hj)))).mp
        (le_antisymm hsum_nonpos hsum_nonneg) i hi
    have hgBi : g (B i) = g β₀ := sub_eq_zero.mp
      ((mul_eq_zero.mp hzero).resolve_left (kernelFinite_pos_of_mem hα0 N hi).ne')
    exact hgBi.le.trans (hβ₀min y hy)
  · rintro ⟨hB, hall⟩
    refine mem_argminOn_iff.mpr ⟨hB, fun B' hB' ↦ ?_⟩
    rw [phiFinite_def, phiFinite_def]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      ((mem_argminOn_iff.mp (hall i hi)).2 (B' i) (isFiniteParamConfigOn_iff.mp hB' i hi))
      (kernelFinite_nonneg hα0.le N i)

/-- **Component and Averaged Finite-Width Minimizers Lie in $\mathrm{Argmin}_D(g_*)$**. -/
theorem theorem_4_5_finite_minimizer_averages_mem_argmin_convexMinorant {α : ℝ} (hα0 : 0 < α)
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D) (hD_ne : D.Nonempty)
    (hD_conv : Convex ℝ D) {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ContinuousOn g D) (N : ℕ)
    {B : ℤ → EuclideanSpace ℝ (Fin p)}
    (hB : B ∈ argminOn {B' | IsFiniteParamConfigOn D N B'} (phiFinite α N (gSeq g))) :
    (∀ i ∈ symmIcc N, B i ∈ argminOn D g ∧ B i ∈ argminOn D (convexMinorant D g)) ∧
      symmCesaroMean B N ∈ argminOn D (convexMinorant D g) ∧
      (∑ i ∈ symmIcc N, kernelFinite α N i • B i) ∈ argminOn D (convexMinorant D g) := by
  obtain ⟨_, hall⟩ := (mem_argminOn_phiFinite_gSeq_iff hα0 hD hD_ne hg N).mp hB
  have hsub := argminOn_subset_argminOn_convexMinorant hD_conv g
  have hconv_arg : Convex ℝ (argminOn D (convexMinorant D g)) := by
    rw [argminOn_convexMinorant_eq_convexHull hD hD_conv hg]
    exact convex_convexHull ℝ _
  have hpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  refine ⟨fun i hi ↦ ⟨hall i hi, hsub (hall i hi)⟩, ?_, ?_⟩
  · rw [symmCesaroMean_def, Finset.smul_sum]
    refine hconv_arg.sum_mem (fun _ _ ↦ inv_nonneg.mpr hpos.le) ?_ (fun i hi ↦ hsub (hall i hi))
    rw [Finset.sum_const, card_symmIcc, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  · exact hconv_arg.sum_mem (fun i _ ↦ kernelFinite_nonneg hα0.le N i)
      (sum_kernelFinite hα0.le N) (fun i hi ↦ hsub (hall i hi))

/-- **Theorem IV.5 (Double-Limit Convergence of Finite-Width Minimizers to
$\mathrm{Argmin}_D(g_*)$)**: for any family of finite-width minimizers
$\widehat{\beta}^{\alpha, N} \in \mathrm{Argmin}_{B_N}(\Phi_N^{\alpha})$ ($N \ge 1$,
$\alpha \in (0, 1)$), the kernel-weighted and Cesàro parameter averages satisfy
$\lim_{N \to \infty} \mathrm{dist}(\bar{\beta}^{\alpha, N}, \mathrm{Argmin}_D(g_*)) = 0$ for
every $\alpha \in (0, 1)$, hence
$\lim_{\alpha \uparrow 1^-} \lim_{N \to \infty}
\mathrm{dist}(\bar{\beta}^{\alpha, N}, \mathrm{Argmin}_D(g_*)) = 0$, and every cluster point as
$N \to \infty$ belongs to $\mathrm{Argmin}_D(g_*)$. -/
theorem theorem_4_5
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D) (hD_ne : D.Nonempty)
    (hD_conv : Convex ℝ D) {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ContinuousOn g D)
    {Bhat : ℝ → ℕ → ℤ → EuclideanSpace ℝ (Fin p)}
    (hBhat : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N →
      Bhat α N ∈ argminOn {B' | IsFiniteParamConfigOn D N B'} (phiFinite α N (gSeq g))) :
    let barBeta (α : ℝ) (N : ℕ) := ∑ i ∈ symmIcc N, kernelFinite α N i • Bhat α N i
    let cesBeta (α : ℝ) (N : ℕ) := symmCesaroMean (Bhat α N) N
    (∀ α ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun N : ℕ ↦ Metric.infDist (barBeta α N) (argminOn D (convexMinorant D g)))
          atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ ↦ Metric.infDist (cesBeta α N) (argminOn D (convexMinorant D g)))
          atTop (𝓝 0)) ∧
      Tendsto
        (fun α : ℝ ↦ limUnder atTop
          (fun N : ℕ ↦ Metric.infDist (barBeta α N) (argminOn D (convexMinorant D g))))
        (𝓝[<] 1) (𝓝 0) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ βStar,
        MapClusterPt βStar atTop (barBeta α) → βStar ∈ argminOn D (convexMinorant D g)) := by
  intro barBeta cesBeta
  have hmem : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N →
      barBeta α N ∈ argminOn D (convexMinorant D g) ∧
        cesBeta α N ∈ argminOn D (convexMinorant D g) := by
    intro α hα N hN
    have h := theorem_4_5_finite_minimizer_averages_mem_argmin_convexMinorant
      hα.1 hD hD_ne hD_conv hg N (hBhat α hα N hN)
    exact ⟨h.2.2, h.2.1⟩
  have hinner : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun N : ℕ ↦ Metric.infDist (barBeta α N) (argminOn D (convexMinorant D g)))
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ Metric.infDist (cesBeta α N) (argminOn D (convexMinorant D g)))
        atTop (𝓝 0) := by
    intro α hα
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (Metric.infDist_zero_of_mem (hmem α hα N hN).1).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (Metric.infDist_zero_of_mem (hmem α hα N hN).2).symm
  refine ⟨hinner, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
    exact ((hinner α hα).1.limUnder_eq).symm
  · intro α hα βStar hclus
    have hclosed : IsClosed (argminOn D (convexMinorant D g)) :=
      (isCompact_argminOn_convexMinorant hD hD_conv hg).isClosed
    refine hclosed.mem_of_mapClusterPt hclus ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hmem α hα N hN).1

/-- **Asymptotically Optimal Finite-Width Minimizers Converge to $\mathrm{Argmin}_D(g_*)$**:
for any sequence $B^{(N)}$ on $D$ whose objective values satisfy
$\Phi_N^\alpha(B^{(N)}) \to \inf_D g$ as $N \to \infty$ (without requiring exact minimization at
finite $N$), every cluster point of $\bar{\beta}^N = \sum_{i=-N}^N K_N^\alpha(i) B_i^{(N)}$ lies
in $\mathrm{Argmin}_D(g_*)$ and $\mathrm{dist}(\bar{\beta}^N, \mathrm{Argmin}_D(g_*)) \to 0$. -/
theorem theorem_4_5_approx_minimizers {α : ℝ} (hα0 : 0 ≤ α)
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D)
    (hD_conv : Convex ℝ D) {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ContinuousOn g D)
    {Bhat : ℕ → ℤ → EuclideanSpace ℝ (Fin p)}
    (hBhat : ∀ N : ℕ, IsFiniteParamConfigOn D N (Bhat N))
    (hopt : Tendsto (fun N : ℕ ↦ phiFinite α N (gSeq g) (Bhat N)) atTop (𝓝 (sInf (g '' D)))) :
    let barBeta (N : ℕ) := ∑ i ∈ symmIcc N, kernelFinite α N i • Bhat N i
    (∀ βStar, MapClusterPt βStar atTop barBeta → βStar ∈ argminOn D (convexMinorant D g)) ∧
      Tendsto (fun N : ℕ ↦ Metric.infDist (barBeta N) (argminOn D (convexMinorant D g)))
        atTop (𝓝 0) := by
  intro barBeta
  have hbar_mem : ∀ N : ℕ, barBeta N ∈ D := fun N ↦
    hD_conv.sum_mem (fun i _ ↦ kernelFinite_nonneg hα0 N i) (sum_kernelFinite hα0 N)
      (fun i hi ↦ isFiniteParamConfigOn_iff.mp (hBhat N) i hi)
  have hclus_mem : ∀ βStar, MapClusterPt βStar atTop barBeta →
      βStar ∈ argminOn D (convexMinorant D g) := by
    intro βStar hclus
    have hpair_clus : MapClusterPt (βStar, sInf (g '' D)) atTop
        (fun N ↦ (barBeta N, phiFinite α N (gSeq g) (Bhat N))) := by
      rw [MapClusterPt, ClusterPt, Filter.neBot_iff]
      intro hbot
      rw [Filter.inf_eq_bot_iff] at hbot
      rcases hbot with ⟨s, hs, t, ht, hst⟩
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hs
      rcases hs with ⟨U, hU, V, hV, hUV⟩
      have hfreqU : ∃ᶠ N in atTop, barBeta N ∈ U := hclus.frequently hU
      have hevV : ∀ᶠ N in atTop, phiFinite α N (gSeq g) (Bhat N) ∈ V := hopt hV
      have hevt : ∀ᶠ N in atTop, (barBeta N, phiFinite α N (gSeq g) (Bhat N)) ∈ t :=
        Filter.mem_map.mp ht
      obtain ⟨N, hNU, hNV, hNt⟩ := (hfreqU.and_eventually (hevV.and hevt)).exists
      have hNs : (barBeta N, phiFinite α N (gSeq g) (Bhat N)) ∈ s := hUV ⟨hNU, hNV⟩
      exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hst) hNs hNt
    have hmem_epi : (βStar, sInf (g '' D)) ∈
        epigraphOn (convexHull ℝ D) (convexMinorant D g) := by
      refine (isClosed_epigraphOn_convexMinorant hD hg).mem_of_mapClusterPt hpair_clus
        (Eventually.of_forall fun N ↦ mem_epigraphOn_iff.mpr ?_)
      exact ⟨subset_convexHull ℝ D (hbar_mem N),
        convexMinorant_sum_kernelFinite_smul_le_phiFinite hα0 hD hD_conv hg N (hBhat N)⟩
    rcases mem_epigraphOn_iff.mp hmem_epi with ⟨hβ_hull, hcm_le⟩
    rw [hD_conv.convexHull_eq] at hβ_hull
    have hbdd : BddBelow (g '' D) := hg.lowerSemicontinuousOn.bddBelow_of_isCompact hD
    refine mem_argminOn_iff.mpr ⟨hβ_hull, fun y hyD ↦ hcm_le.trans ?_⟩
    exact le_convexMinorant_of_convexOn hD_conv (convexOn_const (sInf (g '' D)) hD_conv)
      (fun z hz ↦ csInf_le hbdd (mem_image_of_mem g hz)) hyD
  refine ⟨hclus_mem, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hfreq : ∃ᶠ N in atTop,
      ε ≤ Metric.infDist (barBeta N) (argminOn D (convexMinorant D g)) := by
    rw [Filter.frequently_atTop]
    intro N₀
    rcases hnot N₀ with ⟨N, hNN₀, hge⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hge
    exact ⟨N, hNN₀, hge⟩
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨βStar, _, ψ, hψ_mono, hψ_lim⟩ := hD.tendsto_subseq (fun k ↦ hbar_mem (φ k))
  have hβ_clus : MapClusterPt βStar atTop barBeta :=
    MapClusterPt.of_comp (hφ_mono.comp hψ_mono).tendsto_atTop hψ_lim.mapClusterPt
  have hβ_arg : βStar ∈ argminOn D (convexMinorant D g) := hclus_mem βStar hβ_clus
  have hdist_lim : Tendsto
      (fun k ↦ Metric.infDist (barBeta (φ (ψ k))) (argminOn D (convexMinorant D g)))
      atTop (𝓝 0) := by
    rw [← Metric.infDist_zero_of_mem hβ_arg]
    exact ((Metric.continuous_infDist_pt (argminOn D (convexMinorant D g))).tendsto βStar).comp
      hψ_lim
  obtain ⟨k, hk⟩ := (hdist_lim.eventually (gt_mem_nhds hε)).exists
  exact (hk.not_ge (hφ_ge (ψ k)))

private lemma exists_pos_infDist_lt_of_convexMinorant_lt
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D) (hD_conv : Convex ℝ D)
    {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ContinuousOn g D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β ∈ D, convexMinorant D g β < sInf (g '' D) + δ →
      Metric.infDist β (argminOn D (convexMinorant D g)) < ε := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ β ∈ D,
      convexMinorant D g β < sInf (g '' D) + 1 / ((k : ℝ) + 1) ∧
        ε ≤ Metric.infDist β (argminOn D (convexMinorant D g)) :=
    fun k ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  choose β hβD hβval hβdist using hseq
  obtain ⟨βStar, hβStarD, φ, hφ_mono, hφ_lim⟩ := hD.tendsto_subseq hβD
  have hinv_lim : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    have hnat : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hnat
  have hpair_lim :
      Tendsto (fun k : ℕ ↦ (β (φ k), sInf (g '' D) + 1 / ((φ k : ℝ) + 1))) atTop
        (𝓝 (βStar, sInf (g '' D))) := by
    simpa using hφ_lim.prodMk_nhds (tendsto_const_nhds.add hinv_lim)
  have hmem_epi : (βStar, sInf (g '' D)) ∈ epigraphOn (convexHull ℝ D) (convexMinorant D g) := by
    refine (isClosed_epigraphOn_convexMinorant hD hg).mem_of_tendsto hpair_lim
      (Filter.Eventually.of_forall fun k ↦ mem_epigraphOn_iff.mpr ?_)
    exact ⟨subset_convexHull ℝ D (hβD (φ k)), (hβval (φ k)).le⟩
  rcases mem_epigraphOn_iff.mp hmem_epi with ⟨_, hcm_le⟩
  have hbdd : BddBelow (g '' D) := hg.lowerSemicontinuousOn.bddBelow_of_isCompact hD
  have hβStar_arg : βStar ∈ argminOn D (convexMinorant D g) := by
    refine mem_argminOn_iff.mpr ⟨hβStarD, fun y hyD ↦ hcm_le.trans ?_⟩
    exact le_convexMinorant_of_convexOn hD_conv (convexOn_const (sInf (g '' D)) hD_conv)
      (fun z hz ↦ csInf_le hbdd (mem_image_of_mem g hz)) hyD
  have hdist_lim :
      Tendsto (fun k : ℕ ↦ Metric.infDist (β (φ k)) (argminOn D (convexMinorant D g))) atTop
        (𝓝 0) := by
    rw [← Metric.infDist_zero_of_mem hβStar_arg]
    exact ((Metric.continuous_infDist_pt (argminOn D (convexMinorant D g))).tendsto βStar).comp
      hφ_lim
  have hle : ε ≤ 0 := ge_of_tendsto hdist_lim (Filter.Eventually.of_forall fun k ↦ hβdist (φ k))
  linarith

/-- **Double-Limit Convergence of Asymptotically Optimal Finite-Width Configurations**:
for compact convex $D$, continuous $g$ on $D$, and any family
$\widehat{\beta}^{\alpha, N}$ on $D$ ($\alpha \in (0, 1)$, $N \ge 1$) whose finite-width
objectives satisfy $\lim_{N \to \infty} \Phi_N^\alpha(\widehat{\beta}^{\alpha, N}) = L(\alpha)$
and $\lim_{\alpha \uparrow 1^-} L(\alpha) = \inf_D g$, the kernel-weighted averages
$\bar{\beta}^{\alpha, N} = \sum_{i=-N}^N K_N^\alpha(i) \widehat{\beta}_i^{\alpha, N}$ satisfy
the double limit $\lim_{\alpha \uparrow 1^-} \lim_{N \to \infty}
\mathrm{dist}(\bar{\beta}^{\alpha, N}, \mathrm{Argmin}_D(g_*)) = 0$, both in iterated
filter form and via $\limsup_{N \to \infty}$. -/
theorem theorem_4_5_approx_minimizers_double_limit
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D) (hD_conv : Convex ℝ D)
    {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ContinuousOn g D)
    {Bhat : ℝ → ℕ → ℤ → EuclideanSpace ℝ (Fin p)}
    (hBhat : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N → IsFiniteParamConfigOn D N (Bhat α N))
    {L : ℝ → ℝ}
    (hinner : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun N : ℕ ↦ phiFinite α N (gSeq g) (Bhat α N)) atTop (𝓝 (L α)))
    (houter : Tendsto L (𝓝[<] 1) (𝓝 (sInf (g '' D)))) :
    let barBeta (α : ℝ) (N : ℕ) := ∑ i ∈ symmIcc N, kernelFinite α N i • Bhat α N i
    (∀ ε : ℝ, 0 < ε → ∀ᶠ α in 𝓝[<] 1, ∀ᶠ N in atTop,
        Metric.infDist (barBeta α N) (argminOn D (convexMinorant D g)) < ε) ∧
      Tendsto
        (fun α : ℝ ↦ limsup
          (fun N : ℕ ↦ Metric.infDist (barBeta α N) (argminOn D (convexMinorant D g))) atTop)
        (𝓝[<] 1) (𝓝 0) := by
  intro barBeta
  have hiter : ∀ ε : ℝ, 0 < ε → ∀ᶠ α in 𝓝[<] 1, ∀ᶠ N in atTop,
      Metric.infDist (barBeta α N) (argminOn D (convexMinorant D g)) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_imp⟩ := exists_pos_infDist_lt_of_convexMinorant_lt hD hD_conv hg hε
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
      houter.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hδ)))] with α hα hLα
    filter_upwards [eventually_ge_atTop 1,
      (hinner α hα).eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hδ)))] with N hN hphi
    have hbarD : barBeta α N ∈ D :=
      hD_conv.sum_mem (fun i _ ↦ kernelFinite_nonneg hα.1.le N i) (sum_kernelFinite hα.1.le N)
        (fun i hi ↦ isFiniteParamConfigOn_iff.mp (hBhat α hα N hN) i hi)
    have hcm_le : convexMinorant D g (barBeta α N) ≤ phiFinite α N (gSeq g) (Bhat α N) :=
      convexMinorant_sum_kernelFinite_smul_le_phiFinite hα.1.le hD hD_conv hg N (hBhat α hα N hN)
    exact hδ_imp (barBeta α N) hbarD (by linarith)
  refine ⟨hiter, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hiter (ε / 2) (half_pos hε)] with α hα
  have hge : ∀ᶠ N in atTop,
      (0 : ℝ) ≤ Metric.infDist (barBeta α N) (argminOn D (convexMinorant D g)) :=
    Filter.Eventually.of_forall fun _ ↦ Metric.infDist_nonneg
  have hle : ∀ᶠ N in atTop,
      Metric.infDist (barBeta α N) (argminOn D (convexMinorant D g)) ≤ ε / 2 :=
    hα.mono fun _ h ↦ h.le
  have hcobdd :
      IsCoboundedUnder (· ≤ ·) atTop
        (fun N : ℕ ↦ Metric.infDist (barBeta α N) (argminOn D (convexMinorant D g))) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop hge
  have hbdd :
      IsBoundedUnder (· ≤ ·) atTop
        (fun N : ℕ ↦ Metric.infDist (barBeta α N) (argminOn D (convexMinorant D g))) :=
    ⟨ε / 2, eventually_map.mpr hle⟩
  have hls_nonneg :
      0 ≤ limsup
        (fun N : ℕ ↦ Metric.infDist (barBeta α N) (argminOn D (convexMinorant D g))) atTop :=
    le_limsup_of_le hbdd fun b hb ↦ by
      obtain ⟨N, hN⟩ := (hb.and hge).exists
      exact hN.2.trans hN.1
  have hls_le :
      limsup
        (fun N : ℕ ↦ Metric.infDist (barBeta α N) (argminOn D (convexMinorant D g))) atTop ≤
          ε / 2 :=
    limsup_le_of_le hcobdd hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hls_nonneg]
  linarith

/-- **Surjective Realization of Every Point of $\mathrm{Argmin}_D(g_*)$**. -/
theorem theorem_4_5_realization_of_mem_argmin_convexMinorant
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D) (hD_ne : D.Nonempty)
    (hD_conv : Convex ℝ D) {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ContinuousOn g D)
    {βStar : EuclideanSpace ℝ (Fin p)} (hβStar : βStar ∈ argminOn D (convexMinorant D g)) :
    ∃ B : ℤ → EuclideanSpace ℝ (Fin p),
      (∀ i : ℤ, B i ∈ argminOn D g) ∧
      (∀ α : ℝ, 0 < α → ∀ N : ℕ,
        B ∈ argminOn {B' | IsFiniteParamConfigOn D N B'} (phiFinite α N (gSeq g))) ∧
      Tendsto (symmCesaroMean B) atTop (𝓝 βStar) ∧
      ∀ j : Fin p,
        Tendsto (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i * B i j) (𝓝[<] 1) (𝓝 (βStar j)) := by
  have hch : βStar ∈ convexHull ℝ (argminOn D g) := by
    rwa [argminOn_convexMinorant_eq_convexHull hD hD_conv hg] at hβStar
  obtain ⟨B, hBarg, hBces⟩ :=
    convexHull_subset_setOf_exists_symmCesaroMean_tendsto (argminOn D g) hch
  obtain ⟨M, hM⟩ := hD.isBounded.exists_norm_le
  refine ⟨B, hBarg, fun α hα0 N ↦ (mem_argminOn_phiFinite_gSeq_iff hα0 hD hD_ne hg N).mpr
    ⟨isFiniteParamConfigOn_iff.mpr fun i _ ↦ (mem_argminOn_iff.mp (hBarg i)).1,
      fun i _ ↦ hBarg i⟩, hBces, fun j ↦ ?_⟩
  have hcoord_bdd : ∀ i : ℤ, |B i j| ≤ M := fun i ↦ by
    have hle : |B i j| ≤ ‖B i‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (B i) j
    exact hle.trans (hM (B i) (mem_argminOn_iff.mp (hBarg i)).1)
  have hproj_cont : Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ x j) :=
    (EuclideanSpace.proj j).continuous
  have hcoord_ces : Tendsto (symmCesaroMean (fun i ↦ B i j)) atTop (𝓝 (βStar j)) := by
    refine ((hproj_cont.tendsto βStar).comp hBces).congr fun N ↦ ?_
    have hsum_proj : (∑ i ∈ symmIcc N, B i) j = ∑ i ∈ symmIcc N, B i j :=
      map_sum (EuclideanSpace.proj j) B (symmIcc N)
    simp [Function.comp, symmCesaroMean_def, PiLp.smul_apply, hsum_proj]
  exact tendsto_tsum_kernelInfinite_mul_of_tendsto_symmCesaroMean hcoord_bdd hcoord_ces

/-- **Asymptotic Optimality Transfer via Epigraph Cesàro Convergence**. -/
theorem theorem_4_5_asymptotic_optimality_transfer
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D) (hD_conv : Convex ℝ D)
    {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ContinuousOn g D)
    {B : ℤ → EuclideanSpace ℝ (Fin p)} (hB : IsParamConfigOn D B)
    {βStar : EuclideanSpace ℝ (Fin p)} (hβ : Tendsto (symmCesaroMean B) atTop (𝓝 βStar))
    {ellStar : ℝ} (hgB : Tendsto (symmCesaroMean (fun i ↦ g (B i))) atTop (𝓝 ellStar)) :
    βStar ∈ D ∧
      convexMinorant D g βStar ≤ ellStar ∧
      Tendsto (fun α : ℝ ↦ phiInfinite α (gSeq g) B) (𝓝[<] 1) (𝓝 ellStar) ∧
      ((∀ y ∈ D, ellStar ≤ g y) → βStar ∈ argminOn D (convexMinorant D g)) := by
  obtain ⟨M, hM⟩ := (hD.image_of_continuousOn hg).isBounded.exists_norm_le
  have hgM : ∀ β ∈ D, |g β| ≤ M := fun β hβD ↦ by
    simpa only [Real.norm_eq_abs] using hM (g β) (mem_image_of_mem g hβD)
  have hup : ∀ β ∈ D, g β ≤ M := fun β hβD ↦ (le_abs_self _).trans (hgM β hβD)
  have hprod : Tendsto (symmCesaroMean (fun i ↦ (B i, g (B i)))) atTop (𝓝 (βStar, ellStar)) :=
    (hβ.prodMk_nhds hgB).congr fun N ↦ (symmCesaroMean_prod_mk B (fun i ↦ g (B i)) N).symm
  have hmem_epi : (βStar, ellStar) ∈ truncatedEpigraph D (convexMinorant D g) M :=
    (mem_truncatedEpigraph_convexMinorant_iff_exists_symmCesaro_tendsto hD hD_conv hg hup).mpr
      ⟨fun i ↦ (B i, g (B i)),
        fun i ↦ mem_truncatedEpigraph_iff.mpr
          ⟨isParamConfigOn_iff.mp hB i, le_rfl, hup (B i) (isParamConfigOn_iff.mp hB i)⟩,
        hprod⟩
  rcases mem_truncatedEpigraph_iff.mp hmem_epi with ⟨hβStarD, hcm_le, _⟩
  refine ⟨hβStarD, hcm_le,
    (lemma_4_4_prescribed_tauberian (q := gSeq g) (fun _ β hβD ↦ hgM β hβD) hB hgB).2,
    fun hopt ↦ mem_argminOn_iff.mpr ⟨hβStarD, fun y hyD ↦ hcm_le.trans ?_⟩⟩
  exact le_convexMinorant_of_convexOn hD_conv (convexOn_const ellStar hD_conv)
    (fun z hz ↦ hopt z hz) hyD

/-- **Joint Non-Vacuity Benchmark Witness (Non-Convex Double-Well Objective)**:
on the compact convex domain $D = [-1, 1] \subset \mathbb{R}^1$, $g(\beta) = (\beta_0^2 - 1)^2$
attains its global minimum $0$ at $\pm 1$ while $0 \in D \setminus \mathrm{Argmin}_D(g)$ has
$g(0) = 1$, yet $0 \in \mathrm{Argmin}_D(g_*)$ with $g_*(0) = 0 < g(0) = 1$. -/
theorem nonvacuity_double_well_witness :
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {β | β 0 ∈ Set.Icc (-1 : ℝ) 1}
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun β ↦ ((β 0) ^ 2 - 1) ^ 2
    let βPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let βNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    IsCompact D ∧ Convex ℝ D ∧ D.Nonempty ∧ ContinuousOn g D ∧
      βPos ∈ argminOn D g ∧ βNeg ∈ argminOn D g ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ D ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∉ argminOn D g ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ argminOn D (convexMinorant D g) ∧
      convexMinorant D g 0 = 0 ∧ g 0 = 1 := by
  intro D g βPos βNeg
  have hD_compact : IsCompact D := by
    have hEq : D = (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Set.Icc (-1 : ℝ) 1 := by
      ext β
      simp only [D, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hβ; refine ⟨β 0, hβ, ?_⟩; ext i; fin_cases i; rfl
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [hEq]
    refine isCompact_Icc.image ?_
    exact (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun _ ↦ continuous_id)
  have hD_conv : Convex ℝ D := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    change -1 ≤ a * x 0 + b * y 0 ∧ a * x 0 + b * y 0 ≤ 1
    constructor <;> nlinarith
  have h0D : (0 : EuclideanSpace ℝ (Fin 1)) ∈ D := ⟨by norm_num, by norm_num⟩
  have hPosD : βPos ∈ D := ⟨by dsimp [βPos]; norm_num, by dsimp [βPos]; norm_num⟩
  have hNegD : βNeg ∈ D := ⟨by dsimp [βNeg]; norm_num, by dsimp [βNeg]; norm_num⟩
  have hg_cont : Continuous g := by
    have h0 : Continuous (fun β : EuclideanSpace ℝ (Fin 1) ↦ β 0) :=
      (EuclideanSpace.proj 0).continuous
    fun_prop
  have hPos_arg : βPos ∈ argminOn D g :=
    mem_argminOn_iff.mpr ⟨hPosD, fun y _ ↦ by dsimp [g, βPos]; norm_num; positivity⟩
  have hNeg_arg : βNeg ∈ argminOn D g :=
    mem_argminOn_iff.mpr ⟨hNegD, fun y _ ↦ by dsimp [g, βNeg]; norm_num; positivity⟩
  have hg0 : g 0 = 1 := by dsimp [g]; norm_num
  have h0_not_arg : (0 : EuclideanSpace ℝ (Fin 1)) ∉ argminOn D g := by
    intro hmem
    have hle := (mem_argminOn_iff.mp hmem).2 βPos hPosD; dsimp [g, βPos] at hle; norm_num at hle
  have hPos_carg := argminOn_subset_argminOn_convexMinorant hD_conv g hPos_arg
  have hNeg_carg := argminOn_subset_argminOn_convexMinorant hD_conv g hNeg_arg
  have hb : BddBelow (g '' D) := ⟨0, by rintro _ ⟨y, _, rfl⟩; positivity⟩
  have h0_comb : (1 / 2 : ℝ) • βPos + (1 / 2 : ℝ) • βNeg = 0 := by
    ext i; fin_cases i; dsimp [βPos, βNeg]; norm_num
  have h0_carg : (0 : EuclideanSpace ℝ (Fin 1)) ∈ argminOn D (convexMinorant D g) := by
    rw [← h0_comb]
    exact (convex_argminOn_of_convexOn (convexOn_convexMinorant hD_conv hb))
      hPos_carg hNeg_carg (by norm_num) (by norm_num) (by norm_num)
  have hcm0 : convexMinorant D g 0 = 0 := by
    have heq := argminOn_eq_of_mem h0_carg hPos_carg
    rw [convexMinorant_eq_of_mem_argminOn hD_conv hPos_arg] at heq
    exact heq.trans (by dsimp [g, βPos]; norm_num)
  exact ⟨hD_compact, hD_conv, ⟨0, h0D⟩, hg_cont.continuousOn, hPos_arg, hNeg_arg, h0D, h0_not_arg,
    h0_carg, hcm0, hg0⟩

end Papers.arxiv_2507_01044
