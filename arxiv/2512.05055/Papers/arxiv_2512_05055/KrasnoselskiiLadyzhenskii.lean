module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "A Nehari
   manifold method for nonvariational problems", arXiv:2512.05055,
   https://arxiv.org/abs/2512.05055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2512_05055.NonlinearAlternative

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-!
# Section 1: Krasnoselskii–Ladyzhenskii Theorem in Cones and Birkhoff–Kellogg Theorem

This module formalizes the Krasnoselskii–Ladyzhenskii positive-eigenray theorem in cones (along
with relative and ambient cone-boundary nonemptiness, pointed-cone specializations, the
Birkhoff–Kellogg theorem on infinite-dimensional Banach spaces, and a finite-dimensional sharpness
counterexample when $K = X$) from Section 1 of Radu Precup and Andrei Stan,
*A Nehari manifold method for nonvariational problems* (`arXiv:2512.05055`), proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.05055».nonempty_closure_diff_of_isNondegenerateCone`,
  `Papers.«arxiv-2512.05055».nonempty_inter_frontier_of_isNondegenerateCone`: nonemptiness of the
  relative and topological cone boundaries around the origin.
- `Papers.«arxiv-2512.05055».krasnoselskii_ladyzhenskii`,
  `Papers.«arxiv-2512.05055».krasnoselskii_ladyzhenskii_subspace`,
  `Papers.«arxiv-2512.05055».krasnoselskii_ladyzhenskii_of_pointed`,
  `Papers.«arxiv-2512.05055».krasnoselskii_ladyzhenskii_subspace_of_pointed`: Krasnoselskii and
  Ladyzhenskii positive-eigenray theorems in cones.
- `Papers.«arxiv-2512.05055».birkhoff_kellogg`: Birkhoff–Kellogg invariant-direction theorem.
- `Papers.«arxiv-2512.05055».not_krasnoselskii_ladyzhenskii_real_univ`: counterexample on
  $X = \mathbb{R}$ with $K = \mathbb{R}$, $U = (-1, 1)$, and $T(x) = -x$.

## Source correspondence

- `sn-article.tex`, lines 313–324 (`\label{tkl}`):
  `krasnoselskii_ladyzhenskii`, `krasnoselskii_ladyzhenskii_subspace`,
  `krasnoselskii_ladyzhenskii_of_pointed`, `birkhoff_kellogg`,
  `not_krasnoselskii_ladyzhenskii_real_univ`.

## Formalization notes

In `arXiv:2512.05055`, Section 2.1 (lines 359–362) defines a nondegenerate cone (wedge)
$K \subseteq X$ so as to allow $K = X$, while Section 1, Theorem 2 (`\label{tkl}`, lines 313–324)
states the Krasnoselskii–Ladyzhenskii theorem for an arbitrary cone $K \subseteq X$ without
requiring either that $K$ omit some opposite ray ($\exists v \in K,\ -v \notin K$, as holds for
every pointed cone) or that $\mathrm{span}_{\mathbb{R}}(K)$ be infinite-dimensional (as in the
classical Birkhoff–Kellogg theorem when $K = X$). On $X = \mathbb{R}$ with $K = \mathbb{R}$,
$U = (-1, 1)$, and $T(x) = -x$, all other hypotheses under the wedge convention hold, whereas
$x_0 = \lambda_0 (-x_0)$ admits no solution with $\lambda_0 > 0$ and $|x_0| = 1$
(`not_krasnoselskii_ladyzhenskii_real_univ`). Adding the sharp admissibility disjunction
`(\exists v \in K, -v \notin K) \lor \neg \mathrm{FiniteDimensional}_{\mathbb{R}}(\mathrm{span}(K))`
restores full validity across both proper wedges and infinite-dimensional subspaces.
-/

public section

namespace Papers.arxiv_2512_05055

open Filter Set Topology

/-! ### 4. Krasnoselskii–Ladyzhenskii Theorem in Cones and Sharpness Counterexample -/

/-- For any nondegenerate cone $K$ and any bounded subset $U$ containing $0$ whose trace on $K$ is
open in $K$, the set $\overline{U} \setminus U$ is nonempty. -/
theorem nonempty_closure_diff_of_isNondegenerateCone {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K U : Set X} (hK : IsNondegenerateCone K)
    (hU_open : IsOpen ((↑) ⁻¹' U : Set K)) (hU_bdd : Bornology.IsBounded U) (h0U : (0 : X) ∈ U) :
    (closure U \ U).Nonempty := by
  obtain ⟨v, hvK, hv0⟩ := hK.2.2.2
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr (mem_singleton_iff.not.mp hv0)
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall 0
  let t₁ : ℝ := (max R 0 + 1) / ‖v‖
  have ht₁_pos : 0 < t₁ := div_pos (by positivity) hv_norm
  have ht₁_notMem : t₁ • v ∉ U := fun hmem ↦ by
    have hle : ‖t₁ • v‖ ≤ R := by simpa [dist_zero_right] using hR hmem
    rw [norm_smul, Real.norm_of_nonneg ht₁_pos.le, div_mul_cancel₀ _ hv_norm.ne'] at hle
    linarith [le_max_left R 0]
  let E : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • v ∉ U}
  have hE_ne : E.Nonempty := ⟨t₁, ht₁_pos.le, ht₁_notMem⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ ht ↦ ht.1⟩
  let t₀ : ℝ := sInf E
  let rayK : ℝ → K := fun t ↦ ⟨max t 0 • v, hK.smul_mem (le_max_right _ _) hvK⟩
  have hrayK_cont : Continuous rayK :=
    ((continuous_id.max continuous_const).smul continuous_const).subtype_mk _
  have h0_nhds : rayK ⁻¹' ((↑) ⁻¹' U) ∈ 𝓝 (0 : ℝ) :=
    (hU_open.preimage hrayK_cont).mem_nhds (by simpa [rayK] using h0U)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp h0_nhds
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hδ_pos <| le_csInf hE_ne fun t ht ↦ by
    by_contra! hlt
    have hball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact hlt
    have hmem : max t 0 • v ∈ U := hδ hball
    exact ht.2 (max_eq_left ht.1 ▸ hmem)
  have hlt_mem : ∀ s : ℝ, 0 ≤ s → s < t₀ → s • v ∈ U := fun s hs_nn hs_lt ↦ by
    by_contra hsU
    exact not_lt_of_ge (csInf_le hE_bdd ⟨hs_nn, hsU⟩) hs_lt
  have hx₀_cl : t₀ • v ∈ closure U := by
    let seq : ℕ → ℝ := fun n ↦ t₀ * (1 - 1 / ((n : ℝ) + 2))
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      simp only [Function.comp_apply, one_div]
      push_cast
      ring_nf
    have hseq_tend : Tendsto seq atTop (𝓝 t₀) := by
      simpa [seq] using (tendsto_const_nhds (x := t₀)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
    refine mem_closure_of_tendsto (hseq_tend.smul (tendsto_const_nhds (x := v))) ?_
    refine Eventually.of_forall fun n ↦ hlt_mem (seq n) ?_ ?_
    · exact mul_nonneg ht₀_pos.le (sub_nonneg.mpr
        (div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) (by positivity)))
    · dsimp [seq]
      have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
  have hx₀_notU : t₀ • v ∉ U := fun hx₀U ↦ by
    have ht₀_nhds : rayK ⁻¹' ((↑) ⁻¹' U) ∈ 𝓝 t₀ :=
      (hU_open.preimage hrayK_cont).mem_nhds (by simpa [rayK, max_eq_left ht₀_pos.le] using hx₀U)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp ht₀_nhds
    let ε' : ℝ := min (ε / 2) (t₀ / 2)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε_pos) (half_pos ht₀_pos)
    have hle : t₀ + ε' ≤ t₀ := le_csInf hE_ne fun t ht ↦ by
      by_contra! hlt
      rcases lt_or_ge t t₀ with htt₀ | htt₀
      · exact ht.2 (hlt_mem t ht.1 htt₀)
      · have hball : t ∈ Metric.ball t₀ ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htt₀)]
          linarith [min_le_left (ε / 2) (t₀ / 2)]
        exact ht.2 (max_eq_left ht.1 ▸ (hε hball : max t 0 • v ∈ U))
    linarith
  exact ⟨t₀ • v, hx₀_cl, hx₀_notU⟩

/-- For any nondegenerate cone $K$ and any open bounded subset $U \subseteq X$ with $0 \in U$, the
cone-boundary intersection $K \cap \partial U$ is nonempty. -/
theorem nonempty_inter_frontier_of_isNondegenerateCone {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K U : Set X} (hK : IsNondegenerateCone K) (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (h0U : (0 : X) ∈ U) :
    (K ∩ frontier U).Nonempty := by
  have hU'_open : IsOpen ((↑) ⁻¹' (K ∩ U) : Set K) := by
    have heq : ((↑) ⁻¹' (K ∩ U) : Set K) = (↑) ⁻¹' U := by ext x; simp
    exact heq ▸ hU_open.preimage continuous_subtype_val
  obtain ⟨x₀, hx₀_cl, hx₀_not⟩ := nonempty_closure_diff_of_isNondegenerateCone hK
    hU'_open (hU_bdd.subset inter_subset_right) ⟨hK.zero_mem, h0U⟩
  have hx₀K : x₀ ∈ K := hK.isClosed.closure_subset_iff.mpr inter_subset_left hx₀_cl
  rw [frontier, hU_open.interior_eq]
  exact ⟨x₀, hx₀K, closure_mono inter_subset_right hx₀_cl, fun h ↦ hx₀_not ⟨hx₀K, h⟩⟩

/-- Existence of arbitrarily small cone perturbations $z \in K$ avoiding $-C_T$ for any compact set
$C_T \subseteq K$ whenever either $K$ omits an opposite ray or $\mathrm{span}_{\mathbb{R}}(K)$ is
infinite-dimensional. -/
private lemma exists_cone_perturbation_notMem_neg {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {K C_T : Set X} (hK : IsNondegenerateCone K)
    (hK_adm : (∃ v ∈ K, -v ∉ K) ∨ ¬ FiniteDimensional ℝ (Submodule.span ℝ K))
    (hCT_sub : C_T ⊆ K) (hCT_cpt : IsCompact C_T) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ K, ‖z‖ < ε ∧ -z ∉ C_T := by
  by_cases hex : ∃ v ∈ K, -v ∉ K
  · obtain ⟨v, hvK, hnvK⟩ := hex
    let t : ℝ := ε / (‖v‖ + 1)
    have ht_pos : 0 < t := div_pos hε (by positivity)
    refine ⟨t • v, hK.smul_mem ht_pos.le hvK, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hlt : ‖v‖ / (‖v‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith [mul_lt_mul_of_pos_left hlt hε, show ε / (‖v‖ + 1) * ‖v‖ = ε * (‖v‖ / (‖v‖ + 1))
        by ring]
    · intro hmem
      have hscale := hK.smul_mem (inv_pos.mpr ht_pos).le (hCT_sub hmem)
      rw [smul_neg, inv_smul_smul₀ ht_pos.ne'] at hscale
      exact hnvK hscale
  · have hinf : ¬ FiniteDimensional ℝ (Submodule.span ℝ K) := hK_adm.resolve_left hex
    push Not at hex
    let L : Submodule ℝ X :=
      { carrier := K
        zero_mem' := hK.zero_mem
        add_mem' := fun hx hy ↦ hK.add_mem hx hy
        smul_mem' := fun c x hx ↦ by
          rcases le_or_gt 0 c with hc | hc
          · exact hK.smul_mem hc hx
          · rw [show c • x = (-c) • (-x) by rw [smul_neg, neg_smul, neg_neg]]
            exact hK.smul_mem (by linarith) (hex x hx) }
    have hspan_eq : Submodule.span ℝ K = L :=
      le_antisymm (Submodule.span_le.mpr Subset.rfl) Submodule.subset_span
    have hL_inf : ¬ FiniteDimensional ℝ L := hspan_eq ▸ hinf
    by_contra! hall
    have himg_sub : Subtype.val '' (Metric.closedBall (0 : L) (ε / 2)) ⊆ C_T := by
      rintro _ ⟨w, hw, rfl⟩
      have hw_norm : ‖(w : X)‖ ≤ ε / 2 := by simpa [dist_zero_right] using hw
      have hneg_lt : ‖-(w : X)‖ < ε := by rw [norm_neg]; linarith
      have hmem := hall (-(w : X)) (hex w.1 w.2) hneg_lt
      rwa [neg_neg] at hmem
    have himg_eq : Subtype.val '' (Metric.closedBall (0 : L) (ε / 2)) =
        Metric.closedBall (0 : X) (ε / 2) ∩ K := by
      ext x
      simp only [mem_image, Metric.mem_closedBall, dist_zero_right, mem_inter_iff]
      exact ⟨fun ⟨w, hw, hwx⟩ ↦ ⟨hwx ▸ hw, hwx ▸ w.2⟩, fun ⟨hxδ, hxK⟩ ↦ ⟨⟨x, hxK⟩, hxδ, rfl⟩⟩
    have hcpt_ball : IsCompact (Metric.closedBall (0 : L) (ε / 2)) := by
      rw [Subtype.isCompact_iff]
      exact hCT_cpt.of_isClosed_subset (himg_eq ▸ Metric.isClosed_closedBall.inter hK.isClosed)
        himg_sub
    exact hL_inf (.of_isCompact_closedBall ℝ (half_pos hε) hcpt_ball)

/-- **Krasnoselskii–Ladyzhenskii theorem** (relatively open subspace form): let $K \subseteq X$ be a
nondegenerate cone in a real Banach space $X$ satisfying either $\exists v \in K,\ -v \notin K$ or
$\dim_{\mathbb{R}} \mathrm{span}_{\mathbb{R}}(K) = \infty$. Let $U \subseteq K$ be relatively open
in $K$, bounded, with $0 \in U$, and let $T : \overline{U} \to K$ be completely continuous on
$\overline{U}$ with $\inf_{x \in \overline{U} \setminus U} \|T(x)\| > 0$. Then there exist
$\lambda_0 > 0$ and $x_0 \in \overline{U} \setminus U$ such that $x_0 = \lambda_0 T(x_0)$. -/
theorem krasnoselskii_ladyzhenskii_subspace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K U : Set X} (hK : IsNondegenerateCone K)
    (hK_adm : (∃ v ∈ K, -v ∉ K) ∨ ¬ FiniteDimensional ℝ (Submodule.span ℝ K))
    (hUK : U ⊆ K) (hU_open : IsOpen ((↑) ⁻¹' U : Set K)) (hU_bdd : Bornology.IsBounded U)
    (h0U : (0 : X) ∈ U) {T : X → X} (hTK : MapsTo T (closure U) K)
    (hT : IsCompletelyContinuousOn T (closure U))
    (hinf : 0 < sInf ((fun x ↦ ‖T x‖) '' (closure U \ U))) :
    ∃ lam₀ > (0 : ℝ), ∃ x₀ ∈ closure U \ U, x₀ = lam₀ • T x₀ := by
  let c : ℝ := sInf ((fun x ↦ ‖T x‖) '' (closure U \ U))
  have hc_pos : 0 < c := hinf
  have hbdd_below : BddBelow ((fun x ↦ ‖T x‖) '' (closure U \ U)) :=
    ⟨0, by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _⟩
  have hc_le : ∀ x ∈ closure U \ U, c ≤ ‖T x‖ := fun x hx ↦
    csInf_le hbdd_below (mem_image_of_mem _ hx)
  have hclU_K : closure U ⊆ K := hK.isClosed.closure_subset_iff.mpr hUK
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open ⟨0, hUK h0U⟩ h0U
  have hr_le : ∀ x ∈ closure U \ U, r ≤ ‖x‖ := fun x hx ↦ by
    by_contra! hlt
    exact hx.2 (hr_ball (by simpa [Subtype.dist_eq, dist_zero_right] using hlt :
      (⟨x, hclU_K hx.1⟩ : K) ∈ Metric.ball ⟨0, hUK h0U⟩ r))
  obtain ⟨R₀, hR₀⟩ := hU_bdd.closure.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR_le : ∀ x ∈ closure U, ‖x‖ ≤ R := fun x hx ↦
    (by simpa [dist_zero_right] using hR₀ hx : ‖x‖ ≤ R₀).trans (le_max_left _ _)
  let C_T : Set X := closure (T '' closure U)
  have hCT_cpt : IsCompact C_T := hT.2 (closure U) Subset.rfl hU_bdd.closure
  have hCT_sub : C_T ⊆ K := hK.isClosed.closure_subset_iff.mpr hTK.image_subset
  have hCT_ne : C_T.Nonempty := ⟨T 0, subset_closure (mem_image_of_mem T (subset_closure h0U))⟩
  obtain ⟨B₀, hB₀⟩ := hCT_cpt.isBounded.subset_closedBall 0
  let B_T : ℝ := max B₀ 1
  have hBT_pos : 0 < B_T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hBT_le : ∀ x ∈ closure U, ‖T x‖ ≤ B_T := fun x hx ↦
    (by simpa [dist_zero_right] using hB₀ (subset_closure (mem_image_of_mem T hx)) :
      ‖T x‖ ≤ B₀).trans (le_max_left _ _)
  let N₀ : ℕ := Nat.ceil (2 / c)
  have hex_seq : ∀ k : ℕ, ∃ z ∈ K, ∃ x ∈ closure U \ U, ∃ lam > (0 : ℝ),
      ‖z‖ < 1 / ((k + N₀ : ℝ) + 1) ∧ x = lam • (T x + z) := fun k ↦ by
    obtain ⟨z, hzK, hz_norm, hnz_notMem⟩ := exists_cone_perturbation_notMem_neg hK hK_adm hCT_sub
      hCT_cpt (by positivity : 0 < 1 / ((k + N₀ : ℝ) + 1))
    let η : ℝ := Metric.infDist (-z) C_T
    have hη_pos : 0 < η := by
      by_contra! hle
      exact hnz_notMem ((isClosed_closure.mem_iff_infDist_zero hCT_ne).mpr
        (le_antisymm hle Metric.infDist_nonneg))
    have hη_le : ∀ x ∈ closure U, η ≤ ‖T x + z‖ := fun x hx ↦ by
      have hd := Metric.infDist_le_dist_of_mem (subset_closure (mem_image_of_mem T hx)) (x := -z)
      rwa [dist_comm, dist_eq_norm, sub_neg_eq_add] at hd
    let M : ℝ := (R + 1) / η
    have hM_pos : 0 < M := div_pos (by positivity) hη_pos
    let T' : X → X := fun x ↦ M • (T x + z)
    have hT'_K : MapsTo T' (closure U) K := fun x hx ↦
      hK.smul_mem hM_pos.le (hK.add_mem (hTK hx) hzK)
    have hT'_cc : IsCompletelyContinuousOn T' (closure U) := by
      rw [isCompletelyContinuousOn_iff_of_isBounded hU_bdd.closure]
      refine ⟨continuousOn_const.smul (hT.1.add continuousOn_const), ?_⟩
      let g : X → X := fun y ↦ M • (y + z)
      have hg_cpt : IsCompact (g '' C_T) :=
        hCT_cpt.image (continuous_const.smul (continuous_id.add continuous_const))
      refine hg_cpt.of_isClosed_subset isClosed_closure ?_
      rw [show T' '' closure U = g '' (T '' closure U) by rw [← image_comp]; rfl]
      exact hg_cpt.isClosed.closure_subset_iff.mpr (image_mono subset_closure)
    rcases nonlinear_alternative_closed hK.isClosed hK.convex hUK hU_open hU_bdd h0U hT'_K hT'_cc
        with ⟨x, hxcl, hfix⟩ | ⟨x, hxdiff, μ, hμ, hx_eig⟩
    · exfalso
      have hx_ge : R + 1 ≤ ‖x‖ := by
        rw [← hfix]; dsimp [T']; rw [norm_smul, Real.norm_of_nonneg hM_pos.le]
        calc
          R + 1 = (R + 1) / η * η := (div_mul_cancel₀ _ hη_pos.ne').symm
          _ ≤ M * ‖T x + z‖ := mul_le_mul_of_nonneg_left (hη_le x hxcl) hM_pos.le
      linarith [hR_le x hxcl]
    · exact ⟨z, hzK, x, hxdiff, μ * M, mul_pos hμ.1 hM_pos, hz_norm,
        by simpa [T', mul_smul] using hx_eig⟩
  choose z _ x hx_diff lam hlam_pos hz_norm hx_eq using hex_seq
  have hz_le_half : ∀ k : ℕ, ‖z k‖ ≤ c / 2 := fun k ↦ by
    have hN₀ : 2 / c ≤ (k + N₀ : ℝ) + 1 := by
      linarith [Nat.le_ceil (2 / c), show (0 : ℝ) ≤ k by positivity]
    have hinv : 1 / ((k + N₀ : ℝ) + 1) ≤ c / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [(div_le_iff₀ hc_pos).mp hN₀]
    exact (hz_norm k).le.trans hinv
  let lam_lo : ℝ := r / (B_T + c / 2)
  let lam_hi : ℝ := 2 * R / c
  have hlo_pos : 0 < lam_lo := div_pos hr_pos (by positivity)
  have hlam_mem : ∀ k : ℕ, lam k ∈ Set.Icc lam_lo lam_hi := fun k ↦ by
    have hxk_cl : x k ∈ closure U := (hx_diff k).1
    have hTz_lo : c / 2 ≤ ‖T (x k) + z k‖ := by
      have htri : ‖T (x k)‖ ≤ ‖T (x k) + z k‖ + ‖z k‖ := by
        simpa using norm_le_add_norm_add (T (x k)) (z k)
      linarith [hc_le (x k) (hx_diff k), hz_le_half k]
    have hTz_hi : ‖T (x k) + z k‖ ≤ B_T + c / 2 :=
      (norm_add_le _ _).trans (add_le_add (hBT_le (x k) hxk_cl) (hz_le_half k))
    have hxk_norm : ‖x k‖ = lam k * ‖T (x k) + z k‖ := by
      nth_rw 1 [hx_eq k]; rw [norm_smul, Real.norm_of_nonneg (hlam_pos k).le]
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, (le_div_iff₀ hc_pos).mpr ?_⟩
    · exact (hr_le (x k) (hx_diff k)).trans
        (hxk_norm.trans_le (mul_le_mul_of_nonneg_left hTz_hi (hlam_pos k).le))
    · have hle : lam k * (c / 2) ≤ R :=
        (mul_le_mul_of_nonneg_left hTz_lo (hlam_pos k).le).trans (hxk_norm.symm.trans_le
          (hR_le (x k) hxk_cl))
      linarith
  obtain ⟨y, _, φ₁, hφ₁, hTx_tend⟩ := hCT_cpt.tendsto_subseq fun k ↦
    subset_closure (mem_image_of_mem T (hx_diff k).1)
  obtain ⟨lam₀, hlam₀_mem, φ₂, hφ₂, hlam_tend⟩ :=
    isCompact_Icc.tendsto_subseq fun k ↦ hlam_mem (φ₁ k)
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hz_tend : Tendsto (fun k ↦ z (ψ k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hz_norm (ψ k)).le) ?_
    have hshift : (fun k : ℕ ↦ 1 / ((ψ k + N₀ : ℝ) + 1)) =
        (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) ∘ fun k ↦ ψ k + N₀ := by ext k; simp [Nat.cast_add]
    rw [hshift]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      ((tendsto_add_atTop_nat N₀).comp hψ.tendsto_atTop)
  have hTxψ_tend : Tendsto (fun k ↦ T (x (ψ k))) atTop (𝓝 y) := hTx_tend.comp hφ₂.tendsto_atTop
  have hxψ_tend : Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 (lam₀ • y)) := by
    rw [show (fun k ↦ x (ψ k)) = fun k ↦ lam (φ₁ (φ₂ k)) • (T (x (ψ k)) + z (ψ k)) from
      funext fun k ↦ hx_eq (ψ k)]
    simpa using hlam_tend.smul (hTxψ_tend.add hz_tend)
  let x₀ : X := lam₀ • y
  have hx₀_cl : x₀ ∈ closure U :=
    isClosed_closure.mem_of_tendsto hxψ_tend (Eventually.of_forall fun k ↦ (hx_diff (ψ k)).1)
  have hx₀_notU : x₀ ∉ U :=
    hU_open.isClosed_compl.mem_of_tendsto
      (tendsto_subtype_rng.mpr hxψ_tend : Tendsto
        (fun k ↦ (⟨x (ψ k), hclU_K (hx_diff (ψ k)).1⟩ : K)) atTop (𝓝 ⟨x₀, hclU_K hx₀_cl⟩))
      (Eventually.of_forall fun k ↦ (hx_diff (ψ k)).2)
  have hTxψ_tend' : Tendsto (fun k ↦ T (x (ψ k))) atTop (𝓝 (T x₀)) :=
    (hT.1 x₀ hx₀_cl).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxψ_tend, Eventually.of_forall fun k ↦ (hx_diff (ψ k)).1⟩)
  exact ⟨lam₀, lt_of_lt_of_le hlo_pos hlam₀_mem.1, x₀, ⟨hx₀_cl, hx₀_notU⟩,
    congrArg (lam₀ • ·) (tendsto_nhds_unique hTxψ_tend hTxψ_tend')⟩

/-- **Krasnoselskii–Ladyzhenskii theorem in cones**: let $X$ be a real Banach space, $K \subseteq X$
a nondegenerate cone satisfying either $\exists v \in K,\ -v \notin K$ or
$\dim_{\mathbb{R}} \mathrm{span}_{\mathbb{R}}(K) = \infty$, $U \subseteq X$ an open bounded set with
$0 \in U$, and $T : K \cap \overline{U} \to K$ a completely continuous operator satisfying
$\inf_{x \in K \cap \partial U} \|T(x)\| > 0$. Then there exist $\lambda_0 > 0$ and
$x_0 \in K \cap \partial U$ such that $x_0 = \lambda_0 T(x_0)$. -/
theorem krasnoselskii_ladyzhenskii {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K U : Set X} (hK : IsNondegenerateCone K)
    (hK_adm : (∃ v ∈ K, -v ∉ K) ∨ ¬ FiniteDimensional ℝ (Submodule.span ℝ K))
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (h0U : (0 : X) ∈ U) {T : X → X}
    (hTK : MapsTo T (K ∩ closure U) K) (hT : IsCompletelyContinuousOn T (K ∩ closure U))
    (hinf : 0 < sInf ((fun x ↦ ‖T x‖) '' (K ∩ frontier U))) :
    ∃ lam₀ > (0 : ℝ), ∃ x₀ ∈ K ∩ frontier U, x₀ = lam₀ • T x₀ := by
  let U' : Set X := K ∩ U
  have hU'_open : IsOpen ((↑) ⁻¹' U' : Set K) := by
    have heq : ((↑) ⁻¹' U' : Set K) = (↑) ⁻¹' U := by ext x; simp [U']
    exact heq ▸ hU_open.preimage continuous_subtype_val
  have hcl_sub : closure U' ⊆ K ∩ closure U := fun x hx ↦
    ⟨hK.isClosed.closure_subset_iff.mpr inter_subset_left hx, closure_mono inter_subset_right hx⟩
  have hdiff_sub : closure U' \ U' ⊆ K ∩ frontier U := fun x ⟨hxcl, hxnot⟩ ↦ by
    have hxKcl := hcl_sub hxcl
    rw [frontier, hU_open.interior_eq]
    exact ⟨hxKcl.1, hxKcl.2, fun hxU ↦ hxnot ⟨hxKcl.1, hxU⟩⟩
  have hdiff_ne : (closure U' \ U').Nonempty :=
    nonempty_closure_diff_of_isNondegenerateCone hK hU'_open
      (hU_bdd.subset inter_subset_right) ⟨hK.zero_mem, h0U⟩
  have hinf' : 0 < sInf ((fun x ↦ ‖T x‖) '' (closure U' \ U')) :=
    lt_of_lt_of_le hinf (csInf_le_csInf ⟨0, by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _⟩
      (hdiff_ne.image _) (image_mono hdiff_sub))
  obtain ⟨lam₀, hlam₀, x₀, hx₀, hx₀_eq⟩ := krasnoselskii_ladyzhenskii_subspace hK hK_adm
    inter_subset_left hU'_open (hU_bdd.subset inter_subset_right) ⟨hK.zero_mem, h0U⟩
    (hTK.mono_left hcl_sub) (hT.mono hcl_sub) hinf'
  exact ⟨lam₀, hlam₀, x₀, hdiff_sub hx₀, hx₀_eq⟩

/-- **Krasnoselskii–Ladyzhenskii theorem for pointed cones**: specialization of
`krasnoselskii_ladyzhenskii` when $K \cap (-K) = \{0\}$, valid in every dimension. -/
theorem krasnoselskii_ladyzhenskii_of_pointed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K U : Set X} (hK : IsNondegenerateCone K)
    (hpointed : ∀ x ∈ K, -x ∈ K → x = 0) (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (h0U : (0 : X) ∈ U) {T : X → X} (hTK : MapsTo T (K ∩ closure U) K)
    (hT : IsCompletelyContinuousOn T (K ∩ closure U))
    (hinf : 0 < sInf ((fun x ↦ ‖T x‖) '' (K ∩ frontier U))) :
    ∃ lam₀ > (0 : ℝ), ∃ x₀ ∈ K ∩ frontier U, x₀ = lam₀ • T x₀ := by
  obtain ⟨v, hvK, hv0⟩ := hK.2.2.2
  exact krasnoselskii_ladyzhenskii hK (Or.inl ⟨v, hvK, fun hnv ↦ hv0 (hpointed v hvK hnv)⟩)
    hU_open hU_bdd h0U hTK hT hinf

/-- **Krasnoselskii–Ladyzhenskii subspace theorem for pointed cones**: specialization of
`krasnoselskii_ladyzhenskii_subspace` when $K \cap (-K) = \{0\}$, valid in every dimension. -/
theorem krasnoselskii_ladyzhenskii_subspace_of_pointed {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {K U : Set X} (hK : IsNondegenerateCone K)
    (hpointed : ∀ x ∈ K, -x ∈ K → x = 0) (hUK : U ⊆ K)
    (hU_open : IsOpen ((↑) ⁻¹' U : Set K)) (hU_bdd : Bornology.IsBounded U)
    (h0U : (0 : X) ∈ U) {T : X → X} (hTK : MapsTo T (closure U) K)
    (hT : IsCompletelyContinuousOn T (closure U))
    (hinf : 0 < sInf ((fun x ↦ ‖T x‖) '' (closure U \ U))) :
    ∃ lam₀ > (0 : ℝ), ∃ x₀ ∈ closure U \ U, x₀ = lam₀ • T x₀ := by
  obtain ⟨v, hvK, hv0⟩ := hK.2.2.2
  exact krasnoselskii_ladyzhenskii_subspace hK
    (Or.inl ⟨v, hvK, fun hnv ↦ hv0 (hpointed v hvK hnv)⟩) hUK hU_open hU_bdd h0U hTK hT hinf

/-- **Birkhoff–Kellogg invariant-direction theorem**: on an infinite-dimensional real Banach space
$X$, every completely continuous operator $T : \overline{U} \to X$ on the closure of an open bounded
neighborhood $U$ of $0$ with $\inf_{x \in \partial U} \|T(x)\| > 0$ admits $\lambda_0 > 0$ and
$x_0 \in \partial U$ satisfying $x_0 = \lambda_0 T(x_0)$. -/
theorem birkhoff_kellogg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX_inf : ¬ FiniteDimensional ℝ X) {U : Set X} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (h0U : (0 : X) ∈ U) {T : X → X}
    (hT : IsCompletelyContinuousOn T (closure U))
    (hinf : 0 < sInf ((fun x ↦ ‖T x‖) '' frontier U)) :
    ∃ lam₀ > (0 : ℝ), ∃ x₀ ∈ frontier U, x₀ = lam₀ • T x₀ := by
  have : Nontrivial X := by by_contra! hsub; exact hX_inf inferInstance
  have hspan_inf : ¬ FiniteDimensional ℝ (Submodule.span ℝ (Set.univ : Set X)) := by
    rw [Submodule.span_univ]
    exact fun _ ↦ hX_inf (Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl))
  obtain ⟨lam₀, hlam₀, x₀, hx₀, hx₀_eq⟩ := krasnoselskii_ladyzhenskii isNondegenerateCone_univ
    (Or.inr hspan_inf) hU_open hU_bdd h0U (mapsTo_univ _ _)
    (by simpa using hT) (by simpa using hinf)
  exact ⟨lam₀, hlam₀, x₀, hx₀.2, hx₀_eq⟩

/-- **Finite-dimensional counterexample when $K = X$**: on $X = \mathbb{R}$ with $K = \mathbb{R}$,
$U = (-1, 1)$, and $T(x) = -x$, all other hypotheses of the Krasnoselskii–Ladyzhenskii cone theorem
under the wedge convention hold, yet no $\lambda_0 > 0$ and $x_0 \in \partial U$ satisfy
$x_0 = \lambda_0 (-x_0)$. -/
theorem not_krasnoselskii_ladyzhenskii_real_univ :
    IsNondegenerateCone (Set.univ : Set ℝ) ∧
      IsOpen (Metric.ball (0 : ℝ) 1) ∧
      Bornology.IsBounded (Metric.ball (0 : ℝ) 1) ∧
      (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 ∧
      MapsTo (fun x : ℝ ↦ -x) ((Set.univ : Set ℝ) ∩ closure (Metric.ball (0 : ℝ) 1)) Set.univ ∧
      IsCompletelyContinuousOn (fun x : ℝ ↦ -x)
        ((Set.univ : Set ℝ) ∩ closure (Metric.ball (0 : ℝ) 1)) ∧
      0 < sInf ((fun x : ℝ ↦ ‖-x‖) '' ((Set.univ : Set ℝ) ∩ frontier (Metric.ball (0 : ℝ) 1))) ∧
      ¬ ∃ lam₀ > (0 : ℝ),
        ∃ x₀ ∈ (Set.univ : Set ℝ) ∩ frontier (Metric.ball (0 : ℝ) 1),
          x₀ = lam₀ • (-x₀) := by
  refine ⟨isNondegenerateCone_univ, Metric.isOpen_ball, Metric.isBounded_ball,
    Metric.mem_ball_self zero_lt_one, mapsTo_univ _ _, ?_, ?_, ?_⟩
  · exact ⟨continuous_neg.continuousOn, fun B _ hB ↦ Metric.isCompact_of_isClosed_isBounded
      isClosed_closure (LipschitzWith.id.neg.isBounded_image hB).closure⟩
  · rw [univ_inter, frontier_ball (0 : ℝ) one_ne_zero]
    have himg : (fun x : ℝ ↦ ‖-x‖) '' Metric.sphere (0 : ℝ) 1 = {1} := by
      ext y
      simp only [mem_image, Metric.mem_sphere, dist_zero_right, norm_neg, mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy.symm.trans hx, fun hy ↦ ⟨1, by simp, by norm_num [hy]⟩⟩
    rw [himg, csInf_singleton]
    exact zero_lt_one
  · rintro ⟨lam₀, hlam₀, x₀, ⟨-, hx₀_fr⟩, hx₀_eq⟩
    rw [frontier_ball (0 : ℝ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx₀_fr
    rw [smul_eq_mul, mul_neg] at hx₀_eq
    have hx₀_zero : x₀ = 0 :=
      (mul_eq_zero.mp (by linarith : (1 + lam₀) * x₀ = 0)).resolve_left (by linarith)
    simp [hx₀_zero] at hx₀_fr

end Papers.arxiv_2512_05055
