module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Białożyt, "Medial Axis in
   Pseudo-Euclidean Spaces", arXiv:2502.06746, https://arxiv.org/abs/2502.06746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06746.CentralSet
public import Papers.arxiv_2502_06746.RegularityAndNash

import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Kuratowski Lower Semicontinuity of Medial Axes

Formalizes Theorem 5.4 (`L341-360`) of Adam Białożyt, *Medial Axis in Pseudo-Euclidean Spaces*
(`arXiv:2502.06746v1`, `main.tex`), under standard Lean axioms:

1. **Sequential Kuratowski lower semicontinuity** (`medialAxis_subset_seqSetLiminf`): if $X_n$
   are closed $L$-pseudo-Lipschitz sets ($L < 1$) with $X_n \xrightarrow{K} X_0$, then
   $M_{X_0} \subseteq \liminf_{n \to \infty} M_{X_n}$. Closedness and $L$-pseudo-Lipschitzness of
   $X_0$ follow automatically, and the case $X_0 = \emptyset$ holds trivially since
   $M_\emptyset = \emptyset$.
2. **Parameter-family corollary** (`medialAxis_subset_filterLiminf`): the corresponding
   inclusion along `𝓝[T \ {0}] 0` for $T \subseteq \mathbb{R}$ with
   $0 \in \overline{T \setminus \{0\}}$, deduced by sequential extraction.

## Source correspondence

- `main.tex`:
  - Section 5, Theorem 5.4 (`L341-360`): `medialAxis_subset_seqSetLiminf`,
    `medialAxis_subset_filterLiminf`.

## Formalization Notes

None (Theorem 5.4 holds under its stated hypotheses; in particular, `X₀.Nonempty` and
`IsClosed X₀` are not required as extra assumptions).
-/

public section

namespace Papers.arxiv_2502_06746

open Filter Set Topology
open scoped Topology

section KuratowskiMedialAxis

private lemma kuratowski_comp_strictMono {α : Type*} [TopologicalSpace α]
    {X : ℕ → Set α} {X₀ : Set α} (hK_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf X)
    (hK_sup : TopologicalSpace.seqSetLimsup X ⊆ X₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    X₀ ⊆ TopologicalSpace.seqSetLiminf (fun k ↦ X (φ k)) ∧
      TopologicalSpace.seqSetLimsup (fun k ↦ X (φ k)) ⊆ X₀ := by
  refine ⟨fun x hx U hU ↦ hφ.tendsto_atTop.eventually (hK_inf hx U hU), fun x hx ↦ ?_⟩
  refine hK_sup fun U hU ↦ frequently_atTop.mpr fun N ↦ ?_
  obtain ⟨k, hkN, hk⟩ := frequently_atTop.mp (hx U hU) N
  exact ⟨φ k, hkN.trans (hφ.id_le k), hk⟩

private lemma eventually_nonempty_of_subset_seqSetLiminf {α : Type*} [TopologicalSpace α]
    {X : ℕ → Set α} {X₀ : Set α} (hne0 : X₀.Nonempty)
    (hK_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf X) : ∀ᶠ n in atTop, (X n).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne0
  exact (hK_inf hx₀ univ Filter.univ_mem).mono fun _ ⟨y, _, hy⟩ ↦ ⟨y, hy⟩

private lemma bddBelow_pseudoQuad_of_closestPoints {l p : ℕ}
    {X : Set (PseudoEuclid l p)} {a y : PseudoEuclid l p} (hy : y ∈ closestPoints X a) :
    BddBelow ((fun q ↦ pseudoQuad l p (q - a)) '' X) :=
  ⟨pseudoQuad l p (y - a), by
    rintro _ ⟨q, hq, rfl⟩
    exact (mem_closestPoints_iff.mp hy).2 q hq⟩

private lemma mem_closestPoints_add_smul_of_mem_centralRaySet {l p : ℕ}
    {Y : Set (PseudoEuclid l p)} (hYac : IsAcausal Y) {a y : PseudoEuclid l p}
    (hy : y ∈ closestPoints Y a) {c s : ℝ} (hc : 0 < c) (hsc : 1 + c ≤ s) (hs_pos : 0 < s)
    (hs_mem : s ∈ centralRaySet Y y (a - y)) :
    y ∈ closestPoints Y (a + c • (a - y)) := by
  have hyY : y ∈ Y := closestPoints_subset Y a hy
  have hy_norm : y ∈ normalSet Y y := mem_normalSet_of_isAcausal hYac hyY
  have hs_norm : y + s • (a - y) ∈ normalSet Y y :=
    mem_normalSet_iff.mpr (mem_centralRaySet_iff.mp hs_mem).2
  let t : ℝ := (1 + c) / s
  have ht0 : 0 ≤ t := (div_pos (by linarith) hs_pos).le
  have ht1 : t ≤ 1 := (div_le_one hs_pos).mpr hsc
  have hconv := (convex_normalSet Y y) hy_norm hs_norm (sub_nonneg.mpr ht1) ht0
    (sub_add_cancel 1 t)
  have hts : t * s = 1 + c := by
    dsimp [t]
    field_simp [hs_pos.ne']
  have hpt : (1 - t) • y + t • (y + s • (a - y)) = a + c • (a - y) := by
    calc (1 - t) • y + t • (y + s • (a - y))
        = ((1 - t) + t) • y + (t * s) • (a - y) := by module
      _ = y + (1 + c) • (a - y) := by rw [sub_add_cancel, one_smul, hts]
      _ = a + c • (a - y) := by module
  rw [hpt] at hconv
  exact mem_normalSet_iff.mp hconv

private lemma closestPoint_mem_closestPoints_add_smul {l p : ℕ} {L : ℝ}
    {Y : Set (PseudoEuclid l p)} (hYc : IsClosed Y) (hYne : Y.Nonempty)
    (hYL : IsPseudoLipschitz L Y) (hL : L < 1) {a y : PseudoEuclid l p} {r R₁ : ℝ}
    (hr : 0 < r) (hR₁ : 0 < R₁) (hdisj : Metric.ball a r ∩ medialAxis Y = ∅)
    (hy : y ∈ closestPoints Y a) (hnorm : ‖a - y‖ ≤ R₁) :
    y ∈ closestPoints Y (a + (r / (2 * R₁)) • (a - y)) := by
  let c : ℝ := r / (2 * R₁)
  have hc : 0 < c := div_pos hr (by positivity)
  have hYac : IsAcausal Y := hYL.isAcausal hL
  have hyY : y ∈ Y := closestPoints_subset Y a hy
  have h1 : (1 : ℝ) ∈ centralRaySet Y y (a - y) := by
    rw [mem_centralRaySet_iff, one_smul, add_sub_cancel]
    exact ⟨zero_le_one, hy⟩
  by_cases hbdd : BddAbove (centralRaySet Y y (a - y))
  · let s : ℝ := centralRayRadius Y y (a - y)
    have h1s : 1 ≤ s := by
      dsimp [s]
      rw [centralRayRadius_eq_sSup_centralRaySet]
      exact le_csSup hbdd h1
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one h1s
    have hs_mem : s ∈ centralRaySet Y y (a - y) :=
      centralRayRadius_mem_centralRaySet hbdd hs_pos
    have hv_cone : a - y ∈ pseudoNormalCone Y y :=
      normalSet_sub_subset_pseudoNormalCone Y y ⟨a, mem_normalSet_iff.mpr hy, rfl⟩
    have hcent : y + s • (a - y) ∈ centralSet Y :=
      mem_centralSet_iff.mpr ⟨y, hyY, a - y, hv_cone, hbdd, hs_pos, rfl⟩
    have hcl : y + s • (a - y) ∈ closure (medialAxis Y) :=
      centralSet_subset_closure_medialAxis hYc hYne hYL hL hcent
    have hnot_ball : y + s • (a - y) ∉ Metric.ball a r := fun hball ↦ by
      obtain ⟨z, hz_ball, hz_med⟩ :=
        mem_closure_iff.mp hcl (Metric.ball a r) Metric.isOpen_ball hball
      have hz : z ∈ Metric.ball a r ∩ medialAxis Y := ⟨hz_ball, hz_med⟩
      rw [hdisj] at hz
      exact hz
    have hdist : r ≤ dist (y + s • (a - y)) a :=
      not_lt.mp (Metric.mem_ball.not.mp hnot_ball)
    have hdist_eq : dist (y + s • (a - y)) a = (s - 1) * ‖a - y‖ := by
      rw [dist_eq_norm, show y + s • (a - y) - a = (s - 1) • (a - y) by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1s)]
    have hr_le : r ≤ (s - 1) * R₁ := by
      calc r ≤ (s - 1) * ‖a - y‖ := hdist_eq ▸ hdist
        _ ≤ (s - 1) * R₁ := mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr h1s)
    have hc_le : c ≤ s - 1 := by
      have hc_le_div : c ≤ r / R₁ := div_le_div_of_nonneg_left hr.le hR₁ (by linarith)
      exact hc_le_div.trans ((div_le_iff₀ hR₁).mpr hr_le)
    exact mem_closestPoints_add_smul_of_mem_centralRaySet hYac hy hc (by linarith) hs_pos hs_mem
  · obtain ⟨s, hs_mem, hs_gt⟩ := not_bddAbove_iff.mp hbdd (1 + c)
    exact mem_closestPoints_add_smul_of_mem_centralRaySet hYac hy hc hs_gt.le
      (by linarith) hs_mem

private lemma notMem_medialAxis_of_mem_closestPoints_add_smul {l p : ℕ} {L : ℝ}
    {X₀ : Set (PseudoEuclid l p)} (hXL0 : IsPseudoLipschitz L X₀) (hL : L < 1)
    {a y : PseudoEuclid l p} {c : ℝ} (hc : 0 < c)
    (hy : y ∈ closestPoints X₀ (a + c • (a - y))) : a ∉ medialAxis X₀ := by
  let w : PseudoEuclid l p := a + c • (a - y)
  let t : ℝ := 1 / (1 + c)
  have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(div_pos zero_lt_one (by linarith)).le, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hyX₀ : y ∈ X₀ := closestPoints_subset X₀ w hy
  have hstrict := Ico_segment_subset_strictNormalSet (hXL0.isAcausal hL) hyX₀
    (mem_normalSet_iff.mpr hy) ht_Ico
  have h1c : (1 + c) ≠ 0 := by positivity
  have hcoef1 : (1 - t) - t * c = 0 := by dsimp [t]; field_simp; ring
  have hcoef2 : t * (1 + c) = 1 := by dsimp [t]; field_simp
  have ha_eq : (1 - t) • y + t • w = a := by
    calc (1 - t) • y + t • w
        = ((1 - t) - t * c) • y + (t * (1 + c)) • a := by dsimp [w]; module
      _ = a := by rw [hcoef1, zero_smul, zero_add, hcoef2, one_smul]
  rw [ha_eq, mem_strictNormalSet_iff] at hstrict
  intro ha_med
  rcases mem_medialAxis_iff.mp ha_med with ⟨x₁, hx₁, x₂, hx₂, hne⟩
  rw [hstrict, mem_singleton_iff] at hx₁ hx₂
  exact hne (hx₁.trans hx₂.symm)

private lemma medialAxis_subset_seqSetLiminf_aux {l p : ℕ} {L : ℝ}
    {X : ℕ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hclosed : ∀ n, IsClosed (X n)) (hL : L < 1) (hXL : ∀ n, IsPseudoLipschitz L (X n))
    (hK_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf X)
    (hK_sup : TopologicalSpace.seqSetLimsup X ⊆ X₀)
    (hne0 : X₀.Nonempty) (hclosed0 : IsClosed X₀) (hXL0 : IsPseudoLipschitz L X₀) :
    medialAxis X₀ ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ medialAxis (X n)) := by
  intro a ha_med
  by_contra ha_not
  rw [TopologicalSpace.mem_seqSetLiminf_iff] at ha_not
  push Not at ha_not
  obtain ⟨U, hU, hnot_ev⟩ := ha_not
  obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hfreq : ∃ᶠ n in atTop, Metric.ball a r ∩ medialAxis (X n) = ∅ :=
    hnot_ev.mono fun _ hn ↦ eq_empty_of_subset (inter_subset_inter_left _ hball_sub) hn
  obtain ⟨φ, hφ_mono, hφ_empty⟩ := extraction_of_frequently_atTop hfreq
  let Y : ℕ → Set (PseudoEuclid l p) := fun k ↦ X (φ k)
  have hYclosed : ∀ k, IsClosed (Y k) := fun k ↦ hclosed (φ k)
  have hYL : ∀ k, IsPseudoLipschitz L (Y k) := fun k ↦ hXL (φ k)
  obtain ⟨hKY_inf, hKY_sup⟩ := kuratowski_comp_strictMono hK_inf hK_sup hφ_mono
  have hYne_ev : ∀ᶠ k in atTop, (Y k).Nonempty :=
    eventually_nonempty_of_subset_seqSetLiminf hne0 hKY_inf
  obtain ⟨U₀, hU₀, N₀, R, hR_bound⟩ :=
    uniform_local_bounded_closestPoints_seq hne0 hL hYL hKY_inf a
  have haU₀ : a ∈ U₀ := mem_of_mem_nhds hU₀
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hYne_ev.and (eventually_ge_atTop N₀))
  let Z : ℕ → Set (PseudoEuclid l p) := fun k ↦ Y (k + N₁)
  have hZclosed : ∀ k, IsClosed (Z k) := fun k ↦ hYclosed (k + N₁)
  have hZL : ∀ k, IsPseudoLipschitz L (Z k) := fun k ↦ hYL (k + N₁)
  have hZne : ∀ k, (Z k).Nonempty := fun k ↦ (hN₁ (k + N₁) (Nat.le_add_left N₁ k)).1
  have hZN₀ : ∀ k, N₀ ≤ k + N₁ := fun k ↦
    (hN₁ (k + N₁) (Nat.le_add_left N₁ k)).2
  have hZdisj : ∀ k, Metric.ball a r ∩ medialAxis (Z k) = ∅ := fun k ↦ hφ_empty (k + N₁)
  obtain ⟨hKZ_inf, hKZ_sup⟩ :=
    kuratowski_comp_strictMono hKY_inf hKY_sup (fun _ _ h ↦ Nat.add_lt_add_right h N₁)
  let z : ℕ → PseudoEuclid l p := fun k ↦ closestPoint (Z k) a
  have hz_a : ∀ k, z k ∈ closestPoints (Z k) a := fun k ↦
    closestPoint_mem (nonempty_closestPoints_of_isPseudoLipschitz
      (hZclosed k) (hZne k) (hZL k) hL a)
  have hz_ball : ∀ k, z k ∈ Metric.closedBall (0 : PseudoEuclid l p) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR_bound (k + N₁) (hZN₀ k) a haU₀ (z k) (hz_a k)
  let R₁ : ℝ := ‖a‖ + |R| + 1
  have hR₁ : 0 < R₁ := by positivity
  let c : ℝ := r / (2 * R₁)
  have hc : 0 < c := div_pos hr (by positivity)
  have hz_norm_sub : ∀ k, ‖a - z k‖ ≤ R₁ := fun k ↦ by
    have hkR : ‖z k‖ ≤ R := hR_bound (k + N₁) (hZN₀ k) a haU₀ (z k) (hz_a k)
    have hle : ‖a - z k‖ ≤ ‖a‖ + ‖z k‖ := norm_sub_le a (z k)
    have habs : R ≤ |R| := le_abs_self R
    dsimp [R₁]
    linarith
  have hz_w : ∀ k, z k ∈ closestPoints (Z k) (a + c • (a - z k)) := fun k ↦
    closestPoint_mem_closestPoints_add_smul (hZclosed k) (hZne k) (hZL k) hL hr hR₁
      (hZdisj k) (hz_a k) (hz_norm_sub k)
  obtain ⟨y, _, ψ, hψ_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : PseudoEuclid l p) R).tendsto_subseq hz_ball
  have hy_a : y ∈ closestPoints X₀ a :=
    seqSetLimsup_closestPoints_subset hKZ_inf hKZ_sup a
      (TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
        ⟨ψ, fun k ↦ z (ψ k), hψ_mono, hy_lim, fun k ↦ hz_a (ψ k)⟩)
  let w : ℕ → PseudoEuclid l p := fun k ↦ a + c • (a - z (ψ k))
  let w₀ : PseudoEuclid l p := a + c • (a - y)
  have hw_lim : Tendsto w atTop (𝓝 w₀) :=
    tendsto_const_nhds.add (tendsto_const_nhds.smul (tendsto_const_nhds.sub hy_lim))
  have hq_lim : Tendsto (fun k ↦ pseudoQuad l p (z (ψ k) - w k)) atTop
      (𝓝 (pseudoQuad l p (y - w₀))) :=
    ((continuous_pseudoQuad l p).tendsto _).comp (hy_lim.sub hw_lim)
  have hd_lim : Tendsto (fun k ↦ pseudoDistSq (Z (ψ k)) (w k)) atTop
      (𝓝 (pseudoDistSq X₀ w₀)) :=
    (tendsto_pseudoDistSq_kuratowski hne0 hL hZL hKZ_inf hKZ_sup w₀).comp
      (hψ_mono.tendsto_atTop.prodMk hw_lim)
  have hq_eq_d : ∀ k, pseudoQuad l p (z (ψ k) - w k) = pseudoDistSq (Z (ψ k)) (w k) := fun k ↦
    (mem_closestPoints_iff_pseudoDistSq (closestPoints_subset _ _ (hz_w (ψ k)))
      (bddBelow_pseudoQuad_of_closestPoints (hz_w (ψ k)))).mp (hz_w (ψ k))
  have hy_q_eq : pseudoQuad l p (y - w₀) = pseudoDistSq X₀ w₀ :=
    tendsto_nhds_unique hq_lim (hd_lim.congr fun k ↦ (hq_eq_d k).symm)
  have hbdd0 : BddBelow ((fun q ↦ pseudoQuad l p (q - w₀)) '' X₀) := by
    obtain ⟨q₀, hq₀⟩ := nonempty_closestPoints_of_isPseudoLipschitz hclosed0 hne0 hXL0 hL w₀
    exact bddBelow_pseudoQuad_of_closestPoints hq₀
  have hy_w₀ : y ∈ closestPoints X₀ w₀ :=
    (mem_closestPoints_iff_pseudoDistSq (closestPoints_subset X₀ a hy_a) hbdd0).mpr hy_q_eq
  exact notMem_medialAxis_of_mem_closestPoints_add_smul hXL0 hL hc hy_w₀ ha_med

/-- Theorem 5.4 (`main.tex:341-360`, sequential form): Kuratowski lower semicontinuity of medial
axes $M_{X_0} \subseteq \liminf_{n \to \infty} M_{X_n}$ for closed $L$-pseudo-Lipschitz sets
($L < 1$). -/
theorem medialAxis_subset_seqSetLiminf {l p : ℕ} {L : ℝ}
    {X : ℕ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hclosed : ∀ n, IsClosed (X n)) (hL : L < 1) (hXL : ∀ n, IsPseudoLipschitz L (X n))
    (hK_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf X)
    (hK_sup : TopologicalSpace.seqSetLimsup X ⊆ X₀) :
    medialAxis X₀ ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ medialAxis (X n)) := by
  by_cases hne0 : X₀.Nonempty
  · exact medialAxis_subset_seqSetLiminf_aux hclosed hL hXL hK_inf hK_sup hne0
      (isClosed_of_kuratowski hK_inf hK_sup)
      (isPseudoLipschitz_of_subset_seqSetLiminf (Eventually.of_forall hXL) hK_inf)
  · intro a ha
    rcases mem_medialAxis_iff.mp ha with ⟨x, hx, _⟩
    exact absurd ⟨x, closestPoints_subset X₀ a hx⟩ hne0

/-- Theorem 5.4 (`main.tex:341-360`, parameter-family corollary): Kuratowski lower
semicontinuity of medial axes along `𝓝[T \ {0}] 0` for $T \subseteq \mathbb{R}$ with
$0 \in \overline{T \setminus \{0\}}$. -/
theorem medialAxis_subset_filterLiminf {l p : ℕ} {L : ℝ} {T : Set ℝ}
    (h0 : (0 : ℝ) ∈ closure (T \ {0}))
    {X : ℝ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hclosed : ∀ t ∈ T \ {0}, IsClosed (X t)) (hL : L < 1)
    (hXL : ∀ t ∈ T \ {0}, IsPseudoLipschitz L (X t))
    (hK_inf : ∀ x ∈ X₀, ∀ U ∈ 𝓝 x, ∀ᶠ t in 𝓝[T \ {0}] (0 : ℝ), (U ∩ X t).Nonempty)
    (hK_sup : ∀ x, (∀ U ∈ 𝓝 x, ∃ᶠ t in 𝓝[T \ {0}] (0 : ℝ), (U ∩ X t).Nonempty) → x ∈ X₀) :
    medialAxis X₀ ⊆
      {a | ∀ U ∈ 𝓝 a, ∀ᶠ t in 𝓝[T \ {0}] (0 : ℝ), (U ∩ medialAxis (X t)).Nonempty} := by
  have hXL0 : IsPseudoLipschitz L X₀ :=
    isPseudoLipschitz_of_nhdsWithin_liminf h0 hXL hK_inf
  by_cases hne0 : X₀.Nonempty
  · intro a ha_med U hU
    by_contra hnot
    have hfreq : ∃ᶠ t in 𝓝[T \ {0}] (0 : ℝ), ¬ (U ∩ medialAxis (X t)).Nonempty :=
      not_eventually.mp hnot
    have hstep : ∀ k : ℕ, ∃ t ∈ T \ {0}, dist t (0 : ℝ) < 1 / ((k : ℝ) + 1) ∧
        ¬ (U ∩ medialAxis (X t)).Nonempty := fun k ↦ by
      have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨t, ht_not, ht_mem, ht_ball⟩ :=
        (hfreq.and_eventually (eventually_mem_nhdsWithin.and
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hkpos)))).exists
      exact ⟨t, ht_mem, ht_ball, ht_not⟩
    choose t ht_mem ht_dist ht_empty using hstep
    have ht_lim0 : Tendsto t atTop (𝓝 (0 : ℝ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ (ht_dist n).trans_le ((one_div_le_one_div_of_le (by positivity)
        ?_).trans hN.le)⟩
      exact_mod_cast Nat.add_le_add_right hn 1
    have ht_lim : Tendsto t atTop (𝓝[T \ {0}] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_lim0, Eventually.of_forall ht_mem⟩
    have hK_seq_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ X (t n)) :=
      fun x hx V hV ↦ ht_lim.eventually (hK_inf x hx V hV)
    have hK_seq_sup : TopologicalSpace.seqSetLimsup (fun n ↦ X (t n)) ⊆ X₀ :=
      fun x hx ↦ hK_sup x fun V hV hev ↦
        TopologicalSpace.mem_seqSetLimsup_iff.mp hx V hV (ht_lim.eventually hev)
    have ha_seq := medialAxis_subset_seqSetLiminf_aux (fun n ↦ hclosed (t n) (ht_mem n)) hL
      (fun n ↦ hXL (t n) (ht_mem n)) hK_seq_inf hK_seq_sup hne0
      (isClosed_of_kuratowski hK_seq_inf hK_seq_sup) hXL0 ha_med
    obtain ⟨n, hn⟩ := (TopologicalSpace.mem_seqSetLiminf_iff.mp ha_seq U hU).exists
    exact ht_empty n hn
  · intro a ha
    rcases mem_medialAxis_iff.mp ha with ⟨x, hx, _⟩
    exact absurd ⟨x, closestPoints_subset X₀ a hx⟩ hne0

end KuratowskiMedialAxis

end Papers.arxiv_2502_06746
