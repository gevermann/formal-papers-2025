module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Bautista, W. Jung, C. A. Morales,
"Characterizing expansivity through C*-algebras", arXiv:2510.17255 (v1),
https://arxiv.org/abs/2510.17255. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Hyperbolic
public import Papers.arxiv_2510_17255.WanderingConstancy

import Mathlib.NumberTheory.Real.Irrational

/-!
# Finned Cat Space Ambient Geometry and Topological Properties

This module constructs `Papers.arxiv_2510_17255.FinnedCatSpace`, an infinite, compact,
connected, locally connected metric space obtained by attaching a doubly infinite sequence of
null-height triangular fins over pairwise disjoint stable eigenray arcs of Arnold's cat map on
$\mathbb{T}^2 \times \{0\}$. It also establishes the topological instances on `FinnedCatSpace` and
geometric lemmas supporting the one-sided Property `(P)` counterexample in
`Papers.arxiv_2510_17255.FinnedCatCounterexample`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_17255`:

- `catStableRay`, `catStableRay_def`, `injective_catStableRay`, `catArc`, `catArc_def`,
  `toralAuto_catMap_catArc`: the injective irrational-slope stable eigenray of Arnold's cat map
  on $\mathbb{T}^2$ and the shifted family of pairwise disjoint stable arcs.
- `finSet`, `finSet_def`, `mem_finSet_iff`, `finnedCatSet`, `finnedCatSet_def`,
  `mem_finnedCatSet_iff`, `FinnedCatSpace`, `finInterior`, `finInterior_def`, `mem_finInterior_iff`:
  triangular fins of peak height $2^{-|k|} / 2$, the ambient closed subspace carrying
  `FinnedCatSpace`, and the open positive-height fin interiors.
- `instCompactSpaceFinnedCatSpace`, `instConnectedSpaceFinnedCatSpace`,
  `instLocallyConnectedSpaceFinnedCatSpace`, `instInfiniteFinnedCatSpace`: scoped topological
  and cardinality instances on `FinnedCatSpace`.

## Source correspondence

Corresponds to `arXiv:2510.17255v1` (Section 2, lines 672–694):

- Ambient space for the counterexample to the one-sided formulation of `\label{ulrich}`:
  `Papers.arxiv_2510_17255.catStableRay`, `Papers.arxiv_2510_17255.catArc`,
  `Papers.arxiv_2510_17255.finSet`, `Papers.arxiv_2510_17255.finnedCatSet`,
  `Papers.arxiv_2510_17255.FinnedCatSpace`, and `Papers.arxiv_2510_17255.finInterior`.
-/

public section

namespace Papers.arxiv_2510_17255

open Dynamics Filter Function Metric Set
open scoped Topology

/-! ### 1. Stable eigenray and disjoint stable arcs of Arnold's cat map -/

section FinnedCatSpace

private noncomputable abbrev catAuto : EuclideanTorus 2 ≃ₜ EuclideanTorus 2 :=
  toralAuto abs_det_catMap

/-- The contracting eigenvalue $\lambda = (3 - \sqrt{5}) / 2$ of Arnold's cat map. -/
noncomputable def catLam : ℝ := (3 - Real.sqrt 5) / 2

lemma catLam_def : catLam = (3 - Real.sqrt 5) / 2 := by rfl

private lemma sqrt_five_bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

lemma catLam_bounds : 0 < catLam ∧ 2 * catLam < 1 ∧ catLam < 1 := by
  obtain ⟨hgt2, hlt3⟩ := sqrt_five_bounds
  rw [catLam_def]; exact ⟨by linarith, by linarith, by linarith⟩

lemma catStableVec_ne_zero : catStableVec ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v ↦ v.ofLp 0) h; simp [catStableVec_zero] at h0

lemma catStableVec_norm_lt_three : ‖catStableVec‖ < 3 := by
  have hsq : ‖catStableVec‖ ^ 2 < 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [catStableVec_zero, catStableVec_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sqrt_five_bounds.2, Real.sqrt_nonneg 5]
  nlinarith [norm_nonneg catStableVec]

private lemma euclideanMatrixCLM_catMap_catStableVec :
    euclideanMatrixCLM TauCeti.catMap catStableVec = catLam • catStableVec := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h00 : TauCeti.catMap 0 0 = 2 := by rw [TauCeti.catMap_def]; rfl
  have h01 : TauCeti.catMap 0 1 = 1 := by rw [TauCeti.catMap_def]; rfl
  have h10 : TauCeti.catMap 1 0 = 1 := by rw [TauCeti.catMap_def]; rfl
  have h11 : TauCeti.catMap 1 1 = 1 := by rw [TauCeti.catMap_def]; rfl
  ext i; fin_cases i
  · change (euclideanMatrixCLM TauCeti.catMap catStableVec).ofLp 0 =
      (catLam • catStableVec).ofLp 0
    simp only [euclideanMatrixCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.map_apply, h00, h01, Int.cast_ofNat, Int.cast_one,
      catStableVec_zero, catStableVec_one, PiLp.smul_apply, smul_eq_mul, catLam_def]
    ring
  · change (euclideanMatrixCLM TauCeti.catMap catStableVec).ofLp 1 =
      (catLam • catStableVec).ofLp 1
    simp only [euclideanMatrixCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.map_apply, h10, h11, Int.cast_one,
      catStableVec_zero, catStableVec_one, PiLp.smul_apply, smul_eq_mul, catLam_def]
    nlinarith [hsq]

/-- The stable eigenray $\gamma(r) = \pi_2(r \cdot v^s) \in \mathbb{T}^2$ of Arnold's cat map. -/
noncomputable def catStableRay (r : ℝ) : EuclideanTorus 2 :=
  euclideanTorusMk 2 (r • catStableVec)

lemma catStableRay_def (r : ℝ) : catStableRay r = euclideanTorusMk 2 (r • catStableVec) := by rfl

private lemma continuous_catStableRay : Continuous catStableRay :=
  (continuous_euclideanTorusMk 2).comp (continuous_id.smul continuous_const)

private lemma catAuto_catStableRay (r : ℝ) :
    catAuto (catStableRay r) = catStableRay (catLam * r) := by
  rw [catStableRay_def, catStableRay_def, toralAuto_mk, map_smul,
    euclideanMatrixCLM_catMap_catStableVec, smul_smul, mul_comm]

/-- The irrational-slope stable eigenray `Papers.arxiv_2510_17255.catStableRay` is globally
injective on $\mathbb{R}$. -/
theorem injective_catStableRay : Function.Injective catStableRay := by
  intro r₁ r₂ heq
  by_contra hne
  obtain ⟨k, hk⟩ := mem_euclideanIntLattice_iff.mp
    (sub_smul r₁ r₂ catStableVec ▸ euclideanTorusMk_eq_iff.mp heq)
  have hk0 : (k 0 : ℝ) = r₁ - r₂ := by
    simpa only [euclideanIntCastHom_apply, PiLp.smul_apply, smul_eq_mul, catStableVec_zero,
      mul_one] using congrArg (fun v ↦ v.ofLp 0) hk
  have hk1 : (k 1 : ℝ) = (k 0 : ℝ) * (-((1 + Real.sqrt 5) / 2)) := by
    simpa only [euclideanIntCastHom_apply, PiLp.smul_apply, smul_eq_mul, catStableVec_one,
      ← hk0] using congrArg (fun v ↦ v.ofLp 1) hk
  have hk0_ne : (k 0 : ℝ) ≠ 0 := hk0 ▸ sub_ne_zero.mpr hne
  have hrat : Real.sqrt 5 = (((-(2 * k 1) - k 0 : ℤ) / (k 0 : ℤ) : ℚ) : ℝ) := by
    push_cast; field_simp [hk0_ne]; linarith
  exact (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)).ne_rat _ hrat

/-- Parameterization $\beta_k(s) = \gamma((1 + s) \cdot (1 / 40) \cdot \lambda^k)$ of the $k$-th
disjoint stable arc on $\mathbb{T}^2$. -/
noncomputable def catArc (k : ℤ) (s : ℝ) : EuclideanTorus 2 :=
  catStableRay ((1 + s) * (1 / 40) * ((3 - Real.sqrt 5) / 2) ^ k)

lemma catArc_def (k : ℤ) (s : ℝ) :
    catArc k s = catStableRay ((1 + s) * (1 / 40) * ((3 - Real.sqrt 5) / 2) ^ k) := by rfl

lemma catArc_eq_catLam (k : ℤ) (s : ℝ) :
    catArc k s = catStableRay ((1 + s) * (1 / 40) * catLam ^ k) := by
  rw [catArc_def, catLam_def]

lemma continuous_catArc (k : ℤ) : Continuous (catArc k) :=
  continuous_catStableRay.comp (by fun_prop)

/-- Arnold's cat map shifts the parameterized stable arc `Papers.arxiv_2510_17255.catArc k` to
`Papers.arxiv_2510_17255.catArc (k + 1)`. -/
theorem toralAuto_catMap_catArc (k : ℤ) (s : ℝ) :
    toralAuto abs_det_catMap (catArc k s) = catArc (k + 1) s := by
  rw [catArc_eq_catLam, catArc_eq_catLam]
  change catAuto (catStableRay _) = _
  rw [catAuto_catStableRay, zpow_add_one₀ catLam_bounds.1.ne']; congr 1; ring

lemma catAuto_symm_catArc (k : ℤ) (s : ℝ) :
    (toralAuto abs_det_catMap).symm (catArc k s) = catArc (k - 1) s := by
  have h := toralAuto_catMap_catArc (k - 1) s; rw [sub_add_cancel] at h
  exact catAuto.injective ((catAuto.apply_symm_apply _).trans h.symm)

private lemma catArc_inj_of_mem_Icc {k₁ k₂ : ℤ} {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1)
    (heq : catArc k₁ s₁ = catArc k₂ s₂) : k₁ = k₂ ∧ s₁ = s₂ := by
  obtain ⟨hpos, h2lt1, hlt1⟩ := catLam_bounds
  have hk_eq : k₁ = k₂ := by
    by_contra hkne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂ s₁ s₂
    · exact this hs₂ hs₁ heq.symm (Ne.symm hkne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkne))
    have hray : (1 + s₁) * (1 / 40) * catLam ^ k₁ = (1 + s₂) * (1 / 40) * catLam ^ k₂ :=
      injective_catStableRay heq
    have hpow_le := zpow_le_zpow_right_of_le_one₀ hpos hlt1.le (by omega : k₁ + 1 ≤ k₂)
    have hpow_pos : 0 < catLam ^ k₁ := zpow_pos hpos k₁
    have hrhs_lt : (1 + s₂) * (1 / 40) * catLam ^ k₂ < (1 + s₁) * (1 / 40) * catLam ^ k₁ :=
      calc (1 + s₂) * (1 / 40) * catLam ^ k₂
          ≤ 2 * (1 / 40) * catLam ^ (k₁ + 1) := by nlinarith [hs₂.2, zpow_pos hpos k₂]
        _ = (2 * catLam) * ((1 / 40) * catLam ^ k₁) := by rw [zpow_add_one₀ hpos.ne']; ring
        _ < 1 * ((1 / 40) * catLam ^ k₁) := mul_lt_mul_of_pos_right h2lt1 (by positivity)
        _ ≤ (1 + s₁) * (1 / 40) * catLam ^ k₁ := by nlinarith [hs₁.1]
    linarith [hray]
  subst hk_eq
  have hray : (1 + s₁) * (1 / 40) * catLam ^ k₁ = (1 + s₂) * (1 / 40) * catLam ^ k₁ :=
    injective_catStableRay heq
  have hpow_ne : ((1 / 40 : ℝ) * catLam ^ k₁) ≠ 0 := by
    have : 0 < catLam ^ k₁ := zpow_pos hpos k₁; positivity
  exact ⟨rfl, by linarith [mul_right_cancel₀ hpow_ne (by simpa only [mul_assoc] using hray)]⟩

/-! ### 2. Triangular fins, `FinnedCatSpace`, and topological instances -/

/-- The $k$-th triangular fin attached over the stable arc `Papers.arxiv_2510_17255.catArc k`
inside $\mathbb{T}^2 \times \mathbb{R}$, of peak height $2^{-|k|} / 2$. -/
noncomputable def finSet (k : ℤ) : Set (EuclideanTorus 2 × ℝ) :=
  {p | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    p = (catArc k s, (2 : ℝ) ^ (-|k|) * t * min s (1 - s))}

lemma finSet_def (k : ℤ) :
    finSet k = {p | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      p = (catArc k s, (2 : ℝ) ^ (-|k|) * t * min s (1 - s))} := by rfl

@[simp, grind =]
lemma mem_finSet_iff {k : ℤ} {p : EuclideanTorus 2 × ℝ} :
    p ∈ finSet k ↔ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      p = (catArc k s, (2 : ℝ) ^ (-|k|) * t * min s (1 - s)) := Iff.rfl

/-- The ambient closed subset $\mathbb{T}^2 \times \{0\} \cup \bigcup_{k \in \mathbb{Z}}
\mathrm{finSet}(k) \subseteq \mathbb{T}^2 \times \mathbb{R}$ carrying
`Papers.arxiv_2510_17255.FinnedCatSpace`. -/
@[expose] noncomputable def finnedCatSet : Set (EuclideanTorus 2 × ℝ) :=
  (Set.univ ×ˢ {(0 : ℝ)}) ∪ ⋃ k : ℤ, finSet k

lemma finnedCatSet_def : finnedCatSet = (Set.univ ×ˢ {(0 : ℝ)}) ∪ ⋃ k : ℤ, finSet k := by rfl

@[simp, grind =]
lemma mem_finnedCatSet_iff {p : EuclideanTorus 2 × ℝ} :
    p ∈ finnedCatSet ↔ p.2 = 0 ∨ ∃ k : ℤ, p ∈ finSet k := by simp [finnedCatSet_def]

/-- The compact, connected, locally connected metric space obtained by attaching null-height
triangular fins `Papers.arxiv_2510_17255.finSet k` ($k \in \mathbb{Z}$) to
$\mathbb{T}^2 \times \{0\}$. -/
abbrev FinnedCatSpace : Type := finnedCatSet

/-- The open positive-height interior of the $k$-th fin inside
`Papers.arxiv_2510_17255.FinnedCatSpace`. -/
noncomputable def finInterior (k : ℤ) : Set FinnedCatSpace :=
  {p : FinnedCatSpace | p.1 ∈ finSet k ∧ 0 < p.1.2}

lemma finInterior_def (k : ℤ) :
    finInterior k = {p : FinnedCatSpace | p.1 ∈ finSet k ∧ 0 < p.1.2} := by rfl

@[simp, grind =]
lemma mem_finInterior_iff {k : ℤ} {p : FinnedCatSpace} :
    p ∈ finInterior k ↔ p.1 ∈ finSet k ∧ 0 < p.1.2 := Iff.rfl

/-- Continuous parameterization of the $k$-th triangular fin from $[0, 1] \times [0, 1]$. -/
noncomputable def finParam (k : ℤ) (q : unitInterval × unitInterval) :
    EuclideanTorus 2 × ℝ :=
  (catArc k q.1.1, (2 : ℝ) ^ (-|k|) * q.2.1 * min (q.1.1 : ℝ) (1 - q.1.1))

lemma finParam_def (k : ℤ) (q : unitInterval × unitInterval) :
    finParam k q = (catArc k q.1.1, (2 : ℝ) ^ (-|k|) * q.2.1 * min (q.1.1 : ℝ) (1 - q.1.1)) := by
  rfl

private lemma continuous_finParam (k : ℤ) : Continuous (finParam k) :=
  ((continuous_catArc k).comp (continuous_subtype_val.comp continuous_fst)).prodMk (by fun_prop)

lemma range_finParam_eq_finSet (k : ℤ) : Set.range (finParam k) = finSet k := by
  ext p; simp only [Set.mem_range, Prod.exists, Subtype.exists, finParam_def, mem_finSet_iff]
  exact ⟨fun ⟨s, hs, t, ht, hp⟩ ↦ ⟨s, hs, t, ht, hp.symm⟩,
    fun ⟨s, hs, t, ht, hp⟩ ↦ ⟨s, hs, t, ht, hp.symm⟩⟩

lemma isCompact_finSet (k : ℤ) : IsCompact (finSet k) :=
  range_finParam_eq_finSet k ▸ isCompact_range (continuous_finParam k)

lemma snd_mem_Icc_of_mem_finSet {k : ℤ} {p : EuclideanTorus 2 × ℝ} (hp : p ∈ finSet k) :
    0 ≤ p.2 ∧ p.2 ≤ (2 : ℝ) ^ (-|k|) := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hp
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-|k|) := zpow_pos (by norm_num) (-|k|)
  have hmin_nn : 0 ≤ min s (1 - s) := le_min hs.1 (sub_nonneg.mpr hs.2)
  have hmin_le : min s (1 - s) ≤ 1 := (min_le_left s (1 - s)).trans hs.2
  have ht0 : 0 ≤ t := ht.1; have ht1 : t ≤ 1 := ht.2
  refine ⟨mul_nonneg (mul_nonneg h2pos.le ht0) hmin_nn, ?_⟩
  calc (2 : ℝ) ^ (-|k|) * t * min s (1 - s) ≤ (2 : ℝ) ^ (-|k|) * 1 * 1 := by gcongr
    _ = (2 : ℝ) ^ (-|k|) := by ring

lemma snd_nonneg_of_mem_finnedCatSet {p : EuclideanTorus 2 × ℝ} (hp : p ∈ finnedCatSet) :
    0 ≤ p.2 := by
  rcases mem_finnedCatSet_iff.mp hp with h0 | ⟨_, hk⟩
  · rw [h0]
  · exact (snd_mem_Icc_of_mem_finSet hk).1

/-- The closed subset of $\mathbb{T}^2 \times \mathbb{R}$ obtained by retaining only the fins
indexed by $S \subseteq \mathbb{Z}$. -/
noncomputable def finnedSubfamily (S : Set ℤ) : Set (EuclideanTorus 2 × ℝ) :=
  (Set.univ ×ˢ {(0 : ℝ)}) ∪ ⋃ k ∈ S, finSet k

lemma finnedSubfamily_def (S : Set ℤ) :
    finnedSubfamily S = (Set.univ ×ˢ {(0 : ℝ)}) ∪ ⋃ k ∈ S, finSet k := by rfl

lemma isClosed_finnedSubfamily (S : Set ℤ) : IsClosed (finnedSubfamily S) := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨z, w⟩ hzw
  rcases lt_or_gt_of_ne (fun hw0 : w = 0 ↦ hzw (Or.inl ⟨trivial, hw0⟩)) with hw_neg | hw_pos
  · refine ⟨Set.univ ×ˢ Set.Iio (0 : ℝ), ?_, isOpen_univ.prod isOpen_Iio, trivial, hw_neg⟩
    rintro ⟨_, w'⟩ ⟨_, hw'_lt⟩ (⟨_, rfl⟩ | hU)
    · linarith [show (0 : ℝ) < 0 from hw'_lt]
    · obtain ⟨_, _, hk⟩ := Set.mem_iUnion₂.mp hU
      linarith [(snd_mem_Icc_of_mem_finSet hk).1, show w' < 0 from hw'_lt]
  · obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 / w) (by norm_num : (1 : ℝ) < 2)
    let F : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (· ∈ S)
    let H : Set (EuclideanTorus 2 × ℝ) := ⋃ k ∈ F, finSet k
    have hH_closed : IsClosed H :=
      F.finite_toSet.isClosed_biUnion fun k _ ↦ (isCompact_finSet k).isClosed
    have hzw_not_H : (z, w) ∉ H := fun hH ↦ by
      obtain ⟨k, hkF, hk⟩ := Set.mem_iUnion₂.mp hH
      exact hzw (Or.inr (Set.mem_iUnion₂.mpr ⟨k, (Finset.mem_filter.mp hkF).2, hk⟩))
    refine ⟨Hᶜ ∩ (Set.univ ×ˢ Set.Ioi (w / 2)), ?_,
      hH_closed.isOpen_compl.inter (isOpen_univ.prod isOpen_Ioi),
      hzw_not_H, trivial, half_lt_self hw_pos⟩
    rintro ⟨_, w'⟩ ⟨hnotH, _, hw'_gt⟩ (⟨_, rfl⟩ | hU)
    · linarith [show w / 2 < 0 from hw'_gt]
    · obtain ⟨k, hkS, hk⟩ := Set.mem_iUnion₂.mp hU
      by_cases hk_le : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)
      · exact hnotH (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨hk_le, hkS⟩, hk⟩)
      · have hK_lt : (K : ℤ) < |k| := by rwa [Finset.mem_Icc, ← abs_le, not_le] at hk_le
        have hzpow_le : (2 : ℝ) ^ (-|k|) ≤ ((2 : ℝ) ^ K)⁻¹ := by
          rw [← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hinv_lt : ((2 : ℝ) ^ K)⁻¹ < w / 2 := by
          rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith [(div_lt_iff₀ hw_pos).mp hK]
        linarith [(snd_mem_Icc_of_mem_finSet hk).2, show w / 2 < w' from hw'_gt]

/-- Compactness of `Papers.arxiv_2510_17255.FinnedCatSpace`. -/
scoped instance instCompactSpaceFinnedCatSpace : CompactSpace FinnedCatSpace := by
  refine isCompact_iff_compactSpace.mp ((isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ))
    (b := 1))).of_isClosed_subset ?_ fun p hp ↦ ⟨trivial, snd_nonneg_of_mem_finnedCatSet hp, ?_⟩)
  · have heq : finnedCatSet = finnedSubfamily Set.univ := by
      simp [finnedSubfamily_def, finnedCatSet_def]
    exact heq ▸ isClosed_finnedSubfamily Set.univ
  · rcases mem_finnedCatSet_iff.mp hp with h0 | ⟨k, hk⟩
    · rw [h0]; exact zero_le_one
    · exact (snd_mem_Icc_of_mem_finSet hk).2.trans
        (zpow_le_one_of_nonpos₀ (by norm_num) (neg_nonpos.mpr (abs_nonneg k)))

lemma disjoint_finInterior {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) :
    Disjoint (finInterior k₁) (finInterior k₂) := by
  refine Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hne ?_
  obtain ⟨s₁, hs₁, _, _, h1⟩ := hp₁.1; obtain ⟨s₂, hs₂, _, _, h2⟩ := hp₂.1
  exact (catArc_inj_of_mem_Icc hs₁ hs₂ (congrArg Prod.fst (h1.symm.trans h2))).1

lemma exists_mem_finInterior_of_pos {p : FinnedCatSpace} (hp : 0 < p.1.2) :
    ∃ k : ℤ, p ∈ finInterior k := by
  rcases mem_finnedCatSet_iff.mp p.2 with h0 | ⟨k, hk⟩
  · linarith
  · exact ⟨k, hk, hp⟩

lemma isOpen_finInterior (k₀ : ℤ) : IsOpen (finInterior k₀) := by
  have heq : finInterior k₀ = Subtype.val ⁻¹' (finnedSubfamily {k₀}ᶜ)ᶜ := by
    ext p
    simp only [mem_finInterior_iff, Set.mem_preimage, Set.mem_compl_iff, finnedSubfamily_def,
      Set.mem_union, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_iUnion,
      not_or, not_exists]
    refine ⟨fun ⟨hmem, hpos⟩ ↦ ⟨hpos.ne', fun k hk hmem_k ↦
      Set.disjoint_left.mp (disjoint_finInterior (Ne.symm hk)) ⟨hmem, hpos⟩ ⟨hmem_k, hpos⟩⟩,
      fun ⟨hne0, hnot⟩ ↦ ?_⟩
    have hpos : 0 < p.1.2 := lt_of_le_of_ne (snd_nonneg_of_mem_finnedCatSet p.2) (Ne.symm hne0)
    obtain ⟨k, hk_mem, _⟩ := exists_mem_finInterior_of_pos hpos
    exact if hkk : k = k₀ then ⟨hkk ▸ hk_mem, hpos⟩ else (hnot k hkk hk_mem).elim
  exact heq ▸ (isClosed_finnedSubfamily {k₀}ᶜ).isOpen_compl.preimage continuous_subtype_val

private lemma scale_snd_mem_finnedCatSet {p : FinnedCatSpace} {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : (p.1.1, τ * p.1.2) ∈ finnedCatSet := by
  rcases mem_finnedCatSet_iff.mp p.2 with h0 | ⟨k, s, hs, t, ht, hp_eq⟩
  · exact mem_finnedCatSet_iff.mpr (Or.inl (by simp [h0]))
  · refine mem_finnedCatSet_iff.mpr (Or.inr ⟨k, s, hs, τ * t, unitInterval.mul_mem hτ ht, ?_⟩)
    have hfst : p.1.1 = catArc k s := congrArg Prod.fst hp_eq
    have hsnd : p.1.2 = (2 : ℝ) ^ (-|k|) * t * min s (1 - s) := congrArg Prod.snd hp_eq
    exact Prod.ext hfst (by dsimp only; rw [hsnd]; ring)

/-- The canonical embedding $z \mapsto (z, 0)$ of $\mathbb{T}^2$ into
`Papers.arxiv_2510_17255.FinnedCatSpace`. -/
noncomputable def baseTorusInclusion (z : EuclideanTorus 2) : FinnedCatSpace :=
  ⟨(z, 0), Or.inl ⟨trivial, rfl⟩⟩

lemma baseTorusInclusion_def (z : EuclideanTorus 2) :
    baseTorusInclusion z = ⟨(z, 0), Or.inl ⟨trivial, rfl⟩⟩ := by rfl

lemma continuous_baseTorusInclusion : Continuous baseTorusInclusion :=
  Continuous.subtype_mk (continuous_id.prodMk continuous_const) _

private noncomputable def finVertSeg (p : FinnedCatSpace) (τ : unitInterval) : FinnedCatSpace :=
  ⟨(p.1.1, τ.1 * p.1.2), scale_snd_mem_finnedCatSet τ.2⟩

private lemma continuous_finVertSeg (p : FinnedCatSpace) : Continuous (finVertSeg p) :=
  Continuous.subtype_mk
    (continuous_const.prodMk (continuous_subtype_val.mul continuous_const)) _

/-- Connectedness of `Papers.arxiv_2510_17255.FinnedCatSpace`. -/
scoped instance instConnectedSpaceFinnedCatSpace : ConnectedSpace FinnedCatSpace where
  toNonempty := ⟨baseTorusInclusion 0⟩
  isPreconnected_univ := by
    let B : Set FinnedCatSpace := baseTorusInclusion '' Set.univ
    have hB_conn : IsPreconnected B :=
      isPreconnected_univ.image baseTorusInclusion continuous_baseTorusInclusion.continuousOn
    have hunion : (⋃ p : FinnedCatSpace, B ∪ finVertSeg p '' Set.univ) = Set.univ :=
      Set.eq_univ_of_forall fun q ↦ Set.mem_iUnion.mpr
        ⟨q, Or.inr ⟨1, trivial, Subtype.ext (Prod.ext rfl (one_mul q.1.2))⟩⟩
    rw [← hunion]
    refine isPreconnected_iUnion ⟨baseTorusInclusion 0,
      Set.mem_iInter.mpr fun _ ↦ Or.inl ⟨0, trivial, rfl⟩⟩ fun p ↦ ?_
    exact hB_conn.union' ⟨finVertSeg p 0,
      ⟨p.1.1, trivial, Subtype.ext (Prod.ext rfl (zero_mul p.1.2).symm)⟩, ⟨0, trivial, rfl⟩⟩
      (isPreconnected_univ.image (finVertSeg p) (continuous_finVertSeg p).continuousOn)

private lemma locallyConnectedSpace_finInterior (k : ℤ) :
    LocallyConnectedSpace (finInterior k) := by
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let ψ : unitInterval × unitInterval → FinnedCatSpace := fun q ↦
    ⟨finParam k q, Or.inr (Set.mem_iUnion.mpr ⟨k, range_finParam_eq_finSet k ▸ ⟨q, rfl⟩⟩)⟩
  have hψ_cont : Continuous ψ := Continuous.subtype_mk (continuous_finParam k) _
  let U₀ : Set (unitInterval × unitInterval) := ψ ⁻¹' finInterior k
  have : LocallyConnectedSpace U₀ := ((isOpen_finInterior k).preimage hψ_cont).locallyConnectedSpace
  let res : U₀ → finInterior k := fun u ↦ ⟨ψ u.1, u.2⟩
  have hres_cont : Continuous res := Continuous.subtype_mk (hψ_cont.comp continuous_subtype_val) _
  have hres_surj : Function.Surjective res := fun p ↦ by
    obtain ⟨⟨s, hs, t, ht, hp_eq⟩, hpos⟩ := p.2
    have hsnd : p.1.1.2 = (2 : ℝ) ^ (-|k|) * t * min s (1 - s) := congrArg Prod.snd hp_eq
    have hpos' : 0 < (finParam k (⟨s, hs⟩, ⟨t, ht⟩)).2 := by dsimp only [finParam]; rwa [← hsnd]
    exact ⟨⟨(⟨s, hs⟩, ⟨t, ht⟩), ⟨⟨s, hs, t, ht, rfl⟩, hpos'⟩⟩, Subtype.ext (Subtype.ext hp_eq.symm)⟩
  have hres_closed : IsClosedMap res := fun C hC ↦ by
    rw [isClosed_induced_iff] at hC ⊢
    obtain ⟨K, hK_closed, rfl⟩ := hC
    refine ⟨ψ '' K, hψ_cont.isClosedMap K hK_closed, Set.ext fun p ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_image, res]
    exact ⟨fun ⟨q, hqK, hqp⟩ ↦ ⟨⟨q, by change ψ q ∈ finInterior k; rw [hqp]; exact p.2⟩,
      hqK, Subtype.ext hqp⟩, fun ⟨u, huK, hup⟩ ↦ ⟨u.1, huK, congrArg Subtype.val hup⟩⟩
  exact (hres_closed.isQuotientMap hres_cont hres_surj).isCoinducing.locallyConnectedSpace

/-- Local connectedness of `Papers.arxiv_2510_17255.FinnedCatSpace`. -/
scoped instance instLocallyConnectedSpaceFinnedCatSpace : LocallyConnectedSpace FinnedCatSpace := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro p U hU
  rcases eq_or_lt_of_le (snd_nonneg_of_mem_finnedCatSet p.2) with hp0 | hp_pos
  · obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp hU
    let r : ℝ := min (ε / 2) (1 / 8)
    have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
    let z : EuclideanTorus 2 := p.1.1
    let V : Set FinnedCatSpace := {q : FinnedCatSpace | dist q.1.1 z < r ∧ q.1.2 < r}
    have hV_open : IsOpen V := (Metric.isOpen_ball.prod isOpen_Iio).preimage continuous_subtype_val
    have hpV : p ∈ V := ⟨by simp [z, hr_pos], by rw [← hp0]; exact hr_pos⟩
    have hVU : V ⊆ U := fun q ⟨hq1, hq2⟩ ↦ hball_sub <| by
      rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
      refine (max_lt hq1 ?_).trans ((min_le_left _ _).trans_lt (half_lt_self hε))
      rwa [← hp0, Real.dist_eq, sub_zero, abs_of_nonneg (snd_nonneg_of_mem_finnedCatSet q.2)]
    let B₀ : Set FinnedCatSpace := baseTorusInclusion '' Metric.ball z r
    have hB0_conn : IsPreconnected B₀ := by
      let x₀ : EuclideanSpace ℝ (Fin 2) := Quotient.out z
      have himg_ball : euclideanTorusMk 2 '' Metric.ball x₀ r = Metric.ball z r :=
        (Quotient.out_eq z : euclideanTorusMk 2 x₀ = z) ▸
          (bijOn_euclideanTorusMk_ball x₀ ((min_le_right _ _).trans (by norm_num))).image_eq
      change IsPreconnected (baseTorusInclusion '' Metric.ball z r)
      rw [← himg_ball, ← Set.image_comp]
      exact (convex_ball x₀ r).isPreconnected.image _
        (continuous_baseTorusInclusion.comp (continuous_euclideanTorusMk 2)).continuousOn
    have hp_B0 : p ∈ B₀ := ⟨z, Metric.mem_ball_self hr_pos, Subtype.ext (Prod.ext rfl hp0)⟩
    have hV_eq : (⋃ q : V, B₀ ∪ finVertSeg q.1 '' Set.univ) = V := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun q ↦ Set.union_subset ?_ ?_) fun q hq ↦
        Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Or.inr ⟨1, trivial, Subtype.ext (Prod.ext rfl (one_mul _))⟩⟩
      · rintro _ ⟨w, hw, rfl⟩; exact ⟨hw, hr_pos⟩
      · rintro _ ⟨τ, _, rfl⟩
        exact ⟨q.2.1, (mul_le_of_le_one_left (snd_nonneg_of_mem_finnedCatSet q.1.2)
          τ.2.2).trans_lt q.2.2⟩
    have hV_conn : IsPreconnected V := by
      rw [← hV_eq]
      refine isPreconnected_iUnion ⟨p, Set.mem_iInter.mpr fun _ ↦ Or.inl hp_B0⟩ fun q ↦ ?_
      exact hB0_conn.union' ⟨finVertSeg q.1 0,
        ⟨q.1.1.1, q.2.1, Subtype.ext (Prod.ext rfl (zero_mul q.1.1.2).symm)⟩, ⟨0, trivial, rfl⟩⟩
        (isPreconnected_univ.image (finVertSeg q.1) (continuous_finVertSeg q.1).continuousOn)
    exact ⟨V, hV_open.mem_nhds hpV, hV_conn, hVU⟩
  · obtain ⟨k, hpk⟩ := exists_mem_finInterior_of_pos hp_pos
    have hlc : LocallyConnectedSpace (finInterior k) := locallyConnectedSpace_finInterior k
    obtain ⟨W, hW_nhds, hW_conn, hWU⟩ :=
      (locallyConnectedSpace_iff_connected_subsets.mp hlc) ⟨p, hpk⟩ _
        (continuous_subtype_val.continuousAt hU)
    exact ⟨Subtype.val '' W,
      (isOpen_finInterior k).isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hW_nhds,
      hW_conn.image Subtype.val continuous_subtype_val.continuousOn,
      Set.image_subset_iff.mpr hWU⟩

/-- Infinite cardinality of `Papers.arxiv_2510_17255.FinnedCatSpace`. -/
scoped instance instInfiniteFinnedCatSpace : Infinite FinnedCatSpace :=
  Infinite.of_injective (fun k : ℤ ↦ baseTorusInclusion (catArc k (1 / 2))) fun _ _ heq ↦
    (catArc_inj_of_mem_Icc (by norm_num) (by norm_num)
      (congrArg (fun p : FinnedCatSpace ↦ p.1.1) heq)).1

end FinnedCatSpace

end Papers.arxiv_2510_17255
