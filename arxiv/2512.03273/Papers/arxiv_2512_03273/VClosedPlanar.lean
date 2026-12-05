module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.VClosedPlanarUnbounded

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Planar $V$-Closed Subset-Sum Theorem (`arXiv:2512.03273`, Section 3)

Formalizes the compact planar case and unified exposed-point planar case (`n = 2`) of
`\label{th:vclos}` from Section 3 of Imre Bárány and Jeck Lim, *"Balancing games on unbounded
sets"* (`arXiv:2512.03273`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_03273.zonotope_subset_of_isCompact_oriented`.
- `Papers.arxiv_2512_03273.zonotope_vadd_subset_of_mem_toExposed_planar`,
  `Papers.arxiv_2512_03273.vadd_subsetSums_subset_of_mem_toExposed_planar`,
  `Papers.arxiv_2512_03273.exists_vadd_subsetSums_of_isExposed_planar`.

## Source correspondence

Formalizes the planar (`n = 2`) case of `\label{th:vclos}` in Section 3 of
`main.tex` (`arXiv:2512.03273`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset Filter Topology
open scoped Pointwise RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Compact planar case (`2 × 2` determinant telescoping + Hahn–Banach) -/

section PlanarCompact

private lemma inner_fin2_compact (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private def det2_compact (x y : E2) : ℝ := x 0 * y 1 - x 1 * y 0

private lemma fin_filter_lt_succ_compact {m n : ℕ} (hn : n < m) :
    (Finset.univ.filter fun j : Fin m ↦ j.1 < n + 1) =
      insert ⟨n, hn⟩ (Finset.univ.filter fun j : Fin m ↦ j.1 < n) := by
  ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  omega

private lemma finset_eq_univ_image_compact {α : Type*} [DecidableEq α] {V : Finset α} {k : ℕ}
    {v : Fin k → α} (hmem : ∀ i, v i ∈ V) (hsurj : ∀ w ∈ V, ∃ i, v i = w) :
    V = Finset.univ.image v := by
  ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨hsurj w, fun ⟨i, hi⟩ ↦ hi ▸ hmem i⟩

private lemma card_fin_filter_lt {m r : ℕ} (hrm : r ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ i.1 < r).card = r := by
  let f : Fin r ↪ Fin m := ⟨fun t ↦ ⟨t.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h)⟩
  rw [show (Finset.univ.filter fun i : Fin m ↦ i.1 < r) = Finset.univ.map f by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff, f]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.2⟩, Finset.card_map, Finset.card_fin]

private lemma fin_sum_telescope {M : Type*} [AddCommGroup M] {m : ℕ} (b c bNext : Fin m → M)
    (hbNext : ∀ (i : Fin m) (hi : i.1 + 1 < m), bNext i = b ⟨i.1 + 1, hi⟩) {k : ℕ} (hk : k < m) :
    c ⟨k, hk⟩ = b ⟨0, by omega⟩ + (∑ i : Fin m with i.1 ≤ k, (c i - b i)) +
      ∑ i : Fin m with i.1 < k, (bNext i - c i) := by
  induction k with
  | zero =>
    rw [show (Finset.univ.filter fun i : Fin m ↦ i.1 ≤ 0) = {⟨0, hk⟩} by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega,
      show (Finset.univ.filter fun i : Fin m ↦ i.1 < 0) = ∅ by ext i; simp,
      Finset.sum_singleton, Finset.sum_empty, add_zero]; abel
  | succ k ih =>
    have hk0 : k < m := by omega
    let ik : Fin m := ⟨k, hk0⟩; let ik1 : Fin m := ⟨k + 1, hk⟩
    rw [show (Finset.univ.filter fun i : Fin m ↦ i.1 ≤ k + 1) =
        insert ik1 (Finset.univ.filter fun i : Fin m ↦ i.1 ≤ k) by
        ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff, ik1]; omega,
      fin_filter_lt_succ_compact hk0, Finset.sum_insert (by simp [ik1]),
      Finset.sum_insert (by simp), hbNext ik hk]
    change c ik1 = _; rw [show (⟨ik.1 + 1, hk⟩ : Fin m) = ik1 from Fin.ext rfl]
    calc c ik1 = c ik + (b ik1 - c ik) + (c ik1 - b ik1) := by abel
      _ = _ := by rw [ih hk0]; abel

private lemma sum_pos_inner_le_support_of_nonneg_fst
    {V : Finset E2} (hV : IsNonParallel (V : Set E2)) {T : Set E2} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set E2) T) (hCc : IsCompact (_root_.closure (convexHull ℝ T)))
    (h0C : (0 : E2) ∈ _root_.closure (convexHull ℝ T))
    (hCy_nonneg : ∀ y ∈ _root_.closure (convexHull ℝ T), 0 ≤ y 1)
    (hext : ((_root_.closure (convexHull ℝ T)).extremePoints ℝ).Nonempty)
    (hVpos : ∀ v ∈ V, 0 < v 1) {u : E2} (hu0 : 0 ≤ u 0) :
    ∃ y ∈ _root_.closure (convexHull ℝ T), ∑ v ∈ V, max 0 ⟪u, v⟫ ≤ ⟪u, y⟫ := by
  classical
  let C : Set E2 := _root_.closure (convexHull ℝ T)
  obtain ⟨m, v, hv_mem, hv_surj, hv_inj, hang_lt⟩ :=
    order_finset_by_ratio (fun w ↦ -(w 0) / w 1) fun a ha b hb heq hne ↦ by
      have hb1 : b 1 ≠ 0 := (hVpos b hb).ne'
      have hcross : b 1 * a 0 - a 1 * b 0 = 0 := by
        have h := congrArg (· * (a 1 * b 1)) heq; field_simp [(hVpos a ha).ne', hb1] at h; linarith
      refine linear_dep_contra_of_cross hV ha hb hne (b 1) (-a 1) hb1 ?_
      ext idx; fin_cases idx <;> simp [PiLp.add_apply, PiLp.smul_apply] <;> linarith
  rw [finset_eq_univ_image_compact hv_mem hv_surj, Finset.sum_image fun i _ j _ h ↦ hv_inj h]
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < ⟪u, v i⟫
  have hS_down : ∀ i j : Fin m, i ≤ j → j ∈ S → i ∈ S := fun i j hij hjS ↦ by
    have hj_pos : 0 < ⟪u, v j⟫ := (Finset.mem_filter.mp hjS).2
    have hvi1 : 0 < v i 1 := hVpos _ (hv_mem i); have hvj1 : 0 < v j 1 := hVpos _ (hv_mem j)
    have hang_le : -(v i 0) / v i 1 ≤ -(v j 0) / v j 1 :=
      hij.eq_or_lt.elim (fun h ↦ by rw [h]) (fun h ↦ (hang_lt i j h).le)
    have hratio : v j 0 / v j 1 ≤ v i 0 / v i 1 := by rw [neg_div, neg_div] at hang_le; linarith
    have hmul : 0 < u 0 * (v j 0 / v j 1) + u 1 := by
      have hdiv := div_pos hj_pos hvj1; rw [inner_fin2_compact] at hdiv
      rwa [show (u 0 * v j 0 + u 1 * v j 1) / v j 1 = u 0 * (v j 0 / v j 1) + u 1 by
        field_simp [hvj1.ne']] at hdiv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    have h := mul_lt_mul_of_pos_right (show 0 < u 0 * (v i 0 / v i 1) + u 1 by nlinarith) hvi1
    rw [zero_mul] at h; rwa [show (u 0 * (v i 0 / v i 1) + u 1) * v i 1 = ⟪u, v i⟫ by
      rw [inner_fin2_compact]; field_simp [hvi1.ne']] at h
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ 0 < ⟪u, v i⟫),
    Finset.sum_congr rfl (fun i hi ↦ max_eq_right (Finset.mem_filter.mp hi).2.le),
    Finset.sum_eq_zero (fun i hi ↦ max_eq_left (not_lt.mp (Finset.mem_filter.mp hi).2)), add_zero]
  change ∃ y ∈ _root_.closure (convexHull ℝ T), ∑ i ∈ S, ⟪u, v i⟫ ≤ ⟪u, y⟫
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · rw [hS_empty, Finset.sum_empty]; exact ⟨0, h0C, by simp⟩
  · let r : ℕ := S.card; have hr_pos : 0 < r := Finset.card_pos.mpr hS_ne
    have hr_le_m : r ≤ m := Finset.card_le_univ S |>.trans_eq (Fintype.card_fin m)
    have hS_eq : S = Finset.univ.filter (fun i : Fin m ↦ i.1 < r) := by
      refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) (card_fin_filter_lt hr_le_m).le
      have hle : (Finset.univ.filter fun i : Fin m ↦ i ≤ j).card ≤ S.card :=
        Finset.card_le_card fun i hi ↦ hS_down i j (Finset.mem_filter.mp hi).2 hj
      rw [show (Finset.univ.filter fun i : Fin m ↦ i ≤ j) =
          Finset.univ.filter fun i : Fin m ↦ i.1 < j.1 + 1 by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega,
        card_fin_filter_lt (by omega)] at hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩
    have hrec_empty : ∀ w : E2, w ≠ 0 → w ∉ Set.recessionCone ℝ C := fun w hw0 hw_rec ↦ by
      obtain ⟨R, hR⟩ := hCc.isBounded.subset_closedBall (0 : E2)
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hnorm : ‖((max R 0 + 1) / ‖w‖) • w‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR (by
          simpa using Set.mem_recessionCone.mp hw_rec 0 h0C ((max R 0 + 1) / ‖w‖)
            (div_nonneg (by positivity) hw_pos.le))
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) hw_pos.le),
        div_mul_cancel₀ _ hw_pos.ne'] at hnorm; linarith [le_max_left R 0]
    choose b c β hseg using fun i : Fin m ↦ by
      have hvi0 : v i ≠ 0 := fun h ↦ by
        have h1 := congrArg (· 1) h; simp at h1; linarith [hVpos _ (hv_mem i)]
      refine exists_supportingSegment_of_normal hTc hT hext (hv_mem i) hvi0
        (hrec_empty _ hvi0) (hrec_empty _ (neg_ne_zero.mpr hvi0)) ?_
      let φ : StrongDual ℝ E2 := InnerProductSpace.toDual ℝ E2 !₂[v i 1, -v i 0]
      obtain ⟨p₀, hp₀C, hp₀_max⟩ := hCc.exists_isMaxOn ⟨0, h0C⟩ φ.continuous.continuousOn
      exact ⟨p₀, hp₀C, fun y hy ↦ by
        simpa [φ, InnerProductSpace.toDual_apply_apply] using hp₀_max hy⟩
    let i0 : Fin m := ⟨0, by omega⟩; let ilast : Fin m := ⟨r - 1, by omega⟩
    let Sprev : Finset (Fin m) := Finset.univ.filter fun i ↦ i.1 + 1 < r
    let bNext : Fin m → E2 := fun i ↦ if hi : i.1 + 1 < m then b ⟨i.1 + 1, hi⟩ else 0
    have hbNext_eq (i : Fin m) (hi : i.1 + 1 < m) : bNext i = b ⟨i.1 + 1, hi⟩ := by simp [bNext, hi]
    have htele : c ilast = b i0 + (∑ i ∈ S, (c i - b i)) + ∑ i ∈ Sprev, (bNext i - c i) := by
      have h := fin_sum_telescope b c bNext hbNext_eq (by omega : r - 1 < m)
      rwa [show (Finset.univ.filter fun i : Fin m ↦ i.1 ≤ r - 1) = S by
          rw [hS_eq]; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        show (Finset.univ.filter fun i : Fin m ↦ i.1 < r - 1) = Sprev by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sprev]; omega] at h
    have hb0_inner : 0 ≤ ⟪u, b i0⟫ := by
      have hmul := congrArg (⟪u, ·⟫)
        (show (v i0 1) • b i0 = ⟪!₂[v i0 1, -v i0 0], b i0⟫ • !₂[1, 0] + (b i0 1) • v i0 by
          ext idx; fin_cases idx <;>
            (simp [PiLp.smul_apply, PiLp.add_apply, inner_fin2_compact]; ring))
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        show ⟪u, !₂[1, 0]⟫ = u 0 by simp [inner_fin2_compact]] at hmul
      refine nonneg_of_mul_nonneg_right (hmul.symm ▸ add_nonneg
        (mul_nonneg (by simpa using (hseg i0).2.2.1 0 h0C) hu0)
        (mul_nonneg (hCy_nonneg _ (hseg i0).1)
          (Finset.mem_filter.mp (show i0 ∈ S from
            hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hr_pos⟩)).2.le))
        (hVpos _ (hv_mem i0))
    have hstep_inner : ∀ i ∈ Sprev, 0 ≤ ⟪u, bNext i - c i⟫ := fun i hi ↦ by
      have hir : i.1 + 1 < r := (Finset.mem_filter.mp hi).2; rw [hbNext_eq i (by omega)]
      let i1 : Fin m := ⟨i.1 + 1, by omega⟩
      have hdet_pos : 0 < det2_compact (v i) (v i1) := by
        have hvi1 : 0 < v i 1 := hVpos _ (hv_mem i); have hvi11 : 0 < v i1 1 := hVpos _ (hv_mem i1)
        have h := mul_lt_mul_of_pos_right (hang_lt i i1 (by simp [Fin.lt_def, i1]))
          (mul_pos hvi1 hvi11)
        rw [show -(v i 0) / v i 1 * (v i 1 * v i1 1) = -v i 0 * v i1 1 by field_simp [hvi1.ne'],
          show -(v i1 0) / v i1 1 * (v i 1 * v i1 1) = -v i1 0 * v i 1 by field_simp [hvi11.ne']]
          at h
        dsimp only [det2_compact]; linarith
      have hmul := congrArg (⟪u, ·⟫) (show det2_compact (v i) (v i1) • (b i1 - c i) =
          ⟪!₂[v i1 1, -v i1 0], b i1 - c i⟫ • v i + (-⟪!₂[v i 1, -v i 0], b i1 - c i⟫) • v i1 by
        ext idx; fin_cases idx <;>
          simp [PiLp.smul_apply, PiLp.add_apply, inner_fin2_compact, det2_compact] <;> ring)
      rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        at hmul
      refine nonneg_of_mul_nonneg_right (hmul.symm ▸ add_nonneg
        (mul_nonneg (by rw [inner_sub_right]; linarith [(hseg i1).2.2.1 _ (hseg i).2.1])
          (Finset.mem_filter.mp (show i ∈ S from
            hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)).2.le)
        (mul_nonneg (by
            rw [inner_sub_right]; linarith [(hseg i).2.2.1 _ (hseg i1).1, (hseg i).2.2.2.1])
          (Finset.mem_filter.mp (show i1 ∈ S from
            hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i1, hir⟩)).2.le))
        hdet_pos
    refine ⟨c ilast, (hseg ilast).2.1, ?_⟩
    have hseg_inner : ∑ i ∈ S, ⟪u, v i⟫ ≤ ∑ i ∈ S, ⟪u, c i - b i⟫ := Finset.sum_le_sum fun i hi ↦ by
      rw [(hseg i).2.2.2.2.2, real_inner_smul_right]
      exact le_mul_of_one_le_left (Finset.mem_filter.mp hi).2.le (hseg i).2.2.2.2.1
    have hle_c : ⟪u, c ilast⟫ =
        ⟪u, b i0⟫ + (∑ i ∈ S, ⟪u, c i - b i⟫) + ∑ i ∈ Sprev, ⟪u, bNext i - c i⟫ := by
      rw [htele, inner_add_right, inner_add_right, inner_sum, inner_sum]
    linarith [Finset.sum_nonneg hstep_inner]

private lemma sum_pos_inner_le_support
    {V : Finset E2} (hV : IsNonParallel (V : Set E2)) {T : Set E2} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set E2) T) (hCc : IsCompact (_root_.closure (convexHull ℝ T)))
    (h0C : (0 : E2) ∈ _root_.closure (convexHull ℝ T))
    (hCy_nonneg : ∀ y ∈ _root_.closure (convexHull ℝ T), 0 ≤ y 1)
    (hext : ((_root_.closure (convexHull ℝ T)).extremePoints ℝ).Nonempty)
    (hVpos : ∀ v ∈ V, 0 < v 1) (u : E2) :
    ∃ y ∈ _root_.closure (convexHull ℝ T), ∑ v ∈ V, max 0 ⟪u, v⟫ ≤ ⟪u, y⟫ := by
  by_cases hu0 : 0 ≤ u 0
  · exact sum_pos_inner_le_support_of_nonneg_fst hV hTc hT hCc h0C hCy_nonneg hext hVpos hu0
  · let rc := reflectX.toContinuousLinearEquiv
    obtain ⟨hC', hT'c, hT'v, hV', h0C', hCy'_nn, hext'⟩ :=
      reflectX_transport hV hTc hT h0C hCy_nonneg hext
    obtain ⟨y', hy'C', hy'_le⟩ := sum_pos_inner_le_support_of_nonneg_fst (u := rc u) hV' hT'c hT'v
      (by rw [hC']; exact hCc.image rc.continuous) h0C' hCy'_nn hext'
      (fun v' hv' ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'; simpa [rc] using hVpos v hv)
      (by simp only [rc, LinearIsometryEquiv.coe_toContinuousLinearEquiv, reflectX_apply_zero]
          linarith [not_le.mp hu0])
    rw [hC'] at hy'C'; obtain ⟨y, hyC, rfl⟩ := hy'C'; refine ⟨y, hyC, ?_⟩
    rw [show ∑ v ∈ V, max 0 ⟪u, v⟫ = ∑ v' ∈ V.image rc, max 0 ⟪rc u, v'⟫ by
      rw [Finset.sum_image fun _ _ _ _ h ↦ rc.injective h]
      exact Finset.sum_congr rfl fun v _ ↦ by
        change max 0 ⟪u, v⟫ = max 0 ⟪reflectX u, reflectX v⟫; rw [inner_reflectX]]
    exact hy'_le.trans_eq (inner_reflectX u y)

/-- **Compact planar case** (oriented coordinates): if `C = closure (convexHull ℝ T)` is compact
with `0 ∈ C`, `y 1 ≥ 0` on `C`, `(C.extremePoints ℝ).Nonempty`, and `v 1 > 0` for all `v ∈ V`,
then `Convex.zonotope V id ⊆ C`. -/
theorem zonotope_subset_of_isCompact_oriented
    {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV : IsNonParallel (V : Set (EuclideanSpace ℝ (Fin 2))))
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set (EuclideanSpace ℝ (Fin 2))) T)
    (hCc : IsCompact (_root_.closure (convexHull ℝ T)))
    (h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ _root_.closure (convexHull ℝ T))
    (hCy_nonneg : ∀ y ∈ _root_.closure (convexHull ℝ T), 0 ≤ y 1)
    (hext : ((_root_.closure (convexHull ℝ T)).extremePoints ℝ).Nonempty)
    (hVpos : ∀ v ∈ V, 0 < v 1) :
    Convex.zonotope V id ⊆ _root_.closure (convexHull ℝ T) := by
  intro z hz; by_contra hzC
  obtain ⟨f, c, hf_lt, hcfz⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ T).closure isClosed_closure hzC
  let u : E2 := (InnerProductSpace.toDual ℝ E2).symm f
  have hfu : ∀ y : E2, f y = ⟪u, y⟫ := fun _ ↦ (InnerProductSpace.toDual_symm_apply).symm
  obtain ⟨y, hyC, hy_bound⟩ := sum_pos_inner_le_support hV hTc hT hCc h0C hCy_nonneg hext hVpos u
  obtain ⟨α, hα, rfl⟩ := hz
  have hz_bound : ⟪u, ∑ v ∈ V, α v • id v⟫ ≤ ∑ v ∈ V, max 0 ⟪u, v⟫ := by
    rw [inner_sum]; refine Finset.sum_le_sum fun v hv ↦ ?_; rw [id_eq, real_inner_smul_right]
    by_cases huv : 0 ≤ ⟪u, v⟫
    · rw [max_eq_right huv]; exact mul_le_of_le_one_left huv (hα v hv).2
    · rw [max_eq_left (not_le.mp huv).le]
      exact mul_nonpos_of_nonneg_of_nonpos (hα v hv).1 (not_le.mp huv).le
  linarith [show ⟪u, y⟫ < c by rw [← hfu y]; exact hf_lt y hyC,
    show c < ⟪u, ∑ v ∈ V, α v • id v⟫ by rw [← hfu]; exact hcfz]

end PlanarCompact

section PlanarUnified

private lemma subsetSums_signFlip_eq_vadd {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] (V : Finset E) {ε : E → ℝ} (hε : ∀ v ∈ V, ε v = 1 ∨ ε v = -1)
    (hinj : Set.InjOn (fun v ↦ ε v • v) V) :
    (-(∑ v ∈ V.filter (fun v ↦ ε v = -1), v)) +ᵥ Convex.subsetSums V id =
      Convex.subsetSums (V.image (fun v ↦ ε v • v)) id := by
  let Vneg : Finset E := V.filter (fun v ↦ ε v = -1)
  have hsymm (A : Finset E) (hAV : A ⊆ V) :
      ((A \ Vneg) ∪ (Vneg \ A)) ⊆ V ∧
      ((((A \ Vneg) ∪ (Vneg \ A)) \ Vneg) ∪ (Vneg \ ((A \ Vneg) ∪ (Vneg \ A))) = A) ∧
      (∑ v ∈ Vneg, v) + ∑ v ∈ A, ε v • v = ∑ v ∈ (A \ Vneg) ∪ (Vneg \ A), v := by
    refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hAV)
        (Finset.sdiff_subset.trans (Finset.filter_subset _ V)),
      by ext v; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto, ?_⟩
    have hdisj : Disjoint (A \ Vneg) (Vneg \ A) := Finset.disjoint_left.mpr fun v h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have h1 : ∑ v ∈ A \ Vneg, ε v • v = ∑ v ∈ A \ Vneg, v := Finset.sum_congr rfl fun v hv ↦ by
      obtain ⟨hvA, hvnot⟩ := Finset.mem_sdiff.mp hv
      exact (hε v (hAV hvA)).elim (fun hp ↦ by rw [hp, one_smul])
        fun hn ↦ absurd (Finset.mem_filter.mpr ⟨hAV hvA, hn⟩) hvnot
    have h2 : ∑ v ∈ A ∩ Vneg, ε v • v = -∑ v ∈ Vneg ∩ A, v := by
      rw [← Finset.sum_neg_distrib, Finset.inter_comm]
      exact Finset.sum_congr rfl fun v hv ↦ by
        rw [(Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2, neg_one_smul]
    rw [← Finset.sum_inter_add_sum_sdiff Vneg A (fun v ↦ v),
      ← Finset.sum_inter_add_sum_sdiff A Vneg (fun v ↦ ε v • v), h1, h2, Finset.sum_union hdisj]
    abel
  ext y; rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
  simp only [Convex.mem_subsetSums_iff, id_eq]; constructor
  · rintro ⟨B, hBV, hBy⟩; let A : Finset E := (B \ Vneg) ∪ (Vneg \ B); have hAV := (hsymm B hBV).1
    refine ⟨A.image (fun v ↦ ε v • v), Finset.image_subset_image hAV, ?_⟩
    rw [Finset.sum_image (fun a ha b hb h ↦ hinj (hAV ha) (hAV hb) h)]
    have hsum := (hsymm A hAV).2.2; rw [(hsymm B hBV).2.1, hBy] at hsum; exact add_left_cancel hsum
  · rintro ⟨W', hW', rfl⟩; obtain ⟨A, hAV, rfl⟩ := Finset.subset_image_iff.mp hW'
    have hspec := hsymm A hAV; refine ⟨(A \ Vneg) ∪ (Vneg \ A), hspec.1, ?_⟩
    rw [Finset.sum_image (fun a ha b hb h ↦ hinj (hAV ha) (hAV hb) h), hspec.2.2]

private lemma oriented_zonotope_transport {V' : Finset E2} (hV' : IsNonParallel (V' : Set E2))
    {T₁ : Set E2} (hT₁c : IsClosed T₁) (hT₁v : IsVClosed (V' : Set E2) T₁)
    (h0C₁ : (0 : E2) ∈ _root_.closure (convexHull ℝ T₁))
    {a u : E2} (hl_C₁ : ∀ y ∈ _root_.closure (convexHull ℝ T₁), ⟪a, y⟫ ≤ 0 ∧ (0 ≤ ⟪a, y⟫ → y = 0))
    (hV'neg : ∀ v' ∈ V', ⟪a, v'⟫ < 0) (hau : ⟪a, u⟫ < 0)
    (hsub_oriented : ∀ {V₂ : Finset E2} {T₂ : Set E2},
      IsNonParallel (V₂ : Set E2) → IsClosed T₂ → IsVClosed (V₂ : Set E2) T₂ →
      (0 : E2) ∈ _root_.closure (convexHull ℝ T₂) →
      (∀ y ∈ _root_.closure (convexHull ℝ T₂), 0 ≤ y 1) →
      (∀ y ∈ _root_.closure (convexHull ℝ T₂), y 1 = 0 → y = 0) →
      ((_root_.closure (convexHull ℝ T₂)).extremePoints ℝ).Nonempty → (∀ v₂ ∈ V₂, 0 < v₂ 1) →
      _root_.closure (convexHull ℝ T₂) =
        (orientedEquiv a u hau).symm.toContinuousLinearEquiv '' _root_.closure (convexHull ℝ T₁) →
      Convex.zonotope V₂ id ⊆ _root_.closure (convexHull ℝ T₂)) :
    Convex.zonotope V' id ⊆ _root_.closure (convexHull ℝ T₁) := by
  let Φ := (orientedEquiv a u hau).symm; let Φc := Φ.toContinuousLinearEquiv
  let T₂ : Set E2 := Φc '' T₁; let V₂ : Finset E2 := V'.image Φc
  have hC₂ := closure_convexHull_image_equiv Φc T₁
  have hsub₂ := hsub_oriented (V₂ := V₂) (T₂ := T₂)
    (by rw [Finset.coe_image]; exact hV'.image_linearEquiv Φ)
    (Φc.toHomeomorph.isClosed_image.mpr hT₁c)
    (by rw [Finset.coe_image]; exact hT₁v.linearMap_image Φc.toLinearMap)
    (by rw [hC₂]; exact ⟨0, h0C₁, map_zero _⟩)
    (by rw [hC₂]; rintro _ ⟨y, hy, rfl⟩; change 0 ≤ (Φ y) 1; rw [orientedEquiv_symm_apply_one]
        exact div_nonneg (neg_nonneg.mpr (hl_C₁ y hy).1) (neg_pos.mpr hau).le)
    (by rw [hC₂]; rintro _ ⟨y, hy, rfl⟩ hy1; change (Φ y) 1 = 0 at hy1
        rw [orientedEquiv_symm_apply_one] at hy1
        have hay : ⟪a, y⟫ = 0 := by
          have h := (div_eq_zero_iff.mp hy1).resolve_right (neg_pos.mpr hau).ne'; linarith
        rw [(hl_C₁ y hy).2 hay.ge, map_zero])
    (by rw [hC₂, ← image_extremePoints Φc _]
        exact ⟨Φc 0, 0, exposedPoints_subset_extremePoints (exposed_point_def.mpr
          ⟨h0C₁, InnerProductSpace.toDual ℝ E2 a, fun y hy ↦ by
            simpa [InnerProductSpace.toDual_apply_apply] using hl_C₁ y hy⟩), rfl⟩)
    (fun v₂ hv₂ ↦ by obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv₂; change 0 < (Φ v') 1
                     rw [orientedEquiv_symm_apply_one]
                     exact div_pos (neg_pos.mpr (hV'neg v' hv')) (neg_pos.mpr hau)) hC₂
  intro z hz; have hz₂ : Φ z ∈ Convex.zonotope V₂ id := by
    change Φ z ∈ Convex.zonotope (V'.image Φ) id; rw [zonotope_image_equiv Φ]; exact ⟨z, hz, rfl⟩
  obtain ⟨y, hy, hyz⟩ := hC₂ ▸ hsub₂ hz₂; rwa [← Φc.injective hyz]

/-- Explicit planar subset-sum zonotope inclusion: if `V ⊂ ℝ²` is non-parallel, `T ⊂ ℝ²` is closed
and `V`-closed, and `l : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))` uniquely exposes `x` in
`C = closure (convexHull ℝ T)`, then with `p = ∑ v ∈ V.filter (fun v ↦ 0 < l v), v`,
`x ∈ (x - p) +ᵥ Convex.subsetSums V id` and `(x - p) +ᵥ Convex.zonotope V id ⊆ C`. -/
theorem zonotope_vadd_subset_of_mem_toExposed_planar
    {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV : IsNonParallel (V : Set (EuclideanSpace ℝ (Fin 2))))
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set (EuclideanSpace ℝ (Fin 2))) T)
    {l : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ l.toExposed (_root_.closure (convexHull ℝ T)))
    (huniq : ∀ y ∈ _root_.closure (convexHull ℝ T), l x ≤ l y → y = x) :
    let p := ∑ v ∈ V.filter (fun v ↦ 0 < l v), v
    x ∈ (x - p) +ᵥ Convex.subsetSums V id ∧
      (x - p) +ᵥ Convex.zonotope V id ⊆ _root_.closure (convexHull ℝ T) := by
  classical
  let C : Set E2 := _root_.closure (convexHull ℝ T); let p : E2 := ∑ v ∈ V.filter (0 < l ·), v
  refine ⟨⟨p, Convex.mem_subsetSums_iff.mpr ⟨_, Finset.filter_subset _ V, rfl⟩,
    by dsimp only [p]; rw [vadd_eq_add, sub_add_cancel]⟩, ?_⟩
  by_cases hV0 : ∀ v ∈ V, v = 0
  · rintro _ ⟨z, ⟨c, _, rfl⟩, rfl⟩; dsimp only
    rw [Finset.sum_eq_zero fun v hv ↦ hV0 v (Finset.filter_subset _ V hv),
      Finset.sum_eq_zero fun v hv ↦ by simp [hV0 v hv], vadd_eq_add, sub_zero, add_zero]; exact hx.1
  · push Not at hV0; obtain ⟨v₀, hv₀, hv₀_ne⟩ := hV0
    have hV_ne0 (v : E2) (hv : v ∈ V) : v ≠ 0 := fun hv_eq ↦ by
      subst hv_eq; exact hV.ne_zero_of_one_lt_ncard (by
        rw [Set.ncard_coe_finset]; exact Finset.one_lt_card.mpr ⟨0, hv, v₀, hv₀, hv₀_ne.symm⟩)
        hv rfl
    have hl_ne0 (v : E2) (hv : v ∈ V) : l v ≠ 0 :=
      apply_ne_zero_of_mem_toExposed_of_isVClosed hTc hT hx huniq hv (hV_ne0 v hv)
    let a : E2 := (InnerProductSpace.toDual ℝ E2).symm l
    have hla (y : E2) : l y = ⟪a, y⟫ := (InnerProductSpace.toDual_symm_apply).symm
    have ha0 : a ≠ 0 := fun ha ↦ hl_ne0 v₀ hv₀ (by rw [hla v₀, ha, inner_zero_left])
    let T₁ : Set E2 := (-x) +ᵥ T; let C₁ : Set E2 := _root_.closure (convexHull ℝ T₁)
    have hT₁v : IsVClosed (V : Set E2) T₁ := hT.vadd (-x)
    have hC₁_eq : C₁ = (-x) +ᵥ C := by
      dsimp only [C₁, T₁, C]; rw [convexHull_vadd]
      exact ((Homeomorph.addLeft (-x)).image_closure (convexHull ℝ T)).symm
    have h0C₁ : (0 : E2) ∈ C₁ := by rw [hC₁_eq]; exact ⟨x, hx.1, by simp [vadd_eq_add]⟩
    have hl_C₁ : ∀ y ∈ C₁, ⟪a, y⟫ ≤ 0 ∧ (0 ≤ ⟪a, y⟫ → y = 0) := by
      rw [hC₁_eq]; rintro _ ⟨y, hy, rfl⟩; simp only [vadd_eq_add, ← hla, map_add, map_neg]
      exact ⟨by linarith [hx.2 y hy], fun hge ↦ by simp [huniq y hy (by linarith)]⟩
    let ε : E2 → ℝ := fun v ↦ if 0 < l v then -1 else 1
    have hε (v : E2) (_ : v ∈ V) : ε v = 1 ∨ ε v = -1 := by dsimp only [ε]; split_ifs <;> simp
    have hinj : Set.InjOn (fun v ↦ ε v • v) V := fun u hu v hv huv ↦ by_contra fun hne ↦
      linear_dep_contra_of_cross hV hu hv hne (ε u) (-ε v)
        (by rcases hε u hu with h | h <;> simp [h]) (by simp [neg_smul, huv])
    let V' : Finset E2 := V.image (fun v ↦ ε v • v)
    have hV'T₁ : IsVClosed (V' : Set E2) T₁ := by
      rw [isVClosed_iff]; intro t ht v' hv'; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
      dsimp only [ε]; split_ifs
      · rw [neg_one_smul, ← sub_eq_add_neg, sub_neg_eq_add]
        exact ((isVClosed_iff.mp hT₁v) t ht v hv).symm
      · rw [one_smul]; exact (isVClosed_iff.mp hT₁v) t ht v hv
    have hV'neg (v' : E2) (hv' : v' ∈ V') : ⟪a, v'⟫ < 0 := by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'; rw [← hla]; dsimp only [ε]; split_ifs with hp
      · simp [hp]
      · simp [lt_of_le_of_ne (not_lt.mp hp) (hl_ne0 v hv)]
    have hV'_p : (-p) +ᵥ Convex.zonotope V id = Convex.zonotope V' id := by
      have hsub := subsetSums_signFlip_eq_vadd V hε hinj
      rw [show V.filter (fun v ↦ ε v = -1) = V.filter (fun v ↦ 0 < l v) by
        ext v; by_cases hv : v ∈ V <;> by_cases h1 : 0 < l v <;>
          simp only [Finset.mem_filter, ε, hv, h1, ↓reduceIte, true_and, false_and]
        norm_num] at hsub
      rw [Convex.zonotope_eq_convexHull_subsetSums, ← convexHull_vadd, hsub,
        Convex.zonotope_eq_convexHull_subsetSums]
    have hzon_sub_C₁ : Convex.zonotope V' id ⊆ C₁ := by
      by_cases hC₁_bdd : Bornology.IsBounded C₁
      · have hau : ⟪a, -a⟫ < 0 := by
          rw [inner_neg_right, neg_lt_zero, real_inner_self_pos]; exact ha0
        exact oriented_zonotope_transport (by rw [Finset.coe_image]; exact hV.signFlip hε)
          ((Homeomorph.addLeft (-x)).isClosed_image.mpr hTc) hV'T₁ h0C₁ hl_C₁ hV'neg hau
          fun {V₂ T₂} hV₂ hT₂c hT₂v h0C₂ hC₂y_nn _ hext₂ hV₂pos hc ↦
            zonotope_subset_of_isCompact_oriented hV₂ hT₂c hT₂v
              (hc ▸ (Metric.isCompact_of_isClosed_isBounded isClosed_closure hC₁_bdd).image
                (orientedEquiv a (-a) hau).symm.toContinuousLinearEquiv.continuous)
              h0C₂ hC₂y_nn hext₂ hV₂pos
      · obtain ⟨u, hu_rec, hu_norm⟩ := exists_norm_one_mem_recessionCone_of_not_isBounded
          (convex_convexHull ℝ T₁).closure isClosed_closure h0C₁ hC₁_bdd
        have huC₁ : u ∈ C₁ := by simpa using Set.mem_recessionCone.mp hu_rec 0 h0C₁ 1 zero_le_one
        have hau : ⟪a, u⟫ < 0 := lt_of_le_of_ne (hl_C₁ u huC₁).1
          fun h ↦ (fun h0 ↦ by simp [h0] at hu_norm) ((hl_C₁ u huC₁).2 h.symm.le)
        exact oriented_zonotope_transport (by rw [Finset.coe_image]; exact hV.signFlip hε)
          ((Homeomorph.addLeft (-x)).isClosed_image.mpr hTc) hV'T₁ h0C₁ hl_C₁ hV'neg hau
          fun {V₂ T₂} hV₂ hT₂c hT₂v h0C₂ hC₂y_nn hC₂y_zero hext₂ hV₂pos hc ↦ by
            have hrec_y₂ : !₂[0, 1] ∈ Set.recessionCone ℝ (_root_.closure (convexHull ℝ T₂)) := by
              let Φa := (orientedEquiv a u hau).symm.toAffineEquiv
              have himg := (Φa.linear_mem_recessionCone_image C₁ u).mpr hu_rec
              rw [show Φa.linear u = (orientedEquiv a u hau).symm u from rfl,
                orientedEquiv_symm_u a u hau] at himg; rwa [hc]
            exact zonotope_subset_of_unbounded_oriented hV₂ hT₂c hT₂v h0C₂ hC₂y_nn hC₂y_zero hext₂
              hrec_y₂ hV₂pos
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hyC, hy_eq⟩ := hC₁_eq ▸ hzon_sub_C₁ (by rw [← hV'_p]; exact ⟨z, hz, rfl⟩)
    simp only [vadd_eq_add] at hy_eq ⊢
    rwa [show x - ∑ v ∈ V with 0 < l v, v + z = y by
      calc x - ∑ v ∈ V with 0 < l v, v + z = x + ((-p) + z) := by dsimp only [p]; abel
        _ = x + (-x + y) := by rw [hy_eq]
        _ = y := by abel]

/-- Explicit planar subset-sum inclusion: under the hypotheses of
`zonotope_vadd_subset_of_mem_toExposed_planar`, with `p = ∑ v ∈ V.filter (fun v ↦ 0 < l v), v`,
`x ∈ (x - p) +ᵥ Convex.subsetSums V id ⊆ closure (convexHull ℝ T)`. -/
theorem vadd_subsetSums_subset_of_mem_toExposed_planar
    {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV : IsNonParallel (V : Set (EuclideanSpace ℝ (Fin 2))))
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set (EuclideanSpace ℝ (Fin 2))) T)
    {l : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ l.toExposed (_root_.closure (convexHull ℝ T)))
    (huniq : ∀ y ∈ _root_.closure (convexHull ℝ T), l x ≤ l y → y = x) :
    let p := ∑ v ∈ V.filter (fun v ↦ 0 < l v), v
    x ∈ (x - p) +ᵥ Convex.subsetSums V id ∧
      (x - p) +ᵥ Convex.subsetSums V id ⊆ _root_.closure (convexHull ℝ T) := by
  obtain ⟨hmem, hsub⟩ := zonotope_vadd_subset_of_mem_toExposed_planar hV hTc hT hx huniq
  exact ⟨hmem, (Set.vadd_set_mono (Convex.subsetSums_subset_zonotope V id)).trans hsub⟩

/-- Planar exposed-point subset-sum theorem: if `V ⊂ ℝ²` satisfies `IsNonParallel`, `T ⊂ ℝ²` is
closed and `V`-closed, and `x` is an exposed point of `closure (convexHull ℝ T)`, then there exists
`t` with `x ∈ t +ᵥ Convex.subsetSums V id ⊆ closure (convexHull ℝ T)`. -/
theorem exists_vadd_subsetSums_of_isExposed_planar
    {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV : IsNonParallel (V : Set (EuclideanSpace ℝ (Fin 2))))
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set (EuclideanSpace ℝ (Fin 2))) T)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (_root_.closure (convexHull ℝ T)).exposedPoints ℝ) :
    ∃ t : EuclideanSpace ℝ (Fin 2), x ∈ t +ᵥ Convex.subsetSums V id ∧
      t +ᵥ Convex.subsetSums V id ⊆ _root_.closure (convexHull ℝ T) := by
  obtain ⟨hxC, l, hl⟩ := exposed_point_def.mp hx
  exact ⟨_, vadd_subsetSums_subset_of_mem_toExposed_planar hV hTc hT
    ⟨hxC, fun y hy ↦ (hl y hy).1⟩ (fun y hy ↦ (hl y hy).2)⟩

end PlanarUnified

end Papers.arxiv_2512_03273
