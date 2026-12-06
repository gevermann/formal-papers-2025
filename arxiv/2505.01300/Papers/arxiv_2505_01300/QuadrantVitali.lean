module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.JointDerivative

import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Vitali Covering Theorem for Quadrant Cubes

This module establishes the finite pairwise-disjoint quadrant-cube Vitali covering lemma
`exists_finset_disjoint_quadrantCube_covering` via `IsUnifLocDoublingMeasure.vitaliFamily`,
alongside Lebesgue measure identities for quadrant cubes and interiors of closed rectangles.

## Main declarations

* `Papers.arxiv_2505_01300.volume_quadrantCube`
* `Papers.arxiv_2505_01300.volume_Icc_sdiff_interior`
* `Papers.arxiv_2505_01300.ae_restrict_interior_Icc`
* `Papers.arxiv_2505_01300.exists_finset_disjoint_quadrantCube_covering`

## Source correspondence

Formalized from `main.tex` (Vitali covering machinery in
Sections 2.1–2.2 at lines 370–405 and 524–565, and Appendix A.2 at lines 1011–1023).
-/

public section

open Filter Set MeasureTheory
open scoped Topology ENNReal Function

namespace Papers.arxiv_2505_01300

section QuadrantCovering

private noncomputable def quadrantCubeCenter {n : ℕ} (x : Fin n → ℝ) (ε : Fin n → Bool)
    (h : ℝ) : Fin n → ℝ :=
  fun i ↦ if ε i then x i + h / 2 else x i - h / 2

private lemma quadrantCube_eq_closedBall {n : ℕ} (x : Fin n → ℝ) (ε : Fin n → Bool)
    {h : ℝ} (hh : 0 ≤ h) :
    Icc (quadrantLower x ε h) (quadrantUpper x ε h) =
      Metric.closedBall (quadrantCubeCenter x ε h) (h / 2) := by
  ext y
  simp only [mem_Icc, Pi.le_def, quadrantLower_apply, quadrantUpper_apply, Metric.mem_closedBall]
  rw [dist_pi_le_iff (div_nonneg hh zero_le_two)]
  constructor
  · intro ⟨hlo, hhi⟩ i
    have h1 := hlo i
    have h2 := hhi i
    rw [Real.dist_eq, abs_le, quadrantCubeCenter]
    cases hε : ε i <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
      constructor <;> linarith
  · intro hy
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      have hi := hy i <;>
      rw [Real.dist_eq, abs_le, quadrantCubeCenter] at hi <;>
      cases hε : ε i <;>
      simp only [hε, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
      linarith

private lemma dist_self_quadrantCubeCenter {n : ℕ} (x : Fin n → ℝ) (ε : Fin n → Bool)
    {h : ℝ} (hh : 0 ≤ h) :
    dist x (quadrantCubeCenter x ε h) ≤ 1 * (h / 2) := by
  rw [one_mul, dist_pi_le_iff (div_nonneg hh zero_le_two)]
  intro i
  rw [Real.dist_eq, quadrantCubeCenter, abs_le]
  cases hε : ε i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith

/-- Lebesgue volume of a closed `ε`-quadrant cube of side length `h ≥ 0` is
`ENNReal.ofReal (h ^ n)`. -/
theorem volume_quadrantCube {n : ℕ} (x : Fin n → ℝ) (ε : Fin n → Bool)
    {h : ℝ} (hh : 0 ≤ h) :
    volume (Icc (quadrantLower x ε h) (quadrantUpper x ε h)) = ENNReal.ofReal (h ^ n) := by
  rw [Real.volume_Icc_pi]
  have hdiff : ∀ i : Fin n, quadrantUpper x ε h i - quadrantLower x ε h i = h := fun i ↦ by
    cases hε : ε i <;> simp [hε]
  simp_rw [hdiff]
  rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow hh]

private lemma interior_Icc_eq_pi_Ioo {n : ℕ} (a b : Fin n → ℝ) :
    interior (Icc a b) = Set.pi Set.univ fun i ↦ Ioo (a i) (b i) := by
  rw [← pi_univ_Icc, interior_pi_set Set.finite_univ]
  simp only [interior_Icc]

/-- The boundary `Icc a b \ interior (Icc a b)` of a closed rectangle has Lebesgue measure zero. -/
theorem volume_Icc_sdiff_interior {n : ℕ} (a b : Fin n → ℝ) :
    volume (Icc a b \ interior (Icc a b)) = 0 := by
  rw [interior_Icc_eq_pi_Ioo]
  have hae : (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) =ᵐ[volume] Icc a b := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hset : Icc a b \ (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) =
      {x | ¬(x ∈ Icc a b → x ∈ Set.pi Set.univ fun i ↦ Ioo (a i) (b i))} := by
    ext x; simp only [Set.mem_sdiff, mem_ofPred_eq, not_imp]
  rw [hset, ← ae_iff]
  filter_upwards [hae] with x hx hmem
  exact hx.mpr hmem

/-- Almost every point of `Icc a b` with respect to `volume.restrict (Icc a b)` belongs to
`interior (Icc a b)`. -/
theorem ae_restrict_interior_Icc {n : ℕ} (a b : Fin n → ℝ) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), x ∈ interior (Icc a b) := by
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
  have hset : {x | ¬(x ∈ Icc a b → x ∈ interior (Icc a b))} = Icc a b \ interior (Icc a b) := by
    ext x; simp only [mem_ofPred_eq, not_imp, Set.mem_sdiff]
  rw [hset]
  exact volume_Icc_sdiff_interior a b

/-- **Vitali covering lemma for quadrant cubes**: given a finite-volume set `U`, a (possibly
non-measurable) subset `S`, a quadrant `ε`, and a scale predicate `P` holding at arbitrarily small
scales inside `U` at every point of `S`, one can extract finitely many pairwise-disjoint closed
`ε`-quadrant cubes inside `U` satisfying `P`, whose total volume is at most `volume.real U` and
whose open interiors cover `S` up to outer measure `ENNReal.ofReal δ`. -/
theorem exists_finset_disjoint_quadrantCube_covering {n : ℕ}
    {U S : Set (Fin n → ℝ)} (hU : volume U < ⊤)
    (ε : Fin n → Bool) (P : (Fin n → ℝ) → ℝ → Prop)
    (hP : ∀ x ∈ S, ∀ r > 0,
      ∃ h ∈ Ioo 0 r, Icc (quadrantLower x ε h) (quadrantUpper x ε h) ⊆ U ∧ P x h)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (x : Fin M → Fin n → ℝ) (h : Fin M → ℝ),
      (∀ k, x k ∈ S) ∧
      (∀ k, 0 < h k) ∧
      (∀ k, Icc (quadrantLower (x k) ε (h k)) (quadrantUpper (x k) ε (h k)) ⊆ U) ∧
      (∀ k, P (x k) (h k)) ∧
      Pairwise (Disjoint on fun k ↦
        Icc (quadrantLower (x k) ε (h k)) (quadrantUpper (x k) ε (h k))) ∧
      (∑ k, h k ^ n ≤ volume.real U) ∧
      volume (S \ ⋃ k, interior (Icc (quadrantLower (x k) ε (h k))
        (quadrantUpper (x k) ε (h k)))) ≤ ENNReal.ofReal δ := by
  let v := IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure (Fin n → ℝ)) 1
  let Q : (Fin n → ℝ) → ℝ → Set (Fin n → ℝ) :=
    fun x h ↦ Icc (quadrantLower x ε h) (quadrantUpper x ε h)
  let fam : (Fin n → ℝ) → Set (Set (Fin n → ℝ)) :=
    fun x ↦ {T | ∃ h : ℝ, 0 < h ∧ T = Q x h ∧ Q x h ⊆ U ∧ P x h}
  have hfine : v.FineSubfamilyOn fam S := by
    intro x hx r hr
    obtain ⟨h, ⟨hh0, hhr⟩, hsub, hPx⟩ := hP x hx r hr
    refine ⟨Q x h, ⟨?_, h, hh0, rfl, hsub, hPx⟩, ?_⟩
    · dsimp only [Q]
      rw [quadrantCube_eq_closedBall x ε hh0.le]
      exact IsUnifLocDoublingMeasure.closedBall_mem_vitaliFamily_of_dist_le_mul volume
        (dist_self_quadrantCubeCenter x ε hh0.le) (half_pos hh0)
    · exact (quadrant_Icc_subset_ball x ε hh0 hhr).trans Metric.ball_subset_closedBall
  have hmem_fam : ∀ p : hfine.index,
      ∃ h : ℝ, 0 < h ∧ hfine.covering p = Q p.1.1 h ∧ Q p.1.1 h ⊆ U ∧ P p.1.1 h := fun p ↦
    hfine.covering_mem p.2
  have hsum_eq :
      (∑' p : hfine.index, volume (hfine.covering p)) =
        volume (⋃ p ∈ hfine.index, hfine.covering p) := by
    rw [measure_biUnion hfine.index_countable hfine.covering_disjoint
      (fun p hp ↦ hfine.measurableSet_u hp)]
  have hbiUnion_sub : (⋃ p ∈ hfine.index, hfine.covering p) ⊆ U := by
    refine iUnion₂_subset fun p hp ↦ ?_
    obtain ⟨_, _, hcov, hsub, _⟩ := hmem_fam ⟨p, hp⟩
    rw [hcov]; exact hsub
  have hsum_ne_top : (∑' p : hfine.index, volume (hfine.covering p)) ≠ ⊤ :=
    (hsum_eq.symm ▸ (measure_mono hbiUnion_sub).trans_lt hU).ne
  obtain ⟨F, hF_tail⟩ : ∃ F : Finset hfine.index,
      (∑' p : {p : hfine.index // p ∉ F}, volume (hfine.covering p.1)) < ENNReal.ofReal δ :=
    ((tendsto_order.1 (ENNReal.tendsto_tsum_compl_atTop_zero hsum_ne_top)).2 _
      (ENNReal.ofReal_pos.mpr hδ)).exists
  have hnull_bd : volume (S \ ⋃ p ∈ hfine.index, interior (hfine.covering p)) = 0 := by
    have hbd_each : ∀ p ∈ hfine.index,
        volume (hfine.covering p \ interior (hfine.covering p)) = 0 := by
      intro p hp
      obtain ⟨h, _, hcov, _, _⟩ := hmem_fam ⟨p, hp⟩
      rw [hcov]
      exact volume_Icc_sdiff_interior _ _
    have hbd_union :
        volume (⋃ p ∈ hfine.index, (hfine.covering p \ interior (hfine.covering p))) = 0 :=
      (measure_biUnion_null_iff hfine.index_countable).mpr hbd_each
    have hsub : S \ ⋃ p ∈ hfine.index, interior (hfine.covering p) ⊆
        (S \ ⋃ p ∈ hfine.index, hfine.covering p) ∪
          ⋃ p ∈ hfine.index, (hfine.covering p \ interior (hfine.covering p)) := by
      intro y ⟨hyS, hy_not⟩
      by_cases hy_cov : y ∈ ⋃ p ∈ hfine.index, hfine.covering p
      · right
        rcases mem_iUnion₂.mp hy_cov with ⟨p, hp, hyp⟩
        exact mem_biUnion hp ⟨hyp, fun hy_int ↦ hy_not (mem_biUnion hp hy_int)⟩
      · exact Or.inl ⟨hyS, hy_cov⟩
    exact measure_mono_null hsub (measure_union_null hfine.measure_sdiff_biUnion hbd_union)
  let M := F.card
  let e : F ≃ Fin M := F.equivFin
  let pFn : Fin M → hfine.index := fun k ↦ (e.symm k).1
  let xFn : Fin M → Fin n → ℝ := fun k ↦ (pFn k).1.1
  let hFn : Fin M → ℝ := fun k ↦ (hmem_fam (pFn k)).choose
  have hh_pos : ∀ k, 0 < hFn k := fun k ↦ (hmem_fam (pFn k)).choose_spec.1
  have hcov_eq : ∀ k, hfine.covering (pFn k) = Q (xFn k) (hFn k) :=
    fun k ↦ (hmem_fam (pFn k)).choose_spec.2.1
  have hsub_U : ∀ k, Q (xFn k) (hFn k) ⊆ U := fun k ↦ (hmem_fam (pFn k)).choose_spec.2.2.1
  have hP_k : ∀ k, P (xFn k) (hFn k) := fun k ↦ (hmem_fam (pFn k)).choose_spec.2.2.2
  have hp_inj : Function.Injective pFn := Subtype.val_injective.comp e.symm.injective
  have hdisj : Pairwise (Disjoint on fun k ↦ Q (xFn k) (hFn k)) := by
    intro k₁ k₂ hne
    simpa only [Function.onFun, hcov_eq] using hfine.covering_disjoint_subtype (hp_inj.ne hne)
  have hvol_sum : ∑ k, hFn k ^ n ≤ volume.real U := by
    have hmeas : ∑ k : Fin M, ENNReal.ofReal (hFn k ^ n) ≤ volume U := by
      calc
        ∑ k : Fin M, ENNReal.ofReal (hFn k ^ n)
            = ∑ k : Fin M, volume (Q (xFn k) (hFn k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact (volume_quadrantCube (xFn k) ε (hh_pos k).le).symm
        _ = volume (⋃ k : Fin M, Q (xFn k) (hFn k)) := by
          rw [measure_iUnion hdisj (fun _ ↦ measurableSet_Icc), tsum_fintype]
        _ ≤ volume U := measure_mono (iUnion_subset hsub_U)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ pow_nonneg (hh_pos k).le n)] at hmeas
    have hsum_nonneg : 0 ≤ ∑ k : Fin M, hFn k ^ n :=
      Finset.sum_nonneg fun k _ ↦ pow_nonneg (hh_pos k).le n
    calc
      ∑ k : Fin M, hFn k ^ n = (ENNReal.ofReal (∑ k : Fin M, hFn k ^ n)).toReal :=
        (ENNReal.toReal_ofReal hsum_nonneg).symm
      _ ≤ volume.real U := ENNReal.toReal_mono hU.ne hmeas
  have hS_tail :
      volume (S \ ⋃ k : Fin M, interior (Q (xFn k) (hFn k))) ≤ ENNReal.ofReal δ := by
    have hcount_sub : Countable {p : hfine.index // p ∉ F} := by
      have : Countable hfine.index := hfine.index_countable.to_subtype
      infer_instance
    have hsub_tail : S \ ⋃ k : Fin M, interior (Q (xFn k) (hFn k)) ⊆
        (S \ ⋃ p ∈ hfine.index, interior (hfine.covering p)) ∪
          ⋃ p : {p : hfine.index // p ∉ F}, hfine.covering p.1 := by
      intro y ⟨hyS, hy_not⟩
      by_cases hy_all : y ∈ ⋃ p ∈ hfine.index, interior (hfine.covering p)
      · right
        rcases mem_iUnion₂.mp hy_all with ⟨p, hp, hyp⟩
        have hpF : (⟨p, hp⟩ : hfine.index) ∉ F := by
          intro hmem
          apply hy_not
          let k := e ⟨⟨p, hp⟩, hmem⟩
          refine mem_iUnion.mpr ⟨k, ?_⟩
          have hpk : pFn k = ⟨p, hp⟩ := Subtype.ext (by simp [pFn, k])
          simpa only [← hcov_eq k, hpk] using hyp
        exact mem_iUnion.mpr ⟨⟨⟨p, hp⟩, hpF⟩, interior_subset hyp⟩
      · exact Or.inl ⟨hyS, hy_all⟩
    calc
      volume (S \ ⋃ k : Fin M, interior (Q (xFn k) (hFn k)))
          ≤ volume (S \ ⋃ p ∈ hfine.index, interior (hfine.covering p)) +
            volume (⋃ p : {p : hfine.index // p ∉ F}, hfine.covering p.1) :=
        (measure_mono hsub_tail).trans (measure_union_le _ _)
      _ ≤ 0 + ∑' p : {p : hfine.index // p ∉ F}, volume (hfine.covering p.1) := by
        rw [hnull_bd]
        exact add_le_add le_rfl (measure_iUnion_le _)
      _ ≤ ENNReal.ofReal δ := by rw [zero_add]; exact hF_tail.le
  exact ⟨M, xFn, hFn, fun k ↦ hfine.index_subset _ (pFn k).2, hh_pos, hsub_U, hP_k, hdisj,
    hvol_sum, hS_tail⟩

end QuadrantCovering

end Papers.arxiv_2505_01300
