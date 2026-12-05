module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02336.AlternatingStretch

import Papers.arxiv_2505_02336.BlockRatioSequences
import Papers.arxiv_2505_02336.ExtremeDimensions
import Papers.arxiv_2505_02336.GeneralDimension
import Papers.arxiv_2505_02336.PrimitiveProducts

/-!
# Intermediate Value Property and Strict Four-Dimension Inequalities for Moving-Hole Survivor Sets

Extreme local dimension evaluations on `alternatingStretchSet b m p q`, sharpness witnesses for
bounded stretch lengths, the intermediate value theorem for Hausdorff and packing dimensions, and
positive symbolic Hausdorff dimension for the strict four-dimension inequality set
(`arXiv:2505.02336`, Section 4 and `\label{thm:intermediate value}`).

## Main declarations

* `MovingHole.limsup_natCast_eq_top_iff_not_bddAbove`,
  `MovingHole.limsup_natCast_eq_top_iff_forall_le`,
  `MovingHole.assouadDim_of_mem_alternatingStretchSet_unbounded_po`,
  `MovingHole.assouadDim_of_mem_alternatingStretchSet_not_bddAbove_po`,
  `MovingHole.lowerDim_of_mem_alternatingStretchSet_unbounded_td`,
  `MovingHole.lowerDim_of_mem_alternatingStretchSet_not_bddAbove_td`,
  `MovingHole.exists_bdd_pos_mem_alternatingStretchSet_assouadDim_lt`,
  `MovingHole.exists_bdd_pos_mem_alternatingStretchSet_lt_lowerDim`:
  extreme local dimension evaluations and bounded-stretch sharpness witnesses.
* `MovingHole.dimH_levelSet_hausdorff_ge`, `MovingHole.dimH_dyn_levelSet_hausdorff_ge`,
  `MovingHole.uncountable_levelSet`, `MovingHole.dimH_strictFourDimSet_hausdorff_ge`,
  `MovingHole.exists_strict_four_dimensions_survivorSet`,
  `MovingHole.intermediate_value_survivorSet`:
  intermediate value theorem and strict four-dimension separation.

## Source correspondence

`Revision-Kong-Sun-Wang-2025.tex`: `\label{prop:dim-L-A}` and
`\label{thm:intermediate value}` (i)–(iii).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace MovingHole

/-! ### 1. Extreme local dimensions on `alternatingStretchSet` -/

section AlternatingExtremeDimensions

/-- Equivalence between `limsup (fun n ↦ (u n : ℝ≥0∞)) atTop = ⊤` and unboundedness from above
`¬ BddAbove (Set.range u)` for any natural-number sequence `u : ℕ → ℕ`. -/
theorem limsup_natCast_eq_top_iff_not_bddAbove (u : ℕ → ℕ) :
    limsup (fun n : ℕ ↦ (u n : ℝ≥0∞)) atTop = ⊤ ↔ ¬ BddAbove (Set.range u) := by
  constructor
  · intro htop ⟨M, hM⟩
    have hle : limsup (fun n : ℕ ↦ (u n : ℝ≥0∞)) atTop ≤ (M : ℝ≥0∞) :=
      limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n ↦ Nat.cast_le.mpr (hM ⟨n, rfl⟩))
    rw [htop] at hle; exact (ENNReal.natCast_ne_top M) (top_le_iff.mp hle)
  · intro hunb; rw [eq_top_iff]; refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt y.toReal
    have hM_gt : y < (M : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hy.ne_top, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hM)).mpr hM
    refine le_limsup_of_frequently_le (frequently_atTop.mpr fun N ↦ ?_) (by isBoundedDefault)
    by_contra! h_no; refine hunb ⟨max M ((Finset.range N).sup u), ?_⟩; rintro _ ⟨k, rfl⟩
    by_cases hk : k < N
    · exact (Finset.le_sup (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
    · exact (Nat.cast_lt.mp ((h_no k (Nat.le_of_not_lt hk)).trans hM_gt)).le.trans
        (le_max_left _ _)

/-- Equivalence between `limsup (fun n ↦ (u n : ℝ≥0∞)) atTop = ⊤` and `∀ L, ∃ n, L ≤ u n`
for any natural-number sequence `u : ℕ → ℕ`. -/
theorem limsup_natCast_eq_top_iff_forall_le (u : ℕ → ℕ) :
    limsup (fun n : ℕ ↦ (u n : ℝ≥0∞)) atTop = ⊤ ↔ ∀ L : ℕ, ∃ n : ℕ, L ≤ u n := by
  rw [limsup_natCast_eq_top_iff_not_bddAbove, not_bddAbove_iff]
  exact ⟨fun h L ↦ let ⟨_, ⟨n, rfl⟩, hn⟩ := h L; ⟨n, hn.le⟩,
    fun h M ↦ let ⟨n, hn⟩ := h (M + 1); ⟨u n, ⟨n, rfl⟩, by omega⟩⟩

/-- Exact Assouad dimension on `alternatingStretchSet b m p q` when `limsup p_n = ⊤`:
`assouadDim (survivorSet b ω) = ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)`. -/
theorem assouadDim_of_mem_alternatingStretchSet_unbounded_po {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {p q : ℕ → ℕ} (hp_unb : limsup (fun n : ℕ ↦ (p n : ℝ≥0∞)) atTop = ⊤)
    {ω : ℕ → Fin m → Fin b} (hω : ω ∈ alternatingStretchSet b m p q) :
    assouadDim (survivorSet b ω) = ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) := by
  refine assouadDim_survivorSet_eq_of_unbounded_po hb hm fun L ↦ ?_
  obtain ⟨n, hn⟩ := (limsup_natCast_eq_top_iff_forall_le p).mp hp_unb L
  exact ⟨stretchBound m p q n, fun j hj1 hj2 ↦
    isProgressivelyOverlappingAt_of_mem_alternatingStretchSet hω hj1 (hj2.trans (by omega))⟩

/-- Exact Assouad dimension on `alternatingStretchSet b m p q` under `¬ BddAbove (Set.range p)`. -/
theorem assouadDim_of_mem_alternatingStretchSet_not_bddAbove_po {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {p q : ℕ → ℕ} (hp_unb : ¬ BddAbove (Set.range p))
    {ω : ℕ → Fin m → Fin b} (hω : ω ∈ alternatingStretchSet b m p q) :
    assouadDim (survivorSet b ω) = ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) :=
  assouadDim_of_mem_alternatingStretchSet_unbounded_po hb hm
    ((limsup_natCast_eq_top_iff_not_bddAbove p).mpr hp_unb) hω

/-- Exact lower dimension on `alternatingStretchSet b m p q` when `limsup q_n = ⊤`:
`lowerDim (survivorSet b ω) = ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b)`. -/
theorem lowerDim_of_mem_alternatingStretchSet_unbounded_td {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {p q : ℕ → ℕ} (hq_unb : limsup (fun n : ℕ ↦ (q n : ℝ≥0∞)) atTop = ⊤)
    {ω : ℕ → Fin m → Fin b} (hω : ω ∈ alternatingStretchSet b m p q) :
    lowerDim (survivorSet b ω) = ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) := by
  refine lowerDim_survivorSet_eq_of_unbounded_td hb hm fun L ↦ ?_
  obtain ⟨n, hn⟩ := (limsup_natCast_eq_top_iff_forall_le q).mp hq_unb L
  exact ⟨stretchBound m p q n + p n, fun j hj1 hj2 ↦
    isTotallyDistinctAt_of_mem_alternatingStretchSet hω hj1 (hj2.trans (by omega))⟩

/-- Exact lower dimension on `alternatingStretchSet b m p q` under `¬ BddAbove (Set.range q)`. -/
theorem lowerDim_of_mem_alternatingStretchSet_not_bddAbove_td {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {p q : ℕ → ℕ} (hq_unb : ¬ BddAbove (Set.range q))
    {ω : ℕ → Fin m → Fin b} (hω : ω ∈ alternatingStretchSet b m p q) :
    lowerDim (survivorSet b ω) = ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) :=
  lowerDim_of_mem_alternatingStretchSet_unbounded_td hb hm
    ((limsup_natCast_eq_top_iff_not_bddAbove q).mpr hq_unb) hω

private lemma dotProduct_lt_of_le_last {m : ℕ} (hm : 1 ≤ m) {a b u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) (hle : ∀ j, a j ≤ b j)
    (hlt : a ⟨m - 1, by omega⟩ < b ⟨m - 1, by omega⟩) : a ⬝ᵥ u < b ⬝ᵥ u := by
  rw [dotProduct, dotProduct,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m)),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hlt (hu _))
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle j) (hu j).le)

private lemma perronRoot_lt_of_vecMul_lt {m : ℕ} (hm : 1 ≤ m) {M : Matrix (Fin m) (Fin m) ℝ}
    (hirr : M.IsIrreducible) {v : Fin m → ℝ} (hv : ∀ j, 0 < v j) {θ : ℝ}
    (hle : ∀ j, (v ᵥ* M) j ≤ θ * v j)
    (hlt : (v ᵥ* M) ⟨m - 1, by omega⟩ < θ * v ⟨m - 1, by omega⟩) :
    Matrix.perronRoot M < θ := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨r, hr_pos, u, hu_pos, hMu⟩ := hirr.exists_mulVec_eq_smul
  rw [Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr_pos.le hu_pos hMu]
  have hvu : 0 < v ⬝ᵥ u := Finset.sum_pos (fun j _ ↦ mul_pos (hv j) (hu_pos j)) Finset.univ_nonempty
  have hlt_dot := dotProduct_lt_of_le_last hm hu_pos hle hlt
  have hsmul : (fun j ↦ θ * v j) ⬝ᵥ u = θ * (v ⬝ᵥ u) := smul_dotProduct θ v u
  rw [← Matrix.dotProduct_mulVec, hMu, dotProduct_smul, smul_eq_mul, hsmul] at hlt_dot
  exact lt_of_mul_lt_mul_right hlt_dot hvu.le

private lemma lt_perronRoot_of_lt_vecMul {m : ℕ} (hm : 1 ≤ m) {M : Matrix (Fin m) (Fin m) ℝ}
    (hirr : M.IsIrreducible) {v : Fin m → ℝ} (hv : ∀ j, 0 < v j) {θ : ℝ}
    (hle : ∀ j, θ * v j ≤ (v ᵥ* M) j) (hlt : θ * v ⟨m - 1, by omega⟩ < (v ᵥ* M) ⟨m - 1, by omega⟩) :
    θ < Matrix.perronRoot M := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨r, hr_pos, u, hu_pos, hMu⟩ := hirr.exists_mulVec_eq_smul
  rw [Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr_pos.le hu_pos hMu]
  have hvu : 0 < v ⬝ᵥ u := Finset.sum_pos (fun j _ ↦ mul_pos (hv j) (hu_pos j)) Finset.univ_nonempty
  have hlt_dot := dotProduct_lt_of_le_last hm hu_pos hle hlt
  have hsmul : (fun j ↦ θ * v j) ⬝ᵥ u = θ * (v ⬝ᵥ u) := smul_dotProduct θ v u
  rw [← Matrix.dotProduct_mulVec, hMu, dotProduct_smul, smul_eq_mul, hsmul] at hlt_dot
  exact lt_of_mul_lt_mul_right hlt_dot hvu.le

private lemma aeval_X_sub_one_mul_poPoly_real (b m : ℕ) (x : ℝ) :
    (x - 1) * Polynomial.aeval x (poPoly b m) = x ^ (m + 1) - (b : ℝ) * x ^ m + ((b : ℝ) - 1) := by
  have hid := congrArg (Polynomial.aeval x) (X_sub_one_mul_poPoly b m)
  simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, map_natCast] at hid
  simpa [Polynomial.aeval_C] using hid

private lemma perronRoot_po_pow_mul_td_lt {b m P : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) (hP : 1 ≤ P) :
    Matrix.perronRoot ((poMatrix b m) ^ P * tdMatrix b m) < (poRoot b m) ^ (P + 1) := by
  have hm1 : 1 ≤ m := by omega
  let A := poMatrix b m; let B := tdMatrix b m
  have hirr : (A ^ P * B).IsIrreducible := by
    simpa only [pow_one] using (isPrimitive_pow_mul_pow hb hm hP 1).isIrreducible
  let lam : ℝ := poRoot b m; have hlam_pos : 0 < lam := poRoot_pos hb hm
  let v : Fin m → ℝ := fun j ↦ lam ^ (j : ℕ)
  have hvA : v ᵥ* A = lam • v := by
    ext ⟨j, hjm⟩; by_cases hj1 : j + 1 < m
    · rw [vecMul_poMatrix_lt v ⟨j, hjm⟩ hj1, Pi.smul_apply, smul_eq_mul]; dsimp [v]; rw [pow_succ']
    · have hj_last : (⟨j, hjm⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj_last, vecMul_poMatrix_last hm1, Pi.smul_apply, smul_eq_mul]
      have haev := poRoot_aeval hb hm; rw [aeval_poPoly] at haev
      have hsum : ((b : ℝ) - 1) * ∑ i : Fin m, v i = lam ^ m := by
        rw [show ∑ i : Fin m, v i = ∑ i ∈ Finset.range m, lam ^ i from by
          dsimp [v]; exact Fin.sum_univ_eq_sum_range (fun i ↦ lam ^ i) m]
        linarith
      rw [hsum]; dsimp [v]; rw [← pow_succ', show (m - 1) + 1 = m by omega]
  have hvA_pow : ∀ t : ℕ, v ᵥ* A ^ t = lam ^ t • v := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hvA,
        smul_smul, mul_comm (lam ^ t) lam, pow_succ']
  have hvB_last : (v ᵥ* B) ⟨m - 1, by omega⟩ < lam * v ⟨m - 1, by omega⟩ := by
    rw [vecMul_tdMatrix_last hm]
    have haev := aeval_X_sub_one_mul_poPoly_real b m lam
    rw [poRoot_aeval hb hm, mul_zero] at haev
    have hsub : (b : ℝ) - 1 < lam := sub_one_lt_poRoot hb hm
    rw [show v ⟨0, hm1⟩ = 1 from pow_zero lam, show v ⟨m - 1, by omega⟩ = lam ^ (m - 1) from rfl]
    have hpow_m : lam * lam ^ (m - 1) = lam ^ m := by
      rw [← pow_succ', show (m - 1) + 1 = m by omega]
    have hpow_m1 : lam * lam ^ m = lam ^ (m + 1) := by rw [← pow_succ']
    have hmul_lt : lam * ((b : ℝ) * lam ^ (m - 1) - 1 - lam * lam ^ (m - 1)) < 0 := by
      rw [mul_sub, mul_sub, mul_one, mul_left_comm lam (b : ℝ), hpow_m, hpow_m1]
      linarith [haev, hsub]
    exact sub_lt_zero.mp ((mul_neg_iff.mp hmul_lt).resolve_right (fun h ↦ hlam_pos.not_gt h.1)).2
  have hvB_le : ∀ j : Fin m, (v ᵥ* B) j ≤ lam * v j := fun ⟨j, hjm⟩ ↦ by
    by_cases hj1 : j + 1 < m
    · rw [vecMul_tdMatrix_lt v ⟨j, hjm⟩ hj1]; dsimp [v]; rw [pow_succ']
    · rw [show (⟨j, hjm⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hvB_last.le
  refine perronRoot_lt_of_vecMul_lt hm1 hirr (v := v) (fun j ↦ pow_pos hlam_pos (j : ℕ))
    (fun j ↦ ?_) ?_ <;>
    rw [← Matrix.vecMul_vecMul, hvA_pow P, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul,
      show (poRoot b m) ^ (P + 1) = lam ^ P * lam from pow_succ lam P, mul_assoc]
  · exact mul_le_mul_of_nonneg_left (hvB_le j) (pow_nonneg hlam_pos.le P)
  · exact mul_lt_mul_of_pos_left hvB_last (pow_pos hlam_pos P)

private lemma tdRoot_pow_lt_perronRoot_po_pow_mul_td {b m P : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (hP : 1 ≤ P) :
    (tdRoot b m) ^ (P + 1) < Matrix.perronRoot ((poMatrix b m) ^ P * tdMatrix b m) := by
  have hm1 : 1 ≤ m := by omega
  have hb1 : 1 ≤ b := by omega
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  let A := poMatrix b m; let B := tdMatrix b m
  have hirr : (A ^ P * B).IsIrreducible := by
    simpa only [pow_one] using (isPrimitive_pow_mul_pow hb hm hP 1).isIrreducible
  let η : ℝ := tdRoot b m; have hη_pos : 0 < η := tdRoot_pos hb hm
  let v : Fin m → ℝ := fun j ↦ η ^ (j : ℕ)
  have hvB : v ᵥ* B = η • v := by
    ext ⟨j, hjm⟩; by_cases hj1 : j + 1 < m
    · rw [vecMul_tdMatrix_lt v ⟨j, hjm⟩ hj1, Pi.smul_apply, smul_eq_mul]; dsimp [v]; rw [pow_succ']
    · rw [show (⟨j, hjm⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        vecMul_tdMatrix_last hm, Pi.smul_apply, smul_eq_mul]
      have haev := tdRoot_aeval hb hm; rw [aeval_tdPoly] at haev
      rw [show v ⟨0, hm1⟩ = 1 from pow_zero η, show v ⟨m - 1, by omega⟩ = η ^ (m - 1) from rfl,
        show η * η ^ (m - 1) = η ^ m by rw [← pow_succ', show (m - 1) + 1 = m by omega]]
      linarith
  let eLast : Fin m → ℝ := Pi.single ⟨m - 1, by omega⟩ 1
  let δ : ℝ := (v ᵥ* A) ⟨m - 1, by omega⟩ - η * v ⟨m - 1, by omega⟩
  have hδ_pos : 0 < δ := by
    change 0 < (v ᵥ* A) ⟨m - 1, by omega⟩ - η * v ⟨m - 1, by omega⟩
    rw [vecMul_poMatrix_last hm1]
    have haev := aeval_X_sub_one_mul_poPoly_real b m η; rw [aeval_poPoly] at haev
    have htd0 := tdRoot_aeval hb hm; rw [aeval_tdPoly] at htd0
    change η ^ m - (b : ℝ) * η ^ (m - 1) + 1 = 0 at htd0
    have hpm : η ^ m = η * η ^ (m - 1) := by rw [← pow_succ', show (m - 1) + 1 = m by omega]
    have hpow_m1 : η ^ (m + 1) - (b : ℝ) * η ^ m = -η := by
      have h1 : η ^ (m + 1) - (b : ℝ) * η ^ m = η * (η ^ m - (b : ℝ) * η ^ (m - 1)) := by
        rw [pow_succ', hpm]; ring
      rw [show η ^ m - (b : ℝ) * η ^ (m - 1) = -1 by linarith only [htd0]] at h1; linarith only [h1]
    have hsum_eq : ∑ i : Fin m, v i = ∑ i ∈ Finset.range m, η ^ i := by
      dsimp [v]; exact Fin.sum_univ_eq_sum_range (fun i ↦ η ^ i) m
    have hvm : η * v ⟨m - 1, by omega⟩ = η ^ m := by
      dsimp [v]; rw [← pow_succ', show (m - 1) + 1 = m by omega]
    have hneg :
        (η - 1) * (η ^ m - ((b : ℝ) - 1) * ∑ i ∈ Finset.range m, η ^ i) = (b : ℝ) - 1 - η := by
      linarith [haev, hpow_m1]
    have hsub : (b : ℝ) - 1 < η := sub_one_lt_tdRoot hb hm
    have hη1 : 1 < η := one_lt_tdRoot hb hm
    rw [hsum_eq, hvm]; nlinarith
  have hvA_eq : v ᵥ* A = η • v + δ • eLast := by
    ext ⟨j, hjm⟩; by_cases hj1 : j + 1 < m
    · rw [vecMul_poMatrix_lt v ⟨j, hjm⟩ hj1, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      simp [eLast, show (⟨j, hjm⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega]
      dsimp [v]; rw [pow_succ']
    · rw [show (⟨j, hjm⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      dsimp [eLast]; rw [Pi.single_eq_same, mul_one]; dsimp [δ]; ring
  let GoodVec : (Fin m → ℝ) → Prop := fun w ↦
    (∀ i, 0 ≤ w i) ∧ w ⟨0, hm1⟩ ≤ w ⟨m - 1, by omega⟩ ∧ 0 < w ⟨m - 1, by omega⟩
  have hGood_eLast : GoodVec eLast := by
    refine ⟨fun i ↦ ?_, ?_, by simp [eLast]⟩
    · by_cases h : i = ⟨m - 1, by omega⟩ <;> simp [eLast, h]
    · simp [eLast, show (⟨0, hm1⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega]
  have hGood_A : ∀ w, GoodVec w → GoodVec (w ᵥ* A) := fun w hw ↦ by
    have hsum_ge := Finset.single_le_sum (fun i _ ↦ hw.1 i)
      (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))
    have hlast_eq : (w ᵥ* A) ⟨m - 1, by omega⟩ = ((b : ℝ) - 1) * ∑ i : Fin m, w i :=
      vecMul_poMatrix_last hm1 w
    refine ⟨fun j ↦ by
      change 0 ≤ ∑ i : Fin m, w i * A i j
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.1 i) (poMatrix_nonneg hb1 i j), ?_, ?_⟩
    · rw [vecMul_poMatrix_lt w ⟨0, hm1⟩ hm, hlast_eq]
      have h1 := Finset.single_le_sum (fun i _ ↦ hw.1 i) (Finset.mem_univ (⟨1, hm⟩ : Fin m))
      nlinarith [hw.2.2]
    · rw [hlast_eq]; nlinarith [hw.2.2]
  have heLast_B : ∀ t : ℕ, (∀ j : Fin m, 0 ≤ ((eLast ᵥ* A ^ t) ᵥ* B) j) ∧
      0 < ((eLast ᵥ* A ^ t) ᵥ* B) ⟨m - 1, by omega⟩ := fun t ↦ by
    have hw : GoodVec (eLast ᵥ* A ^ t) := by
      induction t with
      | zero => simpa using hGood_eLast
      | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul]; exact hGood_A _ ih
    have hlast : 0 < ((eLast ᵥ* A ^ t) ᵥ* B) ⟨m - 1, by omega⟩ := by
      rw [vecMul_tdMatrix_last hm]; nlinarith [hw.2.1, hw.2.2]
    refine ⟨fun ⟨j, hjm⟩ ↦ ?_, hlast⟩
    by_cases hj1 : j + 1 < m
    · rw [vecMul_tdMatrix_lt _ ⟨j, hjm⟩ hj1]; exact hw.1 _
    · rw [show (⟨j, hjm⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hlast.le
  have hind_P : ∀ P' : ℕ, 1 ≤ P' →
      (∀ j : Fin m, η ^ (P' + 1) * v j ≤ (v ᵥ* (A ^ P' * B)) j) ∧
      η ^ (P' + 1) * v ⟨m - 1, by omega⟩ < (v ᵥ* (A ^ P' * B)) ⟨m - 1, by omega⟩ := by
    intro P' hP'; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hP'; induction d with
    | zero =>
      have hB0 := heLast_B 0; simp only [pow_zero, Matrix.vecMul_one] at hB0
      rw [zero_add, pow_one, ← Matrix.vecMul_vecMul, hvA_eq, Matrix.add_vecMul, Matrix.smul_vecMul,
        Matrix.smul_vecMul, hvB]
      refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [show η ^ (1 + 1) * v j = η * (η * v j) by ring]
        linarith [mul_nonneg hδ_pos.le (hB0.1 j)]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [show η ^ (1 + 1) * v ⟨m - 1, by omega⟩ = η * (η * v ⟨m - 1, by omega⟩) by ring]
        linarith [mul_pos hδ_pos hB0.2]
    | succ d ih =>
      have h_ih := ih (by omega)
      rw [show A ^ (d + 1 + 1) = A * A ^ (d + 1) from pow_succ' A (d + 1), Matrix.mul_assoc,
        ← Matrix.vecMul_vecMul, hvA_eq, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
        ← Matrix.vecMul_vecMul]
      refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Matrix.vecMul_vecMul]
        have h1 : η ^ (d + 1 + 1 + 1) * v j ≤ η * (v ᵥ* (A ^ (d + 1) * B)) j := by
          rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (h_ih.1 j) hη_pos.le
        have h2 := (heLast_B (d + 1)).1 j; rw [← Matrix.vecMul_vecMul] at h1
        linarith [mul_nonneg hδ_pos.le h2]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Matrix.vecMul_vecMul]
        have h1 : η ^ (d + 1 + 1 + 1) * v ⟨m - 1, by omega⟩ <
            η * (v ᵥ* (A ^ (d + 1) * B)) ⟨m - 1, by omega⟩ := by
          rw [pow_succ', mul_assoc]; exact mul_lt_mul_of_pos_left h_ih.2 hη_pos
        have h2 := (heLast_B (d + 1)).2; rw [← Matrix.vecMul_vecMul] at h1
        linarith [mul_pos hδ_pos h2]
  exact lt_perronRoot_of_lt_vecMul hm1 hirr (fun j ↦ pow_pos hη_pos _)
    (hind_P P hP).1 (hind_P P hP).2

private lemma periodic_alternating_wordCount_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (ω : ℕ → Fin m → Fin b)
    (hpo_of_ne : ∀ k : ℕ, k % (m + 2) ≠ 2 → IsProgressivelyOverlappingAt ω k)
    (htd_of_eq : ∀ k : ℕ, 1 ≤ k → k % (m + 2) = 2 → IsTotallyDistinctAt ω k) :
    let r := Matrix.perronRoot ((poMatrix b m) ^ (m + 1) * tdMatrix b m)
    let β : ℝ := r ^ ((m + 2 : ℝ)⁻¹)
    1 < β ∧ (tdRoot b m) ^ (m + 2) < r ∧ r < (poRoot b m) ^ (m + 2) ∧
      ∃ C' : ℝ, 0 < C' ∧ ∀ k : ℕ, 1 ≤ k →
        C'⁻¹ * β ^ k ≤ ((survivorWords ω k).card : ℝ) ∧
          ((survivorWords ω k).card : ℝ) ≤ C' * β ^ k := by
  have hb2 : 2 ≤ b := by omega
  have hm1 : 1 ≤ m := by omega
  let M : Matrix (Fin m) (Fin m) ℝ := (poMatrix b m) ^ (m + 1) * tdMatrix b m
  have hirr : M.IsIrreducible := by
    simpa only [M, pow_one] using
      (isPrimitive_pow_mul_pow hb hm (by omega : 1 ≤ m + 1) 1).isIrreducible
  have hne : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  obtain ⟨r, hr_pos, u, hu_pos, hMu⟩ := hirr.exists_mulVec_eq_smul
  have hr_eq : Matrix.perronRoot M = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr_pos.le hu_pos hMu
  have hr_lo : (tdRoot b m) ^ (m + 2) < r :=
    hr_eq ▸ tdRoot_pow_lt_perronRoot_po_pow_mul_td hb hm (by omega : 1 ≤ m + 1)
  have hr_hi : r < (poRoot b m) ^ (m + 2) :=
    hr_eq ▸ perronRoot_po_pow_mul_td_lt hb hm (by omega : 1 ≤ m + 1)
  have hr1 : 1 < r := (one_lt_pow₀ (one_lt_tdRoot hb hm) (by omega)).trans hr_lo
  have hpow_vec : ∀ n : ℕ, wordCountVec ω (2 + n * (m + 2)) = wordCountVec ω 2 ᵥ* M ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hpo := wordCountVec_add_eq_vecMul_poMatrix_pow hm1 (ω := ω)
        (k := 2 + n * (m + 2)) (p := m + 1) fun j hj1 hj2 ↦ hpo_of_ne j ?_
      · have htd := wordCountVec_add_eq_vecMul_tdMatrix_pow hm (ω := ω)
          (k := 2 + n * (m + 2) + (m + 1)) (q := 1) fun j hj1 hj2 ↦ htd_of_eq j (by omega) ?_
        · rw [show 2 + (n + 1) * (m + 2) = 2 + n * (m + 2) + (m + 1) + 1 by ring,
            htd, hpo, ih, pow_one, show M ^ (n + 1) = M ^ n * M from pow_succ M n,
            ← Matrix.vecMul_vecMul]; dsimp [M]; rw [← Matrix.vecMul_vecMul]
        · have hmul : (n + 1) * (m + 2) = n * (m + 2) + (m + 2) := by ring
          have hj_eq : j = 2 + (n + 1) * (m + 2) := by omega
          rw [hj_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 < m + 2)]
      · obtain ⟨d, hd1, hd2, hj_eq⟩ : ∃ d, 1 ≤ d ∧ d ≤ m + 1 ∧ j = 2 + n * (m + 2) + d :=
          ⟨j - (2 + n * (m + 2)), by omega, by omega, by omega⟩
        rw [hj_eq, show 2 + n * (m + 2) + d = (2 + d) + n * (m + 2) by ring,
          Nat.add_mul_mod_self_right]
        by_cases hd_lt : 2 + d < m + 2
        · rw [Nat.mod_eq_of_lt hd_lt]; omega
        · rw [Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega : 2 + d - (m + 2) < m + 2)]; omega
  let umin := Finset.univ.inf' Finset.univ_nonempty u
  let umax := Finset.univ.sup' Finset.univ_nonempty u
  have humin_pos : 0 < umin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hu_pos i
  have humax_pos : 0 < umax :=
    lt_of_lt_of_le (hu_pos ⟨0, hm1⟩) (Finset.le_sup' u (Finset.mem_univ _))
  let D : ℝ := wordCountVec ω 2 ⬝ᵥ u
  have hD_pos : 0 < D :=
    Finset.sum_pos (fun i _ ↦ mul_pos (wordCountVec_pos hb2 ω 2 i) (hu_pos i)) Finset.univ_nonempty
  let c₁ : ℝ := D / umax; let c₂ : ℝ := D / umin
  have hc₁_pos : 0 < c₁ := div_pos hD_pos humax_pos
  have hc₂_pos : 0 < c₂ := div_pos hD_pos humin_pos
  have hsum_bnd : ∀ n : ℕ, c₁ * r ^ n ≤ ∑ i : Fin m, wordCountVec ω (2 + n * (m + 2)) i ∧
      ∑ i : Fin m, wordCountVec ω (2 + n * (m + 2)) i ≤ c₂ * r ^ n := fun n ↦ by
    have hdot : wordCountVec ω (2 + n * (m + 2)) ⬝ᵥ u = r ^ n * D := by
      rw [hpow_vec n, ← Matrix.dotProduct_mulVec, Matrix.pow_mulVec_eq_pow_smul hMu n,
        dotProduct_smul, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rw [show c₁ * r ^ n = (r ^ n * D) / umax by dsimp [c₁]; ring, div_le_iff₀ humax_pos, ← hdot]
      exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' u (Finset.mem_univ i)) (wordCountVec_nonneg ω _ i)).trans_eq
        (Finset.sum_mul Finset.univ _ umax).symm
    · rw [show c₂ * r ^ n = (r ^ n * D) / umin by dsimp [c₂]; ring, le_div_iff₀ humin_pos, ← hdot]
      exact (Finset.sum_mul Finset.univ _ umin).trans_le (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le u (Finset.mem_univ i))
          (wordCountVec_nonneg ω _ i))
  let β : ℝ := r ^ ((m + 2 : ℝ)⁻¹)
  have hβ1 : 1 < β := Real.one_lt_rpow hr1 (inv_pos.mpr (by positivity))
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have hβ_pow : β ^ (m + 2) = r := by
    dsimp [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
    push_cast; rw [inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hcard1_pos : (0 : ℝ) < ((survivorWords ω 1).card : ℝ) :=
    Nat.cast_pos.mpr (card_survivorWords_pos hb2 hm1 ω 1)
  let C' : ℝ := max (max (c₂ * (b : ℝ) ^ (m + 2)) ((b : ℝ) ^ (m + 1) * β ^ (m + 3) / c₁))
    (max (((survivorWords ω 1).card : ℝ) / β) (β / ((survivorWords ω 1).card : ℝ)))
  have hC'_pos : 0 < C' :=
    lt_of_lt_of_le (mul_pos hc₂_pos (by positivity)) ((le_max_left _ _).trans (le_max_left _ _))
  dsimp only; rw [hr_eq]
  refine ⟨hβ1, hr_lo, hr_hi, C', hC'_pos, fun k hk ↦ ?_⟩
  by_cases hk1 : k = 1
  · subst hk1; rw [pow_one]
    exact ⟨(inv_mul_le_iff₀ hC'_pos).mpr ((div_le_iff₀ hcard1_pos).mp
        ((le_max_right _ _).trans (le_max_right _ _))),
      (div_le_iff₀ hβ_pos).mp ((le_max_left _ _).trans (le_max_right _ _))⟩
  · have hk2 : 2 ≤ k := by omega
    let n : ℕ := (k - 2) / (m + 2); let rem : ℕ := (k - 2) % (m + 2)
    have hk_eq : 2 + n * (m + 2) + rem = k := by
      have := Nat.div_add_mod (k - 2) (m + 2); rw [mul_comm (m + 2) n] at this; omega
    have hrem_lt : rem < m + 2 := Nat.mod_lt _ (by omega)
    have hshift := sum_wordCountVec_add_bounds hb2 ω (2 + n * (m + 2)) rem
    rw [hk_eq] at hshift
    have hcard := sum_wordCountVec_card_bounds hb2 hm1 ω k
    have hβk : β ^ k = β ^ (2 + rem) * r ^ n := by
      rw [← hk_eq, show 2 + n * (m + 2) + rem = (2 + rem) + n * (m + 2) by omega,
        pow_add, mul_comm n (m + 2), pow_mul, hβ_pow]
    refine ⟨?_, ?_⟩
    · have hcinv : C'⁻¹ ≤ c₁ / ((b : ℝ) ^ (m + 1) * β ^ (m + 3)) :=
        (inv_le_comm₀ hC'_pos (div_pos hc₁_pos (by positivity))).mpr
          (by rw [inv_div]; exact (le_max_right _ _).trans (le_max_left _ _))
      have hr_le : β ^ k ≤ β ^ (m + 3) * r ^ n := by
        rw [hβk]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hβ1.le (by omega)) (pow_nonneg hr_pos.le n)
      calc C'⁻¹ * β ^ k ≤ (c₁ / ((b : ℝ) ^ (m + 1) * β ^ (m + 3))) * (β ^ (m + 3) * r ^ n) :=
            mul_le_mul hcinv hr_le (pow_nonneg hβ_pos.le k) (by positivity)
        _ = (c₁ * r ^ n) / (b : ℝ) ^ (m + 1) := by field_simp [hβ_pos.ne']
        _ ≤ (∑ i : Fin m, wordCountVec ω k i) / (b : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right ((hsum_bnd n).1.trans hshift.1) (by positivity)
        _ ≤ ((survivorWords ω k).card : ℝ) := (div_le_iff₀' (by positivity)).mpr hcard.2
    · have hbr : (b : ℝ) ^ rem ≤ (b : ℝ) ^ (m + 2) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) hrem_lt.le
      calc ((survivorWords ω k).card : ℝ) ≤ ∑ i : Fin m, wordCountVec ω k i := hcard.1
        _ ≤ (b : ℝ) ^ rem * ∑ i : Fin m, wordCountVec ω (2 + n * (m + 2)) i := hshift.2
        _ ≤ (b : ℝ) ^ (m + 2) * (c₂ * r ^ n) :=
            mul_le_mul hbr (hsum_bnd n).2 (sum_wordCountVec_pos hb2 hm1 ω _).le (by positivity)
        _ = (c₂ * (b : ℝ) ^ (m + 2)) * r ^ n := by ring
        _ ≤ C' * (β ^ (2 + rem) * r ^ n) := mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
              ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
                (one_le_pow₀ hβ1.le) (pow_nonneg hr_pos.le n)))
              (pow_nonneg hr_pos.le n) hC'_pos.le
        _ = C' * β ^ k := by rw [← hβk]

private lemma exists_bdd_pos_periodic_alternating_witness {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ (p q : ℕ → ℕ) (ω : ℕ → Fin m → Fin b),
      (∀ n : ℕ, 1 ≤ p n) ∧ (∀ n : ℕ, 1 ≤ q n) ∧
      BddAbove (Set.range p) ∧ BddAbove (Set.range q) ∧
      ω ∈ alternatingStretchSet b m p q ∧
      ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) < lowerDim (survivorSet b ω) ∧
      assouadDim (survivorSet b ω) < ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) := by
  have hm1 : 1 ≤ m := by omega
  let p : ℕ → ℕ := fun _ ↦ 1; let q : ℕ → ℕ := fun _ ↦ 1
  let ω : ℕ → Fin m → Fin b :=
    fun k i ↦ if i.1 = 0 ∧ 1 ≤ k ∧ k % (m + 2) = 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hsb : ∀ n : ℕ, stretchBound m p q n = n * (m + 2) := fun n ↦ by
    induction n with
    | zero => simp [stretchBound_zero]
    | succ n ih => rw [stretchBound_succ, ih]; dsimp [p, q]; ring
  have hpo_of_ne : ∀ k : ℕ, k % (m + 2) ≠ 2 → IsProgressivelyOverlappingAt ω k := fun k hk ↦ by
    rw [isProgressivelyOverlappingAt_iff]; intro j hj1 hj2 i hi
    simp only [ω, hk, and_false, ↓reduceIte, show j + i ≠ 0 by omega, false_and]
  have htd_of_eq : ∀ k : ℕ, 1 ≤ k → k % (m + 2) = 2 → IsTotallyDistinctAt ω k := fun k hk1 hkeq ↦ by
    rw [isTotallyDistinctAt_iff]; intro j hj1 hj2; refine ⟨0, by omega, ?_⟩
    simp only [ω, hk1, hkeq, true_and, ↓reduceIte, add_zero, show j ≠ 0 by omega, false_and]
    intro heq; have hv := congrArg Fin.val heq; norm_num at hv
  have hω : ω ∈ alternatingStretchSet b m p q := by
    rw [mem_alternatingStretchSet_iff]; intro n k; rw [hsb n]
    refine ⟨fun hk1 hk2 ↦ hpo_of_ne k ?_, fun hk1 hk2 ↦ htd_of_eq k (by omega) ?_⟩
    · have hk_eq : k = n * (m + 2) + 1 := by dsimp [p] at hk2; omega
      rw [hk_eq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
      omega
    · have hk_eq : k = n * (m + 2) + 2 := by dsimp [p, q] at hk1 hk2; omega
      rw [hk_eq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 < m + 2)]
  obtain ⟨hβ1, hr_lo, hr_hi, C', hC'_pos, hbounds⟩ :=
    periodic_alternating_wordCount_bounds hb hm ω hpo_of_ne htd_of_eq
  let r := Matrix.perronRoot ((poMatrix b m) ^ (m + 1) * tdMatrix b m)
  let β : ℝ := r ^ ((m + 2 : ℝ)⁻¹)
  have hr_pos : 0 < r := (pow_pos (tdRoot_pos hb hm) _).trans hr_lo
  have hsix := six_dimensions_survivorSet_of_bounds hb hm1 hβ1 hC'_pos hbounds
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlog_eq : Real.log β / Real.log b = Real.log r / (((m + 2 : ℕ) : ℝ) * Real.log b) := by
    dsimp [β]; rw [Real.log_rpow hr_pos]; push_cast; field_simp
  have hlog_lo : Real.log (tdRoot b m) / Real.log b < Real.log β / Real.log b := by
    rw [hlog_eq, div_lt_div_iff₀ hlogb (mul_pos (by positivity) hlogb)]
    have h1 := Real.log_lt_log (pow_pos (tdRoot_pos hb hm) _) hr_lo
    rw [Real.log_pow] at h1; push_cast at h1 ⊢; nlinarith [hlogb]
  have hlog_hi : Real.log β / Real.log b < Real.log (poRoot b m) / Real.log b := by
    rw [hlog_eq, div_lt_div_iff₀ (mul_pos (by positivity) hlogb) hlogb]
    have h1 := Real.log_lt_log hr_pos hr_hi
    rw [Real.log_pow] at h1; push_cast at h1 ⊢; nlinarith [hlogb]
  refine ⟨p, q, ω, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ⟨1, fun _ ⟨_, hy⟩ ↦ hy ▸ le_rfl⟩,
    ⟨1, fun _ ⟨_, hy⟩ ↦ hy ▸ le_rfl⟩, hω, ?_, ?_⟩
  · rw [hsix.1]
    exact (ENNReal.ofReal_lt_ofReal_iff ((div_log_tdRoot_pos hb hm).trans hlog_lo)).mpr hlog_lo
  · rw [hsix.2.2.2.2.2]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.log_pos (one_lt_poRoot hb hm)) hlogb)).mpr
      hlog_hi

/-- Sharpness witness for bounded `p`: for `3 ≤ b` and `2 ≤ m`, there exist bounded positive
sequences `p, q : ℕ → ℕ` and `ω ∈ alternatingStretchSet b m p q` such that
`assouadDim (survivorSet b ω) < ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)`. -/
theorem exists_bdd_pos_mem_alternatingStretchSet_assouadDim_lt {b m : ℕ} (hb : 3 ≤ b)
    (hm : 2 ≤ m) :
    ∃ (p q : ℕ → ℕ) (ω : ℕ → Fin m → Fin b),
      (∀ n : ℕ, 1 ≤ p n) ∧ (∀ n : ℕ, 1 ≤ q n) ∧
      BddAbove (Set.range p) ∧ BddAbove (Set.range q) ∧
      ω ∈ alternatingStretchSet b m p q ∧
      assouadDim (survivorSet b ω) < ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) := by
  obtain ⟨p, q, ω, hp, hq, hbp, hbq, hω, _, hA⟩ := exists_bdd_pos_periodic_alternating_witness hb hm
  exact ⟨p, q, ω, hp, hq, hbp, hbq, hω, hA⟩

/-- Sharpness witness for bounded `q`: for `3 ≤ b` and `2 ≤ m`, there exist bounded positive
sequences `p, q : ℕ → ℕ` and `ω ∈ alternatingStretchSet b m p q` such that
`ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) < lowerDim (survivorSet b ω)`. -/
theorem exists_bdd_pos_mem_alternatingStretchSet_lt_lowerDim {b m : ℕ} (hb : 3 ≤ b)
    (hm : 2 ≤ m) :
    ∃ (p q : ℕ → ℕ) (ω : ℕ → Fin m → Fin b),
      (∀ n : ℕ, 1 ≤ p n) ∧ (∀ n : ℕ, 1 ≤ q n) ∧
      BddAbove (Set.range p) ∧ BddAbove (Set.range q) ∧
      ω ∈ alternatingStretchSet b m p q ∧
      ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) < lowerDim (survivorSet b ω) := by
  obtain ⟨p, q, ω, hp, hq, hbp, hbq, hω, hL, _⟩ := exists_bdd_pos_periodic_alternating_witness hb hm
  exact ⟨p, q, ω, hp, hq, hbp, hbq, hω, hL⟩

end AlternatingExtremeDimensions

/-! ### 2. Intermediate value theorem & dimension separation -/

section IntermediateValueTheorem

/-- Intermediate value property for Hausdorff and packing dimensions (`3 ≤ b`, `2 ≤ m`):
for all `α, β` with `log (tdRoot b m) / log b ≤ α ≤ β ≤ log (poRoot b m) / log b`,
the level set of sequences `ω` with `dimH (survivorSet b ω) = ENNReal.ofReal α` and
`packingDim (survivorSet b ω) = ENNReal.ofReal β` has Hausdorff dimension at least `1 / m` in
`MovingHole.holeSeqMetricSpace`. -/
theorem dimH_levelSet_hausdorff_ge {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) {α β : ℝ}
    (hα : Real.log (tdRoot b m) / Real.log b ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ Real.log (poRoot b m) / Real.log b) :
    (1 : ℝ≥0∞) / m ≤
      @dimH (ℕ → Fin m → Fin b) (holeSeqMetricSpace (by omega) (by omega)).toEMetricSpace
        {ω : ℕ → Fin m → Fin b |
          dimH (survivorSet b ω) = ENNReal.ofReal α ∧
            packingDim (survivorSet b ω) = ENNReal.ofReal β} := by
  let a : ℝ := Real.log (tdRoot b m) / Real.log b; let c : ℝ := Real.log (poRoot b m) / Real.log b
  have hac : 0 < c - a := sub_pos.mpr (div_log_tdRoot_lt_div_log_poRoot hb hm)
  let s : ℝ := (c - β) / (c - a); let t : ℝ := (c - α) / (c - a)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hβ) hac.le
  have hst : s ≤ t := div_le_div_of_nonneg_right (by linarith) hac.le
  have ht1 : t ≤ 1 := (div_le_one hac).mpr (by linarith)
  obtain ⟨p, q, hp, hq, hs_lim, ht_lim, h0_lim⟩ := exists_pos_seq_block_ratio_limits hs0 hst ht1
  have hα_eq : t * a + (1 - t) * c = α := by dsimp [t]; field_simp [hac.ne']; ring
  have hβ_eq : s * a + (1 - s) * c = β := by dsimp [s]; field_simp [hac.ne']; ring
  refine (dimH_alternatingStretchSet_ge (by omega) hm p q).trans (@dimH_mono _
    (holeSeqMetricSpace (by omega) (by omega)).toEMetricSpace _ _ fun ω hω ↦ ?_)
  have hdim :=
    dimH_and_packingDim_of_mem_alternatingStretchSet hb hm hst hp hq hs_lim ht_lim h0_lim hω
  change _ ∧ _; rwa [hα_eq, hβ_eq] at hdim

/-- Dynamical survivor set corollary of `MovingHole.dimH_levelSet_hausdorff_ge`
(`3 ≤ b`, `2 ≤ m`). -/
theorem dimH_dyn_levelSet_hausdorff_ge {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) {α β : ℝ}
    (hα : Real.log (tdRoot b m) / Real.log b ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ Real.log (poRoot b m) / Real.log b) :
    (1 : ℝ≥0∞) / m ≤
      @dimH (ℕ → Fin m → Fin b) (holeSeqMetricSpace (by omega) (by omega)).toEMetricSpace
        {ω : ℕ → Fin m → Fin b |
          dimH (dynSurvivorSet b ω) = ENNReal.ofReal α ∧
            packingDim (dynSurvivorSet b ω) = ENNReal.ofReal β} := by
  refine (dimH_levelSet_hausdorff_ge hb hm hα hαβ hβ).trans (@dimH_mono _
    (holeSeqMetricSpace (by omega) (by omega)).toEMetricSpace _ _ fun ω hω ↦ ?_)
  simpa [Set.mem_ofPred_eq, dimH_dynSurvivorSet_eq (by omega) (by omega) ω,
    packingDim_dynSurvivorSet_eq (by omega) (by omega) ω] using hω

/-- For all `Real.log (tdRoot b m) / Real.log b ≤ α ≤ β ≤ Real.log (poRoot b m) / Real.log b`
(`3 ≤ b`, `2 ≤ m`), the set of sequences `ω` with `dimH (survivorSet b ω) = ENNReal.ofReal α`
and `packingDim (survivorSet b ω) = ENNReal.ofReal β` is uncountable. -/
theorem uncountable_levelSet {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) {α β : ℝ}
    (hα : Real.log (tdRoot b m) / Real.log b ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ Real.log (poRoot b m) / Real.log b) :
    ¬ ({ω : ℕ → Fin m → Fin b |
          dimH (survivorSet b ω) = ENNReal.ofReal α ∧
            packingDim (survivorSet b ω) = ENNReal.ofReal β}).Countable := by
  intro hcnt
  let _ : MetricSpace (ℕ → Fin m → Fin b) := holeSeqMetricSpace (by omega) (by omega)
  have hge := dimH_levelSet_hausdorff_ge hb hm hα hαβ hβ; rw [hcnt.dimH_zero] at hge
  exact (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.natCast_ne_top m⟩)
    (nonpos_iff_eq_zero.mp hge)

private lemma exists_alternating_strict_four_dim_class {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ p q : ℕ → ℕ, alternatingStretchSet b m p q ⊆ {ω : ℕ → Fin m → Fin b |
      lowerDim (survivorSet b ω) = ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) ∧
      assouadDim (survivorSet b ω) = ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) ∧
      lowerDim (survivorSet b ω) < dimH (survivorSet b ω) ∧
      dimH (survivorSet b ω) < packingDim (survivorSet b ω) ∧
      packingDim (survivorSet b ω) < assouadDim (survivorSet b ω)} := by
  obtain ⟨p, q, hp, hq, hp_top, hq_top, hs_lim, ht_lim, h0_lim⟩ :=
    exists_tendsto_atTop_seq_block_ratio_limits
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 2 / 3)
      (by norm_num : (2 / 3 : ℝ) ≤ 1)
  refine ⟨p, q, fun ω hω ↦ ?_⟩
  have h_unb : ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      limsup (fun n : ℕ ↦ (u n : ℝ≥0∞)) atTop = ⊤ :=
    fun u hu ↦ (limsup_natCast_eq_top_iff_forall_le u).mpr fun L ↦ (hu.eventually_ge_atTop L).exists
  have hL := lowerDim_of_mem_alternatingStretchSet_unbounded_td hb hm (h_unb q hq_top) hω
  have hA := assouadDim_of_mem_alternatingStretchSet_unbounded_po hb hm (h_unb p hp_top) hω
  have hHP := dimH_and_packingDim_of_mem_alternatingStretchSet hb hm
    (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3) hp hq hs_lim ht_lim h0_lim hω
  let a : ℝ := Real.log (tdRoot b m) / Real.log b; let c : ℝ := Real.log (poRoot b m) / Real.log b
  have ha_pos : 0 < a := div_log_tdRoot_pos hb hm
  have ha_lt_c : a < c := div_log_tdRoot_lt_div_log_poRoot hb hm
  refine ⟨hL, hA, ?_, ?_, ?_⟩
  · rw [hL, hHP.1]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  · rw [hHP.1, hHP.2]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  · rw [hHP.2, hA]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

/-- Strict four-dimension separation Hausdorff lower bound (`3 ≤ b`, `2 ≤ m`):
the set of hole sequences `ω` realizing `lowerDim < dimH < packingDim < assouadDim` for
`survivorSet b ω` has Hausdorff dimension at least `1 / m` in `MovingHole.holeSeqMetricSpace`. -/
theorem dimH_strictFourDimSet_hausdorff_ge {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    (1 : ℝ≥0∞) / m ≤
      @dimH (ℕ → Fin m → Fin b) (holeSeqMetricSpace (by omega) (by omega)).toEMetricSpace
        {ω : ℕ → Fin m → Fin b | lowerDim (survivorSet b ω) < dimH (survivorSet b ω) ∧
          dimH (survivorSet b ω) < packingDim (survivorSet b ω) ∧
          packingDim (survivorSet b ω) < assouadDim (survivorSet b ω)} := by
  obtain ⟨p, q, hsub⟩ := exists_alternating_strict_four_dim_class (b := b) (m := m) hb hm
  exact (dimH_alternatingStretchSet_ge (by omega) hm p q).trans (@dimH_mono _
    (holeSeqMetricSpace (by omega) (by omega)).toEMetricSpace _ _
      fun ω hω ↦ let h := hsub hω; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)

/-- Existence witness of simultaneous extremal local dimensions and strict four-dimension
separation `lowerDim = log η / log b < dimH < packingDim < assouadDim = log λ / log b`
for `3 ≤ b` and `2 ≤ m`. -/
theorem exists_strict_four_dimensions_survivorSet {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ ω : ℕ → Fin m → Fin b,
      lowerDim (survivorSet b ω) = ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) ∧
      assouadDim (survivorSet b ω) = ENNReal.ofReal (Real.log (poRoot b m) / Real.log b) ∧
      lowerDim (survivorSet b ω) < dimH (survivorSet b ω) ∧
      dimH (survivorSet b ω) < packingDim (survivorSet b ω) ∧
      packingDim (survivorSet b ω) < assouadDim (survivorSet b ω) := by
  obtain ⟨p, q, hsub⟩ := exists_alternating_strict_four_dim_class (b := b) (m := m) hb hm
  obtain ⟨ω, hω⟩ := exists_mem_alternatingStretchSet (b := b) (by omega) hm p q
  exact ⟨ω, hsub hω⟩

/-- Intermediate value theorem and strict four-dimension inequality theorem for moving-hole
survivor sets (`3 ≤ b`, `2 ≤ m`):
1. Every `ω` satisfies
   `ofReal (log η / log b) ≤ lowerDim ≤ dimH ≤ packingDim ≤ assouadDim ≤ ofReal (log λ / log b)`.
2. Every prescribed pair `log η / log b ≤ α ≤ β ≤ log λ / log b` is realized with `dimH = ofReal α`
   and `packingDim = ofReal β` on a set of Hausdorff dimension at least `1 / m` in
   `MovingHole.holeSeqMetricSpace`.
3. Strict separation `lowerDim < dimH < packingDim < assouadDim` occurs on a set of Hausdorff
   dimension at least `1 / m` in `MovingHole.holeSeqMetricSpace`. -/
theorem intermediate_value_survivorSet {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    (∀ ω : ℕ → Fin m → Fin b,
      ENNReal.ofReal (Real.log (tdRoot b m) / Real.log b) ≤ lowerDim (survivorSet b ω) ∧
        lowerDim (survivorSet b ω) ≤ dimH (survivorSet b ω) ∧
        dimH (survivorSet b ω) ≤ packingDim (survivorSet b ω) ∧
        packingDim (survivorSet b ω) ≤ assouadDim (survivorSet b ω) ∧
        assouadDim (survivorSet b ω) ≤ ENNReal.ofReal (Real.log (poRoot b m) / Real.log b)) ∧
    (∀ α β : ℝ, Real.log (tdRoot b m) / Real.log b ≤ α → α ≤ β →
        β ≤ Real.log (poRoot b m) / Real.log b →
      (1 : ℝ≥0∞) / m ≤
        @dimH (ℕ → Fin m → Fin b) (holeSeqMetricSpace (by omega) (by omega)).toEMetricSpace
          {ω : ℕ → Fin m → Fin b |
            dimH (survivorSet b ω) = ENNReal.ofReal α ∧
              packingDim (survivorSet b ω) = ENNReal.ofReal β}) ∧
    ((1 : ℝ≥0∞) / m ≤
      @dimH (ℕ → Fin m → Fin b) (holeSeqMetricSpace (by omega) (by omega)).toEMetricSpace
        {ω : ℕ → Fin m → Fin b | lowerDim (survivorSet b ω) < dimH (survivorSet b ω) ∧
          dimH (survivorSet b ω) < packingDim (survivorSet b ω) ∧
          packingDim (survivorSet b ω) < assouadDim (survivorSet b ω)}) :=
  ⟨fun ω ↦ survivorSet_dimension_bounds hb hm ω,
   fun _ _ hα hαβ hβ ↦ dimH_levelSet_hausdorff_ge hb hm hα hαβ hβ,
   dimH_strictFourDimSet_hausdorff_ge hb hm⟩

end IntermediateValueTheorem

end MovingHole
