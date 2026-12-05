module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyao Zhong, Jiabao Jin, Peng Cheng,
   Mingyu Yang, Haoyang Li, Zhitao Shen, Heng Tao Shen, Jingkuan Song, "EnhanceGraph: A
   Continuously Enhanced Graph-based Index for High-dimensional Approximate Nearest Neighbor
   Search", arXiv:2506.13144, https://arxiv.org/abs/2506.13144. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_13144.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local Optimum Location (Theorem 4.1)

Formalization of **Theorem 4.1** (`\label{theo:local_opt_locate}`, `main.tex:297-303`) of
`arXiv:2506.13144`, together with its boundary-tie analysis:

- `localOptimum_mem_of_isStrictKNNSet` (`main.tex:297-303`): exact proof by contradiction under
  the strict boundary inequality `dist x_r x_q < dist x_b x_q` used in `main.tex:303` (equivalently
  uniqueness of `NN_k(x_q)`, `localOptimum_mem_of_unique_isKNNSet`, or pairwise distinct distances
  from `x_q` on `D`, `localOptimum_mem_of_dist_injOn`).
- `dist_localOptimum_le_outside_isKNNSet` & `exists_isKNNSet_mem_of_recall_pos`: unconditional
  tie-tolerant results under Definition 1 (`≤`), showing that `x_l` lies in *some* accurate
  $k$-NNs set even when boundary ties occur.
- `exists_counterexample_theorem_4_1_with_ties`: concrete witness in `EuclideanSpace ℝ (Fin 2)`
  showing that without strict boundary separation, `x_l ∉ NN_k(x_q)` is possible at a distance tie.
- `theorem_4_1_euclidean_nonvacuity`: concrete non-degenerate witness in `EuclideanSpace ℝ (Fin 2)`
  jointly inhabiting all hypotheses of `localOptimum_mem_of_isStrictKNNSet`.
-/

public section

namespace Papers.arxiv_2506_13144

section Theorem41

variable {X : Type*} [PseudoMetricSpace X]

/-- **Theorem 4.1 (`\label{theo:local_opt_locate}`, `main.tex:297-303`)**: if `NN_k` is the
boundary-strict accurate $k$-NNs set of `x_q` in `D` (matching the strict inequality
`dis(x_l', x_q) < dis(x, x_q)` invoked in the proof at `main.tex:303`), `ANN_k ⊆ D`, `x_l` is a
local optimum of `ANN_k`, and `Recall@k > 0` (with `k > 0`), then `x_l ∈ NN_k`. -/
theorem localOptimum_mem_of_isStrictKNNSet [DecidableEq X] {D NN_k ANN_k : Finset X}
    {x_q x_l : X} {k : ℕ}
    (hNN : IsStrictKNNSet D x_q k NN_k)
    (hANN_sub : ANN_k ⊆ D)
    (hloc : IsLocalOptimum ANN_k x_q x_l)
    (hk : 0 < k)
    (hrec : 0 < recallAtK NN_k ANN_k k) :
    x_l ∈ NN_k := by
  by_contra hnot
  obtain ⟨x_l', hx'⟩ := (recallAtK_pos_iff hk).mp hrec
  rw [Finset.mem_inter] at hx'
  have hlt : dist x_l' x_q < dist x_l x_q :=
    hNN.dist_lt hx'.2 (hANN_sub hloc.mem) hnot
  have hle : dist x_l x_q ≤ dist x_l' x_q := hloc.dist_le hx'.1
  linarith

/-- **Theorem 4.1 (uniqueness form)**: if `NN_k` is the unique accurate $k$-NNs set of `x_q` in
`D`, `ANN_k ⊆ D`, `x_l` is a local optimum of `ANN_k`, and `Recall@k > 0`, then `x_l ∈ NN_k`. -/
theorem localOptimum_mem_of_unique_isKNNSet [DecidableEq X] {D NN_k ANN_k : Finset X}
    {x_q x_l : X} {k : ℕ}
    (hNN : IsKNNSet D x_q k NN_k)
    (huniq : ∀ S', IsKNNSet D x_q k S' → S' = NN_k)
    (hANN_sub : ANN_k ⊆ D)
    (hloc : IsLocalOptimum ANN_k x_q x_l)
    (hk : 0 < k)
    (hrec : 0 < recallAtK NN_k ANN_k k) :
    x_l ∈ NN_k :=
  localOptimum_mem_of_isStrictKNNSet
    (isStrictKNNSet_iff_unique.mpr ⟨hNN, huniq⟩) hANN_sub hloc hk hrec

/-- **Theorem 4.1 (distinct-distances form)**: if `dist · x_q` takes pairwise distinct values on
`D`, then `Recall@k > 0` guarantees `x_l ∈ NN_k`. -/
theorem localOptimum_mem_of_dist_injOn [DecidableEq X] {D NN_k ANN_k : Finset X}
    {x_q x_l : X} {k : ℕ}
    (hNN : IsKNNSet D x_q k NN_k)
    (hinj : Set.InjOn (fun x ↦ dist x x_q) (D : Set X))
    (hANN_sub : ANN_k ⊆ D)
    (hloc : IsLocalOptimum ANN_k x_q x_l)
    (hk : 0 < k)
    (hrec : 0 < recallAtK NN_k ANN_k k) :
    x_l ∈ NN_k :=
  localOptimum_mem_of_isStrictKNNSet
    (isStrictKNNSet_of_dist_injOn hNN hinj) hANN_sub hloc hk hrec

/-- **Unconditional tie-tolerant distance bound for Theorem 4.1**: under Definition 1 (`≤`) alone,
`Recall@k > 0` implies that the local optimum `x_l` is at least as close to `x_q` as every point
outside `NN_k`, and if `x_l ∉ NN_k` then `x_l` ties in distance with every `x_l' ∈ ANN_k ∩ NN_k`. -/
theorem dist_localOptimum_le_outside_isKNNSet [DecidableEq X] {D NN_k ANN_k : Finset X}
    {x_q x_l : X} {k : ℕ}
    (hNN : IsKNNSet D x_q k NN_k)
    (hANN_sub : ANN_k ⊆ D)
    (hloc : IsLocalOptimum ANN_k x_q x_l)
    (hk : 0 < k)
    (hrec : 0 < recallAtK NN_k ANN_k k) :
    (∀ x_b ∈ D, x_b ∉ NN_k → dist x_l x_q ≤ dist x_b x_q) ∧
      (x_l ∉ NN_k → ∀ x_l' ∈ ANN_k ∩ NN_k, dist x_l x_q = dist x_l' x_q) := by
  obtain ⟨x₀, hx₀⟩ := (recallAtK_pos_iff hk).mp hrec
  rw [Finset.mem_inter] at hx₀
  refine ⟨fun x_b hb hnot ↦ ?_, fun hnot x_l' hx' ↦ ?_⟩
  · exact le_trans (hloc.dist_le hx₀.1) (hNN.dist_le hx₀.2 hb hnot)
  · rw [Finset.mem_inter] at hx'
    exact le_antisymm (hloc.dist_le hx'.1) (hNN.dist_le hx'.2 (hANN_sub hloc.mem) hnot)

/-- **Unconditional tie-tolerant repair of Theorem 4.1**: under Definition 1 (`≤`) alone without
assuming strict boundary separation, `Recall@k > 0` guarantees that `x_l` belongs to *some*
accurate $k$-NNs set `NN_k'` of `x_q` in `D`. -/
theorem exists_isKNNSet_mem_of_recall_pos [DecidableEq X] {D NN_k ANN_k : Finset X}
    {x_q x_l : X} {k : ℕ}
    (hNN : IsKNNSet D x_q k NN_k)
    (hANN_sub : ANN_k ⊆ D)
    (hloc : IsLocalOptimum ANN_k x_q x_l)
    (hk : 0 < k)
    (hrec : 0 < recallAtK NN_k ANN_k k) :
    ∃ NN_k' : Finset X, IsKNNSet D x_q k NN_k' ∧ x_l ∈ NN_k' := by
  by_cases hmem : x_l ∈ NN_k
  · exact ⟨NN_k, hNN, hmem⟩
  · obtain ⟨x_l', hx'⟩ := (recallAtK_pos_iff hk).mp hrec
    have heq : dist x_l x_q = dist x_l' x_q :=
      (dist_localOptimum_le_outside_isKNNSet hNN hANN_sub hloc hk hrec).2 hmem x_l' hx'
    rw [Finset.mem_inter] at hx'
    let NN_k' : Finset X := insert x_l (NN_k.erase x_l')
    have hxl_not_erase : x_l ∉ NN_k.erase x_l' := fun h ↦ hmem (Finset.mem_of_mem_erase h)
    refine ⟨NN_k', isKNNSet_iff.mpr ⟨?_, ?_, ?_⟩, Finset.mem_insert_self x_l _⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hANN_sub hloc.mem
      · exact hNN.subset (Finset.mem_of_mem_erase hz')
    · rw [Finset.card_insert_of_notMem hxl_not_erase, Finset.card_erase_of_mem hx'.2,
        Nat.sub_add_cancel]
      · exact hNN.card_eq
      · exact Finset.card_pos.mpr ⟨x_l', hx'.2⟩
    · intro y hy z hz hzn
      have hz_cases : z = x_l' ∨ z ∉ NN_k := by
        by_cases hzx : z = x_l'
        · exact Or.inl hzx
        · exact Or.inr fun hzNN ↦
            hzn (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzNN⟩))
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · rcases hz_cases with rfl | hzNN
        · exact le_of_eq heq
        · exact heq.symm ▸ hNN.dist_le hx'.2 hz hzNN
      · have hyNN : y ∈ NN_k := Finset.mem_of_mem_erase hy'
        rcases hz_cases with rfl | hzNN
        · exact heq ▸ hNN.dist_le hyNN (hANN_sub hloc.mem) hmem
        · exact hNN.dist_le hyNN hz hzNN

/-- Even when boundary ties exist, if `x_l` is strictly closer to `x_q` than some element of
`ANN_k ∩ NN_k`, then `x_l ∈ NN_k`. -/
theorem localOptimum_mem_of_lt_inter {D NN_k ANN_k : Finset X} {x_q x_l x_l' : X} {k : ℕ}
    (hNN : IsKNNSet D x_q k NN_k)
    (hANN_sub : ANN_k ⊆ D)
    (hxl : x_l ∈ ANN_k)
    (hx' : x_l' ∈ NN_k)
    (hlt : dist x_l x_q < dist x_l' x_q) :
    x_l ∈ NN_k := by
  by_contra hnot
  have hle := hNN.dist_le hx' (hANN_sub hxl) hnot
  linarith

end Theorem41

section EuclideanWitnesses

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def pt2 (a b : ℝ) : Vec2 :=
  WithLp.toLp 2 ![a, b]

private theorem dist_pt2_zero (a b : ℝ) : dist (pt2 a b) (pt2 0 0) = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp only [pt2, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sub_zero, sq_abs]

private theorem pt2_ne_of_fst_ne {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂) : pt2 a₁ b₁ ≠ pt2 a₂ b₂ := by
  intro heq
  have h0 : (pt2 a₁ b₁).ofLp 0 = (pt2 a₂ b₂).ofLp 0 :=
    congrFun (congrArg WithLp.ofLp heq) 0
  exact h h0

private theorem pt2_ne_of_snd_ne {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≠ b₂) : pt2 a₁ b₁ ≠ pt2 a₂ b₂ := by
  intro heq
  have h1 : (pt2 a₁ b₁).ofLp 1 = (pt2 a₂ b₂).ofLp 1 :=
    congrFun (congrArg WithLp.ofLp heq) 1
  exact h h1

/-- **Joint non-vacuity witness for Theorem 4.1 (`localOptimum_mem_of_isStrictKNNSet`)**: on a
non-degenerate 4-point dataset in `EuclideanSpace ℝ (Fin 2)`, all hypotheses hold simultaneously
with `k = 2`, `Recall@2 = 1 / 2 > 0`, and `x_l ∈ NN_2`. -/
theorem theorem_4_1_euclidean_nonvacuity :
    ∃ (D NN_k ANN_k : Finset (EuclideanSpace ℝ (Fin 2)))
      (x_q x_l : EuclideanSpace ℝ (Fin 2)),
      D.card = 4 ∧
      IsStrictKNNSet D x_q 2 NN_k ∧
      ANN_k ⊆ D ∧
      ANN_k.card = 2 ∧
      IsLocalOptimum ANN_k x_q x_l ∧
      0 < recallAtK NN_k ANN_k 2 ∧
      x_l ∈ NN_k := by
  let p₀ : Vec2 := pt2 0 0
  let p₁ : Vec2 := pt2 1 0
  let p₂ : Vec2 := pt2 0 2
  let p₃ : Vec2 := pt2 3 0
  have h01 : p₀ ≠ p₁ := pt2_ne_of_fst_ne (by norm_num)
  have h02 : p₀ ≠ p₂ := pt2_ne_of_snd_ne (by norm_num)
  have h03 : p₀ ≠ p₃ := pt2_ne_of_fst_ne (by norm_num)
  have h12 : p₁ ≠ p₂ := pt2_ne_of_fst_ne (by norm_num)
  have h13 : p₁ ≠ p₃ := pt2_ne_of_fst_ne (by norm_num)
  have h23 : p₂ ≠ p₃ := pt2_ne_of_fst_ne (by norm_num)
  have hd1 : dist p₁ p₀ = 1 := by rw [dist_pt2_zero]; norm_num
  have hd2 : dist p₂ p₀ = 2 := by
    rw [dist_pt2_zero]
    have : (0 : ℝ) ^ 2 + 2 ^ 2 = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hd3 : dist p₃ p₀ = 3 := by
    rw [dist_pt2_zero]
    have : (3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  let D : Finset Vec2 := {p₀, p₁, p₂, p₃}
  let NN_k : Finset Vec2 := {p₀, p₁}
  let ANN_k : Finset Vec2 := {p₁, p₃}
  have hD_card : D.card = 4 := by
    simp [D, h01, h02, h03, h12, h13, h23]
  have hNN_strict : IsStrictKNNSet D p₀ 2 NN_k := by
    refine isStrictKNNSet_iff.mpr ⟨?_, by simp [NN_k, h01], ?_⟩
    · intro x hx; simp only [NN_k, D, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · intro x_r hr x_b hb hnot
      simp only [NN_k, Finset.mem_insert, Finset.mem_singleton] at hr hnot
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        simp_all
  have hANN_sub : ANN_k ⊆ D := by
    intro x hx; simp only [ANN_k, D, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hANN_card : ANN_k.card = 2 := by simp [ANN_k, h13]
  have hloc : IsLocalOptimum ANN_k p₀ p₁ := by
    refine isLocalOptimum_iff.mpr ⟨by simp [ANN_k], fun x hx ↦ ?_⟩
    simp only [ANN_k, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> linarith [hd1, hd3]
  have hrec : 0 < recallAtK NN_k ANN_k 2 := by
    rw [recallAtK_pos_iff (by norm_num)]
    exact ⟨p₁, Finset.mem_inter.mpr ⟨by simp [ANN_k], by simp [NN_k]⟩⟩
  refine ⟨D, NN_k, ANN_k, p₀, p₁, hD_card, hNN_strict, hANN_sub, hANN_card, hloc, hrec,
    localOptimum_mem_of_isStrictKNNSet hNN_strict hANN_sub hloc (by norm_num) hrec⟩

/-- **Sharpness counterexample for Theorem 4.1 (`main.tex:297-303`) without strict boundary
separation**: on the 4-point dataset `{(0,0), (1,0), (-1,0), (2,0)} ⊂ ℝ²` with query `(0,0)` and
`k = 2`, the accurate 2-NN set `NN_2 = {(0,0), (1,0)}` satisfies Definition 1 (`≤`), the
approximate set `ANN_2 = {(1,0), (-1,0)} ⊆ D` has `Recall@2 = 1 / 2 > 0`, and `x_l = (-1,0)` is
a local optimum of `ANN_2` (Definition 3), yet `x_l ∉ NN_2`. -/
theorem exists_counterexample_theorem_4_1_with_ties :
    ∃ (D NN_k ANN_k : Finset (EuclideanSpace ℝ (Fin 2)))
      (x_q x_l : EuclideanSpace ℝ (Fin 2)),
      D.card = 4 ∧
      IsKNNSet D x_q 2 NN_k ∧
      ANN_k ⊆ D ∧
      ANN_k.card = 2 ∧
      IsLocalOptimum ANN_k x_q x_l ∧
      0 < recallAtK NN_k ANN_k 2 ∧
      x_l ∉ NN_k := by
  let p₀ : Vec2 := pt2 0 0
  let p₁ : Vec2 := pt2 1 0
  let p₂ : Vec2 := pt2 (-1) 0
  let p₃ : Vec2 := pt2 2 0
  have h01 : p₀ ≠ p₁ := pt2_ne_of_fst_ne (by norm_num)
  have h02 : p₀ ≠ p₂ := pt2_ne_of_fst_ne (by norm_num)
  have h03 : p₀ ≠ p₃ := pt2_ne_of_fst_ne (by norm_num)
  have h12 : p₁ ≠ p₂ := pt2_ne_of_fst_ne (by norm_num)
  have h13 : p₁ ≠ p₃ := pt2_ne_of_fst_ne (by norm_num)
  have h23 : p₂ ≠ p₃ := pt2_ne_of_fst_ne (by norm_num)
  have hd1 : dist p₁ p₀ = 1 := by rw [dist_pt2_zero]; norm_num
  have hd2 : dist p₂ p₀ = 1 := by rw [dist_pt2_zero]; norm_num
  have hd3 : dist p₃ p₀ = 2 := by
    rw [dist_pt2_zero]
    have : (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  let D : Finset Vec2 := {p₀, p₁, p₂, p₃}
  let NN_k : Finset Vec2 := {p₀, p₁}
  let ANN_k : Finset Vec2 := {p₁, p₂}
  refine ⟨D, NN_k, ANN_k, p₀, p₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [D, h01, h02, h03, h12, h13, h23]
  · refine isKNNSet_iff.mpr ⟨?_, by simp [NN_k, h01], ?_⟩
    · intro x hx; simp only [NN_k, D, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · intro x_r hr x_b hb hnot
      simp only [NN_k, Finset.mem_insert, Finset.mem_singleton] at hr hnot
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        simp_all
  · intro x hx; simp only [ANN_k, D, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  · simp [ANN_k, h12]
  · refine isLocalOptimum_iff.mpr ⟨by simp [ANN_k], fun x hx ↦ ?_⟩
    simp only [ANN_k, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> linarith [hd1, hd2]
  · rw [recallAtK_pos_iff (by norm_num)]
    exact ⟨p₁, Finset.mem_inter.mpr ⟨by simp [ANN_k], by simp [NN_k]⟩⟩
  · simp [NN_k, h02.symm, h12.symm]

end EuclideanWitnesses

end Papers.arxiv_2506_13144
