module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhao Zhou, Stavros Tripakis, "Towards
   Language Model Guided TLA+ Proof Automation", arXiv:2512.09758,
   https://arxiv.org/abs/2512.09758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Tactic.Positivity

/-! # Retrieval-Augmented Proof Generation: Cosine Similarity and Top-`k` Selection

Formalizes Appendix A.2 (`appendix:rag_proof_gen`, `main.tex:884-978`, cosine similarity formula
at `main.tex:963`) of Yuhao Zhou and Stavros Tripakis, *Towards Language Model Guided TLA+ Proof
Automation* (`arXiv:2512.09758`).

Built directly on Mathlib's `InnerProductSpace ℝ E` (which encompasses `EuclideanSpace ℝ (Fin n)`)
and `InnerProductGeometry.angle`.

## Main definitions

- `cosineSimilarity`: normalized inner product `⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)` (`main.tex:963`).
- `topKByScore`: generic computable top-`k` selector sorting by descending score.
- `topKSimilar`: top-`k` reference-set retrieval maximizing cosine similarity (`main.tex:965`).

## Main results

- `cosineSimilarity_eq_cos_angle`: exact identity with `Real.cos (InnerProductGeometry.angle u v)`.
- `abs_cosineSimilarity_le_one`, `cosineSimilarity_comm`, `cosineSimilarity_self`,
  `cosineSimilarity_smul_left`, `cosineSimilarity_smul_right`, `cosineSimilarity_eq_one_iff`.
- `topKByScore_length`, `topKByScore_subset`, `topKByScore_pairwise`,
  `topKByScore_ge_unselected`, and their `topKSimilar_*` specializations.
-/

public section

namespace Papers.arxiv_2512_09758

open Real InnerProductSpace InnerProductGeometry

section CosineSimilarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cosine similarity `Sim(u, v) = ⟪u, v⟫ / (‖u‖ · ‖v‖)` between embedding vectors in a real
inner product space (Appendix A.2, `main.tex:963`). -/
noncomputable def cosineSimilarity (u v : E) : ℝ :=
  ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)

/-- Cosine similarity coincides with the cosine of Mathlib's `InnerProductGeometry.angle`. -/
theorem cosineSimilarity_eq_cos_angle (u v : E) :
    cosineSimilarity u v = Real.cos (angle u v) :=
  (cos_angle u v).symm

/-- Symmetry of cosine similarity. -/
theorem cosineSimilarity_comm (u v : E) :
    cosineSimilarity u v = cosineSimilarity v u := by
  rw [cosineSimilarity_eq_cos_angle, cosineSimilarity_eq_cos_angle, angle_comm]

/-- Cosine similarity lies in `[-1, 1]` by Cauchy–Schwarz (`|Sim(u, v)| ≤ 1`). -/
theorem abs_cosineSimilarity_le_one (u v : E) :
    |cosineSimilarity u v| ≤ 1 := by
  rw [cosineSimilarity_eq_cos_angle]
  exact Real.abs_cos_le_one _

/-- Lower bound `-1 ≤ Sim(u, v)`. -/
theorem neg_one_le_cosineSimilarity (u v : E) :
    -1 ≤ cosineSimilarity u v :=
  (abs_le.mp (abs_cosineSimilarity_le_one u v)).1

/-- Upper bound `Sim(u, v) ≤ 1`. -/
theorem cosineSimilarity_le_one (u v : E) :
    cosineSimilarity u v ≤ 1 :=
  (abs_le.mp (abs_cosineSimilarity_le_one u v)).2

/-- Cosine similarity with the zero vector on the left is `0` (guarding totalized division). -/
@[simp]
theorem cosineSimilarity_zero_left (v : E) : cosineSimilarity (0 : E) v = 0 := by
  simp [cosineSimilarity]

/-- Cosine similarity with the zero vector on the right is `0` (guarding totalized division). -/
@[simp]
theorem cosineSimilarity_zero_right (u : E) : cosineSimilarity u (0 : E) = 0 := by
  simp [cosineSimilarity]

/-- Every nonzero embedding has cosine similarity `1` with itself. -/
theorem cosineSimilarity_self {u : E} (hu : u ≠ 0) :
    cosineSimilarity u u = 1 := by
  rw [cosineSimilarity_eq_cos_angle, angle_self hu, Real.cos_zero]

/-- Every nonzero embedding has cosine similarity `-1` with its negation. -/
theorem cosineSimilarity_neg_self {u : E} (hu : u ≠ 0) :
    cosineSimilarity u (-u) = -1 := by
  rw [cosineSimilarity_eq_cos_angle, angle_self_neg_of_ne_zero hu, Real.cos_pi]

/-- Positive-scalar invariance of cosine similarity in its left argument. -/
theorem cosineSimilarity_smul_left (u v : E) {c : ℝ} (hc : 0 < c) :
    cosineSimilarity (c • u) v = cosineSimilarity u v := by
  rw [cosineSimilarity_eq_cos_angle, cosineSimilarity_eq_cos_angle,
    angle_smul_left_of_pos u v hc]

/-- Positive-scalar invariance of cosine similarity in its right argument. -/
theorem cosineSimilarity_smul_right (u v : E) {c : ℝ} (hc : 0 < c) :
    cosineSimilarity u (c • v) = cosineSimilarity u v := by
  rw [cosineSimilarity_eq_cos_angle, cosineSimilarity_eq_cos_angle,
    angle_smul_right_of_pos u v hc]

/-- For nonzero vectors `u, v`, `cosineSimilarity u v = 1` iff `v` is a positive scalar multiple
of `u`. -/
theorem cosineSimilarity_eq_one_iff {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    cosineSimilarity u v = 1 ↔ ∃ c : ℝ, 0 < c ∧ v = c • u := by
  rw [cosineSimilarity_eq_cos_angle]
  constructor
  · intro hcos
    have h0 : 0 ≤ angle u v := angle_nonneg u v
    have hpi : angle u v ≤ Real.pi := angle_le_pi u v
    have hang : angle u v = 0 := by
      have hinj := Real.injOn_cos
        (Set.mem_Icc.mpr ⟨h0, hpi⟩)
        (Set.mem_Icc.mpr ⟨le_refl 0, Real.pi_pos.le⟩)
        (by rw [hcos, Real.cos_zero])
      exact hinj
    exact (angle_eq_zero_iff.mp hang).2
  · rintro ⟨c, hc, rfl⟩
    rw [angle_smul_right_of_pos u u hc, angle_self hu, Real.cos_zero]

end CosineSimilarity

section TopKRetrieval

/-- Select the `k` entries of `db` with highest `score`, breaking ties stably via `List.mergeSort`
(formalizing top-`k` reference-set selection in Appendix A.2, `main.tex:965`). -/
def topKByScore {α β : Type*} [LinearOrder β] [DecidableLE β]
    (score : α → β) (db : List α) (k : ℕ) : List α :=
  (db.mergeSort (fun a b ↦ decide (score b ≤ score a))).take k

/-- Exact cardinality of the top-`k` retrieved list: `min k db.length`. -/
theorem topKByScore_length {α β : Type*} [LinearOrder β] [DecidableLE β]
    (score : α → β) (db : List α) (k : ℕ) :
    (topKByScore score db k).length = min k db.length := by
  simp [topKByScore, List.length_mergeSort]

/-- Every entry in `topKByScore score db k` belongs to the database `db`. -/
theorem topKByScore_subset {α β : Type*} [LinearOrder β] [DecidableLE β]
    (score : α → β) (db : List α) (k : ℕ) {x : α} (hx : x ∈ topKByScore score db k) :
    x ∈ db := by
  have hmem : x ∈ db.mergeSort (fun a b ↦ decide (score b ≤ score a)) :=
    List.mem_of_mem_take hx
  exact (List.mergeSort_perm db _).mem_iff.mp hmem

/-- Helper: descending score order is transitive. -/
private theorem desc_trans {α β : Type*} [LinearOrder β] [DecidableLE β] (score : α → β) :
    ∀ a b c : α,
      decide (score b ≤ score a) = true →
      decide (score c ≤ score b) = true →
      decide (score c ≤ score a) = true := by
  intro a b c hab hbc
  simp only [decide_eq_true_eq] at hab hbc ⊢
  exact le_trans hbc hab

/-- Helper: descending score order is total. -/
private theorem desc_total {α β : Type*} [LinearOrder β] [DecidableLE β] (score : α → β) :
    ∀ a b : α,
      (decide (score b ≤ score a) || decide (score a ≤ score b)) = true := by
  intro a b
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact le_total (score b) (score a)

/-- The sorted database is pairwise ordered by non-increasing score. -/
private theorem mergeSort_pairwise_desc {α β : Type*} [LinearOrder β] [DecidableLE β]
    (score : α → β) (db : List α) :
    (db.mergeSort (fun a b ↦ decide (score b ≤ score a))).Pairwise
      (fun a b ↦ score b ≤ score a) := by
  have hpw := List.pairwise_mergeSort (le := fun a b ↦ decide (score b ≤ score a))
    (desc_trans score) (desc_total score) db
  exact hpw.imp (fun {a b} h ↦ by simpa only [decide_eq_true_eq] using h)

/-- Elements of `topKByScore score db k` are ordered by non-increasing score. -/
theorem topKByScore_pairwise {α β : Type*} [LinearOrder β] [DecidableLE β]
    (score : α → β) (db : List α) (k : ℕ) :
    (topKByScore score db k).Pairwise (fun a b ↦ score b ≤ score a) :=
  (mergeSort_pairwise_desc score db).take

/-- Helper: in any pairwise `R`-ordered list, every element of `l.take k` stands in relation `R`
to every element of `l.drop k`. -/
private theorem pairwise_take_drop {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α) (k : ℕ), l.Pairwise R →
      ∀ x ∈ l.take k, ∀ y ∈ l.drop k, R x y
  | [], _, _, _, hx, _, _ => by simp at hx
  | _, 0, _, _, hx, _, _ => by simp at hx
  | a :: as, k + 1, hpw, x, hx, y, hy => by
    rw [List.pairwise_cons] at hpw
    simp only [List.take_succ_cons, List.drop_succ_cons, List.mem_cons] at hx hy
    rcases hx with rfl | hx'
    · exact hpw.1 y (List.mem_of_mem_drop hy)
    · exact pairwise_take_drop as k hpw.2 x hx' y hy

/-- Optimality of top-`k` selection: every retrieved element in `topKByScore score db k` has
score at least as large as every entry in the unretrieved tail `drop k`. -/
theorem topKByScore_ge_dropped {α β : Type*} [LinearOrder β] [DecidableLE β]
    (score : α → β) (db : List α) (k : ℕ)
    {x y : α}
    (hx : x ∈ topKByScore score db k)
    (hy : y ∈ (db.mergeSort (fun a b ↦ decide (score b ≤ score a))).drop k) :
    score y ≤ score x :=
  pairwise_take_drop _ k (mergeSort_pairwise_desc score db) x hx y hy

/-- Every database entry excluded from `topKByScore score db k` has score at most that of every
selected entry. -/
theorem topKByScore_ge_unselected {α β : Type*} [LinearOrder β] [DecidableLE β]
    (score : α → β) (db : List α) (k : ℕ)
    {x y : α}
    (hx : x ∈ topKByScore score db k)
    (hy_db : y ∈ db)
    (hy_not : y ∉ topKByScore score db k) :
    score y ≤ score x := by
  set sorted := db.mergeSort (fun a b ↦ decide (score b ≤ score a))
  have hy_sorted : y ∈ sorted := (List.mergeSort_perm db _).mem_iff.mpr hy_db
  rw [← List.take_append_drop k sorted, List.mem_append] at hy_sorted
  rcases hy_sorted with hy_take | hy_drop
  · exact absurd hy_take hy_not
  · exact topKByScore_ge_dropped score db k hx hy_drop

/-- Top-`k` reference proof retrieval by cosine similarity against a query embedding `q`
(Appendix A.2, `main.tex:953-966`). -/
noncomputable def topKSimilar {Entry E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (db : List Entry) (embed : Entry → E) (q : E) (k : ℕ) : List Entry := by
  classical
  exact topKByScore (fun e ↦ cosineSimilarity q (embed e)) db k

/-- Length of the cosine-similarity reference set equals `min k db.length`. -/
theorem topKSimilar_length {Entry E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (db : List Entry) (embed : Entry → E) (q : E) (k : ℕ) :
    (topKSimilar db embed q k).length = min k db.length := by
  classical
  simpa [topKSimilar] using topKByScore_length (fun e ↦ cosineSimilarity q (embed e)) db k

/-- Every retrieved proof entry belongs to the proof database `db`. -/
theorem topKSimilar_subset {Entry E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (db : List Entry) (embed : Entry → E) (q : E) (k : ℕ) {e : Entry}
    (he : e ∈ topKSimilar db embed q k) :
    e ∈ db := by
  classical
  exact topKByScore_subset (fun e ↦ cosineSimilarity q (embed e)) db k he

/-- Retrieved entries are ordered by non-increasing cosine similarity to the query embedding. -/
theorem topKSimilar_pairwise {Entry E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (db : List Entry) (embed : Entry → E) (q : E) (k : ℕ) :
    (topKSimilar db embed q k).Pairwise
      (fun a b ↦ cosineSimilarity q (embed b) ≤ cosineSimilarity q (embed a)) := by
  classical
  simpa [topKSimilar] using topKByScore_pairwise (fun e ↦ cosineSimilarity q (embed e)) db k

/-- Every retrieved reference proof has cosine similarity at least that of every unretrieved
entry in the proof database (Appendix A.2, `main.tex:965`). -/
theorem topKSimilar_ge_unselected {Entry E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (db : List Entry) (embed : Entry → E) (q : E) (k : ℕ)
    {x y : Entry}
    (hx : x ∈ topKSimilar db embed q k)
    (hy_db : y ∈ db)
    (hy_not : y ∉ topKSimilar db embed q k) :
    cosineSimilarity q (embed y) ≤ cosineSimilarity q (embed x) := by
  classical
  exact topKByScore_ge_unselected (fun e ↦ cosineSimilarity q (embed e)) db k hx hy_db hy_not

end TopKRetrieval

end Papers.arxiv_2512_09758

end
