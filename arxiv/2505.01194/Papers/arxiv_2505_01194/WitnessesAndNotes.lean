module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "A Combinatorial Proof of Universal Optimality for Computing a Planar Convex
   Hull", arXiv:2505.01194, https://arxiv.org/abs/2505.01194. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01194.UniversalOptimality

/-!
# Non-Degenerate Witnesses and Source-Note Disproofs (`arXiv:2505.01194`)

Concrete non-degenerate joint-hypothesis witnesses confirming non-vacuity of the formalized
definitions and theorems, together with public disproof theorems (under standard Lean axioms)
witnessing the two repairable quantitative discrepancies noted in `README.md`
(`## Formalization Notes`):

1. `Papers.arxiv_2505_01194.not_downdraft_split_literal`: concrete 11-point general-position
   balanced quadrangle tree disproving the literal $|S|^{|S^*|}$ factor in Lemma
   `lem:downdraft_split` (`main.tex:575-581`), where $|OD(S)| = 12 \cdot |OD(S_1)| \cdot |OD(S_2)|
   > 11^1 \cdot |OD(S_1)| \cdot |OD(S_2)|$ (repaired to $(2|S|)^{|S^*|}$ in
   `card_orderedDowndraft_split`).
2. `Papers.arxiv_2505_01194.not_mcqueen_recursion_same_constant`: concrete 3-point
   general-position balanced quadrangle tree disproving the literal same-constant $c$ bound in
   Lemma `lem:mcqueen_recursion` (`main.tex:606-611`), for both $\log_2$ and $\ln$ (repaired to
   $3c$ in `mcqueen_recursion_bound`).

## Main definitions

* `Papers.arxiv_2505_01194.witnessSet4`: non-degenerate 4-point planar configuration in general
  position (triangle plus one strictly interior point).

## Main results

* `Papers.arxiv_2505_01194.nondegenerate_witness_4`: joint non-vacuity witness on `witnessSet4`
  simultaneously establishing general position, nontrivial hull and interior points, positive
  `vMax`, balanced quadrangle trees, and positive `universalRuntime kmsAlgorithm`.
* `Papers.arxiv_2505_01194.not_downdraft_split_literal`: disproof of the literal `|S|^{|S*|}`
  bound in Lemma `lem:downdraft_split` (`main.tex:575-581`).
* `Papers.arxiv_2505_01194.not_mcqueen_recursion_same_constant`: disproof of the literal
  same-constant `c` bound in Lemma `lem:mcqueen_recursion` (`main.tex:606-611`).
-/

public section

namespace Papers.arxiv_2505_01194

/-! ### Reusable Supporting-Hyperplane and Integer-Point Helpers -/

private noncomputable def mkIntPoint (p : ℤ × ℤ) : Point2D :=
  mkPoint (p.1 : ℝ) (p.2 : ℝ)

private def orientInt (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma mkIntPoint_zero (p : ℤ × ℤ) : mkIntPoint p 0 = (p.1 : ℝ) := by
  simp [mkIntPoint, mkPoint_zero]

private lemma mkIntPoint_one (p : ℤ × ℤ) : mkIntPoint p 1 = (p.2 : ℝ) := by
  simp [mkIntPoint, mkPoint_one]

private lemma mkIntPoint_injective : Function.Injective mkIntPoint := by
  intro p q h
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := by
    have := (point2D_ext_iff.mp h).1
    simpa [mkIntPoint_zero] using this
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := by
    have := (point2D_ext_iff.mp h).2
    simpa [mkIntPoint_one] using this
  exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)

private lemma orient_mkIntPoint (a b c : ℤ × ℤ) :
    orient (mkIntPoint a) (mkIntPoint b) (mkIntPoint c) = (orientInt a b c : ℝ) := by
  simp only [orient_eq_det, orientInt, mkIntPoint_zero, mkIntPoint_one]
  push_cast
  ring

private lemma lexLe_mkIntPoint_iff (a b : ℤ × ℤ) :
    lexLe (mkIntPoint a) (mkIntPoint b) ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := by
  simp only [lexLe_iff_coords, mkIntPoint_zero, mkIntPoint_one, Int.cast_lt, Int.cast_inj,
    Int.cast_le]

private lemma lexLt_mkIntPoint_iff (a b : ℤ × ℤ) :
    lexLt (mkIntPoint a) (mkIntPoint b) ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  simp only [lexLt_iff_coords, mkIntPoint_zero, mkIntPoint_one, Int.cast_lt, Int.cast_inj]

private lemma inGeneralPosition_image_mkIntPoint {m : ℕ} (pts : Fin m → ℤ × ℤ)
    (hor_nz : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
      orientInt (pts i) (pts j) (pts k) ≠ 0) :
    InGeneralPosition (Finset.univ.image (fun i : Fin m ↦ mkIntPoint (pts i))) := by
  rw [inGeneralPosition_iff_orient]
  intro a ha b hb c hc hab hac hbc
  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
  rw [orient_mkIntPoint]
  exact_mod_cast hor_nz i j k (fun h ↦ hab (h ▸ rfl)) (fun h ↦ hac (h ▸ rfl))
    (fun h ↦ hbc (h ▸ rfl))

/-- Any point `p ∈ P` maximizing a nonzero linear functional `x ↦ a * x 0 + b * x 1` over `P` lies
on the convex-hull frontier (`p ∈ hullVertices P`). -/
private lemma mem_hullVertices_of_support {P : Finset Point2D} {p : Point2D}
    (a b : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) (hpP : p ∈ P)
    (hmax : ∀ q ∈ P, a * q 0 + b * q 1 ≤ a * p 0 + b * p 1) :
    p ∈ hullVertices P := by
  refine mem_hullVertices_iff.mpr ⟨hpP, subset_closure (subset_convexHull ℝ _ hpP), ?_⟩
  intro hint
  let S_half : Set Point2D := {x | a * x 0 + b * x 1 ≤ a * p 0 + b * p 1}
  have hconv : Convex ℝ S_half := by
    intro x hx y hy s t hs ht hst
    change a * (s • x + t • y) 0 + b * (s • x + t • y) 1 ≤ a * p 0 + b * p 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : s * (a * x 0 + b * x 1) ≤ s * (a * p 0 + b * p 1) :=
      mul_le_mul_of_nonneg_left hx hs
    have h2 : t * (a * y 0 + b * y 1) ≤ t * (a * p 0 + b * p 1) :=
      mul_le_mul_of_nonneg_left hy ht
    have hlhs : a * (s * x 0 + t * y 0) + b * (s * x 1 + t * y 1) =
        s * (a * x 0 + b * x 1) + t * (a * y 0 + b * y 1) := by ring
    have hrhs : s * (a * p 0 + b * p 1) + t * (a * p 0 + b * p 1) = a * p 0 + b * p 1 := by
      linear_combination hst * (a * p 0 + b * p 1)
    linarith
  have hsub : convexHullRegion P ⊆ S_half :=
    convexHull_min (fun q hq ↦ hmax q (Finset.mem_coe.mp hq)) hconv
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨r, hr_pos, hball⟩
  let d : Point2D := mkPoint a b
  have hd_pos : 0 < ‖d‖ := by
    rw [norm_pos_iff]
    intro hd0
    rcases hne with ha | hb
    · have : d 0 = 0 := by rw [hd0]; rfl
      simp only [d, mkPoint_zero] at this; exact ha this
    · have : d 1 = 0 := by rw [hd0]; rfl
      simp only [d, mkPoint_one] at this; exact hb this
  let t : ℝ := r / (2 * ‖d‖)
  have ht_pos : 0 < t := div_pos hr_pos (by linarith)
  let z : Point2D := p + t • d
  have hz_ball : z ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub_eq : z - p = t • d := by simp [z]
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have : t * ‖d‖ = r / 2 := by
      dsimp only [t]
      field_simp [hd_pos.ne']
    linarith
  have hz_le : a * z 0 + b * z 1 ≤ a * p 0 + b * p 1 := hsub (hball hz_ball)
  have hz_val : a * z 0 + b * z 1 = a * p 0 + b * p 1 + t * (a ^ 2 + b ^ 2) := by
    simp only [z, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPoint_zero, mkPoint_one]
    ring
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by
    rcases hne with ha | hb
    · have := sq_pos_of_ne_zero ha; nlinarith [sq_nonneg b]
    · have := sq_pos_of_ne_zero hb; nlinarith [sq_nonneg a]
  have hprod_pos : 0 < t * (a ^ 2 + b ^ 2) := mul_pos ht_pos hab_pos
  linarith

/-! ### Non-Degenerate Joint-Hypothesis Witness -/

private def witness4Pts : Fin 4 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (6, 0)
  | ⟨2, _⟩ => (2, 6)
  | ⟨3, _⟩ => (2, 2)

/-- Non-degenerate 4-point planar set `{(0,0), (6,0), (2,6), (2,2)}` in general position: a
triangle with one strictly interior point. -/
noncomputable def witnessSet4 : Finset Point2D :=
  Finset.univ.image (fun i : Fin 4 ↦ mkIntPoint (witness4Pts i))

/-- Joint non-vacuity witness on `witnessSet4`: general position, cardinality 4, 3 hull vertices,
1 strictly interior point with a valid triangle witness, positive `vMax`, balanced quadrangle
trees, and positive `universalRuntime kmsAlgorithm`. -/
theorem nondegenerate_witness_4 :
    witnessSet4.card = 4 ∧
    InGeneralPosition witnessSet4 ∧
    (hullVertices witnessSet4).card = 3 ∧
    IsTriangleWitness witnessSet4 (mkPoint 2 2)
      (mkPoint 0 0) (mkPoint 6 0) (mkPoint 2 6) ∧
    0 < vMax witnessSet4 ∧
    0 < universalRuntime kmsAlgorithm witnessSet4 := by
  have hinj_pts : Function.Injective witness4Pts := by decide
  have hinj : Function.Injective (fun i : Fin 4 ↦ mkIntPoint (witness4Pts i)) :=
    mkIntPoint_injective.comp hinj_pts
  have hcard : witnessSet4.card = 4 := by
    rw [witnessSet4, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hor_nz : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      orientInt (witness4Pts i) (witness4Pts j) (witness4Pts k) ≠ 0 := by decide
  have hgen : InGeneralPosition witnessSet4 :=
    inGeneralPosition_image_mkIntPoint witness4Pts hor_nz
  have hmem0 : mkIntPoint (0, 0) ∈ witnessSet4 :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hmem1 : mkIntPoint (6, 0) ∈ witnessSet4 :=
    Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hmem2 : mkIntPoint (2, 6) ∈ witnessSet4 :=
    Finset.mem_image.mpr ⟨⟨2, by omega⟩, Finset.mem_univ _, rfl⟩
  have hmem3 : mkIntPoint (2, 2) ∈ witnessSet4 :=
    Finset.mem_image.mpr ⟨⟨3, by omega⟩, Finset.mem_univ _, rfl⟩
  have htri : IsTriangleWitness witnessSet4 (mkIntPoint (2, 2))
      (mkIntPoint (0, 0)) (mkIntPoint (6, 0)) (mkIntPoint (2, 6)) := by
    refine isTriangleWitness_iff.mpr ⟨hmem0, hmem1, hmem2, ?_⟩
    rw [mem_interior_triangle_iff_orient]
    left
    refine ⟨?_, ?_, ?_⟩ <;> rw [orient_mkIntPoint] <;> norm_num [orientInt]
  have hh0 : mkIntPoint (0, 0) ∈ hullVertices witnessSet4 := by
    refine mem_hullVertices_of_support (-1) 0 (Or.inl (by norm_num)) hmem0 fun q hq ↦ ?_
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    fin_cases i <;> simp [witness4Pts, mkIntPoint_zero, mkIntPoint_one]
  have hh1 : mkIntPoint (6, 0) ∈ hullVertices witnessSet4 := by
    refine mem_hullVertices_of_support 1 0 (Or.inl (by norm_num)) hmem1 fun q hq ↦ ?_
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    fin_cases i <;> simp [witness4Pts, mkIntPoint_zero, mkIntPoint_one] <;> norm_num
  have hh2 : mkIntPoint (2, 6) ∈ hullVertices witnessSet4 := by
    refine mem_hullVertices_of_support 0 1 (Or.inr (by norm_num)) hmem2 fun q hq ↦ ?_
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    fin_cases i <;> simp [witness4Pts, mkIntPoint_zero, mkIntPoint_one]; norm_num
  have hnot3 : mkIntPoint (2, 2) ∉ hullVertices witnessSet4 := by
    intro h3
    rcases isTriangleWitness_iff.mp htri with ⟨ha, hb, hc, hint⟩
    have hsub : ({mkIntPoint (0, 0), mkIntPoint (6, 0), mkIntPoint (2, 6)} : Set Point2D) ⊆
        (witnessSet4 : Set Point2D) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    exact (mem_hullVertices_iff.mp h3).2.2 (interior_mono (convexHull_mono hsub) hint)
  have hhull_eq : hullVertices witnessSet4 =
      {mkIntPoint (0, 0), mkIntPoint (6, 0), mkIntPoint (2, 6)} := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      rcases Finset.mem_image.mp (hullVertices_subset _ hp) with ⟨i, _, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hp hnot3
    · rintro (rfl | rfl | rfl) <;> assumption
  have hhcard : (hullVertices witnessSet4).card = 3 := by
    rw [hhull_eq]
    have h01 : mkIntPoint (0, 0) ≠ mkIntPoint (6, 0) := fun h ↦ by
      have := mkIntPoint_injective h; norm_num at this
    have h02 : mkIntPoint (0, 0) ≠ mkIntPoint (2, 6) := fun h ↦ by
      have := mkIntPoint_injective h; norm_num at this
    have h12 : mkIntPoint (6, 0) ≠ mkIntPoint (2, 6) := fun h ↦ by
      have := mkIntPoint_injective h; norm_num at this
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hrt_pos : 0 < universalRuntime kmsAlgorithm witnessSet4 := by
    have := card_le_universalRuntime kmsAlgorithm witnessSet4
    omega
  have htri' : IsTriangleWitness witnessSet4 (mkPoint 2 2)
      (mkPoint 0 0) (mkPoint 6 0) (mkPoint 2 6) := by
    simpa [mkIntPoint] using htri
  exact ⟨hcard, hgen, hhcard, htri', vMax_pos hgen, hrt_pos⟩

/-! ### Case-1 Disproof 1: Literal Lemma `lem:downdraft_split` (`main.tex:575-581`) -/

private def splitCexPts : Fin 11 → ℤ × ℤ
  | ⟨0, _⟩ => (-20, 0)   -- p_ℓ
  | ⟨1, _⟩ => (-12, 10)  -- v₁
  | ⟨2, _⟩ => (-4, 12)   -- p_i
  | ⟨3, _⟩ => (4, 13)    -- p_j
  | ⟨4, _⟩ => (12, 11)   -- v₂
  | ⟨5, _⟩ => (20, 0)    -- p_r
  | ⟨6, _⟩ => (-12, 8)   -- w₁ (interior to △(p_ℓ, v₁, p_i))
  | ⟨7, _⟩ => (-11, 8)   -- w₂ (interior to △(p_ℓ, v₁, p_i))
  | ⟨8, _⟩ => (10, 9)    -- z₁ (interior to △(p_j, v₂, p_r))
  | ⟨9, _⟩ => (12, 9)    -- z₂ (interior to △(p_j, v₂, p_r))
  | ⟨10, _⟩ => (0, 1)    -- x  (the single point in S*)

private noncomputable def splitCexPt (i : Fin 11) : Point2D := mkIntPoint (splitCexPts i)

private noncomputable def splitCexSet : Finset Point2D :=
  Finset.univ.image splitCexPt

/-- **Disproof of the literal `|S|^{|S*|}` bound in Lemma `lem:downdraft_split`
(`main.tex:575-581`)**: even for a balanced quadrangle tree on an 11-point general-position rooted
upper set (`|S| = 11`, `|S₁| = 5`, `|S₂| = 5`, `|S*| = 1`),
`|OD(S)| = 12 * |OD(S₁)| * |OD(S₂)| > 11^1 * |OD(S₁)| * |OD(S₂)|`.
See `card_orderedDowndraft_split` for the sharp repaired bound `(2 * |S|)^{|S*|}`. -/
theorem not_downdraft_split_literal :
    ¬ (∀ (S : Finset Point2D) (p q r s : Point2D) (L R : QuadTree),
      IsBalancedQuadTree S p q (.node p q r s L R) →
      Fintype.card (OrderedDowndraft S (hullVertices S) (quadLt (.node p q r s L R))) ≤
        S.card ^ (upperDiscarded S p r s q).card *
        Fintype.card (OrderedDowndraft (upperLeftSub S p r)
          (hullVertices (upperLeftSub S p r)) (quadLt L)) *
        Fintype.card (OrderedDowndraft (upperRightSub S s q)
          (hullVertices (upperRightSub S s q)) (quadLt R))) := by
  classical
  intro hlit
  have hinj_raw : Function.Injective splitCexPts := by decide
  have hinj : Function.Injective splitCexPt := mkIntPoint_injective.comp hinj_raw
  have hor_nz : ∀ i j k : Fin 11, i ≠ j → i ≠ k → j ≠ k →
      orientInt (splitCexPts i) (splitCexPts j) (splitCexPts k) ≠ 0 := by decide
  have hgen : InGeneralPosition splitCexSet :=
    inGeneralPosition_image_mkIntPoint splitCexPts hor_nz
  let p_ℓ := splitCexPt 0
  let v₁  := splitCexPt 1
  let p_i := splitCexPt 2
  let p_j := splitCexPt 3
  let v₂  := splitCexPt 4
  let p_r := splitCexPt 5
  let w₁  := splitCexPt 6
  let w₂  := splitCexPt 7
  let z₁  := splitCexPt 8
  let z₂  := splitCexPt 9
  let x   := splitCexPt 10
  have hcardS : splitCexSet.card = 11 := by
    rw [splitCexSet, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hmem : ∀ i : Fin 11, splitCexPt i ∈ splitCexSet := fun i ↦
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  -- Rooted upper set on (splitCexSet, p_ℓ, p_r).
  have hroot : IsRootedUpperSet splitCexSet p_ℓ p_r := by
    refine ⟨hgen, hmem 0, hmem 5, ?_, ?_, ?_, ?_⟩
    · exact (lexLe_mkIntPoint_iff _ _).mpr (by decide)
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact (lexLe_mkIntPoint_iff _ _).mpr
        ((by decide : ∀ i : Fin 11,
          (splitCexPts 0).1 < (splitCexPts i).1 ∨
            ((splitCexPts 0).1 = (splitCexPts i).1 ∧ (splitCexPts 0).2 ≤ (splitCexPts i).2)) i)
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact (lexLe_mkIntPoint_iff _ _).mpr
        ((by decide : ∀ i : Fin 11,
          (splitCexPts i).1 < (splitCexPts 5).1 ∨
            ((splitCexPts i).1 = (splitCexPts 5).1 ∧ (splitCexPts i).2 ≤ (splitCexPts 5).2)) i)
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      simp only [p_ℓ, p_r, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i : Fin 11, 0 ≤ orientInt (splitCexPts 0) (splitCexPts 5) (splitCexPts i)) i
  have hlt_root : lexLt p_ℓ p_r := (lexLt_mkIntPoint_iff _ _).mpr (by decide)
  have he_root : IsUpperHullEdge splitCexSet p_i p_j := by
    refine isUpperHullEdge_iff.mpr ⟨hmem 2, hmem 3, (lexLt_mkIntPoint_iff _ _).mpr (by decide), ?_⟩
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    simp only [p_i, p_j, splitCexPt, orient_mkIntPoint]
    exact_mod_cast (by decide :
      ∀ i : Fin 11, orientInt (splitCexPts 2) (splitCexPts 3) (splitCexPts i) ≤ 0) i
  -- Identify S₁ = upperLeftSub splitCexSet p_ℓ p_i and S₂ = upperRightSub splitCexSet p_j p_r.
  let S₁ := upperLeftSub splitCexSet p_ℓ p_i
  let S₂ := upperRightSub splitCexSet p_j p_r
  have hS1_eq : S₁ = ({0, 1, 2, 6, 7} : Finset (Fin 11)).image splitCexPt := by
    ext p
    rw [mem_upperLeftSub_iff, Finset.mem_image]
    have hne : p_i ≠ p_ℓ := fun h ↦ absurd (hinj h) (by decide)
    simp only [hne, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨hpS, hor⟩
      rcases Finset.mem_image.mp hpS with ⟨i, _, rfl⟩
      simp only [p_ℓ, p_i, splitCexPt, orient_mkIntPoint] at hor
      have horZ : 0 ≤ orientInt (splitCexPts 0) (splitCexPts 2) (splitCexPts i) := by
        exact_mod_cast hor
      refine ⟨i, ?_, rfl⟩
      exact (by decide : ∀ i : Fin 11,
        0 ≤ orientInt (splitCexPts 0) (splitCexPts 2) (splitCexPts i) →
          i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11))) i horZ
    · rintro ⟨i, hi, rfl⟩
      refine ⟨hmem i, ?_⟩
      simp only [p_ℓ, p_i, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)),
          0 ≤ orientInt (splitCexPts 0) (splitCexPts 2) (splitCexPts i)) i hi
  have hS2_eq : S₂ = ({3, 4, 5, 8, 9} : Finset (Fin 11)).image splitCexPt := by
    ext p
    rw [mem_upperRightSub_iff, Finset.mem_image]
    have hne : p_j ≠ p_r := fun h ↦ absurd (hinj h) (by decide)
    simp only [hne, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨hpS, hor⟩
      rcases Finset.mem_image.mp hpS with ⟨i, _, rfl⟩
      simp only [p_j, p_r, splitCexPt, orient_mkIntPoint] at hor
      have horZ : 0 ≤ orientInt (splitCexPts 3) (splitCexPts 5) (splitCexPts i) := by
        exact_mod_cast hor
      refine ⟨i, ?_, rfl⟩
      exact (by decide : ∀ i : Fin 11,
        0 ≤ orientInt (splitCexPts 3) (splitCexPts 5) (splitCexPts i) →
          i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11))) i horZ
    · rintro ⟨i, hi, rfl⟩
      refine ⟨hmem i, ?_⟩
      simp only [p_j, p_r, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11)),
          0 ≤ orientInt (splitCexPts 3) (splitCexPts 5) (splitCexPts i)) i hi
  have hcardS1 : S₁.card = 5 := by
    rw [hS1_eq, Finset.card_image_of_injective _ hinj]; decide
  have hcardS2 : S₂.card = 5 := by
    rw [hS2_eq, Finset.card_image_of_injective _ hinj]; decide
  have hdisc_eq : upperDiscarded splitCexSet p_ℓ p_i p_j p_r = {x} := by
    ext p
    rw [mem_upperDiscarded_iff, Finset.mem_singleton]
    change p ∈ splitCexSet ∧ p ∉ S₁ ∧ p ∉ S₂ ↔ p = x
    rw [hS1_eq, hS2_eq]
    constructor
    · rintro ⟨hpS, h1, h2⟩
      rcases Finset.mem_image.mp hpS with ⟨i, _, rfl⟩
      have hi1 : i ∉ ({0, 1, 2, 6, 7} : Finset (Fin 11)) := fun h ↦
        h1 (Finset.mem_image_of_mem _ h)
      have hi2 : i ∉ ({3, 4, 5, 8, 9} : Finset (Fin 11)) := fun h ↦
        h2 (Finset.mem_image_of_mem _ h)
      have hi10 : i = 10 :=
        (by decide : ∀ i : Fin 11,
          i ∉ ({0, 1, 2, 6, 7} : Finset (Fin 11)) →
          i ∉ ({3, 4, 5, 8, 9} : Finset (Fin 11)) → i = 10) i hi1 hi2
      rw [hi10]
    · rintro rfl
      refine ⟨hmem 10, ?_, ?_⟩
      · intro h; rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
        have := hinj heq; subst this; exact absurd hi (by decide)
      · intro h; rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
        have := hinj heq; subst this; exact absurd hi (by decide)
  -- Build balanced subtrees L on S₁ and R on S₂.
  let L : QuadTree := .node p_ℓ p_i p_ℓ v₁ (.leaf p_ℓ) (.node v₁ p_i v₁ p_i (.leaf v₁) (.leaf p_i))
  let R : QuadTree := .node p_j p_r v₂ p_r (.node p_j v₂ p_j v₂ (.leaf p_j) (.leaf v₂)) (.leaf p_r)
  let Q : QuadTree := .node p_ℓ p_r p_i p_j L R
  have hS1_root := isRootedUpperSet_upperLeftSub hroot he_root
  have hS2_root := isRootedUpperSet_upperRightSub hroot he_root
  have heL : IsUpperHullEdge S₁ p_ℓ v₁ := by
    refine isUpperHullEdge_iff.mpr ⟨hS1_root.left_mem,
      hS1_eq ▸ Finset.mem_image_of_mem _ (by decide),
      (lexLt_mkIntPoint_iff _ _).mpr (by decide), fun p hp ↦ ?_⟩
    rw [hS1_eq] at hp; rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    simp only [p_ℓ, v₁, splitCexPt, orient_mkIntPoint]
    exact_mod_cast (by decide :
      ∀ i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)),
        orientInt (splitCexPts 0) (splitCexPts 1) (splitCexPts i) ≤ 0) i hi
  have hS1R_eq : upperRightSub S₁ v₁ p_i = ({1, 2} : Finset (Fin 11)).image splitCexPt := by
    ext p
    rw [mem_upperRightSub_iff, hS1_eq, Finset.mem_image, Finset.mem_image]
    have hne : v₁ ≠ p_i := fun h ↦ absurd (hinj h) (by decide)
    simp only [hne, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hor⟩
      simp only [v₁, p_i, splitCexPt, orient_mkIntPoint] at hor
      have horZ : 0 ≤ orientInt (splitCexPts 1) (splitCexPts 2) (splitCexPts i) := by
        exact_mod_cast hor
      exact ⟨i, (by decide : ∀ i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)),
        0 ≤ orientInt (splitCexPts 1) (splitCexPts 2) (splitCexPts i) →
          i ∈ ({1, 2} : Finset (Fin 11))) i hi horZ, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, (by decide : ∀ i ∈ ({1, 2} : Finset (Fin 11)),
        i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11))) i hi, rfl⟩, ?_⟩
      simp only [v₁, p_i, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({1, 2} : Finset (Fin 11)),
          0 ≤ orientInt (splitCexPts 1) (splitCexPts 2) (splitCexPts i)) i hi
  have hL_bal : IsBalancedQuadTree S₁ p_ℓ p_i L := by
    have hS1L_sing : upperLeftSub S₁ p_ℓ p_ℓ = {p_ℓ} := by
      ext p; simp [mem_upperLeftSub_iff]
    have hS1R_root := isRootedUpperSet_upperRightSub hS1_root heL
    have he12 : IsUpperHullEdge (upperRightSub S₁ v₁ p_i) v₁ p_i := by
      refine isUpperHullEdge_iff.mpr ⟨hS1R_root.left_mem, hS1R_root.right_mem,
        (lexLt_mkIntPoint_iff _ _).mpr (by decide), fun p hp ↦ ?_⟩
      rw [hS1R_eq] at hp; rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      simp only [v₁, p_i, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({1, 2} : Finset (Fin 11)),
          orientInt (splitCexPts 1) (splitCexPts 2) (splitCexPts i) ≤ 0) i hi
    have hS1R_card : (upperRightSub S₁ v₁ p_i).card = 2 := by
      rw [hS1R_eq, Finset.card_image_of_injective _ hinj]; decide
    have hSubR : IsBalancedQuadTree (upperRightSub S₁ v₁ p_i) v₁ p_i
        (.node v₁ p_i v₁ p_i (.leaf v₁) (.leaf p_i)) := by
      have hl1 : upperLeftSub (upperRightSub S₁ v₁ p_i) v₁ v₁ = {v₁} := by
        ext p; simp [mem_upperLeftSub_iff]
      have hr1 : upperRightSub (upperRightSub S₁ v₁ p_i) p_i p_i = {p_i} := by
        ext p; simp [mem_upperRightSub_iff]
      exact .node hS1R_root ((lexLt_mkIntPoint_iff _ _).mpr (by decide)) he12
        (by rw [hl1, Finset.card_singleton, hS1R_card])
        (by rw [hr1, Finset.card_singleton, hS1R_card])
        (hl1 ▸ .leaf v₁) (hr1 ▸ .leaf p_i)
    exact .node hS1_root ((lexLt_mkIntPoint_iff _ _).mpr (by decide)) heL
      (by rw [hS1L_sing, Finset.card_singleton, hcardS1]; omega)
      (by rw [hS1R_card, hcardS1]; omega)
      (hS1L_sing ▸ .leaf p_ℓ) hSubR
  have heR : IsUpperHullEdge S₂ v₂ p_r := by
    refine isUpperHullEdge_iff.mpr ⟨hS2_eq ▸ Finset.mem_image_of_mem _ (by decide),
      hS2_root.right_mem, (lexLt_mkIntPoint_iff _ _).mpr (by decide), fun p hp ↦ ?_⟩
    rw [hS2_eq] at hp; rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    simp only [v₂, p_r, splitCexPt, orient_mkIntPoint]
    exact_mod_cast (by decide :
      ∀ i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11)),
        orientInt (splitCexPts 4) (splitCexPts 5) (splitCexPts i) ≤ 0) i hi
  have hS2L_eq : upperLeftSub S₂ p_j v₂ = ({3, 4} : Finset (Fin 11)).image splitCexPt := by
    ext p
    rw [mem_upperLeftSub_iff, hS2_eq, Finset.mem_image, Finset.mem_image]
    have hne : v₂ ≠ p_j := fun h ↦ absurd (hinj h) (by decide)
    simp only [hne, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hor⟩
      simp only [p_j, v₂, splitCexPt, orient_mkIntPoint] at hor
      have horZ : 0 ≤ orientInt (splitCexPts 3) (splitCexPts 4) (splitCexPts i) := by
        exact_mod_cast hor
      exact ⟨i, (by decide : ∀ i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11)),
        0 ≤ orientInt (splitCexPts 3) (splitCexPts 4) (splitCexPts i) →
          i ∈ ({3, 4} : Finset (Fin 11))) i hi horZ, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, (by decide : ∀ i ∈ ({3, 4} : Finset (Fin 11)),
        i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11))) i hi, rfl⟩, ?_⟩
      simp only [p_j, v₂, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({3, 4} : Finset (Fin 11)),
          0 ≤ orientInt (splitCexPts 3) (splitCexPts 4) (splitCexPts i)) i hi
  have hR_bal : IsBalancedQuadTree S₂ p_j p_r R := by
    have hS2R_sing : upperRightSub S₂ p_r p_r = {p_r} := by
      ext p; simp [mem_upperRightSub_iff]
    have hS2L_root := isRootedUpperSet_upperLeftSub hS2_root heR
    have he34 : IsUpperHullEdge (upperLeftSub S₂ p_j v₂) p_j v₂ := by
      refine isUpperHullEdge_iff.mpr ⟨hS2L_root.left_mem, hS2L_root.right_mem,
        (lexLt_mkIntPoint_iff _ _).mpr (by decide), fun p hp ↦ ?_⟩
      rw [hS2L_eq] at hp; rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      simp only [p_j, v₂, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({3, 4} : Finset (Fin 11)),
          orientInt (splitCexPts 3) (splitCexPts 4) (splitCexPts i) ≤ 0) i hi
    have hS2L_card : (upperLeftSub S₂ p_j v₂).card = 2 := by
      rw [hS2L_eq, Finset.card_image_of_injective _ hinj]; decide
    have hSubL : IsBalancedQuadTree (upperLeftSub S₂ p_j v₂) p_j v₂
        (.node p_j v₂ p_j v₂ (.leaf p_j) (.leaf v₂)) := by
      have hl1 : upperLeftSub (upperLeftSub S₂ p_j v₂) p_j p_j = {p_j} := by
        ext p; simp [mem_upperLeftSub_iff]
      have hr1 : upperRightSub (upperLeftSub S₂ p_j v₂) v₂ v₂ = {v₂} := by
        ext p; simp [mem_upperRightSub_iff]
      exact .node hS2L_root ((lexLt_mkIntPoint_iff _ _).mpr (by decide)) he34
        (by rw [hl1, Finset.card_singleton, hS2L_card])
        (by rw [hr1, Finset.card_singleton, hS2L_card])
        (hl1 ▸ .leaf p_j) (hr1 ▸ .leaf v₂)
    exact .node hS2_root ((lexLt_mkIntPoint_iff _ _).mpr (by decide)) heR
      (by rw [hS2L_card, hcardS2]; omega)
      (by rw [hS2R_sing, Finset.card_singleton, hcardS2]; omega)
      hSubL (hS2R_sing ▸ .leaf p_r)
  have hQ_bal : IsBalancedQuadTree splitCexSet p_ℓ p_r Q :=
    .node hroot hlt_root he_root (by rw [hcardS1, hcardS]; omega)
      (by rw [hcardS2, hcardS]; omega) hL_bal hR_bal
  have hbound := hlit splitCexSet p_ℓ p_r p_i p_j L R hQ_bal
  -- Compute hullVertices splitCexSet = {p_ℓ, v₁, p_i, p_j, v₂, p_r}.
  have hhull_S : hullVertices splitCexSet =
    ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)).image splitCexPt := by
    have hnot_int : ∀ i ∈ ({6, 7, 8, 9, 10} : Finset (Fin 11)),
        splitCexPt i ∉ hullVertices splitCexSet := by
      intro i hi hH
      have hw : ∃ a b c : Fin 11,
          splitCexPt i ∈ interior (convexHull ℝ ({splitCexPt a, splitCexPt b, splitCexPt c} :
            Set Point2D)) := by
        have hcase : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 :=
          (by decide : ∀ i ∈ ({6, 7, 8, 9, 10} : Finset (Fin 11)),
            i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) i hi
        rcases hcase with rfl | rfl | rfl | rfl | rfl
        · refine ⟨0, 2, 1, mem_interior_triangle_iff_orient.mpr (Or.inl ⟨?_, ?_, ?_⟩)⟩ <;>
            rw [splitCexPt, splitCexPt, splitCexPt, orient_mkIntPoint] <;> norm_num [orientInt,
              splitCexPts]
        · refine ⟨0, 2, 1, mem_interior_triangle_iff_orient.mpr (Or.inl ⟨?_, ?_, ?_⟩)⟩ <;>
            rw [splitCexPt, splitCexPt, splitCexPt, orient_mkIntPoint] <;> norm_num [orientInt,
              splitCexPts]
        · refine ⟨3, 5, 4, mem_interior_triangle_iff_orient.mpr (Or.inl ⟨?_, ?_, ?_⟩)⟩ <;>
            rw [splitCexPt, splitCexPt, splitCexPt, orient_mkIntPoint] <;> norm_num [orientInt,
              splitCexPts]
        · refine ⟨3, 5, 4, mem_interior_triangle_iff_orient.mpr (Or.inl ⟨?_, ?_, ?_⟩)⟩ <;>
            rw [splitCexPt, splitCexPt, splitCexPt, orient_mkIntPoint] <;> norm_num [orientInt,
              splitCexPts]
        · refine ⟨0, 5, 2, mem_interior_triangle_iff_orient.mpr (Or.inl ⟨?_, ?_, ?_⟩)⟩ <;>
            rw [splitCexPt, splitCexPt, splitCexPt, orient_mkIntPoint] <;> norm_num [orientInt,
              splitCexPts]
      rcases hw with ⟨a, b, c, hint⟩
      have hsub : ({splitCexPt a, splitCexPt b, splitCexPt c} : Set Point2D) ⊆
          (splitCexSet : Set Point2D) := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl <;> exact hmem _
      exact (mem_hullVertices_iff.mp hH).2.2 (interior_mono (convexHull_mono hsub) hint)
    have hsupp : ∀ i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)),
        splitCexPt i ∈ hullVertices splitCexSet := by
      intro i hi
      have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 :=
        (by decide : ∀ i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)),
          i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) i hi
      rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
      · refine mem_hullVertices_of_support (-1) 0 (Or.inl (by norm_num)) (hmem 0) fun q hq ↦ ?_
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        simp only [splitCexPt, mkIntPoint_zero, mkIntPoint_one]
        exact_mod_cast (by decide :
          ∀ j : Fin 11, (-1 : ℤ) * (splitCexPts j).1 + 0 * (splitCexPts j).2 ≤
            (-1) * (splitCexPts 0).1 + 0 * (splitCexPts 0).2) j
      · refine mem_hullVertices_of_support (-1) 1 (Or.inl (by norm_num)) (hmem 1) fun q hq ↦ ?_
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        simp only [splitCexPt, mkIntPoint_zero, mkIntPoint_one]
        exact_mod_cast (by decide :
          ∀ j : Fin 11, (-1 : ℤ) * (splitCexPts j).1 + 1 * (splitCexPts j).2 ≤
            (-1) * (splitCexPts 1).1 + 1 * (splitCexPts 1).2) j
      · refine mem_hullVertices_of_support (-1) 5 (Or.inl (by norm_num)) (hmem 2) fun q hq ↦ ?_
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        simp only [splitCexPt, mkIntPoint_zero, mkIntPoint_one]
        exact_mod_cast (by decide :
          ∀ j : Fin 11, (-1 : ℤ) * (splitCexPts j).1 + 5 * (splitCexPts j).2 ≤
            (-1) * (splitCexPts 2).1 + 5 * (splitCexPts 2).2) j
      · refine mem_hullVertices_of_support 0 1 (Or.inr (by norm_num)) (hmem 3) fun q hq ↦ ?_
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        simp only [splitCexPt, mkIntPoint_zero, mkIntPoint_one]
        exact_mod_cast (by decide :
          ∀ j : Fin 11, (0 : ℤ) * (splitCexPts j).1 + 1 * (splitCexPts j).2 ≤
            0 * (splitCexPts 3).1 + 1 * (splitCexPts 3).2) j
      · refine mem_hullVertices_of_support 1 1 (Or.inl (by norm_num)) (hmem 4) fun q hq ↦ ?_
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        simp only [splitCexPt, mkIntPoint_zero, mkIntPoint_one]
        exact_mod_cast (by decide :
          ∀ j : Fin 11, (1 : ℤ) * (splitCexPts j).1 + 1 * (splitCexPts j).2 ≤
            1 * (splitCexPts 4).1 + 1 * (splitCexPts 4).2) j
      · refine mem_hullVertices_of_support 1 0 (Or.inl (by norm_num)) (hmem 5) fun q hq ↦ ?_
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        simp only [splitCexPt, mkIntPoint_zero, mkIntPoint_one]
        exact_mod_cast (by decide :
          ∀ j : Fin 11, (1 : ℤ) * (splitCexPts j).1 + 0 * (splitCexPts j).2 ≤
            1 * (splitCexPts 5).1 + 0 * (splitCexPts 5).2) j
    ext p
    rw [Finset.mem_image]
    constructor
    · intro hpH
      rcases Finset.mem_image.mp (hullVertices_subset _ hpH) with ⟨i, _, rfl⟩
      by_cases hi : i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11))
      · exact ⟨i, hi, rfl⟩
      · exact absurd hpH (hnot_int i ((by decide : ∀ i : Fin 11,
          i ∉ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)) →
            i ∈ ({6, 7, 8, 9, 10} : Finset (Fin 11))) i hi))
    · rintro ⟨i, hi, rfl⟩; exact hsupp i hi
  -- Now let U = S₁ ∪ S₂, so splitCexSet = insert x U.
  let U := S₁ ∪ S₂
  have hS_ins : splitCexSet = insert x U := by
    ext p
    rw [Finset.mem_insert, Finset.mem_union, hS1_eq, hS2_eq]
    constructor
    · intro hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      have hpart : i = 10 ∨ i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)) ∨
          i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11)) :=
        (by decide : ∀ i : Fin 11, i = 10 ∨ i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)) ∨
          i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11))) i
      rcases hpart with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Finset.mem_image_of_mem _ h1))
      · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ h2))
    · rintro (rfl | h1 | h2)
      · exact hmem 10
      · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩; exact hmem i
      · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩; exact hmem i
  have hx_notU : x ∉ U := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · rw [hS1_eq] at h1; rcases Finset.mem_image.mp h1 with ⟨i, hi, heq⟩
      have := hinj heq; subst this; exact absurd hi (by decide)
    · rw [hS2_eq] at h2; rcases Finset.mem_image.mp h2 with ⟨i, hi, heq⟩
      have := hinj heq; subst this; exact absurd hi (by decide)
  have hx_notH : x ∉ hullVertices splitCexSet := by
    rw [hhull_S]; intro h; rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
    have := hinj heq; subst this; exact absurd hi (by decide)
  -- Compute quadLocate Q on x, p_i, p_j, and every element of U.
  have hloc_x : quadLocate Q x = some ([], p_ℓ, p_r) := by
    apply quadLocate_node_here
    · simp only [p_ℓ, p_r, x, splitCexPt, orient_mkIntPoint]; norm_num [orientInt, splitCexPts]
    · intro h; have h2 : orient p_ℓ p_i x ≤ 0 := by
        simp only [p_ℓ, p_i, x, splitCexPt, orient_mkIntPoint]; norm_num [orientInt, splitCexPts]
      linarith [h.2]
    · intro h; have h3 : orient p_j p_r x ≤ 0 := by
        simp only [p_j, p_r, x, splitCexPt, orient_mkIntPoint]; norm_num [orientInt, splitCexPts]
      linarith [h.2]
  have hloc_pi : quadLocate Q p_i = some ([], p_ℓ, p_r) := by
    apply quadLocate_node_here
    · simp only [p_ℓ, p_r, p_i, splitCexPt, orient_mkIntPoint]; norm_num [orientInt, splitCexPts]
    · intro h; simp at h
    · intro h; have h3 : orient p_j p_r p_i ≤ 0 := by
        simp only [p_j, p_r, p_i, splitCexPt, orient_mkIntPoint]; norm_num [orientInt, splitCexPts]
      linarith [h.2]
  have hloc_pj : quadLocate Q p_j = some ([], p_ℓ, p_r) := by
    apply quadLocate_node_here
    · simp only [p_ℓ, p_r, p_j, splitCexPt, orient_mkIntPoint]; norm_num [orientInt, splitCexPts]
    · intro h; have h2 : orient p_ℓ p_i p_j ≤ 0 := by
        simp only [p_ℓ, p_i, p_j, splitCexPt, orient_mkIntPoint]; norm_num [orientInt, splitCexPts]
      linarith [h.2]
    · intro h; simp at h
  have hloc_L_pts : ∀ i ∈ ({1, 6, 7} : Finset (Fin 11)),
      quadLocate Q (splitCexPt i) = some ([false], p_ℓ, p_i) := by
    intro i hi
    have h1 : 0 < orient p_ℓ p_r (splitCexPt i) := by
      simp only [p_ℓ, p_r, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({1, 6, 7} : Finset (Fin 11)),
          0 < orientInt (splitCexPts 0) (splitCexPts 5) (splitCexPts i)) i hi
    have h2 : 0 < orient p_ℓ p_i (splitCexPt i) := by
      simp only [p_ℓ, p_i, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({1, 6, 7} : Finset (Fin 11)),
          0 < orientInt (splitCexPts 0) (splitCexPts 2) (splitCexPts i)) i hi
    have h3 : orient v₁ p_i (splitCexPt i) ≤ 0 := by
      simp only [v₁, p_i, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({1, 6, 7} : Finset (Fin 11)),
          orientInt (splitCexPts 1) (splitCexPts 2) (splitCexPts i) ≤ 0) i hi
    have hne1 : p_i ≠ p_ℓ := fun h ↦ absurd (hinj h) (by decide)
    rw [quadLocate_node_left h1 hne1 h2, quadLocate_node_here h2 (fun h ↦ h.1 rfl)
      (fun h ↦ by linarith [h.2])]
    rfl
  have hloc_R_pts : ∀ i ∈ ({4, 8, 9} : Finset (Fin 11)),
      quadLocate Q (splitCexPt i) = some ([true], p_j, p_r) := by
    intro i hi
    have h1 : 0 < orient p_ℓ p_r (splitCexPt i) := by
      simp only [p_ℓ, p_r, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({4, 8, 9} : Finset (Fin 11)),
          0 < orientInt (splitCexPts 0) (splitCexPts 5) (splitCexPts i)) i hi
    have h2 : orient p_ℓ p_i (splitCexPt i) ≤ 0 := by
      simp only [p_ℓ, p_i, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({4, 8, 9} : Finset (Fin 11)),
          orientInt (splitCexPts 0) (splitCexPts 2) (splitCexPts i) ≤ 0) i hi
    have h3 : 0 < orient p_j p_r (splitCexPt i) := by
      simp only [p_j, p_r, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({4, 8, 9} : Finset (Fin 11)),
          0 < orientInt (splitCexPts 3) (splitCexPts 5) (splitCexPts i)) i hi
    have h4 : orient p_j v₂ (splitCexPt i) ≤ 0 := by
      simp only [p_j, v₂, splitCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({4, 8, 9} : Finset (Fin 11)),
          orientInt (splitCexPts 3) (splitCexPts 4) (splitCexPts i) ≤ 0) i hi
    have hne1 : p_j ≠ p_r := fun h ↦ absurd (hinj h) (by decide)
    rw [quadLocate_node_right h1 (fun h ↦ by linarith [h.2]) hne1 h3,
      quadLocate_node_here h3 (fun h ↦ by linarith [h.2]) (fun h ↦ h.1 rfl)]
    rfl
  have hloc_pl : quadLocate Q p_ℓ = none := quadLocate_node_of_nonpos (by simp)
  have hloc_pr : quadLocate Q p_r = none := quadLocate_node_of_nonpos (by simp)
  -- Every u ∈ U \ hullVertices splitCexSet is in {w₁, w₂, z₁, z₂} (address [false] or [true]).
  have hUsdiff : U \ hullVertices splitCexSet =
    ({6, 7, 8, 9} : Finset (Fin 11)).image splitCexPt := by
    ext p
    rw [Finset.mem_sdiff, Finset.mem_union, hS1_eq, hS2_eq, hhull_S]
    constructor
    · rintro ⟨hU, hH⟩
      rcases hU with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
        have hni : i ∉ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)) := fun h ↦
          hH (Finset.mem_image_of_mem _ h)
        exact Finset.mem_image.mpr ⟨i, (by decide : ∀ i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)),
          i ∉ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)) →
            i ∈ ({6, 7, 8, 9} : Finset (Fin 11))) i hi hni, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
        have hni : i ∉ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)) := fun h ↦
          hH (Finset.mem_image_of_mem _ h)
        exact Finset.mem_image.mpr ⟨i, (by decide : ∀ i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11)),
          i ∉ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)) →
            i ∈ ({6, 7, 8, 9} : Finset (Fin 11))) i hi hni, rfl⟩
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      refine ⟨?_, ?_⟩
      · have hcase : i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)) ∨
            i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11)) :=
          (by decide : ∀ i ∈ ({6, 7, 8, 9} : Finset (Fin 11)),
            i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)) ∨
              i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11))) i hi
        exact hcase.imp (Finset.mem_image_of_mem _) (Finset.mem_image_of_mem _)
      · intro hH; rcases Finset.mem_image.mp hH with ⟨j, hj, heq⟩
        have := hinj heq; subst this
        exact absurd hj ((by decide : ∀ i ∈ ({6, 7, 8, 9} : Finset (Fin 11)),
          i ∉ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11))) j hi)
  have hup_x : ∀ u ∈ U \ hullVertices splitCexSet, ¬ quadLt Q u x := by
    intro u hu hlt
    rw [hUsdiff] at hu
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    have hcase : i ∈ ({1, 6, 7} : Finset (Fin 11)) ∨ i ∈ ({4, 8, 9} : Finset (Fin 11)) :=
      (by decide : ∀ i ∈ ({6, 7, 8, 9} : Finset (Fin 11)),
        i ∈ ({1, 6, 7} : Finset (Fin 11)) ∨ i ∈ ({4, 8, 9} : Finset (Fin 11))) i hi
    rcases quadLt_iff.mp hlt with ⟨au, pu, qu, ax, px, qx, hlu, hlx, hpref | ⟨heq, _⟩⟩
    · rw [hloc_x, Option.some.injEq, Prod.mk.injEq] at hlx
      rcases hcase with hL' | hR'
      · rw [hloc_L_pts i hL', Option.some.injEq, Prod.mk.injEq] at hlu
        rcases hpref with ⟨t, _, ht⟩
        rw [← hlu.1, ← hlx.1] at ht; simp at ht
      · rw [hloc_R_pts i hR', Option.some.injEq, Prod.mk.injEq] at hlu
        rcases hpref with ⟨t, _, ht⟩
        rw [← hlu.1, ← hlx.1] at ht; simp at ht
    · rw [hloc_x, Option.some.injEq, Prod.mk.injEq] at hlx
      rcases hcase with hL' | hR'
      · rw [hloc_L_pts i hL', Option.some.injEq, Prod.mk.injEq] at hlu
        rw [← hlu.1, ← hlx.1] at heq; simp at heq
      · rw [hloc_R_pts i hR', Option.some.injEq, Prod.mk.injEq] at hlu
        rw [← hlu.1, ← hlx.1] at heq; simp at heq
  have hx_lt_U : ∀ i ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset (Fin 11)),
      quadLt Q x (splitCexPt i) := by
    intro i hi
    have hcase : i = 2 ∨ i = 3 ∨ i ∈ ({1, 6, 7} : Finset (Fin 11)) ∨
        i ∈ ({4, 8, 9} : Finset (Fin 11)) :=
      (by decide : ∀ i ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset (Fin 11)),
        i = 2 ∨ i = 3 ∨ i ∈ ({1, 6, 7} : Finset (Fin 11)) ∨
          i ∈ ({4, 8, 9} : Finset (Fin 11))) i hi
    rcases hcase with rfl | rfl | hL' | hR'
    · refine quadLt_iff.mpr ⟨[], p_ℓ, p_r, [], p_ℓ, p_r, hloc_x, hloc_pi, Or.inr ⟨rfl, ?_⟩⟩
      simp only [p_ℓ, p_r, x, splitCexPt, orient_mkIntPoint]; norm_num [orientInt, splitCexPts]
    · refine quadLt_iff.mpr ⟨[], p_ℓ, p_r, [], p_ℓ, p_r, hloc_x, hloc_pj, Or.inr ⟨rfl, ?_⟩⟩
      simp only [p_ℓ, p_r, x, splitCexPt, orient_mkIntPoint]; norm_num [orientInt, splitCexPts]
    · exact quadLt_iff.mpr ⟨[], p_ℓ, p_r, [false], p_ℓ, p_i, hloc_x, hloc_L_pts i hL',
        Or.inl ⟨[false], by decide, rfl⟩⟩
    · exact quadLt_iff.mpr ⟨[], p_ℓ, p_r, [true], p_j, p_r, hloc_x, hloc_R_pts i hR',
        Or.inl ⟨[true], by decide, rfl⟩⟩
  have htarg : ∀ u ∈ U \ hullVertices splitCexSet, ∀ q ∈ U, quadLt Q u q → quadLt Q x q := by
    intro u _ q hq hlt
    rcases quadLt_iff.mp hlt with ⟨_, _, _, aq, pq, qq, _, hlq, _⟩
    have hq_ne_pl : q ≠ p_ℓ := fun h ↦ by rw [h, hloc_pl] at hlq; simp at hlq
    have hq_ne_pr : q ≠ p_r := fun h ↦ by rw [h, hloc_pr] at hlq; simp at hlq
    rcases Finset.mem_union.mp hq with h1 | h2
    · rw [hS1_eq] at h1; rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
      have hi0 : i ≠ 0 := fun h ↦ hq_ne_pl (h ▸ rfl)
      exact hx_lt_U i ((by decide : ∀ i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)),
        i ≠ 0 → i ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset (Fin 11))) i hi hi0)
    · rw [hS2_eq] at h2; rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
      have hi5 : i ≠ 5 := fun h ↦ hq_ne_pr (h ▸ rfl)
      exact hx_lt_U i ((by decide : ∀ i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11)),
        i ≠ 5 → i ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset (Fin 11))) i hi hi5)
  have hfilt_eq : U.filter (fun q ↦ quadLt Q x q) =
      ({1, 2, 3, 4, 6, 7, 8, 9} : Finset (Fin 11)).image splitCexPt := by
    ext q
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hqU, hlt⟩
      rcases quadLt_iff.mp hlt with ⟨_, _, _, _, _, _, _, hlq, _⟩
      have hq_ne_pl : q ≠ p_ℓ := fun h ↦ by rw [h, hloc_pl] at hlq; simp at hlq
      have hq_ne_pr : q ≠ p_r := fun h ↦ by rw [h, hloc_pr] at hlq; simp at hlq
      rcases Finset.mem_union.mp hqU with h1 | h2
      · rw [hS1_eq] at h1; rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
        have hi0 : i ≠ 0 := fun h ↦ hq_ne_pl (h ▸ rfl)
        exact ⟨i, (by decide : ∀ i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)),
          i ≠ 0 → i ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset (Fin 11))) i hi hi0, rfl⟩
      · rw [hS2_eq] at h2; rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
        have hi5 : i ≠ 5 := fun h ↦ hq_ne_pr (h ▸ rfl)
        exact ⟨i, (by decide : ∀ i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11)),
          i ≠ 5 → i ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset (Fin 11))) i hi hi5, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, hx_lt_U i hi⟩
      rw [Finset.mem_union, hS1_eq, hS2_eq]
      have hcase : i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)) ∨
          i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11)) :=
        (by decide : ∀ i ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset (Fin 11)),
          i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)) ∨
            i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11))) i hi
      exact hcase.imp (Finset.mem_image_of_mem _) (Finset.mem_image_of_mem _)
  -- Exact factor from card_orderedDowndraft_insert_singleton: 4 + 8 = 12!
  have hcard_ins :
      Fintype.card (OrderedDowndraft splitCexSet (hullVertices splitCexSet) (quadLt Q)) =
      12 * Fintype.card (OrderedDowndraft U (hullVertices splitCexSet) (quadLt Q)) := by
    have heq_set :
        Fintype.card (OrderedDowndraft splitCexSet (hullVertices splitCexSet) (quadLt Q)) =
        Fintype.card (OrderedDowndraft (insert x U) (hullVertices splitCexSet) (quadLt Q)) := by
      have hcongr : ∀ {A B : Finset Point2D}, A = B →
          Fintype.card (OrderedDowndraft A (hullVertices splitCexSet) (quadLt Q)) =
          Fintype.card (OrderedDowndraft B (hullVertices splitCexSet) (quadLt Q)) := by
        intro A B h; subst h; rfl
      exact hcongr hS_ins
    rw [heq_set, card_orderedDowndraft_insert_singleton hx_notU hx_notH (quadLt_irrefl Q x) hup_x
      htarg, hUsdiff, hfilt_eq, Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ hinj]
    have h4 : ({6, 7, 8, 9} : Finset (Fin 11)).card = 4 := by decide
    have h8 : ({1, 2, 3, 4, 6, 7, 8, 9} : Finset (Fin 11)).card = 8 := by decide
    rw [h4, h8]
  -- Factor |OD(U, H, quadLt Q)| = |OD(S₁, H₁, quadLt L)| * |OD(S₂, H₂, quadLt R)| directly.
  have hdisj12 : Disjoint S₁ S₂ := upperLeftSub_disjoint_upperRightSub hroot he_root
  have hsplitH : hullVertices splitCexSet = hullVertices S₁ ∪ hullVertices S₂ :=
    hullVertices_union_split hroot he_root
  have hno12 : ∀ u ∈ S₁ \ hullVertices S₁, ∀ q ∈ S₂, ¬ quadLt Q u q := by
    intro u hu q hq2 hlt
    have hu_notH : u ∉ hullVertices splitCexSet := by
      rw [hsplitH, Finset.mem_union]; rintro (h | h)
      · exact (Finset.mem_sdiff.mp hu).2 h
      · exact Finset.disjoint_left.mp hdisj12 (Finset.mem_sdiff.mp hu).1 (hullVertices_subset _ h)
    rw [hS1_eq] at hu; rw [hS2_eq] at hq2
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hu).1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨j, hj, rfl⟩
    have hni : i ∉ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)) := fun h ↦
      hu_notH (hhull_S ▸ Finset.mem_image_of_mem _ h)
    have hi67 : i ∈ ({1, 6, 7} : Finset (Fin 11)) :=
      (by decide : ∀ i ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)),
        i ∉ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)) →
          i ∈ ({1, 6, 7} : Finset (Fin 11))) i hi hni
    rcases quadLt_iff.mp hlt with ⟨au, pu, qu, aq, pq, qq, hlu, hlq, hcmp⟩
    rw [hloc_L_pts i hi67, Option.some.injEq, Prod.mk.injEq] at hlu
    have hj_cases : j = 3 ∨ j = 5 ∨ j ∈ ({4, 8, 9} : Finset (Fin 11)) :=
      (by decide : ∀ j ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11)),
        j = 3 ∨ j = 5 ∨ j ∈ ({4, 8, 9} : Finset (Fin 11))) j hj
    rcases hj_cases with rfl | rfl | hjR
    · rw [hloc_pj, Option.some.injEq, Prod.mk.injEq] at hlq
      rcases hcmp with ⟨t, _, ht⟩ | ⟨heq, _⟩
      · rw [← hlu.1, ← hlq.1] at ht; simp at ht
      · rw [← hlu.1, ← hlq.1] at heq; simp at heq
    · rw [hloc_pr] at hlq; simp at hlq
    · rw [hloc_R_pts j hjR, Option.some.injEq, Prod.mk.injEq] at hlq
      rcases hcmp with ⟨t, _, ht⟩ | ⟨heq, _⟩
      · rw [← hlu.1, ← hlq.1] at ht; simp at ht
      · rw [← hlu.1, ← hlq.1] at heq; simp at heq
  have hno21 : ∀ u ∈ S₂ \ hullVertices S₂, ∀ q ∈ S₁, ¬ quadLt Q u q := by
    intro u hu q hq1 hlt
    have hu_notH : u ∉ hullVertices splitCexSet := by
      rw [hsplitH, Finset.mem_union]; rintro (h | h)
      · exact Finset.disjoint_left.mp hdisj12 (hullVertices_subset _ h) (Finset.mem_sdiff.mp hu).1
      · exact (Finset.mem_sdiff.mp hu).2 h
    rw [hS2_eq] at hu; rw [hS1_eq] at hq1
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hu).1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hq1 with ⟨j, hj, rfl⟩
    have hni : i ∉ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)) := fun h ↦
      hu_notH (hhull_S ▸ Finset.mem_image_of_mem _ h)
    have hi89 : i ∈ ({4, 8, 9} : Finset (Fin 11)) :=
      (by decide : ∀ i ∈ ({3, 4, 5, 8, 9} : Finset (Fin 11)),
        i ∉ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)) →
          i ∈ ({4, 8, 9} : Finset (Fin 11))) i hi hni
    rcases quadLt_iff.mp hlt with ⟨au, pu, qu, aq, pq, qq, hlu, hlq, hcmp⟩
    rw [hloc_R_pts i hi89, Option.some.injEq, Prod.mk.injEq] at hlu
    have hj_cases : j = 0 ∨ j = 2 ∨ j ∈ ({1, 6, 7} : Finset (Fin 11)) :=
      (by decide : ∀ j ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)),
        j = 0 ∨ j = 2 ∨ j ∈ ({1, 6, 7} : Finset (Fin 11))) j hj
    rcases hj_cases with rfl | rfl | hjL
    · rw [hloc_pl] at hlq; simp at hlq
    · rw [hloc_pi, Option.some.injEq, Prod.mk.injEq] at hlq
      rcases hcmp with ⟨t, _, ht⟩ | ⟨heq, _⟩
      · rw [← hlu.1, ← hlq.1] at ht; simp at ht
      · rw [← hlu.1, ← hlq.1] at heq; simp at heq
    · rw [hloc_L_pts j hjL, Option.some.injEq, Prod.mk.injEq] at hlq
      rcases hcmp with ⟨t, _, ht⟩ | ⟨heq, _⟩
      · rw [← hlu.1, ← hlq.1] at ht; simp at ht
      · rw [← hlu.1, ← hlq.1] at heq; simp at heq
  have hlt_eq1 : ∀ u ∈ S₁ \ hullVertices S₁, ∀ q ∈ S₁, quadLt Q u q ↔ quadLt L u q := by
    intro u hu q hq
    have hu1 := (Finset.mem_sdiff.mp hu).1
    have hloc_u := quadLocate_left_child hroot he_root (L := L) (R := R) hu1
    have hloc_q := quadLocate_left_child hroot he_root (L := L) (R := R) hq
    have hu_pos : 0 < orient p_ℓ p_i u := by
      have hnot_eq : u ≠ p_ℓ ∧ u ≠ p_i := ⟨fun h ↦ (Finset.mem_sdiff.mp hu).2
          (h ▸ hS1_root.left_eq_leftmost ▸ leftmost_mem_hullVertices hS1_root.nonempty),
        fun h ↦ (Finset.mem_sdiff.mp hu).2
          (h ▸ hS1_root.right_eq_rightmost ▸ rightmost_mem_hullVertices hS1_root.nonempty)⟩
      exact lt_of_le_of_ne (hS1_root.above_base u hu1)
        (Ne.symm (hS1_root.generalPos.orient_ne_zero hS1_root.left_mem hS1_root.right_mem hu1
          (fun h ↦ absurd (hinj h) (by decide)) hnot_eq.1.symm hnot_eq.2.symm))
    have hlu_eq : quadLocate Q u = (quadLocate L u).map fun ⟨a, e⟩ ↦ (false :: a, e) :=
      hloc_u hu_pos
    constructor
    · intro hlt
      rcases quadLt_iff.mp hlt with ⟨au, pu, qu, aq, pq, qq, hlu, hlq, hcmp⟩
      rw [hlu_eq] at hlu
      cases hLu : quadLocate L u with
      | none => simp [hLu] at hlu
      | some vu =>
        rcases vu with ⟨au', pu', qu'⟩
        simp only [hLu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlu
        rcases hlu with ⟨rfl, rfl, rfl⟩
        have hq_pos : 0 < orient p_ℓ p_i q := by
          by_contra hnq
          have hq02 : q = p_ℓ ∨ q = p_i := by
            have hq0 : orient p_ℓ p_i q = 0 :=
              le_antisymm (not_lt.mp hnq) (hS1_root.above_base q hq)
            by_contra hne; push Not at hne
            exact hS1_root.generalPos.orient_ne_zero hS1_root.left_mem hS1_root.right_mem hq
              (fun h ↦ absurd (hinj h) (by decide)) hne.1.symm hne.2.symm hq0
          rcases hq02 with rfl | rfl
          · rw [hloc_pl] at hlq; simp at hlq
          · rw [hloc_pi, Option.some.injEq, Prod.mk.injEq] at hlq
            rcases hcmp with ⟨t, _, ht⟩ | ⟨heq, _⟩
            · rw [← hlq.1] at ht; simp at ht
            · rw [← hlq.1] at heq; simp at heq
        rw [hloc_q hq_pos] at hlq
        cases hLq : quadLocate L q with
        | none => simp [hLq] at hlq
        | some vq =>
          rcases vq with ⟨aq', pq', qq'⟩
          simp only [hLq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlq
          rcases hlq with ⟨rfl, rfl, rfl⟩
          refine quadLt_iff.mpr ⟨au', pu', qu', aq', pq', qq', hLu, hLq, ?_⟩
          rcases hcmp with ⟨t, ht, hcat⟩ | ⟨heq, hor⟩
          · exact Or.inl ⟨t, ht, List.cons.inj hcat |>.2⟩
          · exact Or.inr ⟨List.cons.inj heq |>.2, hor⟩
    · intro hlt
      rcases quadLt_iff.mp hlt with ⟨au', pu', qu', aq', pq', qq', hLu, hLq, hcmp⟩
      have hq_pos : 0 < orient p_ℓ p_i q :=
        quadLocate_isSome_implies_pos hL_bal.toValid (by simp [hLq])
      refine quadLt_iff.mpr ⟨false :: au', pu', qu', false :: aq', pq', qq',
        by simp [hlu_eq, hLu], by simp [Q, hloc_q hq_pos, hLq], ?_⟩
      rcases hcmp with ⟨t, ht, hcat⟩ | ⟨rfl, hor⟩
      · exact Or.inl ⟨t, ht, by simp [hcat]⟩
      · exact Or.inr ⟨rfl, hor⟩
  have hlt_eq2 : ∀ u ∈ S₂ \ hullVertices S₂, ∀ q ∈ S₂, quadLt Q u q ↔ quadLt R u q := by
    intro u hu q hq
    have hu2 := (Finset.mem_sdiff.mp hu).1
    have hloc_u := quadLocate_right_child hroot he_root (L := L) (R := R) hu2
    have hloc_q := quadLocate_right_child hroot he_root (L := L) (R := R) hq
    have hu_pos : 0 < orient p_j p_r u := by
      have hnot_eq : u ≠ p_j ∧ u ≠ p_r := ⟨fun h ↦ (Finset.mem_sdiff.mp hu).2
          (h ▸ hS2_root.left_eq_leftmost ▸ leftmost_mem_hullVertices hS2_root.nonempty),
        fun h ↦ (Finset.mem_sdiff.mp hu).2
          (h ▸ hS2_root.right_eq_rightmost ▸ rightmost_mem_hullVertices hS2_root.nonempty)⟩
      exact lt_of_le_of_ne (hS2_root.above_base u hu2)
        (Ne.symm (hS2_root.generalPos.orient_ne_zero hS2_root.left_mem hS2_root.right_mem hu2
          (fun h ↦ absurd (hinj h) (by decide)) hnot_eq.1.symm hnot_eq.2.symm))
    have hlu_eq : quadLocate Q u = (quadLocate R u).map fun ⟨a, e⟩ ↦ (true :: a, e) :=
      hloc_u hu_pos
    constructor
    · intro hlt
      rcases quadLt_iff.mp hlt with ⟨au, pu, qu, aq, pq, qq, hlu, hlq, hcmp⟩
      rw [hlu_eq] at hlu
      cases hRu : quadLocate R u with
      | none => simp [hRu] at hlu
      | some vu =>
        rcases vu with ⟨au', pu', qu'⟩
        simp only [hRu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlu
        rcases hlu with ⟨rfl, rfl, rfl⟩
        have hq_pos : 0 < orient p_j p_r q := by
          by_contra hnq
          have hq35 : q = p_j ∨ q = p_r := by
            have hq0 : orient p_j p_r q = 0 :=
              le_antisymm (not_lt.mp hnq) (hS2_root.above_base q hq)
            by_contra hne; push Not at hne
            exact hS2_root.generalPos.orient_ne_zero hS2_root.left_mem hS2_root.right_mem hq
              (fun h ↦ absurd (hinj h) (by decide)) hne.1.symm hne.2.symm hq0
          rcases hq35 with rfl | rfl
          · rw [hloc_pj, Option.some.injEq, Prod.mk.injEq] at hlq
            rcases hcmp with ⟨t, _, ht⟩ | ⟨heq, _⟩
            · rw [← hlq.1] at ht; simp at ht
            · rw [← hlq.1] at heq; simp at heq
          · rw [hloc_pr] at hlq; simp at hlq
        rw [hloc_q hq_pos] at hlq
        cases hRq : quadLocate R q with
        | none => simp [hRq] at hlq
        | some vq =>
          rcases vq with ⟨aq', pq', qq'⟩
          simp only [hRq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlq
          rcases hlq with ⟨rfl, rfl, rfl⟩
          refine quadLt_iff.mpr ⟨au', pu', qu', aq', pq', qq', hRu, hRq, ?_⟩
          rcases hcmp with ⟨t, ht, hcat⟩ | ⟨heq, hor⟩
          · exact Or.inl ⟨t, ht, List.cons.inj hcat |>.2⟩
          · exact Or.inr ⟨List.cons.inj heq |>.2, hor⟩
    · intro hlt
      rcases quadLt_iff.mp hlt with ⟨au', pu', qu', aq', pq', qq', hRu, hRq, hcmp⟩
      have hq_pos : 0 < orient p_j p_r q :=
        quadLocate_isSome_implies_pos hR_bal.toValid (by simp [hRq])
      refine quadLt_iff.mpr ⟨true :: au', pu', qu', true :: aq', pq', qq',
        by simp [hlu_eq, hRu], by simp [Q, hloc_q hq_pos, hRq], ?_⟩
      rcases hcmp with ⟨t, ht, hcat⟩ | ⟨rfl, hor⟩
      · exact Or.inl ⟨t, ht, by simp [hcat]⟩
      · exact Or.inr ⟨rfl, hor⟩
  have hprod_U : Fintype.card (OrderedDowndraft U (hullVertices splitCexSet) (quadLt Q)) =
      Fintype.card (OrderedDowndraft S₁ (hullVertices S₁) (quadLt L)) *
      Fintype.card (OrderedDowndraft S₂ (hullVertices S₂) (quadLt R)) := by
    have hcongrH : ∀ {H₁ H₂ : Finset Point2D}, H₁ = H₂ →
        Fintype.card (OrderedDowndraft U H₁ (quadLt Q)) =
        Fintype.card (OrderedDowndraft U H₂ (quadLt Q)) := by
      intro H₁ H₂ h; subst h; rfl
    rw [hcongrH hsplitH]
    exact card_orderedDowndraft_disjoint_union hdisj12 (hullVertices_subset S₁)
      (hullVertices_subset S₂) hlt_eq1 hlt_eq2 hno12 hno21
  have hpos1 : 0 < Fintype.card (OrderedDowndraft S₁ (hullVertices S₁) (quadLt L)) :=
    card_orderedDowndraft_pos_of_valid hL_bal.toValid
  have hpos2 : 0 < Fintype.card (OrderedDowndraft S₂ (hullVertices S₂) (quadLt R)) :=
    card_orderedDowndraft_pos_of_valid hR_bal.toValid
  have hpos_prod : 0 < Fintype.card (OrderedDowndraft S₁ (hullVertices S₁) (quadLt L)) *
      Fintype.card (OrderedDowndraft S₂ (hullVertices S₂) (quadLt R)) := Nat.mul_pos hpos1 hpos2
  change Fintype.card (OrderedDowndraft splitCexSet (hullVertices splitCexSet) (quadLt Q)) ≤
    splitCexSet.card ^ (upperDiscarded splitCexSet p_ℓ p_i p_j p_r).card *
    Fintype.card (OrderedDowndraft S₁ (hullVertices S₁) (quadLt L)) *
    Fintype.card (OrderedDowndraft S₂ (hullVertices S₂) (quadLt R)) at hbound
  rw [hcard_ins, hprod_U, hcardS, hdisc_eq, Finset.card_singleton, pow_one, mul_assoc] at hbound
  omega

/-! ### Case-1 Disproof 2: Literal Lemma `lem:mcqueen_recursion` (`main.tex:606-611`) -/

private def mcqueenCexPts : Fin 3 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 1)
  | ⟨2, _⟩ => (2, 0)

private noncomputable def mcqueenCexPt (i : Fin 3) : Point2D := mkIntPoint (mcqueenCexPts i)

private noncomputable def mcqueenCexSet : Finset Point2D :=
  Finset.univ.image mcqueenCexPt

private noncomputable def mcqueenExactT (c : ℝ) : Finset Point2D → QuadTree → ℝ
  | _, .leaf _ => c
  | S, .node p q r s L R =>
      mcqueenExactT c (upperLeftSub S p r) L +
      mcqueenExactT c (upperRightSub S s q) R + c * (S.card : ℝ)

/-- **Disproof of the literal same-constant bound in Lemma `lem:mcqueen_recursion`
(`main.tex:606-611`)**: for every `c > 0`, the exact recurrence `T` on the 3-point general-position
balanced quadrangle tree evaluates to `8 * c`, strictly exceeding `c * (3 + 3 * log₂ 3 - log₂ 1)`
(since `3^3 = 27 < 32 = 2^5` implies `3 + 3 * log₂ 3 < 8`), and likewise for natural logarithm
`Real.log`. See `mcqueen_recursion_bound` for the repaired `3 * c` bound. -/
theorem not_mcqueen_recursion_same_constant (c : ℝ) (hc : 0 < c) :
    ¬ (∀ (S : Finset Point2D) (p q : Point2D) (Q : QuadTree),
      IsBalancedQuadTree S p q Q →
      ∀ (T : Finset Point2D → QuadTree → ℝ),
        (∀ p₀, T {p₀} (.leaf p₀) ≤ c) →
        (∀ S' p' q' r' s' L' R',
          IsBalancedQuadTree S' p' q' (.node p' q' r' s' L' R') →
          T S' (.node p' q' r' s' L' R') ≤
            T (upperLeftSub S' p' r') L' + T (upperRightSub S' s' q') R' + c * (S'.card : ℝ)) →
        T S Q ≤ c * ((S.card : ℝ) + (S.card : ℝ) * Real.logb 2 S.card -
          Real.logb 2 (Fintype.card (OrderedDowndraft S (hullVertices S) (quadLt Q))))) ∧
    ¬ (∀ (S : Finset Point2D) (p q : Point2D) (Q : QuadTree),
      IsBalancedQuadTree S p q Q →
      ∀ (T : Finset Point2D → QuadTree → ℝ),
        (∀ p₀, T {p₀} (.leaf p₀) ≤ c) →
        (∀ S' p' q' r' s' L' R',
          IsBalancedQuadTree S' p' q' (.node p' q' r' s' L' R') →
          T S' (.node p' q' r' s' L' R') ≤
            T (upperLeftSub S' p' r') L' + T (upperRightSub S' s' q') R' + c * (S'.card : ℝ)) →
        T S Q ≤ c * ((S.card : ℝ) + (S.card : ℝ) * Real.log S.card -
          Real.log (Fintype.card (OrderedDowndraft S (hullVertices S) (quadLt Q))))) := by
  classical
  have hinj_raw : Function.Injective mcqueenCexPts := by decide
  have hinj : Function.Injective mcqueenCexPt := mkIntPoint_injective.comp hinj_raw
  have hor_nz : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      orientInt (mcqueenCexPts i) (mcqueenCexPts j) (mcqueenCexPts k) ≠ 0 := by decide
  have hgen : InGeneralPosition mcqueenCexSet :=
    inGeneralPosition_image_mkIntPoint mcqueenCexPts hor_nz
  let p := mcqueenCexPt 0
  let v := mcqueenCexPt 1
  let q := mcqueenCexPt 2
  have hmem : ∀ i : Fin 3, mcqueenCexPt i ∈ mcqueenCexSet := fun i ↦
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hcard3 : mcqueenCexSet.card = 3 := by
    rw [mcqueenCexSet, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hroot : IsRootedUpperSet mcqueenCexSet p q := by
    refine ⟨hgen, hmem 0, hmem 2, (lexLe_mkIntPoint_iff _ _).mpr (by decide), ?_, ?_, ?_⟩
    · intro z hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      exact (lexLe_mkIntPoint_iff _ _).mpr
        ((by decide : ∀ i : Fin 3,
          (mcqueenCexPts 0).1 < (mcqueenCexPts i).1 ∨
            ((mcqueenCexPts 0).1 = (mcqueenCexPts i).1 ∧
              (mcqueenCexPts 0).2 ≤ (mcqueenCexPts i).2)) i)
    · intro z hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      exact (lexLe_mkIntPoint_iff _ _).mpr
        ((by decide : ∀ i : Fin 3,
          (mcqueenCexPts i).1 < (mcqueenCexPts 2).1 ∨
            ((mcqueenCexPts i).1 = (mcqueenCexPts 2).1 ∧
              (mcqueenCexPts i).2 ≤ (mcqueenCexPts 2).2)) i)
    · intro z hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      simp only [p, q, mcqueenCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i : Fin 3, 0 ≤ orientInt (mcqueenCexPts 0) (mcqueenCexPts 2) (mcqueenCexPts i)) i
  have he_root : IsUpperHullEdge mcqueenCexSet p v := by
    refine isUpperHullEdge_iff.mpr ⟨hmem 0, hmem 1, (lexLt_mkIntPoint_iff _ _).mpr (by decide), ?_⟩
    intro z hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    simp only [p, v, mcqueenCexPt, orient_mkIntPoint]
    exact_mod_cast (by decide :
      ∀ i : Fin 3, orientInt (mcqueenCexPts 0) (mcqueenCexPts 1) (mcqueenCexPts i) ≤ 0) i
  have hL_eq : upperLeftSub mcqueenCexSet p p = {p} := by
    ext z; simp [mem_upperLeftSub_iff]
  have hR_eq : upperRightSub mcqueenCexSet v q = ({1, 2} : Finset (Fin 3)).image mcqueenCexPt := by
    ext z
    rw [mem_upperRightSub_iff, Finset.mem_image]
    have hne : v ≠ q := fun h ↦ absurd (hinj h) (by decide)
    simp only [hne, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨hz, hor⟩; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      simp only [v, q, mcqueenCexPt, orient_mkIntPoint] at hor
      have horZ : 0 ≤ orientInt (mcqueenCexPts 1) (mcqueenCexPts 2) (mcqueenCexPts i) := by
        exact_mod_cast hor
      exact ⟨i, (by decide : ∀ i : Fin 3,
        0 ≤ orientInt (mcqueenCexPts 1) (mcqueenCexPts 2) (mcqueenCexPts i) →
          i ∈ ({1, 2} : Finset (Fin 3))) i horZ, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨hmem i, ?_⟩
      simp only [v, q, mcqueenCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({1, 2} : Finset (Fin 3)),
          0 ≤ orientInt (mcqueenCexPts 1) (mcqueenCexPts 2) (mcqueenCexPts i)) i hi
  have hR_card : (upperRightSub mcqueenCexSet v q).card = 2 := by
    rw [hR_eq, Finset.card_image_of_injective _ hinj]; decide
  let Q : QuadTree := .node p q p v (.leaf p) (.node v q v q (.leaf v) (.leaf q))
  have hQ_bal : IsBalancedQuadTree mcqueenCexSet p q Q := by
    have hR_root := isRootedUpperSet_upperRightSub hroot he_root
    have heR : IsUpperHullEdge (upperRightSub mcqueenCexSet v q) v q := by
      refine isUpperHullEdge_iff.mpr ⟨hR_root.left_mem, hR_root.right_mem,
        (lexLt_mkIntPoint_iff _ _).mpr (by decide), fun z hz ↦ ?_⟩
      rw [hR_eq] at hz; rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      simp only [v, q, mcqueenCexPt, orient_mkIntPoint]
      exact_mod_cast (by decide :
        ∀ i ∈ ({1, 2} : Finset (Fin 3)),
          orientInt (mcqueenCexPts 1) (mcqueenCexPts 2) (mcqueenCexPts i) ≤ 0) i hi
    have hRL : upperLeftSub (upperRightSub mcqueenCexSet v q) v v = {v} := by
      ext z; simp [mem_upperLeftSub_iff]
    have hRR : upperRightSub (upperRightSub mcqueenCexSet v q) q q = {q} := by
      ext z; simp [mem_upperRightSub_iff]
    have hR_bal : IsBalancedQuadTree (upperRightSub mcqueenCexSet v q) v q
        (.node v q v q (.leaf v) (.leaf q)) :=
      .node hR_root ((lexLt_mkIntPoint_iff _ _).mpr (by decide)) heR
        (by rw [hRL, Finset.card_singleton, hR_card])
        (by rw [hRR, Finset.card_singleton, hR_card])
        (hRL ▸ .leaf v) (hRR ▸ .leaf q)
    exact .node hroot ((lexLt_mkIntPoint_iff _ _).mpr (by decide)) he_root
      (by rw [hL_eq, Finset.card_singleton, hcard3]; omega)
      (by rw [hR_card, hcard3])
      (hL_eq ▸ .leaf p) hR_bal
  have hT_val : mcqueenExactT c mcqueenCexSet Q = 8 * c := by
    simp only [Q, mcqueenExactT, hcard3, hR_card]
    push_cast
    ring
  have hhull3 : hullVertices mcqueenCexSet = mcqueenCexSet := by
    refine Finset.Subset.antisymm (hullVertices_subset _) fun z hz ↦ ?_
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    fin_cases i
    · refine mem_hullVertices_of_support (-1) 0 (Or.inl (by norm_num)) (hmem 0) fun w hw ↦ ?_
      rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
      fin_cases j <;> simp [mcqueenCexPt, mcqueenCexPts, mkIntPoint_zero, mkIntPoint_one]
    · refine mem_hullVertices_of_support 0 1 (Or.inr (by norm_num)) (hmem 1) fun w hw ↦ ?_
      rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
      fin_cases j <;> simp [mcqueenCexPt, mcqueenCexPts, mkIntPoint_zero, mkIntPoint_one]
    · refine mem_hullVertices_of_support 1 0 (Or.inl (by norm_num)) (hmem 2) fun w hw ↦ ?_
      rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
      fin_cases j <;> simp [mcqueenCexPt, mcqueenCexPts, mkIntPoint_zero, mkIntPoint_one]
  have hod1 :
      Fintype.card (OrderedDowndraft mcqueenCexSet (hullVertices mcqueenCexSet) (quadLt Q)) =
      1 := by
    rw [card_orderedDowndraft_eq_sum]
    have hsdiff : mcqueenCexSet \ hullVertices mcqueenCexSet = ∅ := by
      rw [hhull3, Finset.sdiff_self]
    let d0 : Downdraft mcqueenCexSet (hullVertices mcqueenCexSet) (quadLt Q) :=
      { toFun := fun u ↦ absurd (hsdiff ▸ u.2) (Finset.notMem_empty u.1)
        lt_apply := fun u ↦ absurd (hsdiff ▸ u.2) (Finset.notMem_empty u.1) }
    have huniq : ∀ φ : Downdraft mcqueenCexSet (hullVertices mcqueenCexSet) (quadLt Q),
        φ = d0 := fun φ ↦ by
      ext u
      exact absurd (hsdiff ▸ u.2) (Finset.notMem_empty u.1)
    rw [Finset.sum_eq_single d0
      (fun φ _ hne ↦ absurd (huniq φ) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    refine Finset.prod_eq_one fun q _ ↦ ?_
    have hfib0 : d0.fiber q = ∅ := by
      ext z; simp [Downdraft.mem_fiber_iff, hsdiff]
    rw [hfib0, Finset.card_empty, Nat.factorial_zero]
  have hlog2_lt : 3 * Real.logb 2 3 < 5 := by
    have hpow : (3 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (5 : ℕ) := by norm_num
    have hl := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hpow
    rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
  have hln_lt : 3 * Real.log 3 < 5 := by
    have hpow : (3 : ℝ) ^ (3 : ℕ) < Real.exp 5 := by
      have he : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h1 : (2 : ℝ) ^ (5 : ℕ) < (Real.exp 1) ^ (5 : ℕ) :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      have h2 : (Real.exp 1) ^ (5 : ℕ) = Real.exp 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : (3 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (5 : ℕ) := by norm_num
      linarith
    have hl := Real.log_lt_log (by norm_num) hpow
    rwa [Real.log_pow, Real.log_exp] at hl
  constructor
  · intro hbase2
    have h := hbase2 mcqueenCexSet p q Q hQ_bal (mcqueenExactT c)
      (fun _ ↦ by simp [mcqueenExactT]) (fun _ _ _ _ _ _ _ _ ↦ by simp [mcqueenExactT])
    rw [hT_val, hcard3, hod1] at h
    simp only [Nat.cast_ofNat, Nat.cast_one, Real.logb_one, sub_zero] at h
    nlinarith
  · intro hln
    have h := hln mcqueenCexSet p q Q hQ_bal (mcqueenExactT c)
      (fun _ ↦ by simp [mcqueenExactT]) (fun _ _ _ _ _ _ _ _ ↦ by simp [mcqueenExactT])
    rw [hT_val, hcard3, hod1] at h
    simp only [Nat.cast_ofNat, Nat.cast_one, Real.log_one, sub_zero] at h
    nlinarith

end Papers.arxiv_2505_01194
