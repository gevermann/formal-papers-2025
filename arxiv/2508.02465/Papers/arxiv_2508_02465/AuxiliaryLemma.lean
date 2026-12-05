module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Yang Shu, Zixiang Xu, "All
   rectangles exhibit canonical Ramsey property", arXiv:2508.02465,
   https://arxiv.org/abs/2508.02465. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EuclideanRamsey.GallaiRamsey
public import PaperLib.Combinatorics.EuclideanRamsey.Configurations
public import Papers.arxiv_2508_02465.PolygonalBridge

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Combinatorics.Pigeonhole

/-!
# Auxiliary Product Gallai–Ramsey Lemma

Formalization of the key auxiliary product Gallai–Ramsey lemma from Section 2 of Ge--Shu--Xu
(`arXiv:2508.02465`), together with monochromatic line-segment extraction equivalences, the
explicit canonical product instance, and the Type 1 / Type 2 structural classification of
length-`a` segments inside `S.euclidProd (Set.range v)` at `m = ⌈a / b⌉₊`. All results hold
under standard Lean axioms.

## Main declarations

- `isLineSegment_pair`: any pair `{u₁, u₂}` at distance `a > 0` in a pseudometric space satisfies
  `EuclideanGeometry.IsLineSegment a`.
- `hasMonochromaticCopy_lineSegment_iff_exists`,
  `hasMonochromaticCopy_lineSegment_iff_exists_pair`: concrete extraction of monochromatic line
  segments and endpoint pairs from `Set.HasMonochromaticCopy (EuclideanGeometry.lineSegment a)`.
- `aux_product_gallai_ramsey`, `aux_product_gallai_ramsey_dichotomy`,
  `aux_canonical_product_gallai_ramsey`: product Gallai–Ramsey arrow for
  `S.euclidProd (Set.range v)` (for every color count `r : ℕ`), its explicit dichotomy, and the
  canonical `regularSimplex (3 * s + 1) a ×₂ polygonalBridge s a b` instance.
- `isLineSegment_euclidProd_bridge_iff`, `aux_product_gallai_ramsey_bridge_dichotomy`:
  classification of all copies of `EuclideanGeometry.lineSegment a` inside
  `S.euclidProd (Set.range v)` at `m = ⌈a / b⌉₊` into horizontal simplex pairs (Type 1) and
  bridge-endpoint pairs (Type 2).

## Source correspondence

Corresponds to Section 2 of Ge--Shu--Xu (`arXiv:2508.02465`):
- : `aux_product_gallai_ramsey` (generalized from `r ≥ 4` to all `r : ℕ`),
  `aux_product_gallai_ramsey_dichotomy`, `aux_canonical_product_gallai_ramsey`.
- Segment enumeration inside $S_{3m+1}(x) \times B_m(x, y)$:
  `isLineSegment_euclidProd_bridge_iff`, `aux_product_gallai_ramsey_bridge_dichotomy`.
-/

public section

namespace Papers.arxiv_2508_02465

/-! ### 1. Product Distance Helpers and Monochromatic Segment Extraction -/

section SegmentExtraction

private lemma prod_dist_sq {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    (f g : WithLp 2 (E₁ × E₂)) :
    dist f g ^ 2 = dist f.fst g.fst ^ 2 + dist f.snd g.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (p := 2) (by norm_num)]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2, show (1 : ℝ) / 2 = 2⁻¹ by norm_num, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (by positivity)]
  norm_num

private lemma prod_dist_fst {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {a₁ a₂ : E₁} {b : E₂} :
    dist (WithLp.toLp 2 (a₁, b)) (WithLp.toLp 2 (a₂, b)) = dist a₁ a₂ := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, prod_dist_sq]
  change dist a₁ a₂ ^ 2 + dist b b ^ 2 = dist a₁ a₂ ^ 2
  simp

private lemma prod_dist_snd {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {a : E₁} {b₁ b₂ : E₂} :
    dist (WithLp.toLp 2 (a, b₁)) (WithLp.toLp 2 (a, b₂)) = dist b₁ b₂ := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, prod_dist_sq]
  change dist a a ^ 2 + dist b₁ b₂ ^ 2 = dist b₁ b₂ ^ 2
  simp

/-- Any two-point subset `{u₁, u₂}` at distance `a > 0` in an arbitrary pseudometric space is a
line segment of length `a`. -/
theorem isLineSegment_pair {E : Type*} [PseudoMetricSpace E] {a : ℝ}
    (ha : 0 < a) {u₁ u₂ : E} (hu : dist u₁ u₂ = a) :
    EuclideanGeometry.IsLineSegment a ({u₁, u₂} : Set E) := by
  rw [EuclideanGeometry.isLineSegment_iff_isRegularSimplex_two,
    EuclideanGeometry.isRegularSimplex_iff]
  let p : Fin 2 → E := ![u₁, u₂]
  have hne : u₁ ≠ u₂ := fun h ↦ by rw [h, dist_self] at hu; linarith
  refine ⟨ha, p, fun i j hij ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [p, hne, hne.symm] at hij ⊢
  · ext z
    simp only [Set.mem_range, Fin.exists_fin_two, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hu
    · rw [dist_comm]; exact hu
    · exact absurd rfl hij

/-- Characterization of a monochromatic congruent copy of `EuclideanGeometry.lineSegment a` as
an explicit monochromatic line segment subset `L ⊆ S` with `EuclideanGeometry.IsLineSegment a L`
whenever `0 < a`. -/
theorem hasMonochromaticCopy_lineSegment_iff_exists {E α : Type*} [PseudoMetricSpace E]
    {S : Set E} {χ : S → α} {a : ℝ} (ha : 0 < a) :
    Set.HasMonochromaticCopy (EuclideanGeometry.lineSegment a) S χ ↔
      ∃ (c : α) (L : Set E) (hsub : L ⊆ S),
        EuclideanGeometry.IsLineSegment a L ∧ ∀ x (hx : x ∈ L), χ ⟨x, hsub hx⟩ = c := by
  rw [Set.hasMonochromaticCopy_iff]
  refine ⟨fun ⟨c, L, hsub, hcong, hcol⟩ ↦ ?_, fun ⟨c, L, hsub, hseg, hcol⟩ ↦ ?_⟩
  · exact ⟨c, L, hsub, EuclideanGeometry.isLineSegment_iff.mpr ⟨ha, hcong.symm⟩, hcol⟩
  · exact ⟨c, L, hsub, (EuclideanGeometry.isLineSegment_iff.mp hseg).2.symm, hcol⟩

/-- Characterization of a monochromatic congruent copy of `EuclideanGeometry.lineSegment a` via
a monochromatic pair of points `u₁, u₂ ∈ S` at distance `a` (for `0 < a`). -/
theorem hasMonochromaticCopy_lineSegment_iff_exists_pair {E α : Type*} [PseudoMetricSpace E]
    {S : Set E} {χ : S → α} {a : ℝ} (ha : 0 < a) :
    Set.HasMonochromaticCopy (EuclideanGeometry.lineSegment a) S χ ↔
      ∃ (c : α) (u₁ u₂ : E) (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S),
        dist u₁ u₂ = a ∧ χ ⟨u₁, hu₁⟩ = c ∧ χ ⟨u₂, hu₂⟩ = c := by
  rw [hasMonochromaticCopy_lineSegment_iff_exists ha]
  constructor
  · rintro ⟨c, L, hsub, hseg, hcol⟩
    rw [EuclideanGeometry.isLineSegment_iff_isRegularSimplex_two,
      EuclideanGeometry.isRegularSimplex_iff] at hseg
    rcases hseg with ⟨_, p, _, rfl, hp_dist⟩
    have hu₁ : p 0 ∈ S := hsub ⟨0, rfl⟩
    have hu₂ : p 1 ∈ S := hsub ⟨1, rfl⟩
    exact ⟨c, p 0, p 1, hu₁, hu₂, hp_dist 0 1 (by decide), hcol (p 0) ⟨0, rfl⟩,
      hcol (p 1) ⟨1, rfl⟩⟩
  · rintro ⟨c, u₁, u₂, hu₁, hu₂, hdist, h₁, h₂⟩
    refine ⟨c, {u₁, u₂}, ?_, isLineSegment_pair ha hdist, ?_⟩
    · rintro x (rfl | hx)
      · exact hu₁
      · rw [Set.mem_singleton_iff.mp hx]; exact hu₂
    · rintro x (rfl | hx)
      · exact h₁
      · simp only [Set.mem_singleton_iff] at hx; subst hx; exact h₂

end SegmentExtraction

/-! ### 2. Auxiliary Product Gallai–Ramsey Lemma -/

section AuxiliaryLemma

private lemma exists_ne_succ_of_ne_endpoints {α : Type*} {s : ℕ} (f : Fin (s + 1) → α)
    (hf : f 0 ≠ f (Fin.last s)) :
    ∃ i : Fin s, f i.castSucc ≠ f i.succ := by
  by_contra h
  push Not at h
  have hconst : ∀ n : ℕ, ∀ hn : n < s + 1, f ⟨n, hn⟩ = f 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn' : n < s := Nat.lt_of_succ_lt_succ hn
      have hstep := h ⟨n, hn'⟩
      have h1 : (⟨n, hn'⟩ : Fin s).castSucc = ⟨n, Nat.lt_trans hn' (Nat.lt_succ_self s)⟩ :=
        rfl
      have h2 : (⟨n, hn'⟩ : Fin s).succ = ⟨n + 1, hn⟩ := rfl
      rw [h1, h2] at hstep
      exact hstep.symm.trans (ih (Nat.lt_trans hn' (Nat.lt_succ_self s)))
  exact hf (hconst s (Nat.lt_succ_self s)).symm

/-- **Auxiliary Product Gallai–Ramsey Lemma**: for any `(3s + 1)`-vertex regular simplex `S` of
side length `a`, any planar polygonal bridge `v` forming `B_s(a, b)`, and any rectangle `T` of
sides `a` and `b`, every `r`-coloring of `S ×₂ range v` yields either a monochromatic copy of
`lineSegment a` or a rainbow congruent copy of `T`. -/
theorem aux_product_gallai_ramsey {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {r s : ℕ} {a b : ℝ} {S : Set E₁}
    {v : Fin (s + 1) → EuclideanSpace ℝ (Fin 2)} {T : Set E₂}
    (hS : EuclideanGeometry.IsRegularSimplex (3 * s + 1) a S)
    (hv : IsPolygonalBridge s a b v)
    (hT : EuclideanGeometry.IsRectangleOfSides a b T) :
    (S.euclidProd (Set.range v)).EuclideanGallaiArrow r (EuclideanGeometry.lineSegment a) T := by
  classical
  rw [Set.euclideanGallaiArrow_iff]
  intro χ
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hno_mono, hno_rain⟩ := hnot
  obtain ⟨ha, p, _, hp_range, hp_dist⟩ := EuclideanGeometry.isRegularSimplex_iff.mp hS
  have hb : 0 < b := hv.pos_snd
  let pt (k : Fin (3 * s + 1)) (j : Fin (s + 1)) : ↥(S.euclidProd (Set.range v)) :=
    ⟨WithLp.toLp 2 (p k, v j),
      Set.toLp_mem_euclidProd_iff.mpr ⟨hp_range ▸ ⟨k, rfl⟩, ⟨j, rfl⟩⟩⟩
  have hpair_diff : ∀ {k₁ k₂ : Fin (3 * s + 1)} {j : Fin (s + 1)},
      k₁ ≠ k₂ → χ (pt k₁ j) ≠ χ (pt k₂ j) := by
    intro k₁ k₂ j hne heq
    apply hno_mono
    rw [hasMonochromaticCopy_lineSegment_iff_exists_pair ha]
    refine ⟨χ (pt k₁ j), (pt k₁ j).1, (pt k₂ j).1, (pt k₁ j).2, (pt k₂ j).2, ?_, rfl, heq.symm⟩
    rw [show (pt k₁ j).1 = WithLp.toLp 2 (p k₁, v j) from rfl,
      show (pt k₂ j).1 = WithLp.toLp 2 (p k₂, v j) from rfl,
      prod_dist_fst, hp_dist k₁ k₂ hne]
  have h_end : ∀ k : Fin (3 * s + 1), χ (pt k 0) ≠ χ (pt k (Fin.last s)) := by
    intro k heq
    apply hno_mono
    rw [hasMonochromaticCopy_lineSegment_iff_exists_pair ha]
    refine ⟨χ (pt k 0), (pt k 0).1, (pt k (Fin.last s)).1, (pt k 0).2, (pt k (Fin.last s)).2,
      ?_, rfl, heq.symm⟩
    rw [show (pt k 0).1 = WithLp.toLp 2 (p k, v 0) from rfl,
      show (pt k (Fin.last s)).1 = WithLp.toLp 2 (p k, v (Fin.last s)) from rfl,
      prod_dist_snd, hv.dist_endpoints]
  have h_step : ∀ k : Fin (3 * s + 1), ∃ i : Fin s, χ (pt k i.castSucc) ≠ χ (pt k i.succ) :=
    fun k ↦ exists_ne_succ_of_ne_endpoints (fun j ↦ χ (pt k j)) (h_end k)
  let idx : Fin (3 * s + 1) → Fin s := fun k ↦ (h_step k).choose
  have hidx : ∀ k : Fin (3 * s + 1), χ (pt k (idx k).castSucc) ≠ χ (pt k (idx k).succ) :=
    fun k ↦ (h_step k).choose_spec
  have hpig : Fintype.card (Fin s) * 3 < Fintype.card (Fin (3 * s + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card idx hpig
  let A : Finset (Fin (3 * s + 1)) := Finset.univ.filter (fun k ↦ idx k = i)
  have hA_card : 4 ≤ A.card := hi
  have hA_step : ∀ k ∈ A, χ (pt k i.castSucc) ≠ χ (pt k i.succ) := by
    intro k hk
    have hki : idx k = i := (Finset.mem_filter.mp hk).2
    simpa [hki] using hidx k
  obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  let A' : Finset (Fin (3 * s + 1)) := A.erase k₁
  have hA'_card : 3 ≤ A'.card := by
    rw [Finset.card_erase_of_mem hk₁]
    omega
  let c₁ : Fin r := χ (pt k₁ i.castSucc)
  let c₂ : Fin r := χ (pt k₁ i.succ)
  let B₁ : Finset (Fin (3 * s + 1)) := A'.filter (fun k ↦ χ (pt k i.succ) = c₁)
  let B₂ : Finset (Fin (3 * s + 1)) := A'.filter (fun k ↦ χ (pt k i.castSucc) = c₂)
  have hB₁_card : B₁.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu v hv' ↦ ?_
    by_contra huv
    exact hpair_diff huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv').2.symm)
  have hB₂_card : B₂.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu v hv' ↦ ?_
    by_contra huv
    exact hpair_diff huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv').2.symm)
  have hU_card : (B₁ ∪ B₂).card ≤ 2 := (Finset.card_union_le B₁ B₂).trans (by omega)
  have hrem_pos : 0 < (A' \ (B₁ ∪ B₂)).card := by
    have hsub_u : A' ⊆ (A' \ (B₁ ∪ B₂)) ∪ (B₁ ∪ B₂) := fun x hx ↦ by
      by_cases hmem : x ∈ B₁ ∪ B₂
      · exact Finset.mem_union_right _ hmem
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hmem⟩)
    have hle := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hrem_pos
  have hkA' : k ∈ A' := (Finset.mem_sdiff.mp hk).1
  have hk_not : k ∉ B₁ ∪ B₂ := (Finset.mem_sdiff.mp hk).2
  have hk_ne : k ≠ k₁ := Finset.ne_of_mem_erase hkA'
  have hkA : k ∈ A := Finset.mem_of_mem_erase hkA'
  have hc₁_ne : χ (pt k i.succ) ≠ c₁ := by
    intro heq
    exact hk_not (Finset.mem_union_left B₂ (Finset.mem_filter.mpr ⟨hkA', heq⟩))
  have hc₂_ne : χ (pt k i.castSucc) ≠ c₂ := by
    intro heq
    exact hk_not (Finset.mem_union_right B₁ (Finset.mem_filter.mpr ⟨hkA', heq⟩))
  let K' : Set (WithLp 2 (E₁ × EuclideanSpace ℝ (Fin 2))) :=
    ({p k₁, p k} : Set E₁).euclidProd ({v i.castSucc, v i.succ} : Set (EuclideanSpace ℝ (Fin 2)))
  have hK'_sub : K' ⊆ S.euclidProd (Set.range v) := by
    refine Set.euclidProd_mono ?_ ?_
    · rintro x (rfl | hx)
      · exact hp_range ▸ ⟨k₁, rfl⟩
      · rw [Set.mem_singleton_iff.mp hx]; exact hp_range ▸ ⟨k, rfl⟩
    · rintro w (rfl | hw)
      · exact ⟨i.castSucc, rfl⟩
      · rw [Set.mem_singleton_iff.mp hw]; exact ⟨i.succ, rfl⟩
  have hK'_rect : EuclideanGeometry.IsRectangleOfSides a b K' :=
    EuclideanGeometry.isRectangleOfSides_euclidProd_pairs ha hb
      (hp_dist k₁ k hk_ne.symm) (hv.dist_step i)
  have hTK' : T.AreCongruent K' :=
    (EuclideanGeometry.isRectangleOfSides_iff.mp hT).2.2.trans
      (EuclideanGeometry.isRectangleOfSides_iff.mp hK'_rect).2.2.symm
  let pt4 (a' b' : Fin 2) : ↥(S.euclidProd (Set.range v)) :=
    match a', b' with
    | 0, 0 => pt k₁ i.castSucc
    | 0, 1 => pt k₁ i.succ
    | 1, 0 => pt k i.castSucc
    | 1, 1 => pt k i.succ
  have hpt4_inj : ∀ a₁ b₁ a₂ b₂ : Fin 2,
      χ (pt4 a₁ b₁) = χ (pt4 a₂ b₂) → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ hcol
    have hk₁_diff : χ (pt k₁ i.castSucc) ≠ χ (pt k₁ i.succ) := hA_step k₁ hk₁
    have hk_diff : χ (pt k i.castSucc) ≠ χ (pt k i.succ) := hA_step k hkA
    have h0_diff : χ (pt k₁ i.castSucc) ≠ χ (pt k i.castSucc) := hpair_diff hk_ne.symm
    have h1_diff : χ (pt k₁ i.succ) ≠ χ (pt k i.succ) := hpair_diff hk_ne.symm
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp only [pt4] at hcol
    · exact ⟨rfl, rfl⟩
    · exact absurd hcol hk₁_diff
    · exact absurd hcol h0_diff
    · exact absurd hcol.symm hc₁_ne
    · exact absurd hcol.symm hk₁_diff
    · exact ⟨rfl, rfl⟩
    · exact absurd hcol.symm hc₂_ne
    · exact absurd hcol h1_diff
    · exact absurd hcol.symm h0_diff
    · exact absurd hcol hc₂_ne
    · exact ⟨rfl, rfl⟩
    · exact absurd hcol hk_diff
    · exact absurd hcol hc₁_ne
    · exact absurd hcol.symm h1_diff
    · exact absurd hcol.symm hk_diff
    · exact ⟨rfl, rfl⟩
  have hmem_pt4 : ∀ z : K', ∃ a' b' : Fin 2, (⟨z.1, hK'_sub z.2⟩ : _) = pt4 a' b' := by
    rintro ⟨z, hz⟩
    obtain ⟨hz1, hz2⟩ := Set.mem_euclidProd_iff.mp hz
    have hzp : z = WithLp.toLp 2 ((WithLp.equiv 2 _ z).1, (WithLp.equiv 2 _ z).2) :=
      ((WithLp.equiv 2 _).symm_apply_apply z).symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
    rcases hz1 with hz1 | hz1 <;> rcases hz2 with hz2 | hz2
    · refine ⟨0, 0, Subtype.ext ?_⟩
      change z = WithLp.toLp 2 (p k₁, v i.castSucc); rw [hzp, hz1, hz2]
    · refine ⟨0, 1, Subtype.ext ?_⟩
      change z = WithLp.toLp 2 (p k₁, v i.succ); rw [hzp, hz1, hz2]
    · refine ⟨1, 0, Subtype.ext ?_⟩
      change z = WithLp.toLp 2 (p k, v i.castSucc); rw [hzp, hz1, hz2]
    · refine ⟨1, 1, Subtype.ext ?_⟩
      change z = WithLp.toLp 2 (p k, v i.succ); rw [hzp, hz1, hz2]
  apply hno_rain
  refine Set.hasRainbowCopy_iff.mpr ⟨K', hK'_sub, hTK', fun x y hxy ↦ ?_⟩
  dsimp only at hxy
  obtain ⟨ax, bx, hxq⟩ := hmem_pt4 x
  obtain ⟨ay, by_, hyq⟩ := hmem_pt4 y
  rw [hxq, hyq] at hxy
  obtain ⟨rfl, rfl⟩ := hpt4_inj ax bx ay by_ hxy
  exact Subtype.ext (congrArg (fun u : ↥(S.euclidProd (Set.range v)) ↦ u.1) (hxq.trans hyq.symm))

/-- Explicit dichotomy form of `aux_product_gallai_ramsey`: every `r`-coloring of
`S.euclidProd (Set.range v)` produces either a monochromatic line segment `L ⊆ S.euclidProd
(Set.range v)` of length `a` or a rainbow congruent copy of `T`. -/
theorem aux_product_gallai_ramsey_dichotomy {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {r s : ℕ} {a b : ℝ} {S : Set E₁}
    {v : Fin (s + 1) → EuclideanSpace ℝ (Fin 2)} {T : Set E₂}
    (hS : EuclideanGeometry.IsRegularSimplex (3 * s + 1) a S)
    (hv : IsPolygonalBridge s a b v)
    (hT : EuclideanGeometry.IsRectangleOfSides a b T)
    (χ : ↥(S.euclidProd (Set.range v)) → Fin r) :
    (∃ (L : Set (WithLp 2 (E₁ × EuclideanSpace ℝ (Fin 2))))
        (hsub : L ⊆ S.euclidProd (Set.range v)),
      EuclideanGeometry.IsLineSegment a L ∧
        ∃ c : Fin r, ∀ x (hx : x ∈ L), χ ⟨x, hsub hx⟩ = c) ∨
    Set.HasRainbowCopy T (S.euclidProd (Set.range v)) χ := by
  rcases Set.euclideanGallaiArrow_iff.mp (aux_product_gallai_ramsey hS hv hT) χ with
    hmono | hrain
  · obtain ⟨c, L, hsub, hseg, hcol⟩ :=
      (hasMonochromaticCopy_lineSegment_iff_exists hv.pos_fst).mp hmono
    exact Or.inl ⟨L, hsub, hseg, c, hcol⟩
  · exact Or.inr hrain

/-- Canonical realization of `aux_product_gallai_ramsey` using `EuclideanGeometry.regularSimplex`,
`polygonalBridge`, and `EuclideanGeometry.rectangle`. -/
theorem aux_canonical_product_gallai_ramsey
    {r s : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : max 2 ⌈a / b⌉₊ ≤ s) :
    ((EuclideanGeometry.regularSimplex (3 * s + 1) a).euclidProd
      (polygonalBridge s a b)).EuclideanGallaiArrow r
        (EuclideanGeometry.lineSegment a) (EuclideanGeometry.rectangle a b) := by
  rw [polygonalBridge_def]
  exact aux_product_gallai_ramsey
    (EuclideanGeometry.isRegularSimplex_regularSimplex ha)
    (isPolygonalBridge_polygonalBridgePoint ha hb hs)
    (EuclideanGeometry.isRectangleOfSides_iff.mpr ⟨ha, hb, Set.AreCongruent.refl _⟩)

end AuxiliaryLemma

/-! ### 3. Type 1 / Type 2 Segment Classification at `m = ⌈a / b⌉₊` -/

section SegmentClassification

private lemma dist_eq_of_isRegularSimplex {E : Type*} [PseudoMetricSpace E]
    {n : ℕ} {a : ℝ} {S : Set E} (hS : EuclideanGeometry.IsRegularSimplex n a S)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hne : x₁ ≠ x₂) :
    dist x₁ x₂ = a := by
  obtain ⟨_, p, _, hp_range, hp_dist⟩ := EuclideanGeometry.isRegularSimplex_iff.mp hS
  rw [← hp_range] at hx₁ hx₂
  rcases hx₁ with ⟨i, rfl⟩
  rcases hx₂ with ⟨j, rfl⟩
  exact hp_dist i j fun hij ↦ hne (congrArg p hij)

/-- When `m = ⌈a / b⌉₊`, every line segment `L ⊆ S.euclidProd (Set.range v)` of length `a` is
either a horizontal simplex pair `{toLp 2 (a₁, w), toLp 2 (a₂, w)}` with `a₁, a₂ ∈ S`,
`a₁ ≠ a₂`, `w ∈ Set.range v` (Type 1), or a vertical bridge-endpoint pair
`{toLp 2 (x, v 0), toLp 2 (x, v (Fin.last m))}` with `x ∈ S` (Type 2). -/
theorem isLineSegment_euclidProd_bridge_iff {E₁ : Type*} [PseudoMetricSpace E₁]
    {n m : ℕ} {a b : ℝ} {S : Set E₁}
    {v : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)}
    (hS : EuclideanGeometry.IsRegularSimplex n a S)
    (hv : IsPolygonalBridge m a b v)
    (hm : m = ⌈a / b⌉₊)
    (L : Set (WithLp 2 (E₁ × EuclideanSpace ℝ (Fin 2)))) :
    (L ⊆ S.euclidProd (Set.range v) ∧ EuclideanGeometry.IsLineSegment a L) ↔
      (∃ a₁ ∈ S, ∃ a₂ ∈ S, a₁ ≠ a₂ ∧ ∃ w ∈ Set.range v,
        L = {WithLp.toLp 2 (a₁, w), WithLp.toLp 2 (a₂, w)}) ∨
      (∃ x ∈ S, L = {WithLp.toLp 2 (x, v 0), WithLp.toLp 2 (x, v (Fin.last m))}) := by
  constructor
  · rintro ⟨hsub, hseg⟩
    rw [EuclideanGeometry.isLineSegment_iff_isRegularSimplex_two,
      EuclideanGeometry.isRegularSimplex_iff] at hseg
    obtain ⟨ha, q, _, hq_range, hq_dist⟩ := hseg
    have hL_pair : L = {q 0, q 1} := by
      ext z
      simp only [← hq_range, Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    have hq0L : q 0 ∈ L := hq_range ▸ Set.mem_range_self 0
    have hq1L : q 1 ∈ L := hq_range ▸ Set.mem_range_self 1
    have hq0_mem := Set.mem_euclidProd_iff.mp (hsub hq0L)
    have hq1_mem := Set.mem_euclidProd_iff.mp (hsub hq1L)
    let x₁ := (WithLp.equiv 2 _ (q 0)).1
    let w₁ := (WithLp.equiv 2 _ (q 0)).2
    let x₂ := (WithLp.equiv 2 _ (q 1)).1
    let w₂ := (WithLp.equiv 2 _ (q 1)).2
    have hq0_eq : q 0 = WithLp.toLp 2 (x₁, w₁) := ((WithLp.equiv 2 _).symm_apply_apply (q 0)).symm
    have hq1_eq : q 1 = WithLp.toLp 2 (x₂, w₂) := ((WithLp.equiv 2 _).symm_apply_apply (q 1)).symm
    have hx₁ : x₁ ∈ S := hq0_mem.1
    have hw₁ : w₁ ∈ Set.range v := hq0_mem.2
    have hx₂ : x₂ ∈ S := hq1_mem.1
    have hw₂ : w₂ ∈ Set.range v := hq1_mem.2
    have hdist_sq : dist x₁ x₂ ^ 2 + dist w₁ w₂ ^ 2 = a ^ 2 := by
      have h01 : dist (q 0) (q 1) = a := hq_dist 0 1 (by decide)
      rw [← h01, prod_dist_sq]
      rfl
    by_cases hx_eq : x₁ = x₂
    · have hdx : dist x₁ x₂ = 0 := by rw [hx_eq, dist_self]
      have hdw : dist w₁ w₂ = a := by
        rw [hdx, zero_pow two_ne_zero, zero_add] at hdist_sq
        exact (sq_eq_sq₀ dist_nonneg ha.le).mp hdist_sq
      obtain ⟨i, hi⟩ := hw₁
      obtain ⟨j, hj⟩ := hw₂
      have hij_dist : dist (v i) (v j) = a := by rwa [hi, hj]
      have hij_ne : i ≠ j := fun h ↦ by rw [h, dist_self] at hij_dist; linarith
      rcases lt_or_gt_of_ne hij_ne with hij | hji
      · obtain ⟨rfl, rfl⟩ := (hv.dist_eq_iff hm hij).mp hij_dist
        refine Or.inr ⟨x₁, hx₁, ?_⟩
        rw [hL_pair, hq0_eq, hq1_eq, ← hx_eq, ← hi, ← hj]
      · have hji_dist : dist (v j) (v i) = a := by rw [dist_comm]; exact hij_dist
        obtain ⟨rfl, rfl⟩ := (hv.dist_eq_iff hm hji).mp hji_dist
        refine Or.inr ⟨x₁, hx₁, ?_⟩
        rw [hL_pair, Set.pair_comm, hq0_eq, hq1_eq, ← hx_eq, ← hi, ← hj]
    · have hdx : dist x₁ x₂ = a := dist_eq_of_isRegularSimplex hS hx₁ hx₂ hx_eq
      have hdw0 : dist w₁ w₂ = 0 := by
        rw [hdx] at hdist_sq
        have hsq0 : dist w₁ w₂ ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hsq0
      have hw_eq : w₁ = w₂ := dist_eq_zero.mp hdw0
      refine Or.inl ⟨x₁, hx₁, x₂, hx₂, hx_eq, w₁, hw₁, ?_⟩
      rw [hL_pair, hq0_eq, hq1_eq, hw_eq]
  · rintro (⟨a₁, ha₁, a₂, ha₂, hne, w, hw, rfl⟩ | ⟨x, hx, rfl⟩)
    · refine ⟨?_, isLineSegment_pair hv.pos_fst ?_⟩
      · rintro z (rfl | hz)
        · exact Set.toLp_mem_euclidProd_iff.mpr ⟨ha₁, hw⟩
        · rw [Set.mem_singleton_iff.mp hz]
          exact Set.toLp_mem_euclidProd_iff.mpr ⟨ha₂, hw⟩
      · rw [prod_dist_fst, dist_eq_of_isRegularSimplex hS ha₁ ha₂ hne]
    · refine ⟨?_, isLineSegment_pair hv.pos_fst ?_⟩
      · rintro z (rfl | hz)
        · exact Set.toLp_mem_euclidProd_iff.mpr ⟨hx, ⟨0, rfl⟩⟩
        · rw [Set.mem_singleton_iff.mp hz]
          exact Set.toLp_mem_euclidProd_iff.mpr ⟨hx, ⟨Fin.last m, rfl⟩⟩
      · rw [prod_dist_snd, hv.dist_endpoints]

/-- Structured dichotomy at `m = ⌈a / b⌉₊`: every `r`-coloring of `S.euclidProd (Set.range v)`
admits either a Type 1 monochromatic horizontal pair `{toLp 2 (a₁, w), toLp 2 (a₂, w)}`, a Type 2
monochromatic endpoint pair `{toLp 2 (x, v 0), toLp 2 (x, v (Fin.last m))}`, or a rainbow
congruent copy of `T`. -/
theorem aux_product_gallai_ramsey_bridge_dichotomy {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {r m : ℕ} {a b : ℝ} {S : Set E₁}
    {v : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)} {T : Set E₂}
    (hS : EuclideanGeometry.IsRegularSimplex (3 * m + 1) a S)
    (hv : IsPolygonalBridge m a b v)
    (hm : m = ⌈a / b⌉₊)
    (hT : EuclideanGeometry.IsRectangleOfSides a b T)
    (χ : ↥(S.euclidProd (Set.range v)) → Fin r) :
    (∃ (c : Fin r) (a₁ : E₁) (ha₁ : a₁ ∈ S) (a₂ : E₁) (ha₂ : a₂ ∈ S) (_ : a₁ ≠ a₂)
        (w : EuclideanSpace ℝ (Fin 2)) (hw : w ∈ Set.range v),
      χ ⟨WithLp.toLp 2 (a₁, w), Set.toLp_mem_euclidProd_iff.mpr ⟨ha₁, hw⟩⟩ = c ∧
      χ ⟨WithLp.toLp 2 (a₂, w), Set.toLp_mem_euclidProd_iff.mpr ⟨ha₂, hw⟩⟩ = c) ∨
    (∃ (c : Fin r) (x : E₁) (hx : x ∈ S),
      χ ⟨WithLp.toLp 2 (x, v 0), Set.toLp_mem_euclidProd_iff.mpr ⟨hx, ⟨0, rfl⟩⟩⟩ = c ∧
      χ ⟨WithLp.toLp 2 (x, v (Fin.last m)),
          Set.toLp_mem_euclidProd_iff.mpr ⟨hx, ⟨Fin.last m, rfl⟩⟩⟩ = c) ∨
    Set.HasRainbowCopy T (S.euclidProd (Set.range v)) χ := by
  rcases aux_product_gallai_ramsey_dichotomy hS hv hT χ with
    ⟨L, hsub, hseg, c, hcol⟩ | hrain
  · rcases (isLineSegment_euclidProd_bridge_iff hS hv hm L).mp ⟨hsub, hseg⟩ with
      ⟨a₁, ha₁, a₂, ha₂, hne, w, hw, rfl⟩ | ⟨x, hx, rfl⟩
    · refine Or.inl ⟨c, a₁, ha₁, a₂, ha₂, hne, w, hw, ?_, ?_⟩
      · exact hcol _ (Or.inl rfl)
      · exact hcol _ (Or.inr rfl)
    · refine Or.inr (Or.inl ⟨c, x, hx, ?_, ?_⟩)
      · exact hcol _ (Or.inl rfl)
      · exact hcol _ (Or.inr rfl)
  · exact Or.inr (Or.inr hrain)

end SegmentClassification

end Papers.arxiv_2508_02465
