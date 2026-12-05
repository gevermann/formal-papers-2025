module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Martínez-Montejano, Héctor Méndez,
   Yajaida N. Velázquez-Inzunza, "The hyperspace {\omega}(f) when f is a transitive dendrite
   mapping", arXiv:2502.02778, https://arxiv.org/abs/2502.02778v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02778.ExampleRetract

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Mixing Dendrite Map $f : D_\infty \to D_\infty$ and Continuity

This module defines the symbolic action `fItin`, infinite shift `fInfSeq`, and planar map
`fMap : DInfty → DInfty` from Section~4 of `arXiv:2502.02778`
(`main.tex:414-465, 518-526`), together with the right-inverse
shift map `shiftOne` and the proof of continuity `continuous_fMap` via uniform approximation by
`fMap ∘ retract (k + 2) (2 ^ k)`.

## Main declarations

- `Papers.arxiv_2502_02778.fInfSeq`, `Papers.arxiv_2502_02778.fItin`,
  `Papers.arxiv_2502_02778.fMap`: itinerary action and self-map $f$ on $D_\infty$.
- `Papers.arxiv_2502_02778.shiftOneInfSeq`, `Papers.arxiv_2502_02778.shiftOneItin`,
  `Papers.arxiv_2502_02778.shiftOne`, `Papers.arxiv_2502_02778.fMap_shiftOne`,
  `Papers.arxiv_2502_02778.shiftOne_injective`: right-inverse shift `n ↦ n + 1`.
- `Papers.arxiv_2502_02778.dist_fMap_retract_le`, `Papers.arxiv_2502_02778.continuous_fMap`:
  uniform retraction bound and continuity of `fMap`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Definition of $f$ on finite and infinite itineraries (`main.tex:414-465, 518-526`):
  `Papers.arxiv_2502_02778.fInfSeq`, `Papers.arxiv_2502_02778.fItin`,
  `Papers.arxiv_2502_02778.fMap`, `Papers.arxiv_2502_02778.continuous_fMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Filter Topology TopologicalSpace

section MapDefinition

/-- Shift operation on infinite coordinate sequences `σ : ℕ → ℕ × ℕ` defining $f$ on
$D_\infty \setminus \bigcup_{n=1}^\infty D_n$ (`main.tex:518-526`). -/
def fInfSeq (σ : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 =>
    match (σ 0).1 with
    | 0 => ((σ 1).1 + dyadicExp (σ 0).2, (σ 1).2)
    | n + 1 => (n, (σ 0).2)
  | k + 1 =>
    match (σ 0).1 with
    | 0 => σ (k + 2)
    | _ + 1 => σ (k + 1)

lemma fInfSeq_zero_of_zero {σ : ℕ → ℕ × ℕ} (h0 : (σ 0).1 = 0) :
    fInfSeq σ 0 = ((σ 1).1 + dyadicExp (σ 0).2, (σ 1).2) := by
  simp [fInfSeq, h0]

lemma fInfSeq_succ_of_zero {σ : ℕ → ℕ × ℕ} (h0 : (σ 0).1 = 0) (k : ℕ) :
    fInfSeq σ (k + 1) = σ (k + 2) := by
  simp [fInfSeq, h0]

lemma fInfSeq_zero_of_succ {σ : ℕ → ℕ × ℕ} {n : ℕ} (h0 : (σ 0).1 = n + 1) :
    fInfSeq σ 0 = (n, (σ 0).2) := by
  simp [fInfSeq, h0]

lemma fInfSeq_succ_of_succ {σ : ℕ → ℕ × ℕ} {n : ℕ} (h0 : (σ 0).1 = n + 1) (k : ℕ) :
    fInfSeq σ (k + 1) = σ (k + 1) := by
  simp [fInfSeq, h0]

/-- Symbolic action of $f$ on `DendriteItin` (`main.tex:414-465, 518-526`). -/
def fItin : DendriteItin → DendriteItin
  | .origin => .origin
  | .fin [] 0 _ => .origin
  | .fin [] (n + 1) r => .fin [] n r
  | .fin [(0, i)] m r => .fin [] (m + dyadicExp i) r
  | .fin ((0, i) :: (m, j) :: rest) k r => .fin ((m + dyadicExp i, j) :: rest) k r
  | .fin ((n + 1, i) :: rest) k r => .fin ((n, i) :: rest) k r
  | .inf σ => .inf (fInfSeq σ)

@[simp]
lemma fItin_origin : fItin .origin = .origin := by
  rw [fItin]

@[simp]
lemma fItin_fin_nil_zero (r : Set.Ioc (0 : ℝ) 1) : fItin (.fin [] 0 r) = .origin := by
  rw [fItin]

@[simp]
lemma fItin_fin_nil_succ (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    fItin (.fin [] (n + 1) r) = .fin [] n r := by
  rw [fItin]

@[simp]
lemma fItin_fin_singleton_zero (i m : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    fItin (.fin [(0, i)] m r) = .fin [] (m + dyadicExp i) r := by
  rw [fItin]

@[simp]
lemma fItin_fin_cons_zero_cons (i m j : ℕ) (rest : List (ℕ × ℕ)) (k : ℕ)
    (r : Set.Ioc (0 : ℝ) 1) :
    fItin (.fin ((0, i) :: (m, j) :: rest) k r) =
      .fin ((m + dyadicExp i, j) :: rest) k r := by
  rw [fItin]

@[simp]
lemma fItin_fin_cons_succ (n i : ℕ) (rest : List (ℕ × ℕ)) (k : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    fItin (.fin ((n + 1, i) :: rest) k r) = .fin ((n, i) :: rest) k r := by
  rw [fItin]

@[simp]
lemma fItin_inf (σ : ℕ → ℕ × ℕ) : fItin (.inf σ) = .inf (fInfSeq σ) := by
  rw [fItin]

/-- The transitive/mixing dendrite self-map $f : D_\infty \to D_\infty$ (`main.tex:414-526`). -/
noncomputable def fMap (x : DInfty) : DInfty :=
  itinEquiv (fItin (itinEquiv.symm x))

lemma fMap_def (x : DInfty) : fMap x = itinEquiv (fItin (itinEquiv.symm x)) := by
  unfold fMap; rfl

@[simp]
lemma fMap_itinEquiv (ι : DendriteItin) : fMap (itinEquiv ι) = itinEquiv (fItin ι) := by
  rw [fMap_def, Equiv.symm_apply_apply]

@[simp]
lemma fMap_originPt : fMap originPt = originPt := by
  rw [← itinEquiv_origin_eq, fMap_itinEquiv, fItin_origin]

/-- Right-inverse itinerary shift adding `1` to the first beam coordinate. -/
def shiftOneInfSeq (σ : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => ((σ 0).1 + 1, (σ 0).2)
  | k + 1 => σ (k + 1)

lemma shiftOneInfSeq_zero (σ : ℕ → ℕ × ℕ) :
    shiftOneInfSeq σ 0 = ((σ 0).1 + 1, (σ 0).2) := by
  rw [shiftOneInfSeq]

lemma shiftOneInfSeq_succ (σ : ℕ → ℕ × ℕ) (k : ℕ) :
    shiftOneInfSeq σ (k + 1) = σ (k + 1) := by
  rw [shiftOneInfSeq]

/-- Symbolic right-inverse shift on `DendriteItin` incrementing the leading beam index. -/
def shiftOneItin : DendriteItin → DendriteItin
  | .origin => .origin
  | .fin [] n r => .fin [] (n + 1) r
  | .fin ((n₀, i₀) :: rest) n r => .fin ((n₀ + 1, i₀) :: rest) n r
  | .inf σ => .inf (shiftOneInfSeq σ)

@[simp]
lemma shiftOneItin_origin : shiftOneItin .origin = .origin := by
  rw [shiftOneItin]

@[simp]
lemma shiftOneItin_fin_nil (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    shiftOneItin (.fin [] n r) = .fin [] (n + 1) r := by
  rw [shiftOneItin]

@[simp]
lemma shiftOneItin_fin_cons (n₀ i₀ : ℕ) (rest : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    shiftOneItin (.fin ((n₀, i₀) :: rest) n r) = .fin ((n₀ + 1, i₀) :: rest) n r := by
  rw [shiftOneItin]

@[simp]
lemma shiftOneItin_inf (σ : ℕ → ℕ × ℕ) : shiftOneItin (.inf σ) = .inf (shiftOneInfSeq σ) := by
  rw [shiftOneItin]

/-- Shift self-map on $D_\infty$ sending first beam index `n ↦ n + 1`. -/
noncomputable def shiftOne (x : DInfty) : DInfty :=
  itinEquiv (shiftOneItin (itinEquiv.symm x))

lemma shiftOne_def (x : DInfty) : shiftOne x = itinEquiv (shiftOneItin (itinEquiv.symm x)) := by
  unfold shiftOne; rfl

@[simp]
lemma shiftOne_itinEquiv (ι : DendriteItin) :
    shiftOne (itinEquiv ι) = itinEquiv (shiftOneItin ι) := by
  rw [shiftOne_def, Equiv.symm_apply_apply]

@[simp]
lemma shiftOne_originPt : shiftOne originPt = originPt := by
  rw [← itinEquiv_origin_eq, shiftOne_itinEquiv, shiftOneItin_origin]

@[simp]
lemma fInfSeq_shiftOneInfSeq (σ : ℕ → ℕ × ℕ) : fInfSeq (shiftOneInfSeq σ) = σ := by
  funext k
  have h0 : (shiftOneInfSeq σ 0).1 = (σ 0).1 + 1 := by rw [shiftOneInfSeq_zero]
  cases k with
  | zero =>
    rw [fInfSeq_zero_of_succ h0, shiftOneInfSeq_zero]
  | succ k =>
    rw [fInfSeq_succ_of_succ h0, shiftOneInfSeq_succ]

@[simp]
lemma fItin_shiftOneItin (ι : DendriteItin) : fItin (shiftOneItin ι) = ι := by
  cases ι with
  | origin => simp
  | fin p n r =>
    cases p with
    | nil => simp
    | cons a rest => rcases a with ⟨n₀, i₀⟩; simp
  | inf σ => simp

@[simp]
lemma fMap_shiftOne (x : DInfty) : fMap (shiftOne x) = x := by
  obtain ⟨ι, rfl⟩ := itinEquiv.surjective x
  rw [shiftOne_itinEquiv, fMap_itinEquiv, fItin_shiftOneItin]

lemma shiftOne_injective : Function.Injective shiftOne :=
  Function.LeftInverse.injective fMap_shiftOne

end MapDefinition

section PrefixAndRetractContinuity

lemma continuousOn_finset_biUnion_of_isClosed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {ι : Type*} (s : Finset ι)
    {F : ι → Set X} (hFc : ∀ i ∈ s, IsClosed (F i)) (hFf : ∀ i ∈ s, ContinuousOn f (F i)) :
    ContinuousOn f (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    have heq : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by
      ext x
      simp only [mem_iUnion, Finset.mem_insert, exists_prop, mem_union]
      exact ⟨fun ⟨i, hi, hxi⟩ ↦ hi.elim (fun h ↦ Or.inl (h ▸ hxi)) (fun h ↦ Or.inr ⟨i, h, hxi⟩),
        fun h ↦ h.elim (fun ha ↦ ⟨a, Or.inl rfl, ha⟩) fun ⟨i, hi, hxi⟩ ↦ ⟨i, Or.inr hi, hxi⟩⟩
    rw [heq]
    have hFs_closed : IsClosed (⋃ i ∈ s, F i) :=
      s.finite_toSet.isClosed_biUnion fun i hi ↦ hFc i (Finset.mem_insert_of_mem hi)
    exact ContinuousOn.union_of_isClosed (hFf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hFc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hFf i (Finset.mem_insert_of_mem hi)))
      (hFc a (Finset.mem_insert_self a s)) hFs_closed

/-- Normalized coordinate along `(beamAt p n)` relative to its base and unit direction. -/
noncomputable def beamCoord (p : List (ℕ × ℕ)) (n : ℕ) (x : DInfty) : ℝ :=
  inner ℝ (x.1 - (beamAt p n).base) (beamAt p n).dir / (beamAt p n).len

lemma continuous_beamCoord (p : List (ℕ × ℕ)) (n : ℕ) : Continuous (beamCoord p n) := by
  change Continuous fun x : DInfty ↦
    inner ℝ (x.1 - (beamAt p n).base) (beamAt p n).dir / (beamAt p n).len
  exact (((continuous_subtype_val.sub continuous_const).inner continuous_const).div_const _)

lemma beamCoord_point (p : List (ℕ × ℕ)) (n : ℕ) {x : DInfty} {t : ℝ}
    (hx : x.1 = (beamAt p n).point t) : beamCoord p n x = t := by
  rw [beamCoord, hx, Beam.point_def, add_sub_cancel_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, (beamAt p n).dir_unit, one_pow, mul_one,
    mul_div_cancel_right₀ t (beamAt p n).len_pos.ne']

lemma fItin_itinOfStarCenter_cons_succ (n i : ℕ) (rest : List (ℕ × ℕ)) :
    fItin (itinOfStarCenter ((n + 1, i) :: rest)) = itinOfStarCenter ((n, i) :: rest) := by
  induction rest using List.reverseRecOn with
  | nil =>
    rw [← List.nil_append [(n + 1, i)], itinOfStarCenter_append_singleton,
      ← List.nil_append [(n, i)], itinOfStarCenter_append_singleton, fItin_fin_nil_succ]
  | append_singleton q a _ =>
    rcases a with ⟨m, j⟩
    have h1 : (n + 1, i) :: (q ++ [(m, j)]) = ((n + 1, i) :: q) ++ [(m, j)] := rfl
    have h2 : (n, i) :: (q ++ [(m, j)]) = ((n, i) :: q) ++ [(m, j)] := rfl
    rw [h1, itinOfStarCenter_append_singleton, h2, itinOfStarCenter_append_singleton,
      fItin_fin_cons_succ]

lemma fItin_itinOfStarCenter_cons_zero_cons (i m j : ℕ) (rest : List (ℕ × ℕ)) :
    fItin (itinOfStarCenter ((0, i) :: (m, j) :: rest)) =
      itinOfStarCenter ((m + dyadicExp i, j) :: rest) := by
  induction rest using List.reverseRecOn with
  | nil =>
    have h1 : [(0, i), (m, j)] = [(0, i)] ++ [(m, j)] := rfl
    rw [h1, itinOfStarCenter_append_singleton, fItin_fin_singleton_zero,
      ← List.nil_append [(m + dyadicExp i, j)], itinOfStarCenter_append_singleton]
  | append_singleton q a _ =>
    rcases a with ⟨k, s⟩
    have h1 : (0, i) :: (m, j) :: (q ++ [(k, s)]) = ((0, i) :: (m, j) :: q) ++ [(k, s)] := rfl
    have h2 : (m + dyadicExp i, j) :: (q ++ [(k, s)]) =
        ((m + dyadicExp i, j) :: q) ++ [(k, s)] := rfl
    rw [h1, itinOfStarCenter_append_singleton, h2, itinOfStarCenter_append_singleton,
      fItin_fin_cons_zero_cons]

lemma shiftOneItin_itinOfStarCenter_nil (n i : ℕ) :
    shiftOneItin (itinOfStarCenter [(n, i)]) = itinOfStarCenter [(n + 1, i)] := by
  rw [← List.nil_append [(n, i)], itinOfStarCenter_append_singleton,
    ← List.nil_append [(n + 1, i)], itinOfStarCenter_append_singleton, shiftOneItin_fin_nil]

lemma shiftOneItin_itinOfStarCenter_cons (n₀ i₀ : ℕ) (tl : List (ℕ × ℕ)) (htl : tl ≠ []) :
    shiftOneItin (itinOfStarCenter ((n₀, i₀) :: tl)) =
      itinOfStarCenter ((n₀ + 1, i₀) :: tl) := by
  have htl_eq : tl = tl.dropLast ++ [tl.getLast htl] := (List.dropLast_append_getLast htl).symm
  rcases ha : tl.getLast htl with ⟨m, j⟩
  have h1 : (n₀, i₀) :: tl = ((n₀, i₀) :: tl.dropLast) ++ [(m, j)] := by
    conv_lhs => rw [htl_eq, ha]
    rfl
  have h2 : (n₀ + 1, i₀) :: tl = ((n₀ + 1, i₀) :: tl.dropLast) ++ [(m, j)] := by
    conv_lhs => rw [htl_eq, ha]
    rfl
  rw [h1, itinOfStarCenter_append_singleton, h2, itinOfStarCenter_append_singleton,
    shiftOneItin_fin_cons]

lemma continuousOn_fMap_segment (p : List (ℕ × ℕ)) (n : ℕ) :
    ContinuousOn fMap (Subtype.val ⁻¹' (beamAt p n).segment) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have hpoint_eq : ∀ {q : List (ℕ × ℕ)} {m : ℕ}
      (h : ∀ x : DInfty, x.1 ∈ (beamAt p n).segment →
        (fMap x).1 = (beamAt q m).point (beamCoord p n x)),
      ContinuousOn (Subtype.val ∘ fMap) (Subtype.val ⁻¹' (beamAt p n).segment) := by
    intro q m h
    exact (((beamAt q m).continuous_point.comp (continuous_beamCoord p n)).continuousOn).congr
      (fun x hx ↦ h x hx)
  cases p with
  | nil =>
    cases n with
    | zero =>
      refine (continuousOn_const (c := (0 : Plane))).congr fun x hx ↦ ?_
      obtain ⟨t, ht, htx⟩ := (beamAt [] 0).mem_segment_iff_exists.mp hx
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [(beamAt [] 0).point_zero, beamAt_base_eq_starCenter, starCenter_nil] at htx
        have hx0 : x = originPt := Subtype.ext (htx.symm.trans originPt_coe.symm)
        simp [hx0, originPt_coe]
      · have hxi : x = itinEquiv (.fin [] 0 ⟨t, ht0, ht.2⟩) :=
          Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact htx.symm)
        simp [hxi, originPt_coe]
    | succ m =>
      refine hpoint_eq (q := []) (m := m) fun x hx ↦ ?_
      obtain ⟨t, ht, htx⟩ := (beamAt [] (m + 1)).mem_segment_iff_exists.mp hx
      rw [beamCoord_point [] (m + 1) htx.symm]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [(beamAt [] (m + 1)).point_zero, beamAt_base_eq_starCenter, starCenter_nil] at htx
        have hx0 : x = originPt := Subtype.ext (htx.symm.trans originPt_coe.symm)
        rw [hx0, fMap_originPt, originPt_coe, (beamAt [] m).point_zero,
          beamAt_base_eq_starCenter, starCenter_nil]
      · have hxi : x = itinEquiv (.fin [] (m + 1) ⟨t, ht0, ht.2⟩) :=
          Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact htx.symm)
        rw [hxi, fMap_itinEquiv, fItin_fin_nil_succ, coe_itinEquiv, evalItin_fin]
  | cons a rest =>
    rcases a with ⟨n₀, i₀⟩
    cases n₀ with
    | zero =>
      cases rest with
      | nil =>
        refine hpoint_eq (q := []) (m := n + dyadicExp i₀) fun x hx ↦ ?_
        obtain ⟨t, ht, htx⟩ := (beamAt [(0, i₀)] n).mem_segment_iff_exists.mp hx
        rw [beamCoord_point [(0, i₀)] n htx.symm]
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [(beamAt [(0, i₀)] n).point_zero, beamAt_base_eq_starCenter] at htx
          have hxi : x = itinEquiv (itinOfStarCenter [(0, i₀)]) :=
            Subtype.ext (htx.symm.trans (coe_itinOfStarCenter _).symm)
          rw [hxi, ← List.nil_append [(0, i₀)], itinOfStarCenter_append_singleton, fMap_itinEquiv,
            fItin_fin_nil_zero, coe_itinEquiv, evalItin_origin,
            (beamAt [] (n + dyadicExp i₀)).point_zero, beamAt_base_eq_starCenter, starCenter_nil]
        · have hxi : x = itinEquiv (.fin [(0, i₀)] n ⟨t, ht0, ht.2⟩) :=
            Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact htx.symm)
          rw [hxi, fMap_itinEquiv, fItin_fin_singleton_zero, coe_itinEquiv, evalItin_fin]
      | cons b rest' =>
        rcases b with ⟨m, j⟩
        refine hpoint_eq (q := (m + dyadicExp i₀, j) :: rest') (m := n) fun x hx ↦ ?_
        obtain ⟨t, ht, htx⟩ :=
          (beamAt ((0, i₀) :: (m, j) :: rest') n).mem_segment_iff_exists.mp hx
        rw [beamCoord_point ((0, i₀) :: (m, j) :: rest') n htx.symm]
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [(beamAt _ n).point_zero, beamAt_base_eq_starCenter] at htx
          have hxi : x = itinEquiv (itinOfStarCenter ((0, i₀) :: (m, j) :: rest')) :=
            Subtype.ext (htx.symm.trans (coe_itinOfStarCenter _).symm)
          rw [hxi, fMap_itinEquiv, fItin_itinOfStarCenter_cons_zero_cons, coe_itinOfStarCenter,
            (beamAt _ n).point_zero, beamAt_base_eq_starCenter]
        · have hxi : x = itinEquiv (.fin ((0, i₀) :: (m, j) :: rest') n ⟨t, ht0, ht.2⟩) :=
            Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact htx.symm)
          rw [hxi, fMap_itinEquiv, fItin_fin_cons_zero_cons, coe_itinEquiv, evalItin_fin]
    | succ k =>
      refine hpoint_eq (q := (k, i₀) :: rest) (m := n) fun x hx ↦ ?_
      obtain ⟨t, ht, htx⟩ := (beamAt ((k + 1, i₀) :: rest) n).mem_segment_iff_exists.mp hx
      rw [beamCoord_point ((k + 1, i₀) :: rest) n htx.symm]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [(beamAt _ n).point_zero, beamAt_base_eq_starCenter] at htx
        have hxi : x = itinEquiv (itinOfStarCenter ((k + 1, i₀) :: rest)) :=
          Subtype.ext (htx.symm.trans (coe_itinOfStarCenter _).symm)
        rw [hxi, fMap_itinEquiv, fItin_itinOfStarCenter_cons_succ, coe_itinOfStarCenter,
          (beamAt _ n).point_zero, beamAt_base_eq_starCenter]
      · have hxi : x = itinEquiv (.fin ((k + 1, i₀) :: rest) n ⟨t, ht0, ht.2⟩) :=
          Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact htx.symm)
        rw [hxi, fMap_itinEquiv, fItin_fin_cons_succ, coe_itinEquiv, evalItin_fin]

lemma continuousOn_shiftOne_segment (p : List (ℕ × ℕ)) (n : ℕ) :
    ContinuousOn shiftOne (Subtype.val ⁻¹' (beamAt p n).segment) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have hpoint_eq : ∀ {q : List (ℕ × ℕ)} {m : ℕ}
      (h : ∀ x : DInfty, x.1 ∈ (beamAt p n).segment →
        (shiftOne x).1 = (beamAt q m).point (beamCoord p n x)),
      ContinuousOn (Subtype.val ∘ shiftOne) (Subtype.val ⁻¹' (beamAt p n).segment) := by
    intro q m h
    exact (((beamAt q m).continuous_point.comp (continuous_beamCoord p n)).continuousOn).congr
      (fun x hx ↦ h x hx)
  cases p with
  | nil =>
    refine hpoint_eq (q := []) (m := n + 1) fun x hx ↦ ?_
    obtain ⟨t, ht, htx⟩ := (beamAt [] n).mem_segment_iff_exists.mp hx
    rw [beamCoord_point [] n htx.symm]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [(beamAt [] n).point_zero, beamAt_base_eq_starCenter, starCenter_nil] at htx
      have hx0 : x = originPt := Subtype.ext (htx.symm.trans originPt_coe.symm)
      rw [hx0, shiftOne_originPt, originPt_coe, (beamAt [] (n + 1)).point_zero,
        beamAt_base_eq_starCenter, starCenter_nil]
    · have hxi : x = itinEquiv (.fin [] n ⟨t, ht0, ht.2⟩) :=
        Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact htx.symm)
      rw [hxi, shiftOne_itinEquiv, shiftOneItin_fin_nil, coe_itinEquiv, evalItin_fin]
  | cons a rest =>
    rcases a with ⟨n₀, i₀⟩
    refine hpoint_eq (q := (n₀ + 1, i₀) :: rest) (m := n) fun x hx ↦ ?_
    obtain ⟨t, ht, htx⟩ := (beamAt ((n₀, i₀) :: rest) n).mem_segment_iff_exists.mp hx
    rw [beamCoord_point ((n₀, i₀) :: rest) n htx.symm]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [(beamAt _ n).point_zero, beamAt_base_eq_starCenter] at htx
      have hxi : x = itinEquiv (itinOfStarCenter ((n₀, i₀) :: rest)) :=
        Subtype.ext (htx.symm.trans (coe_itinOfStarCenter _).symm)
      rw [hxi, shiftOne_itinEquiv]
      cases rest with
      | nil =>
        rw [shiftOneItin_itinOfStarCenter_nil, coe_itinOfStarCenter, (beamAt _ n).point_zero,
          beamAt_base_eq_starCenter]
      | cons b tl =>
        rw [shiftOneItin_itinOfStarCenter_cons _ _ _ (List.cons_ne_nil _ _), coe_itinOfStarCenter,
          (beamAt _ n).point_zero, beamAt_base_eq_starCenter]
    · have hxi : x = itinEquiv (.fin ((n₀, i₀) :: rest) n ⟨t, ht0, ht.2⟩) :=
        Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact htx.symm)
      rw [hxi, shiftOne_itinEquiv, shiftOneItin_fin_cons, coe_itinEquiv, evalItin_fin]

lemma continuousOn_finiteTreeSet_of_segment {g : DInfty → DInfty}
    (hseg : ∀ p n, ContinuousOn g (Subtype.val ⁻¹' (beamAt p n).segment)) (d M : ℕ) :
    ContinuousOn g (Subtype.val ⁻¹' finiteTreeSet d M) := by
  rw [finiteTreeSet_def, preimage_union]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_singleton.preimage continuous_subtype_val) ?_
  · have hsing : (Subtype.val ⁻¹' ({0} : Set Plane) : Set DInfty) = {originPt} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, originPt_coe]
    rw [hsing]
    exact continuousOn_singleton g originPt
  · rw [preimage_iUnion₂]
    refine continuousOn_finset_biUnion_of_isClosed (prefixSet d M) (fun p _ ↦ ?_) (fun p _ ↦ ?_)
    · rw [preimage_iUnion₂]
      exact (Finset.finite_toSet _).isClosed_biUnion fun n _ ↦
        (beamAt p n).isClosed_segment.preimage continuous_subtype_val
    · rw [preimage_iUnion₂]
      exact continuousOn_finset_biUnion_of_isClosed (Finset.range M)
        (fun n _ ↦ (beamAt p n).isClosed_segment.preimage continuous_subtype_val)
        (fun n _ ↦ hseg p n)
  · rw [preimage_iUnion₂]
    exact (Finset.finite_toSet _).isClosed_biUnion fun p _ ↦ by
      rw [preimage_iUnion₂]
      exact (Finset.finite_toSet _).isClosed_biUnion fun n _ ↦
        (beamAt p n).isClosed_segment.preimage continuous_subtype_val

lemma continuous_comp_retract_of_segment {g : DInfty → DInfty}
    (hseg : ∀ p n, ContinuousOn g (Subtype.val ⁻¹' (beamAt p n).segment)) (d M : ℕ) :
    Continuous (g ∘ retract d M) :=
  (continuousOn_finiteTreeSet_of_segment hseg d M).comp_continuous (continuous_retract d M)
    (retract_mem_finiteTreeSet d M)

end PrefixAndRetractContinuity

section DiameterBoundHelpers

lemma dist_le_eight_pow_of_mem_starCone {q : List (ℕ × ℕ)} {k : ℕ}
    (hq : q ≠ []) (hk : k ≤ 5 * q.length + coordSum q - 5)
    {x y : Plane} (hx : x ∈ starCone q) (hy : y ∈ starCone q) :
    dist x y ≤ 8 * (1 / 2 : ℝ) ^ k := by
  have hd_le := Metric.dist_le_diam_of_mem (starCone_isCompact q).isBounded hx hy
  have hdiam := starCone_diam_le q hq
  have hpow : (1 / 2 : ℝ) ^ (5 * q.length + coordSum q - 5) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hmul : (1 / 2 : ℝ) ^ k ≤ 8 * (1 / 2 : ℝ) ^ k := by
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
  exact hd_le.trans (hdiam.trans (hpow.trans hmul))

lemma dist_le_eight_pow_of_mem_beamCone {q : List (ℕ × ℕ)} {n k : ℕ}
    (hk : k ≤ 5 * q.length + coordSum q + n)
    {x y : Plane} (hx : x ∈ (beamAt q n).cone) (hy : y ∈ (beamAt q n).cone) :
    dist x y ≤ 8 * (1 / 2 : ℝ) ^ k := by
  have hd_le := Metric.dist_le_diam_of_mem (beamAt q n).isCompact_cone.isBounded hx hy
  have hdiam := beamAt_cone_diam_le q n
  have hpow : (1 / 2 : ℝ) ^ (5 * q.length + coordSum q + n) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hmul : 8 * (1 / 2 : ℝ) ^ (5 * q.length + coordSum q + n) ≤
      8 * (1 / 2 : ℝ) ^ k := by gcongr
  exact hd_le.trans (hdiam.trans hmul)

lemma k_lt_dyadicExp_of_two_pow_le {k i : ℕ} (hi : 2 ^ k ≤ i) : k + 1 ≤ dyadicExp i := by
  rw [dyadicExp_def]
  have hlog : k ≤ Nat.log 2 (i + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

lemma dist_zero_cone_le {n k : ℕ} (hn : k ≤ n) {z : Plane} (hz : z ∈ (beamAt [] n).cone) :
    dist 0 z ≤ 8 * (1 / 2 : ℝ) ^ k := by
  have h0 : (0 : Plane) ∈ (beamAt [] n).cone :=
    (beamAt [] n).segment_subset_cone (starCenter_nil ▸ starCenter_mem_beamAt_segment [] n)
  exact dist_le_eight_pow_of_mem_beamCone (q := []) (by rw [coordSum_nil]; omega) h0 hz

end DiameterBoundHelpers

section ContinuityOfFMap

private def isValidHead : List (ℕ × ℕ) → Prop
  | [] => False
  | [(0, _)] => False
  | (_ + 1, _) :: _ => True
  | (0, _) :: _ :: _ => True

private def fPrefix : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [(0, _)] => []
  | (0, i) :: (m, j) :: rest => (m + dyadicExp i, j) :: rest
  | (n + 1, i) :: rest => (n, i) :: rest

private lemma isValidHead_append_singleton {p : List (ℕ × ℕ)} (hp : isValidHead p) (a : ℕ × ℕ) :
    isValidHead (p ++ [a]) := by
  rcases p with _ | ⟨⟨_ | n₀, i₀⟩, _ | ⟨b, rest⟩⟩ <;> simp [isValidHead] at hp ⊢

private lemma isValidHead_prefixOf_ge_two {σ : ℕ → ℕ × ℕ} :
    ∀ k, 2 ≤ k → isValidHead (prefixOf σ k)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by
    rw [prefixOf_succ, prefixOf_succ, prefixOf_zero, List.nil_append, List.singleton_append]
    rcases h0 : σ 0 with ⟨_ | n₀, _⟩ <;> simp [isValidHead]
  | k + 3, _ => by
    rw [prefixOf_succ]
    exact isValidHead_append_singleton (isValidHead_prefixOf_ge_two (k + 2) (by omega)) _

private lemma fPrefix_append_singleton {p : List (ℕ × ℕ)} (hp : isValidHead p) (a : ℕ × ℕ) :
    fPrefix (p ++ [a]) = fPrefix p ++ [a] := by
  rcases p with _ | ⟨⟨_ | n₀, i₀⟩, _ | ⟨b, rest⟩⟩ <;> simp [isValidHead, fPrefix] at hp ⊢

private lemma isValidHead_append {p : List (ℕ × ℕ)} (hp : isValidHead p) (s : List (ℕ × ℕ)) :
    isValidHead (p ++ s) := by
  induction s using List.reverseRecOn with
  | nil => simpa using hp
  | append_singleton t b iht =>
    rw [← List.append_assoc]
    exact isValidHead_append_singleton iht b

private lemma evalItin_itinOfStarCenter (p : List (ℕ × ℕ)) :
    evalItin (itinOfStarCenter p) = starCenter p := by
  rw [← coe_itinEquiv, coe_itinOfStarCenter]

private lemma fPrefix_append {p : List (ℕ × ℕ)} (hp : isValidHead p) (s : List (ℕ × ℕ)) :
    fPrefix (p ++ s) = fPrefix p ++ s := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s' a ih =>
    rw [← List.append_assoc, fPrefix_append_singleton (isValidHead_append hp s') a, ih,
      List.append_assoc]

private lemma fPrefix_ne_nil {p : List (ℕ × ℕ)} (hp : isValidHead p) : fPrefix p ≠ [] := by
  rcases p with _ | ⟨⟨_ | n₀, i₀⟩, _ | ⟨⟨m, j⟩, rest⟩⟩ <;> simp [isValidHead, fPrefix] at hp ⊢

private lemma fPrefix_length_ge {p : List (ℕ × ℕ)} (hp : isValidHead p) :
    p.length ≤ (fPrefix p).length + 1 := by
  rcases p with _ | ⟨⟨_ | n₀, i₀⟩, _ | ⟨⟨m, j⟩, rest⟩⟩
  · simp [isValidHead] at hp
  · simp [isValidHead] at hp
  · simp [fPrefix]
  · simp [fPrefix]
  · simp [fPrefix]

private lemma fItin_fin_of_valid {p : List (ℕ × ℕ)} (hp : isValidHead p) (n : ℕ)
    (r : Set.Ioc (0 : ℝ) 1) : fItin (.fin p n r) = .fin (fPrefix p) n r := by
  rcases p with _ | ⟨⟨_ | n₀, i₀⟩, _ | ⟨⟨m, j⟩, rest⟩⟩ <;> simp [isValidHead, fPrefix] at hp ⊢

private lemma fItin_itinOfStarCenter_of_valid {p : List (ℕ × ℕ)} (hp : isValidHead p) :
    fItin (itinOfStarCenter p) = itinOfStarCenter (fPrefix p) := by
  rcases p with _ | ⟨⟨_ | n₀, i₀⟩, _ | ⟨⟨m, j⟩, rest⟩⟩
  · simp [isValidHead] at hp
  · simp [isValidHead] at hp
  · exact fItin_itinOfStarCenter_cons_zero_cons i₀ m j rest
  · exact fItin_itinOfStarCenter_cons_succ n₀ i₀ []
  · exact fItin_itinOfStarCenter_cons_succ n₀ i₀ ((m, j) :: rest)

private lemma fInfSeq_prefix_eq {σ : ℕ → ℕ × ℕ} :
    ∀ (idx : ℕ), isValidHead (prefixOf σ idx) →
      prefixOf (fInfSeq σ) (fPrefix (prefixOf σ idx)).length = fPrefix (prefixOf σ idx) ∧
        ∀ t : ℕ, fInfSeq σ ((fPrefix (prefixOf σ idx)).length + t) = σ (idx + t) := by
  intro idx
  induction idx with
  | zero => rw [prefixOf_zero]; simp [isValidHead]
  | succ idx ih =>
    intro hval
    rcases idx with _ | idx'
    · have hp1 : prefixOf σ 1 = [σ 0] := by rw [prefixOf_succ, prefixOf_zero, List.nil_append]
      rw [hp1] at hval
      rcases hσ0 : σ 0 with ⟨n₀, i₀⟩
      cases n₀ with
      | zero => simp [hσ0, isValidHead] at hval
      | succ k =>
        have hf1 : fPrefix (prefixOf σ 1) = [(k, i₀)] := by rw [hp1, hσ0]; rfl
        have h0_fst : (σ 0).1 = k + 1 := by simp [hσ0]
        rw [hf1, List.length_singleton]
        refine ⟨?_, fun t ↦ ?_⟩
        · rw [prefixOf_succ, prefixOf_zero, List.nil_append, fInfSeq_zero_of_succ h0_fst, hσ0]
        · rw [show 1 + t = t + 1 by omega, fInfSeq_succ_of_succ h0_fst]
    · by_cases hprev : isValidHead (prefixOf σ (idx' + 1))
      · obtain ⟨ih_pref, ih_tail⟩ := ih hprev
        rw [prefixOf_succ, fPrefix_append_singleton hprev (σ (idx' + 1))]
        simp only [List.length_append, List.length_singleton]
        have hcur : fInfSeq σ (fPrefix (prefixOf σ (idx' + 1))).length = σ (idx' + 1) := by
          simpa using ih_tail 0
        refine ⟨by rw [prefixOf_succ, ih_pref, hcur], fun t ↦ ?_⟩
        rw [Nat.add_assoc, ih_tail (1 + t)]
        congr 1
        omega
      · have hidx0 : idx' = 0 := by
          rcases idx' with _ | idx''
          · rfl
          · exact absurd (isValidHead_prefixOf_ge_two (idx'' + 2) (by omega)) hprev
        subst hidx0
        have hp2 : prefixOf σ 2 = [σ 0, σ 1] := by
          rw [prefixOf_succ, prefixOf_succ, prefixOf_zero, List.nil_append, List.singleton_append]
        rcases h0 : σ 0 with ⟨_ | k, i₀⟩
        · rcases h1 : σ 1 with ⟨m₁, j₁⟩
          have hf2 : fPrefix (prefixOf σ 2) = [(m₁ + dyadicExp i₀, j₁)] := by
            rw [hp2, h0, h1]; rfl
          have h0_fst : (σ 0).1 = 0 := by simp [h0]
          rw [hf2]
          refine ⟨?_, fun t ↦ ?_⟩
          · rw [List.length_singleton, prefixOf_succ, prefixOf_zero, List.nil_append,
              fInfSeq_zero_of_zero h0_fst, h0, h1]
          · rw [List.length_singleton, Nat.add_comm, fInfSeq_succ_of_zero h0_fst]
            congr 1; omega
        · exfalso
          apply hprev
          rw [prefixOf_succ, prefixOf_zero, List.nil_append, h0]
          simp [isValidHead]

private lemma fMap_retractFin_bound {k rem : ℕ} (acc s : List (ℕ × ℕ)) (n : ℕ)
    (r : Set.Ioc (0 : ℝ) 1) (hval : isValidHead acc) (hlen : acc.length + rem = k + 2) :
    dist (evalItin (fItin (retractFin rem (2 ^ k) acc s n r)))
        (evalItin (fItin (.fin (acc ++ s) n r))) ≤
      8 * (1 / 2 : ℝ) ^ k := by
  have h8 : (0 : ℝ) ≤ 8 * (1 / 2 : ℝ) ^ k := by positivity
  induction rem generalizing acc s with
  | zero =>
    rw [retractFin_zero, fItin_itinOfStarCenter_of_valid hval, evalItin_itinOfStarCenter,
      fItin_fin_of_valid (isValidHead_append hval s), fPrefix_append hval, evalItin_fin]
    have hflen := fPrefix_length_ge hval
    exact dist_le_eight_pow_of_mem_starCone (fPrefix_ne_nil hval) (by omega)
      (starCenter_mem_starCone _)
      (starCone_append_subset _ s (beamAt_segment_subset_starCone _ n
        ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)))
  | succ rem ih =>
    cases s with
    | nil =>
      rw [retractFin_succ_nil, List.append_nil]
      by_cases hn : n < 2 ^ k
      · simp only [hn, ↓reduceIte, dist_self]; exact h8
      · simp only [hn, ↓reduceIte, fItin_itinOfStarCenter_of_valid hval,
          evalItin_itinOfStarCenter, fItin_fin_of_valid hval, evalItin_fin]
        have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
        have hn_ge : 2 ^ k ≤ n := not_lt.mp hn
        exact dist_le_eight_pow_of_mem_beamCone (by omega)
          ((beamAt _ n).segment_subset_cone (starCenter_mem_beamAt_segment _ n))
          ((beamAt _ n).segment_subset_cone ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
    | cons a rest =>
      rcases a with ⟨n₀, i₀⟩
      rw [retractFin_succ_cons]
      by_cases hn₀ : n₀ < 2 ^ k
      · by_cases hi₀ : i₀ < 2 ^ k
        · simp only [hn₀, hi₀, ↓reduceIte]
          simpa [List.append_assoc] using ih (acc ++ [(n₀, i₀)]) rest
            (isValidHead_append_singleton hval (n₀, i₀)) (by simp; omega)
        · simp only [hn₀, hi₀, ↓reduceIte,
            fItin_fin_of_valid hval, fItin_fin_of_valid (isValidHead_append hval _), evalItin_fin]
          have h1 : (beamAt (fPrefix acc) n₀).point (dyadicSeq i₀) ∈
              starCone (fPrefix acc ++ [(n₀, i₀)]) := by
            rw [← Beam.childCenter_def, ← starCenter_append_singleton]
            exact starCenter_mem_starCone _
          have h2 : (beamAt (fPrefix (acc ++ (n₀, i₀) :: rest)) n).point r.1 ∈
              starCone (fPrefix acc ++ [(n₀, i₀)]) := by
            have hsub : acc ++ (n₀, i₀) :: rest = (acc ++ [(n₀, i₀)]) ++ rest := by
              simp [List.append_assoc]
            rw [hsub, fPrefix_append (isValidHead_append_singleton hval (n₀, i₀)),
              fPrefix_append_singleton hval (n₀, i₀)]
            exact starCone_append_subset (fPrefix acc ++ [(n₀, i₀)]) rest
              (beamAt_segment_subset_starCone _ n
                ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
          have hcs : coordSum (fPrefix acc ++ [(n₀, i₀)]) =
              coordSum (fPrefix acc) + n₀ + i₀ := by
            rw [coordSum_append, coordSum_cons, coordSum_nil]; omega
          have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
          have hi_ge : 2 ^ k ≤ i₀ := not_lt.mp hi₀
          exact dist_le_eight_pow_of_mem_starCone
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
            (by rw [List.length_append, List.length_singleton, hcs]; omega) h1 h2
      · simp only [hn₀, ↓reduceIte, fItin_itinOfStarCenter_of_valid hval,
          evalItin_itinOfStarCenter, fItin_fin_of_valid (isValidHead_append hval _), evalItin_fin]
        have h2 : (beamAt (fPrefix (acc ++ (n₀, i₀) :: rest)) n).point r.1 ∈
            (beamAt (fPrefix acc) n₀).cone := by
          have hsub : acc ++ (n₀, i₀) :: rest = (acc ++ [(n₀, i₀)]) ++ rest := by
            simp [List.append_assoc]
          rw [hsub, fPrefix_append (isValidHead_append_singleton hval (n₀, i₀)),
            fPrefix_append_singleton hval (n₀, i₀)]
          exact starCone_cons_subset_cone (fPrefix acc) n₀ i₀
            (starCone_append_subset _ rest (beamAt_segment_subset_starCone _ n
              ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)))
        have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
        have hn_ge : 2 ^ k ≤ n₀ := not_lt.mp hn₀
        exact dist_le_eight_pow_of_mem_beamCone (by omega)
          ((beamAt _ n₀).segment_subset_cone (starCenter_mem_beamAt_segment _ n₀)) h2

private lemma fMap_retractInf_bound {k : ℕ} :
    ∀ (rem idx : ℕ) (σ : ℕ → ℕ × ℕ),
      isValidHead (prefixOf σ idx) → idx + rem = k + 2 →
      dist (evalItin (fItin (retractInf rem (2 ^ k) (prefixOf σ idx) σ idx)))
          (evalInf (fInfSeq σ)) ≤
        8 * (1 / 2 : ℝ) ^ k
  | 0, idx, σ, hval, hlen => by
    rw [retractInf_zero, fItin_itinOfStarCenter_of_valid hval, evalItin_itinOfStarCenter]
    obtain ⟨hpref, _⟩ := fInfSeq_prefix_eq idx hval
    have h2 : evalInf (fInfSeq σ) ∈ starCone (fPrefix (prefixOf σ idx)) := by
      have hm := evalInf_mem_starCone (fInfSeq σ) (fPrefix (prefixOf σ idx)).length
      rwa [hpref] at hm
    have hflen := fPrefix_length_ge hval
    rw [prefixOf_length] at hflen
    exact dist_le_eight_pow_of_mem_starCone (fPrefix_ne_nil hval) (by omega)
      (starCenter_mem_starCone _) h2
  | rem + 1, idx, σ, hval, hlen => by
    rw [retractInf_succ]
    by_cases h1 : (σ idx).1 < 2 ^ k
    · by_cases h2 : (σ idx).2 < 2 ^ k
      · simp only [h1, h2, ↓reduceIte]
        have hval' : isValidHead (prefixOf σ (idx + 1)) := by
          rw [prefixOf_succ]
          exact isValidHead_append_singleton hval (σ idx)
        simpa [prefixOf_succ] using fMap_retractInf_bound rem (idx + 1) σ hval' (by omega)
      · simp only [h1, h2, ↓reduceIte, fItin_fin_of_valid hval, evalItin_fin]
        obtain ⟨hpref, htail⟩ := fInfSeq_prefix_eq idx hval
        have hc1 : (beamAt (fPrefix (prefixOf σ idx)) (σ idx).1).point (dyadicSeq (σ idx).2) ∈
            starCone (fPrefix (prefixOf σ idx) ++ [σ idx]) := by
          rw [← Beam.childCenter_def, ← starCenter_append_singleton]
          exact starCenter_mem_starCone _
        have hc2 : evalInf (fInfSeq σ) ∈ starCone (fPrefix (prefixOf σ idx) ++ [σ idx]) := by
          have hm := evalInf_mem_starCone (fInfSeq σ) ((fPrefix (prefixOf σ idx)).length + 1)
          have hlast : fInfSeq σ (fPrefix (prefixOf σ idx)).length = σ idx := by
            simpa using htail 0
          rw [prefixOf_succ, hpref, hlast] at hm
          exact hm
        have hcs : coordSum (fPrefix (prefixOf σ idx) ++ [σ idx]) =
            coordSum (fPrefix (prefixOf σ idx)) + (σ idx).1 + (σ idx).2 := by
          rw [coordSum_append, coordSum_cons, coordSum_nil]; omega
        have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
        have hi_ge : 2 ^ k ≤ (σ idx).2 := not_lt.mp h2
        exact dist_le_eight_pow_of_mem_starCone
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          (by rw [List.length_append, List.length_singleton, hcs]; omega) hc1 hc2
    · simp only [h1, ↓reduceIte, fItin_itinOfStarCenter_of_valid hval, evalItin_itinOfStarCenter]
      obtain ⟨hpref, htail⟩ := fInfSeq_prefix_eq idx hval
      have hc2 : evalInf (fInfSeq σ) ∈ (beamAt (fPrefix (prefixOf σ idx)) (σ idx).1).cone := by
        have hm := evalInf_mem_starCone (fInfSeq σ) ((fPrefix (prefixOf σ idx)).length + 1)
        have hlast : fInfSeq σ (fPrefix (prefixOf σ idx)).length = σ idx := by
          simpa using htail 0
        rw [prefixOf_succ, hpref, hlast] at hm
        exact starCone_cons_subset_cone (fPrefix (prefixOf σ idx)) (σ idx).1 (σ idx).2 hm
      have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
      have hn_ge : 2 ^ k ≤ (σ idx).1 := not_lt.mp h1
      exact dist_le_eight_pow_of_mem_beamCone (by omega)
        ((beamAt _ _).segment_subset_cone (starCenter_mem_beamAt_segment _ _)) hc2

theorem dist_fMap_retract_le (k : ℕ) (x : DInfty) :
    dist (fMap (retract (k + 2) (2 ^ k) x)) (fMap x) ≤ 8 * (1 / 2 : ℝ) ^ k := by
  have h8 : (0 : ℝ) ≤ 8 * (1 / 2 : ℝ) ^ k := by positivity
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  rw [Subtype.dist_eq]
  rcases hι : itinEquiv.symm x with ⟨⟩ | ⟨p, n, r⟩ | ⟨σ⟩
  · have hx_eq : x = itinEquiv .origin := by rw [← hι]; simp
    rw [hx_eq, retract_itinEquiv, fMap_itinEquiv, fMap_itinEquiv, retractItin_origin, dist_self]
    exact h8
  · have hx_eq : x = itinEquiv (.fin p n r) := by rw [← hι]; simp
    rw [hx_eq, retract_itinEquiv, fMap_itinEquiv, fMap_itinEquiv, coe_itinEquiv, coe_itinEquiv,
      retractItin_fin]
    cases p with
    | nil =>
      rw [retractFin_succ_nil]
      by_cases hn : n < 2 ^ k
      · simp only [hn, ↓reduceIte, dist_self]; exact h8
      · simp only [hn, ↓reduceIte, itinOfStarCenter_nil, fItin_origin, evalItin_origin]
        have hn_ge : 2 ^ k ≤ n := not_lt.mp hn
        cases n with
        | zero => omega
        | succ n' =>
          rw [fItin_fin_nil_succ, evalItin_fin]
          exact dist_zero_cone_le (by omega) ((beamAt [] n').segment_subset_cone
            ((beamAt [] n').point_mem_segment ⟨r.2.1.le, r.2.2⟩))
    | cons a rest =>
      rcases a with ⟨n₀, i₀⟩
      rw [retractFin_succ_cons]
      by_cases hn₀ : n₀ < 2 ^ k
      · by_cases hi₀ : i₀ < 2 ^ k
        · simp only [hn₀, hi₀, ↓reduceIte]
          cases n₀ with
          | zero =>
            cases rest with
            | nil =>
              rw [retractFin_succ_nil, List.nil_append]
              by_cases hn : n < 2 ^ k
              · simp only [hn, ↓reduceIte, dist_self]; exact h8
              · simp only [hn, ↓reduceIte]
                have hs : itinOfStarCenter [(0, i₀)] =
                    .fin [] 0 ⟨dyadicSeq i₀, dyadicSeq_pos i₀, (dyadicSeq_lt_one i₀).le⟩ := by
                  simpa using itinOfStarCenter_append_singleton [] 0 i₀
                rw [hs, fItin_fin_nil_zero, evalItin_origin, fItin_fin_singleton_zero, evalItin_fin]
                have hn_ge : 2 ^ k ≤ n := not_lt.mp hn
                exact dist_zero_cone_le (by omega)
                  ((beamAt [] (n + dyadicExp i₀)).segment_subset_cone
                    ((beamAt [] _).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
            | cons b rest' =>
              rcases b with ⟨m₁, j₁⟩
              rw [retractFin_succ_cons, List.nil_append]
              by_cases hm₁ : m₁ < 2 ^ k
              · by_cases hj₁ : j₁ < 2 ^ k
                · simp only [hm₁, hj₁, ↓reduceIte]
                  simpa [List.append_assoc] using
                    fMap_retractFin_bound (k := k) [(0, i₀), (m₁, j₁)] rest' n r trivial
                      (by simp; omega)
                · simp only [hm₁, hj₁, ↓reduceIte]
                  rw [fItin_fin_singleton_zero, fItin_fin_cons_zero_cons, evalItin_fin,
                    evalItin_fin]
                  have h1 : (beamAt [] (m₁ + dyadicExp i₀)).point (dyadicSeq j₁) ∈
                      starCone [(m₁ + dyadicExp i₀, j₁)] := by
                    rw [← Beam.childCenter_def, ← List.nil_append [(m₁ + dyadicExp i₀, j₁)],
                      ← starCenter_append_singleton]
                    exact starCenter_mem_starCone _
                  have h2 : (beamAt ((m₁ + dyadicExp i₀, j₁) :: rest') n).point r.1 ∈
                      starCone [(m₁ + dyadicExp i₀, j₁)] :=
                    starCone_append_subset [(m₁ + dyadicExp i₀, j₁)] rest'
                      (beamAt_segment_subset_starCone _ n
                        ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
                  have hj_ge : 2 ^ k ≤ j₁ := not_lt.mp hj₁
                  exact dist_le_eight_pow_of_mem_starCone (List.cons_ne_nil _ _)
                    (by rw [List.length_singleton, coordSum_cons, coordSum_nil]; omega) h1 h2
              · simp only [hm₁, ↓reduceIte]
                have hs : itinOfStarCenter [(0, i₀)] =
                    .fin [] 0 ⟨dyadicSeq i₀, dyadicSeq_pos i₀, (dyadicSeq_lt_one i₀).le⟩ := by
                  simpa using itinOfStarCenter_append_singleton [] 0 i₀
                rw [hs, fItin_fin_nil_zero, evalItin_origin, fItin_fin_cons_zero_cons, evalItin_fin]
                have hm_ge : 2 ^ k ≤ m₁ := not_lt.mp hm₁
                have hc : (beamAt ((m₁ + dyadicExp i₀, j₁) :: rest') n).point r.1 ∈
                    (beamAt [] (m₁ + dyadicExp i₀)).cone :=
                  starCone_cons_subset_cone [] (m₁ + dyadicExp i₀) j₁
                    (starCone_append_subset [(m₁ + dyadicExp i₀, j₁)] rest'
                      (beamAt_segment_subset_starCone _ n
                        ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)))
                exact dist_zero_cone_le (by omega) hc
          | succ m₀ =>
            simpa using fMap_retractFin_bound (k := k) [(m₀ + 1, i₀)] rest n r trivial
              (by simp; omega)
        · simp only [hn₀, hi₀, ↓reduceIte]
          have hi_ge : 2 ^ k ≤ i₀ := not_lt.mp hi₀
          cases n₀ with
          | zero =>
            rw [fItin_fin_nil_zero, evalItin_origin]
            have hlexp := k_lt_dyadicExp_of_two_pow_le hi_ge
            cases rest with
            | nil =>
              rw [fItin_fin_singleton_zero, evalItin_fin]
              exact dist_zero_cone_le (by omega) ((beamAt [] (n + dyadicExp i₀)).segment_subset_cone
                ((beamAt [] _).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
            | cons b rest' =>
              rcases b with ⟨m₁, j₁⟩
              rw [fItin_fin_cons_zero_cons, evalItin_fin]
              have hc : (beamAt ((m₁ + dyadicExp i₀, j₁) :: rest') n).point r.1 ∈
                  (beamAt [] (m₁ + dyadicExp i₀)).cone :=
                starCone_cons_subset_cone [] (m₁ + dyadicExp i₀) j₁
                  (starCone_append_subset [(m₁ + dyadicExp i₀, j₁)] rest'
                    (beamAt_segment_subset_starCone _ n
                      ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)))
              exact dist_zero_cone_le (by omega) hc
          | succ m₀ =>
            rw [fItin_fin_nil_succ, fItin_fin_cons_succ, evalItin_fin, evalItin_fin]
            have h1 : (beamAt [] m₀).point (dyadicSeq i₀) ∈ starCone [(m₀, i₀)] := by
              rw [← Beam.childCenter_def, ← List.nil_append [(m₀, i₀)],
                ← starCenter_append_singleton]
              exact starCenter_mem_starCone _
            have h2 : (beamAt ((m₀, i₀) :: rest) n).point r.1 ∈ starCone [(m₀, i₀)] :=
              starCone_append_subset [(m₀, i₀)] rest (beamAt_segment_subset_starCone _ n
                ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
            exact dist_le_eight_pow_of_mem_starCone (List.cons_ne_nil _ _)
              (by rw [List.length_singleton, coordSum_cons, coordSum_nil]; omega) h1 h2
      · simp only [hn₀, ↓reduceIte, itinOfStarCenter_nil, fItin_origin, evalItin_origin]
        have hn_ge : 2 ^ k ≤ n₀ := not_lt.mp hn₀
        cases n₀ with
        | zero => omega
        | succ m₀ =>
          rw [fItin_fin_cons_succ, evalItin_fin]
          have hc : (beamAt ((m₀, i₀) :: rest) n).point r.1 ∈ (beamAt [] m₀).cone :=
            starCone_cons_subset_cone [] m₀ i₀ (starCone_append_subset [(m₀, i₀)] rest
              (beamAt_segment_subset_starCone _ n
                ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)))
          exact dist_zero_cone_le (by omega) hc
  · have hx_eq : x = itinEquiv (.inf σ) := by rw [← hι]; simp
    rw [hx_eq, retract_itinEquiv, fMap_itinEquiv, fMap_itinEquiv, coe_itinEquiv, coe_itinEquiv,
      retractItin_inf, fItin_inf, evalItin_inf, retractInf_succ]
    by_cases h1 : (σ 0).1 < 2 ^ k
    · by_cases h2 : (σ 0).2 < 2 ^ k
      · simp only [h1, h2, ↓reduceIte]
        rcases h0 : (σ 0).1 with _ | m₀
        · rw [retractInf_succ]
          by_cases hm₁ : (σ 1).1 < 2 ^ k
          · by_cases hj₁ : (σ 1).2 < 2 ^ k
            · simp only [hm₁, hj₁, ↓reduceIte]
              have hp2 : prefixOf σ 2 = [] ++ [σ 0, σ 1] := by
                rw [prefixOf_succ, prefixOf_succ, prefixOf_zero, List.nil_append,
                  List.singleton_append, List.nil_append]
              have hval2 : isValidHead (prefixOf σ 2) :=
                isValidHead_prefixOf_ge_two 2 le_rfl
              have hbound := fMap_retractInf_bound (k := k) k 2 σ hval2 (Nat.add_comm 2 k)
              rwa [hp2] at hbound
            · simp only [hm₁, hj₁, ↓reduceIte]
              have h0_fst : (σ 0).1 = 0 := h0
              have hrf : fItin (.fin [σ 0] (σ 1).1
                  ⟨dyadicSeq (σ 1).2, dyadicSeq_pos _, (dyadicSeq_lt_one _).le⟩) =
                  .fin [] ((σ 1).1 + dyadicExp (σ 0).2)
                    ⟨dyadicSeq (σ 1).2, dyadicSeq_pos _, (dyadicSeq_lt_one _).le⟩ := by
                rcases hσ0 : σ 0 with ⟨a0, b0⟩
                have ha0 : a0 = 0 := by rw [hσ0] at h0; exact h0
                subst ha0
                exact fItin_fin_singleton_zero b0 (σ 1).1 _
              rw [List.nil_append, hrf, evalItin_fin]
              have hc1 : (beamAt [] ((σ 1).1 + dyadicExp (σ 0).2)).point (dyadicSeq (σ 1).2) ∈
                  starCone [((σ 1).1 + dyadicExp (σ 0).2, (σ 1).2)] := by
                rw [← Beam.childCenter_def,
                  ← List.nil_append [((σ 1).1 + dyadicExp (σ 0).2, (σ 1).2)],
                  ← starCenter_append_singleton]
                exact starCenter_mem_starCone _
              have hc2 : evalInf (fInfSeq σ) ∈
                  starCone [((σ 1).1 + dyadicExp (σ 0).2, (σ 1).2)] := by
                have hm := evalInf_mem_starCone (fInfSeq σ) 1
                rw [prefixOf_succ, prefixOf_zero, List.nil_append, fInfSeq_zero_of_zero h0_fst]
                  at hm
                exact hm
              have hj_ge : 2 ^ k ≤ (σ 1).2 := not_lt.mp hj₁
              exact dist_le_eight_pow_of_mem_starCone (List.cons_ne_nil _ _)
                (by rw [List.length_singleton, coordSum_cons, coordSum_nil]; omega) hc1 hc2
          · simp only [hm₁, ↓reduceIte]
            have hrf : fItin (itinOfStarCenter ([] ++ [σ 0])) = .origin := by
              rcases hσ0 : σ 0 with ⟨a0, b0⟩
              have ha0 : a0 = 0 := by rw [hσ0] at h0; exact h0
              subst ha0
              rw [itinOfStarCenter_append_singleton, fItin_fin_nil_zero]
            rw [hrf, evalItin_origin]
            have hm_ge : 2 ^ k ≤ (σ 1).1 := not_lt.mp hm₁
            have hc : evalInf (fInfSeq σ) ∈ (beamAt [] ((σ 1).1 + dyadicExp (σ 0).2)).cone := by
              have hm := evalInf_mem_starCone (fInfSeq σ) 1
              rw [prefixOf_succ, prefixOf_zero, List.nil_append, fInfSeq_zero_of_zero h0] at hm
              exact starCone_cons_subset_cone [] ((σ 1).1 + dyadicExp (σ 0).2) (σ 1).2 hm
            exact dist_zero_cone_le (by omega) hc
        · have hp1 : prefixOf σ 1 = [] ++ [σ 0] := by
            rw [prefixOf_succ, prefixOf_zero]
          have hval1 : isValidHead (prefixOf σ 1) := by
            rw [hp1, List.nil_append]
            rcases hσ0 : σ 0 with ⟨a0, b0⟩
            have ha0 : a0 = m₀ + 1 := by rw [hσ0] at h0; exact h0
            rw [ha0]
            simp [isValidHead]
          have hbound := fMap_retractInf_bound (k := k) (k + 1) 1 σ hval1 (by omega)
          rwa [hp1] at hbound
      · simp only [h1, h2, ↓reduceIte]
        have hi_ge : 2 ^ k ≤ (σ 0).2 := not_lt.mp h2
        rcases h0 : (σ 0).1 with _ | m₀
        · rw [fItin_fin_nil_zero, evalItin_origin]
          have hlexp := k_lt_dyadicExp_of_two_pow_le hi_ge
          have hc : evalInf (fInfSeq σ) ∈ (beamAt [] ((σ 1).1 + dyadicExp (σ 0).2)).cone := by
            have hm := evalInf_mem_starCone (fInfSeq σ) 1
            rw [prefixOf_succ, prefixOf_zero, List.nil_append, fInfSeq_zero_of_zero h0] at hm
            exact starCone_cons_subset_cone [] ((σ 1).1 + dyadicExp (σ 0).2) (σ 1).2 hm
          exact dist_zero_cone_le (by omega) hc
        · rw [fItin_fin_nil_succ, evalItin_fin]
          have hc1 : (beamAt [] m₀).point (dyadicSeq (σ 0).2) ∈ starCone [(m₀, (σ 0).2)] := by
            rw [← Beam.childCenter_def, ← List.nil_append [(m₀, (σ 0).2)],
              ← starCenter_append_singleton]
            exact starCenter_mem_starCone _
          have hc2 : evalInf (fInfSeq σ) ∈ starCone [(m₀, (σ 0).2)] := by
            have hm := evalInf_mem_starCone (fInfSeq σ) 1
            rw [prefixOf_succ, prefixOf_zero, List.nil_append, fInfSeq_zero_of_succ h0] at hm
            exact hm
          exact dist_le_eight_pow_of_mem_starCone (List.cons_ne_nil _ _)
            (by rw [List.length_singleton, coordSum_cons, coordSum_nil]; omega) hc1 hc2
    · simp only [h1, ↓reduceIte, itinOfStarCenter_nil, fItin_origin, evalItin_origin]
      have hn_ge : 2 ^ k ≤ (σ 0).1 := not_lt.mp h1
      rcases h0 : (σ 0).1 with _ | m₀
      · omega
      · have hc : evalInf (fInfSeq σ) ∈ (beamAt [] m₀).cone := by
          have hm := evalInf_mem_starCone (fInfSeq σ) 1
          rw [prefixOf_succ, prefixOf_zero, List.nil_append, fInfSeq_zero_of_succ h0] at hm
          exact starCone_cons_subset_cone [] m₀ (σ 0).2 hm
        exact dist_zero_cone_le (by omega) hc

theorem continuous_fMap : Continuous fMap := by
  have hlim : TendstoUniformly (fun k : ℕ ↦ fMap ∘ retract (k + 2) (2 ^ k)) fMap atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have htend : Tendsto (fun k : ℕ ↦ 8 * (1 / 2 : ℝ) ^ k) atTop (nhds 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul hpow
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    rw [eventually_atTop]
    refine ⟨K, fun k hk x ↦ ?_⟩
    rw [dist_comm]
    exact (dist_fMap_retract_le k x).trans_lt (hK k hk)
  exact hlim.continuous (Eventually.of_forall fun k ↦
    continuous_comp_retract_of_segment continuousOn_fMap_segment (k + 2) (2 ^ k)).frequently

end ContinuityOfFMap

end Papers.arxiv_2502_02778
