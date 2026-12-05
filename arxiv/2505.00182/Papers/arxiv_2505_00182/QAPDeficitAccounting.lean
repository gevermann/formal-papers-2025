module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Daly, Thomas Krauss, Julia Shapiro,
   "Quantum Approaches to the Quadratic Assignment Problem", arXiv:2505.00182,
   https://arxiv.org/abs/2505.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00182.QAPDeficit

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Disjoint Five-Bucket Deficit Accounting for `qapCompiled`

This module proves `qapDeficit_five_bucket_le`, showing that the five disjoint region deficits
(`qapWireDef`, `qapColCollDef`, `qapORDef`, `qapBusDef`, and `qapANDDef`) sum to at most
`qapTotalDeficit hm I S` on every independent set `S` of `(qapCompiled hm I).graph`.

## Main results

- `qapDeficit_five_bucket_le`:
  `(∑ xi, qapWireDef S xi) + qapColCollDef S + (∑ x, qapORDef S x) + (∑ x, qapBusDef S x) +
    qapANDDef S ≤ qapTotalDeficit S`.
-/

public section

namespace Papers.arxiv_2505_00182

/-! ### Per-Cell Charge Decomposition -/

private noncomputable def tileVert {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  match qapClassify hm p with
  | some .wireV =>
      if (m : ℤ) + 1 ≤ p.1 then
        if qapLocalWVal hm I S p .top ≠ qapLocalWVal hm I S p .bottom then 1 else 0
      else 0
  | some (.xingBias _ _ _ _ _ _) | some (.xing11Restr _ _ _ _) =>
      if qapLocalWVal hm I S p .top ≠ qapLocalWVal hm I S p .bottom then 1 else 0
  | _ => 0

private noncomputable def tileHoriz {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  match qapClassify hm p with
  | some .wireH =>
      if (m : ℤ) + 1 ≤ p.1 then
        if qapLocalWVal hm I S p .right ≠ qapLocalWVal hm I S p .left then 1 else 0
      else 0
  | some (.xingBias _ _ _ _ _ _) | some (.xing11Restr _ _ _ _) =>
      if qapLocalWVal hm I S p .right ≠ qapLocalWVal hm I S p .left then 1 else 0
  | _ => 0

private noncomputable def tileCorner {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  match qapClassify hm p with
  | some .turn23 =>
      if (m : ℤ) + 1 ≤ p.1 then
        if qapLocalWVal hm I S p .top ≠ qapLocalWVal hm I S p .left then 1 else 0
      else 0
  | _ => 0

private noncomputable def tileColl {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  match qapClassify hm p with
  | some (.xing11Restr _ _ _ _) =>
      if qapLocalWVal hm I S p .right && qapLocalWVal hm I S p .top &&
         qapLocalWVal hm I S p .left && qapLocalWVal hm I S p .bottom then 1 else 0
  | _ => 0

private noncomputable def tileOR {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  if p.1 = (m : ℤ) ∧ 1 ≤ p.2 ∧ p.2 ≤ (m : ℤ) * ((m : ℤ) + 1) then qapTileDeficit hm I S p else 0

private noncomputable def tileBus {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  if 0 ≤ p.1 ∧ p.1 < (m : ℤ) ∧ 1 ≤ p.2 ∧ p.2 ≤ (m : ℤ) * ((m : ℤ) + 1) then
    qapTileDeficit hm I S p else 0

private noncomputable def tileAND {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  if p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 < (m : ℤ) then qapTileDeficit hm I S p else 0

private theorem tag_not_xing_of_col_le {m : ℕ} (hm : 1 ≤ m) {c r : ℤ} (hc : c ≤ (m : ℤ))
    {x i y j : Fin m} {hxy : x < y} {hij : i ≠ j}
    (ht : qapClassify hm (c, r) = some (.xingBias x i y j hxy hij)) : False := by
  have hpeq := eq_of_qapClassify_xingBias hm ht
  have hcb := qapCol_bounds x i
  have := congrArg Prod.fst hpeq; dsimp at this; omega

private theorem tag_not_restr_of_col_le {m : ℕ} (hm : 1 ≤ m) {c r : ℤ} (hc : c ≤ (m : ℤ))
    {x y : Fin m} {hxy : x < y} {i : Fin m}
    (ht : qapClassify hm (c, r) = some (.xing11Restr x y hxy i)) : False := by
  have hnotLat : ¬ ((m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)) := by omega
  by_cases hr0 : r = 0
  · subst hr0; rw [qapClassify_row0_eq] at ht; split_ifs at ht <;> cases ht
  · by_cases hrTop : r = qapTopRow m
    · subst hrTop; rw [qapClassify_topRow_of_not_lat hm hnotLat] at ht; cases ht
    · by_cases hrMid : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)
      · by_cases hcBus : 0 ≤ c ∧ c < (m : ℤ)
        · rw [qapClassify_bus_eq hm hrMid hcBus] at ht; split_ifs at ht <;> cases ht
        · by_cases hcOR : c = (m : ℤ)
          · subst hcOR; rw [qapClassify_colM_eq hm hrMid] at ht; split_ifs at ht <;> cases ht
          · rw [qapClassify_none_of_col_out hm hrMid hcBus hcOR hnotLat] at ht; cases ht
      · rw [qapClassify_none_of_row_out hm hr0 hrTop hrMid] at ht; cases ht

private theorem tag_not_or11_of_col_gt {m : ℕ} (hm : 1 ≤ m) {c r : ℤ}
    (hc : (m : ℤ) + 1 ≤ c) (ht : qapClassify hm (c, r) = some .or11) : False := by
  have hnotBus : ¬ (0 ≤ c ∧ c < (m : ℤ)) := by omega
  have hnotOR : c ≠ (m : ℤ) := by omega
  by_cases hr0 : r = 0
  · subst hr0; rw [qapClassify_row0_eq] at ht; split_ifs at ht <;> cases ht
  · by_cases hrTop : r = qapTopRow m
    · subst hrTop
      by_cases hcLat : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)
      · obtain ⟨x, i, rfl⟩ := exists_qapCol_of_lat hm hcLat
        rw [qapClassify_varBias] at ht; cases ht
      · rw [qapClassify_topRow_of_not_lat hm hcLat] at ht; cases ht
    · by_cases hrMid : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)
      · by_cases hcLat : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)
        · obtain ⟨x, i, rfl⟩ := exists_qapCol_of_lat hm hcLat
          rcases exists_qapSpRow_or_qapRow hm hrMid with ⟨y, rfl⟩ | ⟨y, j, rfl⟩
          · rw [qapClassify_lat_spRow] at ht; split_ifs at ht; cases ht
          · rw [qapClassify_lat_row] at ht; split_ifs at ht <;> cases ht
        · rw [qapClassify_none_of_col_out hm hrMid hnotBus hnotOR hcLat] at ht; cases ht
      · rw [qapClassify_none_of_row_out hm hr0 hrTop hrMid] at ht; cases ht

private theorem tag_not_and00_of_row_pos {m : ℕ} (hm : 1 ≤ m) {c r : ℤ}
    (hr : 1 ≤ r) (hc : (m : ℤ) + 1 ≤ c) (ht : qapClassify hm (c, r) = some .and00) : False := by
  have hnotBus : ¬ (0 ≤ c ∧ c < (m : ℤ)) := by omega
  have hnotOR : c ≠ (m : ℤ) := by omega
  by_cases hr0 : r = 0
  · omega
  · by_cases hrTop : r = qapTopRow m
    · subst hrTop
      by_cases hcLat : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)
      · obtain ⟨x, i, rfl⟩ := exists_qapCol_of_lat hm hcLat
        rw [qapClassify_varBias] at ht; cases ht
      · rw [qapClassify_topRow_of_not_lat hm hcLat] at ht; cases ht
    · by_cases hrMid : 1 ≤ r ∧ r ≤ (m : ℤ) * ((m : ℤ) + 1)
      · by_cases hcLat : (m : ℤ) + 1 ≤ c ∧ c ≤ (m : ℤ) + (m : ℤ) * (m : ℤ)
        · obtain ⟨x, i, rfl⟩ := exists_qapCol_of_lat hm hcLat
          rcases exists_qapSpRow_or_qapRow hm hrMid with ⟨y, rfl⟩ | ⟨y, j, rfl⟩
          · rw [qapClassify_lat_spRow] at ht; split_ifs at ht; cases ht
          · rw [qapClassify_lat_row] at ht; split_ifs at ht <;> cases ht
        · rw [qapClassify_none_of_col_out hm hrMid hnotBus hnotOR hcLat] at ht; cases ht
      · rw [qapClassify_none_of_row_out hm hr0 hrTop hrMid] at ht; cases ht

private theorem cell_sum_le_tileDeficit {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {S : Finset (ℤ × ℤ)} (hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ)))
    {p : ℤ × ℤ} (hp : p ∈ qapCells hm) :
    tileVert hm I S p + tileHoriz hm I S p + tileCorner hm I S p + tileColl hm I S p +
      tileOR hm I S p + tileBus hm I S p + tileAND hm I S p ≤
      qapTileDeficit hm I S p := by
  have hpC : p ∈ (qapCircuit hm I).cells := by rwa [qapCircuit_cells_eq]
  have hsome := (mem_qapCells_iff hm).mp hp
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
  rcases p with ⟨c, r⟩
  by_cases hcLat : (m : ℤ) + 1 ≤ c
  · -- Lattice column (`c ≥ m + 1`): `tileOR = tileBus = tileAND = 0`.
    have hOR : tileOR hm I S (c, r) = 0 := by unfold tileOR; exact ite_eq_right (by omega)
    have hBus : tileBus hm I S (c, r) = 0 := by unfold tileBus; exact ite_eq_right (by omega)
    have hAND : tileAND hm I S (c, r) = 0 := by unfold tileAND; exact ite_eq_right (by omega)
    rw [hOR, hBus, hAND]
    obtain ⟨hsub, _, _⟩ := qapTag_bridge hm I ht 1 S
    have hind := localTileSlice_isLocalIndep (qapCompiled hm I) hpC hSind
    rw [cell_tileDeficit_eq hm I S ht]
    unfold tileVert tileHoriz tileCorner tileColl
    rw [ht]
    cases t with
    | wireV =>
      have h := (wireV_deficit 1 hsub hind).2.1
      simp only [hcLat, ↓reduceIte, add_zero, qapLocalWVal_of_tag hm I S ht,
        qapTileOfTag_wireV, qapCompiledOfTag_wireV, qapTagKNat_wireV, qapTagDeltaWeight_wireV]
        at h ⊢
      exact h
    | wireH =>
      have h := (wireH_deficit 1 hsub hind).2.1
      simp only [hcLat, ↓reduceIte, add_zero, zero_add, qapLocalWVal_of_tag hm I S ht,
        qapTileOfTag_wireH, qapCompiledOfTag_wireH, qapTagKNat_wireH, qapTagDeltaWeight_wireH]
        at h ⊢
      exact h
    | turn23 =>
      have h := (turn23_deficit 1 hsub hind).2.1
      simp only [hcLat, ↓reduceIte, add_zero, zero_add, qapLocalWVal_of_tag hm I S ht,
        qapTileOfTag_turn23, qapCompiledOfTag_turn23, qapTagKNat_turn23, qapTagDeltaWeight_turn23]
        at h ⊢
      exact h
    | xingBias x i y j _ _ =>
      have h := (xingBias_deficit_and_bias (reducedQuadWeight I x i y j) 1 hsub hind).2.1
      have hw : ∀ e, qapLocalWVal hm I S (c, r) e =
          localWireAssign (xingBiasCompiled (reducedQuadWeight I x i y j))
            (localTileSlice (qapCompiled hm I) (c, r) S) e :=
        fun e ↦ qapLocalWVal_of_tag hm I S ht e
      simp only [add_zero, hw, qapTagKNat_xingBias, qapTagDeltaWeight_xingBias] at h ⊢
      omega
    | xing11Restr _ _ _ _ =>
      have h := (xing11Restr_deficit 1 hsub hind).2.1
      have hw : ∀ e, qapLocalWVal hm I S (c, r) e =
          localWireAssign xing11RestrCompiled (localTileSlice (qapCompiled hm I) (c, r) S) e :=
        fun e ↦ qapLocalWVal_of_tag hm I S ht e
      simp only [add_zero, hw, qapTagKNat_xing11Restr, qapTagDeltaWeight_xing11Restr] at h ⊢
      omega
    | varBias _ _ | varCap3 | turn12 | turn14 | or11 | and00 => simp
  · -- Non-lattice column (`c ≤ m`): `tileVert = tileHoriz = tileCorner = tileColl = 0`.
    have hcle : c ≤ (m : ℤ) := by omega
    have hV : tileVert hm I S (c, r) = 0 := by
      unfold tileVert; rw [ht]
      cases t with
      | wireV => simp [hcLat]
      | xingBias _ _ _ _ _ _ => exact absurd ht (tag_not_xing_of_col_le hm hcle)
      | xing11Restr _ _ _ _ => exact absurd ht (tag_not_restr_of_col_le hm hcle)
      | varBias _ _ | varCap3 | wireH | turn12 | turn14 | turn23 | or11 | and00 => rfl
    have hH : tileHoriz hm I S (c, r) = 0 := by
      unfold tileHoriz; rw [ht]
      cases t with
      | wireH => simp [hcLat]
      | xingBias _ _ _ _ _ _ => exact absurd ht (tag_not_xing_of_col_le hm hcle)
      | xing11Restr _ _ _ _ => exact absurd ht (tag_not_restr_of_col_le hm hcle)
      | varBias _ _ | varCap3 | wireV | turn12 | turn14 | turn23 | or11 | and00 => rfl
    have hC : tileCorner hm I S (c, r) = 0 := by
      unfold tileCorner; rw [ht]
      cases t with
      | turn23 => simp [hcLat]
      | varBias _ _ | varCap3 | wireH | wireV | turn12 | turn14
        | xingBias _ _ _ _ _ _ | xing11Restr _ _ _ _ | or11 | and00 => rfl
    have hK : tileColl hm I S (c, r) = 0 := by
      unfold tileColl; rw [ht]
      cases t with
      | xing11Restr _ _ _ _ => exact absurd ht (tag_not_restr_of_col_le hm hcle)
      | varBias _ _ | varCap3 | wireH | wireV | turn12 | turn14 | turn23
        | xingBias _ _ _ _ _ _ | or11 | and00 => rfl
    rw [hV, hH, hC, hK]
    unfold tileOR tileBus tileAND
    dsimp only
    split_ifs <;> omega

/-! ### Tile-Bucket Embedding Lemmas -/

private theorem sum_vert_le {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ)) :
    (∑ xi : Fin m × Fin m, ∑ r ∈ Finset.Ioo (qapRow m xi.1 xi.2) (qapTopRow m),
        if qapLocalWVal hm I S (qapCol m xi.1 xi.2, r) .top ≠
            qapLocalWVal hm I S (qapCol m xi.1 xi.2, r) .bottom then 1 else 0) ≤
      ∑ p ∈ qapCells hm, tileVert hm I S p := by
  let idx := (Finset.univ : Finset (Fin m × Fin m)).sigma
    fun xi ↦ Finset.Ioo (qapRow m xi.1 xi.2) (qapTopRow m)
  let toP : (xi : Fin m × Fin m) × ℤ → ℤ × ℤ := fun s ↦ (qapCol m s.1.1 s.1.2, s.2)
  have hinj : Set.InjOn toP idx := by
    intro a _ b _ heq
    obtain ⟨hx, hi⟩ := qapCol_inj (congrArg Prod.fst heq)
    have hr : a.2 = b.2 := congrArg Prod.snd heq
    rcases a with ⟨⟨x₁, i₁⟩, r₁⟩; rcases b with ⟨⟨x₂, i₂⟩, r₂⟩
    dsimp at hx hi hr; subst hx; subst hi; subst hr; rfl
  have hsub : idx.image toP ⊆ qapCells hm := by
    intro p hp
    obtain ⟨⟨⟨x, i⟩, r⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
    have hr := Finset.mem_Ioo.mp (Finset.mem_sigma.mp hmem).2
    have hseg := qapCell_vert_segment hm I x i hr.1 hr.2
    have := hseg.1; rwa [qapCircuit_cells_eq] at this
  have hval : ∀ s ∈ idx,
      (if qapLocalWVal hm I S (toP s) .top ≠ qapLocalWVal hm I S (toP s) .bottom then 1 else 0) =
        tileVert hm I S (toP s) := by
    rintro ⟨⟨x, i⟩, r⟩ hmem
    have hr := Finset.mem_Ioo.mp (Finset.mem_sigma.mp hmem).2
    dsimp only at hr
    have hseg := qapCell_vert_segment hm I x i hr.1 hr.2
    have hcb := qapCol_bounds x i
    have hsome : (qapClassify hm (qapCol m x i, r)).isSome := by
      have := hseg.1; rwa [qapCircuit_cells_eq, mem_qapCells_iff] at this
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
    dsimp only [toP, tileVert]
    rw [ht]
    cases t with
    | wireV => simp [hcb.1]
    | xingBias _ _ _ _ _ _ | xing11Restr _ _ _ _ => rfl
    | or11 => exact absurd ht (tag_not_or11_of_col_gt hm hcb.1)
    | varBias _ _ | varCap3 | wireH | turn12 | turn14 | turn23 | and00 =>
      exfalso
      have htop := hseg.2.1; have hbot := hseg.2.2.1
      rw [qapCircuit_tile_of_some hm I ht] at htop hbot
      simp at htop hbot
  calc
    (∑ xi : Fin m × Fin m, ∑ r ∈ Finset.Ioo (qapRow m xi.1 xi.2) (qapTopRow m),
        if qapLocalWVal hm I S (qapCol m xi.1 xi.2, r) .top ≠
            qapLocalWVal hm I S (qapCol m xi.1 xi.2, r) .bottom then 1 else 0)
      = ∑ s ∈ idx, if qapLocalWVal hm I S (toP s) .top ≠
            qapLocalWVal hm I S (toP s) .bottom then 1 else 0 :=
          (Finset.sum_sigma (Finset.univ : Finset (Fin m × Fin m))
            (fun xi ↦ Finset.Ioo (qapRow m xi.1 xi.2) (qapTopRow m))
            (fun s ↦ if qapLocalWVal hm I S (toP s) .top ≠
              qapLocalWVal hm I S (toP s) .bottom then 1 else 0)).symm
    _ = ∑ s ∈ idx, tileVert hm I S (toP s) := Finset.sum_congr rfl hval
    _ = ∑ p ∈ idx.image toP, tileVert hm I S p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ qapCells hm, tileVert hm I S p := Finset.sum_le_sum_of_subset hsub

private theorem sum_horiz_le {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ)) :
    (∑ xi : Fin m × Fin m, ∑ c ∈ Finset.Ico ((m : ℤ) + 1) (qapCol m xi.1 xi.2),
        if qapLocalWVal hm I S (c, qapRow m xi.1 xi.2) .right ≠
            qapLocalWVal hm I S (c, qapRow m xi.1 xi.2) .left then 1 else 0) ≤
      ∑ p ∈ qapCells hm, tileHoriz hm I S p := by
  let idx := (Finset.univ : Finset (Fin m × Fin m)).sigma
    fun xi ↦ Finset.Ico ((m : ℤ) + 1) (qapCol m xi.1 xi.2)
  let toP : (xi : Fin m × Fin m) × ℤ → ℤ × ℤ := fun s ↦ (s.2, qapRow m s.1.1 s.1.2)
  have hinj : Set.InjOn toP idx := by
    intro a _ b _ heq
    have hc : a.2 = b.2 := congrArg Prod.fst heq
    obtain ⟨hx, hi⟩ := qapRow_inj (congrArg Prod.snd heq)
    rcases a with ⟨⟨x₁, i₁⟩, c₁⟩; rcases b with ⟨⟨x₂, i₂⟩, c₂⟩
    dsimp at hx hi hc; subst hx; subst hi; subst hc; rfl
  have hsub : idx.image toP ⊆ qapCells hm := by
    intro p hp
    obtain ⟨⟨⟨x, i⟩, c⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
    have hc := Finset.mem_Ico.mp (Finset.mem_sigma.mp hmem).2
    have hseg := qapCell_horiz_segment hm I x i hc.1 hc.2
    have := hseg.1; rwa [qapCircuit_cells_eq] at this
  have hval : ∀ s ∈ idx,
      (if qapLocalWVal hm I S (toP s) .right ≠ qapLocalWVal hm I S (toP s) .left then 1 else 0) =
        tileHoriz hm I S (toP s) := by
    rintro ⟨⟨x, i⟩, c⟩ hmem
    have hc := Finset.mem_Ico.mp (Finset.mem_sigma.mp hmem).2
    dsimp only at hc
    have hseg := qapCell_horiz_segment hm I x i hc.1 hc.2
    have hsome : (qapClassify hm (c, qapRow m x i)).isSome := by
      have := hseg.1; rwa [qapCircuit_cells_eq, mem_qapCells_iff] at this
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
    dsimp only [toP, tileHoriz]
    rw [ht]
    cases t with
    | wireH => simp [hc.1]
    | xingBias _ _ _ _ _ _ | xing11Restr _ _ _ _ => rfl
    | and00 => exact absurd ht (tag_not_and00_of_row_pos hm (qapRow_bounds x i).1 hc.1)
    | varBias _ _ | varCap3 | wireV | turn12 | turn14 | turn23 | or11 =>
      exfalso
      have hrt := hseg.2.1; have hlt := hseg.2.2.1
      rw [qapCircuit_tile_of_some hm I ht] at hrt hlt
      simp at hrt hlt
  calc
    (∑ xi : Fin m × Fin m, ∑ c ∈ Finset.Ico ((m : ℤ) + 1) (qapCol m xi.1 xi.2),
        if qapLocalWVal hm I S (c, qapRow m xi.1 xi.2) .right ≠
            qapLocalWVal hm I S (c, qapRow m xi.1 xi.2) .left then 1 else 0)
      = ∑ s ∈ idx, if qapLocalWVal hm I S (toP s) .right ≠
            qapLocalWVal hm I S (toP s) .left then 1 else 0 :=
          (Finset.sum_sigma (Finset.univ : Finset (Fin m × Fin m))
            (fun xi ↦ Finset.Ico ((m : ℤ) + 1) (qapCol m xi.1 xi.2))
            (fun s ↦ if qapLocalWVal hm I S (toP s) .right ≠
              qapLocalWVal hm I S (toP s) .left then 1 else 0)).symm
    _ = ∑ s ∈ idx, tileHoriz hm I S (toP s) := Finset.sum_congr rfl hval
    _ = ∑ p ∈ idx.image toP, tileHoriz hm I S p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ qapCells hm, tileHoriz hm I S p := Finset.sum_le_sum_of_subset hsub

private theorem sum_corner_le {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ)) :
    (∑ xi : Fin m × Fin m,
        if qapLocalWVal hm I S (qapCol m xi.1 xi.2, qapRow m xi.1 xi.2) .top ≠
            qapLocalWVal hm I S (qapCol m xi.1 xi.2, qapRow m xi.1 xi.2) .left then 1 else 0) ≤
      ∑ p ∈ qapCells hm, tileCorner hm I S p := by
  let toP : Fin m × Fin m → ℤ × ℤ := fun xi ↦ (qapCol m xi.1 xi.2, qapRow m xi.1 xi.2)
  have hinj : Set.InjOn toP (Finset.univ : Finset (Fin m × Fin m)) := by
    intro a _ b _ heq
    obtain ⟨hx, hi⟩ := qapCol_inj (congrArg Prod.fst heq)
    exact Prod.ext hx hi
  have hsub : (Finset.univ : Finset (Fin m × Fin m)).image toP ⊆ qapCells hm := by
    intro p hp
    obtain ⟨⟨x, i⟩, _, rfl⟩ := Finset.mem_image.mp hp
    rw [mem_qapCells_iff, qapClassify_turnCorner]; rfl
  have hval : ∀ xi ∈ (Finset.univ : Finset (Fin m × Fin m)),
      (if qapLocalWVal hm I S (toP xi) .top ≠ qapLocalWVal hm I S (toP xi) .left then 1 else 0) =
        tileCorner hm I S (toP xi) := by
    rintro ⟨x, i⟩ _
    have hcb := qapCol_bounds x i
    dsimp only [toP, tileCorner]
    rw [qapClassify_turnCorner]
    simp [hcb.1]
  calc
    (∑ xi : Fin m × Fin m,
        if qapLocalWVal hm I S (toP xi) .top ≠ qapLocalWVal hm I S (toP xi) .left then 1 else 0)
      = ∑ xi : Fin m × Fin m, tileCorner hm I S (toP xi) := Finset.sum_congr rfl hval
    _ = ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).image toP, tileCorner hm I S p :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ qapCells hm, tileCorner hm I S p := Finset.sum_le_sum_of_subset hsub

private theorem sum_coll_le {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ)) :
    qapColCollDef hm I S ≤ ∑ p ∈ qapCells hm, tileColl hm I S p := by
  let idx : Finset ((Fin m × Fin m) × Fin m) :=
    Finset.univ.filter fun t ↦ t.1.2 < t.2
  let toP : (Fin m × Fin m) × Fin m → ℤ × ℤ := fun t ↦ (qapCol m t.1.2 t.1.1, qapRow m t.2 t.1.1)
  have hinj : Set.InjOn toP idx := by
    intro a _ b _ heq
    obtain ⟨hx, hi⟩ := qapCol_inj (congrArg Prod.fst heq)
    obtain ⟨hy, _⟩ := qapRow_inj (congrArg Prod.snd heq)
    rcases a with ⟨⟨i₁, x₁⟩, y₁⟩; rcases b with ⟨⟨i₂, x₂⟩, y₂⟩
    dsimp at hx hi hy; subst hx; subst hi; subst hy; rfl
  have hsub : idx.image toP ⊆ qapCells hm := by
    intro p hp
    obtain ⟨⟨⟨i, x⟩, y⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
    have hxy : x < y := (Finset.mem_filter.mp hmem).2
    rw [mem_qapCells_iff, qapClassify_xing11Restr hm hxy i]; rfl
  have hrew : qapColCollDef hm I S = ∑ t ∈ idx, tileColl hm I S (toP t) := by
    rw [qapColCollDef_eq]
    simp only [idx, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte, toP, tileColl, qapClassify_xing11Restr hm hxy i]
    · simp [hxy]
  rw [hrew, ← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset hsub

private theorem or_block_div {m : ℕ} (hm : 1 ≤ m) {x : Fin m} {r : ℤ}
    (hr : qapSpRow m x ≤ r ∧ r ≤ qapRow m x ⟨0, hm⟩) :
    (r - 1) / ((m : ℤ) + 1) = (x : ℤ) := by
  have hmp : (0 : ℤ) < (m : ℤ) + 1 := by omega
  rw [qapSpRow_eq, qapRow_eq] at hr; dsimp only at hr
  have hsub : 0 ≤ r - (1 + (x : ℤ) * ((m : ℤ) + 1)) ∧
      r - (1 + (x : ℤ) * ((m : ℤ) + 1)) < (m : ℤ) + 1 := by omega
  have heq' : r - 1 = (r - (1 + (x : ℤ) * ((m : ℤ) + 1))) + (x : ℤ) * ((m : ℤ) + 1) := by ring
  rw [heq', Int.add_mul_ediv_right _ _ (ne_of_gt hmp),
    Int.ediv_eq_zero_of_lt hsub.1 hsub.2, zero_add]

private theorem sum_OR_le {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ)) :
    (∑ x : Fin m, ∑ r ∈ Finset.Icc (qapSpRow m x) (qapRow m x ⟨0, hm⟩),
        qapTileDeficit hm I S ((m : ℤ), r)) ≤
      ∑ p ∈ qapCells hm, tileOR hm I S p := by
  let idx := (Finset.univ : Finset (Fin m)).sigma
    fun x ↦ Finset.Icc (qapSpRow m x) (qapRow m x ⟨0, hm⟩)
  let toP : (x : Fin m) × ℤ → ℤ × ℤ := fun s ↦ ((m : ℤ), s.2)
  have hinj : Set.InjOn toP idx := by
    intro a ha b hb heq
    have hr : a.2 = b.2 := congrArg Prod.snd heq
    have h1 := or_block_div hm (Finset.mem_Icc.mp (Finset.mem_sigma.mp ha).2)
    have h2 := or_block_div hm (Finset.mem_Icc.mp (Finset.mem_sigma.mp hb).2)
    rw [hr] at h1
    have hx : a.1 = b.1 := Fin.ext (by omega)
    rcases a with ⟨x₁, r₁⟩; rcases b with ⟨x₂, r₂⟩
    dsimp at hx hr; subst hx; subst hr; rfl
  have hsub : idx.image toP ⊆ qapCells hm := by
    intro p hp
    obtain ⟨⟨x, r⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
    have hr := Finset.mem_Icc.mp (Finset.mem_sigma.mp hmem).2
    dsimp only at hr
    rw [mem_qapCells_iff]
    by_cases hsp : r = qapSpRow m x
    · subst hsp; rw [qapClassify_colM_turn23 hm x]; rfl
    · by_cases htop : r = qapRow m x ⟨0, hm⟩
      · subst htop; rw [qapClassify_colM_turn14 hm x]; rfl
      · have hsub : 0 < r - qapSpRow m x ∧ r - qapSpRow m x < (m : ℤ) := by
          simp only [qapSpRow_eq, qapRow_eq] at hr hsp htop ⊢; omega
        let i : Fin m := ⟨((m : ℤ) - (r - qapSpRow m x)).toNat, by omega⟩
        have hr_eq : r = qapRow m x i := by
          rw [qapSpRow_eq] at hsub; rw [qapRow_eq]; dsimp only [i]; rw [qapSpRow_eq]; omega
        have hi0 : 0 < i.1 := by dsimp [i]; omega
        rw [hr_eq, qapClassify_colM_or11 hm x i hi0]; rfl
  have hval : ∀ s ∈ idx, qapTileDeficit hm I S ((m : ℤ), s.2) = tileOR hm I S (toP s) := by
    rintro ⟨x, r⟩ hmem
    have hr := Finset.mem_Icc.mp (Finset.mem_sigma.mp hmem).2
    dsimp only at hr
    have hsb := qapSpRow_bounds x; have hrb := qapRow_bounds x ⟨0, hm⟩
    dsimp only [toP, tileOR]
    simp [(show 1 ≤ r by omega), (show r ≤ (m : ℤ) * ((m : ℤ) + 1) by omega)]
  calc
    (∑ x : Fin m, ∑ r ∈ Finset.Icc (qapSpRow m x) (qapRow m x ⟨0, hm⟩),
        qapTileDeficit hm I S ((m : ℤ), r))
      = ∑ s ∈ idx, qapTileDeficit hm I S ((m : ℤ), s.2) :=
          (Finset.sum_sigma (Finset.univ : Finset (Fin m))
            (fun x ↦ Finset.Icc (qapSpRow m x) (qapRow m x ⟨0, hm⟩))
            (fun s ↦ qapTileDeficit hm I S ((m : ℤ), s.2))).symm
    _ = ∑ s ∈ idx, tileOR hm I S (toP s) := Finset.sum_congr rfl hval
    _ = ∑ p ∈ idx.image toP, tileOR hm I S p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ qapCells hm, tileOR hm I S p := Finset.sum_le_sum_of_subset hsub

private theorem sum_bus_le {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ)) :
    (∑ x : Fin m,
        ((∑ c ∈ Finset.Ioo (qapBusCol m x) (m : ℤ), qapTileDeficit hm I S (c, qapSpRow m x)) +
          qapTileDeficit hm I S (qapBusCol m x, qapSpRow m x) +
          (∑ r ∈ Finset.Ico 1 (qapSpRow m x), qapTileDeficit hm I S (qapBusCol m x, r)))) ≤
      ∑ p ∈ qapCells hm, tileBus hm I S p := by
  let sH : Finset (ℤ × ℤ) :=
    ((Finset.univ : Finset (Fin m)).sigma fun x ↦ Finset.Ioo (qapBusCol m x) (m : ℤ)).image
      fun s ↦ (s.2, qapSpRow m s.1)
  let sC : Finset (ℤ × ℤ) :=
    (Finset.univ : Finset (Fin m)).image fun x ↦ (qapBusCol m x, qapSpRow m x)
  let sV : Finset (ℤ × ℤ) :=
    ((Finset.univ : Finset (Fin m)).sigma fun x ↦ Finset.Ico 1 (qapSpRow m x)).image
      fun s ↦ (qapBusCol m s.1, s.2)
  have hH_eq :
      (∑ x : Fin m, ∑ c ∈ Finset.Ioo (qapBusCol m x) (m : ℤ),
          qapTileDeficit hm I S (c, qapSpRow m x)) =
        ∑ p ∈ sH, tileBus hm I S p := by
    rw [← Finset.sum_sigma (Finset.univ : Finset (Fin m))
      (fun x ↦ Finset.Ioo (qapBusCol m x) (m : ℤ))
      (fun s ↦ qapTileDeficit hm I S (s.2, qapSpRow m s.1))]
    have hinj : Set.InjOn (fun s : (x : Fin m) × ℤ ↦ (s.2, qapSpRow m s.1))
        ((Finset.univ : Finset (Fin m)).sigma fun x ↦ Finset.Ioo (qapBusCol m x) (m : ℤ)) := by
      intro a _ b _ heq
      have hc : a.2 = b.2 := congrArg Prod.fst heq
      have hr : qapSpRow m a.1 = qapSpRow m b.1 := congrArg Prod.snd heq
      have hx : a.1 = b.1 := by
        have := congrArg (fun z ↦ (z - 1) / ((m : ℤ) + 1)) hr
        rw [qapSpRow_div, qapSpRow_div] at this; exact Fin.ext (by omega)
      rcases a with ⟨x₁, c₁⟩; rcases b with ⟨x₂, c₂⟩
      dsimp at hx hc; subst hx; subst hc; rfl
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hc := Finset.mem_Ioo.mp (Finset.mem_sigma.mp hs).2
    have hrb := qapSpRow_bounds s.1
    have hc0 : 0 ≤ s.2 := by rw [qapBusCol_eq] at hc; omega
    dsimp only [tileBus]; simp [hc0, hc.2, hrb.1, hrb.2]
  have hC_eq :
      (∑ x : Fin m, qapTileDeficit hm I S (qapBusCol m x, qapSpRow m x)) =
        ∑ p ∈ sC, tileBus hm I S p := by
    have hinj : Set.InjOn (fun x : Fin m ↦ (qapBusCol m x, qapSpRow m x))
        ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
      intro a _ b _ heq
      have hc : qapBusCol m a = qapBusCol m b := congrArg Prod.fst heq
      rw [qapBusCol_eq, qapBusCol_eq] at hc; exact Fin.ext (by omega)
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hrb := qapSpRow_bounds x
    have hc0 : 0 ≤ qapBusCol m x := by rw [qapBusCol_eq]; omega
    have hcm : qapBusCol m x < (m : ℤ) := by rw [qapBusCol_eq]; omega
    dsimp only [tileBus]; simp [hc0, hcm, hrb.1, hrb.2]
  have hV_eq :
      (∑ x : Fin m, ∑ r ∈ Finset.Ico 1 (qapSpRow m x),
          qapTileDeficit hm I S (qapBusCol m x, r)) =
        ∑ p ∈ sV, tileBus hm I S p := by
    rw [← Finset.sum_sigma (Finset.univ : Finset (Fin m))
      (fun x ↦ Finset.Ico 1 (qapSpRow m x))
      (fun s ↦ qapTileDeficit hm I S (qapBusCol m s.1, s.2))]
    have hinj : Set.InjOn (fun s : (x : Fin m) × ℤ ↦ (qapBusCol m s.1, s.2))
        ((Finset.univ : Finset (Fin m)).sigma fun x ↦ Finset.Ico 1 (qapSpRow m x)) := by
      intro a _ b _ heq
      have hc : qapBusCol m a.1 = qapBusCol m b.1 := congrArg Prod.fst heq
      have hr : a.2 = b.2 := congrArg Prod.snd heq
      have hx : a.1 = b.1 := by rw [qapBusCol_eq, qapBusCol_eq] at hc; exact Fin.ext (by omega)
      rcases a with ⟨x₁, r₁⟩; rcases b with ⟨x₂, r₂⟩
      dsimp at hx hr; subst hx; subst hr; rfl
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hr := Finset.mem_Ico.mp (Finset.mem_sigma.mp hs).2
    have hrb := qapSpRow_bounds s.1
    have hc0 : 0 ≤ qapBusCol m s.1 := by rw [qapBusCol_eq]; omega
    have hcm : qapBusCol m s.1 < (m : ℤ) := by rw [qapBusCol_eq]; omega
    dsimp only [tileBus]; simp [hc0, hcm, hr.1, (show s.2 ≤ (m : ℤ) * ((m : ℤ) + 1) by omega)]
  have hdHC : Disjoint sH sC := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨⟨x, c⟩, hmem, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hp2
    have hc := Finset.mem_Ioo.mp (Finset.mem_sigma.mp hmem).2
    dsimp only at hc
    have hr : qapSpRow m y = qapSpRow m x := congrArg Prod.snd heq
    have hxy : y = x := by
      have := congrArg (fun z ↦ (z - 1) / ((m : ℤ) + 1)) hr
      rw [qapSpRow_div, qapSpRow_div] at this; exact Fin.ext (by omega)
    subst hxy
    have hceq : qapBusCol m y = c := congrArg Prod.fst heq
    omega
  have hdHV : Disjoint sH sV := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨⟨x, c⟩, hmem1, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨⟨y, r⟩, hmem2, heq⟩ := Finset.mem_image.mp hp2
    have hc := Finset.mem_Ioo.mp (Finset.mem_sigma.mp hmem1).2
    have hr := Finset.mem_Ico.mp (Finset.mem_sigma.mp hmem2).2
    dsimp only at hc hr
    have hceq : qapBusCol m y = c := congrArg Prod.fst heq
    have hreq : r = qapSpRow m x := congrArg Prod.snd heq
    have hxy : (y : ℤ) < (x : ℤ) := by rw [qapBusCol_eq] at hc hceq; omega
    have hlt : qapSpRow m y < qapSpRow m x := by rw [qapSpRow_eq, qapSpRow_eq]; nlinarith
    omega
  have hdCV : Disjoint sC sV := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨⟨y, r⟩, hmem2, heq⟩ := Finset.mem_image.mp hp2
    have hr := Finset.mem_Ico.mp (Finset.mem_sigma.mp hmem2).2
    dsimp only at hr
    have hceq : qapBusCol m y = qapBusCol m x := congrArg Prod.fst heq
    have hxy : y = x := by rw [qapBusCol_eq, qapBusCol_eq] at hceq; exact Fin.ext (by omega)
    subst hxy
    have hreq : r = qapSpRow m y := congrArg Prod.snd heq
    omega
  have hsub_all : sH ∪ sC ∪ sV ⊆ qapCells hm := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · intro p hp
      obtain ⟨⟨x, c⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
      have hc := Finset.mem_Ioo.mp (Finset.mem_sigma.mp hmem).2
      rw [mem_qapCells_iff, qapClassify_bus_wireH hm x hc.1 hc.2]; rfl
    · intro p hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      rw [mem_qapCells_iff, qapClassify_bus_turn14 hm x]; rfl
    · intro p hp
      obtain ⟨⟨x, r⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
      have hr := Finset.mem_Ico.mp (Finset.mem_sigma.mp hmem).2
      rw [mem_qapCells_iff, qapClassify_bus_wireV hm x hr.1 hr.2]; rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hH_eq, hC_eq, hV_eq,
    ← Finset.sum_union hdHC, ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdHV, hdCV⟩)]
  exact Finset.sum_le_sum_of_subset hsub_all

private theorem sum_AND_le {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (S : Finset (ℤ × ℤ)) :
    (∑ c ∈ Finset.Ico 0 (m : ℤ), qapTileDeficit hm I S (c, 0)) ≤
      ∑ p ∈ qapCells hm, tileAND hm I S p := by
  let sA : Finset (ℤ × ℤ) := (Finset.Ico 0 (m : ℤ)).image fun c ↦ (c, (0 : ℤ))
  have hinj : Set.InjOn (fun c : ℤ ↦ (c, (0 : ℤ))) (Finset.Ico 0 (m : ℤ)) :=
    fun _ _ _ _ h ↦ congrArg Prod.fst h
  have hsub : sA ⊆ qapCells hm := by
    intro p hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    have hc' := Finset.mem_Ico.mp hc
    rw [mem_qapCells_iff]
    by_cases hc0 : c = 0
    · subst hc0; rw [qapClassify_row0_turn12 hm]; rfl
    · rw [qapClassify_row0_and00 hm (by omega) hc'.2]; rfl
  have hval : (∑ c ∈ Finset.Ico 0 (m : ℤ), qapTileDeficit hm I S (c, 0)) =
      ∑ p ∈ sA, tileAND hm I S p := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc' := Finset.mem_Ico.mp hc
    dsimp only [tileAND]; simp [hc'.1, hc'.2]
  rw [hval]
  exact Finset.sum_le_sum_of_subset hsub

/-! ### Shared-Edge Bucket Embedding Lemma -/

private theorem sum_sharedEdges_buckets_le {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    (S : Finset (ℤ × ℤ)) :
    (∑ xi : Fin m × Fin m, ∑ r ∈ Finset.Ico (qapRow m xi.1 xi.2) (qapTopRow m),
        edgeDisagreement (qapCompiled hm I) S ((qapCol m xi.1 xi.2, r), .top)) +
    (∑ xi : Fin m × Fin m, ∑ c ∈ Finset.Ico (m : ℤ) (qapCol m xi.1 xi.2),
        edgeDisagreement (qapCompiled hm I) S ((c, qapRow m xi.1 xi.2), .right)) +
    (∑ x : Fin m, ∑ r ∈ Finset.Ico (qapSpRow m x) (qapRow m x ⟨0, hm⟩),
        edgeDisagreement (qapCompiled hm I) S (((m : ℤ), r), .top)) +
    (∑ x : Fin m, ∑ c ∈ Finset.Ico (qapBusCol m x) (m : ℤ),
        edgeDisagreement (qapCompiled hm I) S ((c, qapSpRow m x), .right)) +
    (∑ x : Fin m, ∑ r ∈ Finset.Ico 0 (qapSpRow m x),
        edgeDisagreement (qapCompiled hm I) S ((qapBusCol m x, r), .top)) +
    (∑ c ∈ Finset.Ico 0 ((m : ℤ) - 1),
        edgeDisagreement (qapCompiled hm I) S ((c, 0), .right)) ≤
      ∑ pe ∈ (qapCircuit hm I).sharedWireEdges, edgeDisagreement (qapCompiled hm I) S pe := by
  let eVert : Finset ((ℤ × ℤ) × Edge) :=
    ((Finset.univ : Finset (Fin m × Fin m)).sigma
      fun xi ↦ Finset.Ico (qapRow m xi.1 xi.2) (qapTopRow m)).image
        fun s ↦ ((qapCol m s.1.1 s.1.2, s.2), Edge.top)
  let eHoriz : Finset ((ℤ × ℤ) × Edge) :=
    ((Finset.univ : Finset (Fin m × Fin m)).sigma
      fun xi ↦ Finset.Ico (m : ℤ) (qapCol m xi.1 xi.2)).image
        fun s ↦ ((s.2, qapRow m s.1.1 s.1.2), Edge.right)
  let eOR : Finset ((ℤ × ℤ) × Edge) :=
    ((Finset.univ : Finset (Fin m)).sigma
      fun x ↦ Finset.Ico (qapSpRow m x) (qapRow m x ⟨0, hm⟩)).image
        fun s ↦ (((m : ℤ), s.2), Edge.top)
  let eBusH : Finset ((ℤ × ℤ) × Edge) :=
    ((Finset.univ : Finset (Fin m)).sigma
      fun x ↦ Finset.Ico (qapBusCol m x) (m : ℤ)).image
        fun s ↦ ((s.2, qapSpRow m s.1), Edge.right)
  let eBusV : Finset ((ℤ × ℤ) × Edge) :=
    ((Finset.univ : Finset (Fin m)).sigma
      fun x ↦ Finset.Ico 0 (qapSpRow m x)).image
        fun s ↦ ((qapBusCol m s.1, s.2), Edge.top)
  let eAND : Finset ((ℤ × ℤ) × Edge) :=
    (Finset.Ico 0 ((m : ℤ) - 1)).image fun c ↦ ((c, (0 : ℤ)), Edge.right)
  have heVert_eq :
      (∑ xi : Fin m × Fin m, ∑ r ∈ Finset.Ico (qapRow m xi.1 xi.2) (qapTopRow m),
          edgeDisagreement (qapCompiled hm I) S ((qapCol m xi.1 xi.2, r), .top)) =
        ∑ pe ∈ eVert, edgeDisagreement (qapCompiled hm I) S pe := by
    rw [← Finset.sum_sigma (Finset.univ : Finset (Fin m × Fin m))
      (fun xi ↦ Finset.Ico (qapRow m xi.1 xi.2) (qapTopRow m))
      (fun s ↦ edgeDisagreement (qapCompiled hm I) S ((qapCol m s.1.1 s.1.2, s.2), .top)),
      Finset.sum_image]
    intro a _ b _ heq
    have hp := congrArg Prod.fst heq
    obtain ⟨hx, hi⟩ := qapCol_inj (congrArg Prod.fst hp)
    have hr : a.2 = b.2 := congrArg Prod.snd hp
    rcases a with ⟨⟨x₁, i₁⟩, r₁⟩; rcases b with ⟨⟨x₂, i₂⟩, r₂⟩
    dsimp at hx hi hr; subst hx; subst hi; subst hr; rfl
  have heHoriz_eq :
      (∑ xi : Fin m × Fin m, ∑ c ∈ Finset.Ico (m : ℤ) (qapCol m xi.1 xi.2),
          edgeDisagreement (qapCompiled hm I) S ((c, qapRow m xi.1 xi.2), .right)) =
        ∑ pe ∈ eHoriz, edgeDisagreement (qapCompiled hm I) S pe := by
    rw [← Finset.sum_sigma (Finset.univ : Finset (Fin m × Fin m))
      (fun xi ↦ Finset.Ico (m : ℤ) (qapCol m xi.1 xi.2))
      (fun s ↦ edgeDisagreement (qapCompiled hm I) S ((s.2, qapRow m s.1.1 s.1.2), .right)),
      Finset.sum_image]
    intro a _ b _ heq
    have hp := congrArg Prod.fst heq
    have hc : a.2 = b.2 := congrArg Prod.fst hp
    obtain ⟨hx, hi⟩ := qapRow_inj (congrArg Prod.snd hp)
    rcases a with ⟨⟨x₁, i₁⟩, c₁⟩; rcases b with ⟨⟨x₂, i₂⟩, c₂⟩
    dsimp at hx hi hc; subst hx; subst hi; subst hc; rfl
  have heOR_eq :
      (∑ x : Fin m, ∑ r ∈ Finset.Ico (qapSpRow m x) (qapRow m x ⟨0, hm⟩),
          edgeDisagreement (qapCompiled hm I) S (((m : ℤ), r), .top)) =
        ∑ pe ∈ eOR, edgeDisagreement (qapCompiled hm I) S pe := by
    rw [← Finset.sum_sigma (Finset.univ : Finset (Fin m))
      (fun x ↦ Finset.Ico (qapSpRow m x) (qapRow m x ⟨0, hm⟩))
      (fun s ↦ edgeDisagreement (qapCompiled hm I) S (((m : ℤ), s.2), .top)),
      Finset.sum_image]
    intro a ha b hb heq
    have hr : a.2 = b.2 := congrArg (fun z ↦ z.1.2) heq
    have haI := Finset.mem_Ico.mp (Finset.mem_sigma.mp ha).2
    have hbI := Finset.mem_Ico.mp (Finset.mem_sigma.mp hb).2
    have h1 := or_block_div hm ⟨haI.1, le_of_lt haI.2⟩
    have h2 := or_block_div hm ⟨hbI.1, le_of_lt hbI.2⟩
    rw [hr] at h1
    have hx : a.1 = b.1 := Fin.ext (by omega)
    rcases a with ⟨x₁, r₁⟩; rcases b with ⟨x₂, r₂⟩
    dsimp at hx hr; subst hx; subst hr; rfl
  have heBusH_eq :
      (∑ x : Fin m, ∑ c ∈ Finset.Ico (qapBusCol m x) (m : ℤ),
          edgeDisagreement (qapCompiled hm I) S ((c, qapSpRow m x), .right)) =
        ∑ pe ∈ eBusH, edgeDisagreement (qapCompiled hm I) S pe := by
    rw [← Finset.sum_sigma (Finset.univ : Finset (Fin m))
      (fun x ↦ Finset.Ico (qapBusCol m x) (m : ℤ))
      (fun s ↦ edgeDisagreement (qapCompiled hm I) S ((s.2, qapSpRow m s.1), .right)),
      Finset.sum_image]
    intro a _ b _ heq
    have hc : a.2 = b.2 := congrArg (fun z ↦ z.1.1) heq
    have hr : qapSpRow m a.1 = qapSpRow m b.1 := congrArg (fun z ↦ z.1.2) heq
    have hx : a.1 = b.1 := by
      have := congrArg (fun z ↦ (z - 1) / ((m : ℤ) + 1)) hr
      rw [qapSpRow_div, qapSpRow_div] at this; exact Fin.ext (by omega)
    rcases a with ⟨x₁, c₁⟩; rcases b with ⟨x₂, c₂⟩
    dsimp at hx hc; subst hx; subst hc; rfl
  have heBusV_eq :
      (∑ x : Fin m, ∑ r ∈ Finset.Ico 0 (qapSpRow m x),
          edgeDisagreement (qapCompiled hm I) S ((qapBusCol m x, r), .top)) =
        ∑ pe ∈ eBusV, edgeDisagreement (qapCompiled hm I) S pe := by
    rw [← Finset.sum_sigma (Finset.univ : Finset (Fin m))
      (fun x ↦ Finset.Ico 0 (qapSpRow m x))
      (fun s ↦ edgeDisagreement (qapCompiled hm I) S ((qapBusCol m s.1, s.2), .top)),
      Finset.sum_image]
    intro a _ b _ heq
    have hc : qapBusCol m a.1 = qapBusCol m b.1 := congrArg (fun z ↦ z.1.1) heq
    have hr : a.2 = b.2 := congrArg (fun z ↦ z.1.2) heq
    have hx : a.1 = b.1 := by rw [qapBusCol_eq, qapBusCol_eq] at hc; exact Fin.ext (by omega)
    rcases a with ⟨x₁, r₁⟩; rcases b with ⟨x₂, r₂⟩
    dsimp at hx hr; subst hx; subst hr; rfl
  have heAND_eq :
      (∑ c ∈ Finset.Ico 0 ((m : ℤ) - 1),
          edgeDisagreement (qapCompiled hm I) S ((c, 0), .right)) =
        ∑ pe ∈ eAND, edgeDisagreement (qapCompiled hm I) S pe := by
    rw [Finset.sum_image]
    intro a _ b _ heq; exact congrArg (fun z ↦ z.1.1) heq
  have heSub_all : eVert ∪ eHoriz ∪ eOR ∪ eBusH ∪ eBusV ∪ eAND ⊆
      (qapCircuit hm I).sharedWireEdges := by
    have hclosed := (WeightedCircuit.isClosed_iff _).mp (qapCircuit_isClosed hm I)
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_) ?_) ?_
    · intro pe hpe
      obtain ⟨⟨⟨x, i⟩, r⟩, hmem, rfl⟩ := Finset.mem_image.mp hpe
      have hr := Finset.mem_Ico.mp (Finset.mem_sigma.mp hmem).2
      dsimp only at hr
      have hcell : (qapCol m x i, r) ∈ (qapCircuit hm I).cells ∧
          Edge.top ∈ ((qapCircuit hm I).tile (qapCol m x i, r)).wires := by
        by_cases heq : r = qapRow m x i
        · subst heq
          exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_turnCorner]; rfl,
            by rw [qapCircuit_tile_of_some hm I (qapClassify_turnCorner hm x i)]; simp⟩
        · have hseg := qapCell_vert_segment hm I x i (by omega) hr.2; exact ⟨hseg.1, hseg.2.1⟩
      exact (WeightedCircuit.mem_sharedWireEdges_iff (qapCircuit hm I)).mpr
        ⟨hcell.1, Or.inr rfl, hcell.2, hclosed _ hcell.1 _ hcell.2⟩
    · intro pe hpe
      obtain ⟨⟨⟨x, i⟩, c⟩, hmem, rfl⟩ := Finset.mem_image.mp hpe
      have hc := Finset.mem_Ico.mp (Finset.mem_sigma.mp hmem).2
      dsimp only at hc
      have hcell : (c, qapRow m x i) ∈ (qapCircuit hm I).cells ∧
          Edge.right ∈ ((qapCircuit hm I).tile (c, qapRow m x i)).wires := by
        by_cases heq : c = (m : ℤ)
        · subst heq
          by_cases hi0 : i.1 = 0
          · have hi' : i = ⟨0, hm⟩ := Fin.ext hi0; subst hi'
            exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_colM_turn14]; rfl,
              by rw [qapCircuit_tile_of_some hm I (qapClassify_colM_turn14 hm x)]; simp⟩
          · exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff,
                qapClassify_colM_or11 hm x i (Nat.pos_of_ne_zero hi0)]; rfl,
              by rw [qapCircuit_tile_of_some hm I
                  (qapClassify_colM_or11 hm x i (Nat.pos_of_ne_zero hi0))]; simp⟩
        · have hseg := qapCell_horiz_segment hm I x i (by omega) hc.2; exact ⟨hseg.1, hseg.2.1⟩
      exact (WeightedCircuit.mem_sharedWireEdges_iff (qapCircuit hm I)).mpr
        ⟨hcell.1, Or.inl rfl, hcell.2, hclosed _ hcell.1 _ hcell.2⟩
    · intro pe hpe
      obtain ⟨⟨x, r⟩, hmem, rfl⟩ := Finset.mem_image.mp hpe
      have hr := Finset.mem_Ico.mp (Finset.mem_sigma.mp hmem).2
      dsimp only at hr
      have hcell : ((m : ℤ), r) ∈ (qapCircuit hm I).cells ∧
          Edge.top ∈ ((qapCircuit hm I).tile ((m : ℤ), r)).wires := by
        by_cases heq : r = qapSpRow m x
        · subst heq
          exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_colM_turn23]; rfl,
            by rw [qapCircuit_tile_of_some hm I (qapClassify_colM_turn23 hm x)]; simp⟩
        · have hsub : 0 ≤ r - qapSpRow m x ∧ r - qapSpRow m x < (m : ℤ) := by
            simp only [qapSpRow_eq, qapRow_eq] at hr ⊢; omega
          let i : Fin m := ⟨((m : ℤ) - (r - qapSpRow m x)).toNat, by omega⟩
          have hr_eq : r = qapRow m x i := by
            rw [qapSpRow_eq] at hsub; rw [qapRow_eq]; dsimp only [i]; rw [qapSpRow_eq]; omega
          have hi0 : 0 < i.1 := by dsimp [i]; omega
          rw [hr_eq]
          exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff,
              qapClassify_colM_or11 hm x i hi0]; rfl,
            by rw [qapCircuit_tile_of_some hm I (qapClassify_colM_or11 hm x i hi0)]; simp⟩
      exact (WeightedCircuit.mem_sharedWireEdges_iff (qapCircuit hm I)).mpr
        ⟨hcell.1, Or.inr rfl, hcell.2, hclosed _ hcell.1 _ hcell.2⟩
    · intro pe hpe
      obtain ⟨⟨x, c⟩, hmem, rfl⟩ := Finset.mem_image.mp hpe
      have hc := Finset.mem_Ico.mp (Finset.mem_sigma.mp hmem).2
      dsimp only at hc
      have hcell : (c, qapSpRow m x) ∈ (qapCircuit hm I).cells ∧
          Edge.right ∈ ((qapCircuit hm I).tile (c, qapSpRow m x)).wires := by
        by_cases heq : c = qapBusCol m x
        · subst heq
          exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_bus_turn14]; rfl,
            by rw [qapCircuit_tile_of_some hm I (qapClassify_bus_turn14 hm x)]; simp⟩
        · exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff,
              qapClassify_bus_wireH hm x (by omega) hc.2]; rfl,
            by rw [qapCircuit_tile_of_some hm I (qapClassify_bus_wireH hm x (by omega) hc.2)]
               simp⟩
      exact (WeightedCircuit.mem_sharedWireEdges_iff (qapCircuit hm I)).mpr
        ⟨hcell.1, Or.inl rfl, hcell.2, hclosed _ hcell.1 _ hcell.2⟩
    · intro pe hpe
      obtain ⟨⟨x, r⟩, hmem, rfl⟩ := Finset.mem_image.mp hpe
      have hr := Finset.mem_Ico.mp (Finset.mem_sigma.mp hmem).2
      dsimp only at hr
      have hcell : (qapBusCol m x, r) ∈ (qapCircuit hm I).cells ∧
          Edge.top ∈ ((qapCircuit hm I).tile (qapBusCol m x, r)).wires := by
        by_cases hr0 : r = 0
        · subst hr0
          by_cases hbc0 : qapBusCol m x = 0
          · rw [hbc0]
            exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_row0_turn12]; rfl,
              by rw [qapCircuit_tile_of_some hm I (qapClassify_row0_turn12 hm)]; simp⟩
          · have hbc_b : 1 ≤ qapBusCol m x ∧ qapBusCol m x < (m : ℤ) := by
              rw [qapBusCol_eq] at hbc0 ⊢; omega
            exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff,
                qapClassify_row0_and00 hm hbc_b.1 hbc_b.2]; rfl,
              by rw [qapCircuit_tile_of_some hm I (qapClassify_row0_and00 hm hbc_b.1 hbc_b.2)]
                 simp⟩
        · exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff,
              qapClassify_bus_wireV hm x (by omega) hr.2]; rfl,
            by rw [qapCircuit_tile_of_some hm I (qapClassify_bus_wireV hm x (by omega) hr.2)]
               simp⟩
      exact (WeightedCircuit.mem_sharedWireEdges_iff (qapCircuit hm I)).mpr
        ⟨hcell.1, Or.inr rfl, hcell.2, hclosed _ hcell.1 _ hcell.2⟩
    · intro pe hpe
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hpe
      have hc' := Finset.mem_Ico.mp hc
      have hcell : (c, (0 : ℤ)) ∈ (qapCircuit hm I).cells ∧
          Edge.right ∈ ((qapCircuit hm I).tile (c, (0 : ℤ))).wires := by
        by_cases hc0 : c = 0
        · subst hc0
          exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff, qapClassify_row0_turn12]; rfl,
            by rw [qapCircuit_tile_of_some hm I (qapClassify_row0_turn12 hm)]; simp⟩
        · exact ⟨by rw [qapCircuit_cells_eq, mem_qapCells_iff,
              qapClassify_row0_and00 hm (by omega) (by omega)]; rfl,
            by rw [qapCircuit_tile_of_some hm I (qapClassify_row0_and00 hm (by omega) (by omega))]
               simp⟩
      exact (WeightedCircuit.mem_sharedWireEdges_iff (qapCircuit hm I)).mpr
        ⟨hcell.1, Or.inl rfl, hcell.2, hclosed _ hcell.1 _ hcell.2⟩
  have hd1 : Disjoint eVert eHoriz := by
    rw [Finset.disjoint_left]; intro pe h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; have he := congrArg Prod.snd h; cases he
  have hd2 : Disjoint (eVert ∪ eHoriz) eOR := by
    rw [Finset.disjoint_union_left]; constructor
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨⟨⟨x, i⟩, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      have hc := congrArg (fun z ↦ z.1.1) h; have hcb := qapCol_bounds x i; dsimp at hc; omega
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; have he := congrArg Prod.snd h; cases he
  have hd3 : Disjoint (eVert ∪ eHoriz ∪ eOR) eBusH := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]; refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; have he := congrArg Prod.snd h; cases he
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨⟨_, c⟩, hmem, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨_, c'⟩, hmem', h⟩ := Finset.mem_image.mp h2
      have hc1 := Finset.mem_Ico.mp (Finset.mem_sigma.mp hmem).2
      have hc2 := Finset.mem_Ico.mp (Finset.mem_sigma.mp hmem').2
      dsimp only at hc1 hc2
      have hceq := congrArg (fun z ↦ z.1.1) h; dsimp at hceq; omega
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; have he := congrArg Prod.snd h; cases he
  have hd4 : Disjoint (eVert ∪ eHoriz ∪ eOR ∪ eBusH) eBusV := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨⟨⟨x, i⟩, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨y, _⟩, _, h⟩ := Finset.mem_image.mp h2
      have hc := congrArg (fun z ↦ z.1.1) h; have hcb := qapCol_bounds x i
      dsimp only at hc; rw [qapBusCol_eq] at hc; omega
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; have he := congrArg Prod.snd h; cases he
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨y, _⟩, _, h⟩ := Finset.mem_image.mp h2
      have hc := congrArg (fun z ↦ z.1.1) h; dsimp only at hc; rw [qapBusCol_eq] at hc; omega
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; have he := congrArg Prod.snd h; cases he
  have hd5 : Disjoint (eVert ∪ eHoriz ∪ eOR ∪ eBusH ∪ eBusV) eAND := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left,
      Finset.disjoint_union_left]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; have he := congrArg Prod.snd h; cases he
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨⟨⟨x, i⟩, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      have hr := congrArg (fun z ↦ z.1.2) h; have hrb := qapRow_bounds x i; dsimp at hr; omega
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; have he := congrArg Prod.snd h; cases he
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨⟨x, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      have hr := congrArg (fun z ↦ z.1.2) h; have hrb := qapSpRow_bounds x; dsimp at hr; omega
    · rw [Finset.disjoint_left]; intro pe h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; have he := congrArg Prod.snd h; cases he
  rw [heVert_eq, heHoriz_eq, heOR_eq, heBusH_eq, heBusV_eq, heAND_eq]
  calc
    (∑ pe ∈ eVert, edgeDisagreement (qapCompiled hm I) S pe) +
    (∑ pe ∈ eHoriz, edgeDisagreement (qapCompiled hm I) S pe) +
    (∑ pe ∈ eOR, edgeDisagreement (qapCompiled hm I) S pe) +
    (∑ pe ∈ eBusH, edgeDisagreement (qapCompiled hm I) S pe) +
    (∑ pe ∈ eBusV, edgeDisagreement (qapCompiled hm I) S pe) +
    (∑ pe ∈ eAND, edgeDisagreement (qapCompiled hm I) S pe)
      = ∑ pe ∈ eVert ∪ eHoriz ∪ eOR ∪ eBusH ∪ eBusV ∪ eAND,
          edgeDisagreement (qapCompiled hm I) S pe := by
        rw [Finset.sum_union hd5, Finset.sum_union hd4, Finset.sum_union hd3,
          Finset.sum_union hd2, Finset.sum_union hd1]
    _ ≤ ∑ pe ∈ (qapCircuit hm I).sharedWireEdges, edgeDisagreement (qapCompiled hm I) S pe :=
        Finset.sum_le_sum_of_subset heSub_all

/-! ### Grand Five-Bucket Deficit Inequality -/

/-- **Grand 5-bucket deficit inequality**: the sum of the five disjoint region deficits is at most
`qapTotalDeficit hm I S`. -/
theorem qapDeficit_five_bucket_le {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {S : Finset (ℤ × ℤ)} (hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ))) :
    (∑ xi : Fin m × Fin m, qapWireDef hm I S xi) +
      qapColCollDef hm I S +
      (∑ x : Fin m, qapORDef hm I S x) +
      (∑ x : Fin m, qapBusDef hm I S x) +
      qapANDDef hm I S ≤
      qapTotalDeficit hm I S := by
  have htiles_all :
      (∑ p ∈ qapCells hm, tileVert hm I S p) + (∑ p ∈ qapCells hm, tileHoriz hm I S p) +
      (∑ p ∈ qapCells hm, tileCorner hm I S p) + (∑ p ∈ qapCells hm, tileColl hm I S p) +
      (∑ p ∈ qapCells hm, tileOR hm I S p) + (∑ p ∈ qapCells hm, tileBus hm I S p) +
      (∑ p ∈ qapCells hm, tileAND hm I S p) ≤
        ∑ p ∈ qapCells hm, qapTileDeficit hm I S p := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp ↦ cell_sum_le_tileDeficit hm I hSind hp
  have h1 := sum_vert_le hm I S
  have h2 := sum_horiz_le hm I S
  have h3 := sum_corner_le hm I S
  have h4 := sum_coll_le hm I S
  have h5 := sum_OR_le hm I S
  have h6 := sum_bus_le hm I S
  have h7 := sum_AND_le hm I S
  have he := sum_sharedEdges_buckets_le hm I S
  have hwire :
      (∑ xi : Fin m × Fin m, qapWireDef hm I S xi) =
        (∑ xi : Fin m × Fin m, ∑ r ∈ Finset.Ioo (qapRow m xi.1 xi.2) (qapTopRow m),
            if qapLocalWVal hm I S (qapCol m xi.1 xi.2, r) .top ≠
                qapLocalWVal hm I S (qapCol m xi.1 xi.2, r) .bottom then 1 else 0) +
        (∑ xi : Fin m × Fin m, ∑ r ∈ Finset.Ico (qapRow m xi.1 xi.2) (qapTopRow m),
            edgeDisagreement (qapCompiled hm I) S ((qapCol m xi.1 xi.2, r), .top)) +
        (∑ xi : Fin m × Fin m,
            if qapLocalWVal hm I S (qapCol m xi.1 xi.2, qapRow m xi.1 xi.2) .top ≠
                qapLocalWVal hm I S (qapCol m xi.1 xi.2, qapRow m xi.1 xi.2) .left then 1 else 0) +
        (∑ xi : Fin m × Fin m, ∑ c ∈ Finset.Ico ((m : ℤ) + 1) (qapCol m xi.1 xi.2),
            if qapLocalWVal hm I S (c, qapRow m xi.1 xi.2) .right ≠
                qapLocalWVal hm I S (c, qapRow m xi.1 xi.2) .left then 1 else 0) +
        (∑ xi : Fin m × Fin m, ∑ c ∈ Finset.Ico (m : ℤ) (qapCol m xi.1 xi.2),
            edgeDisagreement (qapCompiled hm I) S ((c, qapRow m xi.1 xi.2), .right)) := by
    have hwire_pt : ∀ xi : Fin m × Fin m,
        qapWireDef hm I S xi =
          (∑ r ∈ Finset.Ioo (qapRow m xi.1 xi.2) (qapTopRow m),
              if qapLocalWVal hm I S (qapCol m xi.1 xi.2, r) .top ≠
                  qapLocalWVal hm I S (qapCol m xi.1 xi.2, r) .bottom then 1 else 0) +
          (∑ r ∈ Finset.Ico (qapRow m xi.1 xi.2) (qapTopRow m),
              edgeDisagreement (qapCompiled hm I) S ((qapCol m xi.1 xi.2, r), .top)) +
          (if qapLocalWVal hm I S (qapCol m xi.1 xi.2, qapRow m xi.1 xi.2) .top ≠
              qapLocalWVal hm I S (qapCol m xi.1 xi.2, qapRow m xi.1 xi.2) .left then 1 else 0) +
          (∑ c ∈ Finset.Ico ((m : ℤ) + 1) (qapCol m xi.1 xi.2),
              if qapLocalWVal hm I S (c, qapRow m xi.1 xi.2) .right ≠
                  qapLocalWVal hm I S (c, qapRow m xi.1 xi.2) .left then 1 else 0) +
          (∑ c ∈ Finset.Ico (m : ℤ) (qapCol m xi.1 xi.2),
              edgeDisagreement (qapCompiled hm I) S ((c, qapRow m xi.1 xi.2), .right)) :=
      fun ⟨x, i⟩ ↦ qapWireDef_eq hm I S x i
    simp only [hwire_pt, Finset.sum_add_distrib]
  have hOR :
      (∑ x : Fin m, qapORDef hm I S x) =
        (∑ x : Fin m, ∑ r ∈ Finset.Icc (qapSpRow m x) (qapRow m x ⟨0, hm⟩),
            qapTileDeficit hm I S ((m : ℤ), r)) +
        (∑ x : Fin m, ∑ r ∈ Finset.Ico (qapSpRow m x) (qapRow m x ⟨0, hm⟩),
            edgeDisagreement (qapCompiled hm I) S (((m : ℤ), r), .top)) := by
    simp only [qapORDef_eq, Finset.sum_add_distrib]
  have hBus :
      (∑ x : Fin m, qapBusDef hm I S x) =
        (∑ x : Fin m,
            ((∑ c ∈ Finset.Ioo (qapBusCol m x) (m : ℤ), qapTileDeficit hm I S (c, qapSpRow m x)) +
              qapTileDeficit hm I S (qapBusCol m x, qapSpRow m x) +
              (∑ r ∈ Finset.Ico 1 (qapSpRow m x), qapTileDeficit hm I S (qapBusCol m x, r)))) +
        (∑ x : Fin m, ∑ c ∈ Finset.Ico (qapBusCol m x) (m : ℤ),
            edgeDisagreement (qapCompiled hm I) S ((c, qapSpRow m x), .right)) +
        (∑ x : Fin m, ∑ r ∈ Finset.Ico 0 (qapSpRow m x),
            edgeDisagreement (qapCompiled hm I) S ((qapBusCol m x, r), .top)) := by
    simp only [qapBusDef_eq, Finset.sum_add_distrib]; omega
  rw [qapTotalDeficit_eq, qapANDDef_eq, hwire, hOR, hBus]
  omega

end Papers.arxiv_2505_00182

end
