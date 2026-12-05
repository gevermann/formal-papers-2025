module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Islas, Benjamín A. Itzá Ortiz, Rocío
   Leonel, "Generalized cell maps", arXiv:2501.14126, https://arxiv.org/abs/2501.14126. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14126.Examples

/-!
# Topologist's Sine-Curve Example (`arXiv:2501.14126`, Section 2)

This module formalizes the zigzag topologist's sine-curve example (Example 2.6, lines 555–595) of
Carlos Islas, Benjamín A. Itzá-Ortiz, and Rocío Leonel, *Generalized cell maps*
(`main.tex`, `arXiv:2501.14126`):

- `ex26LiteralH_not_isGCellStructure`: the literal star relation `s_n` connecting `[1/2, 1]` only
  to `1/2` (lines 582–584) fails transitivity of `limitRel`, so `ex26LiteralH` is not a g-cell
  structure.
- `ex26_continuous_quotMap_no_continuous_lift`: replacing `s_n` with its transitive closure
  `Δ ∪ [1/2, 1]^2` yields a g-cell structure `ex26H` and an explicit continuous quotient map
  `ex26F : G^* → H^*` from `ex26G = [0, 1]_Δ` (whose inverse image of the collapsed bar at
  `1/2` oscillates infinitely between `1/2` and `1` at coordinate `0`), so that no continuous
  weak g-cell lift `f : G_∞ → H_∞` can satisfy `WeakGCellMap.quotMap hf = ex26F`.

## Main declarations

* `Papers.«arxiv-2501.14126».ex26G`, `Papers.«arxiv-2501.14126».ex26LiteralH`,
  `Papers.«arxiv-2501.14126».ex26H`, `Papers.«arxiv-2501.14126».ex26F`.
* `Papers.«arxiv-2501.14126».ex26LiteralH_not_isGCellStructure`,
  `Papers.«arxiv-2501.14126».ex26_continuous_quotMap_no_continuous_lift`.

## Source correspondence

* `main.tex` (`arXiv:2501.14126`):
  - Section 2 Example 2.6 (lines 555–595): `ex26G`, `ex26LiteralH`,
    `ex26LiteralH_not_isGCellStructure`, `ex26H`, `ex26F`,
    `ex26_continuous_quotMap_no_continuous_lift`.
-/

public section

open Filter Set

namespace Papers.arxiv_2501_14126

open Topology

section BondingAndGraphs

/-- Piecewise-linear zigzag bonding map on `[0, 1]` producing the topologist's sine curve. -/
@[expose] noncomputable def ex26BondFun (x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then 4 * x
  else if x ≤ 1 / 2 then 3 / 2 - 2 * x
  else x

private lemma continuous_ex26BondFun : Continuous ex26BondFun := by
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun x hx ↦ ?_
  · refine Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const fun x hx ↦ ?_
    linarith
  · rw [hx]
    simp only [show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
    norm_num

private lemma ex26BondFun_ge_half_of_mem {u : ℝ} (h1 : 1 / 8 ≤ u) (h2 : u ≤ 1 / 2) :
    1 / 2 ≤ ex26BondFun u ∧ ex26BondFun u ≤ 1 := by
  unfold ex26BondFun
  split_ifs <;> constructor <;> linarith

lemma ex26BondFun_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ex26BondFun x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ex26BondFun
  split_ifs with h1 h2
  · constructor <;> linarith [hx.1]
  · constructor <;> linarith
  · exact hx

lemma ex26BondFun_eq_self {x : ℝ} (hx : 1 / 2 ≤ x) : ex26BondFun x = x := by
  unfold ex26BondFun
  split_ifs with h1 h2
  · linarith
  · have : x = 1 / 2 := le_antisymm h2 hx
    linarith
  · rfl

/-- Restriction of `ex26BondFun` to `[0, 1]`. -/
@[expose] noncomputable def ex26Bond (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨ex26BondFun x.1, ex26BondFun_mem_Icc x.2⟩

lemma continuous_ex26Bond : Continuous ex26Bond :=
  (continuous_ex26BondFun.comp continuous_subtype_val).subtype_mk _

/-- Constant cellular inverse sequence on `[0, 1]` with diagonal relation for the zigzag
sine-curve example. -/
@[expose] def ex26G : CellularInverseSeq.{0} :=
  CellularInverseSeq.const unitIccGraphOfEq

instance instIsGCellStructureEx26G : IsGCellStructure ex26G :=
  ⟨fun {_ _ _} huv hvw n ↦ (huv n).trans (hvw n)⟩

/-- Literal star-shaped relation on `[0, 1]` connecting `[1/2, 1]` only to `1/2`. -/
@[expose] def ex26LiteralGraph : CellularGraph.{0} where
  carrier := Set.Icc (0 : ℝ) 1
  nonempty := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  rel a b := a = b ∨ (1 / 2 ≤ a.1 ∧ b.1 = 1 / 2) ∨ (1 / 2 ≤ b.1 ∧ a.1 = 1 / 2)
  refl _ := Or.inl rfl
  symm := by
    rintro a b (rfl | ⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)

/-- Literal cellular inverse sequence for the topologist's sine-curve example. -/
@[expose] noncomputable def ex26LiteralH : CellularInverseSeq.{0} where
  graph _ := ex26LiteralGraph
  bond _ := ex26Bond
  continuous_bond _ := continuous_ex26Bond
  map_rel_bond := by
    rintro _ a b (rfl | ⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · change 1 / 2 ≤ ex26BondFun a.1
        rw [ex26BondFun_eq_self ha]; exact ha
      · change ex26BondFun b.1 = 1 / 2
        rw [ex26BondFun_eq_self (by rw [hb])]
        exact hb
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · change 1 / 2 ≤ ex26BondFun b.1
        rw [ex26BondFun_eq_self hb]; exact hb
      · change ex26BondFun a.1 = 1 / 2
        rw [ex26BondFun_eq_self (by rw [ha])]
        exact ha

/-- Under the literal relation `s_n = Δ ∪ ([1/2, 1] × {1/2}) ∪ ({1/2} × [1/2, 1])`,
`ex26LiteralH` fails transitivity of `limitRel` and is therefore not a g-cell structure. -/
theorem ex26LiteralH_not_isGCellStructure : ¬ IsGCellStructure ex26LiteralH := by
  intro hg
  let p34 : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
  let p12 : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let p1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hconst : ∀ p : Set.Icc (0 : ℝ) 1, 1 / 2 ≤ p.1 →
      ∀ n : ℕ, ex26Bond p = p := fun p hp _ ↦ Subtype.ext (ex26BondFun_eq_self hp)
  let t34 : InverseLimit ex26LiteralH.toInverseSeq :=
    ⟨fun _ ↦ p34, fun n ↦ hconst p34 (by norm_num [p34]) n⟩
  let t12 : InverseLimit ex26LiteralH.toInverseSeq :=
    ⟨fun _ ↦ p12, fun n ↦ hconst p12 (by norm_num [p12]) n⟩
  let t1 : InverseLimit ex26LiteralH.toInverseSeq :=
    ⟨fun _ ↦ p1, fun n ↦ hconst p1 (by norm_num [p1]) n⟩
  have h1 : ex26LiteralH.limitRel t34 t12 := fun _ ↦ Or.inr (Or.inl ⟨by norm_num [p34], rfl⟩)
  have h2 : ex26LiteralH.limitRel t12 t1 := fun _ ↦ Or.inr (Or.inr ⟨by norm_num [p1], rfl⟩)
  have h3 := (hg.limitRel_trans h1 h2) 0
  rcases h3 with h | ⟨_, h⟩ | ⟨_, h⟩
  · have := congrArg Subtype.val h
    dsimp [t34, t1, p34, p1] at this
    norm_num at this
  · dsimp [t1, p1] at h
    norm_num at h
  · dsimp [t34, p34] at h
    norm_num at h

/-- Transitive-closure graph `Δ ∪ [1/2, 1]^2` on `[0, 1]`. -/
@[expose] def ex26Graph : CellularGraph.{0} where
  carrier := Set.Icc (0 : ℝ) 1
  nonempty := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  rel a b := a = b ∨ (1 / 2 ≤ a.1 ∧ 1 / 2 ≤ b.1)
  refl _ := Or.inl rfl
  symm := by
    rintro a b (rfl | ⟨ha, hb⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, ha⟩

/-- Repaired g-cell structure for the topologist's sine-curve example. -/
@[expose] noncomputable def ex26H : CellularInverseSeq.{0} where
  graph _ := ex26Graph
  bond _ := ex26Bond
  continuous_bond _ := continuous_ex26Bond
  map_rel_bond := by
    rintro _ a b (rfl | ⟨ha, hb⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · change 1 / 2 ≤ ex26BondFun a.1
        rw [ex26BondFun_eq_self ha]; exact ha
      · change 1 / 2 ≤ ex26BondFun b.1
        rw [ex26BondFun_eq_self hb]; exact hb

instance instIsGCellStructureEx26H : IsGCellStructure ex26H := by
  refine ⟨fun {u v w} huv hvw n ↦ ?_⟩
  rcases huv n with h1 | ⟨hu, hv⟩
  · rw [h1]; exact hvw n
  · rcases hvw n with h2 | ⟨_, hw⟩
    · rw [← h2]; exact Or.inr ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hw⟩

end BondingAndGraphs

section ZigzagCurve

private noncomputable def ex26ZigCoord (n : ℕ) (u : ℝ) (k : ℕ) : ℝ :=
  let uc := max (1 / 8 : ℝ) (min (1 / 2) u)
  if k ≤ n then ex26BondFun uc else uc / 4 ^ (k - (n + 1))

private lemma ex26ZigCoord_mem_Icc (n : ℕ) (u : ℝ) (k : ℕ) :
    ex26ZigCoord n u k ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [ex26ZigCoord]
  have h1 : (1 / 8 : ℝ) ≤ max (1 / 8 : ℝ) (min (1 / 2) u) := le_max_left _ _
  have h2 : max (1 / 8 : ℝ) (min (1 / 2) u) ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  split_ifs
  · exact ex26BondFun_mem_Icc ⟨by linarith, by linarith⟩
  · constructor
    · positivity
    · have hpow : (1 : ℝ) ≤ 4 ^ (k - (n + 1)) := by
        exact_mod_cast Nat.one_le_pow (k - (n + 1)) 4 (by omega)
      exact div_le_one_of_le₀ (by linarith) (by positivity)

private lemma ex26ZigCoord_bond (n : ℕ) (u : ℝ) (k : ℕ) :
    ex26BondFun (ex26ZigCoord n u (k + 1)) = ex26ZigCoord n u k := by
  dsimp [ex26ZigCoord]
  have h1 : (1 / 8 : ℝ) ≤ max (1 / 8 : ℝ) (min (1 / 2) u) := le_max_left _ _
  have h2 : max (1 / 8 : ℝ) (min (1 / 2) u) ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  by_cases hkn : k + 1 ≤ n
  · have hk : k ≤ n := Nat.le_of_succ_le hkn
    simp only [hkn, hk, ↓reduceIte]
    exact ex26BondFun_eq_self (ex26BondFun_ge_half_of_mem h1 h2).1
  · by_cases hk : k ≤ n
    · have hkn_eq : k = n := by omega
      subst hkn_eq
      simp only [Nat.not_succ_le_self, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, div_one]
    · have hsub : k + 1 - (n + 1) = (k - (n + 1)) + 1 := by omega
      simp only [hkn, hk, ↓reduceIte, hsub]
      set uc := max (1 / 8 : ℝ) (min (1 / 2) u)
      set m := k - (n + 1)
      have hle : uc / 4 ^ (m + 1) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ 4 ^ m := by exact_mod_cast Nat.one_le_pow m 4 (by omega)
        rw [pow_succ]
        nlinarith
      unfold ex26BondFun
      simp only [hle, ↓reduceIte]
      rw [pow_succ]
      field_simp

private lemma ex26ZigCoord_endpoint (n : ℕ) (k : ℕ) :
    ex26ZigCoord n (1 / 2) k = ex26ZigCoord (n + 1) (1 / 8) k := by
  dsimp [ex26ZigCoord]
  have hmax1 : max (1 / 8 : ℝ) (min (1 / 2) (1 / 2)) = 1 / 2 := by norm_num
  have hmax2 : max (1 / 8 : ℝ) (min (1 / 2) (1 / 8)) = 1 / 8 := by norm_num
  rw [hmax1, hmax2]
  by_cases hkn : k ≤ n
  · have hkn1 : k ≤ n + 1 := Nat.le_succ_of_le hkn
    simp only [hkn, hkn1, ↓reduceIte]
    norm_num [ex26BondFun]
  · by_cases hkn1 : k ≤ n + 1
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      simp only [hkn, hkn1, ↓reduceIte]
      norm_num [ex26BondFun]
    · have hsub : k - (n + 1) = (k - (n + 2)) + 1 := by omega
      simp only [hkn, hkn1, ↓reduceIte]
      rw [show n + 1 + 1 = n + 2 by rfl, hsub, pow_succ']
      ring

private noncomputable def ex26Zig (n : ℕ) (u : ℝ) : InverseLimit ex26H.toInverseSeq where
  val k := ⟨ex26ZigCoord n u k, ex26ZigCoord_mem_Icc n u k⟩
  property k := Subtype.ext (ex26ZigCoord_bond n u k)

private lemma continuous_ex26Zig (n : ℕ) :
    let _ : ∀ k, TopologicalSpace (ex26H.toInverseSeq.obj k) := fun k ↦ (ex26H.graph k).topology
    Continuous (ex26Zig n) := by
  intro _
  refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
  refine Continuous.subtype_mk ?_ _
  dsimp [ex26ZigCoord]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    exact continuous_ex26BondFun.comp (continuous_const.max (continuous_const.min continuous_id))
  · simp only [hkn, ↓reduceIte]
    exact (continuous_const.max (continuous_const.min continuous_id)).div_const _

private noncomputable def ex26Param (k : ℕ) (t : ℝ) : ℝ :=
  1 / 8 + (3 / 8) * ((1 / (k + 1 : ℝ) - t) / (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)))

private lemma continuous_ex26Param (k : ℕ) : Continuous (ex26Param k) := by
  unfold ex26Param
  fun_prop

private lemma ex26Param_left (k : ℕ) : ex26Param k (1 / (k + 2 : ℝ)) = 1 / 2 := by
  unfold ex26Param
  have hne : (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) ≠ 0 := by
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have : (1 / (k + 2 : ℝ)) < 1 / (k + 1 : ℝ) :=
      one_div_lt_one_div_of_lt hk1 (by linarith)
    linarith
  rw [div_self hne]
  ring

private lemma ex26Param_right (k : ℕ) : ex26Param k (1 / (k + 1 : ℝ)) = 1 / 8 := by
  unfold ex26Param
  simp

private lemma ex26Param_mem {k : ℕ} {t : ℝ} (ht1 : 1 / (k + 2 : ℝ) < t)
    (ht2 : t ≤ 1 / (k + 1 : ℝ)) :
    1 / 8 ≤ ex26Param k t ∧ ex26Param k t < 1 / 2 := by
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hden : 0 < 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := by
    have := one_div_lt_one_div_of_lt hk1 (by linarith : (k + 1 : ℝ) < k + 2)
    linarith
  have h1 : 0 ≤ (1 / (k + 1 : ℝ) - t) / (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) :=
    div_nonneg (by linarith) hden.le
  have h2 : (1 / (k + 1 : ℝ) - t) / (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) < 1 := by
    rw [div_lt_one hden]
    linarith
  unfold ex26Param
  constructor <;> linarith

private noncomputable def ex26Index (t : ℝ) : ℕ :=
  Nat.floor (1 / t) - 1

private noncomputable def ex26CurveRaw (t : ℝ) : InverseLimit ex26H.toInverseSeq :=
  ex26Zig (ex26Index t) (ex26Param (ex26Index t) t)

private lemma ex26CurveRaw_eq_on_Icc (k : ℕ) {t : ℝ}
    (ht1 : 1 / (k + 2 : ℝ) ≤ t) (ht2 : t ≤ 1 / (k + 1 : ℝ)) :
    ex26CurveRaw t = ex26Zig k (ex26Param k t) := by
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hk2 : (0 : ℝ) < k + 2 := by positivity
  by_cases heq : t = 1 / (k + 2 : ℝ)
  · subst heq
    have hfl : Nat.floor (1 / (1 / (k + 2 : ℝ))) = k + 2 := by
      rw [one_div_one_div, show (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) by push_cast; ring]
      exact Nat.floor_natCast (k + 2)
    have hidx : ex26Index (1 / (k + 2 : ℝ)) = k + 1 := by
      dsimp [ex26Index]
      rw [hfl]
      omega
    dsimp [ex26CurveRaw]
    rw [hidx, show (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring, ex26Param_right (k + 1)]
    rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring, ex26Param_left k]
    ext m
    exact Subtype.ext (ex26ZigCoord_endpoint k m).symm
  · have ht1_lt : 1 / (k + 2 : ℝ) < t := lt_of_le_of_ne ht1 (Ne.symm heq)
    have ht_pos : 0 < t := lt_trans (by positivity) ht1_lt
    have hinv1 : (k + 1 : ℝ) ≤ 1 / t := (le_one_div ht_pos hk1).mp ht2
    have hinv2 : 1 / t < (k + 2 : ℝ) := (one_div_lt hk2 ht_pos).mp ht1_lt
    have hfl : Nat.floor (1 / t) = k + 1 := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hidx : ex26Index t = k := by
      dsimp [ex26Index]
      rw [hfl]
      omega
    dsimp [ex26CurveRaw]
    rw [hidx]

private lemma ex26CurveRaw_continuousOn_Icc (N : ℕ) :
    let _ : ∀ k, TopologicalSpace (ex26H.toInverseSeq.obj k) := fun k ↦ (ex26H.graph k).topology
    ContinuousOn ex26CurveRaw (Set.Icc (1 / (N + 2 : ℝ)) 1) := by
  intro _
  induction N with
  | zero =>
    have heq : EqOn ex26CurveRaw (fun t ↦ ex26Zig 0 (ex26Param 0 t))
        (Set.Icc (1 / ((0 : ℕ) + 2 : ℝ)) 1) := by
      intro t ht
      exact ex26CurveRaw_eq_on_Icc 0 ht.1 (by simpa using ht.2)
    simpa using ((continuous_ex26Zig 0).comp (continuous_ex26Param 0)).continuousOn.congr heq
  | succ N ih =>
    have hpiece : ContinuousOn ex26CurveRaw (Set.Icc (1 / (N + 3 : ℝ)) (1 / (N + 2 : ℝ))) := by
      have heq : EqOn ex26CurveRaw (fun t ↦ ex26Zig (N + 1) (ex26Param (N + 1) t))
          (Set.Icc (1 / (N + 3 : ℝ)) (1 / (N + 2 : ℝ))) := by
        intro t ht
        exact ex26CurveRaw_eq_on_Icc (N + 1)
          (by convert ht.1 using 2; push_cast; ring)
          (by convert ht.2 using 2; push_cast; ring)
      exact ((continuous_ex26Zig (N + 1)).comp
        (continuous_ex26Param (N + 1))).continuousOn.congr heq
    have hunion : Set.Icc (1 / (N + 3 : ℝ)) 1 =
        Set.Icc (1 / (N + 3 : ℝ)) (1 / (N + 2 : ℝ)) ∪ Set.Icc (1 / (N + 2 : ℝ)) 1 := by
      have h1 : (1 / (N + 3 : ℝ)) ≤ 1 / (N + 2 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : (1 / (N + 2 : ℝ)) ≤ 1 := div_le_self zero_le_one (by linarith)
      exact (Set.Icc_union_Icc_eq_Icc h1 h2).symm
    have hres := hpiece.union_of_isClosed ih isClosed_Icc isClosed_Icc
    rw [← hunion] at hres
    convert hres using 2
    push_cast
    ring

private lemma ex26CurveRaw_continuousOn_Ioc :
    let _ : ∀ k, TopologicalSpace (ex26H.toInverseSeq.obj k) := fun k ↦ (ex26H.graph k).topology
    ContinuousOn ex26CurveRaw (Set.Ioc 0 1) := by
  intro _ t ⟨ht0, ht1⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht0
  have hlt : 1 / (N + 2 : ℝ) < t :=
    lt_trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hN
  have hmem : Set.Icc (1 / (N + 2 : ℝ)) 1 ∈ 𝓝[Set.Ioc (0 : ℝ) 1] t :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Ioi (1 / (N + 2 : ℝ)), isOpen_Ioi.mem_nhds hlt, fun _ ⟨hs1, _, hs2⟩ ↦ ⟨hs1.le, hs2⟩⟩
  exact ((ex26CurveRaw_continuousOn_Icc N) t ⟨hlt.le, ht1⟩).mono_of_mem_nhdsWithin hmem

private lemma ex26_bar_tube_nhds {U : Set (InverseLimit ex26H.toInverseSeq)}
    (hU :
      let _ : ∀ k, TopologicalSpace (ex26H.toInverseSeq.obj k) := fun k ↦ (ex26H.graph k).topology
      IsOpen U)
    (hbar : ∀ r (hr : r ∈ Set.Icc (1 / 2 : ℝ) 1),
      (⟨fun _ ↦ ⟨r, by linarith [hr.1], hr.2⟩,
        fun _ ↦ Subtype.ext (ex26BondFun_eq_self hr.1)⟩ :
        InverseLimit ex26H.toInverseSeq) ∈ U) :
    ∃ N : ℕ, ∀ y : InverseLimit ex26H.toInverseSeq,
      1 / 2 ≤ (y N : Set.Icc (0 : ℝ) 1).1 → y ∈ U := by
  let _ : ∀ k, TopologicalSpace (ex26H.toInverseSeq.obj k) := fun k ↦ (ex26H.graph k).topology
  have hsub_open : ∃ V : Set (∀ n, ex26H.toInverseSeq.obj n), IsOpen V ∧ Subtype.val ⁻¹' V = U :=
    isOpen_induced_iff.mp hU
  rcases hsub_open with ⟨V, hV_open, rfl⟩
  have hcov : ∀ r : Set.Icc (1 / 2 : ℝ) 1,
      ∃ (M : ℕ) (I : Set (Set.Icc (0 : ℝ) 1)),
        IsOpen I ∧ (⟨r.1, by linarith [r.2.1], r.2.2⟩ : Set.Icc (0 : ℝ) 1) ∈ I ∧
        ∀ y : InverseLimit ex26H.toInverseSeq, y M ∈ I → y.1 ∈ V := by
    intro r
    let tr : InverseLimit ex26H.toInverseSeq :=
      ⟨fun _ ↦ ⟨r.1, by linarith [r.2.1], r.2.2⟩,
        fun _ ↦ Subtype.ext (ex26BondFun_eq_self r.2.1)⟩
    have htr : tr.1 ∈ V := hbar r.1 r.2
    rcases (isOpen_pi_iff.mp hV_open) tr.1 htr with ⟨S, O, hSO, hSV⟩
    let M : ℕ := S.sup id
    let f : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun k x ↦ if h : k ≤ M then ex26H.bondingMap k M h x else x
    have hf_cont : ∀ k : ℕ, Continuous (f k) := fun k ↦ by
      by_cases h : k ≤ M
      · simp only [f, h, ↓reduceDIte]
        exact ex26H.continuous_bondingMap h
      · simp only [f, h, ↓reduceDIte]
        exact continuous_id
    let I : Set (Set.Icc (0 : ℝ) 1) :=
      ⋂ k ∈ S, f k ⁻¹' (O k : Set (Set.Icc (0 : ℝ) 1))
    have hI_open : IsOpen I :=
      isOpen_biInter_finset fun k hk ↦ (hSO k hk).1.preimage (hf_cont k)
    have hI_mem : (⟨r.1, by linarith [r.2.1], r.2.2⟩ : Set.Icc (0 : ℝ) 1) ∈ I := by
      simp only [I, Set.mem_iInter]
      intro k hk
      have hkm : k ≤ M := Finset.le_sup (f := id) hk
      have hbond_r : ex26H.bondingMap k M hkm (tr M) = tr k :=
        InverseLimit.bondingMap_proj tr hkm
      simp only [f, hkm, ↓reduceDIte]
      change ex26H.bondingMap k M hkm (tr M) ∈ O k
      rw [hbond_r]
      exact (hSO k hk).2
    refine ⟨M, I, hI_open, hI_mem, fun y hyM ↦ hSV ?_⟩
    intro k hk
    have hkm : k ≤ M := Finset.le_sup (f := id) hk
    have hyk : (y k : Set.Icc (0 : ℝ) 1) = ex26H.bondingMap k M hkm (y M) :=
      (InverseLimit.bondingMap_proj y hkm).symm
    change (y k : Set.Icc (0 : ℝ) 1) ∈ (O k : Set (Set.Icc (0 : ℝ) 1))
    rw [hyk]
    have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp hyM k) hk
    simp only [f, hkm, ↓reduceDIte] at hmem
    exact hmem
  choose M I hI_open hI_mem hIV using hcov
  let incl : Set.Icc (1 / 2 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun r ↦ ⟨r.1, by linarith [r.2.1], r.2.2⟩
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  let J : Set.Icc (1 / 2 : ℝ) 1 → Set (Set.Icc (1 / 2 : ℝ) 1) := fun r ↦ incl ⁻¹' I r
  have hJ_open : ∀ r, IsOpen (J r) := fun r ↦ (hI_open r).preimage hincl_cont
  have hJ_cov : (Set.univ : Set (Set.Icc (1 / 2 : ℝ) 1)) ⊆ ⋃ r, J r := fun r _ ↦
    Set.mem_iUnion.mpr ⟨r, hI_mem r⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover J hJ_open hJ_cov
  let N : ℕ := F.sup M
  refine ⟨N, fun y hyN ↦ ?_⟩
  let r0 : Set.Icc (1 / 2 : ℝ) 1 :=
    ⟨(y N : Set.Icc (0 : ℝ) 1).1, hyN, (y N : Set.Icc (0 : ℝ) 1).2.2⟩
  have hr0_mem : r0 ∈ ⋃ r ∈ F, J r := hF (Set.mem_univ r0)
  rcases Set.mem_iUnion₂.mp hr0_mem with ⟨r, hrF, hr0J⟩
  have hMN : M r ≤ N := Finset.le_sup hrF
  have hy_eq : (y (M r) : Set.Icc (0 : ℝ) 1) = y N := by
    have hproj : (y (M r) : Set.Icc (0 : ℝ) 1) = ex26H.bondingMap (M r) N hMN (y N) :=
      (InverseLimit.bondingMap_proj y hMN).symm
    have hfix : ∀ a b : ℕ, ∀ h : a ≤ b, ∀ z : Set.Icc (0 : ℝ) 1,
        1 / 2 ≤ z.1 → ex26H.bondingMap a b h z = z := by
      intro a b hab z hz
      induction hab with
      | refl =>
        rw [ex26H.bondingMap_self]
        rfl
      | @step q haq ih =>
        rw [ex26H.bondingMap_succ_right haq z]
        have hstep : ex26H.bond q z = z := Subtype.ext (ex26BondFun_eq_self hz)
        rw [hstep]
        exact ih
    rw [hfix (M r) N hMN (y N) hyN] at hproj
    exact hproj
  exact hIV r y (hy_eq ▸ hr0J)

private noncomputable def ex26BasePt : InverseLimit ex26H.toInverseSeq :=
  ⟨fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩,
    fun _ ↦ Subtype.ext (ex26BondFun_eq_self (le_refl _))⟩

private noncomputable def ex26LinearCoord (s : ℝ) (k : ℕ) : ℝ :=
  max 0 (min (1 / 2) s) / 4 ^ k

private lemma ex26LinearCoord_mem_Icc (s : ℝ) (k : ℕ) :
    ex26LinearCoord s k ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [ex26LinearCoord]
  have h1 : 0 ≤ max 0 (min (1 / 2) s) := le_max_left _ _
  have h2 : max 0 (min (1 / 2) s) ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  constructor
  · positivity
  · have hpow : (1 : ℝ) ≤ 4 ^ k := by exact_mod_cast Nat.one_le_pow k 4 (by omega)
    exact div_le_one_of_le₀ (by linarith) (by positivity)

private lemma ex26LinearCoord_bond (s : ℝ) (k : ℕ) :
    ex26BondFun (ex26LinearCoord s (k + 1)) = ex26LinearCoord s k := by
  dsimp [ex26LinearCoord]
  have h1 : 0 ≤ max 0 (min (1 / 2) s) := le_max_left _ _
  have h2 : max 0 (min (1 / 2) s) ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  have hpow : (1 : ℝ) ≤ 4 ^ k := by exact_mod_cast Nat.one_le_pow k 4 (by omega)
  have hle : max 0 (min (1 / 2) s) / 4 ^ (k + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity), pow_succ]
    nlinarith
  unfold ex26BondFun
  simp only [hle, ↓reduceIte]
  rw [pow_succ]
  field_simp

private noncomputable def ex26LinearTail (s : ℝ) : InverseLimit ex26H.toInverseSeq where
  val k := ⟨ex26LinearCoord s k, ex26LinearCoord_mem_Icc s k⟩
  property k := Subtype.ext (ex26LinearCoord_bond s k)

private lemma continuous_ex26LinearTail :
    let _ : ∀ k, TopologicalSpace (ex26H.toInverseSeq.obj k) := fun k ↦ (ex26H.graph k).topology
    Continuous ex26LinearTail := by
  intro _
  refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
  refine Continuous.subtype_mk ?_ _
  dsimp [ex26LinearCoord]
  exact (continuous_const.max (continuous_const.min continuous_id)).div_const _

private lemma ex26CurveRaw_one_eq_linearTail :
    ex26CurveRaw 1 = ex26LinearTail (1 / 2) := by
  have heq := ex26CurveRaw_eq_on_Icc 0 (t := (1 : ℝ)) (by norm_num) (by norm_num)
  have hp0 : ex26Param 0 1 = 1 / 8 := by simpa using ex26Param_right 0
  rw [heq, hp0]
  ext k
  refine Subtype.ext ?_
  cases k with
  | zero =>
    dsimp [ex26Zig, ex26LinearTail, ex26ZigCoord, ex26LinearCoord]
    norm_num [ex26BondFun]
  | succ k =>
    dsimp [ex26Zig, ex26LinearTail, ex26ZigCoord, ex26LinearCoord]
    have hmax1 : max (1 / 8 : ℝ) (min (1 / 2) (1 / 8)) = 1 / 8 := by norm_num
    have hmax2 : max (0 : ℝ) (min (1 / 2) (1 / 2)) = 1 / 2 := by norm_num
    rw [hmax1, hmax2]
    simp only [pow_succ']
    ring

private noncomputable def ex26FullCurve (t : ℝ) : InverseLimit ex26H.toInverseSeq :=
  if t ≤ 0 then ex26BasePt
  else if t ≤ 1 / 2 then ex26CurveRaw (2 * t)
  else ex26LinearTail (1 - t)

private lemma ex26FullCurve_eq_linearTail_of_half_le {t : ℝ} (ht : 1 / 2 ≤ t) :
    ex26FullCurve t = ex26LinearTail (1 - t) := by
  by_cases heq : t = 1 / 2
  · subst heq
    dsimp [ex26FullCurve]
    norm_num [ex26CurveRaw_one_eq_linearTail]
  · have hgt : 1 / 2 < t := lt_of_le_of_ne ht (Ne.symm heq)
    dsimp [ex26FullCurve]
    simp only [show ¬ t ≤ 0 by linarith, show ¬ t ≤ 1 / 2 by linarith, ↓reduceIte]

/-- Continuous homeomorphic quotient map `ex26F : G^* → H^*` from `[0, 1]` onto the repaired
topologist's sine-curve g-cell quotient `ex26H`. -/
noncomputable def ex26F : GCellQuotient ex26G → GCellQuotient ex26H :=
  Quotient.lift (fun x ↦ ex26H.gcellQuotProj (ex26FullCurve (x 0 : Set.Icc (0 : ℝ) 1).1))
    fun _ _ hxy ↦ by
      have h0 : (_ : Set.Icc (0 : ℝ) 1) = _ :=
        ((CellularInverseSeq.limitSetoid_rel ex26G _ _).mp hxy) 0
      rw [h0]

private lemma tendsto_one_div_succ_zero :
    Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  have hle : (1 / (n + 1 : ℝ)) ≤ 1 / (N + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  exact lt_of_le_of_lt hle hN

private lemma continuous_ex26FullCurve_proj :
    let _ : ∀ n, TopologicalSpace (ex26H.toInverseSeq.obj n) := fun n ↦ (ex26H.graph n).topology
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ ex26H.gcellQuotProj (ex26FullCurve t.1)) := by
  intro _
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht0 : t.1 = 0
  · rw [ContinuousAt, tendsto_nhds]
    intro U hU_open hUt
    have hpre_open : IsOpen (ex26H.gcellQuotProj ⁻¹' U) :=
      hU_open.preimage (CellularInverseSeq.continuous_gcellQuotProj ex26H)
    obtain ⟨N, hN⟩ := ex26_bar_tube_nhds hpre_open fun r hr ↦ by
      have hrel : ex26H.limitRel
          (⟨fun _ ↦ ⟨r, by linarith [hr.1], hr.2⟩,
            fun _ ↦ Subtype.ext (ex26BondFun_eq_self hr.1)⟩) ex26BasePt :=
        fun _ ↦ Or.inr ⟨hr.1, by norm_num [ex26BasePt]⟩
      have hq := (ex26H.gcellQuotProj_eq_iff).mpr hrel
      change ex26H.gcellQuotProj _ ∈ U
      rw [hq]
      simpa [ex26FullCurve, ht0] using hUt
    let O : Set (Set.Icc (0 : ℝ) 1) := { s | s.1 < 1 / (2 * (N + 1 : ℝ)) }
    have hO_open : IsOpen O := isOpen_Iio.preimage continuous_subtype_val
    have htO : t ∈ O := by
      change t.1 < 1 / (2 * (N + 1 : ℝ))
      rw [ht0]
      positivity
    refine Filter.mem_of_superset (hO_open.mem_nhds htO) ?_
    intro s hs
    change ex26H.gcellQuotProj (ex26FullCurve s.1) ∈ U
    by_cases hs0 : s.1 = 0
    · simp only [ex26FullCurve, hs0, le_refl, ↓reduceIte]
      simpa [ex26FullCurve, ht0] using hUt
    · have hs_pos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      have hs_half : s.1 ≤ 1 / 2 := by
        change s.1 < 1 / (2 * (N + 1 : ℝ)) at hs
        have hle : 1 / (2 * (N + 1 : ℝ)) ≤ 1 / 2 := by
          apply one_div_le_one_div_of_le (by norm_num)
          nlinarith
        linarith
      have h2s_lt : 2 * s.1 < 1 / (N + 1 : ℝ) := by
        change s.1 < 1 / (2 * (N + 1 : ℝ)) at hs
        have hpos : (0 : ℝ) < N + 1 := by positivity
        have hmul := mul_lt_mul_of_pos_left hs (by norm_num : (0 : ℝ) < 2)
        rwa [show 2 * (1 / (2 * (N + 1 : ℝ))) = 1 / (N + 1 : ℝ) by field_simp] at hmul
      have hinv : ((N + 1 : ℕ) : ℝ) ≤ 1 / (2 * s.1) := by
        push_cast
        exact (le_one_div (by positivity : 0 < 2 * s.1) (by positivity)).mp h2s_lt.le
      have hNidx : N ≤ ex26Index (2 * s.1) := by
        dsimp [ex26Index]
        have := Nat.le_floor hinv
        omega
      have hge : 1 / 2 ≤ ((ex26CurveRaw (2 * s.1)) N : Set.Icc (0 : ℝ) 1).1 := by
        dsimp [ex26CurveRaw, ex26Zig, ex26ZigCoord]
        simp only [hNidx, ↓reduceIte]
        exact (ex26BondFun_ge_half_of_mem (le_max_left _ _)
          (max_le (by norm_num) (min_le_left _ _))).1
      simp only [ex26FullCurve, not_le.mpr hs_pos, hs_half, ↓reduceIte]
      exact hN (ex26CurveRaw (2 * s.1)) hge
  · have ht_pos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < 2 * t.1)
    let a : ℝ := 1 / (2 * (N + 2 : ℝ))
    have ha_pos : 0 < a := by positivity
    have ha_lt_t : a < t.1 := by
      have h1 : (1 / (N + 2 : ℝ)) < 2 * t.1 :=
        lt_trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hN
      have ha_eq : a = (1 / (N + 2 : ℝ)) / 2 := by dsimp [a]; field_simp
      rw [ha_eq]
      linarith
    have ha_le_half : a ≤ 1 / 2 := by
      dsimp [a]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    have hcont_left : ContinuousOn ex26FullCurve (Set.Icc a (1 / 2)) := by
      have heq : EqOn ex26FullCurve (fun s ↦ ex26CurveRaw (2 * s)) (Set.Icc a (1 / 2)) := by
        intro s hs
        simp only [ex26FullCurve, not_le.mpr (lt_of_lt_of_le ha_pos hs.1), hs.2, ↓reduceIte]
      have hmaps : Set.MapsTo (fun s : ℝ ↦ 2 * s) (Set.Icc a (1 / 2)) (Set.Ioc 0 1) := by
        intro s hs
        exact ⟨by linarith [ha_pos, hs.1], by linarith [hs.2]⟩
      exact ((ex26CurveRaw_continuousOn_Ioc.comp
        (continuous_const.mul continuous_id).continuousOn hmaps)).congr heq
    have hcont_right : ContinuousOn ex26FullCurve (Set.Icc (1 / 2) 1) := by
      have heq : EqOn ex26FullCurve (fun s ↦ ex26LinearTail (1 - s)) (Set.Icc (1 / 2) 1) :=
        fun _ hs ↦ ex26FullCurve_eq_linearTail_of_half_le hs.1
      exact ((continuous_ex26LinearTail.comp
        (continuous_const.sub continuous_id)).continuousOn).congr heq
    have hcont_all : ContinuousOn ex26FullCurve (Set.Icc a 1) := by
      rw [← Set.Icc_union_Icc_eq_Icc ha_le_half (by norm_num)]
      exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
    have hmem : (Subtype.val ⁻¹' Set.Ioi a : Set (Set.Icc (0 : ℝ) 1)) ∈ 𝓝 t :=
      (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds ha_lt_t
    have hwin : ContinuousWithinAt ex26FullCurve (Set.Icc a 1) t.1 :=
      hcont_all.continuousWithinAt ⟨ha_lt_t.le, t.2.2⟩
    have hcomp_win : ContinuousWithinAt (fun s : Set.Icc (0 : ℝ) 1 ↦ ex26FullCurve s.1)
        (Subtype.val ⁻¹' Set.Ioi a) t :=
      hwin.comp continuous_subtype_val.continuousWithinAt fun s hs ↦ ⟨le_of_lt hs, s.2.2⟩
    exact (CellularInverseSeq.continuous_gcellQuotProj ex26H).continuousAt.comp
      (hcomp_win.continuousAt hmem)

private lemma ex26H_limitRel_lt_half {x y : InverseLimit ex26H.toInverseSeq}
    (hxy : ex26H.limitRel x y) {n : ℕ} (hx : (x n).1 < 1 / 2) : x n = y n := by
  rcases hxy n with h | ⟨hge, _⟩
  · exact h
  · exact absurd hge (not_le.mpr hx)

private lemma ex26H_t2 :
    let _ : ∀ n, TopologicalSpace (ex26H.toInverseSeq.obj n) := fun n ↦ (ex26H.graph n).topology
    T2Space (GCellQuotient ex26H) := by
  intro _
  refine ⟨fun {q₁ q₂} hne ↦ ?_⟩
  induction q₁ using Quotient.ind with
  | _ x =>
    induction q₂ using Quotient.ind with
    | _ y =>
      have hnot : ¬ ∀ k, (ex26H.graph k).rel (x k) (y k) := fun hrel ↦
        hne ((ex26H.gcellQuotProj_eq_iff).mpr hrel)
      push Not at hnot
      rcases hnot with ⟨k, hk⟩
      have hne_val : (x k : Set.Icc (0 : ℝ) 1).1 ≠ (y k : Set.Icc (0 : ℝ) 1).1 := fun heq ↦
        hk (Or.inl (Subtype.ext heq))
      have hlt_half : (x k : Set.Icc (0 : ℝ) 1).1 < 1 / 2 ∨
          (y k : Set.Icc (0 : ℝ) 1).1 < 1 / 2 := by
        by_contra hboth
        push Not at hboth
        exact hk (Or.inr hboth)
      let sep : ∀ (u v : InverseLimit ex26H.toInverseSeq),
          (u k : Set.Icc (0 : ℝ) 1).1 < (v k : Set.Icc (0 : ℝ) 1).1 →
          (u k : Set.Icc (0 : ℝ) 1).1 < 1 / 2 →
          ∃ (U V : Set (GCellQuotient ex26H)), IsOpen U ∧ IsOpen V ∧
            ex26H.gcellQuotProj u ∈ U ∧ ex26H.gcellQuotProj v ∈ V ∧ Disjoint U V := by
        intro u v huv hu_half
        let r : ℝ := ((u k : Set.Icc (0 : ℝ) 1).1 + min (1 / 2) (v k : Set.Icc (0 : ℝ) 1).1) / 2
        have hur : (u k : Set.Icc (0 : ℝ) 1).1 < r := by
          dsimp [r]; linarith [lt_min hu_half huv]
        have hr_half : r < 1 / 2 := by
          dsimp [r]; linarith [min_le_left (1 / 2 : ℝ) (v k : Set.Icc (0 : ℝ) 1).1]
        have hrv : r < (v k : Set.Icc (0 : ℝ) 1).1 := by
          dsimp [r]; linarith [min_le_right (1 / 2 : ℝ) (v k : Set.Icc (0 : ℝ) 1).1]
        let A : Set (InverseLimit ex26H.toInverseSeq) := { z | (z k : Set.Icc (0 : ℝ) 1).1 < r }
        let B : Set (InverseLimit ex26H.toInverseSeq) := { z | r < (z k : Set.Icc (0 : ℝ) 1).1 }
        have hA_sat : ∀ a b, ex26H.limitRel a b → a ∈ A → b ∈ A := fun a b hab ha ↦ by
          change (b k : Set.Icc (0 : ℝ) 1).1 < r
          rw [← ex26H_limitRel_lt_half hab (lt_trans ha hr_half)]
          exact ha
        have hB_sat : ∀ a b, ex26H.limitRel a b → a ∈ B → b ∈ B := fun a b hab ha ↦ by
          rcases hab k with h | ⟨_, hb⟩
          · change r < (b k : Set.Icc (0 : ℝ) 1).1; rw [← h]; exact ha
          · exact lt_of_lt_of_le hr_half hb
        have hc : Continuous (fun z : InverseLimit ex26H.toInverseSeq ↦
            (z k : Set.Icc (0 : ℝ) 1).1) :=
          continuous_subtype_val.comp (InverseLimit.continuous_proj k)
        have hA_open : IsOpen A := isOpen_Iio.preimage hc
        have hB_open : IsOpen B := isOpen_Ioi.preimage hc
        have hq := CellularInverseSeq.isQuotientMap_gcellQuotProj ex26H
        have hpreA : ex26H.gcellQuotProj ⁻¹' (ex26H.gcellQuotProj '' A) = A := by
          ext z
          exact ⟨fun ⟨w, hw, hwz⟩ ↦ hA_sat w z ((ex26H.gcellQuotProj_eq_iff).mp hwz) hw,
            fun hz ↦ ⟨z, hz, rfl⟩⟩
        have hpreB : ex26H.gcellQuotProj ⁻¹' (ex26H.gcellQuotProj '' B) = B := by
          ext z
          exact ⟨fun ⟨w, hw, hwz⟩ ↦ hB_sat w z ((ex26H.gcellQuotProj_eq_iff).mp hwz) hw,
            fun hz ↦ ⟨z, hz, rfl⟩⟩
        refine ⟨ex26H.gcellQuotProj '' A, ex26H.gcellQuotProj '' B,
          (hq.isOpen_preimage).mp (by rwa [hpreA]),
          (hq.isOpen_preimage).mp (by rwa [hpreB]),
          ⟨u, hur, rfl⟩, ⟨v, hrv, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro q ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        have hbA : (b k : Set.Icc (0 : ℝ) 1).1 < r :=
          hA_sat a b ((ex26H.gcellQuotProj_eq_iff).mp hba.symm) ha
        have hb' : r < (b k : Set.Icc (0 : ℝ) 1).1 := hb
        exact absurd (lt_trans hbA hb') (lt_irrefl _)
      rcases lt_or_gt_of_ne hne_val with hxy_lt | hyx_lt
      · exact sep x y hxy_lt (hlt_half.elim id fun hy ↦ lt_trans hxy_lt hy)
      · obtain ⟨U, V, hU, hV, hyU, hxV, hdisj⟩ :=
          sep y x hyx_lt (hlt_half.elim (fun hx ↦ lt_trans hyx_lt hx) id)
        exact ⟨V, U, hV, hU, hxV, hyU, hdisj.symm⟩

private lemma ex26FullCurve_coord_lt_half_iff_of_le_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (n : ℕ) :
    ((ex26FullCurve t) n : Set.Icc (0 : ℝ) 1).1 < 1 / 2 ↔ ex26Index (2 * t) + 1 ≤ n := by
  simp only [ex26FullCurve, not_le.mpr ht0, ht1, ↓reduceIte]
  have hfl_ge : 1 ≤ Nat.floor (1 / (2 * t)) := by
    rw [Nat.one_le_floor_iff]
    exact (one_le_div (by positivity : 0 < 2 * t)).mpr (by linarith)
  let k := ex26Index (2 * t)
  have hk_eq : Nat.floor (1 / (2 * t)) = k + 1 := by dsimp [k, ex26Index]; omega
  have hk1 : (k + 1 : ℝ) ≤ 1 / (2 * t) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ 1 / (2 * t))
    rw [hk_eq] at hfl
    exact_mod_cast hfl
  have hk2 : 1 / (2 * t) < (k + 2 : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / (2 * t))
    rw [hk_eq] at hlt
    push_cast at hlt
    linarith
  have htlo : 1 / (k + 2 : ℝ) < 2 * t :=
    (one_div_lt (by positivity : 0 < 2 * t) (by positivity : (0 : ℝ) < k + 2)).mp hk2
  have hthi : 2 * t ≤ 1 / (k + 1 : ℝ) :=
    (le_one_div (by positivity : (0 : ℝ) < k + 1) (by positivity : 0 < 2 * t)).mp hk1
  have hup := ex26Param_mem htlo hthi
  rw [ex26CurveRaw_eq_on_Icc k htlo.le hthi]
  change ex26ZigCoord k (ex26Param k (2 * t)) n < 1 / 2 ↔ k + 1 ≤ n
  dsimp [ex26ZigCoord]
  have h1 : (1 / 8 : ℝ) ≤ max (1 / 8 : ℝ) (min (1 / 2) (ex26Param k (2 * t))) := le_max_left _ _
  have h2 : max (1 / 8 : ℝ) (min (1 / 2) (ex26Param k (2 * t))) < 1 / 2 :=
    max_lt (by norm_num) (min_lt_iff.mpr (Or.inr hup.2))
  by_cases hn : n ≤ k
  · simp only [hn, ↓reduceIte]
    have hge := (ex26BondFun_ge_half_of_mem h1 h2.le).1
    exact ⟨fun hc ↦ absurd hge (not_le.mpr hc), fun hc ↦ by omega⟩
  · simp only [hn, ↓reduceIte]
    have hpow : (1 : ℝ) ≤ 4 ^ (n - (k + 1)) := by
      exact_mod_cast Nat.one_le_pow (n - (k + 1)) 4 (by omega)
    have hlt : max (1 / 8 : ℝ) (min (1 / 2) (ex26Param k (2 * t))) / 4 ^ (n - (k + 1)) < 1 / 2 :=
      lt_of_le_of_lt (div_le_self (by linarith) hpow) h2
    exact ⟨fun _ ↦ by omega, fun _ ↦ hlt⟩

private lemma ex26FullCurve_proj_injective :
    Function.Injective (fun t : Set.Icc (0 : ℝ) 1 ↦ ex26H.gcellQuotProj (ex26FullCurve t.1)) := by
  intro t₁ t₂ heq
  have hrel := (ex26H.gcellQuotProj_eq_iff).mp heq
  have hex_lt : ∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 →
      ∃ n : ℕ, ((ex26FullCurve t.1) n : Set.Icc (0 : ℝ) 1).1 < 1 / 2 := fun t ht ↦ by
    by_cases hle : t.1 ≤ 1 / 2
    · exact ⟨ex26Index (2 * t.1) + 1,
        (ex26FullCurve_coord_lt_half_iff_of_le_half ht hle _).mpr le_rfl⟩
    · refine ⟨0, ?_⟩
      rw [ex26FullCurve_eq_linearTail_of_half_le (not_le.mp hle).le]
      change ex26LinearCoord (1 - t.1) 0 < 1 / 2
      dsimp [ex26LinearCoord]
      rw [pow_zero, div_one]
      exact max_lt (by norm_num) (min_lt_iff.mpr (Or.inr (by linarith [not_le.mp hle])))
  have hzero : ∀ t : Set.Icc (0 : ℝ) 1, t.1 = 0 → ∀ n : ℕ,
      1 / 2 ≤ ((ex26FullCurve t.1) n : Set.Icc (0 : ℝ) 1).1 := fun t ht n ↦ by
    simp [ex26FullCurve, ht, ex26BasePt]
  by_cases h1 : t₁.1 = 0
  · by_cases h2 : t₂.1 = 0
    · exact Subtype.ext (h1.trans h2.symm)
    · obtain ⟨n, hn⟩ := hex_lt t₂ (lt_of_le_of_ne t₂.2.1 (Ne.symm h2))
      have := ex26H_limitRel_lt_half (ex26H.limitRel_symm hrel) hn
      have hge := hzero t₁ h1 n
      rw [← this] at hge
      linarith
  · by_cases h2 : t₂.1 = 0
    · obtain ⟨n, hn⟩ := hex_lt t₁ (lt_of_le_of_ne t₁.2.1 (Ne.symm h1))
      have := ex26H_limitRel_lt_half hrel hn
      have hge := hzero t₂ h2 n
      rw [← this] at hge
      linarith
    · have ht₁_pos : 0 < t₁.1 := lt_of_le_of_ne t₁.2.1 (Ne.symm h1)
      have ht₂_pos : 0 < t₂.1 := lt_of_le_of_ne t₂.2.1 (Ne.symm h2)
      by_cases hl1 : t₁.1 ≤ 1 / 2
      · by_cases hl2 : t₂.1 ≤ 1 / 2
        · let k₁ := ex26Index (2 * t₁.1)
          let k₂ := ex26Index (2 * t₂.1)
          have hk₁_lt : ((ex26FullCurve t₁.1) (k₁ + 1) : Set.Icc (0 : ℝ) 1).1 < 1 / 2 :=
            (ex26FullCurve_coord_lt_half_iff_of_le_half ht₁_pos hl1 (k₁ + 1)).mpr le_rfl
          have hk₂_lt_by1 : ((ex26FullCurve t₂.1) (k₁ + 1) : Set.Icc (0 : ℝ) 1).1 < 1 / 2 := by
            rw [← ex26H_limitRel_lt_half hrel hk₁_lt]; exact hk₁_lt
          have hk₂_le : k₂ + 1 ≤ k₁ + 1 :=
            (ex26FullCurve_coord_lt_half_iff_of_le_half ht₂_pos hl2 (k₁ + 1)).mp hk₂_lt_by1
          have hk₂_lt : ((ex26FullCurve t₂.1) (k₂ + 1) : Set.Icc (0 : ℝ) 1).1 < 1 / 2 :=
            (ex26FullCurve_coord_lt_half_iff_of_le_half ht₂_pos hl2 (k₂ + 1)).mpr le_rfl
          have hk₁_lt_by2 : ((ex26FullCurve t₁.1) (k₂ + 1) : Set.Icc (0 : ℝ) 1).1 < 1 / 2 := by
            rw [← ex26H_limitRel_lt_half (ex26H.limitRel_symm hrel) hk₂_lt]; exact hk₂_lt
          have hk₁_le : k₁ + 1 ≤ k₂ + 1 :=
            (ex26FullCurve_coord_lt_half_iff_of_le_half ht₁_pos hl1 (k₂ + 1)).mp hk₁_lt_by2
          have hk_eq : k₁ = k₂ := by omega
          have hval := congrArg (fun p : Set.Icc (0 : ℝ) 1 ↦ p.1)
            (ex26H_limitRel_lt_half hrel hk₁_lt)
          have hfl1 : 1 / (k₁ + 2 : ℝ) < 2 * t₁.1 ∧ 2 * t₁.1 ≤ 1 / (k₁ + 1 : ℝ) := by
            have hfl_ge : 1 ≤ Nat.floor (1 / (2 * t₁.1)) := by
              rw [Nat.one_le_floor_iff]
              exact (one_le_div (by positivity)).mpr (by linarith)
            have heqk : Nat.floor (1 / (2 * t₁.1)) = k₁ + 1 := by dsimp [k₁, ex26Index]; omega
            refine ⟨(one_div_lt (by positivity : 0 < 2 * t₁.1) (by positivity)).mp ?_,
              (le_one_div (by positivity) (by positivity)).mp ?_⟩
            · have := Nat.lt_floor_add_one (1 / (2 * t₁.1)); rw [heqk] at this
              push_cast at this; linarith
            · have := Nat.floor_le (by positivity : 0 ≤ 1 / (2 * t₁.1)); rw [heqk] at this
              exact_mod_cast this
          have hfl2 : 1 / (k₁ + 2 : ℝ) < 2 * t₂.1 ∧ 2 * t₂.1 ≤ 1 / (k₁ + 1 : ℝ) := by
            have hfl_ge : 1 ≤ Nat.floor (1 / (2 * t₂.1)) := by
              rw [Nat.one_le_floor_iff]
              exact (one_le_div (by positivity)).mpr (by linarith)
            have heqk : Nat.floor (1 / (2 * t₂.1)) = k₁ + 1 := by
              rw [hk_eq]; dsimp [k₂, ex26Index]; omega
            refine ⟨(one_div_lt (by positivity : 0 < 2 * t₂.1) (by positivity)).mp ?_,
              (le_one_div (by positivity) (by positivity)).mp ?_⟩
            · have := Nat.lt_floor_add_one (1 / (2 * t₂.1)); rw [heqk] at this
              push_cast at this; linarith
            · have := Nat.floor_le (by positivity : 0 ≤ 1 / (2 * t₂.1)); rw [heqk] at this
              exact_mod_cast this
          have hp1 : ((ex26FullCurve t₁.1) (k₁ + 1) : Set.Icc (0 : ℝ) 1).1 =
              ex26Param k₁ (2 * t₁.1) := by
            simp only [ex26FullCurve, not_le.mpr ht₁_pos, hl1, ↓reduceIte]
            rw [ex26CurveRaw_eq_on_Icc k₁ hfl1.1.le hfl1.2]
            change ex26ZigCoord k₁ (ex26Param k₁ (2 * t₁.1)) (k₁ + 1) = ex26Param k₁ (2 * t₁.1)
            dsimp [ex26ZigCoord]
            simp only [Nat.not_succ_le_self, ↓reduceIte, Nat.sub_self, pow_zero, div_one]
            rw [min_eq_right (ex26Param_mem hfl1.1 hfl1.2).2.le,
              max_eq_right (ex26Param_mem hfl1.1 hfl1.2).1]
          have hp2 : ((ex26FullCurve t₂.1) (k₁ + 1) : Set.Icc (0 : ℝ) 1).1 =
              ex26Param k₁ (2 * t₂.1) := by
            simp only [ex26FullCurve, not_le.mpr ht₂_pos, hl2, ↓reduceIte]
            rw [ex26CurveRaw_eq_on_Icc k₁ hfl2.1.le hfl2.2]
            change ex26ZigCoord k₁ (ex26Param k₁ (2 * t₂.1)) (k₁ + 1) = ex26Param k₁ (2 * t₂.1)
            dsimp [ex26ZigCoord]
            simp only [Nat.not_succ_le_self, ↓reduceIte, Nat.sub_self, pow_zero, div_one]
            rw [min_eq_right (ex26Param_mem hfl2.1 hfl2.2).2.le,
              max_eq_right (ex26Param_mem hfl2.1 hfl2.2).1]
          rw [hp1, hp2] at hval
          dsimp [ex26Param] at hval
          have hden : 1 / (k₁ + 1 : ℝ) - 1 / (k₁ + 2 : ℝ) ≠ 0 := by
            have := one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < k₁ + 1)
              (by linarith : (k₁ + 1 : ℝ) < k₁ + 2)
            linarith
          have hmul : (1 / (k₁ + 1 : ℝ) - 2 * t₁.1) / (1 / (k₁ + 1 : ℝ) - 1 / (k₁ + 2 : ℝ)) =
              (1 / (k₁ + 1 : ℝ) - 2 * t₂.1) / (1 / (k₁ + 1 : ℝ) - 1 / (k₁ + 2 : ℝ)) := by linarith
          have hdiv := (div_left_inj₀ hden).mp hmul
          exact Subtype.ext (by linarith)
        · have h20 : ((ex26FullCurve t₂.1) 0 : Set.Icc (0 : ℝ) 1).1 < 1 / 2 := by
            rw [ex26FullCurve_eq_linearTail_of_half_le (not_le.mp hl2).le]
            change ex26LinearCoord (1 - t₂.1) 0 < 1 / 2
            dsimp [ex26LinearCoord]; rw [pow_zero, div_one]
            exact max_lt (by norm_num) (min_lt_iff.mpr (Or.inr (by linarith [not_le.mp hl2])))
          have heq0 := ex26H_limitRel_lt_half (ex26H.limitRel_symm hrel) h20
          have h10_lt : ((ex26FullCurve t₁.1) 0 : Set.Icc (0 : ℝ) 1).1 < 1 / 2 :=
            (congrArg Subtype.val heq0).symm ▸ h20
          have hcontra := (ex26FullCurve_coord_lt_half_iff_of_le_half ht₁_pos hl1 0).mp h10_lt
          omega
      · by_cases hl2 : t₂.1 ≤ 1 / 2
        · have h10 : ((ex26FullCurve t₁.1) 0 : Set.Icc (0 : ℝ) 1).1 < 1 / 2 := by
            rw [ex26FullCurve_eq_linearTail_of_half_le (not_le.mp hl1).le]
            change ex26LinearCoord (1 - t₁.1) 0 < 1 / 2
            dsimp [ex26LinearCoord]; rw [pow_zero, div_one]
            exact max_lt (by norm_num) (min_lt_iff.mpr (Or.inr (by linarith [not_le.mp hl1])))
          have heq0 := ex26H_limitRel_lt_half hrel h10
          have hcontra : ¬ (((ex26FullCurve t₂.1) 0 : Set.Icc (0 : ℝ) 1).1 < 1 / 2) := fun hc ↦ by
            have := (ex26FullCurve_coord_lt_half_iff_of_le_half ht₂_pos hl2 0).mp hc
            omega
          exact absurd (heq0 ▸ h10) hcontra
        · have h10 : ((ex26FullCurve t₁.1) 0 : Set.Icc (0 : ℝ) 1).1 < 1 / 2 := by
            rw [ex26FullCurve_eq_linearTail_of_half_le (not_le.mp hl1).le]
            change ex26LinearCoord (1 - t₁.1) 0 < 1 / 2
            dsimp [ex26LinearCoord]; rw [pow_zero, div_one]
            exact max_lt (by norm_num) (min_lt_iff.mpr (Or.inr (by linarith [not_le.mp hl1])))
          have heq0 := congrArg Subtype.val (ex26H_limitRel_lt_half hrel h10)
          rw [ex26FullCurve_eq_linearTail_of_half_le (not_le.mp hl1).le,
            ex26FullCurve_eq_linearTail_of_half_le (not_le.mp hl2).le] at heq0
          change ex26LinearCoord (1 - t₁.1) 0 = ex26LinearCoord (1 - t₂.1) 0 at heq0
          simp only [ex26LinearCoord, pow_zero, div_one,
            min_eq_right (by linarith [not_le.mp hl1] : 1 - t₁.1 ≤ 1 / 2),
            max_eq_right (by linarith [t₁.2.2] : 0 ≤ 1 - t₁.1),
            min_eq_right (by linarith [not_le.mp hl2] : 1 - t₂.1 ≤ 1 / 2),
            max_eq_right (by linarith [t₂.2.2] : 0 ≤ 1 - t₂.1)] at heq0
          exact Subtype.ext (by linarith)

private lemma ex26H_bond_lt_half {y : InverseLimit ex26H.toInverseSeq} {k : ℕ}
    (hk : (y k : Set.Icc (0 : ℝ) 1).1 < 1 / 2) :
    (y (k + 1) : Set.Icc (0 : ℝ) 1).1 = (y k : Set.Icc (0 : ℝ) 1).1 / 4 := by
  have hbond : ex26BondFun (y (k + 1) : Set.Icc (0 : ℝ) 1).1 =
      (y k : Set.Icc (0 : ℝ) 1).1 :=
    congrArg Subtype.val (InverseLimit.bond_proj y k)
  unfold ex26BondFun at hbond
  split_ifs at hbond with h1 h2
  · linarith
  · have : 1 / 2 ≤ 3 / 2 - 2 * (y (k + 1) : Set.Icc (0 : ℝ) 1).1 := by linarith
    linarith
  · have : 1 / 2 ≤ (y (k + 1) : Set.Icc (0 : ℝ) 1).1 := not_le.mp h2 |>.le
    linarith

private lemma ex26FullCurve_proj_surjective :
    Function.Surjective (fun t : Set.Icc (0 : ℝ) 1 ↦ ex26H.gcellQuotProj (ex26FullCurve t.1)) := by
  classical
  intro q
  induction q using Quotient.ind with
  | _ y =>
    by_cases hall : ∀ n : ℕ, 1 / 2 ≤ (y n : Set.Icc (0 : ℝ) 1).1
    · refine ⟨⟨0, le_rfl, zero_le_one⟩, (ex26H.gcellQuotProj_eq_iff).mpr fun n ↦ ?_⟩
      simp only [ex26FullCurve, le_refl, ↓reduceIte, ex26BasePt]
      exact Or.inr ⟨by norm_num, hall n⟩
    · push Not at hall
      by_cases hy0 : (y 0 : Set.Icc (0 : ℝ) 1).1 < 1 / 2
      · let t : Set.Icc (0 : ℝ) 1 := ⟨1 - (y 0 : Set.Icc (0 : ℝ) 1).1,
          by linarith [(y 0).2.2], by linarith [(y 0).2.1]⟩
        refine ⟨t, congrArg ex26H.gcellQuotProj ?_⟩
        rw [ex26FullCurve_eq_linearTail_of_half_le (by dsimp [t]; linarith)]
        ext n
        apply Subtype.ext
        induction n with
        | zero =>
          change ex26LinearCoord (1 - (1 - (y 0 : Set.Icc (0 : ℝ) 1).1)) 0 =
            (y 0 : Set.Icc (0 : ℝ) 1).1
          dsimp [ex26LinearCoord]
          rw [pow_zero, div_one, show 1 - (1 - (y 0 : Set.Icc (0 : ℝ) 1).1) = (y 0).1 by ring]
          rw [min_eq_right hy0.le, max_eq_right (y 0).2.1]
        | succ n ih =>
          have hyn_lt : (y n : Set.Icc (0 : ℝ) 1).1 < 1 / 2 := by
            rw [← ih]
            change ex26LinearCoord (1 - t.1) n < 1 / 2
            dsimp [ex26LinearCoord, t]
            rw [show 1 - (1 - (y 0 : Set.Icc (0 : ℝ) 1).1) = (y 0).1 by ring,
              min_eq_right hy0.le, max_eq_right (y 0).2.1]
            have hpow : (1 : ℝ) ≤ 4 ^ n := by exact_mod_cast Nat.one_le_pow n 4 (by omega)
            exact lt_of_le_of_lt (div_le_self (y 0).2.1 hpow) hy0
          rw [ex26H_bond_lt_half hyn_lt, ← ih]
          change ex26LinearCoord (1 - t.1) (n + 1) = ex26LinearCoord (1 - t.1) n / 4
          dsimp [ex26LinearCoord]
          rw [pow_succ]; ring
      · let N := Nat.find hall
        have hN_lt : (y N : Set.Icc (0 : ℝ) 1).1 < 1 / 2 := Nat.find_spec hall
        have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hN_lt; exact hy0 hN_lt
        obtain ⟨k, hkN⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
        have hkN' : k + 1 = N := hkN.symm
        have hge_le : ∀ m ≤ k, 1 / 2 ≤ (y m : Set.Icc (0 : ℝ) 1).1 := fun m hm ↦ by
          have : m < N := by omega
          exact not_lt.mp (Nat.find_min hall this)
        let u : ℝ := (y (k + 1) : Set.Icc (0 : ℝ) 1).1
        have hu_lt : u < 1 / 2 := by dsimp [u]; rwa [hkN']
        have hu_ge : 1 / 8 ≤ u := by
          have hbond : ex26BondFun u = (y k : Set.Icc (0 : ℝ) 1).1 :=
            congrArg Subtype.val (InverseLimit.bond_proj y k)
          have hyk_ge := hge_le k le_rfl
          by_contra hu_lt8
          unfold ex26BondFun at hbond
          have h14 : u ≤ 1 / 4 := by linarith
          simp only [h14, ↓reduceIte] at hbond
          linarith
        let r2t : ℝ := 1 / (k + 1 : ℝ) -
          ((u - 1 / 8) / (3 / 8)) * (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ))
        have hden : 0 < 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := by
          have := one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < k + 1)
            (by linarith : (k + 1 : ℝ) < k + 2)
          linarith
        have hratio1 : 0 ≤ (u - 1 / 8) / (3 / 8) := by linarith
        have hratio2 : (u - 1 / 8) / (3 / 8) < 1 := by linarith
        have hr2t_lo : 1 / (k + 2 : ℝ) < r2t := by dsimp [r2t]; nlinarith
        have hr2t_hi : r2t ≤ 1 / (k + 1 : ℝ) := by dsimp [r2t]; nlinarith
        have hr2t_pos : 0 < r2t := lt_trans (by positivity) hr2t_lo
        have hr2t_le1 : r2t ≤ 1 := hr2t_hi.trans (div_le_self zero_le_one (by linarith))
        let t : Set.Icc (0 : ℝ) 1 := ⟨r2t / 2, by linarith, by linarith⟩
        refine ⟨t, congrArg ex26H.gcellQuotProj ?_⟩
        have ht_pos : 0 < t.1 := by dsimp [t]; linarith
        have ht_half : t.1 ≤ 1 / 2 := by dsimp [t]; linarith
        simp only [ex26FullCurve, not_le.mpr ht_pos, ht_half, ↓reduceIte]
        rw [show 2 * t.1 = r2t by dsimp [t]; ring]
        rw [ex26CurveRaw_eq_on_Icc k hr2t_lo.le hr2t_hi]
        have hparam_u : ex26Param k r2t = u := by
          dsimp [ex26Param, r2t]
          have hne : 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) ≠ 0 := hden.ne'
          field_simp [hne]
          ring
        rw [hparam_u]
        ext n
        apply Subtype.ext
        change ex26ZigCoord k u n = (y n : Set.Icc (0 : ℝ) 1).1
        dsimp [ex26ZigCoord]
        rw [min_eq_right hu_lt.le, max_eq_right hu_ge]
        by_cases hnk : n ≤ k
        · simp only [hnk, ↓reduceIte]
          have hy_const : ∀ m ≤ k, (y m : Set.Icc (0 : ℝ) 1).1 = (y k : Set.Icc (0 : ℝ) 1).1 := by
            intro m hm
            have hd : ∀ d, m + d ≤ k →
                (y (m + d) : Set.Icc (0 : ℝ) 1).1 = (y m : Set.Icc (0 : ℝ) 1).1 := by
              intro d hd
              induction d with
              | zero => rfl
              | succ d ih =>
                have hstep : ex26BondFun (y (m + d + 1) : Set.Icc (0 : ℝ) 1).1 =
                    (y (m + d) : Set.Icc (0 : ℝ) 1).1 :=
                  congrArg Subtype.val (InverseLimit.bond_proj y (m + d))
                have hge' := hge_le (m + d + 1) hd
                rw [ex26BondFun_eq_self hge'] at hstep
                rw [show m + (d + 1) = m + d + 1 by omega, hstep]
                exact ih (by omega)
            have hmd := hd (k - m) (by omega)
            rw [show m + (k - m) = k by omega] at hmd
            exact hmd.symm
          rw [hy_const n hnk]
          exact congrArg Subtype.val (InverseLimit.bond_proj y k)
        · simp only [hnk, ↓reduceIte]
          have hkn : k + 1 ≤ n := by omega
          have hd : ∀ d, u / 4 ^ d = (y (k + 1 + d) : Set.Icc (0 : ℝ) 1).1 := by
            intro d
            induction d with
            | zero => simp [u]
            | succ d ih =>
              have hlt : (y (k + 1 + d) : Set.Icc (0 : ℝ) 1).1 < 1 / 2 := by
                rw [← ih]
                have hpow : (1 : ℝ) ≤ 4 ^ d := by exact_mod_cast Nat.one_le_pow d 4 (by omega)
                exact lt_of_le_of_lt (div_le_self (by linarith) hpow) hu_lt
              rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega,
                ex26H_bond_lt_half hlt, ← ih, pow_succ]
              ring
          have hdn := hd (n - (k + 1))
          rw [show k + 1 + (n - (k + 1)) = n by omega] at hdn
          exact hdn

/-- Both quotient spaces `G^*` and `H^*` in Example 2.6 are homeomorphic to `[0, 1]`, and
`ex26F : G^* → H^*` is a homeomorphism admitting no continuous weak g-cell lift `f : G_∞ → H_∞`. -/
theorem ex26_continuous_quotMap_no_continuous_lift :
    let _ : ∀ n, TopologicalSpace (ex26G.toInverseSeq.obj n) := fun n ↦ (ex26G.graph n).topology
    let _ : ∀ n, TopologicalSpace (ex26H.toInverseSeq.obj n) := fun n ↦ (ex26H.graph n).topology
    Nonempty (GCellQuotient ex26G ≃ₜ Set.Icc (0 : ℝ) 1) ∧
    Nonempty (GCellQuotient ex26H ≃ₜ Set.Icc (0 : ℝ) 1) ∧
    Nonempty { e : GCellQuotient ex26G ≃ₜ GCellQuotient ex26H // ⇑e = ex26F } ∧
    Continuous ex26F ∧
    ¬ ∃ (f : InverseLimit ex26G.toInverseSeq → InverseLimit ex26H.toInverseSeq)
        (hf : IsWeakGCellMap ex26G ex26H f),
        WeakGCellMap.quotMap hf = ex26F ∧ Continuous f := by
  intro _ _
  have _ : T2Space (GCellQuotient ex26H) := ex26H_t2
  let φG : GCellQuotient ex26G → Set.Icc (0 : ℝ) 1 :=
    Quotient.lift (fun x ↦ (x 0 : Set.Icc (0 : ℝ) 1)) fun _ _ hxy ↦
      ((CellularInverseSeq.limitSetoid_rel ex26G _ _).mp hxy) 0
  have hφG_cont : Continuous φG :=
    Continuous.quotient_lift (InverseLimit.continuous_proj 0) _
  let ψG : Set.Icc (0 : ℝ) 1 → GCellQuotient ex26G := fun t ↦ ex26G.gcellQuotProj (constIccThread t)
  have hψG_cont : Continuous ψG :=
    (CellularInverseSeq.continuous_gcellQuotProj ex26G).comp continuous_constIccThread
  have hG_left : Function.LeftInverse ψG φG := fun q ↦ by
    induction q using Quotient.ind with
    | _ x =>
      change ex26G.gcellQuotProj (constIccThread (x 0)) = ex26G.gcellQuotProj x
      rw [constIccThread_surj x]
  let eG : GCellQuotient ex26G ≃ₜ Set.Icc (0 : ℝ) 1 :=
    { toFun := φG
      invFun := ψG
      left_inv := hG_left
      right_inv := fun _ ↦ rfl
      continuous_toFun := hφG_cont
      continuous_invFun := hψG_cont }
  let eqvH : Set.Icc (0 : ℝ) 1 ≃ GCellQuotient ex26H :=
    Equiv.ofBijective (fun t ↦ ex26H.gcellQuotProj (ex26FullCurve t.1))
      ⟨ex26FullCurve_proj_injective, ex26FullCurve_proj_surjective⟩
  let hcontH : Continuous ⇑eqvH := continuous_ex26FullCurve_proj
  let eH_inv : Set.Icc (0 : ℝ) 1 ≃ₜ GCellQuotient ex26H :=
    hcontH.homeoOfEquivCompactToT2
  let eH : GCellQuotient ex26H ≃ₜ Set.Icc (0 : ℝ) 1 := eH_inv.symm
  let eF : GCellQuotient ex26G ≃ₜ GCellQuotient ex26H := eG.trans eH_inv
  have heF_eq : ⇑eF = ex26F := by
    ext q
    induction q using Quotient.ind with
    | _ x => rfl
  have hF_cont : Continuous ex26F := by
    rw [← heF_eq]
    exact eF.continuous
  refine ⟨⟨eG⟩, ⟨eH⟩, ⟨⟨eF, heF_eq⟩⟩, hF_cont, ?_⟩
  rintro ⟨f, hf, hquot, hf_cont⟩
  have hf_at : ∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 → t.1 ≤ 1 / 2 →
      (f (constIccThread t) 0 : Set.Icc (0 : ℝ) 1) = ex26CurveRaw (2 * t.1) 0 := by
    intro t ht_pos ht_half
    have hq : ex26H.gcellQuotProj (f (constIccThread t)) =
        ex26H.gcellQuotProj (ex26CurveRaw (2 * t.1)) := by
      let xt : InverseLimit ex26G.toInverseSeq := constIccThread t
      have h1 : ex26H.gcellQuotProj (f xt) = ex26F (ex26G.gcellQuotProj xt) :=
        (WeakGCellMap.quotMap_proj hf xt).symm.trans (congrFun hquot (ex26G.gcellQuotProj xt))
      have h2 : ex26F (ex26G.gcellQuotProj xt) =
          ex26H.gcellQuotProj (ex26CurveRaw (2 * t.1)) := by
        change ex26H.gcellQuotProj (ex26FullCurve t.1) =
          ex26H.gcellQuotProj (ex26CurveRaw (2 * t.1))
        simp only [ex26FullCurve, not_le.mpr ht_pos, ht_half, ↓reduceIte]
      exact h1.trans h2
    have hrel := (ex26H.gcellQuotProj_eq_iff).mp hq
    have hfl_ge : 1 ≤ Nat.floor (1 / (2 * t.1)) := by
      rw [Nat.one_le_floor_iff]
      exact (one_le_div (by positivity : 0 < 2 * t.1)).mpr (by linarith)
    let k := ex26Index (2 * t.1)
    have hk_eq : Nat.floor (1 / (2 * t.1)) = k + 1 := by
      dsimp [k, ex26Index]
      omega
    have hk1 : (k + 1 : ℝ) ≤ 1 / (2 * t.1) := by
      have hfl := Nat.floor_le (by positivity : 0 ≤ 1 / (2 * t.1))
      rw [hk_eq] at hfl
      exact_mod_cast hfl
    have hk2 : 1 / (2 * t.1) < (k + 2 : ℝ) := by
      have hlt := Nat.lt_floor_add_one (1 / (2 * t.1))
      rw [hk_eq] at hlt
      push_cast at hlt
      linarith
    have ht1 : 1 / (k + 2 : ℝ) < 2 * t.1 :=
      (one_div_lt (by positivity : 0 < 2 * t.1) (by positivity : (0 : ℝ) < k + 2)).mp hk2
    have ht2 : 2 * t.1 ≤ 1 / (k + 1 : ℝ) :=
      (le_one_div (by positivity : (0 : ℝ) < k + 1) (by positivity : 0 < 2 * t.1)).mp hk1
    have hup : ex26Param k (2 * t.1) < 1 / 2 := (ex26Param_mem ht1 ht2).2
    have hcoord_lt : ((ex26CurveRaw (2 * t.1)) (k + 1) : Set.Icc (0 : ℝ) 1).1 < 1 / 2 := by
      dsimp [ex26CurveRaw]
      change ex26ZigCoord k (ex26Param k (2 * t.1)) (k + 1) < 1 / 2
      dsimp [ex26ZigCoord]
      simp only [Nat.not_succ_le_self, ↓reduceIte, Nat.sub_self, pow_zero, div_one]
      exact max_lt (by norm_num) (min_lt_iff.mpr (Or.inr hup))
    have hrel_m := hrel (k + 1)
    rcases hrel_m with h_eq | ⟨_, hge⟩
    · have h0 := InverseLimit.bondingMap_proj (f (constIccThread t)) (Nat.zero_le (k + 1))
      have h0' := InverseLimit.bondingMap_proj (ex26CurveRaw (2 * t.1)) (Nat.zero_le (k + 1))
      change ex26H.bondingMap 0 (k + 1) (Nat.zero_le _) (f (constIccThread t) (k + 1)) =
        f (constIccThread t) 0 at h0
      change ex26H.bondingMap 0 (k + 1) (Nat.zero_le _) (ex26CurveRaw (2 * t.1) (k + 1)) =
        ex26CurveRaw (2 * t.1) 0 at h0'
      rw [← h0, ← h0', h_eq]
    · linarith
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ (f (constIccThread t) 0 : Set.Icc (0 : ℝ) 1).1
  have hg_cont : Continuous g :=
    continuous_subtype_val.comp
      ((InverseLimit.continuous_proj 0).comp (hf_cont.comp continuous_constIccThread))
  let a : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 / (2 * (n + 1 : ℝ)), by positivity, by
      have : 1 / (2 * (n + 1 : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith⟩
  have ha_tendsto : Tendsto a atTop (nhds (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) := by
    rw [tendsto_subtype_rng]
    have hm := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_one_div_succ_zero
    simpa [a, div_eq_mul_inv, mul_comm, mul_assoc] using hm
  have ha_val : ∀ n : ℕ, g (a n) = 1 / 2 := fun n ↦ by
    have ha_pos : 0 < (a n).1 := by dsimp [a]; positivity
    have ha_half : (a n).1 ≤ 1 / 2 := by
      dsimp [a]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h1 := hf_at (a n) ha_pos ha_half
    have h2a : 2 * (a n).1 = 1 / (n + 1 : ℝ) := by
      dsimp [a]; field_simp
    have heq := ex26CurveRaw_eq_on_Icc n (t := 2 * (a n).1)
      (h2a ▸ one_div_le_one_div_of_le (by positivity) (by linarith)) (h2a ▸ le_rfl)
    have h2 : (ex26CurveRaw (2 * (a n).1) 0 : Set.Icc (0 : ℝ) 1).1 = 1 / 2 := by
      rw [heq, h2a]
      dsimp [ex26Zig, ex26ZigCoord]
      rw [ex26Param_right n]
      norm_num [ex26BondFun]
    exact (congrArg Subtype.val h1).trans h2
  have hlim_half : g ⟨0, le_rfl, zero_le_one⟩ = 1 / 2 := by
    have h1 : Tendsto (fun n ↦ g (a n)) atTop (nhds (g ⟨0, le_rfl, zero_le_one⟩)) :=
      hg_cont.continuousAt.tendsto.comp ha_tendsto
    have h2 : Tendsto (fun n ↦ g (a n)) atTop (nhds (1 / 2 : ℝ)) := by simp [ha_val]
    exact tendsto_nhds_unique h1 h2
  let b : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨(2 / (n + 1 : ℝ) + 1 / (n + 2 : ℝ)) / 6, by positivity, by
      have h1 : 2 / (n + 1 : ℝ) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : 1 / (n + 2 : ℝ) ≤ 1 := div_le_self zero_le_one (by linarith)
      linarith⟩
  have hb_tendsto : Tendsto b atTop (nhds (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) := by
    rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun n : ℕ ↦ 2 / (n + 1 : ℝ)) atTop (nhds 0) := by
      have hm := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_succ_zero
      simpa [div_eq_mul_inv] using hm
    have h2 : Tendsto (fun n : ℕ ↦ 1 / (n + 2 : ℝ)) atTop (nhds 0) := by
      have hs := (tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_succ_zero
      convert hs using 2 with n
      push_cast
      ring
    simpa [b] using (h1.add h2).div_const 6
  have hb_val : ∀ n : ℕ, g (b n) = 1 := fun n ↦ by
    have hb_pos : 0 < (b n).1 := by dsimp [b]; positivity
    have hb_half : (b n).1 ≤ 1 / 2 := by
      dsimp [b]
      have h1 : 2 / (n + 1 : ℝ) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : 1 / (n + 2 : ℝ) ≤ 1 := div_le_self zero_le_one (by linarith)
      linarith
    have h1 := hf_at (b n) hb_pos hb_half
    have hlt : (1 / (n + 2 : ℝ)) < 1 / (n + 1 : ℝ) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hsplit : 2 * (b n).1 = (2 * (1 / (n + 1 : ℝ)) + 1 / (n + 2 : ℝ)) / 3 := by
      dsimp [b]; ring
    have hlo : 1 / (n + 2 : ℝ) ≤ 2 * (b n).1 := by rw [hsplit]; linarith
    have hhi : 2 * (b n).1 ≤ 1 / (n + 1 : ℝ) := by rw [hsplit]; linarith
    have heq := ex26CurveRaw_eq_on_Icc n hlo hhi
    have hparam : ex26Param n (2 * (b n).1) = 1 / 4 := by
      unfold ex26Param
      have hden : (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) ≠ 0 := by linarith
      have hnum : 1 / (n + 1 : ℝ) - 2 * (b n).1 =
          (1 / 3) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by dsimp [b]; ring
      rw [hnum, mul_div_cancel_right₀ _ hden]
      ring
    have h2 : (ex26CurveRaw (2 * (b n).1) 0 : Set.Icc (0 : ℝ) 1).1 = 1 := by
      rw [heq, hparam]
      dsimp [ex26Zig, ex26ZigCoord]
      norm_num [ex26BondFun]
    exact (congrArg Subtype.val h1).trans h2
  have hlim_one : g ⟨0, le_rfl, zero_le_one⟩ = 1 := by
    have h1 : Tendsto (fun n ↦ g (b n)) atTop (nhds (g ⟨0, le_rfl, zero_le_one⟩)) :=
      hg_cont.continuousAt.tendsto.comp hb_tendsto
    have h2 : Tendsto (fun n ↦ g (b n)) atTop (nhds (1 : ℝ)) := by simp [hb_val]
    exact tendsto_nhds_unique h1 h2
  linarith

end ZigzagCurve

end Papers.arxiv_2501_14126
