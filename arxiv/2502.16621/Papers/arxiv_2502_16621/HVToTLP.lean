module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.LevelPlanarity

import Mathlib.Tactic.Linarith

/-!
# Quadratic-Time Reduction from `SF-HV-SEG` to Proper `𝒯`-Level Planarity (`thm:hv-to-rtlp`)

This module formalizes Theorem `thm:hv-to-rtlp` (`main.tex:214-217`): an explicit quadratic-time
reduction `hvToTLP` from `SF-HV-SEG` (`HVSegFin`) to proper `𝒯`-Level Planarity (`TLevelFin`)
whose output level graph is a disjoint union of level-monotone paths with at most one nontrivial
consecutivity constraint per level.
-/

public section

namespace Papers.arxiv_2502_16621

open scoped BigOperators

/-! ### Lifespan, Offset Indexing, and Path Encoding -/

/-- Compute the lifespan `[lo, hi]` (lowest and highest adjacent horizontal level) of vertical
segment `v` in a concrete `HVSegFin`, or `none` if `v` is isolated. -/
def hvLifespan (I : HVSegFin) (v : Fin I.nV) : Option (Fin I.nH × Fin I.nH) :=
  let hs := (List.finRange I.nH).filter fun h ↦ I.adj h v
  match hs with
  | [] => none
  | h0 :: rest => some (h0, rest.getLastD h0)

/-- Exact characterization of `hvLifespan`: when `some (lo, hi)`, `lo ≤ hi`, both `lo` and `hi`
are adjacent to `v`, and every adjacent `h` satisfies `lo ≤ h ≤ hi`. -/
theorem hvLifespan_spec (I : HVSegFin) (v : Fin I.nV) :
    match hvLifespan I v with
    | none => ∀ h : Fin I.nH, I.adj h v = false
    | some (lo, hi) =>
      lo.val ≤ hi.val ∧ I.adj lo v = true ∧ I.adj hi v = true ∧
      ∀ h : Fin I.nH, I.adj h v = true → lo.val ≤ h.val ∧ h.val ≤ hi.val := by
  have hsorted : ((List.finRange I.nH).filter fun h ↦ I.adj h v).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange I.nH).filter _
  have hmem_iff : ∀ h : Fin I.nH,
      h ∈ ((List.finRange I.nH).filter fun h ↦ I.adj h v) ↔ I.adj h v = true := by
    intro h
    simp only [List.mem_filter, List.mem_finRange, true_and]
  unfold hvLifespan
  generalize hL : ((List.finRange I.nH).filter fun h ↦ I.adj h v) = L at hsorted hmem_iff ⊢
  cases L with
  | nil =>
    intro h
    by_contra hne
    have htr : I.adj h v = true := by cases hc : I.adj h v <;> simp_all
    exact absurd ((hmem_iff h).mpr htr) (by simp)
  | cons h0 rest =>
    have hhead_le : ∀ x ∈ h0 :: rest, h0.val ≤ x.val := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_refl _
      · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 x hx')
    have hlast_eq : ∀ (l : List (Fin I.nH)) (d : Fin I.nH),
        l.getLastD d = (d :: l).getLast (List.cons_ne_nil d l) := by
      intro l d
      induction l generalizing d with
      | nil => rfl
      | cons r rs ih =>
        rw [List.getLastD_cons, List.getLast_cons (List.cons_ne_nil r rs)]
        exact ih r
    have hlast_mem : rest.getLastD h0 ∈ h0 :: rest := by
      rw [hlast_eq]
      exact List.getLast_mem (List.cons_ne_nil h0 rest)
    have hle_last : ∀ x ∈ h0 :: rest, x.val ≤ (rest.getLastD h0).val := by
      intro x hx
      rw [hlast_eq]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.getLast_eq_getElem]
      by_cases hlast : i = (h0 :: rest).length - 1
      · subst hlast; exact le_refl _
      · have hlt : i < (h0 :: rest).length - 1 := by omega
        exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted) i ((h0 :: rest).length - 1) hi
          (by omega) hlt)
    refine ⟨hhead_le _ hlast_mem, (hmem_iff h0).mp List.mem_cons_self,
      (hmem_iff _).mp hlast_mem, fun h hadj ↦ ?_⟩
    have hm := (hmem_iff h).mpr hadj
    exact ⟨hhead_le h hm, hle_last h hm⟩

/-- Decidable activity predicate for `HVSegFin`. -/
def hvIsActiveBool (I : HVSegFin) (h : Fin I.nH) (v : Fin I.nV) : Bool :=
  match hvLifespan I v with
  | none => false
  | some (lo, hi) => decide (lo.val ≤ h.val ∧ h.val ≤ hi.val)

/-- `hvIsActiveBool I h v = true` iff `isActive I.toInstance h v`. -/
theorem hvIsActiveBool_eq_true_iff (I : HVSegFin) (h : Fin I.nH) (v : Fin I.nV) :
    hvIsActiveBool I h v = true ↔ isActive I.toInstance h v := by
  rw [isActive_iff]
  have hspec := hvLifespan_spec I v
  unfold hvIsActiveBool
  cases hls : hvLifespan I v with
  | none =>
    rw [hls] at hspec
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨⟨h₁, hadj1, _⟩, _⟩
    have htr : I.adj h₁ v = true := (HVSegFin.toInstance_adj I h₁ v).mp hadj1
    rw [hspec h₁] at htr
    exact Bool.false_ne_true htr
  | some p =>
    rcases p with ⟨lo, hi⟩
    rw [hls] at hspec
    rcases hspec with ⟨_, hlo, hhi, hbound⟩
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨lo, (HVSegFin.toInstance_adj I lo v).mpr hlo, h1⟩,
        ⟨hi, (HVSegFin.toInstance_adj I hi v).mpr hhi, h2⟩⟩
    · rintro ⟨⟨h₁, hadj1, hle1⟩, ⟨h₂, hadj2, hle2⟩⟩
      have b1 := hbound h₁ ((HVSegFin.toInstance_adj I h₁ v).mp hadj1)
      have b2 := hbound h₂ ((HVSegFin.toInstance_adj I h₂ v).mp hadj2)
      have hle1' : h₁.val ≤ h.val := hle1
      have hle2' : h.val ≤ h₂.val := hle2
      omega

/-- Number of active levels (path length) of vertical segment `v` in `I`. -/
def hvSpan (I : HVSegFin) (v : Fin I.nV) : ℕ :=
  match hvLifespan I v with
  | none => 0
  | some (lo, hi) => hi.val - lo.val + 1

/-- `hvSpan I v ≤ I.nH`. -/
theorem hvSpan_le_nH (I : HVSegFin) (v : Fin I.nV) : hvSpan I v ≤ I.nH := by
  unfold hvSpan
  cases hvLifespan I v with
  | none => exact Nat.zero_le _
  | some p =>
    rcases p with ⟨lo, hi⟩
    dsimp only
    omega

/-- Prefix sum of `hvSpan` over vertical segments `0 .. k - 1`. -/
def hvOffset (I : HVSegFin) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hvOffset I k + if hk : k < I.nV then hvSpan I ⟨k, hk⟩ else 0

/-- Step equation for `hvOffset`. -/
theorem hvOffset_succ (I : HVSegFin) (k : ℕ) :
    hvOffset I (k + 1) = hvOffset I k + if hk : k < I.nV then hvSpan I ⟨k, hk⟩ else 0 := by rfl

/-- Step equation for `hvOffset` at `v : Fin I.nV`. -/
theorem hvOffset_succ_fin (I : HVSegFin) (v : Fin I.nV) :
    hvOffset I (v.val + 1) = hvOffset I v.val + hvSpan I v := by
  rw [hvOffset_succ]
  simp only [v.isLt, ↓reduceDIte, Fin.eta]

/-- `hvOffset I` is monotonically nondecreasing. -/
theorem hvOffset_mono (I : HVSegFin) {a b : ℕ} (hab : a ≤ b) : hvOffset I a ≤ hvOffset I b := by
  induction hab with
  | refl => exact le_refl _
  | @step m _ ih =>
    rw [hvOffset_succ]
    omega

/-- Upper bound `hvOffset I k ≤ k * I.nH`. -/
theorem hvOffset_le (I : HVSegFin) (k : ℕ) : hvOffset I k ≤ k * I.nH := by
  induction k with
  | zero => simp only [hvOffset, Nat.zero_mul, le_refl]
  | succ k ih =>
    rw [hvOffset_succ, Nat.succ_mul]
    split_ifs with hk
    · have := hvSpan_le_nH I ⟨k, hk⟩
      omega
    · omega

/-- Find the vertical segment index `v < k` whose path interval `[hvOffset I v, hvOffset I (v+1))`
contains `idx`. -/
def hvFindOwner (I : HVSegFin) (idx : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if idx < hvOffset I k then hvFindOwner I idx k else k

/-- Correctness of `hvFindOwner`: if `idx < hvOffset I k`, then `hvFindOwner I idx k < k` and
`hvOffset I v ≤ idx < hvOffset I (v + 1)`. -/
theorem hvFindOwner_spec (I : HVSegFin) (idx : ℕ) :
    ∀ k, idx < hvOffset I k →
      hvFindOwner I idx k < k ∧
      hvOffset I (hvFindOwner I idx k) ≤ idx ∧
      idx < hvOffset I (hvFindOwner I idx k + 1)
  | 0, h => by simp only [hvOffset, Nat.not_lt_zero] at h
  | k + 1, h => by
    unfold hvFindOwner
    split_ifs with hlt
    · obtain ⟨h1, h2, h3⟩ := hvFindOwner_spec I idx k hlt
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    · exact ⟨Nat.lt_succ_self k, Nat.le_of_not_lt hlt, h⟩

/-- Uniqueness of the owner vertical segment for `idx`. -/
theorem hvOwner_unique (I : HVSegFin) {idx v₁ v₂ : ℕ}
    (h1a : hvOffset I v₁ ≤ idx) (h1b : idx < hvOffset I (v₁ + 1))
    (h2a : hvOffset I v₂ ≤ idx) (h2b : idx < hvOffset I (v₂ + 1)) : v₁ = v₂ := by
  rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
  · have hle : hvOffset I (v₁ + 1) ≤ hvOffset I v₂ := hvOffset_mono I (by omega)
    omega
  · exact heq
  · have hle : hvOffset I (v₂ + 1) ≤ hvOffset I v₁ := hvOffset_mono I (by omega)
    omega

/-- Encode an active pair `(h, v)` to its vertex index in `Fin (hvOffset I I.nV)`. -/
def hvEncodeVert (I : HVSegFin) (h : Fin I.nH) (v : Fin I.nV) : Option (Fin (hvOffset I I.nV)) :=
  match hls : hvLifespan I v with
  | none => none
  | some (lo, hi) =>
    if hcond : lo.val ≤ h.val ∧ h.val ≤ hi.val then
      some ⟨hvOffset I v.val + (h.val - lo.val), by
        have h1 : hvOffset I (v.val + 1) = hvOffset I v.val + hvSpan I v := hvOffset_succ_fin I v
        have hspan : hvSpan I v = hi.val - lo.val + 1 := by unfold hvSpan; rw [hls]
        have h2 : hvOffset I (v.val + 1) ≤ hvOffset I I.nV := hvOffset_mono I v.isLt
        omega⟩
    else none

/-- Decode a vertex index `u : Fin (hvOffset I I.nV)` to its owner vertical segment `v` and its
level `h`. -/
def hvDecodeVert (I : HVSegFin) (u : Fin (hvOffset I I.nV)) : Fin I.nV × Fin I.nH :=
  let vNat := hvFindOwner I u.val I.nV
  have hspec := hvFindOwner_spec I u.val I.nV u.isLt
  let v : Fin I.nV := ⟨vNat, hspec.1⟩
  have hstep : hvOffset I (vNat + 1) = hvOffset I vNat + hvSpan I v := hvOffset_succ_fin I v
  have hlo : hvOffset I vNat ≤ u.val := hspec.2.1
  have hhi : u.val < hvOffset I (vNat + 1) := hspec.2.2
  have hspan_pos : 0 < hvSpan I v := by omega
  match hls : hvLifespan I v with
  | none =>
    absurd (by unfold hvSpan at hspan_pos; rw [hls] at hspan_pos; exact hspan_pos) (Nat.lt_irrefl 0)
  | some (lo, hi) =>
    have hspan_eq : hvSpan I v = hi.val - lo.val + 1 := by unfold hvSpan; rw [hls]
    have hlo_hi : lo.val ≤ hi.val := by
      have hs := hvLifespan_spec I v; rw [hls] at hs; exact hs.1
    (v, ⟨lo.val + (u.val - hvOffset I vNat), by omega⟩)

/-- `hvEncodeVert` returns `some` iff `hvIsActiveBool I h v = true`. -/
theorem hvEncodeVert_isSome_iff (I : HVSegFin) (h : Fin I.nH) (v : Fin I.nV) :
    (hvEncodeVert I h v).isSome = hvIsActiveBool I h v := by
  unfold hvEncodeVert hvIsActiveBool
  split
  · rename_i hls; rw [hls]; rfl
  · rename_i lo hi hls
    conv_rhs => rw [hls]
    split_ifs with hc
    · dsimp only; rw [decide_eq_true hc]; rfl
    · dsimp only; rw [decide_eq_false hc]; rfl

/-- `hvDecodeVert` is a left inverse to `hvEncodeVert`. -/
theorem hvDecodeVert_encode (I : HVSegFin) (h : Fin I.nH) (v : Fin I.nV)
    (u : Fin (hvOffset I I.nV)) (heq : hvEncodeVert I h v = some u) :
    hvDecodeVert I u = (v, h) := by
  unfold hvEncodeVert at heq
  split at heq
  · cases heq
  · rename_i lo hi hls
    split_ifs at heq with hcond
    · have hu_val : u.val = hvOffset I v.val + (h.val - lo.val) := by
        injection heq with hfin
        exact congrArg Fin.val hfin.symm
      have hspec := hvFindOwner_spec I u.val I.nV u.isLt
      have hstep : hvOffset I (v.val + 1) = hvOffset I v.val + hvSpan I v := hvOffset_succ_fin I v
      have hspan : hvSpan I v = hi.val - lo.val + 1 := by unfold hvSpan; rw [hls]
      have hown : hvFindOwner I u.val I.nV = v.val :=
        hvOwner_unique I hspec.2.1 hspec.2.2 (by omega) (by omega)
      unfold hvDecodeVert
      dsimp only
      have hv_eq : (⟨hvFindOwner I u.val I.nV, hspec.1⟩ : Fin I.nV) = v := Fin.ext hown
      split
      · rename_i hnone
        rw [hv_eq, hls] at hnone
        cases hnone
      · rename_i lo' hi' hls'
        rw [hv_eq, hls] at hls'
        injection hls' with hp
        have hlo' : lo' = lo := congrArg Prod.fst hp.symm
        apply Prod.ext
        · exact hv_eq
        · apply Fin.ext
          dsimp only
          rw [hlo', hown, hu_val]
          omega

/-- `hvEncodeVert` is a left inverse to `hvDecodeVert`. -/
theorem hvEncodeVert_decode (I : HVSegFin) (u : Fin (hvOffset I I.nV)) :
    hvEncodeVert I (hvDecodeVert I u).2 (hvDecodeVert I u).1 = some u := by
  have hspec := hvFindOwner_spec I u.val I.nV u.isLt
  let v : Fin I.nV := ⟨hvFindOwner I u.val I.nV, hspec.1⟩
  have hstep : hvOffset I (v.val + 1) = hvOffset I v.val + hvSpan I v := hvOffset_succ_fin I v
  have hlo : hvOffset I v.val ≤ u.val := hspec.2.1
  have hhi : u.val < hvOffset I (v.val + 1) := hspec.2.2
  have hspan_pos : 0 < hvSpan I v := by omega
  unfold hvDecodeVert
  dsimp only
  split
  · rename_i hnone
    exfalso; unfold hvSpan at hspan_pos; rw [hnone] at hspan_pos; exact Nat.lt_irrefl 0 hspan_pos
  · rename_i lo hi hls
    have hspan_eq : hvSpan I v = hi.val - lo.val + 1 := by unfold hvSpan; rw [hls]
    have hlo_hi : lo.val ≤ hi.val := by
      have hs := hvLifespan_spec I v; rw [hls] at hs; exact hs.1
    dsimp only
    unfold hvEncodeVert
    split
    · rename_i hnone; rw [hls] at hnone; cases hnone
    · rename_i lo' hi' hls'
      rw [hls] at hls'
      injection hls' with hp
      have hlo' : lo' = lo := congrArg Prod.fst hp.symm
      have hhi' : hi' = hi := congrArg Prod.snd hp.symm
      subst hlo'; subst hhi'
      have hcond : lo'.val ≤ lo'.val + (u.val - hvOffset I (hvFindOwner I u.val I.nV)) ∧
          lo'.val + (u.val - hvOffset I (hvFindOwner I u.val I.nV)) ≤ hi'.val := by
        dsimp only [v] at hlo hhi hstep hspan_eq
        omega
      dsimp only
      split_ifs
      congr 1
      apply Fin.ext
      dsimp only
      dsimp only [v] at hlo
      omega

/-- Upward edges for vertical segment `v`: consecutive active levels along `v`'s path. -/
def hvPathEdges (I : HVSegFin) (v : Fin I.nV) :
    List (Fin (hvOffset I I.nV) × Fin (hvOffset I I.nV)) :=
  match hls : hvLifespan I v with
  | none => []
  | some (lo, hi) =>
    (List.range (hi.val - lo.val)).pmap
      (fun d hd ↦
        have hstep : hvOffset I (v.val + 1) = hvOffset I v.val + hvSpan I v := hvOffset_succ_fin I v
        have hspan : hvSpan I v = hi.val - lo.val + 1 := by unfold hvSpan; rw [hls]
        have h2 : hvOffset I (v.val + 1) ≤ hvOffset I I.nV := hvOffset_mono I v.isLt
        (⟨hvOffset I v.val + d, by omega⟩, ⟨hvOffset I v.val + d + 1, by omega⟩))
      (fun _ hd ↦ List.mem_range.mp hd)

/-- All edges of the `TLevelFin` constructed by `hvToTLP`. -/
def hvAllEdges (I : HVSegFin) : List (Fin (hvOffset I I.nV) × Fin (hvOffset I I.nV)) :=
  (List.finRange I.nV).flatMap (hvPathEdges I)

/-- Exact characterization of edges in `hvAllEdges I`. -/
theorem mem_hvAllEdges_iff (I : HVSegFin) (u w : Fin (hvOffset I I.nV)) :
    (u, w) ∈ hvAllEdges I ↔
      (hvDecodeVert I u).1 = (hvDecodeVert I w).1 ∧
      (hvDecodeVert I w).2.val = (hvDecodeVert I u).2.val + 1 := by
  constructor
  · intro hmem
    rw [hvAllEdges, List.mem_flatMap] at hmem
    obtain ⟨v, _, hvmem⟩ := hmem
    unfold hvPathEdges at hvmem
    split at hvmem
    · cases hvmem
    · rename_i lo hi hls
      rw [List.mem_pmap] at hvmem
      obtain ⟨d, hd, hpair⟩ := hvmem
      have hd_lt : d < hi.val - lo.val := List.mem_range.mp hd
      have hlo_hi : lo.val ≤ hi.val := by
        have hs := hvLifespan_spec I v; rw [hls] at hs; exact hs.1
      have hu_eq : hvEncodeVert I ⟨lo.val + d, by omega⟩ v = some u := by
        unfold hvEncodeVert
        split
        · rename_i hnone; rw [hls] at hnone; cases hnone
        · rename_i lo' hi' hls'
          rw [hls] at hls'; injection hls' with hp
          have hlo' : lo' = lo := congrArg Prod.fst hp.symm
          have hhi' : hi' = hi := congrArg Prod.snd hp.symm
          subst hlo'; subst hhi'
          have hc : lo'.val ≤ lo'.val + d ∧ lo'.val + d ≤ hi'.val := by omega
          dsimp only
          split_ifs
          congr 1; apply Fin.ext
          have hu_val := congrArg (fun p ↦ p.1.val) hpair
          dsimp only at hu_val ⊢; omega
      have hw_eq : hvEncodeVert I ⟨lo.val + d + 1, by omega⟩ v = some w := by
        unfold hvEncodeVert
        split
        · rename_i hnone; rw [hls] at hnone; cases hnone
        · rename_i lo' hi' hls'
          rw [hls] at hls'; injection hls' with hp
          have hlo' : lo' = lo := congrArg Prod.fst hp.symm
          have hhi' : hi' = hi := congrArg Prod.snd hp.symm
          subst hlo'; subst hhi'
          have hc : lo'.val ≤ lo'.val + d + 1 ∧ lo'.val + d + 1 ≤ hi'.val := by omega
          dsimp only
          split_ifs
          congr 1; apply Fin.ext
          have hw_val := congrArg (fun p ↦ p.2.val) hpair
          dsimp only at hw_val ⊢; omega
      rw [hvDecodeVert_encode I _ v u hu_eq, hvDecodeVert_encode I _ v w hw_eq]
      exact ⟨rfl, rfl⟩
  · rintro ⟨hv_eq, hl_eq⟩
    let v := (hvDecodeVert I u).1
    let hu := (hvDecodeVert I u).2
    let hw := (hvDecodeVert I w).2
    have heu : hvEncodeVert I hu v = some u := hvEncodeVert_decode I u
    have hew : hvEncodeVert I hw v = some w := by
      have := hvEncodeVert_decode I w
      rwa [← hv_eq] at this
    rw [hvAllEdges, List.mem_flatMap]
    refine ⟨v, List.mem_finRange v, ?_⟩
    unfold hvPathEdges
    split
    · rename_i hnone
      unfold hvEncodeVert at heu
      split at heu
      · cases heu
      · rename_i hls'; rw [hnone] at hls'; cases hls'
    · rename_i lo hi hls
      unfold hvEncodeVert at heu hew
      split at heu
      · cases heu
      · rename_i lo₁ hi₁ hls₁
        rw [hls] at hls₁; injection hls₁ with hp₁
        have hlo₁ : lo₁ = lo := congrArg Prod.fst hp₁.symm
        have hhi₁ : hi₁ = hi := congrArg Prod.snd hp₁.symm
        subst hlo₁; subst hhi₁
        split at hew
        · cases hew
        · rename_i lo₂ hi₂ hls₂
          rw [hls] at hls₂; injection hls₂ with hp₂
          have hlo₂ : lo₂ = lo₁ := congrArg Prod.fst hp₂.symm
          have hhi₂ : hi₂ = hi₁ := congrArg Prod.snd hp₂.symm
          subst hlo₂; subst hhi₂
          split_ifs at heu with hc1
          split_ifs at hew with hc2
          rw [List.mem_pmap]
          refine ⟨hu.val - lo₂.val, List.mem_range.mpr (by omega), ?_⟩
          apply Prod.ext
          · apply Fin.ext
            injection heu with hfin
            have := congrArg Fin.val hfin
            dsimp only at this ⊢; omega
          · apply Fin.ext
            injection hew with hfin
            have := congrArg Fin.val hfin
            dsimp only at this ⊢; omega

/-! ### Per-Level Laminar Trees and Reduction Construction -/

/-- List of intersecting active vertices on level `h`. -/
def hvInterList (I : HVSegFin) (h : Fin I.nH) : List (Fin (hvOffset I I.nV)) :=
  (List.finRange I.nV).filterMap fun v ↦ if I.adj h v then hvEncodeVert I h v else none

/-- List of non-intersecting active vertices on level `h`. -/
def hvNonInterList (I : HVSegFin) (h : Fin I.nH) : List (Fin (hvOffset I I.nV)) :=
  (List.finRange I.nV).filterMap fun v ↦ if I.adj h v then none else hvEncodeVert I h v

/-- The set of vertices on level `h` corresponding to vertical segments intersecting `h`. -/
def hvInterSet (I : HVSegFin) (h : Fin I.nH) : Finset (Fin (hvOffset I I.nV)) :=
  (hvInterList I h).toFinset

/-- Build the laminar constraint tree on level `h` with at most one nontrivial constraint `I(h)`. -/
def hvLevelTree (I : HVSegFin) (h : Fin I.nH) : LaminarTree (Fin (hvOffset I I.nV)) :=
  match hvInterList I h, hvNonInterList I h with
  | [], [] => .empty
  | [], rs => .node (rs.map .leaf)
  | is, [] => .node (is.map .leaf)
  | is, rs => .node (.node (is.map .leaf) :: rs.map .leaf)

/-- Helper: `leavesList` of `.node (l.map .leaf)` equals `l`. -/
theorem leavesList_node_map_leaf {α : Type*} (l : List α) :
    (LaminarTree.node (l.map LaminarTree.leaf)).leavesList = l := by
  rw [LaminarTree.leavesList_node]
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.flatMap_cons, LaminarTree.leavesList_leaf,
      List.singleton_append, ih]

/-- Helper: `nodeCount` of `.node (l.map .leaf)` equals `1 + l.length`. -/
theorem nodeCount_node_map_leaf {α : Type*} (l : List α) :
    (LaminarTree.node (l.map LaminarTree.leaf)).nodeCount = 1 + l.length := by
  rw [LaminarTree.nodeCount_node]
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, LaminarTree.nodeCount_leaf, List.length_cons]
    omega

/-- `hvLevelTree I h` has `nodeCount ≤ I.nV + 2`. -/
theorem hvLevelTree_nodeCount_le (I : HVSegFin) (h : Fin I.nH) :
    (hvLevelTree I h).nodeCount ≤ I.nV + 2 := by
  have hsum : (hvInterList I h).length + (hvNonInterList I h).length ≤ I.nV := by
    have hgen : ∀ (l : List (Fin I.nV)),
        (l.filterMap fun v ↦ if I.adj h v then hvEncodeVert I h v else none).length +
        (l.filterMap fun v ↦ if I.adj h v then none else hvEncodeVert I h v).length ≤ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.filterMap_cons, List.length_cons]
        cases I.adj h a <;> cases hvEncodeVert I h a <;> simp <;> omega
    simpa only [hvInterList, hvNonInterList, List.length_finRange] using hgen (List.finRange I.nV)
  have hsum_leaf : ∀ (l : List (Fin (hvOffset I I.nV))),
      ((l.map LaminarTree.leaf).map LaminarTree.nodeCount).sum = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, LaminarTree.nodeCount_leaf, List.length_cons, ih]
      omega
  unfold hvLevelTree
  cases his : hvInterList I h with
  | nil =>
    cases hrs : hvNonInterList I h with
    | nil => simp only [LaminarTree.nodeCount_empty]; omega
    | cons r rs' =>
      rw [nodeCount_node_map_leaf]
      rw [his, hrs] at hsum
      simp only [List.length_nil, List.length_cons] at hsum ⊢
      omega
  | cons i is' =>
    cases hrs : hvNonInterList I h with
    | nil =>
      rw [nodeCount_node_map_leaf]
      rw [his, hrs] at hsum
      simp only [List.length_nil, List.length_cons] at hsum ⊢
      omega
    | cons r rs' =>
      rw [LaminarTree.nodeCount_node, List.map_cons, List.sum_cons,
        nodeCount_node_map_leaf, hsum_leaf]
      rw [his, hrs] at hsum
      simp only [List.length_cons] at hsum ⊢
      omega

/-- Helper: `filterMap` of an injective partial function over a `Nodup` list is `Nodup`. -/
private theorem nodup_filterMap_of_inj {α β : Type*} {l : List α} (hnd : l.Nodup)
    (f : α → Option β) (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih hnd.2
    | some b =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hb
      rw [List.mem_filterMap] at hb
      obtain ⟨a', ha', hfa'⟩ := hb
      exact hnd.1 ((hinj a a' b hfa hfa') ▸ ha')

/-- `leavesList` of `hvLevelTree I h` equals `hvInterList I h ++ hvNonInterList I h`. -/
theorem hvLevelTree_leavesList (I : HVSegFin) (h : Fin I.nH) :
    (hvLevelTree I h).leavesList = hvInterList I h ++ hvNonInterList I h := by
  unfold hvLevelTree
  cases his : hvInterList I h with
  | nil =>
    cases hrs : hvNonInterList I h with
    | nil => simp
    | cons r rs' => simp only [List.nil_append, leavesList_node_map_leaf]
  | cons i is' =>
    cases hrs : hvNonInterList I h with
    | nil => simp only [List.append_nil, leavesList_node_map_leaf]
    | cons r rs' =>
      rw [LaminarTree.leavesList_node, List.flatMap_cons, leavesList_node_map_leaf]
      have hflat : ((r :: rs').map LaminarTree.leaf).flatMap LaminarTree.leavesList = r :: rs' := by
        simpa only [LaminarTree.leavesList_node] using leavesList_node_map_leaf (r :: rs')
      rw [hflat]

/-- `hvLevelTree I h` is well-formed and every leaf lies on level `h`. -/
theorem hvLevelTree_wf_and_level (I : HVSegFin) (h : Fin I.nH) :
    (hvLevelTree I h).WellFormed ∧
      ∀ u ∈ (hvLevelTree I h).leavesList, (hvDecodeVert I u).2 = h := by
  have hinj : ∀ (v₁ v₂ : Fin I.nV) (u : Fin (hvOffset I I.nV)),
      hvEncodeVert I h v₁ = some u → hvEncodeVert I h v₂ = some u → v₁ = v₂ := by
    intro v₁ v₂ u h1 h2
    have d1 := hvDecodeVert_encode I h v₁ u h1
    have d2 := hvDecodeVert_encode I h v₂ u h2
    exact congrArg Prod.fst (d1.symm.trans d2)
  have his_nd : (hvInterList I h).Nodup := by
    refine nodup_filterMap_of_inj (List.nodup_finRange I.nV) _ fun v₁ v₂ u h1 h2 ↦ ?_
    split_ifs at h1 with ha1
    split_ifs at h2 with ha2
    exact hinj v₁ v₂ u h1 h2
  have hrs_nd : (hvNonInterList I h).Nodup := by
    refine nodup_filterMap_of_inj (List.nodup_finRange I.nV) _ fun v₁ v₂ u h1 h2 ↦ ?_
    split_ifs at h1 with ha1
    split_ifs at h2 with ha2
    exact hinj v₁ v₂ u h1 h2
  have hdisj : ∀ u, u ∈ hvInterList I h → u ∉ hvNonInterList I h := by
    intro u h1 h2
    rw [hvInterList, List.mem_filterMap] at h1
    rw [hvNonInterList, List.mem_filterMap] at h2
    obtain ⟨v₁, _, hv₁⟩ := h1
    obtain ⟨v₂, _, hv₂⟩ := h2
    split_ifs at hv₁ with ha1
    split_ifs at hv₂ with ha2
    have heq : v₁ = v₂ := hinj v₁ v₂ u hv₁ hv₂
    subst heq; exact ha2 ha1
  constructor
  · rw [LaminarTree.wellFormed_iff, hvLevelTree_leavesList, List.nodup_append]
    exact ⟨his_nd, hrs_nd, fun u hu v hv heq ↦ hdisj u hu (heq ▸ hv)⟩
  · intro u hu
    rw [hvLevelTree_leavesList, List.mem_append] at hu
    rcases hu with hu | hu
    · rw [hvInterList, List.mem_filterMap] at hu
      obtain ⟨v, _, hv⟩ := hu
      split_ifs at hv with ha
      exact congrArg Prod.snd (hvDecodeVert_encode I h v u hv)
    · rw [hvNonInterList, List.mem_filterMap] at hu
      obtain ⟨v, _, hv⟩ := hu
      split_ifs at hv with ha
      exact congrArg Prod.snd (hvDecodeVert_encode I h v u hv)

/-- Construct the output `TLevelFin` of the reduction from `HVSegFin` (`main.tex:226-230`). -/
@[expose] def hvToTLPVal (I : HVSegFin) : TLevelFin where
  numVerts := hvOffset I I.nV
  numLevels := I.nH
  level := fun u ↦ (hvDecodeVert I u).2
  edges := hvAllEdges I
  edges_proper := fun e he ↦ ((mem_hvAllEdges_iff I e.1 e.2).mp he).2
  trees := hvLevelTree I
  trees_wf := fun h ↦ (hvLevelTree_wf_and_level I h).1
  trees_level := fun h ↦ (hvLevelTree_wf_and_level I h).2

/-- Time-tracked quadratic-time reduction from `SF-HV-SEG` to proper `𝒯`-Level Planarity
(`thm:hv-to-rtlp`, `main.tex:214-217`), charging explicit `TimeM ℕ` ticks for scanning lifespans,
prefix offsets, edges, and per-level trees. -/
def hvToTLP (I : HVSegFin) : Cslib.Algorithms.Lean.TimeM ℕ TLevelFin := do
  let _ ← stepTicks (I.nV * (I.nH + 1))
  let _ ← stepTicks (I.nV + 1)
  let _ ← stepTicks (hvAllEdges I).length
  let _ ← stepTicks (I.nH * (I.nV + 1))
  pure (hvToTLPVal I)

/-- Return value of `hvToTLP`. -/
theorem hvToTLP_ret (I : HVSegFin) : (hvToTLP I).ret = hvToTLPVal I := by
  simp only [hvToTLP, Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure]

/-- Number of edges in `hvAllEdges I` is at most `I.nV * I.nH`. -/
theorem hvAllEdges_length_le (I : HVSegFin) : (hvAllEdges I).length ≤ I.nV * I.nH := by
  unfold hvAllEdges
  rw [List.length_flatMap]
  have hle : ∀ v ∈ List.finRange I.nV, (hvPathEdges I v).length ≤ I.nH := by
    intro v _
    unfold hvPathEdges
    split
    · simp
    · rename_i lo hi _
      simp only [List.length_pmap, List.length_range]
      omega
  have hsum : ((List.finRange I.nV).map (fun v ↦ (hvPathEdges I v).length)).sum ≤
      ((List.finRange I.nV).map (fun _ ↦ I.nH)).sum := by
    have hgen : ∀ (l : List (Fin I.nV)), (∀ v ∈ l, (hvPathEdges I v).length ≤ I.nH) →
        (l.map (fun v ↦ (hvPathEdges I v).length)).sum ≤ (l.map (fun _ ↦ I.nH)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hl a List.mem_cons_self
        have h2 := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        omega
    exact hgen _ hle
  have hconst : ((List.finRange I.nV).map (fun _ ↦ I.nH)).sum = I.nV * I.nH := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]
  omega

/-- Time bound for `hvToTLP`: at most `4 * (I.size + 1)^2`. -/
theorem hvToTLP_time_le (I : HVSegFin) : (hvToTLP I).time ≤ 4 * (I.size + 1) ^ 2 := by
  have he := hvAllEdges_length_le I
  have htime : (hvToTLP I).time =
      I.nV * (I.nH + 1) + (I.nV + 1) + (hvAllEdges I).length + I.nH * (I.nV + 1) := by
    simp only [hvToTLP, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTicks_time]
    omega
  rw [htime, HVSegFin.size_eq]
  nlinarith

/-- Output size bound for `hvToTLP`: at most `5 * (I.size + 1)^2`. -/
theorem hvToTLP_size_le (I : HVSegFin) : (hvToTLPVal I).size ≤ 5 * (I.size + 1) ^ 2 := by
  have hsz : (hvToTLPVal I).size =
      hvOffset I I.nV + I.nH + (hvAllEdges I).length +
        ∑ h : Fin I.nH, (hvLevelTree I h).nodeCount := rfl
  rw [hsz, HVSegFin.size_eq]
  have hv := hvOffset_le I I.nV
  have he := hvAllEdges_length_le I
  have ht : ∑ h : Fin I.nH, (hvLevelTree I h).nodeCount ≤ I.nH * (I.nV + 2) := by
    calc ∑ h : Fin I.nH, (hvLevelTree I h).nodeCount
        ≤ ∑ _h : Fin I.nH, (I.nV + 2) := Finset.sum_le_sum fun h _ ↦ hvLevelTree_nodeCount_le I h
      _ = I.nH * (I.nV + 2) := by simp
  nlinarith

/-- The level graph constructed by `hvToTLP` is a disjoint union of level-monotone paths. -/
theorem hvToTLP_isDisjointLevelMonotonePaths (I : HVSegFin) :
    (hvToTLPVal I).toLevelGraph.IsDisjointLevelMonotonePaths := by
  rw [LevelGraph.isDisjointLevelMonotonePaths_iff]
  refine ⟨(hvToTLPVal I).toLevelGraph_isProper, fun u v₁ v₂ hadj1 hadj2 hlv ↦ ?_⟩
  have hdec : ∀ w, (hvToTLPVal I).toLevelGraph.graph.Adj u w →
      (hvDecodeVert I u).1 = (hvDecodeVert I w).1 := by
    intro w h
    rw [TLevelFin.toLevelGraph_adj_iff] at h
    rcases h with h | h
    · exact ((mem_hvAllEdges_iff I u w).mp h).1
    · exact ((mem_hvAllEdges_iff I w u).mp h).1.symm
  have hv_eq : (hvDecodeVert I v₁).1 = (hvDecodeVert I v₂).1 :=
    (hdec v₁ hadj1).symm.trans (hdec v₂ hadj2)
  have hl_eq : (hvDecodeVert I v₁).2 = (hvDecodeVert I v₂).2 := Fin.ext hlv
  have he1 := hvEncodeVert_decode I v₁
  have he2 := hvEncodeVert_decode I v₂
  rw [hv_eq, hl_eq] at he1
  exact Option.some.inj (he1.symm.trans he2)

/-- Every constraint on level `h` of `hvToTLPVal I` is either a singleton, the entire level, or
`hvInterSet I h` (`main.tex:230`). -/
theorem hvToTLP_constraint_mem (I : HVSegFin) (h : Fin I.nH)
    (A : Finset (Fin (hvOffset I I.nV)))
    (hA : A ∈ (hvToTLPVal I).toInstance.constraints h) :
    A.card ≤ 1 ∨ A = (hvToTLPVal I).toLevelGraph.levelSet h ∨ A = hvInterSet I h := by
  have hcs_leaf : ∀ (l : List (Fin (hvOffset I I.nV))) (B : Finset (Fin (hvOffset I I.nV))),
      B ∈ (LaminarTree.node (l.map LaminarTree.leaf)).constraintSets →
      B.card ≤ 1 ∨ B = l.toFinset := by
    intro l B hB
    rw [LaminarTree.mem_constraintSets_node] at hB
    rcases hB with rfl | ⟨c, hc, hBc⟩
    · right; rw [LaminarTree.leaves_eq_toFinset, leavesList_node_map_leaf]
    · left
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
      rw [LaminarTree.constraintSets_leaf, Finset.mem_singleton] at hBc
      subst hBc; simp
  have hfull : (hvLevelTree I h).leaves = (hvToTLPVal I).toLevelGraph.levelSet h := by
    ext u
    have hmem_lv : u ∈ (hvToTLPVal I).toLevelGraph.levelSet h ↔ (hvDecodeVert I u).2.val = h.val :=
      LevelGraph.mem_levelSet (hvToTLPVal I).toLevelGraph h u
    rw [LaminarTree.mem_leaves, hvLevelTree_leavesList, List.mem_append]
    refine Iff.trans ?_ hmem_lv.symm
    constructor
    · intro hm
      have hlv := (hvLevelTree_wf_and_level I h).2 u
        (by rw [hvLevelTree_leavesList, List.mem_append]; exact hm)
      exact congrArg Fin.val hlv
    · intro hlv
      have hlv' : (hvDecodeVert I u).2 = h := Fin.ext hlv
      have henc := hvEncodeVert_decode I u
      rw [hlv'] at henc
      by_cases hadj : I.adj h (hvDecodeVert I u).1 = true
      · left; rw [hvInterList, List.mem_filterMap]
        exact ⟨(hvDecodeVert I u).1, List.mem_finRange _, by simp [hadj, henc]⟩
      · right; rw [hvNonInterList, List.mem_filterMap]
        exact ⟨(hvDecodeVert I u).1, List.mem_finRange _, by simp [hadj, henc]⟩
  change A ∈ (hvLevelTree I h).constraintSets at hA
  unfold hvLevelTree at hA
  cases his : hvInterList I h with
  | nil =>
    cases hrs : hvNonInterList I h with
    | nil =>
      rw [his, hrs] at hA
      simp only [LaminarTree.constraintSets_empty] at hA
      exact False.elim (Finset.notMem_empty _ hA)
    | cons r rs' =>
      rw [his, hrs] at hA
      rcases hcs_leaf (r :: rs') A hA with hc | rfl
      · exact Or.inl hc
      · right; left
        rw [← hfull, LaminarTree.leaves_eq_toFinset, hvLevelTree_leavesList, his, hrs,
          List.nil_append]
  | cons i is' =>
    cases hrs : hvNonInterList I h with
    | nil =>
      rw [his, hrs] at hA
      rcases hcs_leaf (i :: is') A hA with hc | rfl
      · exact Or.inl hc
      · right; right; rw [hvInterSet, his]
    | cons r rs' =>
      rw [his, hrs] at hA
      dsimp only at hA
      rw [LaminarTree.mem_constraintSets_node] at hA
      rcases hA with rfl | ⟨c, hc, hAc⟩
      · right; left
        rw [← hfull, LaminarTree.leaves_eq_toFinset, LaminarTree.leaves_eq_toFinset,
          hvLevelTree_leavesList, his, hrs]
        rw [LaminarTree.leavesList_node, List.flatMap_cons, leavesList_node_map_leaf]
        have hflat : ((r :: rs').map LaminarTree.leaf).flatMap LaminarTree.leavesList = r :: rs' :=
          by simpa only [LaminarTree.leavesList_node] using leavesList_node_map_leaf (r :: rs')
        rw [hflat]
      · rcases List.mem_cons.mp hc with rfl | hc'
        · rcases hcs_leaf (i :: is') A hAc with hc | rfl
          · exact Or.inl hc
          · right; right; rw [hvInterSet, his]
        · left
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc'
          rw [LaminarTree.constraintSets_leaf, Finset.mem_singleton] at hAc
          subst hAc; simp

/-- Every level of `hvToTLPVal I` has at most one nontrivial constraint set (`main.tex:230`). -/
theorem hvToTLP_at_most_one_constraint (I : HVSegFin) (h : Fin (hvToTLPVal I).numLevels) :
    ∃ S : Finset (Fin (hvToTLPVal I).numVerts),
      ∀ A ∈ (hvToTLPVal I).toInstance.constraints h,
        A.card ≤ 1 ∨ A = (hvToTLPVal I).toLevelGraph.levelSet h ∨ A = S :=
  ⟨hvInterSet I h, hvToTLP_constraint_mem I h⟩

/-- Equivalence of `hvToTLPVal I` and `I` (`main.tex:233-248`). -/
theorem hvToTLP_isYes_iff (I : HVSegFin) : (hvToTLPVal I).IsYes ↔ I.IsYes := by
  classical
  rw [TLevelFin.isYes_iff, tLevelYes_iff_consistent_orders, HVSegFin.isYes_iff,
    hvSegYes_iff_exists_linearOrder]
  have hmem_inter : ∀ (h : Fin I.nH) (u : Fin (hvOffset I I.nV)),
      (hvDecodeVert I u).2 = h →
      (u ∈ hvInterSet I h ↔ I.adj h (hvDecodeVert I u).1 = true) := by
    intro h u hlv
    simp only [hvInterSet, hvInterList, List.mem_toFinset, List.mem_filterMap, List.mem_finRange,
      true_and]
    constructor
    · rintro ⟨v, hv⟩
      split_ifs at hv with ha
      have hd := hvDecodeVert_encode I h v u hv
      rw [hd]; exact ha
    · intro ha
      refine ⟨(hvDecodeVert I u).1, ?_⟩
      simp only [ha, ↓reduceIte]
      have henc := hvEncodeVert_decode I u
      rwa [hlv] at henc
  have hS_in_constraints : ∀ (h : Fin I.nH),
      (hvInterSet I h).Nonempty → hvInterSet I h ∈ (hvToTLPVal I).toInstance.constraints h := by
    intro h hSne
    change hvInterSet I h ∈ (hvLevelTree I h).constraintSets
    unfold hvLevelTree
    cases his : hvInterList I h with
    | nil =>
      exfalso; obtain ⟨x, hx⟩ := hSne
      simp only [hvInterSet, his, List.toFinset_nil, Finset.notMem_empty] at hx
    | cons i is' =>
      cases hrs : hvNonInterList I h with
      | nil =>
        rw [LaminarTree.mem_constraintSets_node]
        left
        rw [hvInterSet, his, LaminarTree.leaves_eq_toFinset, leavesList_node_map_leaf]
      | cons r rs' =>
        rw [LaminarTree.mem_constraintSets_node]
        right
        refine ⟨LaminarTree.node ((i :: is').map LaminarTree.leaf), List.mem_cons_self, ?_⟩
        rw [LaminarTree.mem_constraintSets_node]
        left
        rw [hvInterSet, his, LaminarTree.leaves_eq_toFinset, leavesList_node_map_leaf]
  constructor
  · rintro ⟨σ, hcons, hsat⟩
    rw [consistentLevelOrders_iff] at hcons
    rw [levelOrdersSatisfyConstraints_iff] at hsat
    let D : Fin I.nH → Finset (Fin I.nV) := fun h ↦
      Finset.univ.filter fun v ↦ hvIsActiveBool I h v = true
    have hD_cons : ∀ (v : Fin I.nV) (i j m : Fin I.nH),
        i ≤ j → j ≤ m → v ∈ D i → v ∈ D m → v ∈ D j := by
      intro v i j m hij hjm hi hm
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, hvIsActiveBool_eq_true_iff,
        isActive_iff] at hi hm ⊢
      exact ⟨⟨hi.1.choose, hi.1.choose_spec.1, le_trans hi.1.choose_spec.2 hij⟩,
        ⟨hm.2.choose, hm.2.choose_spec.1, le_trans hjm hm.2.choose_spec.2⟩⟩
    let hbij : ∀ (h : Fin I.nH), {v : Fin I.nV // v ∈ D h} →
        {u : Fin (hvOffset I I.nV) // (hvToTLPVal I).toLevelGraph.level u = h.val} := fun h v ↦
      have hact : (hvEncodeVert I h v.1).isSome = true := by
        rw [hvEncodeVert_isSome_iff]
        exact (Finset.mem_filter.mp v.2).2
      let u := (hvEncodeVert I h v.1).get hact
      ⟨u, by
        have hd := hvDecodeVert_encode I h v.1 u (Option.some_get hact).symm
        change ((hvDecodeVert I u).2).val = h.val
        rw [hd]⟩
    have hbij_inj : ∀ (h : Fin I.nH), Function.Injective (hbij h) := by
      intro h v₁ v₂ heq
      have hu : (hbij h v₁).1 = (hbij h v₂).1 := congrArg Subtype.val heq
      have hact1 : (hvEncodeVert I h v₁.1).isSome = true := by
        rw [hvEncodeVert_isSome_iff]; exact (Finset.mem_filter.mp v₁.2).2
      have hact2 : (hvEncodeVert I h v₂.1).isSome = true := by
        rw [hvEncodeVert_isSome_iff]; exact (Finset.mem_filter.mp v₂.2).2
      have d1 := hvDecodeVert_encode I h v₁.1 _ (Option.some_get hact1).symm
      have d2 := hvDecodeVert_encode I h v₂.1 _ (Option.some_get hact2).symm
      change (hvEncodeVert I h v₁.1).get hact1 = (hvEncodeVert I h v₂.1).get hact2 at hu
      rw [hu] at d1
      exact Subtype.ext (congrArg Prod.fst (d1.symm.trans d2))
    let τ : (h : Fin I.nH) → LinearOrder {v : Fin I.nV // v ∈ D h} := fun h ↦
      @linearOrderOfInj _ _ (σ h) (hbij h) (hbij_inj h)
    have hadj_agree : ∀ (i : Fin I.nH) (hi : i.val + 1 < I.nH) (x y : Fin I.nV)
        (hx1 : x ∈ D i) (hx2 : x ∈ D ⟨i.val + 1, hi⟩)
        (hy1 : y ∈ D i) (hy2 : y ∈ D ⟨i.val + 1, hi⟩),
        (τ i).le ⟨x, hx1⟩ ⟨y, hy1⟩ ↔ (τ ⟨i.val + 1, hi⟩).le ⟨x, hx2⟩ ⟨y, hy2⟩ := by
      intro i hi x y hx1 hx2 hy1 hy2
      by_cases hxy : x = y
      · subst hxy
        exact ⟨fun _ ↦ (τ ⟨i.val + 1, hi⟩).le_refl _, fun _ ↦ (τ i).le_refl _⟩
      · have hne1 : hbij i ⟨x, hx1⟩ ≠ hbij i ⟨y, hy1⟩ :=
          fun h ↦ hxy (congrArg (fun p : {v : Fin I.nV // v ∈ D i} ↦ p.1) (hbij_inj i h))
        have hne2 : hbij ⟨i.val + 1, hi⟩ ⟨x, hx2⟩ ≠ hbij ⟨i.val + 1, hi⟩ ⟨y, hy2⟩ :=
          fun h ↦ hxy (congrArg (fun p : {v : Fin I.nV // v ∈ D ⟨i.val + 1, hi⟩} ↦ p.1)
            (hbij_inj ⟨i.val + 1, hi⟩ h))
        have hedg_x : (hvToTLPVal I).toLevelGraph.graph.Adj
            (hbij i ⟨x, hx1⟩).1 (hbij ⟨i.val + 1, hi⟩ ⟨x, hx2⟩).1 := by
          change ((hbij i ⟨x, hx1⟩).1, (hbij ⟨i.val + 1, hi⟩ ⟨x, hx2⟩).1) ∈ hvAllEdges I ∨ _
          left
          rw [mem_hvAllEdges_iff]
          have ha1 : (hvEncodeVert I i x).isSome = true := by
            rw [hvEncodeVert_isSome_iff]; exact (Finset.mem_filter.mp hx1).2
          have ha2 : (hvEncodeVert I ⟨i.val + 1, hi⟩ x).isSome = true := by
            rw [hvEncodeVert_isSome_iff]; exact (Finset.mem_filter.mp hx2).2
          have d1 := hvDecodeVert_encode I i x _ (Option.some_get ha1).symm
          have d2 := hvDecodeVert_encode I ⟨i.val + 1, hi⟩ x _ (Option.some_get ha2).symm
          change (hvDecodeVert I ((hvEncodeVert I i x).get ha1)).1 =
            (hvDecodeVert I ((hvEncodeVert I ⟨i.val + 1, hi⟩ x).get ha2)).1 ∧
            (hvDecodeVert I ((hvEncodeVert I ⟨i.val + 1, hi⟩ x).get ha2)).2.val =
            (hvDecodeVert I ((hvEncodeVert I i x).get ha1)).2.val + 1
          rw [d1, d2]
          exact ⟨rfl, rfl⟩
        have hedg_y : (hvToTLPVal I).toLevelGraph.graph.Adj
            (hbij i ⟨y, hy1⟩).1 (hbij ⟨i.val + 1, hi⟩ ⟨y, hy2⟩).1 := by
          change ((hbij i ⟨y, hy1⟩).1, (hbij ⟨i.val + 1, hi⟩ ⟨y, hy2⟩).1) ∈ hvAllEdges I ∨ _
          left
          rw [mem_hvAllEdges_iff]
          have ha1 : (hvEncodeVert I i y).isSome = true := by
            rw [hvEncodeVert_isSome_iff]; exact (Finset.mem_filter.mp hy1).2
          have ha2 : (hvEncodeVert I ⟨i.val + 1, hi⟩ y).isSome = true := by
            rw [hvEncodeVert_isSome_iff]; exact (Finset.mem_filter.mp hy2).2
          have d1 := hvDecodeVert_encode I i y _ (Option.some_get ha1).symm
          have d2 := hvDecodeVert_encode I ⟨i.val + 1, hi⟩ y _ (Option.some_get ha2).symm
          change (hvDecodeVert I ((hvEncodeVert I i y).get ha1)).1 =
            (hvDecodeVert I ((hvEncodeVert I ⟨i.val + 1, hi⟩ y).get ha2)).1 ∧
            (hvDecodeVert I ((hvEncodeVert I ⟨i.val + 1, hi⟩ y).get ha2)).2.val =
            (hvDecodeVert I ((hvEncodeVert I i y).get ha1)).2.val + 1
          rw [d1, d2]
          exact ⟨rfl, rfl⟩
        have hlt_iff := hcons i hi (hbij i ⟨x, hx1⟩) (hbij i ⟨y, hy1⟩)
          (hbij ⟨i.val + 1, hi⟩ ⟨x, hx2⟩) (hbij ⟨i.val + 1, hi⟩ ⟨y, hy2⟩)
          hedg_x hedg_y hne1 hne2
        have hle1 : (τ i).le ⟨x, hx1⟩ ⟨y, hy1⟩ ↔ (σ i).le (hbij i ⟨x, hx1⟩) (hbij i ⟨y, hy1⟩) :=
          @linearOrderOfInj_le_iff _ _ (σ i) (hbij i) (hbij_inj i) ⟨x, hx1⟩ ⟨y, hy1⟩
        have hle2 : (τ ⟨i.val + 1, hi⟩).le ⟨x, hx2⟩ ⟨y, hy2⟩ ↔
            (σ ⟨i.val + 1, hi⟩).le (hbij ⟨i.val + 1, hi⟩ ⟨x, hx2⟩)
              (hbij ⟨i.val + 1, hi⟩ ⟨y, hy2⟩) :=
          @linearOrderOfInj_le_iff _ _ (σ ⟨i.val + 1, hi⟩) (hbij ⟨i.val + 1, hi⟩)
            (hbij_inj ⟨i.val + 1, hi⟩) ⟨x, hx2⟩ ⟨y, hy2⟩
        refine Iff.trans hle1 (Iff.trans ?_ hle2.symm)
        constructor
        · intro hle
          exact @le_of_lt _ (σ ⟨i.val + 1, hi⟩).toPreorder _ _
            (hlt_iff.mp (@lt_of_le_of_ne _ (σ i).toPartialOrder _ _ hle hne1))
        · intro hle
          exact @le_of_lt _ (σ i).toPreorder _ _
            (hlt_iff.mpr (@lt_of_le_of_ne _ (σ ⟨i.val + 1, hi⟩).toPartialOrder _ _ hle hne2))
    obtain ⟨σV, hσV⟩ := exists_global_order_of_consistent_seq I.nH D hD_cons τ hadj_agree
    refine ⟨σV, fun h v₁ v₂ w hv₁ hv₂ hact hle1 hle2 ↦ ?_⟩
    have hv1D : v₁ ∈ D h := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hvIsActiveBool_eq_true_iff I h v₁).mpr
        ((isActive_iff I.toInstance h v₁).mpr ⟨⟨h, hv₁, le_refl _⟩, ⟨h, hv₁, le_refl _⟩⟩)⟩
    have hv2D : v₂ ∈ D h := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hvIsActiveBool_eq_true_iff I h v₂).mpr
        ((isActive_iff I.toInstance h v₂).mpr ⟨⟨h, hv₂, le_refl _⟩, ⟨h, hv₂, le_refl _⟩⟩)⟩
    have hwD : w ∈ D h := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hvIsActiveBool_eq_true_iff I h w).mpr hact⟩
    let u₁ := hbij h ⟨v₁, hv1D⟩
    let u₂ := hbij h ⟨v₂, hv2D⟩
    let uw := hbij h ⟨w, hwD⟩
    have hu1_dec : hvDecodeVert I u₁.1 = (v₁, h) := by
      have ha : (hvEncodeVert I h v₁).isSome = true := by
        rw [hvEncodeVert_isSome_iff]; exact (Finset.mem_filter.mp hv1D).2
      exact hvDecodeVert_encode I h v₁ _ (Option.some_get ha).symm
    have hu2_dec : hvDecodeVert I u₂.1 = (v₂, h) := by
      have ha : (hvEncodeVert I h v₂).isSome = true := by
        rw [hvEncodeVert_isSome_iff]; exact (Finset.mem_filter.mp hv2D).2
      exact hvDecodeVert_encode I h v₂ _ (Option.some_get ha).symm
    have huw_dec : hvDecodeVert I uw.1 = (w, h) := by
      have ha : (hvEncodeVert I h w).isSome = true := by
        rw [hvEncodeVert_isSome_iff]; exact (Finset.mem_filter.mp hwD).2
      exact hvDecodeVert_encode I h w _ (Option.some_get ha).symm
    have hu1S : u₁.1 ∈ hvInterSet I h := by
      rw [hmem_inter h u₁.1 (congrArg Prod.snd hu1_dec), congrArg Prod.fst hu1_dec]
      exact (HVSegFin.toInstance_adj I h v₁).mp hv₁
    have hu2S : u₂.1 ∈ hvInterSet I h := by
      rw [hmem_inter h u₂.1 (congrArg Prod.snd hu2_dec), congrArg Prod.fst hu2_dec]
      exact (HVSegFin.toInstance_adj I h v₂).mp hv₂
    have hSc : hvInterSet I h ∈ (hvToTLPVal I).toInstance.constraints h :=
      hS_in_constraints h ⟨u₁.1, hu1S⟩
    have h1 : (σ h).le u₁ uw :=
      (@linearOrderOfInj_le_iff _ _ (σ h) (hbij h) (hbij_inj h) ⟨v₁, hv1D⟩ ⟨w, hwD⟩).mp
        ((hσV h v₁ w hv1D hwD).mp hle1)
    have h2 : (σ h).le uw u₂ :=
      (@linearOrderOfInj_le_iff _ _ (σ h) (hbij h) (hbij_inj h) ⟨w, hwD⟩ ⟨v₂, hv2D⟩).mp
        ((hσV h w v₂ hwD hv2D).mp hle2)
    have huwS : uw.1 ∈ hvInterSet I h := hsat h (hvInterSet I h) hSc u₁ u₂ uw hu1S hu2S h1 h2
    have htr := (hmem_inter h uw.1 (congrArg Prod.snd huw_dec)).mp huwS
    rw [congrArg Prod.fst huw_dec] at htr
    exact (HVSegFin.toInstance_adj I h w).mpr htr
  · rintro ⟨σV, hcons⟩
    have hdec_inj : ∀ (h : Fin (hvToTLPVal I).toInstance.lg.numLevels),
        Function.Injective (fun u : {u : Fin (hvToTLPVal I).numVerts //
          (hvToTLPVal I).toInstance.lg.level u = h.val} ↦ (hvDecodeVert I u.1).1) := by
      intro h u₁ u₂ heq
      apply Subtype.ext
      have hv : (hvDecodeVert I u₁.1).1 = (hvDecodeVert I u₂.1).1 := heq
      have hl : (hvDecodeVert I u₁.1).2 = (hvDecodeVert I u₂.1).2 :=
        Fin.ext (u₁.2.trans u₂.2.symm)
      have e1 := hvEncodeVert_decode I u₁.1
      have e2 := hvEncodeVert_decode I u₂.1
      rw [hv, hl] at e1
      exact Option.some.inj (e1.symm.trans e2)
    let σ : (h : Fin (hvToTLPVal I).toInstance.lg.numLevels) →
        LinearOrder {u : Fin (hvToTLPVal I).numVerts //
          (hvToTLPVal I).toInstance.lg.level u = h.val} :=
      fun h ↦ @linearOrderOfInj _ _ σV _ (hdec_inj h)
    refine ⟨σ, ?_, ?_⟩
    · rw [consistentLevelOrders_iff]
      intro i hi a u b v hab huv _ _
      change (a.1, b.1) ∈ hvAllEdges I ∨ (b.1, a.1) ∈ hvAllEdges I at hab
      change (u.1, v.1) ∈ hvAllEdges I ∨ (v.1, u.1) ∈ hvAllEdges I at huv
      have ha_eq : (hvDecodeVert I a.1).1 = (hvDecodeVert I b.1).1 := by
        rcases hab with hab | hab
        · exact ((mem_hvAllEdges_iff I a.1 b.1).mp hab).1
        · exact ((mem_hvAllEdges_iff I b.1 a.1).mp hab).1.symm
      have hu_eq : (hvDecodeVert I u.1).1 = (hvDecodeVert I v.1).1 := by
        rcases huv with huv | huv
        · exact ((mem_hvAllEdges_iff I u.1 v.1).mp huv).1
        · exact ((mem_hvAllEdges_iff I v.1 u.1).mp huv).1.symm
      change (linearOrderOfInj _ (hdec_inj i)).lt a u ↔
        (linearOrderOfInj _ (hdec_inj ⟨i.val + 1, hi⟩)).lt b v
      rw [@linearOrderOfInj_lt_iff _ _ σV _ (hdec_inj i),
        @linearOrderOfInj_lt_iff _ _ σV _ (hdec_inj ⟨i.val + 1, hi⟩)]
      dsimp only
      rw [ha_eq, hu_eq]
    · rw [levelOrdersSatisfyConstraints_iff]
      intro h A hA x y z hx hy hxz hzy
      rcases hvToTLP_constraint_mem I h A hA with hcard | rfl | rfl
      · have hxy : x.1 = y.1 := Finset.card_le_one.mp hcard x.1 hx y.1 hy
        have hxy' : x = y := Subtype.ext hxy
        subst hxy'
        have hzx : z = x := (σ h).le_antisymm _ _ hzy hxz
        rwa [hzx]
      · exact (LevelGraph.mem_levelSet (hvToTLPVal I).toLevelGraph h z.1).mpr z.2
      · have hx_lv : (hvDecodeVert I x.1).2 = h := Fin.ext x.2
        have hy_lv : (hvDecodeVert I y.1).2 = h := Fin.ext y.2
        have hz_lv : (hvDecodeVert I z.1).2 = h := Fin.ext z.2
        have hx_adj : I.toInstance.adj h (hvDecodeVert I x.1).1 :=
          (HVSegFin.toInstance_adj I h _).mpr ((hmem_inter h x.1 hx_lv).mp hx)
        have hy_adj : I.toInstance.adj h (hvDecodeVert I y.1).1 :=
          (HVSegFin.toInstance_adj I h _).mpr ((hmem_inter h y.1 hy_lv).mp hy)
        have hz_act : isActive I.toInstance h (hvDecodeVert I z.1).1 := by
          refine (hvIsActiveBool_eq_true_iff I h (hvDecodeVert I z.1).1).mp ?_
          have h1 := hvEncodeVert_isSome_iff I h (hvDecodeVert I z.1).1
          have henc := hvEncodeVert_decode I z.1
          rw [hz_lv] at henc
          exact h1.symm.trans (by rw [henc]; rfl)
        have hxz' : σV.le (hvDecodeVert I x.1).1 (hvDecodeVert I z.1).1 :=
          (@linearOrderOfInj_le_iff _ _ σV _ (hdec_inj h) x z).mp hxz
        have hzy' : σV.le (hvDecodeVert I z.1).1 (hvDecodeVert I y.1).1 :=
          (@linearOrderOfInj_le_iff _ _ σV _ (hdec_inj h) z y).mp hzy
        have hz_adj : I.toInstance.adj h (hvDecodeVert I z.1).1 :=
          hcons h (hvDecodeVert I x.1).1 (hvDecodeVert I y.1).1 (hvDecodeVert I z.1).1
            hx_adj hy_adj hz_act hxz' hzy'
        exact (hmem_inter h z.1 hz_lv).mpr ((HVSegFin.toInstance_adj I h _).mp hz_adj)

/-- **Theorem (`thm:hv-to-rtlp`, `main.tex:214-217`)**: There exists a quadratic-time reduction
from `SF-HV-SEG` to proper `𝒯`-Level Planarity whose output graph is the disjoint union of
level-monotone paths and has at most one nontrivial consecutivity constraint per level. -/
theorem thm_hv_to_rtlp (I : HVSegFin) :
    ((hvToTLP I).ret.IsYes ↔ I.IsYes) ∧
    (hvToTLP I).ret.toLevelGraph.IsDisjointLevelMonotonePaths ∧
    (∀ h : Fin (hvToTLP I).ret.numLevels,
      ∃ S : Finset (Fin (hvToTLP I).ret.numVerts),
        ∀ A ∈ (hvToTLP I).ret.toInstance.constraints h,
          A.card ≤ 1 ∨ A = (hvToTLP I).ret.toLevelGraph.levelSet h ∨ A = S) ∧
    (hvToTLP I).ret.size ≤ 5 * (I.size + 1) ^ 2 ∧
    (hvToTLP I).time ≤ 4 * (I.size + 1) ^ 2 := by
  rw [hvToTLP_ret]
  exact ⟨hvToTLP_isYes_iff I, hvToTLP_isDisjointLevelMonotonePaths I,
    hvToTLP_at_most_one_constraint I, hvToTLP_size_le I, hvToTLP_time_le I⟩

end Papers.arxiv_2502_16621
