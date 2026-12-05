module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.RangeReporting

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical Slab Closest-Pair Query Subroutines (`arXiv:2502.17600`, Section 4)

This module provides the geometric packing bounds and composable Real-RAM box-query-and-scan
subroutines shared by the bottom-up slice closest-pair solver and the cross-part scan of
**Theorem `thm:main2`** (`main.tex:955-1053`):

- `card_le_packing_box_scaled`, `card_filter_box_le_packConst`: scaled box-packing corollary of
  **Lemma `obs:constant-points`** (`card_le_packing_box`) for boxes of width `≤ d · δ` and
  cross-widths `≤ 2 d · δ` over `δ`-separated subsets.
- `natLog_add_one_le_mul_rpow`: explicit elementary bound `Nat.log 2 n + 1 ≤ C_ε · n^(ε/2)`.
- `PtsAt`, `queryBox`: static point-array memory predicate and query box builder.
- `buildQueryBoxCode` / `exec_buildQueryBoxCode`: builds `queryBox` in `[boxBase, boxBase + 2*d)`.
- `scanReportedCode` / `exec_scanReportedCode`: scans reported point indices and updates the
  running closest pair `(uBest, vBest, bestSq)`.
- `queryBoxAndScanCode` / `exec_queryBoxAndScanCode`: composes box construction, orthogonal
  range reporting (`rangeReportCode`), and candidate scanning (`scanReportedCode`).
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Scaled packing bound and `log n ≤ C_ε n^(ε/2)` -/

/-- Packing constant for a `(d * δ) × (2 * d * δ) × ⋯ × (2 * d * δ)` box containing `δ`-separated
points in `ℝ^d`. -/
@[expose] noncomputable def packConst (d : ℕ) : ℕ :=
  d ^ d * (2 ^ (d - 1) * (1 + Nat.ceil (Real.sqrt d)) ^ d)

/-- Scaled corollary of **Lemma `obs:constant-points`** (`card_le_packing_box`):
a `(K * δ) × (2 * K * δ) × ⋯ × (2 * K * δ)` box (`K ≥ 1`) contains at most
`K^d * 2^(d - 1) * (1 + ⌈√d⌉)^d` points at mutual distance `≥ δ`. -/
theorem card_le_packing_box_scaled {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    {K : ℕ} (hK : 1 ≤ K) (origin : Point d) (X : Finset (Point d))
    (hBox : ∀ p ∈ X,
      origin ⟨0, hd⟩ ≤ p ⟨0, hd⟩ ∧ p ⟨0, hd⟩ ≤ origin ⟨0, hd⟩ + (K : ℝ) * δ ∧
      ∀ j : Fin d, j.val ≠ 0 →
        origin j ≤ p j ∧ p j ≤ origin j + 2 * (K : ℝ) * δ)
    (hSep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → δ ≤ dist p q) :
    X.card ≤ K ^ d * (2 ^ (d - 1) * (1 + Nat.ceil (Real.sqrt d)) ^ d) := by
  classical
  let width (j : Fin d) : ℝ := if j.val = 0 then δ else 2 * δ
  have hw_pos : ∀ j : Fin d, 0 < width j := fun j ↦ by
    dsimp [width]; split_ifs <;> linarith
  let cell (p : Point d) (j : Fin d) : Fin K :=
    ⟨min (K - 1) (Nat.floor ((p j - origin j) / width j)), by omega⟩
  let subOrigin (g : Fin d → Fin K) : Point d :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ origin j + (g j : ℝ) * width j
  let bucket (g : Fin d → Fin K) : Finset (Point d) := X.filter fun p ↦ cell p = g
  have hcov : X ⊆ (Finset.univ : Finset (Fin d → Fin K)).biUnion bucket := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨cell p, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hbuck_le : ∀ g : Fin d → Fin K,
      (bucket g).card ≤ 2 ^ (d - 1) * (1 + Nat.ceil (Real.sqrt d)) ^ d := by
    intro g
    refine card_le_packing_box hd hδ (subOrigin g) (bucket g) (fun p hp ↦ ?_)
      (fun p hp q hq hpq ↦ hSep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq)
    rcases Finset.mem_filter.mp hp with ⟨hpX, hcg⟩
    have hcoord : ∀ j : Fin d,
        subOrigin g j ≤ p j ∧ p j ≤ subOrigin g j + width j := by
      intro j
      have hgj : (g j).val = (cell p j).val := congrArg (fun f ↦ (f j).val) hcg.symm
      have hsub_eq : subOrigin g j = origin j + ((g j).val : ℝ) * width j := by
        simp [subOrigin]
      rw [hsub_eq]
      have hlo : origin j ≤ p j := by
        by_cases hj : j.val = 0
        · have hj0 : j = ⟨0, hd⟩ := Fin.ext hj; subst hj0; exact (hBox p hpX).1
        · exact ((hBox p hpX).2.2 j hj).1
      have hhi : p j ≤ origin j + (K : ℝ) * width j := by
        by_cases hj : j.val = 0
        · have hj0 : j = ⟨0, hd⟩ := Fin.ext hj; subst hj0
          simp only [width, ↓reduceIte]; exact (hBox p hpX).2.1
        · simp only [width, ite_eq_right hj]
          have := ((hBox p hpX).2.2 j hj).2; linarith
      have hratio_nn : 0 ≤ (p j - origin j) / width j :=
        div_nonneg (by linarith) (le_of_lt (hw_pos j))
      set fl := Nat.floor ((p j - origin j) / width j)
      have hg_eq : (g j).val = min (K - 1) fl := hgj
      constructor
      · have hle_fl : ((g j).val : ℝ) ≤ (fl : ℝ) := by
          exact_mod_cast (show (g j).val ≤ fl by rw [hg_eq]; exact min_le_right _ _)
        have hfl_le : (fl : ℝ) ≤ (p j - origin j) / width j := Nat.floor_le hratio_nn
        have hle' : ((g j).val : ℝ) ≤ (p j - origin j) / width j := le_trans hle_fl hfl_le
        rw [le_div_iff₀ (hw_pos j)] at hle'
        linarith
      · by_cases hlt : fl < K - 1
        · have hg_fl : (g j).val = fl := by rw [hg_eq]; omega
          have hfl_lt : (p j - origin j) / width j < (fl : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [div_lt_iff₀ (hw_pos j)] at hfl_lt
          rw [hg_fl]; linarith
        · have hg_top : (g j).val = K - 1 := by rw [hg_eq]; omega
          have hcast : ((g j).val : ℝ) + 1 = (K : ℝ) := by
            rw [hg_top, Nat.cast_sub hK, Nat.cast_one]; ring
          have hmul : ((g j).val : ℝ) * width j + width j = (K : ℝ) * width j := by
            calc ((g j).val : ℝ) * width j + width j = (((g j).val : ℝ) + 1) * width j := by ring
              _ = (K : ℝ) * width j := by rw [hcast]
          linarith
    have h0 := hcoord ⟨0, hd⟩
    simp only [width, ↓reduceIte] at h0
    refine ⟨h0.1, h0.2, fun j hj ↦ ?_⟩
    have hj' := hcoord j
    simp only [width, ite_eq_right hj] at hj'
    exact hj'
  calc X.card
      ≤ ((Finset.univ : Finset (Fin d → Fin K)).biUnion bucket).card := Finset.card_le_card hcov
    _ ≤ ∑ g : Fin d → Fin K, (bucket g).card := Finset.card_biUnion_le
    _ ≤ ∑ _g : Fin d → Fin K, 2 ^ (d - 1) * (1 + Nat.ceil (Real.sqrt d)) ^ d :=
        Finset.sum_le_sum fun g _ ↦ hbuck_le g
    _ = K ^ d * (2 ^ (d - 1) * (1 + Nat.ceil (Real.sqrt d)) ^ d) := by
        simp [Finset.card_univ, Fintype.card_fin]

/-- Any `δ`-separated slice `[L, R)` of a duplicate-free list `pts` intersects a box `B` whose
coordinate-0 width is `≤ d * δ` and whose other coordinate widths are `≤ 2 * d * δ` in at most
`packConst d` indices. -/
theorem card_filter_box_le_packConst {d : ℕ} (hd : 0 < d) {pts : List (Point d)}
    (hNd : pts.Nodup) {L R : ℕ} (hR : R ≤ pts.length)
    {δ : ℝ} (hδ : 0 < δ)
    (hSep : ∀ i j, L ≤ i → (hiR : i < R) → L ≤ j → (hjR : j < R) → i ≠ j →
      δ ≤ dist (pts[i]'(by omega)) (pts[j]'(by omega)))
    {B : Box d}
    (hW0 : (B ⟨0, hd⟩).2 - (B ⟨0, hd⟩).1 ≤ (d : ℝ) * δ)
    (hWj : ∀ j : Fin d, j.val ≠ 0 → (B j).2 - (B j).1 ≤ 2 * (d : ℝ) * δ)
    (idxSet : Finset ℕ)
    (hIdx : ∀ i ∈ idxSet, L ≤ i ∧ i < R ∧ ∃ hi : i < pts.length, memBox B (pts[i]'hi)) :
    idxSet.card ≤ packConst d := by
  classical
  let X : Finset (Point d) := idxSet.attach.image fun i ↦
    pts[i.val]'(by have := (hIdx i.val i.property).2.1; omega)
  have hcard_eq : idxSet.card = X.card := by
    have hinj : Function.Injective (fun i : {i // i ∈ idxSet} ↦
        pts[i.val]'(by have := (hIdx i.val i.property).2.1; omega)) := by
      intro i₁ i₂ heq
      have h1 : i₁.val < pts.length := by have := (hIdx i₁.val i₁.property).2.1; omega
      have h2 : i₂.val < pts.length := by have := (hIdx i₂.val i₂.property).2.1; omega
      have hfin := List.nodup_iff_injective_getElem.mp hNd (a₁ := ⟨i₁.val, h1⟩) (a₂ := ⟨i₂.val, h2⟩)
        heq
      exact Subtype.ext (Fin.mk.inj hfin)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  rw [hcard_eq]
  let origin : Point d := (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ (B j).1
  refine card_le_packing_box_scaled hd hδ (K := d) hd origin X ?_ ?_
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨i, hi⟩, _, rfl⟩
    rcases (hIdx i hi).2.2 with ⟨hlt, hmem⟩
    have h0 := hmem ⟨0, hd⟩
    have horg : ∀ j : Fin d, origin j = (B j).1 := fun _ ↦ rfl
    refine ⟨by rw [horg]; exact h0.1, by rw [horg]; linarith, fun j hj ↦ ?_⟩
    have hjm := hmem j
    have hw := hWj j hj
    exact ⟨by rw [horg]; exact hjm.1, by rw [horg]; linarith⟩
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨⟨i, hi⟩, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨⟨j, hj⟩, _, rfl⟩
    have hiI := hIdx i hi
    have hjI := hIdx j hj
    have hij : i ≠ j := fun h ↦ hpq (by subst h; rfl)
    exact hSep i j hiI.1 hiI.2.1 hjI.1 hjI.2.1 hij

/-- Elementary explicit bound: for any `ε > 0` and `n ≥ 1`,
`Nat.log 2 n + 1 ≤ (⌈1 / ((ε / 2) * log 2)⌉ + 2) * n^(ε / 2)`. -/
theorem natLog_add_one_le_mul_rpow {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤
      ((Nat.ceil (1 / ((ε / 2) * Real.log 2)) + 2 : ℕ) : ℝ) * (n : ℝ) ^ (ε / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < ε / 2 := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) :=
    Real.one_le_rpow (by exact_mod_cast hn) (le_of_lt hδ)
  have h2pow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_nat : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 n : ℕ) : ℝ)) h2pow
    simpa [Nat.cast_pow, Real.log_pow] using h1
  have hlog_rpow : (ε / 2) * Real.log n ≤ (n : ℝ) ^ (ε / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (ε / 2))
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hnat_le : (Nat.log 2 n : ℝ) ≤ (1 / ((ε / 2) * Real.log 2)) * (n : ℝ) ^ (ε / 2) := by
    have hmul : ((ε / 2) * Real.log 2) * (Nat.log 2 n : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
      calc ((ε / 2) * Real.log 2) * (Nat.log 2 n : ℝ)
          = (ε / 2) * ((Nat.log 2 n : ℝ) * Real.log 2) := by ring
        _ ≤ (ε / 2) * Real.log n := mul_le_mul_of_nonneg_left hlog_nat (le_of_lt hδ)
        _ ≤ (n : ℝ) ^ (ε / 2) := hlog_rpow
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hceil : 1 / ((ε / 2) * Real.log 2) ≤ (Nat.ceil (1 / ((ε / 2) * Real.log 2)) : ℝ) :=
    Nat.le_ceil _
  push_cast
  nlinarith

/-! ### Part 2: Point array memory layout and query box builder -/

/-- `PtsAt mem ptsBase pts` states that `pts[i]` is stored consecutively at
`[ptsBase + d * i .. ptsBase + d * i + d)`. -/
@[expose] def PtsAt {d : ℕ} (mem : ℕ → realRAM.Value) (ptsBase : ℕ) (pts : List (Point d)) : Prop :=
  ∀ (i : ℕ) (hi : i < pts.length) (c : Fin d),
    mem (ptsBase + d * i + c.val) = .inr ((pts[i]'hi) c)

theorem PtsAt.agree {d : ℕ} {mem₁ mem₂ : ℕ → realRAM.Value} {ptsBase : ℕ}
    {pts : List (Point d)} (h : PtsAt mem₁ ptsBase pts)
    (hag : ∀ a, ptsBase ≤ a → a < ptsBase + d * pts.length → mem₂ a = mem₁ a) :
    PtsAt mem₂ ptsBase pts := fun i hi c ↦ by
  have hc := c.isLt
  have hlt : ptsBase + d * i + c.val < ptsBase + d * pts.length := by
    have : d * (i + 1) ≤ d * pts.length := Nat.mul_le_mul_left d hi
    nlinarith
  exact (hag _ (by omega) hlt).trans (h i hi c)

/-- Query box with coordinate-0 interval `[xLo, xHi]` and coordinate-`c` (`c ≥ 1`) interval
`[p c - rad, p c + rad]`. -/
@[expose] def queryBox {d : ℕ} (p : Point d) (xLo xHi rad : ℝ) : Box d :=
  fun c ↦ if c.val = 0 then (xLo, xHi) else (p c - rad, p c + rad)

@[simp] theorem queryBox_zero {d : ℕ} (hd : 0 < d) (p : Point d) (xLo xHi rad : ℝ) :
    queryBox p xLo xHi rad ⟨0, hd⟩ = (xLo, xHi) := by
  simp [queryBox]

@[simp] theorem queryBox_of_ne_zero {d : ℕ} (p : Point d) (xLo xHi rad : ℝ) {c : Fin d}
    (hc : c.val ≠ 0) :
    queryBox p xLo xHi rad c = (p c - rad, p c + rad) := by
  simp [queryBox, hc]

/-- Structured Real-RAM subroutine storing `queryBox (pts[pIdx]) xLo xHi rad` into
`[boxBase, boxBase + 2 * d)` in `O(d)` steps (`12` registers). -/
@[expose] def buildQueryBoxCode {r : ℕ} (d : ℕ)
    (rPtsBase rBoxBase rPIdx rXLo rXHi rRad rIdx rLim rAddr rTmp rVal rOne : Fin r) : RCode r :=
  .seq (rStore rBoxBase rXLo)
  (.seq (rConstNat rOne 1)
  (.seq (rNatAdd rTmp rBoxBase rOne)
  (.seq (rStore rTmp rXHi)
  (.seq (rConstNat rLim d)
  (.seq (rNatMul rAddr rLim rPIdx)
  (.seq (rNatAdd rAddr rPtsBase rAddr)
  (.seq (rConstNat rIdx 1)
  (.loop (tNatLt rIdx rLim)
    (.seq (rNatAdd rTmp rAddr rIdx)
    (.seq (rLoad rVal rTmp)
    (.seq (rNatAdd rTmp rIdx rIdx)
    (.seq (rNatAdd rTmp rBoxBase rTmp)
    (.seq (rRealSub rVal rVal rRad)
    (.seq (rStore rTmp rVal)
    (.seq (rRealAdd rVal rVal rRad)
    (.seq (rRealAdd rVal rVal rRad)
    (.seq (rNatAdd rTmp rTmp rOne)
    (.seq (rStore rTmp rVal)
          (rNatAdd rIdx rIdx rOne)))))))))))))))))))

theorem exec_buildQueryBoxCode {r d : ℕ} (hd : 0 < d)
    {rPtsBase rBoxBase rPIdx rXLo rXHi rRad rIdx rLim rAddr rTmp rVal rOne : Fin r}
    (hDistinct : ([rPtsBase, rBoxBase, rPIdx, rXLo, rXHi, rRad,
      rIdx, rLim, rAddr, rTmp, rVal, rOne] : List (Fin r)).Nodup)
    {x : RData r} {ptsBase boxBase pIdx : ℕ} {pts : List (Point d)}
    {xLo xHi rad : ℝ} (hp : pIdx < pts.length)
    (hPtsReg : x.regs rPtsBase = .inl ptsBase)
    (hBoxReg : x.regs rBoxBase = .inl boxBase)
    (hPReg : x.regs rPIdx = .inl pIdx)
    (hLoReg : x.regs rXLo = .inr xLo)
    (hHiReg : x.regs rXHi = .inr xHi)
    (hRadReg : x.regs rRad = .inr rad)
    (hPtsAt : PtsAt x.mem ptsBase pts)
    (hDisj : ptsBase + d * pts.length ≤ boxBase) :
    ∃ y : RData r,
      RExecWithin r
        (buildQueryBoxCode d rPtsBase rBoxBase rPIdx rXLo rXHi rRad
          rIdx rLim rAddr rTmp rVal rOne)
        x y (14 * d + 12) ∧
      (∀ reg, reg ∉ ([rIdx, rLim, rAddr, rTmp, rVal, rOne] : List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      (∀ a, a < boxBase ∨ boxBase + 2 * d ≤ a → y.mem a = x.mem a) ∧
      BoxAt y.mem boxBase (queryBox (pts[pIdx]'hp) xLo xHi rad) := by
  have hPtsNot := nodup_not_mem_erase_idx hDistinct ⟨0, by simp⟩ rfl
  have hBoxNot := nodup_not_mem_erase_idx hDistinct ⟨1, by simp⟩ rfl
  have hPNot := nodup_not_mem_erase_idx hDistinct ⟨2, by simp⟩ rfl
  have hHiNot := nodup_not_mem_erase_idx hDistinct ⟨4, by simp⟩ rfl
  have hRadNot := nodup_not_mem_erase_idx hDistinct ⟨5, by simp⟩ rfl
  have hIdxNot := nodup_not_mem_erase_idx hDistinct ⟨6, by simp⟩ rfl
  have hLimNot := nodup_not_mem_erase_idx hDistinct ⟨7, by simp⟩ rfl
  have hAddrNot := nodup_not_mem_erase_idx hDistinct ⟨8, by simp⟩ rfl
  have hTmpNot := nodup_not_mem_erase_idx hDistinct ⟨9, by simp⟩ rfl
  have hValNot := nodup_not_mem_erase_idx hDistinct ⟨10, by simp⟩ rfl
  have hOneNot := nodup_not_mem_erase_idx hDistinct ⟨11, by simp⟩ rfl
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hPtsNot hBoxNot hPNot hHiNot hRadNot hIdxNot hLimNot hAddrNot
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hTmpNot hValNot hOneNot
  let S : List (Fin r) := [rIdx, rLim, rAddr, rTmp, rVal, rOne]
  let p := pts[pIdx]'hp
  let B := queryBox p xLo xHi rad
  let s1 := x.write boxBase (.inr xLo)
  let s2 := s1.set rOne (.inl 1)
  let s3 := s2.set rTmp (.inl (boxBase + 1))
  let s4 := s3.write (boxBase + 1) (.inr xHi)
  let s5 := s4.set rLim (.inl d)
  let s6 := s5.set rAddr (.inl (d * pIdx))
  let s7 := s6.set rAddr (.inl (ptsBase + d * pIdx))
  let s8 := s7.set rIdx (.inl 1)
  have e1 : RExecWithin r (rStore rBoxBase rXLo) x s1 1 := by
    simpa [s1, hLoReg] using exec_rStore (a := rBoxBase) (s := rXLo) hBoxReg
  have e2 := exec_rConstNat rOne 1 s1
  have e3 : RExecWithin r (rNatAdd rTmp rBoxBase rOne) s2 s3 1 :=
    exec_rNatAdd
      (by dsimp [s2, s1]
          rw [rdata_set_regs_of_not_mem (by simp) hBoxNot, rdata_write_regs, hBoxReg])
      (rdata_set_regs_self _ _ _)
  have e4 : RExecWithin r (rStore rTmp rXHi) s3 s4 1 := by
    have hhi : s3.regs rXHi = .inr xHi := by
      dsimp [s3, s2, s1]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_not_mem (by simp) hHiNot])
      exact hHiReg
    simpa [s4, hhi] using exec_rStore (a := rTmp) (s := rXHi) (x := s3) (rdata_set_regs_self _ _ _)
  have e5 := exec_rConstNat rLim d s4
  have e6 : RExecWithin r (rNatMul rAddr rLim rPIdx) s5 s6 1 :=
    exec_rNatMul (rdata_set_regs_self _ _ _)
      (by dsimp [s5, s4, s3, s2, s1]
          repeat (first
            | rw [hPReg] | rw [rdata_write_regs]
            | rw [rdata_set_regs_of_not_mem (by simp) hPNot]))
  have e7 : RExecWithin r (rNatAdd rAddr rPtsBase rAddr) s6 s7 1 :=
    exec_rNatAdd
      (by dsimp [s6, s5, s4, s3, s2, s1]
          repeat (first
            | rw [hPtsReg] | rw [rdata_write_regs]
            | rw [rdata_set_regs_of_not_mem (by simp) hPtsNot]))
      (rdata_set_regs_self _ _ _)
  have e8 := exec_rConstNat rIdx 1 s7
  let P (st : RData r) : Prop :=
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    (∀ a, a < boxBase ∨ boxBase + 2 * d ≤ a → st.mem a = x.mem a) ∧
    st.regs rLim = .inl d ∧
    st.regs rAddr = .inl (ptsBase + d * pIdx) ∧
    st.regs rOne = .inl 1 ∧
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧ st.regs rIdx = .inl k ∧
      ∀ c : Fin d, c.val < k →
        st.mem (boxBase + 2 * c.val) = .inr (B c).1 ∧
        st.mem (boxBase + 2 * c.val + 1) = .inr (B c).2
  let μ (st : RData r) : ℕ :=
    match st.regs rIdx with
    | .inl k => d - k
    | _ => 0
  have hPs8 : P s8 := by
    refine ⟨fun reg hreg ↦ by
        dsimp [s8, s7, s6, s5, s4, s3, s2, s1]
        repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_not_mem (by simp [S]) hreg]),
      fun a ha ↦ by
        dsimp [s8, s7, s6, s5, s4, s3, s2, s1]
        repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)]),
      by dsimp [s8, s7, s6]
         repeat (first
           | rw [rdata_set_regs_self]
           | rw [rdata_set_regs_of_not_mem (by simp) hLimNot]),
      by dsimp [s8]; rw [rdata_set_regs_of_not_mem (by simp) hAddrNot, rdata_set_regs_self],
      by dsimp [s8, s7, s6, s5, s4, s3]
         repeat (first
           | rw [rdata_set_regs_self]
           | rw [rdata_write_regs]
           | rw [rdata_set_regs_of_not_mem (by simp) hOneNot]),
      1, le_rfl, hd, rdata_set_regs_self _ _ _, fun c hc ↦ ?_⟩
    have hc0 : c.val = 0 := by omega
    simp only [B, queryBox, hc0, ↓reduceIte, mul_zero, add_zero]
    constructor
    · dsimp [s8, s7, s6, s5, s4, s3, s2, s1]
      repeat (first
        | rw [rdata_set_mem]
        | rw [rdata_write_mem_of_ne _ (by omega)]
        | rw [rdata_write_mem_self])
    · dsimp [s8, s7, s6, s5, s4]
      rw [rdata_write_mem_self]
  have hμs8 : μ s8 = d - 1 := by simp [μ, s8]
  have hbody : ∀ st, P st → (realRAMIS r).Holds (tNatLt rIdx rLim) st →
      ∃ st', RExecWithin r
        (.seq (rNatAdd rTmp rAddr rIdx)
        (.seq (rLoad rVal rTmp)
        (.seq (rNatAdd rTmp rIdx rIdx)
        (.seq (rNatAdd rTmp rBoxBase rTmp)
        (.seq (rRealSub rVal rVal rRad)
        (.seq (rStore rTmp rVal)
        (.seq (rRealAdd rVal rVal rRad)
        (.seq (rRealAdd rVal rVal rRad)
        (.seq (rNatAdd rTmp rTmp rOne)
        (.seq (rStore rTmp rVal)
              (rNatAdd rIdx rIdx rOne))))))))))) st st' 11 ∧
        P st' ∧ μ st' < μ st := by
    intro st ⟨hFr, hMemOut, hLim, hAddr, hOne, k, hk1, hkd, hIdx, hBoxK⟩ hHold
    have hklt : k < d := (holds_tNatLt hIdx hLim).mp hHold
    let ck : Fin d := ⟨k, hklt⟩
    have hBoxSt : st.regs rBoxBase = .inl boxBase :=
      (hFr rBoxBase (fun hm ↦ hBoxNot (by
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))).trans hBoxReg
    have hRadSt : st.regs rRad = .inr rad :=
      (hFr rRad (fun hm ↦ hRadNot (by
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))).trans hRadReg
    let b1 := st.set rTmp (.inl (ptsBase + d * pIdx + k))
    let b2 := b1.set rVal (.inr (p ck))
    let b3 := b2.set rTmp (.inl (k + k))
    let b4 := b3.set rTmp (.inl (boxBase + (k + k)))
    let b5 := b4.set rVal (.inr (p ck - rad))
    let b6 := b5.write (boxBase + (k + k)) (.inr (p ck - rad))
    let b7 := b6.set rVal (.inr (p ck - rad + rad))
    let b8 := b7.set rVal (.inr (p ck - rad + rad + rad))
    let b9 := b8.set rTmp (.inl (boxBase + (k + k) + 1))
    let b10 := b9.write (boxBase + (k + k) + 1) (.inr (p ck - rad + rad + rad))
    let b11 := b10.set rIdx (.inl (k + 1))
    have eb1 : RExecWithin r (rNatAdd rTmp rAddr rIdx) st b1 1 := exec_rNatAdd hAddr hIdx
    have eb2 : RExecWithin r (rLoad rVal rTmp) b1 b2 1 := by
      have hlt_pt : ptsBase + d * pIdx + k < boxBase := by
        have : d * (pIdx + 1) ≤ d * pts.length := Nat.mul_le_mul_left d hp
        nlinarith
      have hm : b1.mem (ptsBase + d * pIdx + k) = .inr (p ck) :=
        (hMemOut _ (Or.inl hlt_pt)).trans (hPtsAt pIdx hp ck)
      simpa [b2, hm] using
        exec_rLoad (d := rVal) (a := rTmp) (x := b1) (rdata_set_regs_self _ _ _)
    have hb2Idx : b2.regs rIdx = .inl k := by
      dsimp [b2, b1]; repeat (first | rw [hIdx] | rw [rdata_set_regs_of_not_mem (by simp) hIdxNot])
    have eb3 : RExecWithin r (rNatAdd rTmp rIdx rIdx) b2 b3 1 := exec_rNatAdd hb2Idx hb2Idx
    have eb4 : RExecWithin r (rNatAdd rTmp rBoxBase rTmp) b3 b4 1 :=
      exec_rNatAdd
        (by dsimp [b3, b2, b1]
            repeat (first | rw [hBoxSt] | rw [rdata_set_regs_of_not_mem (by simp) hBoxNot]))
        (rdata_set_regs_self _ _ _)
    have hb4Rad : b4.regs rRad = .inr rad := by
      dsimp [b4, b3, b2, b1]
      repeat (first | rw [hRadSt] | rw [rdata_set_regs_of_not_mem (by simp) hRadNot])
    have eb5 : RExecWithin r (rRealSub rVal rVal rRad) b4 b5 1 :=
      exec_rRealSub
        (by dsimp [b4, b3]
            repeat (first
              | rw [rdata_set_regs_self]
              | rw [rdata_set_regs_of_not_mem (by simp) hValNot]))
        hb4Rad
    have hb5Tmp : b5.regs rTmp = .inl (boxBase + (k + k)) := by
      dsimp [b5]; rw [rdata_set_regs_of_not_mem (by simp) hTmpNot, rdata_set_regs_self]
    have eb6 : RExecWithin r (rStore rTmp rVal) b5 b6 1 := by
      have hv5 : b5.regs rVal = .inr (p ck - rad) := rdata_set_regs_self _ _ _
      simpa [b6, hv5] using exec_rStore (a := rTmp) (s := rVal) (x := b5) hb5Tmp
    have hb6Rad : b6.regs rRad = .inr rad := by
      dsimp [b6, b5]; rw [rdata_set_regs_of_not_mem (by simp) hRadNot, hb4Rad]
    have eb7 : RExecWithin r (rRealAdd rVal rVal rRad) b6 b7 1 :=
      exec_rRealAdd (by dsimp [b6]; exact rdata_set_regs_self _ _ _) hb6Rad
    have eb8 : RExecWithin r (rRealAdd rVal rVal rRad) b7 b8 1 :=
      exec_rRealAdd (rdata_set_regs_self _ _ _)
        (by dsimp [b7]; rw [rdata_set_regs_of_not_mem (by simp) hRadNot, hb6Rad])
    have eb9 : RExecWithin r (rNatAdd rTmp rTmp rOne) b8 b9 1 :=
      exec_rNatAdd
        (by dsimp [b8, b7, b6]
            repeat (first
              | rw [hb5Tmp] | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hTmpNot]))
        (by dsimp [b8, b7, b6, b5, b4, b3, b2, b1]
            repeat (first
              | rw [hOne] | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hOneNot]))
    have eb10 : RExecWithin r (rStore rTmp rVal) b9 b10 1 := by
      have hv : b9.regs rVal = .inr (p ck - rad + rad + rad) := by
        dsimp [b9]; rw [rdata_set_regs_of_not_mem (by simp) hValNot, rdata_set_regs_self]
      simpa [b10, hv] using
        exec_rStore (a := rTmp) (s := rVal) (x := b9) (rdata_set_regs_self _ _ _)
    have eb11 : RExecWithin r (rNatAdd rIdx rIdx rOne) b10 b11 1 :=
      exec_rNatAdd
        (by dsimp [b10, b9, b8, b7, b6, b5, b4, b3]
            repeat (first
              | rw [hb2Idx] | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hIdxNot]))
        (by dsimp [b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
            repeat (first
              | rw [hOne] | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hOneNot]))
    have hb11MemOut : ∀ a, a < boxBase ∨ boxBase + 2 * d ≤ a → b11.mem a = x.mem a := by
      intro a ha
      dsimp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
      repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
      exact hMemOut a ha
    refine ⟨b11,
      (eb1.seq (eb2.seq (eb3.seq (eb4.seq (eb5.seq (eb6.seq (eb7.seq (eb8.seq (eb9.seq
        (eb10.seq eb11)))))))))).mono (by omega),
      ⟨fun reg hreg ↦ by
          dsimp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
          repeat (first
            | rw [hFr reg hreg] | rw [rdata_write_regs]
            | rw [rdata_set_regs_of_not_mem (by simp [S]) hreg]),
        hb11MemOut,
        by dsimp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
           repeat (first
             | rw [hLim] | rw [rdata_write_regs]
             | rw [rdata_set_regs_of_not_mem (by simp) hLimNot]),
        by dsimp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
           repeat (first
             | rw [hAddr] | rw [rdata_write_regs]
             | rw [rdata_set_regs_of_not_mem (by simp) hAddrNot]),
        by dsimp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
           repeat (first
             | rw [hOne] | rw [rdata_write_regs]
             | rw [rdata_set_regs_of_not_mem (by simp) hOneNot]),
        k + 1, by omega, hklt, rdata_set_regs_self _ _ _, fun c hc ↦ ?_⟩,
      by simp only [μ, hIdx, b11, rdata_set_regs_self]; omega⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | heq
    · have hprev := hBoxK c hlt
      constructor
      · dsimp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
        repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
        exact hprev.1
      · dsimp [b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
        repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
        exact hprev.2
    · have hc_eq : c = ck := Fin.ext heq
      subst hc_eq
      have hk0 : ck.val ≠ 0 := by simp [ck]; omega
      have h2k : 2 * ck.val = k + k := by simp [ck]; omega
      simp only [B, queryBox, ite_eq_right hk0, h2k]
      constructor
      · dsimp [b11, b10, b9, b8, b7, b6]
        repeat (first
          | rw [rdata_set_mem]
          | rw [rdata_write_mem_of_ne _ (by omega)]
          | rw [rdata_write_mem_self])
      · dsimp [b11, b10]
        rw [rdata_write_mem_self]
        congr 1; ring
  obtain ⟨y, hloop, ⟨hFrY, hMemY, hLimY, _, _, k, _, hkd, hIdxY, hBoxY⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS r) P μ hbody hPs8
  have hnotlt : ¬ k < d := fun h ↦ hExit ((holds_tNatLt hIdxY hLimY).mpr h)
  have hkeq : k = d := by omega
  subst k
  refine ⟨y, ?_, hFrY, hMemY, fun c ↦ hBoxY c c.isLt⟩
  have hcomb : RExecWithin r
      (buildQueryBoxCode d rPtsBase rBoxBase rPIdx rXLo rXHi rRad rIdx rLim rAddr rTmp rVal rOne)
      x y (8 + (μ s8 * (11 + 2) + 2)) :=
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq hloop)))))))).mono (by omega)
  rw [hμs8] at hcomb
  exact hcomb.mono (by omega)

/-! ### Part 3: Candidate-list scanner `scanReportedCode` -/

/-- Structured Real-RAM subroutine scanning reported point indices `mem[outBase..outBase+outLen)`,
skipping `pIdx`, computing `dist (pts[pIdx]) (pts[qIdx]) ^ 2` via `sqDistCode`, and updating
`(rUBest, rVBest, rBestSq)` whenever a strictly closer pair is found (`18` registers). -/
@[expose] def scanReportedCode {r : ℕ} (d : ℕ)
    (rPtsBase rOutBase rOutLen rPIdx rUBest rVBest rBestSq
      rK rQIdx rPAddr rQAddr rDistSq rS1 rS2 rS3 rS4 rS5 rS6 : Fin r) : RCode r :=
  .seq (rConstNat rS1 d)
  (.seq (rNatMul rPAddr rS1 rPIdx)
  (.seq (rNatAdd rPAddr rPtsBase rPAddr)
  (.seq (rConstNat rK 0)
  (.loop (tNatLt rK rOutLen)
    (.seq (rNatAdd rQAddr rOutBase rK)
    (.seq (rLoad rQIdx rQAddr)
    (.seq (.branch (tNatEq rQIdx rPIdx) .skip
            (.seq (rConstNat rS1 d)
            (.seq (rNatMul rQAddr rS1 rQIdx)
            (.seq (rNatAdd rQAddr rPtsBase rQAddr)
            (.seq (sqDistCode d rPAddr rQAddr rDistSq rS1 rS2 rS3 rS4 rS5 rS6)
              (.branch (tRealLt rDistSq rBestSq)
                (.seq (rCopy rBestSq rDistSq)
                (.seq (rCopy rUBest rPIdx)
                      (rCopy rVBest rQIdx)))
                .skip))))))
    (.seq (rConstNat rS1 1)
          (rNatAdd rK rK rS1)))))))))

theorem exec_scanReportedCode {r d : ℕ}
    {rPtsBase rOutBase rOutLen rPIdx rUBest rVBest rBestSq
      rK rQIdx rPAddr rQAddr rDistSq rS1 rS2 rS3 rS4 rS5 rS6 : Fin r}
    (hDistinct : ([rPtsBase, rOutBase, rOutLen, rPIdx, rUBest, rVBest, rBestSq,
      rK, rQIdx, rPAddr, rQAddr, rDistSq, rS1, rS2, rS3, rS4, rS5, rS6] : List (Fin r)).Nodup)
    {x : RData r} {ptsBase outBase pIdx u₀ v₀ : ℕ} {bestSq₀ : ℝ}
    {pts : List (Point d)} {reported : List ℕ}
    (hp : pIdx < pts.length)
    (hRepLt : ∀ q ∈ reported, q < pts.length)
    (hPtsReg : x.regs rPtsBase = .inl ptsBase)
    (hOutReg : x.regs rOutBase = .inl outBase)
    (hLenReg : x.regs rOutLen = .inl reported.length)
    (hPReg : x.regs rPIdx = .inl pIdx)
    (hUReg : x.regs rUBest = .inl u₀)
    (hVReg : x.regs rVBest = .inl v₀)
    (hBSqReg : x.regs rBestSq = .inr bestSq₀)
    (hPtsAt : PtsAt x.mem ptsBase pts)
    (hOutAt : ∀ i (hi : i < reported.length), x.mem (outBase + i) = .inl (reported[i]'hi)) :
    ∃ (y : RData r) (u₁ v₁ : ℕ) (bestSq₁ : ℝ),
      RExecWithin r
        (scanReportedCode d rPtsBase rOutBase rOutLen rPIdx rUBest rVBest rBestSq
          rK rQIdx rPAddr rQAddr rDistSq rS1 rS2 rS3 rS4 rS5 rS6)
        x y ((10 * d + 24) * reported.length + 8) ∧
      y.mem = x.mem ∧
      (∀ reg, reg ∉ ([rUBest, rVBest, rBestSq, rK, rQIdx, rPAddr, rQAddr, rDistSq,
          rS1, rS2, rS3, rS4, rS5, rS6] : List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      y.regs rUBest = .inl u₁ ∧
      y.regs rVBest = .inl v₁ ∧
      y.regs rBestSq = .inr bestSq₁ ∧
      bestSq₁ ≤ bestSq₀ ∧
      ((u₁ = u₀ ∧ v₁ = v₀ ∧ bestSq₁ = bestSq₀) ∨
        ∃ hq : v₁ < pts.length,
          v₁ ∈ reported ∧ v₁ ≠ pIdx ∧ u₁ = pIdx ∧
          bestSq₁ = dist (pts[pIdx]'hp) (pts[v₁]'hq) ^ 2) ∧
      (∀ q ∈ reported, ∀ hq : q < pts.length, q ≠ pIdx →
        bestSq₁ ≤ dist (pts[pIdx]'hp) (pts[q]'hq) ^ 2) := by
  have hSqSub : ([rPAddr, rQAddr, rDistSq, rS1, rS2, rS3, rS4, rS5, rS6] : List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 18) (by simp)
      ([9, 10, 11, 12, 13, 14, 15, 16, 17] : List (Fin 18)) (by decide)
  have hPtsNot := nodup_not_mem_erase_idx hDistinct ⟨0, by simp⟩ rfl
  have hOutNot := nodup_not_mem_erase_idx hDistinct ⟨1, by simp⟩ rfl
  have hLenNot := nodup_not_mem_erase_idx hDistinct ⟨2, by simp⟩ rfl
  have hPNot := nodup_not_mem_erase_idx hDistinct ⟨3, by simp⟩ rfl
  have hUNot := nodup_not_mem_erase_idx hDistinct ⟨4, by simp⟩ rfl
  have hVNot := nodup_not_mem_erase_idx hDistinct ⟨5, by simp⟩ rfl
  have hBSqNot := nodup_not_mem_erase_idx hDistinct ⟨6, by simp⟩ rfl
  have hKNot := nodup_not_mem_erase_idx hDistinct ⟨7, by simp⟩ rfl
  have hQNot := nodup_not_mem_erase_idx hDistinct ⟨8, by simp⟩ rfl
  have hPAddrNot := nodup_not_mem_erase_idx hDistinct ⟨9, by simp⟩ rfl
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hPtsNot hOutNot hLenNot hPNot hUNot hVNot hBSqNot hKNot hQNot
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hPAddrNot
  let S : List (Fin r) :=
    [rUBest, rVBest, rBestSq, rK, rQIdx, rPAddr, rQAddr, rDistSq, rS1, rS2, rS3, rS4, rS5, rS6]
  let SqS : List (Fin r) := [rDistSq, rS1, rS2, rS3, rS4, rS5, rS6]
  have hNotSq : ∀ {reg : Fin r}, reg ∉ S → reg ∉ SqS := fun hnot hm ↦ hnot (by
    simp only [S, SqS, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  let s1 := x.set rS1 (.inl d)
  let s2 := s1.set rPAddr (.inl (d * pIdx))
  let s3 := s2.set rPAddr (.inl (ptsBase + d * pIdx))
  let s4 := s3.set rK (.inl 0)
  have e1 := exec_rConstNat rS1 d x
  have e2 : RExecWithin r (rNatMul rPAddr rS1 rPIdx) s1 s2 1 :=
    exec_rNatMul (rdata_set_regs_self _ _ _)
      (by dsimp [s1]; rw [rdata_set_regs_of_not_mem (by simp) hPNot, hPReg])
  have e3 : RExecWithin r (rNatAdd rPAddr rPtsBase rPAddr) s2 s3 1 :=
    exec_rNatAdd
      (by dsimp [s2, s1]
          repeat (first | rw [hPtsReg] | rw [rdata_set_regs_of_not_mem (by simp) hPtsNot]))
      (rdata_set_regs_self _ _ _)
  have e4 := exec_rConstNat rK 0 s3
  let P (st : RData r) : Prop :=
    st.mem = x.mem ∧
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    st.regs rPAddr = .inl (ptsBase + d * pIdx) ∧
    ∃ (k u v : ℕ) (bsq : ℝ),
      k ≤ reported.length ∧
      st.regs rK = .inl k ∧
      st.regs rUBest = .inl u ∧
      st.regs rVBest = .inl v ∧
      st.regs rBestSq = .inr bsq ∧
      bsq ≤ bestSq₀ ∧
      ((u = u₀ ∧ v = v₀ ∧ bsq = bestSq₀) ∨
        ∃ hq : v < pts.length,
          v ∈ reported ∧ v ≠ pIdx ∧ u = pIdx ∧
          bsq = dist (pts[pIdx]'hp) (pts[v]'hq) ^ 2) ∧
      (∀ i (hi : i < reported.length), i < k → ∀ hq : reported[i]'hi < pts.length,
        reported[i]'hi ≠ pIdx →
        bsq ≤ dist (pts[pIdx]'hp) (pts[reported[i]'hi]'hq) ^ 2)
  let μ (st : RData r) : ℕ :=
    match st.regs rK with
    | .inl k => reported.length - k
    | _ => 0
  have hPs4 : P s4 := by
    refine ⟨rfl, fun reg hreg ↦ by
        dsimp [s4, s3, s2, s1]
        repeat (first | rw [rdata_set_regs_of_not_mem (by simp [S]) hreg]),
      by dsimp [s4]; rw [rdata_set_regs_of_not_mem (by simp) hPAddrNot, rdata_set_regs_self],
      0, u₀, v₀, bestSq₀, Nat.zero_le _, rdata_set_regs_self _ _ _,
      by dsimp [s4, s3, s2, s1]
         repeat (first | rw [hUReg] | rw [rdata_set_regs_of_not_mem (by simp) hUNot]),
      by dsimp [s4, s3, s2, s1]
         repeat (first | rw [hVReg] | rw [rdata_set_regs_of_not_mem (by simp) hVNot]),
      by dsimp [s4, s3, s2, s1]
         repeat (first | rw [hBSqReg] | rw [rdata_set_regs_of_not_mem (by simp) hBSqNot]),
      le_rfl, Or.inl ⟨rfl, rfl, rfl⟩, fun i _ hi ↦ by omega⟩
  have hμs4 : μ s4 = reported.length := by simp [μ, s4]
  have hPtsNotS : rPtsBase ∉ S := fun hm ↦ hPtsNot (by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp)
  have hOutNotS : rOutBase ∉ S := fun hm ↦ hOutNot (by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp)
  have hLenNotS : rOutLen ∉ S := fun hm ↦ hLenNot (by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp)
  have hPNotS : rPIdx ∉ S := fun hm ↦ hPNot (by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp)
  have hbody : ∀ st, P st → (realRAMIS r).Holds (tNatLt rK rOutLen) st →
      ∃ st', RExecWithin r
        (.seq (rNatAdd rQAddr rOutBase rK)
        (.seq (rLoad rQIdx rQAddr)
        (.seq (.branch (tNatEq rQIdx rPIdx) .skip
                (.seq (rConstNat rS1 d)
                (.seq (rNatMul rQAddr rS1 rQIdx)
                (.seq (rNatAdd rQAddr rPtsBase rQAddr)
                (.seq (sqDistCode d rPAddr rQAddr rDistSq rS1 rS2 rS3 rS4 rS5 rS6)
                  (.branch (tRealLt rDistSq rBestSq)
                    (.seq (rCopy rBestSq rDistSq)
                    (.seq (rCopy rUBest rPIdx)
                          (rCopy rVBest rQIdx)))
                    .skip))))))
        (.seq (rConstNat rS1 1)
              (rNatAdd rK rK rS1))))) st st' (10 * d + 22) ∧
        P st' ∧ μ st' < μ st := by
    intro st ⟨hMem, hFr, hPAddr, k, u, v, bsq, hkle, hK, hU, hV, hBSq, hble, hAtt, hPrev⟩ hHold
    have hklt : k < reported.length :=
      (holds_tNatLt hK ((hFr rOutLen hLenNotS).trans hLenReg)).mp hHold
    set qIdx := reported[k]'hklt
    have hqlt : qIdx < pts.length := hRepLt qIdx (List.getElem_mem hklt)
    let b1 := st.set rQAddr (.inl (outBase + k))
    let b2 := b1.set rQIdx (.inl qIdx)
    have eb1 : RExecWithin r (rNatAdd rQAddr rOutBase rK) st b1 1 :=
      exec_rNatAdd ((hFr rOutBase hOutNotS).trans hOutReg) hK
    have eb2 : RExecWithin r (rLoad rQIdx rQAddr) b1 b2 1 := by
      have hm : b1.mem (outBase + k) = .inl qIdx := by
        dsimp [b1]; rw [hMem]; exact hOutAt k hklt
      simpa [b2, hm] using
        exec_rLoad (d := rQIdx) (a := rQAddr) (x := b1) (rdata_set_regs_self _ _ _)
    have hb2Fr : ∀ reg, reg ∉ S → b2.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [b2, b1]
      repeat (first | rw [hFr reg hreg] | rw [rdata_set_regs_of_not_mem (by simp [S]) hreg])
    have hb2P : b2.regs rPIdx = .inl pIdx := (hb2Fr rPIdx hPNotS).trans hPReg
    have hb2Q : b2.regs rQIdx = .inl qIdx := rdata_set_regs_self _ _ _
    have hb2K : b2.regs rK = .inl k := by
      dsimp [b2, b1]; repeat (first | rw [hK] | rw [rdata_set_regs_of_not_mem (by simp) hKNot])
    have hb2PAddr : b2.regs rPAddr = .inl (ptsBase + d * pIdx) := by
      dsimp [b2, b1]
      repeat (first | rw [hPAddr] | rw [rdata_set_regs_of_not_mem (by simp) hPAddrNot])
    have hb2U : b2.regs rUBest = .inl u := by
      dsimp [b2, b1]; repeat (first | rw [hU] | rw [rdata_set_regs_of_not_mem (by simp) hUNot])
    have hb2V : b2.regs rVBest = .inl v := by
      dsimp [b2, b1]; repeat (first | rw [hV] | rw [rdata_set_regs_of_not_mem (by simp) hVNot])
    have hb2BSq : b2.regs rBestSq = .inr bsq := by
      dsimp [b2, b1]; repeat (first | rw [hBSq] | rw [rdata_set_regs_of_not_mem (by simp) hBSqNot])
    have hbranch : ∃ (bMid : RData r) (u' v' : ℕ) (bsq' : ℝ),
        RExecWithin r
          (.branch (tNatEq rQIdx rPIdx) .skip
            (.seq (rConstNat rS1 d)
            (.seq (rNatMul rQAddr rS1 rQIdx)
            (.seq (rNatAdd rQAddr rPtsBase rQAddr)
            (.seq (sqDistCode d rPAddr rQAddr rDistSq rS1 rS2 rS3 rS4 rS5 rS6)
              (.branch (tRealLt rDistSq rBestSq)
                (.seq (rCopy rBestSq rDistSq)
                (.seq (rCopy rUBest rPIdx)
                      (rCopy rVBest rQIdx)))
                .skip)))))) b2 bMid (10 * d + 17) ∧
        bMid.mem = x.mem ∧
        (∀ reg, reg ∉ S → bMid.regs reg = x.regs reg) ∧
        bMid.regs rPAddr = .inl (ptsBase + d * pIdx) ∧
        bMid.regs rK = .inl k ∧
        bMid.regs rUBest = .inl u' ∧
        bMid.regs rVBest = .inl v' ∧
        bMid.regs rBestSq = .inr bsq' ∧
        bsq' ≤ bsq ∧
        ((u' = u ∧ v' = v ∧ bsq' = bsq) ∨
          (qIdx ≠ pIdx ∧ u' = pIdx ∧ v' = qIdx ∧
            bsq' = dist (pts[pIdx]'hp) (pts[qIdx]'hqlt) ^ 2)) ∧
        (qIdx ≠ pIdx → bsq' ≤ dist (pts[pIdx]'hp) (pts[qIdx]'hqlt) ^ 2) := by
      by_cases hqp : qIdx = pIdx
      · have hEq : (realRAMIS r).Holds (tNatEq rQIdx rPIdx) b2 :=
          (holds_tNatEq hb2Q hb2P).mpr hqp
        exact ⟨b2, u, v, bsq,
          (Cslib.Program.ExecWithin.branch_pos hEq (.skip (T := 0))).mono (by omega),
          hMem, hb2Fr, hb2PAddr, hb2K, hb2U, hb2V, hb2BSq, le_rfl,
          Or.inl ⟨rfl, rfl, rfl⟩, fun hne ↦ absurd hqp hne⟩
      · have hNEq : ¬ (realRAMIS r).Holds (tNatEq rQIdx rPIdx) b2 := by
          rw [holds_tNatEq hb2Q hb2P]; exact hqp
        let c1 := b2.set rS1 (.inl d)
        let c2 := c1.set rQAddr (.inl (d * qIdx))
        let c3 := c2.set rQAddr (.inl (ptsBase + d * qIdx))
        have ec1 := exec_rConstNat rS1 d b2
        have ec2 : RExecWithin r (rNatMul rQAddr rS1 rQIdx) c1 c2 1 :=
          exec_rNatMul (rdata_set_regs_self _ _ _)
            (by dsimp [c1]; rw [rdata_set_regs_of_not_mem (by simp) hQNot, hb2Q])
        have ec3 : RExecWithin r (rNatAdd rQAddr rPtsBase rQAddr) c2 c3 1 :=
          exec_rNatAdd
            (by dsimp [c2, c1]
                repeat (first
                  | rw [hb2Fr rPtsBase hPtsNotS, hPtsReg]
                  | rw [rdata_set_regs_of_not_mem (by simp) hPtsNot]))
            (rdata_set_regs_self _ _ _)
        have hc3PAddr : c3.regs rPAddr = .inl (ptsBase + d * pIdx) := by
          dsimp [c3, c2, c1]
          repeat (first | rw [hb2PAddr] | rw [rdata_set_regs_of_not_mem (by simp) hPAddrNot])
        obtain ⟨c4, ec4, hc4Mem, hc4Fr, hc4Dist⟩ :=
          exec_sqDistCode d hSqSub hc3PAddr (rdata_set_regs_self _ _ _)
            (fun c ↦ by dsimp [c3, c2, c1, b2, b1]; rw [hMem]; exact hPtsAt pIdx hp c)
            (fun c ↦ by dsimp [c3, c2, c1, b2, b1]; rw [hMem]; exact hPtsAt qIdx hqlt c)
        have hc4FrS : ∀ reg, reg ∉ S → c4.regs reg = x.regs reg := fun reg hreg ↦ by
          rw [hc4Fr reg (hNotSq hreg)]
          dsimp [c3, c2, c1]
          repeat (first | rw [hb2Fr reg hreg] | rw [rdata_set_regs_of_not_mem (by simp [S]) hreg])
        have hNotSqMem : ∀ {reg : Fin r},
            reg ∈ ([rUBest, rVBest, rBestSq, rK, rQIdx, rPAddr] : List (Fin r)) → reg ∉ SqS := by
          intro reg hrm hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
          simp only [SqS, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hUNot (by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          · exact hVNot (by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          · exact hBSqNot (by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          · exact hKNot (by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          · exact hQNot (by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          · exact hPAddrNot (by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        have hc4PAddr : c4.regs rPAddr = .inl (ptsBase + d * pIdx) :=
          (hc4Fr rPAddr (hNotSqMem (by simp))).trans hc3PAddr
        have hc4K : c4.regs rK = .inl k := by
          rw [hc4Fr rK (hNotSqMem (by simp))]
          dsimp [c3, c2, c1]
          repeat (first | rw [hb2K] | rw [rdata_set_regs_of_not_mem (by simp) hKNot])
        have hc4U : c4.regs rUBest = .inl u := by
          rw [hc4Fr rUBest (hNotSqMem (by simp))]
          dsimp [c3, c2, c1]
          repeat (first | rw [hb2U] | rw [rdata_set_regs_of_not_mem (by simp) hUNot])
        have hc4V : c4.regs rVBest = .inl v := by
          rw [hc4Fr rVBest (hNotSqMem (by simp))]
          dsimp [c3, c2, c1]
          repeat (first | rw [hb2V] | rw [rdata_set_regs_of_not_mem (by simp) hVNot])
        have hc4BSq : c4.regs rBestSq = .inr bsq := by
          rw [hc4Fr rBestSq (hNotSqMem (by simp))]
          dsimp [c3, c2, c1]
          repeat (first | rw [hb2BSq] | rw [rdata_set_regs_of_not_mem (by simp) hBSqNot])
        have hc4Q : c4.regs rQIdx = .inl qIdx := by
          rw [hc4Fr rQIdx (hNotSqMem (by simp))]
          dsimp [c3, c2, c1]
          repeat (first | rw [hb2Q] | rw [rdata_set_regs_of_not_mem (by simp) hQNot])
        set dSq := dist (pts[pIdx]'hp) (pts[qIdx]'hqlt) ^ 2
        by_cases hlt : dSq < bsq
        · have hLtH : (realRAMIS r).Holds (tRealLt rDistSq rBestSq) c4 :=
            (holds_tRealLt hc4Dist hc4BSq).mpr hlt
          let c5 := c4.set rBestSq (.inr dSq)
          let c6 := c5.set rUBest (.inl pIdx)
          let c7 := c6.set rVBest (.inl qIdx)
          have ec5 : RExecWithin r (rCopy rBestSq rDistSq) c4 c5 1 := by
            simpa [c5, hc4Dist] using exec_rCopy rBestSq rDistSq c4
          have ec6 : RExecWithin r (rCopy rUBest rPIdx) c5 c6 1 := by
            have hp5 : c5.regs rPIdx = .inl pIdx := by
              dsimp [c5]; rw [rdata_set_regs_of_not_mem (by simp) hPNot, hc4FrS rPIdx hPNotS, hPReg]
            simpa [c6, hp5] using exec_rCopy rUBest rPIdx c5
          have ec7 : RExecWithin r (rCopy rVBest rQIdx) c6 c7 1 := by
            have hq6 : c6.regs rQIdx = .inl qIdx := by
              dsimp [c6, c5]
              repeat (first | rw [hc4Q] | rw [rdata_set_regs_of_not_mem (by simp) hQNot])
            simpa [c7, hq6] using exec_rCopy rVBest rQIdx c6
          refine ⟨c7, pIdx, qIdx, dSq,
            (Cslib.Program.ExecWithin.branch_neg hNEq
              (ec1.seq (ec2.seq (ec3.seq (ec4.seq
                (Cslib.Program.ExecWithin.branch_pos hLtH (ec5.seq (ec6.seq ec7)))))))).mono
              (by omega),
            by simpa [c7, c6, c5] using hc4Mem.trans hMem,
            fun reg hreg ↦ by
              dsimp [c7, c6, c5]
              repeat (first
                | rw [hc4FrS reg hreg] | rw [rdata_set_regs_of_not_mem (by simp [S]) hreg]),
            by dsimp [c7, c6, c5]
               repeat (first | rw [hc4PAddr] | rw [rdata_set_regs_of_not_mem (by simp) hPAddrNot]),
            by dsimp [c7, c6, c5]
               repeat (first | rw [hc4K] | rw [rdata_set_regs_of_not_mem (by simp) hKNot]),
            by dsimp [c7]; rw [rdata_set_regs_of_not_mem (by simp) hUNot, rdata_set_regs_self],
            rdata_set_regs_self _ _ _,
            by dsimp [c7, c6]
               repeat (first
                 | rw [rdata_set_regs_self]
                 | rw [rdata_set_regs_of_not_mem (by simp) hBSqNot]),
            le_of_lt hlt, Or.inr ⟨hqp, rfl, rfl, rfl⟩, fun _ ↦ le_rfl⟩
        · have hNLtH : ¬ (realRAMIS r).Holds (tRealLt rDistSq rBestSq) c4 := by
            rw [holds_tRealLt hc4Dist hc4BSq]; exact hlt
          refine ⟨c4, u, v, bsq,
            (Cslib.Program.ExecWithin.branch_neg hNEq
              (ec1.seq (ec2.seq (ec3.seq (ec4.seq
                (Cslib.Program.ExecWithin.branch_neg hNLtH (.skip (T := 0)))))))).mono (by omega),
            hc4Mem.trans hMem, hc4FrS, hc4PAddr, hc4K, hc4U, hc4V, hc4BSq, le_rfl,
            Or.inl ⟨rfl, rfl, rfl⟩, fun _ ↦ not_lt.mp hlt⟩
    rcases hbranch with ⟨bMid, u', v', bsq', eBr, hMidMem, hMidFr, hMidPAddr, hMidK, hMidU, hMidV,
      hMidBSq, hMidLe, hMidAtt, hMidQ⟩
    let d1 := bMid.set rS1 (.inl 1)
    let d2 := d1.set rK (.inl (k + 1))
    have ed1 := exec_rConstNat rS1 1 bMid
    have ed2 : RExecWithin r (rNatAdd rK rK rS1) d1 d2 1 :=
      exec_rNatAdd (by dsimp [d1]; rw [rdata_set_regs_of_not_mem (by simp) hKNot, hMidK])
        (rdata_set_regs_self _ _ _)
    refine ⟨d2, (eb1.seq (eb2.seq (eBr.seq (ed1.seq ed2)))).mono (by omega),
      ⟨hMidMem,
        fun reg hreg ↦ by
          dsimp [d2, d1]
          repeat (first | rw [hMidFr reg hreg] | rw [rdata_set_regs_of_not_mem (by simp [S]) hreg]),
        by dsimp [d2, d1]
           repeat (first | rw [hMidPAddr] | rw [rdata_set_regs_of_not_mem (by simp) hPAddrNot]),
        k + 1, u', v', bsq', hklt, rdata_set_regs_self _ _ _,
        by dsimp [d2, d1]
           repeat (first | rw [hMidU] | rw [rdata_set_regs_of_not_mem (by simp) hUNot]),
        by dsimp [d2, d1]
           repeat (first | rw [hMidV] | rw [rdata_set_regs_of_not_mem (by simp) hVNot]),
        by dsimp [d2, d1]
           repeat (first | rw [hMidBSq] | rw [rdata_set_regs_of_not_mem (by simp) hBSqNot]),
        le_trans hMidLe hble, ?_, ?_⟩,
      by simp only [μ, hK, d2, rdata_set_regs_self]; omega⟩
    · rcases hMidAtt with ⟨rfl, rfl, rfl⟩ | ⟨hqp, rfl, rfl, rfl⟩
      · exact hAtt
      · exact Or.inr ⟨hqlt, List.getElem_mem hklt, hqp, rfl, rfl⟩
    · intro i hi hlt hqi hne
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | rfl
      · exact le_trans hMidLe (hPrev i hi hlt' hqi hne)
      · exact hMidQ hne
  obtain ⟨y, hloop, ⟨hMemY, hFrY, _, k, u₁, v₁, bsq₁, hkle, hKY, hUY, hVY, hBSqY, hbleY,
    hAttY, hPrevY⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS r) P μ hbody hPs4
  have hnotlt : ¬ k < reported.length := fun h ↦
    hExit ((holds_tNatLt hKY ((hFrY rOutLen hLenNotS).trans hLenReg)).mpr h)
  have hkeq : k = reported.length := by omega
  subst k
  refine ⟨y, u₁, v₁, bsq₁, ?_, hMemY, hFrY, hUY, hVY, hBSqY, hbleY, hAttY, fun q hq hqlt hne ↦ ?_⟩
  · have hcomb : RExecWithin r
        (scanReportedCode d rPtsBase rOutBase rOutLen rPIdx rUBest rVBest rBestSq
          rK rQIdx rPAddr rQAddr rDistSq rS1 rS2 rS3 rS4 rS5 rS6)
        x y (4 + (μ s4 * ((10 * d + 22) + 2) + 2)) :=
      (e1.seq (e2.seq (e3.seq (e4.seq hloop)))).mono (by omega)
    rw [hμs4] at hcomb
    exact hcomb.mono (by nlinarith)
  · rcases List.getElem_of_mem hq with ⟨i, hi, rfl⟩
    exact hPrevY i hi hi hqlt hne

/-! ### Part 4: Composed box-query-and-scan subroutine `queryBoxAndScanCode` -/

/-- Composed Real-RAM subroutine: builds `queryBox (pts[pIdx]) xLo xHi rad` at `boxBase`, queries
`rangeReportCode` on it, and scans the reported point indices with `scanReportedCode` to update
`(rUBest, rVBest, rBestSq)` (`27` registers). -/
@[expose] def queryBoxAndScanCode {r : ℕ} (d : ℕ)
    (rPtsBase rRRBase rBoxBase rOutBase rStackBase rPIdx rXLo rXHi rRad
      rUBest rVBest rBestSq rOutLen
      rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13 : Fin r) : RCode r :=
  .seq (buildQueryBoxCode d rPtsBase rBoxBase rPIdx rXLo rXHi rRad rS0 rS1 rS2 rS3 rS4 rS5)
  (.seq (rangeReportCode rRRBase rBoxBase rOutBase rStackBase rOutLen
      rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
    (scanReportedCode d rPtsBase rOutBase rOutLen rPIdx rUBest rVBest rBestSq
      rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10))

theorem exec_queryBoxAndScanCode {r d : ℕ} (hd : 0 < d)
    {rPtsBase rRRBase rBoxBase rOutBase rStackBase rPIdx rXLo rXHi rRad
      rUBest rVBest rBestSq rOutLen
      rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13 : Fin r}
    (hDistinct : ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rPIdx, rXLo, rXHi, rRad,
      rUBest, rVBest, rBestSq, rOutLen,
      rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
        List (Fin r)).Nodup)
    {x : RData r} {ptsBase rrBase rrEnd boxBase outBase stackBase pIdx u₀ v₀ : ℕ}
    {xLo xHi rad bestSq₀ ε : ℝ} {pts : List (Point d)}
    (hp : pIdx < pts.length)
    (hPtsReg : x.regs rPtsBase = .inl ptsBase)
    (hRRReg : x.regs rRRBase = .inl rrBase)
    (hBoxReg : x.regs rBoxBase = .inl boxBase)
    (hOutReg : x.regs rOutBase = .inl outBase)
    (hStkReg : x.regs rStackBase = .inl stackBase)
    (hPReg : x.regs rPIdx = .inl pIdx)
    (hLoReg : x.regs rXLo = .inr xLo)
    (hHiReg : x.regs rXHi = .inr xHi)
    (hRadReg : x.regs rRad = .inr rad)
    (hUReg : x.regs rUBest = .inl u₀)
    (hVReg : x.regs rVBest = .inl v₀)
    (hBSqReg : x.regs rBestSq = .inr bestSq₀)
    (hPtsAt : PtsAt x.mem ptsBase pts)
    (hRRAt : RRLayoutAt x.mem rrBase rrEnd pts ε)
    (hDisj1 : ptsBase + d * pts.length ≤ boxBase)
    (hDisj2 : rrEnd ≤ boxBase)
    (hDisj3 : boxBase + 2 * d ≤ outBase)
    (hDisj4 : outBase + pts.length + 1 ≤ stackBase) :
    ∃ (y : RData r) (reported : List ℕ) (u₁ v₁ : ℕ) (bestSq₁ : ℝ),
      RExecWithin r
        (queryBoxAndScanCode d rPtsBase rRRBase rBoxBase rOutBase rStackBase rPIdx rXLo rXHi rRad
          rUBest rVBest rBestSq rOutLen
          rS0 rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8 rS9 rS10 rS11 rS12 rS13)
        x y
        (280 * (2 + 2 * rrBranch pts.length (rrHeight d ε) * rrHeight d ε) ^ d +
          (10 * d + 94) * reported.length + 14 * d + 50) ∧
      (∀ reg, reg ∉ ([rUBest, rVBest, rBestSq, rOutLen,
          rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
            List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      (∀ a, a < boxBase → y.mem a = x.mem a) ∧
      y.regs rUBest = .inl u₁ ∧
      y.regs rVBest = .inl v₁ ∧
      y.regs rBestSq = .inr bestSq₁ ∧
      bestSq₁ ≤ bestSq₀ ∧
      reported.Nodup ∧
      (∀ q, q ∈ reported ↔
        ∃ hq : q < pts.length, memBox (queryBox (pts[pIdx]'hp) xLo xHi rad) (pts[q]'hq)) ∧
      ((u₁ = u₀ ∧ v₁ = v₀ ∧ bestSq₁ = bestSq₀) ∨
        ∃ hq : v₁ < pts.length,
          v₁ ∈ reported ∧ v₁ ≠ pIdx ∧ u₁ = pIdx ∧
          bestSq₁ = dist (pts[pIdx]'hp) (pts[v₁]'hq) ^ 2) ∧
      (∀ q (hq : q < pts.length),
        memBox (queryBox (pts[pIdx]'hp) xLo xHi rad) (pts[q]'hq) → q ≠ pIdx →
        bestSq₁ ≤ dist (pts[pIdx]'hp) (pts[q]'hq) ^ 2) := by
  have hBuildSub : ([rPtsBase, rBoxBase, rPIdx, rXLo, rXHi, rRad,
      rS0, rS1, rS2, rS3, rS4, rS5] : List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 27) (by simp)
      ([0, 2, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18] : List (Fin 27)) (by decide)
  have hRRSub : ([rRRBase, rBoxBase, rOutBase, rStackBase, rOutLen,
      rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
        List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 27) (by simp)
      ([1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] : List (Fin 27))
      (by decide)
  have hScanSub : ([rPtsBase, rOutBase, rOutLen, rPIdx, rUBest, rVBest, rBestSq,
      rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10] : List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 27) (by simp)
      ([0, 3, 12, 5, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 27))
      (by decide)
  let S : List (Fin r) := [rUBest, rVBest, rBestSq, rOutLen,
    rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13]
  have hNotBuild : ∀ {reg : Fin r}, reg ∉ S →
      reg ∉ ([rS0, rS1, rS2, rS3, rS4, rS5] : List (Fin r)) := fun hnot hm ↦ hnot (by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hNotRR : ∀ {reg : Fin r}, reg ∉ S →
      reg ∉ ([rOutLen, rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
        List (Fin r)) := fun hnot hm ↦ hnot (by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp)
  have hNotScan : ∀ {reg : Fin r}, reg ∉ S →
      reg ∉ ([rUBest, rVBest, rBestSq, rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10] :
        List (Fin r)) := fun hnot hm ↦ hnot (by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp)
  have hNotIn : ∀ (i : Fin 12),
      ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rPIdx, rXLo, rXHi, rRad,
        rUBest, rVBest, rBestSq] : List (Fin r))[i.val]'(by simp) ∉
        ([rOutLen, rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
          List (Fin r)) := by
    intro i hm
    have hhi : i.val < 27 := by omega
    have hnot := nodup_not_mem_erase_idx hDistinct ⟨i.val, by simp; omega⟩ rfl
    have heq : ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rPIdx, rXLo, rXHi, rRad,
        rUBest, rVBest, rBestSq, rOutLen, rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9,
        rS10, rS11, rS12, rS13] : List (Fin r))[i.val]'(by simp; omega) =
        ([rPtsBase, rRRBase, rBoxBase, rOutBase, rStackBase, rPIdx, rXLo, rXHi, rRad,
          rUBest, rVBest, rBestSq] : List (Fin r))[i.val]'(by simp) := by
      fin_cases i <;> rfl
    rw [heq] at hnot
    apply hnot
    fin_cases i <;>
      · simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.mem_cons,
          List.not_mem_nil, or_false] at hm ⊢
        rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  have hSub6 : ∀ {reg : Fin r},
      reg ∉ ([rOutLen, rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13] :
        List (Fin r)) →
      reg ∉ ([rS0, rS1, rS2, rS3, rS4, rS5] : List (Fin r)) := fun hnot hm ↦ hnot (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  obtain ⟨y1, ey1, hy1Fr, hy1Mem, hy1Box⟩ :=
    exec_buildQueryBoxCode hd hBuildSub hp hPtsReg hBoxReg hPReg hLoReg hHiReg hRadReg hPtsAt hDisj1
  have hRR1 : RRLayoutAt y1.mem rrBase rrEnd pts ε := by
    rcases hRRAt with ⟨h3, ⟨hnil, h0⟩ |
      ⟨hne, rootIdx, nb, ab, fl, rT, h1, h2, h2', hnl, hal, hfl, hm, hwf, hperm⟩⟩
    · exact ⟨h3, Or.inl ⟨hnil, (hy1Mem rrBase (Or.inl (by omega))).trans h0⟩⟩
    · refine ⟨h3, Or.inr ⟨hne, rootIdx, nb, ab, fl, rT,
        (hy1Mem rrBase (Or.inl (by omega))).trans h1,
        (hy1Mem (rrBase + 1) (Or.inl (by omega))).trans h2,
        (hy1Mem (rrBase + 2) (Or.inl (by omega))).trans h2',
        hnl, hal, hfl.agree hnl hal (fun a ha ↦ hy1Mem a (Or.inl (by omega))), hm, hwf, hperm⟩⟩
  obtain ⟨y2, reported, ey2, hy2Fr, hy2Mem, hy2OL, hy2Out, hrepNd, hrepMem⟩ :=
    exec_rangeReportCode hRRSub
      ((hy1Fr rRRBase (hSub6 (hNotIn ⟨1, by omega⟩))).trans hRRReg)
      ((hy1Fr rBoxBase (hSub6 (hNotIn ⟨2, by omega⟩))).trans hBoxReg)
      ((hy1Fr rOutBase (hSub6 (hNotIn ⟨3, by omega⟩))).trans hOutReg)
      ((hy1Fr rStackBase (hSub6 (hNotIn ⟨4, by omega⟩))).trans hStkReg)
      hRR1 hy1Box (by omega) hDisj3 hDisj4
  have hPts2 : PtsAt y2.mem ptsBase pts :=
    hPtsAt.agree fun a _ ha ↦
      (hy2Mem a (Or.inl (by omega))).trans (hy1Mem a (Or.inl (by omega)))
  have hRepLt : ∀ q ∈ reported, q < pts.length := fun q hq ↦ ((hrepMem q).mp hq).1
  obtain ⟨y3, u₁, v₁, bestSq₁, ey3, hy3Mem, hy3Fr, hy3U, hy3V, hy3BSq, hble, hAtt, hMin⟩ :=
    exec_scanReportedCode hScanSub hp hRepLt
      ((hy2Fr rPtsBase (hNotIn ⟨0, by omega⟩)).trans
        ((hy1Fr rPtsBase (hSub6 (hNotIn ⟨0, by omega⟩))).trans hPtsReg))
      ((hy2Fr rOutBase (hNotIn ⟨3, by omega⟩)).trans
        ((hy1Fr rOutBase (hSub6 (hNotIn ⟨3, by omega⟩))).trans hOutReg))
      hy2OL
      ((hy2Fr rPIdx (hNotIn ⟨5, by omega⟩)).trans
        ((hy1Fr rPIdx (hSub6 (hNotIn ⟨5, by omega⟩))).trans hPReg))
      ((hy2Fr rUBest (hNotIn ⟨9, by omega⟩)).trans
        ((hy1Fr rUBest (hSub6 (hNotIn ⟨9, by omega⟩))).trans hUReg))
      ((hy2Fr rVBest (hNotIn ⟨10, by omega⟩)).trans
        ((hy1Fr rVBest (hSub6 (hNotIn ⟨10, by omega⟩))).trans hVReg))
      ((hy2Fr rBestSq (hNotIn ⟨11, by omega⟩)).trans
        ((hy1Fr rBestSq (hSub6 (hNotIn ⟨11, by omega⟩))).trans hBSqReg))
      hPts2 hy2Out
  refine ⟨y3, reported, u₁, v₁, bestSq₁, (ey1.seq (ey2.seq ey3)).mono (by nlinarith),
    fun reg hreg ↦
      (hy3Fr reg (hNotScan hreg)).trans
        ((hy2Fr reg (hNotRR hreg)).trans (hy1Fr reg (hNotBuild hreg))),
    fun a ha ↦ by
      rw [hy3Mem]
      exact (hy2Mem a (Or.inl (by omega))).trans (hy1Mem a (Or.inl ha)),
    hy3U, hy3V, hy3BSq, hble, hrepNd, hrepMem, hAtt,
    fun q hq hbox hne ↦ hMin q ((hrepMem q).mpr ⟨hq, hbox⟩) hq hne⟩

end Papers.arxiv_2502_17600
