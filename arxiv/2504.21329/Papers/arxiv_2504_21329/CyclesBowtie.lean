module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2504_21329.CyclesUniqueExtrema
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Bowtie Construction and Optimality (Section 5.2, `construct:bowtie` & `lem:bowtiebest`)

Formalizes the bowtie construction (`construct:bowtie`, `main.tex:911-926`), bowtie optimality
(`lem:bowtiebest`, `main.tex:930-934`), and public Case-1 witnesses for the literal second-half
formula (`main.tex:921, 941`).
-/

open Set

namespace Papers.arxiv_2504_21329

public section

/-- A **bowtie Reeb graph** (`main.tex:908-926`) is a cycle Reeb graph on `2n` vertices (`n ≥ 2`)
whose heights strictly alternate between a top level `t` and a bottom level `b` (`b < t`). -/
def IsBowtieReebGraph {V : Type*} (R : ReebGraph V) (n : ℕ) (b t : ℝ) : Prop :=
  2 ≤ n ∧ b < t ∧
  ∃ (e : Fin (2 * n) ≃ V),
    (∀ i j : Fin (2 * n), R.graph.Adj (e i) (e j) ↔
      (i.val + 1) % (2 * n) = j.val ∨ (j.val + 1) % (2 * n) = i.val) ∧
    (∀ i : Fin (2 * n), R.height (e i) = if i.val % 2 = 0 then t else b)

/-- Corrected vertex `x`-coordinate assignment for `construct:bowtie` (`main.tex:911-926`):
`x(v_i) = i + 1` for `0 ≤ i < n` and `x(v_i) = 2n - i` for `n ≤ i < 2n` (so `t_1 = v_0` and
`b_n = v_{2n-1}` share `x = 1`, connected by a vertical straight line as in Step 6). -/
@[expose] def bowtieXFun (n : ℕ) (i : Fin (2 * n)) : ℝ :=
  if i.val < n then (i.val : ℝ) + 1 else ((2 * n - i.val : ℕ) : ℝ)

/-- **Construction `construct:bowtie` (`main.tex:911-926`, repaired second-half index)**:
straight-line bowtie drawing of a `2n`-vertex alternating cycle Reeb graph achieving `n - 1`
crossings. -/
noncomputable def bowtieDrawing {V : Type*} (R : ReebGraph V) {n : ℕ} (_hn : 2 ≤ n)
    {b t : ℝ} (hbt : b < t) (e : Fin (2 * n) ≃ V)
    (_he : ∀ i j : Fin (2 * n), R.graph.Adj (e i) (e j) ↔
      (i.val + 1) % (2 * n) = j.val ∨ (j.val + 1) % (2 * n) = i.val)
    (hh : ∀ i : Fin (2 * n), R.height (e i) = if i.val % 2 = 0 then t else b) :
    ReebDrawing R :=
  ReebDrawing.ofStraightLine R (fun v ↦ bowtieXFun n (e.symm v))
    (fun u v h ↦ by
      have hx : bowtieXFun n (e.symm u) = bowtieXFun n (e.symm v) := congrArg Prod.fst h
      have hy : R.height u = R.height v := congrArg Prod.snd h
      suffices e.symm u = e.symm v from e.symm.injective this
      set i := e.symm u; set j := e.symm v
      have hhi : R.height u = if i.val % 2 = 0 then t else b := by simpa [i] using hh i
      have hhj : R.height v = if j.val % 2 = 0 then t else b := by simpa [j] using hh j
      rw [hhi, hhj] at hy
      have hpar : i.val % 2 = j.val % 2 := by
        split_ifs at hy with h1 h2 h2
        · omega
        · exact absurd hy hbt.ne'
        · exact absurd hy hbt.ne
        · omega
      simp only [bowtieXFun] at hx
      split_ifs at hx with h1 h2 h2
      · exact Fin.ext (by exact_mod_cast (by linarith : (i.val : ℝ) = (j.val : ℝ)))
      · exfalso
        have hnat : i.val + 1 = 2 * n - j.val := by
          have : ((i.val + 1 : ℕ) : ℝ) = ((2 * n - j.val : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · exfalso
        have hnat : 2 * n - i.val = j.val + 1 := by
          have : ((2 * n - i.val : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · have hnat : 2 * n - i.val = 2 * n - j.val := by exact_mod_cast hx
        have := i.isLt; have := j.isLt
        exact Fin.ext (by omega))
    (fun u v hadj w hlo hhi _ ↦ by
      exfalso
      have h1 : R.lo u v = b ∧ R.hi u v = t := by
        have hu : R.height u = t ∨ R.height u = b := by
          have := hh (e.symm u); simp only [Equiv.apply_symm_apply] at this
          split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
        have hv : R.height v = t ∨ R.height v = b := by
          have := hh (e.symm v); simp only [Equiv.apply_symm_apply] at this
          split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
        have hne := R.height_ne_of_adj hadj
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact absurd (hu.trans hv.symm) hne
        · exact ⟨by simp [ReebGraph.lo_eq_min, hu, hv, min_eq_right hbt.le],
            by simp [ReebGraph.hi_eq_max, hu, hv, max_eq_left hbt.le]⟩
        · exact ⟨by simp [ReebGraph.lo_eq_min, hu, hv, min_eq_left hbt.le],
            by simp [ReebGraph.hi_eq_max, hu, hv, max_eq_right hbt.le]⟩
        · exact absurd (hu.trans hv.symm) hne
      have hw : R.height w = t ∨ R.height w = b := by
        have := hh (e.symm w); simp only [Equiv.apply_symm_apply] at this
        split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
      rw [h1.1] at hlo; rw [h1.2] at hhi
      rcases hw with hw | hw <;> linarith)

/-- `bowtieDrawing` is a straight-line Reeb drawing. -/
theorem bowtieDrawing_isStraightLine {V : Type*} (R : ReebGraph V) {n : ℕ} (hn : 2 ≤ n)
    {b t : ℝ} (hbt : b < t) (e : Fin (2 * n) ≃ V)
    (he : ∀ i j : Fin (2 * n), R.graph.Adj (e i) (e j) ↔
      (i.val + 1) % (2 * n) = j.val ∨ (j.val + 1) % (2 * n) = i.val)
    (hh : ∀ i : Fin (2 * n), R.height (e i) = if i.val % 2 = 0 then t else b) :
    (bowtieDrawing R hn hbt e he hh).IsStraightLine :=
  ReebDrawing.ofStraightLine_isStraightLine _ _ _ _

/-- `bowtieDrawing` has exact crossing count `n - 1` (one crossing in each slab `[k+1, k+2]` for
`k < n - 1`, and zero crossings on the two vertical outer edges). -/
theorem bowtieDrawing_crossingCount {V : Type*} (R : ReebGraph V) {n : ℕ} (hn : 2 ≤ n)
    {b t : ℝ} (hbt : b < t) (e : Fin (2 * n) ≃ V)
    (he : ∀ i j : Fin (2 * n), R.graph.Adj (e i) (e j) ↔
      (i.val + 1) % (2 * n) = j.val ∨ (j.val + 1) % (2 * n) = i.val)
    (hh : ∀ i : Fin (2 * n), R.height (e i) = if i.val % 2 = 0 then t else b) :
    (bowtieDrawing R hn hbt e he hh).crossingCount = ((n - 1 : ℕ) : ℕ∞) := by
  let D := bowtieDrawing R hn hbt e he hh
  let m := 2 * n
  have hm : 4 ≤ m := by omega
  -- Helper: orient any edge as `(e k, e ((k+1)%m))` for `k : Fin (2*n)`.
  let nxt (k : Fin (2 * n)) : Fin (2 * n) := ⟨(k.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
  have hnext_adj : ∀ k : Fin (2 * n), R.graph.Adj (e k) (e (nxt k)) :=
    fun k ↦ (he _ _).mpr (Or.inl rfl)
  have hlo_hi : ∀ k : Fin (2 * n), R.lo (e k) (e (nxt k)) = b ∧ R.hi (e k) (e (nxt k)) = t := by
    intro k
    have hk := hh k; have hkn := hh (nxt k)
    have hpar : (nxt k).val % 2 ≠ k.val % 2 := by
      dsimp only [nxt]
      by_cases hlast : k.val + 1 = 2 * n
      · rw [hlast, Nat.mod_self]; omega
      · have hmod : (k.val + 1) % (2 * n) = k.val + 1 :=
          Nat.mod_eq_of_lt (by have := k.isLt; omega)
        rw [hmod]; omega
    by_cases hev : k.val % 2 = 0
    · have hodd : (nxt k).val % 2 ≠ 0 := by omega
      simp only [hev, hodd, ↓reduceIte] at hk hkn
      exact ⟨by simp [ReebGraph.lo_eq_min, hk, hkn, min_eq_right hbt.le],
        by simp [ReebGraph.hi_eq_max, hk, hkn, max_eq_left hbt.le]⟩
    · have hev' : (nxt k).val % 2 = 0 := by omega
      simp only [hev, hev', ↓reduceIte] at hk hkn
      exact ⟨by simp [ReebGraph.lo_eq_min, hk, hkn, min_eq_left hbt.le],
        by simp [ReebGraph.hi_eq_max, hk, hkn, max_eq_right hbt.le]⟩
  -- Explicit crossing pair for slab `k : Fin (n - 1)`:
  -- edge `k` (`e k ~ e (k+1)`) and edge `2n - 2 - k` (`e (2n - 2 - k) ~ e (2n - 1 - k)`).
  let slabPair (k : Fin (n - 1)) : Sym2 (Sym2 V) :=
    s(s(e ⟨k.val, by omega⟩, e (nxt ⟨k.val, by omega⟩)),
      s(e ⟨2 * n - 2 - k.val, by omega⟩, e (nxt ⟨2 * n - 2 - k.val, by omega⟩)))
  -- Helper: compute `D.xEdge (hnext_adj k) y` explicitly for every `k : Fin (2*n)`.
  have hx_edge : ∀ (k : Fin (2 * n)) (y : ℝ),
      (k.val + 1 < n →
        D.xEdge (hnext_adj k) y =
          if k.val % 2 = 0 then (k.val : ℝ) + 1 + (t - y) / (t - b)
          else (k.val : ℝ) + 1 + (y - b) / (t - b)) ∧
      (k.val + 1 = n → D.xEdge (hnext_adj k) y = (n : ℝ)) ∧
      (n ≤ k.val → k.val + 1 < 2 * n →
        D.xEdge (hnext_adj k) y =
          if k.val % 2 = 0 then ((2 * n - k.val : ℕ) : ℝ) - (t - y) / (t - b)
          else ((2 * n - k.val : ℕ) : ℝ) - (y - b) / (t - b)) ∧
      (k.val + 1 = 2 * n → D.xEdge (hnext_adj k) y = 1) := by
    intro k y
    have hk := hh k; have hkn := hh (nxt k)
    have htb : t - b ≠ 0 := sub_ne_zero.mpr hbt.ne'
    have hbt_ne : b - t ≠ 0 := sub_ne_zero.mpr hbt.ne
    have hDx : D.xEdge (hnext_adj k) y =
        linearInterp (bowtieXFun n (e.symm (e k))) (R.height (e k))
          (bowtieXFun n (e.symm (e (nxt k)))) (R.height (e (nxt k))) y :=
      ReebDrawing.ofStraightLine_xEdge R _ _ _ (hnext_adj k) y
    rw [hDx]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hlt
      have hnv : (nxt k).val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hxk : bowtieXFun n k = (k.val : ℝ) + 1 := by simp [bowtieXFun, show k.val < n by omega]
      have hxkn : bowtieXFun n (nxt k) = (k.val : ℝ) + 2 := by
        simp [bowtieXFun, hnv, hlt]; ring
      simp only [Equiv.symm_apply_apply, hxk, hxkn, hk, hkn, hnv]
      by_cases hev : k.val % 2 = 0
      · have hodd : (k.val + 1) % 2 ≠ 0 := by omega
        simp only [hev, hodd, ↓reduceIte, linearInterp_eq]; field_simp; ring
      · have hev' : (k.val + 1) % 2 = 0 := by omega
        simp only [hev, hev', ↓reduceIte, linearInterp_eq]; field_simp; ring
    · intro heq
      have hnv : (nxt k).val = n := by dsimp only [nxt]; rw [heq]; exact Nat.mod_eq_of_lt (by omega)
      have hxk : bowtieXFun n k = (n : ℝ) := by
        simp only [bowtieXFun, show k.val < n by omega, ↓reduceIte]; exact_mod_cast heq
      have hxkn : bowtieXFun n (nxt k) = (n : ℝ) := by
        simp only [bowtieXFun, hnv, lt_irrefl, ↓reduceIte]
        have : 2 * n - n = n := by omega
        exact_mod_cast this
      simp only [Equiv.symm_apply_apply, hxk, hxkn, linearInterp_eq]; ring
    · intro hge hlt
      have hnv : (nxt k).val = k.val + 1 := Nat.mod_eq_of_lt hlt
      have hxk : bowtieXFun n k = ((2 * n - k.val : ℕ) : ℝ) := by
        simp [bowtieXFun, show ¬ k.val < n by omega]
      have hxkn : bowtieXFun n (nxt k) = ((2 * n - k.val : ℕ) : ℝ) - 1 := by
        simp only [bowtieXFun, hnv, show ¬ k.val + 1 < n by omega, ↓reduceIte]
        have : (2 * n - (k.val + 1) : ℕ) + 1 = 2 * n - k.val := by omega
        have hcast : ((2 * n - (k.val + 1) : ℕ) : ℝ) + 1 = ((2 * n - k.val : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      simp only [Equiv.symm_apply_apply, hxk, hxkn, hk, hkn, hnv]
      by_cases hev : k.val % 2 = 0
      · have hodd : (k.val + 1) % 2 ≠ 0 := by omega
        simp only [hev, hodd, ↓reduceIte, linearInterp_eq]; field_simp; ring
      · have hev' : (k.val + 1) % 2 = 0 := by omega
        simp only [hev, hev', ↓reduceIte, linearInterp_eq]; field_simp; ring
    · intro heq
      have hnv : (nxt k).val = 0 := by dsimp [nxt]; rw [heq, Nat.mod_self]
      have hxk : bowtieXFun n k = 1 := by
        simp only [bowtieXFun, show ¬ k.val < n by omega, ↓reduceIte]
        have : 2 * n - k.val = 1 := by omega
        exact_mod_cast this
      have hxkn : bowtieXFun n (nxt k) = 1 := by
        simp only [bowtieXFun, hnv, show 0 < n by omega, ↓reduceIte]; simp
      simp only [Equiv.symm_apply_apply, hxk, hxkn, linearInterp_eq]; ring
  -- Classify all crossings of `D`: they are precisely `(slabPair k, (b + t) / 2)` for `k : Fin (n -
  -- 1)`!
  have hmid_mem : ∀ k : Fin (n - 1), (slabPair k, (b + t) / 2) ∈ D.crossingSet := by
    intro k
    let k1 : Fin (2 * n) := ⟨k.val, by omega⟩
    let k2 : Fin (2 * n) := ⟨2 * n - 2 - k.val, by omega⟩
    rw [ReebDrawing.mem_crossingSet_iff, D.edgeCrossesAt_mk_iff (hnext_adj k1) (hnext_adj k2)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have := congrArg Fin.val (e.injective h1); dsimp [k1, k2] at this; omega
      · have h1v := congrArg Fin.val (e.injective h1)
        have h2v := congrArg Fin.val (e.injective h2)
        dsimp [k1, k2, nxt] at h1v h2v
        rw [Nat.mod_eq_of_lt (by omega)] at h1v h2v
        omega
    · rw [(hlo_hi k1).1]; linarith
    · rw [(hlo_hi k1).2]; linarith
    · rw [(hlo_hi k2).1]; linarith
    · rw [(hlo_hi k2).2]; linarith
    · have h1 := (hx_edge k1 ((b + t) / 2)).1 (by dsimp [k1]; omega)
      have h2 := (hx_edge k2 ((b + t) / 2)).2.2.1 (by dsimp [k2]; omega) (by dsimp [k2]; omega)
      rw [h1, h2]
      have htb : t - b ≠ 0 := sub_ne_zero.mpr hbt.ne'
      have hhalf1 : (t - (b + t) / 2) / (t - b) = 1 / 2 := by field_simp; ring
      have hhalf2 : ((b + t) / 2 - b) / (t - b) = 1 / 2 := by field_simp; ring
      have hcast : ((2 * n - k2.val : ℕ) : ℝ) = (k.val : ℝ) + 2 := by
        have : 2 * n - k2.val = k.val + 2 := by dsimp [k2]; omega
        exact_mod_cast this
      rw [hhalf1, hhalf2, hcast]
      split_ifs <;> dsimp [k1] <;> ring
  have hcross_eq : D.crossingSet = Set.range (fun k : Fin (n - 1) ↦ (slabPair k, (b + t) / 2)) := by
    refine Set.Subset.antisymm ?_ (Set.range_subset_iff.mpr hmid_mem)
    rintro ⟨p, y⟩ hq
    rw [ReebDrawing.mem_crossingSet_iff, ReebDrawing.edgeCrossesAt_iff] at hq
    rcases hq with ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    -- Orient both edges as `k₁, k₂ : Fin (2 * n)` with `k₁.val < k₂.val`.
    have hori : ∀ {u v : V} (h : R.graph.Adj u v),
        ∃ k : Fin (2 * n), s(u, v) = s(e k, e (nxt k)) ∧ D.xEdge h y = D.xEdge (hnext_adj k) y := by
      intro u v h
      have h' : R.graph.Adj (e (e.symm u)) (e (e.symm v)) := by simpa using h
      rcases (he (e.symm u) (e.symm v)).mp h' with hs | hs
      · refine ⟨e.symm u, ?_, ?_⟩
        · have hv : nxt (e.symm u) = e.symm v := Fin.ext hs; simp [hv]
        · have hv : nxt (e.symm u) = e.symm v := Fin.ext hs
          have h1' : D.xEdge h y =
              linearInterp (bowtieXFun n (e.symm u)) (R.height u)
                (bowtieXFun n (e.symm v)) (R.height v) y :=
            ReebDrawing.ofStraightLine_xEdge R _ _ _ h y
          have h2' : D.xEdge (hnext_adj (e.symm u)) y =
              linearInterp (bowtieXFun n (e.symm (e (e.symm u)))) (R.height (e (e.symm u)))
                (bowtieXFun n (e.symm (e (nxt (e.symm u))))) (R.height (e (nxt (e.symm u)))) y :=
            ReebDrawing.ofStraightLine_xEdge R _ _ _ (hnext_adj (e.symm u)) y
          rw [h1', h2']
          simp only [hv, Equiv.apply_symm_apply]
      · refine ⟨e.symm v, ?_, ?_⟩
        · have hu : nxt (e.symm v) = e.symm u := Fin.ext hs; simp [hu, Sym2.eq_swap]
        · have hu : nxt (e.symm v) = e.symm u := Fin.ext hs
          have h1' : D.xEdge h y =
              linearInterp (bowtieXFun n (e.symm u)) (R.height u)
                (bowtieXFun n (e.symm v)) (R.height v) y :=
            ReebDrawing.ofStraightLine_xEdge R _ _ _ h y
          have h2' : D.xEdge (hnext_adj (e.symm v)) y =
              linearInterp (bowtieXFun n (e.symm (e (e.symm v)))) (R.height (e (e.symm v)))
                (bowtieXFun n (e.symm (e (nxt (e.symm v))))) (R.height (e (nxt (e.symm v)))) y :=
            ReebDrawing.ofStraightLine_xEdge R _ _ _ (hnext_adj (e.symm v)) y
          rw [h1', h2']
          simp only [hu, Equiv.apply_symm_apply]
          exact (linearInterp_symm (R.height_ne_of_adj h)).symm
    obtain ⟨k₁, hs₁, hx₁⟩ := hori h₁
    obtain ⟨k₂, hs₂, hx₂⟩ := hori h₂
    have hyb : b < y := by
      have hlo1' : R.lo u₁ v₁ = b := (ReebDrawing.lo_eq_of_sym2_eq R hs₁).trans (hlo_hi k₁).1
      linarith
    have hyt : y < t := by
      have hhi1' : R.hi u₁ v₁ = t := (ReebDrawing.hi_eq_of_sym2_eq R hs₁).trans (hlo_hi k₁).2
      linarith
    rw [hx₁, hx₂] at hx
    have hkne : k₁ ≠ k₂ := fun heq ↦ by subst heq; exact hne (hs₁.trans hs₂.symm)
    -- WLOG `k₁.val < k₂.val` (symmetric swap).
    suffices hord : ∀ (a b' : Fin (2 * n)), a.val < b'.val →
        D.xEdge (hnext_adj a) y = D.xEdge (hnext_adj b') y →
        ∃ k : Fin (n - 1), s(s(e a, e (nxt a)), s(e b', e (nxt b'))) = slabPair k ∧
          y = (b + t) / 2 by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkne) with hlt | hgt
      · obtain ⟨k, hpk, hyk⟩ := hord k₁ k₂ hlt hx
        exact ⟨k, Prod.ext (by rw [hs₁, hs₂, hpk]) hyk.symm⟩
      · obtain ⟨k, hpk, hyk⟩ := hord k₂ k₁ hgt hx.symm
        exact ⟨k, Prod.ext (by rw [hs₁, hs₂, Sym2.eq_swap, hpk]) hyk.symm⟩
    intro a b' hab hxeq
    have hfrac1 : 0 < (t - y) / (t - b) ∧ (t - y) / (t - b) < 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hfrac2 : 0 < (y - b) / (t - b) ∧ (y - b) / (t - b) < 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    -- Compute open intervals of `a` and `b'`:
    --   * `a + 1 < n`: `x ∈ (a + 1, a + 2)`
    --   * `a + 1 = n`: `x = n`
    --   * `n ≤ a < 2n - 1`: `x ∈ (2n - a - 1, 2n - a)`
    --   * `a = 2n - 1`: `x = 1`
    -- Two distinct edges can only share an `x`-value if one is in `[0, n-2]` and one is in `[n,
    -- 2n-2]`
    -- with the SAME open unit interval `(a+1, a+2) = (2n - b' - 1, 2n - b')`, i.e., `b' = 2n - 2 -
    -- a`!
    have hband : ∀ c : Fin (2 * n),
        (c.val + 1 < n → (c.val : ℝ) + 1 < D.xEdge (hnext_adj c) y ∧
          D.xEdge (hnext_adj c) y < (c.val : ℝ) + 2) ∧
        (n ≤ c.val → c.val + 1 < 2 * n →
          ((2 * n - c.val : ℕ) : ℝ) - 1 < D.xEdge (hnext_adj c) y ∧
          D.xEdge (hnext_adj c) y < ((2 * n - c.val : ℕ) : ℝ)) := by
      intro c
      refine ⟨fun hc ↦ ?_, fun hge hlt ↦ ?_⟩
      · rw [(hx_edge c y).1 hc]; split_ifs <;> constructor <;> linarith
      · rw [(hx_edge c y).2.2.1 hge hlt]; split_ifs <;> constructor <;> linarith
    by_cases ha1 : a.val + 1 < n
    · obtain ⟨hal, har⟩ := (hband a).1 ha1
      by_cases hb1 : b'.val + 1 < n
      · obtain ⟨hbl, hbr⟩ := (hband b').1 hb1
        have : (a.val : ℝ) + 2 ≤ (b'.val : ℝ) + 1 := by
          exact_mod_cast (by omega : a.val + 2 ≤ b'.val + 1)
        linarith
      · by_cases hbn : b'.val + 1 = n
        · rw [(hx_edge b' y).2.1 hbn] at hxeq
          have : (a.val : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : a.val + 2 ≤ n)
          linarith
        · by_cases hbl : b'.val + 1 = 2 * n
          · rw [(hx_edge b' y).2.2.2 hbl] at hxeq
            linarith [Nat.cast_nonneg (α := ℝ) a.val]
          · obtain ⟨hbl', hbr'⟩ := (hband b').2 (by omega) (by have := b'.isLt; omega)
            rw [hxeq] at hal har
            have h1 : a.val + 1 < 2 * n - b'.val := by
              have : ((a.val + 1 : ℕ) : ℝ) < ((2 * n - b'.val : ℕ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            have h2 : 2 * n - b'.val < a.val + 3 := by
              have : ((2 * n - b'.val : ℕ) : ℝ) < ((a.val + 3 : ℕ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            have hbeq : b'.val = 2 * n - 2 - a.val := by omega
            -- Notice `a.val` and `b'.val = 2*n - 2 - a.val` have the SAME parity!
            have hpar : b'.val % 2 = a.val % 2 := by omega
            rw [(hx_edge a y).1 ha1, (hx_edge b' y).2.2.1 (by omega) (by have := b'.isLt; omega),
              hpar] at hxeq
            have hcast : ((2 * n - b'.val : ℕ) : ℝ) = (a.val : ℝ) + 2 := by
              have : 2 * n - b'.val = a.val + 2 := by omega
              exact_mod_cast this
            rw [hcast] at hxeq
            have hy_eq : y = (b + t) / 2 := by
              have htb : t - b ≠ 0 := sub_ne_zero.mpr hbt.ne'
              split_ifs at hxeq
              · have : (t - y) / (t - b) = 1 / 2 := by linarith
                field_simp at this; linarith
              · have : (y - b) / (t - b) = 1 / 2 := by linarith
                field_simp at this; linarith
            refine ⟨⟨a.val, by omega⟩, ?_, hy_eq⟩
            have hb_fin : b' = ⟨2 * n - 2 - a.val, by omega⟩ := Fin.ext hbeq
            simp [slabPair, hb_fin]
    · by_cases han : a.val + 1 = n
      · rw [(hx_edge a y).2.1 han] at hxeq
        by_cases hbl : b'.val + 1 = 2 * n
        · rw [(hx_edge b' y).2.2.2 hbl] at hxeq
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        · obtain ⟨_, hbr'⟩ := (hband b').2 (by omega) (by have := b'.isLt; omega)
          have : ((2 * n - b'.val : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
          linarith
      · -- `n ≤ a < b' < 2n`: disjoint!
        obtain ⟨hal', har'⟩ := (hband a).2 (by omega) (by have := b'.isLt; omega)
        by_cases hbl : b'.val + 1 = 2 * n
        · rw [(hx_edge b' y).2.2.2 hbl] at hxeq
          have h2 : 2 ≤ 2 * n - a.val := by omega
          have : (2 : ℝ) ≤ ((2 * n - a.val : ℕ) : ℝ) := by exact_mod_cast h2
          linarith
        · obtain ⟨hbl', hbr'⟩ := (hband b').2 (by omega) (by have := b'.isLt; omega)
          have : ((2 * n - b'.val : ℕ) : ℝ) ≤ ((2 * n - a.val : ℕ) : ℝ) - 1 := by
            have : (2 * n - b'.val : ℕ) + 1 ≤ 2 * n - a.val := by omega
            have hcast : ((2 * n - b'.val : ℕ) : ℝ) + 1 ≤ ((2 * n - a.val : ℕ) : ℝ) := by
              exact_mod_cast this
            linarith
          linarith
  have hsp_inj : Function.Injective (fun k : Fin (n - 1) ↦ (slabPair k, (b + t) / 2)) := by
    intro k₁ k₂ h
    have hp := congrArg Prod.fst h
    dsimp only [slabPair] at hp
    rcases Sym2.eq_iff.mp hp with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
      rcases Sym2.eq_iff.mp hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (e.injective h1); exact Fin.ext this
    · have h1v := congrArg Fin.val (e.injective h1)
      have h2v := congrArg Fin.val (e.injective h2)
      dsimp [nxt] at h1v h2v
      rw [Nat.mod_eq_of_lt (by omega)] at h1v h2v; omega
    · have := congrArg Fin.val (e.injective h1); dsimp at this; omega
    · have h1v := congrArg Fin.val (e.injective h1)
      dsimp [nxt] at h1v; rw [Nat.mod_eq_of_lt (by omega)] at h1v; omega
  classical
  have hfin : D.crossingSet =
      ((Finset.univ.image (fun k : Fin (n - 1) ↦ (slabPair k, (b + t) / 2))) :
        Set (Sym2 (Sym2 V) × ℝ)) := by
    ext x; simp [hcross_eq]
  rw [ReebDrawing.crossingCount_eq_encard, hfin, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injective _ hsp_inj, Finset.card_univ, Fintype.card_fin]

/-- **Lower bound (`lem:bowtiebest`, `main.tex:930-934`)**: in any Reeb drawing `D` of a `2n`-vertex
alternating cycle (`n ≥
  2`), at most `2` edges are uncrossed, so `D` has at least `n - 1` crossings. -/
theorem bowtie_crossingCount_ge {V : Type*} [Finite V] (R : ReebGraph V) {n : ℕ} (hn : 2 ≤ n)
    {b t : ℝ} (hbt : b < t) (e : Fin (2 * n) ≃ V)
    (he : ∀ i j : Fin (2 * n), R.graph.Adj (e i) (e j) ↔
      (i.val + 1) % (2 * n) = j.val ∨ (j.val + 1) % (2 * n) = i.val)
    (hh : ∀ i : Fin (2 * n), R.height (e i) = if i.val % 2 = 0 then t else b)
    (D : ReebDrawing R) :
    ((n - 1 : ℕ) : ℕ∞) ≤ D.crossingCount := by
  let nxt (k : Fin (2 * n)) : Fin (2 * n) := ⟨(k.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
  have hnext_adj : ∀ k : Fin (2 * n), R.graph.Adj (e k) (e (nxt k)) :=
    fun k ↦ (he _ _).mpr (Or.inl rfl)
  have hlo_hi : ∀ k : Fin (2 * n), R.lo (e k) (e (nxt k)) = b ∧ R.hi (e k) (e (nxt k)) = t := by
    intro k
    have hk := hh k; have hkn := hh (nxt k)
    have hpar : (nxt k).val % 2 ≠ k.val % 2 := by
      dsimp only [nxt]
      by_cases hlast : k.val + 1 = 2 * n
      · rw [hlast, Nat.mod_self]; omega
      · have hmod : (k.val + 1) % (2 * n) = k.val + 1 :=
          Nat.mod_eq_of_lt (by have := k.isLt; omega)
        rw [hmod]; omega
    by_cases hev : k.val % 2 = 0
    · have hodd : (nxt k).val % 2 ≠ 0 := by omega
      simp only [hev, hodd, ↓reduceIte] at hk hkn
      exact ⟨by simp [ReebGraph.lo_eq_min, hk, hkn, min_eq_right hbt.le],
        by simp [ReebGraph.hi_eq_max, hk, hkn, max_eq_left hbt.le]⟩
    · have hev' : (nxt k).val % 2 = 0 := by omega
      simp only [hev, hev', ↓reduceIte] at hk hkn
      exact ⟨by simp [ReebGraph.lo_eq_min, hk, hkn, min_eq_left hbt.le],
        by simp [ReebGraph.hi_eq_max, hk, hkn, max_eq_right hbt.le]⟩
  have hedge_inj : Function.Injective (fun k : Fin (2 * n) ↦ s(e k, e (nxt k))) := by
    intro k₁ k₂ h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact e.injective h1
    · have h1v := congrArg Fin.val (e.injective h1)
      have h2v := congrArg Fin.val (e.injective h2)
      dsimp [nxt] at h1v h2v
      by_cases h1l : k₁.val + 1 = 2 * n <;> by_cases h2l : k₂.val + 1 = 2 * n
      · omega
      · rw [h1l, Nat.mod_self] at h2v
        rw [Nat.mod_eq_of_lt (by have := k₂.isLt; omega)] at h1v; omega
      · rw [h2l, Nat.mod_self] at h1v
        rw [Nat.mod_eq_of_lt (by have := k₁.isLt; omega)] at h2v; omega
      · rw [Nat.mod_eq_of_lt (by have := k₂.isLt; omega)] at h1v
        rw [Nat.mod_eq_of_lt (by have := k₁.isLt; omega)] at h2v; omega
  let isUncrossed (k : Fin (2 * n)) : Prop :=
    ∀ k' : Fin (2 * n), k' ≠ k → ¬ D.EdgePairCrosses s(s(e k, e (nxt k)), s(e k', e (nxt k')))
  -- Key lemma: if edge `k₀` is uncrossed, EVERY other edge `k ≠ k₀` stays strictly on the SAME side
  -- of `k₀` on `(b, t)`!
  have hsame_side : ∀ (k₀ : Fin (2 * n)), isUncrossed k₀ →
      (∀ k : Fin (2 * n), k ≠ k₀ → ∀ y ∈ Ioo b t,
        D.xEdge (hnext_adj k) y < D.xEdge (hnext_adj k₀) y) ∨
      (∀ k : Fin (2 * n), k ≠ k₀ → ∀ y ∈ Ioo b t,
        D.xEdge (hnext_adj k₀) y < D.xEdge (hnext_adj k) y) := by
    intro k₀ hunc
    let f (k : Fin (2 * n)) (y : ℝ) : ℝ := D.xEdge (hnext_adj k) y
    -- Each edge `k ≠ k₀` has constant strict sign `f k - f k₀` on `(b, t)`.
    have hsign_const : ∀ k : Fin (2 * n), k ≠ k₀ →
        (∀ y ∈ Ioo b t, f k y < f k₀ y) ∨ (∀ y ∈ Ioo b t, f k₀ y < f k y) := by
      intro k hk
      have hne_at : ∀ y ∈ Ioo b t, f k y ≠ f k₀ y := by
        intro y hy heq
        apply hunc k hk
        refine D.edgePairCrosses_of_crossesAt
          ((D.edgeCrossesAt_mk_iff (hnext_adj k₀) (hnext_adj k) y).mpr ?_)
        exact ⟨hedge_inj.ne hk.symm, (hlo_hi k₀).1.symm ▸ hy.1, (hlo_hi k₀).2.symm ▸ hy.2,
          (hlo_hi k).1.symm ▸ hy.1, (hlo_hi k).2.symm ▸ hy.2, heq.symm⟩
      have hmid : (b + t) / 2 ∈ Ioo b t := ⟨by linarith, by linarith⟩
      rcases lt_or_gt_of_ne (hne_at _ hmid) with hlt | hgt
      · left; intro y hy
        rcases lt_or_gt_of_ne (hne_at y hy) with h | h
        · exact h
        · exfalso
          have hsub : ∀ c : Fin (2 * n), ∀ {y₁ y₂}, y₁ ∈ Ioo b t → y₂ ∈ Ioo b t →
              Icc y₁ y₂ ⊆ Icc (R.lo (e c) (e (nxt c))) (R.hi (e c) (e (nxt c))) := by
            intro c y₁ y₂ hy₁ hy₂ z hz
            rw [(hlo_hi c).1, (hlo_hi c).2]; exact ⟨by linarith [hy₁.1, hz.1], by linarith [hy₂.2,
              hz.2]⟩
          rcases lt_trichotomy y ((b + t) / 2) with hylt | rfl | hygt
          · obtain ⟨z, _, hc⟩ := D.exists_cross_of_xEdge_gt_lt (hnext_adj k) (hnext_adj k₀)
              (hedge_inj.ne hk) hylt (hsub k hy hmid) (hsub k₀ hy hmid) h hlt
            rw [Sym2.eq_swap] at hc
            exact hunc k hk (D.edgePairCrosses_of_crossesAt hc)
          · linarith
          · obtain ⟨z, _, hc⟩ := D.exists_cross_of_xEdge_lt_gt (hnext_adj k) (hnext_adj k₀)
              (hedge_inj.ne hk) hygt (hsub k hmid hy) (hsub k₀ hmid hy) hlt h
            rw [Sym2.eq_swap] at hc
            exact hunc k hk (D.edgePairCrosses_of_crossesAt hc)
      · right; intro y hy
        rcases lt_or_gt_of_ne (hne_at y hy) with h | h
        · exfalso
          have hsub : ∀ c : Fin (2 * n), ∀ {y₁ y₂}, y₁ ∈ Ioo b t → y₂ ∈ Ioo b t →
              Icc y₁ y₂ ⊆ Icc (R.lo (e c) (e (nxt c))) (R.hi (e c) (e (nxt c))) := by
            intro c y₁ y₂ hy₁ hy₂ z hz
            rw [(hlo_hi c).1, (hlo_hi c).2]; exact ⟨by linarith [hy₁.1, hz.1], by linarith [hy₂.2,
              hz.2]⟩
          rcases lt_trichotomy y ((b + t) / 2) with hylt | rfl | hygt
          · obtain ⟨z, _, hc⟩ := D.exists_cross_of_xEdge_lt_gt (hnext_adj k) (hnext_adj k₀)
              (hedge_inj.ne hk) hylt (hsub k hy hmid) (hsub k₀ hy hmid) h hgt
            rw [Sym2.eq_swap] at hc
            exact hunc k hk (D.edgePairCrosses_of_crossesAt hc)
          · linarith
          · obtain ⟨z, _, hc⟩ := D.exists_cross_of_xEdge_gt_lt (hnext_adj k) (hnext_adj k₀)
              (hedge_inj.ne hk) hygt (hsub k hmid hy) (hsub k₀ hmid hy) hgt h
            rw [Sym2.eq_swap] at hc
            exact hunc k hk (D.edgePairCrosses_of_crossesAt hc)
        · exact h
    -- Helper: at any shared vertex `e j` with `j ≠ k₀` and `j ≠ nxt k₀`, `f k (h(e j)) ≠ f k₀ (h(e
    -- j))`!
    have hvert_ne : ∀ (j : Fin (2 * n)), j ≠ k₀ → j ≠ nxt k₀ →
      D.xPos (e j) ≠ f k₀ (R.height (e j)) := by
      intro j hj1 hj2 heq
      have hpar_k0 : R.height (e k₀) = R.height (e j) ∨ R.height (e (nxt k₀)) = R.height (e j) := by
        have h1 := hh k₀; have h2 := hh (nxt k₀); have h3 := hh j
        have hne : (nxt k₀).val % 2 ≠ k₀.val % 2 := by
          dsimp [nxt]; by_cases hl : k₀.val + 1 = 2 * n
          · rw [hl, Nat.mod_self]; omega
          · have hmod : (k₀.val + 1) % (2 * n) = k₀.val + 1 :=
              Nat.mod_eq_of_lt (by have := k₀.isLt; omega)
            rw [hmod]; omega
        by_cases h : k₀.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;> simp_all
      rcases hpar_k0 with h1 | h2
      · rw [← h1] at heq
        have hfl : f k₀ (R.height (e k₀)) = D.xPos (e k₀) := D.xEdge_left (hnext_adj k₀)
        rw [hfl] at heq
        exact hj1 (e.injective (D.pos_injective (Prod.ext heq h1.symm)))
      · rw [← h2] at heq
        have hfr : f k₀ (R.height (e (nxt k₀))) = D.xPos (e (nxt k₀)) :=
          D.xEdge_right (hnext_adj k₀)
        rw [hfr] at heq
        exact hj2 (e.injective (D.pos_injective (Prod.ext heq h2.symm)))
    -- Consecutive edges along the path `nxt k₀ → nxt^2 k₀ → ... → k₀` share an internal vertex
    -- `≠ k₀, nxt k₀`, hence must lie on the same side of `k₀`!
    have hstep_same : ∀ (k : Fin (2 * n)), k ≠ k₀ → nxt k ≠ k₀ →
        ((∀ y ∈ Ioo b t, f k y < f k₀ y) ↔ (∀ y ∈ Ioo b t, f (nxt k) y < f k₀ y)) := by
      intro k hk hnk
      have hj1 : nxt k ≠ k₀ := hnk
      have hj2 : nxt k ≠ nxt k₀ := by
        intro heq; apply hk
        have h1 := congrArg Fin.val heq
        dsimp [nxt] at h1
        by_cases hl1 : k.val + 1 = 2 * n <;> by_cases hl2 : k₀.val + 1 = 2 * n
        · exact Fin.ext (by omega)
        · rw [hl1, Nat.mod_self, Nat.mod_eq_of_lt (by have := k₀.isLt; omega)] at h1; omega
        · rw [hl2, Nat.mod_self, Nat.mod_eq_of_lt (by have := k.isLt; omega)] at h1; omega
        · rw [Nat.mod_eq_of_lt (by have := k.isLt; omega),
            Nat.mod_eq_of_lt (by have := k₀.isLt; omega)] at h1
          exact Fin.ext (by omega)
      -- At `y_v = R.height (e (nxt k)) ∈ {b, t}`, continuity transfers strict `<` on `(b, t)` to
      -- `≤` at `y_v`,
      -- hence `<` at `y_v` because `D.xPos (e (nxt k)) ≠ f k₀ y_v`!
      have hlim : ∀ (c : Fin (2 * n)) (y_v : ℝ), (y_v = b ∨ y_v = t) →
          (∀ y ∈ Ioo b t, f c y < f k₀ y) → f c y_v ≤ f k₀ y_v := by
        intro c y_v hyv hlt
        have hcont : ContinuousOn (fun y ↦ f k₀ y - f c y) (Icc b t) :=
          ((D.xEdge_continuousOn (hnext_adj k₀)).mono (by rw [(hlo_hi k₀).1, (hlo_hi k₀).2])).sub
            ((D.xEdge_continuousOn (hnext_adj c)).mono (by rw [(hlo_hi c).1, (hlo_hi c).2]))
        have hcl : y_v ∈ closure (Ioo b t) := by
          rw [closure_Ioo hbt.ne]; rcases hyv with rfl | rfl <;> simp [hbt.le]
        have hmem : y_v ∈ Icc b t := by rcases hyv with rfl | rfl <;> simp [hbt.le]
        have h0 : 0 ≤ f k₀ y_v - f c y_v := by
          have htend : Filter.Tendsto (fun y ↦ f k₀ y - f c y) (nhdsWithin y_v (Ioo b t))
              (nhds (f k₀ y_v - f c y_v)) :=
            (hcont y_v hmem).mono_left (nhdsWithin_mono y_v Ioo_subset_Icc_self)
          have : (nhdsWithin y_v (Ioo b t)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
          exact ge_of_tendsto htend
            (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by linarith [hlt y hy])
        linarith
      have hlim_gt : ∀ (c : Fin (2 * n)) (y_v : ℝ), (y_v = b ∨ y_v = t) →
          (∀ y ∈ Ioo b t, f k₀ y < f c y) → f k₀ y_v ≤ f c y_v := by
        intro c y_v hyv hgt
        have hcont : ContinuousOn (fun y ↦ f c y - f k₀ y) (Icc b t) :=
          ((D.xEdge_continuousOn (hnext_adj c)).mono (by rw [(hlo_hi c).1, (hlo_hi c).2])).sub
            ((D.xEdge_continuousOn (hnext_adj k₀)).mono (by rw [(hlo_hi k₀).1, (hlo_hi k₀).2]))
        have hcl : y_v ∈ closure (Ioo b t) := by
          rw [closure_Ioo hbt.ne]; rcases hyv with rfl | rfl <;> simp [hbt.le]
        have hmem : y_v ∈ Icc b t := by rcases hyv with rfl | rfl <;> simp [hbt.le]
        have h0 : 0 ≤ f c y_v - f k₀ y_v := by
          have htend : Filter.Tendsto (fun y ↦ f c y - f k₀ y) (nhdsWithin y_v (Ioo b t))
              (nhds (f c y_v - f k₀ y_v)) :=
            (hcont y_v hmem).mono_left (nhdsWithin_mono y_v Ioo_subset_Icc_self)
          have : (nhdsWithin y_v (Ioo b t)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
          exact ge_of_tendsto htend
            (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by linarith [hgt y hy])
        linarith
      have hyv : R.height (e (nxt k)) = b ∨ R.height (e (nxt k)) = t := by
        have := hh (nxt k); split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
      have hfk_at : f k (R.height (e (nxt k))) = D.xPos (e (nxt k)) := D.xEdge_right (hnext_adj k)
      have hfnk_at : f (nxt k) (R.height (e (nxt k))) = D.xPos (e (nxt k)) :=
        D.xEdge_left (hnext_adj (nxt k))
      have hne_v := hvert_ne (nxt k) hj1 hj2
      constructor
      · intro hlt
        rcases hsign_const (nxt k) hnk with h | hgt
        · exact h
        · exfalso
          have h1 := hlim k _ hyv hlt
          have h2 := hlim_gt (nxt k) _ hyv hgt
          rw [hfk_at] at h1; rw [hfnk_at] at h2
          exact hne_v (le_antisymm h1 h2)
      · intro hlt
        rcases hsign_const k hk with h | hgt
        · exact h
        · exfalso
          have h1 := hlim_gt k _ hyv hgt
          have h2 := hlim (nxt k) _ hyv hlt
          rw [hfk_at] at h1; rw [hfnk_at] at h2
          exact hne_v (le_antisymm h2 h1)
    -- Walk around the cycle from `nxt k₀` for `d = 0, ..., 2*n - 2` steps!
    let step (d : ℕ) : Fin (2 * n) := ⟨(k₀.val + 1 + d) % (2 * n), Nat.mod_lt _ (by omega)⟩
    have hstep_ne : ∀ d : ℕ, d < 2 * n - 1 → step d ≠ k₀ := by
      intro d hd heq
      have h1 := congrArg Fin.val heq
      dsimp [step] at h1
      have hk0 := k₀.isLt
      by_cases h : k₀.val + 1 + d < 2 * n
      · rw [Nat.mod_eq_of_lt h] at h1; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hstep_succ : ∀ d : ℕ, nxt (step d) = step (d + 1) := by
      intro d; apply Fin.ext; dsimp [nxt, step]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hstep_surj : ∀ k : Fin (2 * n), k ≠ k₀ → ∃ d < 2 * n - 1, step d = k := by
      intro k hk
      have hk0 := k₀.isLt; have hkl := k.isLt
      by_cases hgt : k₀.val < k.val
      · refine ⟨k.val - k₀.val - 1, by omega, Fin.ext ?_⟩
        dsimp [step]; have : k₀.val + 1 + (k.val - k₀.val - 1) = k.val := by omega
        rw [this, Nat.mod_eq_of_lt hkl]
      · refine ⟨2 * n - 1 - k₀.val + k.val, by omega, Fin.ext ?_⟩
        dsimp [step]
        have hne : k.val ≠ k₀.val := Fin.val_ne_of_ne hk
        have : k₀.val + 1 + (2 * n - 1 - k₀.val + k.val) = k.val + 2 * n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hkl]
    have hall_iff : ∀ d : ℕ, d < 2 * n - 1 →
        ((∀ y ∈ Ioo b t, f (step 0) y < f k₀ y) ↔ (∀ y ∈ Ioo b t, f (step d) y < f k₀ y)) := by
      intro d
      induction d with
      | zero => intro _; exact Iff.rfl
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hstep_same (step d) (hstep_ne d (by omega))
          (by rw [hstep_succ]; exact hstep_ne (d + 1) hd)
        rw [hstep_succ] at h2
        exact h1.trans h2
    rcases hsign_const (step 0) (hstep_ne 0 (by omega)) with hlt | hgt
    · left; intro k hk
      obtain ⟨d, hd, rfl⟩ := hstep_surj k hk
      exact (hall_iff d hd).mp hlt
    · right; intro k hk
      obtain ⟨d, hd, rfl⟩ := hstep_surj k hk
      rcases hsign_const (step d) (hstep_ne d hd) with hlt' | hgt'
      · exfalso
        have h0lt := (hall_iff d hd).mpr hlt'
        have hmid : (b + t) / 2 ∈ Ioo b t := ⟨by linarith, by linarith⟩
        linarith [h0lt _ hmid, hgt _ hmid]
      · exact hgt'
  -- Deduce that at most `2` edges are uncrossed!
  classical
  let U : Finset (Fin (2 * n)) := Finset.univ.filter (fun k ↦ isUncrossed k)
  have hU_le2 : U.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ U.card := by omega
    obtain ⟨S, hSU, hS3⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨k₁, k₂, k₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hS3
    have hu1 : isUncrossed k₁ := (Finset.mem_filter.mp (hSU (by simp))).2
    have hu2 : isUncrossed k₂ := (Finset.mem_filter.mp (hSU (by simp))).2
    have hu3 : isUncrossed k₃ := (Finset.mem_filter.mp (hSU (by simp))).2
    let y₀ := (b + t) / 2
    have hy₀ : y₀ ∈ Ioo b t := ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
    have hne_pair : ∀ {a c : Fin (2 * n)}, isUncrossed a → c ≠ a →
        D.xEdge (hnext_adj a) y₀ ≠ D.xEdge (hnext_adj c) y₀ := by
      intro a c hua hca heq
      apply hua c hca
      exact D.edgePairCrosses_of_crossesAt
        ((D.edgeCrossesAt_mk_iff (hnext_adj a) (hnext_adj c) y₀).mpr
          ⟨hedge_inj.ne hca.symm, (hlo_hi a).1.symm ▸ hy₀.1, (hlo_hi a).2.symm ▸ hy₀.2,
            (hlo_hi c).1.symm ▸ hy₀.1, (hlo_hi c).2.symm ▸ hy₀.2, heq⟩)
    -- Of the three distinct real numbers `x₁, x₂, x₃`, one is strictly between the other two,
    -- contradicting `hsame_side` for the middle edge!
    have hmiddle_contra : ∀ (a c d : Fin (2 * n)), isUncrossed c → a ≠ c → d ≠ c →
        D.xEdge (hnext_adj a) y₀ < D.xEdge (hnext_adj c) y₀ →
        D.xEdge (hnext_adj c) y₀ < D.xEdge (hnext_adj d) y₀ → False := by
      intro a c d huc hac hdc h1 h2
      rcases hsame_side c huc with hL | hR
      · linarith [hL d hdc y₀ hy₀]
      · linarith [hR a hac y₀ hy₀]
    have hx12 := lt_or_gt_of_ne (hne_pair hu1 h12.symm)
    have hx13 := lt_or_gt_of_ne (hne_pair hu1 h13.symm)
    have hx23 := lt_or_gt_of_ne (hne_pair hu2 h23.symm)
    rcases hx12 with h12' | h21' <;> rcases hx13 with h13' | h31' <;> rcases hx23 with h23' | h32'
    · exact hmiddle_contra k₁ k₂ k₃ hu2 h12 h23.symm h12' h23'
    · exact hmiddle_contra k₁ k₃ k₂ hu3 h13 h23 h13' h32'
    · linarith
    · exact hmiddle_contra k₃ k₁ k₂ hu1 h13.symm h12.symm h31' h12'
    · exact hmiddle_contra k₂ k₁ k₃ hu1 h12.symm h13.symm h21' h13'
    · linarith
    · exact hmiddle_contra k₂ k₃ k₁ hu3 h23 h13 h23' h31'
    · exact hmiddle_contra k₃ k₂ k₁ hu2 h23.symm h12 h32' h21'
  -- Double count: every crossed edge `k ∉ U` belongs to at least one pair in `D.pairCrossingSet`,
  -- and each pair in `D.pairCrossingSet` hits at most `2` edges!
  let C : Finset (Fin (2 * n)) := Finset.univ.filter (fun k ↦ ¬ isUncrossed k)
  have hC_card : 2 * n - 2 ≤ C.card := by
    have hsum : U.card + C.card = 2 * n := by
      have := Finset.card_filter_add_card_filter_not (s :=
        (Finset.univ : Finset (Fin (2 * n))))
        (p := fun k ↦ isUncrossed k)
      simpa [U, C] using this
    omega
  -- Map each `k ∈ C` to a crossing pair `p k ∈ D.pairCrossingSet` containing `s(e k, e (nxt k))`.
  have hpick : ∀ k : Fin (2 * n), ¬ isUncrossed k →
      ∃ p ∈ D.pairCrossingSet, s(e k, e (nxt k)) ∈ p := by
    intro k hk
    dsimp only [isUncrossed] at hk
    push Not at hk
    obtain ⟨k', _, hcr⟩ := hk
    exact ⟨s(s(e k, e (nxt k)), s(e k', e (nxt k'))),
      ReebDrawing.mem_pairCrossingSet_iff.mpr hcr, by simp⟩
  let P_fin : Finset (Sym2 (Sym2 V)) := (Set.toFinite D.pairCrossingSet).toFinset
  have hP_card : P_fin.card = D.pairCrossingCount := by
    rw [ReebDrawing.pairCrossingCount_eq_ncard, Set.ncard_eq_toFinset_card D.pairCrossingSet
      (Set.toFinite _)]
  have hdouble : C.card ≤ 2 * P_fin.card := by
    -- Each `p ∈ P_fin` has at most `2` edges `k ∈ C` with `s(e k, e (nxt k)) ∈ p`.
    have hfiber : ∀ p ∈ P_fin,
        (C.filter (fun k ↦ s(e k, e (nxt k)) ∈ p)).card ≤ 2 := by
      intro p _
      refine Sym2.ind (fun e₁ e₂ ↦ ?_) p
      have hsub : C.filter (fun k ↦ s(e k, e (nxt k)) ∈ s(e₁, e₂)) ⊆
          (Finset.univ.filter (fun k ↦ s(e k, e (nxt k)) = e₁)) ∪
          (Finset.univ.filter (fun k ↦ s(e k, e (nxt k)) = e₂)) := by
        intro k hk
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_union, Finset.mem_univ,
          true_and] at hk ⊢
        exact hk.2
      have hle1 : ∀ target : Sym2 V,
          (Finset.univ.filter (fun k : Fin (2 * n) ↦ s(e k, e (nxt k)) = target)).card ≤ 1 := by
        intro target
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        exact hedge_inj (ha.2.trans hb.2.symm)
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (by linarith [hle1 e₁, hle1 e₂]))
    have hcover : C ⊆ P_fin.biUnion (fun p ↦ C.filter (fun k ↦ s(e k, e (nxt k)) ∈ p)) := by
      intro k hk
      have hnot : ¬ isUncrossed k := (Finset.mem_filter.mp hk).2
      obtain ⟨p, hp, hmem⟩ := hpick k hnot
      exact Finset.mem_biUnion.mpr ⟨p, (Set.Finite.mem_toFinset _).mpr hp,
        Finset.mem_filter.mpr ⟨hk, hmem⟩⟩
    calc C.card
        ≤ (P_fin.biUnion (fun p ↦ C.filter (fun k ↦ s(e k, e (nxt k)) ∈ p))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ p ∈ P_fin, (C.filter (fun k ↦ s(e k, e (nxt k)) ∈ p)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P_fin, 2 := Finset.sum_le_sum hfiber
      _ = 2 * P_fin.card := by simp [mul_comm]
  have hpc_ge : n - 1 ≤ D.pairCrossingCount := by omega
  exact le_trans (by exact_mod_cast hpc_ge) D.pairCrossingCount_le_crossingCount

/-- **Lemma `lem:bowtiebest` (`main.tex:930-934`)**: the bowtie construction minimizes the crossing
number of any `2n`-vertex alternating cycle Reeb graph (`n ≥ 2`), achieving exact crossing number
`n - 1`. -/
theorem bowtie_optimal {V : Type*} [Finite V] (R : ReebGraph V) {n : ℕ} (hn : 2 ≤ n)
    {b t : ℝ} (hbt : b < t) (e : Fin (2 * n) ≃ V)
    (he : ∀ i j : Fin (2 * n), R.graph.Adj (e i) (e j) ↔
      (i.val + 1) % (2 * n) = j.val ∨ (j.val + 1) % (2 * n) = i.val)
    (hh : ∀ i : Fin (2 * n), R.height (e i) = if i.val % 2 = 0 then t else b) :
    (bowtieDrawing R hn hbt e he hh).crossingCount = R.crossingNumber ∧
    R.crossingNumber = ((n - 1 : ℕ) : ℕ∞) := by
  have hcnt := bowtieDrawing_crossingCount R hn hbt e he hh
  have hle : R.crossingNumber ≤ ((n - 1 : ℕ) : ℕ∞) :=
    hcnt ▸ R.crossingNumber_le (bowtieDrawing R hn hbt e he hh)
  have hge : ((n - 1 : ℕ) : ℕ∞) ≤ R.crossingNumber :=
    R.le_crossingNumber fun D ↦ bowtie_crossingCount_ge R hn hbt e he hh D
  have heq : R.crossingNumber = ((n - 1 : ℕ) : ℕ∞) := le_antisymm hle hge
  exact ⟨hcnt.trans heq.symm, heq⟩

/-- **Formalization Note witness (Case 1, `main.tex:921`)**: for `n = 2` (`2n = 4` vertices), the
literal second-half coordinate formula `x(v_i) = i - n` for `i ∈ {n+1, ..., 2n}` (1-indexed)
assigns both `v_1 = t_1` and `v_3 = t_2` to the exact same point `(1, t)`, failing vertex-placement
injectivity. -/
theorem bowtie_literal_collision_n2 (b t : ℝ) :
    let xLit : Fin 4 → ℝ := fun i ↦
      if i.val < 2 then (i.val : ℝ) + 1 else ((i.val + 1 - 2 : ℕ) : ℝ)
    let hBow : Fin 4 → ℝ := fun i ↦ if i.val % 2 = 0 then t else b
    ¬ Function.Injective (fun i : Fin 4 ↦ (xLit i, hBow i)) := by
  intro xLit hBow hinj
  have hEq : (xLit 0, hBow 0) = (xLit 2, hBow 2) := by
    simp [xLit, hBow]
  exact absurd (hinj hEq) (by decide)

/-- **Formalization Note witness (Case 1, `main.tex:921, 941`)**: for `n = 3` (`2n = 6` vertices),
the literal `x(v_i) = i - n` formula (`x = 1, 2, 3, 1, 2, 3`) IS injective and defines a valid
straight-line Reeb drawing `D_lit` of `C_6`, but `D_lit` has `5` crossings (strictly more than the
optimal `n - 1 = 2` achieved by `bowtieDrawing`, and contrasting with the typo `(6 - 4)/2 = 1` at
`main.tex:941`). -/
theorem bowtie_literal_nonoptimal_n3 :
    let R : ReebGraph (Fin 6) :=
      { graph :=
          { Adj := fun i j ↦ (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val
            symm := ⟨fun _ _ h ↦ h.symm⟩
            loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ }
        height := fun i ↦ if i.val % 2 = 0 then (1 : ℝ) else 0
        height_ne_of_adj := fun {u v} h ↦ by
          fin_cases u <;> fin_cases v <;> simp at h ⊢ }
    ∃ D_lit : ReebDrawing R,
      (∀ i : Fin 6, D_lit.xPos i =
        if i.val < 3 then (i.val : ℝ) + 1 else ((i.val + 1 - 3 : ℕ) : ℝ)) ∧
      D_lit.IsStraightLine ∧ (5 : ℕ∞) ≤ D_lit.crossingCount ∧ R.crossingNumber = (2 : ℕ) := by
  intro R
  let xLit : Fin 6 → ℝ := fun i ↦ if i.val < 3 then (i.val : ℝ) + 1 else ((i.val + 1 - 3 : ℕ) : ℝ)
  have hinj : Function.Injective (fun i : Fin 6 ↦ (xLit i, R.height i)) := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp [xLit, R] at h ⊢ <;> norm_num at h
  have havoid : ∀ ⦃u v : Fin 6⦄ (_ : R.graph.Adj u v) (w : Fin 6),
      R.lo u v < R.height w → R.height w < R.hi u v →
      linearInterp (xLit u) (R.height u) (xLit v) (R.height v) (R.height w) ≠ xLit w := by
    intro u v hadj w hlo hhi _
    fin_cases u <;> fin_cases v <;> simp [R] at hadj <;>
      fin_cases w <;> simp [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, R] at hlo hhi
  let D_lit := ReebDrawing.ofStraightLine R xLit hinj havoid
  have hopt := bowtie_optimal R (n := 3) (by omega) (b := 0) (t := 1) (by norm_num)
    (Equiv.refl _) (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl)
  refine ⟨D_lit, fun i ↦ by simp [D_lit, xLit],
    ReebDrawing.ofStraightLine_isStraightLine R xLit hinj havoid, ?_, hopt.2⟩
  -- Exhibit 5 distinct crossing pairs in `D_lit.pairCrossingSet`!
  -- Edges: e0=(0,1): (1,1)-(2,0); e1=(1,2): (2,0)-(3,1); e2=(2,3): (3,1)-(1,0);
  --        e3=(3,4): (1,0)-(2,1); e4=(4,5): (2,1)-(3,0); e5=(5,0): (3,0)-(1,1).
  -- Crossings: (e0,e3) at (1.5,0.5), (e1,e4) at (2.5,0.5), (e2,e5) at (2,0.5),
  --            (e0,e2) at y=1/3? No: e0(y)=2-y, e2(y)=1+2y → 3y=1, y=1/3!
  --            (e1,e5): e1(y)=2+y, e5(y)=3-2y → 3y=1, y=1/3!
  --            (actually 7 crossings total; 5 distinct pairs suffice to show ≥ 5 > 2!).
  let S5 : Finset (Sym2 (Sym2 (Fin 6))) :=
    { s(s(0, 1), s(3, 4)),
      s(s(1, 2), s(4, 5)),
      s(s(2, 3), s(5, 0)),
      s(s(0, 1), s(2, 3)),
      s(s(1, 2), s(5, 0)) }
  have hS5_card : S5.card = 5 := by decide
  have hmk : ∀ (u₁ v₁ u₂ v₂ : Fin 6) (h₁ : R.graph.Adj u₁ v₁) (h₂ : R.graph.Adj u₂ v₂) (y : ℝ),
      s(u₁, v₁) ≠ s(u₂, v₂) → R.lo u₁ v₁ < y → y < R.hi u₁ v₁ →
      R.lo u₂ v₂ < y → y < R.hi u₂ v₂ →
      linearInterp (xLit u₁) (R.height u₁) (xLit v₁) (R.height v₁) y =
      linearInterp (xLit u₂) (R.height u₂) (xLit v₂) (R.height v₂) y →
      s(s(u₁, v₁), s(u₂, v₂)) ∈ D_lit.pairCrossingSet := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ y hne hl1 hh1 hl2 hh2 hx
    exact ReebDrawing.mem_pairCrossingSet_iff.mpr (D_lit.edgePairCrosses_of_crossesAt
      ((D_lit.edgeCrossesAt_mk_iff h₁ h₂ y).mpr ⟨hne, hl1, hh1, hl2, hh2, by
        simpa [D_lit, ReebDrawing.ofStraightLine_xEdge] using hx⟩))
  have hS5_sub : (S5 : Set (Sym2 (Sym2 (Fin 6)))) ⊆ D_lit.pairCrossingSet := by
    intro p hp
    simp only [Finset.mem_coe, S5, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hmk 0 1 3 4 (by simp [R]) (by simp [R]) (1 / 2) (by decide)
        (by simp [ReebGraph.lo_eq_min, R]) (by simp [ReebGraph.hi_eq_max, R]; norm_num)
        (by simp [ReebGraph.lo_eq_min, R]) (by simp [ReebGraph.hi_eq_max, R]; norm_num)
        (by simp [xLit, R, linearInterp_eq]; norm_num)
    · exact hmk 1 2 4 5 (by simp [R]) (by simp [R]) (1 / 2) (by decide)
        (by simp [ReebGraph.lo_eq_min, R]) (by simp [ReebGraph.hi_eq_max, R]; norm_num)
        (by simp [ReebGraph.lo_eq_min, R]) (by simp [ReebGraph.hi_eq_max, R]; norm_num)
        (by simp [xLit, R, linearInterp_eq]; norm_num)
    · exact hmk 2 3 5 0 (by simp [R]) (by simp [R]) (1 / 2) (by decide)
        (by simp [ReebGraph.lo_eq_min, R]) (by simp [ReebGraph.hi_eq_max, R]; norm_num)
        (by simp [ReebGraph.lo_eq_min, R]) (by simp [ReebGraph.hi_eq_max, R]; norm_num)
        (by simp [xLit, R, linearInterp_eq]; norm_num)
    · exact hmk 0 1 2 3 (by simp [R]) (by simp [R]) (1 / 3) (by decide)
        (by simp [ReebGraph.lo_eq_min, R]) (by simp [ReebGraph.hi_eq_max, R]; norm_num)
        (by simp [ReebGraph.lo_eq_min, R]) (by simp [ReebGraph.hi_eq_max, R]; norm_num)
        (by simp [xLit, R, linearInterp_eq]; norm_num)
    · exact hmk 1 2 5 0 (by simp [R]) (by simp [R]) (1 / 3) (by decide)
        (by simp [ReebGraph.lo_eq_min, R]) (by simp [ReebGraph.hi_eq_max, R]; norm_num)
        (by simp [ReebGraph.lo_eq_min, R]) (by simp [ReebGraph.hi_eq_max, R]; norm_num)
        (by simp [xLit, R, linearInterp_eq]; norm_num)
  have h5 : 5 ≤ D_lit.pairCrossingCount := by
    rw [ReebDrawing.pairCrossingCount_eq_ncard]
    have h1 := Set.ncard_le_ncard hS5_sub (Set.toFinite _)
    rwa [Set.ncard_coe_finset, hS5_card] at h1
  exact le_trans (by exact_mod_cast h5) D_lit.pairCrossingCount_le_crossingCount

end

end Papers.arxiv_2504_21329
