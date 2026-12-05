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

public import Papers.arxiv_2504_21329.NPHardnessGeneric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward Direction of the OLA-to-RGCN Reduction & Extension-Cord Counterexample (Section 4.2)

This module proves the forward direction (`ola_implies_rgcn`, corresponding to Lemma
`lem:G-implies-H`, `main.tex:668-671`) of the polynomial-time reduction `olaToRGCN`: given a
linear arrangement `f` of `G` with `olaCost G.induced f ≤ k`, the brick-wall gadget
`rgcnMainReebGraph G k` admits a straight-line Reeb drawing with strictly fewer than
`2 * rgcnW n * k + n^4 + 1` crossings.

## Main definitions

* `rgcnColIdx`, `rgcnColPos`: bundle/column recovery and straight-line `x`-coordinate placement.

## Main results

* `rgcn_vertEdge_no_sameCol_between`, `rgcn_vertEdge_disjoint_open`: vertical edges on each column
  partition the column without intermediate same-column vertices or overlaps.
* `ola_implies_rgcn`: Lemma `lem:G-implies-H` (`main.tex:668-671`).
-/

open Cslib.Complexity

namespace Papers.arxiv_2504_21329

public section

/-! ### Bundle/Column Recovery and Placement Map -/

/-- Recovers the `(bundle, column)` pair `(u, c)` of any vertex ID `w` in the brick-wall gadget
`rgcnMainReebGraph G k`. -/
@[expose] def rgcnColIdx (n : ℕ) (w : ℕ) : ℕ × ℕ :=
  let C := rgcnC n
  if w < rgcnBotWallBase n then
    (w / C, w % C)
  else if w < rgcnPortBase n then
    let idx := w - rgcnBotWallBase n
    ((idx / C) % n, idx % C)
  else if w < rgcnTopWallBase n then
    let d := w - rgcnPortBase n
    let q := d / 2
    if d % 2 = 0 then (q / n, rgcnW n + q % n)
    else (q % n, rgcnW n + q / n)
  else if w < rgcnTopLeafBase n then
    let idx := w - rgcnTopWallBase n
    ((idx / C) % n, idx % C)
  else
    let idx := w - rgcnTopLeafBase n
    (idx / C, idx % C)

/-- Integer `x`-coordinate `pos u * (C + 1) + c` assigned to vertex ID `w` from a bundle ordering
`pos : ℕ → ℕ`. -/
@[expose] def rgcnColPos (n : ℕ) (pos : ℕ → ℕ) (w : ℕ) : ℕ :=
  let uc := rgcnColIdx n w
  pos uc.1 * (rgcnC n + 1) + uc.2

/-- Helper for Euclidean division `(q * d + r) / d = q` when `r < d`. -/
private theorem mul_add_div_eq {q d r : ℕ} (hr : r < d) : (q * d + r) / d = q := by
  have hd : 0 < d := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]

/-- Helper for Euclidean remainder `(q * d + r) % d = r` when `r < d`. -/
private theorem mul_add_mod_eq {q d r : ℕ} (hr : r < d) : (q * d + r) % d = r := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]

theorem rgcnColIdx_idBotLeaf {n u c : ℕ} (hu : u < n) (hc : c < rgcnC n) :
    rgcnColIdx n (idBotLeaf n u c) = (u, c) := by
  have hlt := idBotLeaf_lt hu hc
  unfold rgcnColIdx
  simp only [hlt, ↓reduceIte]
  simp only [idBotLeaf_eq]
  exact Prod.ext (mul_add_div_eq hc) (mul_add_mod_eq hc)

theorem rgcnColIdx_idBotWall {n r s u c : ℕ} (hr : r < rgcnR n) (hs : s < 2)
    (hu : u < n) (hc : c < rgcnC n) :
    rgcnColIdx n (idBotWall n r s u c) = (u, c) := by
  have ⟨hlo, hhi⟩ := idBotWall_bounds hr hs hu hc
  unfold rgcnColIdx
  simp only [not_lt.mpr hlo, hhi, ↓reduceIte]
  have hsub : idBotWall n r s u c - rgcnBotWallBase n = ((r * 2 + s) * n + u) * rgcnC n + c := by
    simp only [idBotWall_eq]; omega
  rw [hsub, mul_add_div_eq hc, mul_add_mod_eq hc, mul_add_mod_eq hu]

theorem rgcnColIdx_idBotWallBot {n r u c : ℕ} (hn : 2 ≤ n) (hr : r < rgcnR n)
    (hu : u < n) (hc : c < rgcnC n) : rgcnColIdx n (idBotWallBot n r u c) = (u, c) := by
  simp only [idBotWallBot_eq]; split_ifs with hc0
  · subst hc0
    exact rgcnColIdx_idBotWall hr (by omega) hu (by have := (rgcn_params_pos hn).2.2.1; omega)
  · exact rgcnColIdx_idBotWall hr (by omega) hu hc

theorem rgcnColIdx_idBotWallTop {n r u c : ℕ} (hr : r < rgcnR n)
    (hu : u < n) (hc : c < rgcnC n) : rgcnColIdx n (idBotWallTop n r u c) = (u, c) := by
  simp only [idBotWallTop_eq]; split_ifs <;> exact rgcnColIdx_idBotWall hr (by omega) hu hc

theorem rgcnColIdx_idPort {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    rgcnColIdx n (idPort n u v) = (u, rgcnW n + v) := by
  have ⟨hlo, hhi⟩ := idPort_bounds hu hv
  have hbo := rgcn_band_order n
  unfold rgcnColIdx
  simp only [not_lt.mpr (le_trans hbo.1 hlo), not_lt.mpr hlo, hhi, ↓reduceIte]
  simp only [idPort_eq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have hsub : rgcnPortBase n + 2 * (u * n + v) - rgcnPortBase n = 2 * (u * n + v) := by omega
    rw [hsub]
    have hmod2 : (2 * (u * n + v)) % 2 = 0 := by omega
    have hdiv2 : (2 * (u * n + v)) / 2 = u * n + v := by omega
    simp only [hmod2, ↓reduceIte, hdiv2]
    rw [mul_add_div_eq hv, mul_add_mod_eq hv]
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    have hsub : rgcnPortBase n + (2 * (v * n + u) + 1) - rgcnPortBase n =
        2 * (v * n + u) + 1 := by omega
    rw [hsub]
    have hmod2 : (2 * (v * n + u) + 1) % 2 ≠ 0 := by omega
    have hdiv2 : (2 * (v * n + u) + 1) / 2 = v * n + u := by omega
    simp only [hmod2, ↓reduceIte, hdiv2]
    rw [mul_add_div_eq hu, mul_add_mod_eq hu]

theorem rgcnColIdx_idTopWall {n r s u c : ℕ} (hr : r < rgcnR n) (hs : s < 2)
    (hu : u < n) (hc : c < rgcnC n) :
    rgcnColIdx n (idTopWall n r s u c) = (u, c) := by
  have ⟨hlo, hhi⟩ := idTopWall_bounds hr hs hu hc
  have hbo := rgcn_band_order n
  unfold rgcnColIdx
  simp only [not_lt.mpr (le_trans hbo.1 (le_trans hbo.2.1 hlo)),
    not_lt.mpr (le_trans hbo.2.1 hlo), not_lt.mpr hlo, hhi, ↓reduceIte]
  have hsub : idTopWall n r s u c - rgcnTopWallBase n = ((r * 2 + s) * n + u) * rgcnC n + c := by
    simp only [idTopWall_eq]; omega
  rw [hsub, mul_add_div_eq hc, mul_add_mod_eq hc, mul_add_mod_eq hu]

theorem rgcnColIdx_idTopWallBot {n r u c : ℕ} (hn : 2 ≤ n) (hr : r < rgcnR n)
    (hu : u < n) (hc : c < rgcnC n) : rgcnColIdx n (idTopWallBot n r u c) = (u, c) := by
  simp only [idTopWallBot_eq]; split_ifs with hc0
  · subst hc0
    exact rgcnColIdx_idTopWall hr (by omega) hu (by have := (rgcn_params_pos hn).2.2.1; omega)
  · exact rgcnColIdx_idTopWall hr (by omega) hu hc

theorem rgcnColIdx_idTopWallTop {n r u c : ℕ} (hr : r < rgcnR n)
    (hu : u < n) (hc : c < rgcnC n) : rgcnColIdx n (idTopWallTop n r u c) = (u, c) := by
  simp only [idTopWallTop_eq]; split_ifs <;> exact rgcnColIdx_idTopWall hr (by omega) hu hc

theorem rgcnColIdx_idTopLeaf {n u c : ℕ} (hc : c < rgcnC n) :
    rgcnColIdx n (idTopLeaf n u c) = (u, c) := by
  have hge : rgcnTopLeafBase n ≤ idTopLeaf n u c := idTopLeaf_ge
  have hbo := rgcn_band_order n
  unfold rgcnColIdx
  simp only [not_lt.mpr (le_trans hbo.1 (le_trans hbo.2.1 (le_trans hbo.2.2 hge))),
    not_lt.mpr (le_trans hbo.2.1 (le_trans hbo.2.2 hge)),
    not_lt.mpr (le_trans hbo.2.2 hge), not_lt.mpr hge, ↓reduceIte]
  have hsub : idTopLeaf n u c - rgcnTopLeafBase n = u * rgcnC n + c := by
    simp only [idTopLeaf_eq]; omega
  rw [hsub, mul_add_div_eq hc, mul_add_mod_eq hc]

/-- Every vertex in `rgcnVertices G` has `rgcnColIdx` inside `Fin n × Fin (rgcnC n)`. -/
theorem rgcnColIdx_bounds {G : Cslib.Complexity.Graph} (hn : 2 ≤ G.distinctVertices.length)
    {w : ℕ} (hw : w ∈ rgcnVertices G) :
    (rgcnColIdx G.distinctVertices.length w).1 < G.distinctVertices.length ∧
    (rgcnColIdx G.distinctVertices.length w).2 < rgcnC G.distinctVertices.length := by
  have ⟨_, hWnC, _, _⟩ := rgcn_params_pos hn
  rcases mem_rgcnVertices_cases hn hw with
    ⟨u, hu, c, hc, rfl⟩ | ⟨r, hr, s, hs, u, hu, c, hc, _, rfl⟩ |
    ⟨u, hu, v, hv, hadj, rfl⟩ | ⟨r, hr, s, hs, u, hu, c, hc, _, rfl⟩ |
    ⟨u, hu, c, hc, rfl⟩
  · rw [rgcnColIdx_idBotLeaf hu hc]; exact ⟨hu, hc⟩
  · rw [rgcnColIdx_idBotWall hr hs hu hc]; exact ⟨hu, hc⟩
  · have hne : u ≠ v := by
      simp only [graphAdjIdx_eq, Bool.and_eq_true, decide_eq_true_eq] at hadj; exact hadj.1
    rw [rgcnColIdx_idPort hu hv hne]; exact ⟨hu, by omega⟩
  · rw [rgcnColIdx_idTopWall hr hs hu hc]; exact ⟨hu, hc⟩
  · rw [rgcnColIdx_idTopLeaf hc]; exact ⟨hu, hc⟩

/-- Injectivity of `(u, c) ↦ pos u * (C + 1) + c` when `pos` is injective on `< n`. -/
theorem rgcnColPos_inj_of_pos_inj {n : ℕ} {pos : ℕ → ℕ}
    (hpos_inj : ∀ u₁ < n, ∀ u₂ < n, pos u₁ = pos u₂ → u₁ = u₂)
    {u₁ c₁ u₂ c₂ : ℕ} (hu₁ : u₁ < n) (hc₁ : c₁ < rgcnC n)
    (hu₂ : u₂ < n) (hc₂ : c₂ < rgcnC n)
    (heq : pos u₁ * (rgcnC n + 1) + c₁ = pos u₂ * (rgcnC n + 1) + c₂) :
    u₁ = u₂ ∧ c₁ = c₂ := by
  have hp : pos u₁ = pos u₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  exact ⟨hpos_inj u₁ hu₁ u₂ hu₂ hp, by rw [hp] at heq; omega⟩

/-! ### Edge Classification and Column Non-Overlap -/

/-- Exact 3-way classification of every directed edge `(a, b) ∈ rgcnEdges G` into:
(1) vertical column edge (`rgcnColIdx n a = rgcnColIdx n b`),
(2) bottom- or top-wall rung edge connecting `(u, c + 1)` to `(u, c)`, or
(3) horizontal bridge edge `(idPort n u v, idPort n v u)` with `u < v` and `graphAdjIdx G u v`. -/
theorem rgcnEdges_three_types {G : Cslib.Complexity.Graph} (hn : 2 ≤ G.distinctVertices.length)
    {a b : ℕ} (hab : (a, b) ∈ rgcnEdges G) :
    (rgcnColIdx G.distinctVertices.length a = rgcnColIdx G.distinctVertices.length b) ∨
    (∃ r < rgcnR G.distinctVertices.length, ∃ u < G.distinctVertices.length,
      ∃ c, c + 1 < rgcnC G.distinctVertices.length ∧
      ((a = idBotWall G.distinctVertices.length r 0 u (c + 1) ∧
        b = idBotWall G.distinctVertices.length r 1 u c) ∨
       (a = idTopWall G.distinctVertices.length r 0 u (c + 1) ∧
        b = idTopWall G.distinctVertices.length r 1 u c))) ∨
    (∃ u < G.distinctVertices.length, ∃ v < G.distinctVertices.length,
      u < v ∧ graphAdjIdx G u v = true ∧
      a = idPort G.distinctVertices.length u v ∧ b = idPort G.distinctVertices.length v u) := by
  have ⟨_, _, _, hR1⟩ := rgcn_params_pos hn
  rw [rgcnEdges_mem_iff] at hab
  rcases hab with ⟨u, hu, c, hc, rfl, rfl⟩ | ⟨r, hr, u, hu, c, hc, h | h⟩ |
    ⟨r, hr, u, hu, c, hc, rfl, rfl⟩ | ⟨u, hu, c, hc, h | h⟩ |
    ⟨u, hu, v, hv, huv, hadj, rfl, rfl⟩ | ⟨r, hr, u, hu, c, hc, h | h⟩ |
    ⟨r, hr, u, hu, c, hc, rfl, rfl⟩ | ⟨u, hu, c, hc, rfl, rfl⟩
  · left; rw [rgcnColIdx_idBotLeaf hu hc, rgcnColIdx_idBotWallBot hn (by omega) hu hc]
  · rcases h with ⟨_, _, rfl, rfl⟩
    left; rw [rgcnColIdx_idBotWall hr (by omega) hu hc, rgcnColIdx_idBotWall hr (by omega) hu hc]
  · rcases h with ⟨hc1, rfl, rfl⟩
    right; left; exact ⟨r, hr, u, hu, c, hc1, Or.inl ⟨rfl, rfl⟩⟩
  · left
    rw [rgcnColIdx_idBotWallTop (by omega) hu hc, rgcnColIdx_idBotWallBot hn (by omega) hu hc]
  · rcases h with ⟨hWc, hcWn, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hne : u ≠ c - rgcnW G.distinctVertices.length := by
        simp only [graphAdjIdx_eq, Bool.and_eq_true, decide_eq_true_eq] at hadj; exact hadj.1
      left
      rw [rgcnColIdx_idBotWallTop (by omega) hu hc, rgcnColIdx_idPort hu (by omega) hne]
      exact Prod.ext rfl (by omega)
    · have hne : u ≠ c - rgcnW G.distinctVertices.length := by
        simp only [graphAdjIdx_eq, Bool.and_eq_true, decide_eq_true_eq] at hadj; exact hadj.1
      left
      rw [rgcnColIdx_idPort hu (by omega) hne, rgcnColIdx_idTopWallBot hn (by omega) hu hc]
      exact Prod.ext rfl (by omega)
  · rcases h with ⟨_, rfl, rfl⟩
    left
    rw [rgcnColIdx_idBotWallTop (by omega) hu hc, rgcnColIdx_idTopWallBot hn (by omega) hu hc]
  · right; right; exact ⟨u, hu, v, hv, huv, hadj, rfl, rfl⟩
  · rcases h with ⟨_, _, rfl, rfl⟩
    left; rw [rgcnColIdx_idTopWall hr (by omega) hu hc, rgcnColIdx_idTopWall hr (by omega) hu hc]
  · rcases h with ⟨hc1, rfl, rfl⟩
    right; left; exact ⟨r, hr, u, hu, c, hc1, Or.inr ⟨rfl, rfl⟩⟩
  · left
    rw [rgcnColIdx_idTopWallTop (by omega) hu hc, rgcnColIdx_idTopWallBot hn (by omega) hu hc]
  · left; rw [rgcnColIdx_idTopWallTop (by omega) hu hc, rgcnColIdx_idTopLeaf hc]

private theorem idBotWall_le_of_le {n r₁ s₁ r₂ s₂ u c : ℕ}
    (h : r₁ * 2 + s₁ ≤ r₂ * 2 + s₂) : idBotWall n r₁ s₁ u c ≤ idBotWall n r₂ s₂ u c := by
  simp only [idBotWall_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right (rgcnC n)
    (Nat.add_le_add_right (Nat.mul_le_mul_right n h) u)) _) c

private theorem idTopWall_le_of_le {n r₁ s₁ r₂ s₂ u c : ℕ}
    (h : r₁ * 2 + s₁ ≤ r₂ * 2 + s₂) : idTopWall n r₁ s₁ u c ≤ idTopWall n r₂ s₂ u c := by
  simp only [idTopWall_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right (rgcnC n)
    (Nat.add_le_add_right (Nat.mul_le_mul_right n h) u)) _) c

private theorem idBotWall_lt_of_lt {n r₁ s₁ r₂ s₂ u c₁ c₂ : ℕ} (hn : 1 ≤ n)
    (h : r₁ * 2 + s₁ < r₂ * 2 + s₂) (hc₁ : c₁ < rgcnC n) :
    idBotWall n r₁ s₁ u c₁ < idBotWall n r₂ s₂ u c₂ := by
  simp only [idBotWall_eq]
  have h1 : (r₁ * 2 + s₁) * n + u + 1 ≤ (r₂ * 2 + s₂) * n + u := by
    have := Nat.mul_le_mul_right n h; rw [Nat.succ_mul] at this; omega
  have h2 := Nat.mul_le_mul_right (rgcnC n) h1; rw [Nat.succ_mul] at h2; omega

private theorem idTopWall_lt_of_lt {n r₁ s₁ r₂ s₂ u c₁ c₂ : ℕ} (hn : 1 ≤ n)
    (h : r₁ * 2 + s₁ < r₂ * 2 + s₂) (hc₁ : c₁ < rgcnC n) :
    idTopWall n r₁ s₁ u c₁ < idTopWall n r₂ s₂ u c₂ := by
  simp only [idTopWall_eq]
  have h1 : (r₁ * 2 + s₁) * n + u + 1 ≤ (r₂ * 2 + s₂) * n + u := by
    have := Nat.mul_le_mul_right n h; rw [Nat.succ_mul] at this; omega
  have h2 := Nat.mul_le_mul_right (rgcnC n) h1; rw [Nat.succ_mul] at h2; omega

/-- No vertex `w ∈ rgcnVertices G` on the same column `(u, c)` as a vertical edge `(a, b)` lies
strictly between `a` and `b`. -/
theorem rgcn_vertEdge_no_sameCol_between {G : Cslib.Complexity.Graph}
    (hn : 2 ≤ G.distinctVertices.length) {a b w : ℕ}
    (hab : (a, b) ∈ rgcnEdges G)
    (hvert : rgcnColIdx G.distinctVertices.length a = rgcnColIdx G.distinctVertices.length b)
    (hw : w ∈ rgcnVertices G)
    (hcolw : rgcnColIdx G.distinctVertices.length w = rgcnColIdx G.distinctVertices.length a)
    (hlo : a < w) (hhi : w < b) : False := by
  have ⟨hW1, hWnC, hC4, hR1⟩ := rgcn_params_pos hn
  have ⟨hbo1, hbo2, hbo3⟩ := rgcn_band_order G.distinctVertices.length
  rw [rgcnEdges_mem_iff] at hab
  rcases hab with ⟨u, hu, c, hc, rfl, rfl⟩ | ⟨r, hr, u, hu, c, hc, h | h⟩ |
    ⟨r, hr, u, hu, c, hc, rfl, rfl⟩ | ⟨u, hu, c, hc, h | h⟩ |
    ⟨u, hu, v, hv, huv, hadj, rfl, rfl⟩ | ⟨r, hr, u, hu, c, hc, h | h⟩ |
    ⟨r, hr, u, hu, c, hc, rfl, rfl⟩ | ⟨u, hu, c, hc, rfl, rfl⟩
  · -- Family 1: `(idBotLeaf n u c, idBotWallBot n 0 u c)`
    rw [rgcnColIdx_idBotLeaf hu hc] at hcolw
    rcases mem_rgcnVertices_cases hn hw with
      ⟨u', hu', c', hc', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', hact, rfl⟩ |
      ⟨u', hu', v', hv', hadj', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', _, rfl⟩ |
      ⟨u', hu', c', hc', rfl⟩
    · rw [rgcnColIdx_idBotLeaf hu' hc'] at hcolw
      rcases Prod.mk.inj hcolw with ⟨rfl, rfl⟩; omega
    · rw [rgcnColIdx_idBotWall hr' hs' hu' hc'] at hcolw
      rcases Prod.mk.inj hcolw with ⟨rfl, rfl⟩
      simp only [idBotWallBot_eq] at hhi
      split_ifs at hhi with hc0
      · subst hc0
        rcases hact with ⟨_, hgt⟩ | ⟨rfl, _⟩
        · omega
        · have := idBotWall_le_of_le (n := G.distinctVertices.length) (r₁ := 0) (s₁ := 1)
            (r₂ := r') (s₂ := 1) (u := u') (c := 0) (by omega); omega
      · have := idBotWall_le_of_le (n := G.distinctVertices.length) (r₁ := 0) (s₁ := 0)
          (r₂ := r') (s₂ := s') (u := u') (c := c') (by omega); omega
    · have := (idBotWallBot_bounds (r := 0) hn (by omega) hu hc).2
      have := (idPort_bounds hu' hv').1; omega
    · have := (idBotWallBot_bounds (r := 0) hn (by omega) hu hc).2
      have := (idTopWall_bounds hr' hs' hu' hc').1; omega
    · have := (idBotWallBot_bounds (r := 0) hn (by omega) hu hc).2
      have := idTopLeaf_ge (n := G.distinctVertices.length) (u := u') (c := c'); omega
  · -- Family 2a: `(idBotWall n r 0 u c, idBotWall n r 1 u c)`
    rcases h with ⟨hc0, hc1, rfl, rfl⟩
    rw [rgcnColIdx_idBotWall hr (by omega) hu hc] at hcolw
    rcases mem_rgcnVertices_cases hn hw with
      ⟨u', hu', c', hc', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', _, rfl⟩ |
      ⟨u', hu', v', hv', _, rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', _, rfl⟩ |
      ⟨u', hu', c', hc', rfl⟩
    · have := idBotLeaf_lt hu' hc'
      have := (idBotWall_bounds (s := 0) hr (by omega) hu hc).1; omega
    · rw [rgcnColIdx_idBotWall hr' hs' hu' hc'] at hcolw
      rcases Prod.mk.inj hcolw with ⟨rfl, rfl⟩
      rcases lt_or_ge (r' * 2 + s') (r * 2 + 1) with h1 | h2
      · have := idBotWall_le_of_le (n := G.distinctVertices.length) (r₁ := r') (s₁ := s')
          (r₂ := r) (s₂ := 0) (u := u') (c := c') (by omega); omega
      · have := idBotWall_le_of_le (n := G.distinctVertices.length) (r₁ := r) (s₁ := 1)
          (r₂ := r') (s₂ := s') (u := u') (c := c') h2; omega
    · have := (idBotWall_bounds (s := 1) hr (by omega) hu hc).2
      have := (idPort_bounds hu' hv').1; omega
    · have := (idBotWall_bounds (s := 1) hr (by omega) hu hc).2
      have := (idTopWall_bounds hr' hs' hu' hc').1; omega
    · have := (idBotWall_bounds (s := 1) hr (by omega) hu hc).2
      have := idTopLeaf_ge (n := G.distinctVertices.length) (u := u') (c := c'); omega
  · -- Family 2b (rung): contradicts `hvert`
    rcases h with ⟨hc1, rfl, rfl⟩
    rw [rgcnColIdx_idBotWall hr (by omega) hu hc1,
      rgcnColIdx_idBotWall hr (by omega) hu hc] at hvert
    have := (Prod.mk.inj hvert).2; omega
  · -- Family 3: `(idBotWallTop n r u c, idBotWallBot n (r + 1) u c)`
    rw [rgcnColIdx_idBotWallTop (by omega) hu hc] at hcolw
    rcases mem_rgcnVertices_cases hn hw with
      ⟨u', hu', c', hc', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', hact, rfl⟩ |
      ⟨u', hu', v', hv', _, rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', _, rfl⟩ |
      ⟨u', hu', c', hc', rfl⟩
    · have := idBotLeaf_lt hu' hc'
      have := (idBotWallTop_bounds (r := r) (by omega) hu hc).1; omega
    · rw [rgcnColIdx_idBotWall hr' hs' hu' hc'] at hcolw
      rcases Prod.mk.inj hcolw with ⟨rfl, rfl⟩
      simp only [idBotWallTop_eq] at hlo; simp only [idBotWallBot_eq] at hhi
      rcases lt_or_ge r' (r + 1) with hle | hge
      · split_ifs at hlo with hc1
        · have := idBotWall_le_of_le (n := G.distinctVertices.length) (r₁ := r') (s₁ := s')
            (r₂ := r) (s₂ := 1) (u := u') (c := c') (by omega); omega
        · rcases eq_or_lt_of_le (show r' ≤ r by omega) with rfl | hlt
          · rcases hact with ⟨rfl, _⟩ | ⟨_, hlt1⟩ <;> omega
          · have := idBotWall_le_of_le (n := G.distinctVertices.length) (r₁ := r') (s₁ := s')
              (r₂ := r) (s₂ := 0) (u := u') (c := c') (by omega); omega
      · split_ifs at hhi with hc0
        · subst hc0
          rcases eq_or_lt_of_le hge with rfl | hgt
          · rcases hact with ⟨_, h0⟩ | ⟨rfl, _⟩ <;> omega
          · have := idBotWall_le_of_le (n := G.distinctVertices.length) (r₁ := r + 1) (s₁ := 1)
              (r₂ := r') (s₂ := s') (u := u') (c := 0) (by omega); omega
        · have := idBotWall_le_of_le (n := G.distinctVertices.length) (r₁ := r + 1) (s₁ := 0)
            (r₂ := r') (s₂ := s') (u := u') (c := c') (by omega); omega
    · have := (idBotWallBot_bounds (r := r + 1) hn (by omega) hu hc).2
      have := (idPort_bounds hu' hv').1; omega
    · have := (idBotWallBot_bounds (r := r + 1) hn (by omega) hu hc).2
      have := (idTopWall_bounds hr' hs' hu' hc').1; omega
    · have := (idBotWallBot_bounds (r := r + 1) hn (by omega) hu hc).2
      have := idTopLeaf_ge (n := G.distinctVertices.length) (u := u') (c := c'); omega
  · -- Family 4a/4b: split midCol through `port(u, c - W)`
    rcases h with ⟨hWc, hcWn, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [rgcnColIdx_idBotWallTop (by omega) hu hc] at hcolw
      rcases mem_rgcnVertices_cases hn hw with
        ⟨u', hu', c', hc', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', hact, rfl⟩ |
        ⟨u', hu', v', hv', hadj', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', _, rfl⟩ |
        ⟨u', hu', c', hc', rfl⟩
      · have := idBotLeaf_lt hu' hc'
        have := (idBotWallTop_bounds (r := rgcnR G.distinctVertices.length - 1) (by omega) hu hc).1
        omega
      · rw [rgcnColIdx_idBotWall hr' hs' hu' hc'] at hcolw
        rcases Prod.mk.inj hcolw with ⟨rfl, rfl⟩
        simp only [idBotWallTop_eq] at hlo
        split_ifs at hlo with hc1
        · have := idBotWall_le_of_le (n := G.distinctVertices.length) (r₁ := r') (s₁ := s')
            (r₂ := rgcnR G.distinctVertices.length - 1) (s₂ := 1) (u := u') (c := c') (by omega)
          omega
        · omega
      · have hne' : u' ≠ v' := by
          simp only [graphAdjIdx_eq, Bool.and_eq_true, decide_eq_true_eq] at hadj'; exact hadj'.1
        rw [rgcnColIdx_idPort hu' hv' hne'] at hcolw
        rcases Prod.mk.inj hcolw with ⟨rfl, hcw⟩
        have hv_eq : v' = c - rgcnW G.distinctVertices.length := by omega
        subst hv_eq; omega
      · have := (idPort_bounds (v := c - rgcnW G.distinctVertices.length) hu (by omega)).2
        have := (idTopWall_bounds hr' hs' hu' hc').1; omega
      · have := (idPort_bounds (v := c - rgcnW G.distinctVertices.length) hu (by omega)).2
        have := idTopLeaf_ge (n := G.distinctVertices.length) (u := u') (c := c'); omega
    · have hne : u ≠ c - rgcnW G.distinctVertices.length := by
        simp only [graphAdjIdx_eq, Bool.and_eq_true, decide_eq_true_eq] at hadj; exact hadj.1
      rw [rgcnColIdx_idPort hu (by omega) hne] at hcolw
      rcases mem_rgcnVertices_cases hn hw with
        ⟨u', hu', c', hc', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', _, rfl⟩ |
        ⟨u', hu', v', hv', hadj', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', hact, rfl⟩ |
        ⟨u', hu', c', hc', rfl⟩
      · have := idBotLeaf_lt hu' hc'
        have := (idPort_bounds (v := c - rgcnW G.distinctVertices.length) hu (by omega)).1; omega
      · have := (idBotWall_bounds hr' hs' hu' hc').2
        have := (idPort_bounds (v := c - rgcnW G.distinctVertices.length) hu (by omega)).1; omega
      · have hne' : u' ≠ v' := by
          simp only [graphAdjIdx_eq, Bool.and_eq_true, decide_eq_true_eq] at hadj'; exact hadj'.1
        rw [rgcnColIdx_idPort hu' hv' hne'] at hcolw
        rcases Prod.mk.inj hcolw with ⟨rfl, hcw⟩
        have hv_eq : v' = c - rgcnW G.distinctVertices.length := by omega
        subst hv_eq; omega
      · rw [rgcnColIdx_idTopWall hr' hs' hu' hc'] at hcolw
        rcases Prod.mk.inj hcolw with ⟨rfl, hcw⟩
        have hc_eq : c' = c := by omega
        subst hc_eq
        simp only [idTopWallBot_eq] at hhi
        split_ifs at hhi with hc0
        · omega
        · have := idTopWall_le_of_le (n := G.distinctVertices.length) (r₁ := 0) (s₁ := 0)
            (r₂ := r') (s₂ := s') (u := u') (c := c') (by omega); omega
      · have := (idTopWallBot_bounds (r := 0) hn (by omega) hu hc).2
        have := idTopLeaf_ge (n := G.distinctVertices.length) (u := u') (c := c'); omega
  · -- Family 4c: straight-through midCol
    rcases h with ⟨hnot, rfl, rfl⟩
    rw [rgcnColIdx_idBotWallTop (by omega) hu hc] at hcolw
    rcases mem_rgcnVertices_cases hn hw with
      ⟨u', hu', c', hc', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', hact, rfl⟩ |
      ⟨u', hu', v', hv', hadj', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', hact, rfl⟩ |
      ⟨u', hu', c', hc', rfl⟩
    · have := idBotLeaf_lt hu' hc'
      have := (idBotWallTop_bounds (r := rgcnR G.distinctVertices.length - 1) (by omega) hu hc).1
      omega
    · rw [rgcnColIdx_idBotWall hr' hs' hu' hc'] at hcolw
      rcases Prod.mk.inj hcolw with ⟨rfl, rfl⟩
      simp only [idBotWallTop_eq] at hlo
      split_ifs at hlo with hc1
      · have := idBotWall_le_of_le (n := G.distinctVertices.length) (r₁ := r') (s₁ := s')
          (r₂ := rgcnR G.distinctVertices.length - 1) (s₂ := 1) (u := u') (c := c') (by omega)
        omega
      · rcases eq_or_lt_of_le (show r' ≤ rgcnR G.distinctVertices.length - 1 by omega) with
          rfl | hlt
        · rcases hact with ⟨rfl, _⟩ | ⟨_, hlt1⟩ <;> omega
        · have := idBotWall_le_of_le (n := G.distinctVertices.length) (r₁ := r') (s₁ := s')
            (r₂ := rgcnR G.distinctVertices.length - 1) (s₂ := 0) (u := u') (c := c') (by omega)
          omega
    · have hne' : u' ≠ v' := by
        simp only [graphAdjIdx_eq, Bool.and_eq_true, decide_eq_true_eq] at hadj'; exact hadj'.1
      rw [rgcnColIdx_idPort hu' hv' hne'] at hcolw
      rcases Prod.mk.inj hcolw with ⟨rfl, hcw⟩
      have hv_eq : c - rgcnW G.distinctVertices.length = v' := by omega
      exact hnot ⟨by omega, by omega, by rw [hv_eq]; exact hadj'⟩
    · rw [rgcnColIdx_idTopWall hr' hs' hu' hc'] at hcolw
      rcases Prod.mk.inj hcolw with ⟨rfl, rfl⟩
      simp only [idTopWallBot_eq] at hhi
      split_ifs at hhi with hc0
      · subst hc0
        rcases eq_or_ne r' 0 with rfl | hne0
        · rcases hact with ⟨_, h0⟩ | ⟨rfl, _⟩ <;> omega
        · have := idTopWall_le_of_le (n := G.distinctVertices.length) (r₁ := 0) (s₁ := 1)
            (r₂ := r') (s₂ := s') (u := u') (c := 0) (by omega); omega
      · have := idTopWall_le_of_le (n := G.distinctVertices.length) (r₁ := 0) (s₁ := 0)
          (r₂ := r') (s₂ := s') (u := u') (c := c') (by omega); omega
    · have := (idTopWallBot_bounds (r := 0) hn (by omega) hu hc).2
      have := idTopLeaf_ge (n := G.distinctVertices.length) (u := u') (c := c'); omega
  · -- Family 5 (bridge): contradicts `hvert`
    rw [rgcnColIdx_idPort hu hv huv.ne, rgcnColIdx_idPort hv hu huv.ne'] at hvert
    have := (Prod.mk.inj hvert).1; omega
  · -- Family 6a: `(idTopWall n r 0 u c, idTopWall n r 1 u c)`
    rcases h with ⟨hc0, hc1, rfl, rfl⟩
    rw [rgcnColIdx_idTopWall hr (by omega) hu hc] at hcolw
    rcases mem_rgcnVertices_cases hn hw with
      ⟨u', hu', c', hc', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', _, rfl⟩ |
      ⟨u', hu', v', hv', _, rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', _, rfl⟩ |
      ⟨u', hu', c', hc', rfl⟩
    · have := idBotLeaf_lt hu' hc'
      have := (idTopWall_bounds (s := 0) hr (by omega) hu hc).1; omega
    · have := (idBotWall_bounds hr' hs' hu' hc').2
      have := (idTopWall_bounds (s := 0) hr (by omega) hu hc).1; omega
    · have := (idPort_bounds hu' hv').2
      have := (idTopWall_bounds (s := 0) hr (by omega) hu hc).1; omega
    · rw [rgcnColIdx_idTopWall hr' hs' hu' hc'] at hcolw
      rcases Prod.mk.inj hcolw with ⟨rfl, rfl⟩
      rcases lt_or_ge (r' * 2 + s') (r * 2 + 1) with h1 | h2
      · have := idTopWall_le_of_le (n := G.distinctVertices.length) (r₁ := r') (s₁ := s')
          (r₂ := r) (s₂ := 0) (u := u') (c := c') (by omega); omega
      · have := idTopWall_le_of_le (n := G.distinctVertices.length) (r₁ := r) (s₁ := 1)
          (r₂ := r') (s₂ := s') (u := u') (c := c') h2; omega
    · have := (idTopWall_bounds (s := 1) hr (by omega) hu hc).2
      have := idTopLeaf_ge (n := G.distinctVertices.length) (u := u') (c := c'); omega
  · -- Family 6b (rung): contradicts `hvert`
    rcases h with ⟨hc1, rfl, rfl⟩
    rw [rgcnColIdx_idTopWall hr (by omega) hu hc1,
      rgcnColIdx_idTopWall hr (by omega) hu hc] at hvert
    have := (Prod.mk.inj hvert).2; omega
  · -- Family 7: `(idTopWallTop n r u c, idTopWallBot n (r + 1) u c)`
    rw [rgcnColIdx_idTopWallTop (by omega) hu hc] at hcolw
    rcases mem_rgcnVertices_cases hn hw with
      ⟨u', hu', c', hc', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', _, rfl⟩ |
      ⟨u', hu', v', hv', _, rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', hact, rfl⟩ |
      ⟨u', hu', c', hc', rfl⟩
    · have := idBotLeaf_lt hu' hc'
      have := (idTopWallTop_bounds (r := r) (by omega) hu hc).1; omega
    · have := (idBotWall_bounds hr' hs' hu' hc').2
      have := (idTopWallTop_bounds (r := r) (by omega) hu hc).1; omega
    · have := (idPort_bounds hu' hv').2
      have := (idTopWallTop_bounds (r := r) (by omega) hu hc).1; omega
    · rw [rgcnColIdx_idTopWall hr' hs' hu' hc'] at hcolw
      rcases Prod.mk.inj hcolw with ⟨rfl, rfl⟩
      simp only [idTopWallTop_eq] at hlo; simp only [idTopWallBot_eq] at hhi
      rcases lt_or_ge r' (r + 1) with hle | hge
      · split_ifs at hlo with hc1
        · have := idTopWall_le_of_le (n := G.distinctVertices.length) (r₁ := r') (s₁ := s')
            (r₂ := r) (s₂ := 1) (u := u') (c := c') (by omega); omega
        · rcases eq_or_lt_of_le (show r' ≤ r by omega) with rfl | hlt
          · rcases hact with ⟨rfl, _⟩ | ⟨_, hlt1⟩ <;> omega
          · have := idTopWall_le_of_le (n := G.distinctVertices.length) (r₁ := r') (s₁ := s')
              (r₂ := r) (s₂ := 0) (u := u') (c := c') (by omega); omega
      · split_ifs at hhi with hc0
        · subst hc0
          rcases eq_or_lt_of_le hge with rfl | hgt
          · rcases hact with ⟨_, h0⟩ | ⟨rfl, _⟩ <;> omega
          · have := idTopWall_le_of_le (n := G.distinctVertices.length) (r₁ := r + 1) (s₁ := 1)
              (r₂ := r') (s₂ := s') (u := u') (c := 0) (by omega); omega
        · have := idTopWall_le_of_le (n := G.distinctVertices.length) (r₁ := r + 1) (s₁ := 0)
            (r₂ := r') (s₂ := s') (u := u') (c := c') (by omega); omega
    · have := (idTopWallBot_bounds (r := r + 1) hn (by omega) hu hc).2
      have := idTopLeaf_ge (n := G.distinctVertices.length) (u := u') (c := c'); omega
  · -- Family 8: `(idTopWallTop n (R - 1) u c, idTopLeaf n u c)`
    rw [rgcnColIdx_idTopWallTop (by omega) hu hc] at hcolw
    rcases mem_rgcnVertices_cases hn hw with
      ⟨u', hu', c', hc', rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', _, rfl⟩ |
      ⟨u', hu', v', hv', _, rfl⟩ | ⟨r', hr', s', hs', u', hu', c', hc', hact, rfl⟩ |
      ⟨u', hu', c', hc', rfl⟩
    · have := idBotLeaf_lt hu' hc'
      have := (idTopWallTop_bounds (r := rgcnR G.distinctVertices.length - 1) (by omega) hu hc).1
      omega
    · have := (idBotWall_bounds hr' hs' hu' hc').2
      have := (idTopWallTop_bounds (r := rgcnR G.distinctVertices.length - 1) (by omega) hu hc).1
      omega
    · have := (idPort_bounds hu' hv').2
      have := (idTopWallTop_bounds (r := rgcnR G.distinctVertices.length - 1) (by omega) hu hc).1
      omega
    · rw [rgcnColIdx_idTopWall hr' hs' hu' hc'] at hcolw
      rcases Prod.mk.inj hcolw with ⟨rfl, rfl⟩
      simp only [idTopWallTop_eq] at hlo
      split_ifs at hlo with hc1
      · have := idTopWall_le_of_le (n := G.distinctVertices.length) (r₁ := r') (s₁ := s')
          (r₂ := rgcnR G.distinctVertices.length - 1) (s₂ := 1) (u := u') (c := c') (by omega)
        omega
      · rcases eq_or_lt_of_le (show r' ≤ rgcnR G.distinctVertices.length - 1 by omega) with
          rfl | hlt
        · rcases hact with ⟨rfl, _⟩ | ⟨_, hlt1⟩ <;> omega
        · have := idTopWall_le_of_le (n := G.distinctVertices.length) (r₁ := r') (s₁ := s')
            (r₂ := rgcnR G.distinctVertices.length - 1) (s₂ := 0) (u := u') (c := c') (by omega)
          omega
    · rw [rgcnColIdx_idTopLeaf hc'] at hcolw
      rcases Prod.mk.inj hcolw with ⟨rfl, rfl⟩; omega

/-- Two distinct vertical edges on the same column have disjoint open height intervals. -/
theorem rgcn_vertEdge_disjoint_open {G : Cslib.Complexity.Graph}
    (hn : 2 ≤ G.distinctVertices.length) {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : (a₁, b₁) ∈ rgcnEdges G) (h2 : (a₂, b₂) ∈ rgcnEdges G)
    (hv1 : rgcnColIdx G.distinctVertices.length a₁ = rgcnColIdx G.distinctVertices.length b₁)
    (hv2 : rgcnColIdx G.distinctVertices.length a₂ = rgcnColIdx G.distinctVertices.length b₂)
    (hcol : rgcnColIdx G.distinctVertices.length a₁ = rgcnColIdx G.distinctVertices.length a₂)
    {y : ℝ} (hy1lo : (a₁ : ℝ) < y) (hy1hi : y < (b₁ : ℝ))
    (hy2lo : (a₂ : ℝ) < y) (hy2hi : y < (b₂ : ℝ)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ⟨_, ha1m, hb1m⟩ := rgcnEdges_lt_and_mem hn h1
  have ⟨_, ha2m, hb2m⟩ := rgcnEdges_lt_and_mem hn h2
  have ha1_lt_b2 : a₁ < b₂ := by exact_mod_cast (lt_trans hy1lo hy2hi)
  have ha2_lt_b1 : a₂ < b₁ := by exact_mod_cast (lt_trans hy2lo hy1hi)
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact absurd hlt (fun h ↦ rgcn_vertEdge_no_sameCol_between hn h1 hv1 ha2m hcol.symm h ha2_lt_b1)
  · rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · exact absurd hlt (fun h ↦ rgcn_vertEdge_no_sameCol_between hn h2 hv2 hb1m
        (by rw [← hv1, hcol]) (rgcnEdges_lt_and_mem hn h1).1 h)
    · exact ⟨rfl, rfl⟩
    · exact absurd hgt (fun h ↦ rgcn_vertEdge_no_sameCol_between hn h1 hv1 hb2m
        (by rw [← hv2, hcol.symm]) (rgcnEdges_lt_and_mem hn h2).1 h)
  · exact absurd hgt (fun h ↦ rgcn_vertEdge_no_sameCol_between hn h2 hv2 ha1m hcol h ha1_lt_b2)

/-! ### Helper for Directed-Edge Extraction and `linearInterp` -/

/-- Any adjacent pair `{u, v}` in `rgcnMainReebGraph G k` is an undirected copy of some
`(a, b) ∈ rgcnEdges G` with `a < b`. -/
theorem rgcnMain_adj_to_dir {G : Cslib.Complexity.Graph} (hn : 2 ≤ G.distinctVertices.length)
    {k : ℕ} {u v : {w // w ∈ (rgcnMainInstance G k).graph.vertices}}
    (hadj : (rgcnMainReebGraph G k).graph.Adj u v) :
    ∃ a b, (a, b) ∈ rgcnEdges G ∧
      s(u.val, v.val) = s(a, b) ∧
      (rgcnMainReebGraph G k).lo u v = (a : ℝ) ∧
      (rgcnMainReebGraph G k).hi u v = (b : ℝ) := by
  change (rgcnMainInstance G k).graph.induced.Adj u v at hadj
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
  rcases hadj.2 with huv | hvu
  · have hlt := (rgcnEdges_lt_and_mem hn huv).1
    refine ⟨u.val, v.val, huv, rfl, ?_, ?_⟩
    · change min ((rgcnMainInstance G k).toHeight u) ((rgcnMainInstance G k).toHeight v) = _
      rw [rgcnMain_toHeight, rgcnMain_toHeight, min_eq_left (Nat.cast_le.mpr hlt.le)]
    · change max ((rgcnMainInstance G k).toHeight u) ((rgcnMainInstance G k).toHeight v) = _
      rw [rgcnMain_toHeight, rgcnMain_toHeight, max_eq_right (Nat.cast_le.mpr hlt.le)]
  · have hlt := (rgcnEdges_lt_and_mem hn hvu).1
    refine ⟨v.val, u.val, hvu, Sym2.eq_swap, ?_, ?_⟩
    · change min ((rgcnMainInstance G k).toHeight u) ((rgcnMainInstance G k).toHeight v) = _
      rw [rgcnMain_toHeight, rgcnMain_toHeight, min_eq_right (Nat.cast_le.mpr hlt.le)]
    · change max ((rgcnMainInstance G k).toHeight u) ((rgcnMainInstance G k).toHeight v) = _
      rw [rgcnMain_toHeight, rgcnMain_toHeight, max_eq_left (Nat.cast_le.mpr hlt.le)]

/-- Strictly monotone `linearInterp` is injective in `y` whenever `x₁ ≠ x₂` and `y₁ ≠ y₂`. -/
private theorem linearInterp_inj_y {x₁ y₁ x₂ y₂ y y' : ℝ}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (heq : linearInterp x₁ y₁ x₂ y₂ y = linearInterp x₁ y₁ x₂ y₂ y') : y = y' := by
  simp only [linearInterp_eq] at heq
  have hx' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hy' : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr hy.symm
  have h1 : (y - y₁) / (y₂ - y₁) * (x₂ - x₁) = (y' - y₁) / (y₂ - y₁) * (x₂ - x₁) := by linarith
  have h2 : (y - y₁) / (y₂ - y₁) = (y' - y₁) / (y₂ - y₁) := mul_right_cancel₀ hx' h1
  have h3 : y - y₁ = y' - y₁ := by
    have := congrArg (· * (y₂ - y₁)) h2
    rwa [div_mul_cancel₀ _ hy', div_mul_cancel₀ _ hy'] at this
  linarith

/-- Strict betweenness for `linearInterp` regardless of endpoint ordering. -/
private theorem linearInterp_between_unsorted {x₁ y₁ x₂ y₂ y : ℝ} (hne : y₁ ≠ y₂)
    (hlo : min y₁ y₂ < y) (hhi : y < max y₁ y₂) :
    (x₁ < x₂ → x₁ < linearInterp x₁ y₁ x₂ y₂ y ∧ linearInterp x₁ y₁ x₂ y₂ y < x₂) ∧
    (x₂ < x₁ → x₂ < linearInterp x₁ y₁ x₂ y₂ y ∧ linearInterp x₁ y₁ x₂ y₂ y < x₁) := by
  have hfrac : 0 < (y - y₁) / (y₂ - y₁) ∧ (y - y₁) / (y₂ - y₁) < 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le] at hlo; rw [max_eq_right hlt.le] at hhi
      exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · rw [min_eq_right hgt.le] at hlo; rw [max_eq_left hgt.le] at hhi
      have hpos : 0 < y₁ - y₂ := by linarith
      have hrew : (y - y₁) / (y₂ - y₁) = (y₁ - y) / (y₁ - y₂) := by
        rw [show y - y₁ = -(y₁ - y) by ring, show y₂ - y₁ = -(y₁ - y₂) by ring, neg_div_neg_eq]
      rw [hrew]
      exact ⟨div_pos (by linarith) hpos, (div_lt_one hpos).mpr (by linarith)⟩
  simp only [linearInterp_eq]
  exact ⟨fun hx ↦ ⟨by nlinarith, by nlinarith⟩, fun hx ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-! ### Forward Direction (`lem:G-implies-H`, `main.tex:668-671`) -/

/-- Pure-column count strictly between bundle ports of `a` and `b` equals
`2 * W * Nat.dist (pos a) (pos b)`. -/
private theorem card_pure_cols_between {n : ℕ} (hn : 2 ≤ n) (posEquiv : Fin n ≃ Fin n)
    {a b : Fin n} (hab : a ≠ b) :
    let W := rgcnW n
    let C := rgcnC n
    (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin C))).filter fun p ↦
      (p.2.val < W ∨ W + n ≤ p.2.val) ∧
      min ((posEquiv a).val * (C + 1) + (W + b.val)) ((posEquiv b).val * (C + 1) + (W + a.val)) <
        (posEquiv p.1).val * (C + 1) + p.2.val ∧
      (posEquiv p.1).val * (C + 1) + p.2.val <
        max ((posEquiv a).val * (C + 1) + (W + b.val))
          ((posEquiv b).val * (C + 1) + (W + a.val))).card =
      2 * W * Nat.dist (posEquiv a).val (posEquiv b).val := by
  let W := rgcnW n
  let C := rgcnC n
  have ⟨hW1, hWnC, hC4, _⟩ : 1 ≤ W ∧ W + n < C ∧ 4 ≤ C ∧ 1 ≤ rgcnR n := rgcn_params_pos hn
  have hCeq : C = 2 * W + n := rfl
  let pa := (posEquiv a).val
  let pb := (posEquiv b).val
  have hp_ne : pa ≠ pb := fun heq ↦ hab (posEquiv.injective (Fin.ext heq))
  let lo := min pa pb
  let hi := max pa pb
  have hlohi : lo < hi := by
    rcases lt_or_gt_of_ne hp_ne with h | h
    · simp only [lo, hi, min_eq_left h.le, max_eq_right h.le]; exact h
    · simp only [lo, hi, min_eq_right h.le, max_eq_left h.le]; exact h
  have hdist : Nat.dist pa pb = hi - lo := by
    rcases lt_or_gt_of_ne hp_ne with h | h
    · simp only [Nat.dist, lo, hi, min_eq_left h.le, max_eq_right h.le]; omega
    · simp only [Nat.dist, lo, hi, min_eq_right h.le, max_eq_left h.le]; omega
  let Xa := pa * (C + 1) + (W + b.val)
  let Xb := pb * (C + 1) + (W + a.val)
  have hmul_lt : ∀ x y dx dy : ℕ, x < y → dx < C + 1 →
      x * (C + 1) + dx < y * (C + 1) + dy := by
    intro x y dx dy hxy hdx
    have h1 : (x + 1) * (C + 1) ≤ y * (C + 1) := Nat.mul_le_mul_right (C + 1) hxy
    have h2 : (x + 1) * (C + 1) = x * (C + 1) + (C + 1) := Nat.succ_mul x (C + 1)
    omega
  -- Characterize the filtered set cleanly by `posEquiv p.1` and `p.2`!
  have hmem_of_lt : ∀ p₁ p₂ r₁ r₂ : ℕ, p₁ < p₂ → r₁ < n → r₂ < n → ∀ (w : Fin n) (d : Fin C),
      ((d.val < W ∨ W + n ≤ d.val) ∧
        p₁ * (C + 1) + (W + r₁) < (posEquiv w).val * (C + 1) + d.val ∧
        (posEquiv w).val * (C + 1) + d.val < p₂ * (C + 1) + (W + r₂)) ↔
      ((posEquiv w).val = p₁ ∧ W + n ≤ d.val) ∨
      (p₁ < (posEquiv w).val ∧ (posEquiv w).val < p₂ ∧ (d.val < W ∨ W + n ≤ d.val)) ∨
      ((posEquiv w).val = p₂ ∧ d.val < W) := by
    intro p₁ p₂ r₁ r₂ hlt hr₁ hr₂ w d
    have hd_lt := d.isLt
    constructor
    · rintro ⟨hpure, h1, h2⟩
      have hge : p₁ ≤ (posEquiv w).val := by
        by_contra hc; push Not at hc
        exact absurd (hmul_lt _ _ d.val (W + r₁) hc (by omega)) (not_lt.mpr h1.le)
      have hle : (posEquiv w).val ≤ p₂ := by
        by_contra hc; push Not at hc
        exact absurd (hmul_lt _ _ (W + r₂) d.val hc (by omega)) (not_lt.mpr h2.le)
      rcases eq_or_lt_of_le hge with heq | hgt'
      · left; rw [← heq] at h1; exact ⟨heq.symm, by omega⟩
      · rcases eq_or_lt_of_le hle with heq | hlt'
        · right; right; rw [heq] at h2; exact ⟨heq, by omega⟩
        · right; left; exact ⟨hgt', hlt', hpure⟩
    · rintro (⟨heq, hd⟩ | ⟨h1, h2, hpure⟩ | ⟨heq, hd⟩)
      · rw [heq]; exact ⟨Or.inr hd, by omega, hmul_lt p₁ p₂ d.val (W + r₂) hlt (by omega)⟩
      · exact ⟨hpure, hmul_lt p₁ _ (W + r₁) d.val h1 (by omega),
          hmul_lt _ p₂ d.val (W + r₂) h2 (by omega)⟩
      · rw [heq]; exact ⟨Or.inl hd, hmul_lt p₁ p₂ (W + r₁) d.val hlt (by omega), by omega⟩
  have hmem_iff : ∀ p : Fin n × Fin C,
      ((p.2.val < W ∨ W + n ≤ p.2.val) ∧
        min Xa Xb < (posEquiv p.1).val * (C + 1) + p.2.val ∧
        (posEquiv p.1).val * (C + 1) + p.2.val < max Xa Xb) ↔
      ((posEquiv p.1).val = lo ∧ W + n ≤ p.2.val) ∨
      (lo < (posEquiv p.1).val ∧ (posEquiv p.1).val < hi ∧ (p.2.val < W ∨ W + n ≤ p.2.val)) ∨
      ((posEquiv p.1).val = hi ∧ p.2.val < W) := by
    intro ⟨w, d⟩
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · have hX : Xa < Xb := hmul_lt pa pb (W + b.val) (W + a.val) hlt (by have := b.isLt; omega)
      rw [min_eq_left hX.le, max_eq_right hX.le, show lo = pa from min_eq_left hlt.le,
        show hi = pb from max_eq_right hlt.le]
      exact hmem_of_lt pa pb b.val a.val hlt b.isLt a.isLt w d
    · have hX : Xb < Xa := hmul_lt pb pa (W + a.val) (W + b.val) hgt (by have := a.isLt; omega)
      rw [min_eq_right hX.le, max_eq_left hX.le, show lo = pb from min_eq_right hgt.le,
        show hi = pa from max_eq_left hgt.le]
      exact hmem_of_lt pb pa a.val b.val hgt a.isLt b.isLt w d
  let S := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin C))).filter fun p ↦
    (p.2.val < W ∨ W + n ≤ p.2.val) ∧
    min Xa Xb < (posEquiv p.1).val * (C + 1) + p.2.val ∧
    (posEquiv p.1).val * (C + 1) + p.2.val < max Xa Xb
  change S.card = 2 * W * Nat.dist pa pb
  let S1 := ((Finset.univ : Finset (Fin n)).filter fun w ↦ (posEquiv w).val = lo) ×ˢ
    ((Finset.univ : Finset (Fin C)).filter fun d ↦ W + n ≤ d.val)
  let S2 := ((Finset.univ : Finset (Fin n)).filter fun w ↦
      lo < (posEquiv w).val ∧ (posEquiv w).val < hi) ×ˢ
    ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W ∨ W + n ≤ d.val)
  let S3 := ((Finset.univ : Finset (Fin n)).filter fun w ↦ (posEquiv w).val = hi) ×ˢ
    ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W)
  have hSeq : S = S1 ∪ S2 ∪ S3 := by
    ext p
    simp only [S, S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, hmem_iff]
    tauto
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [S1, S2, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun p h12 h3 ↦ by
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and] at h12 h3
    rcases h12 with h1 | h2 <;> omega
  have hcard_eq : ∀ q < n,
      ((Finset.univ : Finset (Fin n)).filter fun w ↦ (posEquiv w).val = q).card = 1 := by
    intro q hq
    have hset : ((Finset.univ : Finset (Fin n)).filter fun w ↦ (posEquiv w).val = q) =
        {posEquiv.symm ⟨q, hq⟩} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ posEquiv.injective (by rw [posEquiv.apply_symm_apply]; exact Fin.ext h),
        fun h ↦ by subst h; simp⟩
    rw [hset, Finset.card_singleton]
  have hlo_lt : lo < n := min_lt_of_left_lt (posEquiv a).isLt
  have hhi_lt : hi < n := max_lt (posEquiv a).isLt (posEquiv b).isLt
  have hcard_mid : ((Finset.univ : Finset (Fin n)).filter fun w ↦
      lo < (posEquiv w).val ∧ (posEquiv w).val < hi).card = hi - lo - 1 := by
    have hbij : ((Finset.univ : Finset (Fin n)).filter fun w ↦
        lo < (posEquiv w).val ∧ (posEquiv w).val < hi).card = (Finset.Ioo lo hi).card := by
      refine Finset.card_bij (fun w _ ↦ (posEquiv w).val)
        (fun w hw ↦ Finset.mem_Ioo.mpr (by simpa using hw))
        (fun w₁ _ w₂ _ h ↦ posEquiv.injective (Fin.ext h))
        (fun x hx ↦ ⟨posEquiv.symm ⟨x, by rw [Finset.mem_Ioo] at hx; omega⟩,
          by rw [Finset.mem_Ioo] at hx; simp [hx], by simp⟩)
    rw [hbij, Nat.card_Ioo]
  have hcard_dL : ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W).card = W := by
    have hbij : ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W).card =
        (Finset.range W).card :=
      Finset.card_bij (fun d _ ↦ d.val) (fun d hd ↦ Finset.mem_range.mpr (by simpa using hd))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, by rw [Finset.mem_range] at hx; omega⟩, by simp [Finset.mem_range.mp hx],
          rfl⟩)
    rw [hbij, Finset.card_range]
  have hcard_dR : ((Finset.univ : Finset (Fin C)).filter fun d ↦ W + n ≤ d.val).card = W := by
    have hbij : ((Finset.univ : Finset (Fin C)).filter fun d ↦ W + n ≤ d.val).card =
        (Finset.range W).card :=
      Finset.card_bij (fun d _ ↦ d.val - (W + n))
        (fun d hd ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
                       rw [Finset.mem_range]; have := d.isLt; omega)
        (fun d₁ hd₁ d₂ hd₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
          exact Fin.ext (by omega))
        (fun x hx ↦ ⟨⟨W + n + x, by rw [Finset.mem_range] at hx; omega⟩, by simp,
          by dsimp; omega⟩)
    rw [hbij, Finset.card_range]
  have hcard_dPure : ((Finset.univ : Finset (Fin C)).filter fun d ↦
      d.val < W ∨ W + n ≤ d.val).card = 2 * W := by
    have hunion : ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W ∨ W + n ≤ d.val) =
        ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W) ∪
        ((Finset.univ : Finset (Fin C)).filter fun d ↦ W + n ≤ d.val) := by ext d; simp
    have hdisj : Disjoint ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W)
        ((Finset.univ : Finset (Fin C)).filter fun d ↦ W + n ≤ d.val) :=
      Finset.disjoint_left.mpr fun d h1 h2 ↦ by simp at h1 h2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_dL, hcard_dR]; ring
  rw [hSeq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  simp only [S1, S2, S3, Finset.card_product, hcard_eq lo hlo_lt, hcard_eq hi hhi_lt,
    hcard_mid, hcard_dL, hcard_dR, hcard_dPure, hdist]
  have hsub1 : (hi - lo - 1) * (2 * W) + 2 * W = 2 * W * (hi - lo) := by
    have hrew : hi - lo = (hi - lo - 1) + 1 := by omega
    conv_rhs => rw [hrew]
    ring
  omega

/-- **Lemma `lem:G-implies-H` (`main.tex:668-671`, forward direction)**: for `2 ≤ |V(G)|`, if `G`
admits a linear arrangement of cost `≤ k`, then `rgcnMainInstance G k ∈ RGCN`. -/
theorem ola_implies_rgcn {G : Cslib.Complexity.Graph} {k : ℕ}
    (hn : 2 ≤ G.distinctVertices.length)
    (h_ola : ⟨G, k⟩ ∈ OLA) :
    rgcnMainInstance G k ∈ RGCN := by
  classical
  let n := G.distinctVertices.length
  let W := rgcnW n
  let C := rgcnC n
  let R := rgcnR n
  have ⟨hW1, hWnC, hC4, hR1⟩ : 1 ≤ W ∧ W + n < C ∧ 4 ≤ C ∧ 1 ≤ R := rgcn_params_pos hn
  have ⟨hbo1, hbo2, hbo3⟩ := rgcn_band_order n
  rw [mem_OLA_iff] at h_ola
  obtain ⟨f, hf_cost⟩ := h_ola
  have hcard : Fintype.card {v // v ∈ G.vertices} = n := by
    rw [Fintype.card_congr G.vertexEquiv.symm, Fintype.card_fin]
  let posEquiv : Fin n ≃ Fin n := G.vertexEquiv.trans (f.trans (finCongr hcard))
  let pos : ℕ → ℕ := fun u ↦ if hu : u < n then (posEquiv ⟨u, hu⟩).val else 0
  have hpos_eq : ∀ u : Fin n, pos u.val = (posEquiv u).val := fun u ↦ by
    simp [pos, u.isLt]
  have hpos_inj : ∀ u₁ < n, ∀ u₂ < n, pos u₁ = pos u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    simp only [pos, hu₁, hu₂, ↓reduceDIte] at heq
    have := posEquiv.injective (Fin.ext heq)
    exact congrArg Fin.val this
  -- Relate `olaCost` to the upper-triangular sum over `a < b < n`.
  have hsum_ola : (∑ p ∈ ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        (fun p ↦ p.1.val < p.2.val ∧ graphAdjIdx G p.1.val p.2.val = true),
        Nat.dist (posEquiv p.1).val (posEquiv p.2).val) = olaCost G.induced f := by
    have h2 := two_mul_olaCost G.induced f
    have hrew : (∑ u : {v // v ∈ G.vertices}, ∑ v : {v // v ∈ G.vertices},
        if G.induced.Adj u v then Nat.dist (f u).val (f v).val else 0) =
        ∑ a : Fin n, ∑ b : Fin n,
          if graphAdjIdx G a.val b.val = true then
            Nat.dist (posEquiv a).val (posEquiv b).val else 0 := by
      rw [Fintype.sum_equiv G.vertexEquiv.symm _
        (fun a ↦ ∑ b : Fin n, if graphAdjIdx G a.val b.val = true then
          Nat.dist (posEquiv a).val (posEquiv b).val else 0) (fun u ↦ ?_)]
      rw [Fintype.sum_equiv G.vertexEquiv.symm _
        (fun b ↦ if graphAdjIdx G (G.vertexEquiv.symm u).val b.val = true then
          Nat.dist (posEquiv (G.vertexEquiv.symm u)).val (posEquiv b).val else 0) (fun v ↦ ?_)]
      have hadj : G.induced.Adj u v ↔
          graphAdjIdx G (G.vertexEquiv.symm u).val (G.vertexEquiv.symm v).val = true := by
        rw [graphAdjIdx_eq_true_iff G (G.vertexEquiv.symm u).isLt (G.vertexEquiv.symm v).isLt]
        simp
      have hd1 : (posEquiv (G.vertexEquiv.symm u)).val = (f u).val := by simp [posEquiv]
      have hd2 : (posEquiv (G.vertexEquiv.symm v)).val = (f v).val := by simp [posEquiv]
      rw [hd1, hd2]
      simp only [hadj]
    rw [hrew] at h2
    -- Split the double sum into `a < b` and `b < a` (diagonal has `graphAdjIdx = false`).
    let Slt := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
      fun p ↦ p.1.val < p.2.val ∧ graphAdjIdx G p.1.val p.2.val = true
    let Sgt := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
      fun p ↦ p.2.val < p.1.val ∧ graphAdjIdx G p.1.val p.2.val = true
    have hdisj : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp [Slt, Sgt] at h1 h2; omega
    have htot : (∑ a : Fin n, ∑ b : Fin n,
        if graphAdjIdx G a.val b.val = true then
          Nat.dist (posEquiv a).val (posEquiv b).val else 0) =
        (∑ p ∈ Slt, Nat.dist (posEquiv p.1).val (posEquiv p.2).val) +
        (∑ p ∈ Sgt, Nat.dist (posEquiv p.1).val (posEquiv p.2).val) := by
      rw [← Finset.sum_product', ← Finset.sum_union hdisj, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext ⟨a, b⟩
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_union]
      constructor
      · intro hadj
        have hne : a.val ≠ b.val := by
          simp only [graphAdjIdx_eq, Bool.and_eq_true, decide_eq_true_eq] at hadj; exact hadj.1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, hadj⟩
        · exact Or.inr ⟨hgt, hadj⟩
      · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
    have hsym : (∑ p ∈ Sgt, Nat.dist (posEquiv p.1).val (posEquiv p.2).val) =
        ∑ p ∈ Slt, Nat.dist (posEquiv p.1).val (posEquiv p.2).val := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ h
        simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          at h ⊢
        exact ⟨h.1, by rw [graphAdjIdx_symm G b.isLt a.isLt]; exact h.2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
      · intro ⟨a, b⟩ h
        simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          at h ⊢
        exact ⟨(b, a), ⟨h.1, by rw [graphAdjIdx_symm G b.isLt a.isLt]; exact h.2⟩, rfl⟩
      · intro ⟨a, b⟩ _; exact Nat.dist_comm _ _
    change (∑ p ∈ Slt, Nat.dist (posEquiv p.1).val (posEquiv p.2).val) = olaCost G.induced f
    rw [htot, hsym] at h2
    omega
  -- Build the straight-line Reeb drawing `D` of `RG = rgcnMainReebGraph G k`.
  rw [mem_RGCN_iff]
  refine ⟨rgcnMain_hvalid G k, rgcnMain_isGeneric hn k, ?_⟩
  let RG := rgcnMainReebGraph G k
  let xPos : {w // w ∈ (rgcnMainInstance G k).graph.vertices} → ℝ :=
    fun v ↦ (rgcnColPos n pos v.val : ℝ)
  have hinj : Function.Injective (fun v ↦ (xPos v, RG.height v)) := fun u v h ↦ by
    have hy := congrArg Prod.snd h
    change (rgcnMainInstance G k).toHeight u = (rgcnMainInstance G k).toHeight v at hy
    rw [rgcnMain_toHeight, rgcnMain_toHeight] at hy
    exact Subtype.ext (by exact_mod_cast hy)
  have havoid : ∀ ⦃u v⦄, RG.graph.Adj u v →
      ∀ w, RG.lo u v < RG.height w → RG.height w < RG.hi u v →
        linearInterp (xPos u) (RG.height u) (xPos v) (RG.height v) (RG.height w) ≠ xPos w := by
    intro u v hadj w hlo hhi hx
    obtain ⟨a, b, hab, hsym, hlo_eq, hhi_eq⟩ := rgcnMain_adj_to_dir hn hadj
    rw [hlo_eq] at hlo; rw [hhi_eq] at hhi
    change (a : ℝ) < (rgcnMainInstance G k).toHeight w at hlo
    change (rgcnMainInstance G k).toHeight w < (b : ℝ) at hhi
    rw [rgcnMain_toHeight] at hlo hhi
    have haw : a < w.val := by exact_mod_cast hlo
    have hwb : w.val < b := by exact_mod_cast hhi
    have hlt_ab : a < b := (rgcnEdges_lt_and_mem hn hab).1
    have hlin_eq : linearInterp (xPos u) (RG.height u) (xPos v) (RG.height v) (RG.height w) =
        linearInterp (rgcnColPos n pos a : ℝ) (a : ℝ) (rgcnColPos n pos b : ℝ) (b : ℝ)
          (w.val : ℝ) := by
      have hne_uv : RG.height u ≠ RG.height v := RG.height_ne_of_adj hadj
      rcases Sym2.eq_iff.mp hsym with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
      · change linearInterp (rgcnColPos n pos u.val : ℝ) ((rgcnMainInstance G k).toHeight u)
            (rgcnColPos n pos v.val : ℝ) ((rgcnMainInstance G k).toHeight v)
            ((rgcnMainInstance G k).toHeight w) = _
        rw [rgcnMain_toHeight, rgcnMain_toHeight, rgcnMain_toHeight, hu_eq, hv_eq]
      · rw [← linearInterp_symm hne_uv]
        change linearInterp (rgcnColPos n pos v.val : ℝ) ((rgcnMainInstance G k).toHeight v)
            (rgcnColPos n pos u.val : ℝ) ((rgcnMainInstance G k).toHeight u)
            ((rgcnMainInstance G k).toHeight w) = _
        rw [rgcnMain_toHeight, rgcnMain_toHeight, rgcnMain_toHeight, hu_eq, hv_eq]
    rw [hlin_eq] at hx
    change linearInterp (rgcnColPos n pos a : ℝ) (a : ℝ) (rgcnColPos n pos b : ℝ) (b : ℝ)
        (w.val : ℝ) = (rgcnColPos n pos w.val : ℝ) at hx
    rcases rgcnEdges_three_types hn hab with hvert | hrung | hbridge
    · -- Type V: `rgcnColPos a = rgcnColPos b`, so `rgcnColPos w = rgcnColPos a`.
      have hcp : rgcnColPos n pos a = rgcnColPos n pos b := by unfold rgcnColPos; rw [hvert]
      rw [hcp] at hx
      simp only [linearInterp_eq, sub_self, mul_zero, add_zero] at hx
      rw [← hcp] at hx
      have hcpw : rgcnColPos n pos w.val = rgcnColPos n pos a := by exact_mod_cast hx.symm
      have ha_mem := (rgcnEdges_lt_and_mem hn hab).2.1
      have hw_mem : w.val ∈ rgcnVertices G := w.2
      have hbw := rgcnColIdx_bounds hn hw_mem
      have hba := rgcnColIdx_bounds hn ha_mem
      have hcolw : rgcnColIdx n w.val = rgcnColIdx n a := by
        have hpair := rgcnColPos_inj_of_pos_inj hpos_inj hbw.1 hbw.2 hba.1 hba.2 hcpw
        exact Prod.ext hpair.1 hpair.2
      exact rgcn_vertEdge_no_sameCol_between hn hab hvert hw_mem hcolw haw hwb
    · -- Type R: `linearInterp ∈ (X, X + 1)`, impossible for integer `xPos w`.
      have hpa : rgcnColPos n pos a = rgcnColPos n pos b + 1 := by
        rcases hrung with ⟨r, hr, u', hu', c', hc1', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hca := rgcnColIdx_idBotWall (s := 0) hr (by omega) hu' hc1'
          have hcb := rgcnColIdx_idBotWall (s := 1) (c := c') hr (by omega) hu' (by omega)
          unfold rgcnColPos; rw [hca, hcb]; dsimp only; omega
        · have hca := rgcnColIdx_idTopWall (s := 0) hr (by omega) hu' hc1'
          have hcb := rgcnColIdx_idTopWall (s := 1) (c := c') hr (by omega) hu' (by omega)
          unfold rgcnColPos; rw [hca, hcb]; dsimp only; omega
      rw [hpa, Nat.cast_add, Nat.cast_one] at hx
      have hne_ab : (a : ℝ) ≠ (b : ℝ) := by exact_mod_cast hlt_ab.ne
      have hbet := (linearInterp_between_unsorted
        (x₁ := (rgcnColPos n pos b : ℝ) + 1) (x₂ := (rgcnColPos n pos b : ℝ))
        (y := (w.val : ℝ)) hne_ab
        (by rw [min_eq_left (Nat.cast_le.mpr hlt_ab.le)]; exact_mod_cast haw)
        (by rw [max_eq_right (Nat.cast_le.mpr hlt_ab.le)]; exact_mod_cast hwb)).2 (by linarith)
      rw [hx] at hbet
      have h1 : rgcnColPos n pos b < rgcnColPos n pos w.val := by exact_mod_cast hbet.1
      have h2 : rgcnColPos n pos w.val < rgcnColPos n pos b + 1 := by exact_mod_cast hbet.2
      omega
    · -- Type B: `b = a + 1`, so `a < w < a + 1` is impossible in `ℕ`.
      rcases hbridge with ⟨u', hu', v', hv', huv, _, rfl, rfl⟩
      have hb_eq : idPort G.distinctVertices.length v' u' =
          idPort G.distinctVertices.length u' v' + 1 := by
        simp only [idPort_eq]; simp [huv, not_lt.mpr huv.le]; omega
      omega
  let D := ReebDrawing.ofStraightLine RG xPos hinj havoid
  -- Helper: evaluate `D.xEdge` on a directed edge `(a, b) ∈ rgcnEdges G`.
  have hxEdge_dir : ∀ {u v : {w // w ∈ (rgcnMainInstance G k).graph.vertices}}
      (h : RG.graph.Adj u v) {a b : ℕ} (hsym : s(u.val, v.val) = s(a, b)) (hlt : a < b) (y : ℝ),
      D.xEdge h y = linearInterp (rgcnColPos n pos a : ℝ) (a : ℝ)
        (rgcnColPos n pos b : ℝ) (b : ℝ) y := by
    intro u v h a b hsym hlt y
    rw [ReebDrawing.ofStraightLine_xEdge]
    rcases Sym2.eq_iff.mp hsym with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
    · change linearInterp (rgcnColPos n pos u.val : ℝ) ((rgcnMainInstance G k).toHeight u)
          (rgcnColPos n pos v.val : ℝ) ((rgcnMainInstance G k).toHeight v) y = _
      rw [rgcnMain_toHeight, rgcnMain_toHeight, hu_eq, hv_eq]
    · rw [← linearInterp_symm (RG.height_ne_of_adj h)]
      change linearInterp (rgcnColPos n pos v.val : ℝ) ((rgcnMainInstance G k).toHeight v)
          (rgcnColPos n pos u.val : ℝ) ((rgcnMainInstance G k).toHeight u) y = _
      rw [rgcnMain_toHeight, rgcnMain_toHeight, hu_eq, hv_eq]
  -- Characterize every crossing event in `D.crossingSet`: it MUST be a Bridge × Vertical crossing!
  have hcross_BV : ∀ q ∈ D.crossingSet,
      ∃ key : (Fin n × Fin n) × (Fin n × Fin C),
        key.1.1.val < key.1.2.val ∧ graphAdjIdx G key.1.1.val key.1.2.val = true ∧
        min ((posEquiv key.1.1).val * (C + 1) + (W + key.1.2.val))
            ((posEquiv key.1.2).val * (C + 1) + (W + key.1.1.val)) <
          (posEquiv key.2.1).val * (C + 1) + key.2.2.val ∧
        (posEquiv key.2.1).val * (C + 1) + key.2.2.val <
          max ((posEquiv key.1.1).val * (C + 1) + (W + key.1.2.val))
            ((posEquiv key.1.2).val * (C + 1) + (W + key.1.1.val)) ∧
        ∃ av bv : ℕ, (av, bv) ∈ rgcnEdges G ∧
          rgcnColIdx n av = (key.2.1.val, key.2.2.val) ∧
          rgcnColIdx n bv = (key.2.1.val, key.2.2.val) ∧
          (av : ℝ) < q.2 ∧ q.2 < (bv : ℝ) ∧
          (idPort n key.1.1.val key.1.2.val : ℝ) < q.2 ∧
          q.2 < (idPort n key.1.2.val key.1.1.val : ℝ) ∧
          linearInterp ((posEquiv key.1.1).val * (C + 1) + (W + key.1.2.val) : ℝ)
            (idPort n key.1.1.val key.1.2.val : ℝ)
            ((posEquiv key.1.2).val * (C + 1) + (W + key.1.1.val) : ℝ)
            (idPort n key.1.2.val key.1.1.val : ℝ) q.2 =
            ((posEquiv key.2.1).val * (C + 1) + key.2.2.val : ℝ) ∧
          (∃ (u₁ v₁ u₂ v₂ : {z // z ∈ (rgcnMainInstance G k).graph.vertices}),
            q.1 = s(s(u₁, v₁), s(u₂, v₂)) ∧
            s(u₁.val, v₁.val) =
              s(idPort n key.1.1.val key.1.2.val, idPort n key.1.2.val key.1.1.val) ∧
            s(u₂.val, v₂.val) = s(av, bv)) := by
    rintro ⟨p, y⟩ hmem
    rw [ReebDrawing.mem_crossingSet_iff, ReebDrawing.edgeCrossesAt_iff] at hmem
    obtain ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩ := hmem
    obtain ⟨a₁, b₁, hab₁, hsym₁, hlo₁_eq, hhi₁_eq⟩ := rgcnMain_adj_to_dir hn h₁
    obtain ⟨a₂, b₂, hab₂, hsym₂, hlo₂_eq, hhi₂_eq⟩ := rgcnMain_adj_to_dir hn h₂
    rw [hlo₁_eq] at hlo₁; rw [hhi₁_eq] at hhi₁; rw [hlo₂_eq] at hlo₂; rw [hhi₂_eq] at hhi₂
    have hlt₁ := (rgcnEdges_lt_and_mem hn hab₁).1
    have hlt₂ := (rgcnEdges_lt_and_mem hn hab₂).1
    rw [hxEdge_dir h₁ hsym₁ hlt₁ y, hxEdge_dir h₂ hsym₂ hlt₂ y] at hx
    -- Helper: two vertical edges cannot cross.
    have hno_VV : ∀ {x₁ y₁ x₂ y₂ : ℕ},
        (x₁, y₁) ∈ rgcnEdges G → (x₂, y₂) ∈ rgcnEdges G →
        rgcnColIdx n x₁ = rgcnColIdx n y₁ → rgcnColIdx n x₂ = rgcnColIdx n y₂ →
        (x₁ : ℝ) < y → y < (y₁ : ℝ) → (x₂ : ℝ) < y → y < (y₂ : ℝ) →
        s(x₁, y₁) ≠ s(x₂, y₂) →
        linearInterp (rgcnColPos n pos x₁ : ℝ) (x₁ : ℝ) (rgcnColPos n pos y₁ : ℝ) (y₁ : ℝ) y =
          linearInterp (rgcnColPos n pos x₂ : ℝ) (x₂ : ℝ) (rgcnColPos n pos y₂ : ℝ) (y₂ : ℝ) y →
        False := by
      intro x₁ y₁ x₂ y₂ he₁ he₂ hv₁ hv₂ hl1 hh1 hl2 hh2 hnes hxe
      have hcp₁ : rgcnColPos n pos x₁ = rgcnColPos n pos y₁ := by unfold rgcnColPos; rw [hv₁]
      have hcp₂ : rgcnColPos n pos x₂ = rgcnColPos n pos y₂ := by unfold rgcnColPos; rw [hv₂]
      rw [hcp₁, hcp₂] at hxe
      simp only [linearInterp_eq, sub_self, mul_zero, add_zero] at hxe
      rw [← hcp₁, ← hcp₂] at hxe
      have hcp : rgcnColPos n pos x₁ = rgcnColPos n pos x₂ := by exact_mod_cast hxe
      have hb1 := rgcnColIdx_bounds hn (rgcnEdges_lt_and_mem hn he₁).2.1
      have hb2 := rgcnColIdx_bounds hn (rgcnEdges_lt_and_mem hn he₂).2.1
      have hpair := rgcnColPos_inj_of_pos_inj hpos_inj hb1.1 hb1.2 hb2.1 hb2.2 hcp
      have hcol : rgcnColIdx n x₁ = rgcnColIdx n x₂ := Prod.ext hpair.1 hpair.2
      obtain ⟨rfl, rfl⟩ := rgcn_vertEdge_disjoint_open hn he₁ he₂ hv₁ hv₂ hcol hl1 hh1 hl2 hh2
      exact hnes rfl
    -- Helper: a rung's `linearInterp` lies strictly between consecutive integers `(X, X + 1)`.
    have hrung_bounds : ∀ {x₁ y₁ r u c : ℕ}, r < R → u < n → c + 1 < C →
        ((x₁ = idBotWall n r 0 u (c + 1) ∧ y₁ = idBotWall n r 1 u c) ∨
         (x₁ = idTopWall n r 0 u (c + 1) ∧ y₁ = idTopWall n r 1 u c)) →
        (x₁ : ℝ) < y → y < (y₁ : ℝ) →
        (pos u * (C + 1) + c : ℝ) <
          linearInterp (rgcnColPos n pos x₁ : ℝ) (x₁ : ℝ) (rgcnColPos n pos y₁ : ℝ) (y₁ : ℝ) y ∧
        linearInterp (rgcnColPos n pos x₁ : ℝ) (x₁ : ℝ) (rgcnColPos n pos y₁ : ℝ) (y₁ : ℝ) y <
          (pos u * (C + 1) + c : ℝ) + 1 := by
      intro x₁ y₁ r u c hr hu hc1 hcase hl hh
      have hxy : x₁ < y₁ := by exact_mod_cast (lt_trans hl hh)
      have hne_xy : (x₁ : ℝ) ≠ (y₁ : ℝ) := by exact_mod_cast hxy.ne
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 := rgcnColIdx_idBotWall (s := 0) hr (by omega) hu hc1
        have h2 := rgcnColIdx_idBotWall (s := 1) (c := c) hr (by omega) hu (by omega)
        have hp1 : (rgcnColPos n pos (idBotWall n r 0 u (c + 1)) : ℝ) =
            (pos u * (C + 1) + c : ℝ) + 1 := by
          unfold rgcnColPos; rw [h1]; push_cast; ring
        have hp2 : (rgcnColPos n pos (idBotWall n r 1 u c) : ℝ) = (pos u * (C + 1) + c : ℝ) := by
          unfold rgcnColPos; rw [h2]; push_cast; ring
        rw [hp1, hp2]
        exact (linearInterp_between_unsorted hne_xy
          (by rw [min_eq_left (Nat.cast_le.mpr hxy.le)]; exact hl)
          (by rw [max_eq_right (Nat.cast_le.mpr hxy.le)]; exact hh)).2 (by linarith)
      · have h1 := rgcnColIdx_idTopWall (s := 0) hr (by omega) hu hc1
        have h2 := rgcnColIdx_idTopWall (s := 1) (c := c) hr (by omega) hu (by omega)
        have hp1 : (rgcnColPos n pos (idTopWall n r 0 u (c + 1)) : ℝ) =
            (pos u * (C + 1) + c : ℝ) + 1 := by
          unfold rgcnColPos; rw [h1]; push_cast; ring
        have hp2 : (rgcnColPos n pos (idTopWall n r 1 u c) : ℝ) = (pos u * (C + 1) + c : ℝ) := by
          unfold rgcnColPos; rw [h2]; push_cast; ring
        rw [hp1, hp2]
        exact (linearInterp_between_unsorted hne_xy
          (by rw [min_eq_left (Nat.cast_le.mpr hxy.le)]; exact hl)
          (by rw [max_eq_right (Nat.cast_le.mpr hxy.le)]; exact hh)).2 (by linarith)
    -- Helper: a rung cannot cross a vertical edge.
    have hno_RV : ∀ {xr yr xv yv r u c : ℕ}, r < R → u < n → c + 1 < C →
        ((xr = idBotWall n r 0 u (c + 1) ∧ yr = idBotWall n r 1 u c) ∨
         (xr = idTopWall n r 0 u (c + 1) ∧ yr = idTopWall n r 1 u c)) →
        rgcnColIdx n xv = rgcnColIdx n yv →
        (xr : ℝ) < y → y < (yr : ℝ) →
        linearInterp (rgcnColPos n pos xr : ℝ) (xr : ℝ) (rgcnColPos n pos yr : ℝ) (yr : ℝ) y =
          linearInterp (rgcnColPos n pos xv : ℝ) (xv : ℝ) (rgcnColPos n pos yv : ℝ) (yv : ℝ) y →
        False := by
      intro xr yr xv yv r u c hr hu hc1 hcase hv hl hh hxe
      have hcp : rgcnColPos n pos xv = rgcnColPos n pos yv := by unfold rgcnColPos; rw [hv]
      have hrhs : linearInterp (rgcnColPos n pos xv : ℝ) (xv : ℝ)
          (rgcnColPos n pos yv : ℝ) (yv : ℝ) y = (rgcnColPos n pos yv : ℝ) := by
        rw [hcp]; simp [linearInterp_eq]
      rw [hrhs] at hxe
      have hb := hrung_bounds hr hu hc1 hcase hl hh
      rw [hxe] at hb
      have h1 : pos u * (C + 1) + c < rgcnColPos n pos yv := by exact_mod_cast hb.1
      have h2 : rgcnColPos n pos yv < pos u * (C + 1) + c + 1 := by exact_mod_cast hb.2
      omega
    -- Helper: a rung cannot cross a bridge (disjoint height bands).
    have hno_RB : ∀ {xr yr r u c a b : ℕ}, r < R → u < n → c + 1 < C → a < n → b < n →
        ((xr = idBotWall n r 0 u (c + 1) ∧ yr = idBotWall n r 1 u c) ∨
         (xr = idTopWall n r 0 u (c + 1) ∧ yr = idTopWall n r 1 u c)) →
        (xr : ℝ) < y → y < (yr : ℝ) →
        (idPort n a b : ℝ) < y → y < (idPort n b a : ℝ) → False := by
      intro xr yr r u c a b hr hu hc1 ha hb hcase hlr hhr hlb hhb
      have hp1 := (idPort_bounds ha hb).1
      have hp2 := (idPort_bounds hb ha).2
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hwall := (idBotWall_bounds (s := 1) (c := c) hr (by omega) hu (by omega)).2
        have : (idPort n a b : ℝ) < (idBotWall n r 1 u c : ℝ) := lt_trans hlb hhr
        have : idPort n a b < idBotWall n r 1 u c := by exact_mod_cast this
        omega
      · have hwall := (idTopWall_bounds (s := 0) hr (by omega) hu hc1).1
        have : (idTopWall n r 0 u (c + 1) : ℝ) < (idPort n b a : ℝ) := lt_trans hlr hhb
        have : idTopWall n r 0 u (c + 1) < idPort n b a := by exact_mod_cast this
        omega
    -- Helper: two distinct bridges cannot cross (disjoint unit height intervals).
    have hno_BB : ∀ {a b a' b' : ℕ}, a < n → b < n → a < b → a' < n → b' < n → a' < b' →
        s(idPort n a b, idPort n b a) ≠ s(idPort n a' b', idPort n b' a') →
        (idPort n a b : ℝ) < y → y < (idPort n b a : ℝ) →
        (idPort n a' b' : ℝ) < y → y < (idPort n b' a' : ℝ) → False := by
      intro a b a' b' ha hb hab ha' hb' hab' hnes hl1 hh1 hl2 hh2
      have h1 : idPort n b a = idPort n a b + 1 := by
        simp only [idPort_eq]; simp [hab, not_lt.mpr hab.le]; omega
      have h2 : idPort n b' a' = idPort n a' b' + 1 := by
        simp only [idPort_eq]; simp [hab', not_lt.mpr hab'.le]; omega
      have hlt12 : idPort n a b < idPort n b' a' := by exact_mod_cast (lt_trans hl1 hh2)
      have hlt21 : idPort n a' b' < idPort n b a := by exact_mod_cast (lt_trans hl2 hh1)
      have heq : idPort n a b = idPort n a' b' := by omega
      obtain ⟨rfl, rfl⟩ := idPort_inj ha hb hab.ne ha' hb' hab'.ne heq
      exact hnes rfl
    -- Helper: two distinct rungs cannot cross.
    have hno_RR : ∀ {x₁ y₁ x₂ y₂ r₁ u₁ c₁ r₂ u₂ c₂ : ℕ},
        r₁ < R → u₁ < n → c₁ + 1 < C → r₂ < R → u₂ < n → c₂ + 1 < C →
        ((x₁ = idBotWall n r₁ 0 u₁ (c₁ + 1) ∧ y₁ = idBotWall n r₁ 1 u₁ c₁) ∨
         (x₁ = idTopWall n r₁ 0 u₁ (c₁ + 1) ∧ y₁ = idTopWall n r₁ 1 u₁ c₁)) →
        ((x₂ = idBotWall n r₂ 0 u₂ (c₂ + 1) ∧ y₂ = idBotWall n r₂ 1 u₂ c₂) ∨
         (x₂ = idTopWall n r₂ 0 u₂ (c₂ + 1) ∧ y₂ = idTopWall n r₂ 1 u₂ c₂)) →
        s(x₁, y₁) ≠ s(x₂, y₂) →
        (x₁ : ℝ) < y → y < (y₁ : ℝ) → (x₂ : ℝ) < y → y < (y₂ : ℝ) →
        linearInterp (rgcnColPos n pos x₁ : ℝ) (x₁ : ℝ) (rgcnColPos n pos y₁ : ℝ) (y₁ : ℝ) y =
          linearInterp (rgcnColPos n pos x₂ : ℝ) (x₂ : ℝ) (rgcnColPos n pos y₂ : ℝ) (y₂ : ℝ) y →
        False := by
      intro x₁ y₁ x₂ y₂ r₁ u₁ c₁ r₂ u₂ c₂ hr₁ hu₁ hc₁ hr₂ hu₂ hc₂ hcs₁ hcs₂ hnes hl1 hh1 hl2 hh2
        hxe
      have hb₁ := hrung_bounds hr₁ hu₁ hc₁ hcs₁ hl1 hh1
      have hb₂ := hrung_bounds hr₂ hu₂ hc₂ hcs₂ hl2 hh2
      rw [hxe] at hb₁
      have hX_eq : pos u₁ * (C + 1) + c₁ = pos u₂ * (C + 1) + c₂ := by
        have h1 : pos u₁ * (C + 1) + c₁ < pos u₂ * (C + 1) + c₂ + 1 := by
          exact_mod_cast (lt_trans hb₁.1 hb₂.2)
        have h2 : pos u₂ * (C + 1) + c₂ < pos u₁ * (C + 1) + c₁ + 1 := by
          exact_mod_cast (lt_trans hb₂.1 hb₁.2)
        omega
      obtain ⟨rfl, rfl⟩ :=
        rgcnColPos_inj_of_pos_inj hpos_inj hu₁ (by omega) hu₂ (by omega) hX_eq
      have h12 : x₁ < y₂ := by exact_mod_cast (lt_trans hl1 hh2)
      have h21 : x₂ < y₁ := by exact_mod_cast (lt_trans hl2 hh1)
      rcases hcs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hr_eq : r₁ = r₂ := by
          by_contra hne'
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · have := idBotWall_lt_of_lt (n := n) (r₁ := r₁) (s₁ := 1) (r₂ := r₂) (s₂ := 0)
              (u := u₁) (c₁ := c₁) (c₂ := c₁ + 1) (by omega) (by omega) (by omega); omega
          · have := idBotWall_lt_of_lt (n := n) (r₁ := r₂) (s₁ := 1) (r₂ := r₁) (s₂ := 0)
              (u := u₁) (c₁ := c₁) (c₂ := c₁ + 1) (by omega) (by omega) (by omega); omega
        subst hr_eq; exact hnes rfl
      · have := (idBotWall_bounds (s := 1) (c := c₁) hr₁ (by omega) hu₁ (by omega)).2
        have := (idTopWall_bounds (s := 0) hr₂ (by omega) hu₁ hc₂).1; omega
      · have := (idBotWall_bounds (s := 1) (c := c₁) hr₂ (by omega) hu₁ (by omega)).2
        have := (idTopWall_bounds (s := 0) hr₁ (by omega) hu₁ hc₁).1; omega
      · have hr_eq : r₁ = r₂ := by
          by_contra hne'
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · have := idTopWall_lt_of_lt (n := n) (r₁ := r₁) (s₁ := 1) (r₂ := r₂) (s₂ := 0)
              (u := u₁) (c₁ := c₁) (c₂ := c₁ + 1) (by omega) (by omega) (by omega); omega
          · have := idTopWall_lt_of_lt (n := n) (r₁ := r₂) (s₁ := 1) (r₂ := r₁) (s₂ := 0)
              (u := u₁) (c₁ := c₁) (c₂ := c₁ + 1) (by omega) (by omega) (by omega); omega
        subst hr_eq; exact hnes rfl
    -- Helper: Bridge + Vertical yields the desired witness.
    have hfrom_BV : ∀ {a b av bv : ℕ}
        {ub vb uv vv : {z // z ∈ (rgcnMainInstance G k).graph.vertices}},
        a < n → b < n → a < b → graphAdjIdx G a b = true →
        (av, bv) ∈ rgcnEdges G → rgcnColIdx n av = rgcnColIdx n bv →
        (idPort n a b : ℝ) < y → y < (idPort n b a : ℝ) →
        (av : ℝ) < y → y < (bv : ℝ) →
        linearInterp (rgcnColPos n pos (idPort n a b) : ℝ) (idPort n a b : ℝ)
          (rgcnColPos n pos (idPort n b a) : ℝ) (idPort n b a : ℝ) y =
        linearInterp (rgcnColPos n pos av : ℝ) (av : ℝ) (rgcnColPos n pos bv : ℝ) (bv : ℝ) y →
        s(ub.val, vb.val) = s(idPort n a b, idPort n b a) →
        s(uv.val, vv.val) = s(av, bv) →
        s(s(u₁, v₁), s(u₂, v₂)) = s(s(ub, vb), s(uv, vv)) →
        ∃ key : (Fin n × Fin n) × (Fin n × Fin C),
          key.1.1.val < key.1.2.val ∧ graphAdjIdx G key.1.1.val key.1.2.val = true ∧
          min ((posEquiv key.1.1).val * (C + 1) + (W + key.1.2.val))
              ((posEquiv key.1.2).val * (C + 1) + (W + key.1.1.val)) <
            (posEquiv key.2.1).val * (C + 1) + key.2.2.val ∧
          (posEquiv key.2.1).val * (C + 1) + key.2.2.val <
            max ((posEquiv key.1.1).val * (C + 1) + (W + key.1.2.val))
              ((posEquiv key.1.2).val * (C + 1) + (W + key.1.1.val)) ∧
          ∃ av' bv' : ℕ, (av', bv') ∈ rgcnEdges G ∧
            rgcnColIdx n av' = (key.2.1.val, key.2.2.val) ∧
            rgcnColIdx n bv' = (key.2.1.val, key.2.2.val) ∧
            (av' : ℝ) < y ∧ y < (bv' : ℝ) ∧
            (idPort n key.1.1.val key.1.2.val : ℝ) < y ∧
            y < (idPort n key.1.2.val key.1.1.val : ℝ) ∧
            linearInterp ((posEquiv key.1.1).val * (C + 1) + (W + key.1.2.val) : ℝ)
              (idPort n key.1.1.val key.1.2.val : ℝ)
              ((posEquiv key.1.2).val * (C + 1) + (W + key.1.1.val) : ℝ)
              (idPort n key.1.2.val key.1.1.val : ℝ) y =
              ((posEquiv key.2.1).val * (C + 1) + key.2.2.val : ℝ) ∧
            (∃ (u₁' v₁' u₂' v₂' : {z // z ∈ (rgcnMainInstance G k).graph.vertices}),
              s(s(u₁, v₁), s(u₂, v₂)) = s(s(u₁', v₁'), s(u₂', v₂')) ∧
              s(u₁'.val, v₁'.val) =
                s(idPort n key.1.1.val key.1.2.val, idPort n key.1.2.val key.1.1.val) ∧
              s(u₂'.val, v₂'.val) = s(av', bv')) := by
      intro a b av bv ub vb uv vv ha hb hab hadj hav hv hlb hhb hlv hhv hxe hsb hsv hpair
      have hbw := rgcnColIdx_bounds hn (rgcnEdges_lt_and_mem hn hav).2.1
      let w := (rgcnColIdx n av).1
      let d := (rgcnColIdx n av).2
      have hcol_av : rgcnColIdx n av = (w, d) := rfl
      have hcol_bv : rgcnColIdx n bv = (w, d) := hv.symm
      have hcp_v : rgcnColPos n pos av = rgcnColPos n pos bv := by unfold rgcnColPos; rw [hv]
      rw [hcp_v] at hxe
      simp only [linearInterp_eq, sub_self, mul_zero, add_zero] at hxe
      change linearInterp (rgcnColPos n pos (idPort n a b) : ℝ) (idPort n a b : ℝ)
          (rgcnColPos n pos (idPort n b a) : ℝ) (idPort n b a : ℝ) y =
          (rgcnColPos n pos bv : ℝ) at hxe
      have hpa : rgcnColPos n pos (idPort n a b) =
          (posEquiv ⟨a, ha⟩).val * (C + 1) + (W + b) := by
        unfold rgcnColPos; rw [rgcnColIdx_idPort ha hb hab.ne]; simp [pos, ha, C, W]
      have hpb : rgcnColPos n pos (idPort n b a) =
          (posEquiv ⟨b, hb⟩).val * (C + 1) + (W + a) := by
        unfold rgcnColPos; rw [rgcnColIdx_idPort hb ha hab.ne']; simp [pos, hb, C, W]
      have hw_lt : w < n := hbw.1
      have hpv : rgcnColPos n pos bv = (posEquiv ⟨w, hbw.1⟩).val * (C + 1) + d := by
        unfold rgcnColPos; rw [hcol_bv]; simp [pos, hw_lt, C]
      rw [hpa, hpb, hpv] at hxe
      have hne_ab_id : (idPort n a b : ℝ) ≠ (idPort n b a : ℝ) := by
        have : idPort n b a = idPort n a b + 1 := by
          simp only [idPort_eq]; simp [hab, not_lt.mpr hab.le]; omega
        exact_mod_cast (by omega : idPort n a b ≠ idPort n b a)
      have hlt_ab_id : idPort n a b < idPort n b a := by
        simp only [idPort_eq]; simp [hab, not_lt.mpr hab.le]
      have hne_X : (posEquiv ⟨a, ha⟩).val * (C + 1) + (W + b) ≠
          (posEquiv ⟨b, hb⟩).val * (C + 1) + (W + a) := by
        intro heq
        have hpa' := rgcnColPos_inj_of_pos_inj (c₁ := W + b) (c₂ := W + a)
          hpos_inj ha (by omega) hb (by omega)
          (by simp only [pos, ha, hb, ↓reduceDIte]; exact heq)
        omega
      have hbet : min ((posEquiv ⟨a, ha⟩).val * (C + 1) + (W + b))
            ((posEquiv ⟨b, hb⟩).val * (C + 1) + (W + a)) <
            (posEquiv ⟨w, hbw.1⟩).val * (C + 1) + d ∧
          (posEquiv ⟨w, hbw.1⟩).val * (C + 1) + d <
          max ((posEquiv ⟨a, ha⟩).val * (C + 1) + (W + b))
            ((posEquiv ⟨b, hb⟩).val * (C + 1) + (W + a)) := by
        have hxe' : linearInterp (((posEquiv ⟨a, ha⟩).val * (C + 1) + (W + b) : ℕ) : ℝ)
            (idPort n a b : ℝ) (((posEquiv ⟨b, hb⟩).val * (C + 1) + (W + a) : ℕ) : ℝ)
            (idPort n b a : ℝ) y = (((posEquiv ⟨w, hbw.1⟩).val * (C + 1) + d : ℕ) : ℝ) := by
          simpa using hxe
        have hbet_lin := linearInterp_between_unsorted
          (x₁ := (((posEquiv ⟨a, ha⟩).val * (C + 1) + (W + b) : ℕ) : ℝ))
          (x₂ := (((posEquiv ⟨b, hb⟩).val * (C + 1) + (W + a) : ℕ) : ℝ)) hne_ab_id
          (by rw [min_eq_left (Nat.cast_le.mpr hlt_ab_id.le)]; exact hlb)
          (by rw [max_eq_right (Nat.cast_le.mpr hlt_ab_id.le)]; exact hhb)
        rcases lt_or_gt_of_ne hne_X with hltX | hgtX
        · have hb' := hbet_lin.1 (by exact_mod_cast hltX); rw [hxe'] at hb'
          rw [min_eq_left hltX.le, max_eq_right hltX.le]
          exact ⟨by exact_mod_cast hb'.1, by exact_mod_cast hb'.2⟩
        · have hb' := hbet_lin.2 (by exact_mod_cast hgtX); rw [hxe'] at hb'
          rw [min_eq_right hgtX.le, max_eq_left hgtX.le]
          exact ⟨by exact_mod_cast hb'.1, by exact_mod_cast hb'.2⟩
      refine ⟨((⟨a, ha⟩, ⟨b, hb⟩), (⟨w, hbw.1⟩, ⟨d, hbw.2⟩)), hab, hadj, hbet.1, hbet.2,
        av, bv, hav, hcol_av, hcol_bv, hlv, hhv, hlb, hhb, ?_, ub, vb, uv, vv, hpair, hsb, hsv⟩
      simpa [Nat.cast_add, Nat.cast_mul] using hxe
    -- Note that `s(a₁, b₁) ≠ s(a₂, b₂)` follows from `hne : s(u₁, v₁) ≠ s(u₂, v₂)`.
    have hnes : s(a₁, b₁) ≠ s(a₂, b₂) := fun heq ↦ by
      rw [← hsym₁, ← hsym₂] at heq
      apply hne
      rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [Sym2.eq_iff]; exact Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩
      · rw [Sym2.eq_iff]; exact Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩
    -- Exhaust the 3 × 3 edge-type table!
    rcases rgcnEdges_three_types hn hab₁ with hv₁ | ⟨r₁, hr₁, u₁', hu₁', c₁', hc₁', hcs₁⟩ |
        ⟨a, ha, b, hb, hab, hadj, rfl, rfl⟩ <;>
      rcases rgcnEdges_three_types hn hab₂ with hv₂ | ⟨r₂, hr₂, u₂', hu₂', c₂', hc₂', hcs₂⟩ |
        ⟨a', ha', b', hb', hab', hadj', rfl, rfl⟩
    · exact absurd (hno_VV hab₁ hab₂ hv₁ hv₂ hlo₁ hhi₁ hlo₂ hhi₂ hnes hx) id
    · exact absurd (hno_RV hr₂ hu₂' hc₂' hcs₂ hv₁ hlo₂ hhi₂ hx.symm) id
    · exact hfrom_BV ha' hb' hab' hadj' hab₁ hv₁ hlo₂ hhi₂ hlo₁ hhi₁ hx.symm hsym₂ hsym₁
        Sym2.eq_swap
    · exact absurd (hno_RV hr₁ hu₁' hc₁' hcs₁ hv₂ hlo₁ hhi₁ hx) id
    · exact absurd (hno_RR hr₁ hu₁' hc₁' hr₂ hu₂' hc₂' hcs₁ hcs₂ hnes hlo₁ hhi₁ hlo₂ hhi₂ hx) id
    · exact absurd (hno_RB hr₁ hu₁' hc₁' ha' hb' hcs₁ hlo₁ hhi₁ hlo₂ hhi₂) id
    · exact hfrom_BV ha hb hab hadj hab₂ hv₂ hlo₁ hhi₁ hlo₂ hhi₂ hx hsym₁ hsym₂ rfl
    · exact absurd (hno_RB hr₂ hu₂' hc₂' ha hb hcs₂ hlo₂ hhi₂ hlo₁ hhi₁) id
    · exact absurd (hno_BB ha hb hab ha' hb' hab' hnes hlo₁ hhi₁ hlo₂ hhi₂) id
  -- Define the target finite set `S_cross` of `(a, b, w, d)` keys and inject `D.crossingSet`.
  let S_cross : Finset ((Fin n × Fin n) × (Fin n × Fin C)) :=
    (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))) ×ˢ
     ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin C)))).filter fun t ↦
      t.1.1.val < t.1.2.val ∧ graphAdjIdx G t.1.1.val t.1.2.val = true ∧
      min ((posEquiv t.1.1).val * (C + 1) + (W + t.1.2.val))
          ((posEquiv t.1.2).val * (C + 1) + (W + t.1.1.val)) <
        (posEquiv t.2.1).val * (C + 1) + t.2.2.val ∧
      (posEquiv t.2.1).val * (C + 1) + t.2.2.val <
        max ((posEquiv t.1.1).val * (C + 1) + (W + t.1.2.val))
          ((posEquiv t.1.2).val * (C + 1) + (W + t.1.1.val))
  have hD_le_S : D.crossingCount ≤ (S_cross.card : ℕ∞) := by
    rw [ReebDrawing.crossingCount_eq_encard]
    let g : D.crossingSet → S_cross := fun q ↦
      ⟨(hcross_BV q.1 q.2).choose, by
        have hp := (hcross_BV q.1 q.2).choose_spec
        simp only [S_cross, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩⟩
    have hg_inj : Function.Injective g := by
      intro q₁ q₂ hEq
      have hp1 := (hcross_BV q₁.1 q₁.2).choose_spec
      have hp2 := (hcross_BV q₂.1 q₂.2).choose_spec
      have hk_eq : (hcross_BV q₁.1 q₁.2).choose = (hcross_BV q₂.1 q₂.2).choose :=
        congrArg Subtype.val hEq
      let key := (hcross_BV q₁.1 q₁.2).choose
      have hp2' := hk_eq ▸ hp2
      obtain ⟨av₁, bv₁, hav₁, hca₁, hcb₁, hlv₁, hhv₁, _, _, hlin₁,
        u₁, v₁, u₂, v₂, hp_eq₁, hsb₁, hsv₁⟩ := hp1.2.2.2.2
      obtain ⟨av₂, bv₂, hav₂, hca₂, hcb₂, hlv₂, hhv₂, _, _, hlin₂,
        u₁', v₁', u₂', v₂', hp_eq₂, hsb₂, hsv₂⟩ := hp2'.2.2.2.2
      have hlt_ab : key.1.1.val < key.1.2.val := hp1.1
      have hne_X : ((posEquiv key.1.1).val * (C + 1) + (W + key.1.2.val) : ℝ) ≠
          ((posEquiv key.1.2).val * (C + 1) + (W + key.1.1.val) : ℝ) := by
        intro heq
        have hnat : (posEquiv key.1.1).val * (C + 1) + (W + key.1.2.val) =
            (posEquiv key.1.2).val * (C + 1) + (W + key.1.1.val) := by exact_mod_cast heq
        have hpair := rgcnColPos_inj_of_pos_inj (c₁ := W + key.1.2.val) (c₂ := W + key.1.1.val)
          hpos_inj key.1.1.isLt (by omega) key.1.2.isLt (by omega)
          (by simp only [pos, key.1.1.isLt, key.1.2.isLt, ↓reduceDIte]; exact hnat)
        omega
      have hne_Y : (idPort n key.1.1.val key.1.2.val : ℝ) ≠
          (idPort n key.1.2.val key.1.1.val : ℝ) := by
        have : idPort n key.1.2.val key.1.1.val = idPort n key.1.1.val key.1.2.val + 1 := by
          simp only [idPort_eq]; simp [hlt_ab, not_lt.mpr hlt_ab.le]; omega
        exact_mod_cast (by omega : idPort n key.1.1.val key.1.2.val ≠
          idPort n key.1.2.val key.1.1.val)
      have hy_eq : q₁.1.2 = q₂.1.2 := linearInterp_inj_y hne_X hne_Y (hlin₁.trans hlin₂.symm)
      rw [← hy_eq] at hlv₂ hhv₂
      have ⟨hav_eq, hbv_eq⟩ := rgcn_vertEdge_disjoint_open hn hav₁ hav₂
        (hca₁.trans hcb₁.symm) (hca₂.trans hcb₂.symm) (hca₁.trans hca₂.symm)
        hlv₁ hhv₁ hlv₂ hhv₂
      rw [← hav_eq, ← hbv_eq] at hsv₂
      have hsub_eq : ∀ {x y x' y' : {z // z ∈ (rgcnMainInstance G k).graph.vertices}},
          s(x.val, y.val) = s(x'.val, y'.val) → s(x, y) = s(x', y') := by
        intro x y x' y' h
        rcases Sym2.eq_iff.mp h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [Sym2.eq_iff]; exact Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩
        · rw [Sym2.eq_iff]; exact Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩
      have he1_eq : s(u₁, v₁) = s(u₁', v₁') := hsub_eq (hsb₁.trans hsb₂.symm)
      have he2_eq : s(u₂, v₂) = s(u₂', v₂') := hsub_eq (hsv₁.trans hsv₂.symm)
      have hp_eq : q₁.1.1 = q₂.1.1 := by rw [hp_eq₁, hp_eq₂, he1_eq, he2_eq]
      exact Subtype.ext (Prod.ext hp_eq hy_eq)
    have hcard_le : ENat.card D.crossingSet ≤ ENat.card S_cross :=
      ENat.card_le_card_of_injective hg_inj
    rw [← Set.encard_coe_eq_coe_finsetCard, ← ENat.card_coe_set_eq]
    simpa [ENat.card_coe_set_eq] using hcard_le
  -- Bound `S_cross.card ≤ 2 * W * k + n^4` by splitting pure columns vs port columns.
  let S_pure := S_cross.filter fun t ↦ t.2.2.val < W ∨ W + n ≤ t.2.2.val
  let S_port := S_cross.filter fun t ↦ ¬ (t.2.2.val < W ∨ W + n ≤ t.2.2.val)
  have hS_split : S_cross.card ≤ S_pure.card + S_port.card := by
    have hunion : S_cross = S_pure ∪ S_port := by
      ext t; simp only [S_pure, S_port, Finset.mem_union, Finset.mem_filter]; tauto
    rw [hunion]; exact Finset.card_union_le S_pure S_port
  have hS_pure_card : S_pure.card = 2 * W * olaCost G.induced f := by
    let E_lt := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
      fun p ↦ p.1.val < p.2.val ∧ graphAdjIdx G p.1.val p.2.val = true
    have hcard_sigma : S_pure.card =
        ∑ e ∈ E_lt, (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin C))).filter
          fun p ↦ (p.2.val < W ∨ W + n ≤ p.2.val) ∧
            min ((posEquiv e.1).val * (C + 1) + (W + e.2.val))
                ((posEquiv e.2).val * (C + 1) + (W + e.1.val)) <
              (posEquiv p.1).val * (C + 1) + p.2.val ∧
            (posEquiv p.1).val * (C + 1) + p.2.val <
              max ((posEquiv e.1).val * (C + 1) + (W + e.2.val))
                ((posEquiv e.2).val * (C + 1) + (W + e.1.val))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun t _ ↦ ⟨t.1, t.2⟩) ?_ ?_ ?_
      · intro t ht
        simp only [S_pure, S_cross, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at ht
        simp only [Finset.mem_sigma, E_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and]
        exact ⟨⟨ht.1.1, ht.1.2.1⟩, ht.2, ht.1.2.2.1, ht.1.2.2.2⟩
      · intro t₁ _ t₂ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨e, p⟩ h
        simp only [Finset.mem_sigma, E_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at h
        refine ⟨(e, p), ?_, rfl⟩
        simp only [S_pure, S_cross, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and]
        exact ⟨⟨h.1.1, h.1.2, h.2.2.1, h.2.2.2⟩, h.2.1⟩
    rw [hcard_sigma]
    have hterm : ∀ e ∈ E_lt,
        (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin C))).filter fun p ↦
          (p.2.val < W ∨ W + n ≤ p.2.val) ∧
          min ((posEquiv e.1).val * (C + 1) + (W + e.2.val))
              ((posEquiv e.2).val * (C + 1) + (W + e.1.val)) <
            (posEquiv p.1).val * (C + 1) + p.2.val ∧
          (posEquiv p.1).val * (C + 1) + p.2.val <
            max ((posEquiv e.1).val * (C + 1) + (W + e.2.val))
              ((posEquiv e.2).val * (C + 1) + (W + e.1.val))).card =
        2 * W * Nat.dist (posEquiv e.1).val (posEquiv e.2).val := by
      intro e he
      simp only [E_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
      exact card_pure_cols_between hn posEquiv (fun h ↦ by rw [h] at he; omega)
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_ola]
  have hS_port_card : S_port.card ≤ n * n * n * n := by
    have hsub : S_port ⊆
        ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))) ×ˢ
        ((Finset.univ : Finset (Fin n)) ×ˢ
          ((Finset.univ : Finset (Fin C)).filter fun d ↦ W ≤ d.val ∧ d.val < W + n)) := by
      intro t ht
      simp only [S_port, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht ⊢
      omega
    have hcard_dPort : ((Finset.univ : Finset (Fin C)).filter fun d ↦
        W ≤ d.val ∧ d.val < W + n).card = n := by
      have hbij : ((Finset.univ : Finset (Fin C)).filter fun d ↦
          W ≤ d.val ∧ d.val < W + n).card = (Finset.range n).card := by
        refine Finset.card_bij (fun d _ ↦ d.val - W) ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
          rw [Finset.mem_range]; omega
        · intro d₁ hd₁ d₂ hd₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
          exact Fin.ext (by omega)
        · intro x hx; rw [Finset.mem_range] at hx
          exact ⟨⟨W + x, by omega⟩, by simp [hx], by dsimp; omega⟩
      rw [hbij, Finset.card_range]
    calc S_port.card
        ≤ (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))) ×ˢ
            ((Finset.univ : Finset (Fin n)) ×ˢ
              ((Finset.univ : Finset (Fin C)).filter fun d ↦ W ≤ d.val ∧ d.val < W + n))).card :=
          Finset.card_le_card hsub
      _ = n * n * (n * n) := by simp [Finset.card_product, hcard_dPort]
      _ = n * n * n * n := by ring
  have hS_lt : S_cross.card < 2 * W * k + n * n * n * n + 1 := by
    have hmul : 2 * W * olaCost G.induced f ≤ 2 * W * k := Nat.mul_le_mul_left (2 * W) hf_cost
    omega
  change RG.crossingNumber < ((2 * W * k + n * n * n * n + 1 : ℕ) : ℕ∞)
  calc RG.crossingNumber
      ≤ D.crossingCount := ReebGraph.crossingNumber_le RG D
    _ ≤ (S_cross.card : ℕ∞) := hD_le_S
    _ < ((2 * W * k + n * n * n * n + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr hS_lt

end

end Papers.arxiv_2504_21329
