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

public import Papers.arxiv_2504_21329.NPHardnessDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Classification of the RGCN Brick-Wall Gadget (Section 4.2)

This module proves band bounds, vertex-ID injectivity, 5-band vertex classification, and the exact
8-family directed-edge characterization (`rgcnEdges_mem_iff`, `rgcnEdges_lt_and_mem`) for the
brick-wall gadget `rgcnMainReebGraph G k`.

## Main definitions

* `rgcnMainReebGraph`: the canonical `ReebGraph` structure on `rgcnMainInstance G k`.

## Main results

* `mem_rgcnVertices_cases`: 5-band classification of every vertex in `rgcnVertices G`.
* `rgcnEdges_mem_iff`: exact 8-family characterization of `rgcnEdges G`.
* `rgcnEdges_lt_and_mem`: every `(a, b) ∈ rgcnEdges G` has `a < b` and endpoints in
  `rgcnVertices G`.
* `rgcnMain_mem_downNeighbors_iff`, `rgcnMain_mem_upNeighbors_iff`: directed-edge characterization
  of downward and upward neighbors.
-/

open Cslib.Complexity

namespace Papers.arxiv_2504_21329

public section

/-! ### Band Bounds, ID Injectivity, and Vertex/Edge Classification -/

/-- Basic positivity inequalities on `rgcnW`, `rgcnC`, `rgcnR` for `2 ≤ n`. -/
theorem rgcn_params_pos {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ rgcnW n ∧ rgcnW n + n < rgcnC n ∧ 4 ≤ rgcnC n ∧ 1 ≤ rgcnR n := by
  simp only [rgcnC_eq, rgcnR_eq]
  simp only [rgcnW_eq]
  have hsq : 4 ≤ n * n := by nlinarith
  have hq : 16 ≤ (n * n) * (n * n) := by nlinarith
  have h4 : n * n * n * n = (n * n) * (n * n) := by ring
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Every bottom-leaf ID lies strictly below `rgcnBotWallBase n`. -/
theorem idBotLeaf_lt {n u c : ℕ} (hu : u < n) (hc : c < rgcnC n) :
    idBotLeaf n u c < rgcnBotWallBase n := by
  simp only [idBotLeaf_eq, rgcnBotWallBase_eq]; nlinarith

/-- Every bottom-wall ID lies in `[rgcnBotWallBase n, rgcnPortBase n)`. -/
theorem idBotWall_bounds {n r s u c : ℕ} (hr : r < rgcnR n) (hs : s < 2)
    (hu : u < n) (hc : c < rgcnC n) :
    rgcnBotWallBase n ≤ idBotWall n r s u c ∧ idBotWall n r s u c < rgcnPortBase n := by
  simp only [idBotWall_eq, rgcnBotWallBase_eq, rgcnPortBase_eq]
  have h1 : (r * 2 + s) * n + u + 1 ≤ 2 * rgcnR n * n := by nlinarith
  have h2 : (((r * 2 + s) * n + u) + 1) * rgcnC n ≤ 2 * rgcnR n * n * rgcnC n := by
    have := Nat.mul_le_mul_right (rgcnC n) h1
    simpa [Nat.mul_assoc] using this
  exact ⟨by omega, by nlinarith⟩

/-- Every port ID lies in `[rgcnPortBase n, rgcnTopWallBase n)`. -/
theorem idPort_bounds {n u v : ℕ} (hu : u < n) (hv : v < n) :
    rgcnPortBase n ≤ idPort n u v ∧ idPort n u v < rgcnTopWallBase n := by
  simp only [idPort_eq, rgcnTopWallBase_eq]
  split_ifs
  · have : u * n + v < n * n := by nlinarith
    exact ⟨by omega, by nlinarith⟩
  · have : v * n + u < n * n := by nlinarith
    exact ⟨by omega, by nlinarith⟩

/-- Every top-wall ID lies in `[rgcnTopWallBase n, rgcnTopLeafBase n)`. -/
theorem idTopWall_bounds {n r s u c : ℕ} (hr : r < rgcnR n) (hs : s < 2)
    (hu : u < n) (hc : c < rgcnC n) :
    rgcnTopWallBase n ≤ idTopWall n r s u c ∧ idTopWall n r s u c < rgcnTopLeafBase n := by
  simp only [idTopWall_eq, rgcnTopLeafBase_eq]
  have h1 : (r * 2 + s) * n + u + 1 ≤ 2 * rgcnR n * n := by nlinarith
  have h2 : (((r * 2 + s) * n + u) + 1) * rgcnC n ≤ 2 * rgcnR n * n * rgcnC n := by
    have := Nat.mul_le_mul_right (rgcnC n) h1
    simpa [Nat.mul_assoc] using this
  exact ⟨by omega, by nlinarith⟩

/-- Every top-leaf ID is at least `rgcnTopLeafBase n`. -/
theorem idTopLeaf_ge {n u c : ℕ} : rgcnTopLeafBase n ≤ idTopLeaf n u c := by
  simp only [idTopLeaf_eq]; omega

/-- Band-base monotonicity `rgcnBotWallBase ≤ rgcnPortBase ≤ rgcnTopWallBase ≤ rgcnTopLeafBase`. -/
theorem rgcn_band_order (n : ℕ) :
    rgcnBotWallBase n ≤ rgcnPortBase n ∧
    rgcnPortBase n ≤ rgcnTopWallBase n ∧
    rgcnTopWallBase n ≤ rgcnTopLeafBase n := by
  simp only [rgcnBotWallBase_eq, rgcnPortBase_eq, rgcnTopWallBase_eq, rgcnTopLeafBase_eq]
  refine ⟨by omega, by omega, by omega⟩

/-- Injectivity of `idBotLeaf n` on `u < n, c < rgcnC n`. -/
theorem idBotLeaf_inj {n u₁ c₁ u₂ c₂ : ℕ} (hc₁ : c₁ < rgcnC n) (hc₂ : c₂ < rgcnC n)
    (h : idBotLeaf n u₁ c₁ = idBotLeaf n u₂ c₂) : u₁ = u₂ ∧ c₁ = c₂ := by
  simp only [idBotLeaf_eq] at h
  have hu : u₁ = u₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  subst hu; exact ⟨rfl, by omega⟩

/-- Injectivity of `idBotWall n` on `s < 2, u < n, c < rgcnC n`. -/
theorem idBotWall_inj {n r₁ s₁ u₁ c₁ r₂ s₂ u₂ c₂ : ℕ}
    (hs₁ : s₁ < 2) (hu₁ : u₁ < n) (hc₁ : c₁ < rgcnC n)
    (hs₂ : s₂ < 2) (hu₂ : u₂ < n) (hc₂ : c₂ < rgcnC n)
    (h : idBotWall n r₁ s₁ u₁ c₁ = idBotWall n r₂ s₂ u₂ c₂) :
    r₁ = r₂ ∧ s₁ = s₂ ∧ u₁ = u₂ ∧ c₁ = c₂ := by
  simp only [idBotWall_eq] at h
  have hq : (r₁ * 2 + s₁) * n + u₁ = (r₂ * 2 + s₂) * n + u₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hc : c₁ = c₂ := by rw [hq] at h; omega
  have hrs : r₁ * 2 + s₁ = r₂ * 2 + s₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  exact ⟨by omega, by omega, by rw [hrs] at hq; omega, hc⟩

/-- Injectivity of `idTopWall n` on `s < 2, u < n, c < rgcnC n`. -/
theorem idTopWall_inj {n r₁ s₁ u₁ c₁ r₂ s₂ u₂ c₂ : ℕ}
    (hs₁ : s₁ < 2) (hu₁ : u₁ < n) (hc₁ : c₁ < rgcnC n)
    (hs₂ : s₂ < 2) (hu₂ : u₂ < n) (hc₂ : c₂ < rgcnC n)
    (h : idTopWall n r₁ s₁ u₁ c₁ = idTopWall n r₂ s₂ u₂ c₂) :
    r₁ = r₂ ∧ s₁ = s₂ ∧ u₁ = u₂ ∧ c₁ = c₂ := by
  simp only [idTopWall_eq] at h
  have hq : (r₁ * 2 + s₁) * n + u₁ = (r₂ * 2 + s₂) * n + u₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hc : c₁ = c₂ := by rw [hq] at h; omega
  have hrs : r₁ * 2 + s₁ = r₂ * 2 + s₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  exact ⟨by omega, by omega, by rw [hrs] at hq; omega, hc⟩

/-- Injectivity of `idPort n` on distinct pairs `u ≠ v`. -/
theorem idPort_inj {n u₁ v₁ u₂ v₂ : ℕ}
    (hu₁ : u₁ < n) (hv₁ : v₁ < n) (_hne₁ : u₁ ≠ v₁)
    (hu₂ : u₂ < n) (hv₂ : v₂ < n) (_hne₂ : u₂ ≠ v₂)
    (h : idPort n u₁ v₁ = idPort n u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  simp only [idPort_eq] at h
  split_ifs at h with h1 h2 h2
  · have hq : u₁ * n + v₁ = u₂ * n + v₂ := by omega
    have hu : u₁ = u₂ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    subst hu; exact ⟨rfl, by omega⟩
  · omega
  · omega
  · have hq : v₁ * n + u₁ = v₂ * n + u₂ := by omega
    have hv : v₁ = v₂ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    subst hv; exact ⟨by omega, rfl⟩

/-- Injectivity of `idTopLeaf n` on `c < rgcnC n`. -/
theorem idTopLeaf_inj {n u₁ c₁ u₂ c₂ : ℕ} (hc₁ : c₁ < rgcnC n) (hc₂ : c₂ < rgcnC n)
    (h : idTopLeaf n u₁ c₁ = idTopLeaf n u₂ c₂) : u₁ = u₂ ∧ c₁ = c₂ := by
  simp only [idTopLeaf_eq] at h
  have hu : u₁ = u₂ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  subst hu; exact ⟨rfl, by omega⟩

/-- Bounds for `idBotWallBot` and `idBotWallTop`. -/
theorem idBotWallBot_bounds {n r u c : ℕ} (hn : 2 ≤ n) (hr : r < rgcnR n)
    (hu : u < n) (hc : c < rgcnC n) :
    rgcnBotWallBase n ≤ idBotWallBot n r u c ∧ idBotWallBot n r u c < rgcnPortBase n := by
  simp only [idBotWallBot_eq]
  split_ifs
  · exact idBotWall_bounds hr (by omega) hu (by have := (rgcn_params_pos hn).2.2.1; omega)
  · exact idBotWall_bounds hr (by omega) hu hc

theorem idBotWallTop_bounds {n r u c : ℕ} (hr : r < rgcnR n) (hu : u < n) (hc : c < rgcnC n) :
    rgcnBotWallBase n ≤ idBotWallTop n r u c ∧ idBotWallTop n r u c < rgcnPortBase n := by
  simp only [idBotWallTop_eq]
  split_ifs
  · exact idBotWall_bounds hr (by omega) hu hc
  · exact idBotWall_bounds hr (by omega) hu hc

theorem idTopWallBot_bounds {n r u c : ℕ} (hn : 2 ≤ n) (hr : r < rgcnR n)
    (hu : u < n) (hc : c < rgcnC n) :
    rgcnTopWallBase n ≤ idTopWallBot n r u c ∧ idTopWallBot n r u c < rgcnTopLeafBase n := by
  simp only [idTopWallBot_eq]
  split_ifs
  · exact idTopWall_bounds hr (by omega) hu (by have := (rgcn_params_pos hn).2.2.1; omega)
  · exact idTopWall_bounds hr (by omega) hu hc

theorem idTopWallTop_bounds {n r u c : ℕ} (hr : r < rgcnR n) (hu : u < n) (hc : c < rgcnC n) :
    rgcnTopWallBase n ≤ idTopWallTop n r u c ∧ idTopWallTop n r u c < rgcnTopLeafBase n := by
  simp only [idTopWallTop_eq]
  split_ifs
  · exact idTopWall_bounds hr (by omega) hu hc
  · exact idTopWall_bounds hr (by omega) hu hc

/-- Membership in `rgcnBotWallBot` and `rgcnBotWallTop` in `rgcnVertices G`. -/
theorem idBotWallBot_mem_rgcnVertices (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) {r u c : ℕ}
    (hr : r < rgcnR G.distinctVertices.length) (hu : u < G.distinctVertices.length)
    (hc : c < rgcnC G.distinctVertices.length) :
    idBotWallBot G.distinctVertices.length r u c ∈ rgcnVertices G := by
  have hC4 := (rgcn_params_pos hn).2.2.1
  simp only [idBotWallBot_eq]; split_ifs with hc0
  · exact idBotWall_mem_rgcnVertices G hr (by omega) hu (by omega) (Or.inr ⟨rfl, by omega⟩)
  · exact idBotWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inl ⟨rfl, by omega⟩)

theorem idBotWallTop_mem_rgcnVertices (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) {r u c : ℕ}
    (hr : r < rgcnR G.distinctVertices.length) (hu : u < G.distinctVertices.length)
    (hc : c < rgcnC G.distinctVertices.length) :
    idBotWallTop G.distinctVertices.length r u c ∈ rgcnVertices G := by
  have hC4 := (rgcn_params_pos hn).2.2.1
  simp only [idBotWallTop_eq]; split_ifs with hc1
  · exact idBotWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inr ⟨rfl, hc1⟩)
  · exact idBotWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inl ⟨rfl, by omega⟩)

theorem idTopWallBot_mem_rgcnVertices (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) {r u c : ℕ}
    (hr : r < rgcnR G.distinctVertices.length) (hu : u < G.distinctVertices.length)
    (hc : c < rgcnC G.distinctVertices.length) :
    idTopWallBot G.distinctVertices.length r u c ∈ rgcnVertices G := by
  have hC4 := (rgcn_params_pos hn).2.2.1
  simp only [idTopWallBot_eq]; split_ifs with hc0
  · exact idTopWall_mem_rgcnVertices G hr (by omega) hu (by omega) (Or.inr ⟨rfl, by omega⟩)
  · exact idTopWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inl ⟨rfl, by omega⟩)

theorem idTopWallTop_mem_rgcnVertices (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) {r u c : ℕ}
    (hr : r < rgcnR G.distinctVertices.length) (hu : u < G.distinctVertices.length)
    (hc : c < rgcnC G.distinctVertices.length) :
    idTopWallTop G.distinctVertices.length r u c ∈ rgcnVertices G := by
  have hC4 := (rgcn_params_pos hn).2.2.1
  simp only [idTopWallTop_eq]; split_ifs with hc1
  · exact idTopWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inr ⟨rfl, hc1⟩)
  · exact idTopWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inl ⟨rfl, by omega⟩)

/-- Exhaustive 5-band classification of every vertex in `rgcnVertices G`. -/
theorem mem_rgcnVertices_cases {G : Cslib.Complexity.Graph} (hn : 2 ≤ G.distinctVertices.length)
    {w : ℕ} (hw : w ∈ rgcnVertices G) :
    (∃ u < G.distinctVertices.length, ∃ c < rgcnC G.distinctVertices.length,
      w = idBotLeaf G.distinctVertices.length u c) ∨
    (∃ r < rgcnR G.distinctVertices.length, ∃ s < 2, ∃ u < G.distinctVertices.length,
      ∃ c < rgcnC G.distinctVertices.length,
      ((s = 0 ∧ 0 < c) ∨ (s = 1 ∧ c + 1 < rgcnC G.distinctVertices.length)) ∧
      w = idBotWall G.distinctVertices.length r s u c) ∨
    (∃ u < G.distinctVertices.length, ∃ v < G.distinctVertices.length,
      graphAdjIdx G u v = true ∧ w = idPort G.distinctVertices.length u v) ∨
    (∃ r < rgcnR G.distinctVertices.length, ∃ s < 2, ∃ u < G.distinctVertices.length,
      ∃ c < rgcnC G.distinctVertices.length,
      ((s = 0 ∧ 0 < c) ∨ (s = 1 ∧ c + 1 < rgcnC G.distinctVertices.length)) ∧
      w = idTopWall G.distinctVertices.length r s u c) ∨
    (∃ u < G.distinctVertices.length, ∃ c < rgcnC G.distinctVertices.length,
      w = idTopLeaf G.distinctVertices.length u c) := by
  have hC4 := (rgcn_params_pos hn).2.2.1
  simp only [rgcnVertices_eq] at hw
  set n := G.distinctVertices.length
  set C := rgcnC n
  set R := rgcnR n
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with (((h | h) | h) | h) | h
  · left
    refine ⟨w / C, (Nat.div_lt_iff_lt_mul (by omega)).mpr h,
      w % C, Nat.mod_lt _ (by omega), ?_⟩
    simp only [idBotLeaf_eq]; change w = w / C * C + w % C
    exact (Nat.div_add_mod' w C).symm
  · right; left
    rcases h with ⟨idx, ⟨hidx, hact⟩, rfl⟩
    let q := idx / (n * C)
    let rem := idx % (n * C)
    let r := q / 2
    let s := q % 2
    let u := rem / C
    let c := rem % C
    have hq_lt : q < 2 * R := by
      refine (Nat.div_lt_iff_lt_mul (by nlinarith)).mpr ?_
      have heq : 2 * R * (n * C) = 2 * R * n * C := by ring
      rw [heq]; exact hidx
    have hr_lt : r < R := by omega
    have hs_lt : s < 2 := Nat.mod_lt _ (by omega)
    have hrem_lt : rem < n * C := Nat.mod_lt _ (by nlinarith)
    have hu_lt : u < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem_lt
    have hc_lt : c < C := Nat.mod_lt _ (by omega)
    have hc_eq : idx % C = c := by
      have hdiv : C ∣ n * C := dvd_mul_left C n
      exact (Nat.mod_mod_of_dvd idx hdiv).symm
    have hidx_eq : ((r * 2 + s) * n + u) * C + c = idx := by
      have h1 : r * 2 + s = q := by dsimp [r, s]; omega
      have h2 : u * C + c = rem := Nat.div_add_mod' rem C
      have h3 : q * (n * C) + rem = idx := Nat.div_add_mod' idx (n * C)
      nlinarith
    refine ⟨r, hr_lt, s, hs_lt, u, hu_lt, c, hc_lt, ?_, ?_⟩
    · dsimp only [s, q]; rw [← hc_eq]; exact hact
    · simp only [idBotWall_eq]; change rgcnBotWallBase n + idx = rgcnBotWallBase n +
        ((r * 2 + s) * n + u) * C + c
      omega
  · right; right; left
    rcases h with ⟨a, ha, b, hb, hmem⟩
    split_ifs at hmem with hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨a, ha, b, hb, hc.2, ?_⟩
        simp only [idPort_eq]; simp [hc.1]
      · refine ⟨b, hb, a, ha, by rw [graphAdjIdx_symm G hb ha]; exact hc.2, ?_⟩
        simp only [idPort_eq]; simp [not_lt.mpr hc.1.le, Nat.add_assoc]
    · simp at hmem
  · right; right; right; left
    rcases h with ⟨idx, ⟨hidx, hact⟩, rfl⟩
    let q := idx / (n * C)
    let rem := idx % (n * C)
    let r := q / 2
    let s := q % 2
    let u := rem / C
    let c := rem % C
    have hq_lt : q < 2 * R := by
      refine (Nat.div_lt_iff_lt_mul (by nlinarith)).mpr ?_
      have heq : 2 * R * (n * C) = 2 * R * n * C := by ring
      rw [heq]; exact hidx
    have hr_lt : r < R := by omega
    have hs_lt : s < 2 := Nat.mod_lt _ (by omega)
    have hrem_lt : rem < n * C := Nat.mod_lt _ (by nlinarith)
    have hu_lt : u < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem_lt
    have hc_lt : c < C := Nat.mod_lt _ (by omega)
    have hc_eq : idx % C = c := (Nat.mod_mod_of_dvd idx (dvd_mul_left C n)).symm
    have hidx_eq : ((r * 2 + s) * n + u) * C + c = idx := by
      have h1 : r * 2 + s = q := by dsimp [r, s]; omega
      have h2 : u * C + c = rem := Nat.div_add_mod' rem C
      have h3 : q * (n * C) + rem = idx := Nat.div_add_mod' idx (n * C)
      nlinarith
    refine ⟨r, hr_lt, s, hs_lt, u, hu_lt, c, hc_lt, ?_, ?_⟩
    · dsimp only [s, q]; rw [← hc_eq]; exact hact
    · simp only [idTopWall_eq]; change rgcnTopWallBase n + idx = rgcnTopWallBase n +
        ((r * 2 + s) * n + u) * C + c
      omega
  · right; right; right; right
    rcases h with ⟨idx, hidx, rfl⟩
    refine ⟨idx / C, (Nat.div_lt_iff_lt_mul (by omega)).mpr hidx,
      idx % C, Nat.mod_lt _ (by omega), ?_⟩
    simp only [idTopLeaf_eq]
    change rgcnTopLeafBase n + idx = rgcnTopLeafBase n + (idx / C) * C + idx % C
    have := Nat.div_add_mod' idx C; omega

/-- Exact 8-family characterization of directed edges `(a, b) ∈ rgcnEdges G`. -/
theorem rgcnEdges_mem_iff (G : Cslib.Complexity.Graph) (a b : ℕ) :
    (a, b) ∈ rgcnEdges G ↔
      (∃ u < G.distinctVertices.length, ∃ c < rgcnC G.distinctVertices.length,
        a = idBotLeaf G.distinctVertices.length u c ∧
        b = idBotWallBot G.distinctVertices.length 0 u c) ∨
      (∃ r < rgcnR G.distinctVertices.length, ∃ u < G.distinctVertices.length,
        ∃ c < rgcnC G.distinctVertices.length,
        (0 < c ∧ c + 1 < rgcnC G.distinctVertices.length ∧
          a = idBotWall G.distinctVertices.length r 0 u c ∧
          b = idBotWall G.distinctVertices.length r 1 u c) ∨
        (c + 1 < rgcnC G.distinctVertices.length ∧
          a = idBotWall G.distinctVertices.length r 0 u (c + 1) ∧
          b = idBotWall G.distinctVertices.length r 1 u c)) ∨
      (∃ r < rgcnR G.distinctVertices.length - 1, ∃ u < G.distinctVertices.length,
        ∃ c < rgcnC G.distinctVertices.length,
        a = idBotWallTop G.distinctVertices.length r u c ∧
        b = idBotWallBot G.distinctVertices.length (r + 1) u c) ∨
      (∃ u < G.distinctVertices.length, ∃ c < rgcnC G.distinctVertices.length,
        (rgcnW G.distinctVertices.length ≤ c ∧
          c < rgcnW G.distinctVertices.length + G.distinctVertices.length ∧
          graphAdjIdx G u (c - rgcnW G.distinctVertices.length) = true ∧
          ((a = idBotWallTop G.distinctVertices.length (rgcnR G.distinctVertices.length - 1) u c ∧
            b = idPort G.distinctVertices.length u (c - rgcnW G.distinctVertices.length)) ∨
           (a = idPort G.distinctVertices.length u (c - rgcnW G.distinctVertices.length) ∧
            b = idTopWallBot G.distinctVertices.length 0 u c))) ∨
        (¬ (rgcnW G.distinctVertices.length ≤ c ∧
          c < rgcnW G.distinctVertices.length + G.distinctVertices.length ∧
          graphAdjIdx G u (c - rgcnW G.distinctVertices.length) = true) ∧
          a = idBotWallTop G.distinctVertices.length (rgcnR G.distinctVertices.length - 1) u c ∧
          b = idTopWallBot G.distinctVertices.length 0 u c)) ∨
      (∃ u < G.distinctVertices.length, ∃ v < G.distinctVertices.length,
        u < v ∧ graphAdjIdx G u v = true ∧
        a = idPort G.distinctVertices.length u v ∧ b = idPort G.distinctVertices.length v u) ∨
      (∃ r < rgcnR G.distinctVertices.length, ∃ u < G.distinctVertices.length,
        ∃ c < rgcnC G.distinctVertices.length,
        (0 < c ∧ c + 1 < rgcnC G.distinctVertices.length ∧
          a = idTopWall G.distinctVertices.length r 0 u c ∧
          b = idTopWall G.distinctVertices.length r 1 u c) ∨
        (c + 1 < rgcnC G.distinctVertices.length ∧
          a = idTopWall G.distinctVertices.length r 0 u (c + 1) ∧
          b = idTopWall G.distinctVertices.length r 1 u c)) ∨
      (∃ r < rgcnR G.distinctVertices.length - 1, ∃ u < G.distinctVertices.length,
        ∃ c < rgcnC G.distinctVertices.length,
        a = idTopWallTop G.distinctVertices.length r u c ∧
        b = idTopWallBot G.distinctVertices.length (r + 1) u c) ∨
      (∃ u < G.distinctVertices.length, ∃ c < rgcnC G.distinctVertices.length,
        a = idTopWallTop G.distinctVertices.length (rgcnR G.distinctVertices.length - 1) u c ∧
        b = idTopLeaf G.distinctVertices.length u c) := by
  simp only [rgcnEdges_eq, rgcnBotLeafEdges_eq, rgcnBotWallInnerEdges_eq,
    rgcnBotWallStepEdges_eq, rgcnMidColEdges_eq, rgcnBridgeEdges_eq, rgcnTopWallInnerEdges_eq,
    rgcnTopWallStepEdges_eq, rgcnTopLeafEdges_eq]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  have h1 : (∃ x < G.distinctVertices.length, ∃ y < rgcnC G.distinctVertices.length,
      idBotLeaf G.distinctVertices.length x y = a ∧
      idBotWallBot G.distinctVertices.length 0 x y = b) ↔
      (∃ u < G.distinctVertices.length, ∃ c < rgcnC G.distinctVertices.length,
        a = idBotLeaf G.distinctVertices.length u c ∧
        b = idBotWallBot G.distinctVertices.length 0 u c) := by
    constructor <;> rintro ⟨u, hu, c, hc, h1, h2⟩ <;> exact ⟨u, hu, c, hc, h1.symm, h2.symm⟩
  have h2 : (∃ r < rgcnR G.distinctVertices.length, ∃ u < G.distinctVertices.length,
      ∃ c < rgcnC G.distinctVertices.length,
        (a, b) ∈ (if decide (0 < c) && decide (c + 1 < rgcnC G.distinctVertices.length) then
          [(idBotWall G.distinctVertices.length r 0 u c,
            idBotWall G.distinctVertices.length r 1 u c)] else []) ∨
        (a, b) ∈ (if decide (c + 1 < rgcnC G.distinctVertices.length) then
          [(idBotWall G.distinctVertices.length r 0 u (c + 1),
            idBotWall G.distinctVertices.length r 1 u c)] else [])) ↔
      (∃ r < rgcnR G.distinctVertices.length, ∃ u < G.distinctVertices.length,
        ∃ c < rgcnC G.distinctVertices.length,
          (0 < c ∧ c + 1 < rgcnC G.distinctVertices.length ∧
            a = idBotWall G.distinctVertices.length r 0 u c ∧
            b = idBotWall G.distinctVertices.length r 1 u c) ∨
          (c + 1 < rgcnC G.distinctVertices.length ∧
            a = idBotWall G.distinctVertices.length r 0 u (c + 1) ∧
            b = idBotWall G.distinctVertices.length r 1 u c)) := by
    constructor <;> rintro ⟨r, hr, u, hu, c, hc, h | h⟩
    · split_ifs at h with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        exact ⟨r, hr, u, hu, c, hc, Or.inl ⟨hcond.1, hcond.2, h.1, h.2⟩⟩
      · simp at h
    · split_ifs at h with hcond
      · simp only [decide_eq_true_eq] at hcond
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        exact ⟨r, hr, u, hu, c, hc, Or.inr ⟨hcond, h.1, h.2⟩⟩
      · simp at h
    · refine ⟨r, hr, u, hu, c, hc, Or.inl ?_⟩
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
    · refine ⟨r, hr, u, hu, c, hc, Or.inr ?_⟩
      simp [h.1, h.2.1, h.2.2]
  have h3 : (∃ r < rgcnR G.distinctVertices.length - 1, ∃ u < G.distinctVertices.length,
      ∃ c < rgcnC G.distinctVertices.length,
        idBotWallTop G.distinctVertices.length r u c = a ∧
        idBotWallBot G.distinctVertices.length (r + 1) u c = b) ↔
      (∃ r < rgcnR G.distinctVertices.length - 1, ∃ u < G.distinctVertices.length,
        ∃ c < rgcnC G.distinctVertices.length,
          a = idBotWallTop G.distinctVertices.length r u c ∧
          b = idBotWallBot G.distinctVertices.length (r + 1) u c) := by
    constructor <;> rintro ⟨r, hr, u, hu, c, hc, h1, h2⟩ <;> exact ⟨r, hr, u, hu, c, hc, h1.symm,
      h2.symm⟩
  have h4 : (∃ u < G.distinctVertices.length, ∃ c < rgcnC G.distinctVertices.length,
      (a, b) ∈ if decide (rgcnW G.distinctVertices.length ≤ c) &&
          decide (c < rgcnW G.distinctVertices.length + G.distinctVertices.length) &&
          graphAdjIdx G u (c - rgcnW G.distinctVertices.length) then
        [(idBotWallTop G.distinctVertices.length (rgcnR G.distinctVertices.length - 1) u c,
          idPort G.distinctVertices.length u (c - rgcnW G.distinctVertices.length)),
         (idPort G.distinctVertices.length u (c - rgcnW G.distinctVertices.length),
          idTopWallBot G.distinctVertices.length 0 u c)]
      else
        [(idBotWallTop G.distinctVertices.length (rgcnR G.distinctVertices.length - 1) u c,
          idTopWallBot G.distinctVertices.length 0 u c)]) ↔
      (∃ u < G.distinctVertices.length, ∃ c < rgcnC G.distinctVertices.length,
        (rgcnW G.distinctVertices.length ≤ c ∧
          c < rgcnW G.distinctVertices.length + G.distinctVertices.length ∧
          graphAdjIdx G u (c - rgcnW G.distinctVertices.length) = true ∧
          ((a = idBotWallTop G.distinctVertices.length (rgcnR G.distinctVertices.length - 1) u c ∧
            b = idPort G.distinctVertices.length u (c - rgcnW G.distinctVertices.length)) ∨
           (a = idPort G.distinctVertices.length u (c - rgcnW G.distinctVertices.length) ∧
            b = idTopWallBot G.distinctVertices.length 0 u c))) ∨
        (¬ (rgcnW G.distinctVertices.length ≤ c ∧
          c < rgcnW G.distinctVertices.length + G.distinctVertices.length ∧
          graphAdjIdx G u (c - rgcnW G.distinctVertices.length) = true) ∧
          a = idBotWallTop G.distinctVertices.length (rgcnR G.distinctVertices.length - 1) u c ∧
          b = idTopWallBot G.distinctVertices.length 0 u c)) := by
    constructor <;> rintro ⟨u, hu, c, hc, h⟩
    · split_ifs at h with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        exact ⟨u, hu, c, hc, Or.inl ⟨hcond.1.1, hcond.1.2, hcond.2, h⟩⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hcond
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        exact ⟨u, hu, c, hc, Or.inr ⟨fun ⟨h1, h2, h3⟩ ↦ hcond ⟨h1, h2⟩ h3, h.1, h.2⟩⟩
    · refine ⟨u, hu, c, hc, ?_⟩
      rcases h with ⟨h1, h2, h3, h⟩ | ⟨hnot, ha, hb⟩
      · have hc' : (decide (rgcnW G.distinctVertices.length ≤ c) &&
            decide (c < rgcnW G.distinctVertices.length + G.distinctVertices.length) &&
            graphAdjIdx G u (c - rgcnW G.distinctVertices.length)) = true := by
          simp [h1, h2, h3]
        simp only [hc', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        exact h
      · have hc' : (decide (rgcnW G.distinctVertices.length ≤ c) &&
            decide (c < rgcnW G.distinctVertices.length + G.distinctVertices.length) &&
            graphAdjIdx G u (c - rgcnW G.distinctVertices.length)) = false := by
          cases hval : decide (rgcnW G.distinctVertices.length ≤ c) &&
              decide (c < rgcnW G.distinctVertices.length + G.distinctVertices.length) &&
              graphAdjIdx G u (c - rgcnW G.distinctVertices.length)
          · rfl
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
            exact hnot ⟨hval.1.1, hval.1.2, hval.2⟩
        simp only [hc', Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq]
        exact ⟨ha, hb⟩
  have h5 : (∃ u < G.distinctVertices.length, ∃ v < G.distinctVertices.length,
      (a, b) ∈ if decide (u < v) && graphAdjIdx G u v then
        [(idPort G.distinctVertices.length u v, idPort G.distinctVertices.length v u)] else []) ↔
      (∃ u < G.distinctVertices.length, ∃ v < G.distinctVertices.length,
        u < v ∧ graphAdjIdx G u v = true ∧
        a = idPort G.distinctVertices.length u v ∧ b = idPort G.distinctVertices.length v u) := by
    constructor <;> rintro ⟨u, hu, v, hv, h⟩
    · split_ifs at h with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        exact ⟨u, hu, v, hv, hcond.1, hcond.2, h.1, h.2⟩
      · simp at h
    · refine ⟨u, hu, v, hv, ?_⟩
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  have h6 : (∃ r < rgcnR G.distinctVertices.length, ∃ u < G.distinctVertices.length,
      ∃ c < rgcnC G.distinctVertices.length,
        (a, b) ∈ (if decide (0 < c) && decide (c + 1 < rgcnC G.distinctVertices.length) then
          [(idTopWall G.distinctVertices.length r 0 u c,
            idTopWall G.distinctVertices.length r 1 u c)] else []) ∨
        (a, b) ∈ (if decide (c + 1 < rgcnC G.distinctVertices.length) then
          [(idTopWall G.distinctVertices.length r 0 u (c + 1),
            idTopWall G.distinctVertices.length r 1 u c)] else [])) ↔
      (∃ r < rgcnR G.distinctVertices.length, ∃ u < G.distinctVertices.length,
        ∃ c < rgcnC G.distinctVertices.length,
          (0 < c ∧ c + 1 < rgcnC G.distinctVertices.length ∧
            a = idTopWall G.distinctVertices.length r 0 u c ∧
            b = idTopWall G.distinctVertices.length r 1 u c) ∨
          (c + 1 < rgcnC G.distinctVertices.length ∧
            a = idTopWall G.distinctVertices.length r 0 u (c + 1) ∧
            b = idTopWall G.distinctVertices.length r 1 u c)) := by
    constructor <;> rintro ⟨r, hr, u, hu, c, hc, h | h⟩
    · split_ifs at h with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        exact ⟨r, hr, u, hu, c, hc, Or.inl ⟨hcond.1, hcond.2, h.1, h.2⟩⟩
      · simp at h
    · split_ifs at h with hcond
      · simp only [decide_eq_true_eq] at hcond
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        exact ⟨r, hr, u, hu, c, hc, Or.inr ⟨hcond, h.1, h.2⟩⟩
      · simp at h
    · refine ⟨r, hr, u, hu, c, hc, Or.inl ?_⟩
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
    · refine ⟨r, hr, u, hu, c, hc, Or.inr ?_⟩
      simp [h.1, h.2.1, h.2.2]
  have h7 : (∃ r < rgcnR G.distinctVertices.length - 1, ∃ u < G.distinctVertices.length,
      ∃ c < rgcnC G.distinctVertices.length,
        idTopWallTop G.distinctVertices.length r u c = a ∧
        idTopWallBot G.distinctVertices.length (r + 1) u c = b) ↔
      (∃ r < rgcnR G.distinctVertices.length - 1, ∃ u < G.distinctVertices.length,
        ∃ c < rgcnC G.distinctVertices.length,
          a = idTopWallTop G.distinctVertices.length r u c ∧
          b = idTopWallBot G.distinctVertices.length (r + 1) u c) := by
    constructor <;> rintro ⟨r, hr, u, hu, c, hc, h1, h2⟩ <;> exact ⟨r, hr, u, hu, c, hc, h1.symm,
      h2.symm⟩
  have h8 : (∃ u < G.distinctVertices.length, ∃ c < rgcnC G.distinctVertices.length,
      idTopWallTop G.distinctVertices.length (rgcnR G.distinctVertices.length - 1) u c = a ∧
      idTopLeaf G.distinctVertices.length u c = b) ↔
      (∃ u < G.distinctVertices.length, ∃ c < rgcnC G.distinctVertices.length,
        a = idTopWallTop G.distinctVertices.length (rgcnR G.distinctVertices.length - 1) u c ∧
        b = idTopLeaf G.distinctVertices.length u c) := by
    constructor <;> rintro ⟨u, hu, c, hc, h1, h2⟩ <;> exact ⟨u, hu, c, hc, h1.symm, h2.symm⟩
  simp only [or_assoc, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Every directed edge `(a, b) ∈ rgcnEdges G` satisfies `a < b` and has both endpoints in
`rgcnVertices G`. -/
theorem rgcnEdges_lt_and_mem {G : Cslib.Complexity.Graph} (hn : 2 ≤ G.distinctVertices.length)
    {a b : ℕ} (hab : (a, b) ∈ rgcnEdges G) :
    a < b ∧ a ∈ rgcnVertices G ∧ b ∈ rgcnVertices G := by
  have ⟨hW1, hWnC, hC4, hR1⟩ := rgcn_params_pos hn
  have ⟨hbo1, hbo2, hbo3⟩ := rgcn_band_order G.distinctVertices.length
  rw [rgcnEdges_mem_iff] at hab
  rcases hab with ⟨u, hu, c, hc, rfl, rfl⟩ | ⟨r, hr, u, hu, c, hc, h | h⟩ |
    ⟨r, hr, u, hu, c, hc, rfl, rfl⟩ | ⟨u, hu, c, hc, h | h⟩ |
    ⟨u, hu, v, hv, huv, hadj, rfl, rfl⟩ | ⟨r, hr, u, hu, c, hc, h | h⟩ |
    ⟨r, hr, u, hu, c, hc, rfl, rfl⟩ | ⟨u, hu, c, hc, rfl, rfl⟩
  · exact ⟨lt_of_lt_of_le (idBotLeaf_lt hu hc) (idBotWallBot_bounds hn (by omega) hu hc).1,
      idBotLeaf_mem_rgcnVertices G hu hc, idBotWallBot_mem_rgcnVertices G hn (by omega) hu hc⟩
  · rcases h with ⟨hc0, hc1, rfl, rfl⟩
    refine ⟨?_, idBotWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inl ⟨rfl, hc0⟩),
      idBotWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inr ⟨rfl, hc1⟩)⟩
    simp only [idBotWall_eq]; nlinarith
  · rcases h with ⟨hc1, rfl, rfl⟩
    refine ⟨?_, idBotWall_mem_rgcnVertices G hr (by omega) hu hc1 (Or.inl ⟨rfl, by omega⟩),
      idBotWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inr ⟨rfl, hc1⟩)⟩
    simp only [idBotWall_eq]; nlinarith
  · refine ⟨?_, idBotWallTop_mem_rgcnVertices G hn (by omega) hu hc,
      idBotWallBot_mem_rgcnVertices G hn (by omega) hu hc⟩
    simp only [idBotWallTop_eq, idBotWallBot_eq, idBotWall_eq]
    split_ifs <;> nlinarith
  · rcases h with ⟨hWc, hcWn, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨lt_of_lt_of_le (idBotWallTop_bounds (by omega) hu hc).2
          (idPort_bounds hu (by omega)).1,
        idBotWallTop_mem_rgcnVertices G hn (by omega) hu hc,
        idPort_mem_rgcnVertices G hu (by omega) hadj⟩
    · refine ⟨lt_of_lt_of_le (idPort_bounds hu (by omega)).2
          (idTopWallBot_bounds hn (by omega) hu hc).1,
        idPort_mem_rgcnVertices G hu (by omega) hadj,
        idTopWallBot_mem_rgcnVertices G hn (by omega) hu hc⟩
  · rcases h with ⟨_, rfl, rfl⟩
    exact ⟨lt_of_lt_of_le (idBotWallTop_bounds (by omega) hu hc).2
        (le_trans hbo2 (idTopWallBot_bounds hn (by omega) hu hc).1),
      idBotWallTop_mem_rgcnVertices G hn (by omega) hu hc,
      idTopWallBot_mem_rgcnVertices G hn (by omega) hu hc⟩
  · refine ⟨?_, idPort_mem_rgcnVertices G hu hv hadj,
      idPort_mem_rgcnVertices G hv hu (by rw [graphAdjIdx_symm G hv hu]; exact hadj)⟩
    simp only [idPort_eq]; simp [huv, not_lt.mpr huv.le]
  · rcases h with ⟨hc0, hc1, rfl, rfl⟩
    refine ⟨?_, idTopWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inl ⟨rfl, hc0⟩),
      idTopWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inr ⟨rfl, hc1⟩)⟩
    simp only [idTopWall_eq]; nlinarith
  · rcases h with ⟨hc1, rfl, rfl⟩
    refine ⟨?_, idTopWall_mem_rgcnVertices G hr (by omega) hu hc1 (Or.inl ⟨rfl, by omega⟩),
      idTopWall_mem_rgcnVertices G hr (by omega) hu hc (Or.inr ⟨rfl, hc1⟩)⟩
    simp only [idTopWall_eq]; nlinarith
  · refine ⟨?_, idTopWallTop_mem_rgcnVertices G hn (by omega) hu hc,
      idTopWallBot_mem_rgcnVertices G hn (by omega) hu hc⟩
    simp only [idTopWallTop_eq, idTopWallBot_eq, idTopWall_eq]
    split_ifs <;> nlinarith
  · exact ⟨lt_of_lt_of_le (idTopWallTop_bounds (by omega) hu hc).2 idTopLeaf_ge,
      idTopWallTop_mem_rgcnVertices G hn (by omega) hu hc, idTopLeaf_mem_rgcnVertices G hu hc⟩

/-! ### Exact `downNeighbors` / `upNeighbors` and Genericity of `rgcnMainInstance` -/

/-- Valid-height proof for `rgcnMainInstance G k`. -/
theorem rgcnMain_hvalid (G : Cslib.Complexity.Graph) (k : ℕ) :
    ∀ ⦃u v : {w // w ∈ (rgcnMainInstance G k).graph.vertices}⦄,
      (rgcnMainInstance G k).graph.induced.Adj u v →
      (rgcnMainInstance G k).toHeight u ≠ (rgcnMainInstance G k).toHeight v := by
  intro u v hadj heq
  rw [rgcnMain_toHeight, rgcnMain_toHeight] at heq
  exact hadj.ne (Subtype.ext (by exact_mod_cast heq))

/-- The canonical `ReebGraph` associated with `rgcnMainInstance G k`. -/
@[expose] def rgcnMainReebGraph (G : Cslib.Complexity.Graph) (k : ℕ) :
    ReebGraph {w // w ∈ (rgcnMainInstance G k).graph.vertices} :=
  ⟨(rgcnMainInstance G k).graph.induced, (rgcnMainInstance G k).toHeight, rgcnMain_hvalid G k⟩

/-- Downward neighbors in `rgcnMainReebGraph G k` are incoming edges `(w, v) ∈ rgcnEdges G`. -/
theorem rgcnMain_mem_downNeighbors_iff {G : Cslib.Complexity.Graph}
    (hn : 2 ≤ G.distinctVertices.length) (k : ℕ)
    (v w : {z // z ∈ (rgcnMainInstance G k).graph.vertices}) :
    w ∈ (rgcnMainReebGraph G k).downNeighbors v ↔ (w.val, v.val) ∈ rgcnEdges G := by
  rw [ReebGraph.mem_downNeighbors_iff]
  change (rgcnMainInstance G k).graph.induced.Adj v w ∧
    (rgcnMainInstance G k).toHeight w < (rgcnMainInstance G k).toHeight v ↔ _
  rw [rgcnMain_toHeight, rgcnMain_toHeight, Graph.induced_adj, Graph.toSimpleGraph_adj]
  change (v.val ≠ w.val ∧ ((v.val, w.val) ∈ rgcnEdges G ∨ (w.val, v.val) ∈ rgcnEdges G)) ∧
    (w.val : ℝ) < (v.val : ℝ) ↔ _
  constructor
  · rintro ⟨⟨_, hvw | hwv⟩, hlt⟩
    · have h1 := (rgcnEdges_lt_and_mem hn hvw).1
      have h2 : w.val < v.val := by exact_mod_cast hlt
      omega
    · exact hwv
  · intro hwv
    have hlt := (rgcnEdges_lt_and_mem hn hwv).1
    exact ⟨⟨by omega, Or.inr hwv⟩, by exact_mod_cast hlt⟩

/-- Upward neighbors in `rgcnMainReebGraph G k` are outgoing edges `(v, w) ∈ rgcnEdges G`. -/
theorem rgcnMain_mem_upNeighbors_iff {G : Cslib.Complexity.Graph}
    (hn : 2 ≤ G.distinctVertices.length) (k : ℕ)
    (v w : {z // z ∈ (rgcnMainInstance G k).graph.vertices}) :
    w ∈ (rgcnMainReebGraph G k).upNeighbors v ↔ (v.val, w.val) ∈ rgcnEdges G := by
  rw [ReebGraph.mem_upNeighbors_iff]
  change (rgcnMainInstance G k).graph.induced.Adj v w ∧
    (rgcnMainInstance G k).toHeight v < (rgcnMainInstance G k).toHeight w ↔ _
  rw [rgcnMain_toHeight, rgcnMain_toHeight, Graph.induced_adj, Graph.toSimpleGraph_adj]
  change (v.val ≠ w.val ∧ ((v.val, w.val) ∈ rgcnEdges G ∨ (w.val, v.val) ∈ rgcnEdges G)) ∧
    (v.val : ℝ) < (w.val : ℝ) ↔ _
  constructor
  · rintro ⟨⟨_, hvw | hwv⟩, hlt⟩
    · exact hvw
    · have h1 := (rgcnEdges_lt_and_mem hn hwv).1
      have h2 : v.val < w.val := by exact_mod_cast hlt
      omega
  · intro hvw
    have hlt := (rgcnEdges_lt_and_mem hn hvw).1
    exact ⟨⟨by omega, Or.inl hvw⟩, by exact_mod_cast hlt⟩

end

end Papers.arxiv_2504_21329
