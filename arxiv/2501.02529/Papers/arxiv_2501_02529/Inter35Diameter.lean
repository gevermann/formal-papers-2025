module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shamik Ghosh, "Prime Multiple Missing Graphs", arXiv:2501.02529,
https://arxiv.org/abs/2501.02529 (published in Intelligent Computing, CompCom 2025, LNNS vol. 1423,
Springer, 2025, DOI: 10.1007/978-3-031-92602-0_11). Original paper copyright (c) 2025 Shamik Ghosh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2501_02529.Inter35Structure

/-!
# Adjacency Table, Domination, and Diameter of `G(3, 5, n)`

Formalization of Table 3 and Section 6.2 (line 735) of Shamik Ghosh,
*Prime Multiple Missing Graphs* (`arXiv:2501.02529`,
`PMMG_ArXive_new.tex`).

## Main declarations

* `Papers.arxiv_2501_02529.exists_adj_v12_of_mem_g35V3`,
  `Papers.arxiv_2501_02529.g35V1_p0_adj_iff`,
  `Papers.arxiv_2501_02529.g35V2_p0_adj_iff`,
  `Papers.arxiv_2501_02529.g35_v2_p0_six_adj_four`,
  `Papers.arxiv_2501_02529.g35V1_strip_adj_iff`,
  `Papers.arxiv_2501_02529.g35V2_strip_adj_iff`,
  `Papers.arxiv_2501_02529.exists_adj_p0_of_mem_g35V12`:
  exact bipartite adjacency formulas between `V₁ ∪ V₂` and `P₀`, `P₅⁽¹⁾`, `P₅⁽²⁾`, and domination.
* `Papers.arxiv_2501_02529.edist_g35Graph_le_four`,
  `Papers.arxiv_2501_02529.connected_g35Graph`,
  `Papers.arxiv_2501_02529.ediam_g35Graph_le_four`,
  `Papers.arxiv_2501_02529.diam_g35Graph_le_four`,
  `Papers.arxiv_2501_02529.ediam_g35Graph_thirteen`,
  `Papers.arxiv_2501_02529.diam_g35Graph_thirteen`,
  `Papers.arxiv_2501_02529.ediam_g35Graph_eq_four`,
  `Papers.arxiv_2501_02529.diam_g35Graph_eq_four`:
  connectedness for `n ≥ 1`, universal diameter bound `≤ 4`, and exact values `3` and `4`.

## Source correspondence

* Table 3: `g35V1_p0_adj_iff`, `g35V2_p0_adj_iff`,
  `g35V1_strip_adj_iff`, `g35V2_strip_adj_iff`, `g35_v2_p0_six_adj_four`.
* Section 6.1 (`\label{thmg35n}` domination claims): `exists_adj_v12_of_mem_g35V3`,
  `exists_adj_p0_of_mem_g35V12`.
* Section 6.2 (`secg35n`, line 735): `connected_g35Graph`, `ediam_g35Graph_le_four`,
  `diam_g35Graph_le_four`.
* Line 740 remark: `ediam_g35Graph_thirteen`, `diam_g35Graph_thirteen`,
  `ediam_g35Graph_eq_four`, `diam_g35Graph_eq_four`.

## Formalization Notes

* In Table 3, besides `|x - y| = 10`, `x = 6 ∈ V₂` and `y = 4 ∈ P₀` also have
  `(x + y) / 2 = 5`, giving the edge `6 ↔ 4` (`x + y = 10`, `g35_v2_p0_six_adj_four`).
-/

@[expose] public section

namespace Papers.arxiv_2501_02529

open SimpleGraph

section Table3AndDomination

private lemma not_ntm10_dist_iff_mod10 {x y : ℕ} (hx : x % 2 = 0) (hy : y % 2 = 0)
    (hmod4 : (x + y) % 4 = 2) (hdist : Nat.dist x y ≠ 10) :
    ¬ isNonTrivialMultiple 10 (Nat.dist x y) ↔ x % 10 ≠ y % 10 := by
  rw [isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 10), Nat.dvd_iff_mod_eq_zero]
  rcases le_total x y with hle | hle <;>
    [rw [Nat.dist_eq_sub_of_le hle] at hdist ⊢;
      rw [Nat.dist_eq_sub_of_le_right hle] at hdist ⊢] <;> omega

private lemma not_ntm10_sum_iff_mod10 {x y : ℕ} (hsum : x + y ≠ 10) (hpos : 0 < x + y) :
    ¬ isNonTrivialMultiple 10 (x + y) ↔ (x + y) % 10 ≠ 0 := by
  rw [isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 10)]; omega

private lemma adj_v12_v3_of_mod_ne {n : ℕ} {x y : evenVertexSet n} (hx : x ∈ g35V1 n ∪ g35V2 n)
    (hy : y ∈ g35V3 n) (h4 : (x.1 + y.1) % 4 = 2) (h10s : (x.1 + y.1) % 10 ≠ 0)
    (h10d : x.1 % 10 ≠ y.1 % 10) : (g35Graph n).Adj x y := by
  rw [g35Graph_adj_v12_v3_iff hx hy h4, isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 10),
    isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 10)]
  refine ⟨fun ⟨h, _⟩ ↦ h10s (by omega), fun ⟨h, _⟩ ↦ ?_⟩
  rcases le_total x.1 y.1 with hle | hle <;>
    [rw [Nat.dist_eq_sub_of_le hle] at h; rw [Nat.dist_eq_sub_of_le_right hle] at h] <;>
    exact h10d (by omega)

private lemma p0_v1_prop_check (r : Fin 5) (j : Fin 10) :
    let x := 12 * r.val; let y := initPathVal j
    ((x + y) % 4 = 2 ∧ (x + y) % 10 ≠ 0 ∧ x % 10 ≠ y % 10) ↔
      (((x % 10 = 2 ∨ x % 10 = 8) ∧ (y = 26 ∨ y = 14 ∨ y = 10)) ∨
       ((x % 10 = 4 ∨ x % 10 = 6) ∧ (y = 2 ∨ y = 10 ∨ y = 22)) ∨
       (x % 10 = 0 ∧ (y = 26 ∨ y = 14 ∨ y = 2 ∨ y = 22))) := by revert r j; decide

private lemma p0_v2_prop_check (r : Fin 5) (j : Fin 10) :
    let x := 12 * r.val + 6; let y := initPathVal j
    ((x + y) % 4 = 2 ∧ (x + y) % 10 ≠ 0 ∧ x % 10 ≠ y % 10) ↔
      (((x % 10 = 2 ∨ x % 10 = 8) ∧ (y = 20 ∨ y = 4 ∨ y = 16)) ∨
       ((x % 10 = 4 ∨ x % 10 = 6) ∧ (y = 32 ∨ y = 20 ∨ y = 8)) ∨
       (x % 10 = 0 ∧ (y = 32 ∨ y = 8 ∨ y = 4 ∨ y = 16))) := by revert r j; decide

private lemma v1_strip_prop_check (r : Fin 5) (rz4 : Fin 2) (i : Fin 5) :
    let x := 12 * r.val; let z := 10 * rz4.val + 8; let y := z + 6 * i.val
    ((x + y) % 4 = 2 ∧ (x + y) % 10 ≠ 0 ∧ x % 10 ≠ y % 10) ↔
      ((z % 4 = 2 ∧ (((x % 10 = 2 ∨ x % 10 = 8) ∧ i.val = 2) ∨
        ((x % 10 = 4 ∨ x % 10 = 6) ∧ (i.val = 0 ∨ i.val = 2 ∨ i.val = 4)) ∨
        (x % 10 = 0 ∧ (i.val = 0 ∨ i.val = 4)))) ∨
       (z % 4 = 0 ∧ (((x % 10 = 2 ∨ x % 10 = 8) ∧ (i.val = 1 ∨ i.val = 3)) ∨
        (x % 10 = 0 ∧ (i.val = 1 ∨ i.val = 3))))) := by revert r rz4 i; decide

private lemma v2_strip_prop_check (r : Fin 5) (rz4 : Fin 2) (i : Fin 5) :
    let x := 12 * r.val + 6; let z := 10 * rz4.val + 8; let y := z + 6 * i.val
    ((x + y) % 4 = 2 ∧ (x + y) % 10 ≠ 0 ∧ x % 10 ≠ y % 10) ↔
      ((z % 4 = 2 ∧ (((x % 10 = 2 ∨ x % 10 = 8) ∧ (i.val = 1 ∨ i.val = 3)) ∨
        (x % 10 = 0 ∧ (i.val = 1 ∨ i.val = 3)))) ∨
       (z % 4 = 0 ∧ (((x % 10 = 2 ∨ x % 10 = 8) ∧ i.val = 2) ∨
        ((x % 10 = 4 ∨ x % 10 = 6) ∧ (i.val = 0 ∨ i.val = 2 ∨ i.val = 4)) ∨
        (x % 10 = 0 ∧ (i.val = 0 ∨ i.val = 4))))) := by revert r rz4 i; decide

private lemma mod12_mod60_split (v c : ℕ) (hv : v % 12 = c) :
    v = 60 * (v / 60) + (12 * ((v / 12) % 5) + c) := by
  have h1 : 5 * (v / 12 / 5) + v / 12 % 5 = v / 12 := Nat.div_add_mod (v / 12) 5
  have h2 : v = 12 * (v / 12) + c := by omega
  have h3 : v / 12 / 5 = v / 60 := Nat.div_div_eq_div_mul v 12 5
  omega

private lemma adj_v12_iff_mod {n : ℕ} {x y : evenVertexSet n} (hx : x ∈ g35V1 n ∪ g35V2 n)
    (hy : y ∈ g35V3 n) (hdist : Nat.dist x.1 y.1 ≠ 10) (hsum : x.1 + y.1 ≠ 10) :
    (g35Graph n).Adj x y ↔ (x.1 + y.1) % 4 = 2 ∧ (x.1 + y.1) % 10 ≠ 0 ∧ x.1 % 10 ≠ y.1 % 10 := by
  have hx_even := Nat.even_iff.mp ((mem_evenVertexSet_iff n x.1).mp x.2).1
  have hy_even := Nat.even_iff.mp ((mem_evenVertexSet_iff n y.1).mp y.2).1
  have hy2 := ((mem_evenVertexSet_iff n y.1).mp y.2).2.1
  refine ⟨fun hadj ↦ ?_, fun ⟨hm4, hm10, hmd⟩ ↦ adj_v12_v3_of_mod_ne hx hy hm4 hm10 hmd⟩
  have hm4 := ((g35Graph_adj_iff_mod4 x y).mp hadj).1
  rw [g35Graph_adj_v12_v3_iff hx hy hm4, not_ntm10_sum_iff_mod10 hsum (by omega),
    not_ntm10_dist_iff_mod10 hx_even hy_even hm4 hdist] at hadj
  exact ⟨hm4, hadj⟩

private lemma strip_mod60_eqs {x y z c : ℕ} {i : Fin 5} (hx : x % 12 = c)
    (hz10 : z % 10 = 8) (hy : y = z + 6 * i.val) :
    let r : ℕ := (x / 12) % 5; let rz4 : ℕ := (z % 4) / 2
    (x + y) % 4 = (12 * r + c + (10 * rz4 + 8 + 6 * i.val)) % 4 ∧
    (x + y) % 10 = (12 * r + c + (10 * rz4 + 8 + 6 * i.val)) % 10 ∧
    x % 10 = (12 * r + c) % 10 ∧ y % 10 = (10 * rz4 + 8 + 6 * i.val) % 10 ∧
    z % 4 = (10 * rz4 + 8) % 4 := by
  have := mod12_mod60_split x c hx; dsimp; exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma p0_adj_rewrite {n c : ℕ} {x y : evenVertexSet n} (hx : x ∈ g35V1 n ∪ g35V2 n)
    (hy : y ∈ g35InitialPathSet n) (hdist : Nat.dist x.1 y.1 ≠ 10) (hsum : x.1 + y.1 ≠ 10)
    (hxc : x.1 % 12 = c) (r : Fin 5) (hr : r.val = (x.1 / 12) % 5) :
    (g35Graph n).Adj x y ↔
      ((12 * r.val + c + initPathVal (initPathIdx y.1)) % 4 = 2 ∧
       (12 * r.val + c + initPathVal (initPathIdx y.1)) % 10 ≠ 0 ∧
       (12 * r.val + c) % 10 ≠ initPathVal (initPathIdx y.1) % 10) ∧
      x.1 % 10 = (12 * r.val + c) % 10 ∧ y.1 = initPathVal (initPathIdx y.1) := by
  have hx60 := mod12_mod60_split x.1 c hxc
  have hy_eq := initPathIdx_val_eq hy
  rw [adj_v12_iff_mod hx (g35InitialPathSet_subset_g35V3 n hy) hdist hsum]
  exact ⟨fun ⟨h4, h10, hd⟩ ↦ ⟨⟨by omega, by omega, by omega⟩, by omega, hy_eq.symm⟩,
    fun ⟨⟨h4, h10, hd⟩, _, _⟩ ↦ ⟨by omega, by omega, by omega⟩⟩

/-- Adjacency characterization for `x ∈ g35V1 n` and `y ∈ g35InitialPathSet n`. -/
theorem g35V1_p0_adj_iff {n : ℕ} {x y : evenVertexSet n} (hx : x ∈ g35V1 n)
    (hy : y ∈ g35InitialPathSet n) (hdist : Nat.dist x.1 y.1 ≠ 10) :
    (g35Graph n).Adj x y ↔
      ((x.1 % 10 = 2 ∨ x.1 % 10 = 8) ∧ y.1 ∈ ({26, 14, 10} : Set ℕ)) ∨
      ((x.1 % 10 = 4 ∨ x.1 % 10 = 6) ∧ y.1 ∈ ({2, 10, 22} : Set ℕ)) ∨
      (x.1 % 10 = 0 ∧ y.1 ∈ ({26, 14, 2, 22} : Set ℕ)) := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props x; obtain ⟨_, _, _⟩ := evenVertexSet_props y
  let r : Fin 5 := ⟨(x.1 / 12) % 5, Nat.mod_lt _ (by decide)⟩; let j := initPathIdx y.1
  have hy_eq : initPathVal j = y.1 := initPathIdx_val_eq hy
  have hx60 := mod12_mod60_split x.1 0 ((mem_g35V1_iff n x).mp hx)
  have hx10 : x.1 % 10 = (12 * r.val) % 10 := by dsimp [r]; omega
  rw [adj_v12_iff_mod (Or.inl hx) (g35InitialPathSet_subset_g35V3 n hy) hdist (by omega),
    show (x.1 + y.1) % 4 = (12 * r.val + initPathVal j) % 4 by dsimp [r]; omega,
    show (x.1 + y.1) % 10 = (12 * r.val + initPathVal j) % 10 by dsimp [r]; omega, hx10, ← hy_eq]
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, ← hy_eq, ← hx10] using p0_v1_prop_check r j

/-- Adjacency characterization for `x ∈ g35V2 n` and `y ∈ g35InitialPathSet n`. -/
theorem g35V2_p0_adj_iff {n : ℕ} {x y : evenVertexSet n} (hx : x ∈ g35V2 n)
    (hy : y ∈ g35InitialPathSet n) (hdist : Nat.dist x.1 y.1 ≠ 10) (hsum : x.1 + y.1 ≠ 10) :
    (g35Graph n).Adj x y ↔
      ((x.1 % 10 = 2 ∨ x.1 % 10 = 8) ∧ y.1 ∈ ({20, 4, 16} : Set ℕ)) ∨
      ((x.1 % 10 = 4 ∨ x.1 % 10 = 6) ∧ y.1 ∈ ({32, 20, 8} : Set ℕ)) ∨
      (x.1 % 10 = 0 ∧ y.1 ∈ ({32, 8, 4, 16} : Set ℕ)) := by
  let r : Fin 5 := ⟨(x.1 / 12) % 5, Nat.mod_lt _ (by decide)⟩; let j := initPathIdx y.1
  have hy_eq : initPathVal j = y.1 := initPathIdx_val_eq hy
  have hx60 := mod12_mod60_split x.1 6 ((mem_g35V2_iff n x).mp hx)
  have hx10 : x.1 % 10 = (12 * r.val + 6) % 10 := by dsimp [r]; omega
  rw [adj_v12_iff_mod (Or.inr hx) (g35InitialPathSet_subset_g35V3 n hy) hdist hsum,
    show (x.1 + y.1) % 4 = (12 * r.val + 6 + initPathVal j) % 4 by dsimp [r]; omega,
    show (x.1 + y.1) % 10 = (12 * r.val + 6 + initPathVal j) % 10 by dsimp [r]; omega,
    hx10, ← hy_eq]
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, ← hy_eq, ← hx10] using p0_v2_prop_check r j

/-- Adjacency witness `6 ↔ 4` (`x + y = 10`) between `6 ∈ g35V2 n` and `4 ∈ g35InitialPathSet n`
for `n ≥ 3`. -/
theorem g35_v2_p0_six_adj_four {n : ℕ} (hn : 3 ≤ n) :
    (g35Graph n).Adj ⟨6, (mem_evenVertexSet_iff n 6).mpr ⟨by decide, by decide, by omega⟩⟩
      ⟨4, (mem_evenVertexSet_iff n 4).mpr ⟨by decide, by decide, by omega⟩⟩ := by
  rw [g35Graph_adj_iff_natAdj35Bool]; exact (by decide : natAdj35Bool 6 4 = true)

/-- Adjacency characterization for `x ∈ g35V1 n` and `y` at position `i : Fin 5` of a strip. -/
theorem g35V1_strip_adj_iff {n z : ℕ} (hz28 : 28 ≤ z) (hz10 : z % 10 = 8) (hz6 : z % 6 ≠ 0)
    {x y : evenVertexSet n} (hx : x ∈ g35V1 n) {i : Fin 5} (hy : y.1 = z + 6 * i.val)
    (hdist : Nat.dist x.1 y.1 ≠ 10) :
    (g35Graph n).Adj x y ↔
      (z % 4 = 2 ∧
        (((x.1 % 10 = 2 ∨ x.1 % 10 = 8) ∧ i.val = 2) ∨
         ((x.1 % 10 = 4 ∨ x.1 % 10 = 6) ∧ (i.val = 0 ∨ i.val = 2 ∨ i.val = 4)) ∨
         (x.1 % 10 = 0 ∧ (i.val = 0 ∨ i.val = 4)))) ∨
      (z % 4 = 0 ∧
        (((x.1 % 10 = 2 ∨ x.1 % 10 = 8) ∧ (i.val = 1 ∨ i.val = 3)) ∨
         (x.1 % 10 = 0 ∧ (i.val = 1 ∨ i.val = 3)))) := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props y
  let r : Fin 5 := ⟨(x.1 / 12) % 5, Nat.mod_lt _ (by decide)⟩
  let rz4 : Fin 2 := ⟨(z % 4) / 2, by omega⟩
  obtain ⟨h4, h10s, hx10, hy10, hz4⟩ := strip_mod60_eqs ((mem_g35V1_iff n x).mp hx) hz10 hy
  rw [adj_v12_iff_mod (Or.inl hx) ((mem_g35V3_iff n y).mpr (by omega)) hdist (by omega)]
  have hchk := v1_strip_prop_check r rz4 i; dsimp only [r, rz4] at hchk
  simp only [Nat.add_zero] at h4 h10s hx10
  rw [hz4, h4, h10s, hx10, hy10]; exact hchk

/-- Adjacency characterization for `x ∈ g35V2 n` and `y` at position `i : Fin 5` of a strip. -/
theorem g35V2_strip_adj_iff {n z : ℕ} (hz28 : 28 ≤ z) (hz10 : z % 10 = 8) (hz6 : z % 6 ≠ 0)
    {x y : evenVertexSet n} (hx : x ∈ g35V2 n) {i : Fin 5} (hy : y.1 = z + 6 * i.val)
    (hdist : Nat.dist x.1 y.1 ≠ 10) :
    (g35Graph n).Adj x y ↔
      (z % 4 = 2 ∧
        (((x.1 % 10 = 2 ∨ x.1 % 10 = 8) ∧ (i.val = 1 ∨ i.val = 3)) ∨
         (x.1 % 10 = 0 ∧ (i.val = 1 ∨ i.val = 3)))) ∨
      (z % 4 = 0 ∧
        (((x.1 % 10 = 2 ∨ x.1 % 10 = 8) ∧ i.val = 2) ∨
         ((x.1 % 10 = 4 ∨ x.1 % 10 = 6) ∧ (i.val = 0 ∨ i.val = 2 ∨ i.val = 4)) ∨
         (x.1 % 10 = 0 ∧ (i.val = 0 ∨ i.val = 4)))) := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props y
  let r : Fin 5 := ⟨(x.1 / 12) % 5, Nat.mod_lt _ (by decide)⟩
  let rz4 : Fin 2 := ⟨(z % 4) / 2, by omega⟩
  obtain ⟨h4, h10s, hx10, hy10, hz4⟩ := strip_mod60_eqs ((mem_g35V2_iff n x).mp hx) hz10 hy
  rw [adj_v12_iff_mod (Or.inr hx) ((mem_g35V3_iff n y).mpr (by omega)) hdist (by omega)]
  have hchk := v2_strip_prop_check r rz4 i; dsimp only [r, rz4] at hchk
  rw [hz4, h4, h10s, hx10, hy10]; exact hchk

private lemma mk_even_adj_v3 {n : ℕ} (k : ℕ) (hk_even : Even k) (hk2 : 2 ≤ k)
    (hk_le : k ≤ 2 * n) (hk6 : k % 6 = 0) {y : evenVertexSet n} (hy : y ∈ g35V3 n)
    (hopp : (k + y.1) % 4 = 2) (h10s : k + y.1 ≤ 10 ∨ (k + y.1) % 10 ≠ 0)
    (h10d : Nat.dist k y.1 ≤ 10 ∨ Nat.dist k y.1 % 10 ≠ 0) :
    ∃ x ∈ g35V1 n ∪ g35V2 n, (g35Graph n).Adj x y := by
  have := Nat.even_iff.mp hk_even
  let x : evenVertexSet n := ⟨k, (mem_evenVertexSet_iff n k).mpr ⟨hk_even, hk2, hk_le⟩⟩
  have hx12 : x ∈ g35V1 n ∪ g35V2 n := by
    simp only [Set.mem_union, mem_g35V1_iff, mem_g35V2_iff]; dsimp [x]; omega
  refine ⟨x, hx12, (g35Graph_adj_v12_v3_iff hx12 hy hopp).mpr ⟨?_, ?_⟩⟩ <;>
    rw [isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 10), Nat.dvd_iff_mod_eq_zero] <;>
    dsimp [x] <;> omega

/-- For `6 ≤ n`, every vertex `y ∈ g35V3 n` is adjacent in `g35Graph n` to some vertex of
`g35V1 n ∪ g35V2 n`. -/
theorem exists_adj_v12_of_mem_g35V3 {n : ℕ} (hn : 6 ≤ n) {y : evenVertexSet n}
    (hy : y ∈ g35V3 n) : ∃ x ∈ g35V1 n ∪ g35V2 n, (g35Graph n).Adj x y := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props y; have := (mem_g35V3_iff n y).mp hy
  have mk (k : ℕ) (hke : k % 2 = 0) (hk2 : 2 ≤ k) (hkle : k ≤ 2 * n) (hk6 : k % 6 = 0)
      (h4 : (k + y.1) % 4 = 2) (hs : k + y.1 ≤ 10 ∨ (k + y.1) % 10 ≠ 0)
      (hd : y.1 ≤ k + 10 ∧ k ≤ y.1 + 10 ∨ k % 10 ≠ y.1 % 10) :=
    mk_even_adj_v3 k (Nat.even_iff.mpr hke) hk2 hkle hk6 hy h4 hs (by
      rcases le_total k y.1 with h | h <;>
        [rw [Nat.dist_eq_sub_of_le h]; rw [Nat.dist_eq_sub_of_le_right h]] <;> omega)
  by_cases hy4 : y.1 % 4 = 0
  · exact if h14 : n ≤ 14 ∨ (y.1 % 10 ≠ 4 ∧ y.1 % 10 ≠ 6)
      then mk 6 rfl (by decide) (by omega) rfl (by omega) (by omega) (by omega)
      else mk 18 rfl (by decide) (by omega) rfl (by omega) (by omega) (by omega)
  · exact if h11 : n ≤ 11 ∨ (y.1 % 10 ≠ 2 ∧ y.1 % 10 ≠ 8)
      then mk 12 rfl (by decide) (by omega) rfl (by omega) (by omega) (by omega)
      else mk 24 rfl (by decide) (by omega) rfl (by omega) (by omega) (by omega)

private lemma exists_three_p0_nbrs {n : ℕ} (hn : 16 ≤ n) {x : evenVertexSet n}
    (hx : x ∈ g35V1 n ∪ g35V2 n) (a b c : ℕ)
    (hprop : a < b ∧ b < c ∧ c ≤ 32 ∧ ∀ k, k = a ∨ k = b ∨ k = c →
      k % 2 = 0 ∧ 2 ≤ k ∧ k ∈ ({32, 26, 20, 14, 8, 2, 4, 10, 16, 22} : Set ℕ) ∧
        (x.1 + k) % 4 = 2 ∧ (x.1 + k) % 10 ≠ 0 ∧ x.1 % 10 ≠ k % 10) :
    3 ≤ ({ y ∈ g35InitialPathSet n | (g35Graph n).Adj x y }).ncard ∧
      ∃ y ∈ g35InitialPathSet n, (g35Graph n).Adj x y := by
  rcases hprop with ⟨hab, hbc, hc32, hprop⟩
  let mkV (k : ℕ) (hk : k = a ∨ k = b ∨ k = c) : evenVertexSet n :=
    have ⟨he, h2, _⟩ := hprop k hk
    ⟨k, (mem_evenVertexSet_iff n k).mpr ⟨Nat.even_iff.mpr he, h2, by omega⟩⟩
  have mkP (k : ℕ) (hk : k = a ∨ k = b ∨ k = c) :
      mkV k hk ∈ g35InitialPathSet n ∧ (g35Graph n).Adj x (mkV k hk) :=
    have ⟨_, _, hS, h4, h10s, h10d⟩ := hprop k hk
    ⟨hS, adj_v12_v3_of_mod_ne hx (g35InitialPathSet_subset_g35V3 n hS) h4 h10s h10d⟩
  let va := mkV a (Or.inl rfl); let vb := mkV b (Or.inr (Or.inl rfl))
  let vc := mkV c (Or.inr (Or.inr rfl))
  have hsub : ({va, vb, vc} : Set (evenVertexSet n)) ⊆
      { y ∈ g35InitialPathSet n | (g35Graph n).Adj x y } := by
    rintro y (rfl | rfl | rfl)
    exacts [mkP a (Or.inl rfl), mkP b (Or.inr (Or.inl rfl)), mkP c (Or.inr (Or.inr rfl))]
  have hne' : va ≠ vb ∧ va ≠ vc ∧ vb ≠ vc :=
    ⟨fun h ↦ by have hv : va.1 = vb.1 := congrArg Subtype.val h; dsimp [va, vb, mkV] at hv; omega,
     fun h ↦ by have hv : va.1 = vc.1 := congrArg Subtype.val h; dsimp [va, vc, mkV] at hv; omega,
     fun h ↦ by have hv : vb.1 = vc.1 := congrArg Subtype.val h; dsimp [vb, vc, mkV] at hv; omega⟩
  have hcard : ({va, vb, vc} : Set (evenVertexSet n)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne'.1, hne'.2.1]),
      Set.ncard_insert_of_notMem (by simp [hne'.2.2]), Set.ncard_singleton]
  exact ⟨hcard ▸ Set.ncard_le_ncard hsub, va, (mkP a (Or.inl rfl)).1, (mkP a (Or.inl rfl)).2⟩

/-- For `16 ≤ n`, every vertex `x ∈ g35V1 n ∪ g35V2 n` has at least `3` neighbors in
`g35InitialPathSet n`. -/
theorem exists_adj_p0_of_mem_g35V12 {n : ℕ} (hn : 16 ≤ n) {x : evenVertexSet n}
    (hx : x ∈ g35V1 n ∪ g35V2 n) :
    3 ≤ ({ y ∈ g35InitialPathSet n | (g35Graph n).Adj x y }).ncard ∧
      ∃ y ∈ g35InitialPathSet n, (g35Graph n).Adj x y := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props x
  have go (a b c : ℕ) (ha : a < b ∧ b < c ∧ c ≤ 32)
      (hS : ∀ k, k = a ∨ k = b ∨ k = c →
        k % 2 = 0 ∧ 2 ≤ k ∧ (k = 32 ∨ k = 26 ∨ k = 20 ∨ k = 14 ∨ k = 8 ∨
          k = 2 ∨ k = 4 ∨ k = 10 ∨ k = 16 ∨ k = 22))
      (hm : ∀ k, k = a ∨ k = b ∨ k = c →
        (x.1 + k) % 4 = 2 ∧ (x.1 + k) % 10 ≠ 0 ∧ x.1 % 10 ≠ k % 10) :=
    exists_three_p0_nbrs hn hx a b c ⟨ha.1, ha.2.1, ha.2.2, fun k hk ↦
      ⟨(hS k hk).1, (hS k hk).2.1, by simpa using (hS k hk).2.2, hm k hk⟩⟩
  rcases hx with hx1 | hx2
  · have := (mem_g35V1_iff n x).mp hx1
    exact if h28 : x.1 % 10 = 2 ∨ x.1 % 10 = 8 then
      go 10 14 26 (by decide) (fun _ h ↦ by rcases h with rfl | rfl | rfl <;> decide)
        fun _ h ↦ by rcases h with rfl | rfl | rfl <;> omega
    else if h46 : x.1 % 10 = 4 ∨ x.1 % 10 = 6 then
      go 2 10 22 (by decide) (fun _ h ↦ by rcases h with rfl | rfl | rfl <;> decide)
        fun _ h ↦ by rcases h with rfl | rfl | rfl <;> omega
    else
      go 2 14 26 (by decide) (fun _ h ↦ by rcases h with rfl | rfl | rfl <;> decide)
        fun _ h ↦ by rcases h with rfl | rfl | rfl <;> omega
  · have := (mem_g35V2_iff n x).mp hx2
    exact if h28 : x.1 % 10 = 2 ∨ x.1 % 10 = 8 then
      go 4 16 20 (by decide) (fun _ h ↦ by rcases h with rfl | rfl | rfl <;> decide)
        fun _ h ↦ by rcases h with rfl | rfl | rfl <;> omega
    else if h46 : x.1 % 10 = 4 ∨ x.1 % 10 = 6 then
      go 8 20 32 (by decide) (fun _ h ↦ by rcases h with rfl | rfl | rfl <;> decide)
        fun _ h ↦ by rcases h with rfl | rfl | rfl <;> omega
    else
      go 4 8 32 (by decide) (fun _ h ↦ by rcases h with rfl | rfl | rfl <;> decide)
        fun _ h ↦ by rcases h with rfl | rfl | rfl <;> omega

end Table3AndDomination

section ConnectednessAndDiameter

private def strongAdj35 (a b : ℕ) : Bool :=
  (a + b) % 4 == 2 && (a + b) % 6 != 0 && Nat.dist a b % 6 != 0 &&
    (a + b) % 10 != 0 && Nat.dist a b % 10 != 0

private lemma natAdj35Bool_of_strongAdj35 {a b : ℕ} (h : strongAdj35 a b = true) :
    natAdj35Bool a b = true := by
  simp only [strongAdj35, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rw [natAdj35Bool_def]
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨⟨⟨⟨h.1.1.1.1, Or.inl (by omega)⟩, Or.inl (by omega)⟩, Or.inl (by omega)⟩,
    Or.inl (by omega)⟩

private lemma g35Graph_adj_of_natAdj35Bool {n : ℕ} {a b : evenVertexSet n}
    (h : natAdj35Bool a.1 b.1 = true) : (g35Graph n).Adj a b :=
  (g35Graph_adj_iff_natAdj35Bool a b).mpr h

private lemma strongAdj35_of_mod60_hub {a h : ℕ} (hh : h ≤ 36)
    (hs : strongAdj35 (a % 60) h = true) : strongAdj35 a h = true := by
  by_cases ha60 : a < 60
  · rwa [Nat.mod_eq_of_lt ha60] at hs
  · have hd_eq : Nat.dist a h = a - h := Nat.dist_eq_sub_of_le_right (by omega)
    simp only [strongAdj35, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hs ⊢
    have hmods : Nat.dist a h % 6 ≠ 0 ∧ Nat.dist a h % 10 ≠ 0 := by
      rcases le_total (a % 60) h with hle | hle <;>
        [rw [Nat.dist_eq_sub_of_le hle] at hs; rw [Nat.dist_eq_sub_of_le_right hle] at hs] <;> omega
    exact ⟨⟨⟨⟨by omega, by omega⟩, hmods.1⟩, by omega⟩, hmods.2⟩

private lemma natAdj35Bool_of_mod_ne {a b : ℕ} (h4 : (a + b) % 4 = 2)
    (h6s : (a + b) % 6 ≠ 0) (h10s : (a + b) % 10 ≠ 0)
    (h6d : a % 6 ≠ b % 6) (h10d : a % 10 ≠ b % 10) : natAdj35Bool a b = true := by
  rw [natAdj35Bool_def]
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.dvd_iff_mod_eq_zero]
  rcases le_total a b with h | h <;>
    [rw [Nat.dist_eq_sub_of_le h]; rw [Nat.dist_eq_sub_of_le_right h]] <;>
    exact ⟨⟨⟨⟨h4, Or.inl (by omega)⟩, Or.inl (by omega)⟩, Or.inl (by omega)⟩, Or.inl (by omega)⟩

private lemma natAdj35Bool_of_dist_le10 {a b : ℕ} (h4 : (a + b) % 4 = 2)
    (h6s : (a + b) % 6 ≠ 0) (h10s : (a + b) % 10 ≠ 0)
    (hd6 : Nat.dist a b ≤ 6 ∨ Nat.dist a b % 6 ≠ 0) (hd10 : Nat.dist a b ≤ 10) :
    natAdj35Bool a b = true := by
  rw [natAdj35Bool_def]
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.dvd_iff_mod_eq_zero]
  exact ⟨⟨⟨⟨h4, Or.inl (by omega)⟩, hd6.elim (fun h ↦ Or.inr (by omega)) Or.inl⟩,
    Or.inl (by omega)⟩, Or.inr (by omega)⟩

private def canMinus6 (r : Fin 30) : Bool := (2 * r.val) % 6 != 0 && (2 * r.val) % 10 != 8
private def canMinus10 (r : Fin 30) : Bool := (2 * r.val) % 6 != 2 && (2 * r.val) % 10 != 0
private def hubAdj (i j : Fin 18) : Bool := natAdj35Bool (2 * (i.val + 1)) (2 * (j.val + 1))
private def smallReach2 (m : ℕ) (i j : Fin 18) : Bool :=
  i == j || hubAdj i j || (List.finRange 18).any fun x ↦ x.val ≤ m && hubAdj i x && hubAdj x j
private def smallHasWalk4 (m : ℕ) (i j : Fin 18) : Bool :=
  (List.finRange 18).any fun x ↦ x.val ≤ m && smallReach2 m i x && smallReach2 m x j

private lemma smallHasWalk4_all : ∀ i j : Fin 18, smallHasWalk4 (max i.val j.val) i j = true := by
  have h1 : ∀ x : Fin 9, ∀ j : Fin 18,
      smallHasWalk4 (max x.val j.val) ⟨x.val, by omega⟩ j = true := by decide
  have h2 : ∀ x : Fin 9, ∀ j : Fin 18,
      smallHasWalk4 (max (x.val + 9) j.val) ⟨x.val + 9, by omega⟩ j = true := by decide
  intro i j; by_cases hi : i.val < 9
  · exact h1 ⟨i.val, hi⟩ j
  · rw [show max i.val j.val = max (i.val - 9 + 9) j.val by omega,
      show i = ⟨i.val - 9 + 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact h2 ⟨i.val - 9, by omega⟩ j

private abbrev mkEvenV (n k : ℕ) (he : Even k) (h2 : 2 ≤ k) (hle : k ≤ 2 * n) : evenVertexSet n :=
  ⟨k, (mem_evenVertexSet_iff n k).mpr ⟨he, h2, hle⟩⟩
private abbrev mkHub (n : ℕ) (h : Fin 18) (hh : 2 * (h.val + 1) ≤ 2 * n) : evenVertexSet n :=
  mkEvenV n (2 * (h.val + 1)) (even_two_mul _) (by omega) hh

private lemma edist_le_two_of_smallReach2 {n m : ℕ} {i j : Fin 18}
    (hm : 2 * (m + 1) ≤ 2 * n) (hi : i.val ≤ m) (hj : j.val ≤ m)
    (h : smallReach2 m i j = true) :
    (g35Graph n).edist (mkHub n i (by omega)) (mkHub n j (by omega)) ≤ 2 := by
  simp only [smallReach2, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange,
    Bool.and_eq_true, decide_eq_true_eq, true_and] at h
  rcases h with (rfl | hadj) | ⟨x, ⟨hx_le, hix⟩, hxj⟩
  · simp
  · exact (g35Graph_adj_of_natAdj35Bool (a := mkHub n i (by omega))
      (b := mkHub n j (by omega)) hadj).toWalk.edist_le.trans (by simp)
  · have hlen : (Walk.cons (g35Graph_adj_of_natAdj35Bool (a := mkHub n i (by omega))
        (b := mkHub n x (by omega)) hix)
        (Walk.cons (g35Graph_adj_of_natAdj35Bool (a := mkHub n x (by omega))
          (b := mkHub n j (by omega)) hxj) Walk.nil)).length = 2 := rfl
    exact Walk.edist_le _ |>.trans (by rw [hlen]; exact_mod_cast (by decide : 2 ≤ 2))

private lemma edist_le_four_of_le_36 {n : ℕ} {u v : evenVertexSet n}
    (hu : u.1 ≤ 36) (hv : v.1 ≤ 36) : (g35Graph n).edist u v ≤ 4 := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props u; obtain ⟨_, _, _⟩ := evenVertexSet_props v
  let i : Fin 18 := ⟨u.1 / 2 - 1, by omega⟩; let j : Fin 18 := ⟨v.1 / 2 - 1, by omega⟩
  have h4 := smallHasWalk4_all i j
  simp only [smallHasWalk4, List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, true_and] at h4
  rcases h4 with ⟨x, ⟨hx_le, hix⟩, hxj⟩
  have hm_le : 2 * (max i.val j.val + 1) ≤ 2 * n := by dsimp [i, j]; omega
  have hu_eq : u = mkHub n i (by omega) := Subtype.ext (by dsimp [mkHub, mkEvenV, i]; omega)
  have hv_eq : v = mkHub n j (by omega) := Subtype.ext (by dsimp [mkHub, mkEvenV, j]; omega)
  rw [congrArg₂ (g35Graph n).edist hu_eq hv_eq]
  exact SimpleGraph.edist_triangle.trans ((add_le_add
    (edist_le_two_of_smallReach2 hm_le (le_max_left _ _) hx_le hix)
    (edist_le_two_of_smallReach2 hm_le hx_le (le_max_right _ _) hxj)).trans (by decide))

private def reach1 (r : Fin 30) (h : Fin 18) : Bool := strongAdj35 (2 * r.val) (2 * (h.val + 1))
private def reach2 (r : Fin 30) (h : Fin 18) : Bool :=
  reach1 r h || (canMinus6 r && reach1 ⟨(r.val + 27) % 30, Nat.mod_lt _ (by decide)⟩ h) ||
    (canMinus10 r && reach1 ⟨(r.val + 25) % 30, Nat.mod_lt _ (by decide)⟩ h) ||
    (List.finRange 18).any fun h' ↦ reach1 r h' && hubAdj h' h
private def reachStep (f : Fin 30 → Fin 18 → Bool) (r : Fin 30) (h : Fin 18) : Bool :=
  f r h || (List.finRange 18).any fun h' ↦ f r h' && hubAdj h' h
private def reach3 := reachStep reach2
private def reach4 := reachStep reach3

private lemma reach4_all : ∀ (r : Fin 30) (h : Fin 18), reach4 r h = true := by
  have h1 : ∀ (r : Fin 10) (h : Fin 18), reach4 ⟨r.val, by omega⟩ h = true := by decide
  have h2 : ∀ (r : Fin 10) (h : Fin 18), reach4 ⟨r.val + 10, by omega⟩ h = true := by decide
  have h3 : ∀ (r : Fin 10) (h : Fin 18), reach4 ⟨r.val + 20, by omega⟩ h = true := by decide
  intro r h; by_cases hr10 : r.val < 10
  · exact h1 ⟨r.val, hr10⟩ h
  · by_cases hr20 : r.val < 20
    · rw [show r = ⟨r.val - 10 + 10, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact h2 ⟨r.val - 10, by omega⟩ h
    · rw [show r = ⟨r.val - 20 + 20, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact h3 ⟨r.val - 20, by omega⟩ h

private lemma edist_le_one_of_reach1 {n : ℕ} {u : evenVertexSet n} {h : Fin 18}
    (hh_le : 36 ≤ 2 * n) (hr : reach1 ⟨(u.1 % 60) / 2, by omega⟩ h = true) :
    (g35Graph n).edist u (mkHub n h (by omega)) ≤ 1 := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props u
  have hs := strongAdj35_of_mod60_hub (a := u.1) (h := 2 * (h.val + 1)) (by omega)
    (by simpa [reach1, show 2 * ((u.1 % 60) / 2) = u.1 % 60 by omega] using hr)
  exact (g35Graph_adj_of_natAdj35Bool
    (natAdj35Bool_of_strongAdj35 hs)).toWalk.edist_le.trans (by simp)

private lemma edist_step_hub {n : ℕ} {u : evenVertexSet n} {h1 h2 : Fin 18}
    (hh_le : 36 ≤ 2 * n) (hk : ℕ) (hdist : (g35Graph n).edist u (mkHub n h1 (by omega)) ≤ hk)
    (hadj : hubAdj h1 h2 = true) : (g35Graph n).edist u (mkHub n h2 (by omega)) ≤ hk + 1 :=
  SimpleGraph.edist_triangle.trans (add_le_add hdist ((g35Graph_adj_of_natAdj35Bool
    (a := mkHub n h1 (by omega))
    (b := mkHub n h2 (by omega)) hadj).toWalk.edist_le.trans (by simp)))

private lemma edist_sub_reach1 {n d : ℕ} {u : evenVertexSet n} {h : Fin 18} (hu38 : 38 ≤ u.1)
    (hh_le : 36 ≤ 2 * n) (hd_even : d % 2 = 0) (hd10 : d ≤ 10)
    (h4 : (u.1 + (u.1 - d)) % 4 = 2) (h6s : (u.1 + (u.1 - d)) % 6 ≠ 0)
    (h10s : (u.1 + (u.1 - d)) % 10 ≠ 0) (hd6 : d ≤ 6 ∨ d % 6 ≠ 0)
    (hr : reach1 ⟨((u.1 - d) % 60) / 2, by omega⟩ h = true) :
    (g35Graph n).edist u (mkHub n h (by omega)) ≤ 2 := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props u
  let ud : evenVertexSet n :=
    mkEvenV n (u.1 - d) (Nat.even_iff.mpr (by omega)) (by omega) (by omega)
  have hdeq : Nat.dist u.1 ud.1 = d := by
    dsimp [ud, mkEvenV]; rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
  have hstep : (g35Graph n).edist u ud ≤ 1 := (g35Graph_adj_of_natAdj35Bool (a := u) (b := ud)
    (natAdj35Bool_of_dist_le10 h4 h6s h10s (hdeq ▸ hd6) (hdeq ▸ hd10))).toWalk.edist_le.trans
    (by simp)
  have hstep2 : (g35Graph n).edist ud (mkHub n h (by omega)) ≤ 1 :=
    edist_le_one_of_reach1 (u := ud) hh_le hr
  exact (SimpleGraph.edist_triangle (v := ud)).trans ((add_le_add hstep hstep2).trans (by decide))

private lemma edist_le_two_of_reach2 {n : ℕ} {u : evenVertexSet n} (hu38 : 38 ≤ u.1)
    {h : Fin 18} (hh_le : 36 ≤ 2 * n) (hr : reach2 ⟨(u.1 % 60) / 2, by omega⟩ h = true) :
    (g35Graph n).edist u (mkHub n h (by omega)) ≤ 2 := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props u
  simp only [reach2, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_finRange,
    true_and] at hr
  rcases hr with ((h1 | ⟨hm6, h1⟩) | ⟨hm10, h1⟩) | ⟨h', hh', hadj⟩
  · exact (edist_le_one_of_reach1 hh_le h1).trans (by decide)
  · simp only [canMinus6, Bool.and_eq_true, bne_iff_ne, ne_eq] at hm6
    exact edist_sub_reach1 (d := 6) hu38 hh_le (by decide) (by decide) (by omega) (by omega)
      (by omega) (Or.inl le_rfl) (by convert h1 using 2; exact Fin.ext (by dsimp; omega))
  · simp only [canMinus10, Bool.and_eq_true, bne_iff_ne, ne_eq] at hm10
    exact edist_sub_reach1 (d := 10) hu38 hh_le (by decide) le_rfl (by omega) (by omega)
      (by omega) (Or.inr (by decide)) (by convert h1 using 2; exact Fin.ext (by dsimp; omega))
  · exact edist_step_hub hh_le 1 (edist_le_one_of_reach1 hh_le hh') hadj

private lemma edist_reachStep {n k : ℕ} {f : Fin 30 → Fin 18 → Bool} (hh_le : 36 ≤ 2 * n)
    (hf : ∀ {u : evenVertexSet n} {h : Fin 18}, 38 ≤ u.1 →
      f ⟨(u.1 % 60) / 2, by omega⟩ h = true → (g35Graph n).edist u (mkHub n h (by omega)) ≤ k)
    {u : evenVertexSet n} (hu38 : 38 ≤ u.1) {h : Fin 18}
    (hr : reachStep f ⟨(u.1 % 60) / 2, by omega⟩ h = true) :
    (g35Graph n).edist u (mkHub n h (by omega)) ≤ k + 1 := by
  simp only [reachStep, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
    true_and] at hr
  exact hr.elim (fun h0 ↦ (hf hu38 h0).trans (by simp))
    fun ⟨_, hh', hadj⟩ ↦ edist_step_hub hh_le k (hf hu38 hh') hadj

private lemma edist_le_three_of_reach3 {n : ℕ} {u : evenVertexSet n} (hu38 : 38 ≤ u.1)
    {h : Fin 18} (hh_le : 36 ≤ 2 * n) (hr : reach3 ⟨(u.1 % 60) / 2, by omega⟩ h = true) :
    (g35Graph n).edist u (mkHub n h (by omega)) ≤ 3 :=
  edist_reachStep hh_le (fun hu h0 ↦ edist_le_two_of_reach2 hu hh_le h0) hu38 hr

private lemma edist_le_four_of_reach4 {n : ℕ} {u : evenVertexSet n} (hu38 : 38 ≤ u.1)
    {h : Fin 18} (hh_le : 36 ≤ 2 * n) (hr : reach4 ⟨(u.1 % 60) / 2, by omega⟩ h = true) :
    (g35Graph n).edist u (mkHub n h (by omega)) ≤ 4 :=
  edist_reachStep hh_le (fun hu h0 ↦ edist_le_three_of_reach3 hu hh_le h0) hu38 hr

private def pairOk (a b : Fin 30) : Bool := (List.finRange 18).any fun h ↦
  (reach2 a h && reach2 b h) || (reach3 a h && reach1 b h) || (reach1 a h && reach3 b h)

private def isBad24 (a b : Fin 30) : Bool :=
  let u := 2 * a.val; let v := 2 * b.val
  ((u == 38 || u == 58) && (v == 8 || v == 20 || v == 28 || v == 32 || v == 40 || v == 52)) ||
  ((v == 38 || v == 58) && (u == 8 || u == 20 || u == 28 || u == 32 || u == 40 || u == 52))

private lemma pairOk_or_bad24 : ∀ a b : Fin 30, (pairOk a b || isBad24 a b) = true := by
  have q11 : ∀ x y : Fin 15, (pairOk ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ ||
      isBad24 ⟨x.val, by omega⟩ ⟨y.val, by omega⟩) = true := by decide
  have q12 : ∀ x y : Fin 15, (pairOk ⟨x.val, by omega⟩ ⟨y.val + 15, by omega⟩ ||
      isBad24 ⟨x.val, by omega⟩ ⟨y.val + 15, by omega⟩) = true := by decide
  have q21 : ∀ x y : Fin 15, (pairOk ⟨x.val + 15, by omega⟩ ⟨y.val, by omega⟩ ||
      isBad24 ⟨x.val + 15, by omega⟩ ⟨y.val, by omega⟩) = true := by decide
  have q22 : ∀ x y : Fin 15, (pairOk ⟨x.val + 15, by omega⟩ ⟨y.val + 15, by omega⟩ ||
      isBad24 ⟨x.val + 15, by omega⟩ ⟨y.val + 15, by omega⟩) = true := by decide
  intro a b; by_cases ha : a.val < 15 <;> by_cases hb : b.val < 15
  · exact q11 ⟨a.val, ha⟩ ⟨b.val, hb⟩
  · rw [show b = ⟨b.val - 15 + 15, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact q12 ⟨a.val, ha⟩ ⟨b.val - 15, by omega⟩
  · rw [show a = ⟨a.val - 15 + 15, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact q21 ⟨a.val - 15, by omega⟩ ⟨b.val, hb⟩
  · rw [show a = ⟨a.val - 15 + 15, by omega⟩ from Fin.ext (by dsimp; omega),
      show b = ⟨b.val - 15 + 15, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact q22 ⟨a.val - 15, by omega⟩ ⟨b.val - 15, by omega⟩

private lemma natAdj35_chain_step {n : ℕ} (a b c d : ℕ)
    (ha : Even a ∧ 2 ≤ a ∧ a ≤ 2 * n) (hb : Even b ∧ 2 ≤ b ∧ b ≤ 2 * n)
    (hc : Even c ∧ 2 ≤ c ∧ c ≤ 2 * n) (hd : Even d ∧ 2 ≤ d ∧ d ≤ 2 * n)
    (h1 : natAdj35Bool a b = true) (h2 : natAdj35Bool b c = true)
    (h3 : natAdj35Bool c d = true) : (g35Graph n).edist ⟨a, ha⟩ ⟨d, hd⟩ ≤ 4 := by
  have hlen : (Walk.cons (g35Graph_adj_of_natAdj35Bool (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) h1)
    (Walk.cons (g35Graph_adj_of_natAdj35Bool (a := ⟨b, hb⟩) (b := ⟨c, hc⟩) h2)
    (Walk.cons (g35Graph_adj_of_natAdj35Bool (a := ⟨c, hc⟩) (b := ⟨d, hd⟩) h3)
    Walk.nil))).length = 3 := rfl
  exact (Walk.edist_le _).trans (by rw [hlen]; exact_mod_cast (by decide : 3 ≤ 4))

private lemma edist_bad24_step {n : ℕ} {u v : evenVertexSet n} (b c : ℕ)
    (hb : b % 2 = 0 ∧ 2 ≤ b ∧ b ≤ 2 * n) (hc : c % 2 = 0 ∧ 2 ≤ c ∧ c ≤ 2 * n)
    (h1 : (u.1 + b) % 4 = 2 ∧ (u.1 + b) % 6 ≠ 0 ∧ (u.1 + b) % 10 ≠ 0 ∧
      u.1 % 6 ≠ b % 6 ∧ u.1 % 10 ≠ b % 10)
    (h2 : (b + c) % 4 = 2 ∧ (b + c) % 6 ≠ 0 ∧ (b + c) % 10 ≠ 0 ∧ (b + 10 = c ∨ c + 10 = b))
    (h3 : (c + v.1) % 4 = 2 ∧ (c + v.1) % 6 ≠ 0 ∧ (c + v.1) % 10 ≠ 0 ∧
      (c + 6 = v.1 ∨ v.1 + 6 = c)) : (g35Graph n).edist u v ≤ 4 := by
  have hd_bc : Nat.dist b c = 10 := by
    rcases h2.2.2.2 with h | h <;>
      [rw [Nat.dist_eq_sub_of_le (by omega)]; rw [Nat.dist_eq_sub_of_le_right (by omega)]] <;> omega
  have hd_cv : Nat.dist c v.1 = 6 := by
    rcases h3.2.2.2 with h | h <;>
      [rw [Nat.dist_eq_sub_of_le (by omega)]; rw [Nat.dist_eq_sub_of_le_right (by omega)]] <;> omega
  exact natAdj35_chain_step u.1 b c v.1 u.2 ⟨Nat.even_iff.mpr hb.1, hb.2⟩
    ⟨Nat.even_iff.mpr hc.1, hc.2⟩ v.2 (natAdj35Bool_of_mod_ne h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1
    h1.2.2.2.2) (natAdj35Bool_of_dist_le10 h2.1 h2.2.1 h2.2.2.1 (Or.inr (by omega)) (by omega))
    (natAdj35Bool_of_dist_le10 h3.1 h3.2.1 h3.2.2.1 (Or.inl (by omega)) (by omega))

private lemma edist_bad24_one_side {n : ℕ} {u v : evenVertexSet n}
    (hu38 : 38 ≤ u.1) (hv38 : 38 ≤ v.1) (hu_mod : u.1 % 60 = 38 ∨ u.1 % 60 = 58)
    (hv_mod : v.1 % 60 = 8 ∨ v.1 % 60 = 20 ∨ v.1 % 60 = 28 ∨ v.1 % 60 = 32 ∨
      v.1 % 60 = 40 ∨ v.1 % 60 = 52) : (g35Graph n).edist u v ≤ 4 := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props u; obtain ⟨_, _, _⟩ := evenVertexSet_props v
  have down (b c : ℕ) (hb : b % 2 = 0 ∧ 2 ≤ b ∧ b ≤ 2 * n) (hc : c % 2 = 0 ∧ 2 ≤ c ∧ c ≤ 2 * n)
      (h1 : (u.1 + b) % 4 = 2 ∧ (u.1 + b) % 6 ≠ 0 ∧ (u.1 + b) % 10 ≠ 0 ∧
        u.1 % 6 ≠ b % 6 ∧ u.1 % 10 ≠ b % 10)
      (h2 : (b + c) % 4 = 2 ∧ (b + c) % 6 ≠ 0 ∧ (b + c) % 10 ≠ 0 ∧ (b + 10 = c ∨ c + 10 = b))
      (h3 : (c + v.1) % 4 = 2 ∧ (c + v.1) % 6 ≠ 0 ∧ (c + v.1) % 10 ≠ 0 ∧
        (c + 6 = v.1 ∨ v.1 + 6 = c)) : (g35Graph n).edist u v ≤ 4 :=
    edist_bad24_step b c hb hc h1 h2 h3
  by_cases hv4052 : v.1 % 60 = 40 ∨ v.1 % 60 = 52
  · exact down (v.1 - 16) (v.1 - 6) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
      ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
  · have : 68 ≤ v.1 := by omega
    by_cases huv_top : u.1 + 6 ≤ 2 * n
    · have up_step (h : ℕ) (hh : (h = 18 ∧ v.1 % 60 = 20) ∨ (h = 30 ∧ v.1 % 60 ≠ 20)) :
          (g35Graph n).edist u v ≤ 4 := natAdj35_chain_step u.1 (u.1 + 6) h v.1 u.2
        ⟨Nat.even_iff.mpr (by omega), by omega, huv_top⟩
        ⟨Nat.even_iff.mpr (by omega), by omega, by omega⟩ v.2
        (natAdj35Bool_of_dist_le10 (by omega) (by omega) (by omega)
          (Or.inl (by rw [Nat.dist_eq_sub_of_le (by omega)]; omega))
          (by rw [Nat.dist_eq_sub_of_le (by omega)]; omega))
        (natAdj35Bool_of_mod_ne (by omega) (by omega) (by omega) (by omega) (by omega))
        (natAdj35Bool_of_mod_ne (by omega) (by omega) (by omega) (by omega) (by omega))
      exact if hv20 : v.1 % 60 = 20 then up_step 18 (Or.inl ⟨rfl, hv20⟩)
        else up_step 30 (Or.inr ⟨rfl, hv20⟩)
    · have : v.1 ≤ u.1 - 6 := by omega
      by_cases hv8 : v.1 % 60 = 8
      · exact down (v.1 + 16) (v.1 + 6) ⟨by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega, Or.inr (by omega)⟩
          ⟨by omega, by omega, by omega, Or.inr (by omega)⟩
      · by_cases hv28 : v.1 % 60 = 28
        · exact down (v.1 - 4) (v.1 + 6) ⟨by omega, by omega, by omega⟩
            ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
            ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
            ⟨by omega, by omega, by omega, Or.inr (by omega)⟩
        · exact down (v.1 + 4) (v.1 - 6) ⟨by omega, by omega, by omega⟩
            ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
            ⟨by omega, by omega, by omega, Or.inr (by omega)⟩
            ⟨by omega, by omega, by omega, Or.inl (by omega)⟩

private lemma edist_via_hub {n : ℕ} {u v : evenVertexSet n} (h : Fin 18) (hh : 36 ≤ 2 * n)
    {k₁ k₂ : ℕ} (hk : k₁ + k₂ = 4) (h1 : (g35Graph n).edist u (mkHub n h (by omega)) ≤ k₁)
    (h2 : (g35Graph n).edist v (mkHub n h (by omega)) ≤ k₂) : (g35Graph n).edist u v ≤ 4 := by
  have htri : (g35Graph n).edist u v ≤
      (g35Graph n).edist u (mkHub n h (by omega)) + (g35Graph n).edist v (mkHub n h (by omega)) :=
    (congrArg ((g35Graph n).edist u (mkHub n h (by omega)) + ·)
      (edist_comm (u := mkHub n h (by omega)) (v := v))) ▸ SimpleGraph.edist_triangle
  exact htri.trans ((add_le_add h1 h2).trans (by exact_mod_cast hk.le))

/-- Every pair of vertices in `g35Graph n` lies at extended distance at most `4`. -/
theorem edist_g35Graph_le_four {n : ℕ} (u v : evenVertexSet n) : (g35Graph n).edist u v ≤ 4 := by
  obtain ⟨_, _, _⟩ := evenVertexSet_props u; obtain ⟨_, _, _⟩ := evenVertexSet_props v
  by_cases hu36 : u.1 ≤ 36 <;> by_cases hv36 : v.1 ≤ 36
  · exact edist_le_four_of_le_36 hu36 hv36
  · let r : Fin 30 := ⟨(v.1 % 60) / 2, by omega⟩; let h : Fin 18 := ⟨u.1 / 2 - 1, by omega⟩
    have hu_eq : u = mkHub n h (by omega) := Subtype.ext (by dsimp [mkHub, mkEvenV, h]; omega)
    rw [edist_comm, hu_eq]; exact edist_le_four_of_reach4 (by omega) (by omega) (reach4_all r h)
  · let r : Fin 30 := ⟨(u.1 % 60) / 2, by omega⟩; let h : Fin 18 := ⟨v.1 / 2 - 1, by omega⟩
    have hv_eq : v = mkHub n h (by omega) := Subtype.ext (by dsimp [mkHub, mkEvenV, h]; omega)
    rw [hv_eq]; exact edist_le_four_of_reach4 (by omega) (by omega) (reach4_all r h)
  · have hh_le : 36 ≤ 2 * n := by omega
    let ra : Fin 30 := ⟨(u.1 % 60) / 2, by omega⟩; let rb : Fin 30 := ⟨(v.1 % 60) / 2, by omega⟩
    have hcase := pairOk_or_bad24 ra rb; simp only [Bool.or_eq_true] at hcase
    rcases hcase with hok | hbad
    · simp only [pairOk, List.any_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.and_eq_true,
        true_and] at hok
      rcases hok with ⟨h, (⟨h2a, h2b⟩ | ⟨h3a, h1b⟩) | ⟨h1a, h3b⟩⟩
      · exact edist_via_hub h hh_le (k₁ := 2) (k₂ := 2) rfl
          (edist_le_two_of_reach2 (by omega) hh_le h2a)
          (edist_le_two_of_reach2 (by omega) hh_le h2b)
      · exact edist_via_hub h hh_le (k₁ := 3) (k₂ := 1) rfl
          (edist_le_three_of_reach3 (by omega) hh_le h3a) (edist_le_one_of_reach1 hh_le h1b)
      · exact edist_via_hub h hh_le (k₁ := 1) (k₂ := 3) rfl
          (edist_le_one_of_reach1 hh_le h1a) (edist_le_three_of_reach3 (by omega) hh_le h3b)
    · simp only [isBad24, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbad
      rcases hbad with ⟨hu_m, hv_m⟩ | ⟨hv_m, hu_m⟩
      · exact edist_bad24_one_side (by omega) (by omega) (by dsimp [ra] at hu_m; omega)
          (by dsimp [rb] at hv_m; omega)
      · rw [edist_comm]
        exact edist_bad24_one_side (by omega) (by omega) (by dsimp [rb] at hv_m; omega)
          (by dsimp [ra] at hu_m; omega)

/-- The extended diameter of `g35Graph n` is at most `4` for all `n : ℕ`. -/
theorem ediam_g35Graph_le_four (n : ℕ) : (g35Graph n).ediam ≤ 4 :=
  ediam_le_of_edist_le edist_g35Graph_le_four

/-- For `1 ≤ n`, the graph `g35Graph n` is connected. -/
theorem connected_g35Graph {n : ℕ} (hn : 1 ≤ n) : (g35Graph n).Connected := by
  have : Nonempty (evenVertexSet n) := ⟨mkEvenV n 2 even_two le_rfl (by omega)⟩
  refine connected_of_ediam_ne_top fun htop ↦ ?_
  have hle := ediam_g35Graph_le_four n; rw [htop] at hle
  exact (by decide : ¬ (⊤ : ℕ∞) ≤ 4) hle

/-- The diameter of `g35Graph n` is at most `4` for all `n : ℕ`. -/
theorem diam_g35Graph_le_four (n : ℕ) : (g35Graph n).diam ≤ 4 := by
  simpa [diam] using ENat.toNat_le_toNat (ediam_g35Graph_le_four n) (by decide)

private lemma walk_parity_of_isBipartiteWith {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) {u v : V} (w : G.Walk u v) :
    (u ∈ X → v ∈ X → w.length % 2 = 0) ∧ (u ∈ Y → v ∈ X → w.length % 2 = 1) := by
  induction w with
  | nil => exact ⟨fun _ _ ↦ rfl, fun hu hv ↦ (Set.disjoint_left.mp hbip.disjoint hv hu).elim⟩
  | @cons a b c hadj _ ih =>
    refine ⟨fun ha hc ↦ ?_, fun ha hc ↦ ?_⟩
    · have := ih.2 (hbip.mem_of_mem_adj ha hadj) hc; rw [Walk.length_cons]; omega
    · have := ih.1 (hbip.symm.mem_of_mem_adj ha hadj) hc; rw [Walk.length_cons]; omega

private lemma edist_ne_three_of_evenPartX {n : ℕ} {u v : evenVertexSet n}
    (hu : u ∈ evenPartX n) (hv : v ∈ evenPartX n) : (g35Graph n).edist u v ≠ 3 := by
  intro h3; obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe h3
  have := (walk_parity_of_isBipartiteWith (isBipartiteWith_g35Graph n) w).1 hu hv
  have : w.length = 3 := Nat.cast_injective hw; omega

private lemma reach3_13_all :
    ∀ a b : Fin 13, (List.finRange 13).any (fun x ↦
      smallReach2 12 ⟨a.val, by omega⟩ ⟨x.val, by omega⟩ &&
      (x == b || hubAdj ⟨x.val, by omega⟩ ⟨b.val, by omega⟩)) = true := by decide

/-- For `n = 13`, `g35Graph 13` has extended diameter `3`. -/
theorem ediam_g35Graph_thirteen : (g35Graph 13).ediam = 3 := by
  have hle : (g35Graph 13).ediam ≤ 3 := ediam_le_of_edist_le fun u v ↦ by
    obtain ⟨_, _, _⟩ := evenVertexSet_props u; obtain ⟨_, _, _⟩ := evenVertexSet_props v
    let i : Fin 13 := ⟨u.1 / 2 - 1, by omega⟩; let j : Fin 13 := ⟨v.1 / 2 - 1, by omega⟩
    have h := reach3_13_all i j
    simp only [List.any_eq_true, List.mem_finRange, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, true_and] at h
    rcases h with ⟨x, hix, hxj⟩
    have hi := i.isLt; have hx := x.isLt; have hj := j.isLt
    let i' : Fin 18 := ⟨i.val, by omega⟩; let x' : Fin 18 := ⟨x.val, by omega⟩
    let j' : Fin 18 := ⟨j.val, by omega⟩
    have ed1 := edist_le_two_of_smallReach2 (n := 13) (m := 12) (by decide)
      (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ x.isLt) hix
    have ed2 : (g35Graph 13).edist (mkHub 13 x' (by dsimp [x']; omega))
        (mkHub 13 j' (by dsimp [j']; omega)) ≤ 1 := by
      rcases hxj with rfl | h
      · simp [x', j']
      · exact (g35Graph_adj_of_natAdj35Bool (a := mkHub 13 x' (by dsimp [x']; omega))
          (b := mkHub 13 j' (by dsimp [j']; omega)) h).toWalk.edist_le.trans (by simp)
    have hu_eq : u = mkHub 13 i' (by dsimp [i']; omega) :=
      Subtype.ext (by dsimp [mkHub, mkEvenV, i', i]; omega)
    have hv_eq : v = mkHub 13 j' (by dsimp [j']; omega) :=
      Subtype.ext (by dsimp [mkHub, mkEvenV, j', j]; omega)
    rw [congrArg₂ (g35Graph 13).edist hu_eq hv_eq]
    exact SimpleGraph.edist_triangle.trans ((add_le_add ed1 ed2).trans (by decide))
  refine le_antisymm hle (le_trans ?_ (edist_le_ediam (u := (⟨6, by decide⟩ : evenVertexSet 13))
    (v := ⟨12, by decide⟩)))
  by_contra! hlt
  have hle2 : (g35Graph 13).edist ⟨6, by decide⟩ ⟨12, by decide⟩ ≤ 2 :=
    Order.le_of_lt_add_one hlt
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top
    (fun ht ↦ by rw [ht] at hlt; exact (by decide : ¬ (⊤ : ℕ∞) < 3) hlt)
  have := (walk_parity_of_isBipartiteWith (isBipartiteWith_g35Graph 13) w).2
    ((mem_evenPartY_iff 13 ⟨6, by decide⟩).mpr (by decide))
    ((mem_evenPartX_iff 13 ⟨12, by decide⟩).mpr (by decide))
  have : w.length ≤ 2 := Nat.cast_le.mp (hw ▸ hle2)
  exact (by decide : ¬ (g35Graph 13).Adj ⟨6, by decide⟩ ⟨12, by decide⟩)
    (w.adj_of_length_eq_one (by omega))

/-- For `n = 13`, `g35Graph 13` has diameter `3`. -/
theorem diam_g35Graph_thirteen : (g35Graph 13).diam = 3 := by
  rw [diam, ediam_g35Graph_thirteen]; rfl

private lemma edist_lt_four_elim {n : ℕ} {u v : evenVertexSet n} (hu : u ∈ evenPartX n)
    (hv : v ∈ evenPartX n) (hne : u.1 ≠ v.1) (hmod4 : (u.1 + v.1) % 4 ≠ 2)
    (hlt : (g35Graph n).edist u v < 4) :
    ∃ mid : evenVertexSet n, (g35Graph n).Adj u mid ∧ (g35Graph n).Adj mid v := by
  have hne_top : (g35Graph n).edist u v ≠ ⊤ :=
    fun ht ↦ by rw [ht] at hlt; exact (by decide : ¬ (⊤ : ℕ∞) < 4) hlt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (g35Graph n).edist u v = k := ⟨_, (ENat.natCast_toNat hne_top).symm⟩
  have hk4 : k < 4 := by rw [hk] at hlt; exact_mod_cast hlt
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [Nat.cast_zero, edist_eq_zero_iff] at hk; exact (hne (congrArg Subtype.val hk)).elim
  · rw [Nat.cast_one, edist_eq_one_iff_adj, g35Graph_adj_iff_mod4] at hk; exact (hmod4 hk.1).elim
  · rw [Nat.cast_ofNat, edist_eq_two_iff] at hk
    obtain ⟨mid, h1, h2⟩ := hk.2.2; rw [mem_neighborSet] at h1; rw [mem_neighborSet, adj_comm] at h2
    exact ⟨mid, h1, h2⟩
  · exact (edist_ne_three_of_evenPartX hu hv hk).elim

private lemma edist_four_witness_14_15 {n : ℕ} (hn : n = 14 ∨ n = 15) :
    4 ≤ (g35Graph n).ediam := by
  let v12 := mkEvenV n 12 (by decide) (by decide) (by omega)
  let v28 := mkEvenV n 28 (by decide) (by decide) (by omega)
  refine le_trans ?_ (edist_le_ediam (u := v12) (v := v28)); by_contra! hlt
  obtain ⟨mid, h1, h2⟩ := edist_lt_four_elim
    ((mem_evenPartX_iff n v12).mpr (by dsimp [v12]))
    ((mem_evenPartX_iff n v28).mpr (by dsimp [v28]))
    (by dsimp [v12, v28]; decide) (by dsimp [v12, v28]; decide) hlt
  obtain ⟨_, _, _⟩ := evenVertexSet_props mid; rw [g35Graph_adj_iff_natAdj35Bool] at h1 h2
  have hno : ∀ m : Fin 15,
      !(natAdj35Bool 12 (2 * (m.val + 1)) && natAdj35Bool (2 * (m.val + 1)) 28) = true := by decide
  have hmid := hno ⟨mid.1 / 2 - 1, by omega⟩
  simp only [show 2 * (mid.1 / 2 - 1 + 1) = mid.1 by omega, Bool.not_eq_true'] at hmid
  dsimp [v12, v28, mkEvenV] at h1 h2; rw [h1, h2] at hmid; exact Bool.false_ne_true hmid.symm

private lemma edist_24_32_eq_four {n : ℕ} (hn : 16 ≤ n) : 4 ≤ (g35Graph n).ediam := by
  let v24 := mkEvenV n 24 (by decide) (by decide) (by omega)
  let v32 := mkEvenV n 32 (by decide) (by decide) (by omega)
  refine le_trans ?_ (edist_le_ediam (u := v24) (v := v32)); by_contra! hlt
  obtain ⟨mid, h1, h2⟩ := edist_lt_four_elim
    ((mem_evenPartX_iff n v24).mpr (by dsimp [v24]))
    ((mem_evenPartX_iff n v32).mpr (by dsimp [v32]))
    (by dsimp [v24, v32]; decide) (by dsimp [v24, v32]; decide) hlt
  by_cases hmid3 : mid ∈ g35V3 n
  · have hv32_init : v32 ∈ g35InitialPathSet n := by simp [v32, mkEvenV]
    by_cases hmid_init : mid ∈ g35InitialPathSet n
    · rw [g35Graph_adj_iff_natAdj35Bool] at h1 h2; dsimp [v24, v32, mkEvenV] at h1 h2
      rcases (mem_g35InitialPathSet_iff n mid).mp hmid_init with
        h | h | h | h | h | h | h | h | h | h <;> (rw [h] at h1 h2; revert h1 h2; decide)
    · exact g35InitialPathSet_isolated_in_v3 n hv32_init ⟨hmid3, hmid_init⟩ h2.symm
  · have hmid12 : mid ∈ g35V1 n ∪ g35V2 n :=
      (g35V12_union_g35V3 n ▸ Set.mem_univ mid).resolve_right hmid3
    exact isIndepSet_g35V1_union_g35V2 n
      (Or.inl ((mem_g35V1_iff n v24).mpr (by dsimp [v24]))) hmid12 h1.ne h1

/-- For every `n ≥ 14`, `g35Graph n` has extended diameter equal to `4`. -/
theorem ediam_g35Graph_eq_four {n : ℕ} (hn : 14 ≤ n) : (g35Graph n).ediam = 4 :=
  le_antisymm (ediam_g35Graph_le_four n)
    (if hn16 : 16 ≤ n then edist_24_32_eq_four hn16 else edist_four_witness_14_15 (by omega))

/-- For every `n ≥ 14`, `g35Graph n` has diameter equal to `4`. -/
theorem diam_g35Graph_eq_four {n : ℕ} (hn : 14 ≤ n) : (g35Graph n).diam = 4 := by
  rw [diam, ediam_g35Graph_eq_four hn]; rfl

end ConnectednessAndDiameter

end Papers.arxiv_2501_02529
