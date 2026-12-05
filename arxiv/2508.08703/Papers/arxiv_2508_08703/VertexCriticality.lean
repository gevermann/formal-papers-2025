module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ema Skottova, Raphael Steiner, "Critical
   edge sets in vertex-critical graphs", arXiv:2508.08703, https://arxiv.org/abs/2508.08703.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08703.Defs

import Mathlib.Data.ZMod.Basic

/-!
# `(k - 1)`-Colorability of Vertex-Deleted Circulant Graphs `G_{k, m, q} - v`

This module formalizes Appendix A (`colorability-lemma`, `main.tex`
lines 381–383 and 870–1060) for `arXiv:2508.08703` under standard Lean axioms.

We define Jensen's `periodLen k m`-periodic `(k - 1)`-coloring `jensenColor` of
`critCirculant k m q - 0` in `Fin (k - 1)`, prove that it is proper for all `k ≥ 5`, `m ≥ 1`,
`q ≥ 2` with `Even q` (`jensenColor_colorable_compl_zero`), and transfer proper `(k - 1)`-colorings
to every vertex-deleted subgraph `G_{k, m, q} - v` via the cyclic shift automorphisms
`critCirculantShiftIso` (`colorabilityLemma`).

## Main declarations

- `Papers.arxiv_2508_08703.jensenColor`, `Papers.arxiv_2508_08703.jensenColor_def`,
  `Papers.arxiv_2508_08703.jensenColor_val`, `Papers.arxiv_2508_08703.jensenColor_val_of_odd`
- `Papers.arxiv_2508_08703.jensenColor_valid`,
  `Papers.arxiv_2508_08703.jensenColoring`,
  `Papers.arxiv_2508_08703.jensenColor_colorable_compl_zero`
- `Papers.arxiv_2508_08703.colorabilityLemma`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_08703

open SimpleGraph

section JensenColoring

/-- Jensen's `periodLen k m`-periodic `(k - 1)`-coloring of `critCirculant k m q - 0`, mapping
vertex `x` (via `(x.val - 1) % periodLen k m`) into `Fin (k - 1)`. -/
def jensenColor (k m q : ℕ) (hk : 2 ≤ k) (x : ZMod (orderN k m q)) : Fin (k - 1) :=
  let r := (x.val - 1) % periodLen k m
  ⟨(2 * (r / (2 * m)) + r % 2) % (k - 1), Nat.mod_lt _ (by omega)⟩

/-- Definitional expansion of `jensenColor`. -/
lemma jensenColor_def (k m q : ℕ) (hk : 2 ≤ k) (x : ZMod (orderN k m q)) :
    jensenColor k m q hk x =
      ⟨(2 * (((x.val - 1) % periodLen k m) / (2 * m)) +
        ((x.val - 1) % periodLen k m) % 2) % (k - 1), Nat.mod_lt _ (by omega)⟩ :=
  rfl

/-- Value of `jensenColor` in `ℕ`. -/
@[simp]
theorem jensenColor_val (k m q : ℕ) (hk : 2 ≤ k) (x : ZMod (orderN k m q)) :
    (jensenColor k m q hk x).val =
      (2 * (((x.val - 1) % periodLen k m) / (2 * m)) +
        ((x.val - 1) % periodLen k m) % 2) % (k - 1) :=
  rfl

/-- When `k ≥ 5` is odd and `m ≥ 1`, `jensenColor` evaluates without outer reduction modulo
`k - 1`. -/
theorem jensenColor_val_of_odd {k m q : ℕ} (hk : 5 ≤ k) (hodd : Odd k) (hm : 1 ≤ m)
    (x : ZMod (orderN k m q)) :
    (jensenColor k m q (by omega) x).val =
      2 * (((x.val - 1) % periodLen k m) / (2 * m)) + ((x.val - 1) % periodLen k m) % 2 := by
  rw [jensenColor_val]
  have hper : 0 < periodLen k m := periodLen_pos (by omega) hm
  have hr : (x.val - 1) % periodLen k m < periodLen k m := Nat.mod_lt _ hper
  obtain ⟨t, ht⟩ := hodd
  have hn : periodLen k m = (2 * m) * t := by
    rw [periodLen_of_odd ⟨t, ht⟩, show k - 1 = 2 * t by omega]
    ring
  have hr' : (x.val - 1) % periodLen k m < (2 * m) * t := hn ▸ hr
  have hdiv : ((x.val - 1) % periodLen k m) / (2 * m) < t := Nat.div_lt_of_lt_mul hr'
  exact Nat.mod_eq_of_lt (by omega)

private lemma odd_not_mem_distSet2_of_int {k m q d : ℕ} (hk : 5 ≤ k) (hodd : Odd k)
    {c w : ℤ} (hd : (d : ℤ) = c * (periodLen k m : ℤ) + w)
    (hw_lo : -(2 * (m : ℤ) - 2) ≤ w) (hw_hi : w ≤ 2 * (m : ℤ) - 1) :
    d ∉ distSet2 k m q := by
  rw [mem_distSet2_iff]
  rintro ⟨q', _, hbounds⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h] at hbounds
  have hn : periodLen k m = (k - 1) * m := periodLen_of_odd hodd
  rcases le_or_gt c (q' : ℤ) with hle | hgt
  · have hmul : c * (periodLen k m : ℤ) ≤ (q' : ℤ) * (periodLen k m : ℤ) :=
      mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg _)
    have hlo : 2 * (m : ℤ) + (q' : ℤ) * (periodLen k m : ℤ) ≤ (d : ℤ) := by
      exact_mod_cast hbounds.1
    linarith only [hd, hmul, hw_hi, hlo]
  · have hq1 : (q' : ℤ) + 1 ≤ c := by omega
    have hmul : ((q' : ℤ) + 1) * (periodLen k m : ℤ) ≤ c * (periodLen k m : ℤ) :=
      mul_le_mul_of_nonneg_right hq1 (Int.natCast_nonneg _)
    have hn_z : (periodLen k m : ℤ) = ((k : ℤ) - 1) * m := by
      rw [hn]
      push_cast [show 1 ≤ k by omega]
      ring
    have hsplit : (periodLen k m : ℤ) = ((k : ℤ) - 3) * m + 2 * m := by
      rw [hn_z]; ring
    have hhi : (d : ℤ) ≤ ((k : ℤ) - 3) * m + 1 + (q' : ℤ) * (periodLen k m : ℤ) := by
      have h2 := hbounds.2
      zify [show 3 ≤ k by omega] at h2
      exact h2
    have hmul' : (q' : ℤ) * (periodLen k m : ℤ) + ((k : ℤ) - 3) * m + 2 * m ≤
        c * (periodLen k m : ℤ) := by
      linarith only [hmul, hsplit]
    linarith only [hd, hmul', hw_lo, hhi]

private lemma even_not_mem_distSet2_or_3_of_int {k m q d : ℕ} (hk : 6 ≤ k) (hev : Even k)
    (hm : 1 ≤ m) {c w : ℤ} (hd : (d : ℤ) = c * (periodLen k m : ℤ) + w)
    (hw : (0 ≤ w ∧ w ≤ 2 * (m : ℤ) - 1) ∨
      (((k : ℤ) - 4) * m + 3 ≤ w ∧ w ≤ ((k : ℤ) + 2) * m - 2) ∨
      ((2 * (k : ℤ) - 4) * m + 2 ≤ w ∧ w ≤ (periodLen k m : ℤ) - 1)) :
    d ∉ distSet2 k m q ∧ d ∉ distSet3 k m q := by
  have hn : periodLen k m = 2 * (k - 1) * m := periodLen_of_even hev
  have hn_z : (periodLen k m : ℤ) = 2 * ((k : ℤ) - 1) * m := by
    rw [hn]
    push_cast [show 1 ≤ k by omega]
    ring
  have hm_pos : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hk_ge : (6 : ℤ) ≤ k := by exact_mod_cast hk
  have hkm6 : (0 : ℤ) ≤ ((k : ℤ) - 6) * m := mul_nonneg (by linarith) (by linarith)
  have hkm4 : ((k : ℤ) - 4) * m = 2 * m + ((k : ℤ) - 6) * m := by ring
  have h2k4 : (2 * (k : ℤ) - 4) * m = ((k : ℤ) + 2) * m + ((k : ℤ) - 6) * m := by ring
  have hn_split : (periodLen k m : ℤ) = (2 * (k : ℤ) - 4) * m + 2 * m := by rw [hn_z]; ring
  have hw_bounds : 0 ≤ w ∧ w ≤ (periodLen k m : ℤ) - 1 := by
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith only [h2, hn_split, hkm4, h2k4, hkm6, hm_pos]⟩
    · exact ⟨by linarith only [h1, hkm4, hkm6, hm_pos],
        by linarith only [h2, hn_split, h2k4, hkm6, hm_pos]⟩
    · exact ⟨by linarith only [h1, hkm4, h2k4, hkm6, hm_pos], h2⟩
  constructor
  · rw [mem_distSet2_iff]
    rintro ⟨q', _, hbounds⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hev)] at hbounds
    have hlo : 2 * (m : ℤ) + (q' : ℤ) * (periodLen k m : ℤ) ≤ (d : ℤ) := by
      exact_mod_cast hbounds.1
    have hhi : (d : ℤ) ≤ ((k : ℤ) - 4) * m + 2 + (q' : ℤ) * (periodLen k m : ℤ) := by
      have h2 := hbounds.2
      zify [show 4 ≤ k by omega] at h2
      exact h2
    rcases lt_trichotomy c (q' : ℤ) with hlt | rfl | hgt
    · have hle : c ≤ (q' : ℤ) - 1 := by omega
      have hmul : c * (periodLen k m : ℤ) ≤ ((q' : ℤ) - 1) * (periodLen k m : ℤ) :=
        mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg _)
      linarith only [hd, hmul, hw_bounds.2, hlo, hm_pos]
    · rcases hw with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · linarith only [hd, h2, hlo]
      · linarith only [hd, h1, hhi]
      · linarith only [hd, h1, hhi, hkm4, h2k4, hkm6, hm_pos]
    · have hge : (q' : ℤ) + 1 ≤ c := by omega
      have hmul : ((q' : ℤ) + 1) * (periodLen k m : ℤ) ≤ c * (periodLen k m : ℤ) :=
        mul_le_mul_of_nonneg_right hge (Int.natCast_nonneg _)
      linarith only [hd, hmul, hw_bounds.1, hhi, hn_split, h2k4, hkm4, hkm6, hm_pos]
  · rw [mem_distSet3_iff]
    rintro ⟨_, q', _, hbounds⟩
    have hlo : ((k : ℤ) + 2) * m - 1 + (q' : ℤ) * (periodLen k m : ℤ) ≤ (d : ℤ) := by
      have h1 := hbounds.1
      have hkm : 1 ≤ (k + 2) * m := by nlinarith only [hk, hm]
      zify [hkm] at h1
      exact h1
    have hhi : (d : ℤ) ≤ (2 * (k : ℤ) - 4) * m + 1 + (q' : ℤ) * (periodLen k m : ℤ) := by
      have h2 := hbounds.2
      have hkm : 4 ≤ 2 * k := by omega
      zify [hkm] at h2
      exact h2
    rcases lt_trichotomy c (q' : ℤ) with hlt | rfl | hgt
    · have hle : c ≤ (q' : ℤ) - 1 := by omega
      have hmul : c * (periodLen k m : ℤ) ≤ ((q' : ℤ) - 1) * (periodLen k m : ℤ) :=
        mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg _)
      linarith only [hd, hmul, hw_bounds.2, hlo, hkm4, hkm6, hm_pos]
    · rcases hw with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith only [hd, h2, hlo, hkm4, hkm6, hm_pos]
      · linarith only [hd, h2, hlo]
      · linarith only [hd, h1, hhi]
    · have hge : (q' : ℤ) + 1 ≤ c := by omega
      have hmul : ((q' : ℤ) + 1) * (periodLen k m : ℤ) ≤ c * (periodLen k m : ℤ) :=
        mul_le_mul_of_nonneg_right hge (Int.natCast_nonneg _)
      linarith only [hd, hmul, hw_bounds.1, hhi, hn_split, hm_pos]

private lemma even_delta_bound {k m px py ux uy : ℕ} (hev : Even k) (hm : 1 ≤ m)
    (hux : ux < 2 * m) (huy : uy < 2 * m)
    (hdelta : (2 * (py : ℤ) + (uy % 2 : ℤ)) - (2 * (px : ℤ) + (ux % 2 : ℤ)) = (k : ℤ) - 1) :
    ((k : ℤ) - 4) * m + 3 ≤
        (2 * (m : ℤ) * py + uy) - (2 * (m : ℤ) * px + ux) ∧
      (2 * (m : ℤ) * py + uy) - (2 * (m : ℤ) * px + ux) ≤ ((k : ℤ) + 2) * m - 3 := by
  obtain ⟨t, ht⟩ := hev
  have hk_z : (k : ℤ) = 2 * t := by exact_mod_cast (by omega : k = 2 * t)
  have hm_pos : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hux2 : ux % 2 < 2 := Nat.mod_lt _ (by decide)
  have huy2 : uy % 2 < 2 := Nat.mod_lt _ (by decide)
  have hk2_split : ((k : ℤ) - 2) * m = ((k : ℤ) - 4) * m + 2 * m := by ring
  have hk0_split : (k : ℤ) * m = ((k : ℤ) - 2) * m + 2 * m := by ring
  have hkp2_split : ((k : ℤ) + 2) * m = (k : ℤ) * m + 2 * m := by ring
  rcases (by omega : (uy % 2 = 1 ∧ ux % 2 = 0 ∧ (py : ℤ) - px = (t : ℤ) - 1) ∨
      (uy % 2 = 0 ∧ ux % 2 = 1 ∧ (py : ℤ) - px = (t : ℤ))) with
    ⟨huy1, hux0, hpy⟩ | ⟨huy0, hux1, hpy⟩
  · have huy_b : (1 : ℤ) ≤ uy ∧ (uy : ℤ) ≤ 2 * m - 1 := by omega
    have hux_b : (0 : ℤ) ≤ ux ∧ (ux : ℤ) ≤ 2 * m - 2 := by omega
    have hdiff : (2 * (m : ℤ) * py + uy) - (2 * (m : ℤ) * px + ux) =
        ((k : ℤ) - 2) * m + ((uy : ℤ) - ux) := by
      have hmul : 2 * (m : ℤ) * ((py : ℤ) - px) = ((k : ℤ) - 2) * m := by
        rw [hpy, hk_z]; ring
      linarith only [hmul]
    rw [hdiff]
    constructor
    · linarith only [huy_b.1, hux_b.2, hk2_split]
    · linarith only [huy_b.2, hux_b.1, hk0_split, hkp2_split, hm_pos]
  · have huy_b : (0 : ℤ) ≤ uy ∧ (uy : ℤ) ≤ 2 * m - 2 := by omega
    have hux_b : (1 : ℤ) ≤ ux ∧ (ux : ℤ) ≤ 2 * m - 1 := by omega
    have hdiff : (2 * (m : ℤ) * py + uy) - (2 * (m : ℤ) * px + ux) =
        (k : ℤ) * m + ((uy : ℤ) - ux) := by
      have hmul : 2 * (m : ℤ) * ((py : ℤ) - px) = (k : ℤ) * m := by
        rw [hpy, hk_z]; ring
      linarith only [hmul]
    rw [hdiff]
    constructor
    · linarith only [huy_b.1, hux_b.2, hk2_split, hk0_split, hm_pos]
    · linarith only [huy_b.2, hux_b.1, hkp2_split]

private lemma jensenColor_valid_lt {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq2 : 2 ≤ q)
    (hq : Even q) {x y : ZMod (orderN k m q)} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x.val < y.val)
    (hadj : (critCirculant k m q).Adj x y) :
    jensenColor k m q (by omega) x ≠ jensenColor k m q (by omega) y := by
  intro hcol
  have hdmem : ZMod.cyclicDist x y ∈ distSet k m q :=
    (critCirculant_adj_iff (by omega) hm hq2 hq x y).mp hadj
  have hxpos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h)
  have hxlt : x.val < orderN k m q := ZMod.val_lt x
  have hylt : y.val < orderN k m q := ZMod.val_lt y
  set n := periodLen k m
  have hn_pos : 0 < n := periodLen_pos (by omega) hm
  have hN : orderN k m q = q * n + 1 := orderN_def k m q
  set ax := (x.val - 1) / n
  set rx := (x.val - 1) % n
  set ay := (y.val - 1) / n
  set ry := (y.val - 1) % n
  have hrx_lt : rx < n := Nat.mod_lt _ hn_pos
  have hry_lt : ry < n := Nat.mod_lt _ hn_pos
  have hax_lt : ax < q := Nat.div_lt_of_lt_mul (show x.val - 1 < n * q by rw [Nat.mul_comm]; omega)
  have hay_lt : ay < q := Nat.div_lt_of_lt_mul (show y.val - 1 < n * q by rw [Nat.mul_comm]; omega)
  have hx_eq : x.val = ax * n + rx + 1 := by
    have hdiv_x : ax * n + rx = x.val - 1 := Nat.div_add_mod' (x.val - 1) n
    omega
  have hy_eq : y.val = ay * n + ry + 1 := by
    have hdiv_y : ay * n + ry = y.val - 1 := Nat.div_add_mod' (y.val - 1) n
    omega
  have hax_le : ax ≤ ay := Nat.div_le_div_right (by omega)
  have hm2_pos : 0 < 2 * m := by omega
  set px := rx / (2 * m)
  set ux := rx % (2 * m)
  set py := ry / (2 * m)
  set uy := ry % (2 * m)
  have hux_lt : ux < 2 * m := Nat.mod_lt _ hm2_pos
  have huy_lt : uy < 2 * m := Nat.mod_lt _ hm2_pos
  have hrx_eq : rx = 2 * m * px + ux := (Nat.div_add_mod rx (2 * m)).symm
  have hry_eq : ry = 2 * m * py + uy := (Nat.div_add_mod ry (2 * m)).symm
  have hrx_mod2 : rx % 2 = ux % 2 := by
    have : rx = 2 * (m * px) + ux := by rw [hrx_eq]; ring
    omega
  have hry_mod2 : ry % 2 = uy % 2 := by
    have : ry = 2 * (m * py) + uy := by rw [hry_eq]; ring
    omega
  set d := ZMod.cyclicDist x y
  have hd_cases : d = y.val - x.val ∨ d = orderN k m q - (y.val - x.val) := by
    have hcd : ZMod.cyclicDist x y =
        min (y.val - x.val) (orderN k m q - (y.val - x.val)) := by
      have hsub : y = x + ((y.val - x.val : ℕ) : ZMod (orderN k m q)) := by
        rw [Nat.cast_sub hxy.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      conv_lhs => rw [ZMod.cyclicDist_comm, hsub]
      exact ZMod.cyclicDist_add_natCast_right x (by omega)
    change ZMod.cyclicDist x y = _ ∨ ZMod.cyclicDist x y = _
    rw [hcd]
    exact min_choice (y.val - x.val) (orderN k m q - (y.val - x.val))
  have hm_pos : (1 : ℤ) ≤ m := by exact_mod_cast hm
  rcases Nat.even_or_odd k with hev | hodd
  · have hk6 : 6 ≤ k := by
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact absurd hev (by decide)
      · exact hlt
    have hk_ge : (6 : ℤ) ≤ k := by exact_mod_cast hk6
    have hn_even : n = (2 * m) * (k - 1) := by
      rw [show n = periodLen k m from rfl, periodLen_of_even hev]
      ring
    have hpx_lt : px < k - 1 := Nat.div_lt_of_lt_mul (hn_even ▸ hrx_lt)
    have hpy_lt : py < k - 1 := Nat.div_lt_of_lt_mul (hn_even ▸ hry_lt)
    have hmod_eq : (2 * px + ux % 2) % (k - 1) = (2 * py + uy % 2) % (k - 1) := by
      have hval := congrArg Fin.val hcol
      rw [jensenColor_val, jensenColor_val] at hval
      change (2 * px + rx % 2) % (k - 1) = (2 * py + ry % 2) % (k - 1) at hval
      rwa [hrx_mod2, hry_mod2] at hval
    have hA_lt : 2 * px + ux % 2 < 2 * (k - 1) := by omega
    have hB_lt : 2 * py + uy % 2 < 2 * (k - 1) := by omega
    have hqA_lt : (2 * px + ux % 2) / (k - 1) < 2 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < k - 1)).mpr hA_lt
    have hqB_lt : (2 * py + uy % 2) / (k - 1) < 2 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < k - 1)).mpr hB_lt
    have hqA : (2 * px + ux % 2) / (k - 1) = 0 ∨ (2 * px + ux % 2) / (k - 1) = 1 :=
      (Nat.lt_succ_iff_lt_or_eq.mp hqA_lt).imp Nat.lt_one_iff.mp id
    have hqB : (2 * py + uy % 2) / (k - 1) = 0 ∨ (2 * py + uy % 2) / (k - 1) = 1 :=
      (Nat.lt_succ_iff_lt_or_eq.mp hqB_lt).imp Nat.lt_one_iff.mp id
    have hn_z : (n : ℤ) = 2 * ((k : ℤ) - 1) * m := by
      rw [hn_even]
      push_cast [show 1 ≤ k by omega]
      ring
    have hkm6 : (0 : ℤ) ≤ ((k : ℤ) - 6) * m := mul_nonneg (by linarith) (by linarith)
    have hkm4 : ((k : ℤ) - 4) * m = 2 * m + ((k : ℤ) - 6) * m := by ring
    have h2k4 : (2 * (k : ℤ) - 4) * m = ((k : ℤ) + 2) * m + ((k : ℤ) - 6) * m := by ring
    have hn_split1 : (n : ℤ) = (2 * (k : ℤ) - 4) * m + 2 * m := by rw [hn_z]; ring
    have hn_split2 : (n : ℤ) = ((k : ℤ) - 4) * m + ((k : ℤ) + 2) * m := by rw [hn_z]; ring
    have hdelta : (2 * (py : ℤ) + (uy % 2 : ℤ)) - (2 * (px : ℤ) + (ux % 2 : ℤ)) = 0 ∨
        (2 * (py : ℤ) + (uy % 2 : ℤ)) - (2 * (px : ℤ) + (ux % 2 : ℤ)) = (k : ℤ) - 1 ∨
        (2 * (py : ℤ) + (uy % 2 : ℤ)) - (2 * (px : ℤ) + (ux % 2 : ℤ)) = -((k : ℤ) - 1) := by
      have hdivA := Nat.div_add_mod (2 * px + ux % 2) (k - 1)
      have hdivB := Nat.div_add_mod (2 * py + uy % 2) (k - 1)
      rcases hqA with hA0 | hA1 <;> rcases hqB with hB0 | hB1
      · left; simp only [hA0, mul_zero, zero_add] at hdivA
        simp only [hB0, mul_zero, zero_add] at hdivB; omega
      · right; left; simp only [hA0, mul_zero, zero_add] at hdivA
        simp only [hB1, mul_one] at hdivB; omega
      · right; right; simp only [hA1, mul_one] at hdivA
        simp only [hB0, mul_zero, zero_add] at hdivB; omega
      · left; simp only [hA1, mul_one] at hdivA
        simp only [hB1, mul_one] at hdivB; omega
    have hrx_z : (rx : ℤ) = 2 * m * px + ux := by exact_mod_cast hrx_eq
    have hry_z : (ry : ℤ) = 2 * m * py + uy := by exact_mod_cast hry_eq
    have hcases : ((((ry : ℤ) - rx) % 2 = 0 ∧ -(2 * (m : ℤ) - 2) ≤ (ry : ℤ) - rx ∧
          (ry : ℤ) - rx ≤ 2 * (m : ℤ) - 2)) ∨
        (((k : ℤ) - 4) * m + 3 ≤ (ry : ℤ) - rx ∧ (ry : ℤ) - rx ≤ ((k : ℤ) + 2) * m - 3) ∨
        (((k : ℤ) - 4) * m + 3 ≤ (rx : ℤ) - ry ∧ (rx : ℤ) - ry ≤ ((k : ℤ) + 2) * m - 3) := by
      rcases hdelta with hd0 | hd1 | hdneg
      · left
        have hpxy : px = py := by omega
        have hmod : ux % 2 = uy % 2 := by omega
        have hdiff : (ry : ℤ) - rx = (uy : ℤ) - ux := by
          rw [hrx_z, hry_z, hpxy]
          ring
        rw [hdiff]
        omega
      · right; left
        rw [hrx_z, hry_z]
        exact even_delta_bound hev hm hux_lt huy_lt hd1
      · right; right
        have hd1 : (2 * (px : ℤ) + (ux % 2 : ℤ)) - (2 * (py : ℤ) + (uy % 2 : ℤ)) = (k : ℤ) - 1 := by
          linarith only [hdneg]
        rw [hrx_z, hry_z]
        exact even_delta_bound hev hm huy_lt hux_lt hd1
    rcases hd_cases with hd_fwd | hd_bwd
    · have hd_z : (d : ℤ) = ((ay : ℤ) - ax) * n + ((ry : ℤ) - rx) := by
        have h1 : (d : ℤ) = (y.val : ℤ) - x.val := by
          rw [hd_fwd]
          zify [hxy.le]
        have hx_z : (x.val : ℤ) = (ax : ℤ) * n + rx + 1 := by exact_mod_cast hx_eq
        have hy_z : (y.val : ℤ) = (ay : ℤ) * n + ry + 1 := by exact_mod_cast hy_eq
        rw [h1, hx_z, hy_z]
        ring
      have ha_nonneg : (0 : ℤ) ≤ ((ay : ℤ) - ax) * n :=
        mul_nonneg (by omega) (Int.natCast_nonneg _)
      rcases hcases with ⟨heven_diff, hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · have hd1 : d ∉ distSet1 m := by
          rw [mem_distSet1_iff]
          rintro ⟨hd_odd, _⟩
          have htwo_n : (n : ℤ) = 2 * (((k : ℤ) - 1) * m) := by rw [hn_z]; ring
          have hhalf_r : (ry : ℤ) - rx = 2 * (((ry : ℤ) - rx) / 2) := by omega
          have htwo_d : (d : ℤ) =
              2 * (((ay : ℤ) - ax) * (((k : ℤ) - 1) * m) + ((ry : ℤ) - rx) / 2) := by
            have hmul_eq : ((ay : ℤ) - ax) * n = 2 * (((ay : ℤ) - ax) * (((k : ℤ) - 1) * m)) := by
              rw [htwo_n]; ring
            linarith only [hd_z, hmul_eq, hhalf_r]
          obtain ⟨t, ht⟩ := hd_odd
          have : (d : ℤ) = 2 * t + 1 := by exact_mod_cast ht
          omega
        have hd23 : d ∉ distSet2 k m q ∧ d ∉ distSet3 k m q := by
          rcases le_or_gt 0 ((ry : ℤ) - rx) with hnn | hneg
          · refine even_not_mem_distSet2_or_3_of_int hk6 hev hm hd_z ?_
            exact Or.inl ⟨hnn, by linarith only [hhi]⟩
          · have hd_z' : (d : ℤ) = ((ay : ℤ) - ax - 1) * n + ((n : ℤ) + ((ry : ℤ) - rx)) := by
              linarith only [hd_z]
            refine even_not_mem_distSet2_or_3_of_int hk6 hev hm hd_z' ?_
            exact Or.inr (Or.inr ⟨by linarith only [hlo, hn_split1], by linarith only [hneg]⟩)
        rcases mem_distSet_iff.mp hdmem with h1 | h2 | h3
        · exact hd1 h1
        · exact hd23.1 h2
        · exact hd23.2 h3
      · have hd_gt : 2 * m ≤ d := by
          have : 2 * (m : ℤ) ≤ (d : ℤ) := by linarith only [hd_z, ha_nonneg, hlo, hkm4, hkm6]
          exact_mod_cast this
        have hd1 : d ∉ distSet1 m := by
          rw [mem_distSet1_iff]
          rintro ⟨_, hlt⟩
          omega
        have hhi' : (ry : ℤ) - rx ≤ ((k : ℤ) + 2) * m - 2 := by linarith only [hhi]
        have hd23 : d ∉ distSet2 k m q ∧ d ∉ distSet3 k m q :=
          even_not_mem_distSet2_or_3_of_int hk6 hev hm hd_z (Or.inr (Or.inl ⟨hlo, hhi'⟩))
        rcases mem_distSet_iff.mp hdmem with h1 | h2 | h3
        · exact hd1 h1
        · exact hd23.1 h2
        · exact hd23.2 h3
      · have hay_gt : ax < ay := by
          by_contra hle
          have hax_eq : ax = ay := le_antisymm hax_le (le_of_not_gt hle)
          have hdiff_neg : (ry : ℤ) - rx < 0 := by linarith only [hlo, hkm4, hkm6, hm_pos]
          have : (d : ℤ) < 0 := by
            rw [hd_z, hax_eq]
            linarith only [hdiff_neg]
          omega
        have ha1_nonneg : (0 : ℤ) ≤ ((ay : ℤ) - ax - 1) * n :=
          mul_nonneg (by omega) (Int.natCast_nonneg _)
        have hd_z' : (d : ℤ) = ((ay : ℤ) - ax - 1) * n + ((n : ℤ) - ((rx : ℤ) - ry)) := by
          linarith only [hd_z]
        have hsub_lo : ((k : ℤ) - 4) * m + 3 ≤ (n : ℤ) - ((rx : ℤ) - ry) := by
          linarith only [hhi, hn_split2]
        have hsub_hi : (n : ℤ) - ((rx : ℤ) - ry) ≤ ((k : ℤ) + 2) * m - 2 := by
          linarith only [hlo, hn_split2]
        have hd_gt : 2 * m ≤ d := by
          have : 2 * (m : ℤ) ≤ (d : ℤ) := by
            linarith only [hd_z', ha1_nonneg, hsub_lo, hkm4, hkm6]
          exact_mod_cast this
        have hd1 : d ∉ distSet1 m := by
          rw [mem_distSet1_iff]
          rintro ⟨_, hlt⟩
          omega
        have hd23 : d ∉ distSet2 k m q ∧ d ∉ distSet3 k m q :=
          even_not_mem_distSet2_or_3_of_int hk6 hev hm hd_z'
            (Or.inr (Or.inl ⟨hsub_lo, hsub_hi⟩))
        rcases mem_distSet_iff.mp hdmem with h1 | h2 | h3
        · exact hd1 h1
        · exact hd23.1 h2
        · exact hd23.2 h3
    · have hd_z : (d : ℤ) = ((q : ℤ) - ay + ax) * n + (1 - ((ry : ℤ) - rx)) := by
        have h1 : (d : ℤ) = (orderN k m q : ℤ) - ((y.val : ℤ) - x.val) := by
          rw [hd_bwd]
          zify [show y.val - x.val ≤ orderN k m q by omega, hxy.le]
        have hN_z : (orderN k m q : ℤ) = (q : ℤ) * n + 1 := by exact_mod_cast hN
        have hx_z : (x.val : ℤ) = (ax : ℤ) * n + rx + 1 := by exact_mod_cast hx_eq
        have hy_z : (y.val : ℤ) = (ay : ℤ) * n + ry + 1 := by exact_mod_cast hy_eq
        rw [h1, hN_z, hx_z, hy_z]
        ring
      have hq_sub : ay + 1 ≤ q + ax := Nat.le_add_right_of_le hay_lt
      have hc1_nonneg : (0 : ℤ) ≤ ((q : ℤ) - ay + ax - 1) * n := by
        have h1 : (0 : ℤ) ≤ (q : ℤ) - ay + ax - 1 := by
          have : (ay : ℤ) + 1 ≤ q + ax := by exact_mod_cast hq_sub
          linarith only [this]
        exact mul_nonneg h1 (Int.natCast_nonneg _)
      have hmax_diff : (ry : ℤ) - rx ≤ ((k : ℤ) + 2) * m - 3 := by
        rcases hcases with ⟨_, _, hhi⟩ | ⟨_, hhi⟩ | ⟨hlo, _⟩
        · linarith only [hhi, hkm4, hkm6, hn_split2, hm_pos]
        · exact hhi
        · linarith only [hlo, hkm4, hkm6, hm_pos]
      have hd_gt : 2 * m ≤ d := by
        have h1 : (n : ℤ) + 1 - ((ry : ℤ) - rx) ≥ ((k : ℤ) - 4) * m + 4 := by
          linarith only [hmax_diff, hn_split2]
        have h2 : (d : ℤ) = ((q : ℤ) - ay + ax - 1) * n + ((n : ℤ) + 1 - ((ry : ℤ) - rx)) := by
          linarith only [hd_z]
        have : 2 * (m : ℤ) ≤ (d : ℤ) := by
          linarith only [h1, h2, hc1_nonneg, hkm4, hkm6]
        exact_mod_cast this
      have hd1 : d ∉ distSet1 m := by
        rw [mem_distSet1_iff]
        rintro ⟨_, hlt⟩
        omega
      have hd23 : d ∉ distSet2 k m q ∧ d ∉ distSet3 k m q := by
        rcases hcases with ⟨_, hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · rcases le_or_gt 0 (1 - ((ry : ℤ) - rx)) with hnn | hneg
          · refine even_not_mem_distSet2_or_3_of_int hk6 hev hm hd_z ?_
            exact Or.inl ⟨hnn, by linarith only [hlo]⟩
          · have hd_z' : (d : ℤ) = ((q : ℤ) - ay + ax - 1) * n +
                ((n : ℤ) + 1 - ((ry : ℤ) - rx)) := by linarith only [hd_z]
            refine even_not_mem_distSet2_or_3_of_int hk6 hev hm hd_z' ?_
            exact Or.inr (Or.inr ⟨by linarith only [hhi, hn_split1], by linarith only [hneg]⟩)
        · have hd_z' : (d : ℤ) = ((q : ℤ) - ay + ax - 1) * n +
              ((n : ℤ) + 1 - ((ry : ℤ) - rx)) := by linarith only [hd_z]
          refine even_not_mem_distSet2_or_3_of_int hk6 hev hm hd_z' ?_
          exact Or.inr (Or.inl ⟨by linarith only [hhi, hn_split2],
            by linarith only [hlo, hn_split2]⟩)
        · refine even_not_mem_distSet2_or_3_of_int hk6 hev hm hd_z ?_
          exact Or.inr (Or.inl ⟨by linarith only [hlo], by linarith only [hhi]⟩)
      rcases mem_distSet_iff.mp hdmem with h1 | h2 | h3
      · exact hd1 h1
      · exact hd23.1 h2
      · exact hd23.2 h3
  · have hcol_val : 2 * px + rx % 2 = 2 * py + ry % 2 := by
      have hval := congrArg Fin.val hcol
      rwa [jensenColor_val_of_odd hk hodd hm, jensenColor_val_of_odd hk hodd hm] at hval
    have hpxy : px = py := by omega
    have hmod2 : ux % 2 = uy % 2 := by omega
    have hrx_z : (rx : ℤ) = 2 * m * px + ux := by exact_mod_cast hrx_eq
    have hry_z : (ry : ℤ) = 2 * m * py + uy := by exact_mod_cast hry_eq
    have hdiff_eq : (ry : ℤ) - rx = (uy : ℤ) - ux := by
      rw [hrx_z, hry_z, hpxy]
      ring
    have hdiff_lo : -(2 * (m : ℤ) - 2) ≤ (ry : ℤ) - rx := by rw [hdiff_eq]; omega
    have hdiff_hi : (ry : ℤ) - rx ≤ 2 * (m : ℤ) - 2 := by rw [hdiff_eq]; omega
    rcases hd_cases with hd_fwd | hd_bwd
    · have hd_z : (d : ℤ) = ((ay : ℤ) - ax) * n + ((ry : ℤ) - rx) := by
        have h1 : (d : ℤ) = (y.val : ℤ) - x.val := by
          rw [hd_fwd]
          zify [hxy.le]
        have hx_z : (x.val : ℤ) = (ax : ℤ) * n + rx + 1 := by exact_mod_cast hx_eq
        have hy_z : (y.val : ℤ) = (ay : ℤ) * n + ry + 1 := by exact_mod_cast hy_eq
        rw [h1, hx_z, hy_z]
        ring
      have hd1 : d ∉ distSet1 m := by
        rw [mem_distSet1_iff]
        rintro ⟨hd_odd, _⟩
        obtain ⟨hn_half, hnh⟩ := even_periodLen (by omega : 1 ≤ k) (m := m)
        have htwo_n : (n : ℤ) = 2 * (hn_half : ℤ) := by
          change (periodLen k m : ℤ) = _
          rw [hnh]
          push_cast
          ring
        have hhalf_r : (ry : ℤ) - rx = 2 * (((ry : ℤ) - rx) / 2) := by
          rw [hdiff_eq]; omega
        have htwo_d : (d : ℤ) =
            2 * (((ay : ℤ) - ax) * hn_half + ((ry : ℤ) - rx) / 2) := by
          have hmul_eq : ((ay : ℤ) - ax) * n = 2 * (((ay : ℤ) - ax) * hn_half) := by
            rw [htwo_n]; ring
          linarith only [hd_z, hmul_eq, hhalf_r]
        obtain ⟨t, ht⟩ := hd_odd
        have : (d : ℤ) = 2 * t + 1 := by exact_mod_cast ht
        omega
      have hd2 : d ∉ distSet2 k m q :=
        odd_not_mem_distSet2_of_int hk hodd hd_z hdiff_lo (by linarith only [hdiff_hi])
      have hd3 : d ∉ distSet3 k m q := by
        rw [mem_distSet3_iff]
        rintro ⟨hev, _⟩
        exact Nat.not_odd_iff_even.mpr hev hodd
      rcases mem_distSet_iff.mp hdmem with h1 | h2 | h3
      · exact hd1 h1
      · exact hd2 h2
      · exact hd3 h3
    · have hd_z : (d : ℤ) = ((q : ℤ) - ay + ax) * n + (1 - ((ry : ℤ) - rx)) := by
        have h1 : (d : ℤ) = (orderN k m q : ℤ) - ((y.val : ℤ) - x.val) := by
          rw [hd_bwd]
          zify [show y.val - x.val ≤ orderN k m q by omega, hxy.le]
        have hN_z : (orderN k m q : ℤ) = (q : ℤ) * n + 1 := by exact_mod_cast hN
        have hx_z : (x.val : ℤ) = (ax : ℤ) * n + rx + 1 := by exact_mod_cast hx_eq
        have hy_z : (y.val : ℤ) = (ay : ℤ) * n + ry + 1 := by exact_mod_cast hy_eq
        rw [h1, hN_z, hx_z, hy_z]
        ring
      have hq_sub : ay + 1 ≤ q + ax := Nat.le_add_right_of_le hay_lt
      have hc_pos : (1 : ℤ) ≤ (q : ℤ) - ay + ax := by
        have : (ay : ℤ) + 1 ≤ q + ax := by exact_mod_cast hq_sub
        linarith only [this]
      have hn_odd : periodLen k m = (k - 1) * m := periodLen_of_odd hodd
      have hn_z : (n : ℤ) = ((k : ℤ) - 1) * m := by
        change (periodLen k m : ℤ) = _
        rw [hn_odd]
        push_cast [show 1 ≤ k by omega]
        ring
      have hk_ge : (5 : ℤ) ≤ k := by exact_mod_cast hk
      have hkm5 : (0 : ℤ) ≤ ((k : ℤ) - 5) * m := mul_nonneg (by linarith) (by linarith)
      have hn_ge : 4 * (m : ℤ) ≤ n := by
        have hsplit : ((k : ℤ) - 1) * m = 4 * m + ((k : ℤ) - 5) * m := by ring
        linarith only [hn_z, hsplit, hkm5]
      have hmul : (n : ℤ) ≤ ((q : ℤ) - ay + ax) * n :=
        le_mul_of_one_le_left (Int.natCast_nonneg _) hc_pos
      have hd_gt : 2 * m ≤ d := by
        have : 2 * (m : ℤ) ≤ d := by linarith only [hd_z, hmul, hn_ge, hdiff_hi]
        exact_mod_cast this
      have hd1 : d ∉ distSet1 m := by
        rw [mem_distSet1_iff]
        rintro ⟨_, hlt⟩
        omega
      have hd2 : d ∉ distSet2 k m q :=
        odd_not_mem_distSet2_of_int hk hodd hd_z
          (by linarith only [hdiff_hi]) (by linarith only [hdiff_lo])
      have hd3 : d ∉ distSet3 k m q := by
        rw [mem_distSet3_iff]
        rintro ⟨hev, _⟩
        exact Nat.not_odd_iff_even.mpr hev hodd
      rcases mem_distSet_iff.mp hdmem with h1 | h2 | h3
      · exact hd1 h1
      · exact hd2 h2
      · exact hd3 h3

/-- Properness of `jensenColor` on `G_{k, m, q} - 0` for `k ≥ 5`, `m ≥ 1`, `q ≥ 2`, `Even q`. -/
theorem jensenColor_valid {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq2 : 2 ≤ q) (hq : Even q)
    {x y : ZMod (orderN k m q)} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hadj : (critCirculant k m q).Adj x y) :
    jensenColor k m q (by omega) x ≠ jensenColor k m q (by omega) y := by
  have hne : x.val ≠ y.val := fun h ↦
    (critCirculant k m q).ne_of_adj hadj (ZMod.val_injective (orderN k m q) h)
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact jensenColor_valid_lt hk hm hq2 hq hx0 hy0 hxy hadj
  · exact (jensenColor_valid_lt hk hm hq2 hq hy0 hx0 hyx hadj.symm).symm

/-- Jensen's explicit proper `(k - 1)`-coloring of `G_{k, m, q} - 0`. -/
def jensenColoring {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq2 : 2 ≤ q) (hq : Even q) :
    ((critCirculant k m q).induce ({(0 : ZMod (orderN k m q))}ᶜ : Set _)).Coloring (Fin (k - 1)) :=
  SimpleGraph.Coloring.mk (fun x ↦ jensenColor k m q (by omega) x.1) fun {x y} hadj ↦
    jensenColor_valid hk hm hq2 hq x.2 y.2 hadj

/-- `G_{k, m, q} - 0` is `(k - 1)`-colorable for `k ≥ 5`, `m ≥ 1`, `q ≥ 2`, `Even q`. -/
theorem jensenColor_colorable_compl_zero {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq2 : 2 ≤ q)
    (hq : Even q) :
    ((critCirculant k m q).induce ({(0 : ZMod (orderN k m q))}ᶜ : Set _)).Colorable (k - 1) :=
  ⟨jensenColoring hk hm hq2 hq⟩

/-- Every single-vertex deletion `G_{k, m, q} - v` is `(k - 1)`-colorable for `k ≥ 5`, `m ≥ 1`,
`q ≥ 2`, `Even q`. -/
theorem colorabilityLemma {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq2 : 2 ≤ q) (hq : Even q)
    (v : ZMod (orderN k m q)) :
    ((critCirculant k m q).induce ({v}ᶜ : Set (ZMod (orderN k m q)))).Colorable (k - 1) := by
  obtain ⟨C⟩ := jensenColor_colorable_compl_zero hk hm hq2 hq
  let φ := critCirculantShiftIso k m q (-v)
  have hne : ∀ u ∈ ({v}ᶜ : Set (ZMod (orderN k m q))), φ u ∈ ({(0 : ZMod _)}ᶜ : Set _) := by
    intro u hu h0
    apply hu
    simp only [φ, critCirculantShiftIso_apply] at h0
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
  refine ⟨SimpleGraph.Coloring.mk (fun u ↦ C ⟨φ u.1, hne u.1 u.2⟩) ?_⟩
  intro u w huw
  exact C.valid ((φ.map_rel_iff).mpr huw)

end JensenColoring

end Papers.arxiv_2508_08703
