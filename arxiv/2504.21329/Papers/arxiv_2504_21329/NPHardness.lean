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

public import Papers.arxiv_2504_21329.NPHardnessChains
public import Papers.arxiv_2504_21329.NPHardnessPolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Backward Direction and NP-Hardness of Generic Reeb Graph Crossing Number (Section 4.2)

Proves the backward direction (`rgcn_implies_ola`, Lemma `lem:H-implies-G`, `main.tex:686-688`),
the complete correctness equivalence `olaToRGCN_mem_iff`, the polynomial-time many-one reduction
`polyTimeReducible_OLA_RGCN`, and **`rgcn_npHard : Cslib.Complexity.NPHard encRGCN RGCN`**
(`thm:NP-hardness`, `main.tex:548-552`) unconditionally under standard Lean axioms.

## Main results

* `rgcn_implies_ola`: Lemma `lem:H-implies-G` (`main.tex:686-688`).
* `olaToRGCN_mem_iff`, `polyTimeReducible_OLA_RGCN`: polynomial-time reduction `OLA ≤_p RGCN`.
* `rgcn_npHard`: Theorem `thm:NP-hardness` (`main.tex:548-552`) — `RGCN` is `NP`-hard.
-/

open Cslib.Complexity Set

namespace Papers.arxiv_2504_21329

public section

/-! ### Backward Direction (`lem:H-implies-G`, `main.tex:686-688`) -/

/-- Pure-column count strictly between `X lo (W + hi)` and `X hi (W + lo)` equals
`2 * W * (f hi - f lo)` regardless of whether bundles `lo` and `hi` are forward or reversed! -/
private theorem card_pure_cols_between_general {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n ≃ Fin n) (X : Fin n → Fin (rgcnC n) → ℝ)
    (hmono_or_anti : ∀ u : Fin n, StrictMono (X u) ∨ StrictAnti (X u))
    (hsep : ∀ u v : Fin n, (f u).val < (f v).val → ∀ c d, X u c < X v d)
    {uLo uHi : Fin n} (hord : (f uLo).val < (f uHi).val) :
    let W := rgcnW n
    let C := rgcnC n
    let cLo : Fin C := ⟨W + uHi.val, by have := (rgcn_params_pos hn).2.1; omega⟩
    let cHi : Fin C := ⟨W + uLo.val, by have := (rgcn_params_pos hn).2.1; omega⟩
    (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin C))).filter fun p ↦
      (p.2.val < W ∨ W + n ≤ p.2.val) ∧
      X uLo cLo < X p.1 p.2 ∧ X p.1 p.2 < X uHi cHi).card =
      2 * W * ((f uHi).val - (f uLo).val) := by
  classical
  have ⟨_, hWnC, _, _⟩ := rgcn_params_pos hn
  dsimp only
  let W := rgcnW n
  let C := rgcnC n
  have hWnC' : W + n < C := hWnC
  have hCeq : C = 2 * W + n := rfl
  let cLo : Fin C := ⟨W + uHi.val, by omega⟩
  let cHi : Fin C := ⟨W + uLo.val, by omega⟩
  let S := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin C))).filter fun p ↦
    (p.2.val < W ∨ W + n ≤ p.2.val) ∧ X uLo cLo < X p.1 p.2 ∧ X p.1 p.2 < X uHi cHi
  let S1 := ({uLo} : Finset (Fin n)) ×ˢ
    ((Finset.univ : Finset (Fin C)).filter fun d ↦
      (d.val < W ∨ W + n ≤ d.val) ∧ X uLo cLo < X uLo d)
  let S2 := ((Finset.univ : Finset (Fin n)).filter fun w ↦
      (f uLo).val < (f w).val ∧ (f w).val < (f uHi).val) ×ˢ
    ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W ∨ W + n ≤ d.val)
  let S3 := ({uHi} : Finset (Fin n)) ×ˢ
    ((Finset.univ : Finset (Fin C)).filter fun d ↦
      (d.val < W ∨ W + n ≤ d.val) ∧ X uHi d < X uHi cHi)
  have hSeq : S = S1 ∪ S2 ∪ S3 := by
    ext ⟨w, d⟩
    simp only [S, S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, Finset.mem_singleton, true_and]
    constructor
    · rintro ⟨hpure, h1, h2⟩
      rcases lt_trichotomy (f w).val (f uLo).val with hlt | heq | hgt
      · exact absurd (lt_trans h1 (hsep w uLo hlt d cLo)) (lt_irrefl _)
      · have hw : w = uLo := f.injective (Fin.ext heq)
        subst hw; left; left; exact ⟨rfl, hpure, h1⟩
      · rcases lt_trichotomy (f w).val (f uHi).val with hlt2 | heq2 | hgt2
        · left; right; exact ⟨⟨hgt, hlt2⟩, hpure⟩
        · have hw : w = uHi := f.injective (Fin.ext heq2)
          subst hw; right; exact ⟨rfl, hpure, h2⟩
        · exact absurd (lt_trans h2 (hsep uHi w hgt2 cHi d)) (lt_irrefl _)
    · rintro ((⟨hw, hpure, h1⟩ | ⟨⟨hgt, hlt⟩, hpure⟩) | ⟨hw, hpure, h2⟩)
      · rw [hw]; exact ⟨hpure, h1, hsep uLo uHi hord d cHi⟩
      · exact ⟨hpure, hsep uLo w hgt cLo d, hsep w uHi hlt d cHi⟩
      · rw [hw]; exact ⟨hpure, hsep uLo uHi hord cLo d, h2⟩
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S1, S2, Finset.mem_product, Finset.mem_singleton, Finset.mem_filter] at h1 h2
    rw [h1.1] at h2; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro p h12 h3
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_filter] at h12 h3
    rcases h12 with h1 | h2
    · rw [h1.1] at h3; rw [h3.1] at hord; omega
    · rw [h3.1] at h2; omega
  have hcard_dL : ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W).card = W := by
    have hbij : ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W).card =
        (Finset.range W).card := by
      refine Finset.card_bij (fun d _ ↦ d.val) ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        exact Finset.mem_range.mpr hd
      · intro d₁ _ d₂ _ h; exact Fin.ext h
      · intro x hx; rw [Finset.mem_range] at hx
        exact ⟨⟨x, by omega⟩, by simp [hx], rfl⟩
    rw [hbij, Finset.card_range]
  have hcard_dR : ((Finset.univ : Finset (Fin C)).filter fun d ↦ W + n ≤ d.val).card = W := by
    have hbij : ((Finset.univ : Finset (Fin C)).filter fun d ↦ W + n ≤ d.val).card =
        (Finset.range W).card := by
      refine Finset.card_bij (fun d _ ↦ d.val - (W + n)) ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        rw [Finset.mem_range]; have := d.isLt; omega
      · intro d₁ hd₁ d₂ hd₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
        exact Fin.ext (by omega)
      · intro x hx; rw [Finset.mem_range] at hx
        exact ⟨⟨W + n + x, by omega⟩, by simp, by dsimp; omega⟩
    rw [hbij, Finset.card_range]
  have hcard_dPure : ((Finset.univ : Finset (Fin C)).filter fun d ↦
      d.val < W ∨ W + n ≤ d.val).card = 2 * W := by
    have hunion : ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W ∨ W + n ≤ d.val) =
        ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W) ∪
        ((Finset.univ : Finset (Fin C)).filter fun d ↦ W + n ≤ d.val) := by ext d; simp
    have hdisj : Disjoint ((Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W)
        ((Finset.univ : Finset (Fin C)).filter fun d ↦ W + n ≤ d.val) := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp at h1 h2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_dL, hcard_dR]; ring
  have hcard_S1 : S1.card = W := by
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    rcases hmono_or_anti uLo with hmo | han
    · have hfilt : ((Finset.univ : Finset (Fin C)).filter fun d ↦
          (d.val < W ∨ W + n ≤ d.val) ∧ X uLo cLo < X uLo d) =
          (Finset.univ : Finset (Fin C)).filter fun d ↦ W + n ≤ d.val := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmo.lt_iff_lt, Fin.lt_def]
        have := uHi.isLt; dsimp only [cLo]; omega
      rw [hfilt, hcard_dR]
    · have hfilt : ((Finset.univ : Finset (Fin C)).filter fun d ↦
          (d.val < W ∨ W + n ≤ d.val) ∧ X uLo cLo < X uLo d) =
          (Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, han.lt_iff_gt, Fin.lt_def]
        have := uHi.isLt; dsimp only [cLo]; omega
      rw [hfilt, hcard_dL]
  have hcard_S3 : S3.card = W := by
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    rcases hmono_or_anti uHi with hmo | han
    · have hfilt : ((Finset.univ : Finset (Fin C)).filter fun d ↦
          (d.val < W ∨ W + n ≤ d.val) ∧ X uHi d < X uHi cHi) =
          (Finset.univ : Finset (Fin C)).filter fun d ↦ d.val < W := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmo.lt_iff_lt, Fin.lt_def]
        have := uLo.isLt; dsimp only [cHi]; omega
      rw [hfilt, hcard_dL]
    · have hfilt : ((Finset.univ : Finset (Fin C)).filter fun d ↦
          (d.val < W ∨ W + n ≤ d.val) ∧ X uHi d < X uHi cHi) =
          (Finset.univ : Finset (Fin C)).filter fun d ↦ W + n ≤ d.val := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, han.lt_iff_gt, Fin.lt_def]
        have := uLo.isLt; dsimp only [cHi]; omega
      rw [hfilt, hcard_dR]
  have hcard_mid : ((Finset.univ : Finset (Fin n)).filter fun w ↦
      (f uLo).val < (f w).val ∧ (f w).val < (f uHi).val).card =
      (f uHi).val - (f uLo).val - 1 := by
    have hbij : ((Finset.univ : Finset (Fin n)).filter fun w ↦
        (f uLo).val < (f w).val ∧ (f w).val < (f uHi).val).card =
        (Finset.Ioo (f uLo).val (f uHi).val).card := by
      refine Finset.card_bij (fun w _ ↦ (f w).val) ?_ ?_ ?_
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_Ioo.mpr hw
      · intro w₁ _ w₂ _ h; exact f.injective (Fin.ext h)
      · intro x hx; rw [Finset.mem_Ioo] at hx
        have hlt : x < n := lt_trans hx.2 (f uHi).isLt
        refine ⟨f.symm ⟨x, hlt⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact hx
    rw [hbij, Nat.card_Ioo]
  change S.card = _
  rw [hSeq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    hcard_S1, hcard_S3, Finset.card_product, hcard_mid, hcard_dPure]
  have hrew : (f uHi).val - (f uLo).val = ((f uHi).val - (f uLo).val - 1) + 1 := by omega
  conv_rhs => rw [hrew]
  ring

/-- **Lemma `lem:H-implies-G` (`main.tex:686-688`, backward direction)**: for `2 ≤ |V(G)|` and
`k < |V(G)|^3`, if `rgcnMainInstance G k ∈ RGCN`, then `⟨G, k⟩ ∈ OLA`. -/
theorem rgcn_implies_ola {G : Cslib.Complexity.Graph} {k : ℕ}
    (hn : 2 ≤ G.distinctVertices.length)
    (hk_lt : k < G.distinctVertices.length * G.distinctVertices.length * G.distinctVertices.length)
    (h_rgcn : rgcnMainInstance G k ∈ RGCN) :
    ⟨G, k⟩ ∈ OLA := by
  classical
  have ⟨hW1, hWnC, hC4, hR1⟩ := rgcn_params_pos hn
  have ⟨hbo1, hbo2, hbo3⟩ := rgcn_band_order G.distinctVertices.length
  set n := G.distinctVertices.length
  set W := rgcnW n
  set C := rgcnC n
  set R := rgcnR n
  set k' := 2 * W * k + n * n * n * n
  have hk'_lt_R : k' < R := by
    have hmul : 2 * W * k + 2 * W ≤ 2 * W * (n * n * n) := by
      have h1 : k + 1 ≤ n * n * n := hk_lt
      calc 2 * W * k + 2 * W = 2 * W * (k + 1) := by ring
        _ ≤ 2 * W * (n * n * n) := Nat.mul_le_mul_left (2 * W) h1
    change 2 * W * k + n * n * n * n < 2 * W * (n * n * n) + n * n * n * n + 1
    omega
  -- Extract a drawing `D` of `RG = rgcnMainReebGraph G k` with `D.crossingCount ≤ k'`.
  rw [mem_RGCN_iff] at h_rgcn
  obtain ⟨hvalid, _, hcn_lt⟩ := h_rgcn
  let RG := rgcnMainReebGraph G k
  have hRG_lt : RG.crossingNumber < ((k' + 1 : ℕ) : ℕ∞) := hcn_lt
  obtain ⟨D, hD_lt⟩ : ∃ D : ReebDrawing RG, D.crossingCount < ((k' + 1 : ℕ) : ℕ∞) := by
    by_contra hnone; push Not at hnone
    exact absurd hRG_lt (not_lt.mpr (ReebGraph.le_crossingNumber RG hnone))
  have hD_le : D.crossingCount ≤ (k' : ℕ∞) := by
    cases hc : D.crossingCount with
    | top => rw [hc] at hD_lt; exact absurd hD_lt (not_lt_of_ge le_top)
    | coe c =>
      rw [hc] at hD_lt
      have : c < k' + 1 := Nat.cast_lt.mp hD_lt
      exact Nat.cast_le.mpr (by omega)
  have hhinj : Function.Injective RG.height := (rgcnMain_isGeneric hn k).height_injective
  -- Step 1: Pigeonhole an uncrossed bottom-wall layer `r_bot < R`.
  let Ylo : ℕ → ℝ := fun r ↦ ((rgcnBotWallBase n + 2 * r * n * C : ℕ) : ℝ) - (1 / 2 : ℝ)
  let Yhi : ℕ → ℝ := fun r ↦ ((rgcnBotWallBase n + (2 * r + 2) * n * C : ℕ) : ℝ) - (1 / 2 : ℝ)
  have huncrossed : ∃ r_bot < R, ∀ q ∈ D.crossingSet, q.2 ∉ Ioo (Ylo r_bot) (Yhi r_bot) := by
    by_contra hall; push Not at hall
    have hpick : ∀ r : Fin R, ∃ q : D.crossingSet, q.1.2 ∈ Ioo (Ylo r.val) (Yhi r.val) := by
      intro r
      obtain ⟨q, hqm, hqy⟩ := hall r.val r.isLt
      exact ⟨⟨q, hqm⟩, hqy⟩
    choose g hg using hpick
    have hg_inj : Function.Injective g := by
      intro r₁ r₂ heq
      by_contra hne
      have h1 := hg r₁
      have h2 := heq ▸ hg r₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : Yhi r₁.val ≤ Ylo r₂.val := by
          dsimp only [Yhi, Ylo]
          have : rgcnBotWallBase n + (2 * r₁.val + 2) * n * C ≤
              rgcnBotWallBase n + 2 * r₂.val * n * C := by
            have : (2 * r₁.val + 2) * n ≤ (2 * r₂.val) * n :=
              Nat.mul_le_mul_right n (by omega)
            have := Nat.mul_le_mul_right C this
            omega
          have : ((rgcnBotWallBase n + (2 * r₁.val + 2) * n * C : ℕ) : ℝ) ≤
              ((rgcnBotWallBase n + 2 * r₂.val * n * C : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        linarith [h1.2, h2.1]
      · have hle : Yhi r₂.val ≤ Ylo r₁.val := by
          dsimp only [Yhi, Ylo]
          have : rgcnBotWallBase n + (2 * r₂.val + 2) * n * C ≤
              rgcnBotWallBase n + 2 * r₁.val * n * C := by
            have : (2 * r₂.val + 2) * n ≤ (2 * r₁.val) * n :=
              Nat.mul_le_mul_right n (by omega)
            have := Nat.mul_le_mul_right C this
            omega
          have : ((rgcnBotWallBase n + (2 * r₂.val + 2) * n * C : ℕ) : ℝ) ≤
              ((rgcnBotWallBase n + 2 * r₁.val * n * C : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        linarith [h2.2, h1.1]
    have hcard : (R : ℕ∞) ≤ D.crossingCount := by
      rw [ReebDrawing.crossingCount_eq_encard]
      have hle := ENat.card_le_card_of_injective hg_inj
      rw [ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
      exact hle
    have hcontra : (R : ℕ∞) ≤ (k' : ℕ∞) := le_trans hcard hD_le
    have : R ≤ k' := Nat.cast_le.mp hcontra
    omega
  obtain ⟨r_bot, hr_bot, hno_cross_band⟩ := huncrossed
  let y_bot : ℝ := ((rgcnBotWallBase n + (2 * r_bot + 2) * n * C : ℕ) : ℝ) - (3 / 4 : ℝ)
  have hy_bot_mem : y_bot ∈ Ioo (Ylo r_bot) (Yhi r_bot) := by
    dsimp only [y_bot, Ylo, Yhi]
    have h1 : rgcnBotWallBase n + 2 * r_bot * n * C + 1 ≤
        rgcnBotWallBase n + (2 * r_bot + 2) * n * C := by
      have : 1 ≤ 2 * n * C := by nlinarith
      have : 2 * r_bot * n * C + 2 * n * C = (2 * r_bot + 2) * n * C := by ring
      omega
    have : ((rgcnBotWallBase n + 2 * r_bot * n * C : ℕ) : ℝ) + 1 ≤
        ((rgcnBotWallBase n + (2 * r_bot + 2) * n * C : ℕ) : ℝ) := by exact_mod_cast h1
    exact ⟨by linarith, by linarith⟩
  have hidBotWall_in_band : ∀ (s : ℕ) (_hs : s < 2) (u : Fin n) (c : Fin C),
      Ylo r_bot < (idBotWall n r_bot s u.val c.val : ℝ) ∧
      (idBotWall n r_bot s u.val c.val : ℝ) < y_bot := by
    intro s hs u c
    dsimp only [Ylo, y_bot]; rw [idBotWall_eq]
    have hlo_nat : rgcnBotWallBase n + 2 * r_bot * n * C ≤
        rgcnBotWallBase n + ((r_bot * 2 + s) * n + u.val) * C + c.val := by
      have : 2 * r_bot * n ≤ (r_bot * 2 + s) * n + u.val := by nlinarith
      have := Nat.mul_le_mul_right C this
      omega
    have hhi_nat : rgcnBotWallBase n + ((r_bot * 2 + s) * n + u.val) * C + c.val + 1 ≤
        rgcnBotWallBase n + (2 * r_bot + 2) * n * C := by
      have h1 : (r_bot * 2 + s) * n + u.val + 1 ≤ (2 * r_bot + 2) * n := by
        have := u.isLt; nlinarith
      have h2 := Nat.mul_le_mul_right C h1
      have := c.isLt
      nlinarith
    have hlo_r : ((rgcnBotWallBase n + 2 * r_bot * n * C : ℕ) : ℝ) ≤
        ((rgcnBotWallBase n + ((r_bot * 2 + s) * n + u.val) * C + c.val : ℕ) : ℝ) := by
      exact_mod_cast hlo_nat
    have hhi_r : ((rgcnBotWallBase n + ((r_bot * 2 + s) * n + u.val) * C + c.val : ℕ) : ℝ) + 1 ≤
        ((rgcnBotWallBase n + (2 * r_bot + 2) * n * C : ℕ) : ℝ) := by
      exact_mod_cast hhi_nat
    exact ⟨by linarith, by linarith⟩
  -- Step 2: Instantiate the monotone vertical chain `colCh u c` for every column `(u, c)`.
  have hchains : ∀ p : Fin n × Fin C, ∃ (m : ℕ) (ch : ReebMonotoneChain RG m),
      (ch.vert 0).val = idBotLeaf n p.1.val p.2.val ∧
      (ch.vert (Fin.last m)).val = idTopLeaf n p.1.val p.2.val ∧
      (∀ j : Fin (m + 1), rgcnColIdx n (ch.vert j).val = (p.1.val, p.2.val)) ∧
      (∀ r < R, ∀ s < 2, ((s = 0 ∧ 0 < p.2.val) ∨ (s = 1 ∧ p.2.val + 1 < C)) →
        ∃ j : Fin (m + 1), (ch.vert j).val = idBotWall n r s p.1.val p.2.val) ∧
      (W ≤ p.2.val → p.2.val < W + n → graphAdjIdx G p.1.val (p.2.val - W) = true →
        ∃ j : Fin (m + 1), (ch.vert j).val = idPort n p.1.val (p.2.val - W)) :=
    fun p ↦ exists_colChain G hn k p.1.isLt p.2.isLt
  choose colM colCh hcol_bot hcol_top hcol_idx hcol_wall hcol_port using hchains
  let colX : Fin n → Fin C → ℝ → ℝ := fun u c y ↦ (colCh (u, c)).xFun D y
  have hcol_disj : ∀ {p₁ p₂ : Fin n × Fin C}, p₁ ≠ p₂ →
      ∀ i j, (colCh p₁).vert i ≠ (colCh p₂).vert j := by
    intro p₁ p₂ hne i j heq
    have h1 := hcol_idx p₁ i
    have h2 := hcol_idx p₂ j
    rw [heq] at h1
    have hpair := h1.symm.trans h2
    rcases Prod.mk.inj hpair with ⟨hu, hc⟩
    exact hne (Prod.ext (Fin.ext hu) (Fin.ext hc))
  have hcol_span : ∀ (u : Fin n) (c : Fin C) {y : ℝ},
      (rgcnBotWallBase n : ℝ) - 1 < y → y < (rgcnTopLeafBase n : ℝ) →
      RG.height ((colCh (u, c)).vert 0) < y ∧
      y < RG.height ((colCh (u, c)).vert (Fin.last (colM (u, c)))) := by
    intro u c y h1 h2
    change (rgcnMainInstance G k).toHeight _ < y ∧ y < (rgcnMainInstance G k).toHeight _
    rw [rgcnMain_toHeight, rgcnMain_toHeight, hcol_bot (u, c), hcol_top (u, c)]
    have hbl : idBotLeaf n u.val c.val + 1 ≤ rgcnBotWallBase n :=
      idBotLeaf_lt u.isLt c.isLt
    have htl : rgcnTopLeafBase n ≤ idTopLeaf n u.val c.val := idTopLeaf_ge
    have hbl_r : (idBotLeaf n u.val c.val : ℝ) + 1 ≤ (rgcnBotWallBase n : ℝ) := by
      exact_mod_cast hbl
    have htl_r : (rgcnTopLeafBase n : ℝ) ≤ (idTopLeaf n u.val c.val : ℝ) := by
      exact_mod_cast htl
    exact ⟨by linarith, by linarith⟩
  have hrbot_hi : rgcnBotWallBase n + (2 * r_bot + 2) * n * C ≤ rgcnPortBase n := by
    change rgcnBotWallBase n + (2 * r_bot + 2) * n * C ≤ rgcnBotWallBase n + 2 * R * n * C
    have hmul : (2 * r_bot + 2) * n ≤ (2 * R) * n := Nat.mul_le_mul_right n (by omega)
    have hmul2 := Nat.mul_le_mul_right C hmul
    have hmul3 : 2 * R * n * C = (2 * R) * n * C := by ring
    omega
  have hband_in_span : ∀ y ∈ Ioo (Ylo r_bot) (Yhi r_bot),
      (rgcnBotWallBase n : ℝ) - 1 < y ∧ y < (rgcnTopLeafBase n : ℝ) := by
    intro y ⟨h1, h2⟩
    dsimp only [Ylo, Yhi] at h1 h2
    have hlo_nat : rgcnBotWallBase n ≤ rgcnBotWallBase n + 2 * r_bot * n * C := by omega
    have hlo_r : (rgcnBotWallBase n : ℝ) ≤
        ((rgcnBotWallBase n + 2 * r_bot * n * C : ℕ) : ℝ) := by exact_mod_cast hlo_nat
    have hhi_r : ((rgcnBotWallBase n + (2 * r_bot + 2) * n * C : ℕ) : ℝ) ≤
        (rgcnTopLeafBase n : ℝ) := by exact_mod_cast (le_trans hrbot_hi (le_trans hbo2 hbo3))
    exact ⟨by linarith, by linarith⟩
  -- Step 3: Fact A (distinct columns have distinct `x` at `y_bot`) & Fact B (no swap in band).
  have hX_inj : Function.Injective (fun p : Fin n × Fin C ↦ colX p.1 p.2 y_bot) := by
    intro p₁ p₂ heq
    by_contra hne
    have hs₁ := hcol_span p₁.1 p₁.2 (hband_in_span y_bot hy_bot_mem).1
      (hband_in_span y_bot hy_bot_mem).2
    have hs₂ := hcol_span p₂.1 p₂.2 (hband_in_span y_bot hy_bot_mem).1
      (hband_in_span y_bot hy_bot_mem).2
    have hy_not_nat : ∀ m : ℕ, y_bot ≠ (m : ℝ) := by
      intro m hm
      dsimp only [y_bot] at hm
      set M : ℕ := rgcnBotWallBase n + (2 * r_bot + 2) * n * C
      have h1 : (m : ℝ) < (M : ℝ) := by linarith
      have h2 : (M : ℝ) - 1 < (m : ℝ) := by linarith
      have hm1 : m < M := by exact_mod_cast h1
      have hm2 : M < m + 1 := by
        have : (M : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    have hmem₁ := (colCh p₁).xFun_mem_edge_or_vert D hs₁.1 hs₁.2
    have hmem₂ := (colCh p₂).xFun_mem_edge_or_vert D hs₂.1 hs₂.2
    rcases hmem₁ with ⟨j, hj⟩ | ⟨i₁, hi1a, hi1b, hx₁⟩
    · change y_bot = (rgcnMainInstance G k).toHeight _ at hj
      rw [rgcnMain_toHeight] at hj; exact hy_not_nat _ hj
    · rcases hmem₂ with ⟨j, hj⟩ | ⟨i₂, hi2a, hi2b, hx₂⟩
      · change y_bot = (rgcnMainInstance G k).toHeight _ at hj
        rw [rgcnMain_toHeight] at hj; exact hy_not_nat _ hj
      · have hne_e : s((colCh p₁).vert i₁.castSucc, (colCh p₁).vert i₁.succ) ≠
            s((colCh p₂).vert i₂.castSucc, (colCh p₂).vert i₂.succ) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
          · exact hcol_disj hne i₁.castSucc i₂.castSucc h
          · exact hcol_disj hne i₁.castSucc i₂.succ h
        have hcross : (s(s((colCh p₁).vert i₁.castSucc, (colCh p₁).vert i₁.succ),
            s((colCh p₂).vert i₂.castSucc, (colCh p₂).vert i₂.succ)), y_bot) ∈ D.crossingSet := by
          rw [ReebDrawing.mem_crossingSet_iff,
            D.edgeCrossesAt_mk_iff ((colCh p₁).adj i₁) ((colCh p₂).adj i₂) y_bot]
          refine ⟨hne_e, ?_, ?_, ?_, ?_, by rw [← hx₁, ← hx₂]; exact heq⟩
          · rw [ReebGraph.lo_eq_left ((colCh p₁).height_lt i₁).le]; exact hi1a
          · rw [ReebGraph.hi_eq_right ((colCh p₁).height_lt i₁).le]; exact hi1b
          · rw [ReebGraph.lo_eq_left ((colCh p₂).height_lt i₂).le]; exact hi2a
          · rw [ReebGraph.hi_eq_right ((colCh p₂).height_lt i₂).le]; exact hi2b
        exact hno_cross_band _ hcross hy_bot_mem
  have hno_swap_band : ∀ {p₁ p₂ : Fin n × Fin C}, p₁ ≠ p₂ →
      ∀ {y₁ : ℝ}, y₁ ∈ Ioo (Ylo r_bot) (Yhi r_bot) → y₁ < y_bot →
      (colX p₁.1 p₁.2 y_bot < colX p₂.1 p₂.2 y_bot → colX p₁.1 p₁.2 y₁ < colX p₂.1 p₂.2 y₁) := by
    intro p₁ p₂ hne y₁ hy₁ hlt_y hlt_bot
    by_contra hge; push Not at hge
    have hs₁a := hcol_span p₁.1 p₁.2 (hband_in_span y₁ hy₁).1 (hband_in_span y₁ hy₁).2
    have hs₁b := hcol_span p₁.1 p₁.2 (hband_in_span y_bot hy_bot_mem).1
      (hband_in_span y_bot hy_bot_mem).2
    have hs₂a := hcol_span p₂.1 p₂.2 (hband_in_span y₁ hy₁).1 (hband_in_span y₁ hy₁).2
    have hs₂b := hcol_span p₂.1 p₂.2 (hband_in_span y_bot hy_bot_mem).1
      (hband_in_span y_bot hy_bot_mem).2
    rcases eq_or_lt_of_le hge with heq | hgt
    · -- Equal at `y₁`: if `y₁` is a vertex height of `p₁` or `p₂`, contradicts `xFun_ne_xPos`;
      -- otherwise direct crossing at `y₁ ∈ Ioo (Ylo r_bot) (Yhi r_bot)`.
      rcases (colCh p₁).xFun_mem_edge_or_vert D hs₁a.1 hs₁a.2 with ⟨j₁, hj₁⟩ | ⟨i₁, hi1a, hi1b, hx₁⟩
      · subst hj₁
        have h1 : colX p₁.1 p₁.2 (RG.height ((colCh p₁).vert j₁)) = D.xPos ((colCh p₁).vert j₁) :=
          (colCh p₁).xFun_at_vert D j₁
        rw [h1] at heq
        exact (colCh p₂).xFun_ne_xPos_of_not_vert D hhinj (fun j₂ h ↦ hcol_disj hne j₁ j₂ h.symm)
          hs₂a.1 hs₂a.2 heq
      · rcases (colCh p₂).xFun_mem_edge_or_vert D hs₂a.1 hs₂a.2 with
          ⟨j₂, hj₂⟩ | ⟨i₂, hi2a, hi2b, hx₂⟩
        · subst hj₂
          have h2 : colX p₂.1 p₂.2 (RG.height ((colCh p₂).vert j₂)) =
              D.xPos ((colCh p₂).vert j₂) := (colCh p₂).xFun_at_vert D j₂
          rw [h2] at heq
          exact (colCh p₁).xFun_ne_xPos_of_not_vert D hhinj (fun j₁ h ↦ hcol_disj hne j₁ j₂ h)
            hs₁a.1 hs₁a.2 heq.symm
        · have hne_e : s((colCh p₁).vert i₁.castSucc, (colCh p₁).vert i₁.succ) ≠
              s((colCh p₂).vert i₂.castSucc, (colCh p₂).vert i₂.succ) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
            · exact hcol_disj hne i₁.castSucc i₂.castSucc h
            · exact hcol_disj hne i₁.castSucc i₂.succ h
          have hcross : (s(s((colCh p₁).vert i₁.castSucc, (colCh p₁).vert i₁.succ),
              s((colCh p₂).vert i₂.castSucc, (colCh p₂).vert i₂.succ)), y₁) ∈ D.crossingSet := by
            rw [ReebDrawing.mem_crossingSet_iff,
              D.edgeCrossesAt_mk_iff ((colCh p₁).adj i₁) ((colCh p₂).adj i₂) y₁]
            refine ⟨hne_e, ?_, ?_, ?_, ?_, by rw [← hx₁, ← hx₂]; exact heq.symm⟩
            · rw [ReebGraph.lo_eq_left ((colCh p₁).height_lt i₁).le]; exact hi1a
            · rw [ReebGraph.hi_eq_right ((colCh p₁).height_lt i₁).le]; exact hi1b
            · rw [ReebGraph.lo_eq_left ((colCh p₂).height_lt i₂).le]; exact hi2a
            · rw [ReebGraph.hi_eq_right ((colCh p₂).height_lt i₂).le]; exact hi2b
          exact hno_cross_band _ hcross hy₁
    · obtain ⟨i, j, y, hy_mem, hcross⟩ := (colCh p₁).exists_cross_of_swap D hhinj (colCh p₂)
        (hcol_disj hne) hlt_y hs₁a.1.le hs₁b.2.le hs₂a.1.le hs₂b.2.le (Or.inr ⟨hgt, hlt_bot⟩)
      exact hno_cross_band (s(s((colCh p₁).vert i.castSucc, (colCh p₁).vert i.succ),
          s((colCh p₂).vert j.castSucc, (colCh p₂).vert j.succ)), y)
        ((ReebDrawing.mem_crossingSet_iff ..).mpr hcross)
        ⟨lt_trans hy₁.1 hy_mem.1, lt_trans hy_mem.2 hy_bot_mem.2⟩
  -- Step 4: Fact C (rung-blocking at `y_bot`)!
  have hno_between : ∀ (u : Fin n) (c : ℕ) (hc : c + 1 < C) (w : Fin n) (d : Fin C),
      (w, d) ≠ (u, ⟨c, by omega⟩) → (w, d) ≠ (u, ⟨c + 1, hc⟩) →
      ¬ (min (colX u ⟨c, by omega⟩ y_bot) (colX u ⟨c + 1, hc⟩ y_bot) < colX w d y_bot ∧
         colX w d y_bot < max (colX u ⟨c, by omega⟩ y_bot) (colX u ⟨c + 1, hc⟩ y_bot)) := by
    intro u c hc w d hne0 hne1 ⟨hmin, hmax⟩
    have hc_lt : c < C := Nat.lt_of_succ_lt hc
    let v0 : {z // z ∈ (rgcnMainInstance G k).graph.vertices} :=
      ⟨idBotWall n r_bot 0 u.val (c + 1),
        idBotWall_mem_rgcnVertices G hr_bot (by omega) u.isLt hc (Or.inl ⟨rfl, by omega⟩)⟩
    let v1 : {z // z ∈ (rgcnMainInstance G k).graph.vertices} :=
      ⟨idBotWall n r_bot 1 u.val c,
        idBotWall_mem_rgcnVertices G hr_bot (by omega) u.isLt hc_lt (Or.inr ⟨rfl, hc⟩)⟩
    have hrung_edge : (v0.val, v1.val) ∈ rgcnEdges G := by
      rw [rgcnEdges_mem_iff]; right; left
      exact ⟨r_bot, hr_bot, u.val, u.isLt, c, hc_lt, Or.inr ⟨hc, rfl, rfl⟩⟩
    have hv0_lt_v1 : RG.height v0 < RG.height v1 := by
      have hlt := (rgcnEdges_lt_and_mem hn hrung_edge).1
      change (rgcnMainInstance G k).toHeight v0 < (rgcnMainInstance G k).toHeight v1
      rw [rgcnMain_toHeight, rgcnMain_toHeight]; exact_mod_cast hlt
    have hv0_adj_v1 : RG.graph.Adj v0 v1 := by
      have hlt := (rgcnEdges_lt_and_mem hn hrung_edge).1
      change (rgcnMainInstance G k).graph.induced.Adj v0 v1
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
      exact ⟨by omega, Or.inl hrung_edge⟩
    let rungCh : ReebMonotoneChain RG 1 :=
      { vert := fun i ↦ if i.val = 0 then v0 else v1
        adj := fun i ↦ by fin_cases i; exact hv0_adj_v1
        height_lt := fun i ↦ by fin_cases i; exact hv0_lt_v1 }
    have hrung_disj : ∀ i j, (colCh (w, d)).vert i ≠ rungCh.vert j := by
      intro i j heq
      have hi := hcol_idx (w, d) i
      rw [heq] at hi
      fin_cases j
      · change rgcnColIdx n v0.val = (w.val, d.val) at hi
        rw [rgcnColIdx_idBotWall hr_bot (by omega) u.isLt hc] at hi
        rcases Prod.mk.inj hi with ⟨hw, hd⟩
        exact hne1 (Prod.ext (Fin.ext hw.symm) (Fin.ext hd.symm))
      · change rgcnColIdx n v1.val = (w.val, d.val) at hi
        rw [rgcnColIdx_idBotWall hr_bot (by omega) u.isLt (by omega)] at hi
        rcases Prod.mk.inj hi with ⟨hw, hd⟩
        exact hne0 (Prod.ext (Fin.ext hw.symm) (Fin.ext hd.symm))
    have hv0_band := hidBotWall_in_band 0 (by omega) u ⟨c + 1, hc⟩
    have hv1_band := hidBotWall_in_band 1 (by omega) u ⟨c, by omega⟩
    have hv0_ht : RG.height v0 = (idBotWall n r_bot 0 u.val (c + 1) : ℝ) := rgcnMain_toHeight G k v0
    have hv1_ht : RG.height v1 = (idBotWall n r_bot 1 u.val c : ℝ) := rgcnMain_toHeight G k v1
    have hv0_in : RG.height v0 ∈ Ioo (Ylo r_bot) (Yhi r_bot) :=
      ⟨hv0_ht.symm ▸ hv0_band.1, lt_trans (hv0_ht.symm ▸ hv0_band.2) hy_bot_mem.2⟩
    have hv1_in : RG.height v1 ∈ Ioo (Ylo r_bot) (Yhi r_bot) :=
      ⟨hv1_ht.symm ▸ hv1_band.1, lt_trans (hv1_ht.symm ▸ hv1_band.2) hy_bot_mem.2⟩
    obtain ⟨j0, hj0⟩ :=
      hcol_wall (u, ⟨c + 1, hc⟩) r_bot hr_bot 0 (by omega) (Or.inl ⟨rfl, by dsimp; omega⟩)
    obtain ⟨j1, hj1⟩ := hcol_wall (u, ⟨c, by omega⟩) r_bot hr_bot 1 (by omega) (Or.inr ⟨rfl, hc⟩)
    have hv0_eq : (colCh (u, ⟨c + 1, hc⟩)).vert j0 = v0 := Subtype.ext hj0
    have hv1_eq : (colCh (u, ⟨c, by omega⟩)).vert j1 = v1 := Subtype.ext hj1
    have hr0 : rungCh.xFun D (RG.height v0) = colX u ⟨c + 1, hc⟩ (RG.height v0) := by
      have h1 : rungCh.xFun D (RG.height v0) = D.xPos v0 := rungCh.xFun_at_vert D 0
      have h2 : colX u ⟨c + 1, hc⟩ (RG.height v0) = D.xPos v0 := by
        rw [← hv0_eq]; exact (colCh (u, ⟨c + 1, hc⟩)).xFun_at_vert D j0
      rw [h1, h2]
    have hr1 : rungCh.xFun D (RG.height v1) = colX u ⟨c, by omega⟩ (RG.height v1) := by
      have h1 : rungCh.xFun D (RG.height v1) = D.xPos v1 := rungCh.xFun_at_vert D 1
      have h2 : colX u ⟨c, by omega⟩ (RG.height v1) = D.xPos v1 := by
        rw [← hv1_eq]; exact (colCh (u, ⟨c, by omega⟩)).xFun_at_vert D j1
      rw [h1, h2]
    have hne_cc1 : colX u ⟨c, by omega⟩ y_bot ≠ colX u ⟨c + 1, hc⟩ y_bot := fun h ↦ by
      have := hX_inj (a₁ := (u, ⟨c, by omega⟩)) (a₂ := (u, ⟨c + 1, hc⟩)) h
      simp only [Prod.mk.injEq, Fin.ext_iff] at this; omega
    have hsw : (colX w d (RG.height v0) < rungCh.xFun D (RG.height v0) ∧
        rungCh.xFun D (RG.height v1) < colX w d (RG.height v1)) ∨
        (rungCh.xFun D (RG.height v0) < colX w d (RG.height v0) ∧
        colX w d (RG.height v1) < rungCh.xFun D (RG.height v1)) := by
      rcases lt_or_gt_of_ne hne_cc1 with hlt | hgt
      · rw [min_eq_left hlt.le] at hmin; rw [max_eq_right hlt.le] at hmax
        left; rw [hr0, hr1]
        exact ⟨hno_swap_band hne1 hv0_in (hv0_ht.symm ▸ hv0_band.2) hmax,
          hno_swap_band hne0.symm hv1_in (hv1_ht.symm ▸ hv1_band.2) hmin⟩
      · rw [min_eq_right hgt.le] at hmin; rw [max_eq_left hgt.le] at hmax
        right; rw [hr0, hr1]
        exact ⟨hno_swap_band hne1.symm hv0_in (hv0_ht.symm ▸ hv0_band.2) hmin,
          hno_swap_band hne0 hv1_in (hv1_ht.symm ▸ hv1_band.2) hmax⟩
    have hwd0 := hcol_span w d (hband_in_span _ hv0_in).1 (hband_in_span _ hv0_in).2
    have hwd1 := hcol_span w d (hband_in_span _ hv1_in).1 (hband_in_span _ hv1_in).2
    obtain ⟨i, j, y, hy_mem, hcross⟩ := (colCh (w, d)).exists_cross_of_swap D hhinj rungCh
      hrung_disj hv0_lt_v1 hwd0.1.le hwd1.2.le le_rfl le_rfl hsw
    exact hno_cross_band (s(s((colCh (w, d)).vert i.castSucc, (colCh (w, d)).vert i.succ),
        s(rungCh.vert j.castSucc, rungCh.vert j.succ)), y)
      ((ReebDrawing.mem_crossingSet_iff ..).mpr hcross)
      ⟨lt_trans hv0_in.1 hy_mem.1, lt_trans hy_mem.2 hv1_in.2⟩
  -- Step 5: Extract bundle monotonicity and strict bundle order `f : Fin n ≃ Fin n`.
  let X : Fin n → Fin C → ℝ := fun u c ↦ colX u c y_bot
  have hmono_or_anti : ∀ u : Fin n, StrictMono (X u) ∨ StrictAnti (X u) := fun u ↦
    strictMono_or_strictAnti_of_no_between (by omega) (X u)
      (fun c₁ c₂ h ↦ (Prod.mk.inj (hX_inj h)).2)
      (fun c hc d h1 h2 ↦ hno_between u c hc u d
        (fun h ↦ h1 (congrArg Fin.val (Prod.mk.inj h).2))
        (fun h ↦ h2 (congrArg Fin.val (Prod.mk.inj h).2)))
  have hbundle_sep : ∀ u v : Fin n, u ≠ v →
      X u ⟨0, by omega⟩ < X v ⟨0, by omega⟩ → ∀ c d : Fin C, X u c < X v d := by
    intro u v huv h00
    have h0d : ∀ d : Fin C, X u ⟨0, by omega⟩ < X v d := by
      intro d
      induction hd : d.val generalizing d with
      | zero =>
        have hd0 : d = ⟨0, by omega⟩ := Fin.ext hd
        rw [hd0]; exact h00
      | succ d' ih =>
        have hprev := ih ⟨d', by omega⟩ rfl
        have hne : X u ⟨0, by omega⟩ ≠ X v d := fun h ↦ huv (Prod.mk.inj (hX_inj h)).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt
        · exfalso
          have hd_eq : d = ⟨d' + 1, by omega⟩ := Fin.ext hd
          rw [hd_eq] at hgt
          exact hno_between v d' (by omega) u ⟨0, by omega⟩
            (fun h ↦ huv (Prod.mk.inj h).1) (fun h ↦ huv (Prod.mk.inj h).1)
            ⟨by rw [min_eq_right (lt_trans hgt hprev).le]; exact hgt,
             by rw [max_eq_left (lt_trans hgt hprev).le]; exact hprev⟩
    intro c d
    induction hc : c.val generalizing c with
    | zero =>
      have hc0 : c = ⟨0, by omega⟩ := Fin.ext hc
      rw [hc0]; exact h0d d
    | succ c' ih =>
      have hprev := ih ⟨c', by omega⟩ rfl
      have hne : X u c ≠ X v d := fun h ↦ huv (Prod.mk.inj (hX_inj h)).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · exfalso
        have hc_eq : c = ⟨c' + 1, by omega⟩ := Fin.ext hc
        rw [hc_eq] at hgt
        exact hno_between u c' (by omega) v d
          (fun h ↦ huv (Prod.mk.inj h).1.symm) (fun h ↦ huv (Prod.mk.inj h).1.symm)
          ⟨by rw [min_eq_left (lt_trans hprev hgt).le]; exact hprev,
           by rw [max_eq_right (lt_trans hprev hgt).le]; exact hgt⟩
  have hx0_inj : Function.Injective (fun u : Fin n ↦ X u ⟨0, by omega⟩) := fun u v h ↦
    (Prod.mk.inj (hX_inj h)).1
  let f : Fin n ≃ Fin n := rankEquiv (fun u ↦ X u ⟨0, by omega⟩) hx0_inj
  have hf_sep : ∀ u v : Fin n, (f u).val < (f v).val → ∀ c d : Fin C, X u c < X v d := by
    intro u v hlt c d
    have h0 : X u ⟨0, by omega⟩ < X v ⟨0, by omega⟩ := (rankEquiv_lt_iff _ hx0_inj u v).mp hlt
    exact hbundle_sep u v (fun h ↦ by subst h; omega) h0 c d
  -- Step 6: Inject all `(e, P)` pairs into `D.pairCrossingSet`!
  let E_lt : Finset (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
      fun e ↦ e.1.val < e.2.val ∧ graphAdjIdx G e.1.val e.2.val = true
  let S_pairs : Finset ((Fin n × Fin n) × (Fin n × Fin C)) :=
    (E_lt ×ˢ ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin C)))).filter fun t ↦
      let a := t.1.1; let b := t.1.2; let w := t.2.1; let d := t.2.2
      let uLo := if (f a).val < (f b).val then a else b
      let uHi := if (f a).val < (f b).val then b else a
      (d.val < W ∨ W + n ≤ d.val) ∧
      X uLo ⟨W + uHi.val, by omega⟩ < X w d ∧ X w d < X uHi ⟨W + uLo.val, by omega⟩
  -- For every `t = ((a, b), (w, d)) ∈ S_pairs`, construct a crossing pair `s(e_P, e_γ)`!
  have hpair_cross : ∀ t ∈ S_pairs,
      ∃ eP eG : Sym2 {z // z ∈ (rgcnMainInstance G k).graph.vertices},
        s(eP, eG) ∈ D.pairCrossingSet ∧
        (∃ x y, eP = s(x, y) ∧ rgcnColIdx n x.val = (t.2.1.val, t.2.2.val) ∧
          rgcnColIdx n y.val = (t.2.1.val, t.2.2.val)) ∧
        (∃ x y, eG = s(x, y) ∧
          ((rgcnColIdx n x.val = (t.1.1.val, W + t.1.2.val) ∧
            rgcnColIdx n y.val = (t.1.1.val, W + t.1.2.val)) ∨
           (rgcnColIdx n x.val = (t.1.2.val, W + t.1.1.val) ∧
            rgcnColIdx n y.val = (t.1.2.val, W + t.1.1.val)) ∨
           (rgcnColIdx n x.val = (t.1.1.val, W + t.1.2.val) ∧
            rgcnColIdx n y.val = (t.1.2.val, W + t.1.1.val)))) := by
    rintro ⟨⟨a, b⟩, ⟨w, d⟩⟩ ht
    simp only [S_pairs, E_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      and_true] at ht
    obtain ⟨⟨hab, hadj⟩, hpure, hXlo, hXhi⟩ := ht
    have hfab_ne : (f a).val ≠ (f b).val := fun h ↦ by
      have := congrArg Fin.val (f.injective (Fin.ext h)); omega
    let uLo := if (f a).val < (f b).val then a else b
    let uHi := if (f a).val < (f b).val then b else a
    have hu_cases : (uLo = a ∧ uHi = b) ∨ (uLo = b ∧ uHi = a) := by
      dsimp only [uLo, uHi]; split_ifs <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
    have hadj_lo : graphAdjIdx G uLo.val uHi.val = true := by
      rcases hu_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hadj
      · rw [h1, h2, graphAdjIdx_symm G b.isLt a.isLt]; exact hadj
    have hadj_hi : graphAdjIdx G uHi.val uLo.val = true := by
      rw [graphAdjIdx_symm G uHi.isLt uLo.isLt]; exact hadj_lo
    let cLo : Fin C := ⟨W + uHi.val, by omega⟩
    let cHi : Fin C := ⟨W + uLo.val, by omega⟩
    let pLo : {z // z ∈ (rgcnMainInstance G k).graph.vertices} :=
      ⟨idPort n uLo.val uHi.val, idPort_mem_rgcnVertices G uLo.isLt uHi.isLt hadj_lo⟩
    let pHi : {z // z ∈ (rgcnMainInstance G k).graph.vertices} :=
      ⟨idPort n uHi.val uLo.val, idPort_mem_rgcnVertices G uHi.isLt uLo.isLt hadj_hi⟩
    have hpLo_span : (rgcnBotWallBase n : ℝ) - 1 < RG.height pLo ∧
        RG.height pLo < (rgcnTopLeafBase n : ℝ) := by
      change (rgcnBotWallBase n : ℝ) - 1 < (rgcnMainInstance G k).toHeight pLo ∧
        (rgcnMainInstance G k).toHeight pLo < (rgcnTopLeafBase n : ℝ)
      rw [rgcnMain_toHeight]
      have ⟨h1, h2⟩ := idPort_bounds uLo.isLt uHi.isLt
      have h1r : (rgcnBotWallBase n : ℝ) ≤ (pLo.val : ℝ) := by
        exact_mod_cast (le_trans hbo1 h1)
      have h2r : (pLo.val : ℝ) < (rgcnTopLeafBase n : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le h2 hbo3)
      exact ⟨by linarith, h2r⟩
    have hpHi_span : (rgcnBotWallBase n : ℝ) - 1 < RG.height pHi ∧
        RG.height pHi < (rgcnTopLeafBase n : ℝ) := by
      change (rgcnBotWallBase n : ℝ) - 1 < (rgcnMainInstance G k).toHeight pHi ∧
        (rgcnMainInstance G k).toHeight pHi < (rgcnTopLeafBase n : ℝ)
      rw [rgcnMain_toHeight]
      have ⟨h1, h2⟩ := idPort_bounds uHi.isLt uLo.isLt
      have h1r : (rgcnBotWallBase n : ℝ) ≤ (pHi.val : ℝ) := by
        exact_mod_cast (le_trans hbo1 h1)
      have h2r : (pHi.val : ℝ) < (rgcnTopLeafBase n : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le h2 hbo3)
      exact ⟨by linarith, h2r⟩
    have hy_lt_pLo : y_bot < RG.height pLo := by
      change y_bot < (rgcnMainInstance G k).toHeight pLo
      rw [rgcnMain_toHeight]
      have h2 := (idPort_bounds uLo.isLt uHi.isLt).1
      have hr : ((rgcnBotWallBase n + (2 * r_bot + 2) * n * C : ℕ) : ℝ) ≤ (pLo.val : ℝ) := by
        exact_mod_cast (le_trans hrbot_hi h2)
      dsimp only [y_bot]; linarith
    have hy_lt_pHi : y_bot < RG.height pHi := by
      change y_bot < (rgcnMainInstance G k).toHeight pHi
      rw [rgcnMain_toHeight]
      have h2 := (idPort_bounds uHi.isLt uLo.isLt).1
      have hr : ((rgcnBotWallBase n + (2 * r_bot + 2) * n * C : ℕ) : ℝ) ≤ (pHi.val : ℝ) := by
        exact_mod_cast (le_trans hrbot_hi h2)
      dsimp only [y_bot]; linarith
    have hwd_ne_lo : (w, d) ≠ (uLo, cLo) := fun h ↦ by
      have := congrArg Fin.val (Prod.mk.inj h).2; dsimp [cLo] at this; omega
    have hwd_ne_hi : (w, d) ≠ (uHi, cHi) := fun h ↦ by
      have := congrArg Fin.val (Prod.mk.inj h).2; dsimp [cHi] at this; omega
    have hcol_pLo : colX uLo cLo (RG.height pLo) = D.xPos pLo := by
      obtain ⟨j, hj⟩ := hcol_port (uLo, cLo) (by dsimp [cLo]; omega) (by dsimp [cLo]; omega)
        (by dsimp [cLo]; rw [show W + uHi.val - W = uHi.val by omega]; exact hadj_lo)
      have heq : (colCh (uLo, cLo)).vert j = pLo := Subtype.ext (by
        rw [hj]; dsimp [cLo, pLo]; rw [show W + uHi.val - W = uHi.val by omega])
      rw [← heq]; exact (colCh (uLo, cLo)).xFun_at_vert D j
    have hcol_pHi : colX uHi cHi (RG.height pHi) = D.xPos pHi := by
      obtain ⟨j, hj⟩ := hcol_port (uHi, cHi) (by dsimp [cHi]; omega) (by dsimp [cHi]; omega)
        (by dsimp [cHi]; rw [show W + uLo.val - W = uLo.val by omega]; exact hadj_hi)
      have heq : (colCh (uHi, cHi)).vert j = pHi := Subtype.ext (by
        rw [hj]; dsimp [cHi, pHi]; rw [show W + uLo.val - W = uLo.val by omega])
      rw [← heq]; exact (colCh (uHi, cHi)).xFun_at_vert D j
    have hne_pLo : colX w d (RG.height pLo) ≠ D.xPos pLo := by
      have hsp := hcol_span w d hpLo_span.1 hpLo_span.2
      refine (colCh (w, d)).xFun_ne_xPos_of_not_vert D hhinj (fun j h ↦ ?_) hsp.1 hsp.2
      have hi := hcol_idx (w, d) j
      rw [h] at hi
      have hne_u : uLo.val ≠ uHi.val := by rcases hu_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      change rgcnColIdx n (idPort n uLo.val uHi.val) = (w.val, d.val) at hi
      rw [rgcnColIdx_idPort uLo.isLt uHi.isLt hne_u] at hi
      have := (Prod.mk.inj hi).2; omega
    have hne_pHi : colX w d (RG.height pHi) ≠ D.xPos pHi := by
      have hsp := hcol_span w d hpHi_span.1 hpHi_span.2
      refine (colCh (w, d)).xFun_ne_xPos_of_not_vert D hhinj (fun j h ↦ ?_) hsp.1 hsp.2
      have hi := hcol_idx (w, d) j
      rw [h] at hi
      have hne_u : uHi.val ≠ uLo.val := by rcases hu_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      change rgcnColIdx n (idPort n uHi.val uLo.val) = (w.val, d.val) at hi
      rw [rgcnColIdx_idPort uHi.isLt uLo.isLt hne_u] at hi
      have := (Prod.mk.inj hi).2; omega
    -- 3-way case split at `pLo` and `pHi`!
    rcases lt_or_gt_of_ne hne_pLo with hcase1 | hgt_pLo
    · -- Case 1: `colX w d (h pLo) < D.xPos pLo = colX uLo cLo (h pLo)`.
      have hs1a :=
        hcol_span w d (hband_in_span y_bot hy_bot_mem).1 (hband_in_span y_bot hy_bot_mem).2
      have hs1b := hcol_span w d hpLo_span.1 hpLo_span.2
      have hs2a := hcol_span uLo cLo (hband_in_span y_bot hy_bot_mem).1
        (hband_in_span y_bot hy_bot_mem).2
      have hs2b := hcol_span uLo cLo hpLo_span.1 hpLo_span.2
      obtain ⟨i, j, y, _, hcross⟩ := (colCh (w, d)).exists_cross_of_swap D hhinj (colCh (uLo, cLo))
        (hcol_disj hwd_ne_lo) hy_lt_pLo hs1a.1.le hs1b.2.le hs2a.1.le hs2b.2.le
        (Or.inr ⟨hXlo, by
          change colX w d (RG.height pLo) < colX uLo cLo (RG.height pLo)
          rw [hcol_pLo]; exact hcase1⟩)
      refine ⟨s((colCh (w, d)).vert i.castSucc, (colCh (w, d)).vert i.succ),
        s((colCh (uLo, cLo)).vert j.castSucc, (colCh (uLo, cLo)).vert j.succ),
        ReebDrawing.mem_pairCrossingSet_iff.mpr (ReebDrawing.edgePairCrosses_of_crossesAt hcross),
        ⟨_, _, rfl, hcol_idx (w, d) i.castSucc, hcol_idx (w, d) i.succ⟩,
        ⟨_, _, rfl, ?_⟩⟩
      have h1 := hcol_idx (uLo, cLo) j.castSucc
      have h2 := hcol_idx (uLo, cLo) j.succ
      rcases hu_cases with ⟨hl, hh⟩ | ⟨hl, hh⟩
      · left; exact ⟨by simpa [cLo, hl, hh] using h1, by simpa [cLo, hl, hh] using h2⟩
      · right; left; exact ⟨by simpa [cLo, hl, hh] using h1, by simpa [cLo, hl, hh] using h2⟩
    · rcases lt_or_gt_of_ne hne_pHi with hlt_pHi | hcase2
      · -- Case 3: `D.xPos pLo < colX w d (h pLo)` AND `colX w d (h pHi) < D.xPos pHi` → bridge!
        let pA : {z // z ∈ (rgcnMainInstance G k).graph.vertices} :=
          ⟨idPort n a.val b.val, idPort_mem_rgcnVertices G a.isLt b.isLt hadj⟩
        let pB : {z // z ∈ (rgcnMainInstance G k).graph.vertices} :=
          ⟨idPort n b.val a.val, idPort_mem_rgcnVertices G b.isLt a.isLt
            (by rw [graphAdjIdx_symm G b.isLt a.isLt]; exact hadj)⟩
        have hbr_edge : (pA.val, pB.val) ∈ rgcnEdges G := by
          rw [rgcnEdges_mem_iff]; right; right; right; right; left
          exact ⟨a.val, a.isLt, b.val, b.isLt, hab, hadj, rfl, rfl⟩
        have hpA_lt_pB : RG.height pA < RG.height pB := by
          have hlt := (rgcnEdges_lt_and_mem hn hbr_edge).1
          change (rgcnMainInstance G k).toHeight pA < (rgcnMainInstance G k).toHeight pB
          rw [rgcnMain_toHeight, rgcnMain_toHeight]; exact_mod_cast hlt
        have hpA_adj_pB : RG.graph.Adj pA pB := by
          have hlt := (rgcnEdges_lt_and_mem hn hbr_edge).1
          change (rgcnMainInstance G k).graph.induced.Adj pA pB
          rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; exact ⟨by omega, Or.inl hbr_edge⟩
        let brCh : ReebMonotoneChain RG 1 :=
          { vert := fun i ↦ if i.val = 0 then pA else pB
            adj := fun i ↦ by fin_cases i; exact hpA_adj_pB
            height_lt := fun i ↦ by fin_cases i; exact hpA_lt_pB }
        have hbr_disj : ∀ i j, (colCh (w, d)).vert i ≠ brCh.vert j := by
          intro i j heq
          have hi := hcol_idx (w, d) i
          rw [heq] at hi
          fin_cases j
          · change rgcnColIdx n (idPort n a.val b.val) = (w.val, d.val) at hi
            rw [rgcnColIdx_idPort a.isLt b.isLt hab.ne] at hi
            have := (Prod.mk.inj hi).2; omega
          · change rgcnColIdx n (idPort n b.val a.val) = (w.val, d.val) at hi
            rw [rgcnColIdx_idPort b.isLt a.isLt hab.ne'] at hi
            have := (Prod.mk.inj hi).2; omega
        have hpA_sp : (rgcnBotWallBase n : ℝ) - 1 < RG.height pA ∧
            RG.height pA < (rgcnTopLeafBase n : ℝ) := by
          rcases hu_cases with ⟨hl, hh⟩ | ⟨hl, hh⟩
          · have : pA = pLo := Subtype.ext (by dsimp [pA, pLo]; rw [hl, hh])
            rw [this]; exact hpLo_span
          · have : pA = pHi := Subtype.ext (by dsimp [pA, pHi]; rw [hl, hh])
            rw [this]; exact hpHi_span
        have hpB_sp : (rgcnBotWallBase n : ℝ) - 1 < RG.height pB ∧
            RG.height pB < (rgcnTopLeafBase n : ℝ) := by
          rcases hu_cases with ⟨hl, hh⟩ | ⟨hl, hh⟩
          · have : pB = pHi := Subtype.ext (by dsimp [pB, pHi]; rw [hl, hh])
            rw [this]; exact hpHi_span
          · have : pB = pLo := Subtype.ext (by dsimp [pB, pLo]; rw [hl, hh])
            rw [this]; exact hpLo_span
        have hsw : (colX w d (RG.height pA) < brCh.xFun D (RG.height pA) ∧
            brCh.xFun D (RG.height pB) < colX w d (RG.height pB)) ∨
            (brCh.xFun D (RG.height pA) < colX w d (RG.height pA) ∧
            colX w d (RG.height pB) < brCh.xFun D (RG.height pB)) := by
          have hb0 : brCh.xFun D (RG.height pA) = D.xPos pA := brCh.xFun_at_vert D 0
          have hb1 : brCh.xFun D (RG.height pB) = D.xPos pB := brCh.xFun_at_vert D 1
          rw [hb0, hb1]
          rcases hu_cases with ⟨hl, hh⟩ | ⟨hl, hh⟩
          · have hA : pA = pLo := Subtype.ext (by dsimp [pA, pLo]; rw [hl, hh])
            have hB : pB = pHi := Subtype.ext (by dsimp [pB, pHi]; rw [hl, hh])
            rw [hA, hB]; exact Or.inr ⟨hgt_pLo, hlt_pHi⟩
          · have hA : pA = pHi := Subtype.ext (by dsimp [pA, pHi]; rw [hl, hh])
            have hB : pB = pLo := Subtype.ext (by dsimp [pB, pLo]; rw [hl, hh])
            rw [hA, hB]; exact Or.inl ⟨hlt_pHi, hgt_pLo⟩
        have hs1 := hcol_span w d hpA_sp.1 hpA_sp.2
        have hs2 := hcol_span w d hpB_sp.1 hpB_sp.2
        obtain ⟨i, j, y, _, hcross⟩ := (colCh (w, d)).exists_cross_of_swap D hhinj brCh
          hbr_disj hpA_lt_pB hs1.1.le hs2.2.le le_rfl le_rfl hsw
        fin_cases j
        have hbr_mem : s(s((colCh (w, d)).vert i.castSucc, (colCh (w, d)).vert i.succ),
            s(pA, pB)) ∈ D.pairCrossingSet :=
          ReebDrawing.mem_pairCrossingSet_iff.mpr (ReebDrawing.edgePairCrosses_of_crossesAt hcross)
        refine ⟨s((colCh (w, d)).vert i.castSucc, (colCh (w, d)).vert i.succ), s(pA, pB),
          hbr_mem,
          ⟨_, _, rfl, hcol_idx (w, d) i.castSucc, hcol_idx (w, d) i.succ⟩,
          ⟨pA, pB, rfl, Or.inr (Or.inr ⟨rgcnColIdx_idPort a.isLt b.isLt hab.ne,
            rgcnColIdx_idPort b.isLt a.isLt hab.ne'⟩)⟩⟩
      · -- Case 2: `D.xPos pHi = colX uHi cHi (h pHi) < colX w d (h pHi)`.
        have hs1a := hcol_span w d (hband_in_span y_bot hy_bot_mem).1
          (hband_in_span y_bot hy_bot_mem).2
        have hs1b := hcol_span w d hpHi_span.1 hpHi_span.2
        have hs2a := hcol_span uHi cHi (hband_in_span y_bot hy_bot_mem).1
          (hband_in_span y_bot hy_bot_mem).2
        have hs2b := hcol_span uHi cHi hpHi_span.1 hpHi_span.2
        obtain ⟨i, j, y, _, hcross⟩ := (colCh (w, d)).exists_cross_of_swap D hhinj
          (colCh (uHi, cHi)) (hcol_disj hwd_ne_hi) hy_lt_pHi hs1a.1.le hs1b.2.le hs2a.1.le hs2b.2.le
          (Or.inl ⟨hXhi, by
            change colX uHi cHi (RG.height pHi) < colX w d (RG.height pHi)
            rw [hcol_pHi]; exact hcase2⟩)
        refine ⟨s((colCh (w, d)).vert i.castSucc, (colCh (w, d)).vert i.succ),
          s((colCh (uHi, cHi)).vert j.castSucc, (colCh (uHi, cHi)).vert j.succ),
          ReebDrawing.mem_pairCrossingSet_iff.mpr (ReebDrawing.edgePairCrosses_of_crossesAt hcross),
          ⟨_, _, rfl, hcol_idx (w, d) i.castSucc, hcol_idx (w, d) i.succ⟩,
          ⟨_, _, rfl, ?_⟩⟩
        have h1 := hcol_idx (uHi, cHi) j.castSucc
        have h2 := hcol_idx (uHi, cHi) j.succ
        rcases hu_cases with ⟨hl, hh⟩ | ⟨hl, hh⟩
        · right; left; exact ⟨by simpa [cHi, hl, hh] using h1, by simpa [cHi, hl, hh] using h2⟩
        · left; exact ⟨by simpa [cHi, hl, hh] using h1, by simpa [cHi, hl, hh] using h2⟩
  -- Inject `S_pairs` into `D.pairCrossingSet`!
  have hS_le_pc : S_pairs.card ≤ D.pairCrossingCount := by
    let phi : S_pairs → Sym2 (Sym2 {z // z ∈ (rgcnMainInstance G k).graph.vertices}) :=
      fun t ↦
        let h := hpair_cross t.1 t.2
        s(h.choose, h.choose_spec.choose)
    have hphi_mem : ∀ t : S_pairs, phi t ∈ D.pairCrossingSet := fun t ↦
      (hpair_cross t.1 t.2).choose_spec.choose_spec.1
    have hphi_inj : Function.Injective phi := by
      intro t₁ t₂ heq
      have h1 := hpair_cross t₁.1 t₁.2
      have h2 := hpair_cross t₂.1 t₂.2
      obtain ⟨_, ⟨xP₁, yP₁, heP₁, hxP₁, hyP₁⟩, ⟨xG₁, yG₁, heG₁, hG₁⟩⟩ :=
        h1.choose_spec.choose_spec
      obtain ⟨_, ⟨xP₂, yP₂, heP₂, hxP₂, hyP₂⟩, ⟨xG₂, yG₂, heG₂, hG₂⟩⟩ :=
        h2.choose_spec.choose_spec
      have ht1 := t₁.2; have ht2 := t₂.2
      simp only [S_pairs, E_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        at ht1 ht2
      have hpure1 : t₁.1.2.2.val < W ∨ W + n ≤ t₁.1.2.2.val := ht1.2.1
      have hpure2 : t₂.1.2.2.val < W ∨ W + n ≤ t₂.1.2.2.val := ht2.2.1
      have hnot_cross_match : ∀ {eP eG : Sym2 {z // z ∈ (rgcnMainInstance G k).graph.vertices}}
          {w₁ a₂ b₂ : Fin n} {d₁ : Fin C}, (d₁.val < W ∨ W + n ≤ d₁.val) →
          (∃ x y, eP = s(x, y) ∧ rgcnColIdx n x.val = (w₁.val, d₁.val) ∧
            rgcnColIdx n y.val = (w₁.val, d₁.val)) →
          (∃ x y, eG = s(x, y) ∧
            ((rgcnColIdx n x.val = (a₂.val, W + b₂.val) ∧
              rgcnColIdx n y.val = (a₂.val, W + b₂.val)) ∨
             (rgcnColIdx n x.val = (b₂.val, W + a₂.val) ∧
              rgcnColIdx n y.val = (b₂.val, W + a₂.val)) ∨
             (rgcnColIdx n x.val = (a₂.val, W + b₂.val) ∧
              rgcnColIdx n y.val = (b₂.val, W + a₂.val)))) →
          eP ≠ eG := by
        rintro eP eG w₁ a₂ b₂ d₁ hp ⟨x, y, rfl, hx, hy⟩ ⟨x', y', rfl, hG⟩ hEq
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hG with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          · rw [hx] at h; have := (Prod.mk.inj h).2; have := a₂.isLt; have := b₂.isLt; omega
        · rcases hG with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          · rw [hy] at h; have := (Prod.mk.inj h).2; have := a₂.isLt; have := b₂.isLt; omega
      have hpe : s(h1.choose, h1.choose_spec.choose) = s(h2.choose, h2.choose_spec.choose) := heq
      rcases Sym2.eq_iff.mp hpe with ⟨heP_eq, heG_eq⟩ | ⟨hePG, _⟩
      · -- `eP₁ = eP₂` recovers `(w, d)`, and `eG₁ = eG₂` recovers `(a, b)`!
        have hwd_eq : t₁.1.2 = t₂.1.2 := by
          rw [heP₁, heP₂] at heP_eq
          rcases Sym2.eq_iff.mp heP_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h := hxP₁.symm.trans hxP₂
            rcases Prod.mk.inj h with ⟨hw, hd⟩; exact Prod.ext (Fin.ext hw) (Fin.ext hd)
          · have h := hxP₁.symm.trans hyP₂
            rcases Prod.mk.inj h with ⟨hw, hd⟩; exact Prod.ext (Fin.ext hw) (Fin.ext hd)
        have hab_eq : t₁.1.1 = t₂.1.1 := by
          rw [heG₁, heG₂] at heG_eq
          have hpair_rec : ∀ {u₁ v₁ u₂ v₂ : ℕ},
              (u₁, W + v₁) = (u₂, W + v₂) → u₁ = u₂ ∧ v₁ = v₂ := by
            intro u₁ v₁ u₂ v₂ h; rcases Prod.mk.inj h with ⟨h1', h2'⟩; exact ⟨h1', by omega⟩
          have hab1 := ht1.1.1; have hab2 := ht2.1.1
          rcases Sym2.eq_iff.mp heG_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hG₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
              rcases hG₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            all_goals
              have ha := hpair_rec (h1a.symm.trans h2a)
              have hb := hpair_rec (h1b.symm.trans h2b)
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          · rcases hG₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
              rcases hG₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            all_goals
              have ha := hpair_rec (h1a.symm.trans h2b)
              have hb := hpair_rec (h1b.symm.trans h2a)
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        exact Subtype.ext (Prod.ext hab_eq hwd_eq)
      · exact absurd hePG (hnot_cross_match hpure1 ⟨xP₁, yP₁, heP₁, hxP₁, hyP₁⟩
          ⟨xG₂, yG₂, heG₂, hG₂⟩)
    rw [ReebDrawing.pairCrossingCount_eq_ncard]
    have himg : (Set.range phi) ⊆ D.pairCrossingSet := by
      rintro _ ⟨t, rfl⟩; exact hphi_mem t
    calc S_pairs.card
        = Fintype.card S_pairs := (Fintype.card_coe S_pairs).symm
      _ = (Set.range phi).ncard := by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ hphi_inj, Set.ncard_univ,
            Nat.card_eq_fintype_card]
      _ ≤ D.pairCrossingSet.ncard := Set.ncard_le_ncard himg (Set.toFinite _)
  -- Step 7: Compute `S_pairs.card = 2 * W * olaCost G.induced f_G` and conclude `olaCost ≤ k`!
  have hcardG : Fintype.card {v // v ∈ G.vertices} = n :=
    (Fintype.card_congr G.vertexEquiv.symm).trans (Fintype.card_fin _)
  let fG : {v // v ∈ G.vertices} ≃ Fin (Fintype.card {v // v ∈ G.vertices}) :=
    (G.vertexEquiv.symm.trans f).trans (finCongr hcardG.symm)
  have hS_pairs_eq : S_pairs.card = 2 * W * olaCost G.induced fG := by
    have hcard_sigma : S_pairs.card =
        ∑ e ∈ E_lt,
          (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin C))).filter fun p ↦
            let uLo := if (f e.1).val < (f e.2).val then e.1 else e.2
            let uHi := if (f e.1).val < (f e.2).val then e.2 else e.1
            (p.2.val < W ∨ W + n ≤ p.2.val) ∧
            X uLo ⟨W + uHi.val, by omega⟩ < X p.1 p.2 ∧
            X p.1 p.2 < X uHi ⟨W + uLo.val, by omega⟩).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun t _ ↦ ⟨t.1, t.2⟩) ?_ ?_ ?_
      · intro t ht
        simp only [S_pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and]
        exact ⟨ht.1.1, ht.2⟩
      · intro t₁ _ t₂ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨e, p⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at h
        refine ⟨(e, p), ?_, rfl⟩
        simp only [S_pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact h
    rw [hcard_sigma]
    have hterm : ∀ e ∈ E_lt,
        (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin C))).filter fun p ↦
          let uLo := if (f e.1).val < (f e.2).val then e.1 else e.2
          let uHi := if (f e.1).val < (f e.2).val then e.2 else e.1
          (p.2.val < W ∨ W + n ≤ p.2.val) ∧
          X uLo ⟨W + uHi.val, by omega⟩ < X p.1 p.2 ∧
          X p.1 p.2 < X uHi ⟨W + uLo.val, by omega⟩).card =
        2 * W * Nat.dist (f e.1).val (f e.2).val := by
      intro ⟨a, b⟩ he
      simp only [E_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
      have hne_f : (f a).val ≠ (f b).val := fun h ↦ by
        have := congrArg Fin.val (f.injective (Fin.ext h)); omega
      rcases lt_or_gt_of_ne hne_f with hlt | hgt
      · simp only [hlt, ↓reduceIte]
        rw [card_pure_cols_between_general hn f X hmono_or_anti hf_sep hlt]
        congr 1; simp [Nat.dist]; omega
      · simp only [not_lt.mpr hgt.le, ↓reduceIte]
        rw [card_pure_cols_between_general hn f X hmono_or_anti hf_sep hgt]
        congr 1; simp [Nat.dist]; omega
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    -- Show `∑ e ∈ E_lt, Nat.dist (f e.1) (f e.2) = olaCost G.induced fG`.
    have h2 := two_mul_olaCost G.induced fG
    have hrew : (∑ u : {v // v ∈ G.vertices}, ∑ v : {v // v ∈ G.vertices},
        if G.induced.Adj u v then Nat.dist (fG u).val (fG v).val else 0) =
        ∑ a : Fin n, ∑ b : Fin n,
          if graphAdjIdx G a.val b.val = true then Nat.dist (f a).val (f b).val else 0 := by
      rw [Fintype.sum_equiv G.vertexEquiv.symm _
        (fun a ↦ ∑ b : Fin n, if graphAdjIdx G a.val b.val = true then
          Nat.dist (f a).val (f b).val else 0) (fun u ↦ ?_)]
      rw [Fintype.sum_equiv G.vertexEquiv.symm _
        (fun b ↦ if graphAdjIdx G (G.vertexEquiv.symm u).val b.val = true then
          Nat.dist (f (G.vertexEquiv.symm u)).val (f b).val else 0) (fun v ↦ ?_)]
      have hadj : G.induced.Adj u v ↔
          graphAdjIdx G (G.vertexEquiv.symm u).val (G.vertexEquiv.symm v).val = true := by
        rw [graphAdjIdx_eq_true_iff G (G.vertexEquiv.symm u).isLt (G.vertexEquiv.symm v).isLt]
        simp
      have hd1 : (fG u).val = (f (G.vertexEquiv.symm u)).val := by simp [fG]
      have hd2 : (fG v).val = (f (G.vertexEquiv.symm v)).val := by simp [fG]
      simp only [hadj, hd1, hd2]
    rw [hrew] at h2
    let E_gt : Finset (Fin n × Fin n) :=
      ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        fun p ↦ p.2.val < p.1.val ∧ graphAdjIdx G p.1.val p.2.val = true
    have hdisj : Disjoint E_lt E_gt := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp [E_lt, E_gt] at h1 h2; omega
    have htot : (∑ a : Fin n, ∑ b : Fin n,
        if graphAdjIdx G a.val b.val = true then Nat.dist (f a).val (f b).val else 0) =
        (∑ p ∈ E_lt, Nat.dist (f p.1).val (f p.2).val) +
        (∑ p ∈ E_gt, Nat.dist (f p.1).val (f p.2).val) := by
      rw [← Finset.sum_product', ← Finset.sum_union hdisj, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext ⟨a, b⟩
      simp only [E_lt, E_gt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_union]
      constructor
      · intro hadj
        have hne : a.val ≠ b.val := graphAdjIdx_ne_of_eq_true hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, hadj⟩
        · exact Or.inr ⟨hgt, hadj⟩
      · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
    have hsym : (∑ p ∈ E_gt, Nat.dist (f p.1).val (f p.2).val) =
        ∑ p ∈ E_lt, Nat.dist (f p.1).val (f p.2).val := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ h
        simp only [E_gt, E_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          at h ⊢
        exact ⟨h.1, by rw [graphAdjIdx_symm G b.isLt a.isLt]; exact h.2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
      · intro ⟨a, b⟩ h
        simp only [E_lt, E_gt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          at h ⊢
        exact ⟨(b, a), ⟨h.1, by rw [graphAdjIdx_symm G b.isLt a.isLt]; exact h.2⟩, rfl⟩
      · intro ⟨a, b⟩ _; exact Nat.dist_comm _ _
    omega
  have hpc_le_k' : D.pairCrossingCount ≤ k' := by
    have hle := le_trans (ReebDrawing.pairCrossingCount_le_crossingCount D) hD_le
    exact Nat.cast_le.mp hle
  have hcost_le : olaCost G.induced fG ≤ k := by
    have h1 : 2 * W * olaCost G.induced fG ≤ 2 * W * k + n * n * n * n := by
      rw [← hS_pairs_eq]; exact le_trans hS_le_pc hpc_le_k'
    have hW_gt : n * n * n * n < 2 * W := by dsimp only [W]; rw [rgcnW_eq]; omega
    by_contra hgt; push Not at hgt
    have h2 : 2 * W * (k + 1) ≤ 2 * W * olaCost G.induced fG :=
      Nat.mul_le_mul_left (2 * W) hgt
    have : 2 * W * (k + 1) = 2 * W * k + 2 * W := by ring
    omega
  rw [mem_OLA_iff]
  exact ⟨fG, hcost_le⟩

/-! ### Complete Correctness and NP-Hardness (`thm:NP-hardness`, `main.tex:548-552`) -/

/-- Helper: if `G.induced` has no edges, then `⟨G, k⟩ ∈ OLA` for every `k`. -/
private theorem ola_of_no_edges (G : Cslib.Complexity.Graph) (k : ℕ)
    (hno : ∀ u v : {v // v ∈ G.vertices}, ¬ G.induced.Adj u v) : ⟨G, k⟩ ∈ OLA := by
  classical
  rw [mem_OLA_iff]
  have hcard : Fintype.card {v // v ∈ G.vertices} = G.distinctVertices.length :=
    (Fintype.card_congr G.vertexEquiv.symm).trans (Fintype.card_fin _)
  let f : {v // v ∈ G.vertices} ≃ Fin (Fintype.card {v // v ∈ G.vertices}) :=
    G.vertexEquiv.symm.trans (finCongr hcard.symm)
  refine ⟨f, ?_⟩
  have h2 := two_mul_olaCost G.induced f
  have hzero : (∑ u : {v // v ∈ G.vertices}, ∑ v : {v // v ∈ G.vertices},
      if G.induced.Adj u v then Nat.dist (f u).val (f v).val else 0) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    simp only [hno u v, ↓reduceIte]
  rw [hzero] at h2
  change olaCost G.induced f ≤ k
  omega

/-- Helper: any finite graph with `≤ 1` distinct vertex has `olaCost = 0`. -/
private theorem ola_of_le_one (G : Cslib.Complexity.Graph) (k : ℕ)
    (hn : G.distinctVertices.length ≤ 1) : ⟨G, k⟩ ∈ OLA :=
  ola_of_no_edges G k fun u v hadj ↦ hadj.ne <| G.vertexEquiv.symm.injective <| Fin.ext (by
    have hu := (G.vertexEquiv.symm u).isLt
    have hv := (G.vertexEquiv.symm v).isLt
    omega)

/-- Helper: every `n`-vertex graph has `olaCost ≤ n^3`. -/
private theorem ola_of_cube_le (G : Cslib.Complexity.Graph) (k : ℕ)
    (hk : G.distinctVertices.length * G.distinctVertices.length * G.distinctVertices.length ≤ k) :
    ⟨G, k⟩ ∈ OLA := by
  classical
  rw [mem_OLA_iff]
  let n := G.distinctVertices.length
  have hcard : Fintype.card {v // v ∈ G.vertices} = n :=
    (Fintype.card_congr G.vertexEquiv.symm).trans (Fintype.card_fin _)
  let f : {v // v ∈ G.vertices} ≃ Fin (Fintype.card {v // v ∈ G.vertices}) :=
    G.vertexEquiv.symm.trans (finCongr hcard.symm)
  refine ⟨f, ?_⟩
  have h2 := two_mul_olaCost G.induced f
  have hle : (∑ u : {v // v ∈ G.vertices}, ∑ v : {v // v ∈ G.vertices},
      if G.induced.Adj u v then Nat.dist (f u).val (f v).val else 0) ≤ n * n * n := by
    calc (∑ u : {v // v ∈ G.vertices}, ∑ v : {v // v ∈ G.vertices},
          if G.induced.Adj u v then Nat.dist (f u).val (f v).val else 0)
        ≤ ∑ _u : {v // v ∈ G.vertices}, ∑ _v : {v // v ∈ G.vertices}, n := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          split_ifs
          · have hu : (f u).val < n := by rw [← hcard]; exact (f u).isLt
            have hv : (f v).val < n := by rw [← hcard]; exact (f v).isLt
            simp only [Nat.dist]; omega
          · exact Nat.zero_le _
      _ = n * n * n := by
          simp [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_assoc]
  have hle' : 2 * olaCost G.induced f ≤
      G.distinctVertices.length * G.distinctVertices.length * G.distinctVertices.length :=
    h2.symm ▸ hle
  change olaCost G.induced f ≤ k
  omega

/-- **Correctness of `olaToRGCN`**: `x ∈ OLA ↔ olaToRGCN x ∈ RGCN`. -/
theorem olaToRGCN_mem_iff (x : OLAInstance) : x ∈ OLA ↔ olaToRGCN x ∈ RGCN := by
  rcases x with ⟨G, k⟩
  by_cases hn1 : G.distinctVertices.length ≤ 1
  · have hred : olaToRGCN ⟨G, k⟩ = rgcnYesInstance := by
      rw [olaToRGCN_eq]; simp only [hn1, ↓reduceIte]
    rw [hred]
    exact ⟨fun _ ↦ rgcnYesInstance_mem, fun _ ↦ ola_of_le_one G k hn1⟩
  · have hn2 : 2 ≤ G.distinctVertices.length := by omega
    by_cases hcube :
        G.distinctVertices.length * G.distinctVertices.length * G.distinctVertices.length ≤ k
    · have hred : olaToRGCN ⟨G, k⟩ = rgcnYesInstance := by
        rw [olaToRGCN_eq]; simp only [hn1, hcube, ↓reduceIte]
      rw [hred]
      exact ⟨fun _ ↦ rgcnYesInstance_mem, fun _ ↦ ola_of_cube_le G k hcube⟩
    · have hk_lt :
          k < G.distinctVertices.length * G.distinctVertices.length * G.distinctVertices.length :=
        by omega
      by_cases hk0 : k = 0
      · by_cases hedge : graphHasEdge G = true
        · have hred : olaToRGCN ⟨G, k⟩ = rgcnNoInstance := by
            rw [olaToRGCN_eq]
            simp only [hn1, hcube, ↓reduceIte]
            simp only [hk0, beq_self_eq_true, hedge, ↓reduceIte]
          rw [hred]
          refine ⟨fun h ↦ absurd ?_ rgcnNoInstance_not_mem, fun h ↦ absurd h rgcnNoInstance_not_mem⟩
          exfalso
          rw [mem_OLA_iff] at h
          obtain ⟨f, hf⟩ := h
          obtain ⟨u, v, hadj⟩ := (graphHasEdge_eq_true_iff G).mp hedge
          have h2 := two_mul_olaCost G.induced f
          have hne_f : (f u).val ≠ (f v).val := fun h' ↦ hadj.ne (f.injective (Fin.ext h'))
          have hdist : 1 ≤ Nat.dist (f u).val (f v).val := by simp [Nat.dist]; omega
          have hge1 : 1 ≤ ∑ a : {z // z ∈ G.vertices}, ∑ b : {z // z ∈ G.vertices},
              if G.induced.Adj a b then Nat.dist (f a).val (f b).val else 0 := by
            have hinner : Nat.dist (f u).val (f v).val ≤
                ∑ b : {z // z ∈ G.vertices},
                  if G.induced.Adj u b then Nat.dist (f u).val (f b).val else 0 := by
              have hle := Finset.single_le_sum (f := fun b ↦
                if G.induced.Adj u b then Nat.dist (f u).val (f b).val else 0)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
              simp only [hadj, ↓reduceIte] at hle; exact hle
            have houter := Finset.single_le_sum (f := fun a ↦
              ∑ b : {z // z ∈ G.vertices},
                if G.induced.Adj a b then Nat.dist (f a).val (f b).val else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
            omega
          have : olaCost G.induced f = 0 := by change olaCost G.induced f ≤ k at hf; omega
          omega
        · have hred : olaToRGCN ⟨G, k⟩ = rgcnYesInstance := by
            rw [olaToRGCN_eq]
            simp only [hn1, hcube, ↓reduceIte]
            simp only [hk0, beq_self_eq_true, hedge, Bool.false_eq_true, ↓reduceIte]
          rw [hred]
          exact ⟨fun _ ↦ rgcnYesInstance_mem, fun _ ↦ ola_of_no_edges G k fun u v hadj ↦
            hedge ((graphHasEdge_eq_true_iff G).mpr ⟨u, v, hadj⟩)⟩
      · have hbeq0 : (k == 0) = false := beq_false_of_ne hk0
        have hred : olaToRGCN ⟨G, k⟩ = rgcnMainInstance G k := by
          rw [olaToRGCN_eq]
          simp only [hn1, hcube, hbeq0, Bool.false_eq_true, ↓reduceIte]
        rw [hred]
        exact ⟨ola_implies_rgcn hn2, rgcn_implies_ola hn2 hk_lt⟩

/-- `OLA` reduces in polynomial time to `RGCN` (`main.tex:604-688`). -/
theorem polyTimeReducible_OLA_RGCN :
    PolyTimeReducible encOLA encRGCN OLA RGCN :=
  ⟨olaToRGCN, computableInPolyTime_olaToRGCN, olaToRGCN_mem_iff⟩

/-- **Theorem `thm:NP-hardness` (`main.tex:548-552`)**: computing the crossing number of a generic
Reeb graph (`RGCN`) is `NP`-hard, proved unconditionally under standard Lean axioms via
polynomial-time reduction from Optimal Linear Arrangement (`ola_npHard`). -/
theorem rgcn_npHard : NPHard encRGCN RGCN :=
  ola_npHard.trans polyTimeReducible_OLA_RGCN

end

end Papers.arxiv_2504_21329
