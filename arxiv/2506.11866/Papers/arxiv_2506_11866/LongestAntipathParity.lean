module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Grzesik, Marek Skrzypczyk,
   "Antidirected paths in oriented graphs", arXiv:2506.11866, https://arxiv.org/abs/2506.11866.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11866.AntipathSeq
public import Papers.arxiv_2506_11866.DoubleCoverTransfer

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity of Longest Antipaths (Klimošová–Stein Lemma 8)

This module formalizes Lemma 8 of `arXiv:2506.11866` ("Antidirected paths in
oriented graphs", originally due to Klimošová–Stein) under standard Lean axioms: for every integer
`k ≥ 1`, any finite oriented graph `G` with `(k : ℝ) / 2 ≤ minPseudoSemidegree G` whose longest
antipath has length `m < k` satisfies `Odd m`.

## Main declarations

- `Papers.arxiv_2506_11866.odd_length_of_hasLongestAntipathOfLength`

## Source correspondence

- `new_main.tex`:
  - Section 2, Lemma 8: `odd_length_of_hasLongestAntipathOfLength`.

## Formalization Notes

None.
-/

public section

open Finset Function Digraph

namespace Papers.arxiv_2506_11866

section EvenAntipathParity

/-- Given `B : AntipathSeq H (2 * t)`, `w ∉ range B`, `H.Adj w (B ⟨2 * t, _⟩)`, and
`H.Adj (B 0) (B ⟨2 * t, _⟩)`, constructs `w → B (2t) ← B 0 → B 1 ← ... ← B (2t - 1)` of length
`2 * t + 1`. -/
private theorem containsSome_succ_of_adj_last_and_zero_to_last {V : Type*} {H : Digraph V}
    {t : ℕ} (B : AntipathSeq H (2 * t)) {w : V} (hw : w ∉ Set.range B)
    (hw_last : H.Adj w (B ⟨2 * t, by omega⟩))
    (h0_last : H.Adj (B 0) (B ⟨2 * t, by omega⟩)) :
    ContainsSomeAntipathOfLength H (2 * t + 1) := by
  let g : Fin (2 * t + 2) → V := fun r ↦
    if hr0 : r.val = 0 then w
    else if hr1 : r.val = 1 then B ⟨2 * t, by omega⟩
    else B ⟨r.val - 2, by have := r.isLt; omega⟩
  have hg_inj : Injective g := by
    intro r₁ r₂ hr
    dsimp only [g] at hr
    by_cases h10 : r₁.val = 0 <;> by_cases h20 : r₂.val = 0
    · ext; omega
    · by_cases h21 : r₂.val = 1
      · split_ifs at hr; exact absurd ⟨_, hr.symm⟩ hw
      · split_ifs at hr; exact absurd ⟨_, hr.symm⟩ hw
    · by_cases h11 : r₁.val = 1
      · split_ifs at hr; exact absurd ⟨_, hr⟩ hw
      · split_ifs at hr; exact absurd ⟨_, hr⟩ hw
    · by_cases h11 : r₁.val = 1 <;> by_cases h21 : r₂.val = 1
      · ext; omega
      · simp only [h11, h20, h21, ↓reduceDIte] at hr
        have heq := congrArg Fin.val (B.inj hr)
        dsimp only at heq; ext; have := r₂.isLt; omega
      · simp only [h10, h11, h21, ↓reduceDIte] at hr
        have heq := congrArg Fin.val (B.inj hr)
        dsimp only at heq; ext; have := r₁.isLt; omega
      · simp only [h10, h11, h20, h21, ↓reduceDIte] at hr
        have heq := congrArg Fin.val (B.inj hr)
        dsimp only at heq; ext; omega
  let f : (antipath true (2 * t + 1)).Copy H :=
    { toHom :=
        { toFun := g
          map_rel' := fun {i j} hij ↦ by
            rw [antipath_def, Digraph.orientedPath_adj] at hij
            rcases hij with ⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩
            · have hev : i.val % 2 = 0 := by
                by_contra hodd; simp [antipathDirs_apply, hodd] at hd
              rcases eq_or_ne i.val 0 with hi0 | hipos
              · have hj1 : j.val = 1 := by omega
                dsimp only [g]
                simp only [hi0, hj1, ↓reduceDIte]
                exact hw_last
              · have hi1 : i.val ≠ 1 := by omega
                have hj0 : j.val ≠ 0 := by omega
                have hj1 : j.val ≠ 1 := by omega
                dsimp only [g]
                simp only [hipos, hi1, hj0, hj1, ↓reduceDIte]
                have hi2 : i.val - 2 < 2 * t := by omega
                have hstep := B.adj_step ⟨i.val - 2, hi2⟩
                have hpar : (i.val - 2) % 2 = 0 := by omega
                simp only [hpar, ↓reduceIte] at hstep
                have hc : (⟨i.val - 2, hi2⟩ : Fin (2 * t)).castSucc =
                    ⟨i.val - 2, by have := i.isLt; omega⟩ := by ext; rfl
                have hs : (⟨i.val - 2, hi2⟩ : Fin (2 * t)).succ =
                    ⟨j.val - 2, by have := j.isLt; omega⟩ := by ext; dsimp; omega
                rwa [hc, hs] at hstep
            · have hodd : j.val % 2 ≠ 0 := by
                intro hev; simp [antipathDirs_apply, hev] at hd
              rcases eq_or_ne j.val 1 with hj1 | hjne1
              · have hi2 : i.val = 2 := by omega
                have hi0 : i.val ≠ 0 := by omega
                have hi1 : i.val ≠ 1 := by omega
                dsimp only [g]
                simp only [hi0, hi1, hj1, ↓reduceDIte]
                have hidx : (⟨i.val - 2, by have := i.isLt; omega⟩ : Fin (2 * t + 1)) = 0 := by
                  ext; dsimp; omega
                rw [hidx]
                exact h0_last
              · have hj0 : j.val ≠ 0 := by omega
                have hi0 : i.val ≠ 0 := by omega
                have hi1 : i.val ≠ 1 := by omega
                dsimp only [g]
                simp only [hi0, hi1, hj0, hjne1, ↓reduceDIte]
                have hj2 : j.val - 2 < 2 * t := by omega
                have hstep := B.adj_step ⟨j.val - 2, hj2⟩
                have hpar : ¬ (j.val - 2) % 2 = 0 := by omega
                simp only [hpar, ↓reduceIte] at hstep
                have hc : (⟨j.val - 2, hj2⟩ : Fin (2 * t)).castSucc =
                    ⟨j.val - 2, by have := j.isLt; omega⟩ := by ext; rfl
                have hs : (⟨j.val - 2, hj2⟩ : Fin (2 * t)).succ =
                    ⟨i.val - 2, by have := i.isLt; omega⟩ := by ext; dsimp; omega
                rwa [hc, hs] at hstep }
      injective' := hg_inj }
  exact ⟨true, ⟨f⟩⟩

/-- Given `B : AntipathSeq H (2 * t)`, `w ∉ Set.range B`, `H.Adj w (B 0)`, and
`H.Adj (B ⟨2 * t, _⟩) (B 0)`, constructs `w → B 0 ← B (2t) → B (2t - 1) ← ... ← B 1` of
length `2 * t + 1`. -/
private theorem containsSome_succ_of_adj_zero_and_last_to_zero {V : Type*} {H : Digraph V}
    {t : ℕ} (B : AntipathSeq H (2 * t)) {w : V} (hw : w ∉ Set.range B)
    (hw_zero : H.Adj w (B 0)) (hlast_zero : H.Adj (B ⟨2 * t, by omega⟩) (B 0)) :
    ContainsSomeAntipathOfLength H (2 * t + 1) := by
  let g : Fin (2 * t + 2) → V := fun r ↦
    if hr0 : r.val = 0 then w
    else if hr1 : r.val = 1 then B 0
    else B ⟨2 * t + 2 - r.val, by have := r.isLt; omega⟩
  have hg_inj : Injective g := by
    intro r₁ r₂ hr
    dsimp only [g] at hr
    by_cases h10 : r₁.val = 0 <;> by_cases h20 : r₂.val = 0
    · ext; omega
    · by_cases h21 : r₂.val = 1
      · split_ifs at hr; exact absurd ⟨_, hr.symm⟩ hw
      · split_ifs at hr; exact absurd ⟨_, hr.symm⟩ hw
    · by_cases h11 : r₁.val = 1
      · split_ifs at hr; exact absurd ⟨_, hr⟩ hw
      · split_ifs at hr; exact absurd ⟨_, hr⟩ hw
    · by_cases h11 : r₁.val = 1 <;> by_cases h21 : r₂.val = 1
      · ext; omega
      · simp only [h11, h20, h21, ↓reduceDIte] at hr
        have heq := congrArg Fin.val (B.inj hr)
        have hlt : 2 * t + 2 - r₂.val < 2 * t + 1 := by have := r₂.isLt; omega
        change 0 = 2 * t + 2 - r₂.val at heq; exfalso; omega
      · simp only [h10, h11, h21, ↓reduceDIte] at hr
        have heq := congrArg Fin.val (B.inj hr)
        have hlt : 2 * t + 2 - r₁.val < 2 * t + 1 := by have := r₁.isLt; omega
        change 2 * t + 2 - r₁.val = 0 at heq; exfalso; omega
      · simp only [h10, h11, h20, h21, ↓reduceDIte] at hr
        have heq := congrArg Fin.val (B.inj hr)
        dsimp only at heq; ext; have := r₁.isLt; have := r₂.isLt; omega
  let f : (antipath true (2 * t + 1)).Copy H :=
    { toHom :=
        { toFun := g
          map_rel' := fun {i j} hij ↦ by
            rw [antipath_def, Digraph.orientedPath_adj] at hij
            rcases hij with ⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩
            · have hev : i.val % 2 = 0 := by
                by_contra hodd; simp [antipathDirs_apply, hodd] at hd
              rcases eq_or_ne i.val 0 with hi0 | hipos
              · have hj1 : j.val = 1 := by omega
                dsimp only [g]
                simp only [hi0, hj1, ↓reduceDIte]
                exact hw_zero
              · have hi1 : i.val ≠ 1 := by omega
                have hj0 : j.val ≠ 0 := by omega
                have hj1 : j.val ≠ 1 := by omega
                dsimp only [g]
                simp only [hipos, hi1, hj0, hj1, ↓reduceDIte]
                have hj_lt : 2 * t + 2 - j.val < 2 * t := by omega
                have hstep := B.adj_step ⟨2 * t + 2 - j.val, hj_lt⟩
                have hpar : ¬ (2 * t + 2 - j.val) % 2 = 0 := by omega
                simp only [hpar, ↓reduceIte] at hstep
                have hc : (⟨2 * t + 2 - j.val, hj_lt⟩ : Fin (2 * t)).castSucc =
                    ⟨2 * t + 2 - j.val, by have := j.isLt; omega⟩ := by ext; rfl
                have hs : (⟨2 * t + 2 - j.val, hj_lt⟩ : Fin (2 * t)).succ =
                    ⟨2 * t + 2 - i.val, by have := i.isLt; omega⟩ := by ext; dsimp; omega
                rwa [hc, hs] at hstep
            · have hodd : j.val % 2 ≠ 0 := by
                intro hev; simp [antipathDirs_apply, hev] at hd
              rcases eq_or_ne j.val 1 with hj1 | hjne1
              · have hi2 : i.val = 2 := by omega
                have hi0 : i.val ≠ 0 := by omega
                have hi1 : i.val ≠ 1 := by omega
                dsimp only [g]
                simp only [hi0, hi1, hj1, ↓reduceDIte]
                have hidx : (⟨2 * t + 2 - i.val, by have := i.isLt; omega⟩ : Fin (2 * t + 1)) =
                    ⟨2 * t, by omega⟩ := by ext; dsimp; omega
                rw [hidx]
                exact hlast_zero
              · have hj0 : j.val ≠ 0 := by omega
                have hi0 : i.val ≠ 0 := by omega
                have hi1 : i.val ≠ 1 := by omega
                dsimp only [g]
                simp only [hi0, hi1, hj0, hjne1, ↓reduceDIte]
                have hi_lt : 2 * t + 2 - i.val < 2 * t := by omega
                have hstep := B.adj_step ⟨2 * t + 2 - i.val, hi_lt⟩
                have hpar : (2 * t + 2 - i.val) % 2 = 0 := by omega
                simp only [hpar, ↓reduceIte] at hstep
                have hc : (⟨2 * t + 2 - i.val, hi_lt⟩ : Fin (2 * t)).castSucc =
                    ⟨2 * t + 2 - i.val, by have := i.isLt; omega⟩ := by ext; rfl
                have hs : (⟨2 * t + 2 - i.val, hi_lt⟩ : Fin (2 * t)).succ =
                    ⟨2 * t + 2 - j.val, by have := j.isLt; omega⟩ := by ext; dsimp; omega
                rwa [hc, hs] at hstep }
      injective' := hg_inj }
  exact ⟨true, ⟨f⟩⟩

/-- **Klimošová–Stein parity lemma for longest antipaths** (Lemma 8):
for any finite oriented digraph `G` with `(k : ℝ) / 2 ≤ (minPseudoSemidegree G : ℝ)` having a
longest antipath of length `m < k` (in particular `k ≥ 1`), we have `Odd m`. -/
theorem odd_length_of_hasLongestAntipathOfLength {V : Type*} [Fintype V] {G : Digraph V}
    {k m : ℕ} (hG : G.IsOriented) (hpd : (k : ℝ) / 2 ≤ (minPseudoSemidegree G : ℝ))
    (hlong : HasLongestAntipathOfLength G m) (hm : m < k) : Odd m := by
  classical
  by_contra hnot_odd
  have heven : Even m := Nat.not_odd_iff_even.mp hnot_odd
  have hG_ne : G ≠ ⊥ := by
    intro hbot
    rw [hbot, minPseudoSemidegree_bot] at hpd
    have hk_pos_nat : 0 < k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
    linarith
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    have h1 := containsSome_one_of_isOriented_ne_bot hG hG_ne
    exact hlong.2 1 (by omega) h1
  obtain ⟨t, ht_eq⟩ := heven
  have ht_mul : m = 2 * t := by omega
  subst ht_mul
  have ht : 1 ≤ t := by omega
  have hpd_ge : t + 1 ≤ minPseudoSemidegree G := by
    have h2 : 2 * t + 1 ≤ k := by omega
    have hcast : ((2 * t + 1 : ℕ) : ℝ) / 2 ≤ (minPseudoSemidegree G : ℝ) :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num)) hpd
    have hreal : (t : ℝ) + 1 / 2 ≤ (minPseudoSemidegree G : ℝ) := by
      push_cast at hcast; linarith
    have hnat : (t : ℝ) < (minPseudoSemidegree G : ℝ) := by linarith
    exact_mod_cast hnat
  let H0 := doubleCover G
  have hH0_orient : H0.IsOriented := isOriented_doubleCover hG
  have hH0_deg : t + 1 ≤ H0.minSemidegree := by
    simpa [H0, minSemidegree_doubleCover] using hpd_ge
  have hH0_long : HasLongestAntipathOfLength H0 (2 * t) :=
    (hasLongestAntipathOfLength_doubleCover_iff (by omega)).mpr hlong
  obtain ⟨b0, ⟨f0⟩⟩ := hH0_long.1
  suffices hmain : ∀ (W : Type _) [Fintype W] (H : Digraph W),
      H.IsOriented → t + 1 ≤ H.minSemidegree → HasLongestAntipathOfLength H (2 * t) →
      AntipathSeq H (2 * t) → False by
    cases b0
    · exact hmain _ H0.reverse (Digraph.isOriented_reverse_iff.mpr hH0_orient)
        (by simpa using hH0_deg)
        ((hasLongestAntipathOfLength_reverse_iff (G := H0) (m := 2 * t)).mpr hH0_long)
        (AntipathSeq.ofCopyFalseReverse f0)
    · exact hmain _ H0 hH0_orient hH0_deg hH0_long (AntipathSeq.ofCopyTrue f0)
  intro W _ H hH_or hH_deg hH_long A
  have no_out_ext : ∀ (B : AntipathSeq H (2 * t)), Set.range B = Set.range A →
      ∀ w ∉ Set.range A, ¬ H.Adj (B 0) w ∧ ¬ H.Adj (B ⟨2 * t, by omega⟩) w := by
    intro B hrange w hw
    have hwB : w ∉ Set.range B := hrange ▸ hw
    refine ⟨fun hadj ↦ hH_long.2 (2 * t + 1) (by omega) (B.containsSome_succ_of_adj_zero hwB hadj),
      fun hadj ↦ hH_long.2 (2 * t + 1) (by omega) ?_⟩
    exact B.containsSome_succ_of_adj_last hwB (by simpa [even_two_mul] using hadj)
  have no_adj_ends : ∀ (B : AntipathSeq H (2 * t)), Set.range B = Set.range A →
      ¬ H.Adj (B 0) (B ⟨2 * t, by omega⟩) ∧ ¬ H.Adj (B ⟨2 * t, by omega⟩) (B 0) := by
    intro B hrange
    have hcard_range : (Set.range A).ncard = 2 * t + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ A.inj, Set.ncard_univ, Nat.card_fin]
    have has_ext_in : ∀ x ∈ Set.range A, (∀ w ∉ Set.range A, ¬ H.Adj x w) →
        ∃ w ∉ Set.range A, H.Adj w x := by
      intro x hx hno
      have hout : t + 1 ≤ H.outDegree x := le_trans hH_deg (H.minSemidegree_le_outDegree x)
      have hin : t + 1 ≤ H.inDegree x := le_trans hH_deg (H.minSemidegree_le_inDegree x)
      have hdisj : Disjoint (H.outNeighborSet x) (H.inNeighborSet x) := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        exact hH_or hy1 hy2
      have hsum : (H.outNeighborSet x ∪ H.inNeighborSet x).ncard ≥ 2 * t + 2 := by
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        rw [← Digraph.outDegree_def, ← Digraph.inDegree_def]
        omega
      have hnot_sub : ¬ (H.outNeighborSet x ∪ H.inNeighborSet x) ⊆ Set.range A \ {x} := by
        intro hsub
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hdiff : (Set.range A \ {x}).ncard = 2 * t := by
          rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx) (Set.toFinite _),
            Set.ncard_singleton, hcard_range]
          omega
        omega
      rw [Set.not_subset] at hnot_sub
      obtain ⟨w, hw_mem, hw_not⟩ := hnot_sub
      have hw_notin : w ∉ Set.range A := by
        intro hmem
        apply hw_not
        refine ⟨hmem, fun heq ↦ ?_⟩
        subst heq
        rcases hw_mem with h1 | h1 <;> exact hH_or.isLoopless w h1
      refine ⟨w, hw_notin, ?_⟩
      rcases hw_mem with h1 | h1
      · exact absurd h1 (hno w hw_notin)
      · exact h1
    have hB0_in : B 0 ∈ Set.range A := hrange ▸ ⟨0, rfl⟩
    have hBt_in : B ⟨2 * t, by omega⟩ ∈ Set.range A := hrange ▸ ⟨⟨2 * t, by omega⟩, rfl⟩
    obtain ⟨w₀, hw₀, hadj₀⟩ := has_ext_in (B 0) hB0_in (fun w hw ↦ (no_out_ext B hrange w hw).1)
    obtain ⟨wt, hwt, hadjt⟩ :=
      has_ext_in (B ⟨2 * t, by omega⟩) hBt_in (fun w hw ↦ (no_out_ext B hrange w hw).2)
    refine ⟨fun h0t ↦ ?_, fun ht0 ↦ ?_⟩
    · exact hH_long.2 (2 * t + 1) (by omega)
        (containsSome_succ_of_adj_last_and_zero_to_last B (hrange ▸ hwt) hadjt h0t)
    · exact hH_long.2 (2 * t + 1) (by omega)
        (containsSome_succ_of_adj_zero_and_last_to_zero B (hrange ▸ hw₀) hadj₀ ht0)
  let E : Finset W := Finset.univ.image (fun i : Fin (t + 1) ↦ A ⟨2 * i.val, by omega⟩)
  let O : Finset W := Finset.univ.image (fun j : Fin t ↦ A ⟨2 * j.val + 1, by omega⟩)
  have hE_card : E.card = t + 1 := by
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ by
      have := congrArg Fin.val (A.inj h); dsimp at this; ext; omega), Finset.card_fin]
  have hO_card : O.card = t := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
      have := congrArg Fin.val (A.inj h); dsimp at this; ext; omega), Finset.card_fin]
  have hEO_disj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro x hxE hxO
    rw [Finset.mem_image] at hxE hxO
    obtain ⟨i, _, rfl⟩ := hxE
    obtain ⟨j, _, hj⟩ := hxO
    have := congrArg Fin.val (A.inj hj); dsimp at this; omega
  have hEO_eq : E ∪ O = (Set.range A).toFinset := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_toFinset,
      Set.mem_range, E, O]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · rintro ⟨r, rfl⟩
      by_cases hev : r.val % 2 = 0
      · left; exact ⟨⟨r.val / 2, by omega⟩, by congr 1; ext; dsimp; omega⟩
      · right; exact ⟨⟨r.val / 2, by omega⟩, by congr 1; ext; dsimp; omega⟩
  let L : Finset (Fin (t + 1)) := Finset.univ.filter (fun i ↦
    ∃ B : AntipathSeq H (2 * t), Set.range B = Set.range A ∧
      B 0 = A ⟨2 * i.val, by omega⟩ ∧ B ⟨2 * t, by omega⟩ = A ⟨2 * t, by omega⟩)
  let R : Finset (Fin (t + 1)) := Finset.univ.filter (fun u ↦
    ∃ C : AntipathSeq H (2 * t), Set.range C = Set.range A ∧
      C 0 = A 0 ∧ C ⟨2 * t, by omega⟩ = A ⟨2 * u.val, by omega⟩)
  have h0L : (0 : Fin (t + 1)) ∈ L := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, A, rfl, rfl, rfl⟩
  have htL : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) ∉ L := by
    rw [Finset.mem_filter]
    rintro ⟨_, B, _, hB0, hBt⟩
    have h0t : (0 : Fin (2 * t + 1)) = ⟨2 * t, by omega⟩ := B.inj (hB0.trans hBt.symm)
    have hval := congrArg Fin.val h0t
    dsimp at hval; omega
  have htR : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) ∈ R := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, A, rfl, rfl, rfl⟩
  have h0R : (0 : Fin (t + 1)) ∉ R := by
    rw [Finset.mem_filter]
    rintro ⟨_, C, _, hC0, hCt⟩
    have h0t : (0 : Fin (2 * t + 1)) = ⟨2 * t, by omega⟩ := C.inj (hC0.trans hCt.symm)
    have hval := congrArg Fin.val h0t
    dsimp at hval; omega
  have hRL : R.card + 1 ≤ L.card := by
    let out0 : Finset W := (H.outNeighborSet (A 0)).toFinset
    have hout0_sub : out0 ⊆ E ∪ O := by
      intro w hw
      rw [hEO_eq, Set.mem_toFinset]
      by_contra hnotin
      exact (no_out_ext A rfl w hnotin).1 (by simpa [out0] using hw)
    have hout0_noE : ∀ u ∈ R, A ⟨2 * u.val, by omega⟩ ∉ out0 := by
      intro u hu hmem
      rw [Finset.mem_filter] at hu
      obtain ⟨_, C, hrange, hC0, hCu⟩ := hu
      have hadj : H.Adj (C 0) (C ⟨2 * t, by omega⟩) := by
        rw [hC0, hCu]; simpa [out0] using hmem
      exact (no_adj_ends C hrange).1 hadj
    have hA0_no : A 0 ∉ out0 := by
      intro hmem
      exact hH_or.isLoopless (A 0) (by simpa [out0] using hmem)
    let forbiddenE : Finset W := insert (A 0) (R.image (fun u ↦ A ⟨2 * u.val, by omega⟩))
    have hforb_sub : forbiddenE ⊆ E := by
      intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · rw [Finset.mem_image]; exact ⟨0, Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_image] at hw ⊢
        obtain ⟨u, _, rfl⟩ := hw; exact ⟨u, Finset.mem_univ _, rfl⟩
    have hforb_card : forbiddenE.card = R.card + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun u₁ u₂ h ↦ by
        have := congrArg Fin.val (A.inj h); dsimp at this; ext; omega)]
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨u, hu, hu0⟩ := hmem
      have hu_eq : u = 0 := by
        have := congrArg Fin.val (A.inj hu0); dsimp at this
        have : (0 : Fin (t + 1)).val = 0 := rfl
        ext; omega
      exact h0R (hu_eq ▸ hu)
    have hout0_E_sub : out0 ∩ E ⊆ E \ forbiddenE := by
      intro w hw
      rw [Finset.mem_inter] at hw
      rw [Finset.mem_sdiff]
      refine ⟨hw.2, fun hmem ↦ ?_⟩
      rw [Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem
      · exact hA0_no hw.1
      · rw [Finset.mem_image] at hmem
        obtain ⟨u, hu, rfl⟩ := hmem
        exact hout0_noE u hu hw.1
    have hout0_E_card : (out0 ∩ E).card ≤ t - R.card := by
      have hle := Finset.card_le_card hout0_E_sub
      rw [Finset.card_sdiff_of_subset hforb_sub, hE_card, hforb_card] at hle
      omega
    have hout0_split : out0.card = (out0 ∩ E).card + (out0 ∩ O).card := by
      have h1 : out0 ⊆ E ∪ O := hout0_sub
      rw [← Finset.card_union_of_disjoint (hEO_disj.mono inf_le_right inf_le_right)]
      congr 1
      ext w
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro hw
        rcases Finset.mem_union.mp (h1 hw) with hE | hO
        · exact .inl ⟨hw, hE⟩
        · exact .inr ⟨hw, hO⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hout0_ge : t + 1 ≤ out0.card := by
      have h := le_trans hH_deg (H.minSemidegree_le_outDegree (A 0))
      rw [Digraph.outDegree_def] at h
      simpa [out0, Set.ncard_eq_toFinset_card'] using h
    have hout0_O_ge : R.card + 1 ≤ (out0 ∩ O).card := by
      have hR_le : R.card ≤ t := by
        have hsub : R ⊆ Finset.univ \ {0} := fun u hu ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h0 ↦
            h0R ((Finset.mem_singleton.mp h0) ▸ hu)⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ 0)),
          Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hle
        omega
      omega
    let outO_rest : Finset W := (out0 ∩ O) \ {A 1}
    have houtO_rest_card : R.card ≤ outO_rest.card := by
      have hcard_le := Finset.card_le_card_sdiff_add_card (s := out0 ∩ O) (t := {A 1})
      have h1 : ({A 1} : Finset W).card = 1 := Finset.card_singleton _
      change (out0 ∩ O).card ≤ outO_rest.card + ({A 1} : Finset W).card at hcard_le
      omega
    have hmap_L : Finset.image (fun j : Fin t ↦ (⟨j.val, by omega⟩ : Fin (t + 1)))
        (Finset.univ.filter (fun j : Fin t ↦ 1 ≤ j.val ∧
          A ⟨2 * j.val + 1, by omega⟩ ∈ outO_rest)) ⊆ L \ {0} := by
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      rw [Finset.mem_filter] at hj
      have hj_out : A ⟨2 * j.val + 1, by omega⟩ ∈ out0 :=
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hj.2.2).1).1
      have hadj : H.Adj (A 0) (A ⟨2 * j.val + 1, by omega⟩) := by simpa [out0] using hj_out
      obtain ⟨B, hrange, hB0, hBt⟩ := A.prefixFlipEven j hadj
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, B, hrange, hB0, hBt⟩, fun h0 ↦ ?_⟩
      have := congrArg Fin.val h0; dsimp at this; omega
    have hcard_map : outO_rest.card ≤ (L \ {0}).card := by
      have h_inj : Set.InjOn (fun j : Fin t ↦ (⟨j.val, by omega⟩ : Fin (t + 1)))
          (Finset.univ.filter (fun j : Fin t ↦ 1 ≤ j.val ∧
            A ⟨2 * j.val + 1, by omega⟩ ∈ outO_rest)) := by
        intro j₁ _ j₂ _ heq
        have := congrArg Fin.val heq; dsimp at this; ext; exact this
      have hcard_le := Finset.card_le_card hmap_L
      rw [Finset.card_image_of_injOn h_inj] at hcard_le
      have hsub : outO_rest ⊆ (Finset.univ.filter (fun j : Fin t ↦ 1 ≤ j.val ∧
          A ⟨2 * j.val + 1, by omega⟩ ∈ outO_rest)).image
          (fun j : Fin t ↦ A ⟨2 * j.val + 1, by omega⟩) := by
        intro w hw
        have hwO : w ∈ O := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw).1).2
        rw [Finset.mem_image] at hwO ⊢
        obtain ⟨j, _, rfl⟩ := hwO
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hw⟩, rfl⟩
        by_contra hj0
        have hjz : j.val = 0 := by omega
        apply (Finset.mem_sdiff.mp hw).2
        rw [Finset.mem_singleton]
        congr 1; ext; change 2 * j.val + 1 = (1 : Fin (2 * t + 1)).val
        have h1val : (1 : Fin (2 * t + 1)).val = 1 := by simp; omega
        rw [h1val, hjz]
      have hle2 := (Finset.card_le_card hsub).trans Finset.card_image_le
      exact hle2.trans hcard_le
    have hL_sdiff : (L \ {0}).card + 1 = L.card := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0L), Finset.card_singleton]
      have hpos : 1 ≤ L.card := Finset.card_pos.mpr ⟨0, h0L⟩
      omega
    omega
  have hLR : L.card + 1 ≤ R.card := by
    let outt : Finset W := (H.outNeighborSet (A ⟨2 * t, by omega⟩)).toFinset
    have houtt_sub : outt ⊆ E ∪ O := by
      intro w hw
      rw [hEO_eq, Set.mem_toFinset]
      by_contra hnotin
      exact (no_out_ext A rfl w hnotin).2 (by simpa [outt] using hw)
    have houtt_noE : ∀ i ∈ L, A ⟨2 * i.val, by omega⟩ ∉ outt := by
      intro i hi hmem
      rw [Finset.mem_filter] at hi
      obtain ⟨_, B, hrange, hB0, hBt⟩ := hi
      have hadj : H.Adj (B ⟨2 * t, by omega⟩) (B 0) := by
        rw [hBt, hB0]; simpa [outt] using hmem
      exact (no_adj_ends B hrange).2 hadj
    have hAt_no : A ⟨2 * t, by omega⟩ ∉ outt := by
      intro hmem
      exact hH_or.isLoopless (A ⟨2 * t, by omega⟩) (by simpa [outt] using hmem)
    let forbiddenE : Finset W :=
      insert (A ⟨2 * t, by omega⟩) (L.image (fun i ↦ A ⟨2 * i.val, by omega⟩))
    have hforb_sub : forbiddenE ⊆ E := by
      intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with hw | hw
      · rw [hw, Finset.mem_image]; exact ⟨⟨t, Nat.lt_succ_self t⟩, Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_image] at hw ⊢
        obtain ⟨i, _, rfl⟩ := hw; exact ⟨i, Finset.mem_univ _, rfl⟩
    have hforb_card : forbiddenE.card = L.card + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ by
        have := congrArg Fin.val (A.inj h); dsimp at this; ext; omega)]
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨i, hi, hit⟩ := hmem
      have hi_eq : i = ⟨t, Nat.lt_succ_self t⟩ := by
        have := congrArg Fin.val (A.inj hit); dsimp at this
        have : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).val = t := rfl
        ext; omega
      exact htL (hi_eq ▸ hi)
    have houtt_E_sub : outt ∩ E ⊆ E \ forbiddenE := by
      intro w hw
      rw [Finset.mem_inter] at hw
      rw [Finset.mem_sdiff]
      refine ⟨hw.2, fun hmem ↦ ?_⟩
      rw [Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem
      · exact hAt_no hw.1
      · rw [Finset.mem_image] at hmem
        obtain ⟨i, hi, rfl⟩ := hmem
        exact houtt_noE i hi hw.1
    have houtt_E_card : (outt ∩ E).card ≤ t - L.card := by
      have hle := Finset.card_le_card houtt_E_sub
      rw [Finset.card_sdiff_of_subset hforb_sub, hE_card, hforb_card] at hle
      omega
    have houtt_split : outt.card = (outt ∩ E).card + (outt ∩ O).card := by
      have h1 : outt ⊆ E ∪ O := houtt_sub
      rw [← Finset.card_union_of_disjoint (hEO_disj.mono inf_le_right inf_le_right)]
      congr 1
      ext w
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro hw
        rcases Finset.mem_union.mp (h1 hw) with hE | hO
        · exact .inl ⟨hw, hE⟩
        · exact .inr ⟨hw, hO⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have houtt_ge : t + 1 ≤ outt.card := by
      have h := le_trans hH_deg (H.minSemidegree_le_outDegree (A ⟨2 * t, by omega⟩))
      rw [Digraph.outDegree_def] at h
      simpa [outt, Set.ncard_eq_toFinset_card'] using h
    have houtt_O_ge : L.card + 1 ≤ (outt ∩ O).card := by
      have hL_le : L.card ≤ t := by
        have hsub : L ⊆ Finset.univ \ {⟨t, Nat.lt_succ_self t⟩} := fun i hi ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦
            htL ((Finset.mem_singleton.mp hmem) ▸ hi)⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset
          (Finset.singleton_subset_iff.mpr
            (Finset.mem_univ (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)))),
          Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hle
        omega
      omega
    let outO_rest : Finset W := (outt ∩ O) \ {A ⟨2 * t - 1, by omega⟩}
    have houtO_rest_card : L.card ≤ outO_rest.card := by
      have hcard_le := Finset.card_le_card_sdiff_add_card (s := outt ∩ O)
        (t := {A ⟨2 * t - 1, by omega⟩})
      have h1 : ({A ⟨2 * t - 1, by omega⟩} : Finset W).card = 1 := Finset.card_singleton _
      change (outt ∩ O).card ≤ outO_rest.card +
        ({A ⟨2 * t - 1, by omega⟩} : Finset W).card at hcard_le
      omega
    have hmap_R : Finset.image (fun j : Fin t ↦ (⟨j.val + 1, by omega⟩ : Fin (t + 1)))
        (Finset.univ.filter (fun j : Fin t ↦ j.val + 1 < t ∧
          A ⟨2 * j.val + 1, by omega⟩ ∈ outO_rest)) ⊆ R \ {⟨t, Nat.lt_succ_self t⟩} := by
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨j, hj, rfl⟩ := hu
      rw [Finset.mem_filter] at hj
      have hj1 := hj.2.1
      have hj_out : A ⟨2 * j.val + 1, by omega⟩ ∈ outt :=
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hj.2.2).1).1
      have hadj : H.Adj (A ⟨2 * t, by omega⟩) (A ⟨2 * j.val + 1, by omega⟩) := by
        simpa [outt] using hj_out
      obtain ⟨C, hrange, hC0, hCt⟩ := A.suffixFlipEven j hj1 hadj
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hrange, hC0, ?_⟩, fun ht_eq ↦ ?_⟩
      · simpa [mul_add] using hCt
      · have := congrArg Fin.val ht_eq; dsimp at this; omega
    have hcard_map : outO_rest.card ≤ (R \ {⟨t, Nat.lt_succ_self t⟩}).card := by
      have h_inj : Set.InjOn (fun j : Fin t ↦ (⟨j.val + 1, by omega⟩ : Fin (t + 1)))
          (Finset.univ.filter (fun j : Fin t ↦ j.val + 1 < t ∧
            A ⟨2 * j.val + 1, by omega⟩ ∈ outO_rest)) := by
        intro j₁ _ j₂ _ heq
        have := congrArg Fin.val heq; dsimp at this; ext; omega
      have hcard_le := Finset.card_le_card hmap_R
      rw [Finset.card_image_of_injOn h_inj] at hcard_le
      have hsub : outO_rest ⊆ (Finset.univ.filter (fun j : Fin t ↦ j.val + 1 < t ∧
          A ⟨2 * j.val + 1, by omega⟩ ∈ outO_rest)).image
          (fun j : Fin t ↦ A ⟨2 * j.val + 1, by omega⟩) := by
        intro w hw
        have hwO : w ∈ O := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw).1).2
        rw [Finset.mem_image] at hwO ⊢
        obtain ⟨j, _, rfl⟩ := hwO
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hw⟩, rfl⟩
        by_contra hlast
        have hj_eq : j.val = t - 1 := by have := j.isLt; omega
        apply (Finset.mem_sdiff.mp hw).2
        rw [Finset.mem_singleton]
        congr 1; ext; dsimp; omega
      have hle2 := (Finset.card_le_card hsub).trans Finset.card_image_le
      exact hle2.trans hcard_le
    have hR_sdiff : (R \ {⟨t, Nat.lt_succ_self t⟩}).card + 1 = R.card := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr htR), Finset.card_singleton]
      have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨⟨t, Nat.lt_succ_self t⟩, htR⟩
      omega
    omega
  omega

end EvenAntipathParity

end Papers.arxiv_2506_11866
