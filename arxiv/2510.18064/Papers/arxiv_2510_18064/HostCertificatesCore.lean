module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hamrick, Gary Hu, "Lower Bounds on
   Intersection Families for Certain Graphs", arXiv:2510.18064 (v2),
   https://arxiv.org/abs/2510.18064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2510_18064.CatalanBfs

/-!
# Core Branch-and-Color Clique Certificate Verifier

This module defines the fast 15-bit $P_4$-containment predicate, submask enumeration, and
branch-and-color clique certificate verifier on 15-bit edge masks of `Fin 6`, together with the
soundness theorems translating verified certificates into upper bounds `#𝒢 ≤ K` on pairwise
$P_4$-intersecting subgraph families.

## Main declarations

* `Papers.«arxiv-2510.18064».CertTree`: branch-and-color certificate tree for clique bounds.
* `Papers.«arxiv-2510.18064».checkHostCert`, `Papers.«arxiv-2510.18064».checkCertSlice`:
  computable certificate verifiers for single host masks and mask-list slices.
* `Papers.«arxiv-2510.18064».card_le_of_checkHostCert`,
  `Papers.«arxiv-2510.18064».checkCertSlice_sound`: soundness theorems yielding `#𝒢 ≤ K` from
  verified certificates.

## Source correspondence

* Section 5 (`arXiv:2510.18064v2`, `main3.tex`, lines 275–281,
  Theorem 5.3): upper-bound verification for connected 6-vertex host graphs with 7 or 8 edges.
-/

public section

namespace Papers.arxiv_2510_18064

open Finset SimpleGraph

/-! ### Fast Monotone Boolean $P_4$-Containment Test and Submask Enumeration -/

/-- Fast monotone Boolean test detecting whether the 15-bit graph mask `s` contains `P_4`. -/
@[expose] def hasP4Fast (s : ℕ) : Bool :=
    ((s % 2 == 1) && ((((s / 2) % 2 == 1) && ((s / 64) % 8 != 0)) || (((s / 4) % 2 == 1) && (((s /
    32) % 2 == 1) || ((s / 128) % 4 != 0))) || (((s / 8) % 2 == 1) && (((s / 32) % 4 != 0) || ((s
    / 256) % 2 == 1))) || (((s / 16) % 2 == 1) && ((s / 32) % 8 != 0)))) || (((s / 2) % 2 == 1) &&
    (((s % 2 == 1) && ((s / 512) % 8 != 0)) || (((s / 4) % 2 == 1) && (((s / 32) % 2 == 1) || ((s
    / 1024) % 4 != 0))) || (((s / 8) % 2 == 1) && (((s / 32) % 2 == 1) || ((s / 512) % 2 == 1) ||
    ((s / 2048) % 2 == 1))) || (((s / 16) % 2 == 1) && (((s / 32) % 2 == 1) || ((s / 512) % 4 !=
    0))))) || (((s / 4) % 2 == 1) && (((s % 2 == 1) && (((s / 512) % 2 == 1) || ((s / 4096) % 4 !=
    0))) || (((s / 2) % 2 == 1) && (((s / 64) % 2 == 1) || ((s / 4096) % 4 != 0))) || (((s / 8) %
    2 == 1) && (((s / 64) % 2 == 1) || ((s / 512) % 2 == 1) || ((s / 8192) % 2 == 1))) || (((s /
    16) % 2 == 1) && (((s / 64) % 2 == 1) || ((s / 512) % 2 == 1) || ((s / 4096) % 2 == 1))))) ||
    (((s / 8) % 2 == 1) && (((s % 2 == 1) && (((s / 1024) % 2 == 1) || ((s / 4096) % 2 == 1) ||
    ((s / 16384) % 2 == 1))) || (((s / 2) % 2 == 1) && (((s / 128) % 2 == 1) || ((s / 4096) % 2 ==
    1) || ((s / 16384) % 2 == 1))) || (((s / 4) % 2 == 1) && (((s / 128) % 2 == 1) || ((s / 1024)
    % 2 == 1) || ((s / 16384) % 2 == 1))) || (((s / 16) % 2 == 1) && (((s / 128) % 2 == 1) || ((s
    / 1024) % 2 == 1) || ((s / 4096) % 2 == 1))))) || (((s / 16) % 2 == 1) && (((s % 2 == 1) &&
    (((s / 2048) % 2 == 1) || ((s / 8192) % 4 != 0))) || (((s / 2) % 2 == 1) && (((s / 256) % 2 ==
    1) || ((s / 8192) % 4 != 0))) || (((s / 4) % 2 == 1) && (((s / 256) % 2 == 1) || ((s / 2048) %
    2 == 1) || ((s / 16384) % 2 == 1))) || (((s / 8) % 2 == 1) && (((s / 256) % 2 == 1) || ((s /
    2048) % 2 == 1) || ((s / 8192) % 2 == 1))))) || (((s / 32) % 2 == 1) && (((s % 2 == 1) && ((s
    / 512) % 8 != 0)) || (((s / 64) % 2 == 1) && (((s / 2) % 2 == 1) || ((s / 1024) % 4 != 0))) ||
    (((s / 128) % 2 == 1) && (((s / 2) % 2 == 1) || ((s / 512) % 2 == 1) || ((s / 2048) % 2 ==
    1))) || (((s / 256) % 2 == 1) && (((s / 2) % 2 == 1) || ((s / 512) % 4 != 0))))) || (((s / 64)
    % 2 == 1) && (((s % 2 == 1) && (((s / 512) % 2 == 1) || ((s / 4096) % 4 != 0))) || (((s / 32)
    % 2 == 1) && (((s / 4) % 2 == 1) || ((s / 4096) % 4 != 0))) || (((s / 128) % 2 == 1) && (((s /
    4) % 2 == 1) || ((s / 512) % 2 == 1) || ((s / 8192) % 2 == 1))) || (((s / 256) % 2 == 1) &&
    (((s / 4) % 2 == 1) || ((s / 512) % 2 == 1) || ((s / 4096) % 2 == 1))))) || (((s / 128) % 2 ==
    1) && (((s % 2 == 1) && (((s / 1024) % 2 == 1) || ((s / 4096) % 2 == 1) || ((s / 16384) % 2 ==
    1))) || (((s / 32) % 2 == 1) && (((s / 8) % 2 == 1) || ((s / 4096) % 2 == 1) || ((s / 16384) %
    2 == 1))) || (((s / 64) % 2 == 1) && (((s / 8) % 2 == 1) || ((s / 1024) % 2 == 1) || ((s /
    16384) % 2 == 1))) || (((s / 256) % 2 == 1) && (((s / 8) % 2 == 1) || ((s / 1024) % 2 == 1) ||
    ((s / 4096) % 2 == 1))))) || (((s / 256) % 2 == 1) && (((s % 2 == 1) && (((s / 2048) % 2 == 1)
    || ((s / 8192) % 4 != 0))) || (((s / 32) % 2 == 1) && (((s / 16) % 2 == 1) || ((s / 8192) % 4
    != 0))) || (((s / 64) % 2 == 1) && (((s / 16) % 2 == 1) || ((s / 2048) % 2 == 1) || ((s /
    16384) % 2 == 1))) || (((s / 128) % 2 == 1) && (((s / 16) % 2 == 1) || ((s / 2048) % 2 == 1)
    || ((s / 8192) % 2 == 1))))) || (((s / 512) % 2 == 1) && ((((s / 2) % 2 == 1) && (((s / 64) %
    2 == 1) || ((s / 4096) % 4 != 0))) || (((s / 32) % 2 == 1) && (((s / 4) % 2 == 1) || ((s /
    4096) % 4 != 0))) || (((s / 1024) % 2 == 1) && (((s / 4) % 2 == 1) || ((s / 64) % 2 == 1) ||
    ((s / 8192) % 2 == 1))) || (((s / 2048) % 2 == 1) && (((s / 4) % 2 == 1) || ((s / 64) % 2 ==
    1) || ((s / 4096) % 2 == 1))))) || (((s / 1024) % 2 == 1) && ((((s / 2) % 2 == 1) && (((s /
    128) % 2 == 1) || ((s / 4096) % 2 == 1) || ((s / 16384) % 2 == 1))) || (((s / 32) % 2 == 1) &&
    (((s / 8) % 2 == 1) || ((s / 4096) % 2 == 1) || ((s / 16384) % 2 == 1))) || (((s / 512) % 2 ==
    1) && (((s / 8) % 2 == 1) || ((s / 128) % 2 == 1) || ((s / 16384) % 2 == 1))) || (((s / 2048)
    % 2 == 1) && (((s / 8) % 2 == 1) || ((s / 128) % 2 == 1) || ((s / 4096) % 2 == 1))))) || (((s
    / 2048) % 2 == 1) && ((((s / 2) % 2 == 1) && (((s / 256) % 2 == 1) || ((s / 8192) % 4 != 0)))
    || (((s / 32) % 2 == 1) && (((s / 16) % 2 == 1) || ((s / 8192) % 4 != 0))) || (((s / 512) % 2
    == 1) && (((s / 16) % 2 == 1) || ((s / 256) % 2 == 1) || ((s / 16384) % 2 == 1))) || (((s /
    1024) % 2 == 1) && (((s / 16) % 2 == 1) || ((s / 256) % 2 == 1) || ((s / 8192) % 2 == 1)))))
    || (((s / 4096) % 2 == 1) && ((((s / 4) % 2 == 1) && (((s / 128) % 2 == 1) || ((s / 1024) % 2
    == 1) || ((s / 16384) % 2 == 1))) || (((s / 64) % 2 == 1) && (((s / 8) % 2 == 1) || ((s /
    1024) % 2 == 1) || ((s / 16384) % 2 == 1))) || (((s / 512) % 2 == 1) && (((s / 8) % 2 == 1) ||
    ((s / 128) % 2 == 1) || ((s / 16384) % 2 == 1))) || (((s / 8192) % 2 == 1) && (((s / 8) % 2 ==
    1) || ((s / 128) % 2 == 1) || ((s / 1024) % 2 == 1))))) || (((s / 8192) % 2 == 1) && ((((s /
    4) % 2 == 1) && (((s / 256) % 2 == 1) || ((s / 2048) % 2 == 1) || ((s / 16384) % 2 == 1))) ||
    (((s / 64) % 2 == 1) && (((s / 16) % 2 == 1) || ((s / 2048) % 2 == 1) || ((s / 16384) % 2 ==
    1))) || (((s / 512) % 2 == 1) && (((s / 16) % 2 == 1) || ((s / 256) % 2 == 1) || ((s / 16384)
    % 2 == 1))) || (((s / 4096) % 2 == 1) && (((s / 16) % 2 == 1) || ((s / 256) % 2 == 1) || ((s /
    2048) % 2 == 1))))) || (((s / 16384) % 2 == 1) && ((((s / 8) % 2 == 1) && (((s / 256) % 2 ==
    1) || ((s / 2048) % 2 == 1) || ((s / 8192) % 2 == 1))) || (((s / 128) % 2 == 1) && (((s / 16)
    % 2 == 1) || ((s / 2048) % 2 == 1) || ((s / 8192) % 2 == 1))) || (((s / 1024) % 2 == 1) &&
    (((s / 16) % 2 == 1) || ((s / 256) % 2 == 1) || ((s / 8192) % 2 == 1))) || (((s / 4096) % 2 ==
    1) && (((s / 16) % 2 == 1) || ((s / 256) % 2 == 1) || ((s / 2048) % 2 == 1)))))

private lemma bool_or_mono {a₁ b₁ a₂ b₂ : Bool} (ha : a₁ = true → a₂ = true)
    (hb : b₁ = true → b₂ = true) (h : (a₁ || b₁) = true) : (a₂ || b₂) = true := by
  rw [Bool.or_eq_true] at h ⊢; exact h.imp ha hb

private lemma bool_and_mono {a₁ b₁ a₂ b₂ : Bool} (ha : a₁ = true → a₂ = true)
    (hb : b₁ = true → b₂ = true) (h : (a₁ && b₁) = true) : (a₂ && b₂) = true := by
  rw [Bool.and_eq_true] at h ⊢; exact ⟨ha h.1, hb h.2⟩

private lemma testBit_eq_div_mod_two (s k : ℕ) : s.testBit k = ((s / 2 ^ k) % 2 == 1) := by
  induction k generalizing s with
  | zero =>
    rw [Nat.pow_zero, Nat.div_one, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
  | succ k ih => rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.testBit_succ, ih]

private lemma bit0_mono {m s : ℕ} (hle : ∀ k, m.testBit k = true → s.testBit k = true)
    (h : (m % 2 == 1) = true) : (s % 2 == 1) = true := by
  have h0 := hle 0; simp only [testBit_eq_div_mod_two, Nat.pow_zero, Nat.div_one] at h0; exact h0 h

private lemma bit_div_mono {d : ℕ} (k : ℕ) (hd : d = 2 ^ k) {m s : ℕ}
    (hle : ∀ j, m.testBit j = true → s.testBit j = true)
    (h : ((m / d) % 2 == 1) = true) : ((s / d) % 2 == 1) = true := by
  subst hd; simp only [← testBit_eq_div_mod_two] at h ⊢; exact hle k h

private lemma mod4_div_mono {d : ℕ} (k : ℕ) (hd : d = 2 ^ k) {m s : ℕ}
    (hle : ∀ j, m.testBit j = true → s.testBit j = true)
    (h : ((m / d) % 4 != 0) = true) : ((s / d) % 4 != 0) = true := by
  subst hd; simp only [bne_iff_ne, ne_eq] at h ⊢
  have hm : (m / 2 ^ k) % 2 = 1 ∨ ((m / 2 ^ k) / 2) % 2 = 1 := by omega
  rcases hm with h0 | h1
  · have := hle k (by rw [testBit_eq_div_mod_two]; simp [h0])
    rw [testBit_eq_div_mod_two, beq_iff_eq] at this; omega
  · have := hle (k + 1) (by
      rw [testBit_eq_div_mod_two, Nat.pow_succ, ← Nat.div_div_eq_div_mul]; simp [h1])
    rw [testBit_eq_div_mod_two, Nat.pow_succ, ← Nat.div_div_eq_div_mul, beq_iff_eq] at this; omega

private lemma mod8_div_mono {d : ℕ} (k : ℕ) (hd : d = 2 ^ k) {m s : ℕ}
    (hle : ∀ j, m.testBit j = true → s.testBit j = true)
    (h : ((m / d) % 8 != 0) = true) : ((s / d) % 8 != 0) = true := by
  subst hd; simp only [bne_iff_ne, ne_eq] at h ⊢
  have hm : (m / 2 ^ k) % 2 = 1 ∨ ((m / 2 ^ k) / 2) % 2 = 1 ∨ ((m / 2 ^ k) / 4) % 2 = 1 := by omega
  rcases hm with h0 | h1 | h2
  · have := hle k (by rw [testBit_eq_div_mod_two]; simp [h0])
    rw [testBit_eq_div_mod_two, beq_iff_eq] at this; omega
  · have := hle (k + 1) (by
      rw [testBit_eq_div_mod_two, Nat.pow_succ, ← Nat.div_div_eq_div_mul]; simp [h1])
    rw [testBit_eq_div_mod_two, Nat.pow_succ, ← Nat.div_div_eq_div_mul, beq_iff_eq] at this; omega
  · have := hle (k + 2) (by
      rw [testBit_eq_div_mod_two, Nat.pow_add, ← Nat.div_div_eq_div_mul]; simp [h2])
    rw [testBit_eq_div_mod_two, Nat.pow_add, ← Nat.div_div_eq_div_mul, beq_iff_eq] at this
    omega

private lemma hasP4Fast_mono {m s : ℕ} (hle : ∀ k, m.testBit k = true → s.testBit k = true) :
    hasP4Fast m = true → hasP4Fast s = true := by
  dsimp only [hasP4Fast]
  repeat first
    | apply bool_or_mono | apply bool_and_mono | exact bit0_mono hle
    | exact bit_div_mono 1 rfl hle | exact bit_div_mono 2 rfl hle | exact bit_div_mono 3 rfl hle
    | exact bit_div_mono 4 rfl hle | exact bit_div_mono 5 rfl hle | exact bit_div_mono 6 rfl hle
    | exact bit_div_mono 7 rfl hle | exact bit_div_mono 8 rfl hle | exact bit_div_mono 9 rfl hle
    | exact bit_div_mono 10 rfl hle | exact bit_div_mono 11 rfl hle | exact bit_div_mono 12 rfl hle
    | exact bit_div_mono 13 rfl hle | exact bit_div_mono 14 rfl hle
    | exact mod4_div_mono 5 rfl hle | exact mod4_div_mono 7 rfl hle | exact mod4_div_mono 9 rfl hle
    | exact mod4_div_mono 10 rfl hle | exact mod4_div_mono 12 rfl hle
    | exact mod4_div_mono 13 rfl hle | exact mod8_div_mono 5 rfl hle
    | exact mod8_div_mono 6 rfl hle | exact mod8_div_mono 9 rfl hle

private def fin6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]
private lemma mem_fin6 (u : Fin 6) : u ∈ fin6 := by revert u; decide

private def p4MasksForBC (b c : Fin 6) : List ℕ :=
  if b < c then
    fin6.flatMap fun a ↦
      if (a != b) && (a != c) then
        fin6.filterMap fun d ↦
          if (d != b) && (d != c) && (d != a) then
            some ((1 <<< pairBitIdx a b) ||| (1 <<< pairBitIdx b c) ||| (1 <<< pairBitIdx d c))
          else none
      else []
  else []

private def p4MasksForB (bs : List (Fin 6)) : List ℕ :=
  bs.flatMap fun b ↦ fin6.flatMap fun c ↦ p4MasksForBC b c

private lemma p4Masks_ok_0 : (p4MasksForB [0]).all hasP4Fast = true := rfl
private lemma p4Masks_ok_1 : (p4MasksForB [1]).all hasP4Fast = true := rfl
private lemma p4Masks_ok_2345 : (p4MasksForB [2, 3, 4, 5]).all hasP4Fast = true := rfl
private lemma mem_bs_cases (b : Fin 6) :
    b ∈ ([0] : List (Fin 6)) ∨ b ∈ ([1] : List (Fin 6)) ∨ b ∈ ([2, 3, 4, 5] : List (Fin 6)) := by
  revert b; decide

private lemma hasP4Fast_of_witness {s : ℕ} {a b c d : Fin 6} (hbc : b < c)
    (hab : maskAdjBool s a b = true) (hadj_bc : maskAdjBool s b c = true)
    (hdc : maskAdjBool s d c = true) (hac : a ≠ c) (hdb : d ≠ b) (hda : d ≠ a) :
    hasP4Fast s = true := by
  rw [maskAdjBool_eq_true_iff] at hab hadj_bc hdc
  let m₀ : ℕ := (1 <<< pairBitIdx a b) ||| (1 <<< pairBitIdx b c) ||| (1 <<< pairBitIdx d c)
  have hmem_bc : m₀ ∈ p4MasksForBC b c := by
    simp only [p4MasksForBC, hbc, ↓reduceIte, List.mem_flatMap]
    refine ⟨a, mem_fin6 a, ?_⟩
    have ha_cond : ((a != b) && (a != c)) = true := by simp [hab.1, hac]
    have hd_cond : ((d != b) && (d != c) && (d != a)) = true := by simp [hdb, hdc.1, hda]
    rw [ha_cond]; simp only [↓reduceIte, List.mem_filterMap]
    exact ⟨d, mem_fin6 d, by rw [hd_cond]; rfl⟩
  have hm₀ : hasP4Fast m₀ = true := by
    rcases mem_bs_cases b with hb0 | hb1 | hb2
    · exact List.all_eq_true.mp p4Masks_ok_0 _
        (List.mem_flatMap.mpr ⟨b, hb0, List.mem_flatMap.mpr ⟨c, mem_fin6 c, hmem_bc⟩⟩)
    · exact List.all_eq_true.mp p4Masks_ok_1 _
        (List.mem_flatMap.mpr ⟨b, hb1, List.mem_flatMap.mpr ⟨c, mem_fin6 c, hmem_bc⟩⟩)
    · exact List.all_eq_true.mp p4Masks_ok_2345 _
        (List.mem_flatMap.mpr ⟨b, hb2, List.mem_flatMap.mpr ⟨c, mem_fin6 c, hmem_bc⟩⟩)
  refine hasP4Fast_mono (fun k hk ↦ ?_) hm₀
  simp only [m₀, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hk
  rcases hk with (rfl | rfl) | rfl
  · exact hab.2
  · exact hadj_bc.2
  · exact hdc.2

private lemma path4_adj_01 : (pathGraph 4).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
private lemma path4_adj_12 : (pathGraph 4).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
private lemma path4_adj_23 : (pathGraph 4).Adj 2 3 := pathGraph_adj.mpr (Or.inl rfl)

private lemma hasP4Fast_of_isContained {s : ℕ} (h : pathGraph 4 ⊑ graphOfMask s) :
    hasP4Fast s = true := by
  rcases h with ⟨g, hg⟩
  have h01 : maskAdjBool s (g 0) (g 1) = true := (graphOfMask_adj _ _ _).mp (g.map_adj path4_adj_01)
  have h12 : maskAdjBool s (g 1) (g 2) = true := (graphOfMask_adj _ _ _).mp (g.map_adj path4_adj_12)
  have h23 : maskAdjBool s (g 2) (g 3) = true := (graphOfMask_adj _ _ _).mp (g.map_adj path4_adj_23)
  have hne12 : g 1 ≠ g 2 := hg.ne (by decide : (1 : Fin 4) ≠ 2)
  have hne02 : g 0 ≠ g 2 := hg.ne (by decide : (0 : Fin 4) ≠ 2)
  have hne31 : g 3 ≠ g 1 := hg.ne (by decide : (3 : Fin 4) ≠ 1)
  have hne30 : g 3 ≠ g 0 := hg.ne (by decide : (3 : Fin 4) ≠ 0)
  rcases lt_or_gt_of_ne hne12 with hlt | hgt
  · exact hasP4Fast_of_witness hlt h01 h12 (by rwa [maskAdjBool_comm]) hne02 hne31 hne30
  · exact hasP4Fast_of_witness hgt (by rwa [maskAdjBool_comm]) (by rwa [maskAdjBool_comm])
      h01 hne31 hne02 hne30.symm

/-- Enumerates submasks of `m` differing only on the lower `k` bits that pass `hasP4Fast`. -/
@[expose] def p4SubmasksUpTo (m : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, cur, acc => match hasP4Fast cur with | true => cur :: acc | false => acc
  | k + 1, cur, acc =>
    let acc' := match m.testBit k with
      | true => p4SubmasksUpTo m k (cur ||| (1 <<< k)) acc
      | false => acc
    p4SubmasksUpTo m k cur acc'

/-- Initial list of all 15-bit submasks of `m` containing `P_4`. -/
@[expose] def initP4Nodes (m : ℕ) : List ℕ := p4SubmasksUpTo m 15 0 []

private lemma mem_p4SubmasksUpTo_acc (m : ℕ) :
    ∀ (k cur : ℕ) (acc : List ℕ) {z : ℕ}, z ∈ acc → z ∈ p4SubmasksUpTo m k cur acc
  | 0, cur, acc, _, hz => by
    simp only [p4SubmasksUpTo]; cases hasP4Fast cur <;> simp [hz]
  | k + 1, cur, acc, _, hz => by
    simp only [p4SubmasksUpTo]; apply mem_p4SubmasksUpTo_acc m k cur
    cases m.testBit k
    · exact hz
    · exact mem_p4SubmasksUpTo_acc m k _ acc hz

private lemma mem_p4SubmasksUpTo {m s : ℕ} (hp4 : hasP4Fast s = true) (hsub : s &&& m = s) :
    ∀ (k cur : ℕ) (acc : List ℕ),
      (∀ j, k ≤ j → cur.testBit j = s.testBit j) →
      (∀ j, j < k → cur.testBit j = false) →
      s ∈ p4SubmasksUpTo m k cur acc
  | 0, cur, acc, hge, _ => by
    have hcs : cur = s := Nat.eq_of_testBit_eq fun j ↦ hge j (Nat.zero_le j)
    subst hcs; simp [p4SubmasksUpTo, hp4]
  | k + 1, cur, acc, hge, hlt => by
    simp only [p4SubmasksUpTo]
    cases hsk : s.testBit k
    · refine mem_p4SubmasksUpTo hp4 hsub k cur _ (fun j hj ↦ ?_) (fun j hj ↦ hlt j (by omega))
      rcases eq_or_lt_of_le hj with rfl | hgt
      · rw [hlt k (by omega), hsk]
      · exact hge j (by omega)
    · have hmk : m.testBit k = true := by
        have h1 := congrArg (fun x : ℕ ↦ x.testBit k) hsub
        simpa only [Nat.testBit_and, hsk, Bool.true_and] using h1
      rw [hmk]; apply mem_p4SubmasksUpTo_acc m k cur
      refine mem_p4SubmasksUpTo hp4 hsub k (cur ||| (1 <<< k)) acc (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        rcases eq_or_lt_of_le hj with rfl | hgt
        · simp [hsk]
        · simp [ne_of_lt hgt, hge j (by omega)]
      · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        simp [ne_of_gt hj, hlt j (by omega)]

private lemma mem_initP4Nodes {m s : ℕ} (hlt : s < 32768) (hsub : s &&& m = s)
    (hp4 : hasP4Fast s = true) : s ∈ initP4Nodes m := by
  refine mem_p4SubmasksUpTo hp4 hsub 15 0 [] (fun j hj ↦ ?_) (fun _ _ ↦ Nat.zero_testBit _)
  have hpow : (32768 : ℕ) ≤ 2 ^ j := by
    change 2 ^ 15 ≤ 2 ^ j; exact Nat.pow_le_pow_right (by decide) hj
  rw [Nat.zero_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hpow)]

/-! ### Tail-Recursive Bucket-Coloring and Branch-and-Color Certificate Verifier -/

/-- Tail-recursive list filter accumulating matching elements onto `acc` in reverse order. -/
@[expose] def filterRev (p : ℕ → Bool) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | x :: xs, acc => filterRev p xs (match p x with | true => x :: acc | false => acc)

private lemma mem_filterRev (p : ℕ → Bool) :
    ∀ (xs acc : List ℕ) {z : ℕ}, z ∈ acc ∨ (z ∈ xs ∧ p z = true) → z ∈ filterRev p xs acc
  | [], _, _, h => h.elim id fun ⟨hm, _⟩ ↦ by simp at hm
  | x :: xs, acc, _, h => by
    simp only [filterRev]; apply mem_filterRev p xs
    rcases h with hacc | ⟨hx, hpz⟩
    · cases p x
      · exact Or.inl hacc
      · exact Or.inl (List.mem_cons_of_mem x hacc)
    · rcases List.mem_cons.mp hx with rfl | hxs
      · rw [hpz]; exact Or.inl List.mem_cons_self
      · exact Or.inr ⟨hxs, hpz⟩

/-- Branch-and-color certificate tree: either a packed bucket-coloring leaf or a vertex branch. -/
inductive CertTree where
  | l (words : List ℕ)
  | s (v : ℕ) (left right : CertTree)

/-- Inserts `u` into bucket `c`, returning `false` if `c` exceeds the bucket count. -/
@[expose] def insertBucket : ℕ → ℕ → List (List ℕ) → Bool × List (List ℕ)
  | _, _, [] => (false, []) | 0, u, b :: bs => (true, (u :: b) :: bs)
  | c + 1, u, b :: bs => let r := insertBucket c u bs; (r.1, b :: r.2)

private lemma insertBucket_spec :
    ∀ (c u : ℕ) (bs bs' : List (List ℕ)), insertBucket c u bs = (true, bs') →
      bs'.length = bs.length ∧
      (∀ (i : ℕ) (hi : i < bs.length) (hi' : i < bs'.length) (x : ℕ),
        x ∈ bs[i]'hi → x ∈ bs'[i]'hi') ∧
      (∃ (i : ℕ) (hi' : i < bs'.length), u ∈ bs'[i]'hi')
  | _, _, [], _, h => by simp [insertBucket] at h
  | 0, u, b :: bs, _, h => by
    injection h with _ hbs'; subst hbs'
    exact ⟨rfl, fun i _ _ _ hx ↦ match i with | 0 => List.mem_cons_of_mem u hx | _ + 1 => hx,
      ⟨0, by simp, by simp⟩⟩
  | c + 1, u, b :: bs, _, h => by
    simp only [insertBucket, Prod.mk.injEq] at h; rcases h with ⟨hok, rfl⟩
    obtain ⟨hlen, hmono, j, hj, huj⟩ := insertBucket_spec c u bs _ (Prod.ext hok rfl)
    exact ⟨by simp [hlen], fun i hi hi' x hx ↦ match i with
      | 0 => hx | k + 1 => hmono k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi') x hx,
      ⟨j + 1, Nat.succ_lt_succ hj, huj⟩⟩

/-- Assigns active candidate masks to color buckets using 6-bit packed words (8 per word). -/
@[expose] def assignBuckets : List ℕ → ℕ → ℕ → List ℕ → List (List ℕ) → Option (List (List ℕ))
  | [], _, _, _, buckets => some buckets | _ :: _, 0, _, [], _ => none
  | u :: us, 0, _, w :: ws, buckets => match insertBucket (w % 64) u buckets with
    | (true, buckets') => assignBuckets us 7 (w / 64) ws buckets' | (false, _) => none
  | u :: us, rem + 1, w, ws, buckets => match insertBucket (w % 64) u buckets with
    | (true, buckets') => assignBuckets us rem (w / 64) ws buckets' | (false, _) => none

private lemma assignBuckets_spec :
    ∀ (cur : List ℕ) (rem w : ℕ) (ws : List ℕ) (bs bs' : List (List ℕ)),
      assignBuckets cur rem w ws bs = some bs' →
      bs'.length = bs.length ∧
      (∀ (i : ℕ) (hi : i < bs.length) (hi' : i < bs'.length) (x : ℕ),
        x ∈ bs[i]'hi → x ∈ bs'[i]'hi') ∧
      (∀ u ∈ cur, ∃ (i : ℕ) (hi' : i < bs'.length), u ∈ bs'[i]'hi')
  | [], _, _, _, bs, bs', h => by
    simp only [assignBuckets, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ _ _ _ hx ↦ hx, fun _ hu ↦ by simp at hu⟩
  | _ :: _, 0, _, [], _, _, h => by simp [assignBuckets] at h
  | u :: us, 0, _, w :: ws, bs, bs', h => by
    simp only [assignBuckets] at h
    cases hr : insertBucket (w % 64) u bs with | mk ok b1 =>
    rw [hr] at h; cases ok
    · simp at h
    · obtain ⟨hl1, hm1, j0, hj0, huj0⟩ := insertBucket_spec (w % 64) u bs b1 hr
      obtain ⟨hl2, hm2, hmem2⟩ := assignBuckets_spec us 7 (w / 64) ws b1 bs' h
      refine ⟨hl2.trans hl1, fun i hi hi' x hx ↦ hm2 i (hl1 ▸ hi) hi' x (hm1 i hi (hl1 ▸ hi) x hx),
        fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx_us
      · exact ⟨j0, hl2 ▸ hj0, hm2 j0 hj0 (hl2 ▸ hj0) x huj0⟩
      · exact hmem2 x hx_us
  | u :: us, rem + 1, w, ws, bs, bs', h => by
    simp only [assignBuckets] at h
    cases hr : insertBucket (w % 64) u bs with | mk ok b1 =>
    rw [hr] at h; cases ok
    · simp at h
    · obtain ⟨hl1, hm1, j0, hj0, huj0⟩ := insertBucket_spec (w % 64) u bs b1 hr
      obtain ⟨hl2, hm2, hmem2⟩ := assignBuckets_spec us rem (w / 64) ws b1 bs' h
      refine ⟨hl2.trans hl1, fun i hi hi' x hx ↦ hm2 i (hl1 ▸ hi) hi' x (hm1 i hi (hl1 ▸ hi) x hx),
        fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx_us
      · exact ⟨j0, hl2 ▸ hj0, hm2 j0 hj0 (hl2 ▸ hj0) x huj0⟩
      · exact hmem2 x hx_us

/-- Checks that distinct masks in a bucket have pairwise intersection free of `P_4`. -/
@[expose] def isIndepBucket : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (fun y ↦ (x == y) || !hasP4Fast (x &&& y)) && isIndepBucket xs

private lemma isIndepBucket_sound :
    ∀ {B : List ℕ}, isIndepBucket B = true →
      ∀ {x y : ℕ}, x ∈ B → y ∈ B → x ≠ y → hasP4Fast (x &&& y) = false
  | [], _, _, _, hx, _, _ => by simp at hx
  | z :: zs, h, x, y, hx, hy, hne => by
    simp only [isIndepBucket, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hxz <;> rcases List.mem_cons.mp hy with rfl | hyz
    · exact absurd rfl hne
    · have hp := h.1 y hyz
      rw [beq_false_of_ne hne, Bool.false_or, Bool.not_eq_true'] at hp; exact hp
    · have hp := h.1 x hxz
      rw [beq_false_of_ne hne.symm, Bool.false_or, Bool.not_eq_true', Nat.and_comm] at hp; exact hp
    · exact isIndepBucket_sound h.2 hxz hyz hne

/-- Verifies a leaf certificate certifying a `K`-coloring of the `P_4`-compatibility graph. -/
@[expose] def checkLeaf (cur : List ℕ) (K : ℕ) (words : List ℕ) : Bool :=
  match assignBuckets cur 0 0 words (List.replicate K []) with
  | none => false | some buckets => buckets.all isIndepBucket

private lemma checkLeaf_sound {cur : List ℕ} {K : ℕ} {words : List ℕ}
    (hok : checkLeaf cur K words = true) {S : Finset ℕ} (hsub : ∀ x ∈ S, x ∈ cur)
    (hclq : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → hasP4Fast (x &&& y) = true) : #S ≤ K := by
  simp only [checkLeaf] at hok
  cases hass : assignBuckets cur 0 0 words (List.replicate K []) with
  | none => simp [hass] at hok
  | some buckets =>
    rw [hass, List.all_eq_true] at hok
    obtain ⟨hlen, _, hmem⟩ := assignBuckets_spec cur 0 0 words (List.replicate K []) buckets hass
    rw [List.length_replicate] at hlen
    have hex : ∀ x : S, ∃ idx : Fin K, x.1 ∈ buckets[idx.1]'(hlen ▸ idx.2) := fun ⟨x, hxS⟩ ↦ by
      obtain ⟨i, hi, hxi⟩ := hmem x (hsub x hxS); exact ⟨⟨i, hlen ▸ hi⟩, hxi⟩
    let f : S → Fin K := fun x ↦ (hex x).choose
    have hinj : Function.Injective f := fun x y hxy ↦ by
      by_contra hne; have hne_val : x.1 ≠ y.1 := fun hv ↦ hne (Subtype.ext hv)
      have hy_in : y.1 ∈ buckets[(f x).1]'(hlen ▸ (f x).2) := by
        simpa only [hxy] using (hex y).choose_spec
      have hind :=
        isIndepBucket_sound (hok _ (List.getElem_mem _)) (hex x).choose_spec hy_in hne_val
      rw [hclq x.1 x.2 y.1 y.2 hne_val] at hind; exact Bool.noConfusion hind
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

/-- Verifies a branch-and-color `CertTree` certifying clique upper bound `K` on `cur`. -/
@[expose] def checkTree : CertTree → List ℕ → ℕ → Bool
  | .l words, cur, K => checkLeaf cur K words
  | .s v left right, cur, K => match K with
    | 0 => false | k + 1 =>
      checkTree left (filterRev (fun u ↦ (u != v) && hasP4Fast (v &&& u)) cur []) k &&
        checkTree right (filterRev (fun u ↦ u != v) cur []) (k + 1)

private lemma checkTree_sound :
    ∀ (t : CertTree) {cur : List ℕ} {K : ℕ}, checkTree t cur K = true →
      ∀ {S : Finset ℕ}, (∀ x ∈ S, x ∈ cur) →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → hasP4Fast (x &&& y) = true) → #S ≤ K
  | .l _, _, _, hok, _, hsub, hclq => checkLeaf_sound hok hsub hclq
  | .s v left right, cur, K, hok, S, hsub, hclq => by
    cases K with
    | zero => simp [checkTree] at hok
    | succ k =>
      simp only [checkTree, Bool.and_eq_true] at hok; by_cases hv : v ∈ S
      · have hsubL : ∀ x ∈ S.erase v,
            x ∈ filterRev (fun u ↦ (u != v) && hasP4Fast (v &&& u)) cur [] := fun x hx ↦ by
          have hxv : x ≠ v := Finset.ne_of_mem_erase hx
          have hxS : x ∈ S := Finset.mem_of_mem_erase hx
          refine mem_filterRev _ cur [] (Or.inr ⟨hsub x hxS, ?_⟩)
          rw [Bool.and_eq_true, bne_iff_ne]; exact ⟨hxv, hclq v hv x hxS hxv.symm⟩
        have hclqL : ∀ x ∈ S.erase v, ∀ y ∈ S.erase v, x ≠ y → hasP4Fast (x &&& y) = true :=
          fun x hx y hy ↦ hclq x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
        have hle := checkTree_sound left hok.1 hsubL hclqL
        have hcard := Finset.card_erase_add_one hv; omega
      · have hsubR : ∀ x ∈ S, x ∈ filterRev (fun u ↦ u != v) cur [] := fun x hxS ↦
          mem_filterRev _ cur [] (Or.inr ⟨hsub x hxS, bne_iff_ne.mpr fun hxv ↦ hv (hxv ▸ hxS)⟩)
        exact checkTree_sound right hok.2 hsubR hclq

/-- Verifies that `t` certifies clique upper bound `K` for all `P_4`-subgraphs of mask `m`. -/
@[expose] def checkHostCert (m : ℕ) (t : CertTree) (K : ℕ) : Bool :=
  checkTree t (initP4Nodes m) K

/-- Any pairwise `P_4`-intersecting family of subgraphs of `graphOfMask m` has cardinality `≤ K`
whenever `checkHostCert m t K = true`. -/
theorem card_le_of_checkHostCert {m K : ℕ} {t : CertTree} (hok : checkHostCert m t K = true)
    {𝒢 : Finset (SimpleGraph (Fin 6))} (hsub : ∀ F ∈ 𝒢, F ≤ graphOfMask m)
    (hint : ∀ F₁ ∈ 𝒢, ∀ F₂ ∈ 𝒢, pathGraph 4 ⊑ F₁ ⊓ F₂) : #𝒢 ≤ K := by
  rw [← Finset.card_image_of_injective 𝒢 maskOfGraph_injective]
  refine checkTree_sound t hok (fun x hx ↦ ?_) (fun x hx y hy _ ↦ ?_)
  · rcases Finset.mem_image.mp hx with ⟨F, hF, rfl⟩
    refine mem_initP4Nodes (maskOfGraph_lt F) (maskOfGraph_and_eq_self_of_le (hsub F hF))
      (hasP4Fast_of_isContained ?_)
    rw [graphOfMask_maskOfGraph]; simpa only [inf_idem] using hint F hF F hF
  · rcases Finset.mem_image.mp hx with ⟨F₁, hF₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨F₂, hF₂, rfl⟩
    refine hasP4Fast_of_isContained ?_
    rw [graphOfMask_and, graphOfMask_maskOfGraph, graphOfMask_maskOfGraph]; exact hint F₁ hF₁ F₂ hF₂

/-- Verifies `checkHostCert` across a slice `[start, start + len)` of parallel mask/tree lists. -/
@[expose] def checkCertSlice (masks : List ℕ) (trees : List CertTree) (K start len : ℕ) : Bool :=
  ((masks.drop start).take len).zip ((trees.drop start).take len) |>.all fun (m, t) ↦
    checkHostCert m t K

/-- Extracts an existential verified certificate for index `i ∈ [start, start + len)` from a
passing `checkCertSlice`. -/
theorem checkCertSlice_sound {masks : List ℕ} {trees : List CertTree} {K start len : ℕ}
    (hlen : trees.length = masks.length) (hok : checkCertSlice masks trees K start len = true)
    {i : ℕ} (hi_ge : start ≤ i) (hi_lt : i < start + len) (hi_m : i < masks.length) :
    ∃ t : CertTree, checkHostCert (masks[i]'hi_m) t K = true := by
  simp only [checkCertSlice, List.all_eq_true] at hok
  let subM := (masks.drop start).take len; let subT := (trees.drop start).take len
  have hi_subM : i - start < subM.length := by simp [subM]; omega
  have hi_subT : i - start < subT.length := by simp [subT, hlen]; omega
  have hlen_zip : i - start < (subM.zip subT).length := by simp [hi_subM, hi_subT]
  have hmem_zip : (subM[i - start]'hi_subM, subT[i - start]'hi_subT) ∈ subM.zip subT := by
    have := List.getElem_mem hlen_zip; rwa [List.getElem_zip] at this
  have hm_eq : subM[i - start]'hi_subM = masks[i]'hi_m := by simp [subM, Nat.add_sub_of_le hi_ge]
  have hok_sub : checkHostCert (subM[i - start]'hi_subM) (subT[i - start]'hi_subT) K = true :=
    hok _ hmem_zip
  rw [hm_eq] at hok_sub; exact ⟨subT[i - start]'hi_subT, hok_sub⟩

end Papers.arxiv_2510_18064
