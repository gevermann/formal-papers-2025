module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkata Gandikota, Elena Grigorescu, Vatsal
   Jha, S. Venkitesh, "Noisy-Syndrome Decoding of Hypergraph Product Codes", arXiv:2510.07602,
   https://arxiv.org/abs/2510.07602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import Papers.arxiv_2510_07602.NoisySetting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Section 3.2: Sipser–Spielman Expander Codes and Corollary 3.4

This module formalizes Section 3.2 of *Noisy-Syndrome Decoding of Hypergraph Product Codes*
(`arXiv:2510.07602`), building on `Cslib.Bipartite` (`CslibFrontier`):
* Unconditional Sipser–Spielman expander-code distance (`expander_code_hammingNorm_gt`) and
  **noisy-syndrome flip decoding** (`expanderNoisyFlipDecode`, `expanderNoisyFlipDecode_correct`)
  over an arbitrary field `F`, proving residual error bound
  `wt(x - x̂) ≤ (2 / ((1 - 4δ) d_ℓ)) · wt(e)` whenever `d_ℓ · wt(x) + 2 · wt(e) < (1 - 2δ) d_ℓ K`
  for a `d_ℓ`-left-bounded `(K, (1 - δ) d_ℓ)`-vertex expander (`δ < 1 / 4`), specializing to exact
  noiseless recovery for `wt(x) < (1 - 2δ) K` in at most `d_ℓ · wt(x)` steps.
* Repaired `Corollary 3.4` (`\label{cor:expander}`, `cor_expander_repaired`): exact parameters
  `[[8n², 2k², 2d]]` (with `K < d`) and quantum syndrome decoding of `HGP(H', H')` modulo
  stabilizers for all `wt(x) + wt(y) ≤ t` with `t < (1 - 2δ) K`.
* Public 0-sorry disproofs (`cor_expander_length_ne_four_mul_sq` and
  `cor_expander_linear_qubit_error_impossible`) of the two literal discrepancies in
  `Corollary 3.4` (`4n²` vs `8n²` physical qubits, and `|E| ≤ γ(1 - 2δ)|V|` when `V` is the
  `8n²`-qubit set rather than the `n`-vertex left set `L` of the expander graph).
* Concrete non-vacuity witness on the Fano plane (`7 × 7` `(3, 3)`-biregular `(2, 5/2)`-vertex
  expander over `ZMod 2`, giving the `[7, 3, 4]₂` simplex expander code with `t = 1`).
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2510_07602

/-! ### 1. Field-valued biadjacency matrix and expander-code distance -/

section ExpanderBiadj

/-- The `R × L` biadjacency matrix of a bipartite graph `G : L → R → Prop` over a ring `F`,
with entry `(r, l)` equal to `1` if `G l r` and `0` otherwise. -/
def biadjMatrixF {F L R : Type*} [Zero F] [One F] (G : L → R → Prop) [∀ l r, Decidable (G l r)] :
    Matrix R L F :=
  Matrix.of fun r l ↦ if G l r then 1 else 0

/-- Entry evaluation for `biadjMatrixF`. -/
theorem biadjMatrixF_apply {F L R : Type*} [Zero F] [One F] (G : L → R → Prop)
    [∀ l r, Decidable (G l r)] (r : R) (l : L) :
    (biadjMatrixF (F := F) G) r l = if G l r then 1 else 0 := by
  rfl

/-- Characterization of unique neighbors in `Cslib.Bipartite`: `r ∈ uniqueNeighbors G S` iff there
exists a unique `l ∈ S` with `G l r`. -/
private lemma existsUnique_of_mem_uniqueNeighbors {L R : Type*} [Fintype R]
    {G : L → R → Prop} [∀ l r, Decidable (G l r)] {S : Finset L} {r : R}
    (hr : r ∈ Cslib.Bipartite.uniqueNeighbors G S) :
    ∃ l₀ ∈ S, G l₀ r ∧ ∀ l ∈ S, G l r → l = l₀ := by
  obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp (Cslib.Bipartite.mem_uniqueNeighbors.mp hr)
  have hmem : l₀ ∈ S.bipartiteBelow G r := hl₀ ▸ Finset.mem_singleton_self l₀
  rw [Finset.mem_bipartiteBelow] at hmem
  refine ⟨l₀, hmem.1, hmem.2, fun l hlS hlr ↦ ?_⟩
  have h : l ∈ S.bipartiteBelow G r := (Finset.mem_bipartiteBelow G).mpr ⟨hlS, hlr⟩
  rw [hl₀, Finset.mem_singleton] at h
  exact h

/-- Unique-neighbor syndrome expansion over any field `F`: if `G` is `d_ℓ`-left-bounded and a
`(K, α)`-vertex expander and `wt(x) ≤ K`, then `(2α - d_ℓ) · wt(x) ≤ wt(biadjMatrixF G *ᵥ x)`. -/
theorem biadjMatrixF_uniqueNeighbor_expand {F L R : Type*} [Field F] [DecidableEq F]
    [Fintype L] [Fintype R] {G : L → R → Prop} [∀ l r, Decidable (G l r)]
    {d_l K : ℕ} {α : ℝ}
    (hG : Cslib.Bipartite.IsLeftBounded G d_l)
    (hE : Cslib.Bipartite.IsVertexExpander G K α)
    {x : L → F} (hx : hammingNorm x ≤ K) :
    (2 * α - (d_l : ℝ)) * (hammingNorm x : ℝ) ≤
      (hammingNorm ((biadjMatrixF (F := F) G) *ᵥ x) : ℝ) := by
  let S : Finset L := Finset.univ.filter fun l : L ↦ x l ≠ 0
  have hS_card : S.card = hammingNorm x := rfl
  have huniq : (2 * α - (d_l : ℝ)) * (hammingNorm x : ℝ) ≤
      ((Cslib.Bipartite.uniqueNeighbors G S).card : ℝ) := by
    rw [← hS_card]
    exact hE.le_card_uniqueNeighbors hG (by simpa [hS_card] using hx)
  have hsub : Cslib.Bipartite.uniqueNeighbors G S ⊆
      Finset.univ.filter fun r : R ↦ ((biadjMatrixF (F := F) G) *ᵥ x) r ≠ 0 := by
    intro r hr
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ r, ?_⟩
    obtain ⟨l₀, hl₀S, hl₀adj, hl₀_u⟩ := existsUnique_of_mem_uniqueNeighbors hr
    have hl₀_ne : x l₀ ≠ 0 := (Finset.mem_filter.mp hl₀S).2
    have hmul : ((biadjMatrixF (F := F) G) *ᵥ x) r = x l₀ := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single l₀]
      · rw [biadjMatrixF_apply]; simp [hl₀adj]
      · intro l _ hl
        by_cases hlS : l ∈ S
        · have hnadj : ¬ G l r := fun hadj ↦ hl (hl₀_u l hlS hadj)
          rw [biadjMatrixF_apply]; simp [hnadj]
        · have hx0 : x l = 0 := by
            by_contra hne
            exact hlS (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩)
          simp [hx0]
      · intro hl₀_u; exact absurd (Finset.mem_univ l₀) hl₀_u
    rw [hmul]
    exact hl₀_ne
  have hle : ((Cslib.Bipartite.uniqueNeighbors G S).card : ℝ) ≤
      (hammingNorm ((biadjMatrixF (F := F) G) *ᵥ x) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact huniq.trans hle

/-- Left-degree weight bound: if `G` is `d_ℓ`-left-bounded, then
`wt(biadjMatrixF G *ᵥ x) ≤ d_ℓ * wt(x)`. -/
theorem biadjMatrixF_hammingNorm_mulVec_le {F L R : Type*} [Field F] [DecidableEq F]
    [Fintype L] [Fintype R] {G : L → R → Prop} [∀ l r, Decidable (G l r)] {d_l : ℕ}
    (hG : Cslib.Bipartite.IsLeftBounded G d_l) (x : L → F) :
    hammingNorm ((biadjMatrixF (F := F) G) *ᵥ x) ≤ d_l * hammingNorm x := by
  apply hammingNorm_mulVec_le_of_colWeight_le
  intro l
  have hcol : hammingNorm ((biadjMatrixF (F := F) G).col l) =
      (Finset.univ.bipartiteAbove G l).card := by
    simp only [hammingNorm, Matrix.col_apply]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_bipartiteAbove,
      biadjMatrixF_apply]
    split_ifs with h <;> simp [h]
  rw [hcol]
  exact hG l

/-- **Sipser–Spielman expander-code distance bound**: if `G` is `d_ℓ`-left-bounded and a
`(K, (1 - δ) d_ℓ)`-vertex expander with `0 < d_ℓ` and `δ < 1 / 2`, then every nonzero codeword
`x ∈ ker(biadjMatrixF G)` has Hamming weight strictly greater than `K`. -/
theorem expander_code_hammingNorm_gt {F L R : Type*} [Field F] [DecidableEq F]
    [Fintype L] [Fintype R] {G : L → R → Prop} [∀ l r, Decidable (G l r)]
    {d_l K : ℕ} {δ : ℝ}
    (hG : Cslib.Bipartite.IsLeftBounded G d_l) (hd : 0 < d_l) (hδ : δ < 1 / 2)
    (hE : Cslib.Bipartite.IsVertexExpander G K ((1 - δ) * (d_l : ℝ)))
    {x : L → F} (hx : x ∈ (biadjMatrixF (F := F) G).checkedBy) (hx0 : x ≠ 0) :
    K < hammingNorm x := by
  by_contra hle
  push Not at hle
  have hexp := biadjMatrixF_uniqueNeighbor_expand (F := F) hG hE hle
  have hmul0 : (biadjMatrixF (F := F) G) *ᵥ x = 0 := Matrix.mem_checkedBy_iff.mp hx
  rw [hmul0, hammingNorm_zero, Nat.cast_zero] at hexp
  have hwt_pos : (0 : ℝ) < hammingNorm x :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hammingNorm_ne_zero_iff.mpr hx0))
  have hα_pos : 0 < 2 * ((1 - δ) * (d_l : ℝ)) - (d_l : ℝ) := by
    have hd_pos : (0 : ℝ) < d_l := Nat.cast_pos.mpr hd
    nlinarith
  nlinarith

end ExpanderBiadj

/-! ### 2. Noisy-syndrome flip decoder for expander codes over arbitrary fields -/

section ExpanderFlipDecoder

/-- Residual syndrome after updating coordinate `i` by `a`: subtracts `a` on every neighbor of
`i` in `G`. -/
def flipResidual {F L R : Type*} [Sub F] (G : L → R → Prop) [∀ l r, Decidable (G l r)]
    (s : R → F) (i : L) (a : F) : R → F :=
  fun r ↦ if G i r then s r - a else s r

/-- Relation between `flipResidual` and updating the residual error vector by `Pi.single i a`. -/
theorem flipResidual_eq_mulVec {F L R : Type*} [Field F] [Fintype L] [DecidableEq L]
    (G : L → R → Prop) [∀ l r, Decidable (G l r)] (y : L → F) (e : R → F) (i : L) (a : F) :
    flipResidual G ((biadjMatrixF (F := F) G) *ᵥ y + e) i a =
      (biadjMatrixF (F := F) G) *ᵥ (y - Pi.single i a) + e := by
  ext r
  simp only [flipResidual, Pi.add_apply, Matrix.mulVec_sub, Pi.sub_apply]
  have hsingle : ((biadjMatrixF (F := F) G) *ᵥ Pi.single i a) r =
      if G i r then a else 0 := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · rw [biadjMatrixF_apply]; simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsingle]
  split_ifs <;> ring

/-- Predicate asserting that updating coordinate `i` by `a` strictly decreases the residual
syndrome weight. -/
@[expose] def IsImprovingFlip {F L R : Type*} [Field F] [DecidableEq F] [Fintype R]
    (G : L → R → Prop) [∀ l r, Decidable (G l r)] (s : R → F) (i : L) (a : F) : Prop :=
  hammingNorm (flipResidual G s i a) < hammingNorm s

/-- Fuel-bounded greedy flip loop on a syndrome `s : R → F`. -/
def flipDecodeAux {F L R : Type*} [Field F] [DecidableEq F] [Fintype R] [DecidableEq L]
    (G : L → R → Prop) [∀ l r, Decidable (G l r)] : ℕ → (L → F) → (R → F) → L → F
  | 0, xhat, _ => xhat
  | m + 1, xhat, s =>
      @dite _ (∃ i : L, ∃ a : F, IsImprovingFlip G s i a) (Classical.propDecidable _)
        (fun h ↦
          let i := h.choose
          let a := h.choose_spec.choose
          flipDecodeAux G m (xhat + Pi.single i a) (flipResidual G s i a))
        (fun _ ↦ xhat)

private lemma flipDecodeAux_succ_of_exists {F L R : Type*} [Field F] [DecidableEq F]
    [Fintype R] [DecidableEq L] {G : L → R → Prop} [∀ l r, Decidable (G l r)]
    (m : ℕ) (xhat : L → F) (s : R → F)
    (hex : ∃ i : L, ∃ a : F, IsImprovingFlip G s i a) :
    flipDecodeAux G (m + 1) xhat s =
      flipDecodeAux G m (xhat + (Pi.single hex.choose hex.choose_spec.choose : L → F))
        (flipResidual G s hex.choose hex.choose_spec.choose) := by
  simp only [flipDecodeAux, hex, ↓reduceDIte]

private lemma flipDecodeAux_succ_of_not_exists {F L R : Type*} [Field F] [DecidableEq F]
    [Fintype R] [DecidableEq L] {G : L → R → Prop} [∀ l r, Decidable (G l r)]
    (m : ℕ) (xhat : L → F) (s : R → F)
    (hnot : ¬ ∃ i : L, ∃ a : F, IsImprovingFlip G s i a) :
    flipDecodeAux G (m + 1) xhat s = xhat := by
  simp only [flipDecodeAux, hnot, ↓reduceDIte]

/-- Explicit noisy-syndrome flip decoder for `biadjMatrixF G`: runs at most `hammingNorm s`
improving single-coordinate flips starting from `0`. -/
def expanderNoisyFlipDecode {F L R : Type*} [Field F] [DecidableEq F] [Fintype R] [DecidableEq L]
    (G : L → R → Prop) [∀ l r, Decidable (G l r)] (s : R → F) : L → F :=
  flipDecodeAux G (hammingNorm s) 0 s

/-- When no single-coordinate flip decreases `hammingNorm (H *ᵥ y + e)`, every `i ∈ supp(y)`
has at most `d_ℓ / 2` error-free unique neighbors. -/
private lemma two_mul_card_clean_unique_le_of_stuck {F L R : Type*} [Field F] [DecidableEq F]
    [Fintype L] [Fintype R] [DecidableEq R] {G : L → R → Prop} [∀ l r, Decidable (G l r)]
    {d_l : ℕ} (hG : Cslib.Bipartite.IsLeftBounded G d_l) {y : L → F} {e : R → F}
    (hstuck : ∀ i a, ¬ IsImprovingFlip G ((biadjMatrixF (F := F) G) *ᵥ y + e) i a)
    {i : L} (hi : y i ≠ 0) :
    2 * (Finset.univ.filter fun r : R ↦
      G i r ∧ r ∈ Cslib.Bipartite.uniqueNeighbors G (Finset.univ.filter fun l : L ↦ y l ≠ 0) ∧
        e r = 0).card ≤ d_l := by
  let s : R → F := (biadjMatrixF (F := F) G) *ᵥ y + e
  let s' : R → F := flipResidual G s i (y i)
  let S : Finset L := Finset.univ.filter fun l : L ↦ y l ≠ 0
  let N : Finset R := Finset.univ.bipartiteAbove G i
  let A : Finset R := Finset.univ.filter fun r : R ↦
    G i r ∧ r ∈ Cslib.Bipartite.uniqueNeighbors G S ∧ e r = 0
  have hAN : A ⊆ N := fun r hr ↦ by
    rw [Finset.mem_filter] at hr
    exact (Finset.mem_bipartiteAbove G).mpr ⟨Finset.mem_univ r, hr.2.1⟩
  have hN_card : N.card ≤ d_l := hG i
  have hA_mul : ∀ r ∈ A, ((biadjMatrixF (F := F) G) *ᵥ y) r = y i := by
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨_, hadj, huniq, _⟩ := hr
    obtain ⟨l₀, _, _, hl₀_u⟩ := existsUnique_of_mem_uniqueNeighbors huniq
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hl₀_eq : i = l₀ := hl₀_u i hiS hadj
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · rw [biadjMatrixF_apply]; simp [hadj]
    · intro l _ hl
      by_cases hlS : l ∈ S
      · have hnadj : ¬ G l r := fun h ↦ hl ((hl₀_u l hlS h).trans hl₀_eq.symm)
        rw [biadjMatrixF_apply]; simp [hnadj]
      · have hy0 : y l = 0 := by
          by_contra hne
          exact hlS (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩)
        simp [hy0]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hA_s : ∀ r ∈ A, s r ≠ 0 := by
    intro r hr
    have he0 : e r = 0 := (Finset.mem_filter.mp hr).2.2.2
    simpa [s, hA_mul r hr, he0] using hi
  have hA_s' : ∀ r ∈ A, s' r = 0 := by
    intro r hr
    have hadj : G i r := (Finset.mem_filter.mp hr).2.1
    have he0 : e r = 0 := (Finset.mem_filter.mp hr).2.2.2
    simp [s', flipResidual, s, hadj, hA_mul r hr, he0]
  have hC_eq : ∀ r ∈ Finset.univ \ N, s' r = s r := by
    intro r hr
    have hn : ¬ G i r := fun hadj ↦
      (Finset.mem_sdiff.mp hr).2 ((Finset.mem_bipartiteAbove G).mpr ⟨Finset.mem_univ r, hadj⟩)
    simp [s', flipResidual, hn]
  have hwt_s : hammingNorm s =
      (∑ r ∈ A, if s r ≠ 0 then 1 else 0) +
      (∑ r ∈ N \ A, if s r ≠ 0 then 1 else 0) +
      (∑ r ∈ Finset.univ \ N, if s r ≠ 0 then 1 else 0) := by
    rw [hammingNorm, Finset.card_filter]
    rw [← Finset.sum_sdiff (Finset.subset_univ N), add_comm]
    congr 1
    rw [← Finset.sum_sdiff hAN, add_comm]
  have hwt_s' : hammingNorm s' =
      (∑ r ∈ A, if s' r ≠ 0 then 1 else 0) +
      (∑ r ∈ N \ A, if s' r ≠ 0 then 1 else 0) +
      (∑ r ∈ Finset.univ \ N, if s' r ≠ 0 then 1 else 0) := by
    rw [hammingNorm, Finset.card_filter]
    rw [← Finset.sum_sdiff (Finset.subset_univ N), add_comm]
    congr 1
    rw [← Finset.sum_sdiff hAN, add_comm]
  have hsumA_s : ∑ r ∈ A, (if s r ≠ 0 then 1 else 0) = A.card := by
    calc ∑ r ∈ A, (if s r ≠ 0 then 1 else 0)
        = ∑ _r ∈ A, 1 := Finset.sum_congr rfl fun r hr ↦ by simp [hA_s r hr]
      _ = A.card := by simp
  have hsumA_s' : ∑ r ∈ A, (if s' r ≠ 0 then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by simp [hA_s' r hr]
  have hsumB_s' : ∑ r ∈ N \ A, (if s' r ≠ 0 then 1 else 0) ≤ (N \ A).card := by
    calc ∑ r ∈ N \ A, (if s' r ≠ 0 then 1 else 0)
        ≤ ∑ _r ∈ N \ A, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = (N \ A).card := by simp
  have hsumC_eq : ∑ r ∈ Finset.univ \ N, (if s' r ≠ 0 then 1 else 0) =
      ∑ r ∈ Finset.univ \ N, (if s r ≠ 0 then 1 else 0) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [hC_eq r hr]
  have hnot_imp : hammingNorm s ≤ hammingNorm s' := not_lt.mp (hstuck i (y i))
  have hcard_sdiff : (N \ A).card + A.card = N.card :=
    Finset.card_sdiff_add_card_eq_card hAN
  change 2 * A.card ≤ d_l
  omega

/-- Stuck-state residual error bound: if `H *ᵥ y + e` has no improving flip and `wt(y) ≤ K`,
then `(1 - 4δ) d_ℓ · wt(y) ≤ 2 · wt(e)`. -/
private lemma residual_bound_of_stuck {F L R : Type*} [Field F] [DecidableEq F]
    [Fintype L] [Fintype R] {G : L → R → Prop} [∀ l r, Decidable (G l r)]
    {d_l K : ℕ} {δ : ℝ}
    (hG : Cslib.Bipartite.IsLeftBounded G d_l)
    (hE : Cslib.Bipartite.IsVertexExpander G K ((1 - δ) * (d_l : ℝ)))
    {y : L → F} {e : R → F} (hy : hammingNorm y ≤ K)
    (hstuck : ∀ i a, ¬ IsImprovingFlip G ((biadjMatrixF (F := F) G) *ᵥ y + e) i a) :
    (1 - 4 * δ) * (d_l : ℝ) * (hammingNorm y : ℝ) ≤ 2 * (hammingNorm e : ℝ) := by
  classical
  let S : Finset L := Finset.univ.filter fun l : L ↦ y l ≠ 0
  let U : Finset R := (Cslib.Bipartite.uniqueNeighbors G S).filter fun r : R ↦ e r = 0
  have hU_ge : (Cslib.Bipartite.uniqueNeighbors G S).card ≤ U.card + hammingNorm e := by
    have hsplit : U.card +
        ((Cslib.Bipartite.uniqueNeighbors G S).filter fun r : R ↦ ¬ e r = 0).card =
        (Cslib.Bipartite.uniqueNeighbors G S).card :=
      Finset.card_filter_add_card_filter_not
        (s := Cslib.Bipartite.uniqueNeighbors G S) (p := fun r : R ↦ e r = 0)
    have hsub : ((Cslib.Bipartite.uniqueNeighbors G S).filter fun r : R ↦ ¬ e r = 0) ⊆
        Finset.univ.filter fun r : R ↦ e r ≠ 0 := by
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_univ r, hr.2⟩
    have hle : ((Cslib.Bipartite.uniqueNeighbors G S).filter fun r : R ↦ ¬ e r = 0).card ≤
        hammingNorm e := Finset.card_le_card hsub
    omega
  have hU_biUnion : U = S.biUnion fun i ↦
      Finset.univ.filter fun r : R ↦
        G i r ∧ r ∈ Cslib.Bipartite.uniqueNeighbors G S ∧ e r = 0 := by
    ext r
    simp only [U, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huniq, he0⟩
      obtain ⟨i, hiS, hadj, _⟩ := existsUnique_of_mem_uniqueNeighbors huniq
      exact ⟨i, hiS, hadj, huniq, he0⟩
    · rintro ⟨_, _, _, huniq, he0⟩
      exact ⟨huniq, he0⟩
  have hdisj : Set.PairwiseDisjoint (S : Set L) fun i ↦
      Finset.univ.filter fun r : R ↦
        G i r ∧ r ∈ Cslib.Bipartite.uniqueNeighbors G S ∧ e r = 0 := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hri hrj
    rw [Finset.mem_filter] at hri hrj
    obtain ⟨l₀, _, _, hl₀_u⟩ := existsUnique_of_mem_uniqueNeighbors hri.2.2.1
    exact hij ((hl₀_u i hi hri.2.1).trans (hl₀_u j hj hrj.2.1).symm)
  have h2U_le : 2 * U.card ≤ d_l * S.card := by
    rw [hU_biUnion, Finset.card_biUnion hdisj, Finset.mul_sum]
    calc ∑ i ∈ S, 2 * (Finset.univ.filter fun r : R ↦
            G i r ∧ r ∈ Cslib.Bipartite.uniqueNeighbors G S ∧ e r = 0).card
        ≤ ∑ _i ∈ S, d_l := Finset.sum_le_sum fun i hi ↦
            two_mul_card_clean_unique_le_of_stuck hG hstuck (Finset.mem_filter.mp hi).2
      _ = d_l * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hS_card : S.card = hammingNorm y := rfl
  have hune_bd : (2 * ((1 - δ) * (d_l : ℝ)) - (d_l : ℝ)) * (S.card : ℝ) ≤
      ((Cslib.Bipartite.uniqueNeighbors G S).card : ℝ) :=
    hE.le_card_uniqueNeighbors hG (by simpa [hS_card] using hy)
  have hU_ge_r : ((Cslib.Bipartite.uniqueNeighbors G S).card : ℝ) ≤
      (U.card : ℝ) + (hammingNorm e : ℝ) := by
    exact_mod_cast hU_ge
  have h2U_le_r : 2 * (U.card : ℝ) ≤ (d_l : ℝ) * (S.card : ℝ) := by
    exact_mod_cast h2U_le
  rw [← hS_card]
  linarith

/-- Loop invariant for `flipDecodeAux`: maintains `wt(x - xhat) < K`, `s = H *ᵥ (x - xhat) + e`,
`hammingNorm s ≤ m`, and reaches a stuck state satisfying the residual error bound. -/
private lemma flipDecodeAux_invariant {F L R : Type*} [Field F] [DecidableEq F]
    [Fintype L] [Fintype R] [DecidableEq L] {G : L → R → Prop} [∀ l r, Decidable (G l r)]
    {d_l K : ℕ} {δ : ℝ}
    (hG : Cslib.Bipartite.IsLeftBounded G d_l)
    (hE : Cslib.Bipartite.IsVertexExpander G K ((1 - δ) * (d_l : ℝ)))
    {x : L → F} {e : R → F}
    (hbudget : (d_l : ℝ) * (hammingNorm x : ℝ) + 2 * (hammingNorm e : ℝ) <
      (1 - 2 * δ) * (d_l : ℝ) * (K : ℝ)) :
    ∀ (m : ℕ) (xhat : L → F) (s : R → F),
      s = (biadjMatrixF (F := F) G) *ᵥ (x - xhat) + e →
      hammingNorm s ≤ m →
      hammingNorm s ≤ d_l * hammingNorm x + hammingNorm e →
      hammingNorm (x - xhat) < K →
      (1 - 4 * δ) * (d_l : ℝ) * (hammingNorm (x - flipDecodeAux G m xhat s) : ℝ) ≤
        2 * (hammingNorm e : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro xhat s hs hm _ hlt
    have hs0 : hammingNorm s = 0 := Nat.le_zero.mp hm
    have hstuck : ∀ i a, ¬ IsImprovingFlip G ((biadjMatrixF (F := F) G) *ᵥ (x - xhat) + e) i a :=
      fun i a h ↦ by
        rw [← hs] at h
        unfold IsImprovingFlip at h
        omega
    simpa [flipDecodeAux] using residual_bound_of_stuck hG hE (le_of_lt hlt) hstuck
  | succ m ih =>
    intro xhat s hs hm hle_init hlt
    by_cases hex : ∃ i : L, ∃ a : F, IsImprovingFlip G s i a
    · rw [flipDecodeAux_succ_of_exists m xhat s hex]
      set i : L := hex.choose
      set a : F := hex.choose_spec.choose
      set xhat' : L → F := xhat + (Pi.single i a : L → F)
      set s' : R → F := flipResidual G s i a
      have himp : IsImprovingFlip G s i a := hex.choose_spec.choose_spec
      have hs'_eq : s' = (biadjMatrixF (F := F) G) *ᵥ (x - xhat') + e := by
        have hsub : x - xhat' = (x - xhat) - (Pi.single i a : L → F) := by
          dsimp only [xhat']; abel
        dsimp only [s']
        rw [hs, hsub, ← flipResidual_eq_mulVec]
      have hm' : hammingNorm s' ≤ m := by
        dsimp only [s']
        unfold IsImprovingFlip at himp
        omega
      have hle_init' : hammingNorm s' ≤ d_l * hammingNorm x + hammingNorm e := by
        dsimp only [s']
        unfold IsImprovingFlip at himp
        omega
      have hstep_wt : hammingNorm (x - xhat') ≤ hammingNorm (x - xhat) + 1 := by
        have hsub : x - xhat' = (x - xhat) + (-(Pi.single i a : L → F)) := by
          dsimp only [xhat']; abel
        rw [hsub]
        have htri := TauCeti.hammingNorm_add_le (x - xhat) (-(Pi.single i a : L → F))
        have hneg : hammingNorm (-(Pi.single i a : L → F)) =
            hammingNorm (Pi.single i a : L → F) := by
          simp [hammingNorm]
        have h1 : hammingNorm (Pi.single i a : L → F) ≤ 1 := by
          have hsub_s : (Finset.univ.filter fun l : L ↦ (Pi.single i a : L → F) l ≠ 0) ⊆ {i} := by
            intro l hl
            rw [Finset.mem_filter] at hl
            rw [Finset.mem_singleton]
            by_contra hne
            exact hl.2 (by simp [hne])
          exact (Finset.card_le_card hsub_s).trans (by simp)
        omega
      have hlt' : hammingNorm (x - xhat') < K := by
        by_contra hge
        have heqK : hammingNorm (x - xhat') = K := by omega
        have hexp := biadjMatrixF_uniqueNeighbor_expand (F := F) hG hE (le_of_eq heqK)
        rw [heqK] at hexp
        have htri : hammingNorm ((biadjMatrixF (F := F) G) *ᵥ (x - xhat')) ≤
            hammingNorm s' + hammingNorm e := by
          have hdecomp : (biadjMatrixF (F := F) G) *ᵥ (x - xhat') = s' + (-e) := by
            rw [hs'_eq]; abel
          rw [hdecomp]
          have hneg : hammingNorm (-e) = hammingNorm e := by simp [hammingNorm]
          exact (TauCeti.hammingNorm_add_le s' (-e)).trans (by omega)
        have htri_r : (hammingNorm ((biadjMatrixF (F := F) G) *ᵥ (x - xhat')) : ℝ) ≤
            (d_l : ℝ) * (hammingNorm x : ℝ) + 2 * (hammingNorm e : ℝ) := by
          have hnat : hammingNorm ((biadjMatrixF (F := F) G) *ᵥ (x - xhat')) ≤
              d_l * hammingNorm x + 2 * hammingNorm e := by
            omega
          exact_mod_cast hnat
        linarith
      exact ih xhat' s' hs'_eq hm' hle_init' hlt'
    · rw [flipDecodeAux_succ_of_not_exists m xhat s hex]
      push Not at hex
      have hstuck : ∀ i a, ¬ IsImprovingFlip G ((biadjMatrixF (F := F) G) *ᵥ (x - xhat) + e) i a :=
        fun i a ↦ hs ▸ hex i a
      exact residual_bound_of_stuck hG hE (le_of_lt hlt) hstuck

/-- **Sipser–Spielman / Spielman Noisy-Syndrome Flip Decoding Theorem**:
for a `d_ℓ`-left-bounded `(K, (1 - δ) d_ℓ)`-vertex expander `G` with `0 < d_ℓ` and `δ < 1 / 4`,
whenever `d_ℓ · wt(x) + 2 · wt(e) < (1 - 2δ) d_ℓ K`, `expanderNoisyFlipDecode` recovers `x̂`
satisfying `wt(x - x̂) ≤ (2 / ((1 - 4δ) d_ℓ)) · wt(e)`. -/
theorem expanderNoisyFlipDecode_correct {F L R : Type*} [Field F] [DecidableEq F]
    [Fintype L] [Fintype R] [DecidableEq L] {G : L → R → Prop} [∀ l r, Decidable (G l r)]
    {d_l K : ℕ} {δ : ℝ}
    (hG : Cslib.Bipartite.IsLeftBounded G d_l) (hd : 0 < d_l) (hδ : δ < 1 / 4)
    (hE : Cslib.Bipartite.IsVertexExpander G K ((1 - δ) * (d_l : ℝ)))
    {x : L → F} {e : R → F}
    (hbudget : (d_l : ℝ) * (hammingNorm x : ℝ) + 2 * (hammingNorm e : ℝ) <
      (1 - 2 * δ) * (d_l : ℝ) * (K : ℝ)) :
    (hammingNorm (x - expanderNoisyFlipDecode G ((biadjMatrixF (F := F) G) *ᵥ x + e)) : ℝ) ≤
      (2 / ((1 - 4 * δ) * (d_l : ℝ))) * (hammingNorm e : ℝ) := by
  have hd_pos : (0 : ℝ) < d_l := Nat.cast_pos.mpr hd
  have h14_pos : 0 < (1 - 4 * δ) * (d_l : ℝ) := mul_pos (by linarith) hd_pos
  have hlt0 : hammingNorm (x - 0) < K := by
    rw [sub_zero]
    rcases K.eq_zero_or_pos with rfl | hK_pos
    · exfalso
      simp only [Nat.cast_zero, mul_zero] at hbudget
      have hx_nn : (0 : ℝ) ≤ (hammingNorm x : ℝ) := Nat.cast_nonneg _
      have he_nn : (0 : ℝ) ≤ (hammingNorm e : ℝ) := Nat.cast_nonneg _
      nlinarith
    · by_cases hL : IsEmpty L
      · have hx0 : hammingNorm x = 0 := by
          simp [hammingNorm]
        omega
      · rw [not_isEmpty_iff] at hL
        obtain ⟨l₀⟩ := hL
        have h1 : (1 - δ) * (d_l : ℝ) * (({l₀} : Finset L).card : ℝ) ≤
            ((Cslib.Bipartite.neighbors G {l₀}).card : ℝ) :=
          hE {l₀} (by simp; omega)
        have h2 : ((Cslib.Bipartite.neighbors G {l₀}).card : ℝ) ≤
            (d_l : ℝ) * (({l₀} : Finset L).card : ℝ) := by
          exact_mod_cast Cslib.Bipartite.card_neighbors_le hG {l₀}
        simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h1 h2
        have hδ_nn : 0 ≤ δ := by nlinarith
        have he_nn : (0 : ℝ) ≤ (hammingNorm e : ℝ) := Nat.cast_nonneg _
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
        have hlt_r : (hammingNorm x : ℝ) < (K : ℝ) := by nlinarith
        exact_mod_cast hlt_r
  have hinit : hammingNorm ((biadjMatrixF (F := F) G) *ᵥ (x - 0) + e) ≤
      d_l * hammingNorm x + hammingNorm e := by
    rw [sub_zero]
    exact (TauCeti.hammingNorm_add_le _ e).trans
      (Nat.add_le_add_right (biadjMatrixF_hammingNorm_mulVec_le (F := F) hG x) _)
  have hinv := flipDecodeAux_invariant (F := F) hG hE hbudget
    (hammingNorm ((biadjMatrixF (F := F) G) *ᵥ x + e)) 0
    ((biadjMatrixF (F := F) G) *ᵥ x + e) (by rw [sub_zero]) le_rfl (by rwa [sub_zero] at hinit) hlt0
  change (1 - 4 * δ) * (d_l : ℝ) *
    (hammingNorm (x - expanderNoisyFlipDecode G ((biadjMatrixF (F := F) G) *ᵥ x + e)) : ℝ) ≤
      2 * (hammingNorm e : ℝ) at hinv
  rw [div_mul_eq_mul_div, le_div_iff₀ h14_pos]
  linarith

/-- Noiseless specialization of `expanderNoisyFlipDecode_correct`: for `e = 0` and any
`t < (1 - 2δ) K`, `expanderNoisyFlipDecode` is an exact noiseless syndrome decoder
for `biadjMatrixF G` up to weight `t`. -/
theorem isSyndromeDecoder_expanderNoisyFlipDecode {F L R : Type*} [Field F] [DecidableEq F]
    [Fintype L] [Fintype R] [DecidableEq L] {G : L → R → Prop} [∀ l r, Decidable (G l r)]
    {d_l K t : ℕ} {δ : ℝ}
    (hG : Cslib.Bipartite.IsLeftBounded G d_l) (hd : 0 < d_l) (hδ : δ < 1 / 4)
    (hE : Cslib.Bipartite.IsVertexExpander G K ((1 - δ) * (d_l : ℝ)))
    (ht : (t : ℝ) < (1 - 2 * δ) * (K : ℝ)) :
    IsSyndromeDecoder (biadjMatrixF (F := F) G) t (expanderNoisyFlipDecode G) := by
  intro x hx
  have hd_pos : (0 : ℝ) < d_l := Nat.cast_pos.mpr hd
  have hbudget : (d_l : ℝ) * (hammingNorm x : ℝ) + 2 * (hammingNorm (0 : R → F) : ℝ) <
      (1 - 2 * δ) * (d_l : ℝ) * (K : ℝ) := by
    rw [hammingNorm_zero, Nat.cast_zero, mul_zero, add_zero]
    have hx_r : (hammingNorm x : ℝ) ≤ (t : ℝ) := by exact_mod_cast hx
    nlinarith
  have hbd := expanderNoisyFlipDecode_correct (F := F) hG hd hδ hE hbudget
  rw [add_zero, hammingNorm_zero, Nat.cast_zero, mul_zero] at hbd
  have hnn : (0 : ℝ) ≤ (hammingNorm (x - expanderNoisyFlipDecode G
      ((biadjMatrixF (F := F) G) *ᵥ x)) : ℝ) := Nat.cast_nonneg _
  have h0 : hammingNorm (x - expanderNoisyFlipDecode G
      ((biadjMatrixF (F := F) G) *ᵥ x)) = 0 := by
    have : (hammingNorm (x - expanderNoisyFlipDecode G
        ((biadjMatrixF (F := F) G) *ᵥ x)) : ℝ) = 0 := le_antisymm hbd hnn
    exact_mod_cast this
  exact (sub_eq_zero.mp (hammingNorm_eq_zero.mp h0)).symm

end ExpanderFlipDecoder

/-! ### 3. Corollary 3.4: Repaired expander HGP instantiation and literal disproofs -/

section CorExpander

/-- **Corollary 3.4 (Repaired)**:
for a `d_ℓ`-left-bounded `(K, (1 - δ) d_ℓ)`-vertex expander `G` (`0 < d_ℓ`, `δ < 1 / 4`, where
`K = ⌊γ |L|⌋` in the paper's notation) over a characteristic-`2` field `F` with
`H = biadjMatrixF G`, nontrivial code `C = H.checkedBy`, and systematic parity-check matrix
`[I | P]` for `C^{(2)}`:
1. `HGP(H', H')` has exact parameters `[[8 n², 2 k², 2 d]]` with `K < d`;
2. for every `t < (1 - 2δ) K`, `hgpNoisyDecodeX` instantiated with `expanderNoisyFlipDecode`
   decodes every quantum error `(x, y)` of weight `hammingNorm x + hammingNorm y ≤ t` modulo
   `zStabilizer`. -/
theorem cor_expander_repaired {F L R r k : Type*} [Field F] [CharP F 2] [DecidableEq F]
    [Fintype L] [Fintype R] [Fintype r] [Fintype k]
    [DecidableEq L] [DecidableEq r] [DecidableEq k]
    {G : L → R → Prop} [∀ l r, Decidable (G l r)] {d_l K t : ℕ} {δ : ℝ}
    (hG : Cslib.Bipartite.IsLeftBounded G d_l) (hd : 0 < d_l) (hδ : δ < 1 / 4)
    (hE : Cslib.Bipartite.IsVertexExpander G K ((1 - δ) * (d_l : ℝ)))
    (ht : (t : ℝ) < (1 - 2 * δ) * (K : ℝ))
    (hC_ne : (biadjMatrixF (F := F) G).checkedBy ≠ ⊥)
    (e : r ⊕ k ≃ L ⊕ L) {P : Matrix r k F}
    (hsys : (sysParityCheck P).checkedBy =
      TauCeti.reindex (duplicatedCode (biadjMatrixF (F := F) G).checkedBy) e) :
    let H : Matrix R L F := biadjMatrixF G
    let H' := noisyHPrime P
    let Q := hgpCSS H' H'
    Fintype.card (((r ⊕ k) × (r ⊕ k)) ⊕ ((r ⊕ k) × (r ⊕ k))) = 8 * (Fintype.card L) ^ 2 ∧
      Q.logicalDim = 2 * (Module.finrank F H.checkedBy) ^ 2 ∧
      Q.minDistance = 2 * (H.checkedBy : Set (L → F)).hammingMinDist ∧
      K < (H.checkedBy : Set (L → F)).hammingMinDist ∧
      ∀ (x y : (r ⊕ k) × (r ⊕ k) → F), hammingNorm x + hammingNorm y ≤ t →
        let res := hgpNoisyDecodeX P (duplicatedSysDecode H e (expanderNoisyFlipDecode G))
          (hgpHX H' H' *ᵥ Sum.elim x y)
        Sum.elim res.1 res.2 - Sum.elim x y ∈ Q.zStabilizer := by
  have hparams := thm_main_formal_noisy_params hC_ne e hsys
  have hNontriv : ((biadjMatrixF (F := F) G).checkedBy : Set (L → F)).Nontrivial := by
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    exact ⟨c, hc, 0, Submodule.zero_mem _, hc0⟩
  have hdist_gt : K < ((biadjMatrixF (F := F) G).checkedBy : Set (L → F)).hammingMinDist := by
    obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hNontriv
    have hgt := expander_code_hammingNorm_gt (F := F) hG hd (by linarith) hE
      ((biadjMatrixF (F := F) G).checkedBy.sub_mem hx hy) (sub_ne_zero.mpr hxy)
    have hnorm : hammingNorm (x - y) = hammingDist x y := by
      simp [hammingNorm, hammingDist, sub_eq_zero]
    rw [hnorm, hdist] at hgt
    exact hgt
  have hso : (sysParityCheck P).checkedBy.IsSelfOrthogonal := by
    rw [hsys]
    have hso2 := isSelfOrthogonal_duplicatedCode (biadjMatrixF (F := F) G).checkedBy
    rw [Submodule.isSelfOrthogonal_iff_le] at hso2 ⊢
    intro u hu
    rw [Submodule.mem_euclideanDual]
    intro v hv
    obtain ⟨u', hu', hu_eq⟩ := TauCeti.mem_reindex.mp hu
    obtain ⟨v', hv', hv_eq⟩ := TauCeti.mem_reindex.mp hv
    have hdot : v ⬝ᵥ u = v' ⬝ᵥ u' := by
      simp only [dotProduct]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [hu_eq a, hv_eq a]
    rw [hdot]
    exact Submodule.mem_euclideanDual.mp (hso2 hu') v' hv'
  have hH_pcm : (biadjMatrixF (F := F) G).checkedBy.IsParityCheckMatrix
      (biadjMatrixF (F := F) G) :=
    TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mpr fun _ ↦ Matrix.mem_checkedBy_iff
  have hD_base := isSyndromeDecoder_expanderNoisyFlipDecode (F := F) hG hd hδ hE ht
  have hD_sys := isSyndromeDecoder_duplicatedSysDecode hH_pcm e hsys hD_base
  refine ⟨hparams.1, hparams.2.1, hparams.2.2, hdist_gt, fun x y hwt ↦ ?_⟩
  exact thm_main_formal_noisy_noiseless_decodeX hso hD_sys x y hwt

/-- **Disproof of the literal `4 n²` length in Corollary 3.4**:
for any code of positive length `n ≥ 1`, the physical block length of `HGP(H', H')` is `8 n²`,
never `4 n²`. -/
theorem cor_expander_length_ne_four_mul_sq {ι r k : Type*}
    [Fintype ι] [Fintype r] [Fintype k] (hn : 1 ≤ Fintype.card ι)
    (e : r ⊕ k ≃ ι ⊕ ι) :
    Fintype.card (((r ⊕ k) × (r ⊕ k)) ⊕ ((r ⊕ k) × (r ⊕ k))) ≠ 4 * (Fintype.card ι) ^ 2 := by
  have hcard : Fintype.card (((r ⊕ k) × (r ⊕ k)) ⊕ ((r ⊕ k) × (r ⊕ k))) =
      8 * (Fintype.card ι) ^ 2 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_congr e, Fintype.card_sum]
    ring
  rw [hcard]
  have hsq : 0 < (Fintype.card ι) ^ 2 := by positivity
  omega

/-- **Disproof of linear-in-`|Qubits|` error correction in Corollary 3.4**:
for any nontrivial code `C` of length `n`, once `2 d ≤ γ (1 - 2δ) · (8 n²)` (which holds for all
sufficiently large `n` since `d ≤ n`), `HGP(H', H')` admits a nontrivial logical operator `v`
(zero syndrome) with `wt(v) = 2 d ≤ γ (1 - 2δ) |Qubits|`, so no syndrome decoder can correct all
qubit error patterns of weight `≤ γ (1 - 2δ) |Qubits|`. -/
theorem cor_expander_linear_qubit_error_impossible {F ι r k : Type*} [Field F] [CharP F 2]
    [DecidableEq F] [Fintype ι] [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k]
    {C : TauCeti.LinearCode F ι} (hC_ne : C ≠ ⊥)
    (e : r ⊕ k ≃ ι ⊕ ι) {P : Matrix r k F}
    (hsys : (sysParityCheck P).checkedBy = TauCeti.reindex (duplicatedCode C) e)
    {γ δ : ℝ}
    (hbig : (2 * (C : Set (ι → F)).hammingMinDist : ℝ) ≤
      γ * (1 - 2 * δ) * (8 * (Fintype.card ι) ^ 2 : ℝ)) :
    let H' := noisyHPrime P
    let Q := hgpCSS H' H'
    ∃ v ∈ Q.nontrivialLogicalSet,
      (hammingNorm v : ℝ) ≤
        γ * (1 - 2 * δ) *
          (Fintype.card (((r ⊕ k) × (r ⊕ k)) ⊕ ((r ⊕ k) × (r ⊕ k))) : ℝ) := by
  intro H' Q
  have hparams := thm_main_formal_noisy_params hC_ne e hsys
  have hpos_k : 0 < Module.finrank F C :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hC_ne)
  have hdim_pos : 0 < Q.logicalDim := by
    rw [hparams.2.1]
    positivity
  obtain ⟨v, hv_log, hv_wt⟩ := Q.exists_hammingNorm_eq_minDistance hdim_pos
  refine ⟨v, hv_log, ?_⟩
  rw [hv_wt, hparams.2.2, hparams.1]
  push_cast at hbig ⊢
  exact hbig

end CorExpander

/-! ### 4. Concrete non-vacuity witness on the Fano plane expander code -/

section FanoWitness

/-- Point-line incidence relation of the Fano plane `PG(2, 2)` indexed by `Fin 7`:
vertex `l` is adjacent to check `r` iff `r ∈ {l, l + 1, l + 3} (mod 7)` (a cyclic `(7, 3, 1)`
difference set). -/
@[expose] def fanoGraph (l r : Fin 7) : Prop :=
  (r.1 + 7 - l.1) % 7 = 0 ∨ (r.1 + 7 - l.1) % 7 = 1 ∨ (r.1 + 7 - l.1) % 7 = 3

instance instDecidableFanoGraph (l r : Fin 7) : Decidable (fanoGraph l r) := by
  unfold fanoGraph
  infer_instance

/-- Concrete non-vacuity witness for `expander_code_hammingNorm_gt` and
`isSyndromeDecoder_expanderNoisyFlipDecode`: the Fano plane `fanoGraph` is `3`-left-bounded,
is a `(2, (1 - 1/6) * 3)`-vertex expander (`δ = 1/6 < 1/4`), defines a nontrivial binary expander
code (`[7, 3, 4]₂` simplex code) of distance `> 2`, and `expanderNoisyFlipDecode fanoGraph`
decodes all weight-`1` errors exactly. -/
theorem witness_fano_expander_decode :
    Cslib.Bipartite.IsLeftBounded fanoGraph 3 ∧
      Cslib.Bipartite.IsVertexExpander fanoGraph 2 ((1 - (1 : ℝ) / 6) * (3 : ℕ)) ∧
      (biadjMatrixF (F := ZMod 2) fanoGraph).checkedBy ≠ ⊥ ∧
      IsSyndromeDecoder (biadjMatrixF (F := ZMod 2) fanoGraph) 1
        (expanderNoisyFlipDecode fanoGraph) := by
  have hG : Cslib.Bipartite.IsLeftBounded fanoGraph 3 := by
    intro l
    rw [Finset.bipartiteAbove, Finset.card_filter, Fin.sum_univ_seven]
    fin_cases l <;> decide
  have hE : Cslib.Bipartite.IsVertexExpander fanoGraph 2 ((1 - (1 : ℝ) / 6) * (3 : ℕ)) := by
    intro S hS
    have hnat : 5 * S.card ≤ 2 * (Cslib.Bipartite.neighbors fanoGraph S).card := by
      rcases Nat.lt_or_eq_of_le hS with hlt | h2
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | h1
        · have hS0 : S.card = 0 := by omega
          simp [hS0]
        · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp h1
          rw [Finset.card_singleton, Cslib.Bipartite.neighbors, Finset.card_filter,
            Fin.sum_univ_seven]
          simp only [Finset.mem_singleton, exists_eq_left]
          fin_cases l <;> decide
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        rw [Finset.card_pair hab, Cslib.Bipartite.neighbors, Finset.card_filter,
          Fin.sum_univ_seven]
        simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
    have hreal : (5 : ℝ) * (S.card : ℝ) ≤
        2 * ((Cslib.Bipartite.neighbors fanoGraph S).card : ℝ) := by
      exact_mod_cast hnat
    push_cast
    linarith
  have hne : (biadjMatrixF (F := ZMod 2) fanoGraph).checkedBy ≠ ⊥ := by
    intro hbot
    let c : Fin 7 → ZMod 2 := fun i ↦ if i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 5 then 1 else 0
    have hc_mem : c ∈ (biadjMatrixF (F := ZMod 2) fanoGraph).checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      ext r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, biadjMatrixF_apply, Pi.zero_apply,
        c]
      fin_cases r <;> decide
    have hc0 : c = 0 := by
      rw [hbot, Submodule.mem_bot] at hc_mem
      exact hc_mem
    have : c 1 = 0 := congrFun hc0 1
    revert this; decide
  have hdec := isSyndromeDecoder_expanderNoisyFlipDecode (F := ZMod 2) hG (by omega)
    (by norm_num : (1 : ℝ) / 6 < 1 / 4) hE (t := 1) (by norm_num)
  exact ⟨hG, hE, hne, hdec⟩

end FanoWitness

end Papers.arxiv_2510_07602

end
