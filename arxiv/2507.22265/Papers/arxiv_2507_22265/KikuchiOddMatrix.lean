module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22265.KikuchiOddReg
public import Papers.arxiv_2507_22265.SpectralTrace

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Arity Paired Kikuchi Matrices and Reweighted Spectral Value Bound (Claim 4.1)

Constructs the symmetric paired Kikuchi matrix `A^{(t)}_b` and reweighted matrix `B^{(t)}_b`
from regularized odd-arity good pairs (`KikuchiOddReg`), proves the exact quadratic-form
identity, and establishes **Claim 4.1** (`claim_value_as_quadratic_form_odd`, `main.tex:586-596`).
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Matrix Cslib.BitString
open scoped BigOperators

/-- An ordered distinct clause pair `(j, c, c')` inside bucket `j` of a level list `bs`. -/
abbrev OddPairIdx {n m : ℕ} (bs : List (PeelBucket n m)) :=
  Fin bs.length × Fin m × Fin m

/-- Predicate that `(j, c, c')` is an active distinct ordered clause pair in `bs`. -/
def IsActiveOddPair {n m : ℕ} (bs : List (PeelBucket n m)) (p : OddPairIdx bs) : Prop :=
  p.2.1 ∈ (bs.get p.1).clauses ∧ p.2.2 ∈ (bs.get p.1).clauses.erase p.2.1

/-- Decidability of `IsActiveOddPair`. -/
instance instDecidableIsActiveOddPair {n m : ℕ} (bs : List (PeelBucket n m))
    (p : OddPairIdx bs) : Decidable (IsActiveOddPair bs p) :=
  inferInstanceAs (Decidable (p.2.1 ∈ (bs.get p.1).clauses ∧
    p.2.2 ∈ (bs.get p.1).clauses.erase p.2.1))

/-- First clause of an active odd pair belongs to its bucket. -/
theorem IsActiveOddPair.fst_mem {n m : ℕ} {bs : List (PeelBucket n m)} {p : OddPairIdx bs}
    (h : IsActiveOddPair bs p) : p.2.1 ∈ (bs.get p.1).clauses :=
  h.1

/-- Second clause of an active odd pair belongs to its bucket erased of the first clause. -/
theorem IsActiveOddPair.snd_mem_erase {n m : ℕ} {bs : List (PeelBucket n m)} {p : OddPairIdx bs}
    (h : IsActiveOddPair bs p) : p.2.2 ∈ (bs.get p.1).clauses.erase p.2.1 :=
  h.2

/-- Total number of active ordered distinct pairs across `L` buckets of size `τ` is
`L * (τ * (τ - 1))`. -/
theorem card_activeOddPairs {n m τ : ℕ} (bs : List (PeelBucket n m))
    (hcard : ∀ b ∈ bs, #b.clauses = τ) :
    #({p : OddPairIdx bs | IsActiveOddPair bs p} : Finset (OddPairIdx bs)) =
      bs.length * (τ * (τ - 1)) := by
  classical
  have hsum :
      #({p : OddPairIdx bs | IsActiveOddPair bs p} : Finset (OddPairIdx bs)) =
      ∑ j : Fin bs.length, ∑ c ∈ (bs.get j).clauses, #((bs.get j).clauses.erase c) := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have h1 : ∀ c : Fin m,
        (∑ c' : Fin m, if IsActiveOddPair bs (j, c, c') then (1 : ℕ) else 0) =
        if c ∈ (bs.get j).clauses then #((bs.get j).clauses.erase c) else 0 := by
      intro c
      by_cases hc : c ∈ (bs.get j).clauses
      · rw [ite_eq_left hc]
        have hcond : ∀ c' : Fin m,
            IsActiveOddPair bs (j, c, c') ↔ c' ∈ (bs.get j).clauses.erase c :=
          fun c' ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩
        simp_rw [hcond, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul,
          mul_one]
      · rw [ite_eq_right hc]
        exact sum_eq_zero fun c' _ ↦ ite_eq_right fun h ↦ hc h.1
    simp_rw [h1, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [hsum]
  calc ∑ j : Fin bs.length, ∑ c ∈ (bs.get j).clauses, #((bs.get j).clauses.erase c)
      = ∑ j : Fin bs.length, ∑ _c ∈ (bs.get j).clauses, (τ - 1) := by
          refine sum_congr rfl fun j _ ↦ sum_congr rfl fun c hc ↦ ?_
          rw [card_erase_of_mem hc, hcard _ (List.get_mem bs j)]
    _ = ∑ _j : Fin bs.length, τ * (τ - 1) := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [sum_const, hcard _ (List.get_mem bs j), smul_eq_mul]
    _ = bs.length * (τ * (τ - 1)) := by simp

/-- Level-`t` paired Kikuchi matrix `A^{(t)}_b` (`main.tex:570`): entry `(S, T)` sums
`w_c w_{c'} b_c b_{c'}` over all active ordered pairs `(j, c, c')` such that
`S ∈ G.pairs j c c'` and `T = symmDiff S (pairEdge c c')`. -/
noncomputable def oddKikuchiMatrix {k n m r s Δ : ℕ} {bs : List (PeelBucket n m)}
    (ψ : WeightedKXORScheme k n m) (G : OddLevelGoodPairs ψ.hypergraph bs s Δ (r := r))
    (b : Fin m → Bool) :
    Matrix (OddKikuchiVert n r) (OddKikuchiVert n r) ℝ :=
  fun S T ↦
    ∑ p : OddPairIdx bs,
      if IsActiveOddPair bs p ∧ S ∈ G.pairs p.1 p.2.1 p.2.2 ∧
          T.1 = symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2) then
        (ψ.weights p.2.1 * ψ.weights p.2.2) * (signVal (b p.2.1) * signVal (b p.2.2))
      else 0

/-- Entry formula for `oddKikuchiMatrix`. -/
theorem oddKikuchiMatrix_apply {k n m r s Δ : ℕ} {bs : List (PeelBucket n m)}
    (ψ : WeightedKXORScheme k n m) (G : OddLevelGoodPairs ψ.hypergraph bs s Δ (r := r))
    (b : Fin m → Bool) (S T : OddKikuchiVert n r) :
    oddKikuchiMatrix ψ G b S T =
      ∑ p : OddPairIdx bs,
        if IsActiveOddPair bs p ∧ S ∈ G.pairs p.1 p.2.1 p.2.2 ∧
            T.1 = symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2) then
          (ψ.weights p.2.1 * ψ.weights p.2.2) * (signVal (b p.2.1) * signVal (b p.2.2))
        else 0 := by
  rfl

/-- `oddKikuchiMatrix` is real symmetric (`IsHermitian`). -/
theorem oddKikuchiMatrix_isHermitian {k n m r s Δ : ℕ} {bs : List (PeelBucket n m)}
    (ψ : WeightedKXORScheme k n m) (G : OddLevelGoodPairs ψ.hypergraph bs s Δ (r := r))
    (b : Fin m → Bool) :
    (oddKikuchiMatrix ψ G b).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext S T
  simp only [Matrix.transpose_apply, oddKikuchiMatrix]
  refine sum_congr rfl fun p _ ↦ ?_
  have hiff :
      (IsActiveOddPair bs p ∧ T ∈ G.pairs p.1 p.2.1 p.2.2 ∧
        S.1 = symmDiff T.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2)) ↔
      (IsActiveOddPair bs p ∧ S ∈ G.pairs p.1 p.2.1 p.2.2 ∧
        T.1 = symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2)) := by
    constructor
    · rintro ⟨hact, hTmem, hST⟩
      have hTS : T.1 = symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2) := by
        rw [hST, symmDiff_symmDiff_cancel_right]
      exact ⟨hact, G.symm p.1 p.2.1 hact.1 p.2.2 hact.2 T hTmem S hST, hTS⟩
    · rintro ⟨hact, hSmem, hTS⟩
      have hST : S.1 = symmDiff T.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2) := by
        rw [hTS, symmDiff_symmDiff_cancel_right]
      exact ⟨hact, G.symm p.1 p.2.1 hact.1 p.2.2 hact.2 S hSmem T hTS, hST⟩
  simp only [hiff]

/-- Exact quadratic-form identity for `oddKikuchiMatrix` (`main.tex:592`):
`(x^{⊙ r})^T A^{(t)}_b (x^{⊙ r})` equals `oddGoodMult n r s` times the off-diagonal paired
within-bucket sum. -/
theorem oddKikuchi_quadForm_eq {k n m r s Δ : ℕ} {bs : List (PeelBucket n m)}
    (ψ : WeightedKXORScheme k n m) (G : OddLevelGoodPairs ψ.hypergraph bs s Δ (r := r))
    (b : Fin m → Bool) (x : Fin n → Bool) :
    (oddKikuchiLift x) ⬝ᵥ ((oddKikuchiMatrix ψ G b) *ᵥ (oddKikuchiLift x)) =
      (oddGoodMult n r s : ℝ) *
        ∑ j : Fin bs.length,
          let bkt := bs.get j
          ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
            (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
              (chi ℝ (trimEdge ψ.hypergraph bkt c) x *
                chi ℝ (trimEdge ψ.hypergraph bkt c') x) := by
  classical
  simp only [dotProduct, mulVec, oddKikuchiMatrix, mul_sum, sum_mul]
  -- Swap sums: outer sum over `p : OddPairIdx bs`, inner over `S, T`
  have h1 :
      (∑ S : OddKikuchiVert n r, ∑ T : OddKikuchiVert n r, ∑ p : OddPairIdx bs,
        oddKikuchiLift x S *
          ((if IsActiveOddPair bs p ∧ S ∈ G.pairs p.1 p.2.1 p.2.2 ∧
              T.1 = symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2) then
            (ψ.weights p.2.1 * ψ.weights p.2.2) * (signVal (b p.2.1) * signVal (b p.2.2))
          else 0) * oddKikuchiLift x T)) =
      ∑ p : OddPairIdx bs, ∑ S : OddKikuchiVert n r, ∑ T : OddKikuchiVert n r,
        if IsActiveOddPair bs p ∧ S ∈ G.pairs p.1 p.2.1 p.2.2 ∧
            T.1 = symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2) then
          (ψ.weights p.2.1 * ψ.weights p.2.2) * (signVal (b p.2.1) * signVal (b p.2.2)) *
            (oddKikuchiLift x S * oddKikuchiLift x T)
        else 0 := by
    calc _ = ∑ S : OddKikuchiVert n r, ∑ p : OddPairIdx bs, ∑ T : OddKikuchiVert n r,
              oddKikuchiLift x S *
                ((if IsActiveOddPair bs p ∧ S ∈ G.pairs p.1 p.2.1 p.2.2 ∧
                    T.1 = symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2) then
                  (ψ.weights p.2.1 * ψ.weights p.2.2) * (signVal (b p.2.1) * signVal (b p.2.2))
                else 0) * oddKikuchiLift x T) :=
            sum_congr rfl fun S _ ↦ sum_comm
      _ = ∑ p : OddPairIdx bs, ∑ S : OddKikuchiVert n r, ∑ T : OddKikuchiVert n r, _ := sum_comm
      _ = _ := by
          refine sum_congr rfl fun p _ ↦ sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
          split_ifs <;> ring
  rw [h1]
  have hper_p : ∀ p : OddPairIdx bs,
      (∑ S : OddKikuchiVert n r, ∑ T : OddKikuchiVert n r,
        if IsActiveOddPair bs p ∧ S ∈ G.pairs p.1 p.2.1 p.2.2 ∧
            T.1 = symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2) then
          (ψ.weights p.2.1 * ψ.weights p.2.2) * (signVal (b p.2.1) * signVal (b p.2.2)) *
            (oddKikuchiLift x S * oddKikuchiLift x T)
        else 0) =
      if IsActiveOddPair bs p then
        (oddGoodMult n r s : ℝ) *
          ((ψ.weights p.2.1 * ψ.weights p.2.2) * (signVal (b p.2.1) * signVal (b p.2.2)) *
            (chi ℝ (trimEdge ψ.hypergraph (bs.get p.1) p.2.1) x *
              chi ℝ (trimEdge ψ.hypergraph (bs.get p.1) p.2.2) x))
      else 0 := by
    intro p
    by_cases hact : IsActiveOddPair bs p
    · rw [ite_eq_left hact]
      have hinner : ∀ S : OddKikuchiVert n r,
          (∑ T : OddKikuchiVert n r,
            if IsActiveOddPair bs p ∧ S ∈ G.pairs p.1 p.2.1 p.2.2 ∧
                T.1 = symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2) then
              (ψ.weights p.2.1 * ψ.weights p.2.2) * (signVal (b p.2.1) * signVal (b p.2.2)) *
                (oddKikuchiLift x S * oddKikuchiLift x T)
            else 0) =
          if S ∈ G.pairs p.1 p.2.1 p.2.2 then
            (ψ.weights p.2.1 * ψ.weights p.2.2) * (signVal (b p.2.1) * signVal (b p.2.2)) *
              (chi ℝ (trimEdge ψ.hypergraph (bs.get p.1) p.2.1) x *
                chi ℝ (trimEdge ψ.hypergraph (bs.get p.1) p.2.2) x)
          else 0 := by
        intro S
        by_cases hS : S ∈ G.pairs p.1 p.2.1 p.2.2
        · rw [ite_eq_left hS]
          have hgood := G.good p.1 p.2.1 hact.1 p.2.2 hact.2 S hS
          have he₁ : #(copy1Edge ψ.hypergraph (bs.get p.1) p.2.1) = s := by
            rw [card_copy1Edge]; exact G.trim_card p.1 p.2.1 hact.1
          have he₂ : #(copy2Edge ψ.hypergraph (bs.get p.1) p.2.2) = s := by
            rw [card_copy2Edge]; exact G.trim_card p.1 p.2.2 (mem_of_mem_erase hact.2)
          have hcard : #(symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2)) = r := by
            rw [pairEdge_eq]
            exact card_symmDiff_of_isBalancedInc S.2 he₁ he₂
              (disjoint_copy1Edge_copy2Edge _ _ _ _) hgood.isBalancedInc
          let T₀ : OddKikuchiVert n r :=
            ⟨symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2), hcard⟩
          rw [sum_eq_single T₀]
          · simp only [hact, hS, T₀, true_and, ↓reduceIte]
            rw [oddKikuchiLift_mul_eq_chi_trim ψ.hypergraph (bs.get p.1) p.2.1 p.2.2 x S T₀ rfl]
          · intro T _ hTne
            have hne : T.1 ≠ symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2) :=
              fun h ↦ hTne (Subtype.ext h)
            exact ite_eq_right fun h ↦ hne h.2.2
          · intro hmem
            exact absurd (mem_univ T₀) hmem
        · simp [hS]
      simp_rw [hinner, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
        G.card_eq p.1 p.2.1 hact.1 p.2.2 hact.2]
    · simp [hact]
  simp_rw [hper_p]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have h1c : ∀ c : Fin m,
      (∑ c' : Fin m,
        if IsActiveOddPair bs (j, c, c') then
          (oddGoodMult n r s : ℝ) *
            ((ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
              (chi ℝ (trimEdge ψ.hypergraph (bs.get j) c) x *
                chi ℝ (trimEdge ψ.hypergraph (bs.get j) c') x))
        else 0) =
      if c ∈ (bs.get j).clauses then
        ∑ c' ∈ (bs.get j).clauses.erase c,
          (oddGoodMult n r s : ℝ) *
            ((ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
              (chi ℝ (trimEdge ψ.hypergraph (bs.get j) c) x *
                chi ℝ (trimEdge ψ.hypergraph (bs.get j) c') x))
      else 0 := by
    intro c
    by_cases hc : c ∈ (bs.get j).clauses
    · rw [ite_eq_left hc]
      have hcond : ∀ c' : Fin m,
          IsActiveOddPair bs (j, c, c') ↔ c' ∈ (bs.get j).clauses.erase c :=
        fun c' ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩
      simp_rw [hcond, ← sum_filter, filter_mem_eq_inter, univ_inter]
    · rw [ite_eq_right hc]
      exact sum_eq_zero fun c' _ ↦ ite_eq_right fun h ↦ hc h.1
  simp_rw [h1c, ← sum_filter, filter_mem_eq_inter, univ_inter]

/-! ### Reweighted Odd-Arity Kikuchi Matrix and Spectral Level Bound -/

/-- Degree of vertex `S : OddKikuchiVert n r` in the regularized level-`t` Kikuchi multigraph. -/
def oddKikuchiDeg {k n m r s Δ : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (G : OddLevelGoodPairs H bs s Δ (r := r))
    (S : OddKikuchiVert n r) : ℕ :=
  #({p : OddPairIdx bs | IsActiveOddPair bs p ∧ S ∈ G.pairs p.1 p.2.1 p.2.2} :
      Finset (OddPairIdx bs))

/-- Formula for `oddKikuchiDeg`. -/
theorem oddKikuchiDeg_eq {k n m r s Δ : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (G : OddLevelGoodPairs H bs s Δ (r := r))
    (S : OddKikuchiVert n r) :
    oddKikuchiDeg G S =
      #({p : OddPairIdx bs | IsActiveOddPair bs p ∧ S ∈ G.pairs p.1 p.2.1 p.2.2} :
        Finset (OddPairIdx bs)) := by
  rfl

/-- Average degree `d_t = L * τ * (τ - 1) * oddGoodMult n r s / binom(2n, r)` of the
regularized level-`t` Kikuchi multigraph. -/
noncomputable def oddKikuchiAvgDeg (L τ n r s : ℕ) : ℝ :=
  ((L * (τ * (τ - 1)) * oddGoodMult n r s : ℕ) : ℝ) / ((2 * n).choose r : ℝ)

/-- Formula for `oddKikuchiAvgDeg`. -/
theorem oddKikuchiAvgDeg_eq (L τ n r s : ℕ) :
    oddKikuchiAvgDeg L τ n r s =
      ((L * (τ * (τ - 1)) * oddGoodMult n r s : ℕ) : ℝ) / ((2 * n).choose r : ℝ) := by
  rfl

/-- Positivity of `oddKikuchiAvgDeg` when `0 < L`, `2 ≤ τ`, `0 < oddGoodMult n r s`, and
`r ≤ 2 * n`. -/
theorem oddKikuchiAvgDeg_pos {L τ n r s : ℕ} (hL : 0 < L) (hτ : 2 ≤ τ)
    (hgood : 0 < oddGoodMult n r s) (hr : r ≤ 2 * n) :
    0 < oddKikuchiAvgDeg L τ n r s := by
  unfold oddKikuchiAvgDeg
  have hnum : 0 < L * (τ * (τ - 1)) * oddGoodMult n r s := by
    have hτ1 : 0 < τ - 1 := by omega
    positivity
  have hden : 0 < (2 * n).choose r := Nat.choose_pos hr
  positivity

/-- Sum of vertex degrees equals `d_t * binom(2n, r)`. -/
theorem sum_oddKikuchiDeg {k n m r s Δ τ : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (hcard : ∀ b ∈ bs, #b.clauses = τ) (hr : r ≤ 2 * n)
    (G : OddLevelGoodPairs H bs s Δ (r := r)) :
    (∑ S : OddKikuchiVert n r, (oddKikuchiDeg G S : ℝ)) =
      oddKikuchiAvgDeg bs.length τ n r s * ((2 * n).choose r : ℝ) := by
  classical
  have hch_ne : ((2 * n).choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  unfold oddKikuchiAvgDeg
  rw [div_mul_cancel₀ _ hch_ne]
  have hnat : ∑ S : OddKikuchiVert n r, oddKikuchiDeg G S =
      bs.length * (τ * (τ - 1)) * oddGoodMult n r s := by
    simp only [oddKikuchiDeg, card_filter]
    rw [sum_comm]
    have hper : ∀ p : OddPairIdx bs,
        (∑ S : OddKikuchiVert n r,
          if IsActiveOddPair bs p ∧ S ∈ G.pairs p.1 p.2.1 p.2.2 then (1 : ℕ) else 0) =
        if IsActiveOddPair bs p then oddGoodMult n r s else 0 := by
      intro p
      by_cases hact : IsActiveOddPair bs p
      · simp only [hact, true_and, ↓reduceIte]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_one,
          G.card_eq p.1 p.2.1 hact.1 p.2.2 hact.2]
      · simp [hact]
    simp_rw [hper, ← sum_filter, sum_const, smul_eq_mul, card_activeOddPairs bs hcard]
  exact_mod_cast hnat

/-- Diagonal reweighting entries `Γ_{S, S} = deg(S) + d_t` for the level-`t` Kikuchi matrix. -/
noncomputable def oddKikuchiGamma {k n m r s Δ : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (G : OddLevelGoodPairs H bs s Δ (r := r)) (τ : ℕ)
    (S : OddKikuchiVert n r) : ℝ :=
  (oddKikuchiDeg G S : ℝ) + oddKikuchiAvgDeg bs.length τ n r s

/-- Formula for `oddKikuchiGamma`. -/
theorem oddKikuchiGamma_eq {k n m r s Δ : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (G : OddLevelGoodPairs H bs s Δ (r := r)) (τ : ℕ)
    (S : OddKikuchiVert n r) :
    oddKikuchiGamma G τ S = (oddKikuchiDeg G S : ℝ) + oddKikuchiAvgDeg bs.length τ n r s := by
  rfl

/-- Positivity of `oddKikuchiGamma`. -/
theorem oddKikuchiGamma_pos {k n m r s Δ τ : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (hL : 0 < bs.length) (hτ : 2 ≤ τ)
    (hgood : 0 < oddGoodMult n r s) (hr : r ≤ 2 * n)
    (G : OddLevelGoodPairs H bs s Δ (r := r)) (S : OddKikuchiVert n r) :
    0 < oddKikuchiGamma G τ S := by
  unfold oddKikuchiGamma
  have h1 : (0 : ℝ) ≤ oddKikuchiDeg G S := Nat.cast_nonneg _
  have h2 := oddKikuchiAvgDeg_pos hL hτ hgood hr
  linarith

/-- Sum of `oddKikuchiGamma` over all vertices equals `2 * d_t * binom(2n, r)`. -/
theorem sum_oddKikuchiGamma {k n m r s Δ τ : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (hcard : ∀ b ∈ bs, #b.clauses = τ) (hr : r ≤ 2 * n)
    (G : OddLevelGoodPairs H bs s Δ (r := r)) :
    (∑ S : OddKikuchiVert n r, oddKikuchiGamma G τ S) =
      2 * oddKikuchiAvgDeg bs.length τ n r s * ((2 * n).choose r : ℝ) := by
  unfold oddKikuchiGamma
  rw [sum_add_distrib, sum_oddKikuchiDeg hcard hr G, sum_const, card_univ, card_oddKikuchiVert,
    nsmul_eq_mul]
  ring

/-- Reweighted symmetric level-`t` Kikuchi matrix `B^{(t)}_b = Γ^{-1/2} A^{(t)}_b Γ^{-1/2}`. -/
noncomputable def oddKikuchiReweighted {k n m r s Δ : ℕ} {bs : List (PeelBucket n m)}
    (ψ : WeightedKXORScheme k n m) (G : OddLevelGoodPairs ψ.hypergraph bs s Δ (r := r))
    (τ : ℕ) (b : Fin m → Bool) :
    Matrix (OddKikuchiVert n r) (OddKikuchiVert n r) ℝ :=
  reweightMatrix (oddKikuchiGamma G τ) (oddKikuchiMatrix ψ G b)

/-- Formula for `oddKikuchiReweighted`. -/
theorem oddKikuchiReweighted_eq {k n m r s Δ : ℕ} {bs : List (PeelBucket n m)}
    (ψ : WeightedKXORScheme k n m) (G : OddLevelGoodPairs ψ.hypergraph bs s Δ (r := r))
    (τ : ℕ) (b : Fin m → Bool) :
    oddKikuchiReweighted ψ G τ b =
      reweightMatrix (oddKikuchiGamma G τ) (oddKikuchiMatrix ψ G b) := by
  rfl

/-- `oddKikuchiReweighted` is real symmetric (`IsHermitian`). -/
theorem oddKikuchiReweighted_isHermitian {k n m r s Δ : ℕ} {bs : List (PeelBucket n m)}
    (ψ : WeightedKXORScheme k n m) (G : OddLevelGoodPairs ψ.hypergraph bs s Δ (r := r))
    (τ : ℕ) (b : Fin m → Bool) :
    (oddKikuchiReweighted ψ G τ b).IsHermitian :=
  reweightMatrix_isHermitian (oddKikuchiMatrix_isHermitian ψ G b)

/-- **Claim 4.1 (`claim: value as quadratic form odd k`, `main.tex:586-596`)**:
For any peeling level `t ∈ [1, k - 1]` with `0 < (P.buckets t).length`, `2 ≤ τ t`,
`0 < oddGoodMult n r (k - t)`, and `r ≤ 2 * n`, the squared normalized contribution of level `t`
satisfies:
`((∑_{c ∈ H_t} w_c b_c x_{e_c}) / m) ^ 2 ≤ (#H_t / m) ^ 2 * ((τ t)⁻¹ + 2 * ‖B^{(t)}_b‖_{2→2})`. -/
theorem claim_value_as_quadratic_form_odd {k n m r Δ : ℕ} (hm : 0 < m) (hr : r ≤ 2 * n)
    {ψ : WeightedKXORScheme k n m} {τ : ℕ → ℕ} (hτ : ∀ t, 1 ≤ τ t)
    (P : OddPeelDecomp ψ.hypergraph τ) {t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k - 1)
    (hL : 0 < (P.buckets t).length) (hτt : 2 ≤ τ t) (hgood : 0 < oddGoodMult n r (k - t))
    (G : OddLevelGoodPairs ψ.hypergraph (P.buckets t) (k - t) Δ (r := r))
    (b : Fin m → Bool) (x : Fin n → Bool) :
    ((∑ c ∈ P.levelEdges t,
        ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m) ^ 2 ≤
      (#(P.levelEdges t) : ℝ) ^ 2 / (m : ℝ) ^ 2 *
        (((τ t : ℝ))⁻¹ +
          2 * symmOpNorm (oddKikuchiReweighted ψ G (τ t) b)
            (oddKikuchiReweighted_isHermitian ψ G (τ t) b)) := by
  have hsq := P.sq_levelSum_div_le hm hτ ht1 htk b x
  have hquad := oddKikuchi_quadForm_eq ψ G b x
  have hgood_pos : (0 : ℝ) < oddGoodMult n r (k - t) := by exact_mod_cast hgood
  have hbil := abs_dotProduct_mulVec_le_reweighted
    (oddKikuchiGamma_pos hL hτt hgood hr G)
    (oddKikuchiMatrix_isHermitian ψ G b)
    (fun S ↦ (abs_oddKikuchiLift x S).le)
    (fun S ↦ (abs_oddKikuchiLift x S).le)
  rw [sum_oddKikuchiGamma (P.clauses_card t ht1 htk) hr G] at hbil
  have hch_ne : ((2 * n).choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  have hd_mul : oddKikuchiAvgDeg (P.buckets t).length (τ t) n r (k - t) *
      ((2 * n).choose r : ℝ) =
      ((P.buckets t).length : ℝ) * ((τ t : ℝ) * ((τ t - 1 : ℕ) : ℝ)) *
        (oddGoodMult n r (k - t) : ℝ) := by
    unfold oddKikuchiAvgDeg
    rw [div_mul_cancel₀ _ hch_ne]
    push_cast
    ring
  have hoff_le :
      (∑ j : Fin (P.buckets t).length,
        let bkt := (P.buckets t).get j
        ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
          (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
            (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
              chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x)) ≤
      2 * ((P.buckets t).length : ℝ) * ((τ t : ℝ) * ((τ t - 1 : ℕ) : ℝ)) *
        symmOpNorm (oddKikuchiReweighted ψ G (τ t) b)
          (oddKikuchiReweighted_isHermitian ψ G (τ t) b) := by
    have hle1 : (oddGoodMult n r (k - t) : ℝ) *
        (∑ j : Fin (P.buckets t).length,
          let bkt := (P.buckets t).get j
          ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
            (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
              (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
                chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x)) ≤
        symmOpNorm (oddKikuchiReweighted ψ G (τ t) b)
          (oddKikuchiReweighted_isHermitian ψ G (τ t) b) *
          (2 * oddKikuchiAvgDeg (P.buckets t).length (τ t) n r (k - t) *
            ((2 * n).choose r : ℝ)) := by
      have htri := le_abs_self
        ((oddKikuchiLift x) ⬝ᵥ ((oddKikuchiMatrix ψ G b) *ᵥ (oddKikuchiLift x)))
      have hquad' : (oddKikuchiLift x) ⬝ᵥ ((oddKikuchiMatrix ψ G b) *ᵥ (oddKikuchiLift x)) =
          (oddGoodMult n r (k - t) : ℝ) *
            ∑ j : Fin (P.buckets t).length,
              let bkt := (P.buckets t).get j
              ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
                (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
                  (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
                    chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x) := by
        simpa only [trimEdge_eq] using hquad
      rw [hquad'] at htri
      have hbil' : |oddGoodMult n r (k - t) *
          ∑ j : Fin (P.buckets t).length,
            let bkt := (P.buckets t).get j
            ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
              (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
                (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
                  chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x)| ≤
          symmOpNorm (oddKikuchiReweighted ψ G (τ t) b)
            (oddKikuchiReweighted_isHermitian ψ G (τ t) b) *
            (2 * oddKikuchiAvgDeg (P.buckets t).length (τ t) n r (k - t) *
              ((2 * n).choose r : ℝ)) := by
        rw [← hquad']
        exact hbil
      exact htri.trans hbil'
    have hmul_eq :
        symmOpNorm (oddKikuchiReweighted ψ G (τ t) b)
          (oddKikuchiReweighted_isHermitian ψ G (τ t) b) *
          (2 * oddKikuchiAvgDeg (P.buckets t).length (τ t) n r (k - t) *
            ((2 * n).choose r : ℝ)) =
        (oddGoodMult n r (k - t) : ℝ) *
          (2 * ((P.buckets t).length : ℝ) * ((τ t : ℝ) * ((τ t - 1 : ℕ) : ℝ)) *
            symmOpNorm (oddKikuchiReweighted ψ G (τ t) b)
              (oddKikuchiReweighted_isHermitian ψ G (τ t) b)) := by
      calc _ = symmOpNorm (oddKikuchiReweighted ψ G (τ t) b)
                (oddKikuchiReweighted_isHermitian ψ G (τ t) b) *
                (2 * (oddKikuchiAvgDeg (P.buckets t).length (τ t) n r (k - t) *
                  ((2 * n).choose r : ℝ))) := by ring
        _ = _ := by rw [hd_mul]; ring
    rw [hmul_eq] at hle1
    exact le_of_mul_le_mul_left hle1 hgood_pos
  have hM : (#(P.levelEdges t) : ℝ) = ((P.buckets t).length : ℝ) * (τ t : ℝ) := by
    exact_mod_cast P.card_levelEdges ht1 htk
  have hτsub : ((τ t - 1 : ℕ) : ℝ) ≤ (τ t : ℝ) := by exact_mod_cast Nat.sub_le (τ t) 1
  have hnorm_nonneg := symmOpNorm_nonneg (oddKikuchiReweighted_isHermitian ψ G (τ t) b)
  have hL_nonneg : (0 : ℝ) ≤ (P.buckets t).length := Nat.cast_nonneg _
  have hm2_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
  have hoff_scaled :
      ((P.buckets t).length : ℝ) / (m : ℝ) ^ 2 *
        (∑ j : Fin (P.buckets t).length,
          let bkt := (P.buckets t).get j
          ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
            (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
              (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
                chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x)) ≤
      (#(P.levelEdges t) : ℝ) ^ 2 / (m : ℝ) ^ 2 *
        (2 * symmOpNorm (oddKikuchiReweighted ψ G (τ t) b)
          (oddKikuchiReweighted_isHermitian ψ G (τ t) b)) := by
    calc _ ≤ ((P.buckets t).length : ℝ) / (m : ℝ) ^ 2 *
              (2 * ((P.buckets t).length : ℝ) * ((τ t : ℝ) * ((τ t - 1 : ℕ) : ℝ)) *
                symmOpNorm (oddKikuchiReweighted ψ G (τ t) b)
                  (oddKikuchiReweighted_isHermitian ψ G (τ t) b)) := by gcongr
      _ ≤ ((P.buckets t).length : ℝ) / (m : ℝ) ^ 2 *
              (2 * ((P.buckets t).length : ℝ) * ((τ t : ℝ) * (τ t : ℝ)) *
                symmOpNorm (oddKikuchiReweighted ψ G (τ t) b)
                  (oddKikuchiReweighted_isHermitian ψ G (τ t) b)) := by gcongr
      _ = (#(P.levelEdges t) : ℝ) ^ 2 / (m : ℝ) ^ 2 *
            (2 * symmOpNorm (oddKikuchiReweighted ψ G (τ t) b)
              (oddKikuchiReweighted_isHermitian ψ G (τ t) b)) := by rw [hM]; ring
  calc _ ≤ (#(P.levelEdges t) : ℝ) ^ 2 / (m : ℝ) ^ 2 * ((τ t : ℝ))⁻¹ +
            (#(P.levelEdges t) : ℝ) ^ 2 / (m : ℝ) ^ 2 *
              (2 * symmOpNorm (oddKikuchiReweighted ψ G (τ t) b)
                (oddKikuchiReweighted_isHermitian ψ G (τ t) b)) := by linarith
    _ = _ := by ring


end Papers.arxiv_2507_22265
