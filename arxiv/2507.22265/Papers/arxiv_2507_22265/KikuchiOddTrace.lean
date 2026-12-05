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

public import Papers.arxiv_2507_22265.KikuchiOddMatrix

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Arity Closed-Walk Expansion and 2-Type Guided-Walk Trace Moment Bound

Formalizes the closed-walk expansion of `trace ((B^{(t)}_b) ^ (2 * p))`, the regularized
bucket-side branching bound (`≤ 2 * #seen * Δ`), and the 2-type guided-walk trace moment bound
`oddKikuchi_expect_trace_pow_le` under `(4 * p)`-wise `η`-biased distributions
(`main.tex:603-616`, `643`).
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Matrix Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Closed-Walk Expansion and 2-Type Guided-Walk Trace Moment Bound -/

/-- Structural recursion helper for `oddWalkPath` on `ℕ`. -/
def oddWalkPathNat {k n m L : ℕ} (H : UniformMultiHypergraph k n m) (bs : List (PeelBucket n m))
    (S₀ : Finset (Fin n × Bool)) (ps : Fin L → OddPairIdx bs) : ℕ → Finset (Fin n × Bool)
  | 0 => S₀
  | u + 1 =>
    if hu : u < L then
      symmDiff (oddWalkPathNat H bs S₀ ps u)
        (pairEdge H (bs.get (ps ⟨u, hu⟩).1) (ps ⟨u, hu⟩).2.1 (ps ⟨u, hu⟩).2.2)
    else oddWalkPathNat H bs S₀ ps u

/-- Vertex trajectory of a length-`L` paired Kikuchi walk `ps : Fin L → OddPairIdx bs` starting
from `S₀ : Finset (Fin n × Bool)`. -/
def oddWalkPath {k n m L : ℕ} (H : UniformMultiHypergraph k n m) (bs : List (PeelBucket n m))
    (S₀ : Finset (Fin n × Bool)) (ps : Fin L → OddPairIdx bs) (u : Fin (L + 1)) :
    Finset (Fin n × Bool) :=
  oddWalkPathNat H bs S₀ ps u.val

/-- Starting vertex of `oddWalkPath`. -/
@[simp]
theorem oddWalkPath_zero {k n m L : ℕ} (H : UniformMultiHypergraph k n m)
    (bs : List (PeelBucket n m)) (S₀ : Finset (Fin n × Bool)) (ps : Fin L → OddPairIdx bs) :
    oddWalkPath H bs S₀ ps 0 = S₀ := by
  rfl

/-- One-step recurrence of `oddWalkPath` at `u.succ`. -/
theorem oddWalkPath_succ {k n m L : ℕ} (H : UniformMultiHypergraph k n m)
    (bs : List (PeelBucket n m)) (S₀ : Finset (Fin n × Bool)) (ps : Fin L → OddPairIdx bs)
    (u : Fin L) :
    oddWalkPath H bs S₀ ps u.succ =
      symmDiff (oddWalkPath H bs S₀ ps u.castSucc)
        (pairEdge H (bs.get (ps u).1) (ps u).2.1 (ps u).2.2) := by
  simp [oddWalkPath, oddWalkPathNat, u.isLt]

/-- One-step recurrence of `oddWalkPath` at `⟨u + 1, hu⟩`. -/
theorem oddWalkPath_mk_succ {k n m L : ℕ} (H : UniformMultiHypergraph k n m)
    (bs : List (PeelBucket n m)) (S₀ : Finset (Fin n × Bool)) (ps : Fin L → OddPairIdx bs)
    {u : ℕ} (hu : u + 1 < L + 1) :
    oddWalkPath H bs S₀ ps ⟨u + 1, hu⟩ =
      symmDiff (oddWalkPath H bs S₀ ps ⟨u, by omega⟩)
        (pairEdge H (bs.get (ps ⟨u, by omega⟩).1)
          (ps ⟨u, by omega⟩).2.1 (ps ⟨u, by omega⟩).2.2) := by
  have hlt : u < L := by omega
  simp [oddWalkPath, oddWalkPathNat, hlt]

/-- Shifting `oddWalkPath` by one step along `Fin.cons p₀ rest`. -/
theorem oddWalkPath_cons_succ {k n m L : ℕ} (H : UniformMultiHypergraph k n m)
    (bs : List (PeelBucket n m)) (S₀ : Finset (Fin n × Bool)) (p₀ : OddPairIdx bs)
    (rest : Fin L → OddPairIdx bs) (u : Fin (L + 1)) :
    oddWalkPath H bs S₀ (Fin.cons p₀ rest) u.succ =
      oddWalkPath H bs
        (symmDiff S₀ (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) rest u := by
  obtain ⟨u, hu⟩ := u
  induction u with
  | zero =>
    rw [show (⟨0, hu⟩ : Fin (L + 1)).succ = ⟨1, by omega⟩ from rfl, oddWalkPath_mk_succ]
    simp [oddWalkPath, oddWalkPathNat]
  | succ u ih =>
    have hprev := ih (by omega)
    rw [show (⟨u + 1, hu⟩ : Fin (L + 1)).succ = ⟨u + 2, by omega⟩ from rfl]
    conv_lhs => rw [oddWalkPath_mk_succ]
    conv_rhs => rw [oddWalkPath_mk_succ]
    change symmDiff
        (oddWalkPath H bs S₀ (Fin.cons p₀ rest) (⟨u, by omega⟩ : Fin (L + 1)).succ)
        (pairEdge H (bs.get (Fin.cons (α := fun _ ↦ OddPairIdx bs) p₀ rest
            (⟨u, by omega⟩ : Fin L).succ).1)
          (Fin.cons (α := fun _ ↦ OddPairIdx bs) p₀ rest (⟨u, by omega⟩ : Fin L).succ).2.1
          (Fin.cons (α := fun _ ↦ OddPairIdx bs) p₀ rest (⟨u, by omega⟩ : Fin L).succ).2.2) =
      symmDiff
        (oddWalkPath H bs (symmDiff S₀ (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) rest
          ⟨u, by omega⟩)
        (pairEdge H (bs.get (rest ⟨u, by omega⟩).1)
          (rest ⟨u, by omega⟩).2.1 (rest ⟨u, by omega⟩).2.2)
    rw [hprev, Fin.cons_succ]

/-- Predicate that every step of a paired Kikuchi walk uses an active pair whose good-pair set
contains the current vertex. -/
def IsValidOddWalk {k n m r s Δ L : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (G : OddLevelGoodPairs H bs s Δ (r := r))
    (S₀ : Finset (Fin n × Bool)) (ps : Fin L → OddPairIdx bs) : Prop :=
  ∀ u : Fin L,
    IsActiveOddPair bs (ps u) ∧
      ∃ hcard : #(oddWalkPath H bs S₀ ps u.castSucc) = r,
        ⟨oddWalkPath H bs S₀ ps u.castSucc, hcard⟩ ∈
          G.pairs (ps u).1 (ps u).2.1 (ps u).2.2

/-- Decidability of `IsValidOddWalk`. -/
instance instDecidableIsValidOddWalk {k n m r s Δ L : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (G : OddLevelGoodPairs H bs s Δ (r := r))
    (S₀ : Finset (Fin n × Bool)) (ps : Fin L → OddPairIdx bs) :
    Decidable (IsValidOddWalk G S₀ ps) :=
  inferInstanceAs (Decidable (∀ u : Fin L,
    IsActiveOddPair bs (ps u) ∧
      ∃ hcard : #(oddWalkPath H bs S₀ ps u.castSucc) = r,
        ⟨oddWalkPath H bs S₀ ps u.castSucc, hcard⟩ ∈
          G.pairs (ps u).1 (ps u).2.1 (ps u).2.2))

/-- Valid closed paired Kikuchi walk returning to `S₀`. -/
def IsValidClosedOddWalk {k n m r s Δ L : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (G : OddLevelGoodPairs H bs s Δ (r := r))
    (S₀ : Finset (Fin n × Bool)) (ps : Fin L → OddPairIdx bs) : Prop :=
  IsValidOddWalk G S₀ ps ∧ oddWalkPath H bs S₀ ps (Fin.last L) = S₀

/-- Every step of a valid closed odd Kikuchi walk uses an active pair. -/
theorem IsValidClosedOddWalk.active {k n m r s Δ L : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} {G : OddLevelGoodPairs H bs s Δ (r := r)}
    {S₀ : Finset (Fin n × Bool)} {ps : Fin L → OddPairIdx bs}
    (h : IsValidClosedOddWalk G S₀ ps) (u : Fin L) : IsActiveOddPair bs (ps u) :=
  (h.1 u).1

/-- A valid closed odd Kikuchi walk returns to its starting vertex `S₀`. -/
theorem IsValidClosedOddWalk.closed {k n m r s Δ L : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} {G : OddLevelGoodPairs H bs s Δ (r := r)}
    {S₀ : Finset (Fin n × Bool)} {ps : Fin L → OddPairIdx bs}
    (h : IsValidClosedOddWalk G S₀ ps) : oddWalkPath H bs S₀ ps (Fin.last L) = S₀ :=
  h.2

/-- Every vertex along a valid closed odd Kikuchi walk starting at `#S₀ = r` has cardinality `r`. -/
theorem IsValidClosedOddWalk.card_path {k n m r s Δ L : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} {G : OddLevelGoodPairs H bs s Δ (r := r)}
    {S₀ : Finset (Fin n × Bool)} (hS₀ : #S₀ = r) {ps : Fin L → OddPairIdx bs}
    (h : IsValidClosedOddWalk G S₀ ps) (u : Fin (L + 1)) :
    #(oddWalkPath H bs S₀ ps u) = r := by
  by_cases hlt : u.val < L
  · have hu : u = (⟨u.val, hlt⟩ : Fin L).castSucc := Fin.ext rfl
    rw [hu]
    exact (h.1 ⟨u.val, hlt⟩).2.1
  · have hu : u = Fin.last L := Fin.ext (by simp; omega)
    rw [hu, h.2]
    exact hS₀

/-- Decidability of `IsValidClosedOddWalk`. -/
instance instDecidableIsValidClosedOddWalk {k n m r s Δ L : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (G : OddLevelGoodPairs H bs s Δ (r := r))
    (S₀ : Finset (Fin n × Bool)) (ps : Fin L → OddPairIdx bs) :
    Decidable (IsValidClosedOddWalk G S₀ ps) :=
  inferInstanceAs (Decidable (IsValidOddWalk G S₀ ps ∧ oddWalkPath H bs S₀ ps (Fin.last L) = S₀))

/-- Product of `Γ^{-1}` weights along a paired Kikuchi walk. -/
noncomputable def oddWalkGammaWeight {k n m r s Δ L : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (G : OddLevelGoodPairs H bs s Δ (r := r)) (τ : ℕ)
    (S₀ : Finset (Fin n × Bool)) (ps : Fin L → OddPairIdx bs) : ℝ :=
  ∏ u : Fin L,
    if hcard : #(oddWalkPath H bs S₀ ps u.castSucc) = r then
      (oddKikuchiGamma G τ ⟨oddWalkPath H bs S₀ ps u.castSucc, hcard⟩)⁻¹
    else 0

/-- `oddWalkGammaWeight` is nonnegative. -/
theorem oddWalkGammaWeight_nonneg {k n m r s Δ τ L : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (hL : 0 < bs.length) (hτ : 2 ≤ τ)
    (hgood : 0 < oddGoodMult n r s) (hr : r ≤ 2 * n)
    (G : OddLevelGoodPairs H bs s Δ (r := r)) (S₀ : Finset (Fin n × Bool))
    (ps : Fin L → OddPairIdx bs) :
    0 ≤ oddWalkGammaWeight G τ S₀ ps := by
  unfold oddWalkGammaWeight
  refine prod_nonneg fun u _ ↦ ?_
  split_ifs with hc
  · exact inv_nonneg.mpr (oddKikuchiGamma_pos hL hτ hgood hr G _).le
  · exact le_rfl

/-- Flattening a sequence of `L` clause pairs into `2 * L` individual clause indices. -/
def oddPairFlat {n m L : ℕ} {bs : List (PeelBucket n m)} (ps : Fin L → OddPairIdx bs) :
    Fin (2 * L) → Fin m :=
  fun i ↦ if i.val % 2 = 0 then (ps ⟨i.val / 2, by omega⟩).2.1 else (ps ⟨i.val / 2, by omega⟩).2.2

/-- Product of `signVal` over `oddPairFlat ps` equals the product over paired steps. -/
theorem prod_signVal_oddPairFlat {n m L : ℕ} {bs : List (PeelBucket n m)}
    (ps : Fin L → OddPairIdx bs) (b : Fin m → Bool) :
    (∏ i : Fin (2 * L), signVal (b (oddPairFlat ps i))) =
      ∏ u : Fin L, (signVal (b (ps u).2.1) * signVal (b (ps u).2.2)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h2 : 2 * (L + 1) = 2 * L + 2 := by omega
    let e' : Fin (2 * (L + 1)) ≃ Fin (2 * L + 2) := finCongr h2
    rw [← e'.symm.prod_comp, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      Fin.prod_univ_castSucc, mul_assoc]
    congr 1
    · have ih' := ih (fun u : Fin L ↦ ps u.castSucc)
      rw [← ih']
      refine prod_congr rfl fun i _ ↦ ?_
      have hval : (e'.symm i.castSucc.castSucc).val = i.val := rfl
      unfold oddPairFlat
      simp only [hval]
      split_ifs <;> rfl
    · have hv1 : (e'.symm (Fin.last (2 * L)).castSucc).val = 2 * L := rfl
      have hv2 : (e'.symm (Fin.last (2 * L + 1))).val = 2 * L + 1 := rfl
      unfold oddPairFlat
      simp only [hv1, hv2, Nat.mul_mod_right, ↓reduceIte,
        show (2 * L + 1) % 2 ≠ 0 by omega]
      have hidx1 : (⟨2 * L / 2, by omega⟩ : Fin (L + 1)) = Fin.last L :=
        Fin.ext (by simp)
      have hidx2 : (⟨(2 * L + 1) / 2, by omega⟩ : Fin (L + 1)) = Fin.last L :=
        Fin.ext (by simp; omega)
      rw [hidx1, hidx2]

/-- Exact closed-walk expansion of `trace ((Γ^{-1} A^{(t)}_b) ^ ℓ)`. -/
theorem oddKikuchi_trace_eq_sum_walks {k n m r s Δ τ ℓ : ℕ} (hℓ : 0 < ℓ)
    {bs : List (PeelBucket n m)} (ψ : WeightedKXORScheme k n m)
    (G : OddLevelGoodPairs ψ.hypergraph bs s Δ (r := r)) (b : Fin m → Bool) :
    ((diagonal (fun S ↦ (oddKikuchiGamma G τ S)⁻¹) * oddKikuchiMatrix ψ G b) ^ ℓ).trace =
      ∑ S₀ : OddKikuchiVert n r, ∑ ps : Fin ℓ → OddPairIdx bs,
        if IsValidClosedOddWalk G S₀.1 ps then
          oddWalkGammaWeight G τ S₀.1 ps *
            (∏ u : Fin ℓ, (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)) *
            (∏ u : Fin ℓ, (signVal (b (ps u).2.1) * signVal (b (ps u).2.2)))
        else 0 := by
  classical
  rw [trace_pow_eq_sum_closedWalks _ hℓ]
  have hentry : ∀ (S T : OddKikuchiVert n r),
      (diagonal (fun U ↦ (oddKikuchiGamma G τ U)⁻¹) * oddKikuchiMatrix ψ G b) S T =
        ∑ p : OddPairIdx bs,
          if IsActiveOddPair bs p ∧ S ∈ G.pairs p.1 p.2.1 p.2.2 ∧
              T.1 = symmDiff S.1 (pairEdge ψ.hypergraph (bs.get p.1) p.2.1 p.2.2) then
            (oddKikuchiGamma G τ S)⁻¹ *
              (ψ.weights p.2.1 * ψ.weights p.2.2) * (signVal (b p.2.1) * signVal (b p.2.2))
          else 0 := by
    intro S T
    simp only [Matrix.diagonal_mul, oddKikuchiMatrix_apply, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hentry, Fintype.prod_sum]
  rw [sum_comm]
  -- Swap `ps` and `w` via `w 0 = S₀` and unique trajectory
  let eW : (Fin ℓ → OddKikuchiVert n r) ≃
      OddKikuchiVert n r × (Fin (ℓ - 1) → OddKikuchiVert n r) :=
    { toFun := fun w ↦ (w ⟨0, hℓ⟩, fun u ↦ w ⟨u.val + 1, by omega⟩)
      invFun := fun q i ↦ if hi : i.val = 0 then q.1 else q.2 ⟨i.val - 1, by omega⟩
      left_inv := fun w ↦ by
        funext i
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte]
          exact congrArg w (Fin.ext hi.symm)
        · simp only [hi, ↓reduceDIte]
          exact congrArg w (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨S₀, rest⟩ ↦ by
        ext
        · simp
        · rename_i u
          simp }
  have hinner : ∀ ps : Fin ℓ → OddPairIdx bs,
      (∑ w : Fin ℓ → OddKikuchiVert n r,
        ∏ u : Fin ℓ,
          if IsActiveOddPair bs (ps u) ∧ w u ∈ G.pairs (ps u).1 (ps u).2.1 (ps u).2.2 ∧
              (w ⟨(u.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
                symmDiff (w u).1
                  (pairEdge ψ.hypergraph (bs.get (ps u).1) (ps u).2.1 (ps u).2.2) then
            (oddKikuchiGamma G τ (w u))⁻¹ *
              (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2) *
              (signVal (b (ps u).2.1) * signVal (b (ps u).2.2))
          else 0) =
      ∑ S₀ : OddKikuchiVert n r,
        if IsValidClosedOddWalk G S₀.1 ps then
          oddWalkGammaWeight G τ S₀.1 ps *
            (∏ u : Fin ℓ, (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)) *
            (∏ u : Fin ℓ, (signVal (b (ps u).2.1) * signVal (b (ps u).2.2)))
        else 0 := by
    intro ps
    rw [← eW.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun S₀ _ ↦ ?_
    let Pstep (w : Fin ℓ → OddKikuchiVert n r) (u : Fin ℓ) : Prop :=
      IsActiveOddPair bs (ps u) ∧ w u ∈ G.pairs (ps u).1 (ps u).2.1 (ps u).2.2 ∧
        (w ⟨(u.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
          symmDiff (w u).1 (pairEdge ψ.hypergraph (bs.get (ps u).1) (ps u).2.1 (ps u).2.2)
    have hprod_ite : ∀ rest : Fin (ℓ - 1) → OddKikuchiVert n r,
        (∏ u : Fin ℓ,
          if Pstep (eW.symm (S₀, rest)) u then
            (oddKikuchiGamma G τ (eW.symm (S₀, rest) u))⁻¹ *
              (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2) *
              (signVal (b (ps u).2.1) * signVal (b (ps u).2.2))
          else 0) =
        if ∀ u : Fin ℓ, Pstep (eW.symm (S₀, rest)) u then
          (∏ u : Fin ℓ, (oddKikuchiGamma G τ (eW.symm (S₀, rest) u))⁻¹) *
            (∏ u : Fin ℓ, (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)) *
            (∏ u : Fin ℓ, (signVal (b (ps u).2.1) * signVal (b (ps u).2.2)))
        else 0 := by
      intro rest
      by_cases hall : ∀ u : Fin ℓ, Pstep (eW.symm (S₀, rest)) u
      · rw [ite_eq_left hall]
        have h1 : ∀ u : Fin ℓ,
            (if Pstep (eW.symm (S₀, rest)) u then
              (oddKikuchiGamma G τ (eW.symm (S₀, rest) u))⁻¹ *
                (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2) *
                (signVal (b (ps u).2.1) * signVal (b (ps u).2.2))
            else 0) =
            (oddKikuchiGamma G τ (eW.symm (S₀, rest) u))⁻¹ *
              (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2) *
              (signVal (b (ps u).2.1) * signVal (b (ps u).2.2)) :=
          fun u ↦ ite_eq_left (hall u)
        simp_rw [h1, prod_mul_distrib]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨u₀, hu₀⟩ := hall
        exact prod_eq_zero (mem_univ u₀) (ite_eq_right hu₀)
    rw [sum_congr rfl fun rest _ ↦ hprod_ite rest]
    have hall_iff : ∀ rest : Fin (ℓ - 1) → OddKikuchiVert n r,
        (∀ u : Fin ℓ, Pstep (eW.symm (S₀, rest)) u) ↔
          IsValidClosedOddWalk G S₀.1 ps ∧
            ∀ i : Fin (ℓ - 1),
              (rest i).1 = oddWalkPath ψ.hypergraph bs S₀.1 ps ⟨i.val + 1, by omega⟩ := by
      intro rest
      let w := eW.symm (S₀, rest)
      have hw0 : (w ⟨0, hℓ⟩).1 = S₀.1 := by simp [w, eW]
      constructor
      · intro hall
        have hpath : ∀ (j : ℕ) (hj : j < ℓ),
            (w ⟨j, hj⟩).1 = oddWalkPath ψ.hypergraph bs S₀.1 ps ⟨j, by omega⟩ := by
          intro j
          induction j with
          | zero => intro _; exact hw0
          | succ j ih =>
            intro hj
            have hstep := (hall ⟨j, by omega⟩).2.2
            have hmod : (j + 1) % ℓ = j + 1 := Nat.mod_eq_of_lt hj
            have hprev := ih (by omega)
            have hnext : (w ⟨(j + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 = (w ⟨j + 1, hj⟩).1 := by
              congr 2; exact Fin.ext hmod
            rw [hnext, hprev] at hstep
            rw [oddWalkPath_mk_succ]
            exact hstep
        refine ⟨⟨fun u ↦ ?_, ?_⟩, fun i ↦ ?_⟩
        · have hu := hall u
          have hp : (w u).1 = oddWalkPath ψ.hypergraph bs S₀.1 ps u.castSucc := hpath u.val u.isLt
          refine ⟨hu.1, ?_, ?_⟩
          · rw [← hp]; exact (w u).2
          · have hsub : (⟨oddWalkPath ψ.hypergraph bs S₀.1 ps u.castSucc,
                by rw [← hp]; exact (w u).2⟩ : OddKikuchiVert n r) = w u := Subtype.ext hp.symm
            rw [hsub]
            exact hu.2.1
        · have hlast := (hall ⟨ℓ - 1, by omega⟩).2.2
          have hmod : ((ℓ - 1) + 1) % ℓ = 0 := by
            rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
          have h0eq : (w ⟨((ℓ - 1) + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 = S₀.1 := by
            rw [← hw0]; congr 2; exact Fin.ext hmod
          have hprev := hpath (ℓ - 1) (by omega)
          rw [h0eq, hprev] at hlast
          have heq_last : oddWalkPath ψ.hypergraph bs S₀.1 ps (Fin.last ℓ) =
              symmDiff (oddWalkPath ψ.hypergraph bs S₀.1 ps ⟨ℓ - 1, by omega⟩)
                (pairEdge ψ.hypergraph (bs.get (ps ⟨ℓ - 1, by omega⟩).1)
                  (ps ⟨ℓ - 1, by omega⟩).2.1 (ps ⟨ℓ - 1, by omega⟩).2.2) := by
            have h1 : (Fin.last ℓ : Fin (ℓ + 1)) = (⟨ℓ - 1, by omega⟩ : Fin ℓ).succ :=
              Fin.ext (by simp; omega)
            rw [h1, oddWalkPath_succ]
            rfl
          rw [heq_last, ← hlast]
        · have hp := hpath (i.val + 1) (by omega)
          have hwi : w ⟨i.val + 1, by omega⟩ = rest i := by
            simp [w, eW]
          rwa [hwi] at hp
      · rintro ⟨⟨hvalid, hclosed⟩, hrest⟩
        have hpath : ∀ u : Fin ℓ,
            (w u).1 = oddWalkPath ψ.hypergraph bs S₀.1 ps u.castSucc := by
          intro ⟨j, hj⟩
          cases j with
          | zero => exact hw0
          | succ j =>
            have hwi : w ⟨j + 1, hj⟩ = rest ⟨j, by omega⟩ := by
              simp [w, eW]
            rw [hwi]
            exact hrest ⟨j, by omega⟩
        intro u
        obtain ⟨hact, hcard, hmem⟩ := hvalid u
        have hwu : eW.symm (S₀, rest) u =
            ⟨oddWalkPath ψ.hypergraph bs S₀.1 ps u.castSucc, hcard⟩ :=
          Subtype.ext (hpath u)
        refine ⟨hact, hwu ▸ hmem, ?_⟩
        change (w ⟨(u.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
          symmDiff (w u).1 (pairEdge ψ.hypergraph (bs.get (ps u).1) (ps u).2.1 (ps u).2.2)
        by_cases hlast : u.val + 1 = ℓ
        · have hmod : (u.val + 1) % ℓ = 0 := by rw [hlast, Nat.mod_self]
          have h0eq : (w ⟨(u.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 = S₀.1 := by
            rw [← hw0]; congr 2; exact Fin.ext hmod
          have h1 : (Fin.last ℓ : Fin (ℓ + 1)) = u.succ := Fin.ext (by simp; omega)
          rw [h0eq, ← hclosed, h1, oddWalkPath_succ, hpath u]
        · have hlt : u.val + 1 < ℓ := by omega
          have hmod : (u.val + 1) % ℓ = u.val + 1 := Nat.mod_eq_of_lt hlt
          have hnext : (w ⟨(u.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩).1 =
              (w ⟨u.val + 1, hlt⟩).1 := by
            congr 2; exact Fin.ext hmod
          rw [hnext, hpath ⟨u.val + 1, hlt⟩, hpath u]
          exact oddWalkPath_mk_succ ψ.hypergraph bs S₀.1 ps (by omega)
    by_cases hvc : IsValidClosedOddWalk G S₀.1 ps
    · rw [ite_eq_left hvc]
      have hcard_path : ∀ i : Fin (ℓ - 1),
          #(oddWalkPath ψ.hypergraph bs S₀.1 ps ⟨i.val + 1, by omega⟩) = r := fun i ↦
        (hvc.1 ⟨i.val + 1, by omega⟩).2.1
      let rest₀ : Fin (ℓ - 1) → OddKikuchiVert n r :=
        fun i ↦ ⟨oddWalkPath ψ.hypergraph bs S₀.1 ps ⟨i.val + 1, by omega⟩, hcard_path i⟩
      rw [sum_eq_single rest₀]
      · have hall₀ : ∀ u : Fin ℓ, Pstep (eW.symm (S₀, rest₀)) u :=
          (hall_iff rest₀).mpr ⟨hvc, fun _ ↦ rfl⟩
        rw [ite_eq_left hall₀]
        congr 2
        unfold oddWalkGammaWeight
        refine prod_congr rfl fun u _ ↦ ?_
        obtain ⟨_, hcard, _⟩ := hvc.1 u
        rw [dite_eq_left hcard]
        congr 2
        apply Subtype.ext
        cases hu : u.val with
        | zero => simp [eW, hu, oddWalkPath, oddWalkPathNat]
        | succ j =>
          simp only [eW, rest₀, hu, Equiv.coe_fn_symm_mk, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceDIte, Nat.add_sub_cancel]
          congr 1
          exact Fin.ext (by simp [hu])
      · intro rest _ hne
        have hnot : ¬∀ u : Fin ℓ, Pstep (eW.symm (S₀, rest)) u := by
          intro hall
          have hrest := ((hall_iff rest).mp hall).2
          exact hne (funext fun i ↦ Subtype.ext (hrest i))
        rw [ite_eq_right hnot]
      · intro hmem
        exact absurd (mem_univ rest₀) hmem
    · rw [ite_eq_right hvc]
      refine sum_eq_zero fun rest _ ↦ ?_
      have hnot : ¬∀ u : Fin ℓ, Pstep (eW.symm (S₀, rest)) u :=
        fun hall ↦ hvc ((hall_iff rest).mp hall).1
      rw [ite_eq_right hnot]
  simp_rw [hinner]
  rw [sum_comm]

/-- Total `oddWalkGammaWeight` of all valid length-`L` paired walks starting from `S₀` is `≤ 1`. -/
theorem sum_validOddWalk_gammaWeight_le_one {k n m r s Δ τ : ℕ}
    {H : UniformMultiHypergraph k n m} {bs : List (PeelBucket n m)}
    (hL : 0 < bs.length) (hτ : 2 ≤ τ) (hgood : 0 < oddGoodMult n r s) (hr : r ≤ 2 * n)
    (G : OddLevelGoodPairs H bs s Δ (r := r)) :
    ∀ (L : ℕ) (S₀ : OddKikuchiVert n r),
      (∑ ps : Fin L → OddPairIdx bs,
        if IsValidOddWalk G S₀.1 ps then oddWalkGammaWeight G τ S₀.1 ps else 0) ≤ 1
  | 0, S₀ => by
    calc (∑ ps : Fin 0 → OddPairIdx bs,
          if IsValidOddWalk G S₀.1 ps then oddWalkGammaWeight G τ S₀.1 ps else 0)
        ≤ ∑ _ps : Fin 0 → OddPairIdx bs, (1 : ℝ) :=
          sum_le_sum fun ps _ ↦ by split_ifs <;> simp [oddWalkGammaWeight]
      _ = 1 := by simp
  | L + 1, S₀ => by
    classical
    let e : (Fin (L + 1) → OddPairIdx bs) ≃ OddPairIdx bs × (Fin L → OddPairIdx bs) :=
      (Fin.consEquiv (fun _ ↦ OddPairIdx bs)).symm
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hshift : ∀ (p₀ : OddPairIdx bs) (rest : Fin L → OddPairIdx bs) (u : Fin (L + 1)),
        oddWalkPath H bs S₀.1 (e.symm (p₀, rest)) u.succ =
          oddWalkPath H bs
            (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) rest u :=
      fun p₀ rest u ↦ oddWalkPath_cons_succ H bs S₀.1 p₀ rest u
    have hvalid_iff : ∀ (p₀ : OddPairIdx bs) (rest : Fin L → OddPairIdx bs),
        IsValidOddWalk G S₀.1 (e.symm (p₀, rest)) ↔
          (IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2) ∧
            IsValidOddWalk G (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) rest := by
      intro p₀ rest
      constructor
      · intro hv
        obtain ⟨hact, hcard, hmem⟩ := hv 0
        have hS₀eq : (⟨oddWalkPath H bs S₀.1 (e.symm (p₀, rest)) (Fin.castSucc 0), hcard⟩ :
            OddKikuchiVert n r) = S₀ := Subtype.ext rfl
        rw [hS₀eq] at hmem
        refine ⟨⟨hact, hmem⟩, fun u ↦ ?_⟩
        simpa [e, Fin.castSucc_succ, oddWalkPath_cons_succ] using hv u.succ
      · rintro ⟨⟨hact, hmem⟩, hvrest⟩ u
        refine Fin.cases ?_ ?_ u
        · exact ⟨hact, S₀.2, hmem⟩
        · intro u'
          simpa [e, Fin.castSucc_succ, oddWalkPath_cons_succ] using hvrest u'
    have hinner : ∀ p₀ : OddPairIdx bs,
        (∑ rest : Fin L → OddPairIdx bs,
          if IsValidOddWalk G S₀.1 (e.symm (p₀, rest)) then
            oddWalkGammaWeight G τ S₀.1 (e.symm (p₀, rest))
          else 0) ≤
        if IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 then
          (oddKikuchiGamma G τ S₀)⁻¹
        else 0 := by
      intro p₀
      by_cases h0 : IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2
      · rw [ite_eq_left h0]
        have hgood0 := G.good p₀.1 p₀.2.1 h0.1.fst_mem p₀.2.2 h0.1.snd_mem_erase S₀ h0.2
        have he₁ : #(copy1Edge H (bs.get p₀.1) p₀.2.1) = s := by
          rw [card_copy1Edge]; exact G.trim_card p₀.1 p₀.2.1 h0.1.fst_mem
        have he₂ : #(copy2Edge H (bs.get p₀.1) p₀.2.2) = s := by
          rw [card_copy2Edge]; exact G.trim_card p₀.1 p₀.2.2 (mem_of_mem_erase h0.1.snd_mem_erase)
        have hS₁ : #(symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) = r := by
          rw [pairEdge_eq]
          exact card_symmDiff_of_isBalancedInc S₀.2 he₁ he₂
            (disjoint_copy1Edge_copy2Edge _ _ _ _) hgood0.isBalancedInc
        have hterm : ∀ rest : Fin L → OddPairIdx bs,
            (if IsValidOddWalk G S₀.1 (e.symm (p₀, rest)) then
              oddWalkGammaWeight G τ S₀.1 (e.symm (p₀, rest))
            else 0) =
            (oddKikuchiGamma G τ S₀)⁻¹ *
              (if IsValidOddWalk G (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) rest
              then oddWalkGammaWeight G τ
                (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) rest
              else 0) := by
          intro rest
          by_cases hrest : IsValidOddWalk G
              (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) rest
          · have hv : IsValidOddWalk G S₀.1 (e.symm (p₀, rest)) :=
              (hvalid_iff p₀ rest).mpr ⟨h0, hrest⟩
            rw [ite_eq_left hv, ite_eq_left hrest]
            unfold oddWalkGammaWeight
            rw [Fin.prod_univ_succ]
            congr 1
            · change (if hc : #S₀.1 = r then (oddKikuchiGamma G τ ⟨S₀.1, hc⟩)⁻¹ else 0) = _
              rw [dite_eq_left S₀.2]
            · refine prod_congr rfl fun u _ ↦ ?_
              have hsh := hshift p₀ rest u.castSucc
              simp only [Fin.castSucc_succ, hsh]
          · have hnv : ¬IsValidOddWalk G S₀.1 (e.symm (p₀, rest)) :=
              fun hv ↦ hrest ((hvalid_iff p₀ rest).mp hv).2
            rw [ite_eq_right hnv, ite_eq_right hrest, mul_zero]
        simp_rw [hterm, ← mul_sum]
        have ih := sum_validOddWalk_gammaWeight_le_one hL hτ hgood hr G L ⟨_, hS₁⟩
        have hinv_nn := inv_nonneg.mpr (oddKikuchiGamma_pos hL hτ hgood hr G S₀).le
        nlinarith
      · rw [ite_eq_right h0]
        refine le_of_eq (sum_eq_zero fun rest _ ↦ ?_)
        have hnv : ¬IsValidOddWalk G S₀.1 (e.symm (p₀, rest)) :=
          fun hv ↦ h0 ((hvalid_iff p₀ rest).mp hv).1
        rw [ite_eq_right hnv]
    calc ∑ p₀ : OddPairIdx bs, ∑ rest : Fin L → OddPairIdx bs, _
        ≤ ∑ p₀ : OddPairIdx bs,
            if IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 then
              (oddKikuchiGamma G τ S₀)⁻¹
            else 0 := sum_le_sum fun p₀ _ ↦ hinner p₀
      _ = (oddKikuchiDeg G S₀ : ℝ) * (oddKikuchiGamma G τ S₀)⁻¹ := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, oddKikuchiDeg_eq]
      _ ≤ 1 := by
          have hpos := oddKikuchiGamma_pos hL hτ hgood hr G S₀
          have hd_pos := oddKikuchiAvgDeg_pos hL hτ hgood hr
          rw [← div_eq_mul_inv, div_le_one hpos, oddKikuchiGamma_eq]
          linarith

/-- **Key Regularized Branching Bound**: for any vertex `S₀ : OddKikuchiVert n r` and set of
previously seen clause indices `seen : Finset (Fin m)`, the number of active good pairs
`(j, c, c')` incident to `S₀` with `c ∈ seen ∨ c' ∈ seen` is at most `2 * #seen * Δ`. -/
theorem card_incident_seen_le {k n m r s Δ : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)}
    (hdisj : ∀ i j : Fin bs.length, i ≠ j → Disjoint (bs.get i).clauses (bs.get j).clauses)
    (G : OddLevelGoodPairs H bs s Δ (r := r)) (S₀ : OddKikuchiVert n r)
    (seen : Finset (Fin m)) :
    #({p : OddPairIdx bs |
        IsActiveOddPair bs p ∧ S₀ ∈ G.pairs p.1 p.2.1 p.2.2 ∧
          (p.2.1 ∈ seen ∨ p.2.2 ∈ seen)} : Finset (OddPairIdx bs)) ≤
      2 * #seen * Δ := by
  classical
  let A₁ : Finset (OddPairIdx bs) :=
    univ.filter (fun p ↦ IsActiveOddPair bs p ∧ S₀ ∈ G.pairs p.1 p.2.1 p.2.2 ∧ p.2.1 ∈ seen)
  let A₂ : Finset (OddPairIdx bs) :=
    univ.filter (fun p ↦ IsActiveOddPair bs p ∧ S₀ ∈ G.pairs p.1 p.2.1 p.2.2 ∧ p.2.2 ∈ seen)
  have hsub :
      ({p : OddPairIdx bs |
        IsActiveOddPair bs p ∧ S₀ ∈ G.pairs p.1 p.2.1 p.2.2 ∧
          (p.2.1 ∈ seen ∨ p.2.2 ∈ seen)} : Finset (OddPairIdx bs)) ⊆ A₁ ∪ A₂ := by
    intro p hp
    have h := (mem_filter.mp hp).2
    rcases h.2.2 with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h.1, h.2.1, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h.1, h.2.1, h2⟩)
  -- Bound `#A₁ ≤ #seen * Δ`: group by `c = p.2.1 ∈ seen`
  have hA₁ : #A₁ ≤ #seen * Δ := by
    have hfib : #A₁ = ∑ c ∈ seen, #(A₁.filter (fun p ↦ p.2.1 = c)) := by
      rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to (g := fun p : OddPairIdx bs ↦ p.2.1)]
      · refine sum_congr rfl fun c _ ↦ ?_
        simp
      · intro p hp
        exact (mem_filter.mp hp).2.2.2
    rw [hfib]
    calc ∑ c ∈ seen, #(A₁.filter (fun p ↦ p.2.1 = c))
        ≤ ∑ _c ∈ seen, Δ := by
          refine sum_le_sum fun c _ ↦ ?_
          by_cases hne : (A₁.filter (fun p ↦ p.2.1 = c)).Nonempty
          · obtain ⟨p₀, hp₀⟩ := hne
            have hp₀A := (mem_filter.mp (mem_filter.mp hp₀).1).2
            have hp₀c : p₀.2.1 = c := (mem_filter.mp hp₀).2
            have hgood₀ := G.good p₀.1 p₀.2.1 hp₀A.1.fst_mem p₀.2.2 hp₀A.1.snd_mem_erase S₀ hp₀A.2.1
            have hdeg2 : bucketSideDeg2 H (bs.get p₀.1) s S₀.1 ≤ Δ := hgood₀.bucketSideDeg2_le
            have hinj : Set.InjOn (fun p : OddPairIdx bs ↦ p.2.2)
                ((A₁.filter (fun p ↦ p.2.1 = c) : Finset (OddPairIdx bs)) :
                  Set (OddPairIdx bs)) := by
              intro p₁ hp₁ p₂ hp₂ hEq
              have h1A := (mem_filter.mp (mem_filter.mp hp₁).1).2
              have h2A := (mem_filter.mp (mem_filter.mp hp₂).1).2
              have h1c : p₁.2.1 = c := (mem_filter.mp hp₁).2
              have h2c : p₂.2.1 = c := (mem_filter.mp hp₂).2
              have hj : p₁.1 = p₂.1 := by
                by_contra hne_j
                exact disjoint_left.mp (hdisj p₁.1 p₂.1 hne_j)
                  (h1c ▸ h1A.1.fst_mem) (h2c ▸ h2A.1.fst_mem)
              exact Prod.ext hj (Prod.ext (h1c.trans h2c.symm) hEq)
            have hmaps : (A₁.filter (fun p ↦ p.2.1 = c)).image (fun p ↦ p.2.2) ⊆
                (bs.get p₀.1).clauses.filter
                  (fun d' ↦ s / 2 ≤ #(S₀.1 ∩ copy2Edge H (bs.get p₀.1) d')) := by
              intro d' hd'
              obtain ⟨p, hp, rfl⟩ := mem_image.mp hd'
              have hpA := (mem_filter.mp (mem_filter.mp hp).1).2
              have hpc : p.2.1 = c := (mem_filter.mp hp).2
              have hj : p.1 = p₀.1 := by
                by_contra hne_j
                exact disjoint_left.mp (hdisj p.1 p₀.1 hne_j)
                  (hpc ▸ hpA.1.fst_mem) (hp₀c ▸ hp₀A.1.fst_mem)
              have hgood := G.good p.1 p.2.1 hpA.1.fst_mem p.2.2 hpA.1.snd_mem_erase S₀ hpA.2.1
              have hbal : s / 2 ≤ #(S₀.1 ∩ copy2Edge H (bs.get p.1) p.2.2) :=
                hgood.isBalancedInc.half_le_inter_right
              rw [hj] at hbal
              exact mem_filter.mpr ⟨hj ▸ mem_of_mem_erase hpA.1.snd_mem_erase, hbal⟩
            calc #(A₁.filter (fun p ↦ p.2.1 = c))
                = #((A₁.filter (fun p ↦ p.2.1 = c)).image (fun p ↦ p.2.2)) :=
                  (card_image_of_injOn hinj).symm
              _ ≤ bucketSideDeg2 H (bs.get p₀.1) s S₀.1 := by
                  rw [bucketSideDeg2_eq]; exact card_le_card hmaps
              _ ≤ Δ := hdeg2
          · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
            exact Nat.zero_le Δ
      _ = #seen * Δ := by simp
  -- Bound `#A₂ ≤ #seen * Δ`: group by `c' = p.2.2 ∈ seen`
  have hA₂ : #A₂ ≤ #seen * Δ := by
    have hfib : #A₂ = ∑ c' ∈ seen, #(A₂.filter (fun p ↦ p.2.2 = c')) := by
      rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to (g := fun p : OddPairIdx bs ↦ p.2.2)]
      · refine sum_congr rfl fun c' _ ↦ ?_
        simp
      · intro p hp
        exact (mem_filter.mp hp).2.2.2
    rw [hfib]
    calc ∑ c' ∈ seen, #(A₂.filter (fun p ↦ p.2.2 = c'))
        ≤ ∑ _c' ∈ seen, Δ := by
          refine sum_le_sum fun c' _ ↦ ?_
          by_cases hne : (A₂.filter (fun p ↦ p.2.2 = c')).Nonempty
          · obtain ⟨p₀, hp₀⟩ := hne
            have hp₀A := (mem_filter.mp (mem_filter.mp hp₀).1).2
            have hp₀c : p₀.2.2 = c' := (mem_filter.mp hp₀).2
            have hgood₀ := G.good p₀.1 p₀.2.1 hp₀A.1.fst_mem p₀.2.2 hp₀A.1.snd_mem_erase S₀ hp₀A.2.1
            have hdeg1 : bucketSideDeg1 H (bs.get p₀.1) s S₀.1 ≤ Δ := hgood₀.bucketSideDeg1_le
            have hinj : Set.InjOn (fun p : OddPairIdx bs ↦ p.2.1)
                ((A₂.filter (fun p ↦ p.2.2 = c') : Finset (OddPairIdx bs)) :
                  Set (OddPairIdx bs)) := by
              intro p₁ hp₁ p₂ hp₂ hEq
              have h1A := (mem_filter.mp (mem_filter.mp hp₁).1).2
              have h2A := (mem_filter.mp (mem_filter.mp hp₂).1).2
              have h1c : p₁.2.2 = c' := (mem_filter.mp hp₁).2
              have h2c : p₂.2.2 = c' := (mem_filter.mp hp₂).2
              have hj : p₁.1 = p₂.1 := by
                by_contra hne_j
                exact disjoint_left.mp (hdisj p₁.1 p₂.1 hne_j)
                  (h1c ▸ mem_of_mem_erase h1A.1.snd_mem_erase)
                  (h2c ▸ mem_of_mem_erase h2A.1.snd_mem_erase)
              exact Prod.ext hj (Prod.ext hEq (h1c.trans h2c.symm))
            have hmaps : (A₂.filter (fun p ↦ p.2.2 = c')).image (fun p ↦ p.2.1) ⊆
                (bs.get p₀.1).clauses.filter
                  (fun d ↦ s / 2 ≤ #(S₀.1 ∩ copy1Edge H (bs.get p₀.1) d)) := by
              intro d hd
              obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
              have hpA := (mem_filter.mp (mem_filter.mp hp).1).2
              have hpc : p.2.2 = c' := (mem_filter.mp hp).2
              have hj : p.1 = p₀.1 := by
                by_contra hne_j
                exact disjoint_left.mp (hdisj p.1 p₀.1 hne_j)
                  (hpc ▸ mem_of_mem_erase hpA.1.snd_mem_erase)
                  (hp₀c ▸ mem_of_mem_erase hp₀A.1.snd_mem_erase)
              have hgood := G.good p.1 p.2.1 hpA.1.fst_mem p.2.2 hpA.1.snd_mem_erase S₀ hpA.2.1
              have hbal : s / 2 ≤ #(S₀.1 ∩ copy1Edge H (bs.get p.1) p.2.1) :=
                hgood.isBalancedInc.half_le_inter_left
              rw [hj] at hbal
              exact mem_filter.mpr ⟨hj ▸ hpA.1.fst_mem, hbal⟩
            calc #(A₂.filter (fun p ↦ p.2.2 = c'))
                = #((A₂.filter (fun p ↦ p.2.2 = c')).image (fun p ↦ p.2.1)) :=
                  (card_image_of_injOn hinj).symm
              _ ≤ bucketSideDeg1 H (bs.get p₀.1) s S₀.1 := by
                  rw [bucketSideDeg1_eq]; exact card_le_card hmaps
              _ ≤ Δ := hdeg1
          · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
            exact Nat.zero_le Δ
      _ = #seen * Δ := by simp
  calc _ ≤ #(A₁ ∪ A₂) := card_le_card hsub
    _ ≤ #A₁ + #A₂ := card_union_le A₁ A₂
    _ ≤ #seen * Δ + #seen * Δ := add_le_add hA₁ hA₂
    _ = 2 * #seen * Δ := by ring

/-- Predicate that a valid length-`L` paired walk only introduces two brand-new clauses at steps
in `F`; every step `u ∉ F` reuses at least one clause from `seen` or an earlier step. -/
def IsGuidedOddWalk {k n m r s Δ L : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (G : OddLevelGoodPairs H bs s Δ (r := r))
    (S₀ : Finset (Fin n × Bool)) (seen : Finset (Fin m)) (F : Finset (Fin L))
    (ps : Fin L → OddPairIdx bs) : Prop :=
  IsValidOddWalk G S₀ ps ∧
    ∀ u : Fin L, u ∉ F →
      (ps u).2.1 ∈ seen ∨ (ps u).2.2 ∈ seen ∨
        ∃ v : Fin L, v < u ∧
          ((ps v).2.1 = (ps u).2.1 ∨ (ps v).2.2 = (ps u).2.1 ∨
            (ps v).2.1 = (ps u).2.2 ∨ (ps v).2.2 = (ps u).2.2)

/-- Decidability of `IsGuidedOddWalk`. -/
instance instDecidableIsGuidedOddWalk {k n m r s Δ L : ℕ} {H : UniformMultiHypergraph k n m}
    {bs : List (PeelBucket n m)} (G : OddLevelGoodPairs H bs s Δ (r := r))
    (S₀ : Finset (Fin n × Bool)) (seen : Finset (Fin m)) (F : Finset (Fin L))
    (ps : Fin L → OddPairIdx bs) : Decidable (IsGuidedOddWalk G S₀ seen F ps) :=
  inferInstanceAs (Decidable (IsValidOddWalk G S₀ ps ∧
    ∀ u : Fin L, u ∉ F →
      (ps u).2.1 ∈ seen ∨ (ps u).2.2 ∈ seen ∨
        ∃ v : Fin L, v < u ∧
          ((ps v).2.1 = (ps u).2.1 ∨ (ps v).2.2 = (ps u).2.1 ∨
            (ps v).2.1 = (ps u).2.2 ∨ (ps v).2.2 = (ps u).2.2)))

/-- **2-Type Guided-Walk Weight Bound**: for any schedule `F : Finset (Fin L)` with
`#seen + #F + L ≤ B`, the total `oddWalkGammaWeight` of all guided paired walks from `S₀` is at
most `(2 * B * Δ / d_t) ^ (L - #F)`. -/
theorem sum_guidedOddWalk_gammaWeight_le {k n m r s Δ τ B : ℕ}
    {H : UniformMultiHypergraph k n m} {bs : List (PeelBucket n m)}
    (hL : 0 < bs.length) (hτ : 2 ≤ τ) (hgood : 0 < oddGoodMult n r s) (hr : r ≤ 2 * n)
    (hdisj : ∀ i j : Fin bs.length, i ≠ j → Disjoint (bs.get i).clauses (bs.get j).clauses)
    (G : OddLevelGoodPairs H bs s Δ (r := r)) :
    ∀ (L : ℕ) (S₀ : OddKikuchiVert n r) (seen : Finset (Fin m)) (F : Finset (Fin L)),
      #seen + #F + L ≤ B →
      (∑ ps : Fin L → OddPairIdx bs,
        if IsGuidedOddWalk G S₀.1 seen F ps then oddWalkGammaWeight G τ S₀.1 ps else 0) ≤
        ((2 * (B : ℝ) * (Δ : ℝ)) / oddKikuchiAvgDeg bs.length τ n r s) ^ (L - #F)
  | 0, S₀, seen, F, _ => by
    have hF0 : #F = 0 := by
      have hle := card_le_univ F
      simpa using hle
    rw [hF0, Nat.sub_zero, pow_zero]
    calc (∑ ps : Fin 0 → OddPairIdx bs,
          if IsGuidedOddWalk G S₀.1 seen F ps then oddWalkGammaWeight G τ S₀.1 ps else 0)
        ≤ ∑ _ps : Fin 0 → OddPairIdx bs, (1 : ℝ) :=
          sum_le_sum fun ps _ ↦ by split_ifs <;> simp [oddWalkGammaWeight]
      _ = 1 := by simp
  | L + 1, S₀, seen, F, hB => by
    classical
    let d := oddKikuchiAvgDeg bs.length τ n r s
    have hd_pos : 0 < d := oddKikuchiAvgDeg_pos hL hτ hgood hr
    let e : (Fin (L + 1) → OddPairIdx bs) ≃ OddPairIdx bs × (Fin L → OddPairIdx bs) :=
      (Fin.consEquiv (fun _ ↦ OddPairIdx bs)).symm
    let F' : Finset (Fin L) := univ.filter (fun u : Fin L ↦ u.succ ∈ F)
    have hFcard : #F = #F' + (if (0 : Fin (L + 1)) ∈ F then 1 else 0) := by
      have hsplit : F = (F'.image Fin.succ) ∪ (if (0 : Fin (L + 1)) ∈ F then {0} else ∅) := by
        ext x
        refine Fin.cases ?_ ?_ x
        · by_cases h0 : (0 : Fin (L + 1)) ∈ F <;> simp [h0]
        · intro u
          by_cases h0 : (0 : Fin (L + 1)) ∈ F <;> simp [h0, F', Fin.succ_ne_zero]
      have hdisjF : Disjoint (F'.image Fin.succ) (if (0 : Fin (L + 1)) ∈ F then {0} else ∅) := by
        rw [disjoint_left]
        intro x hx1 hx2
        obtain ⟨u, _, rfl⟩ := mem_image.mp hx1
        by_cases h0 : (0 : Fin (L + 1)) ∈ F
        · rw [ite_eq_left h0, mem_singleton] at hx2
          exact Fin.succ_ne_zero u hx2
        · rw [ite_eq_right h0] at hx2
          exact notMem_empty _ hx2
      rw [hsplit, card_union_of_disjoint hdisjF, card_image_of_injective _ (Fin.succ_injective _)]
      by_cases h0 : (0 : Fin (L + 1)) ∈ F <;> simp [h0]
    have hF'le : #F' ≤ L := (card_le_univ F').trans_eq (by simp)
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hshift : ∀ (p₀ : OddPairIdx bs) (rest : Fin L → OddPairIdx bs) (u : Fin (L + 1)),
        oddWalkPath H bs S₀.1 (e.symm (p₀, rest)) u.succ =
          oddWalkPath H bs
            (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) rest u :=
      fun p₀ rest u ↦ oddWalkPath_cons_succ H bs S₀.1 p₀ rest u
    have hguided_iff : ∀ (p₀ : OddPairIdx bs) (rest : Fin L → OddPairIdx bs),
        IsGuidedOddWalk G S₀.1 seen F (e.symm (p₀, rest)) ↔
          (IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 ∧
            ((0 : Fin (L + 1)) ∉ F → p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen)) ∧
          IsGuidedOddWalk G (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2))
            (insert p₀.2.1 (insert p₀.2.2 seen)) F' rest := by
      intro p₀ rest
      constructor
      · rintro ⟨hv, hg⟩
        obtain ⟨hact, hcard, hmem⟩ := hv 0
        have hS₀eq : (⟨oddWalkPath H bs S₀.1 (e.symm (p₀, rest)) (Fin.castSucc 0), hcard⟩ :
            OddKikuchiVert n r) = S₀ := Subtype.ext rfl
        rw [hS₀eq] at hmem
        have hp0 : (0 : Fin (L + 1)) ∉ F → p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen := by
          intro h0F
          rcases hg 0 h0F with h1 | h2 | ⟨v, hv0, _⟩
          · exact Or.inl (by simpa [e] using h1)
          · exact Or.inr (by simpa [e] using h2)
          · exact absurd hv0 (Fin.not_lt_zero v)
        refine ⟨⟨hact, hmem, hp0⟩, fun u ↦ ?_, fun u huF' ↦ ?_⟩
        · simpa [e, Fin.castSucc_succ, oddWalkPath_cons_succ] using hv u.succ
        · have huF : u.succ ∉ F := by simpa [F'] using huF'
          rcases hg u.succ huF with h1 | h2 | ⟨v, hvu, hEq⟩
          · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem (by simpa [e] using h1)))
          · exact Or.inr (Or.inl (mem_insert_of_mem (mem_insert_of_mem (by simpa [e] using h2))))
          · refine Fin.cases ?_ ?_ v hvu hEq
            · intro _ hEq0
              simp only [e, Equiv.symm_symm, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
                at hEq0
              rcases hEq0 with h | h | h | h
              · exact Or.inl (mem_insert.mpr (Or.inl h.symm))
              · exact Or.inl (mem_insert_of_mem (mem_insert.mpr (Or.inl h.symm)))
              · exact Or.inr (Or.inl (mem_insert.mpr (Or.inl h.symm)))
              · exact Or.inr (Or.inl (mem_insert_of_mem (mem_insert.mpr (Or.inl h.symm))))
            · intro v' hv' hEq'
              exact Or.inr (Or.inr ⟨v', Fin.succ_lt_succ_iff.mp hv', by simpa [e] using hEq'⟩)
      · rintro ⟨⟨hact, hmem, hp0⟩, hvrest, hgrest⟩
        refine ⟨fun u ↦ ?_, fun u huF ↦ ?_⟩
        · refine Fin.cases ?_ ?_ u
          · exact ⟨hact, S₀.2, hmem⟩
          · intro u'
            simpa [e, Fin.castSucc_succ, oddWalkPath_cons_succ] using hvrest u'
        · refine Fin.cases ?_ ?_ u huF
          · intro h0F
            rcases hp0 h0F with h1 | h2
            · exact Or.inl (by simpa [e] using h1)
            · exact Or.inr (Or.inl (by simpa [e] using h2))
          · intro u' hu'F
            have hu'F' : u' ∉ F' := by simpa [F'] using hu'F
            rcases hgrest u' hu'F' with h1 | h2 | ⟨v', hv', hEq'⟩
            · rcases mem_insert.mp h1 with h | h1'
              · exact Or.inr (Or.inr ⟨0, Fin.succ_pos u', Or.inl (by simpa [e] using h.symm)⟩)
              · rcases mem_insert.mp h1' with h | hseen
                · exact Or.inr (Or.inr ⟨0, Fin.succ_pos u',
                    Or.inr (Or.inl (by simpa [e] using h.symm))⟩)
                · exact Or.inl (by simpa [e] using hseen)
            · rcases mem_insert.mp h2 with h | h2'
              · exact Or.inr (Or.inr ⟨0, Fin.succ_pos u',
                  Or.inr (Or.inr (Or.inl (by simpa [e] using h.symm)))⟩)
              · rcases mem_insert.mp h2' with h | hseen
                · exact Or.inr (Or.inr ⟨0, Fin.succ_pos u',
                    Or.inr (Or.inr (Or.inr (by simpa [e] using h.symm)))⟩)
                · exact Or.inr (Or.inl (by simpa [e] using hseen))
            · exact Or.inr (Or.inr ⟨v'.succ, Fin.succ_lt_succ_iff.mpr hv', by simpa [e] using hEq'⟩)
    have hsplit_term : ∀ (p₀ : OddPairIdx bs) (rest : Fin L → OddPairIdx bs),
        (if IsGuidedOddWalk G S₀.1 seen F (e.symm (p₀, rest)) then
          oddWalkGammaWeight G τ S₀.1 (e.symm (p₀, rest))
        else 0) =
        if h0 : IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 ∧
            ((0 : Fin (L + 1)) ∉ F → p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen) then
          (oddKikuchiGamma G τ S₀)⁻¹ *
            (if IsGuidedOddWalk G
                (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2))
                (insert p₀.2.1 (insert p₀.2.2 seen)) F' rest then
              oddWalkGammaWeight G τ
                (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) rest
            else 0)
        else 0 := by
      intro p₀ rest
      by_cases h0 : IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 ∧
          ((0 : Fin (L + 1)) ∉ F → p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen)
      · rw [dite_eq_left h0]
        by_cases hrest : IsGuidedOddWalk G
            (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2))
            (insert p₀.2.1 (insert p₀.2.2 seen)) F' rest
        · have hg : IsGuidedOddWalk G S₀.1 seen F (e.symm (p₀, rest)) :=
            (hguided_iff p₀ rest).mpr ⟨h0, hrest⟩
          rw [ite_eq_left hg, ite_eq_left hrest]
          unfold oddWalkGammaWeight
          rw [Fin.prod_univ_succ]
          congr 1
          · change (if hc : #S₀.1 = r then (oddKikuchiGamma G τ ⟨S₀.1, hc⟩)⁻¹ else 0) = _
            rw [dite_eq_left S₀.2]
          · refine prod_congr rfl fun u _ ↦ ?_
            have hsh := hshift p₀ rest u.castSucc
            simp only [Fin.castSucc_succ, hsh]
        · have hng : ¬IsGuidedOddWalk G S₀.1 seen F (e.symm (p₀, rest)) :=
            fun hg ↦ hrest ((hguided_iff p₀ rest).mp hg).2
          rw [ite_eq_right hng, ite_eq_right hrest, mul_zero]
      · have hng : ¬IsGuidedOddWalk G S₀.1 seen F (e.symm (p₀, rest)) :=
          fun hg ↦ h0 ((hguided_iff p₀ rest).mp hg).1
        rw [ite_eq_right hng, dite_eq_right h0]
    simp_rw [hsplit_term]
    by_cases h0F : (0 : Fin (L + 1)) ∈ F
    · have hcardEq : #F = #F' + 1 := by simpa [h0F] using hFcard
      have hexp : L + 1 - #F = L - #F' := by omega
      rw [hexp]
      have hinner : ∀ p₀ : OddPairIdx bs,
          (∑ rest : Fin L → OddPairIdx bs,
            if h0 : IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 ∧
                ((0 : Fin (L + 1)) ∉ F → p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen) then
              (oddKikuchiGamma G τ S₀)⁻¹ *
                (if IsGuidedOddWalk G
                    (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2))
                    (insert p₀.2.1 (insert p₀.2.2 seen)) F' rest then
                  oddWalkGammaWeight G τ
                    (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) rest
                else 0)
            else 0) ≤
          if IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 then
            (oddKikuchiGamma G τ S₀)⁻¹ * ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F')
          else 0 := by
        intro p₀
        by_cases hactS : IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2
        · have hcond : IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 ∧
              ((0 : Fin (L + 1)) ∉ F → p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen) :=
            ⟨hactS.1, hactS.2, fun hnot ↦ absurd h0F hnot⟩
          simp_rw [dite_eq_left hcond]
          rw [ite_eq_left hactS, ← mul_sum]
          have hgood0 := G.good p₀.1 p₀.2.1 hactS.1.fst_mem p₀.2.2 hactS.1.snd_mem_erase S₀ hactS.2
          have he₁ : #(copy1Edge H (bs.get p₀.1) p₀.2.1) = s := by
            rw [card_copy1Edge]; exact G.trim_card p₀.1 p₀.2.1 hactS.1.fst_mem
          have he₂ : #(copy2Edge H (bs.get p₀.1) p₀.2.2) = s := by
            rw [card_copy2Edge]
            exact G.trim_card p₀.1 p₀.2.2 (mem_of_mem_erase hactS.1.snd_mem_erase)
          have hS₁ : #(symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) = r := by
            rw [pairEdge_eq]
            exact card_symmDiff_of_isBalancedInc S₀.2 he₁ he₂
              (disjoint_copy1Edge_copy2Edge _ _ _ _) hgood0.isBalancedInc
          have hbudget : #(insert p₀.2.1 (insert p₀.2.2 seen)) + #F' + L ≤ B := by
            have h1 := card_insert_le p₀.2.1 (insert p₀.2.2 seen)
            have h2 := card_insert_le p₀.2.2 seen
            omega
          have ih := sum_guidedOddWalk_gammaWeight_le hL hτ hgood hr hdisj G L ⟨_, hS₁⟩
            (insert p₀.2.1 (insert p₀.2.2 seen)) F' hbudget
          exact mul_le_mul_of_nonneg_left ih
            (inv_nonneg.mpr (oddKikuchiGamma_pos hL hτ hgood hr G S₀).le)
        · have hnc : ¬(IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 ∧
              ((0 : Fin (L + 1)) ∉ F → p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen)) :=
            fun h ↦ hactS ⟨h.1, h.2.1⟩
          simp [hactS, hnc]
      calc ∑ p₀ : OddPairIdx bs, ∑ rest : Fin L → OddPairIdx bs, _
          ≤ ∑ p₀ : OddPairIdx bs,
              if IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 then
                (oddKikuchiGamma G τ S₀)⁻¹ * ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F')
              else 0 := sum_le_sum fun p₀ _ ↦ hinner p₀
        _ = ((oddKikuchiDeg G S₀ : ℝ) * (oddKikuchiGamma G τ S₀)⁻¹) *
              ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F') := by
            rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, oddKikuchiDeg_eq]
            ring
        _ ≤ 1 * ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F') := by
            gcongr
            have hpos := oddKikuchiGamma_pos hL hτ hgood hr G S₀
            rw [← div_eq_mul_inv, div_le_one hpos, oddKikuchiGamma_eq]
            linarith
        _ = ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F') := one_mul _
    · have hcardEq : #F = #F' := by simpa [h0F] using hFcard
      have hexp : L + 1 - #F = (L - #F') + 1 := by omega
      rw [hexp, pow_succ']
      have hinner : ∀ p₀ : OddPairIdx bs,
          (∑ rest : Fin L → OddPairIdx bs,
            if h0 : IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 ∧
                ((0 : Fin (L + 1)) ∉ F → p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen) then
              (oddKikuchiGamma G τ S₀)⁻¹ *
                (if IsGuidedOddWalk G
                    (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2))
                    (insert p₀.2.1 (insert p₀.2.2 seen)) F' rest then
                  oddWalkGammaWeight G τ
                    (symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) rest
                else 0)
            else 0) ≤
          if IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 ∧
              (p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen) then
            d⁻¹ * ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F')
          else 0 := by
        intro p₀
        by_cases hcond : IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 ∧
            (p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen)
        · have h0 : IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 ∧
              ((0 : Fin (L + 1)) ∉ F → p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen) :=
            ⟨hcond.1, hcond.2.1, fun _ ↦ hcond.2.2⟩
          simp_rw [dite_eq_left h0]
          rw [ite_eq_left hcond, ← mul_sum]
          have hgood0 := G.good p₀.1 p₀.2.1 hcond.1.fst_mem p₀.2.2 hcond.1.snd_mem_erase
            S₀ hcond.2.1
          have he₁ : #(copy1Edge H (bs.get p₀.1) p₀.2.1) = s := by
            rw [card_copy1Edge]; exact G.trim_card p₀.1 p₀.2.1 hcond.1.fst_mem
          have he₂ : #(copy2Edge H (bs.get p₀.1) p₀.2.2) = s := by
            rw [card_copy2Edge]
            exact G.trim_card p₀.1 p₀.2.2 (mem_of_mem_erase hcond.1.snd_mem_erase)
          have hS₁ : #(symmDiff S₀.1 (pairEdge H (bs.get p₀.1) p₀.2.1 p₀.2.2)) = r := by
            rw [pairEdge_eq]
            exact card_symmDiff_of_isBalancedInc S₀.2 he₁ he₂
              (disjoint_copy1Edge_copy2Edge _ _ _ _) hgood0.isBalancedInc
          have hins_le : #(insert p₀.2.1 (insert p₀.2.2 seen)) ≤ #seen + 1 := by
            rcases hcond.2.2 with h1 | h2
            · rw [insert_comm, insert_eq_of_mem h1]
              exact card_insert_le p₀.2.2 seen
            · rw [insert_eq_of_mem h2]
              exact card_insert_le p₀.2.1 seen
          have hbudget : #(insert p₀.2.1 (insert p₀.2.2 seen)) + #F' + L ≤ B := by omega
          have ih := sum_guidedOddWalk_gammaWeight_le hL hτ hgood hr hdisj G L ⟨_, hS₁⟩
            (insert p₀.2.1 (insert p₀.2.2 seen)) F' hbudget
          have hinv_le : (oddKikuchiGamma G τ S₀)⁻¹ ≤ d⁻¹ := by
            apply inv_anti₀ hd_pos
            rw [oddKikuchiGamma_eq]
            have : (0 : ℝ) ≤ oddKikuchiDeg G S₀ := Nat.cast_nonneg _
            linarith
          calc (oddKikuchiGamma G τ S₀)⁻¹ * _
              ≤ (oddKikuchiGamma G τ S₀)⁻¹ * ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F') :=
                mul_le_mul_of_nonneg_left ih
                  (inv_nonneg.mpr (oddKikuchiGamma_pos hL hτ hgood hr G S₀).le)
            _ ≤ d⁻¹ * ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F') :=
                mul_le_mul_of_nonneg_right hinv_le (by positivity)
        · have hnc : ¬(IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 ∧
              ((0 : Fin (L + 1)) ∉ F → p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen)) :=
            fun h ↦ hcond ⟨h.1, h.2.1, h.2.2 h0F⟩
          simp [hcond, hnc]
      calc ∑ p₀ : OddPairIdx bs, ∑ rest : Fin L → OddPairIdx bs, _
          ≤ ∑ p₀ : OddPairIdx bs,
              if IsActiveOddPair bs p₀ ∧ S₀ ∈ G.pairs p₀.1 p₀.2.1 p₀.2.2 ∧
                  (p₀.2.1 ∈ seen ∨ p₀.2.2 ∈ seen) then
                d⁻¹ * ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F')
              else 0 := sum_le_sum fun p₀ _ ↦ hinner p₀
        _ = (#({p : OddPairIdx bs |
              IsActiveOddPair bs p ∧ S₀ ∈ G.pairs p.1 p.2.1 p.2.2 ∧
                (p.2.1 ∈ seen ∨ p.2.2 ∈ seen)} : Finset (OddPairIdx bs)) : ℝ) *
              (d⁻¹ * ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F')) := by
            rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
        _ ≤ ((2 * #seen * Δ : ℕ) : ℝ) *
              (d⁻¹ * ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F')) := by
            have hc : (#({p : OddPairIdx bs |
                IsActiveOddPair bs p ∧ S₀ ∈ G.pairs p.1 p.2.1 p.2.2 ∧
                  (p.2.1 ∈ seen ∨ p.2.2 ∈ seen)} : Finset (OddPairIdx bs)) : ℝ) ≤
                ((2 * #seen * Δ : ℕ) : ℝ) := by
              exact_mod_cast card_incident_seen_le hdisj G S₀ seen
            gcongr
        _ ≤ (2 * (B : ℝ) * (Δ : ℝ)) *
              (d⁻¹ * ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F')) := by
            have hsB : (#seen : ℝ) ≤ B := by exact_mod_cast (show #seen ≤ B by omega)
            push_cast
            gcongr
        _ = (2 * (B : ℝ) * (Δ : ℝ)) / d * ((2 * (B : ℝ) * (Δ : ℝ)) / d) ^ (L - #F') := by
            ring

/-- **Core Odd-Arity Trace Moment Bound (`main.tex:603`, `643`)**:
For any peeling level with `L > 0` buckets of size `τ ≥ 2`, `0 < oddGoodMult n r s`, `r ≤ 2 * n`,
positive integer `p`, and `(4 * p)`-wise `η`-biased distribution `D` (`0 ≤ η`), provided
`8 * p * Δ ≤ d_t`:
`E_{b ~ D}[trace ((B^{(t)}_b) ^ (2 * p))] ≤`
`binom(2n, r) * (32 * p * Δ / d_t) ^ p + η * binom(2n, r)`. -/
theorem oddKikuchi_expect_trace_pow_le {k n m r s Δ τ p : ℕ}
    {bs : List (PeelBucket n m)} (hL : 0 < bs.length) (hτ : 2 ≤ τ)
    (hgood : 0 < oddGoodMult n r s) (hr : r ≤ 2 * n) (hp : 0 < p)
    (hdisj : ∀ i j : Fin bs.length, i ≠ j → Disjoint (bs.get i).clauses (bs.get j).clauses)
    {η : ℝ} (hη : 0 ≤ η) {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias (4 * p) η D)
    (ψ : WeightedKXORScheme k n m) (G : OddLevelGoodPairs ψ.hypergraph bs s Δ (r := r))
    (hpd : 8 * (p : ℝ) * (Δ : ℝ) ≤ oddKikuchiAvgDeg bs.length τ n r s) :
    (∑ b : Fin m → Bool, (D b).toReal * ((oddKikuchiReweighted ψ G τ b) ^ (2 * p)).trace) ≤
      ((2 * n).choose r : ℝ) *
          (32 * (p : ℝ) * (Δ : ℝ) / oddKikuchiAvgDeg bs.length τ n r s) ^ p +
        η * ((2 * n).choose r : ℝ) := by
  classical
  let d := oddKikuchiAvgDeg bs.length τ n r s
  have hd_pos : 0 < d := oddKikuchiAvgDeg_pos hL hτ hgood hr
  have hℓ : 0 < 2 * p := by omega
  have htrace_eq : ∀ b : Fin m → Bool,
      ((oddKikuchiReweighted ψ G τ b) ^ (2 * p)).trace =
        ∑ S₀ : OddKikuchiVert n r, ∑ ps : Fin (2 * p) → OddPairIdx bs,
          if IsValidClosedOddWalk G S₀.1 ps then
            oddWalkGammaWeight G τ S₀.1 ps *
              (∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)) *
              (∏ i : Fin (2 * (2 * p)), signVal (b (oddPairFlat ps i)))
          else 0 := by
    intro b
    rw [oddKikuchiReweighted_eq,
      trace_reweightMatrix_pow (oddKikuchiGamma_pos hL hτ hgood hr G),
      oddKikuchi_trace_eq_sum_walks hℓ ψ G b]
    refine sum_congr rfl fun S₀ _ ↦ sum_congr rfl fun ps _ ↦ ?_
    rw [prod_signVal_oddPairFlat ps b]
  simp_rw [htrace_eq]
  -- Swap expectation with walk sums
  have hswap :
      (∑ b : Fin m → Bool, (D b).toReal *
        ∑ S₀ : OddKikuchiVert n r, ∑ ps : Fin (2 * p) → OddPairIdx bs,
          if IsValidClosedOddWalk G S₀.1 ps then
            oddWalkGammaWeight G τ S₀.1 ps *
              (∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)) *
              (∏ i : Fin (2 * (2 * p)), signVal (b (oddPairFlat ps i)))
          else 0) =
      ∑ S₀ : OddKikuchiVert n r, ∑ ps : Fin (2 * p) → OddPairIdx bs,
        if IsValidClosedOddWalk G S₀.1 ps then
          oddWalkGammaWeight G τ S₀.1 ps *
            (∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)) *
            (∑ b : Fin m → Bool, (D b).toReal *
              ∏ i : Fin (2 * (2 * p)), signVal (b (oddPairFlat ps i)))
        else 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun S₀ _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun ps _ ↦ ?_
    by_cases hvc : IsValidClosedOddWalk G S₀.1 ps
    · simp only [hvc, ↓reduceIte]
      refine sum_congr rfl fun b _ ↦ by ring
    · simp [hvc]
  rw [hswap]
  -- Split each walk into even-multiplicity (`oddSupport (oddPairFlat ps) = ∅`) and non-even
  have hterm_le : ∀ (S₀ : OddKikuchiVert n r) (ps : Fin (2 * p) → OddPairIdx bs),
      (if IsValidClosedOddWalk G S₀.1 ps then
        oddWalkGammaWeight G τ S₀.1 ps *
          (∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)) *
          (∑ b : Fin m → Bool, (D b).toReal *
            ∏ i : Fin (2 * (2 * p)), signVal (b (oddPairFlat ps i)))
      else 0) ≤
      (if IsValidOddWalk G S₀.1 ps ∧ oddSupport (oddPairFlat ps) = ∅ then
        oddWalkGammaWeight G τ S₀.1 ps
      else 0) +
      η * (if IsValidOddWalk G S₀.1 ps then
        oddWalkGammaWeight G τ S₀.1 ps
      else 0) := by
    intro S₀ ps
    have hgw := oddWalkGammaWeight_nonneg hL hτ hgood hr G S₀.1 ps
    have hw_le : |∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)| ≤ 1 := by
      rw [abs_prod]
      have hprod1 : ∀ (T : Finset (Fin (2 * p))),
          (∏ u ∈ T, |ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2|) ≤ 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [prod_insert ha]
          have ha1 := ψ.abs_weight_le_one (ps a).2.1
          have ha2 := ψ.abs_weight_le_one (ps a).2.2
          have h1 : |ψ.weights (ps a).2.1 * ψ.weights (ps a).2.2| ≤ 1 := by
            rw [abs_mul]
            nlinarith [abs_nonneg (ψ.weights (ps a).2.1), abs_nonneg (ψ.weights (ps a).2.2)]
          have h2 : 0 ≤ |ψ.weights (ps a).2.1 * ψ.weights (ps a).2.2| := abs_nonneg _
          have h3 : 0 ≤ ∏ u ∈ s, |ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2| :=
            prod_nonneg fun _ _ ↦ abs_nonneg _
          nlinarith
      exact hprod1 univ
    by_cases hvc : IsValidClosedOddWalk G S₀.1 ps
    · rw [ite_eq_left hvc, ite_eq_left hvc.1]
      by_cases hodd : oddSupport (oddPairFlat ps) = ∅
      · rw [ite_eq_left ⟨hvc.1, hodd⟩]
        have hsign : ∀ b : Fin m → Bool,
            (∏ i : Fin (2 * (2 * p)), signVal (b (oddPairFlat ps i))) = 1 := by
          intro b
          rw [prod_signVal_eq_chi_oddSupport, hodd, chi_empty]
        simp_rw [hsign, mul_one, sum_toReal, mul_one]
        have hle1 : oddWalkGammaWeight G τ S₀.1 ps *
            (∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)) ≤
            oddWalkGammaWeight G τ S₀.1 ps := by
          calc _ ≤ oddWalkGammaWeight G τ S₀.1 ps *
                |∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hgw
            _ ≤ oddWalkGammaWeight G τ S₀.1 ps * 1 := mul_le_mul_of_nonneg_left hw_le hgw
            _ = oddWalkGammaWeight G τ S₀.1 ps := mul_one _
        nlinarith [mul_nonneg hη hgw]
      · rw [ite_eq_right (fun h : IsValidOddWalk G S₀.1 ps ∧ oddSupport (oddPairFlat ps) = ∅ ↦
          hodd h.2), zero_add]
        have hne : (oddSupport (oddPairFlat ps)).Nonempty := nonempty_iff_ne_empty.mpr hodd
        have hD' : IsKWiseSmallBias (2 * (2 * p)) η D := by
          simpa [show 2 * (2 * p) = 4 * p by omega] using hD
        have hbias := abs_expect_prod_signVal_le_of_isKWiseSmallBias hD' (oddPairFlat ps) hne
        calc oddWalkGammaWeight G τ S₀.1 ps *
              (∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)) *
              (∑ b : Fin m → Bool, (D b).toReal *
                ∏ i : Fin (2 * (2 * p)), signVal (b (oddPairFlat ps i)))
            ≤ |oddWalkGammaWeight G τ S₀.1 ps *
                (∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)) *
                (∑ b : Fin m → Bool, (D b).toReal *
                  ∏ i : Fin (2 * (2 * p)), signVal (b (oddPairFlat ps i)))| := le_abs_self _
          _ = oddWalkGammaWeight G τ S₀.1 ps *
                |∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)| *
                |∑ b : Fin m → Bool, (D b).toReal *
                  ∏ i : Fin (2 * (2 * p)), signVal (b (oddPairFlat ps i))| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hgw]
          _ ≤ oddWalkGammaWeight G τ S₀.1 ps * 1 * η := by
                have h1 : oddWalkGammaWeight G τ S₀.1 ps *
                    |∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)| ≤
                    oddWalkGammaWeight G τ S₀.1 ps * 1 :=
                  mul_le_mul_of_nonneg_left hw_le hgw
                have h2 : 0 ≤ oddWalkGammaWeight G τ S₀.1 ps *
                    |∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)| := by
                  positivity
                nlinarith
          _ = η * oddWalkGammaWeight G τ S₀.1 ps := by ring
    · rw [ite_eq_right hvc]
      apply add_nonneg
      · split_ifs <;> linarith
      · apply mul_nonneg hη
        split_ifs <;> linarith
  -- Bound each starting vertex `S₀`
  have hperS : ∀ S₀ : OddKikuchiVert n r,
      (∑ ps : Fin (2 * p) → OddPairIdx bs,
        if IsValidClosedOddWalk G S₀.1 ps then
          oddWalkGammaWeight G τ S₀.1 ps *
            (∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)) *
            (∑ b : Fin m → Bool, (D b).toReal *
              ∏ i : Fin (2 * (2 * p)), signVal (b (oddPairFlat ps i)))
        else 0) ≤
      (32 * (p : ℝ) * (Δ : ℝ) / d) ^ p + η := by
    intro S₀
    have h1 : (∑ ps : Fin (2 * p) → OddPairIdx bs,
        if IsValidClosedOddWalk G S₀.1 ps then
          oddWalkGammaWeight G τ S₀.1 ps *
            (∏ u : Fin (2 * p), (ψ.weights (ps u).2.1 * ψ.weights (ps u).2.2)) *
            (∑ b : Fin m → Bool, (D b).toReal *
              ∏ i : Fin (2 * (2 * p)), signVal (b (oddPairFlat ps i)))
        else 0) ≤
        (∑ ps : Fin (2 * p) → OddPairIdx bs,
          if IsValidOddWalk G S₀.1 ps ∧ oddSupport (oddPairFlat ps) = ∅ then
            oddWalkGammaWeight G τ S₀.1 ps
          else 0) +
        η * (∑ ps : Fin (2 * p) → OddPairIdx bs,
          if IsValidOddWalk G S₀.1 ps then
            oddWalkGammaWeight G τ S₀.1 ps
          else 0) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun ps _ ↦ hterm_le S₀ ps
    have hpart2 : (∑ ps : Fin (2 * p) → OddPairIdx bs,
        if IsValidOddWalk G S₀.1 ps then oddWalkGammaWeight G τ S₀.1 ps else 0) ≤ 1 :=
      sum_validOddWalk_gammaWeight_le_one hL hτ hgood hr G (2 * p) S₀
    -- Cover even-multiplicity walks by all `F : Finset (Fin (2*p))` with `#F ≤ p`
    have hcover : ∀ ps : Fin (2 * p) → OddPairIdx bs,
        (if IsValidOddWalk G S₀.1 ps ∧ oddSupport (oddPairFlat ps) = ∅ then
          oddWalkGammaWeight G τ S₀.1 ps
        else 0) ≤
        ∑ F : Finset (Fin (2 * p)) with #F ≤ p,
          if IsGuidedOddWalk G S₀.1 ∅ F ps then
            oddWalkGammaWeight G τ S₀.1 ps
          else 0 := by
      intro ps
      have hgw := oddWalkGammaWeight_nonneg hL hτ hgood hr G S₀.1 ps
      by_cases hcond : IsValidOddWalk G S₀.1 ps ∧ oddSupport (oddPairFlat ps) = ∅
      · rw [ite_eq_left hcond]
        let F₀ : Finset (Fin (2 * p)) :=
          univ.filter (fun u : Fin (2 * p) ↦
            ∀ v : Fin (2 * p), v < u →
              (ps v).2.1 ≠ (ps u).2.1 ∧ (ps v).2.2 ≠ (ps u).2.1 ∧
                (ps v).2.1 ≠ (ps u).2.2 ∧ (ps v).2.2 ≠ (ps u).2.2)
        -- Every `u ∈ F₀` yields two distinct first occurrences `2 * u` and `2 * u + 1`
        have hF₀_card : #F₀ ≤ p := by
          let firstOcc : Finset (Fin (2 * (2 * p))) :=
            univ.filter (fun i : Fin (2 * (2 * p)) ↦
              ∀ j : Fin (2 * (2 * p)), j < i → oddPairFlat ps j ≠ oddPairFlat ps i)
          have hfirst_le : #firstOcc ≤ 2 * p := by
            have := card_firstOccurrences_le_div_two (seq := oddPairFlat ps) hcond.2
            simpa [firstOcc] using this
          let ev : Finset (Fin (2 * (2 * p))) :=
            F₀.image (fun u : Fin (2 * p) ↦ ⟨2 * u.val, by omega⟩)
          let od : Finset (Fin (2 * (2 * p))) :=
            F₀.image (fun u : Fin (2 * p) ↦ ⟨2 * u.val + 1, by omega⟩)
          have hev_sub : ev ⊆ firstOcc := by
            intro i hi
            obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
            have huF := (mem_filter.mp hu).2
            refine mem_filter.mpr ⟨mem_univ _, fun j hj ↦ ?_⟩
            have hj' : j.val < 2 * u.val := hj
            have hlt : j.val / 2 < u.val := by omega
            have hstep := huF ⟨j.val / 2, by omega⟩ (Fin.mk_lt_mk.mpr hlt)
            unfold oddPairFlat
            simp only [Nat.mul_mod_right, ↓reduceIte,
              show 2 * u.val / 2 = u.val by omega]
            split_ifs
            · exact hstep.1
            · exact hstep.2.1
          have hod_sub : od ⊆ firstOcc := by
            intro i hi
            obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
            have huF := (mem_filter.mp hu).2
            have hne_pair : (ps u).2.1 ≠ (ps u).2.2 := by
              have hact := (hcond.1 u).1
              exact Ne.symm (ne_of_mem_erase hact.snd_mem_erase)
            refine mem_filter.mpr ⟨mem_univ _, fun j hj ↦ ?_⟩
            have hj' : j.val < 2 * u.val + 1 := hj
            unfold oddPairFlat
            simp only [show (2 * u.val + 1) % 2 ≠ 0 by omega, ↓reduceIte,
              show (2 * u.val + 1) / 2 = u.val by omega]
            by_cases hsame : j.val / 2 = u.val
            · have hjeven : j.val % 2 = 0 := by omega
              rw [ite_eq_left hjeven]
              have hju : (⟨j.val / 2, by omega⟩ : Fin (2 * p)) = u := Fin.ext hsame
              rw [hju]
              exact hne_pair
            · have hlt : j.val / 2 < u.val := by omega
              have hstep := huF ⟨j.val / 2, by omega⟩ (Fin.mk_lt_mk.mpr hlt)
              split_ifs
              · exact hstep.2.2.1
              · exact hstep.2.2.2
          have hdisj_eo : Disjoint ev od := by
            rw [disjoint_left]
            intro i h1 h2
            obtain ⟨u₁, _, rfl⟩ := mem_image.mp h1
            obtain ⟨u₂, _, hEq⟩ := mem_image.mp h2
            have hval := congrArg Fin.val hEq
            dsimp only at hval
            omega
          have hcard_ev : #ev = #F₀ :=
            card_image_of_injective _ (fun u₁ u₂ h ↦ Fin.ext (by
              have hv := congrArg Fin.val h; dsimp only at hv; omega))
          have hcard_od : #od = #F₀ :=
            card_image_of_injective _ (fun u₁ u₂ h ↦ Fin.ext (by
              have hv := congrArg Fin.val h; dsimp only at hv; omega))
          have h2le : 2 * #F₀ ≤ #firstOcc := by
            have := card_le_card (union_subset hev_sub hod_sub)
            rw [card_union_of_disjoint hdisj_eo, hcard_ev, hcard_od] at this
            omega
          omega
        have hF₀_guided : IsGuidedOddWalk G S₀.1 ∅ F₀ ps := by
          refine ⟨hcond.1, fun u hu ↦ ?_⟩
          have hnot : ¬∀ v : Fin (2 * p), v < u →
              (ps v).2.1 ≠ (ps u).2.1 ∧ (ps v).2.2 ≠ (ps u).2.1 ∧
                (ps v).2.1 ≠ (ps u).2.2 ∧ (ps v).2.2 ≠ (ps u).2.2 := by
            intro hall
            exact hu (mem_filter.mpr ⟨mem_univ u, hall⟩)
          push Not at hnot
          obtain ⟨v, hvu, hbad⟩ := hnot
          refine Or.inr (Or.inr ⟨v, hvu, ?_⟩)
          by_contra hnone
          push Not at hnone
          exact hnone.2.2.2 (hbad hnone.1 hnone.2.1 hnone.2.2.1)
        calc oddWalkGammaWeight G τ S₀.1 ps
            = if IsGuidedOddWalk G S₀.1 ∅ F₀ ps then
                oddWalkGammaWeight G τ S₀.1 ps else 0 := (ite_eq_left hF₀_guided).symm
          _ ≤ ∑ F : Finset (Fin (2 * p)) with #F ≤ p,
                if IsGuidedOddWalk G S₀.1 ∅ F ps then
                  oddWalkGammaWeight G τ S₀.1 ps else 0 := by
              refine single_le_sum
                (s := univ.filter (fun F : Finset (Fin (2 * p)) ↦ #F ≤ p))
                (f := fun F ↦ if IsGuidedOddWalk G S₀.1 ∅ F ps then
                  oddWalkGammaWeight G τ S₀.1 ps else 0)
                (fun F _ ↦ ?_) (mem_filter.mpr ⟨mem_univ F₀, hF₀_card⟩)
              split_ifs <;> linarith
      · rw [ite_eq_right hcond]
        refine sum_nonneg fun F _ ↦ ?_
        split_ifs <;> linarith
    have hpd1 : (8 * (p : ℝ) * (Δ : ℝ)) / d ≤ 1 := (div_le_one hd_pos).mpr hpd
    have hpart1 : (∑ ps : Fin (2 * p) → OddPairIdx bs,
        if IsValidOddWalk G S₀.1 ps ∧ oddSupport (oddPairFlat ps) = ∅ then
          oddWalkGammaWeight G τ S₀.1 ps
        else 0) ≤ (32 * (p : ℝ) * (Δ : ℝ) / d) ^ p := by
      calc (∑ ps : Fin (2 * p) → OddPairIdx bs, _)
          ≤ ∑ ps : Fin (2 * p) → OddPairIdx bs, ∑ F : Finset (Fin (2 * p)) with #F ≤ p,
              if IsGuidedOddWalk G S₀.1 ∅ F ps then
                oddWalkGammaWeight G τ S₀.1 ps else 0 :=
            sum_le_sum fun ps _ ↦ hcover ps
        _ = ∑ F : Finset (Fin (2 * p)) with #F ≤ p, ∑ ps : Fin (2 * p) → OddPairIdx bs,
              if IsGuidedOddWalk G S₀.1 ∅ F ps then
                oddWalkGammaWeight G τ S₀.1 ps else 0 := sum_comm
        _ ≤ ∑ F : Finset (Fin (2 * p)) with #F ≤ p,
              ((8 * (p : ℝ) * (Δ : ℝ)) / d) ^ (2 * p - #F) := by
            refine sum_le_sum fun F hF ↦ ?_
            have hFp : #F ≤ p := (mem_filter.mp hF).2
            have hstep := sum_guidedOddWalk_gammaWeight_le (B := 4 * p)
              hL hτ hgood hr hdisj G (2 * p) S₀ ∅ F (by simp; omega)
            have h8 : 2 * ((4 * p : ℕ) : ℝ) * (Δ : ℝ) / oddKikuchiAvgDeg bs.length τ n r s =
                8 * (p : ℝ) * (Δ : ℝ) / d := by
              push_cast; dsimp only [d]; ring
            exact hstep.trans_eq (by rw [h8])
        _ ≤ ∑ F : Finset (Fin (2 * p)) with #F ≤ p,
              ((8 * (p : ℝ) * (Δ : ℝ)) / d) ^ p := by
            refine sum_le_sum fun F hF ↦ ?_
            have hFp : #F ≤ p := (mem_filter.mp hF).2
            exact pow_le_pow_of_le_one (by positivity) hpd1 (by omega)
        _ = (#({F : Finset (Fin (2 * p)) | #F ≤ p} : Finset (Finset (Fin (2 * p)))) : ℝ) *
              ((8 * (p : ℝ) * (Δ : ℝ)) / d) ^ p := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (4 : ℝ) ^ p * ((8 * (p : ℝ) * (Δ : ℝ)) / d) ^ p := by
            have hcardF : (#({F : Finset (Fin (2 * p)) | #F ≤ p} :
                Finset (Finset (Fin (2 * p)))) : ℝ) ≤ (4 : ℝ) ^ p := by
              have hle : #({F : Finset (Fin (2 * p)) | #F ≤ p} :
                  Finset (Finset (Fin (2 * p)))) ≤ 4 ^ p := by
                calc _ ≤ #(univ : Finset (Finset (Fin (2 * p)))) := card_filter_le _ _
                  _ = 2 ^ (2 * p) := by simp
                  _ = 4 ^ p := by rw [pow_mul]; norm_num
              exact_mod_cast hle
            gcongr
        _ = (32 * (p : ℝ) * (Δ : ℝ) / d) ^ p := by
            rw [← mul_pow]
            congr 1
            ring
    nlinarith [mul_le_mul_of_nonneg_left hpart2 hη]
  calc ∑ S₀ : OddKikuchiVert n r, _
      ≤ ∑ _S₀ : OddKikuchiVert n r, ((32 * (p : ℝ) * (Δ : ℝ) / d) ^ p + η) :=
        sum_le_sum fun S₀ _ ↦ hperS S₀
    _ = ((2 * n).choose r : ℝ) * ((32 * (p : ℝ) * (Δ : ℝ) / d) ^ p + η) := by
        rw [sum_const, card_univ, card_oddKikuchiVert, nsmul_eq_mul]
    _ = ((2 * n).choose r : ℝ) * (32 * (p : ℝ) * (Δ : ℝ) / d) ^ p +
          η * ((2 * n).choose r : ℝ) := by ring

end Papers.arxiv_2507_22265
