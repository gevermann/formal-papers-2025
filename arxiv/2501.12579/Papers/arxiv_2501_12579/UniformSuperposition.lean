module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12579.BitEncoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Shukla–Vedula Uniform Superposition Circuit

This module constructs and verifies the ancilla-free Shukla–Vedula uniform-superposition quantum
circuit (`uniformNatCircuit`) and its parallel tensor product (`uniformLehmerCircuit`) preparing
the uniform superposition over all `n!` Lehmer codes, used in Step 1 of the proof of Lemma 3
(`lemma:subset_state`, `main.tex:652-659, 754-900`) of Bravyi–Gosset–Havlicek–Schatzki
(`arXiv:2501.12579`).

## Main definitions

* `uniformNatCircuit`: exact ancilla-free `b`-qubit circuit preparing
  `k^{-1/2} ∑_{m=0}^{k-1} |encodeNat b m⟩` for `1 ≤ k ≤ 2^b` in `≤ 2 b` gates of arity `≤ 2`.
* `uniformLehmerCircuit`: parallel `permBits n`-qubit circuit preparing the exact uniform
  superposition `(n!)^{-1/2} ∑_{c ∈ lehmerCodes n} |encodeTuple n c⟩` in `≤ 2 * permBits n`
  gates of arity `≤ 2`.

## Main results

* `uniformNatCircuit_length_le`, `uniformNatCircuit_arity_le`, `uniformNatCircuit_run`.
* `uniformLehmerCircuit_length_le`, `uniformLehmerCircuit_arity_le`, `uniformLehmerCircuit_run`.
-/

public section

namespace Papers.arxiv_2501_12579

open scoped BigOperators
open Cslib.Quantum

/-! ### Part 1: Unconditional and 0-controlled Hadamard ranges -/

private theorem finset_expand_bit {b lo d : ℕ} (tFin : Fin b) (ht : tFin.val = lo + d)
    (x : Fin b → Bool) (hxt : x tFin = false) :
    (∑ y ∈ Finset.univ.filter (fun y : Fin b → Bool =>
        ∀ j : Fin b, j.val < lo ∨ lo + d ≤ j.val → y j = x j),
      (ket (Function.update y tFin false) + ket (Function.update y tFin true))) =
    ∑ z ∈ Finset.univ.filter (fun y : Fin b → Bool =>
        ∀ j : Fin b, j.val < lo ∨ lo + (d + 1) ≤ j.val → y j = x j), ket z := by
  let S₀ := Finset.univ.filter (fun y : Fin b → Bool =>
    ∀ j : Fin b, j.val < lo ∨ lo + d ≤ j.val → y j = x j)
  let S₁ := Finset.univ.filter (fun y : Fin b → Bool =>
    ∀ j : Fin b, j.val < lo ∨ lo + (d + 1) ≤ j.val → y j = x j)
  have hsplit : S₁ = S₀.image (fun y => Function.update y tFin false) ∪
      S₀.image (fun y => Function.update y tFin true) := by
    ext z
    simp only [S₁, S₀, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hz
      let y := Function.update z tFin false
      have hy : ∀ j : Fin b, j.val < lo ∨ lo + d ≤ j.val → y j = x j := by
        intro j hj
        by_cases hjt : j = tFin
        · subst hjt; dsimp only [y]; rw [Function.update_self, hxt]
        · dsimp only [y]; rw [Function.update_of_ne hjt]
          exact hz j (by
            rcases hj with h1 | h2
            · exact Or.inl h1
            · have hne : j.val ≠ lo + d := fun h => hjt (Fin.ext (h.trans ht.symm))
              exact Or.inr (by omega))
      cases hzt : z tFin
      · refine Or.inl ⟨y, hy, funext fun j => ?_⟩
        by_cases hjt : j = tFin
        · subst hjt; simp [y, hzt]
        · simp [y, Function.update_of_ne hjt]
      · refine Or.inr ⟨y, hy, funext fun j => ?_⟩
        by_cases hjt : j = tFin
        · subst hjt; simp [y, hzt]
        · simp [y, Function.update_of_ne hjt]
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) j hj
      · have hjt : j ≠ tFin := fun h => by
          have := congrArg Fin.val h; omega
        rw [Function.update_of_ne hjt]
        exact hy j (by rcases hj with h1 | h2 <;> [exact Or.inl h1; exact Or.inr (by omega)])
      · have hjt : j ≠ tFin := fun h => by
          have := congrArg Fin.val h; omega
        rw [Function.update_of_ne hjt]
        exact hy j (by rcases hj with h1 | h2 <;> [exact Or.inl h1; exact Or.inr (by omega)])
  have hdisj : Disjoint (S₀.image (fun y => Function.update y tFin false))
      (S₀.image (fun y => Function.update y tFin true)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rcases Finset.mem_image.mp h1 with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨y₂, _, hEq⟩
    have := congrFun hEq tFin
    simp at this
  have hinj (val : Bool) :
      Set.InjOn (fun y : Fin b → Bool => Function.update y tFin val) (S₀ : Set (Fin b → Bool)) := by
    intro y₁ h1 y₂ h2 hEq
    funext j
    by_cases hjt : j = tFin
    · subst hjt
      have a1 := (Finset.mem_filter.mp h1).2 j (Or.inr ht.ge)
      have a2 := (Finset.mem_filter.mp h2).2 j (Or.inr ht.ge)
      exact a1.trans a2.symm
    · have := congrFun hEq j
      simpa [Function.update_of_ne hjt] using this
  change ∑ y ∈ S₀, _ = ∑ z ∈ S₁, _
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (hinj false),
    Finset.sum_image (hinj true), ← Finset.sum_add_distrib]

/-- Apply `hadamardRY` unconditionally to wires `lo, lo+1, ..., hi-1` (`hi ≤ b`). -/
private noncomputable def uncondHRange (b lo hi : ℕ) (hhi : hi ≤ b) : Circuit b :=
  (List.range (hi - lo)).pmap
    (fun d (hd : d ∈ List.range (hi - lo)) =>
      place1 ⟨lo + d, by have := List.mem_range.mp hd; omega⟩ hadamardRY)
    (fun _ hd => hd)

/-- Apply `ctrl0`-controlled `hadamardRY` with control `c : Fin b` to wires `lo..hi-1`. -/
private noncomputable def ctrl0HRange (b lo hi : ℕ) (c : Fin b) (hhi : hi ≤ c.val) : Circuit b :=
  (List.range (hi - lo)).pmap
    (fun d (hd : d ∈ List.range (hi - lo)) =>
      have hlt : lo + d < c.val := by have := List.mem_range.mp hd; omega
      placeCtrl c ⟨lo + d, lt_trans hlt c.isLt⟩
        (fun h => by have hv : c.val = lo + d := congrArg Fin.val h; omega) false hadamardRY)
    (fun _ hd => hd)

private theorem uncondHRange_length (b lo hi : ℕ) (hhi : hi ≤ b) :
    (uncondHRange b lo hi hhi).length = hi - lo := by
  simp [uncondHRange]

private theorem uncondHRange_arity_le (b lo hi : ℕ) (hhi : hi ≤ b) :
    ∀ g ∈ uncondHRange b lo hi hhi, g.arity ≤ 2 := by
  intro g hg
  rcases List.mem_pmap.mp hg with ⟨_, _, rfl⟩
  rw [place1_arity]; omega

private theorem ctrl0HRange_length (b lo hi : ℕ) (c : Fin b) (hhi : hi ≤ c.val) :
    (ctrl0HRange b lo hi c hhi).length = hi - lo := by
  simp [ctrl0HRange]

private theorem ctrl0HRange_arity_le (b lo hi : ℕ) (c : Fin b) (hhi : hi ≤ c.val) :
    ∀ g ∈ ctrl0HRange b lo hi c hhi, g.arity ≤ 2 := by
  intro g hg
  rcases List.mem_pmap.mp hg with ⟨_, _, rfl⟩
  rw [placeCtrl_arity]

private theorem pmap_range_succ_eq {α : Type*} {d : ℕ} {f : ∀ t, t < d + 1 → α} :
    (List.range (d + 1)).pmap (fun t (ht : t ∈ List.range (d + 1)) => f t (List.mem_range.mp ht))
        (fun _ ht => ht) =
      (List.range d).pmap (fun t (ht : t ∈ List.range d) =>
        f t (Nat.lt_succ_of_lt (List.mem_range.mp ht))) (fun _ ht => ht) ++
      [f d (Nat.lt_succ_self d)] := by
  apply List.ext_getElem
  · simp
  · intro k hk1 _
    simp only [List.getElem_pmap, List.getElem_range, List.getElem_append, List.length_pmap,
      List.length_range, List.getElem_singleton]
    split_ifs with hkd
    · rfl
    · have hkeq : k = d := by simp at hk1; omega
      subst hkeq; rfl

private theorem filter_all_eq_singleton {b lo : ℕ} (x : Fin b → Bool) :
    Finset.univ.filter (fun y : Fin b → Bool =>
        ∀ j : Fin b, j.val < lo ∨ lo ≤ j.val → y j = x j) = {x} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => funext fun j => h j (Nat.lt_or_ge j.val lo), fun h j _ => congrFun h j⟩

private theorem eval_uncondHRange {b lo hi : ℕ} (hhi : hi ≤ b) (hlo : lo ≤ hi)
    (x : Fin b → Bool) (hx : ∀ j : Fin b, lo ≤ j.val → j.val < hi → x j = false) :
    Circuit.eval (uncondHRange b lo hi hhi) (ket x) =
      (((Real.sqrt 2) ^ (hi - lo) : ℝ) : ℂ)⁻¹ •
        ∑ y ∈ Finset.univ.filter (fun y : Fin b → Bool =>
            ∀ j : Fin b, j.val < lo ∨ hi ≤ j.val → y j = x j),
          ket y := by
  have hgen : ∀ d : ℕ, (hd : lo + d ≤ hi) →
      Circuit.eval
        ((List.range d).pmap
          (fun t (ht : t ∈ List.range d) =>
            place1 (⟨lo + t, by have := List.mem_range.mp ht; omega⟩ : Fin b) hadamardRY)
          (fun _ ht => ht)) (ket x) =
      (((Real.sqrt 2) ^ d : ℝ) : ℂ)⁻¹ •
        ∑ y ∈ Finset.univ.filter (fun y : Fin b → Bool =>
            ∀ j : Fin b, j.val < lo ∨ lo + d ≤ j.val → y j = x j),
          ket y := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [List.range_zero, List.pmap_nil, Circuit.eval_nil, pow_zero, Complex.ofReal_one,
        inv_one, one_smul, add_zero, filter_all_eq_singleton, Finset.sum_singleton]
    | succ d ih =>
      intro hd
      have hpmap := @pmap_range_succ_eq (PlacedGate b) d
        (fun t ht => place1 (⟨lo + t, by omega⟩ : Fin b) hadamardRY)
      rw [hpmap, Circuit.eval_append, ih (by omega), map_smul, map_sum]
      let tFin : Fin b := ⟨lo + d, by omega⟩
      have hxt : x tFin = false := hx tFin (by dsimp [tFin]; omega) (by dsimp [tFin]; omega)
      have hstep : ∀ y ∈ Finset.univ.filter (fun y : Fin b → Bool =>
            ∀ j : Fin b, j.val < lo ∨ lo + d ≤ j.val → y j = x j),
          Circuit.eval [place1 tFin hadamardRY] (ket y) =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
              (ket (Function.update y tFin false) + ket (Function.update y tFin true)) := by
        intro y hy
        have hyt : y tFin = false := by
          rw [(Finset.mem_filter.mp hy).2 tFin (Or.inr le_rfl), hxt]
        rw [Circuit.eval_cons, Circuit.eval_nil, eval_place1_hadamardRY_ket_false tFin y hyt]
      rw [Finset.sum_congr rfl hstep, ← Finset.smul_sum, smul_smul, pow_succ, Complex.ofReal_mul,
        mul_inv, finset_expand_bit tFin rfl x hxt]
  have h := hgen (hi - lo) (by omega)
  have hadd : lo + (hi - lo) = hi := by omega
  simpa only [uncondHRange, hadd] using h

private theorem eval_ctrl0HRange_off {b lo hi : ℕ} (c : Fin b) (hhi : hi ≤ c.val)
    (x : Fin b → Bool) (hc : x c = true) :
    Circuit.eval (ctrl0HRange b lo hi c hhi) (ket x) = ket x := by
  have hgen : ∀ d : ℕ, (hd : lo + d ≤ hi) →
      Circuit.eval
        ((List.range d).pmap
          (fun t (ht : t ∈ List.range d) =>
            have hlt : lo + t < c.val := by have := List.mem_range.mp ht; omega
            placeCtrl c ⟨lo + t, lt_trans hlt c.isLt⟩
              (fun h => by have hv : c.val = lo + t := congrArg Fin.val h; omega)
              false hadamardRY)
          (fun _ ht => ht)) (ket x) = ket x := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hpmap := @pmap_range_succ_eq (PlacedGate b) d (fun t ht =>
        have hlt : lo + t < c.val := by omega
        placeCtrl c ⟨lo + t, lt_trans hlt c.isLt⟩
          (fun h => by have hv : c.val = lo + t := congrArg Fin.val h; omega) false hadamardRY)
      rw [hpmap, Circuit.eval_append, ih (by omega), Circuit.eval_cons, Circuit.eval_nil,
        eval_placeCtrl_hadamardRY_ket_off _ _ _ _ x (by simp [hc])]
  by_cases hle : lo ≤ hi
  · exact hgen (hi - lo) (by omega)
  · simp [ctrl0HRange, Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)]

private theorem eval_ctrl0HRange_on {b lo hi : ℕ} (c : Fin b) (hhi : hi ≤ c.val) (hlo : lo ≤ hi)
    (x : Fin b → Bool) (hc : x c = false)
    (hx : ∀ j : Fin b, lo ≤ j.val → j.val < hi → x j = false) :
    Circuit.eval (ctrl0HRange b lo hi c hhi) (ket x) =
      (((Real.sqrt 2) ^ (hi - lo) : ℝ) : ℂ)⁻¹ •
        ∑ y ∈ Finset.univ.filter (fun y : Fin b → Bool =>
            ∀ j : Fin b, j.val < lo ∨ hi ≤ j.val → y j = x j),
          ket y := by
  have hgen : ∀ d : ℕ, (hd : lo + d ≤ hi) →
      Circuit.eval
        ((List.range d).pmap
          (fun t (ht : t ∈ List.range d) =>
            have hlt : lo + t < c.val := by have := List.mem_range.mp ht; omega
            placeCtrl c ⟨lo + t, lt_trans hlt c.isLt⟩
              (fun h => by have hv : c.val = lo + t := congrArg Fin.val h; omega)
              false hadamardRY)
          (fun _ ht => ht)) (ket x) =
      (((Real.sqrt 2) ^ d : ℝ) : ℂ)⁻¹ •
        ∑ y ∈ Finset.univ.filter (fun y : Fin b → Bool =>
            ∀ j : Fin b, j.val < lo ∨ lo + d ≤ j.val → y j = x j),
          ket y := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [List.range_zero, List.pmap_nil, Circuit.eval_nil, pow_zero, Complex.ofReal_one,
        inv_one, one_smul, add_zero, filter_all_eq_singleton, Finset.sum_singleton]
    | succ d ih =>
      intro hd
      have hlt : lo + d < c.val := by omega
      let tFin : Fin b := ⟨lo + d, lt_trans hlt c.isLt⟩
      have hne_ct : c ≠ tFin := fun h => by have := congrArg Fin.val h; dsimp [tFin] at this; omega
      have hpmap := @pmap_range_succ_eq (PlacedGate b) d (fun t ht =>
        have hlt' : lo + t < c.val := by omega
        placeCtrl c ⟨lo + t, lt_trans hlt' c.isLt⟩
          (fun h => by have hv : c.val = lo + t := congrArg Fin.val h; omega) false hadamardRY)
      rw [hpmap, Circuit.eval_append, ih (by omega), map_smul, map_sum]
      have hxt : x tFin = false := hx tFin (by dsimp [tFin]; omega) (by dsimp [tFin]; omega)
      have hstep : ∀ y ∈ Finset.univ.filter (fun y : Fin b → Bool =>
            ∀ j : Fin b, j.val < lo ∨ lo + d ≤ j.val → y j = x j),
          Circuit.eval [placeCtrl c tFin hne_ct false hadamardRY] (ket y) =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
              (ket (Function.update y tFin false) + ket (Function.update y tFin true)) := by
        intro y hy
        have hyc : y c = false := by
          rw [(Finset.mem_filter.mp hy).2 c (Or.inr (by omega)), hc]
        have hyt : y tFin = false := by
          rw [(Finset.mem_filter.mp hy).2 tFin (Or.inr le_rfl), hxt]
        rw [Circuit.eval_cons, Circuit.eval_nil,
          eval_placeCtrl_hadamardRY_ket_on c tFin hne_ct false y hyc hyt]
      rw [Finset.sum_congr rfl hstep, ← Finset.smul_sum, smul_smul, pow_succ, Complex.ofReal_mul,
        mul_inv, finset_expand_bit tFin rfl x hxt]
  have h := hgen (hi - lo) (by omega)
  have hadd : lo + (hi - lo) = hi := by omega
  simpa only [ctrl0HRange, hadd] using h

/-! ### Part 2: Shukla–Vedula rotation ladder and Hadamard expansion -/

/-- Prefix bitstring matching the high bits `> cut` of `k` and zero on bits `≤ cut`. -/
private def prefixBits (b k cut : ℕ) : Fin b → Bool :=
  fun j => if cut < j.val then k.testBit j.val else false

/-- The strictly increasing list of 1-bit positions of `k` below `b`. -/
private def oneBitPositions (b k : ℕ) : List ℕ :=
  (List.range b).filter fun i => k.testBit i

private theorem oneBitPositions_lt {b k i : ℕ} (hi : i ∈ oneBitPositions b k) : i < b := by
  simp only [oneBitPositions, List.mem_filter, List.mem_range] at hi
  exact hi.1

private theorem oneBitPositions_testBit {b k i : ℕ} (hi : i ∈ oneBitPositions b k) :
    k.testBit i = true := by
  simp only [oneBitPositions, List.mem_filter, List.mem_range] at hi
  exact hi.2

private theorem oneBitPositions_pairwise_lt (b k : ℕ) :
    (oneBitPositions b k).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private theorem oneBitPositions_length_le (b k : ℕ) : (oneBitPositions b k).length ≤ b := by
  calc
    (oneBitPositions b k).length ≤ (List.range b).length := List.length_filter_le _ _
    _ = b := List.length_range

/-- Phase 1 (top-down rotation ladder) of the Shukla–Vedula circuit on a decreasing list of 1-bit
positions `desc` (`[i_m, ..., i_0]`), given optional previous control `prev?`. -/
private noncomputable def svLadder (b k : ℕ) : Option (Fin b) → List ℕ → Circuit b
  | _, [] => []
  | _, [_] => []
  | prev?, i :: rest =>
    if hi : i < b then
      let iFin : Fin b := ⟨i, hi⟩
      let r := k % 2 ^ i
      let R := 2 ^ i + r
      if hR : 0 < R then
        let a := Real.sqrt ((2 ^ i : ℝ) / (R : ℝ))
        let s := Real.sqrt ((r : ℝ) / (R : ℝ))
        have hab : a ^ 2 + s ^ 2 = 1 := by
          have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div]
          have : (2 ^ i : ℝ) + (r : ℝ) = (R : ℝ) := by exact_mod_cast (rfl : 2 ^ i + r = R)
          rw [this, div_self hRpos.ne']
        let gate : PlacedGate b := match prev? with
          | none => place1 iFin (ryGate a s hab)
          | some c =>
            if hne : c ≠ iFin then placeCtrl c iFin hne true (ryGate a s hab)
            else place1 iFin (ryGate a s hab)
        gate :: svLadder b k (some iFin) rest
      else []
    else []

/-- Phase 2 (bottom-up Hadamard expansion) of the Shukla–Vedula circuit on an increasing list of
1-bit positions `asc` (`[i_0, ..., i_m]`). -/
private noncomputable def svHadamard (b : ℕ) : List ℕ → Circuit b
  | [] => []
  | i₀ :: rest =>
    (if h₀ : i₀ ≤ b then uncondHRange b 0 i₀ h₀ else []) ++
      svHadamardTail b i₀ rest
where
  svHadamardTail (b : ℕ) : ℕ → List ℕ → Circuit b
    | _, [] => []
    | prev, i :: rest =>
      (if hi : i < b then
        if prev ≤ i then ctrl0HRange b prev i ⟨i, hi⟩ le_rfl else []
      else []) ++ svHadamardTail b i rest

/-- **Shukla–Vedula exact uniform-superposition circuit** preparing
`|Unif(k)⟩ = k^{-1/2} ∑_{m=0}^{k-1} |encodeNat b m⟩` on `b` qubits (`1 ≤ k ≤ 2^b`) with zero
ancillas, at most `2 b` gates, and every gate of arity `≤ 2`. -/
noncomputable def uniformNatCircuit (b k : ℕ) : Circuit b :=
  if k = 2 ^ b then
    uncondHRange b 0 b le_rfl
  else
    let asc := oneBitPositions b k
    svLadder b k none asc.reverse ++ svHadamard b asc

private theorem svLadder_length_le (b k : ℕ) (prev? : Option (Fin b)) (l : List ℕ) :
    (svLadder b k prev? l).length ≤ l.length := by
  induction l generalizing prev? with
  | nil => simp [svLadder]
  | cons i rest ih =>
    cases rest with
    | nil => simp [svLadder]
    | cons j rest' =>
      simp only [svLadder]
      split_ifs
      · simp only [List.length_cons]
        have := ih (some ⟨i, ‹_›⟩)
        simp only [List.length_cons] at this
        omega
      · simp
      · simp

private theorem svLadder_arity_le (b k : ℕ) (prev? : Option (Fin b)) (l : List ℕ) :
    ∀ g ∈ svLadder b k prev? l, g.arity ≤ 2 := by
  induction l generalizing prev? with
  | nil => simp [svLadder]
  | cons i rest ih =>
    cases rest with
    | nil => simp [svLadder]
    | cons j rest' =>
      intro g hg
      simp only [svLadder] at hg
      split_ifs at hg
      · rcases List.mem_cons.mp hg with rfl | hmem
        · cases prev? with
          | none => rw [place1_arity]; omega
          | some c =>
            dsimp
            split_ifs <;> first | rw [placeCtrl_arity] | (rw [place1_arity]; omega)
        · exact ih _ g hmem
      · simp at hg
      · simp at hg

private theorem svHadamardTail_length_le (b prev : ℕ) (l : List ℕ)
    (hlt : l.Pairwise (· < ·)) (hprev : ∀ x ∈ l, prev < x) (hb : ∀ x ∈ l, x < b) :
    (svHadamard.svHadamardTail b prev l).length ≤ b - prev := by
  induction l generalizing prev with
  | nil => simp [svHadamard.svHadamardTail]
  | cons i rest ih =>
    rw [List.pairwise_cons] at hlt
    have hi_lt : i < b := hb i (List.mem_cons_self ..)
    have hprev_i : prev < i := hprev i (List.mem_cons_self ..)
    simp only [svHadamard.svHadamardTail, List.length_append, dite_eq_left hi_lt,
      ite_eq_left hprev_i.le, ctrl0HRange_length]
    have hrest := ih i hlt.2 hlt.1 (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    omega

private theorem svHadamardTail_arity_le (b prev : ℕ) (l : List ℕ) :
    ∀ g ∈ svHadamard.svHadamardTail b prev l, g.arity ≤ 2 := by
  induction l generalizing prev with
  | nil => simp [svHadamard.svHadamardTail]
  | cons i rest ih =>
    intro g hg
    simp only [svHadamard.svHadamardTail, List.mem_append] at hg
    rcases hg with h1 | h2
    · split_ifs at h1
      · exact ctrl0HRange_arity_le _ _ _ _ _ g h1
      · simp at h1
      · simp at h1
    · exact ih i g h2

theorem uniformNatCircuit_length_le (b k : ℕ) : (uniformNatCircuit b k).length ≤ 2 * b := by
  unfold uniformNatCircuit
  split_ifs
  · rw [uncondHRange_length]; omega
  · rw [List.length_append]
    have h1 : (svLadder b k none (oneBitPositions b k).reverse).length ≤ b := by
      have := svLadder_length_le b k none (oneBitPositions b k).reverse
      rw [List.length_reverse] at this
      exact this.trans (oneBitPositions_length_le b k)
    have h2 : (svHadamard b (oneBitPositions b k)).length ≤ b := by
      have hpw := oneBitPositions_pairwise_lt b k
      have hlt : ∀ x ∈ oneBitPositions b k, x < b := fun x hx => oneBitPositions_lt hx
      cases h : oneBitPositions b k with
      | nil => simp [svHadamard]
      | cons i₀ rest =>
        rw [h, List.pairwise_cons] at hpw
        have hi₀ : i₀ < b := hlt i₀ (by rw [h]; exact List.mem_cons_self ..)
        simp only [svHadamard, List.length_append, dite_eq_left hi₀.le, uncondHRange_length,
          Nat.sub_zero]
        have htail := svHadamardTail_length_le b i₀ rest hpw.2 hpw.1
          (fun x hx => hlt x (by rw [h]; exact List.mem_cons_of_mem _ hx))
        omega
    omega

theorem uniformNatCircuit_arity_le (b k : ℕ) :
    ∀ g ∈ uniformNatCircuit b k, g.arity ≤ 2 := by
  unfold uniformNatCircuit
  split_ifs
  · exact uncondHRange_arity_le b 0 b le_rfl
  · intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact svLadder_arity_le b k none _ g h1
    · cases h : oneBitPositions b k with
      | nil => rw [h] at h2; simp [svHadamard] at h2
      | cons i₀ rest =>
        rw [h] at h2
        simp only [svHadamard, List.mem_append] at h2
        rcases h2 with ha | hb
        · split_ifs at ha
          · exact uncondHRange_arity_le _ _ _ _ g ha
          · simp at ha
        · exact svHadamardTail_arity_le b i₀ rest g hb

/-! ### Part 3: Exactness of `uniformNatCircuit` -/

private theorem mod_two_pow_eq_sum_filter (k cut : ℕ) :
    k % 2 ^ cut = ∑ i ∈ (Finset.range cut).filter (fun i => k.testBit i), 2 ^ i := by
  have hlt : k % 2 ^ cut < 2 ^ cut := Nat.mod_lt k (by positivity)
  have hdec := decodeNat_encodeNat hlt
  rw [← hdec, decodeNat_eq_sum]
  simp only [encodeNat_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => if (k % 2 ^ cut).testBit j then 2 ^ j else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hbit⟩
    exact ⟨hi, by rwa [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at hbit⟩
  · rintro ⟨hi, hbit⟩
    exact ⟨hi, by rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]; exact hbit⟩

private theorem svLadder_eval {b k : ℕ} (hk0 : 0 < k) (hk : k < 2 ^ b) :
    Circuit.eval (svLadder b k none (oneBitPositions b k).reverse) (ket (fun _ => false)) =
      ∑ i ∈ (oneBitPositions b k).toFinset,
        ((Real.sqrt ((2 ^ i : ℝ) / (k : ℝ)) : ℝ) : ℂ) • ket (prefixBits b k i) := by
  let desc := (oneBitPositions b k).reverse
  have hpw_gt : desc.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (oneBitPositions_pairwise_lt b k)
  have hne : desc ≠ [] := by
    intro hemp
    have h0 : oneBitPositions b k = [] := List.reverse_eq_nil_iff.mp hemp
    have hsum := mod_two_pow_eq_sum_filter k b
    rw [Nat.mod_eq_of_lt hk] at hsum
    have hfilt : (Finset.range b).filter (fun i => k.testBit i) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      intro ⟨hi, hb⟩
      have hmem : i ∈ oneBitPositions b k := by
        simp [oneBitPositions, hi, hb]
      rw [h0] at hmem; simp at hmem
    rw [hfilt, Finset.sum_empty] at hsum
    omega
  have hmain : ∀ (l : List ℕ) (prev? : Option (Fin b)) (hl_ne : l ≠ [])
      (hl_pw : l.Pairwise (· > ·))
      (hl_lt : ∀ i ∈ l, i < b)
      (hl_tb : ∀ i ∈ l, k.testBit i = true)
      (hl_all : ∀ j, j ≤ l.head hl_ne → (k.testBit j = true ↔ j ∈ l))
      (hprev : match prev? with
        | none => ∀ j, l.head hl_ne < j → k.testBit j = false
        | some c => l.head hl_ne < c.val ∧ k.testBit c.val = true ∧
            ∀ j, l.head hl_ne < j → j < c.val → k.testBit j = false),
      Circuit.eval (svLadder b k prev? l) (ket (prefixBits b k (l.head hl_ne))) =
        ∑ i ∈ l.toFinset,
          ((Real.sqrt ((2 ^ i : ℝ) / ((k % 2 ^ (l.head hl_ne + 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
            ket (prefixBits b k i) := by
    intro l
    induction l with
    | nil => intro _ hl_ne; exact absurd rfl hl_ne
    | cons i rest ih =>
      intro prev? _ hl_pw hl_lt hl_tb hl_all hprev
      have hi_lt : i < b := hl_lt i (List.mem_cons_self ..)
      have hi_tb : k.testBit i = true := hl_tb i (List.mem_cons_self ..)
      dsimp only [List.head_cons] at hl_all hprev ⊢
      cases rest with
      | nil =>
        simp only [svLadder, Circuit.eval_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.sum_singleton]
        have hM_eq : k % 2 ^ (i + 1) = 2 ^ i := by
          rw [mod_two_pow_eq_sum_filter k (i + 1)]
          have hsing : (Finset.range (i + 1)).filter (fun j => k.testBit j) = {i} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨hj, htb⟩
              have := (hl_all j (by omega)).mp htb
              simpa using this
            · rintro rfl; exact ⟨Nat.lt_succ_self j, hi_tb⟩
          rw [hsing, Finset.sum_singleton]
        rw [hM_eq]
        push_cast
        rw [div_self (by positivity : (2 ^ i : ℝ) ≠ 0), Real.sqrt_one,
          Complex.ofReal_one, one_smul]
      | cons j rest' =>
        rw [List.pairwise_cons] at hl_pw
        have hj_lt_i : j < i := hl_pw.1 j (List.mem_cons_self ..)
        have hpw_j := List.pairwise_cons.mp hl_pw.2
        have hM_decomp : k % 2 ^ (i + 1) = 2 ^ i + k % 2 ^ i := by
          rw [mod_two_pow_eq_sum_filter k (i + 1), mod_two_pow_eq_sum_filter k i,
            Finset.range_add_one, Finset.filter_insert, ite_eq_left hi_tb,
            Finset.sum_insert (by simp)]
        have hr_eq : k % 2 ^ i = k % 2 ^ (j + 1) := by
          rw [mod_two_pow_eq_sum_filter k i, mod_two_pow_eq_sum_filter k (j + 1)]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext u
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hu, htb⟩
            have hmem := (hl_all u (by omega)).mp htb
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · rcases List.mem_cons.mp hmem' with rfl | hmem''
              · exact ⟨Nat.lt_succ_self _, htb⟩
              · have := hpw_j.1 u hmem''
                exact ⟨by omega, htb⟩
          · rintro ⟨hu, htb⟩; exact ⟨by omega, htb⟩
        have hRpos : 0 < 2 ^ i + k % 2 ^ i := by positivity
        let iFin : Fin b := ⟨i, hi_lt⟩
        have hpref_i_false : prefixBits b k i iFin = false := by
          simp [prefixBits, iFin]
        have hupd_false : Function.update (prefixBits b k i) iFin false = prefixBits b k i :=
          Function.update_eq_self_iff.mpr hpref_i_false.symm
        have hupd_true : Function.update (prefixBits b k i) iFin true = prefixBits b k j := by
          funext u
          by_cases hu : u = iFin
          · subst hu
            simp [prefixBits, iFin, hj_lt_i, hi_tb]
          · rw [Function.update_of_ne hu]
            simp only [prefixBits]
            have hne_ui : u.val ≠ i := fun h => hu (Fin.ext h)
            by_cases hgt : i < u.val
            · rw [ite_eq_left hgt, ite_eq_left (by omega : j < u.val)]
            · rw [ite_eq_right hgt]
              by_cases hgtj : j < u.val
              · rw [ite_eq_left hgtj]
                by_contra htb
                have htb' : k.testBit u.val = true := by cases h : k.testBit u.val <;> simp_all
                have hmem := (hl_all u.val (by omega)).mp htb'
                rcases List.mem_cons.mp hmem with h1 | h2
                · exact hne_ui h1
                · rcases List.mem_cons.mp h2 with h3 | h4
                  · omega
                  · have := hpw_j.1 u.val h4; omega
              · rw [ite_eq_right hgtj]
        have hab_i :
            Real.sqrt ((2 ^ i : ℝ) / ((2 ^ i + k % 2 ^ i : ℕ) : ℝ)) ^ 2 +
              Real.sqrt (((k % 2 ^ i : ℕ) : ℝ) / ((2 ^ i + k % 2 ^ i : ℕ) : ℝ)) ^ 2 = 1 := by
          have hRp : (0 : ℝ) < ((2 ^ i + k % 2 ^ i : ℕ) : ℝ) := Nat.cast_pos.mpr hRpos
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div]
          have : (2 ^ i : ℝ) + ((k % 2 ^ i : ℕ) : ℝ) = ((2 ^ i + k % 2 ^ i : ℕ) : ℝ) := by
            push_cast; rfl
          rw [this, div_self hRp.ne']
        have hfirst_gate :
            (match prev? with
              | none => place1 iFin (ryGate
                  (Real.sqrt ((2 ^ i : ℝ) / ((2 ^ i + k % 2 ^ i : ℕ) : ℝ)))
                  (Real.sqrt (((k % 2 ^ i : ℕ) : ℝ) / ((2 ^ i + k % 2 ^ i : ℕ) : ℝ))) hab_i)
              | some c =>
                if hne : c ≠ iFin then
                  placeCtrl c iFin hne true
                    (ryGate (Real.sqrt ((2 ^ i : ℝ) / ((2 ^ i + k % 2 ^ i : ℕ) : ℝ)))
                      (Real.sqrt (((k % 2 ^ i : ℕ) : ℝ) / ((2 ^ i + k % 2 ^ i : ℕ) : ℝ))) hab_i)
                else place1 iFin (ryGate
                  (Real.sqrt ((2 ^ i : ℝ) / ((2 ^ i + k % 2 ^ i : ℕ) : ℝ)))
                  (Real.sqrt (((k % 2 ^ i : ℕ) : ℝ) / ((2 ^ i + k % 2 ^ i : ℕ) : ℝ))) hab_i)).eval
                (ket (prefixBits b k i)) =
            ((Real.sqrt ((2 ^ i : ℝ) / ((k % 2 ^ (i + 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
              ket (prefixBits b k i) +
            ((Real.sqrt (((k % 2 ^ i : ℕ) : ℝ) / ((k % 2 ^ (i + 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
              ket (prefixBits b k j) := by
          cases prev? with
          | none =>
            dsimp only
            rw [eval_place1_ry_ket_false iFin _ _ _ _ hpref_i_false, hupd_false, hupd_true,
              ← hM_decomp]
          | some c =>
            have hne_ci : c ≠ iFin := fun h => by
              have hval := congrArg Fin.val h; dsimp [iFin] at hval; have := hprev.1; omega
            dsimp only
            rw [dite_eq_left hne_ci]
            have hpc : prefixBits b k i c = true := by
              simp [prefixBits, hprev.1, hprev.2.1]
            rw [eval_placeCtrl_ry_ket_on c iFin hne_ci true _ _ _ _ hpc hpref_i_false,
              hupd_false, hupd_true, ← hM_decomp]
        have hrest_off :
            Circuit.eval (svLadder b k (some iFin) (j :: rest')) (ket (prefixBits b k i)) =
              ket (prefixBits b k i) := by
          have hoff : ∀ (m : List ℕ) (p : Fin b) (x : Fin b → Bool),
              m.Pairwise (· > ·) →
              (∀ u ∈ m, u < p.val) → x p = false →
              (∀ u ∈ m, ∀ hu : u < b, x ⟨u, hu⟩ = false) →
              Circuit.eval (svLadder b k (some p) m) (ket x) = ket x := by
            intro m
            induction m with
            | nil => intro _ _ _ _ _ _; simp [svLadder]
            | cons a tl ihm =>
              intro p x hpw hm hxp hxm
              cases tl with
              | nil => simp [svLadder]
              | cons a2 tl' =>
                rw [List.pairwise_cons] at hpw
                simp only [svLadder]
                have ha_lt_p : a < p.val := hm a (List.mem_cons_self ..)
                have ha_lt_b : a < b := lt_trans ha_lt_p p.isLt
                have hR' : 0 < 2 ^ a + k % 2 ^ a := by positivity
                have hne_pa : p ≠ ⟨a, ha_lt_b⟩ := fun h => by
                  have hv : p.val = a := congrArg Fin.val h; omega
                rw [dite_eq_left ha_lt_b, dite_eq_left hR', Circuit.eval_cons, dite_eq_left hne_pa,
                  eval_placeCtrl_ry_ket_off p ⟨a, ha_lt_b⟩ hne_pa true _ _ _ x (by simp [hxp])]
                exact ihm ⟨a, ha_lt_b⟩ x hpw.2 hpw.1 (hxm a (List.mem_cons_self ..) ha_lt_b)
                  (fun u hu => hxm u (List.mem_cons_of_mem _ hu))
          refine hoff (j :: rest') iFin (prefixBits b k i) hl_pw.2 hl_pw.1 hpref_i_false ?_
          intro u hu _
          have hui : u < i := hl_pw.1 u hu
          simp [prefixBits, show ¬ (i < u) by omega]
        have hstep_eval :
            Circuit.eval (svLadder b k prev? (i :: j :: rest')) (ket (prefixBits b k i)) =
              ((Real.sqrt ((2 ^ i : ℝ) / ((k % 2 ^ (i + 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
                ket (prefixBits b k i) +
              ((Real.sqrt (((k % 2 ^ i : ℕ) : ℝ) / ((k % 2 ^ (i + 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
                Circuit.eval (svLadder b k (some iFin) (j :: rest')) (ket (prefixBits b k j)) := by
          simp only [svLadder, dite_eq_left hi_lt, dite_eq_left hRpos, Circuit.eval_cons]
          rw [hfirst_gate, map_add, map_smul, map_smul, hrest_off]
        have hih := ih (some iFin) (List.cons_ne_nil j rest') hl_pw.2
          (fun u hu => hl_lt u (List.mem_cons_of_mem _ hu))
          (fun u hu => hl_tb u (List.mem_cons_of_mem _ hu))
          (fun u hu => by
            dsimp only [List.head_cons] at hu
            rw [hl_all u (by omega)]
            simp only [List.mem_cons]
            exact ⟨fun h => h.resolve_left (by omega), fun h => Or.inr h⟩)
          ⟨hj_lt_i, hi_tb, fun u hu1 hu2 => by
            dsimp only [List.head_cons, iFin] at hu1 hu2
            by_contra htb
            have htb' : k.testBit u = true := by cases h : k.testBit u <;> simp_all
            have hmem := (hl_all u (by omega)).mp htb'
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · rcases List.mem_cons.mp hmem' with rfl | hmem''
              · omega
              · have := hpw_j.1 u hmem''; omega⟩
        have hM'_pos : 0 < k % 2 ^ (j + 1) := by
          have hj_tb : k.testBit j = true :=
            hl_tb j (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          rw [mod_two_pow_eq_sum_filter k (j + 1)]
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hj_tb⟩,
              by positivity⟩
        have hr_pos : (0 : ℝ) < ((k % 2 ^ i : ℕ) : ℝ) := by
          rw [hr_eq]; exact Nat.cast_pos.mpr hM'_pos
        rw [hstep_eval]
        dsimp only [List.head_cons] at hih
        rw [hih, ← hr_eq, Finset.smul_sum]
        have hscale : ∀ u ∈ (j :: rest').toFinset,
            ((Real.sqrt (((k % 2 ^ i : ℕ) : ℝ) / ((k % 2 ^ (i + 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
              (((Real.sqrt ((2 ^ u : ℝ) / ((k % 2 ^ i : ℕ) : ℝ)) : ℝ) : ℂ) •
                ket (prefixBits b k u)) =
            ((Real.sqrt ((2 ^ u : ℝ) / ((k % 2 ^ (i + 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
              ket (prefixBits b k u) := by
          intro u _
          rw [smul_smul, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
          congr 2
          have hne_r : ((k % 2 ^ i : ℕ) : ℝ) ≠ 0 := hr_pos.ne'
          field_simp [hne_r]
        rw [Finset.sum_congr rfl hscale]
        have hi_not_mem : i ∉ (j :: rest').toFinset := by
          simp only [List.mem_toFinset]
          intro hmem
          have := hl_pw.1 i hmem
          omega
        conv_rhs => rw [List.toFinset_cons, Finset.sum_insert hi_not_mem]
  have hhd_mem : desc.head hne ∈ desc := List.head_mem hne
  have hhd_lt : desc.head hne < b := oneBitPositions_lt (List.mem_reverse.mp hhd_mem)
  have hno_above : ∀ u, desc.head hne < u → k.testBit u = false := by
    intro u hu
    by_cases hub : u < b
    · by_contra htb
      have htb' : k.testBit u = true := by cases h : k.testBit u <;> simp_all
      have hmem : u ∈ desc :=
        List.mem_reverse.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hub, htb'⟩)
      have hhd_ge : ∀ x ∈ desc, x ≤ desc.head hne := by
        clear hmem hu htb htb' hub hhd_lt hhd_mem
        generalize desc = l at hne hpw_gt
        cases l with
        | nil => exact absurd rfl hne
        | cons a tl =>
          intro x hx
          simp only [List.head_cons]
          rcases List.mem_cons.mp hx with rfl | htl
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hpw_gt).1 x htl).le
      have := hhd_ge u hmem
      omega
    · exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega)))
  have hpref0 : prefixBits b k (desc.head hne) = fun _ => false := by
    funext u
    simp only [prefixBits]
    split_ifs with hgt
    · exact hno_above u.val hgt
    · rfl
  have hM_eq_k : k % 2 ^ (desc.head hne + 1) = k := by
    have h1 := mod_two_pow_eq_sum_filter k (desc.head hne + 1)
    have h2 := mod_two_pow_eq_sum_filter k b
    rw [Nat.mod_eq_of_lt hk] at h2
    rw [h1]
    conv_rhs => rw [h2]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hu, htb⟩; exact ⟨by omega, htb⟩
    · rintro ⟨hu, htb⟩
      refine ⟨?_, htb⟩
      by_contra hge
      have := hno_above u (by omega)
      simp [htb] at this
  have hres := hmain desc none hne hpw_gt
    (fun i hi => oneBitPositions_lt (List.mem_reverse.mp hi))
    (fun i hi => oneBitPositions_testBit (List.mem_reverse.mp hi))
    (fun u hu => by
      constructor
      · intro htb
        exact List.mem_reverse.mpr
          (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), htb⟩)
      · intro hm; exact oneBitPositions_testBit (List.mem_reverse.mp hm))
    hno_above
  rw [hpref0, hM_eq_k, List.toFinset_reverse] at hres
  exact hres

private theorem eval_svHadamardTail_of_lt {b k u prev : ℕ} (l : List ℕ)
    (hgt : ∀ x ∈ l, u < x) (hlt : ∀ x ∈ l, x < b) (htb : ∀ x ∈ l, k.testBit x = true)
    (y : Fin b → Bool) (hy : ∀ j : Fin b, u < j.val → y j = k.testBit j.val) :
    Circuit.eval (svHadamard.svHadamardTail b prev l) (ket y) = ket y := by
  induction l generalizing prev with
  | nil => simp [svHadamard.svHadamardTail]
  | cons i rest ih =>
    have hi_lt : i < b := hlt i (List.mem_cons_self ..)
    have hi_gt : u < i := hgt i (List.mem_cons_self ..)
    have hi_tb : k.testBit i = true := htb i (List.mem_cons_self ..)
    simp only [svHadamard.svHadamardTail, Circuit.eval_append, dite_eq_left hi_lt]
    split_ifs with hle
    · rw [eval_ctrl0HRange_off ⟨i, hi_lt⟩ le_rfl y (by rw [hy ⟨i, hi_lt⟩ hi_gt, hi_tb])]
      exact ih (fun x hx => hgt x (List.mem_cons_of_mem _ hx))
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
        (fun x hx => htb x (List.mem_cons_of_mem _ hx))
    · rw [Circuit.eval_nil]
      exact ih (fun x hx => hgt x (List.mem_cons_of_mem _ hx))
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
        (fun x hx => htb x (List.mem_cons_of_mem _ hx))

private theorem eval_svHadamardTail_block {b k u prev : ℕ} (l : List ℕ)
    (hprev_le : prev ≤ u) (hu_lt : u < b)
    (hl_pw : l.Pairwise (· < ·))
    (hl_prev : ∀ x ∈ l, prev < x) (hl_lt : ∀ x ∈ l, x < b)
    (hl_tb : ∀ x ∈ l, k.testBit x = true)
    (hu_mem : prev = u ∨ u ∈ l) :
    Circuit.eval (svHadamard.svHadamardTail b prev l)
      (∑ y ∈ Finset.univ.filter (fun y : Fin b → Bool =>
          ∀ j : Fin b, prev ≤ j.val → y j = prefixBits b k u j), ket y) =
      (((Real.sqrt 2) ^ (u - prev) : ℝ) : ℂ)⁻¹ •
        ∑ y ∈ Finset.univ.filter (fun y : Fin b → Bool =>
          ∀ j : Fin b, u ≤ j.val → y j = prefixBits b k u j), ket y := by
  induction l generalizing prev with
  | nil =>
    have hEq : prev = u := by simpa using hu_mem
    subst hEq
    simp [svHadamard.svHadamardTail]
  | cons i rest ih =>
    rw [List.pairwise_cons] at hl_pw
    have hi_lt : i < b := hl_lt i (List.mem_cons_self ..)
    have hprev_i : prev < i := hl_prev i (List.mem_cons_self ..)
    by_cases hiu : u < i
    · have hEq : prev = u := by
        rcases hu_mem with h | h
        · exact h
        · rcases List.mem_cons.mp h with rfl | hrest
          · omega
          · have := hl_pw.1 u hrest; omega
      subst hEq
      simp only [Nat.sub_self, pow_zero, Complex.ofReal_one, inv_one, one_smul, map_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      refine eval_svHadamardTail_of_lt (u := prev) (i :: rest) ?_ hl_lt hl_tb y ?_
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hiu
        · exact lt_trans hiu (hl_pw.1 x hr)
      · intro j hj
        rw [(Finset.mem_filter.mp hy).2 j hj.le]
        simp [prefixBits, hj]
    · have hi_le_u : i ≤ u := by omega
      have hu_mem' : i = u ∨ u ∈ rest := by
        rcases hu_mem with h | h
        · omega
        · rcases List.mem_cons.mp h with rfl | hr
          · exact Or.inl rfl
          · exact Or.inr hr
      simp only [svHadamard.svHadamardTail, Circuit.eval_append, dite_eq_left hi_lt,
        ite_eq_left hprev_i.le]
      let Aprev := Finset.univ.filter (fun y : Fin b → Bool =>
        ∀ j : Fin b, prev ≤ j.val → y j = prefixBits b k u j)
      let Ai := Finset.univ.filter (fun y : Fin b → Bool =>
        ∀ j : Fin b, i ≤ j.val → y j = prefixBits b k u j)
      let B (y : Fin b → Bool) := Finset.univ.filter (fun z : Fin b → Bool =>
        ∀ j : Fin b, j.val < prev ∨ i ≤ j.val → z j = y j)
      have hstep : ∀ y ∈ Aprev,
          Circuit.eval (ctrl0HRange b prev i ⟨i, hi_lt⟩ le_rfl) (ket y) =
            (((Real.sqrt 2) ^ (i - prev) : ℝ) : ℂ)⁻¹ • ∑ z ∈ B y, ket z := by
        intro y hy
        have hyA := (Finset.mem_filter.mp hy).2
        have hyi : y ⟨i, hi_lt⟩ = false := by
          rw [hyA ⟨i, hi_lt⟩ hprev_i.le]; simp [prefixBits, show ¬ (u < i) by omega]
        refine eval_ctrl0HRange_on ⟨i, hi_lt⟩ le_rfl hprev_i.le y hyi ?_
        intro j hj1 hj2
        have hju : j.val < u := lt_of_lt_of_le hj2 hi_le_u
        rw [hyA j hj1]; simp [prefixBits, show ¬ (u < j.val) by omega]
      have hbi : Aprev.biUnion B = Ai := by
        ext z
        simp only [Finset.mem_biUnion, Aprev, Ai, B, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, hy, hz⟩ j hj
          rw [hz j (Or.inr hj), hy j (le_trans hprev_i.le hj)]
        · intro hz
          refine ⟨fun j => if j.val < prev then z j else prefixBits b k u j, ?_, ?_⟩
          · intro j hj; simp [show ¬ (j.val < prev) by omega]
          · intro j hj
            rcases hj with h1 | h2
            · simp [h1]
            · simp [show ¬ (j.val < prev) by omega, hz j h2]
      have hdisj : Set.PairwiseDisjoint (Aprev : Set (Fin b → Bool)) B := by
        intro y₁ hy₁ y₂ hy₂ hne
        change Disjoint (B y₁) (B y₂)
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        apply hne; funext j
        by_cases hj : j.val < prev
        · exact ((Finset.mem_filter.mp hz₁).2 j (Or.inl hj)).symm.trans
            ((Finset.mem_filter.mp hz₂).2 j (Or.inl hj))
        · exact ((Finset.mem_filter.mp hy₁).2 j (by omega)).trans
            ((Finset.mem_filter.mp hy₂).2 j (by omega)).symm
      have hmid :
          Circuit.eval (ctrl0HRange b prev i ⟨i, hi_lt⟩ le_rfl) (∑ y ∈ Aprev, ket y) =
            (((Real.sqrt 2) ^ (i - prev) : ℝ) : ℂ)⁻¹ • ∑ z ∈ Ai, ket z := by
        rw [map_sum, Finset.sum_congr rfl hstep, ← Finset.smul_sum, ← Finset.sum_biUnion hdisj,
          hbi]
      rw [hmid, map_smul,
        ih hi_le_u hl_pw.2 hl_pw.1 (fun x hx => hl_lt x (List.mem_cons_of_mem _ hx))
          (fun x hx => hl_tb x (List.mem_cons_of_mem _ hx)) hu_mem',
        smul_smul, ← mul_inv, ← Complex.ofReal_mul, ← pow_add,
        show (i - prev) + (u - i) = u - prev by omega]

private theorem svHadamard_eval_prefix {b k u : ℕ} (hu : u ∈ oneBitPositions b k) :
    Circuit.eval (svHadamard b (oneBitPositions b k)) (ket (prefixBits b k u)) =
      (((Real.sqrt 2) ^ u : ℝ) : ℂ)⁻¹ •
        ∑ y ∈ Finset.univ.filter (fun y : Fin b → Bool =>
          ∀ j : Fin b, u ≤ j.val → y j = prefixBits b k u j), ket y := by
  have hpw := oneBitPositions_pairwise_lt b k
  have hlt : ∀ x ∈ oneBitPositions b k, x < b := fun x hx => oneBitPositions_lt hx
  have htb : ∀ x ∈ oneBitPositions b k, k.testBit x = true :=
    fun x hx => oneBitPositions_testBit hx
  cases h : oneBitPositions b k with
  | nil => rw [h] at hu; simp at hu
  | cons i₀ rest =>
    rw [h] at hu hpw hlt htb
    rw [List.pairwise_cons] at hpw
    have hi₀_lt : i₀ < b := hlt i₀ (List.mem_cons_self ..)
    have hu_lt : u < b := hlt u hu
    have hi₀_le_u : i₀ ≤ u := by
      rcases List.mem_cons.mp hu with rfl | hr
      · exact le_rfl
      · exact (hpw.1 u hr).le
    simp only [svHadamard, Circuit.eval_append, dite_eq_left hi₀_lt.le]
    rw [eval_uncondHRange hi₀_lt.le (Nat.zero_le i₀) (prefixBits b k u) (fun j _ hj => by
      simp [prefixBits, show ¬ (u < j.val) by omega]), Nat.sub_zero, map_smul]
    have hfilt_eq :
        Finset.univ.filter (fun y : Fin b → Bool =>
          ∀ j : Fin b, j.val < 0 ∨ i₀ ≤ j.val → y j = prefixBits b k u j) =
        Finset.univ.filter (fun y : Fin b → Bool =>
          ∀ j : Fin b, i₀ ≤ j.val → y j = prefixBits b k u j) := by
      ext y; simp
    rw [hfilt_eq, eval_svHadamardTail_block rest hi₀_le_u hu_lt hpw.2 hpw.1
      (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      (fun x hx => htb x (List.mem_cons_of_mem _ hx))
      (by rcases List.mem_cons.mp hu with rfl | hr <;> [exact Or.inl rfl; exact Or.inr hr]),
      smul_smul, ← mul_inv, ← Complex.ofReal_mul, ← pow_add,
      show i₀ + (u - i₀) = u by omega]

private theorem sum_range_pow_two_lt (u : ℕ) : ∑ j ∈ Finset.range u, 2 ^ j < 2 ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem decodeNat_lt_iff_exists_prefix {b k : ℕ} (hk : k < 2 ^ b) (y : Fin b → Bool) :
    decodeNat y < k ↔
      ∃ u ∈ (oneBitPositions b k).toFinset,
        ∀ j : Fin b, u ≤ j.val → y j = prefixBits b k u j := by
  have hsum_split : ∀ (m : ℕ) (hm : m < 2 ^ b) (u : ℕ),
      m = (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => u < j.val),
            if m.testBit j.val then 2 ^ j.val else 0) +
          (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val ≤ u),
            if m.testBit j.val then 2 ^ j.val else 0) := by
    intro m hm u
    have h1 := decodeNat_encodeNat hm
    conv_lhs => rw [← h1, decodeNat_eq_sum]
    simp only [encodeNat_apply]
    have := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin b))
      (fun j : Fin b => u < j.val)
      (fun j : Fin b => if m.testBit j.val then 2 ^ j.val else 0)).symm
    simpa [not_lt] using this
  have hlow_lt : ∀ (m u : ℕ),
      (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val < u),
        if m.testBit j.val then 2 ^ j.val else 0) < 2 ^ u := by
    intro m u
    calc
      (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val < u),
          if m.testBit j.val then 2 ^ j.val else 0)
        ≤ ∑ j ∈ Finset.range u, 2 ^ j := by
          have hle :
              (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val < u),
                if m.testBit j.val then 2 ^ j.val else 0) ≤
              ∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val < u),
                2 ^ j.val :=
            Finset.sum_le_sum fun j _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
          refine hle.trans ?_
          rw [← Finset.sum_image (f := fun i => 2 ^ i) (g := Fin.val)
            (fun a _ c _ h => Fin.ext h)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      _ < 2 ^ u := sum_range_pow_two_lt u
  constructor
  · intro hlt
    let S := (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => y j ≠ k.testBit j.val)
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have heq : y = encodeNat b k := funext fun j => by
        by_contra hne
        rw [encodeNat_apply] at hne
        have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hemp] at this; simp at this
      rw [heq, decodeNat_encodeNat hk] at hlt; omega
    let uFin := S.max' hSne
    have hu_mem : uFin ∈ S := Finset.max'_mem S hSne
    have hu_ne : y uFin ≠ k.testBit uFin.val := (Finset.mem_filter.mp hu_mem).2
    have hagree : ∀ j : Fin b, uFin.val < j.val → y j = k.testBit j.val := by
      intro j hj
      by_contra hne
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hle : j ≤ uFin := Finset.le_max' S j hjS
      have : j.val ≤ uFin.val := hle
      omega
    have htb_k : k.testBit uFin.val = true := by
      by_contra hk0
      have hkf : k.testBit uFin.val = false := by cases h : k.testBit uFin.val <;> simp_all
      have hyt : y uFin = true := by cases h : y uFin <;> simp_all
      have hdec_eq := hsum_split (decodeNat y) (decodeNat_lt y) uFin.val
      have hk_eq := hsum_split k hk uFin.val
      have hhi :
          (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => uFin.val < j.val),
            if (decodeNat y).testBit j.val then 2 ^ j.val else 0) =
          (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => uFin.val < j.val),
            if k.testBit j.val then 2 ^ j.val else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [testBit_decodeNat, dite_eq_left j.isLt, hagree j (Finset.mem_filter.mp hj).2]
      have hge_y : 2 ^ uFin.val ≤
          ∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val ≤ uFin.val),
            if (decodeNat y).testBit j.val then 2 ^ j.val else 0 := by
        have hmem : uFin ∈
            (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val ≤ uFin.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        have h1 := Finset.single_le_sum (f := fun j : Fin b =>
          if (decodeNat y).testBit j.val then 2 ^ j.val else 0) (fun _ _ => Nat.zero_le _) hmem
        simpa [testBit_decodeNat, hyt] using h1
      have hlt_k :
          (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val ≤ uFin.val),
            if k.testBit j.val then 2 ^ j.val else 0) < 2 ^ uFin.val := by
        have heq_f :
            (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val ≤ uFin.val),
              if k.testBit j.val then 2 ^ j.val else 0) =
            ∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val < uFin.val),
              if k.testBit j.val then 2 ^ j.val else 0 := by
          refine (Finset.sum_subset (fun j hj => ?_) (fun j hj hnot => ?_)).symm
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.le_of_lt (Finset.mem_filter.mp hj).2⟩
          · have h1 := (Finset.mem_filter.mp hj).2
            have h2 : ¬ j.val < uFin.val := fun hlt =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            have hjeq : j = uFin := Fin.ext (by omega)
            subst hjeq; simp [hkf]
        rw [heq_f]; exact hlow_lt k uFin.val
      omega
    have hy_f : y uFin = false := by cases h : y uFin <;> simp_all
    refine ⟨uFin.val, List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_range.mpr uFin.isLt, htb_k⟩), fun j hj => ?_⟩
    simp only [prefixBits]
    by_cases hgt : uFin.val < j.val
    · rw [ite_eq_left hgt]; exact hagree j hgt
    · rw [ite_eq_right hgt]; have hjeq : j = uFin := Fin.ext (by omega); subst hjeq; exact hy_f
  · rintro ⟨u, hu, hpref⟩
    have hu' := List.mem_toFinset.mp hu
    have hu_lt : u < b := oneBitPositions_lt hu'
    have hu_tb : k.testBit u = true := oneBitPositions_testBit hu'
    have hdec_eq := hsum_split (decodeNat y) (decodeNat_lt y) u
    have hk_eq := hsum_split k hk u
    have hhi :
        (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => u < j.val),
          if (decodeNat y).testBit j.val then 2 ^ j.val else 0) =
        (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => u < j.val),
          if k.testBit j.val then 2 ^ j.val else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hgt := (Finset.mem_filter.mp hj).2
      rw [testBit_decodeNat, dite_eq_left j.isLt, hpref j hgt.le]
      simp [prefixBits, hgt]
    have hlt_y :
        (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val ≤ u),
          if (decodeNat y).testBit j.val then 2 ^ j.val else 0) < 2 ^ u := by
      have heq_f :
          (∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val ≤ u),
            if (decodeNat y).testBit j.val then 2 ^ j.val else 0) =
          ∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val < u),
            if (decodeNat y).testBit j.val then 2 ^ j.val else 0 := by
        refine (Finset.sum_subset (fun j hj => ?_) (fun j hj hnot => ?_)).symm
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt (Finset.mem_filter.mp hj).2⟩
        · have h1 : j.val ≤ u := (Finset.mem_filter.mp hj).2
          have h2 : ¬ j.val < u := fun hlt =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          have hjeq : j = ⟨u, hu_lt⟩ := Fin.ext (show j.val = u by omega)
          subst hjeq
          have hyu : y ⟨u, hu_lt⟩ = false := by
            simpa [prefixBits] using hpref ⟨u, hu_lt⟩ le_rfl
          simp [testBit_decodeNat, hyu]
      rw [heq_f]; exact hlow_lt (decodeNat y) u
    have hge_k : 2 ^ u ≤
        ∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val ≤ u),
          if k.testBit j.val then 2 ^ j.val else 0 := by
      have hmem : (⟨u, hu_lt⟩ : Fin b) ∈
          (Finset.univ : Finset (Fin b)).filter (fun j : Fin b => j.val ≤ u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      have h1 := Finset.single_le_sum (f := fun j : Fin b =>
        if k.testBit j.val then 2 ^ j.val else 0) (fun _ _ => Nat.zero_le _) hmem
      simpa [hu_tb] using h1
    omega

/-- **Exactness of the Shukla–Vedula uniform-superposition circuit**: for every `1 ≤ k ≤ 2^b`,
`uniformNatCircuit b k` maps `|0^b⟩` to `k^{-1/2} ∑_{m=0}^{k-1} |encodeNat b m⟩`. -/
theorem uniformNatCircuit_run {b k : ℕ} (hk0 : 0 < k) (hk : k ≤ 2 ^ b) :
    Circuit.eval (uniformNatCircuit b k) (ket (fun _ => false)) =
      ((Real.sqrt (k : ℝ) : ℝ) : ℂ)⁻¹ •
        ∑ m ∈ Finset.range k, ket (encodeNat b m) := by
  have hsqrt_pow : ∀ u : ℕ, (Real.sqrt 2) ^ u = Real.sqrt (2 ^ u : ℝ) := by
    intro u
    induction u with
    | zero => simp
    | succ u ih =>
      rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (by positivity)]
  have hbij :
      (∑ y ∈ Finset.univ.filter (fun y : Fin b → Bool => decodeNat y < k), ket y) =
        ∑ m ∈ Finset.range k, ket (encodeNat b m) := by
    refine Finset.sum_nbij' (fun y => decodeNat y) (fun m => encodeNat b m) ?_ ?_ ?_ ?_ ?_
    · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
    · intro m hm
      have hm_lt : m < k := Finset.mem_range.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [decodeNat_encodeNat (lt_of_lt_of_le hm_lt hk)]; exact hm_lt⟩
    · intro y _; exact encodeNat_decodeNat y
    · intro m hm; exact decodeNat_encodeNat (lt_of_lt_of_le (Finset.mem_range.mp hm) hk)
    · intro y _; rw [encodeNat_decodeNat]
  unfold uniformNatCircuit
  split_ifs with hEq
  · subst hEq
    rw [eval_uncondHRange le_rfl (Nat.zero_le b) _ (fun _ _ _ => rfl), Nat.sub_zero, hsqrt_pow]
    have hfilt :
        Finset.univ.filter (fun y : Fin b → Bool =>
          ∀ j : Fin b, j.val < 0 ∨ b ≤ j.val → y j = false) =
        Finset.univ.filter (fun y : Fin b → Bool => decodeNat y < 2 ^ b) := by
      ext y; simp [decodeNat_lt, Nat.not_le_of_lt]
    rw [hfilt, hbij]
    push_cast; rfl
  · have hk_lt : k < 2 ^ b := lt_of_le_of_ne hk hEq
    rw [Circuit.eval_append, svLadder_eval hk0 hk_lt, map_sum]
    have hterm : ∀ u ∈ (oneBitPositions b k).toFinset,
        Circuit.eval (svHadamard b (oneBitPositions b k))
          (((Real.sqrt ((2 ^ u : ℝ) / (k : ℝ)) : ℝ) : ℂ) • ket (prefixBits b k u)) =
        ((Real.sqrt (k : ℝ) : ℝ) : ℂ)⁻¹ •
          ∑ y ∈ Finset.univ.filter (fun y : Fin b → Bool =>
            ∀ j : Fin b, u ≤ j.val → y j = prefixBits b k u j), ket y := by
      intro u hu
      rw [map_smul, svHadamard_eval_prefix (List.mem_toFinset.mp hu), smul_smul]
      congr 1
      rw [hsqrt_pow, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1
      rw [Real.sqrt_div (by positivity)]
      have h2u : Real.sqrt (2 ^ u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [h2u]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← hbij]
    congr 1
    let B (u : ℕ) := Finset.univ.filter (fun y : Fin b → Bool =>
      ∀ j : Fin b, u ≤ j.val → y j = prefixBits b k u j)
    have hdisj : Set.PairwiseDisjoint ((oneBitPositions b k).toFinset : Set ℕ) B := by
      intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint (B u₁) (B u₂)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      have hu₁_lt := oneBitPositions_lt (List.mem_toFinset.mp hu₁)
      have hu₂_lt := oneBitPositions_lt (List.mem_toFinset.mp hu₂)
      have hu₁_tb := oneBitPositions_testBit (List.mem_toFinset.mp hu₁)
      have hu₂_tb := oneBitPositions_testBit (List.mem_toFinset.mp hu₂)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := (Finset.mem_filter.mp hy₁).2 ⟨u₂, hu₂_lt⟩ hlt.le
        have h2 := (Finset.mem_filter.mp hy₂).2 ⟨u₂, hu₂_lt⟩ le_rfl
        simp only [prefixBits, hlt, hu₂_tb, ↓reduceIte] at h1
        simp only [prefixBits, lt_irrefl, ↓reduceIte] at h2
        exact Bool.false_ne_true (h2.symm.trans h1)
      · have h1 := (Finset.mem_filter.mp hy₁).2 ⟨u₁, hu₁_lt⟩ le_rfl
        have h2 := (Finset.mem_filter.mp hy₂).2 ⟨u₁, hu₁_lt⟩ hgt.le
        simp only [prefixBits, lt_irrefl, ↓reduceIte] at h1
        simp only [prefixBits, hgt, hu₁_tb, ↓reduceIte] at h2
        exact Bool.false_ne_true (h1.symm.trans h2)
    have hbi : (oneBitPositions b k).toFinset.biUnion B =
        Finset.univ.filter (fun y : Fin b → Bool => decodeNat y < k) := by
      ext y
      simp only [Finset.mem_biUnion, B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (decodeNat_lt_iff_exists_prefix hk_lt y).symm
    rw [← Finset.sum_biUnion hdisj, hbi]

/-! ### Part 4: Parallel Lehmer-code uniform superposition circuit -/

private def blockEmbTuple (n i : ℕ) (hi : i < n) : Fin (elemBits n) ↪ Fin (permBits n) :=
  blockEmb (i * elemBits n) (by
    have h1 : (i + 1) * elemBits n ≤ n * elemBits n := Nat.mul_le_mul_right _ hi
    rw [permBits_eq]; linarith)

/-- Parallel Shukla–Vedula circuit on `permBits n` qubits preparing the uniform superposition over
all `n!` Lehmer codes `c ∈ lehmerCodes n` with at most `2 * permBits n` gates of arity `≤ 2`. -/
noncomputable def uniformLehmerCircuit (n : ℕ) : Circuit (permBits n) :=
  (List.finRange n).flatMap fun i =>
    Circuit.mapWires (blockEmbTuple n i.val i.isLt) (uniformNatCircuit (elemBits n) (n - i.val))

theorem uniformLehmerCircuit_length_le (n : ℕ) :
    (uniformLehmerCircuit n).length ≤ 2 * permBits n := by
  have hgen : ∀ l : List (Fin n),
      (l.flatMap fun i => Circuit.mapWires (blockEmbTuple n i.val i.isLt)
        (uniformNatCircuit (elemBits n) (n - i.val))).length ≤ l.length * (2 * elemBits n) := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hmap : (Circuit.mapWires (blockEmbTuple n a.val a.isLt)
          (uniformNatCircuit (elemBits n) (n - a.val))).length =
          (uniformNatCircuit (elemBits n) (n - a.val)).length := List.length_map _
      have h1 := uniformNatCircuit_length_le (elemBits n) (n - a.val)
      rw [hmap]
      nlinarith
  have h := hgen (List.finRange n)
  rw [List.length_finRange] at h
  rw [uniformLehmerCircuit]
  conv_rhs => rw [permBits_eq]
  linarith

theorem uniformLehmerCircuit_arity_le (n : ℕ) :
    ∀ g ∈ uniformLehmerCircuit n, g.arity ≤ 2 := by
  intro g hg
  rcases List.mem_flatMap.mp hg with ⟨i, _, hgi⟩
  rcases List.mem_map.mp hgi with ⟨g', hg', rfl⟩
  exact uniformNatCircuit_arity_le (elemBits n) (n - i.val) g' hg'

/-- Exactness of `uniformLehmerCircuit n`: starting from `|0^{permBits n}⟩`, it prepares the
exact uniform superposition `(n!)^{-1/2} ∑_{c ∈ lehmerCodes n} |encodeTuple n c⟩`. -/
theorem uniformLehmerCircuit_run (n : ℕ) :
    Circuit.eval (uniformLehmerCircuit n) (ket (fun _ => false)) =
      ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)⁻¹ •
        ∑ c ∈ lehmerCodes n, ket (encodeTuple n c) := by
  have hstep : ∀ t : ℕ, (ht : t ≤ n) →
      Circuit.eval
        (((List.range t).pmap (fun i hi => (⟨i, hi⟩ : Fin n)) (fun i hi => by
          have := List.mem_range.mp hi; omega)).flatMap fun i =>
            Circuit.mapWires (blockEmbTuple n i.val i.isLt)
              (uniformNatCircuit (elemBits n) (n - i.val)))
        (ket (fun _ => false)) =
      ((Real.sqrt (∏ i ∈ Finset.range t, ((n - i : ℕ) : ℝ)) : ℝ) : ℂ)⁻¹ •
        ∑ c ∈ Fintype.piFinset (fun i : Fin n =>
            if i.val < t then Finset.range (n - i.val) else {0}),
          ket (encodeTuple n c) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [List.range_zero, List.pmap_nil, List.flatMap_nil, Circuit.eval_nil,
        Finset.prod_range_zero, Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul]
      have hsing :
          Fintype.piFinset (fun i : Fin n =>
            if i.val < 0 then Finset.range (n - i.val) else {0}) = {fun _ => 0} := by
        ext c
        simp only [Fintype.mem_piFinset, Nat.not_lt_zero, ↓reduceIte, Finset.mem_singleton,
          funext_iff]
      rw [hsing, Finset.sum_singleton, encodeTuple_zero]
    | succ t ih =>
      intro ht
      let tFin : Fin n := ⟨t, ht⟩
      have hpmap :
          (List.range (t + 1)).pmap (fun i hi => (⟨i, hi⟩ : Fin n))
              (fun i hi => by have := List.mem_range.mp hi; omega) =
          (List.range t).pmap (fun i hi => (⟨i, hi⟩ : Fin n))
              (fun i hi => by have := List.mem_range.mp hi; omega) ++ [tFin] := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp only [List.getElem_pmap, List.getElem_range, List.getElem_append, List.length_pmap,
            List.length_range, List.getElem_singleton]
          split_ifs with hkt
          · rfl
          · have hkeq : k = t := by simp at hk1; omega
            exact Fin.ext hkeq
      rw [hpmap, List.flatMap_append, List.flatMap_singleton, Circuit.eval_append,
        ih (Nat.le_of_succ_le ht), map_smul, map_sum]
      let St := Fintype.piFinset (fun i : Fin n =>
        if i.val < t then Finset.range (n - i.val) else {0})
      let St1 := Fintype.piFinset (fun i : Fin n =>
        if i.val < t + 1 then Finset.range (n - i.val) else {0})
      have hterm : ∀ c ∈ St,
          Circuit.eval
            (Circuit.mapWires (blockEmbTuple n t ht)
              (uniformNatCircuit (elemBits n) (n - t)))
            (ket (encodeTuple n c)) =
          ((Real.sqrt ((n - t : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ •
            ∑ m ∈ Finset.range (n - t), ket (encodeTuple n (Function.update c tFin m)) := by
        intro c hc
        have hct0 : c tFin = 0 := by
          have := Fintype.mem_piFinset.mp hc tFin
          simpa [tFin] using this
        have hcomp : encodeTuple n c ∘ blockEmbTuple n t ht = fun _ => false := by
          funext k
          simp only [Function.comp_apply, blockEmbTuple, blockEmb]
          have hidx : (⟨k.val + t * elemBits n, by
            have := k.isLt; have : (t + 1) * elemBits n ≤ n * elemBits n :=
              Nat.mul_le_mul_right _ ht
            rw [permBits_eq]; linarith⟩ : Fin (permBits n)) =
            ⟨tFin.val * elemBits n + k.val, by
              have := k.isLt; have : (t + 1) * elemBits n ≤ n * elemBits n :=
                Nat.mul_le_mul_right _ ht
              rw [permBits_eq]; nlinarith⟩ := Fin.ext (by dsimp [tFin]; omega)
          change encodeTuple n c ⟨k.val + t * elemBits n, _⟩ = false
          rw [hidx, encodeTuple_apply_block, hct0]; simp
        rw [eval_mapWires_ket, hcomp,
          uniformNatCircuit_run (by omega : 0 < n - t)
            (le_trans (Nat.sub_le n t) (lt_two_pow_elemBits n).le)]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
          smul_eq_mul]
        simp_rw [mul_smul, ← Finset.smul_sum]
        congr 1
        have hket_val : ∀ (m : ℕ) (z : Fin (elemBits n) → Bool),
            (ket (encodeNat (elemBits n) m)).ofLp z =
              if z = encodeNat (elemBits n) m then (1 : ℂ) else 0 :=
          fun m z => by simp [ket, EuclideanSpace.single, PiLp.single_apply]
        simp_rw [hket_val]
        have hsum_z :
            (∑ z : Fin (elemBits n) → Bool,
              (∑ m ∈ Finset.range (n - t), if z = encodeNat (elemBits n) m then (1 : ℂ) else 0) •
                ket (glue (blockEmbTuple n t ht) z (encodeTuple n c))) =
            ∑ m ∈ Finset.range (n - t),
              ket (glue (blockEmbTuple n t ht) (encodeNat (elemBits n) m) (encodeTuple n c)) := by
          simp_rw [Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single (encodeNat (elemBits n) m)]
          · simp
          · intro z _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_z]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        funext p
        rw [blockEmbTuple, glue_blockEmb_apply]
        have hb := elemBits_pos n
        have hq : p.val / elemBits n < n :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← permBits_eq]; exact p.isLt)
        split_ifs with hp
        · have hdiv : p.val / elemBits n = t :=
            Nat.div_eq_of_lt_le hp.1 (by linarith : p.val < (t + 1) * elemBits n)
          have hmod : p.val % elemBits n = p.val - t * elemBits n := by
            have := Nat.div_add_mod p.val (elemBits n)
            rw [hdiv, mul_comm] at this; omega
          rw [encodeTuple_apply, encodeNat_apply]
          have hfin : (⟨p.val / elemBits n, hq⟩ : Fin n) = tFin := Fin.ext hdiv
          rw [hfin, Function.update_self, hmod]
        · have hne_q : (⟨p.val / elemBits n, hq⟩ : Fin n) ≠ tFin := by
            intro hEq
            have hdiv : p.val / elemBits n = t := congrArg Fin.val hEq
            have h1 := Nat.div_mul_le_self p.val (elemBits n)
            have h2 := Nat.lt_mul_div_succ p.val hb
            rw [hdiv] at h1 h2
            exact hp ⟨h1, by linarith⟩
          rw [encodeTuple_apply, encodeTuple_apply, Function.update_of_ne hne_q]
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, smul_smul, ← mul_inv,
        ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), Finset.prod_range_succ, mul_comm]
      congr 1
      have hbi :
          (∑ c ∈ St, ∑ m ∈ Finset.range (n - t), ket (encodeTuple n (Function.update c tFin m))) =
          ∑ c' ∈ St1, ket (encodeTuple n c') := by
        rw [← Finset.sum_product']
        refine Finset.sum_nbij' (fun p => Function.update p.1 tFin p.2)
          (fun c' => (Function.update c' tFin 0, c' tFin)) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨c, m⟩ hcm
          rcases Finset.mem_product.mp hcm with ⟨hc, hm⟩
          rw [Fintype.mem_piFinset]
          intro i
          by_cases hit : i = tFin
          · subst hit; simp [tFin, hm]
          · rw [Function.update_of_ne hit]
            have hi := Fintype.mem_piFinset.mp hc i
            have hne_val : i.val ≠ t := fun h => hit (Fin.ext h)
            by_cases hlt : i.val < t
            · simpa [hlt, show i.val < t + 1 by omega] using hi
            · simpa [hlt, show ¬ (i.val < t + 1) by omega] using hi
        · intro c' hc'
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · rw [Fintype.mem_piFinset]
            intro i
            by_cases hit : i = tFin
            · subst hit; simp [tFin]
            · dsimp only
              rw [Function.update_of_ne hit]
              have hi := Fintype.mem_piFinset.mp hc' i
              have hne_val : i.val ≠ t := fun h => hit (Fin.ext h)
              by_cases hlt : i.val < t
              · simpa [hlt, show i.val < t + 1 by omega] using hi
              · simpa [hlt, show ¬ (i.val < t + 1) by omega] using hi
          · have := Fintype.mem_piFinset.mp hc' tFin
            simpa [tFin] using this
        · rintro ⟨c, m⟩ hcm
          rcases Finset.mem_product.mp hcm with ⟨hc, _⟩
          have hct0 : c tFin = 0 := by
            have := Fintype.mem_piFinset.mp hc tFin; simpa [tFin] using this
          ext i
          · by_cases hit : i = tFin
            · subst hit; simp [hct0]
            · simp [Function.update_of_ne hit]
          · simp
        · intro c' _
          funext i
          by_cases hit : i = tFin
          · subst hit; simp
          · simp [Function.update_of_ne hit]
        · intro _ _; rfl
      exact hbi
  have h := hstep n le_rfl
  have hpmap_eq :
      (List.range n).pmap (fun i hi => (⟨i, hi⟩ : Fin n))
        (fun i hi => List.mem_range.mp hi) = List.finRange n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  have hprod_fact : (∏ i ∈ Finset.range n, ((n - i : ℕ) : ℝ)) = (n.factorial : ℝ) := by
    norm_cast
    clear h hpmap_eq hstep
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm]
      congr 1
      simpa using ih
  have hpi_eq :
      Fintype.piFinset (fun i : Fin n =>
        if i.val < n then Finset.range (n - i.val) else {0}) = lehmerCodes n := by
    ext c; simp [mem_lehmerCodes_iff]
  rw [hpmap_eq, hprod_fact, hpi_eq] at h
  exact h

end Papers.arxiv_2501_12579
