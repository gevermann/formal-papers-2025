module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.UnaryToBinaryStepA
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unary-to-Binary Conversion (`Lemma 4`)

This module proves **Lemma 4** (`lemma:unary2binary2`, `main.tex:257-263`) of Luo–Li–Li
(`arXiv:2506.16964`):

* `binaryToUnaryOn` and `unaryToBinaryOn`: wire-parametric elementary conversion between the
  `2^n`-qubit unary register `|e_i⟩_{2^n}` and the `n`-qubit binary register `|i⟩_n`, using `2^n`
  clean ancillas, size `≤ 100 * 2^n`, and depth `≤ 100 * n + 4`.
* `unaryToBinary_exists`: standalone statement matching `Lemma 4` with `2^{n+1}` clean ancillas.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

private theorem list_flatten_map_singleton {α β : Type*} (l : List α) (f : α → β) :
    (l.map fun a => [f a]).flatten = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private theorem blockEmb_val {k N : ℕ} (offset : ℕ) (h : offset + k ≤ N) (i : Fin k) :
    (blockEmb offset h i).val = i.val + offset :=
  rfl

/-- Copy layer `CNOT(u k → a k)` for all `k < 2^n` (depth 1, size `2^n`). -/
private noncomputable def b2uCopy {N n : ℕ}
    (u a : Fin (2 ^ n) ↪ Fin N) (hua : ∀ i j, u i ≠ a j) : Circuit N :=
  (List.finRange (2 ^ n)).map fun k => cnotGate (u k) (a k) (hua k k)

private theorem b2uFold_bound1 {n : ℕ} (j : Fin n) (m : Fin (2 ^ (n - 1 - j.val))) :
    (2 * m.val + 1) * 2 ^ j.val < 2 ^ n := by
  have hpow : 2 ^ (n - 1 - j.val) * 2 ^ (j.val + 1) = 2 ^ n := by
    rw [← pow_add]; congr 1; omega
  have hm : m.val + 1 ≤ 2 ^ (n - 1 - j.val) := m.isLt
  have hpos : 0 < 2 ^ j.val := by positivity
  have hle : (2 * m.val + 1) * 2 ^ j.val < (2 * (m.val + 1)) * 2 ^ j.val := by nlinarith
  calc (2 * m.val + 1) * 2 ^ j.val < (2 * (m.val + 1)) * 2 ^ j.val := hle
    _ = (m.val + 1) * 2 ^ (j.val + 1) := by rw [pow_succ']; ring
    _ ≤ 2 ^ (n - 1 - j.val) * 2 ^ (j.val + 1) := Nat.mul_le_mul_right _ hm
    _ = 2 ^ n := hpow

private theorem b2uFold_bound0 {n : ℕ} (j : Fin n) (m : Fin (2 ^ (n - 1 - j.val))) :
    (2 * m.val) * 2 ^ j.val < 2 ^ n := by
  have h1 := b2uFold_bound1 j m
  have hpos : 0 < 2 ^ j.val := by positivity
  nlinarith

private theorem b2uFold_ne {N n : ℕ} (a : Fin (2 ^ n) ↪ Fin N) (j : Fin n)
    (m : Fin (2 ^ (n - 1 - j.val))) :
    a ⟨(2 * m.val + 1) * 2 ^ j.val, b2uFold_bound1 j m⟩ ≠
      a ⟨(2 * m.val) * 2 ^ j.val, b2uFold_bound0 j m⟩ := fun h => by
  have hval := congrArg Fin.val (a.injective h)
  have hpos : 0 < 2 ^ j.val := by positivity
  simp only at hval
  nlinarith

/-- Folding level `j` (`0 ≤ j < n`): for all `m < 2^(n - 1 - j)` in parallel,
`CNOT(a[(2m + 1) * 2^j] → a[(2m) * 2^j])`. -/
private noncomputable def b2uFoldLevel {N n : ℕ}
    (a : Fin (2 ^ n) ↪ Fin N) (j : Fin n) : Circuit N :=
  (List.finRange (2 ^ (n - 1 - j.val))).map fun m =>
    cnotGate (a ⟨(2 * m.val + 1) * 2 ^ j.val, b2uFold_bound1 j m⟩)
      (a ⟨(2 * m.val) * 2 ^ j.val, b2uFold_bound0 j m⟩) (b2uFold_ne a j m)

/-- The full `n`-level folding circuit on `a`. -/
private noncomputable def b2uFold {N n : ℕ} (a : Fin (2 ^ n) ↪ Fin N) : Circuit N :=
  ((List.finRange n).map (b2uFoldLevel a)).flatten

/-- Odd-block head wires for bit `j` (`0 ≤ j < n`). -/
private def b2uOddHeads {N n : ℕ} (a : Fin (2 ^ n) ↪ Fin N) (j : Fin n) : List (Fin N) :=
  (List.finRange (2 ^ (n - 1 - j.val))).map fun m =>
    a ⟨(2 * m.val + 1) * 2 ^ j.val, b2uFold_bound1 j m⟩

private theorem odd_mul_two_pow_injective {m₁ m₂ j₁ j₂ : ℕ}
    (heq : (2 * m₁ + 1) * 2 ^ j₁ = (2 * m₂ + 1) * 2 ^ j₂) : j₁ = j₂ ∧ m₁ = m₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : 2 ^ j₂ = 2 ^ j₁ * (2 * 2 ^ (j₂ - j₁ - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [h2] at heq
      have hpos : 0 < 2 ^ j₁ := by positivity
      have hcancel : 2 * m₁ + 1 = 2 * ((2 * m₂ + 1) * 2 ^ (j₂ - j₁ - 1)) := by
        have : (2 * m₁ + 1) * 2 ^ j₁ = (2 * ((2 * m₂ + 1) * 2 ^ (j₂ - j₁ - 1))) * 2 ^ j₁ := by
          linarith
        exact Nat.eq_of_mul_eq_mul_right hpos this
      omega
    · have h2 : 2 ^ j₁ = 2 ^ j₂ * (2 * 2 ^ (j₁ - j₂ - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [h2] at heq
      have hpos : 0 < 2 ^ j₂ := by positivity
      have hcancel : 2 * ((2 * m₁ + 1) * 2 ^ (j₁ - j₂ - 1)) = 2 * m₂ + 1 := by
        have : (2 * ((2 * m₁ + 1) * 2 ^ (j₁ - j₂ - 1))) * 2 ^ j₂ = (2 * m₂ + 1) * 2 ^ j₂ := by
          linarith
        exact Nat.eq_of_mul_eq_mul_right hpos this
      omega
  subst hj
  have hpos : 0 < 2 ^ j₁ := by positivity
  have hm := Nat.eq_of_mul_eq_mul_right hpos heq
  exact ⟨rfl, by omega⟩

private theorem b2uOddHeads_nodup {N n : ℕ}
    (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hba : ∀ i j, b i ≠ a j) (j : Fin n) :
    (b ⟨n - 1 - j.val, by omega⟩ :: b2uOddHeads a j).Nodup := by
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hm; obtain ⟨m, _, hm'⟩ := List.mem_map.mp hm; exact hba _ _ hm'.symm
  · rw [b2uOddHeads, List.nodup_map_iff_inj_on (List.nodup_finRange _)]
    intro m₁ _ m₂ _ heq
    have hidx := congrArg Fin.val (a.injective heq)
    simp only at hidx
    exact Fin.ext (odd_mul_two_pow_injective hidx).2

/-- Parallel parity uncomputation of all `n` binary bits `b (n - 1 - j)` from the disjoint
odd-block head sets `b2uOddHeads a j`. -/
private noncomputable def b2uParities {N n : ℕ}
    (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hba : ∀ i j, b i ≠ a j) : Circuit N :=
  ((List.finRange n).map fun j : Fin n =>
    parallelCnotCircuit (b2uOddHeads a j) (b ⟨n - 1 - j.val, by omega⟩)
      (b2uOddHeads_nodup b a hba j)).flatten

/-- Step B of binary-to-unary conversion: `|e_{val(x)}⟩_u |x⟩_b |0^{2^n}⟩_a ↦
|e_{val(x)}⟩_u |0^n⟩_b |0^{2^n}⟩_a`. -/
private noncomputable def b2uStepB {N n : ℕ}
    (u : Fin (2 ^ n) ↪ Fin N) (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hua : ∀ i j, u i ≠ a j) (hba : ∀ i j, b i ≠ a j) : Circuit N :=
  let prep := b2uCopy u a hua ++ b2uFold a
  prep ++ b2uParities b a hba ++ dagger prep

private theorem b2uCopy_props {N n : ℕ}
    (u a : Fin (2 ^ n) ↪ Fin N) (hua : ∀ i j, u i ≠ a j) :
    IsPureCnot (b2uCopy u a hua) ∧
    (∀ w, CircuitTouches (b2uCopy u a hua) w → (∃ i, u i = w) ∨ (∃ i, a i = w)) ∧
    circuitSize (b2uCopy u a hua) = 2 ^ n ∧
    circuitDepth (b2uCopy u a hua) ≤ 1 := by
  have hflat : b2uCopy u a hua = ((List.finRange (2 ^ n)).map fun k =>
      [cnotGate (u k) (a k) (hua k k)]).flatten :=
    (list_flatten_map_singleton _ _).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hflat]
    refine isPureCnot_flatten fun C hC => ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
    exact isPureCnot_cnotGate _ _ _
  · intro w hw
    rw [hflat, circuitTouches_flatten] at hw
    obtain ⟨C, hC, hwC⟩ := hw
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
    rw [circuitTouches_cnotGate_iff] at hwC
    rcases hwC with rfl | rfl
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩
  · rw [hflat, circuitSize_flatten, List.map_map]
    have hfun : (circuitSize ∘ fun k : Fin (2 ^ n) => [cnotGate (u k) (a k) (hua k k)]) =
        fun _ => 1 := by
      funext k; simp
    rw [hfun, list_sum_map_const]
    simp
  · rw [hflat]
    refine circuitDepth_flatten_le_of_pairwise _ 1 ?_ ?_
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {k₁ k₂} hne => ?_) (List.nodup_finRange _)
      rw [disjointWires_iff]
      intro w ⟨h1, h2⟩
      rw [circuitTouches_cnotGate_iff] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with hEq | hEq
      · exact hne (u.injective hEq)
      · exact hua _ _ hEq
      · exact hua _ _ hEq.symm
      · exact hne (a.injective hEq)
    · intro C hC
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
      exact circuitDepth_singleton_le _

private theorem b2uFoldLevel_props {N n : ℕ} (a : Fin (2 ^ n) ↪ Fin N) (j : Fin n) :
    IsPureCnot (b2uFoldLevel a j) ∧
    (∀ w, CircuitTouches (b2uFoldLevel a j) w → ∃ k, a k = w) ∧
    circuitSize (b2uFoldLevel a j) = 2 ^ (n - 1 - j.val) ∧
    circuitDepth (b2uFoldLevel a j) ≤ 1 := by
  have hflat : b2uFoldLevel a j = ((List.finRange (2 ^ (n - 1 - j.val))).map fun m =>
      [cnotGate (a ⟨(2 * m.val + 1) * 2 ^ j.val, b2uFold_bound1 j m⟩)
        (a ⟨(2 * m.val) * 2 ^ j.val, b2uFold_bound0 j m⟩) (b2uFold_ne a j m)]).flatten :=
    (list_flatten_map_singleton _ _).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hflat]
    refine isPureCnot_flatten fun C hC => ?_
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hC
    exact isPureCnot_cnotGate _ _ _
  · intro w hw
    rw [hflat, circuitTouches_flatten] at hw
    obtain ⟨C, hC, hwC⟩ := hw
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hC
    rw [circuitTouches_cnotGate_iff] at hwC
    rcases hwC with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · rw [hflat, circuitSize_flatten, List.map_map]
    have hfun : (circuitSize ∘ fun m : Fin (2 ^ (n - 1 - j.val)) =>
        [cnotGate (a ⟨(2 * m.val + 1) * 2 ^ j.val, b2uFold_bound1 j m⟩)
          (a ⟨(2 * m.val) * 2 ^ j.val, b2uFold_bound0 j m⟩) (b2uFold_ne a j m)]) = fun _ => 1 := by
      funext m; simp
    rw [hfun, list_sum_map_const]
    simp
  · rw [hflat]
    refine circuitDepth_flatten_le_of_pairwise _ 1 ?_ ?_
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {m₁ m₂} hne => ?_) (List.nodup_finRange _)
      rw [disjointWires_iff]
      intro w ⟨h1, h2⟩
      rw [circuitTouches_cnotGate_iff] at h1 h2
      have hpos : 0 < 2 ^ j.val := by positivity
      rcases h1 with rfl | rfl <;> rcases h2 with hEq | hEq
      · have hval := congrArg Fin.val (a.injective hEq)
        simp only at hval
        have hm := Nat.eq_of_mul_eq_mul_right hpos hval; exact hne (Fin.ext (by omega))
      · have hval := congrArg Fin.val (a.injective hEq)
        simp only at hval
        have hm := Nat.eq_of_mul_eq_mul_right hpos hval; omega
      · have hval := congrArg Fin.val (a.injective hEq)
        simp only at hval
        have hm := Nat.eq_of_mul_eq_mul_right hpos hval; omega
      · have hval := congrArg Fin.val (a.injective hEq)
        simp only at hval
        have hm := Nat.eq_of_mul_eq_mul_right hpos hval; exact hne (Fin.ext (by omega))
    · intro C hC
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hC
      exact circuitDepth_singleton_le _

private theorem sum_two_pow_rev_finRange (n : ℕ) :
    ((List.finRange n).map fun j : Fin n => 2 ^ (n - 1 - j.val)).sum = 2 ^ n - 1 := by
  have h1 : ((List.finRange n).map fun j : Fin n => 2 ^ (n - 1 - j.val)).sum =
      ((List.finRange n).reverse.map fun j : Fin n => 2 ^ (n - 1 - j.val)).sum := by
    rw [List.map_reverse, List.sum_reverse]
  rw [h1]
  have hrev : (List.finRange n).reverse.map (fun j : Fin n => 2 ^ (n - 1 - j.val)) =
      (List.finRange n).map (fun j : Fin n => 2 ^ j.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_reverse, List.length_finRange] at hi1
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange,
        List.length_finRange, Fin.val_cast]
      congr 1; omega
  rw [hrev, sum_two_pow_finRange]

private theorem b2uStepB_props {N n : ℕ}
    (u : Fin (2 ^ n) ↪ Fin N) (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hua : ∀ i j, u i ≠ a j) (hba : ∀ i j, b i ≠ a j) :
    IsElementary (b2uStepB u b a hua hba) ∧
    (∀ w, CircuitTouches (b2uStepB u b a hua hba) w →
      (∃ i, u i = w) ∨ (∃ i, b i = w) ∨ (∃ i, a i = w)) ∧
    circuitSize (b2uStepB u b a hua hba) ≤ 6 * 2 ^ n ∧
    circuitDepth (b2uStepB u b a hua hba) ≤ 4 * n + 3 := by
  have hcopy := b2uCopy_props u a hua
  have hfold_cnot : IsPureCnot (b2uFold a) := by
    rw [b2uFold]
    refine isPureCnot_flatten fun C hC => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
    exact (b2uFoldLevel_props a j).1
  have hfold_touches : ∀ w, CircuitTouches (b2uFold a) w → ∃ k, a k = w := by
    intro w hw
    rw [b2uFold, circuitTouches_flatten] at hw
    obtain ⟨C, hC, hwC⟩ := hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
    exact (b2uFoldLevel_props a j).2.1 w hwC
  have hfold_size : circuitSize (b2uFold a) = 2 ^ n - 1 := by
    rw [b2uFold, circuitSize_flatten, List.map_map]
    have hfn : (circuitSize ∘ b2uFoldLevel a) = fun j : Fin n => 2 ^ (n - 1 - j.val) := by
      funext j; exact (b2uFoldLevel_props a j).2.2.1
    rw [hfn, sum_two_pow_rev_finRange]
  have hfold_depth : circuitDepth (b2uFold a) ≤ n := by
    have hgen : ∀ (js : List (Fin n)),
        circuitDepth (js.map (b2uFoldLevel a)).flatten ≤ js.length := by
      intro js
      induction js with
      | nil => simp
      | cons j js ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_cons]
        have h1 := (b2uFoldLevel_props a j).2.2.2
        have h2 := circuitDepth_append_le (b2uFoldLevel a j) (js.map (b2uFoldLevel a)).flatten
        omega
    simpa [b2uFold] using hgen (List.finRange n)
  have hpar_cnot : IsPureCnot (b2uParities b a hba) := by
    rw [b2uParities]
    refine isPureCnot_flatten fun C hC => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
    exact isPureCnot_parallelCnotCircuit _ _ _
  have hpar_touches : ∀ w, CircuitTouches (b2uParities b a hba) w →
      (∃ i, b i = w) ∨ (∃ k, a k = w) := by
    intro w hw
    rw [b2uParities, circuitTouches_flatten] at hw
    obtain ⟨C, hC, hwC⟩ := hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
    have hm := circuitTouches_parallelCnotCircuit _ _ _ w hwC
    rcases List.mem_cons.mp hm with rfl | hcs
    · exact Or.inl ⟨_, rfl⟩
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hcs
      exact Or.inr ⟨_, rfl⟩
  have hpar_size : circuitSize (b2uParities b a hba) ≤ 2 * (2 ^ n - 1) := by
    rw [b2uParities, circuitSize_flatten, List.map_map]
    have hgen : ∀ (L : List (Fin n)),
        (L.map (circuitSize ∘ fun j : Fin n =>
          parallelCnotCircuit (b2uOddHeads a j) (b ⟨n - 1 - j.val, by omega⟩)
            (b2uOddHeads_nodup b a hba j))).sum ≤
          2 * (L.map fun j : Fin n => 2 ^ (n - 1 - j.val)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons j L ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add]
        have h1 : circuitSize (parallelCnotCircuit (b2uOddHeads a j)
            (b ⟨n - 1 - j.val, by omega⟩) (b2uOddHeads_nodup b a hba j)) ≤
            2 * 2 ^ (n - 1 - j.val) := by
          simpa [b2uOddHeads] using circuitSize_parallelCnotCircuit_le (b2uOddHeads a j)
            (b ⟨n - 1 - j.val, by omega⟩) (b2uOddHeads_nodup b a hba j)
        exact Nat.add_le_add h1 ih
    simpa [sum_two_pow_rev_finRange] using hgen (List.finRange n)
  have hpar_depth : circuitDepth (b2uParities b a hba) ≤ 2 * n + 1 := by
    rw [b2uParities]
    refine circuitDepth_flatten_le_of_pairwise _ (2 * n + 1) ?_ ?_
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {j₁ j₂} hne => ?_) (List.nodup_finRange _)
      rw [disjointWires_iff]
      intro w ⟨h1, h2⟩
      have hm1 := circuitTouches_parallelCnotCircuit _ _ _ w h1
      have hm2 := circuitTouches_parallelCnotCircuit _ _ _ w h2
      rcases List.mem_cons.mp hm1 with rfl | h1' <;> rcases List.mem_cons.mp hm2 with hEq | h2'
      · have hval := congrArg Fin.val (b.injective hEq.symm)
        exact hne (Fin.ext (by simp at hval; omega))
      · obtain ⟨m₂, _, hm₂⟩ := List.mem_map.mp h2'
        exact hba _ _ hm₂.symm
      · obtain ⟨m₁, _, hm₁⟩ := List.mem_map.mp h1'
        exact hba _ _ (hEq.symm.trans hm₁.symm)
      · obtain ⟨m₁, _, hm₁⟩ := List.mem_map.mp h1'
        obtain ⟨m₂, _, hm₂⟩ := List.mem_map.mp h2'
        have hval := congrArg Fin.val (a.injective (hm₁.trans hm₂.symm))
        simp only at hval
        exact hne (Fin.ext (odd_mul_two_pow_injective hval).1)
    · intro C hC
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
      have hD := circuitDepth_parallelCnotCircuit_le (b2uOddHeads a j)
        (b ⟨n - 1 - j.val, by omega⟩) (b2uOddHeads_nodup b a hba j)
      have hlen : (b2uOddHeads a j).length = 2 ^ (n - 1 - j.val) := by
        simp [b2uOddHeads]
      rw [hlen] at hD
      have hclog : Nat.clog 2 (2 ^ (n - 1 - j.val)) ≤ n := by
        rw [Nat.clog_pow _ _ (by omega : 1 < 2)]; omega
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isPureCnot_isElementary (isPureCnot_append (isPureCnot_append
      (isPureCnot_append hcopy.1 hfold_cnot) hpar_cnot)
      (isPureCnot_dagger (isPureCnot_append hcopy.1 hfold_cnot)))
  · intro w hw
    rcases (circuitTouches_append _ _ w).mp hw with h1 | h3
    · rcases (circuitTouches_append _ _ w).mp h1 with hprep | hpar
      · rcases (circuitTouches_append _ _ w).mp hprep with hc | hf
        · rcases hcopy.2.1 w hc with hu' | ha'
          · exact Or.inl hu'
          · exact Or.inr (Or.inr ha')
        · exact Or.inr (Or.inr (hfold_touches w hf))
      · rcases hpar_touches w hpar with hb' | ha'
        · exact Or.inr (Or.inl hb')
        · exact Or.inr (Or.inr ha')
    · rw [circuitTouches_dagger] at h3
      rcases (circuitTouches_append _ _ w).mp h3 with hc | hf
      · rcases hcopy.2.1 w hc with hu' | ha'
        · exact Or.inl hu'
        · exact Or.inr (Or.inr ha')
      · exact Or.inr (Or.inr (hfold_touches w hf))
  · simp only [b2uStepB, circuitSize_append, circuitSize_dagger, hcopy.2.2.1, hfold_size]
    omega
  · calc circuitDepth (b2uStepB u b a hua hba)
        ≤ circuitDepth ((b2uCopy u a hua ++ b2uFold a) ++ b2uParities b a hba) +
            circuitDepth (dagger (b2uCopy u a hua ++ b2uFold a)) := circuitDepth_append_le _ _
      _ ≤ (circuitDepth (b2uCopy u a hua ++ b2uFold a) +
            circuitDepth (b2uParities b a hba)) +
            circuitDepth (b2uCopy u a hua ++ b2uFold a) := by
          rw [circuitDepth_dagger]
          exact Nat.add_le_add_right (circuitDepth_append_le _ _) _
      _ ≤ ((circuitDepth (b2uCopy u a hua) + circuitDepth (b2uFold a)) +
            circuitDepth (b2uParities b a hba)) +
            (circuitDepth (b2uCopy u a hua) + circuitDepth (b2uFold a)) := by
          have hp := circuitDepth_append_le (b2uCopy u a hua) (b2uFold a)
          omega
      _ ≤ 4 * n + 3 := by
          have := hcopy.2.2.2; omega

private theorem eval_b2uCopy {N n : ℕ}
    (u a : Fin (2 ^ n) ↪ Fin N) (hua : ∀ i j, u i ≠ a j)
    (x : Fin N → Bool) (ha0 : ∀ k, x (a k) = false) :
    Circuit.eval (b2uCopy u a hua) (ket x) =
      ket (fun w =>
        if h : ∃ k : Fin (2 ^ n), a k = w then x (u (Classical.choose h)) else x w) := by
  suffices hgen : ∀ (ks : List (Fin (2 ^ n))), ks.Nodup →
      Circuit.eval (ks.map fun k => cnotGate (u k) (a k) (hua k k)) (ket x) =
        ket (fun w =>
          if h : ∃ k ∈ ks, a k = w then x (u (Classical.choose h)) else x w) by
    have hfull := hgen (List.finRange (2 ^ n)) (List.nodup_finRange _)
    rw [b2uCopy]
    convert hfull using 2
    funext w
    have hiff : (∃ k : Fin (2 ^ n), a k = w) ↔ (∃ k ∈ List.finRange (2 ^ n), a k = w) := by simp
    by_cases h1 : ∃ k : Fin (2 ^ n), a k = w
    · have h2 := hiff.mp h1
      simp only [h1, h2, ↓reduceDIte]
      rw [a.injective ((Classical.choose_spec h1).trans (Classical.choose_spec h2).2.symm)]
    · have h2 : ¬∃ k ∈ List.finRange (2 ^ n), a k = w := fun h => h1 (hiff.mpr h)
      simp only [h1, h2, ↓reduceDIte]
  intro ks hnd
  induction ks using List.reverseRecOn with
  | nil => simp
  | append_singleton ks k ih =>
    have hnd' : ks.Nodup := (List.nodup_append.mp hnd).1
    have hk_not : k ∉ ks := fun hm => (List.nodup_append.mp hnd).2.2 k hm k (by simp) rfl
    rw [List.map_append, List.map_singleton, Circuit.eval_append, ih hnd',
      actsClassically_apply (actsClassically_cnotGate (u k) (a k) (hua k k))]
    congr 1; funext w
    by_cases hwak : w = a k
    · subst hwak
      have hnex_a : ¬∃ k' ∈ ks, a k' = a k := fun ⟨k', hk', heq⟩ => hk_not (a.injective heq ▸ hk')
      have hnex_u : ¬∃ k' ∈ ks, a k' = u k := fun ⟨k', _, heq⟩ => hua k k' heq.symm
      have hex : ∃ k' ∈ ks ++ [k], a k' = a k := ⟨k, by simp, rfl⟩
      simp only [Function.update_self, hnex_a, hnex_u, ↓reduceDIte, ha0 k, Bool.false_xor, hex]
      rw [a.injective (Classical.choose_spec hex).2]
    · rw [Function.update_of_ne hwak]
      have hiff : (∃ k' ∈ ks, a k' = w) ↔ (∃ k' ∈ ks ++ [k], a k' = w) := by
        constructor
        · rintro ⟨k', hk', h⟩; exact ⟨k', List.mem_append_left _ hk', h⟩
        · rintro ⟨k', hk', h⟩
          rcases List.mem_append.mp hk' with h1 | h2
          · exact ⟨k', h1, h⟩
          · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hwak
      by_cases h1 : ∃ k' ∈ ks, a k' = w
      · have h2 := hiff.mp h1
        simp only [h1, h2, ↓reduceDIte]
        rw [a.injective ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm)]
      · have h2 : ¬∃ k' ∈ ks ++ [k], a k' = w := fun h => h1 (hiff.mpr h)
        simp only [h1, h2, ↓reduceDIte]

/-- Exact folding block width at level `m`: `2^m` if `2^m ∣ kv`, else `2^j` where `j` is the
2-adic valuation of `kv` (i.e. `kv = (2q + 1) * 2^j`). -/
private noncomputable def foldBlockWidth (m kv : ℕ) : ℕ :=
  if h : kv % 2 ^ m = 0 then 2 ^ m
  else
    let j := Nat.find (show ∃ j, kv % 2 ^ (j + 1) ≠ 0 by
      refine ⟨m - 1, ?_⟩
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        subst hm0; exact h (by rw [pow_zero, Nat.mod_one])
      have hpow : m - 1 + 1 = m := by omega
      rw [hpow]; exact h)
    2 ^ j

private theorem foldBlockWidth_zero (kv : ℕ) : foldBlockWidth 0 kv = 1 := by
  simp [foldBlockWidth, pow_zero, Nat.mod_one]

private theorem foldBlockWidth_of_dvd {m kv : ℕ} (h : kv % 2 ^ m = 0) :
    foldBlockWidth m kv = 2 ^ m := by
  simp [foldBlockWidth, h]

private theorem foldBlockWidth_succ_of_not_dvd {m kv : ℕ} (h : kv % 2 ^ (m + 1) ≠ 0) :
    foldBlockWidth (m + 1) kv = foldBlockWidth m kv := by
  simp only [foldBlockWidth, h, ↓reduceDIte]
  by_cases hm : kv % 2 ^ m = 0
  · simp only [hm, ↓reduceDIte]
    congr 1
    rw [Nat.find_eq_iff]
    refine ⟨h, fun j hj hne => hne ?_⟩
    exact Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow 2 hj) (Nat.dvd_of_mod_eq_zero hm))
  · simp only [hm, ↓reduceDIte]

private theorem foldBlockWidth_odd_mul {n m j : ℕ} (hj : j < n) :
    foldBlockWidth n ((2 * m + 1) * 2 ^ j) = 2 ^ j := by
  have hmod_j : ((2 * m + 1) * 2 ^ j) % 2 ^ j = 0 := Nat.mul_mod_left _ _
  have hmod_j1 : ((2 * m + 1) * 2 ^ j) % 2 ^ (j + 1) ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
    have hpos : 0 < 2 ^ j := by positivity
    have : 2 * m + 1 = 2 * q := by
      have : (2 * m + 1) * 2 ^ j = (2 * q) * 2 ^ j := by rw [pow_succ'] at hq; linarith
      exact Nat.eq_of_mul_eq_mul_right hpos this
    omega
  have hmod_n : ((2 * m + 1) * 2 ^ j) % 2 ^ n ≠ 0 := by
    intro h0
    exact hmod_j1 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow 2 hj)
      (Nat.dvd_of_mod_eq_zero h0)))
  simp only [foldBlockWidth, hmod_n, ↓reduceDIte]
  congr 1
  rw [Nat.find_eq_iff]
  refine ⟨hmod_j1, fun j' hj' hne => hne ?_⟩
  exact Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow 2 hj') (Nat.dvd_of_mod_eq_zero hmod_j))

private theorem eval_b2uFold {N n : ℕ} (a : Fin (2 ^ n) ↪ Fin N)
    (v : ℕ) (y : Fin N → Bool)
    (hy : ∀ k : Fin (2 ^ n), y (a k) = decide (k.val = v)) :
    ∀ m : ℕ, m ≤ n →
      Circuit.eval (((List.finRange n).take m).map (b2uFoldLevel a)).flatten (ket y) =
        ket (fun w =>
          if h : ∃ k : Fin (2 ^ n), a k = w then
            let kv := (Classical.choose h).val
            decide (kv ≤ v ∧ v < kv + foldBlockWidth m kv)
          else y w) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [List.take_zero, List.map_nil, List.flatten_nil, Circuit.eval_nil]
    congr 1; funext w
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      have hch : Classical.choose (⟨k, rfl⟩ : ∃ k' : Fin (2 ^ n), a k' = a k) = k :=
        a.injective (Classical.choose_spec (⟨k, rfl⟩ : ∃ k' : Fin (2 ^ n), a k' = a k))
      rw [hch, foldBlockWidth_zero, hy k]
      exact decide_eq_decide.mpr (by omega)
    · rfl
  | succ m ih =>
    intro hm
    have hm' : m < (List.finRange n).length := by simp; omega
    rw [List.take_succ_eq_append_getElem hm', List.map_append, List.flatten_append,
      List.map_singleton, List.flatten_singleton, Circuit.eval_append, ih (by omega)]
    have hget : (List.finRange n)[m]'hm' = ⟨m, by omega⟩ := by simp
    rw [hget]
    let j : Fin n := ⟨m, by omega⟩
    set z : Fin N → Bool := fun w =>
      if h : ∃ k : Fin (2 ^ n), a k = w then
        let kv := (Classical.choose h).val
        decide (kv ≤ v ∧ v < kv + foldBlockWidth m kv)
      else y w
    have hlevel : ∀ (ms : List (Fin (2 ^ (n - 1 - j.val)))), ms.Nodup →
        Circuit.eval (ms.map fun q =>
          cnotGate (a ⟨(2 * q.val + 1) * 2 ^ j.val, b2uFold_bound1 j q⟩)
            (a ⟨(2 * q.val) * 2 ^ j.val, b2uFold_bound0 j q⟩) (b2uFold_ne a j q)) (ket z) =
        ket (fun w =>
          if h : ∃ q ∈ ms, a ⟨(2 * q.val) * 2 ^ j.val, b2uFold_bound0 j q⟩ = w then
            let q := Classical.choose h
            decide ((2 * q.val) * 2 ^ j.val ≤ v ∧ v < (2 * q.val) * 2 ^ j.val + 2 ^ (m + 1))
          else z w) := by
      intro ms hnd_ms
      induction ms using List.reverseRecOn with
      | nil => simp
      | append_singleton ms q ihms =>
        have hnd' : ms.Nodup := (List.nodup_append.mp hnd_ms).1
        have hq_not : q ∉ ms := fun h => (List.nodup_append.mp hnd_ms).2.2 q h q (by simp) rfl
        rw [List.map_append, List.map_singleton, Circuit.eval_append, ihms hnd',
          actsClassically_apply (actsClassically_cnotGate _ _ _)]
        have hpos : 0 < 2 ^ m := by positivity
        have hne_c : ¬∃ q' ∈ ms, a ⟨(2 * q'.val) * 2 ^ j.val, b2uFold_bound0 j q'⟩ =
            a ⟨(2 * q.val + 1) * 2 ^ j.val, b2uFold_bound1 j q⟩ := by
          rintro ⟨q', _, h⟩
          have hval := congrArg Fin.val (a.injective h)
          simp only at hval
          have := Nat.eq_of_mul_eq_mul_right hpos hval; omega
        have hne_t : ¬∃ q' ∈ ms, a ⟨(2 * q'.val) * 2 ^ j.val, b2uFold_bound0 j q'⟩ =
            a ⟨(2 * q.val) * 2 ^ j.val, b2uFold_bound0 j q⟩ := by
          rintro ⟨q', hq', h⟩
          have hval := congrArg Fin.val (a.injective h)
          simp only at hval
          have hqeq := Nat.eq_of_mul_eq_mul_right hpos hval
          have hq'q : q' = q := Fin.ext (by omega)
          exact hq_not (hq'q ▸ hq')
        have hz_c : z (a ⟨(2 * q.val + 1) * 2 ^ j.val, b2uFold_bound1 j q⟩) =
            decide ((2 * q.val + 1) * 2 ^ m ≤ v ∧ v < (2 * q.val + 1) * 2 ^ m + 2 ^ m) := by
          dsimp only [z]
          have hex : ∃ k : Fin (2 ^ n), a k = a ⟨(2 * q.val + 1) * 2 ^ j.val, b2uFold_bound1 j q⟩ :=
            ⟨_, rfl⟩
          simp only [hex, ↓reduceDIte, a.injective (Classical.choose_spec hex), j]
          rw [foldBlockWidth_of_dvd (Nat.mul_mod_left _ _)]
        have hz_t : z (a ⟨(2 * q.val) * 2 ^ j.val, b2uFold_bound0 j q⟩) =
            decide ((2 * q.val) * 2 ^ m ≤ v ∧ v < (2 * q.val) * 2 ^ m + 2 ^ m) := by
          dsimp only [z]
          have hex : ∃ k : Fin (2 ^ n), a k = a ⟨(2 * q.val) * 2 ^ j.val, b2uFold_bound0 j q⟩ :=
            ⟨_, rfl⟩
          simp only [hex, ↓reduceDIte, a.injective (Classical.choose_spec hex), j]
          rw [foldBlockWidth_of_dvd (Nat.mul_mod_left _ _)]
        congr 1; funext w
        by_cases hwt : w = a ⟨(2 * q.val) * 2 ^ j.val, b2uFold_bound0 j q⟩
        · subst hwt
          have hex : ∃ q' ∈ ms ++ [q], a ⟨(2 * q'.val) * 2 ^ j.val, b2uFold_bound0 j q'⟩ =
              a ⟨(2 * q.val) * 2 ^ j.val, b2uFold_bound0 j q⟩ := ⟨q, by simp, rfl⟩
          simp only [Function.update_self, hne_c, hne_t, ↓reduceDIte, hz_c, hz_t, hex]
          have hqch : (Classical.choose hex).val = q.val := by
            have hval := congrArg Fin.val (a.injective (Classical.choose_spec hex).2)
            simp only at hval
            have := Nat.eq_of_mul_eq_mul_right hpos hval; omega
          simp only [j] at hqch ⊢
          rw [hqch]
          have h2m1 : (2 * q.val) * 2 ^ m + 2 ^ m = (2 * q.val + 1) * 2 ^ m := by ring
          have h2m2 : (2 * q.val + 1) * 2 ^ m + 2 ^ m = (2 * q.val) * 2 ^ m + 2 ^ (m + 1) := by
            rw [pow_succ']; ring
          rw [h2m1, h2m2]
          by_cases hA : (2 * q.val) * 2 ^ m ≤ v ∧ v < (2 * q.val + 1) * 2 ^ m
          · have hB : ¬((2 * q.val + 1) * 2 ^ m ≤ v ∧ v < (2 * q.val) * 2 ^ m + 2 ^ (m + 1)) := by
              omega
            have hC : (2 * q.val) * 2 ^ m ≤ v ∧ v < (2 * q.val) * 2 ^ m + 2 ^ (m + 1) := by
              have : (2 * q.val + 1) * 2 ^ m < (2 * q.val) * 2 ^ m + 2 ^ (m + 1) := by
                rw [pow_succ']; nlinarith
              omega
            simp [hA, hC]
          · by_cases hB : (2 * q.val + 1) * 2 ^ m ≤ v ∧ v < (2 * q.val) * 2 ^ m + 2 ^ (m + 1)
            · have hC : (2 * q.val) * 2 ^ m ≤ v ∧ v < (2 * q.val) * 2 ^ m + 2 ^ (m + 1) := by
                have : (2 * q.val) * 2 ^ m ≤ (2 * q.val + 1) * 2 ^ m := by nlinarith
                omega
              simp [hB, hC]
            · have hC : ¬((2 * q.val) * 2 ^ m ≤ v ∧ v < (2 * q.val) * 2 ^ m + 2 ^ (m + 1)) := by
                omega
              simp [hA, hB, hC]
        · rw [Function.update_of_ne hwt]
          have hiff : (∃ q' ∈ ms, a ⟨(2 * q'.val) * 2 ^ j.val, b2uFold_bound0 j q'⟩ = w) ↔
              (∃ q' ∈ ms ++ [q], a ⟨(2 * q'.val) * 2 ^ j.val, b2uFold_bound0 j q'⟩ = w) := by
            constructor
            · rintro ⟨q', hq', h⟩; exact ⟨q', List.mem_append_left _ hq', h⟩
            · rintro ⟨q', hq', h⟩
              rcases List.mem_append.mp hq' with h1 | h2
              · exact ⟨q', h1, h⟩
              · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hwt
          by_cases h1 : ∃ q' ∈ ms, a ⟨(2 * q'.val) * 2 ^ j.val, b2uFold_bound0 j q'⟩ = w
          · have h2 := hiff.mp h1
            simp only [h1, h2, ↓reduceDIte]
            have hval := congrArg Fin.val
              (a.injective ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm))
            simp only at hval
            have hqeq := Nat.eq_of_mul_eq_mul_right hpos hval
            have hce : (Classical.choose h1).val = (Classical.choose h2).val := by omega
            rw [hce]
          · have h2 : ¬∃ q' ∈ ms ++ [q], a ⟨(2 * q'.val) * 2 ^ j.val, b2uFold_bound0 j q'⟩ = w :=
              fun h => h1 (hiff.mpr h)
            simp only [h1, h2, ↓reduceDIte]
    have hfull := hlevel (List.finRange (2 ^ (n - 1 - j.val))) (List.nodup_finRange _)
    rw [b2uFoldLevel, hfull]
    congr 1; funext w
    by_cases hw : ∃ k : Fin (2 ^ n), a k = w
    · obtain ⟨k, rfl⟩ := hw
      have hexk : ∃ k' : Fin (2 ^ n), a k' = a k := ⟨k, rfl⟩
      have hch : Classical.choose hexk = k := a.injective (Classical.choose_spec hexk)
      by_cases hmod : k.val % 2 ^ (m + 1) = 0
      · have hdiv : (2 * (k.val / 2 ^ (m + 1))) * 2 ^ j.val = k.val := by
          have hd := Nat.div_add_mod k.val (2 ^ (m + 1))
          rw [hmod, add_zero] at hd
          have hmul : (2 * (k.val / 2 ^ (m + 1))) * 2 ^ j.val =
              2 ^ (m + 1) * (k.val / 2 ^ (m + 1)) := by dsimp [j]; rw [pow_succ']; ring
          rw [hmul, hd]
        have hqlt : k.val / 2 ^ (m + 1) < 2 ^ (n - 1 - j.val) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          have hpow : 2 ^ (n - 1 - j.val) * 2 ^ (m + 1) = 2 ^ n := by
            rw [← pow_add]; congr 1; dsimp [j]; omega
          rw [hpow]; exact k.isLt
        have hex : ∃ q ∈ List.finRange (2 ^ (n - 1 - j.val)),
            a ⟨(2 * q.val) * 2 ^ j.val, b2uFold_bound0 j q⟩ = a k :=
          ⟨⟨k.val / 2 ^ (m + 1), hqlt⟩, List.mem_finRange _, by
            congr 1; apply Fin.ext; exact hdiv⟩
        simp only [hex, hexk, ↓reduceDIte, hch, foldBlockWidth_of_dvd hmod]
        have hqch : (2 * (Classical.choose hex).val) * 2 ^ j.val = k.val := by
          have := congrArg Fin.val (a.injective (Classical.choose_spec hex).2)
          simpa using this
        rw [hqch]
      · have hnex : ¬∃ q ∈ List.finRange (2 ^ (n - 1 - j.val)),
            a ⟨(2 * q.val) * 2 ^ j.val, b2uFold_bound0 j q⟩ = a k := by
          rintro ⟨q, _, hq⟩
          have hval : (2 * q.val) * 2 ^ j.val = k.val := by
            simpa using congrArg Fin.val (a.injective hq)
          apply hmod
          rw [← hval, show (2 * q.val) * 2 ^ j.val = q.val * 2 ^ (m + 1) by
            dsimp [j]; rw [pow_succ']; ring]
          exact Nat.mul_mod_left _ _
        simp only [hnex, hexk, ↓reduceDIte, hch, z, foldBlockWidth_succ_of_not_dvd hmod]
    · have hnex : ¬∃ q ∈ List.finRange (2 ^ (n - 1 - j.val)),
          a ⟨(2 * q.val) * 2 ^ j.val, b2uFold_bound0 j q⟩ = w := fun ⟨_, _, h⟩ => hw ⟨_, h⟩
      simp only [hw, hnex, ↓reduceDIte, z]

private theorem eval_b2uStepB {N n : ℕ}
    (u : Fin (2 ^ n) ↪ Fin N) (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hub : ∀ i j, u i ≠ b j) (hua : ∀ i j, u i ≠ a j) (hba : ∀ i j, b i ≠ a j)
    (x : Fin N → Bool)
    (hu : ∀ k : Fin (2 ^ n), x (u k) = decide (k.val = bitStringToNat (x ∘ b)))
    (ha0 : ∀ k : Fin (2 ^ n), x (a k) = false) :
    Circuit.eval (b2uStepB u b a hua hba) (ket x) =
      ket (fun w => if ∃ i : Fin n, b i = w then false else x w) := by
  let v := bitStringToNat (x ∘ b)
  have hv : v < 2 ^ n := bitStringToNat_lt (x ∘ b)
  let y_copy : Fin N → Bool := fun w =>
    if h : ∃ k : Fin (2 ^ n), a k = w then x (u (Classical.choose h)) else x w
  have hcopy_eval : Circuit.eval (b2uCopy u a hua) (ket x) = ket y_copy :=
    eval_b2uCopy u a hua x ha0
  have hy_copy_a : ∀ k : Fin (2 ^ n), y_copy (a k) = decide (k.val = v) := fun k => by
    dsimp only [y_copy]
    have hex : ∃ k' : Fin (2 ^ n), a k' = a k := ⟨k, rfl⟩
    simp only [hex, ↓reduceDIte, a.injective (Classical.choose_spec hex), hu k]
    rfl
  have hfold_eval := eval_b2uFold a v y_copy hy_copy_a n le_rfl
  rw [List.take_of_length_le (by simp)] at hfold_eval
  set y_fold : Fin N → Bool := fun w =>
    if h : ∃ k : Fin (2 ^ n), a k = w then
      let kv := (Classical.choose h).val
      decide (kv ≤ v ∧ v < kv + foldBlockWidth n kv)
    else y_copy w
  have hprep_eval : Circuit.eval (b2uCopy u a hua ++ b2uFold a) (ket x) = ket y_fold := by
    rw [Circuit.eval_append, hcopy_eval]
    exact hfold_eval
  have hy_fold_b : ∀ i : Fin n, y_fold (b i) = x (b i) := fun i => by
    have hna : ¬∃ k : Fin (2 ^ n), a k = b i := fun ⟨k, hk⟩ => hba i k hk.symm
    simp [y_fold, y_copy, hna]
  have hy_fold_odd : ∀ (j : Fin n) (m : Fin (2 ^ (n - 1 - j.val))),
      y_fold (a ⟨(2 * m.val + 1) * 2 ^ j.val, b2uFold_bound1 j m⟩) =
        decide ((2 * m.val + 1) * 2 ^ j.val ≤ v ∧ v < (2 * m.val + 1) * 2 ^ j.val + 2 ^ j.val) := by
    intro j m
    dsimp only [y_fold]
    have hex : ∃ k : Fin (2 ^ n), a k = a ⟨(2 * m.val + 1) * 2 ^ j.val, b2uFold_bound1 j m⟩ :=
      ⟨_, rfl⟩
    simp only [hex, ↓reduceDIte, a.injective (Classical.choose_spec hex),
      foldBlockWidth_odd_mul j.isLt]
  have hparity_val : ∀ j : Fin n,
      listXor (b2uOddHeads a j) y_fold = x (b ⟨n - 1 - j.val, by omega⟩) := by
    intro j
    have htb : x (b ⟨n - 1 - j.val, by omega⟩) = v.testBit j.val := by
      have h1 := congrFun (natToBitString_bitStringToNat (x ∘ b)) ⟨n - 1 - j.val, by omega⟩
      rw [natToBitString_testBit] at h1
      simp only [Function.comp_apply] at h1
      have heq : n - 1 - (n - 1 - j.val) = j.val := by omega
      rw [heq] at h1
      exact h1.symm
    rw [htb]
    have hxor_uniq : ∀ (L : List (Fin (2 ^ (n - 1 - j.val)))), L.Nodup →
        (∀ m₁ ∈ L, ∀ m₂ ∈ L, m₁ ≠ m₂ →
          ¬(((2 * m₁.val + 1) * 2 ^ j.val ≤ v ∧ v < (2 * m₁.val + 1) * 2 ^ j.val + 2 ^ j.val) ∧
            ((2 * m₂.val + 1) * 2 ^ j.val ≤ v ∧ v < (2 * m₂.val + 1) * 2 ^ j.val + 2 ^ j.val))) →
        listXor (L.map fun m => a ⟨(2 * m.val + 1) * 2 ^ j.val, b2uFold_bound1 j m⟩) y_fold =
          decide (∃ m ∈ L, (2 * m.val + 1) * 2 ^ j.val ≤ v ∧
            v < (2 * m.val + 1) * 2 ^ j.val + 2 ^ j.val) := by
      intro L hnd_L hdisj_L
      induction L with
      | nil => simp [listXor_nil]
      | cons m ms ih =>
        rw [List.map_cons, listXor_cons, hy_fold_odd j m]
        have hnd' : ms.Nodup := (List.nodup_cons.mp hnd_L).2
        have hm_not : m ∉ ms := (List.nodup_cons.mp hnd_L).1
        rw [ih hnd' (fun m₁ h₁ m₂ h₂ => hdisj_L m₁ (by simp [h₁]) m₂ (by simp [h₂]))]
        by_cases hm : (2 * m.val + 1) * 2 ^ j.val ≤ v ∧
            v < (2 * m.val + 1) * 2 ^ j.val + 2 ^ j.val
        · have hms : ¬∃ m' ∈ ms, (2 * m'.val + 1) * 2 ^ j.val ≤ v ∧
              v < (2 * m'.val + 1) * 2 ^ j.val + 2 ^ j.val := by
            rintro ⟨m', hm', hrange⟩
            have hne : m ≠ m' := fun h => hm_not (h ▸ hm')
            exact hdisj_L m (by simp) m' (by simp [hm']) hne ⟨hm, hrange⟩
          simp [hm, hms]
        · have hiff : (∃ m' ∈ ms, (2 * m'.val + 1) * 2 ^ j.val ≤ v ∧
              v < (2 * m'.val + 1) * 2 ^ j.val + 2 ^ j.val) ↔
              (∃ m' ∈ m :: ms, (2 * m'.val + 1) * 2 ^ j.val ≤ v ∧
                v < (2 * m'.val + 1) * 2 ^ j.val + 2 ^ j.val) := by
            constructor
            · rintro ⟨m', hm', hr⟩; exact ⟨m', by simp [hm'], hr⟩
            · rintro ⟨m', hm', hr⟩
              rcases List.mem_cons.mp hm' with rfl | h'
              · exact absurd hr hm
              · exact ⟨m', h', hr⟩
          simp only [hm, decide_false, Bool.false_xor]
          exact decide_eq_decide.mpr hiff
    rw [b2uOddHeads, hxor_uniq (List.finRange _) (List.nodup_finRange _)]
    · rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      have hmod_bool : (v / 2 ^ j.val % 2 != 0) = decide (v / 2 ^ j.val % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ j.val) with h | h <;> simp [h]
      rw [hmod_bool]
      refine decide_eq_decide.mpr ?_
      constructor
      · rintro ⟨m, _, hlo, hhi⟩
        have hdiv : v / 2 ^ j.val = 2 * m.val + 1 := by
          apply Nat.div_eq_of_lt_le
          · simpa [mul_comm] using hlo
          · have : (2 * m.val + 1 + 1) * 2 ^ j.val = (2 * m.val + 1) * 2 ^ j.val + 2 ^ j.val := by
              ring
            linarith
        rw [hdiv]; omega
      · intro hodd
        have hq_lt : v / 2 ^ j.val < 2 ^ (n - j.val) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
          have : n - j.val + j.val = n := by omega
          rw [this]; exact hv
        have hm_lt : (v / 2 ^ j.val) / 2 < 2 ^ (n - 1 - j.val) := by
          have : 2 ^ (n - j.val) = 2 * 2 ^ (n - 1 - j.val) := by
            rw [← pow_succ']; congr 1; omega
          omega
        refine ⟨⟨(v / 2 ^ j.val) / 2, hm_lt⟩, List.mem_finRange _, ?_, ?_⟩
        · have hodd_eq : 2 * ((v / 2 ^ j.val) / 2) + 1 = v / 2 ^ j.val := by omega
          rw [hodd_eq]
          exact Nat.div_mul_le_self v (2 ^ j.val)
        · have hodd_eq : 2 * ((v / 2 ^ j.val) / 2) + 1 = v / 2 ^ j.val := by omega
          rw [hodd_eq]
          have hdm := Nat.div_add_mod v (2 ^ j.val)
          have hmod := Nat.mod_lt v (by positivity : 0 < 2 ^ j.val)
          linarith
    · intro m₁ _ m₂ _ hne ⟨⟨hlo1, hhi1⟩, ⟨hlo2, hhi2⟩⟩
      have hpos : 0 < 2 ^ j.val := by positivity
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have : (2 * m₁.val + 1) * 2 ^ j.val + 2 ^ j.val ≤ (2 * m₂.val + 1) * 2 ^ j.val := by
          nlinarith
        omega
      · have : (2 * m₂.val + 1) * 2 ^ j.val + 2 ^ j.val ≤ (2 * m₁.val + 1) * 2 ^ j.val := by
          nlinarith
        omega
  have hpar_eval : Circuit.eval (b2uParities b a hba) (ket y_fold) =
      ket (fun w => if ∃ i : Fin n, b i = w then false else y_fold w) := by
    suffices hgen : ∀ (js : List (Fin n)), js.Nodup →
        Circuit.eval (js.map fun j : Fin n =>
          parallelCnotCircuit (b2uOddHeads a j) (b ⟨n - 1 - j.val, by omega⟩)
            (b2uOddHeads_nodup b a hba j)).flatten (ket y_fold) =
          ket (fun w =>
            if ∃ j ∈ js, b ⟨n - 1 - j.val, by omega⟩ = w then false else y_fold w) by
      have hfull := hgen (List.finRange n) (List.nodup_finRange n)
      rw [b2uParities]
      convert hfull using 2
      funext w
      have hiff : (∃ i : Fin n, b i = w) ↔
          (∃ j ∈ List.finRange n, b ⟨n - 1 - j.val, by omega⟩ = w) := by
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨⟨n - 1 - i.val, by omega⟩, List.mem_finRange _, by
            congr 1; apply Fin.ext; simp; omega⟩
        · rintro ⟨j, _, rfl⟩; exact ⟨_, rfl⟩
      simp [hiff]
    intro js hnd_js
    induction js using List.reverseRecOn with
    | nil => simp
    | append_singleton js j ih =>
      have hnd' : js.Nodup := (List.nodup_append.mp hnd_js).1
      have hj_not : j ∉ js := fun hm => (List.nodup_append.mp hnd_js).2.2 j hm j (by simp) rfl
      rw [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
        Circuit.eval_append, ih hnd',
        actsClassically_apply (actsClassically_parallelCnotCircuit _ _ _)]
      have hcongr_xor : listXor (b2uOddHeads a j)
          (fun w => if ∃ j' ∈ js, b ⟨n - 1 - j'.val, by omega⟩ = w then false else y_fold w) =
          listXor (b2uOddHeads a j) y_fold := by
        have hcongr : ∀ (l : List (Fin N)) (f g : Fin N → Bool),
            (∀ w ∈ l, f w = g w) → listXor l f = listXor l g := by
          intro l f g hfg
          induction l with
          | nil => rw [listXor_nil, listXor_nil]
          | cons u us ih =>
            rw [listXor_cons, listXor_cons, hfg u (by simp), ih fun w hw => hfg w (by simp [hw])]
        apply hcongr
        intro w hw
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hw
        have hnb : ¬∃ j' ∈ js, b ⟨n - 1 - j'.val, by omega⟩ =
            a ⟨(2 * m.val + 1) * 2 ^ j.val, b2uFold_bound1 j m⟩ :=
          fun ⟨_, _, hj'⟩ => hba _ _ hj'
        simp [hnb]
      rw [hcongr_xor, hparity_val j]
      have hnot_b : ¬∃ j' ∈ js, b ⟨n - 1 - j'.val, by omega⟩ = b ⟨n - 1 - j.val, by omega⟩ := by
        rintro ⟨j', hj', heq⟩
        have hval := congrArg Fin.val (b.injective heq)
        exact hj_not ((Fin.ext (by simp at hval; omega) : j' = j) ▸ hj')
      congr 1; funext w
      by_cases hwb : w = b ⟨n - 1 - j.val, by omega⟩
      · subst hwb
        have hex : ∃ j' ∈ js ++ [j], b ⟨n - 1 - j'.val, by omega⟩ = b ⟨n - 1 - j.val, by omega⟩ :=
          ⟨j, by simp, rfl⟩
        simp only [Function.update_self, hnot_b, hex, ↓reduceIte, hy_fold_b, Bool.xor_self]
      · rw [Function.update_of_ne hwb]
        have hiff : (∃ j' ∈ js, b ⟨n - 1 - j'.val, by omega⟩ = w) ↔
            (∃ j' ∈ js ++ [j], b ⟨n - 1 - j'.val, by omega⟩ = w) := by
          constructor
          · rintro ⟨j', hj', h⟩; exact ⟨j', List.mem_append_left _ hj', h⟩
          · rintro ⟨j', hj', h⟩
            rcases List.mem_append.mp hj' with h1 | h2
            · exact ⟨j', h1, h⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hwb
        by_cases h1 : ∃ j' ∈ js, b ⟨n - 1 - j'.val, by omega⟩ = w
        · simp only [h1, hiff.mp h1, ↓reduceIte]
        · have h2 := mt hiff.mpr h1
          simp only [h1, h2, ↓reduceIte]
  let S : Finset (Fin N) := (Finset.univ.image u) ∪ (Finset.univ.image a)
  have hS : ∀ w, CircuitTouches (b2uCopy u a hua ++ b2uFold a) w → w ∈ S := fun w hw => by
    rcases (circuitTouches_append _ _ w).mp hw with hc | hf
    · rcases (b2uCopy_props u a hua).2.1 w hc with ⟨i, rfl⟩ | ⟨k, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ k))
    · rw [b2uFold, circuitTouches_flatten] at hf
      obtain ⟨C, hC, hwC⟩ := hf; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
      obtain ⟨k, rfl⟩ := (b2uFoldLevel_props a j).2.1 w hwC
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ k))
  have hagree : ∀ w ∈ S,
      (if ∃ i : Fin n, b i = w then false else y_fold w) = y_fold w := fun w hw => by
    have hnb : ¬∃ i : Fin n, b i = w := by
      rintro ⟨i, rfl⟩
      rcases Finset.mem_union.mp hw with hu' | ha'
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hu'; exact hub k i hk
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ha'; exact hba i k hk.symm
    simp [hnb]
  have hdag := eval_dagger_of_agree_on_set hS hprep_eval hagree
  rw [b2uStepB, Circuit.eval_append, Circuit.eval_append, hprep_eval, hpar_eval, hdag]
  congr 1; funext w
  by_cases hwS : w ∈ S
  · have hnb : ¬∃ i : Fin n, b i = w := by
      rintro ⟨i, rfl⟩
      rcases Finset.mem_union.mp hwS with hu' | ha'
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hu'; exact hub k i hk
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ha'; exact hba i k hk.symm
    simp [hwS, hnb]
  · have hna : ¬∃ k : Fin (2 ^ n), a k = w := fun ⟨k, hk⟩ =>
      hwS (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩))
    simp [hwS, y_fold, y_copy, hna]

/-- Wire-parametric binary-to-unary circuit on disjoint registers `u` (`2^n` qubits), `b` (`n`
qubits), and `a` (`2^n` clean ancillas). -/
noncomputable def binaryToUnaryOn {N n : ℕ}
    (u : Fin (2 ^ n) ↪ Fin N) (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hua : ∀ i j, u i ≠ a j) (hba : ∀ i j, b i ≠ a j) : Circuit N :=
  b2uStepA u b a hua hba ++ b2uStepB u b a hua hba

/-- Wire-parametric unary-to-binary circuit (`Lemma 4`, `lemma:unary2binary2`, `main.tex:257-263`):
maps `|e_i⟩_u |0^n⟩_b |0^{2^n}⟩_a ↦ |0^{2^n}⟩_u |natToBitString n i⟩_b |0^{2^n}⟩_a` in size
`≤ 100 * 2^n` and depth `≤ 100 * n + 4`. -/
noncomputable def unaryToBinaryOn {N n : ℕ}
    (u : Fin (2 ^ n) ↪ Fin N) (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hua : ∀ i j, u i ≠ a j) (hba : ∀ i j, b i ≠ a j) : Circuit N :=
  dagger (binaryToUnaryOn u b a hua hba)

theorem unaryToBinaryOn_props {N n : ℕ}
    (u : Fin (2 ^ n) ↪ Fin N) (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hua : ∀ i j, u i ≠ a j) (hba : ∀ i j, b i ≠ a j) :
    IsElementary (unaryToBinaryOn u b a hua hba) ∧
    (∀ w, CircuitTouches (unaryToBinaryOn u b a hua hba) w →
      (∃ i, u i = w) ∨ (∃ i, b i = w) ∨ (∃ i, a i = w)) ∧
    circuitSize (unaryToBinaryOn u b a hua hba) ≤ 100 * 2 ^ n ∧
    circuitDepth (unaryToBinaryOn u b a hua hba) ≤ 100 * n + 4 := by
  have hA := b2uStepA_props u b a hua hba
  have hB := b2uStepB_props u b a hua hba
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isElementary_dagger (isElementary_append.mpr ⟨hA.1, hB.1⟩)
  · intro w hw
    rw [unaryToBinaryOn, circuitTouches_dagger] at hw
    rcases (circuitTouches_append _ _ w).mp hw with hwA | hwB
    · exact hA.2.1 w hwA
    · exact hB.2.1 w hwB
  · simp only [unaryToBinaryOn, binaryToUnaryOn, circuitSize_dagger, circuitSize_append]
    omega
  · rw [unaryToBinaryOn, binaryToUnaryOn, circuitDepth_dagger]
    exact le_trans (circuitDepth_append_le _ _) (by omega)

theorem eval_unaryToBinaryOn {N n : ℕ}
    (u : Fin (2 ^ n) ↪ Fin N) (b : Fin n ↪ Fin N) (a : Fin (2 ^ n) ↪ Fin N)
    (hub : ∀ i j, u i ≠ b j) (hua : ∀ i j, u i ≠ a j) (hba : ∀ i j, b i ≠ a j)
    (x : Fin N → Bool) (idx : ℕ) (hidx : idx < 2 ^ n)
    (hu : ∀ k : Fin (2 ^ n), x (u k) = decide (k.val = idx))
    (hb : ∀ i : Fin n, x (b i) = false)
    (ha : ∀ k : Fin (2 ^ n), x (a k) = false) :
    Circuit.eval (unaryToBinaryOn u b a hua hba) (ket x) =
      ket (fun w =>
        if h : ∃ i : Fin n, b i = w then natToBitString n idx (Classical.choose h)
        else if ∃ k : Fin (2 ^ n), u k = w then false
        else x w) := by
  let x_bin : Fin N → Bool := fun w =>
    if h : ∃ i : Fin n, b i = w then natToBitString n idx (Classical.choose h)
    else if ∃ k : Fin (2 ^ n), u k = w then false
    else x w
  have hx_bin_b : x_bin ∘ b = natToBitString n idx := by
    funext i
    dsimp only [Function.comp_apply, x_bin]
    have hex : ∃ i' : Fin n, b i' = b i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte, b.injective (Classical.choose_spec hex)]
  have hx_bin_val : bitStringToNat (x_bin ∘ b) = idx := by
    rw [hx_bin_b, bitStringToNat_natToBitString hidx]
  have hx_bin_u : ∀ k, x_bin (u k) = false := fun k => by
    dsimp only [x_bin]
    have hnb : ¬∃ i : Fin n, b i = u k := fun ⟨i, hi⟩ => hub k i hi.symm
    simp only [hnb, ↓reduceDIte]
    have hex : ∃ k' : Fin (2 ^ n), u k' = u k := ⟨k, rfl⟩
    simp only [hex, ↓reduceIte]
  have hx_bin_a : ∀ k, x_bin (a k) = false := fun k => by
    dsimp only [x_bin]
    have hnb : ¬∃ i : Fin n, b i = a k := fun ⟨i, hi⟩ => hba i k hi
    have hnu : ¬∃ k' : Fin (2 ^ n), u k' = a k := fun ⟨k', hk'⟩ => hua k' k hk'
    simp [hnb, hnu, ha k]
  have hfwd : Circuit.eval (binaryToUnaryOn u b a hua hba) (ket x_bin) = ket x := by
    rw [binaryToUnaryOn, Circuit.eval_append,
      eval_b2uStepA u b a hub hua hba x_bin hx_bin_u hx_bin_a]
    set x_mid : Fin N → Bool := fun w =>
      if h : ∃ k : Fin (2 ^ n), u k = w then
        decide ((Classical.choose h).val = bitStringToNat (x_bin ∘ b))
      else x_bin w
    have hmid_b : x_mid ∘ b = x_bin ∘ b := by
      funext i; dsimp only [Function.comp_apply, x_mid]
      have hnu : ¬∃ k : Fin (2 ^ n), u k = b i := fun ⟨k, hk⟩ => hub k i hk
      simp [hnu]
    have hmid_u : ∀ k, x_mid (u k) = decide (k.val = bitStringToNat (x_mid ∘ b)) := fun k => by
      rw [hmid_b]
      dsimp only [x_mid]
      have hex : ∃ k' : Fin (2 ^ n), u k' = u k := ⟨k, rfl⟩
      simp only [hex, ↓reduceDIte, u.injective (Classical.choose_spec hex)]
    have hmid_a : ∀ k, x_mid (a k) = false := fun k => by
      dsimp only [x_mid]
      have hnu : ¬∃ k' : Fin (2 ^ n), u k' = a k := fun ⟨k', hk'⟩ => hua k' k hk'
      simp [hnu, hx_bin_a k]
    rw [eval_b2uStepB u b a hub hua hba x_mid hmid_u hmid_a]
    congr 1; funext w
    by_cases hwb : ∃ i : Fin n, b i = w
    · obtain ⟨i, rfl⟩ := hwb
      simp [hb i]
    · simp only [hwb, ↓reduceIte]
      dsimp only [x_mid]
      by_cases hwu : ∃ k : Fin (2 ^ n), u k = w
      · obtain ⟨k, rfl⟩ := hwu
        have hex : ∃ k' : Fin (2 ^ n), u k' = u k := ⟨k, rfl⟩
        simp only [hex, ↓reduceDIte, u.injective (Classical.choose_spec hex), hx_bin_val, hu k]
      · simp [hwu, x_bin, hwb]
  rw [unaryToBinaryOn, ← hfwd, eval_dagger_eval]

/-- **Lemma 4** (`lemma:unary2binary2`, `main.tex:257-263`): there exists an elementary circuit on
`2^n + n + 2^{n+1}` qubits (using `2^{n+1}` clean ancillas, size `≤ 100 * 2^n`, depth
`≤ 100 * n + 4`) mapping `|e_i⟩_{2^n} |0⟩_n |0⟩_{2^{n+1}} ↦ |0^{2^n}⟩_{2^n} |i⟩_n |0⟩_{2^{n+1}}`
for all `0 ≤ i < 2^n`. -/
theorem unaryToBinary_exists (n : ℕ) :
    ∃ C : Circuit (2 ^ n + n + 2 ^ (n + 1)),
      IsElementary C ∧
      circuitSize C ≤ 100 * 2 ^ n ∧
      circuitDepth C ≤ 100 * n + 4 ∧
      ∀ i : ℕ, i < 2 ^ n →
        Circuit.eval C (ket (fun q : Fin (2 ^ n + n + 2 ^ (n + 1)) =>
            if q.val < 2 ^ n then decide (q.val = i) else false)) =
          ket (fun q : Fin (2 ^ n + n + 2 ^ (n + 1)) =>
            if h : 2 ^ n ≤ q.val ∧ q.val < 2 ^ n + n then
              natToBitString n i ⟨q.val - 2 ^ n, by omega⟩
            else false) := by
  let N := 2 ^ n + n + 2 ^ (n + 1)
  have h2n : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
  let u : Fin (2 ^ n) ↪ Fin N := blockEmb 0 (by omega)
  let b : Fin n ↪ Fin N := blockEmb (2 ^ n) (by omega)
  let a : Fin (2 ^ n) ↪ Fin N := blockEmb (2 ^ n + n) (by omega)
  have hu_val : ∀ k : Fin (2 ^ n), (u k).val = k.val := fun k => by
    simpa using blockEmb_val 0 (by omega : 0 + 2 ^ n ≤ N) k
  have hb_val : ∀ j : Fin n, (b j).val = j.val + 2 ^ n := fun j =>
    blockEmb_val (2 ^ n) (by omega) j
  have ha_val : ∀ k : Fin (2 ^ n), (a k).val = k.val + (2 ^ n + n) := fun k =>
    blockEmb_val (2 ^ n + n) (by omega) k
  have hub : ∀ x y, u x ≠ b y := fun x y h => by
    have := congrArg Fin.val h; rw [hu_val, hb_val] at this; omega
  have hua : ∀ x y, u x ≠ a y := fun x y h => by
    have := congrArg Fin.val h; rw [hu_val, ha_val] at this; omega
  have hba : ∀ x y, b x ≠ a y := fun x y h => by
    have := congrArg Fin.val h; rw [hb_val, ha_val] at this; omega
  have hprops := unaryToBinaryOn_props u b a hua hba
  refine ⟨unaryToBinaryOn u b a hua hba, hprops.1, hprops.2.2.1, hprops.2.2.2, ?_⟩
  intro i hi
  rw [eval_unaryToBinaryOn u b a hub hua hba _ i hi
    (fun k => by rw [hu_val]; simp [k.isLt])
    (fun j => by rw [hb_val]; simp)
    (fun k => by rw [ha_val]; simp only [ite_eq_right_iff]; omega)]
  congr 1; funext q
  by_cases hqb : 2 ^ n ≤ q.val ∧ q.val < 2 ^ n + n
  · have hex : ∃ j : Fin n, b j = q :=
      ⟨⟨q.val - 2 ^ n, by omega⟩, Fin.ext (by rw [hb_val]; simp; omega)⟩
    simp only [hex, hqb, and_self, ↓reduceDIte]
    have hch : Classical.choose hex = ⟨q.val - 2 ^ n, by omega⟩ := by
      have hspec := congrArg Fin.val (Classical.choose_spec hex)
      rw [hb_val] at hspec
      exact Fin.ext (by simp; omega)
    rw [hch]
  · have hnb : ¬∃ j : Fin n, b j = q := by
      rintro ⟨j, hj⟩
      have hval := congrArg Fin.val hj
      rw [hb_val] at hval
      exact hqb ⟨by omega, by omega⟩
    simp only [hnb, hqb, ↓reduceDIte]
    by_cases hqu : q.val < 2 ^ n
    · have hexu : ∃ k : Fin (2 ^ n), u k = q :=
        ⟨⟨q.val, hqu⟩, Fin.ext (by rw [hu_val])⟩
      simp [hexu]
    · have hnu : ¬∃ k : Fin (2 ^ n), u k = q := by
        rintro ⟨k, hk⟩
        have hval := congrArg Fin.val hk
        rw [hu_val] at hval
        exact hqu (by omega)
      simp [hnu, hqu]

end Papers.arxiv_2506_16964
