module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01152.GeneratingFunctions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path Decompositions for Ascent-Weighted Nonnegative Lattice Paths

This module extracts the inductive path-decomposition machinery used in the proof of the Master
Functional Equation of Jun Yan's *Lattice paths enumerations weighted by
ascent lengths* (`arXiv:2501.01152`):

- **Height-shifted nonnegative paths (`weightedPathFrom`)**: nonnegative paths starting at height
  `h` and ending on the $x$-axis at `(n, 0)`, together with the identity equating their generating
  series to $P(x) (W(x) P(x))^h$.
- **First-drop decomposition (`splitFirstDrop`)**: splitting a path at the first step that drops
  strictly below a threshold altitude `y`.
- **Maximal leading $\mathcal{U}$-prefix decomposition (`splitLeadingU`, `stepBox`, `uPaths`,
  `uPathsUpTo`)**: splitting any path into a maximal leading prefix of $\mathcal{U}$-steps and
  the remaining suffix, plus finite-box truncation identities relating the weight series $F$ to
  sums over leading $\mathcal{U}$-blocks.

## Main declarations

- `Papers.arxiv_2501_01152.weightedPathFrom`,
  `Papers.arxiv_2501_01152.stepWeight`: height-`h` weighted path sums and extended weight function
  $f(0) = 1$, $f(\ell)$ for $\ell \ge 1$.
- `Papers.arxiv_2501_01152.splitFirstDrop`,
  `Papers.arxiv_2501_01152.coeff_pow_weightedPathFrom`: first excursion drop below altitude `y`
  and the generating series identity for `weightedPathFrom`.
- `Papers.arxiv_2501_01152.splitLeadingU`, `Papers.arxiv_2501_01152.stepBox`,
  `Papers.arxiv_2501_01152.uPaths`, `Papers.arxiv_2501_01152.uPathsUpTo`,
  `Papers.arxiv_2501_01152.sum_uPathsUpTo_eq`: maximal leading $\mathcal{U}$-block splitting
  and finite truncation sum identity.

## Source correspondence

- `main.tex`, Section 2, proof of `\label{thm:master}` (lines
  80–99): path decomposition lemmas supporting `master_functional_equation_ring`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped PowerSeries

section PathHelpers

/-- Sum of ascent-length weights over nonnegative paths in `allowedStepSet` from `(0, h)` to
`(n, 0)`. -/
noncomputable def weightedPathFrom {I J K R : Type*} [CommRing R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (f : ℕ+ → R) (h n : ℕ) : R :=
  ∑ P ∈ nonnegLatticePathFinset (finite_nonnegLatticePathSet_allowed_from rU sU rV sV rW h n),
    ((ascentLengths (stepSetU rU sU) P).map f).prod

/-- Explicit unfolding of `weightedPathFrom`. -/
theorem weightedPathFrom_def {I J K R : Type*} [CommRing R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (f : ℕ+ → R) (h n : ℕ) :
    weightedPathFrom rU sU rV sV rW f h n =
      ∑ P ∈ nonnegLatticePathFinset
          (finite_nonnegLatticePathSet_allowed_from rU sU rV sV rW h n),
        ((ascentLengths (stepSetU rU sU) P).map f).prod := by
  rfl

@[simp, grind =]
theorem weightedPathFrom_zero {I J K R : Type*} [CommRing R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (f : ℕ+ → R) (n : ℕ) :
    weightedPathFrom rU sU rV sV rW f 0 n = weightedPathSum rU sU rV sV rW f n := by
  rw [weightedPathFrom_def, weightedPathSum_def, allowedPathFinset_def]

/-- Total weight associated with a leading ascent block of length `ℓ : ℕ`, equal to `1` at
`ℓ = 0` and `f ℓ` for `ℓ ≥ 1`. -/
def stepWeight {R : Type*} [CommRing R] (f : ℕ+ → R) (ℓ : ℕ) : R :=
  if hℓ : ℓ = 0 then 1 else f ⟨ℓ, Nat.pos_of_ne_zero hℓ⟩

/-- Explicit unfolding of `stepWeight`. -/
theorem stepWeight_def {R : Type*} [CommRing R] (f : ℕ+ → R) (ℓ : ℕ) :
    stepWeight f ℓ = if hℓ : ℓ = 0 then 1 else f ⟨ℓ, Nat.pos_of_ne_zero hℓ⟩ := by
  rfl

@[simp, grind =]
theorem stepWeight_zero {R : Type*} [CommRing R] (f : ℕ+ → R) : stepWeight f 0 = 1 := by
  simp [stepWeight_def]

@[simp, grind =]
theorem stepWeight_succ {R : Type*} [CommRing R] (f : ℕ+ → R) (n : ℕ) :
    stepWeight f (n + 1) = f ⟨n + 1, Nat.succ_pos n⟩ := by
  simp [stepWeight_def]

/-- The `ℓ`-th coefficient of `weightSeries f` equals `stepWeight f ℓ`. -/
theorem coeff_weightSeries_eq_stepWeight {R : Type*} [CommRing R] (f : ℕ+ → R) (ℓ : ℕ) :
    PowerSeries.coeff ℓ (weightSeries f) = stepWeight f ℓ := by
  cases ℓ <;> simp

/-- For a path consisting solely of `U`-steps, the product of ascent-block weights equals
`stepWeight f L.length`. -/
theorem prod_map_ascentLengths_all_U {R : Type*} [CommRing R] (f : ℕ+ → R)
    {U : Set (ℤ × ℤ)} {L : List (ℤ × ℤ)} (hL : ∀ s ∈ L, s ∈ U) :
    ((ascentLengths U L).map f).prod = stepWeight f L.length := by
  by_cases hne : L = []
  · subst hne; simp
  · rw [ascentLengths_all_true hL hne, List.map_singleton, List.prod_singleton]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (List.length_pos_of_ne_nil hne))
    simp [hm, Nat.toPNat]

/-- The length of an allowed path is bounded by its net horizontal displacement. -/
theorem length_le_fst_diff {I J K : Type*} (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) {start : ℤ × ℤ} {P : List (ℤ × ℤ)}
    (hP : ∀ s ∈ P, s ∈ allowedStepSet rU sU rV sV rW) :
    (P.length : ℤ) ≤ (pathEnd start P).1 - start.1 := by
  have h := length_le_weight_of_forall_pos 1 0
    (fun s hs ↦ by simpa using (allowedStepSet_bounds rU sU rV sV rW hs).1) hP (start := start)
  simpa using h

/-- Every prefix of a path whose steps all have nonnegative vertical displacement ends at a
nonnegative vertical coordinate. -/
theorem pathEnd_snd_nonneg_of_all_nonneg {S : Set (ℤ × ℤ)}
    (hS : ∀ s ∈ S, 0 ≤ s.2) {L : List (ℤ × ℤ)} (hL : ∀ s ∈ L, s ∈ S) :
    ∀ R, R <+: L → 0 ≤ (pathEnd (0, 0) R).2 := by
  intro R hR
  have hRs : ∀ s ∈ R, 0 ≤ s.2 := fun s hs ↦ hS s (hL s (hR.mem hs))
  rw [pathEnd_eq_sum, zero_add]
  clear hL hR L
  induction R with
  | nil => simp
  | cons s ss ih =>
    have hs := hRs s (by simp)
    have hih := ih fun t ht ↦ hRs t (by simp [ht])
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Endpoint and step-coordinate bounds for a list of steps in `stepSetU rU sU`. -/
theorem pathEnd_coord_nonneg_of_U {I : Type*} {rU : I → ℕ+} {sU : I → ℕ}
    {L : List (ℤ × ℤ)} (hL : ∀ s ∈ L, s ∈ stepSetU rU sU) :
    0 ≤ (pathEnd (0, 0) L).1 ∧ 0 ≤ (pathEnd (0, 0) L).2 ∧
      ∀ s ∈ L, 1 ≤ s.1 ∧ s.1 ≤ (pathEnd (0, 0) L).1 ∧
        0 ≤ s.2 ∧ s.2 ≤ (pathEnd (0, 0) L).2 := by
  have hsum_nonneg : ∀ (M : List (ℤ × ℤ)), (∀ s ∈ M, s ∈ stepSetU rU sU) →
      0 ≤ (M.map Prod.fst).sum ∧ 0 ≤ (M.map Prod.snd).sum := by
    intro M hM
    induction M with
    | nil => simp
    | cons a as ih =>
      have ha := stepSetU_bounds (hM a (by simp))
      have hih := ih fun t ht ↦ hM t (by simp [ht])
      simp only [List.map_cons, List.sum_cons]
      exact ⟨by omega, by omega⟩
  obtain ⟨h1, h2⟩ := hsum_nonneg L hL
  rw [pathEnd_eq_sum, zero_add, zero_add]
  refine ⟨h1, h2, fun s hs ↦ ?_⟩
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hs
  have h1' := hsum_nonneg L₁ fun t ht ↦ hL t (by simp [ht])
  have h2' := hsum_nonneg L₂ fun t ht ↦ hL t (by simp [ht])
  have hs' := stepSetU_bounds (hL s (by simp))
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  exact ⟨hs'.1, by omega, hs'.2, by omega⟩

/-- Translating a nonnegative lattice path vertically by `h : ℕ` preserves nonnegativity. -/
theorem isNonnegLatticePath_translate_snd_nonneg {S : Set (ℤ × ℤ)} {a : ℤ} {h : ℕ}
    {A : List (ℤ × ℤ)} (hA : IsNonnegLatticePath S (0, 0) (a, 0) A) :
    IsNonnegLatticePath S (0, (h : ℤ)) (a, (h : ℤ)) A := by
  rw [isNonnegLatticePath_iff]
  refine ⟨fun s hs ↦ hA.step_mem hs, ?_, fun R hR ↦ ?_⟩
  · have htr := pathEnd_translate (0, 0) (0, (h : ℤ)) A
    simp only [zero_add] at htr
    rw [htr, hA.pathEnd_eq]
    simp
  · have htr := congrArg Prod.snd (pathEnd_translate (0, 0) (0, (h : ℤ)) R)
    simp only [zero_add] at htr
    have := hA.prefix_nonneg hR
    omega

/-- A single allowed step whose start and end altitudes are nonnegative forms a nonnegative
lattice path. -/
theorem isNonnegLatticePath_single {S : Set (ℤ × ℤ)} {s x₀ : ℤ × ℤ}
    (hs : s ∈ S) (h0 : 0 ≤ x₀.2) (h1 : 0 ≤ x₀.2 + s.2) :
    IsNonnegLatticePath S x₀ (x₀.1 + s.1, x₀.2 + s.2) [s] := by
  rw [isNonnegLatticePath_iff]
  refine ⟨fun t ht ↦ by rw [List.mem_singleton.mp ht]; exact hs, pathEnd_singleton x₀ s,
    fun R hR ↦ ?_⟩
  obtain ⟨T, hT⟩ := hR
  rcases R with _ | ⟨a, _ | ⟨b, R'⟩⟩
  · simpa using h0
  · have ha : a = s := by simpa using congrArg List.head? hT
    simpa [ha, pathEnd_singleton] using h1
  · exfalso; have hlen := congrArg List.length hT; simp at hlen

/-- Concatenating a prefix path `A`, an intermediate step `s`, and a height-shifted suffix `B`
produces a nonnegative path ending on the $x$-axis. -/
theorem isNonnegLatticePath_append_cons {S : Set (ℤ × ℤ)}
    {xA yA : ℤ} {hB b : ℕ} {A B : List (ℤ × ℤ)} {s : ℤ × ℤ}
    (hA : IsNonnegLatticePath S (0, 0) (xA, yA) A) (hs : s ∈ S) (hys : yA + s.2 = (hB : ℤ))
    (hyA : 0 ≤ yA) (hB_path : IsNonnegLatticePath S (0, (hB : ℤ)) ((b : ℤ), 0) B) :
    IsNonnegLatticePath S (0, 0) (xA + s.1 + (b : ℤ), 0) (A ++ s :: B) := by
  have hs_path := isNonnegLatticePath_single (x₀ := (xA, yA)) hs hyA (by omega)
  rw [hys] at hs_path
  have hB_shift :=
    (isNonnegLatticePath_translate_fst (S := S) (0, (hB : ℤ)) ((b : ℤ), 0) (xA + s.1) B).mpr
      hB_path
  rw [zero_add, add_comm (b : ℤ) (xA + s.1)] at hB_shift
  simpa [List.append_assoc] using (hA.append hs_path).append hB_shift

/-- A nonnegative allowed path from `(0, h)` to `(b, 0)` has length in `[h, b]`. -/
theorem allowed_from_bounds {I J K : Type*} (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) {h b : ℕ} {B : List (ℤ × ℤ)}
    (hB : IsNonnegLatticePath (allowedStepSet rU sU rV sV rW) (0, (h : ℤ)) ((b : ℤ), 0) B) :
    h ≤ B.length ∧ B.length ≤ b := by
  have h1 := length_le_fst_diff rU sU rV sV rW hB.1 (start := (0, (h : ℤ)))
  rw [hB.pathEnd_eq] at h1
  have hend := hB.pathEnd_eq
  rw [pathEnd_eq_sum, zero_add] at hend
  have h2 : -(B.length : ℤ) ≤ (B.map Prod.snd).sum := by
    have hmem := hB.1
    clear hend h1 hB
    induction B with
    | nil => simp
    | cons s ss ih =>
      have hs := (allowedStepSet_bounds rU sU rV sV rW (hmem s (by simp))).2
      have hih := ih fun t ht ↦ hmem t (by simp [ht])
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
      omega
  have hsnd := congrArg Prod.snd hend
  dsimp only at hsnd
  omega

/-- Extracting the shifted nonnegative suffix path `B` from a decomposition `Q = L ++ s :: B`. -/
theorem tail_isNonnegLatticePath_of_append_cons {I J K : Type*}
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    {n h₀ : ℕ} {Q L B : List (ℤ × ℤ)} {s : ℤ × ℤ} {xL yL : ℤ}
    (hQ : IsNonnegLatticePath (allowedStepSet rU sU rV sV rW) (0, (h₀ : ℤ)) ((n : ℤ), 0) Q)
    (hQL : Q = L ++ s :: B) (hLend : pathEnd (0, (h₀ : ℤ)) L = (xL, yL))
    (hx : 0 ≤ xL + s.1) (hy : 0 ≤ yL + s.2) :
    (xL + s.1).toNat ≤ n ∧ (yL + s.2).toNat ≤ n - (xL + s.1).toNat ∧
      IsNonnegLatticePath (allowedStepSet rU sU rV sV rW)
        (0, ((yL + s.2).toNat : ℤ)) (((n - (xL + s.1).toNat : ℕ) : ℤ), 0) B := by
  let x' := (xL + s.1).toNat
  let y' := (yL + s.2).toNat
  have hx' : (x' : ℤ) = xL + s.1 := Int.toNat_of_nonneg hx
  have hy' : (y' : ℤ) = yL + s.2 := Int.toNat_of_nonneg hy
  have hB_end := hQ.pathEnd_eq
  rw [hQL, pathEnd_append, hLend, pathEnd_cons, ← hx', ← hy'] at hB_end
  have hlenB := length_le_fst_diff rU sU rV sV rW (P := B)
    (fun t ht ↦ hQ.step_mem
      (by rw [hQL]; exact List.mem_append_right L (List.mem_cons_of_mem s ht)))
    (start := ((x' : ℤ), (y' : ℤ)))
  rw [hB_end] at hlenB
  have hxn : x' ≤ n := by omega
  have hB_path :
      IsNonnegLatticePath (allowedStepSet rU sU rV sV rW) (0, (y' : ℤ))
        (((n - x' : ℕ) : ℤ), 0) B := by
    rw [← isNonnegLatticePath_translate_fst (0, (y' : ℤ)) (((n - x' : ℕ) : ℤ), 0) (x' : ℤ) B,
      zero_add, isNonnegLatticePath_iff]
    refine ⟨fun t ht ↦ hQ.step_mem
      (by rw [hQL]; exact List.mem_append_right L (List.mem_cons_of_mem s ht)), ?_, fun R hR ↦ ?_⟩
    · rw [hB_end, Nat.cast_sub hxn]
      exact Prod.ext (by dsimp only; omega) rfl
    · obtain ⟨T, hT⟩ := hR
      have hpref := hQ.prefix_nonneg (Q := L ++ s :: R)
        ⟨T, by rw [hQL, ← hT]; simp [List.append_assoc]⟩
      rwa [pathEnd_append, hLend, pathEnd_cons, ← hx', ← hy'] at hpref
  obtain ⟨hyB, hBn⟩ := allowed_from_bounds rU sU rV sV rW hB_path
  exact ⟨hxn, by omega, hB_path⟩

/-! #### Splitting at the first altitude drop below `y` -/

/-- Splits a path starting at `start` at the first step reaching altitude strictly below `y`. -/
def splitFirstDrop (y : ℤ) (start : ℤ × ℤ) :
    List (ℤ × ℤ) → Option (List (ℤ × ℤ) × (ℤ × ℤ) × List (ℤ × ℤ))
  | [] => none
  | s :: ss =>
    if start.2 + s.2 < y then some ([], s, ss)
    else match splitFirstDrop y (start.1 + s.1, start.2 + s.2) ss with
      | none => none
      | some (A, w, B) => some (s :: A, w, B)

/-- Explicit unfolding of `splitFirstDrop` on `[]`. -/
theorem splitFirstDrop_nil (y : ℤ) (start : ℤ × ℤ) : splitFirstDrop y start [] = none := by rfl

/-- Explicit unfolding of `splitFirstDrop` on `s :: ss`. -/
theorem splitFirstDrop_cons (y : ℤ) (start s : ℤ × ℤ) (ss : List (ℤ × ℤ)) :
    splitFirstDrop y start (s :: ss) =
      if start.2 + s.2 < y then some ([], s, ss)
      else match splitFirstDrop y (start.1 + s.1, start.2 + s.2) ss with
        | none => none
        | some (A, w, B) => some (s :: A, w, B) := by rfl

/-- If `start.2 ≥ y` and `(pathEnd start Q).2 < y`, then `splitFirstDrop y start Q` succeeds. -/
theorem splitFirstDrop_eq_some_of_lt (y : ℤ) {start : ℤ × ℤ} {Q : List (ℤ × ℤ)}
    (h0 : y ≤ start.2) (hend : (pathEnd start Q).2 < y) :
    ∃ A w B, splitFirstDrop y start Q = some (A, w, B) := by
  induction Q generalizing start with
  | nil => rw [pathEnd_nil] at hend; omega
  | cons s ss ih =>
    rw [splitFirstDrop_cons]
    by_cases hlt : start.2 + s.2 < y
    · exact ⟨[], s, ss, by simp [hlt]⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      rw [pathEnd_cons] at hend
      obtain ⟨A, w, B, hsp⟩ := ih (by omega) hend
      exact ⟨s :: A, w, B, by rw [hsp]⟩

/-- Specification of `splitFirstDrop`: `Q = A ++ w :: B`, every prefix of `A` stays at altitude
`≥ y`, and `w` drops strictly below `y`. -/
theorem splitFirstDrop_spec (y : ℤ) {start : ℤ × ℤ} {Q A B : List (ℤ × ℤ)} {w : ℤ × ℤ}
    (h0 : y ≤ start.2) (hsp : splitFirstDrop y start Q = some (A, w, B)) :
    Q = A ++ w :: B ∧ (∀ R, R <+: A → y ≤ (pathEnd start R).2) ∧
      (pathEnd start A).2 + w.2 < y := by
  induction Q generalizing start A with
  | nil => simp [splitFirstDrop_nil] at hsp
  | cons s ss ih =>
    rw [splitFirstDrop_cons] at hsp
    split_ifs at hsp with hlt
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, fun R hR ↦ by rw [List.prefix_nil.mp hR, pathEnd_nil]; exact h0, hlt⟩
    · cases hrec : splitFirstDrop y (start.1 + s.1, start.2 + s.2) ss with
      | none => rw [hrec] at hsp; simp at hsp
      | some res =>
        rcases res with ⟨A', w', B'⟩
        rw [hrec] at hsp
        simp only [Option.some.injEq, Prod.mk.injEq] at hsp
        rcases hsp with ⟨rfl, rfl, rfl⟩
        obtain ⟨hQ', hpref', hlt'⟩ := ih (by omega) hrec
        refine ⟨by simp [hQ'], fun R hR ↦ ?_, by simpa [pathEnd_cons] using hlt'⟩
        rcases R with _ | ⟨t, R'⟩
        · simpa using h0
        · rw [List.cons_prefix_cons] at hR; rw [hR.1, pathEnd_cons]; exact hpref' R' hR.2

/-- Uniqueness / round-trip property of `splitFirstDrop` on `A ++ w :: B`. -/
theorem splitFirstDrop_append_cons (y : ℤ) (start : ℤ × ℤ) (A B : List (ℤ × ℤ))
    (w : ℤ × ℤ) (hpref : ∀ R, R <+: A → y ≤ (pathEnd start R).2)
    (hlt : (pathEnd start A).2 + w.2 < y) :
    splitFirstDrop y start (A ++ w :: B) = some (A, w, B) := by
  induction A generalizing start with
  | nil =>
    simp only [List.nil_append, splitFirstDrop_cons, pathEnd_nil] at hlt ⊢
    simp [hlt]
  | cons s ss ih =>
    simp only [List.cons_append, splitFirstDrop_cons]
    have hs : ¬ start.2 + s.2 < y := by
      have := hpref [s] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
      rw [pathEnd_singleton] at this; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
    have hpref' : ∀ R, R <+: ss → y ≤ (pathEnd (start.1 + s.1, start.2 + s.2) R).2 := fun R hR ↦ by
      have := hpref (s :: R) (List.cons_prefix_cons.mpr ⟨rfl, hR⟩)
      rwa [pathEnd_cons] at this
    rw [ih (start.1 + s.1, start.2 + s.2) hpref' (by simpa [pathEnd_cons] using hlt)]

/-- Under injective `rW`, an antidiagonal convolution against `univarStepSeries rW` filters to
pairs whose first coordinate realizes a step in `stepSetW rW`. -/
theorem sum_antidiag_univarStepSeries {K R : Type*} [CommRing R] {rW : K → ℕ+}
    (hinj : Function.Injective rW) (m : ℕ) (g : ℕ → R)
    [DecidablePred (fun cd : ℕ × ℕ ↦ ((cd.1 : ℤ), -1) ∈ stepSetW rW)] :
    (∑ cd ∈ Finset.antidiagonal m,
        PowerSeries.coeff cd.1 (univarStepSeries (R := R) rW) * g cd.2) =
      ∑ cd ∈ (Finset.antidiagonal m).filter (fun cd ↦ ((cd.1 : ℤ), -1) ∈ stepSetW rW), g cd.2 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun cd _ ↦ ?_
  split_ifs with h
  · obtain ⟨k₀, hk₀⟩ := mem_stepSetW_iff.mp h
    have hk : (rW k₀ : ℕ) = cd.1 := by have := congrArg Prod.fst hk₀; omega
    rw [coeff_univarStepSeries_eq_one hinj hk, one_mul]
  · rw [coeff_univarStepSeries_eq_zero rW fun k hk ↦
      h (mem_stepSetW_iff.mpr ⟨k, Prod.ext (by omega) rfl⟩), zero_mul]

/-- The degree-`n` coefficient of $P(x) (W(x) P(x))^h$ equals `weightedPathFrom` at height `h` and
width `n`. -/
theorem coeff_pow_weightedPathFrom {I J K R : Type*} [CommRing R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hinjW : Function.Injective rW) (f : ℕ+ → R) (h n : ℕ) :
    weightedPathFrom rU sU rV sV rW f h n =
      PowerSeries.coeff n (pathSeries rU sU rV sV rW f *
        (univarStepSeries rW * pathSeries rU sU rV sV rW f) ^ h) := by
  classical
  induction h generalizing n with
  | zero =>
    rw [pow_zero, mul_one, coeff_pathSeries, weightedPathFrom_zero]
  | succ h ih =>
    let P := pathSeries rU sU rV sV rW f
    let W : R⟦X⟧ := univarStepSeries rW
    have hmul : P * (W * P) ^ (h + 1) = (W * P) * (P * (W * P) ^ h) := by
      rw [pow_succ']; ring
    rw [hmul, PowerSeries.coeff_mul]
    dsimp only [P, W]
    simp_rw [← ih, PowerSeries.coeff_mul,
      sum_antidiag_univarStepSeries hinjW _
        (fun d ↦ PowerSeries.coeff d (pathSeries rU sU rV sV rW f))]
    have hterm :
        (∑ ab ∈ Finset.antidiagonal n,
          (∑ cd ∈ (Finset.antidiagonal ab.1).filter (fun cd ↦ ((cd.1 : ℤ), -1) ∈ stepSetW rW),
            PowerSeries.coeff cd.2 P) * weightedPathFrom rU sU rV sV rW f h ab.2) =
        ∑ x ∈ (Finset.antidiagonal n).sigma (fun ab ↦
            ((Finset.antidiagonal ab.1).filter (fun cd ↦ ((cd.1 : ℤ), -1) ∈ stepSetW rW)).sigma
              fun cd ↦ (allowedPathFinset rU sU rV sV rW cd.2).sigma fun _ ↦
                nonnegLatticePathFinset
                  (finite_nonnegLatticePathSet_allowed_from rU sU rV sV rW h ab.2)),
          ((ascentLengths (stepSetU rU sU) x.2.2.1).map f).prod *
            ((ascentLengths (stepSetU rU sU) x.2.2.2).map f).prod := by
      dsimp only [P]
      simp_rw [coeff_pathSeries, weightedPathSum_def, weightedPathFrom_def,
        Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
    rw [hterm, weightedPathFrom_def]
    symm
    refine Finset.sum_bij (fun x _ ↦ x.2.2.1 ++ ((x.2.1.1 : ℤ), -1) :: x.2.2.2) ?_ ?_ ?_ ?_
    · rintro ⟨ab, cd, A, B⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
        mem_allowedPathFinset_iff, mem_nonnegLatticePathFinset_iff] at hx
      rcases hx with ⟨hab, ⟨hcd, hw⟩, hA, hB⟩
      rw [mem_nonnegLatticePathFinset_iff]
      have htrA := isNonnegLatticePath_translate_snd_nonneg (h := h + 1) hA
      have hw_path := isNonnegLatticePath_single (S := allowedStepSet rU sU rV sV rW)
        (x₀ := ((cd.2 : ℤ), (h + 1 : ℤ)))
        (mem_allowedStepSet_iff.mpr (Or.inr (Or.inr hw))) (by omega) (by omega)
      have hB_shift := (isNonnegLatticePath_translate_fst (S := allowedStepSet rU sU rV sV rW)
        (0, (h : ℤ)) ((ab.2 : ℤ), 0) (ab.1 : ℤ) B).mpr hB
      have h1 : ((cd.2 : ℤ) + (cd.1 : ℤ), (h + 1 : ℤ) + -1) = ((ab.1 : ℤ), (h : ℤ)) := by
        ext <;> dsimp only <;> omega
      have h2 : ((ab.2 : ℤ) + (ab.1 : ℤ), (0 : ℤ)) = ((n : ℤ), 0) := by
        exact Prod.ext (by dsimp only; omega) rfl
      have hcast : ((h + 1 : ℕ) : ℤ) = (h : ℤ) + 1 := by omega
      rw [hcast] at htrA
      rw [h1] at hw_path
      rw [zero_add, h2] at hB_shift
      simpa [List.append_assoc] using (htrA.append hw_path).append hB_shift
    · rintro ⟨ab₁, cd₁, A₁, B₁⟩ hx₁ ⟨ab₂, cd₂, A₂, B₂⟩ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
        mem_allowedPathFinset_iff] at hx₁ hx₂
      have hsp : ∀ {a : ℕ} {A : List (ℤ × ℤ)} (B : List (ℤ × ℤ)) (d : ℕ),
          IsNonnegLatticePath (allowedStepSet rU sU rV sV rW) (0, 0) ((a : ℤ), 0) A →
          splitFirstDrop (h + 1 : ℤ) (0, (h + 1 : ℤ)) (A ++ ((d : ℤ), -1) :: B) =
            some (A, ((d : ℤ), -1), B) := fun {a A} B d hA ↦
        splitFirstDrop_append_cons _ _ _ _ _
          (fun R hR ↦ by
            have htr := congrArg Prod.snd (pathEnd_translate (0, 0) (0, (h + 1 : ℤ)) R)
            simp only [zero_add] at htr
            have := hA.prefix_nonneg hR; omega)
          (by
            have htr := pathEnd_translate (0, 0) (0, (h + 1 : ℤ)) A
            simp only [zero_add] at htr
            rw [htr, hA.pathEnd_eq, zero_add]; omega)
      dsimp only at heq
      have hsp1 := hsp B₁ cd₁.1 hx₁.2.2.1
      have hsp2 := hsp B₂ cd₂.1 hx₂.2.2.1
      rw [heq, hsp2] at hsp1
      simp only [Option.some.injEq, Prod.mk.injEq] at hsp1
      rcases hsp1 with ⟨rfl, hw_eq, rfl⟩
      have hcd1 : cd₁.1 = cd₂.1 := Int.ofNat.inj hw_eq.1.symm
      have hcd2 : cd₁.2 = cd₂.2 := by
        have h1 := congrArg Prod.fst hx₁.2.2.1.pathEnd_eq
        rw [hx₂.2.2.1.pathEnd_eq] at h1; omega
      cases Prod.ext hcd1 hcd2
      cases (Prod.ext (by omega) (by omega) : ab₁ = ab₂); rfl
    · intro Q hQ; rw [mem_nonnegLatticePathFinset_iff] at hQ
      have hcast : ((h + 1 : ℕ) : ℤ) = (h : ℤ) + 1 := by omega
      rw [hcast] at hQ
      obtain ⟨A, w, B, hsp⟩ := splitFirstDrop_eq_some_of_lt (h + 1 : ℤ) le_rfl
        (by rw [hQ.pathEnd_eq]; omega)
      obtain ⟨rfl, hprefA, hltA⟩ := splitFirstDrop_spec (h + 1 : ℤ) le_rfl hsp
      have hAw : (h + 1 : ℤ) ≤ (pathEnd (0, (h + 1 : ℤ)) A).2 := hprefA A List.prefix_rfl
      have hwS : w ∈ allowedStepSet rU sU rV sV rW := hQ.step_mem (by simp)
      have hw_snd_ge : -1 ≤ w.2 := (allowedStepSet_bounds rU sU rV sV rW hwS).2
      have hA_snd : (pathEnd (0, (h + 1 : ℤ)) A).2 = (h + 1 : ℤ) := by omega
      have hw_snd : w.2 = -1 := by omega
      have hwW : w ∈ stepSetW rW := by
        rcases mem_allowedStepSet_iff.mp hwS with hwU | hwV | hwW
        · have := (stepSetU_bounds hwU).2; omega
        · obtain ⟨j, hj⟩ := mem_stepSetV_iff.mp hwV; have := congrArg Prod.snd hj; omega
        · exact hwW
      have hw_fst_pos : 1 ≤ w.1 := (allowedStepSet_bounds rU sU rV sV rW hwS).1
      have hA_fst_nonneg : 0 ≤ (pathEnd (0, 0) A).1 := by
        have := length_le_fst_diff rU sU rV sV rW (P := A)
          (fun s hs ↦ hQ.step_mem (List.mem_append_left _ hs)) (start := (0, 0)); omega
      let a := (pathEnd (0, 0) A).1.toNat; let d := w.1.toNat
      have ha_eq : (a : ℤ) = (pathEnd (0, 0) A).1 := Int.toNat_of_nonneg hA_fst_nonneg
      have hw_eq : ((d : ℤ), -1) = w := Prod.ext (Int.toNat_of_nonneg (by omega)) hw_snd.symm
      have hA_end : pathEnd (0, (h + 1 : ℤ)) A = ((a : ℤ), (h + 1 : ℤ)) := by
        have htr := pathEnd_translate (0, 0) (0, (h + 1 : ℤ)) A; simp only [zero_add] at htr
        have h1 := congrArg Prod.fst htr; have h2 := congrArg Prod.snd htr
        dsimp only at h1 h2; exact Prod.ext (by omega) (by omega)
      have hA_path : IsNonnegLatticePath (allowedStepSet rU sU rV sV rW) (0, 0) ((a : ℤ), 0) A := by
        have htr := congrArg Prod.snd (pathEnd_translate (0, 0) (0, (h + 1 : ℤ)) A)
        simp only [zero_add] at htr; rw [isNonnegLatticePath_iff]
        refine ⟨fun s hs ↦ hQ.step_mem (List.mem_append_left _ hs),
          Prod.ext ha_eq.symm (by omega), fun R hR ↦ ?_⟩
        have htrR := congrArg Prod.snd (pathEnd_translate (0, 0) (0, (h + 1 : ℤ)) R)
        simp only [zero_add] at htrR; have := hprefA R hR; omega
      obtain ⟨hxn, _, hB_path⟩ := tail_isNonnegLatticePath_of_append_cons rU sU rV sV rW
        hQ rfl hA_end (by omega) (by omega)
      have hx' : (a + d) = ((a : ℤ) + w.1).toNat := by omega
      have hy' : h = ((h + 1 : ℤ) + w.2).toNat := by omega
      rw [← hx'] at hxn
      refine ⟨⟨(d + a, n - (d + a)), (d, a), A, B⟩, ?_, by rw [hw_eq]⟩
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
        mem_allowedPathFinset_iff, mem_nonnegLatticePathFinset_iff]
      refine ⟨Nat.add_sub_cancel' (by rw [add_comm]; exact hxn), ⟨trivial, by rwa [hw_eq]⟩,
        hA_path, ?_⟩
      simpa [← hx', ← hy', add_comm d a] using hB_path
    · rintro ⟨ab, cd, A, B⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter] at hx
      have hw_not_U : ((cd.1 : ℤ), -1) ∉ stepSetU rU sU :=
        Set.disjoint_right.mp (disjoint_stepSetU_stepSetW rU sU rW) hx.2.1.2
      rw [ascentLengths_append_cons_false A hw_not_U B, List.map_append, List.prod_append]

/-! #### Maximal leading `U`-prefix decomposition -/

/-- Splits a path into its maximal contiguous prefix of steps in `U` and the remaining suffix. -/
noncomputable def splitLeadingU (U : Set (ℤ × ℤ)) :
    List (ℤ × ℤ) → List (ℤ × ℤ) × List (ℤ × ℤ)
  | [] => ([], [])
  | s :: ss => by classical
    exact if s ∈ U then let res := splitLeadingU U ss; (s :: res.1, res.2) else ([], s :: ss)

/-- Explicit unfolding of `splitLeadingU` on `[]`. -/
theorem splitLeadingU_nil (U : Set (ℤ × ℤ)) : splitLeadingU U [] = ([], []) := by rfl

/-- Explicit unfolding of `splitLeadingU` on `s :: ss`. -/
theorem splitLeadingU_cons (U : Set (ℤ × ℤ)) (s : ℤ × ℤ) (ss : List (ℤ × ℤ)) :
    splitLeadingU U (s :: ss) =
      @ite _ (s ∈ U) (Classical.propDecidable _)
        (let res := splitLeadingU U ss; (s :: res.1, res.2)) ([], s :: ss) := by rfl

/-- Concatenating the two parts returned by `splitLeadingU` recovers the original path. -/
theorem splitLeadingU_append (U : Set (ℤ × ℤ)) (Q : List (ℤ × ℤ)) :
    (splitLeadingU U Q).1 ++ (splitLeadingU U Q).2 = Q := by
  classical induction Q with
  | nil => rfl
  | cons s ss ih => rw [splitLeadingU_cons]; split_ifs <;> simp [ih]

/-- Every step in `(splitLeadingU U Q).1` belongs to `U`. -/
theorem splitLeadingU_fst_mem (U : Set (ℤ × ℤ)) (Q : List (ℤ × ℤ)) :
    ∀ s ∈ (splitLeadingU U Q).1, s ∈ U := by
  classical induction Q with
  | nil => simp [splitLeadingU_nil]
  | cons s ss ih =>
    rw [splitLeadingU_cons]; split_ifs with hs
    · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
      · exact hs
      · exact ih t ht'
    · simp

/-- The suffix `(splitLeadingU U Q).2` is either empty or begins with a step outside `U`. -/
theorem splitLeadingU_snd_spec (U : Set (ℤ × ℤ)) (Q : List (ℤ × ℤ)) :
    (splitLeadingU U Q).2 = [] ∨ ∃ b B, (splitLeadingU U Q).2 = b :: B ∧ b ∉ U := by
  classical induction Q with
  | nil => exact Or.inl rfl
  | cons s ss ih =>
    rw [splitLeadingU_cons]; split_ifs with hs <;> [exact ih; exact Or.inr ⟨s, ss, rfl, hs⟩]

/-- Uniqueness characterization of `splitLeadingU U Q`. -/
theorem splitLeadingU_eq_of {U : Set (ℤ × ℤ)} {Q L T : List (ℤ × ℤ)} (hQ : Q = L ++ T)
    (hL : ∀ s ∈ L, s ∈ U) (hT : T = [] ∨ ∃ b B, T = b :: B ∧ b ∉ U) :
    splitLeadingU U Q = (L, T) := by
  classical subst hQ; induction L with
  | nil => rcases hT with rfl | ⟨b, B, rfl, hb⟩ <;> [rfl; simp [splitLeadingU_cons, hb]]
  | cons s ss ih =>
    have hs : s ∈ U := hL s (by simp); have hih := ih fun t ht ↦ hL t (by simp [ht])
    simp only [List.cons_append, splitLeadingU_cons, hs, ↓reduceIte, hih]

/-! #### Finite step boxes and truncated `U`-prefix sums -/

/-- Finite box of integer step vectors `(dx, dy) ∈ [1, n] × [0, n]` belonging to `S`. -/
noncomputable def stepBox (S : Set (ℤ × ℤ)) (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 n) ×ˢ (Finset.range (n + 1))).filter
    fun dk ↦ ((dk.1 : ℤ), (dk.2 : ℤ)) ∈ S

/-- Explicit unfolding of `stepBox`. -/
theorem stepBox_def (S : Set (ℤ × ℤ)) (n : ℕ) :
    stepBox S n = @Finset.filter (ℕ × ℕ) (fun dk ↦ ((dk.1 : ℤ), (dk.2 : ℤ)) ∈ S)
      (Classical.decPred _) ((Finset.Icc 1 n) ×ˢ (Finset.range (n + 1))) := by rfl

@[simp, grind =]
theorem mem_stepBox (S : Set (ℤ × ℤ)) (n : ℕ) (dk : ℕ × ℕ) :
    dk ∈ stepBox S n ↔ 1 ≤ dk.1 ∧ dk.1 ≤ n ∧ dk.2 ≤ n ∧ ((dk.1 : ℤ), (dk.2 : ℤ)) ∈ S := by
  classical
  simp [stepBox_def, Finset.mem_Icc, Finset.mem_range, and_assoc]

private def listOfPairs {ℓ : ℕ} (p : Fin ℓ → ℕ × ℕ) : List (ℤ × ℤ) :=
  List.ofFn fun i : Fin ℓ ↦ (((p i).1 : ℤ), ((p i).2 : ℤ))

private lemma listOfPairs_inj {ℓ : ℕ} {p₁ p₂ : Fin ℓ → ℕ × ℕ}
    (h : listOfPairs p₁ = listOfPairs p₂) : p₁ = p₂ := by
  funext i
  have hi := congrArg (fun l : List (ℤ × ℤ) ↦ l[i.1]?) h
  simp only [listOfPairs, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq,
    Prod.mk.injEq, Int.natCast_inj] at hi
  exact Prod.ext hi.1 hi.2

private lemma pathEnd_listOfPairs {ℓ : ℕ} (p : Fin ℓ → ℕ × ℕ) :
    pathEnd (0, 0) (listOfPairs p) =
      (((∑ i : Fin ℓ, (p i).1 : ℕ) : ℤ), ((∑ i : Fin ℓ, (p i).2 : ℕ) : ℤ)) := by
  rw [pathEnd_eq_sum, zero_add, zero_add, listOfPairs, List.map_ofFn, List.map_ofFn]
  simp only [Function.comp_def, Fin.sum_ofFn, Nat.cast_sum]

/-- Finite set of `ℓ`-step sequences in `stepSetU rU sU` whose individual step coordinates are at
most `n`. -/
noncomputable def uPaths {I : Type*} (rU : I → ℕ+) (sU : I → ℕ) (n ℓ : ℕ) :
    Finset (List (ℤ × ℤ)) := by
  classical
  exact (Fintype.piFinset fun _ : Fin ℓ ↦ stepBox (stepSetU rU sU) n).image listOfPairs

@[simp, grind =]
theorem mem_uPaths {I : Type*} (rU : I → ℕ+) (sU : I → ℕ) (n ℓ : ℕ) (L : List (ℤ × ℤ)) :
    L ∈ uPaths rU sU n ℓ ↔
      L.length = ℓ ∧ ∀ s ∈ L, s ∈ stepSetU rU sU ∧ s.1 ≤ (n : ℤ) ∧ s.2 ≤ (n : ℤ) := by
  classical
  rw [uPaths, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨by simp [listOfPairs], fun s hs ↦ ?_⟩
    rw [listOfPairs, List.mem_ofFn] at hs
    obtain ⟨i, rfl⟩ := hs
    have hi := (mem_stepBox _ n (p i)).mp (Fintype.mem_piFinset.mp hp i)
    exact ⟨hi.2.2.2, by omega, by omega⟩
  · rintro ⟨hlen, hmem⟩
    let p : Fin ℓ → ℕ × ℕ := fun i ↦
      let e := L[i.1]'(by omega)
      (e.1.toNat, e.2.toNat)
    refine ⟨p, Fintype.mem_piFinset.mpr fun i ↦ (mem_stepBox _ n (p i)).mpr ?_, ?_⟩
    · have hs := hmem _ (List.getElem_mem (by omega : i.1 < L.length))
      have hsb := stepSetU_bounds hs.1
      have hpair :
          (((p i).1 : ℤ), ((p i).2 : ℤ)) = L[i.1]'(by omega) :=
        Prod.ext (Int.toNat_of_nonneg (by omega)) (Int.toNat_of_nonneg hsb.2)
      dsimp only [p]
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [hpair]
      exact hs.1
    · refine List.ext_getElem (by simp [listOfPairs, hlen]) fun j hj1 hj2 ↦ ?_
      have hsb := stepSetU_bounds (hmem _ (List.getElem_mem hj2)).1
      simp only [listOfPairs, List.getElem_ofFn, p]
      exact Prod.ext (Int.toNat_of_nonneg (by omega)) (Int.toNat_of_nonneg hsb.2)

private lemma sum_pow_stepBox {I R : Type*} [CommRing R] (rU : I → ℕ+) (sU : I → ℕ)
    (y₀ : R⟦X⟧) (n ℓ : ℕ) :
    (∑ dk ∈ stepBox (stepSetU rU sU) n, (PowerSeries.X : R⟦X⟧) ^ dk.1 * y₀ ^ dk.2) ^ ℓ =
      ∑ L ∈ uPaths rU sU n ℓ,
        (PowerSeries.X : R⟦X⟧) ^ (pathEnd (0, 0) L).1.toNat * y₀ ^ (pathEnd (0, 0) L).2.toNat := by
  classical
  rw [Finset.sum_pow']
  have hprod :
      (∑ p ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ stepBox (stepSetU rU sU) n),
        ∏ i : Fin ℓ, (PowerSeries.X : R⟦X⟧) ^ (p i).1 * y₀ ^ (p i).2) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ stepBox (stepSetU rU sU) n),
        (PowerSeries.X : R⟦X⟧) ^ (pathEnd (0, 0) (listOfPairs p)).1.toNat *
          y₀ ^ (pathEnd (0, 0) (listOfPairs p)).2.toNat := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      pathEnd_listOfPairs]
    simp only [Int.toNat_natCast]
  rw [hprod, uPaths, Finset.sum_image]
  exact fun _ _ _ _ h ↦ listOfPairs_inj h

/-- Finite union over `ℓ ≤ n` of `uPaths rU sU n ℓ`. -/
noncomputable def uPathsUpTo {I : Type*} (rU : I → ℕ+) (sU : I → ℕ) (n : ℕ) :
    Finset (List (ℤ × ℤ)) :=
  (Finset.range (n + 1)).biUnion (uPaths rU sU n)

/-- Explicit unfolding of `uPathsUpTo`. -/
theorem uPathsUpTo_def {I : Type*} (rU : I → ℕ+) (sU : I → ℕ) (n : ℕ) :
    uPathsUpTo rU sU n = (Finset.range (n + 1)).biUnion (uPaths rU sU n) := by rfl

@[simp, grind =]
theorem mem_uPathsUpTo {I : Type*} (rU : I → ℕ+) (sU : I → ℕ) (n : ℕ) (L : List (ℤ × ℤ)) :
    L ∈ uPathsUpTo rU sU n ↔
      L.length ≤ n ∧ ∀ s ∈ L, s ∈ stepSetU rU sU ∧ s.1 ≤ (n : ℤ) ∧ s.2 ≤ (n : ℤ) := by
  rw [uPathsUpTo_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨ℓ, hℓ, hL⟩
    obtain ⟨rfl, hmem⟩ := (mem_uPaths rU sU n ℓ L).mp hL
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ), hmem⟩
  · rintro ⟨hlen, hmem⟩
    exact ⟨L.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen),
      (mem_uPaths rU sU n L.length L).mpr ⟨rfl, hmem⟩⟩

/-- Every sequence of `U`-steps whose endpoint lies in `[0, n] × [0, n]` belongs to
`uPathsUpTo rU sU n`. -/
theorem mem_uPathsUpTo_of_end_le {I : Type*} {rU : I → ℕ+} {sU : I → ℕ} {n : ℕ}
    {L : List (ℤ × ℤ)} (hLU : ∀ s ∈ L, s ∈ stepSetU rU sU)
    (hx : (pathEnd (0, 0) L).1 ≤ (n : ℤ)) (hy : (pathEnd (0, 0) L).2 ≤ (n : ℤ)) :
    L ∈ uPathsUpTo rU sU n := by
  obtain ⟨_, _, hbounds⟩ := pathEnd_coord_nonneg_of_U hLU
  have hlen : (L.length : ℤ) ≤ (pathEnd (0, 0) L).1 := by
    have := length_le_weight_of_forall_pos 1 0
      (fun s hs ↦ by simpa using (stepSetU_bounds hs).1) hLU (start := (0, 0))
    simpa using this
  refine (mem_uPathsUpTo rU sU n L).mpr ⟨by omega, fun s hs ↦ ?_⟩
  obtain ⟨_, hs1, _, hs2⟩ := hbounds s hs
  exact ⟨hLU s hs, by omega, by omega⟩

/-- Every element of `uPathsUpTo rU sU n` is a nonnegative lattice path in `allowedStepSet`. -/
theorem isNonnegLatticePath_of_uPathsUpTo {I J K : Type*}
    {rU : I → ℕ+} {sU : I → ℕ} (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    {n : ℕ} {L : List (ℤ × ℤ)} (hL : L ∈ uPathsUpTo rU sU n) :
    IsNonnegLatticePath (allowedStepSet rU sU rV sV rW) (0, 0)
      (((pathEnd (0, 0) L).1.toNat : ℤ), ((pathEnd (0, 0) L).2.toNat : ℤ)) L := by
  have hLU : ∀ s ∈ L, s ∈ stepSetU rU sU := fun s hs ↦
    ((mem_uPathsUpTo rU sU n L).mp hL).2 s hs |>.1
  obtain ⟨hx0, hy0, _⟩ := pathEnd_coord_nonneg_of_U hLU
  rw [isNonnegLatticePath_iff]
  exact ⟨fun s hs ↦ mem_allowedStepSet_iff.mpr (Or.inl (hLU s hs)),
    Prod.ext (Int.toNat_of_nonneg hx0).symm (Int.toNat_of_nonneg hy0).symm,
    pathEnd_snd_nonneg_of_all_nonneg (fun s hs ↦ (stepSetU_bounds hs).2) hLU⟩

/-- Expansion of the truncated `F(U)` sum into a sum over leading `U`-paths in
`uPathsUpTo rU sU n`. -/
theorem sum_uPathsUpTo_eq {I R : Type*} [CommRing R] (rU : I → ℕ+) (sU : I → ℕ)
    (f : ℕ+ → R) (y₀ : R⟦X⟧) (n : ℕ) :
    (∑ ℓ ∈ Finset.range (n + 1),
      PowerSeries.C (PowerSeries.coeff ℓ (weightSeries f)) *
        (∑ dk ∈ stepBox (stepSetU rU sU) n, (PowerSeries.X : R⟦X⟧) ^ dk.1 * y₀ ^ dk.2) ^ ℓ) =
      ∑ L ∈ uPathsUpTo rU sU n,
        PowerSeries.C (stepWeight f L.length) *
          (PowerSeries.X : R⟦X⟧) ^ (pathEnd (0, 0) L).1.toNat *
          y₀ ^ (pathEnd (0, 0) L).2.toNat := by
  rw [uPathsUpTo_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [sum_pow_stepBox, Finset.mul_sum, coeff_weightSeries_eq_stepWeight]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [((mem_uPaths rU sU n ℓ L).mp hL).1, mul_assoc]
  · intro ℓ₁ _ ℓ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro L h1 h2
    exact hne (((mem_uPaths rU sU n ℓ₁ L).mp h1).1.symm.trans ((mem_uPaths rU sU n ℓ₂ L).mp h2).1)

end PathHelpers

end Papers.arxiv_2501_01152
