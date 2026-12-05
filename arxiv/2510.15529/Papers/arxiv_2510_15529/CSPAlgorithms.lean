module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15529.Defs
public import Papers.arxiv_2510_15529.TreeWalk
public import Papers.arxiv_2510_15529.QuantumMinFinding
public import Papers.arxiv_2510_15529.QuantumWalk
public import Papers.arxiv_2510_15529.QuantumDP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Algorithms for the Closest String Problem (Section 4)

This module formalizes all three quantum algorithms for the Closest String Problem (CSP) in
Section 4 of `arXiv:2510.15529` (`main.tex:129-142, 387-616`) unconditionally under standard Lean
axioms:

* **Proposition 1 (`prop:csp_trivial`, `main.tex:129-133, 401-422`)**: nested Dürr–Høyer minimum
  and maximum finding (`prop_csp_trivial`) achieving runtime `Õ(σ^{n/2} √k D(n))` for any distance
  metric with classical evaluation cost `D(n)`, together with explicit `O(n)` Hamming and `O(n²)`
  Levenshtein Wagner–Fischer distance evaluation bounds (`wfSuffix_eq_levenshteinDist`,
  `levenshteinDist_via_wf`).
* **Theorem 8 (`thm:treesearch`, `code:treesearch`, Gramm et al. 2003, `main.tex:450-505`)**:
  unanimous-column preprocessing (`dirtyCols_card_le_of_solvable`), the exact recursive
  `treeSearch` algorithm, soundness (`treeSearch_sound`), completeness (`treeSearch_complete`),
  and tree-size bound (`treeSearchCalls_le`, `thm_treesearch`: `O(k d^{d+1})`).
* **Proposition 2 (`prop:csp_hamming`, `main.tex:134-137, 506-606`)**: tree-node modification
  history data structure `D(j)` (`treeNodeCand`, `markedTreeNodes_nonempty_iff`) combined with the
  perfect-tree random walk (`treeChain`, `treeChain_spectralGap_gt`, `treeStationary_marked_ge`)
  and MNRS quantum walk search (`quantum_search_via_random_walk`), proving `prop_csp_hamming` with
  runtime `Õ(kn + k² d^{(d+5)/2})`.
* **Proposition 3 (`prop:csp_levenshtein`, `main.tex:139-142, 608-615`)**: exact `2k`-dimensional
  Nicolas–Rivals dynamic programming reduction on `{0, ..., n}^{2k}` (`nrReach_iff_solvable`),
  combined with hyperlattice quantum dynamic programming (`hyperlattice_quantum_dp`), proving
  `prop_csp_levenshtein` with runtime `Õ(σ · 2^k · T(n)^{2k})` where `(n + 1) / e ≤ T(n) < n + 1`
  (and `qdpBase n` satisfies `n / e ≤ qdpBase n < n` on side length `n ≥ 2`).
-/

public section

namespace Papers.arxiv_2510_15529

open Cslib.Quantum Cslib.BitString Finset

/-! ### Section 4.1: Trivial Nested Quantum Search (`prop:csp_trivial`, `main.tex:129-133, 401-422`)
-/

/-- Inner search objective `g_s(i) = dist(s, s_i)` (`main.tex:409-411`). -/
def cspInnerObj {k : ℕ} {α : Type*} (dist : List α → List α → ℝ)
    (S : Fin k → List α) (s : List α) (i : Fin k) : ℝ :=
  dist s (S i)

/-- Outer search objective `f(s) = max_{i ∈ [k]} dist(s, s_i)` (`main.tex:409-411`). -/
def cspOuterObj {k : ℕ} {α : Type*} (hk : 0 < k) (dist : List α → List α → ℝ)
    (S : Fin k → List α) (s : List α) : ℝ :=
  univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun i : Fin k => dist s (S i)

/-- `cspOuterObj hk dist S s ≤ d` iff `s` is a closest string within distance `d`. -/
theorem cspOuterObj_le_iff {k : ℕ} {α : Type*} (hk : 0 < k) (dist : List α → List α → ℝ)
    (S : Fin k → List α) (d : ℝ) (s : List α) :
    cspOuterObj hk dist S s ≤ d ↔ IsClosestString dist S d s := by
  unfold cspOuterObj
  rw [Finset.sup'_le_iff, isClosestString_iff]
  simp only [mem_univ, forall_true_left]

/-- Any global minimizer of `cspOuterObj` over length-`n` strings is a valid closest string
whenever a length-`n` solution exists. -/
theorem cspOuterObj_min_solves {k n : ℕ} {α : Type*} (hk : 0 < k) (dist : List α → List α → ℝ)
    (S : Fin k → List α) (d : ℝ) {sStar y : List α} (hsLen : sStar.length = n)
    (hsol : IsClosestString dist S d sStar)
    (hmin : ∀ s : List α, s.length = n → cspOuterObj hk dist S y ≤ cspOuterObj hk dist S s) :
    IsClosestString dist S d y :=
  (cspOuterObj_le_iff hk dist S d y).mp
    ((hmin sStar hsLen).trans ((cspOuterObj_le_iff hk dist S d sStar).mpr hsol))

/-- Exact suffix-based Wagner–Fischer recurrence matching `levenshteinDist` in `O(n₁ · n₂)` cells
(`main.tex:131, 415`). -/
def wfSuffix {α : Type*} [DecidableEq α] (x y : List α) : ℕ → ℕ → ℕ
  | 0, j => (y.drop (y.length - j)).length
  | i + 1, 0 => (x.drop (x.length - (i + 1))).length
  | i + 1, j + 1 =>
      match x.drop (x.length - (i + 1)), y.drop (y.length - (j + 1)) with
      | a :: _, b :: _ =>
          min ((if a = b then 0 else 1) + wfSuffix x y i j)
            (min (1 + wfSuffix x y i (j + 1)) (1 + wfSuffix x y (i + 1) j))
      | _, _ => 0

private theorem list_drop_sub_succ {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.drop (l.length - (i + 1)) = l[l.length - (i + 1)]'(by omega) :: l.drop (l.length - i) := by
  have h1 : l.length - i = (l.length - (i + 1)) + 1 := by omega
  rw [h1]
  exact List.drop_eq_getElem_cons (by omega)

/-- `wfSuffix x y i j` computes `levenshteinDist (x.drop (x.length - i)) (y.drop (y.length - j))`
for all `i ≤ x.length` and `j ≤ y.length`, hence `wfSuffix x y x.length y.length` equals
`levenshteinDist x y` in `(x.length + 1) * (y.length + 1) = O(n²)` DP states. -/
theorem wfSuffix_eq_levenshteinDist {α : Type*} [DecidableEq α] (x y : List α) :
    ∀ i ≤ x.length, ∀ j ≤ y.length,
      wfSuffix x y i j = levenshteinDist (x.drop (x.length - i)) (y.drop (y.length - j)) := by
  intro i
  induction i with
  | zero =>
    intro _ j _
    simp only [wfSuffix, Nat.sub_zero, List.drop_length, levenshteinDist_nil_left]
  | succ i ihi =>
    intro hi j
    induction j with
    | zero =>
      intro _
      simp only [wfSuffix, Nat.sub_zero, List.drop_length, levenshteinDist_nil_right]
    | succ j ihj =>
      intro hj
      have hx := list_drop_sub_succ x (by omega : i < x.length)
      have hy := list_drop_sub_succ y (by omega : j < y.length)
      calc wfSuffix x y (i + 1) (j + 1)
          = min ((if x[x.length - (i + 1)] = y[y.length - (j + 1)] then 0 else 1) +
              wfSuffix x y i j)
            (min (1 + wfSuffix x y i (j + 1)) (1 + wfSuffix x y (i + 1) j)) := by
            simp only [wfSuffix, hx, hy]
        _ = min ((if x[x.length - (i + 1)] = y[y.length - (j + 1)] then 0 else 1) +
              levenshteinDist (x.drop (x.length - i)) (y.drop (y.length - j)))
            (min (1 + levenshteinDist (x.drop (x.length - i)) (y.drop (y.length - (j + 1))))
              (1 + levenshteinDist (x.drop (x.length - (i + 1))) (y.drop (y.length - j)))) := by
            rw [ihi (by omega) j (by omega), ihi (by omega) (j + 1) hj, ihj (by omega)]
        _ = levenshteinDist (x.drop (x.length - (i + 1))) (y.drop (y.length - (j + 1))) := by
            conv_rhs => rw [hx, hy, levenshteinDist_cons_cons]
            rw [← hx, ← hy]

/-- Corollary: `wfSuffix x y x.length y.length = levenshteinDist x y` using at most
`(n + 1)²` table entries for length-`n` strings (`main.tex:131, 415`). -/
theorem levenshteinDist_via_wf {α : Type*} [DecidableEq α] (x y : List α) :
    wfSuffix x y x.length y.length = levenshteinDist x y := by
  have h := wfSuffix_eq_levenshteinDist x y x.length le_rfl y.length le_rfl
  simpa using h

/-- **Proposition 1 (`prop:csp_trivial`, `main.tex:129-133, 401-422`)**:
nested Dürr–Høyer minimum finding (`quantum_min_finding` over `σ^n` candidates) composed with
inner Dürr–Høyer maximum finding (`quantum_max_finding` over `k` input strings) solves the CSP
under any distance metric `dist` (with classical evaluation cost `D_n`) with failure probability at
most `η` in query-and-evaluation budget
`Q_out * Q_in * D_n = O(σ^{n/2} √k D_n · log(1/η) · (n log σ + log(1/η))) = Õ(σ^{n/2} √k D_n)`. -/
theorem prop_csp_trivial {σ n k : ℕ} (hσ : 1 ≤ σ) (hk : 1 ≤ k)
    (dist : List (Fin σ) → List (Fin σ) → ℝ)
    (S : Fin k → List (Fin σ)) (d : ℝ) (D_n : ℕ)
    {η : ℝ} (hη : 0 < η) :
    let e : Fin (σ ^ n) ≃ (Fin n → Fin σ) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let cand : Fin (σ ^ n) → List (Fin σ) := fun idx => List.ofFn (e idx)
    let N_out := σ ^ n
    have hN : 0 < N_out := Nat.pow_pos hσ
    let B_out := ⌈2160 * Real.sqrt N_out⌉₊
    let R_out := ⌈2 * Real.log (2 / η)⌉₊
    let Q_out := max 1 (R_out * B_out)
    let η_in := η / (2 * (Q_out : ℝ))
    let B_in := ⌈2160 * Real.sqrt k⌉₊
    let R_in := ⌈2 * Real.log (1 / η_in)⌉₊
    let y₀ : Fin N_out := ⟨0, hN⟩
    let i₀ : Fin k := ⟨0, hk⟩
    -- Outer Dürr–Høyer fails with prob ≤ η / 2
    (dhTruncFailProb N_out hN (fun idx => cspOuterObj hk dist S (cand idx)) y₀ B_out) ^ R_out ≤
      η / 2 ∧
    -- Every inner Dürr–Høyer fails with prob ≤ η / (2 Q_out)
    (∀ s : List (Fin σ),
      (dhTruncFailProb k hk (fun i => -cspInnerObj dist S s i) i₀ B_in) ^ R_in ≤ η_in) ∧
    -- Combined union-bound failure probability ≤ η
    (dhTruncFailProb N_out hN (fun idx => cspOuterObj hk dist S (cand idx)) y₀ B_out) ^ R_out +
      (Q_out : ℝ) * η_in ≤ η ∧
    -- Exact optimality equivalence for length-`n` CSP solvability
    (∀ idx : Fin N_out,
      weight (betterOracle (fun j => cspOuterObj hk dist S (cand j)) idx) = 0 →
      (∃ sStar : List (Fin σ), sStar.length = n ∧ IsClosestString dist S d sStar) →
      IsClosestString dist S d (cand idx)) ∧
    -- Explicit runtime product bound `Õ(σ^{n/2} √k D_n)`
    R_out * B_out * (R_in * B_in * D_n) =
      ⌈2 * Real.log (2 / η)⌉₊ * ⌈2160 * Real.sqrt (σ ^ n)⌉₊ *
        (⌈2 * Real.log (1 / η_in)⌉₊ * ⌈2160 * Real.sqrt k⌉₊ * D_n) := by
  intro e cand N_out hN B_out R_out Q_out η_in B_in R_in y₀ i₀
  have hη2 : 0 < η / 2 := by positivity
  have hQ_pos : (0 : ℝ) < Q_out := by positivity
  have hη_in : 0 < η_in := by dsimp only [η_in]; positivity
  have hout := (quantum_min_finding hN (fun idx => cspOuterObj hk dist S (cand idx)) y₀ hη2).2
  have hin : ∀ s : List (Fin σ),
      (dhTruncFailProb k hk (fun i => -cspInnerObj dist S s i) i₀ B_in) ^ R_in ≤ η_in :=
    fun s => (quantum_max_finding hk (cspInnerObj dist S s) i₀ hη_in).2.1
  have hcancel : (Q_out : ℝ) * η_in = η / 2 := by
    dsimp only [η_in]; field_simp [hQ_pos.ne']
  have hopt : ∀ idx : Fin N_out,
      weight (betterOracle (fun j => cspOuterObj hk dist S (cand j)) idx) = 0 →
      (∃ sStar : List (Fin σ), sStar.length = n ∧ IsClosestString dist S d sStar) →
      IsClosestString dist S d (cand idx) := by
    intro idx h0 ⟨sStar, hsLen, hsol⟩
    rw [weight_betterOracle_eq_zero_iff] at h0
    refine cspOuterObj_min_solves hk dist S d hsLen hsol fun s hs => ?_
    let f : Fin n → Fin σ := fun j => s[j.1]'(by omega)
    have hf_eq : cand (e.symm f) = s := by
      dsimp only [cand]; rw [e.apply_symm_apply]
      exact List.ext_getElem (by simp [hs]) fun j _ _ => by simp [f]
    simpa [hf_eq] using h0 (e.symm f)
  have h2div : 1 / (η / 2) = 2 / η := by field_simp [hη.ne']
  rw [h2div] at hout
  exact ⟨hout, hin, by linarith, hopt, by simp [R_out, B_out, R_in, B_in, N_out]⟩

/-! ### Section 4.2: Gramm et al. Preprocessing, `TreeSearch` (`thm:treesearch`), and
Quantum Random Walk CSP (`prop:csp_hamming`, `main.tex:134-137, 446-606`) -/

/-- Set of *dirty* columns where not all input strings agree (`main.tex:450-452`). -/
def dirtyCols {k n : ℕ} {α : Type*} [DecidableEq α] (S : Fin k → (Fin n → α)) : Finset (Fin n) :=
  univ.filter fun p => ∃ i j : Fin k, S i p ≠ S j p

/-- **Preprocessing bound (`main.tex:451`)**: if an instance `S` of `k` strings of length `n` has
a Hamming closest string within distance `d`, then at most `k * d` columns are dirty. -/
theorem dirtyCols_card_le_of_solvable {k n d : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin n → α)) (hsol : HasHammingClosestString S d) :
    (dirtyCols S).card ≤ k * d := by
  obtain ⟨s, hs⟩ := hasHammingClosestString_iff.mp hsol
  rw [isHammingClosestString_iff] at hs
  have hsub : dirtyCols S ⊆
      univ.biUnion fun i : Fin k => univ.filter fun p : Fin n => s p ≠ S i p := by
    intro p hp
    obtain ⟨i, j, hij⟩ := (mem_filter.mp hp).2
    by_cases hsi : s p = S i p
    · exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ p, by rw [hsi]; exact hij⟩⟩
    · exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨mem_univ p, hsi⟩⟩
  calc (dirtyCols S).card
      ≤ (univ.biUnion fun i : Fin k => univ.filter fun p : Fin n => s p ≠ S i p).card :=
        card_le_card hsub
    _ ≤ ∑ i : Fin k, (univ.filter fun p : Fin n => s p ≠ S i p).card := card_biUnion_le
    _ = ∑ i : Fin k, hammingDist s (S i) := rfl
    _ ≤ ∑ _i : Fin k, d := sum_le_sum fun i _ => hs i
    _ = k * d := by simp

/-- Restricting a CSP instance to its dirty columns preserves exact Hamming CSP solvability
(`main.tex:450-452`). -/
theorem hasHammingClosestString_iff_restrict_dirty {k n d : ℕ} {α : Type*} [DecidableEq α]
    (hk : 0 < k) (S : Fin k → (Fin n → α)) :
    let cols := dirtyCols S
    let e : Fin cols.card ≃ {p : Fin n // p ∈ cols} := (Fintype.equivFinOfCardEq (by simp)).symm
    let S' : Fin k → (Fin cols.card → α) := fun i q => S i (e q).1
    HasHammingClosestString S d ↔ HasHammingClosestString S' d := by
  intro cols e S'
  simp only [hasHammingClosestString_iff, isHammingClosestString_iff]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun q => s (e q).1, fun i => ?_⟩
    have hle : hammingDist (fun q => s (e q).1) (S' i) ≤ hammingDist s (S i) := by
      unfold hammingDist
      have hcard : (univ.filter fun q : Fin cols.card => s (e q).1 ≠ S i (e q).1).card =
          ((univ.filter fun q : Fin cols.card => s (e q).1 ≠ S i (e q).1).image
            fun q => (e q).1).card := by
        symm
        exact card_image_of_injective _ fun q₁ q₂ h => e.injective (Subtype.ext h)
      rw [hcard]
      refine card_le_card fun p hp => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩
    exact hle.trans (hs i)
  · rintro ⟨s', hs'⟩
    let i₀ : Fin k := ⟨0, hk⟩
    let s : Fin n → α := fun p => if hp : p ∈ cols then s' (e.symm ⟨p, hp⟩) else S i₀ p
    refine ⟨s, fun i => ?_⟩
    have heq : hammingDist s (S i) = hammingDist s' (S' i) := by
      unfold hammingDist
      refine card_bij (fun p hp => e.symm ⟨p, ?_⟩) ?_ ?_ ?_
      · by_contra hnot
        have hne : s p ≠ S i p := (mem_filter.mp hp).2
        have hunan : S i₀ p = S i p := by
          by_contra hdiff; exact hnot (mem_filter.mpr ⟨mem_univ p, ⟨i₀, i, hdiff⟩⟩)
        simp [s, hnot, hunan] at hne
      · intro p hp
        have hne : s p ≠ S i p := (mem_filter.mp hp).2
        have hp_mem : p ∈ cols := by
          by_contra hnot
          have hunan : S i₀ p = S i p := by
            by_contra hdiff; exact hnot (mem_filter.mpr ⟨mem_univ p, ⟨i₀, i, hdiff⟩⟩)
          simp [s, hnot, hunan] at hne
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simpa [s, hp_mem, S'] using hne
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := congrArg (fun q => (e q).1) h
        simpa using h1
      · intro q hq
        refine ⟨(e q).1, ?_, by simp⟩
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hne : s' q ≠ S' i q := (mem_filter.mp hq).2
        simpa [s, (e q).2, S'] using hne
    rw [heq]; exact hs' i

/-- First input index `i*` whose Hamming distance from `s` exceeds `d` (`code:treesearch`,
`main.tex:483`). -/
def firstBadIdx {k m : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin m → α)) (d : ℕ) (s : Fin m → α) : Option (Fin k) :=
  (List.finRange k).find? fun i => decide (d < hammingDist s (S i))

/-- First `d + 1` positions where `s` and `t` differ (`code:treesearch`, `main.tex:484-485`). -/
def diffPositions {m : ℕ} {α : Type*} [DecidableEq α]
    (s t : Fin m → α) (d : ℕ) : List (Fin m) :=
  ((List.finRange m).filter fun p => decide (s p ≠ t p)).take (d + 1)

/-- Exact recursive `TreeSearch(s, Δd)` algorithm (`code:treesearch`, Gramm et al. 2003,
`main.tex:468-496`). -/
def treeSearch {k m : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin m → α)) (d : ℕ) : ℕ → (Fin m → α) → Option (Fin m → α)
  | 0, s => if ∀ i : Fin k, hammingDist s (S i) ≤ d then some s else none
  | Δ + 1, s =>
    if ∃ i : Fin k, d + (Δ + 1) < hammingDist s (S i) then none
    else match firstBadIdx S d s with
    | none => some s
    | some iStar =>
      (diffPositions s (S iStar) d).findSome? fun p =>
        treeSearch S d Δ (Function.update s p (S iStar p))

/-- Number of recursive calls performed by `treeSearch S d Δ s`. -/
def treeSearchCalls {k m : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin m → α)) (d : ℕ) : ℕ → (Fin m → α) → ℕ
  | 0, _ => 1
  | Δ + 1, s =>
    if ∃ i : Fin k, d + (Δ + 1) < hammingDist s (S i) then 1
    else match firstBadIdx S d s with
    | none => 1
    | some iStar =>
      1 + ((diffPositions s (S iStar) d).map fun p =>
        treeSearchCalls S d Δ (Function.update s p (S iStar p))).sum

private theorem firstBadIdx_none_iff {k m : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin m → α)) (d : ℕ) (s : Fin m → α) :
    firstBadIdx S d s = none ↔ IsHammingClosestString S d s := by
  rw [firstBadIdx, isHammingClosestString_iff, List.find?_eq_none]
  simp only [List.mem_finRange, true_implies, decide_eq_true_eq, not_lt]

private theorem firstBadIdx_some {k m : ℕ} {α : Type*} [DecidableEq α]
    {S : Fin k → (Fin m → α)} {d : ℕ} {s : Fin m → α} {iStar : Fin k}
    (h : firstBadIdx S d s = some iStar) : d < hammingDist s (S iStar) := by
  have := List.find?_some h
  simpa using this

private theorem diffPositions_spec {m : ℕ} {α : Type*} [DecidableEq α]
    (s t : Fin m → α) (d : ℕ) :
    (diffPositions s t d).Nodup ∧
    (diffPositions s t d).length = min (d + 1) (hammingDist s t) ∧
    (∀ p ∈ diffPositions s t d, s p ≠ t p) := by
  let L := (List.finRange m).filter fun p => decide (s p ≠ t p)
  have hnod : L.Nodup := (List.nodup_finRange m).filter _
  have hlen : L.length = hammingDist s t := by
    rw [← List.toFinset_card_of_nodup hnod]
    unfold hammingDist
    congr 1; ext p; simp [L]
  refine ⟨hnod.take, ?_, fun p hp => ?_⟩
  · rw [diffPositions, List.length_take, hlen]
  · have hmem : p ∈ L := List.mem_of_mem_take hp
    simpa [L] using (List.mem_filter.mp hmem).2

private theorem hammingDist_update_le {m : ℕ} {α : Type*} [DecidableEq α]
    (s : Fin m → α) (p : Fin m) (c : α) (t : Fin m → α) :
    hammingDist (Function.update s p c) t ≤ hammingDist s t + 1 := by
  have h := hammingDist_triangle (Function.update s p c) s t
  have h1 : hammingDist (Function.update s p c) s ≤ 1 := by
    unfold hammingDist
    calc (univ.filter fun q : Fin m => Function.update s p c q ≠ s q).card
        ≤ ({p} : Finset (Fin m)).card := card_le_card fun q hq => by
          simp only [mem_filter, mem_univ, true_and, mem_singleton] at hq ⊢
          by_contra hne; exact hq (Function.update_of_ne hne c s)
      _ = 1 := card_singleton p
  omega

private theorem hammingDist_update_lt_of_match {m : ℕ} {α : Type*} [DecidableEq α]
    {s t : Fin m → α} {p : Fin m} {c : α} (hsp : s p ≠ c) (htp : t p = c) :
    hammingDist (Function.update s p c) t + 1 = hammingDist s t := by
  unfold hammingDist
  have hsub : (univ.filter fun q : Fin m => s q ≠ t q) =
      insert p (univ.filter fun q : Fin m => Function.update s p c q ≠ t q) := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hqp : q = p
    · subst hqp; simp [Function.update_self, htp, hsp]
    · simp [hqp]
  have hnotmem : p ∉ univ.filter fun q : Fin m => Function.update s p c q ≠ t q := by
    simp [Function.update_self, htp]
  rw [hsub, card_insert_of_notMem hnotmem]

/-- **Soundness of `treeSearch`**: every returned string `sHat` is a valid Hamming closest string
within distance `Δ` of the starting candidate `s`. -/
theorem treeSearch_sound {k m : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin m → α)) (d Δ : ℕ) {s sHat : Fin m → α}
    (h : treeSearch S d Δ s = some sHat) :
    IsHammingClosestString S d sHat ∧ hammingDist s sHat ≤ Δ := by
  induction Δ generalizing s with
  | zero =>
    unfold treeSearch at h
    split_ifs at h with hsol
    simp only [Option.some.injEq] at h; subst h
    exact ⟨isHammingClosestString_iff.mpr hsol, by simp⟩
  | succ Δ ih =>
    unfold treeSearch at h
    split_ifs at h with hprune
    cases hfb : firstBadIdx S d s with
      | none =>
        rw [hfb] at h; simp only [Option.some.injEq] at h; subst h
        exact ⟨(firstBadIdx_none_iff S d s).mp hfb, by simp⟩
      | some iStar =>
        rw [hfb] at h
        obtain ⟨_, p, _, _, hp_some, _⟩ := List.findSome?_eq_some_iff.mp h
        obtain ⟨hsol, hdist⟩ := ih hp_some
        refine ⟨hsol, ?_⟩
        have htri := hammingDist_triangle s (Function.update s p (S iStar p)) sHat
        have hstep : hammingDist s (Function.update s p (S iStar p)) ≤ 1 := by
          rw [hammingDist_comm]
          have := hammingDist_update_le s p (S iStar p) s
          simpa using this
        omega

/-- **Completeness of `treeSearch`** (`main.tex:454-461`): if a Hamming closest string `sHat`
exists within distance `Δ` of `s`, then `treeSearch S d Δ s` succeeds (`isSome`). -/
theorem treeSearch_complete {k m : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin m → α)) (d Δ : ℕ) {s sHat : Fin m → α}
    (hsol : IsHammingClosestString S d sHat) (hdist : hammingDist s sHat ≤ Δ) :
    (treeSearch S d Δ s).isSome := by
  have hsol' : ∀ i : Fin k, hammingDist sHat (S i) ≤ d := isHammingClosestString_iff.mp hsol
  induction Δ generalizing s with
  | zero =>
    have heq : s = sHat := hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero hdist)
    subst heq
    unfold treeSearch
    simp [hsol']
  | succ Δ ih =>
    unfold treeSearch
    have hno_prune : ¬ ∃ i : Fin k, d + (Δ + 1) < hammingDist s (S i) := by
      rintro ⟨i, hi⟩
      have htri := hammingDist_triangle s sHat (S i)
      have hsi := hsol' i
      omega
    simp only [hno_prune, ↓reduceIte]
    cases hfb : firstBadIdx S d s with
    | none => simp
    | some iStar =>
      have hbad : d < hammingDist s (S iStar) := firstBadIdx_some hfb
      obtain ⟨hnod, hlen, hdiff⟩ := diffPositions_spec s (S iStar) d
      have hlen_eq : (diffPositions s (S iStar) d).length = d + 1 := by omega
      -- Pigeonhole: since `hammingDist sHat (S iStar) ≤ d < d + 1`, some `p ∈ P'` has
      -- `sHat p = S iStar p`!
      have hex_match : ∃ p ∈ diffPositions s (S iStar) d, sHat p = S iStar p := by
        by_contra hall
        push Not at hall
        have hsub : (diffPositions s (S iStar) d).toFinset ⊆
            univ.filter fun p : Fin m => sHat p ≠ S iStar p := by
          intro p hp
          exact mem_filter.mpr ⟨mem_univ p, hall p (List.mem_toFinset.mp hp)⟩
        have hcard : d + 1 ≤ hammingDist sHat (S iStar) := by
          calc d + 1 = (diffPositions s (S iStar) d).length := hlen_eq.symm
            _ = (diffPositions s (S iStar) d).toFinset.card :=
                (List.toFinset_card_of_nodup hnod).symm
            _ ≤ hammingDist sHat (S iStar) := card_le_card hsub
        have hle := hsol' iStar
        omega
      obtain ⟨p, hp_mem, hp_match⟩ := hex_match
      have hlt := hammingDist_update_lt_of_match (hdiff p hp_mem) hp_match
      have hih := ih (s := Function.update s p (S iStar p)) (by omega)
      rw [Option.isSome_iff_exists] at hih ⊢
      obtain ⟨res, hres⟩ := hih
      -- `findSome?` returns `some` whenever any element of the list maps to `some`.
      have hnot_none : ((diffPositions s (S iStar) d).findSome? fun q =>
          treeSearch S d Δ (Function.update s q (S iStar q))) ≠ none := by
        intro hnone
        have := List.findSome?_eq_none_iff.mp hnone p hp_mem
        rw [hres] at this
        simp at this
      exact Option.ne_none_iff_exists'.mp hnot_none

/-- Upper bound on the number of recursive calls of `treeSearch S d Δ s`:
`treeSearchCalls S d Δ s ≤ ∑ j ∈ range (Δ + 1), (d + 1) ^ j ≤ (d + 1) ^ (Δ + 1)` (`d ≥ 1`). -/
theorem treeSearchCalls_le {k m : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin m → α)) {d : ℕ} (hd : 1 ≤ d) (Δ : ℕ) (s : Fin m → α) :
    treeSearchCalls S d Δ s ≤ (d + 1) ^ (Δ + 1) := by
  have htight : ∀ r : ℕ, ∀ t : Fin m → α,
      treeSearchCalls S d r t ≤ ∑ j ∈ range (r + 1), (d + 1) ^ j := by
    intro r
    induction r with
    | zero => intro t; unfold treeSearchCalls; simp
    | succ r ihr =>
      intro t
      unfold treeSearchCalls
      split_ifs
      · rw [sum_range_succ']; simp
      · cases hfb' : firstBadIdx S d t with
        | none => rw [sum_range_succ']; simp
        | some jStar =>
          have hlen' : (diffPositions t (S jStar) d).length ≤ d + 1 := by
            rw [(diffPositions_spec t (S jStar) d).2.1]; exact min_le_left _ _
          have hmap_le : ((diffPositions t (S jStar) d).map fun p =>
              treeSearchCalls S d r (Function.update t p (S jStar p))).sum ≤
              (d + 1) * ∑ j ∈ range (r + 1), (d + 1) ^ j := by
            have h1 : ∀ x ∈ (diffPositions t (S jStar) d).map (fun p =>
                treeSearchCalls S d r (Function.update t p (S jStar p))),
                x ≤ ∑ j ∈ range (r + 1), (d + 1) ^ j := by
              intro x hx; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; exact ihr _
            calc _ ≤ (diffPositions t (S jStar) d).length *
                    ∑ j ∈ range (r + 1), (d + 1) ^ j := by
                  simpa using List.sum_le_length_nsmul _ _ h1
              _ ≤ (d + 1) * ∑ j ∈ range (r + 1), (d + 1) ^ j :=
                  Nat.mul_le_mul_right _ hlen'
          have hgeom : 1 + (d + 1) * ∑ j ∈ range (r + 1), (d + 1) ^ j =
              ∑ j ∈ range (r + 1 + 1), (d + 1) ^ j := by
            conv_rhs => rw [sum_range_succ']
            rw [Finset.mul_sum]
            simp only [pow_zero, pow_succ', add_comm 1]
          dsimp only
          omega
  have hgeom_le : ∑ j ∈ range (Δ + 1), (d + 1) ^ j ≤ (d + 1) ^ (Δ + 1) := by
    have hd1 : 2 ≤ d + 1 := by omega
    have hmul : ((d + 1) - 1) * ∑ j ∈ range (Δ + 1), (d + 1) ^ j =
        (d + 1) ^ (Δ + 1) - 1 := by
      clear * - hd1
      induction (Δ + 1) with
      | zero => simp
      | succ r ih =>
        rw [sum_range_succ, mul_add, ih]
        have h1 : 1 ≤ (d + 1) ^ r := Nat.one_le_pow _ _ (by omega)
        have h2 : (d + 1 - 1) * (d + 1) ^ r = (d + 1) ^ (r + 1) - (d + 1) ^ r := by
          rw [pow_succ', Nat.sub_mul, one_mul]
        rw [h2]
        have h3 : (d + 1) ^ r ≤ (d + 1) ^ (r + 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ r)
        omega
    have hd_pos : 1 ≤ (d + 1) - 1 := by omega
    calc ∑ j ∈ range (Δ + 1), (d + 1) ^ j
        ≤ ((d + 1) - 1) * ∑ j ∈ range (Δ + 1), (d + 1) ^ j :=
          Nat.le_mul_of_pos_left _ hd_pos
      _ = (d + 1) ^ (Δ + 1) - 1 := hmul
      _ ≤ (d + 1) ^ (Δ + 1) := Nat.sub_le _ _
  exact (htight Δ s).trans hgeom_le

/-- **Theorem 8 (`thm:treesearch`, Gramm et al. 2003, `main.tex:502-505`)**:
running `treeSearch S d d (S 0)` on preprocessed strings (`m ≤ k d`) decides Hamming CSP exactly
(`sound` and `complete`) in at most `(d + 1) ^ (d + 1) ≤ (2 * d) ^ (d + 1)` recursive calls
(and `O(k · d^{d + 1})` total time with incremental distance updates). -/
theorem thm_treesearch {k m d : ℕ} {α : Type*} [DecidableEq α]
    (hk : 0 < k) (hd : 1 ≤ d) (S : Fin k → (Fin m → α)) :
    let i₀ : Fin k := ⟨0, hk⟩
    ((treeSearch S d d (S i₀)).isSome ↔ HasHammingClosestString S d) ∧
    (∀ sHat, treeSearch S d d (S i₀) = some sHat → IsHammingClosestString S d sHat) ∧
    treeSearchCalls S d d (S i₀) ≤ (d + 1) ^ (d + 1) := by
  intro i₀
  refine ⟨⟨fun h => ?_, fun h => ?_⟩,
    fun sHat h => (treeSearch_sound S d d h).1, treeSearchCalls_le S hd d (S i₀)⟩
  · obtain ⟨sHat, hsHat⟩ := Option.isSome_iff_exists.mp h
    exact hasHammingClosestString_iff.mpr ⟨sHat, (treeSearch_sound S d d hsHat).1⟩
  · obtain ⟨sHat, hsol⟩ := hasHammingClosestString_iff.mp h
    exact treeSearch_complete S d d hsol
      (by rw [hammingDist_comm]; exact isHammingClosestString_iff.mp hsol i₀)

/-! #### Tree-Node Data Structure `D(j)` and Quantum Random Walk CSP (`prop:csp_hamming`) -/

/-- Modification-history data structure `D(j)` attached to a node `j : TreeNode d`
(`main.tex:551-557`): records the sequence of donor-string indices `i_r` and modified positions
`p_r` along the root-to-`j` path in `TreeSearch`, together with the resulting candidate string. -/
structure TreeNodeData (k m : ℕ) (α : Type*) where
  /-- Current candidate string reconstructed from `S 0` via the modification history. -/
  cand : Fin m → α
  /-- Donor-string indices `(i_1, ..., i_l)` along the path (empty if already solved/terminated). -/
  donors : List (Fin k)
  /-- Modified character positions `(p_1, ..., p_l)` along the path. -/
  positions : List (Fin m)

/-- Single deterministic step updating `TreeNodeData` along branch `br : Fin (d + 1)`
(`main.tex:582-585`). -/
def treeNodeStep {k m d : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin m → α)) (dat : TreeNodeData k m α) (br : Fin (d + 1)) :
    TreeNodeData k m α :=
  match firstBadIdx S d dat.cand with
  | none => dat
  | some iStar =>
    match (diffPositions dat.cand (S iStar) d)[br.1]? with
    | none => dat
    | some p =>
      ⟨Function.update dat.cand p (S iStar p), dat.donors ++ [iStar], dat.positions ++ [p]⟩

/-- Replay the `l`-step path `path : Fin l → Fin (d + 1)` from `S i₀` to compute `D(j)`
(`main.tex:552-556`). -/
def treeNodeReplay {k m d : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin m → α)) (s₀ : Fin m → α) :
    (l : ℕ) → (Fin l → Fin (d + 1)) → TreeNodeData k m α
  | 0, _ => ⟨s₀, [], []⟩
  | l + 1, path =>
    treeNodeStep S (treeNodeReplay S s₀ l (fun i => path ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      (path ⟨l, Nat.lt_succ_self l⟩)

/-- Data structure `D(j)` evaluated at a node `j : TreeNode d` (`main.tex:555`). -/
def treeNodeData {k m d : ℕ} {α : Type*} [DecidableEq α]
    (hk : 0 < k) (S : Fin k → (Fin m → α)) (j : TreeNode d) : TreeNodeData k m α :=
  treeNodeReplay S (S ⟨0, hk⟩) j.depth.1 j.path

/-- Set of marked nodes `M ⊆ TreeNode d` whose candidate string `D(j).cand` solves Hamming CSP
(`main.tex:586-595`). -/
def markedTreeNodes {k m d : ℕ} {α : Type*} [DecidableEq α]
    (hk : 0 < k) (S : Fin k → (Fin m → α)) : Finset (TreeNode d) :=
  univ.filter fun j => IsHammingClosestString S d (treeNodeData hk S j).cand

/-- **Exact tree-search marking equivalence**: `markedTreeNodes (d := d) hk S` is nonempty iff the
Hamming CSP instance `(S, d)` is solvable! -/
theorem markedTreeNodes_nonempty_iff {k m d : ℕ} {α : Type*} [DecidableEq α]
    (hk : 0 < k) (S : Fin k → (Fin m → α)) :
    (markedTreeNodes (d := d) hk S).Nonempty ↔ HasHammingClosestString S d := by
  constructor
  · rintro ⟨j, hj⟩
    exact hasHammingClosestString_iff.mpr ⟨(treeNodeData hk S j).cand, (mem_filter.mp hj).2⟩
  · intro h
    obtain ⟨sHat, hsol⟩ := hasHammingClosestString_iff.mp h
    have hsol' : ∀ i : Fin k, hammingDist sHat (S i) ≤ d := isHammingClosestString_iff.mp hsol
    -- Build a path of length `r ≤ d` decreasing `hammingDist · sHat` at every step!
    have hex_path : ∀ (Δ : ℕ) (l : ℕ) (hl : l + Δ ≤ d) (path : Fin l → Fin (d + 1)),
        hammingDist (treeNodeReplay S (S ⟨0, hk⟩) l path).cand sHat ≤ Δ →
        ∃ j : TreeNode d, IsHammingClosestString S d (treeNodeData hk S j).cand := by
      intro Δ
      induction Δ with
      | zero =>
        intro l hl path hdist
        have heq : (treeNodeReplay S (S ⟨0, hk⟩) l path).cand = sHat :=
          hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero hdist)
        refine ⟨⟨⟨l, by omega⟩, path⟩, ?_⟩
        unfold treeNodeData; rw [heq]; exact hsol
      | succ Δ ih =>
        intro l hl path hdist
        let dat := treeNodeReplay S (S ⟨0, hk⟩) l path
        cases hfb : firstBadIdx S d dat.cand with
        | none =>
          refine ⟨⟨⟨l, by omega⟩, path⟩, ?_⟩
          exact (firstBadIdx_none_iff S d dat.cand).mp hfb
        | some iStar =>
          have hbad : d < hammingDist dat.cand (S iStar) := firstBadIdx_some hfb
          obtain ⟨hnod, hlen, hdiff⟩ := diffPositions_spec dat.cand (S iStar) d
          have hlen_eq : (diffPositions dat.cand (S iStar) d).length = d + 1 := by omega
          have hex_idx : ∃ br : Fin (d + 1),
              sHat ((diffPositions dat.cand (S iStar) d)[br.1]'(by omega)) =
                S iStar ((diffPositions dat.cand (S iStar) d)[br.1]'(by omega)) := by
            by_contra hall
            push Not at hall
            have hsub : (diffPositions dat.cand (S iStar) d).toFinset ⊆
                univ.filter fun p : Fin m => sHat p ≠ S iStar p := by
              intro p hp
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hp)
              exact mem_filter.mpr ⟨mem_univ _, hall ⟨idx, by omega⟩⟩
            have hcard : d + 1 ≤ hammingDist sHat (S iStar) := by
              calc d + 1 = (diffPositions dat.cand (S iStar) d).length := hlen_eq.symm
                _ = (diffPositions dat.cand (S iStar) d).toFinset.card :=
                    (List.toFinset_card_of_nodup hnod).symm
                _ ≤ hammingDist sHat (S iStar) := card_le_card hsub
            have := hsol' iStar
            omega
          obtain ⟨br, hbr_match⟩ := hex_idx
          let p := (diffPositions dat.cand (S iStar) d)[br.1]'(by omega)
          let path' : Fin (l + 1) → Fin (d + 1) := fun r =>
            if hr : r.1 < l then path ⟨r.1, hr⟩ else br
          have hreplay : treeNodeReplay S (S ⟨0, hk⟩) (l + 1) path' =
              treeNodeStep S dat br := by
            unfold treeNodeReplay
            have hpre : (fun i : Fin l => path' ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = path := by
              ext i; simp [path', i.2]
            have hlast : path' ⟨l, Nat.lt_succ_self l⟩ = br := by simp [path']
            rw [hpre, hlast]
          have hstep_cand : (treeNodeStep S dat br).cand =
              Function.update dat.cand p (S iStar p) := by
            unfold treeNodeStep
            rw [hfb]
            dsimp only
            have hget : (diffPositions dat.cand (S iStar) d)[br.1]? = some p := by
              rw [List.getElem?_eq_getElem (by omega)]
            rw [hget]
          have hlt :=
            hammingDist_update_lt_of_match (hdiff p (List.getElem_mem (by omega))) hbr_match
          have hdist' : hammingDist dat.cand sHat ≤ Δ + 1 := hdist
          refine ih (l + 1) (by omega) path' ?_
          rw [hreplay, hstep_cand]
          omega
    obtain ⟨j, hj⟩ := hex_path d 0 (by omega) Fin.elim0 (by
      simpa [treeNodeReplay] using (hammingDist_comm (S ⟨0, hk⟩) sHat ▸ hsol' ⟨0, hk⟩))
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩

/-- **Proposition 2 (`prop:csp_hamming`, `main.tex:134-137, 506-606`)**:
combining `O(k n)` unanimous-column preprocessing (`dirtyCols_card_le_of_solvable`), the tree-node
data structure `D(j)` (`markedTreeNodes_nonempty_iff`), the perfect-tree Markov chain `treeChain`
with spectral gap `δ > 2⁻⁹ d⁻²` (`treeChain_spectralGap_gt`) and stationary marked mass
`ε = (2 d (d + 1)^d)⁻¹` (`treeStationary_marked_ge`), and MNRS quantum walk search
(`quantum_search_via_random_walk`, `tree_walk_cost_algebra`) solves the Hamming CSP with zero
false positives and failure probability at most `η` in runtime `Õ(k n + k² · d^{(d + 5) / 2})`. -/
theorem prop_csp_hamming {k n d : ℕ} {α : Type*} [DecidableEq α]
    (hk : 1 ≤ k) (hd : 1 ≤ d) (S : Fin k → (Fin n → α)) {η : ℝ} (hη : 0 < η) :
    let cols := dirtyCols S
    let e : Fin cols.card ≃ {p : Fin n // p ∈ cols} := (Fintype.equivFinOfCardEq (by simp)).symm
    let S' : Fin k → (Fin cols.card → α) := fun i q => S i (e q).1
    let P := treeChain d hd
    let π := treeStationary d hd
    let M := markedTreeNodes (d := d) (by omega : 0 < k) S'
    let ε : ℝ := (2 * (d : ℝ) * ((d + 1 : ℝ) ^ d))⁻¹
    let m := ⌈1 / Real.sqrt ε⌉₊
    let L := ⌈2 / Real.sqrt (P.spectralGap π)⌉₊
    let r := Nat.clog 2 (64 * m) + 1
    let R := ⌈6 * Real.log (1 / η)⌉₊
    -- 1. Preprocessing reduces length to `≤ k d` (if `cols.card > k d`, instance is unsolvable)
    (HasHammingClosestString S d → cols.card ≤ k * d) ∧
    -- 2. Exact equivalence between CSP solvability and `M.Nonempty`
    (HasHammingClosestString S d ↔ M.Nonempty) ∧
    -- 3. Zero false positives when unsolvable
    (¬ HasHammingClosestString S d → ∀ t, mnrsMarkedProb P π M L r t = 0) ∧
    -- 4. High-probability detection (failure prob ≤ η) when solvable
    (HasHammingClosestString S d →
      ((1 - mnrsMarkedProb P π M L r 0) *
        (1 - (m : ℝ)⁻¹ * ∑ t ∈ range m, mnrsMarkedProb P π M L r t)) ^ R ≤ η) ∧
    -- 5. Exact dominant-term complexity bound `O(k² d^{(d+5)/2})` (`main.tex:598-599`)
    ((k : ℝ) ^ 2 * (d : ℝ) ^ 2 +
      Real.sqrt (2 * (d : ℝ) * ((d + 1 : ℝ) ^ d)) *
        (Real.sqrt (2 ^ 9 * (d : ℝ) ^ 2) * ((k : ℝ) ^ 2 * (d : ℝ)) + (k : ℝ) ^ 2 * (d : ℝ)) ≤
      60 * (k : ℝ) ^ 2 * ((d : ℝ) ^ (((d : ℝ) + 5) / 2))) := by
  intro cols e S' P π M ε m L r R
  have hk0 : 0 < k := by omega
  have hπ_pos : ∀ x : TreeNode d, 0 < π x := fun x =>
    pos_iff_ne_zero.mpr (treeStationary_ne_zero d hd x)
  have hrev : P.IsReversible π := treeChain_isReversible d hd
  have hlazy : IsLazy P := treeChain_isLazy d hd
  have hnt : Nontrivial (TreeNode d) :=
    ⟨⟨⟨⟨0, by omega⟩, Fin.elim0⟩, ⟨⟨1, by omega⟩, fun _ => ⟨0, by omega⟩⟩, fun h => by
      have := congrArg (fun x : TreeNode d => x.depth.1) h
      simp at this⟩⟩
  have hgap_gt := treeChain_spectralGap_gt d hd
  rw [hlazy.absSpectralGap_eq_spectralGap hrev (treeStationary_ne_zero d hd)] at hgap_gt
  have hgap_pos : 0 < P.spectralGap π := lt_trans (by positivity) hgap_gt
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hmnrs := quantum_search_via_random_walk hπ_pos hrev hlazy hgap_pos hε_pos hη
  have hiff : HasHammingClosestString S d ↔ M.Nonempty :=
    (hasHammingClosestString_iff_restrict_dirty hk0 S).trans
      (markedTreeNodes_nonempty_iff hk0 S').symm
  refine ⟨dirtyCols_card_le_of_solvable S, hiff, ?_, ?_, tree_walk_cost_algebra k d hd⟩
  · intro hnosol t
    have hempty : M = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro j hj; exact hnosol (hiff.mpr ⟨j, hj⟩)
    rw [hempty]
    exact hmnrs.2.2.1 t
  · intro hsol
    have hM_ne : M.Nonempty := hiff.mp hsol
    have hmass : ε ≤ piMass π M := by
      simpa [ε, one_div] using treeStationary_marked_ge d hd hM_ne
    exact hmnrs.2.2.2 M hmass

/-! ### Section 4.3: Nicolas–Rivals DP & Levenshtein CSP (`prop:csp_levenshtein`,
`main.tex:139-142, 608-615`) -/

/-- Prefix-index coordinate `i_r ∈ {0, ..., n}` of a `2k`-dimensional Nicolas–Rivals lattice
vertex `v ∈ {0, ..., n}^{2k}`. -/
def nrIdx {k n : ℕ} (v : HyperlatticeVertex (2 * k) (n + 1)) (r : Fin k) : ℕ :=
  (v ⟨r.1, by omega⟩).1

/-- Edit-distance coordinate `e_r ∈ {0, ..., n}` of a `2k`-dimensional Nicolas–Rivals lattice
vertex `v ∈ {0, ..., n}^{2k}`. -/
def nrErr {k n : ℕ} (v : HyperlatticeVertex (2 * k) (n + 1)) (r : Fin k) : ℕ :=
  (v ⟨k + r.1, by omega⟩).1

/-- Core Nicolas–Rivals transition relation (`err ≤ d`) on `{0, ..., n}^{2k}` (`main.tex:608-615`):
1. Emit a character `c : α` (each string `r` either inserts `c` or aligns `c` with `S r[i_r]`).
2. Delete a character from a single string `r₀`.
3. Consume `1` unit of slack budget on a single string `r₀` while `e_{r₀} < d`. -/
def nrCoreStep {k n : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin n → α)) (d : ℕ) (u v : HyperlatticeVertex (2 * k) (n + 1)) : Prop :=
  (∀ r : Fin k, nrErr u r ≤ d ∧ nrErr v r ≤ d) ∧
  ((∃ c : α, ∀ r : Fin k,
      (nrIdx v r = nrIdx u r ∧ nrErr v r = nrErr u r + 1) ∨
      (∃ hi : nrIdx u r < n, nrIdx v r = nrIdx u r + 1 ∧
        nrErr v r = nrErr u r + if c = S r ⟨nrIdx u r, hi⟩ then 0 else 1)) ∨
    (∃ r₀ : Fin k, nrIdx u r₀ < n ∧ nrIdx v r₀ = nrIdx u r₀ + 1 ∧
      nrErr v r₀ = nrErr u r₀ + 1 ∧
      ∀ r : Fin k, r ≠ r₀ → nrIdx v r = nrIdx u r ∧ nrErr v r = nrErr u r) ∨
    (∃ r₀ : Fin k, nrErr u r₀ < d ∧ nrIdx v r₀ = nrIdx u r₀ ∧
      nrErr v r₀ = nrErr u r₀ + 1 ∧
      ∀ r : Fin k, r ≠ r₀ → nrIdx v r = nrIdx u r ∧ nrErr v r = nrErr u r))

/-- Full Nicolas–Rivals hyperlattice edge relation on `{0, ..., n}^{2k}`: `nrCoreStep` within
`err ≤ d`, plus post-completion unit climbs from `(n, ..., n, d, ..., d)` to `(n, ..., n)`
(enabled only once all `nrIdx = n` and all `nrErr ≥ d`). -/
def nrEdge {k n : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin k → (Fin n → α)) (d : ℕ) (u v : HyperlatticeVertex (2 * k) (n + 1)) : Prop :=
  nrCoreStep S d u v ∨
  ((∀ r : Fin k, nrIdx u r = n ∧ d ≤ nrErr u r) ∧
    ∃ r₀ : Fin k, nrErr u r₀ < n ∧ nrIdx v r₀ = nrIdx u r₀ ∧
      nrErr v r₀ = nrErr u r₀ + 1 ∧
      ∀ r : Fin k, r ≠ r₀ → nrIdx v r = nrIdx u r ∧ nrErr v r = nrErr u r)

/-- Every `nrEdge` transition is a valid monotone hyperlattice step (`IsHyperlatticeStep`),
provided `k ≥ 1`. -/
theorem nrEdge_isHyperlatticeStep {k n : ℕ} {α : Type*} [DecidableEq α]
    (hk : 1 ≤ k) (S : Fin k → (Fin n → α)) (d : ℕ)
    {u v : HyperlatticeVertex (2 * k) (n + 1)} (h : nrEdge S d u v) :
    IsHyperlatticeStep u v := by
  have hcoords : ∀ j : Fin (2 * k),
      (∃ r : Fin k, j = ⟨r.1, by omega⟩) ∨ (∃ r : Fin k, j = ⟨k + r.1, by omega⟩) := by
    intro j
    by_cases hj : j.1 < k
    · exact Or.inl ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨j.1 - k, by omega⟩, Fin.ext (by simp; omega)⟩
  rcases h with ⟨_, hcore⟩ | ⟨_, r₀, _, _, herr, hother⟩
  · rcases hcore with ⟨c, hc⟩ | ⟨r₀, _, hidx, herr, hother⟩ | ⟨r₀, _, hidx, herr, hother⟩
    · refine ⟨fun heq => ?_, fun j => ?_⟩
      · have h0 := hc ⟨0, hk⟩
        have hidx0 : nrIdx v ⟨0, hk⟩ = nrIdx u ⟨0, hk⟩ := by rw [heq]
        have herr0 : nrErr v ⟨0, hk⟩ = nrErr u ⟨0, hk⟩ := by rw [heq]
        rcases h0 with ⟨_, h1⟩ | ⟨_, h1, _⟩ <;> omega
      · rcases hcoords j with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · change nrIdx u r ≤ nrIdx v r ∧ nrIdx v r ≤ nrIdx u r + 1
          rcases hc r with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> omega
        · change nrErr u r ≤ nrErr v r ∧ nrErr v r ≤ nrErr u r + 1
          rcases hc r with ⟨_, h1⟩ | ⟨_, _, h1⟩
          · omega
          · split_ifs at h1 <;> omega
    · refine ⟨fun heq => ?_, fun j => ?_⟩
      · have : nrIdx v r₀ = nrIdx u r₀ := by rw [heq]
        omega
      · rcases hcoords j with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · change nrIdx u r ≤ nrIdx v r ∧ nrIdx v r ≤ nrIdx u r + 1
          by_cases hr : r = r₀
          · subst hr; omega
          · have := (hother r hr).1; omega
        · change nrErr u r ≤ nrErr v r ∧ nrErr v r ≤ nrErr u r + 1
          by_cases hr : r = r₀
          · subst hr; omega
          · have := (hother r hr).2; omega
    · refine ⟨fun heq => ?_, fun j => ?_⟩
      · have : nrErr v r₀ = nrErr u r₀ := by rw [heq]
        omega
      · rcases hcoords j with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · change nrIdx u r ≤ nrIdx v r ∧ nrIdx v r ≤ nrIdx u r + 1
          by_cases hr : r = r₀
          · subst hr; omega
          · have := (hother r hr).1; omega
        · change nrErr u r ≤ nrErr v r ∧ nrErr v r ≤ nrErr u r + 1
          by_cases hr : r = r₀
          · subst hr; omega
          · have := (hother r hr).2; omega
  · refine ⟨fun heq => ?_, fun j => ?_⟩
    · have : nrErr v r₀ = nrErr u r₀ := by rw [heq]
      omega
    · rcases hcoords j with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · change nrIdx u r ≤ nrIdx v r ∧ nrIdx v r ≤ nrIdx u r + 1
        by_cases hr : r = r₀
        · subst hr; omega
        · have := (hother r hr).1; omega
      · change nrErr u r ≤ nrErr v r ∧ nrErr v r ≤ nrErr u r + 1
        by_cases hr : r = r₀
        · subst hr; omega
        · have := (hother r hr).2; omega

private theorem levenshteinDist_cons_left_le {α : Type*} [DecidableEq α]
    (a : α) (x y : List α) : levenshteinDist (a :: x) y ≤ 1 + levenshteinDist x y := by
  cases y with
  | nil => simp [levenshteinDist_nil_right]
  | cons b ys =>
    rw [levenshteinDist_cons_cons]
    exact (min_le_right _ _).trans (min_le_left _ _)

private theorem levenshteinDist_cons_right_le {α : Type*} [DecidableEq α]
    (x : List α) (b : α) (y : List α) : levenshteinDist x (b :: y) ≤ 1 + levenshteinDist x y := by
  cases x with
  | nil => simp [levenshteinDist_nil_left]
  | cons a xs =>
    rw [levenshteinDist_cons_cons]
    exact (min_le_right _ _).trans (min_le_right _ _)

private theorem list_ofFn_drop_eq_cons {n : ℕ} {α : Type*} (f : Fin n → α) {i : ℕ} (hi : i < n) :
    (List.ofFn f).drop i = f ⟨i, hi⟩ :: (List.ofFn f).drop (i + 1) := by
  have hlen : (List.ofFn f).length = n := List.length_ofFn
  have h := List.drop_eq_getElem_cons (l := List.ofFn f) (i := i) (by omega)
  simpa [List.getElem_ofFn] using h

/-- **Exact Soundness and Completeness of Nicolas–Rivals DP (`main.tex:608-615`)**:
for `k ≥ 1`, `n ≥ 1`, and `d ≤ n`, reachability from `0^{2k}` to `n^{2k}` in `nrEdge S d` holds
iff the input strings `fun i => List.ofFn (S i)` admit a Levenshtein closest string within
distance `d`. -/
theorem nrReach_iff_solvable {k n d : ℕ} {α : Type*} [DecidableEq α]
    (hk : 1 ≤ k) (hd : d ≤ n) (S : Fin k → (Fin n → α)) :
    let vStart : HyperlatticeVertex (2 * k) (n + 1) := fun _ => ⟨0, Nat.zero_lt_succ n⟩
    let vEnd : HyperlatticeVertex (2 * k) (n + 1) := fun _ => ⟨n, Nat.lt_succ_self n⟩
    HlReach (nrEdge S d) vStart vEnd ↔
      HasLevenshteinClosestString (fun i => List.ofFn (S i)) d := by
  intro vStart vEnd
  let vGoal : HyperlatticeVertex (2 * k) (n + 1) := fun j =>
    if j.1 < k then ⟨n, Nat.lt_succ_self n⟩ else ⟨d, by omega⟩
  have hvGoal_idx : ∀ r : Fin k, nrIdx vGoal r = n := fun r => by simp [nrIdx, vGoal, r.2]
  have hvGoal_err : ∀ r : Fin k, nrErr vGoal r = d := fun r => by
    simp only [nrErr, vGoal]
    have hnot : ¬ k + r.1 < k := by omega
    simp [hnot]
  have hvStart_idx : ∀ r : Fin k, nrIdx vStart r = 0 := fun _ => rfl
  have hvStart_err : ∀ r : Fin k, nrErr vStart r = 0 := fun _ => rfl
  -- Step 1: post-completion padding from `(n, ..., n, e_r ≥ d)` to `vEnd`.
  have hpad : ∀ u : HyperlatticeVertex (2 * k) (n + 1),
      (∀ r : Fin k, nrIdx u r = n ∧ d ≤ nrErr u r) → HlReach (nrEdge S d) u vEnd := by
    intro u hu
    induction hrem : ∑ r : Fin k, (n - nrErr u r) generalizing u with
    | zero =>
      have heq : u = vEnd := by
        ext j
        by_cases hj : j.1 < k
        · have := (hu ⟨j.1, hj⟩).1; exact this
        · have hr : j.1 - k < k := by omega
          have h0 : n - nrErr u ⟨j.1 - k, hr⟩ = 0 := by
            have := Finset.sum_eq_zero_iff.mp hrem ⟨j.1 - k, hr⟩ (mem_univ _)
            exact this
          have hle : nrErr u ⟨j.1 - k, hr⟩ ≤ n := Nat.lt_succ_iff.mp (u _).2
          have hjk : (⟨k + (j.1 - k), by omega⟩ : Fin (2 * k)) = j := Fin.ext (by simp; omega)
          have hval : (u j).1 = nrErr u ⟨j.1 - k, hr⟩ := by simp [nrErr, hjk]
          change (u j).1 = n; omega
      rw [heq]; exact HlReach.refl _
    | succ rem ih =>
      have hex : ∃ r₀ : Fin k, nrErr u r₀ < n := by
        by_contra hall; push Not at hall
        have h0 : ∑ r : Fin k, (n - nrErr u r) = 0 :=
          sum_eq_zero fun r _ => Nat.sub_eq_zero_of_le (hall r)
        omega
      obtain ⟨r₀, hr₀⟩ := hex
      let u' : HyperlatticeVertex (2 * k) (n + 1) :=
        Function.update u ⟨k + r₀.1, by omega⟩ ⟨nrErr u r₀ + 1, by omega⟩
      have hu'_idx : ∀ r : Fin k, nrIdx u' r = nrIdx u r := fun r => by
        unfold nrIdx u'
        rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
      have hu'_err_r₀ : nrErr u' r₀ = nrErr u r₀ + 1 := by simp [nrErr, u']
      have hu'_err_ne : ∀ r : Fin k, r ≠ r₀ → nrErr u' r = nrErr u r := fun r hne => by
        unfold nrErr u'
        rw [Function.update_of_ne fun h => hne (Fin.ext (by
          have := congrArg Fin.val h; simp at this; omega))]
      have hedge : nrEdge S d u u' :=
        Or.inr ⟨hu, r₀, hr₀, hu'_idx r₀, hu'_err_r₀, fun r hne => ⟨hu'_idx r, hu'_err_ne r hne⟩⟩
      have hu'valid : ∀ r : Fin k, nrIdx u' r = n ∧ d ≤ nrErr u' r := fun r => by
        rw [hu'_idx r]
        by_cases hr : r = r₀
        · subst hr; exact ⟨(hu r).1, by rw [hu'_err_r₀]; have := (hu r).2; omega⟩
        · rw [hu'_err_ne r hr]; exact hu r
      have hrem' : ∑ r : Fin k, (n - nrErr u' r) = rem := by
        have hsplit := Finset.add_sum_erase univ (fun r : Fin k => n - nrErr u r) (mem_univ r₀)
        have hsplit' := Finset.add_sum_erase univ (fun r : Fin k => n - nrErr u' r) (mem_univ r₀)
        have hcong : ∑ r ∈ univ.erase r₀, (n - nrErr u' r) = ∑ r ∈ univ.erase r₀, (n - nrErr u r) :=
          sum_congr rfl fun r hr => by rw [hu'_err_ne r (mem_erase.mp hr).1]
        rw [hcong] at hsplit'
        omega
      exact HlReach.step hedge (ih u' hu'valid hrem')
  -- Step 2: core invariant linking reachability in `nrEdge S d` to suffix Levenshtein distances.
  have hcore_fwd : ∀ {u v : HyperlatticeVertex (2 * k) (n + 1)},
      HlReach (nrEdge S d) u v → (∀ r : Fin k, nrErr u r ≤ d) → v = vEnd →
      ∃ s : List α, ∀ r : Fin k,
        levenshteinDist s ((List.ofFn (S r)).drop (nrIdx u r)) + nrErr u r ≤ d := by
    intro u v huv
    induction huv with
    | refl x =>
      intro hx hxe
      subst hxe
      refine ⟨[], fun r => ?_⟩
      have hidx : nrIdx vEnd r = n := rfl
      have hdrop : (List.ofFn (S r)).drop n = [] :=
        List.drop_eq_nil_of_le (by rw [List.length_ofFn])
      rw [hidx, hdrop, levenshteinDist_nil_left, List.length_nil, zero_add]
      exact hx r
    | @step u w v hstep hrest ih =>
      intro hu_le hv_end
      rcases hstep with ⟨hbound, hcore⟩ | ⟨hu_done, _, _, _, _, _⟩
      · have hv_le : ∀ r : Fin k, nrErr w r ≤ d := fun r => (hbound r).2
        obtain ⟨s, hs⟩ := ih hv_le hv_end
        rcases hcore with ⟨c, hc⟩ | ⟨r₀, hr₀, hidx, herr, hother⟩ | ⟨r₀, _, hidx, herr, hother⟩
        · refine ⟨c :: s, fun r => ?_⟩
          rcases hc r with ⟨hi, he⟩ | ⟨hlt, hi, he⟩
          · have h1 := levenshteinDist_cons_left_le c s ((List.ofFn (S r)).drop (nrIdx u r))
            have hsr := hs r; rw [hi, he] at hsr; omega
          · rw [list_ofFn_drop_eq_cons (S r) hlt, levenshteinDist_cons_cons]
            have hsr := hs r; rw [hi, he] at hsr
            calc min _ _ + nrErr u r
                ≤ ((if c = S r ⟨nrIdx u r, hlt⟩ then 0 else 1) +
                    levenshteinDist s ((List.ofFn (S r)).drop (nrIdx u r + 1))) + nrErr u r :=
                  Nat.add_le_add_right (min_le_left _ _) _
              _ ≤ d := by omega
        · refine ⟨s, fun r => ?_⟩
          by_cases hr : r = r₀
          · subst hr
            rw [list_ofFn_drop_eq_cons (S r) hr₀]
            have h1 := levenshteinDist_cons_right_le s (S r ⟨nrIdx u r, hr₀⟩)
              ((List.ofFn (S r)).drop (nrIdx u r + 1))
            have hsr := hs r; rw [hidx, herr] at hsr; omega
          · have ho := hother r hr
            have hsr := hs r; rw [ho.1, ho.2] at hsr; exact hsr
        · refine ⟨s, fun r => ?_⟩
          by_cases hr : r = r₀
          · subst hr
            have hsr := hs r; rw [hidx, herr] at hsr; omega
          · have ho := hother r hr
            have hsr := hs r; rw [ho.1, ho.2] at hsr; exact hsr
      · -- Post-completion edge from `u` with all `nrIdx u r = n` and `nrErr u r = d`.
        refine ⟨[], fun r => ?_⟩
        have hdrop : (List.ofFn (S r)).drop n = [] :=
          List.drop_eq_nil_of_le (by rw [List.length_ofFn])
        rw [(hu_done r).1, hdrop, levenshteinDist_nil_left, List.length_nil, zero_add]
        exact hu_le r
  have hcore_bwd : ∀ (M : ℕ) (s : List α) (u : HyperlatticeVertex (2 * k) (n + 1)),
      s.length + (∑ r : Fin k, (n - nrIdx u r)) ≤ M →
      (∀ r : Fin k, levenshteinDist s ((List.ofFn (S r)).drop (nrIdx u r)) + nrErr u r ≤ d) →
      HlReach (nrEdge S d) u vEnd := by
    intro M
    induction M with
    | zero =>
      intro s u hM hs
      have hs_nil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hidx_n : ∀ r : Fin k, nrIdx u r = n := fun r => by
        have h0 : ∑ r : Fin k, (n - nrIdx u r) = 0 := by omega
        have hr0 : n - nrIdx u r = 0 := Finset.sum_eq_zero_iff.mp h0 r (mem_univ r)
        have hle : nrIdx u r ≤ n := Nat.lt_succ_iff.mp (u _).2
        omega
      -- Use Step 3 (slack) until `∀ r, nrErr u r = d`, then `hpad`!
      have hslack : ∀ (rem : ℕ) (w : HyperlatticeVertex (2 * k) (n + 1)),
          (∀ r : Fin k, nrIdx w r = n ∧ nrErr w r ≤ d) →
          ∑ r : Fin k, (d - nrErr w r) = rem → HlReach (nrEdge S d) w vEnd := by
        intro rem
        induction rem with
        | zero =>
          intro w hw hsum0
          refine hpad w fun r => ⟨(hw r).1, ?_⟩
          have hr0 : d - nrErr w r = 0 := Finset.sum_eq_zero_iff.mp hsum0 r (mem_univ r)
          omega
        | succ rem' ihw =>
          intro w hw hsum
          have hex : ∃ r₀ : Fin k, nrErr w r₀ < d := by
            by_contra hall; push Not at hall
            have h0 : ∑ r : Fin k, (d - nrErr w r) = 0 :=
              sum_eq_zero fun r _ => Nat.sub_eq_zero_of_le (hall r)
            omega
          obtain ⟨r₀, hr₀⟩ := hex
          let w' : HyperlatticeVertex (2 * k) (n + 1) :=
            Function.update w ⟨k + r₀.1, by omega⟩ ⟨nrErr w r₀ + 1, by omega⟩
          have hw'_idx : ∀ r : Fin k, nrIdx w' r = nrIdx w r := fun r => by
            unfold nrIdx w'
            rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
          have hw'_err_r₀ : nrErr w' r₀ = nrErr w r₀ + 1 := by simp [nrErr, w']
          have hw'_err_ne : ∀ r : Fin k, r ≠ r₀ → nrErr w' r = nrErr w r := fun r hne => by
            unfold nrErr w'
            rw [Function.update_of_ne fun h => hne (Fin.ext (by
              have := congrArg Fin.val h; simp at this; omega))]
          have hw'_le : ∀ r : Fin k, nrErr w' r ≤ d := fun r => by
            by_cases hr : r = r₀
            · subst hr; rw [hw'_err_r₀]; omega
            · rw [hw'_err_ne r hr]; exact (hw r).2
          have hedge : nrEdge S d w w' :=
            Or.inl ⟨fun r => ⟨(hw r).2, hw'_le r⟩,
              Or.inr (Or.inr ⟨r₀, hr₀, hw'_idx r₀, hw'_err_r₀,
                fun r hne => ⟨hw'_idx r, hw'_err_ne r hne⟩⟩)⟩
          have hrem' : ∑ r : Fin k, (d - nrErr w' r) = rem' := by
            have h1 := Finset.add_sum_erase univ (fun r : Fin k => d - nrErr w r) (mem_univ r₀)
            have h2 := Finset.add_sum_erase univ (fun r : Fin k => d - nrErr w' r) (mem_univ r₀)
            have hcong : ∑ r ∈ univ.erase r₀, (d - nrErr w' r) =
                ∑ r ∈ univ.erase r₀, (d - nrErr w r) :=
              sum_congr rfl fun r hr => by rw [hw'_err_ne r (mem_erase.mp hr).1]
            rw [hcong] at h2; omega
          exact HlReach.step hedge
            (ihw w' (fun r => ⟨by rw [hw'_idx r]; exact (hw r).1, hw'_le r⟩) hrem')
      exact hslack _ u (fun r => ⟨hidx_n r, by have := hs r; omega⟩) rfl
    | succ M ih =>
      intro s u hM hs
      -- First check if some string `r₀` with `nrIdx u r₀ < n` can delete its next character.
      by_cases hdel : ∃ r₀ : Fin k, ∃ hr₀ : nrIdx u r₀ < n,
          levenshteinDist s ((List.ofFn (S r₀)).drop (nrIdx u r₀)) =
            1 + levenshteinDist s ((List.ofFn (S r₀)).drop (nrIdx u r₀ + 1))
      · obtain ⟨r₀, hr₀, hdel_eq⟩ := hdel
        have herr_lt : nrErr u r₀ + 1 ≤ d := by have := hs r₀; omega
        let u' : HyperlatticeVertex (2 * k) (n + 1) :=
          Function.update (Function.update u ⟨r₀.1, by omega⟩ ⟨nrIdx u r₀ + 1, by omega⟩)
            ⟨k + r₀.1, by omega⟩ ⟨nrErr u r₀ + 1, by omega⟩
        have hu'_idx_r₀ : nrIdx u' r₀ = nrIdx u r₀ + 1 := by
          unfold nrIdx u'
          rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega),
            Function.update_self]
          rfl
        have hu'_err_r₀ : nrErr u' r₀ = nrErr u r₀ + 1 := by simp [nrErr, u']
        have hu'_other : ∀ r : Fin k, r ≠ r₀ → nrIdx u' r = nrIdx u r ∧ nrErr u' r = nrErr u r := by
          intro r hne
          constructor
          · unfold nrIdx u'
            rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega),
              Function.update_of_ne (fun h => hne (Fin.ext (by
                have := congrArg Fin.val h; simpa using this)))]
          · unfold nrErr u'
            rw [Function.update_of_ne (fun h => hne (Fin.ext (by
                have := congrArg Fin.val h; simp at this; omega))),
              Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]
        have hs' : ∀ r : Fin k,
            levenshteinDist s ((List.ofFn (S r)).drop (nrIdx u' r)) + nrErr u' r ≤ d := fun r => by
          by_cases hr : r = r₀
          · subst hr; rw [hu'_idx_r₀, hu'_err_r₀]; have := hs r; omega
          · rw [(hu'_other r hr).1, (hu'_other r hr).2]; exact hs r
        have hedge : nrEdge S d u u' :=
          Or.inl ⟨fun r => ⟨by have := hs r; omega, by have := hs' r; omega⟩,
            Or.inr (Or.inl ⟨r₀, hr₀, hu'_idx_r₀, hu'_err_r₀, hu'_other⟩)⟩
        have hM' : s.length + ∑ r : Fin k, (n - nrIdx u' r) ≤ M := by
          have h1 := Finset.add_sum_erase univ (fun r : Fin k => n - nrIdx u r) (mem_univ r₀)
          have h2 := Finset.add_sum_erase univ (fun r : Fin k => n - nrIdx u' r) (mem_univ r₀)
          have hcong : ∑ r ∈ univ.erase r₀, (n - nrIdx u' r) =
              ∑ r ∈ univ.erase r₀, (n - nrIdx u r) :=
            sum_congr rfl fun r hr => by rw [(hu'_other r (mem_erase.mp hr).1).1]
          rw [hcong] at h2
          omega
        exact HlReach.step hedge (ih s u' hM' hs')
      · -- No deletion step needed: inspect `s`!
        cases s with
        | nil =>
          -- If `s = []`, any `r₀` with `nrIdx u r₀ < n` satisfies `hdel`, so all `nrIdx u r = n`!
          have hall_n : ∀ r : Fin k, nrIdx u r = n := fun r => by
            by_contra hne
            have hlt : nrIdx u r < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (u _).2) hne
            refine hdel ⟨r, hlt, ?_⟩
            rw [list_ofFn_drop_eq_cons (S r) hlt, levenshteinDist_nil_left,
              levenshteinDist_nil_left]
            simp; omega
          have hsum0 : ∑ r : Fin k, (n - nrIdx u r) = 0 :=
            sum_eq_zero fun r _ => by rw [hall_n r, Nat.sub_self]
          exact ih [] u (by simp [hsum0]) hs
        | cons c s' =>
          -- Emit `c`: for each `r`, choose align if optimal, else insert!
          have hchoice : ∀ r : Fin k,
              (levenshteinDist (c :: s') ((List.ofFn (S r)).drop (nrIdx u r)) =
                1 + levenshteinDist s' ((List.ofFn (S r)).drop (nrIdx u r))) ∨
              (∃ hi : nrIdx u r < n,
                levenshteinDist (c :: s') ((List.ofFn (S r)).drop (nrIdx u r)) =
                  (if c = S r ⟨nrIdx u r, hi⟩ then 0 else 1) +
                    levenshteinDist s' ((List.ofFn (S r)).drop (nrIdx u r + 1))) := by
            intro r
            by_cases hlt : nrIdx u r < n
            · have hcc := list_ofFn_drop_eq_cons (S r) hlt
              let dSub := (if c = S r ⟨nrIdx u r, hlt⟩ then 0 else 1) +
                levenshteinDist s' ((List.ofFn (S r)).drop (nrIdx u r + 1))
              let dIns := 1 + levenshteinDist s' ((List.ofFn (S r)).drop (nrIdx u r))
              let dDel := 1 + levenshteinDist (c :: s') ((List.ofFn (S r)).drop (nrIdx u r + 1))
              have hrec : levenshteinDist (c :: s') ((List.ofFn (S r)).drop (nrIdx u r)) =
                  min dSub (min dIns dDel) := by
                conv_lhs => rw [hcc]
                rw [levenshteinDist_cons_cons, ← hcc]
              have hnot_del : levenshteinDist (c :: s') ((List.ofFn (S r)).drop (nrIdx u r)) ≠
                  dDel := fun heq => hdel ⟨r, hlt, heq⟩
              rcases min_choice dSub (min dIns dDel) with h1 | h2
              · exact Or.inr ⟨hlt, hrec.trans h1⟩
              · rcases min_choice dIns dDel with h3 | h4
                · exact Or.inl (hrec.trans (h2.trans h3))
                · exact absurd (hrec.trans (h2.trans h4)) hnot_del
            · left
              have hn : nrIdx u r = n := le_antisymm (Nat.lt_succ_iff.mp (u _).2) (not_lt.mp hlt)
              have hdrop : (List.ofFn (S r)).drop n = [] :=
                List.drop_eq_nil_of_le (by rw [List.length_ofFn])
              rw [hn, hdrop, levenshteinDist_nil_right, levenshteinDist_nil_right]
              simp; omega
          classical
          let useIns : Fin k → Prop := fun r =>
            levenshteinDist (c :: s') ((List.ofFn (S r)).drop (nrIdx u r)) =
              1 + levenshteinDist s' ((List.ofFn (S r)).drop (nrIdx u r))
          let nextIdx : Fin k → ℕ := fun r => if useIns r then nrIdx u r else nrIdx u r + 1
          let nextErr : Fin k → ℕ := fun r =>
            if useIns r then nrErr u r + 1
            else if hi : nrIdx u r < n then
              nrErr u r + if c = S r ⟨nrIdx u r, hi⟩ then 0 else 1
            else nrErr u r
          have hnext_bound : ∀ r : Fin k,
              nextIdx r ≤ n ∧ nextErr r ≤ d ∧
              levenshteinDist s' ((List.ofFn (S r)).drop (nextIdx r)) + nextErr r ≤ d := by
            intro r
            by_cases hins : useIns r
            · have hsr := hs r
              have hle_i : nrIdx u r ≤ n := Nat.lt_succ_iff.mp (u _).2
              simp only [nextIdx, nextErr, hins, ↓reduceIte]
              dsimp only [useIns] at hins
              omega
            · rcases hchoice r with h1 | ⟨hlt, h2⟩
              · exact absurd h1 hins
              · have hsr := hs r
                simp only [nextIdx, nextErr, hins, ↓reduceIte, hlt, ↓reduceDIte]
                omega
          let u' : HyperlatticeVertex (2 * k) (n + 1) := fun j =>
            if hj : j.1 < k then
              ⟨nextIdx ⟨j.1, hj⟩, by have := (hnext_bound ⟨j.1, hj⟩).1; omega⟩
            else
              ⟨nextErr ⟨j.1 - k, by omega⟩, by
                have := (hnext_bound ⟨j.1 - k, by omega⟩).2.1; omega⟩
          have hu'_idx : ∀ r : Fin k, nrIdx u' r = nextIdx r := fun r => by simp [nrIdx, u', r.2]
          have hu'_err : ∀ r : Fin k, nrErr u' r = nextErr r := fun r => by
            simp only [nrErr, u']
            have hnot : ¬ k + r.1 < k := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
          have hedge : nrEdge S d u u' := by
            refine Or.inl ⟨fun r =>
                ⟨by have := hs r; omega, by rw [hu'_err r]; exact (hnext_bound r).2.1⟩,
              Or.inl ⟨c, fun r => ?_⟩⟩
            rw [hu'_idx r, hu'_err r]
            by_cases hins : useIns r
            · left; simp [nextIdx, nextErr, hins]
            · rcases hchoice r with h1 | ⟨hlt, _⟩
              · exact absurd h1 hins
              · right; exact ⟨hlt, by simp [nextIdx, nextErr, hins, hlt]⟩
          have hM' : s'.length + ∑ r : Fin k, (n - nrIdx u' r) ≤ M := by
            have hsum_le : ∑ r : Fin k, (n - nrIdx u' r) ≤ ∑ r : Fin k, (n - nrIdx u r) := by
              refine sum_le_sum fun r _ => ?_
              rw [hu'_idx r]
              dsimp only [nextIdx]; split_ifs <;> omega
            simp only [List.length_cons] at hM
            omega
          exact HlReach.step hedge (ih s' u' hM' fun r => by
            rw [hu'_idx r, hu'_err r]; exact (hnext_bound r).2.2)
  rw [hasLevenshteinClosestString_iff]
  constructor
  · intro hreach
    obtain ⟨s, hs⟩ := hcore_fwd hreach (fun _ => Nat.zero_le d) rfl
    refine ⟨s, isLevenshteinClosestString_iff.mpr fun r => ?_⟩
    simpa [hvStart_idx, hvStart_err] using hs r
  · rintro ⟨s, hs⟩
    rw [isLevenshteinClosestString_iff] at hs
    exact hcore_bwd (s.length + ∑ r : Fin k, n) s vStart (by simp [hvStart_idx]) fun r => by
      simpa [hvStart_idx, hvStart_err] using hs r

/-- **Proposition 3 (`prop:csp_levenshtein`, `main.tex:139-142, 608-615`)**:
for any `k ≥ 1`, `n ≥ 1`, `σ ≥ 1`, strings `S : Fin k → (Fin n → Fin σ)`, threshold `d`, and
error `0 < η`:
* If `d ≥ n`, the empty string `[]` solves Levenshtein CSP in `O(1)` time.
* If `d ≤ n`, Levenshtein CSP reduces 1:1 (`nrReach_iff_solvable`) to reachability in the
  `2k`-dimensional hyperlattice `{0, ..., n}^{2k}` (`m = n + 1 ≥ 2`) with `O(σ · 2^k)` transition
  evaluation cost per vertex, and hyperlattice quantum dynamic programming
  (`hyperlattice_quantum_dp`) solves it in time `Õ(σ · 2^k · T(n)^{2k})` where
  `T(n) = qdpBase (n + 1)` satisfies `(n + 1) / e ≤ T(n) < n + 1` (matching `thm:qdp`,
  `main.tex:377, 611`; and for side length `n ≥ 2`, `qdpBase_bounds` gives
  `n / e ≤ qdpBase n < n`). -/
theorem prop_csp_levenshtein {σ k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (S : Fin k → (Fin n → Fin σ)) (d : ℕ) {η : ℝ} (hη : 0 < η) :
    let T := qdpBase (n + 1)
    let vStart : HyperlatticeVertex (2 * k) (n + 1) := fun _ => ⟨0, Nat.zero_lt_succ n⟩
    let vEnd : HyperlatticeVertex (2 * k) (n + 1) := fun _ => ⟨n, Nat.lt_succ_self n⟩
    ((n + 1 : ℝ) / Real.exp 1 ≤ T ∧ T < (n + 1 : ℝ)) ∧
    (n ≤ d → IsLevenshteinClosestString (fun i => List.ofFn (S i)) d []) ∧
    (d ≤ n → (HlReach (nrEdge S d) vStart vEnd ↔
      HasLevenshteinClosestString (fun i => List.ofFn (S i)) d)) ∧
    (((hlBotLayer (2 * k) (n + 1)).card : ℝ) + ((hlTopLayer (2 * k) (n + 1)).card : ℝ) ≤
      2 * T ^ (2 * k)) ∧
    (Real.sqrt (((n + 1 : ℝ)) ^ (2 * k)) * Real.sqrt ((hlSmallOffsets (2 * k)).card : ℝ) *
      (13 / 12 : ℝ) ^ (2 * k) ≤ T ^ (2 * k)) ∧
    (∃ P_out : QuantumSearchProtocol ((n + 1) ^ (2 * k))
        (Unit × Fin (Nat.sqrt ((n + 1) ^ (2 * k)) + 2)),
      P_out.queryBudget ≤ ⌈4 * Real.log (1 / η)⌉₊ * (Nat.sqrt ((n + 1) ^ (2 * k)) + 4) ∧
      (∀ x : Fin ((n + 1) ^ (2 * k)) → Bool, (∃ i, x i = true) → 1 - η ≤ P_out.successProb x) ∧
      (∀ x : Fin ((n + 1) ^ (2 * k)) → Bool, (∀ i, x i = false) → P_out.successProb x = 0)) := by
  intro T vStart vEnd
  have hm : 2 ≤ n + 1 := by omega
  obtain ⟨hlow, hhigh, hbt, hmid, hgrover⟩ := hyperlattice_quantum_dp (2 * k) (n + 1) hm hη
  refine ⟨⟨by push_cast at hlow ⊢; exact hlow, by push_cast at hhigh ⊢; exact hhigh⟩,
    fun hdn => isLevenshteinClosestString_iff.mpr fun r => by
      rw [levenshteinDist_nil_left, List.length_ofFn]; exact hdn,
    fun hdn => nrReach_iff_solvable hk hdn S,
    hbt, by push_cast at hmid ⊢; exact hmid, hgrover⟩

end Papers.arxiv_2510_15529
