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

public import Papers.arxiv_2501_01152.CatalanSetup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Height-Shifted Generalized Catalan Paths and First-Passage Decompositions

This module formalizes the height-shifted $k$-Catalan path collections and structural path
decompositions used to derive the dropped-first and dropped-last identities at the end of
Section 3 of Jun Yan's *Lattice paths enumerations weighted by ascent lengths* (`arXiv:2501.01152`)
under standard Lean axioms:

- **Height-shifted $k$-Catalan paths (`catalanFromFinset`)**: finite sets of nonnegative-altitude
  paths with step set $\{(1, k), (1, -1)\}$ from $(0, h)$ to $((k + 1) n + h, 0)$, together with
  their $h = 0$ and $n = 0$ characterizations (`catalanFromFinset_zero_height`,
  `catalanFromFinset_zero_eq`) and ascent-length nonemptiness for $1 \le n$
  (`ascentLengths_ne_nil_of_mem_catalanFromFinset_pos`).
- **First-passage and leading-block decompositions**: `sum_catalanFromFinset_succ` splits paths
  from height $h + 1$ at their first down-step to height $h$, and `sum_catalanPathFinset_of_pos`
  partitions nonempty paths in $\mathcal{C}_n^{(k)}$ by their maximal initial $(1, k)$-ascent run
  of length $\ell \in [1, n]$.

## Main declarations

- `Papers.arxiv_2501_01152.catalanFromFinset`,
  `Papers.arxiv_2501_01152.catalanFromFinset_zero_height`,
  `Papers.arxiv_2501_01152.catalanFromFinset_zero_eq`,
  `Papers.arxiv_2501_01152.catalan_ascentLengths_replicate_down`,
  `Papers.arxiv_2501_01152.ascentLengths_ne_nil_of_mem_catalanFromFinset_pos`: height-shifted
  $k$-Catalan paths and ascent-vector invariants.
- `Papers.arxiv_2501_01152.sum_catalanFromFinset_succ`,
  `Papers.arxiv_2501_01152.sum_catalanPathFinset_of_pos`: first-passage and leading-ascent
  block sum decompositions.

## Source correspondence

- `main.tex`, Section 3 (lines 319–329): shared path decomposition
  infrastructure for the dropped-first and dropped-last ascent-weighted evaluations.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset

section HeightShift

/-- Finite set of nonnegative-altitude paths with step set `catalanStepSet k` starting at `(0, h)`
and ending at `((k + 1) * n + h, 0)`. -/
noncomputable def catalanFromFinset (k : ℕ+) (h n : ℕ) : Finset (List (ℤ × ℤ)) :=
  nonnegLatticePathFinset <| finite_nonnegLatticePathSet_of_step_bounds 1
    (fun _ hs ↦ catalanStepSet_bounds k hs) (0, (h : ℤ)) (((((k : ℕ) + 1) * n + h : ℕ) : ℤ), 0)

/-- Explicit unfolding of `catalanFromFinset`. -/
theorem catalanFromFinset_def (k : ℕ+) (h n : ℕ) :
    catalanFromFinset k h n =
      nonnegLatticePathFinset (finite_nonnegLatticePathSet_of_step_bounds 1
        (fun _ hs ↦ catalanStepSet_bounds k hs) (0, (h : ℤ))
        (((((k : ℕ) + 1) * n + h : ℕ) : ℤ), 0)) := by
  rfl

@[simp, grind =]
theorem mem_catalanFromFinset_iff (k : ℕ+) (h n : ℕ) (R : List (ℤ × ℤ)) :
    R ∈ catalanFromFinset k h n ↔
      IsNonnegLatticePath (catalanStepSet k) (0, (h : ℤ))
        (((((k : ℕ) + 1) * n + h : ℕ) : ℤ), 0) R := by
  simp [catalanFromFinset]

/-- At starting height `h = 0`, `catalanFromFinset k 0 n` agrees with `catalanPathFinset k n`. -/
theorem catalanFromFinset_zero_height (k : ℕ+) (n : ℕ) :
    catalanFromFinset k 0 n = catalanPathFinset k n := by
  ext R
  simp [mem_catalanFromFinset_iff, mem_catalanPathFinset_iff]

private lemma prefix_replicate_eq {α : Type*} {Q : List α} {m : ℕ} {s : α}
    (hQ : Q <+: List.replicate m s) : Q.length ≤ m ∧ Q = List.replicate Q.length s := by
  obtain ⟨T, hT⟩ := hQ
  have hlen : Q.length ≤ m := by
    have := congrArg List.length hT
    simp only [List.length_append, List.length_replicate] at this
    omega
  have htake := congrArg (List.take Q.length) hT
  rw [List.take_left, List.take_replicate, Nat.min_eq_left hlen] at htake
  exact ⟨hlen, htake⟩

private lemma catalan_count_of_pathEnd (k : ℕ+) {R : List (ℤ × ℤ)}
    (hR : ∀ s ∈ R, s ∈ catalanStepSet k) {h : ℕ} {x : ℤ}
    (hend : pathEnd (0, (h : ℤ)) R = (x, 0)) :
    x = ((k : ℤ) + 1) * (R.count ((1 : ℤ), (k : ℤ)) : ℤ) + (h : ℤ) ∧ (R.length : ℤ) = x := by
  have hsum :
      (R.map Prod.fst).sum + (R.map Prod.snd).sum =
        ((k : ℤ) + 1) * (R.count ((1 : ℤ), (k : ℤ)) : ℤ) ∧
        (R.map Prod.fst).sum = (R.length : ℤ) := by
    clear hend x h
    induction R with
    | nil => simp
    | cons s ss ih =>
      have hih := ih fun t ht ↦ hR t (by simp [ht])
      rcases (mem_catalanStepSet_iff k s).mp (hR s (by simp)) with rfl | rfl
      · simp only [List.map_cons, List.sum_cons, List.length_cons, List.count_cons_self]
        push_cast
        exact ⟨by linarith [hih.1], by linarith [hih.2]⟩
      · have hne : ((1 : ℤ), (-1 : ℤ)) ≠ ((1 : ℤ), (k : ℤ)) := fun h ↦ by
          have := congrArg Prod.snd h
          omega
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.count_cons_of_ne hne]
        push_cast
        exact ⟨by linarith [hih.1], by linarith [hih.2]⟩
  rw [pathEnd_eq_sum, zero_add] at hend
  have h1 := congrArg Prod.fst hend
  have h2 := congrArg Prod.snd hend
  dsimp only at h1 h2
  exact ⟨by omega, by omega⟩

/-- At size `n = 0`, the only path in `catalanFromFinset k h 0` is `h` consecutive down-steps. -/
theorem catalanFromFinset_zero_eq (k : ℕ+) (h : ℕ) :
    catalanFromFinset k h 0 = {List.replicate h ((1 : ℤ), -1)} := by
  ext R
  rw [mem_singleton, mem_catalanFromFinset_iff, isNonnegLatticePath_iff]
  constructor
  · rintro ⟨hmem, hend, _⟩
    have hc := catalan_count_of_pathEnd k hmem hend
    have hk : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
    have hmul : ((k : ℤ) + 1) * (R.count ((1 : ℤ), (k : ℤ)) : ℤ) = 0 := by omega
    have hcnt : R.count ((1 : ℤ), (k : ℤ)) = 0 := by nlinarith
    refine List.eq_replicate_iff.mpr ⟨by omega, fun s hs ↦ ?_⟩
    rcases (mem_catalanStepSet_iff k s).mp (hmem s hs) with rfl | rfl
    · exact absurd (List.count_pos_iff.mpr hs) (by omega)
    · rfl
  · rintro rfl
    refine ⟨fun s hs ↦ ?_, by rw [pathEnd_eq_sum, zero_add]; simp [List.map_replicate],
      fun Q hQ ↦ ?_⟩
    · rw [(List.mem_replicate.mp hs).2]
      exact (mem_catalanStepSet_iff k _).mpr (Or.inr rfl)
    · obtain ⟨hlen, hQrep⟩ := prefix_replicate_eq hQ
      rw [hQrep, pathEnd_eq_sum]
      simp [List.map_replicate]
      omega

/-- A path of `h` consecutive down-steps `(1, -1)` has empty `(1, k)`-ascent-length vector. -/
theorem catalan_ascentLengths_replicate_down (k : ℕ+) (h : ℕ) :
    ascentLengths {((1 : ℤ), (k : ℤ))} (List.replicate h ((1 : ℤ), -1)) = [] := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.replicate_succ, ascentLengths_cons_false]
    · exact ih
    · intro hm
      have := congrArg Prod.snd (Set.mem_singleton_iff.mp hm)
      omega

/-- Any path in `catalanFromFinset k h n` with `1 ≤ n` has at least one `(1, k)`-ascent block. -/
theorem ascentLengths_ne_nil_of_mem_catalanFromFinset_pos (k : ℕ+) {h n : ℕ}
    (hn : 1 ≤ n) {R : List (ℤ × ℤ)} (hR : R ∈ catalanFromFinset k h n) :
    ascentLengths {((1 : ℤ), (k : ℤ))} R ≠ [] := by
  classical
  rw [mem_catalanFromFinset_iff] at hR
  obtain ⟨hc, _⟩ := catalan_count_of_pathEnd k hR.1 hR.pathEnd_eq
  have hk : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  have hmul : ((k : ℤ) + 1) * (n : ℤ) = ((k : ℤ) + 1) * (R.count ((1 : ℤ), (k : ℤ)) : ℤ) := by
    push_cast at hc
    omega
  have hcnt : 1 ≤ R.count ((1 : ℤ), (k : ℤ)) := by
    have : (n : ℤ) = (R.count ((1 : ℤ), (k : ℤ)) : ℤ) := by nlinarith
    omega
  have hsum := sum_map_runBlockLengths_eq_countP (fun s ↦ decide (s = ((1 : ℤ), (k : ℤ)))) R
  rw [← ascentLengths_eq_runBlockLengths (U := {((1 : ℤ), (k : ℤ))}) _ (fun s ↦ by simp)] at hsum
  intro hnil
  rw [hnil] at hsum
  simp only [List.map_nil, List.sum_nil] at hsum
  have hcp : 0 < R.countP (fun s ↦ decide (s = ((1 : ℤ), (k : ℤ)))) :=
    List.countP_pos_iff.mpr ⟨_, List.count_pos_iff.mp hcnt, by simp⟩
  omega

private lemma exists_first_drop_cat {y : ℤ} {T : List (ℤ × ℤ)} {start : ℤ × ℤ} (h0 : y ≤ start.2)
    (hend : (pathEnd start T).2 < y) :
    ∃ (A B : List (ℤ × ℤ)) (w : ℤ × ℤ),
      T = A ++ w :: B ∧ (∀ R, R <+: A → y ≤ (pathEnd start R).2) ∧
        (pathEnd start A).2 + w.2 < y := by
  induction T generalizing start with
  | nil => rw [pathEnd_nil] at hend; omega
  | cons s ss ih =>
    by_cases hlt : start.2 + s.2 < y
    · exact ⟨[], ss, s, rfl, fun R hR ↦ by rw [List.prefix_nil.mp hR, pathEnd_nil]; exact h0, hlt⟩
    · obtain ⟨A, B, w, hT, hpref, hw⟩ :=
        ih (start := (start.1 + s.1, start.2 + s.2)) (by omega)
          (by simpa [pathEnd_cons] using hend)
      refine ⟨s :: A, B, w, by simp [hT], fun R hR ↦ ?_, by simpa [pathEnd_cons] using hw⟩
      cases R with
      | nil => simpa using h0
      | cons t R' =>
        rw [List.cons_prefix_cons] at hR
        rw [hR.1, pathEnd_cons]
        exact hpref R' hR.2

private lemma not_lt_length_of_cat_append_cons {k : ℕ+} {A₁ A₂ B₁ B₂ : List (ℤ × ℤ)}
    (hA₂ : IsNonnegLatticePath (catalanStepSet k) (0, 0) ((pathEnd (0, 0) A₂).1, 0) A₂)
    (hA₁_end : (pathEnd (0, 0) A₁).2 = 0)
    (heq : A₁ ++ ((1 : ℤ), (-1 : ℤ)) :: B₁ = A₂ ++ ((1 : ℤ), (-1 : ℤ)) :: B₂) :
    ¬ A₁.length < A₂.length := by
  intro hlt
  have htake := congrArg (List.take (A₁.length + 1)) heq
  rw [List.take_append, List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left,
    List.take_succ_cons, List.take_zero, List.take_append_of_le_length (by omega)] at htake
  have hnn := hA₂.prefix_nonneg (Q := A₁ ++ [(1, -1)]) (by rw [htake]; exact List.take_prefix _ _)
  rw [pathEnd_append, pathEnd_eq_add_pathEnd_zero, hA₁_end] at hnn
  simp at hnn

private lemma isNonnegLatticePath_single_cat {S : Set (ℤ × ℤ)} {s x₀ : ℤ × ℤ}
    (hs : s ∈ S) (h0 : 0 ≤ x₀.2) (h1 : 0 ≤ x₀.2 + s.2) :
    IsNonnegLatticePath S x₀ (x₀.1 + s.1, x₀.2 + s.2) [s] := by
  rw [isNonnegLatticePath_iff]
  refine ⟨fun t ht ↦ by rw [List.mem_singleton.mp ht]; exact hs,
    pathEnd_singleton x₀ s, fun R ⟨T, hT⟩ ↦ ?_⟩
  rcases R with _ | ⟨a, _ | ⟨b, R'⟩⟩
  · simpa using h0
  · have ha : a = s := by simpa using congrArg List.head? hT
    simpa [ha, pathEnd_singleton] using h1
  · exfalso
    have hlen := congrArg List.length hT
    simp at hlen

private lemma catalan_tail_path {k : ℕ+} {P R : List (ℤ × ℤ)} {h n : ℕ} {x₀ : ℤ} {y₀ : ℕ}
    (hPR : IsNonnegLatticePath (catalanStepSet k) (0, (h : ℤ))
      (((((k : ℕ) + 1) * n + h : ℕ) : ℤ), 0) (P ++ R))
    (hendP : pathEnd (0, (h : ℤ)) P = (x₀, (y₀ : ℤ))) :
    IsNonnegLatticePath (catalanStepSet k) (0, (y₀ : ℤ))
      (((((k : ℕ) + 1) * n + h : ℕ) : ℤ) - x₀, 0) R := by
  have hR_end : pathEnd (x₀, (y₀ : ℤ)) R = (((((k : ℕ) + 1) * n + h : ℕ) : ℤ), 0) := by
    have h1 := hPR.pathEnd_eq
    rwa [pathEnd_append, hendP] at h1
  rw [← isNonnegLatticePath_translate_fst (0, (y₀ : ℤ)) _ x₀ R, zero_add, isNonnegLatticePath_iff]
  refine ⟨fun s hs ↦ hPR.step_mem (List.mem_append_right _ hs), ?_, fun Q ⟨T, hT⟩ ↦ ?_⟩
  · rw [hR_end]
    exact Prod.ext (by simp) rfl
  · have hpref := hPR.prefix_nonneg (Q := P ++ Q) ⟨T, by rw [← hT, List.append_assoc]⟩
    rwa [pathEnd_append, hendP] at hpref

private lemma catalan_count_cancel {k : ℕ+} {a n : ℕ}
    (h : ((k : ℤ) + 1) * (a : ℤ) = ((k : ℤ) + 1) * (n : ℤ)) : a = n := by
  have hk : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
  exact_mod_cast (by nlinarith : (a : ℤ) = (n : ℤ))

/-- First-passage decomposition of `catalanFromFinset k (h + 1) n` at the first down-step from
altitude `h + 1` to altitude `h`. -/
theorem sum_catalanFromFinset_succ {R : Type*} [AddCommMonoid R]
    (k : ℕ+) (h n : ℕ) (g : List (ℤ × ℤ) → R) :
    (∑ P ∈ catalanFromFinset k (h + 1) n, g P) =
      ∑ ab ∈ antidiagonal n, ∑ A ∈ catalanPathFinset k ab.1,
        ∑ B ∈ catalanFromFinset k h ab.2, g (A ++ ((1 : ℤ), -1) :: B) := by
  symm
  let S_sig := (antidiagonal n).sigma fun ab ↦
    (catalanPathFinset k ab.1).sigma fun _ ↦ catalanFromFinset k h ab.2
  rw [show (∑ ab ∈ antidiagonal n, ∑ A ∈ catalanPathFinset k ab.1,
      ∑ B ∈ catalanFromFinset k h ab.2, g (A ++ ((1 : ℤ), -1) :: B)) =
    ∑ x ∈ S_sig, g (x.2.1 ++ ((1 : ℤ), -1) :: x.2.2) by simp only [S_sig, Finset.sum_sigma']]
  refine sum_bij (fun x _ ↦ x.2.1 ++ ((1 : ℤ), -1) :: x.2.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨ab, A, B⟩ hx
    simp only [S_sig, mem_sigma, mem_antidiagonal, mem_catalanPathFinset_iff,
      mem_catalanFromFinset_iff] at hx
    rcases hx with ⟨hab, hA, hB⟩
    rw [mem_catalanFromFinset_iff]
    have htrA : IsNonnegLatticePath (catalanStepSet k) (0, ((h + 1 : ℕ) : ℤ))
        (((((k : ℕ) + 1) * ab.1 : ℕ) : ℤ), ((h + 1 : ℕ) : ℤ)) A := by
      rw [isNonnegLatticePath_iff]
      refine ⟨fun s hs ↦ hA.step_mem hs, ?_, fun Q hQ ↦ ?_⟩
      · have htr := pathEnd_translate (0, 0) (0, ((h + 1 : ℕ) : ℤ)) A
        simp only [zero_add] at htr
        rw [htr, hA.pathEnd_eq]
        simp
      · have htr := congrArg Prod.snd (pathEnd_translate (0, 0) (0, ((h + 1 : ℕ) : ℤ)) Q)
        simp only [zero_add] at htr
        have := hA.prefix_nonneg hQ
        omega
    have hw := isNonnegLatticePath_single_cat (S := catalanStepSet k)
      (x₀ := (((((k : ℕ) + 1) * ab.1 : ℕ) : ℤ), ((h + 1 : ℕ) : ℤ)))
      ((mem_catalanStepSet_iff k _).mpr (Or.inr rfl)) (by omega) (by omega)
    have hB_shift := (isNonnegLatticePath_translate_fst (S := catalanStepSet k) (0, (h : ℤ))
      (((((k : ℕ) + 1) * ab.2 + h : ℕ) : ℤ), 0) (((((k : ℕ) + 1) * ab.1 + 1 : ℕ) : ℤ)) B).mpr hB
    have hw' : IsNonnegLatticePath (catalanStepSet k)
        (((((k : ℕ) + 1) * ab.1 : ℕ) : ℤ), ((h + 1 : ℕ) : ℤ))
        (((((k : ℕ) + 1) * ab.1 + 1 : ℕ) : ℤ), (h : ℤ)) [((1 : ℤ), -1)] := by
      convert hw using 2 <;> dsimp only <;> push_cast <;> ring
    have hB_shift' : IsNonnegLatticePath (catalanStepSet k)
        (((((k : ℕ) + 1) * ab.1 + 1 : ℕ) : ℤ), (h : ℤ))
        (((((k : ℕ) + 1) * n + (h + 1) : ℕ) : ℤ), 0) B := by
      convert hB_shift using 2
      · simp
      · rw [← hab, mul_add]
        push_cast
        ring
    simpa [List.append_assoc] using (htrA.append hw').append hB_shift'
  · rintro ⟨ab₁, A₁, B₁⟩ hx₁ ⟨ab₂, A₂, B₂⟩ hx₂ heq
    simp only [S_sig, mem_sigma, mem_antidiagonal, mem_catalanPathFinset_iff,
      mem_catalanFromFinset_iff] at hx₁ hx₂
    have hA₁e : (pathEnd (0, 0) A₁).2 = 0 := by rw [hx₁.2.1.pathEnd_eq]
    have hA₂e : (pathEnd (0, 0) A₂).2 = 0 := by rw [hx₂.2.1.pathEnd_eq]
    have hA₁p : IsNonnegLatticePath (catalanStepSet k) (0, 0) ((pathEnd (0, 0) A₁).1, 0) A₁ := by
      rw [hx₁.2.1.pathEnd_eq]
      exact hx₁.2.1
    have hA₂p : IsNonnegLatticePath (catalanStepSet k) (0, 0) ((pathEnd (0, 0) A₂).1, 0) A₂ := by
      rw [hx₂.2.1.pathEnd_eq]
      exact hx₂.2.1
    have hlen : A₁.length = A₂.length := Nat.le_antisymm
      (not_lt.mp (not_lt_length_of_cat_append_cons hA₁p hA₂e heq.symm))
      (not_lt.mp (not_lt_length_of_cat_append_cons hA₂p hA₁e heq))
    have hAB := List.append_inj heq hlen
    injection hAB.2 with _ hB
    have hA : A₁ = A₂ := hAB.1
    have ha : ab₁.1 = ab₂.1 := by
      have h1 := congrArg Prod.fst hx₁.2.1.pathEnd_eq
      have h2 := congrArg Prod.fst hx₂.2.1.pathEnd_eq
      rw [hA] at h1
      have he : (((((k : ℕ) + 1) * ab₁.1 : ℕ) : ℤ)) = ((((k : ℕ) + 1) * ab₂.1 : ℕ) : ℤ) :=
        h1.symm.trans h2
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (by exact_mod_cast he)
    cases Prod.ext ha (by omega : ab₁.2 = ab₂.2)
    cases hA
    cases hB
    rfl
  · intro P hP
    rw [mem_catalanFromFinset_iff] at hP
    obtain ⟨A, B, w, rfl, hprefA, hltA⟩ := exists_first_drop_cat (y := ((h + 1 : ℕ) : ℤ)) le_rfl
      (by rw [hP.pathEnd_eq]; dsimp only; omega)
    have hAw : ((h + 1 : ℕ) : ℤ) ≤ (pathEnd (0, ((h + 1 : ℕ) : ℤ)) A).2 :=
      hprefA A List.prefix_rfl
    have hw_eq : w = ((1 : ℤ), -1) := by
      rcases (mem_catalanStepSet_iff k w).mp (hP.step_mem (by simp)) with rfl | rfl
      · have hk : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
        omega
      · rfl
    subst hw_eq
    have hA_tr : (pathEnd (0, 0) A).2 = 0 := by
      have htr := congrArg Prod.snd (pathEnd_translate (0, 0) (0, ((h + 1 : ℕ) : ℤ)) A)
      simp only [zero_add] at htr
      omega
    have hA_mem : ∀ s ∈ A, s ∈ catalanStepSet k := fun _ h ↦ hP.step_mem (List.mem_append_left _ h)
    have hA_cnt := catalan_count_of_pathEnd k hA_mem
      (Prod.ext rfl hA_tr : pathEnd (0, 0) A = ((pathEnd (0, 0) A).1, 0))
    let a := A.count ((1 : ℤ), (k : ℤ))
    have hA_path : IsNonnegLatticePath (catalanStepSet k) (0, 0)
        (((((k : ℕ) + 1) * a : ℕ) : ℤ), 0) A := by
      rw [isNonnegLatticePath_iff]
      refine ⟨hA_mem, Prod.ext (by push_cast; exact hA_cnt.1) hA_tr, fun Q hQ ↦ ?_⟩
      have htr := congrArg Prod.snd (pathEnd_translate (0, 0) (0, ((h + 1 : ℕ) : ℤ)) Q)
      simp only [zero_add] at htr
      have := hprefA Q hQ
      omega
    have hP_end : pathEnd (0, ((h + 1 : ℕ) : ℤ)) (A ++ [((1 : ℤ), -1)]) =
        (((((k : ℕ) + 1) * a + 1 : ℕ) : ℤ), (h : ℤ)) := by
      have htr := pathEnd_translate (0, 0) (0, ((h + 1 : ℕ) : ℤ)) A
      simp only [zero_add] at htr
      rw [pathEnd_append, htr, hA_path.pathEnd_eq, zero_add, pathEnd_singleton]
      exact Prod.ext (by dsimp only; push_cast; ring) (by dsimp only; push_cast; ring)
    have hB_tail := catalan_tail_path (P := A ++ [((1 : ℤ), -1)]) (R := B)
      (by simpa [List.append_assoc] using hP) hP_end
    have hB_cnt := catalan_count_of_pathEnd k (fun s hs ↦ hB_tail.step_mem hs) hB_tail.pathEnd_eq
    let b := B.count ((1 : ℤ), (k : ℤ))
    have hab : a + b = n := catalan_count_cancel (k := k) (by
      have hfst := hB_cnt.1; push_cast at hfst ⊢; linarith)
    have hB_path : IsNonnegLatticePath (catalanStepSet k) (0, (h : ℤ))
        (((((k : ℕ) + 1) * b + h : ℕ) : ℤ), 0) B := by
      convert hB_tail using 2
      rw [← hab, mul_add]
      push_cast
      ring
    refine ⟨⟨(a, b), A, B⟩, ?_, rfl⟩
    simp only [S_sig, mem_sigma, mem_antidiagonal, mem_catalanPathFinset_iff,
      mem_catalanFromFinset_iff]
    exact ⟨hab, hA_path, hB_path⟩

private def splitLeadingUCat (k : ℕ+) : List (ℤ × ℤ) → ℕ × List (ℤ × ℤ)
  | s :: ss =>
    if s = ((1 : ℤ), (k : ℤ)) then
      let res := splitLeadingUCat k ss
      (res.1 + 1, res.2)
    else (0, s :: ss)
  | [] => (0, [])

private lemma splitLeadingUCat_spec (k : ℕ+) (C : List (ℤ × ℤ)) :
    C = List.replicate (splitLeadingUCat k C).1 ((1 : ℤ), (k : ℤ)) ++ (splitLeadingUCat k C).2 ∧
      ((splitLeadingUCat k C).2 = [] ∨
        ∃ b R, (splitLeadingUCat k C).2 = b :: R ∧ b ≠ ((1 : ℤ), (k : ℤ))) := by
  induction C with
  | nil => simp [splitLeadingUCat]
  | cons s ss ih =>
    rw [splitLeadingUCat]
    split_ifs with hs
    · obtain ⟨h1, h2⟩ := ih
      refine ⟨?_, h2⟩
      rw [hs, List.replicate_succ, List.cons_append, List.cons.injEq]
      exact ⟨rfl, h1⟩
    · exact ⟨rfl, Or.inr ⟨s, ss, rfl, hs⟩⟩

private lemma splitLeadingUCat_replicate_cons (k : ℕ+) (ℓ : ℕ) {b : ℤ × ℤ}
    (hb : b ≠ ((1 : ℤ), (k : ℤ))) (R : List (ℤ × ℤ)) :
    splitLeadingUCat k (List.replicate ℓ ((1 : ℤ), (k : ℤ)) ++ b :: R) = (ℓ, b :: R) := by
  induction ℓ with
  | zero => simp [splitLeadingUCat, hb]
  | succ ℓ ih => rw [List.replicate_succ, List.cons_append, splitLeadingUCat, ite_eq_left rfl, ih]

/-- Leading-ascent block decomposition of `catalanPathFinset k n` for `1 ≤ n` into a maximal
initial run of `ℓ` steps `(1, k)` (`1 ≤ ℓ ≤ n`), a separating down-step `(1, -1)`, and a suffix
in `catalanFromFinset k (k * ℓ - 1) (n - ℓ)`. -/
theorem sum_catalanPathFinset_of_pos {R : Type*} [AddCommMonoid R]
    (k : ℕ+) {n : ℕ} (hn : 1 ≤ n) (g : List (ℤ × ℤ) → R) :
    (∑ C ∈ catalanPathFinset k n, g C) =
      ∑ ℓ ∈ Icc 1 n, ∑ P ∈ catalanFromFinset k ((k : ℕ) * ℓ - 1) (n - ℓ),
        g (List.replicate ℓ ((1 : ℤ), (k : ℤ)) ++ ((1 : ℤ), -1) :: P) := by
  symm
  let S_sig := (Icc 1 n).sigma fun ℓ ↦ catalanFromFinset k ((k : ℕ) * ℓ - 1) (n - ℓ)
  rw [show (∑ ℓ ∈ Icc 1 n, ∑ P ∈ catalanFromFinset k ((k : ℕ) * ℓ - 1) (n - ℓ),
      g (List.replicate ℓ ((1 : ℤ), (k : ℤ)) ++ ((1 : ℤ), -1) :: P)) =
    ∑ x ∈ S_sig, g (List.replicate x.1 ((1 : ℤ), (k : ℤ)) ++ ((1 : ℤ), -1) :: x.2) by
    simp only [S_sig, Finset.sum_sigma']]
  refine sum_bij (fun x _ ↦ List.replicate x.1 ((1 : ℤ), (k : ℤ)) ++ ((1 : ℤ), -1) :: x.2)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨ℓ, P⟩ hx
    simp only [S_sig, mem_sigma, mem_Icc, mem_catalanFromFinset_iff] at hx
    rcases hx with ⟨⟨hℓ1, hℓn⟩, hP⟩
    rw [mem_catalanPathFinset_iff]
    have hU : IsNonnegLatticePath (catalanStepSet k) (0, 0)
        ((ℓ : ℤ), ((k : ℕ) * ℓ : ℤ)) (List.replicate ℓ ((1 : ℤ), (k : ℤ))) := by
      rw [isNonnegLatticePath_iff]
      refine ⟨fun s hs ↦ ?_, by rw [pathEnd_eq_sum]; simp [List.map_replicate]; ring, fun Q hQ ↦ ?_⟩
      · rw [(List.mem_replicate.mp hs).2]
        exact (mem_catalanStepSet_iff k _).mpr (Or.inl rfl)
      · obtain ⟨_, hQrep⟩ := prefix_replicate_eq hQ
        rw [hQrep, pathEnd_eq_sum]
        simp [List.map_replicate]
    have hkℓ : 1 ≤ (k : ℕ) * ℓ := Nat.mul_pos k.pos hℓ1
    have hw := isNonnegLatticePath_single_cat (S := catalanStepSet k)
      (x₀ := ((ℓ : ℤ), ((k : ℕ) * ℓ : ℤ)))
      ((mem_catalanStepSet_iff k _).mpr (Or.inr rfl)) (by positivity) (by omega)
    have hP_shift := (isNonnegLatticePath_translate_fst (S := catalanStepSet k)
      (0, (((k : ℕ) * ℓ - 1 : ℕ) : ℤ))
      (((((k : ℕ) + 1) * (n - ℓ) + ((k : ℕ) * ℓ - 1) : ℕ) : ℤ), 0) ((ℓ : ℤ) + 1) P).mpr hP
    have hw' : IsNonnegLatticePath (catalanStepSet k) ((ℓ : ℤ), ((k : ℕ) * ℓ : ℤ))
        ((ℓ : ℤ) + 1, (((k : ℕ) * ℓ - 1 : ℕ) : ℤ)) [((1 : ℤ), -1)] := by
      convert hw using 2
      dsimp only
      rw [Nat.cast_sub hkℓ]
      push_cast
      ring
    have hP_shift' : IsNonnegLatticePath (catalanStepSet k)
        ((ℓ : ℤ) + 1, (((k : ℕ) * ℓ - 1 : ℕ) : ℤ)) (((((k : ℕ) + 1) * n : ℕ) : ℤ), 0) P := by
      convert hP_shift using 2
      · simp
      · have hnat : ((k : ℕ) + 1) * (n - ℓ) + ((k : ℕ) + 1) * ℓ = ((k : ℕ) + 1) * n := by
          rw [← mul_add, Nat.sub_add_cancel hℓn]
        have hz : (((k : ℕ) + 1) * (n - ℓ) : ℤ) + (((k : ℕ) + 1) * ℓ : ℤ) =
            (((k : ℕ) + 1) * n : ℤ) := by exact_mod_cast hnat
        rw [Nat.cast_add, Nat.cast_sub hkℓ]
        push_cast at hz ⊢
        linarith
    simpa [List.append_assoc] using (hU.append hw').append hP_shift'
  · rintro ⟨ℓ₁, P₁⟩ _ ⟨ℓ₂, P₂⟩ _ heq
    have hne : ((1 : ℤ), (-1 : ℤ)) ≠ ((1 : ℤ), (k : ℤ)) := fun h ↦ by
      have := congrArg Prod.snd h
      omega
    have h1 := splitLeadingUCat_replicate_cons k ℓ₁ hne P₁
    have h2 := splitLeadingUCat_replicate_cons k ℓ₂ hne P₂
    rw [heq, h2] at h1
    simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h1
    rcases h1 with ⟨rfl, rfl⟩
    rfl
  · intro C hC
    rw [mem_catalanPathFinset_iff] at hC
    obtain ⟨hC_eq, hrest⟩ := splitLeadingUCat_spec k C
    set ℓ := (splitLeadingUCat k C).1
    set rest := (splitLeadingUCat k C).2
    have hℓ1 : 1 ≤ ℓ := by
      by_contra hℓ0
      have hℓz : ℓ = 0 := by omega
      rw [hℓz, List.replicate_zero, List.nil_append] at hC_eq
      rcases hrest with hnil | ⟨b, P, hbr, hb⟩
      · have he := congrArg Prod.fst hC.pathEnd_eq
        rw [hC_eq, hnil, pathEnd_nil] at he
        dsimp only at he
        have hmul0 : ((k : ℕ) + 1) * n = 0 := by exact_mod_cast he.symm
        have hk1 : 1 ≤ (k : ℕ) := k.pos
        nlinarith
      · have hpre := hC.prefix_nonneg (Q := [b]) ⟨P, by rw [hC_eq, hbr]; rfl⟩
        rcases (mem_catalanStepSet_iff k b).mp (hC.step_mem (by rw [hC_eq, hbr]; simp)) with
          rfl | rfl
        · exact hb rfl
        · simp at hpre
    have hrest_ne : rest ≠ [] := by
      intro hnil
      rw [hnil, List.append_nil] at hC_eq
      have h2 := congrArg Prod.snd (hC.pathEnd_eq.symm.trans (by rw [hC_eq, pathEnd_eq_sum]))
      simp only [List.map_replicate, List.sum_replicate, zero_add] at h2
      have hk : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast k.pos
      have hℓ0 : (splitLeadingUCat k C).1 = 0 := by
        exact_mod_cast (mul_eq_zero.mp h2.symm).resolve_right (by omega)
      exact absurd hℓ1 (by change ¬ 1 ≤ (splitLeadingUCat k C).1; omega)
    rcases hrest with hnil | ⟨b, P, hb_eq, hb_ne⟩
    · exact absurd hnil hrest_ne
    have hb_eq_down : b = ((1 : ℤ), -1) := by
      rcases (mem_catalanStepSet_iff k b).mp (hC.step_mem (by rw [hC_eq, hb_eq]; simp)) with
        rfl | rfl
      · exact absurd rfl hb_ne
      · rfl
    subst hb_eq_down
    have hCR : C = List.replicate ℓ ((1 : ℤ), (k : ℤ)) ++ ((1 : ℤ), -1) :: P := by
      rwa [hb_eq] at hC_eq
    have hkℓ : 1 ≤ (k : ℕ) * ℓ := Nat.mul_pos k.pos hℓ1
    have hprefix_end : pathEnd (0, 0) (List.replicate ℓ ((1 : ℤ), (k : ℤ)) ++ [((1 : ℤ), -1)]) =
        ((ℓ : ℤ) + 1, (((k : ℕ) * ℓ - 1 : ℕ) : ℤ)) := by
      rw [pathEnd_eq_sum]
      simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
        List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, add_zero, zero_add]
      exact Prod.ext (by dsimp only; simp) (by dsimp only; rw [Nat.cast_sub hkℓ]; push_cast; ring)
    have hC' : IsNonnegLatticePath (catalanStepSet k) (0, (0 : ℕ))
        (((((k : ℕ) + 1) * n + 0 : ℕ) : ℤ), 0)
        ((List.replicate ℓ ((1 : ℤ), (k : ℤ)) ++ [((1 : ℤ), -1)]) ++ P) := by
      simpa [← hCR, List.append_assoc] using hC
    have hP_tail := catalan_tail_path
      (P := List.replicate ℓ ((1 : ℤ), (k : ℤ)) ++ [((1 : ℤ), -1)]) (R := P) hC' hprefix_end
    have hP_cnt := catalan_count_of_pathEnd k (fun s hs ↦ hP_tail.step_mem hs) hP_tail.pathEnd_eq
    have hℓn : ℓ ≤ n := by
      have htot := catalan_count_cancel (k := k) (a := ℓ + P.count ((1 : ℤ), (k : ℤ))) (n := n) (by
        have hfst := hP_cnt.1; rw [Nat.cast_sub hkℓ] at hfst; push_cast at hfst ⊢; linarith)
      omega
    have hP_path : IsNonnegLatticePath (catalanStepSet k) (0, (((k : ℕ) * ℓ - 1 : ℕ) : ℤ))
        (((((k : ℕ) + 1) * (n - ℓ) + ((k : ℕ) * ℓ - 1) : ℕ) : ℤ), 0) P := by
      convert hP_tail using 2
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hkℓ]
      have hnat : ((k : ℕ) + 1) * (n - ℓ) + ((k : ℕ) + 1) * ℓ = ((k : ℕ) + 1) * n := by
        rw [← mul_add, Nat.sub_add_cancel hℓn]
      have hz : (((k : ℕ) + 1) * (n - ℓ) : ℤ) + (((k : ℕ) + 1) * ℓ : ℤ) =
          (((k : ℕ) + 1) * n : ℤ) := by exact_mod_cast hnat
      push_cast at hz ⊢
      linarith
    refine ⟨⟨ℓ, P⟩, ?_, hCR.symm⟩
    simp only [S_sig, mem_sigma, mem_Icc, mem_catalanFromFinset_iff]
    exact ⟨⟨hℓ1, hℓn⟩, hP_path⟩

end HeightShift

end Papers.arxiv_2501_01152
