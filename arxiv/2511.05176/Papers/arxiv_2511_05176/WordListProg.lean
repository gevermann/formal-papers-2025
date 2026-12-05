module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05176.BivarProg
public import Papers.arxiv_2511_05176.Interpolation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Candidate Filtering, Deduplication, and Point Partitioning

Deterministic `FieldProg F` subroutines for received-word agreement counting, bounded-degree
polynomial equality testing and deduplication, threshold-based candidate list filtering, and
bivariate zero-point index partitioning under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.countAgreeProg`, `Papers.arxiv_2511_05176.countAgreeProg_spec`:
  deterministic received-word agreement counter.
* `Papers.arxiv_2511_05176.polyEqBoundedProg`, `Papers.arxiv_2511_05176.polyEqBoundedProg_spec`,
  `Papers.arxiv_2511_05176.memPolyListProg`, `Papers.arxiv_2511_05176.memPolyListProg_spec`,
  `Papers.arxiv_2511_05176.dedupPolyListProg`, `Papers.arxiv_2511_05176.dedupPolyListProg_spec`:
  bounded-degree univariate polynomial equality, membership, and deduplication.
* `Papers.arxiv_2511_05176.filterAgreeProg`, `Papers.arxiv_2511_05176.filterAgreeProg_spec`,
  `Papers.arxiv_2511_05176.filterThreshCandidatesProg`,
  `Papers.arxiv_2511_05176.filterThreshCandidatesProg_spec`,
  `Papers.arxiv_2511_05176.filterValidCandidatesProg`,
  `Papers.arxiv_2511_05176.filterValidCandidatesProg_spec`: candidate filtering by agreement
  threshold and Sudan agreement threshold.
* `Papers.arxiv_2511_05176.partitionZeroPointsProg`,
  `Papers.arxiv_2511_05176.partitionZeroPointsProg_spec`: deterministic partitioning of received
  indices by vanishing of a bivariate polynomial.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  Section 4 (`\label{sec:sudan}`, Algorithm 1) and Section 5.2 (`\label{algo:det-gs-algo}`,
  candidate agreement verification and zero-set partitioning).
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate

universe u

/-! ### 1. Received-Word Agreement Counting -/

/-- Deterministically counts the coordinates `j : Fin n` where `f.eval (w j).1 = (w j).2` for a
univariate polynomial `f` of degree at most `d`. -/
noncomputable def countAgreeProg {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (f : F[X]) (d : ℕ) : FieldProg F ℕ :=
  (FieldProg.listMapProg (fun j : Fin n ↦
    (polyEvalProg f (w j).1 d).bind fun y ↦ FieldProg.eqOp y (w j).2)
    (List.finRange n)).map fun bs ↦ bs.count true

/-- Correctness and operation-count bound for `countAgreeProg` when `f.natDegree ≤ d`. -/
theorem countAgreeProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (f : F[X]) (d : ℕ) (hf : f.natDegree ≤ d) :
    (countAgreeProg w f d).eval = wordAgreement w f ∧
      (countAgreeProg w f d).cost ≤ n * (2 * d + 4) := by
  refine ⟨?_, ?_⟩
  · simp only [countAgreeProg, FieldProg.eval_map, FieldProg.eval_listMapProg,
      FieldProg.eval_bind, eval_polyEvalProg f _ d hf, FieldProg.eval_eqOp,
      wordAgreement_def, wordAgreeSet_def]
    rw [List.count_eq_countP, List.countP_map, ← List.toFinset_finRange n]
    have hfilt : (List.finRange n).countP
          ((fun x ↦ x == true) ∘ fun j ↦ decide (f.eval (w j).1 = (w j).2)) =
        ((List.finRange n).filter (fun j ↦ decide (f.eval (w j).1 = (w j).2))).length := by
      rw [List.countP_eq_length_filter]
      exact congrArg List.length (List.filter_congr fun j _ ↦ by simp)
    rw [hfilt, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
      List.toFinset_filter]
    refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
    simp
  · rw [countAgreeProg, FieldProg.cost_map]
    simpa using FieldProg.cost_listMapProg_le _ (List.finRange n) (2 * d + 4) fun j _ ↦ by
      rw [FieldProg.cost_bind, FieldProg.cost_eqOp]
      have hc := cost_polyEvalProg f (w j).1 d; omega

/-! ### 2. Bounded-Degree Polynomial Equality, Membership, and Deduplication -/

/-- Deterministically tests equality `f = g` for univariate polynomials `f, g : F[X]` of degree at
most `d`. -/
noncomputable def polyEqBoundedProg {F : Type u} [Field F] (f g : F[X]) (d : ℕ) :
    FieldProg F Bool :=
  (polySubProg f g d).bind fun diff ↦ (polyFindDegProg diff d).map Option.isNone

/-- Correctness and operation-count bound for `polyEqBoundedProg` when `f.natDegree ≤ d` and
`g.natDegree ≤ d`. -/
theorem polyEqBoundedProg_spec {F : Type u} [Field F] [DecidableEq F] (f g : F[X]) (d : ℕ)
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (polyEqBoundedProg f g d).eval = decide (f = g) ∧
      (polyEqBoundedProg f g d).cost ≤ 2 * (d + 1) := by
  have hsub_deg : (f - g).natDegree ≤ d := (Polynomial.natDegree_sub_le f g).trans (max_le hf hg)
  refine ⟨?_, ?_⟩
  · rw [polyEqBoundedProg, FieldProg.eval_bind, eval_polySubProg f g d hf hg,
      FieldProg.eval_map, eval_polyFindDegProg _ d hsub_deg]
    by_cases h : f = g <;> simp [h, sub_eq_zero]
  · rw [polyEqBoundedProg, FieldProg.cost_bind, FieldProg.cost_map]
    have h1 := cost_polySubProg f g d
    have h2 := cost_polyFindDegProg (polySubProg f g d).eval d
    omega

/-- Deterministically tests membership `f ∈ gs` for univariate polynomials of degree at most `d`. -/
noncomputable def memPolyListProg {F : Type u} [Field F] (f : F[X]) (d : ℕ) :
    List F[X] → FieldProg F Bool
  | [] => .pure false
  | g :: gs =>
      (polyEqBoundedProg f g d).bind fun eq ↦
        if eq then .pure true else memPolyListProg f d gs

/-- Correctness and operation-count bound for `memPolyListProg` when `f` and all entries of `gs`
have degree at most `d`. -/
theorem memPolyListProg_spec {F : Type u} [Field F] [DecidableEq F] (f : F[X]) (d : ℕ)
    (gs : List F[X]) (hf : f.natDegree ≤ d) (hgs : ∀ g ∈ gs, g.natDegree ≤ d) :
    (memPolyListProg f d gs).eval = decide (f ∈ gs) ∧
      (memPolyListProg f d gs).cost ≤ gs.length * (2 * (d + 1)) := by
  induction gs with
  | nil => simp [memPolyListProg]
  | cons g gs ih =>
    obtain ⟨heq_ev, heq_cost⟩ := polyEqBoundedProg_spec f g d hf (hgs g List.mem_cons_self)
    obtain ⟨hih_ev, hih_cost⟩ := ih fun h hh ↦ hgs h (List.mem_cons_of_mem g hh)
    refine ⟨?_, ?_⟩
    · simp only [memPolyListProg, FieldProg.eval_bind, heq_ev]
      by_cases hfg : f = g <;> simp [hfg, hih_ev]
    · rw [memPolyListProg, FieldProg.cost_bind, heq_ev]
      by_cases hfg : f = g
      · subst hfg
        simp only [decide_true, ↓reduceIte, FieldProg.cost_pure, List.length_cons]
        nlinarith
      · simp only [hfg, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        nlinarith

/-- Deterministically deduplicates a list of univariate polynomials of degree at most `d`. -/
noncomputable def dedupPolyListProg {F : Type u} [Field F] (d : ℕ) :
    List F[X] → FieldProg F (List F[X])
  | [] => .pure []
  | f :: fs =>
      (dedupPolyListProg d fs).bind fun rest ↦
        (memPolyListProg f d rest).map fun mem ↦ if mem then rest else f :: rest

/-- Correctness, length bound, and operation-count bound for `dedupPolyListProg`. -/
theorem dedupPolyListProg_spec {F : Type u} [Field F] [DecidableEq F] (d : ℕ)
    (fs : List F[X]) (hfs : ∀ f ∈ fs, f.natDegree ≤ d) :
    ((dedupPolyListProg d fs).eval).Nodup ∧
      (∀ g : F[X], g ∈ (dedupPolyListProg d fs).eval ↔ g ∈ fs) ∧
      (dedupPolyListProg d fs).eval.length ≤ fs.length ∧
      (dedupPolyListProg d fs).cost ≤ fs.length ^ 2 * (2 * (d + 1)) := by
  induction fs with
  | nil => simp [dedupPolyListProg]
  | cons f fs ih =>
    have hf_deg := hfs f List.mem_cons_self
    obtain ⟨hnd, hmem_iff, hlen, hcost⟩ := ih fun g hg ↦ hfs g (List.mem_cons_of_mem f hg)
    set rest := (dedupPolyListProg d fs).eval
    have hrest_deg : ∀ g ∈ rest, g.natDegree ≤ d :=
      fun g hg ↦ hfs g (List.mem_cons_of_mem f ((hmem_iff g).mp hg))
    obtain ⟨hm_ev, hm_cost⟩ := memPolyListProg_spec f d rest hf_deg hrest_deg
    have hev_step : (dedupPolyListProg d (f :: fs)).eval =
        if decide (f ∈ rest) then rest else f :: rest := by
      rw [dedupPolyListProg, FieldProg.eval_bind, FieldProg.eval_map]
      change (if (memPolyListProg f d rest).eval then rest else f :: rest) = _
      rw [hm_ev]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hev_step]
      by_cases hf_in : f ∈ rest <;> simp [hf_in, hnd]
    · intro g
      rw [hev_step]
      by_cases hf_in : f ∈ rest
      · simp only [hf_in, decide_true, ↓reduceIte, hmem_iff, List.mem_cons]
        exact ⟨Or.inr, fun h ↦ h.elim (fun heq ↦ heq ▸ (hmem_iff f).mp hf_in) id⟩
      · simp [hf_in, hmem_iff]
    · rw [hev_step]
      by_cases hf_in : f ∈ rest <;> simp [hf_in] <;> omega
    · rw [dedupPolyListProg, FieldProg.cost_bind, FieldProg.cost_map]
      have hm_le : rest.length * (2 * (d + 1)) ≤ fs.length * (2 * (d + 1)) :=
        Nat.mul_le_mul_right _ hlen
      simp only [List.length_cons]
      have hsq : fs.length ^ 2 + fs.length ≤ (fs.length + 1) ^ 2 := by nlinarith
      nlinarith

/-! ### 3. Candidate Filtering and Zero-Point Partitioning -/

/-- Deterministically filters `fs` (of degree at most `d`) to polynomials agreeing with `w` on at
least `thresh` coordinates. -/
noncomputable def filterAgreeProg {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (d thresh : ℕ) : List F[X] → FieldProg F (List F[X])
  | [] => .pure []
  | f :: fs =>
      (countAgreeProg w f d).bind fun ag ↦
        (filterAgreeProg w d thresh fs).map fun rest ↦
          if thresh ≤ ag then f :: rest else rest

/-- Correctness, length bound, and operation-count bound for `filterAgreeProg`. -/
theorem filterAgreeProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (d thresh : ℕ) (fs : List F[X]) (hfs : ∀ f ∈ fs, f.natDegree ≤ d) :
    (∀ g : F[X], g ∈ (filterAgreeProg w d thresh fs).eval ↔
        g ∈ fs ∧ thresh ≤ wordAgreement w g) ∧
      (filterAgreeProg w d thresh fs).eval.length ≤ fs.length ∧
      (filterAgreeProg w d thresh fs).cost ≤ fs.length * (n * (2 * d + 4)) := by
  induction fs with
  | nil => simp [filterAgreeProg]
  | cons f fs ih =>
    obtain ⟨hag_ev, hag_cost⟩ := countAgreeProg_spec w f d (hfs f List.mem_cons_self)
    obtain ⟨hih_mem, hih_len, hih_cost⟩ := ih fun g hg ↦ hfs g (List.mem_cons_of_mem f hg)
    refine ⟨fun g ↦ ?_, ?_, ?_⟩
    · simp only [filterAgreeProg, FieldProg.eval_bind, FieldProg.eval_map, hag_ev]
      by_cases h : thresh ≤ wordAgreement w f
      · simp only [h, ↓reduceIte, List.mem_cons, hih_mem]
        exact ⟨fun hg ↦ hg.elim (fun e ↦ ⟨Or.inl e, e ▸ h⟩) (fun ⟨m, t⟩ ↦ ⟨Or.inr m, t⟩),
          fun ⟨m, t⟩ ↦ m.elim Or.inl (fun m' ↦ Or.inr ⟨m', t⟩)⟩
      · simp only [h, ↓reduceIte, hih_mem, List.mem_cons]
        exact ⟨fun ⟨m, t⟩ ↦ ⟨Or.inr m, t⟩,
          fun ⟨m, t⟩ ↦ m.elim (fun e ↦ absurd (e ▸ t) h) (fun m' ↦ ⟨m', t⟩)⟩
    · simp only [filterAgreeProg, FieldProg.eval_bind, FieldProg.eval_map, hag_ev]
      by_cases h : thresh ≤ wordAgreement w f <;> simp [h] <;> omega
    · rw [filterAgreeProg, FieldProg.cost_bind, FieldProg.cost_map, List.length_cons]
      nlinarith

/-- Deterministically filters `cands` (of degree at most `k`) to polynomials agreeing with `w` on at
least `thresh` coordinates and removes duplicates. -/
noncomputable def filterThreshCandidatesProg {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (k thresh : ℕ) (cands : List F[X]) : FieldProg F (List F[X]) :=
  (filterAgreeProg w k thresh cands).bind (dedupPolyListProg k)

/-- Correctness, duplicate-freeness, and operation-count bound for
`filterThreshCandidatesProg`. -/
theorem filterThreshCandidatesProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (k thresh : ℕ) (cands : List F[X])
    (hcands : ∀ f ∈ cands, f.natDegree ≤ k) :
    ((filterThreshCandidatesProg w k thresh cands).eval).Nodup ∧
      (∀ f : F[X], f ∈ (filterThreshCandidatesProg w k thresh cands).eval ↔
        f ∈ cands ∧ thresh ≤ wordAgreement w f) ∧
      (filterThreshCandidatesProg w k thresh cands).cost ≤
        cands.length * (n * (2 * k + 4)) + cands.length ^ 2 * (2 * (k + 1)) := by
  obtain ⟨hf_mem, hf_len, hf_cost⟩ := filterAgreeProg_spec w k thresh cands hcands
  set filt := (filterAgreeProg w k thresh cands).eval
  have hfilt_deg : ∀ f ∈ filt, f.natDegree ≤ k := fun f hf ↦ hcands f ((hf_mem f).mp hf).1
  obtain ⟨hnd, hd_mem, _, hd_cost⟩ := dedupPolyListProg_spec k filt hfilt_deg
  rw [filterThreshCandidatesProg]
  refine ⟨?_, fun f ↦ ?_, ?_⟩
  · rw [FieldProg.eval_bind]; exact hnd
  · rw [FieldProg.eval_bind, hd_mem, hf_mem]
  · rw [FieldProg.cost_bind]
    have hsq : filt.length ^ 2 * (2 * (k + 1)) ≤ cands.length ^ 2 * (2 * (k + 1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf_len 2)
    linarith

/-- Deterministically filters `cands` (of degree strictly less than `k`) to duplicate-free
candidates exceeding the Sudan agreement threshold `√(2(k - 1)n)`. -/
noncomputable def filterValidCandidatesProg {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (k : ℕ) (cands : List F[X]) : FieldProg F (List F[X]) :=
  filterThreshCandidatesProg w k (Nat.sqrt (2 * (k - 1) * n) + 1) cands

/-- Correctness, duplicate-freeness, and operation-count bound for
`filterValidCandidatesProg`. -/
theorem filterValidCandidatesProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (k : ℕ) (cands : List F[X])
    (hcands : ∀ f ∈ cands, f ∈ Polynomial.degreeLT F k) :
    ((filterValidCandidatesProg w k cands).eval).Nodup ∧
      (∀ f : F[X], f ∈ (filterValidCandidatesProg w k cands).eval ↔
        f ∈ cands ∧ (2 * ((k : ℝ) - 1) * (n : ℝ)).sqrt < (wordAgreement w f : ℝ)) ∧
      (filterValidCandidatesProg w k cands).cost ≤
        cands.length * (n * (2 * k + 4)) + cands.length ^ 2 * (2 * (k + 1)) := by
  have hdeg : ∀ f ∈ cands, f.natDegree ≤ k := fun f hf ↦ by
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hlt := Polynomial.mem_degreeLT.mp (hcands f hf)
      rw [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt] at hlt; omega
  obtain ⟨hnd, hmem, hcost⟩ :=
    filterThreshCandidatesProg_spec w k (Nat.sqrt (2 * (k - 1) * n) + 1) cands hdeg
  exact ⟨hnd,
    fun f ↦ (hmem f).trans (and_congr_right fun _ ↦ agree_gt_sudan_sqrt_iff.symm), hcost⟩

/-- Deterministically partitions an index list `js : List (Fin n)` into indices where
`P.evalEval (w j).1 (w j).2 = 0` and indices where `P.evalEval (w j).1 (w j).2 ≠ 0`. -/
noncomputable def partitionZeroPointsProg {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (P : F[X][Y]) (D : ℕ) :
    List (Fin n) → FieldProg F (List (Fin n) × List (Fin n))
  | [] => .pure ([], [])
  | j :: js =>
      (bivarEvalEvalProg P (w j).1 (w j).2 D D).bind fun v ↦
        (FieldProg.isZeroOp v).bind fun z ↦
          (partitionZeroPointsProg w P D js).map fun pr ↦
            if z then (j :: pr.1, pr.2) else (pr.1, j :: pr.2)

/-- Correctness, length bounds, and operation-count bound for `partitionZeroPointsProg`. -/
theorem partitionZeroPointsProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (P : F[X][Y]) (D : ℕ) (hdX : degX P ≤ D) (hdY : P.natDegree ≤ D)
    (js : List (Fin n)) :
    let pr := (partitionZeroPointsProg w P D js).eval
    (∀ j, j ∈ pr.1 ↔ j ∈ js ∧ P.evalEval (w j).1 (w j).2 = 0) ∧
      (∀ j, j ∈ pr.2 ↔ j ∈ js ∧ P.evalEval (w j).1 (w j).2 ≠ 0) ∧
      pr.1.length ≤ js.length ∧ pr.2.length ≤ js.length ∧
      (partitionZeroPointsProg w P D js).cost ≤ js.length * (4 * (D + 1) ^ 2 + 1) := by
  induction js with
  | nil => simp [partitionZeroPointsProg]
  | cons j₀ js ih =>
    obtain ⟨hm1, hm2, hl1, hl2, hc_ih⟩ := ih
    rw [partitionZeroPointsProg]
    have hev_pt := eval_bivarEvalEvalProg P (w j₀).1 (w j₀).2 D D hdX hdY
    have hc_pt := cost_bivarEvalEvalProg P (w j₀).1 (w j₀).2 D D
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, ?_⟩
    · simp only [FieldProg.eval_bind, FieldProg.eval_map, hev_pt, FieldProg.eval_isZeroOp]
      by_cases hz : P.evalEval (w j₀).1 (w j₀).2 = 0
      · simp only [hz, decide_true, ↓reduceIte, List.mem_cons, hm1]
        exact ⟨fun h ↦ h.elim (fun e ↦ ⟨Or.inl e, e ▸ hz⟩) (fun ⟨m, z⟩ ↦ ⟨Or.inr m, z⟩),
          fun ⟨m, z⟩ ↦ m.elim Or.inl (fun m' ↦ Or.inr ⟨m', z⟩)⟩
      · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, hm1, List.mem_cons]
        exact ⟨fun ⟨m, z⟩ ↦ ⟨Or.inr m, z⟩,
          fun ⟨m, z⟩ ↦ m.elim (fun e ↦ absurd (e ▸ z) hz) (fun m' ↦ ⟨m', z⟩)⟩
    · simp only [FieldProg.eval_bind, FieldProg.eval_map, hev_pt, FieldProg.eval_isZeroOp]
      by_cases hz : P.evalEval (w j₀).1 (w j₀).2 = 0
      · simp only [hz, decide_true, ↓reduceIte, hm2, List.mem_cons]
        exact ⟨fun ⟨m, nz⟩ ↦ ⟨Or.inr m, nz⟩,
          fun ⟨m, nz⟩ ↦ m.elim (fun e ↦ absurd (e ▸ hz) nz) (fun m' ↦ ⟨m', nz⟩)⟩
      · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hm2]
        exact ⟨fun h ↦ h.elim (fun e ↦ ⟨Or.inl e, e ▸ hz⟩) (fun ⟨m, nz⟩ ↦ ⟨Or.inr m, nz⟩),
          fun ⟨m, nz⟩ ↦ m.elim Or.inl (fun m' ↦ Or.inr ⟨m', nz⟩)⟩
    · simp only [FieldProg.eval_bind, FieldProg.eval_map, hev_pt, FieldProg.eval_isZeroOp]
      by_cases hz : P.evalEval (w j₀).1 (w j₀).2 = 0 <;> simp [hz] <;> omega
    · simp only [FieldProg.eval_bind, FieldProg.eval_map, hev_pt, FieldProg.eval_isZeroOp]
      by_cases hz : P.evalEval (w j₀).1 (w j₀).2 = 0 <;> simp [hz] <;> omega
    · simp only [FieldProg.cost_bind, FieldProg.cost_map, FieldProg.cost_isZeroOp,
        List.length_cons]
      have hsq : 4 * (D + 1) * (D + 1) = 4 * (D + 1) ^ 2 := by ring
      linarith

end Papers.arxiv_2511_05176
