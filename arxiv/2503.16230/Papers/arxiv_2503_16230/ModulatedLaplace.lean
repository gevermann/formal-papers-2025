module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.LaplaceKernel

import Mathlib.Analysis.PSeries

/-!
# Modulated Block Arrays and Segment-Level Laplace Decomposition

This module defines modulated `h`-periodic block-array constructors (`modulatedBlocks`,
`singleDefectBlocks`) and segment-level Laplace polynomials (`laplaceF`, `laplaceB`, `openQ`,
`totalLaplace`), establishing the exact Laplace integral representation of `energyAF` on
alternating spin lists and block arrays.

## Main declarations

* `modulatedBlocks`, `singleDefectBlocks`: alternating defect-and-periodic block-array
  constructors with length, sum, positivity, and even-length preservation APIs.
* `laplaceF`, `laplaceB`, `openQ`, `totalLaplace`: forward/backward exponential spin sums,
  open-chain interaction quadratic form, and periodic wrap-around total Laplace kernel.
* `energyAF_eq_laplace`, `energyAF_stateOfBlocks_eq_laplace`: exact Laplace integral formulas for
  the antiferromagnetic Hamiltonian on arbitrary spin lists and `stateOfBlocks`.

## Source correspondence

* Compiled lines 358–427 of `BraCar.tex` (`arXiv:2503.16230v1`):
  block-array modulated phases and Laplace integral representation `(14)`–`(15)` in Lemma 3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_16230

open MeasureTheory ProbabilityTheory Set

/-! ### Alternating defect-and-periodic block arrays -/

/-- Block-length array of a modulated `h`-periodic configuration alternating defect block lists
`defects` with `h`-periodic runs of block counts `periodicCounts`. -/
def modulatedBlocks (h : ℕ) (defects : List (List ℕ)) (periodicCounts : List ℕ) : List ℕ :=
  (List.zipWith (fun D M ↦ D ++ List.replicate M h) defects periodicCounts).flatten

/-- Unfolding lemma for `modulatedBlocks`. -/
theorem modulatedBlocks_def (h : ℕ) (defects : List (List ℕ)) (periodicCounts : List ℕ) :
    modulatedBlocks h defects periodicCounts =
      (List.zipWith (fun D M ↦ D ++ List.replicate M h) defects periodicCounts).flatten := by rfl

/-- Left-empty simplification for `modulatedBlocks`. -/
@[simp] theorem modulatedBlocks_nil_left (h : ℕ) (periodicCounts : List ℕ) :
    modulatedBlocks h [] periodicCounts = [] := by simp [modulatedBlocks]

/-- Right-empty simplification for `modulatedBlocks`. -/
@[simp] theorem modulatedBlocks_nil_right (h : ℕ) (defects : List (List ℕ)) :
    modulatedBlocks h defects [] = [] := by cases defects <;> simp [modulatedBlocks]

/-- Step simplification for `modulatedBlocks` on non-empty defect and periodic-count lists. -/
@[simp] theorem modulatedBlocks_cons (h : ℕ) (D : List ℕ) (defects : List (List ℕ))
    (M : ℕ) (periodicCounts : List ℕ) :
    modulatedBlocks h (D :: defects) (M :: periodicCounts) =
      D ++ List.replicate M h ++ modulatedBlocks h defects periodicCounts := by
  simp [modulatedBlocks, List.append_assoc]

/-- Singleton simplification for `modulatedBlocks`. -/
theorem modulatedBlocks_singleton (h : ℕ) (D : List ℕ) (M : ℕ) :
    modulatedBlocks h [D] [M] = D ++ List.replicate M h := by simp

/-- Concatenation formula for `modulatedBlocks` when prefixes have equal length. -/
theorem modulatedBlocks_append (h : ℕ) {d₁ d₂ : List (List ℕ)} {c₁ c₂ : List ℕ}
    (hlen : d₁.length = c₁.length) :
    modulatedBlocks h (d₁ ++ d₂) (c₁ ++ c₂) =
      modulatedBlocks h d₁ c₁ ++ modulatedBlocks h d₂ c₂ := by
  induction d₁ generalizing c₁ with
  | nil => cases c₁ <;> simp_all
  | cons D ds ih =>
    cases c₁ with
    | nil => simp at hlen
    | cons M ms =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [ih hlen, List.append_assoc]

/-- Total site count of `modulatedBlocks h defects periodicCounts` when `defects` and
`periodicCounts` have equal length. -/
theorem modulatedBlocks_sum (h : ℕ) {defects : List (List ℕ)} {periodicCounts : List ℕ}
    (hlen : defects.length = periodicCounts.length) :
    (modulatedBlocks h defects periodicCounts).sum =
      (defects.map List.sum).sum + periodicCounts.sum * h := by
  induction defects generalizing periodicCounts with
  | nil => cases periodicCounts <;> simp_all
  | cons D ds ih =>
    cases periodicCounts with
    | nil => simp at hlen
    | cons M ms =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [modulatedBlocks_cons, List.sum_append, List.sum_replicate, smul_eq_mul,
        ih hlen, List.map_cons, List.sum_cons]
      ring

/-- Evenness of the total block count of `modulatedBlocks` when all defect lists have even block
count and all periodic block counts are even. -/
theorem modulatedBlocks_even_length (h : ℕ) {defects : List (List ℕ)} {periodicCounts : List ℕ}
    (hD : ∀ D ∈ defects, Even D.length) (hM : ∀ M ∈ periodicCounts, Even M) :
    Even (modulatedBlocks h defects periodicCounts).length := by
  induction defects generalizing periodicCounts with
  | nil => simp
  | cons D ds ih =>
    cases periodicCounts with
    | nil => simp
    | cons M ms =>
      simp only [modulatedBlocks_cons, List.length_append, List.length_replicate]
      exact ((hD D (List.mem_cons_self ..)).add (hM M (List.mem_cons_self ..))).add
        (ih (fun D' hD' ↦ hD D' (List.mem_cons_of_mem _ hD'))
          (fun M' hM' ↦ hM M' (List.mem_cons_of_mem _ hM')))

/-- Positivity of every block size in `modulatedBlocks` when `0 < h` and every defect block size is
positive. -/
theorem modulatedBlocks_pos {h : ℕ} (hh : 0 < h) {defects : List (List ℕ)}
    {periodicCounts : List ℕ} (hD : ∀ D ∈ defects, ∀ b ∈ D, 0 < b) :
    ∀ b ∈ modulatedBlocks h defects periodicCounts, 0 < b := by
  induction defects generalizing periodicCounts with
  | nil => simp
  | cons D ds ih =>
    cases periodicCounts with
    | nil => simp
    | cons M ms =>
      intro b hb
      simp only [modulatedBlocks_cons, List.mem_append, List.mem_replicate] at hb
      rcases hb with (hbD | ⟨_, rfl⟩) | hbtail
      · exact hD D (List.mem_cons_self ..) b hbD
      · exact hh
      · exact ih (fun D' hD' b' hb' ↦ hD D' (List.mem_cons_of_mem _ hD') b' hb') b hbtail

/-- Block-length array of a single defect `D` followed by `M` alternating `h`-blocks. -/
def singleDefectBlocks (h : ℕ) (D : List ℕ) (M : ℕ) : List ℕ :=
  D ++ List.replicate M h

/-- Unfolding lemma for `singleDefectBlocks`. -/
theorem singleDefectBlocks_def (h : ℕ) (D : List ℕ) (M : ℕ) :
    singleDefectBlocks h D M = D ++ List.replicate M h := by rfl

/-- Total site count of `singleDefectBlocks h D M`. -/
@[simp] theorem singleDefectBlocks_sum (h : ℕ) (D : List ℕ) (M : ℕ) :
    (singleDefectBlocks h D M).sum = D.sum + M * h := by simp [singleDefectBlocks]

/-- Energy identity for an even-length periodic `h`-block array of positive count. -/
theorem energy_periodic_blocks_eq {h M : ℕ} (hh : 0 < h) (hM : Even M) (hM0 : 0 < M)
    {p : ℝ} (hp : 1 < p) (J : ℝ) :
    energy (List.replicate M h).sum p J (stateOfBlocks (List.replicate M h)) =
      ((List.replicate M h).sum : ℝ) * periodicEnergyPerSite p J h := by
  have hM_ev := hM
  obtain ⟨k, hk⟩ := hM_ev
  have hM2 : 2 ≤ M := by omega
  have hne : (M : ℝ) * h ≠ 0 := by positivity
  have hper := energy_periodic_blocks hh hM hM2 hp J
  have hsum : ((List.replicate M h).sum : ℝ) = (M : ℝ) * h := by simp
  rw [← hsum] at hper
  have hsum_ne : ((List.replicate M h).sum : ℝ) ≠ 0 := by rw [hsum]; exact hne
  exact ((div_eq_iff hsum_ne).mp hper).trans (mul_comm _ _)

/-! ### Segment-level Laplace polynomials and antiferromagnetic energy -/

/-- Forward Laplace polynomial `∑_{r} σ_r e^{-α r}` of a boolean spin list `S`. -/
noncomputable def laplaceF : List Bool → ℝ → ℝ
  | [], _ => 0
  | b :: xs, α => isingSpin b + Real.exp (-α) * laplaceF xs α

/-- Base simplification for `laplaceF`. -/
@[simp] theorem laplaceF_nil (α : ℝ) : laplaceF [] α = 0 := by rfl

/-- Step simplification for `laplaceF`. -/
@[simp] theorem laplaceF_cons (b : Bool) (xs : List Bool) (α : ℝ) :
    laplaceF (b :: xs) α = isingSpin b + Real.exp (-α) * laplaceF xs α := by rfl

/-- Backward Laplace polynomial `∑_{i} σ_i e^{-α (|S| - 1 - i)}` of a boolean spin list `S`. -/
noncomputable def laplaceB (S : List Bool) (α : ℝ) : ℝ :=
  laplaceF S.reverse α

/-- Unfolding lemma for `laplaceB`. -/
theorem laplaceB_def (S : List Bool) (α : ℝ) : laplaceB S α = laplaceF S.reverse α := by rfl

/-- Base simplification for `laplaceB`. -/
@[simp] theorem laplaceB_nil (α : ℝ) : laplaceB [] α = 0 := by simp [laplaceB]

/-- Singleton simplification for `laplaceB`. -/
@[simp] theorem laplaceB_singleton (b : Bool) (α : ℝ) : laplaceB [b] α = isingSpin b := by
  simp [laplaceB]

/-- Open-chain Laplace interaction form `∑_{i < r} σ_i σ_r e^{-α (r - i)}` on a spin list. -/
noncomputable def openQ : List Bool → ℝ → ℝ
  | [], _ => 0
  | b :: xs, α => openQ xs α + isingSpin b * Real.exp (-α) * laplaceF xs α

/-- Base simplification for `openQ`. -/
@[simp] theorem openQ_nil (α : ℝ) : openQ [] α = 0 := by rfl

/-- Step simplification for `openQ`. -/
@[simp] theorem openQ_cons (b : Bool) (xs : List Bool) (α : ℝ) :
    openQ (b :: xs) α = openQ xs α + isingSpin b * Real.exp (-α) * laplaceF xs α := by rfl

/-- Total periodic wrap-around Laplace kernel of a spin list `S` at parameter `α`. -/
noncomputable def totalLaplace (S : List Bool) (α : ℝ) : ℝ :=
  openQ S α +
    Real.exp (-α) / (1 - Real.exp (-α * (S.length : ℕ))) * laplaceB S α * laplaceF S α

/-- Unfolding lemma for `totalLaplace`. -/
theorem totalLaplace_def (S : List Bool) (α : ℝ) :
    totalLaplace S α = openQ S α +
      Real.exp (-α) / (1 - Real.exp (-α * (S.length : ℕ))) * laplaceB S α * laplaceF S α := by
  rfl

/-- Concatenation formula for `laplaceF`. -/
theorem laplaceF_append (S₁ S₂ : List Bool) (α : ℝ) :
    laplaceF (S₁ ++ S₂) α =
      laplaceF S₁ α + Real.exp (-α * (S₁.length : ℕ)) * laplaceF S₂ α := by
  induction S₁ with
  | nil => simp
  | cons b xs ih =>
    simp only [List.cons_append, laplaceF_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hexp : Real.exp (-α) * Real.exp (-α * (xs.length : ℝ)) =
        Real.exp (-α * ((xs.length : ℝ) + 1)) := by rw [← Real.exp_add]; congr 1; ring
    calc isingSpin b + Real.exp (-α) * (laplaceF xs α +
            Real.exp (-α * (xs.length : ℝ)) * laplaceF S₂ α)
        = isingSpin b + Real.exp (-α) * laplaceF xs α +
            (Real.exp (-α) * Real.exp (-α * (xs.length : ℝ))) * laplaceF S₂ α := by ring
      _ = _ := by rw [hexp]

/-- Concatenation formula for `laplaceB`. -/
theorem laplaceB_append (S₁ S₂ : List Bool) (α : ℝ) :
    laplaceB (S₁ ++ S₂) α =
      laplaceB S₂ α + Real.exp (-α * (S₂.length : ℕ)) * laplaceB S₁ α := by
  rw [laplaceB_def, List.reverse_append, laplaceF_append, List.length_reverse]; rfl

/-- Step formula for `laplaceB` on `b :: xs`. -/
theorem laplaceB_cons (b : Bool) (xs : List Bool) (α : ℝ) :
    laplaceB (b :: xs) α = laplaceB xs α + Real.exp (-α * (xs.length : ℕ)) * isingSpin b := by
  simpa using laplaceB_append [b] xs α

/-- Concatenation formula for `openQ`. -/
theorem openQ_append (S₁ S₂ : List Bool) (α : ℝ) :
    openQ (S₁ ++ S₂) α =
      openQ S₁ α + openQ S₂ α + Real.exp (-α) * laplaceB S₁ α * laplaceF S₂ α := by
  induction S₁ with
  | nil => simp [laplaceB_nil]
  | cons b xs ih =>
    simp only [List.cons_append, openQ_cons, ih, laplaceF_append, laplaceB_cons]; ring

/-- Spin-flip negation law for `laplaceF`. -/
theorem laplaceF_map_not (S : List Bool) (α : ℝ) :
    laplaceF (S.map (! ·)) α = -laplaceF S α := by
  induction S with
  | nil => simp
  | cons b xs ih => simp only [List.map_cons, laplaceF_cons, isingSpin_not, ih]; ring

private theorem laplaceF_eq_sum (S : List Bool) (α : ℝ) :
    laplaceF S α = ∑ r : Fin S.length, isingSpin S[r.val] * Real.exp (-α * (r.val : ℕ)) := by
  induction S with
  | nil => simp
  | cons b xs ih =>
    rw [laplaceF_cons, ih]; simp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Nat.cast_zero, mul_zero, Real.exp_zero,
      mul_one, Fin.val_succ, List.getElem_cons_succ, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : Real.exp (-α) * Real.exp (-α * (r.val : ℝ)) =
        Real.exp (-α * ((r.val + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; push_cast; congr 1; ring
    rw [← mul_left_comm, hexp]

private theorem laplaceB_eq_sum (S : List Bool) (α : ℝ) :
    laplaceB S α =
      ∑ i : Fin S.length, isingSpin S[i.val] * Real.exp (-α * (S.length - 1 - i.val : ℕ)) := by
  induction S with
  | nil => simp
  | cons b xs ih =>
    rw [laplaceB_cons, ih]; simp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Nat.add_sub_cancel, Nat.sub_zero,
      Fin.val_succ, List.getElem_cons_succ]
    have hsub : ∀ i : Fin xs.length, xs.length - (i.val + 1) = xs.length - 1 - i.val :=
      fun _ ↦ by omega
    simp_rw [hsub]; ring

private theorem openQ_eq_sum (S : List Bool) (α : ℝ) :
    openQ S α = ∑ i : Fin S.length, ∑ r : Fin S.length,
      if i.val < r.val then
        isingSpin S[i.val] * isingSpin S[r.val] * Real.exp (-α * (r.val - i.val : ℕ)) else 0 := by
  induction S with
  | nil => simp
  | cons b xs ih =>
    rw [openQ_cons, ih, laplaceF_eq_sum]
    let n := xs.length
    change (∑ i : Fin n, ∑ r : Fin n, if i.val < r.val then
          isingSpin xs[i.val] * isingSpin xs[r.val] * Real.exp (-α * (r.val - i.val : ℕ))
        else 0) + isingSpin b * Real.exp (-α) *
          (∑ r : Fin n, isingSpin xs[r.val] * Real.exp (-α * (r.val : ℕ))) =
      ∑ i : Fin (n + 1), ∑ r : Fin (n + 1), if i.val < r.val then
        isingSpin (b :: xs)[i.val] * isingSpin (b :: xs)[r.val] *
          Real.exp (-α * (r.val - i.val : ℕ)) else 0
    rw [Fin.sum_univ_succ]
    have hzero : (∑ r : Fin (n + 1), if (0 : Fin (n + 1)).val < r.val then
        isingSpin (b :: xs)[(0 : Fin (n + 1)).val] * isingSpin (b :: xs)[r.val] *
          Real.exp (-α * (r.val - (0 : Fin (n + 1)).val : ℕ)) else 0) =
        isingSpin b * Real.exp (-α) *
          ∑ r : Fin n, isingSpin xs[r.val] * Real.exp (-α * (r.val : ℕ)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ,
        Nat.succ_pos, List.getElem_cons_zero, List.getElem_cons_succ, Nat.sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hexp : Real.exp (-α) * Real.exp (-α * (r.val : ℝ)) =
          Real.exp (-α * ((r.val + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; push_cast; congr 1; ring
      rw [← hexp]; ring
    have hsucc : (∑ i : Fin n, ∑ r : Fin (n + 1), if (i.succ).val < r.val then
        isingSpin (b :: xs)[(i.succ).val] * isingSpin (b :: xs)[r.val] *
          Real.exp (-α * (r.val - (i.succ).val : ℕ)) else 0) =
        ∑ i : Fin n, ∑ r : Fin n, if i.val < r.val then
          isingSpin xs[i.val] * isingSpin xs[r.val] *
            Real.exp (-α * (r.val - i.val : ℕ)) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.not_lt_zero, ↓reduceIte, zero_add,
        List.getElem_cons_succ, Nat.add_lt_add_iff_right, Nat.reduceSubDiff]
    rw [hzero, hsucc, add_comm]

private theorem integrableOn_sum_fin {n : ℕ} {f : Fin n → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i : Fin n, IntegrableOn (f i) A) :
    IntegrableOn (fun α ↦ ∑ i : Fin n, f i α) A := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show (fun α ↦ ∑ i : Fin (m + 1), f i α) = fun α ↦ f 0 α + ∑ i : Fin m, f i.succ α from
      funext fun _ ↦ Fin.sum_univ_succ _]
    exact (hf 0).add (ih fun i ↦ hf i.succ)

private theorem integrableOn_openQ {p : ℝ} (hp : 0 < p) (S : List Bool) :
    IntegrableOn (fun α : ℝ ↦ α ^ (p - 1) * openQ S α) (Ioi 0) := by
  have hfun : (fun α : ℝ ↦ α ^ (p - 1) * openQ S α) = fun α : ℝ ↦
      ∑ i : Fin S.length, ∑ r : Fin S.length, if i.val < r.val then
        (isingSpin S[i.val] * isingSpin S[r.val]) *
          (α ^ (p - 1) * Real.exp (-α * (r.val - i.val : ℕ))) else 0 := by
    ext α; rw [openQ_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  rw [hfun]; refine integrableOn_sum_fin fun i ↦ integrableOn_sum_fin fun r ↦ ?_
  by_cases hlt : i.val < r.val
  · simp only [hlt, ↓reduceIte]
    exact (integrableOn_rpow_exp_neg hp (by exact_mod_cast Nat.sub_pos_of_lt hlt)).const_mul _
  · simp [hlt]

private theorem wrapLaplace_eq_sum (p : ℝ) (S : List Bool) (α : ℝ) :
    α ^ (p - 1) * (Real.exp (-α) / (1 - Real.exp (-α * (S.length : ℕ))) *
        laplaceB S α * laplaceF S α) =
      ∑ i : Fin S.length, ∑ r : Fin S.length, (isingSpin S[i.val] * isingSpin S[r.val]) *
        (α ^ (p - 1) * Real.exp (-α * (1 + (S.length - 1 - i.val) + r.val : ℕ)) /
          (1 - Real.exp (-α * (S.length : ℕ)))) := by
  rw [laplaceB_eq_sum, laplaceF_eq_sum]
  calc α ^ (p - 1) * (Real.exp (-α) / (1 - Real.exp (-α * (S.length : ℕ))) *
          (∑ i : Fin S.length, isingSpin S[i.val] * Real.exp (-α * (S.length - 1 - i.val : ℕ))) *
          (∑ r : Fin S.length, isingSpin S[r.val] * Real.exp (-α * (r.val : ℕ))))
      = ∑ i : Fin S.length, (α ^ (p - 1) * (Real.exp (-α) / (1 - Real.exp (-α * (S.length : ℕ)))) *
          (isingSpin S[i.val] * Real.exp (-α * (S.length - 1 - i.val : ℕ)))) *
          ∑ r : Fin S.length, isingSpin S[r.val] * Real.exp (-α * (r.val : ℕ)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hexp : Real.exp (-α) * Real.exp (-α * (S.length - 1 - i.val : ℕ)) *
            Real.exp (-α * (r.val : ℕ)) =
            Real.exp (-α * (1 + (S.length - 1 - i.val) + r.val : ℕ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; push_cast; congr 1; ring
        rw [← hexp]; ring

/-- Integrability of `α ^ (p - 1) * totalLaplace S α` on `(0, ∞)` for `1 < p` and nonempty
`S`. -/
theorem integrableOn_totalLaplace {p : ℝ} (hp : 1 < p) {S : List Bool} (hL : 0 < S.length) :
    IntegrableOn (fun α : ℝ ↦ α ^ (p - 1) * totalLaplace S α) (Ioi 0) := by
  have hfun : (fun α : ℝ ↦ α ^ (p - 1) * totalLaplace S α) = fun α : ℝ ↦
      α ^ (p - 1) * openQ S α + ∑ i : Fin S.length, ∑ r : Fin S.length,
        (isingSpin S[i.val] * isingSpin S[r.val]) *
          (α ^ (p - 1) * Real.exp (-α * (1 + (S.length - 1 - i.val) + r.val : ℕ)) /
            (1 - Real.exp (-α * (S.length : ℕ)))) := by
    ext α; rw [← wrapLaplace_eq_sum p S α]; simp only [totalLaplace_def]; ring
  rw [hfun]; refine (integrableOn_openQ (by linarith) S).add ?_
  exact integrableOn_sum_fin fun _ ↦ integrableOn_sum_fin fun _ ↦
    (integrableOn_rpow_exp_div_one_sub hp (by positivity) (Nat.cast_pos.mpr hL)).const_mul _

private noncomputable def modDivEquiv (L : ℕ) (hL : 0 < L) : Fin L × ℤ ≃ ℤ where
  toFun q := (q.1.val : ℤ) + q.2 * (L : ℤ)
  invFun j := (⟨(j % (L : ℤ)).toNat, by
    have hL' : (0 : ℤ) < L := Nat.cast_pos.mpr hL
    have := Int.emod_nonneg j hL'.ne'; have := Int.emod_lt_of_pos j hL'; omega⟩, j / (L : ℤ))
  left_inv q := by
    obtain ⟨r, k⟩ := q
    have hL' : (0 : ℤ) < L := Nat.cast_pos.mpr hL
    have hr0 : (0 : ℤ) ≤ r.val := Nat.cast_nonneg _
    have hrh : (r.val : ℤ) < L := Int.ofNat_lt.mpr r.isLt
    ext <;> dsimp only
    · rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr0 hrh, Int.toNat_natCast]
    · rw [Int.add_mul_ediv_right _ _ hL'.ne', Int.ediv_eq_zero_of_lt hr0 hrh, zero_add]
  right_inv j := by
    dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg j (Nat.cast_pos.mpr hL).ne')]
    linarith [Int.emod_add_mul_ediv j (L : ℤ)]

/-- Exact Laplace integral representation of `energyAF` for a spin state represented by `S`. -/
theorem energyAF_eq_laplace (S : List Bool) (hL : 0 < S.length) {p : ℝ} (hp : 1 < p)
    (σ : ZMod S.length → Bool) (hσ : ∀ r : Fin S.length, σ (r.val : ZMod S.length) = S[r.val]) :
    energyAF S.length p σ =
      (2 / Real.Gamma p) * ∫ α : ℝ in Ioi 0, α ^ (p - 1) * totalLaplace S α := by
  let L := S.length
  have : NeZero L := ⟨hL.ne'⟩
  let wrapInt (i r : Fin L) : ℝ :=
    isingSpin S[i.val] * isingSpin S[r.val] * ((Real.Gamma p)⁻¹ *
      ∫ α : ℝ in Ioi 0, α ^ (p - 1) * Real.exp (-α * (1 + (L - 1 - i.val) + r.val : ℕ)) /
        (1 - Real.exp (-α * (L : ℕ))))
  rw [energy_eq_full_int_sum hL hp]
  have hsite : ∀ i : Fin L,
      (∑' j : ℤ, if j = (i : ℤ) then 0
        else isingSpin (σ (i.val : ZMod L)) * isingSpin (σ (j : ZMod L)) / |(i.val : ℝ) - j| ^ p) =
      ∑ r : Fin L, ((if r = i then 0
          else isingSpin S[i.val] * isingSpin S[r.val] / |(i.val : ℝ) - r.val| ^ p) +
        wrapInt i r + wrapInt r i) := by
    intro i
    let f : ℤ → ℝ := fun j ↦ if j = (i : ℤ) then 0
      else isingSpin (σ (i.val : ZMod L)) * isingSpin (σ (j : ZMod L)) / |(i.val : ℝ) - j| ^ p
    have hdom : Summable (fun j : ℤ ↦ |(j : ℝ) - (i.val : ℝ)| ^ (-p)) := by
      rw [← (Equiv.addRight (i.val : ℤ)).summable_iff]
      convert Real.summable_abs_int_rpow hp using 1; ext k; simp [Equiv.addRight]
    have hsf : Summable f := by
      refine Summable.of_norm_bounded hdom fun j ↦ ?_
      dsimp only [f]; split_ifs with hj
      · rw [norm_zero]; exact Real.rpow_nonneg (abs_nonneg _) _
      · have hne : (i.val : ℝ) - (j : ℝ) ≠ 0 := fun h0 ↦
          hj (by exact_mod_cast (sub_eq_zero.mp h0).symm)
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_isingSpin, abs_isingSpin, one_mul, one_div,
          abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hne) p), ← Real.rpow_neg (abs_nonneg _),
          abs_sub_comm]
    have hmd_eq : (∑' j : ℤ, f j) = ∑' q : Fin L × ℤ, f (modDivEquiv L hL q) :=
      ((modDivEquiv L hL).tsum_eq f).symm
    have hs_prod : Summable (fun q : Fin L × ℤ ↦ f (modDivEquiv L hL q)) :=
      (modDivEquiv L hL).summable_iff.mpr hsf
    rw [hmd_eq, hs_prod.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let fn : ℤ → ℝ := fun k ↦ f (modDivEquiv L hL (r, k))
    have hfn : Summable fn :=
      ((modDivEquiv L hL).summable_iff.mpr hsf).comp_injective fun _ _ h ↦ congrArg Prod.snd h
    have hs_nat : Summable (fun n : ℕ ↦ fn n) := hfn.comp_injective Nat.cast_injective
    have hs_neg : Summable (fun m : ℕ ↦ fn (-((m : ℤ) + 1))) :=
      hfn.comp_injective fun _ _ h ↦ by omega
    change (∑' k : ℤ, fn k) = _
    rw [tsum_of_nat_of_neg_add_one hs_nat hs_neg, hs_nat.tsum_eq_zero_add, Nat.cast_zero]
    have hcast_r : ∀ k : ℤ, σ ((modDivEquiv L hL (r, k) : ℤ) : ZMod L) = S[r.val] := fun k ↦ by
      rw [show ((modDivEquiv L hL (r, k) : ℤ) : ZMod L) = (r.val : ZMod L) by simp [modDivEquiv],
        hσ r]
    have h0 : fn 0 = if r = i then 0
        else isingSpin S[i.val] * isingSpin S[r.val] / |(i.val : ℝ) - r.val| ^ p := by
      dsimp only [fn, f]
      have hm0 : modDivEquiv L hL (r, 0) = (r.val : ℤ) := by simp [modDivEquiv]
      rw [hcast_r 0, hσ i, hm0]
      by_cases hri : r = i
      · subst hri; simp
      · have hne : (r.val : ℤ) ≠ (i.val : ℤ) := fun h ↦ hri (Fin.ext (Int.ofNat.inj h))
        simp [hri, hne]
    have hpos_m : (∑' m : ℕ, fn ((m + 1 : ℕ) : ℤ)) = wrapInt i r := by
      have hterm : ∀ m : ℕ, fn ((m + 1 : ℕ) : ℤ) = (isingSpin S[i.val] * isingSpin S[r.val]) *
          (1 / (((1 + (L - 1 - i.val) + r.val : ℕ) : ℝ) + m * (L : ℝ)) ^ p) := fun m ↦ by
        dsimp only [fn, f]
        have hne : modDivEquiv L hL (r, ((m + 1 : ℕ) : ℤ)) ≠ (i.val : ℤ) := by
          simp only [modDivEquiv, Equiv.coe_fn_mk]
          have : (i.val : ℤ) < L := Int.ofNat_lt.mpr i.isLt
          have : (L : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * L :=
            le_mul_of_one_le_left (Nat.cast_nonneg L) (by omega)
          omega
        simp only [hne, ↓reduceIte, hcast_r _, hσ i]
        have hsub : ((L - 1 - i.val : ℕ) : ℝ) = (L : ℝ) - 1 - i.val := by
          rw [show L - 1 - i.val = L - (i.val + 1) by omega, Nat.cast_sub i.isLt]; push_cast; ring
        have harg : (i.val : ℝ) - (modDivEquiv L hL (r, ((m + 1 : ℕ) : ℤ)) : ℝ) =
            -(((1 + (L - 1 - i.val) + r.val : ℕ) : ℝ) + m * (L : ℝ)) := by
          simp only [modDivEquiv, Equiv.coe_fn_mk]; push_cast [hsub]; ring
        rw [harg, abs_neg, abs_of_pos (by positivity), mul_one_div]
      rw [tsum_congr hterm, tsum_mul_left,
        tsum_inv_add_mul_eq_integral hp (by positivity) (Nat.cast_pos.mpr hL)]
    have hneg_m : (∑' m : ℕ, fn (-((m : ℤ) + 1))) = wrapInt r i := by
      have hterm : ∀ m : ℕ, fn (-((m : ℤ) + 1)) = (isingSpin S[r.val] * isingSpin S[i.val]) *
          (1 / (((1 + (L - 1 - r.val) + i.val : ℕ) : ℝ) + m * (L : ℝ)) ^ p) := fun m ↦ by
        dsimp only [fn, f]
        have hne : modDivEquiv L hL (r, -((m : ℤ) + 1)) ≠ (i.val : ℤ) := by
          simp only [modDivEquiv, Equiv.coe_fn_mk]
          have : (r.val : ℤ) < L := Int.ofNat_lt.mpr r.isLt
          have : (L : ℤ) ≤ ((m : ℤ) + 1) * L :=
            le_mul_of_one_le_left (Nat.cast_nonneg L) (by omega)
          have : -((m : ℤ) + 1) * (L : ℤ) = -(((m : ℤ) + 1) * L) := by ring
          omega
        simp only [hne, ↓reduceIte, hcast_r _, hσ i]
        have hsub : ((L - 1 - r.val : ℕ) : ℝ) = (L : ℝ) - 1 - r.val := by
          rw [show L - 1 - r.val = L - (r.val + 1) by omega, Nat.cast_sub r.isLt]; push_cast; ring
        have harg : (i.val : ℝ) - (modDivEquiv L hL (r, -((m : ℤ) + 1)) : ℝ) =
            ((1 + (L - 1 - r.val) + i.val : ℕ) : ℝ) + m * (L : ℝ) := by
          simp only [modDivEquiv, Equiv.coe_fn_mk]; push_cast [hsub]; ring
        rw [harg, abs_of_pos (by positivity)]; ring
      rw [tsum_congr hterm, tsum_mul_left,
        tsum_inv_add_mul_eq_integral hp (by positivity) (Nat.cast_pos.mpr hL)]
    rw [h0, hpos_m, hneg_m]
  simp_rw [hsite, Finset.sum_add_distrib]
  have heq_open : (∑ i : Fin L, ∑ r : Fin L, if r = i then (0 : ℝ)
      else isingSpin S[i.val] * isingSpin S[r.val] / |(i.val : ℝ) - r.val| ^ p) =
      (2 / Real.Gamma p) * ∫ α : ℝ in Ioi 0, α ^ (p - 1) * openQ S α := by
    have hsplit : (∑ i : Fin L, ∑ r : Fin L, if r = i then (0 : ℝ)
        else isingSpin S[i.val] * isingSpin S[r.val] / |(i.val : ℝ) - r.val| ^ p) =
        (∑ i : Fin L, ∑ r : Fin L, if i.val < r.val then isingSpin S[i.val] * isingSpin S[r.val] *
          (1 / ((r.val - i.val : ℕ) : ℝ) ^ p) else 0) +
        (∑ i : Fin L, ∑ r : Fin L, if r.val < i.val then isingSpin S[i.val] * isingSpin S[r.val] *
          (1 / ((i.val - r.val : ℕ) : ℝ) ^ p) else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rcases lt_trichotomy i.val r.val with hlt | heq | hgt
      · have hne : r ≠ i := fun h ↦ lt_irrefl _ (h ▸ hlt)
        have habs : |(i.val : ℝ) - r.val| = ((r.val - i.val : ℕ) : ℝ) := by
          rw [Nat.cast_sub hlt.le, abs_sub_comm, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]
        simp only [hne, hlt, not_lt_of_gt hlt, ↓reduceIte, habs, add_zero]; ring
      · simp [Fin.ext heq.symm]
      · have hne : r ≠ i := fun h ↦ lt_irrefl _ (h ▸ hgt)
        have habs : |(i.val : ℝ) - r.val| = ((i.val - r.val : ℕ) : ℝ) := by
          rw [Nat.cast_sub hgt.le, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
        simp only [hne, hgt, not_lt_of_gt hgt, ↓reduceIte, habs, zero_add]; ring
    have hcomm : (∑ i : Fin L, ∑ r : Fin L, if r.val < i.val then
        isingSpin S[i.val] * isingSpin S[r.val] * (1 / ((i.val - r.val : ℕ) : ℝ) ^ p) else 0) =
        ∑ i : Fin L, ∑ r : Fin L, if i.val < r.val then
          isingSpin S[i.val] * isingSpin S[r.val] * (1 / ((r.val - i.val : ℕ) : ℝ) ^ p) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    have hint_term : ∀ i r : Fin L, (if i.val < r.val then
        isingSpin S[i.val] * isingSpin S[r.val] * (1 / ((r.val - i.val : ℕ) : ℝ) ^ p) else 0) =
        (Real.Gamma p)⁻¹ * ∫ α : ℝ in Ioi 0, if i.val < r.val then
          (isingSpin S[i.val] * isingSpin S[r.val]) *
            (α ^ (p - 1) * Real.exp (-α * (r.val - i.val : ℕ))) else 0 := fun i r ↦ by
      by_cases hlt : i.val < r.val
      · simp only [hlt, ↓reduceIte]
        rw [one_div_rpow_eq_integral (by exact_mod_cast Nat.sub_pos_of_lt hlt) (by linarith),
          integral_const_mul]; ring
      · simp [hlt]
    have hint_int : ∀ i r : Fin L, IntegrableOn (fun α : ℝ ↦ if i.val < r.val then
        (isingSpin S[i.val] * isingSpin S[r.val]) *
          (α ^ (p - 1) * Real.exp (-α * (r.val - i.val : ℕ))) else 0) (Ioi 0) := fun i r ↦ by
      by_cases hlt : i.val < r.val
      · simp only [hlt, ↓reduceIte]
        exact (integrableOn_rpow_exp_neg (by linarith)
          (by exact_mod_cast Nat.sub_pos_of_lt hlt)).const_mul _
      · simp [hlt]
    rw [hsplit, hcomm]
    simp_rw [hint_term, ← Finset.mul_sum, ← integral_finsetSum _ fun r _ ↦ hint_int _ r]
    rw [← integral_finsetSum _ fun i _ ↦ integrableOn_sum_fin fun r ↦ hint_int i r]
    have hcongr : (∫ α : ℝ in Ioi 0, ∑ i : Fin L, ∑ r : Fin L, if i.val < r.val then
        (isingSpin S[i.val] * isingSpin S[r.val]) *
          (α ^ (p - 1) * Real.exp (-α * (r.val - i.val : ℕ))) else 0) =
        ∫ α : ℝ in Ioi 0, α ^ (p - 1) * openQ S α := by
      refine setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ ?_
      rw [openQ_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
    rw [hcongr]; ring
  have heq_wrap : (∑ i : Fin L, ∑ r : Fin L, wrapInt i r) +
      (∑ i : Fin L, ∑ r : Fin L, wrapInt r i) =
      (2 / Real.Gamma p) * ∫ α : ℝ in Ioi 0,
        α ^ (p - 1) * (Real.exp (-α) / (1 - Real.exp (-α * (L : ℕ))) *
          laplaceB S α * laplaceF S α) := by
    rw [Finset.sum_comm (f := fun i r ↦ wrapInt r i)]
    have hpull : ∀ i r : Fin L, wrapInt i r = (Real.Gamma p)⁻¹ *
        ∫ α : ℝ in Ioi 0, (isingSpin S[i.val] * isingSpin S[r.val]) *
          (α ^ (p - 1) * Real.exp (-α * (1 + (L - 1 - i.val) + r.val : ℕ)) /
            (1 - Real.exp (-α * (L : ℕ)))) := fun i r ↦ by
      dsimp only [wrapInt]; rw [integral_const_mul]; ring
    have hint_ir : ∀ i r : Fin L, IntegrableOn (fun α : ℝ ↦
        (isingSpin S[i.val] * isingSpin S[r.val]) *
          (α ^ (p - 1) * Real.exp (-α * (1 + (L - 1 - i.val) + r.val : ℕ)) /
            (1 - Real.exp (-α * (L : ℕ))))) (Ioi 0) := fun _ _ ↦
      (integrableOn_rpow_exp_div_one_sub hp (by positivity) (Nat.cast_pos.mpr hL)).const_mul _
    simp_rw [hpull, ← Finset.mul_sum, ← integral_finsetSum _ fun r _ ↦ hint_ir _ r]
    rw [← integral_finsetSum _ fun i _ ↦ integrableOn_sum_fin fun r ↦ hint_ir i r]
    rw [setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ (wrapLaplace_eq_sum p S α).symm]; ring
  rw [add_assoc, heq_open, heq_wrap]
  have hint1 := integrableOn_openQ (p := p) (by linarith) S
  have hint2 : IntegrableOn (fun α : ℝ ↦
      α ^ (p - 1) * (Real.exp (-α) / (1 - Real.exp (-α * (L : ℕ))) *
        laplaceB S α * laplaceF S α)) (Ioi 0) := by
    have hsub : (fun α : ℝ ↦ α ^ (p - 1) * (Real.exp (-α) / (1 - Real.exp (-α * (L : ℕ))) *
        laplaceB S α * laplaceF S α)) =
        fun α : ℝ ↦ α ^ (p - 1) * totalLaplace S α - α ^ (p - 1) * openQ S α := by
      ext α; simp only [totalLaplace_def, L]; ring
    rw [hsub]; exact (integrableOn_totalLaplace hp hL).sub hint1
  rw [← mul_add, ← integral_add hint1 hint2]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ by
    simp only [totalLaplace_def, L]; ring

/-- Laplace integral representation of `energyAF B.sum p (stateOfBlocks B)` for `0 < B.sum` and
`1 < p`. -/
theorem energyAF_stateOfBlocks_eq_laplace {B : List ℕ} (hB : 0 < B.sum) {p : ℝ} (hp : 1 < p) :
    energyAF B.sum p (stateOfBlocks B) =
      (2 / Real.Gamma p) * ∫ α : ℝ in Ioi 0,
        α ^ (p - 1) * totalLaplace (blocksBools true B) α := by
  let S := blocksBools true B
  have hlen : S.length = B.sum := blocksBools_length true B
  have hcast : ∀ {m n : ℕ} (h : m = n) (σ : ZMod n → Bool),
      energyAF m p (fun i ↦ σ (ZMod.cast i)) = energyAF n p σ := by intro _ _ h _; subst h; simp
  have : NeZero B.sum := ⟨hB.ne'⟩
  rw [← hcast hlen (stateOfBlocks B)]
  refine energyAF_eq_laplace S (hlen ▸ hB) hp _ fun r ↦ ?_
  rw [ZMod.cast_natCast (by rw [hlen]), stateOfBlocks_apply]
  congr 1; exact ZMod.val_natCast_of_lt (hlen ▸ r.isLt)

end Papers.arxiv_2503_16230

end
