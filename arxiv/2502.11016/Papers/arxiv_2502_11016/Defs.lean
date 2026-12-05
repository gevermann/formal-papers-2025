module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José J. Oliveira, Ana Sofia Teixeira,
   "Global attractivity criteria for a discrete-time Hopfield neural network model with
   unbounded delays via singular M-matrices", arXiv:2502.11016 (v1),
   https://arxiv.org/abs/2502.11016v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11016.Activation
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# History Space, Non-Autonomous Hopfield Model, and Classical Solutions

Banach history space `𝓑ⁿ`, shifted history slices, discrete-time non-autonomous Hopfield neural
network systems with unbounded distributed delays and leakage delays, forward trajectories, and
existence and uniqueness of classical solutions corresponding to Section 2 of `arXiv:2502.11016v1`:

1. Supremum norm `norm_vec_eq_sup_abs` on `Fin n → ℝ` and the Banach space `PastHistory n` of
   bounded histories on `PastIndex = (-∞, 0]_ℤ`.
2. Shifted history slices `historySlice` satisfying the exact step-norm identity
   `norm_historySlice_add_one`.
3. Non-autonomous system carrier `DiscreteHopfieldSystem`, recursive forward trajectory `solution`,
   guarded distributed-delay summability, and unique classical solutions
   `DiscreteHopfieldSystem.existsUnique_isClassicalSolution`.

## Main declarations

* `Papers.arxiv_2502_11016.norm_vec_eq_sup_abs`,
  `Papers.arxiv_2502_11016.PastIndex`, `Papers.arxiv_2502_11016.PastHistory`,
  `Papers.arxiv_2502_11016.PastHistory.ofBounded`,
  `Papers.arxiv_2502_11016.norm_pastHistory_le_iff`,
  `Papers.arxiv_2502_11016.IsBoundedOnNonpos`, `Papers.arxiv_2502_11016.historySlice`,
  `Papers.arxiv_2502_11016.norm_historySlice_add_one`.
* `Papers.arxiv_2502_11016.DiscreteHopfieldSystem`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.solution`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.solution_of_le`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.isBoundedOnNonpos_solution`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.historySlice_solution_init`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.solution_step`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.abs_solution_step_le`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.IsClassicalSolution`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.summable_distributedTerm_solution`,
  `Papers.arxiv_2502_11016.DiscreteHopfieldSystem.existsUnique_isClassicalSolution`.

## Source correspondence

Corresponds to `document-principal2.tex` (`arXiv:2502.11016v1`),
Section 2:
* Sup-norm on `ℝⁿ` (line 135): `norm_vec_eq_sup_abs`.
* Phase space `𝓑ⁿ` and slices `x̄_m` (lines 196–204): `PastIndex`, `PastHistory`,
  `IsBoundedOnNonpos`, `historySlice`, `norm_historySlice_add_one`.
* Equations (2)–(3) (`\label{model-principal}`, lines 205–217):
  `DiscreteHopfieldSystem`, `DiscreteHopfieldSystem.solution`,
  `DiscreteHopfieldSystem.IsClassicalSolution`,
  `DiscreteHopfieldSystem.existsUnique_isClassicalSolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11016

open scoped BoundedContinuousFunction

/-- On a nonempty `Fin n`, the `Pi` norm on `Fin n → ℝ` coincides with `max_{1 ≤ i ≤ n} |v_i|`. -/
theorem norm_vec_eq_sup_abs {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|) := by
  refine le_antisymm ?_ ?_
  · have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|) :=
      (abs_nonneg (v 0)).trans
        (Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ (0 : Fin n)))
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun i ↦ ?_
    simpa only [Real.norm_eq_abs] using Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i

/-- Nonpositive integer delay indices `(-∞, 0]_ℤ = {s : ℤ // s ≤ 0}`. -/
abbrev PastIndex : Type := {s : ℤ // s ≤ 0}

/-- Zero belongs to `PastIndex`, making `PastIndex` nonempty. -/
instance instNonemptyPastIndex : Nonempty PastIndex := ⟨⟨0, le_rfl⟩⟩

/-- Banach space `𝓑ⁿ` of bounded initial histories `(-∞, 0]_ℤ → ℝⁿ` equipped with the supremum
norm `‖ψ‖ = ⨆ s : PastIndex, ‖ψ s‖`. -/
abbrev PastHistory (n : ℕ) : Type := PastIndex →ᵇ (Fin n → ℝ)

/-- Construct an element of `PastHistory n` from any function `ψ : PastIndex → Fin n → ℝ` with
uniformly bounded supremum norm. -/
noncomputable def PastHistory.ofBounded {n : ℕ} (ψ : PastIndex → Fin n → ℝ)
    (hψ : ∃ C : ℝ, ∀ s : PastIndex, ‖ψ s‖ ≤ C) : PastHistory n :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete ψ hψ.choose hψ.choose_spec

/-- Definitional characterization of `PastHistory.ofBounded`. -/
theorem PastHistory.ofBounded_def {n : ℕ} (ψ : PastIndex → Fin n → ℝ)
    (hψ : ∃ C : ℝ, ∀ s : PastIndex, ‖ψ s‖ ≤ C) :
    PastHistory.ofBounded ψ hψ =
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete ψ hψ.choose hψ.choose_spec := by rfl

@[simp, grind =]
theorem PastHistory.ofBounded_apply {n : ℕ} (ψ : PastIndex → Fin n → ℝ)
    (hψ : ∃ C : ℝ, ∀ s : PastIndex, ‖ψ s‖ ≤ C) (s : PastIndex) :
    PastHistory.ofBounded ψ hψ s = ψ s := by rfl

/-- Pointwise vector norm bound `‖ψ s‖ ≤ ‖ψ‖` for `ψ : PastHistory n`. -/
theorem PastHistory.norm_apply_le_norm {n : ℕ} (ψ : PastHistory n) (s : PastIndex) :
    ‖ψ s‖ ≤ ‖ψ‖ := BoundedContinuousFunction.norm_coe_le_norm ψ s

/-- Pointwise coordinate bound `|ψ s i| ≤ ‖ψ‖` for `ψ : PastHistory n`. -/
theorem PastHistory.abs_apply_le_norm {n : ℕ} (ψ : PastHistory n) (s : PastIndex) (i : Fin n) :
    |ψ s i| ≤ ‖ψ‖ :=
  (Real.norm_eq_abs (ψ s i) ▸ norm_le_pi_norm (ψ s) i).trans (ψ.norm_apply_le_norm s)

/-- Supremum characterization `‖ψ‖ ≤ C ↔ ∀ s, ‖ψ s‖ ≤ C` for `0 ≤ C` on `PastHistory n`. -/
theorem norm_pastHistory_le_iff {n : ℕ} {ψ : PastHistory n} {C : ℝ} (hC : 0 ≤ C) :
    ‖ψ‖ ≤ C ↔ ∀ s : PastIndex, ‖ψ s‖ ≤ C := BoundedContinuousFunction.norm_le hC

/-- Explicit `iSup` formula `‖ψ‖ = ⨆ s : PastIndex, ‖ψ s‖` on `PastHistory n`. -/
theorem norm_pastHistory_eq_iSup {n : ℕ} (ψ : PastHistory n) :
    ‖ψ‖ = ⨆ s : PastIndex, ‖ψ s‖ := BoundedContinuousFunction.norm_eq_iSup_norm ψ

/-- Predicate asserting that a discrete trajectory `x : ℤ → Fin n → ℝ` is bounded on
`(-∞, 0]_ℤ`. -/
def IsBoundedOnNonpos {n : ℕ} (x : ℤ → Fin n → ℝ) : Prop :=
  ∃ C : ℝ, ∀ s : ℤ, s ≤ 0 → ‖x s‖ ≤ C

/-- Definitional expansion of `IsBoundedOnNonpos`. -/
theorem isBoundedOnNonpos_def {n : ℕ} (x : ℤ → Fin n → ℝ) :
    IsBoundedOnNonpos x ↔ ∃ C : ℝ, ∀ s : ℤ, s ≤ 0 → ‖x s‖ ≤ C := by rfl

@[simp, grind =]
theorem isBoundedOnNonpos_iff {n : ℕ} {x : ℤ → Fin n → ℝ} :
    IsBoundedOnNonpos x ↔ ∃ C : ℝ, ∀ s : ℤ, s ≤ 0 → ‖x s‖ ≤ C := by rfl

private lemma exists_bound_shift_of_isBoundedOnNonpos {n : ℕ} {x : ℤ → Fin n → ℝ}
    (hx : IsBoundedOnNonpos x) (m : ℤ) :
    ∃ M : ℝ, ∀ s : PastIndex, ‖x (m + s.1)‖ ≤ M := by
  obtain ⟨C, hC⟩ := hx
  let F : Finset ℤ := Finset.Icc 1 m
  refine ⟨max C ↑(F.sup fun k ↦ ‖x k‖₊), fun s ↦ ?_⟩
  rcases le_or_gt (m + s.1) 0 with hle | hgt
  · exact (hC _ hle).trans (le_max_left _ _)
  · have hmem : m + s.1 ∈ F := Finset.mem_Icc.mpr ⟨by omega, by linarith [s.2]⟩
    have hsup : (‖x (m + s.1)‖₊ : ℝ) ≤ ↑(F.sup fun k ↦ ‖x k‖₊) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k ↦ ‖x k‖₊) hmem)
    exact (coe_nnNorm (x (m + s.1)) ▸ hsup).trans (le_max_right _ _)

/-- Shifted history slice `x̄_m ∈ 𝓑ⁿ` defined by `x̄_m(s) = x(m + s)` for `s ∈ (-∞, 0]_ℤ`. -/
noncomputable def historySlice {n : ℕ} (x : ℤ → Fin n → ℝ) (hx : IsBoundedOnNonpos x) (m : ℤ) :
    PastHistory n :=
  PastHistory.ofBounded (fun s ↦ x (m + s.1)) (exists_bound_shift_of_isBoundedOnNonpos hx m)

@[simp, grind =]
theorem historySlice_apply {n : ℕ} (x : ℤ → Fin n → ℝ) (hx : IsBoundedOnNonpos x) (m : ℤ)
    (s : PastIndex) : historySlice x hx m s = x (m + s.1) := by rfl

/-- Definitional function characterization of `historySlice`. -/
theorem historySlice_def {n : ℕ} (x : ℤ → Fin n → ℝ) (hx : IsBoundedOnNonpos x) (m : ℤ) :
    ⇑(historySlice x hx m) = fun s : PastIndex ↦ x (m + s.1) := by rfl

/-- For any `t ≤ m`, `‖x t‖ ≤ ‖historySlice x hx m‖`. -/
theorem norm_apply_le_norm_historySlice {n : ℕ} (x : ℤ → Fin n → ℝ) (hx : IsBoundedOnNonpos x)
    {t m : ℤ} (ht : t ≤ m) : ‖x t‖ ≤ ‖historySlice x hx m‖ := by
  have heq : x t = historySlice x hx m ⟨t - m, by omega⟩ := by
    simp only [historySlice_apply]; congr 1; omega
  rw [heq]
  exact (historySlice x hx m).norm_apply_le_norm _

/-- For any `t ≤ m` and coordinate `i`, `|x t i| ≤ ‖historySlice x hx m‖`. -/
theorem abs_apply_le_norm_historySlice {n : ℕ} (x : ℤ → Fin n → ℝ) (hx : IsBoundedOnNonpos x)
    {t m : ℤ} (ht : t ≤ m) (i : Fin n) : |x t i| ≤ ‖historySlice x hx m‖ :=
  (Real.norm_eq_abs (x t i) ▸ norm_le_pi_norm (x t) i).trans
    (norm_apply_le_norm_historySlice x hx ht)

/-- Exact one-step norm identity `‖x̄_{m+1}‖ = max ‖x̄_m‖ ‖x(m + 1)‖` on `PastHistory n`. -/
theorem norm_historySlice_add_one {n : ℕ} (x : ℤ → Fin n → ℝ) (hx : IsBoundedOnNonpos x) (m : ℤ) :
    ‖historySlice x hx (m + 1)‖ = max ‖historySlice x hx m‖ ‖x (m + 1)‖ := by
  refine le_antisymm ?_ ?_
  · refine (norm_pastHistory_le_iff ((norm_nonneg _).trans (le_max_left _ _))).mpr fun s ↦ ?_
    rw [historySlice_apply]
    rcases eq_or_lt_of_le s.2 with hs0 | hslt
    · rw [hs0, add_zero]; exact le_max_right _ _
    · have hs' : s.1 + 1 ≤ 0 := by omega
      have heq : m + 1 + s.1 = m + (⟨s.1 + 1, hs'⟩ : PastIndex).1 := by dsimp only; omega
      rw [heq, ← historySlice_apply x hx m ⟨s.1 + 1, hs'⟩]
      exact ((historySlice x hx m).norm_apply_le_norm _).trans (le_max_left _ _)
  · refine max_le ((norm_pastHistory_le_iff (norm_nonneg _)).mpr fun s ↦ ?_)
      (norm_apply_le_norm_historySlice x hx le_rfl)
    rw [historySlice_apply]
    exact norm_apply_le_norm_historySlice x hx (by linarith [s.2])

/-- Non-autonomous discrete-time Hopfield neural network system of dimension `n` with `P` discrete
delay channels, time-varying leakage delays, and unbounded distributed delays. -/
@[ext]
structure DiscreteHopfieldSystem (n P : ℕ) where
  /-- Leakage coefficients `a_i : ℕ → (-1, 1)`. -/
  a : Fin n → ℕ → ℝ
  /-- Standing domain condition `|a_i(m)| < 1` for all `i` and `m`. -/
  abs_a_lt_one : ∀ i m, |a i m| < 1
  /-- Time-varying leakage delays `ν_i : ℕ → ℕ`. -/
  ν : Fin n → ℕ → ℕ
  /-- Discrete time-varying synaptic weights `b_{ijp} : ℕ → ℝ`. -/
  b : Fin n → Fin n → Fin P → ℕ → ℝ
  /-- Discrete time-varying transmission delays `τ_{ijp} : ℕ → ℕ`. -/
  τ : Fin n → Fin n → Fin P → ℕ → ℕ
  /-- Distributed-delay synaptic weights `c_{ij} : ℕ → ℝ`. -/
  c : Fin n → Fin n → ℕ → ℝ
  /-- Distributed-delay kernel factors `ζ_{ijl} ∈ ℝ`. -/
  ζ : Fin n → Fin n → ℕ → ℝ
  /-- Discrete-delay activation functions `f_{ijp} : ℝ → ℝ`. -/
  f : Fin n → Fin n → Fin P → ℝ → ℝ
  /-- Distributed-delay activation functions `g_{ij} : ℝ → ℝ`. -/
  g : Fin n → Fin n → ℝ → ℝ
  /-- External input sequences `I_i : ℕ → ℝ`. -/
  extInput : Fin n → ℕ → ℝ

namespace DiscreteHopfieldSystem

section SystemEvolution

variable {n P : ℕ}

private noncomputable def hopfieldStepVec (sys : DiscreteHopfieldSystem n P) (m : ℕ)
    (x : ℤ → Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦
    sys.a i m * x ((m : ℤ) - (sys.ν i m : ℤ)) i +
      (∑ j : Fin n, ∑ p : Fin P,
        sys.b i j p m * sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)) +
      (∑ j : Fin n, sys.c i j m *
        ∑' l : ℕ, sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)) +
      sys.extInput i m

private noncomputable def hopfieldStage (sys : DiscreteHopfieldSystem n P) (σ : ℕ)
    (ψ : PastHistory n) : ℕ → ℤ → Fin n → ℝ
  | 0 => fun t ↦ if ht : t ≤ (σ : ℤ) then ψ ⟨t - (σ : ℤ), by omega⟩ else 0
  | k + 1 => fun t ↦
      if t = ((σ + k : ℕ) : ℤ) + 1 then hopfieldStepVec sys (σ + k) (hopfieldStage sys σ ψ k)
      else hopfieldStage sys σ ψ k t

private lemma hopfieldStage_eq_of_le (sys : DiscreteHopfieldSystem n P) (σ : ℕ)
    (ψ : PastHistory n) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {t : ℤ} (ht : t ≤ ((σ + k₁ : ℕ) : ℤ)) :
    hopfieldStage sys σ ψ k₂ t = hopfieldStage sys σ ψ k₁ t := by
  induction k₂ with
  | zero => obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hne : t ≠ ((σ + k₂ : ℕ) : ℤ) + 1 := by push_cast at ht ⊢; omega
      simp only [hopfieldStage, hne, ↓reduceIte]
      exact ih (Nat.lt_succ_iff.mp hlt)

/-- Canonical forward trajectory `x̄(·, σ, ψ̄)` of `sys` starting at initial time `σ : ℕ` with
initial history `ψ : PastHistory n`. -/
noncomputable def solution (sys : DiscreteHopfieldSystem n P) (σ : ℕ) (ψ : PastHistory n)
    (t : ℤ) : Fin n → ℝ :=
  hopfieldStage sys σ ψ (t - (σ : ℤ)).toNat t

/-- Definitional step characterization of `DiscreteHopfieldSystem.solution`. -/
theorem solution_def (sys : DiscreteHopfieldSystem n P) (σ : ℕ) (ψ : PastHistory n) (t : ℤ) :
    sys.solution σ ψ t =
      if ht : t ≤ (σ : ℤ) then ψ ⟨t - (σ : ℤ), Int.sub_nonpos_of_le ht⟩
      else
        let m : ℕ := (t - 1).toNat
        fun i ↦
          sys.a i m * sys.solution σ ψ ((m : ℤ) - (sys.ν i m : ℤ)) i +
            (∑ j : Fin n, ∑ p : Fin P,
              sys.b i j p m *
                sys.f i j p (sys.solution σ ψ ((m : ℤ) - (sys.τ i j p m : ℤ)) j)) +
            (∑ j : Fin n, sys.c i j m *
              ∑' l : ℕ, sys.ζ i j l * sys.g i j (sys.solution σ ψ ((m : ℤ) - (l : ℤ)) j)) +
            sys.extInput i m := by
  have hstage : ∀ (k : ℕ) (s : ℤ), s ≤ ((σ + k : ℕ) : ℤ) →
      sys.solution σ ψ s = hopfieldStage sys σ ψ k s := fun k s hs ↦ by
    dsimp only [solution]
    have hle : (s - (σ : ℤ)).toNat ≤ k := by push_cast at hs; omega
    have hs' : s ≤ ((σ + (s - (σ : ℤ)).toNat : ℕ) : ℤ) := by push_cast; omega
    exact (hopfieldStage_eq_of_le sys σ ψ hle hs').symm
  split_ifs with ht
  · have hk0 : (t - (σ : ℤ)).toNat = 0 := Int.toNat_of_nonpos (Int.sub_nonpos_of_le ht)
    dsimp only [solution]
    rw [hk0]
    simp only [hopfieldStage, ht, ↓reduceDIte]
  · set m : ℕ := (t - 1).toNat
    set k : ℕ := m - σ
    have hσk : σ + k = m := by omega
    have ht_eq : t = ((σ + k : ℕ) : ℤ) + 1 := by push_cast; omega
    have htoNat : (t - (σ : ℤ)).toNat = k + 1 := by omega
    conv_lhs => dsimp only [solution]; rw [htoNat]
    simp only [hopfieldStage, ht_eq, ↓reduceIte, hσk]
    ext i
    dsimp only [hopfieldStepVec]
    have hle_m : ∀ d : ℕ, ((m : ℤ) - (d : ℤ)) ≤ ((σ + k : ℕ) : ℤ) := fun d ↦ by rw [hσk]; omega
    rw [← hstage k _ (hle_m (sys.ν i m))]
    congr 2
    · congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by
          rw [← hstage k _ (hle_m (sys.τ i j p m))]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      exact tsum_congr fun l ↦ by rw [← hstage k _ (hle_m l)]

/-- On `(-∞, σ]_ℤ`, `sys.solution σ ψ t` coincides with the initial history `ψ (t - σ)`. -/
theorem solution_of_le (sys : DiscreteHopfieldSystem n P) (σ : ℕ) (ψ : PastHistory n) {t : ℤ}
    (ht : t ≤ (σ : ℤ)) : sys.solution σ ψ t = ψ ⟨t - (σ : ℤ), Int.sub_nonpos_of_le ht⟩ := by
  rw [sys.solution_def σ ψ t]; simp only [ht, ↓reduceDIte]

/-- Every trajectory `sys.solution σ ψ` is bounded on `(-∞, 0]_ℤ`. -/
theorem isBoundedOnNonpos_solution (sys : DiscreteHopfieldSystem n P) (σ : ℕ) (ψ : PastHistory n) :
    IsBoundedOnNonpos (sys.solution σ ψ) := by
  refine ⟨‖ψ‖, fun s hs ↦ ?_⟩
  rw [sys.solution_of_le σ ψ (hs.trans (Nat.cast_nonneg σ))]
  exact ψ.norm_apply_le_norm _

/-- The history slice of `sys.solution σ ψ` at initial time `σ` recovers `ψ`. -/
@[simp]
theorem historySlice_solution_init (sys : DiscreteHopfieldSystem n P) (σ : ℕ) (ψ : PastHistory n) :
    historySlice (sys.solution σ ψ) (sys.isBoundedOnNonpos_solution σ ψ) (σ : ℤ) = ψ := by
  ext s i
  have hsσ : (σ : ℤ) + s.1 ≤ (σ : ℤ) := by linarith [s.2]
  rw [historySlice_apply, sys.solution_of_le σ ψ hsσ]
  have hs_eq : (⟨(σ : ℤ) + s.1 - (σ : ℤ), Int.sub_nonpos_of_le hsσ⟩ : PastIndex) = s :=
    Subtype.ext (add_sub_cancel_left (σ : ℤ) s.1)
  rw [hs_eq]

/-- Forward evolution equation for `sys.solution σ ψ` at every step `m ≥ σ`. -/
theorem solution_step (sys : DiscreteHopfieldSystem n P) (σ : ℕ) (ψ : PastHistory n) {m : ℕ}
    (hm : σ ≤ m) (i : Fin n) :
    sys.solution σ ψ ((m : ℤ) + 1) i =
      sys.a i m * sys.solution σ ψ ((m : ℤ) - (sys.ν i m : ℤ)) i +
        (∑ j : Fin n, ∑ p : Fin P,
          sys.b i j p m * sys.f i j p (sys.solution σ ψ ((m : ℤ) - (sys.τ i j p m : ℤ)) j)) +
        (∑ j : Fin n, sys.c i j m *
          ∑' l : ℕ, sys.ζ i j l * sys.g i j (sys.solution σ ψ ((m : ℤ) - (l : ℤ)) j)) +
        sys.extInput i m := by
  have hnot : ¬ (m : ℤ) + 1 ≤ (σ : ℤ) := by omega
  have hm_eq : (((m : ℤ) + 1 - 1).toNat) = m := by omega
  have h := congrFun (sys.solution_def σ ψ ((m : ℤ) + 1)) i
  simp only [hnot, ↓reduceDIte, hm_eq] at h
  exact h

/-- Stepwise triangle-inequality upper bound on `|sys.solution σ ψ (m + 1) i|` for `m ≥ σ`. -/
theorem abs_solution_step_le (sys : DiscreteHopfieldSystem n P) (σ : ℕ) (ψ : PastHistory n)
    {m : ℕ} (hm : σ ≤ m) (i : Fin n) :
    |sys.solution σ ψ ((m : ℤ) + 1) i| ≤
      |sys.a i m * sys.solution σ ψ ((m : ℤ) - (sys.ν i m : ℤ)) i| +
        |∑ j : Fin n, ∑ p : Fin P,
          sys.b i j p m * sys.f i j p (sys.solution σ ψ ((m : ℤ) - (sys.τ i j p m : ℤ)) j)| +
        |∑ j : Fin n, sys.c i j m *
          ∑' l : ℕ, sys.ζ i j l * sys.g i j (sys.solution σ ψ ((m : ℤ) - (l : ℤ)) j)| +
        |sys.extInput i m| := by
  rw [sys.solution_step σ ψ hm i]
  linarith [abs_add_le
    (sys.a i m * sys.solution σ ψ ((m : ℤ) - (sys.ν i m : ℤ)) i +
      ∑ j : Fin n, ∑ p : Fin P,
        sys.b i j p m * sys.f i j p (sys.solution σ ψ ((m : ℤ) - (sys.τ i j p m : ℤ)) j) +
      ∑ j : Fin n, sys.c i j m *
        ∑' l : ℕ, sys.ζ i j l * sys.g i j (sys.solution σ ψ ((m : ℤ) - (l : ℤ)) j))
    (sys.extInput i m),
    abs_add_le
      (sys.a i m * sys.solution σ ψ ((m : ℤ) - (sys.ν i m : ℤ)) i +
        ∑ j : Fin n, ∑ p : Fin P,
          sys.b i j p m * sys.f i j p (sys.solution σ ψ ((m : ℤ) - (sys.τ i j p m : ℤ)) j))
      (∑ j : Fin n, sys.c i j m *
        ∑' l : ℕ, sys.ζ i j l * sys.g i j (sys.solution σ ψ ((m : ℤ) - (l : ℤ)) j)),
    abs_add_le
      (sys.a i m * sys.solution σ ψ ((m : ℤ) - (sys.ν i m : ℤ)) i)
      (∑ j : Fin n, ∑ p : Fin P,
        sys.b i j p m * sys.f i j p (sys.solution σ ψ ((m : ℤ) - (sys.τ i j p m : ℤ)) j))]

/-- Classical solution predicate for the initial value problem of `sys` at `(σ, ψ)`, bundling
initial-slice matching in `𝓑ⁿ`, guarded summability of every distributed-delay series, and the
recurrence for all `m ≥ σ`. -/
def IsClassicalSolution (sys : DiscreteHopfieldSystem n P) (σ : ℕ) (ψ : PastHistory n)
    (x : ℤ → Fin n → ℝ) : Prop :=
  (∃ hx : IsBoundedOnNonpos x, historySlice x hx (σ : ℤ) = ψ) ∧
    ∀ m : ℕ, σ ≤ m →
      (∀ i j : Fin n, Summable fun l : ℕ ↦ sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)) ∧
        ∀ i : Fin n, x ((m : ℤ) + 1) i =
          sys.a i m * x ((m : ℤ) - (sys.ν i m : ℤ)) i +
            (∑ j : Fin n, ∑ p : Fin P,
              sys.b i j p m * sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)) +
            (∑ j : Fin n, sys.c i j m *
              ∑' l : ℕ, sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)) + sys.extInput i m

/-- Definitional expansion of `IsClassicalSolution`. -/
theorem isClassicalSolution_def (sys : DiscreteHopfieldSystem n P) (σ : ℕ) (ψ : PastHistory n)
    (x : ℤ → Fin n → ℝ) :
    sys.IsClassicalSolution σ ψ x ↔
      (∃ hx : IsBoundedOnNonpos x, historySlice x hx (σ : ℤ) = ψ) ∧
        ∀ m : ℕ, σ ≤ m →
          (∀ i j : Fin n,
              Summable fun l : ℕ ↦ sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)) ∧
            ∀ i : Fin n, x ((m : ℤ) + 1) i =
              sys.a i m * x ((m : ℤ) - (sys.ν i m : ℤ)) i +
                (∑ j : Fin n, ∑ p : Fin P,
                  sys.b i j p m * sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)) +
                (∑ j : Fin n, sys.c i j m *
                  ∑' l : ℕ, sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)) +
                sys.extInput i m := by rfl

@[simp, grind =]
theorem isClassicalSolution_iff {sys : DiscreteHopfieldSystem n P} {σ : ℕ} {ψ : PastHistory n}
    {x : ℤ → Fin n → ℝ} :
    sys.IsClassicalSolution σ ψ x ↔
      (∃ hx : IsBoundedOnNonpos x, historySlice x hx (σ : ℤ) = ψ) ∧
        ∀ m : ℕ, σ ≤ m →
          (∀ i j : Fin n,
              Summable fun l : ℕ ↦ sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)) ∧
            ∀ i : Fin n, x ((m : ℤ) + 1) i =
              sys.a i m * x ((m : ℤ) - (sys.ν i m : ℤ)) i +
                (∑ j : Fin n, ∑ p : Fin P,
                  sys.b i j p m * sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)) +
                (∑ j : Fin n, sys.c i j m *
                  ∑' l : ℕ, sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)) +
                sys.extInput i m := by rfl

/-- Guarded summability of the distributed-delay series along any trajectory bounded on
`(-∞, 0]_ℤ` whenever `ζ_{ij·}` is absolutely summable and `g_{ij}` is continuous. -/
theorem summable_distributedTerm_of_isBoundedOnNonpos (sys : DiscreteHopfieldSystem n P)
    {x : ℤ → Fin n → ℝ} (hx : IsBoundedOnNonpos x) {i j : Fin n}
    (hζ : Summable fun l : ℕ ↦ |sys.ζ i j l|) (hg : Continuous (sys.g i j)) (m : ℤ) :
    Summable fun l : ℕ ↦ sys.ζ i j l * sys.g i j (x (m - (l : ℤ)) j) := by
  let R : ℝ := ‖historySlice x hx m‖
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-R) R) hg.continuousOn
  refine Summable.of_norm_bounded (hζ.mul_right (max M 0)) fun l ↦ ?_
  have hmem : x (m - (l : ℤ)) j ∈ Set.Icc (-R) R :=
    abs_le.mp (abs_apply_le_norm_historySlice x hx (by omega) j)
  have hbound : ‖sys.g i j (x (m - (l : ℤ)) j)‖ ≤ max M 0 := (hM _ hmem).trans (le_max_left _ _)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)

/-- Every distributed-delay series along `sys.solution σ ψ` is summable when `ζ_{ij·}` is
absolutely summable and `g_{ij}` is continuous. -/
theorem summable_distributedTerm_solution (sys : DiscreteHopfieldSystem n P) (σ : ℕ)
    (ψ : PastHistory n) (hζ : ∀ i j : Fin n, Summable fun l : ℕ ↦ |sys.ζ i j l|)
    (hg : ∀ i j : Fin n, Continuous (sys.g i j)) (m : ℕ) (i j : Fin n) :
    Summable fun l : ℕ ↦ sys.ζ i j l * sys.g i j (sys.solution σ ψ ((m : ℤ) - (l : ℤ)) j) :=
  sys.summable_distributedTerm_of_isBoundedOnNonpos (sys.isBoundedOnNonpos_solution σ ψ)
    (hζ i j) (hg i j) (m : ℤ)

/-- Uniqueness of classical solutions: any `x` satisfying `sys.IsClassicalSolution σ ψ x` equals
`sys.solution σ ψ`. -/
theorem IsClassicalSolution.eq_solution {sys : DiscreteHopfieldSystem n P} {σ : ℕ}
    {ψ : PastHistory n} {x : ℤ → Fin n → ℝ} (hx_sol : sys.IsClassicalSolution σ ψ x) :
    x = sys.solution σ ψ := by
  obtain ⟨⟨hx_bdd, hx_init⟩, hstep⟩ := hx_sol
  have hstage : ∀ k : ℕ, ∀ t : ℤ, t ≤ ((σ + k : ℕ) : ℤ) → x t = sys.solution σ ψ t := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have ht' : t ≤ (σ : ℤ) := by simpa using ht
      have hs : x t = historySlice x hx_bdd (σ : ℤ) ⟨t - (σ : ℤ), Int.sub_nonpos_of_le ht'⟩ := by
        rw [historySlice_apply]
        exact congrArg x (add_sub_cancel (σ : ℤ) t).symm
      rw [hs, hx_init, sys.solution_of_le σ ψ ht']
    | succ k ih =>
      intro t ht
      rcases lt_or_eq_of_le ht with hlt | rfl
      · exact ih t (by push_cast at hlt ⊢; omega)
      · set m : ℕ := σ + k
        have hm : σ ≤ m := Nat.le_add_right σ k
        have ht_eq : ((σ + (k + 1) : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast [m]; omega
        rw [ht_eq]; ext i
        rw [(hstep m hm).2 i, sys.solution_step σ ψ hm i]
        have hle_m : ∀ d : ℕ, (m : ℤ) - (d : ℤ) ≤ ((σ + k : ℕ) : ℤ) := fun d ↦ by
          push_cast [m]; omega
        rw [ih _ (hle_m (sys.ν i m))]
        congr 2
        · congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by
              rw [ih _ (hle_m (sys.τ i j p m))]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          exact tsum_congr fun l ↦ by rw [ih _ (hle_m l)]
  ext t i
  exact congrFun (hstage (t - (σ : ℤ)).toNat t (by push_cast; omega)) i

/-- Under absolute summability of `ζ_{ij·}` and continuity of `g_{ij}`, the initial value problem
for `sys` at `(σ, ψ)` admits a unique classical solution, namely `sys.solution σ ψ`. -/
theorem existsUnique_isClassicalSolution (sys : DiscreteHopfieldSystem n P) (σ : ℕ)
    (ψ : PastHistory n) (hζ : ∀ i j : Fin n, Summable fun l : ℕ ↦ |sys.ζ i j l|)
    (hg : ∀ i j : Fin n, Continuous (sys.g i j)) :
    ∃! x : ℤ → Fin n → ℝ, sys.IsClassicalSolution σ ψ x :=
  ⟨sys.solution σ ψ,
    ⟨⟨sys.isBoundedOnNonpos_solution σ ψ, sys.historySlice_solution_init σ ψ⟩, fun m hm ↦
      ⟨sys.summable_distributedTerm_solution σ ψ hζ hg m, sys.solution_step σ ψ hm⟩⟩,
    fun _ hx ↦ hx.eq_solution⟩

end SystemEvolution

end DiscreteHopfieldSystem

end Papers.arxiv_2502_11016
