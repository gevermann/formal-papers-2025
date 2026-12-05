module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2505_15618.MarkovDetailedBalance

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Range Process and Non-Interacting Particles (`arXiv:2505.15618v1`)

Formalization of Section 8.2 (zero-range process and non-interacting random walk) and Appendix A
of Bernard Derrida, *Lecture notes on large deviations in non-equilibrium diffusive systems*
(`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms:

1. **Zero-range process** (Section 8.2 & Appendix A): fixed-`N`
   Markov generator `zrpChainGenerator` on `ZrpConfig L N`, recursive weights `zrpWeight`,
   detailed balance and invariant distribution `zrpInvProb`, microscopic gradient current
   `⟨u(n_i)⟩ - ⟨u(n_{i+1})⟩`, partition-function convolution recurrence, exact identity
   `⟨u(n_i)⟩ = Z_L(N - 1) / Z_L(N)`, thermodynamic transport identities `D(ρ) = f''(ρ) exp(f'(ρ))`
   and `σ(ρ) = 2 exp(f'(ρ))`, and refutation of the missing `v(m)` factor in `zrpGrandNormPrinted`.
2. **Non-interacting particles / random walk** (Section 8.2): specialization
   `u(n) = n`, multinomial closed form `zrpPartition = L^N / N!`, `rwFreeEnergy ρ = ρ log ρ - ρ`,
   `D(ρ) = 1`, `σ(ρ) = 2 * ρ`, and exact verification of `zrpGrandNormTrue = 1`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`):
  - Section 8.2 (lines 1168–1192): `\label{eq97a}`, `\label{rw}`.
  - Appendix A (lines 1991–2017): ZRP invariant measure, convolution recurrence, `⟨u(n)⟩` ratio,
    and hydrodynamic transport coefficients.

## Formalization Notes

- `main.tex` (`arXiv:2505.15618v1`), Appendix A, line 2006: the
  printed grand-canonical saddle-point normalization
  `1 = exp(f(ρ) - ρ f'(ρ)) ∑_{m ≥ 0} exp(m f'(ρ))` (`zrpGrandNormPrinted`) omits the single-site
  weight factor `v(m)` (`zrpWeight u m`) inside the sum (`zrpGrandNormTrue`). On non-interacting
  particles (`u(n) = n`, `f(ρ) = ρ log ρ - ρ`), `zrpGrandNormTrue = 1` for all `ρ > 0`, whereas
  `zrpGrandNormPrinted` equals `2 / √e ≠ 1` at `ρ = 1 / 2` and fails to converge for `ρ ≥ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

open Filter Matrix
open scoped Matrix Topology Nat

/-! ### Section 8.2 & Appendix A: Zero-Range Process and Grand-Canonical Normalization -/

section ZeroRangeProcess

/-- Canonical `N`-particle zero-range configuration space `{c : Fin L → ℕ // ∑ i, c i = N}`. -/
abbrev ZrpConfig (L N : ℕ) : Type := ↥(Finset.finAntidiagonal L N)

/-- Single-particle hop coordinate update from site `i` to site `j` on `Fin L → ℕ`. -/
def zrpHopVal {L : ℕ} (c : Fin L → ℕ) (i j : Fin L) : Fin L → ℕ := fun k ↦
  if k = i then c i - 1 else if k = j then c j + 1 else c k

/-- Total particle number is conserved by `zrpHopVal` when `i ≠ j` and `0 < c.1 i`. -/
theorem sum_zrpHopVal {L N : ℕ} (c : ZrpConfig L N) {i j : Fin L} (hij : i ≠ j)
    (hi : 0 < c.1 i) : ∑ k : Fin L, zrpHopVal c.1 i j k = N := by
  have hsum : ∑ k : Fin L, c.1 k = N := Finset.mem_finAntidiagonal.mp c.2
  have heq : ∑ k : Fin L, zrpHopVal c.1 i j k = ∑ k : Fin L, c.1 k := by
    rw [← Finset.add_sum_erase Finset.univ (zrpHopVal c.1 i j) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ c.1 (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (zrpHopVal c.1 i j)
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← Finset.add_sum_erase _ c.1 (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have h1 : zrpHopVal c.1 i j i = c.1 i - 1 := by simp [zrpHopVal]
    have h2 : zrpHopVal c.1 i j j = c.1 j + 1 := by simp [zrpHopVal, hij.symm]
    have h3 : ∑ k ∈ (Finset.univ.erase i).erase j, zrpHopVal c.1 i j k =
        ∑ k ∈ (Finset.univ.erase i).erase j, c.1 k := Finset.sum_congr rfl fun k hk ↦ by
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp [zrpHopVal, hki, hkj]
    rw [h1, h2, h3]
    omega
  exact heq.trans hsum

/-- Particle hop from occupied site `i` to distinct site `j` on `ZrpConfig L N`. -/
def zrpHop {L N : ℕ} (c : ZrpConfig L N) {i j : Fin L} (hij : i ≠ j) (hi : 0 < c.1 i) :
    ZrpConfig L N :=
  ⟨zrpHopVal c.1 i j, Finset.mem_finAntidiagonal.mpr (sum_zrpHopVal c hij hi)⟩

private theorem zrpHop_ne {L N : ℕ} (c : ZrpConfig L N) {i j : Fin L} (hij : i ≠ j)
    (hi : 0 < c.1 i) : zrpHop c hij hi ≠ c := by
  intro heq
  have hval := congrArg (fun d : ZrpConfig L N ↦ d.1 i) heq
  change zrpHopVal c.1 i j i = c.1 i at hval
  simp only [zrpHopVal, ↓reduceIte] at hval
  omega

private theorem zrpHop_zrpHop {L N : ℕ} (c : ZrpConfig L N) {i j : Fin L} (hij : i ≠ j)
    (hi : 0 < c.1 i) :
    have hj : 0 < (zrpHop c hij hi).1 j := by
      change 0 < zrpHopVal c.1 i j j
      simp only [zrpHopVal, hij.symm, ↓reduceIte]; omega
    zrpHop (zrpHop c hij hi) hij.symm hj = c := by
  ext k
  change zrpHopVal (zrpHopVal c.1 i j) j i k = c.1 k
  by_cases hkj : k = j
  · subst hkj; simp [zrpHopVal, hij.symm]
  · by_cases hki : k = i
    · subst hki; simp [zrpHopVal, hij]; omega
    · simp [zrpHopVal, hki, hkj]

/-- Single-site ZRP stationary weight `v(n)` defined recursively by `v(0) = 1` and
`v(n + 1) = v(n) / u(n + 1)`. -/
noncomputable def zrpWeight (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => zrpWeight u n / u (n + 1)

/-- Base weight `zrpWeight u 0 = 1`. -/
@[simp, grind =]
theorem zrpWeight_zero (u : ℕ → ℝ) : zrpWeight u 0 = 1 := rfl

/-- Recursive weight step `zrpWeight u (n + 1) = zrpWeight u n / u (n + 1)`. -/
@[simp, grind =]
theorem zrpWeight_succ (u : ℕ → ℝ) (n : ℕ) :
    zrpWeight u (n + 1) = zrpWeight u n / u (n + 1) := rfl

/-- Weight recurrence cancellation: `u (n + 1) * zrpWeight u (n + 1) = zrpWeight u n` when
`u (n + 1) ≠ 0`. -/
theorem mul_zrpWeight_succ {u : ℕ → ℝ} {n : ℕ} (hu : u (n + 1) ≠ 0) :
    u (n + 1) * zrpWeight u (n + 1) = zrpWeight u n := by
  rw [zrpWeight_succ, mul_div_cancel₀ _ hu]

/-- `zrpWeight u n ≥ 0` whenever `∀ m, 1 ≤ m → 0 ≤ u m`. -/
theorem zrpWeight_nonneg {u : ℕ → ℝ} (hu : ∀ m : ℕ, 1 ≤ m → 0 ≤ u m) (n : ℕ) :
    0 ≤ zrpWeight u n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact div_nonneg ih (hu (n + 1) (by omega))

/-- `zrpWeight u n > 0` whenever `∀ m, 1 ≤ m → 0 < u m`. -/
theorem zrpWeight_pos {u : ℕ → ℝ} (hu : ∀ m : ℕ, 1 ≤ m → 0 < u m) (n : ℕ) :
    0 < zrpWeight u n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact div_pos ih (hu (n + 1) (by omega))

/-- Product stationary weight `∏ i, zrpWeight u (c i)` on `Fin L → ℕ`. -/
noncomputable def zrpConfigWeight (u : ℕ → ℝ) {L : ℕ} (c : Fin L → ℕ) : ℝ :=
  ∏ i : Fin L, zrpWeight u (c i)

/-- Definitional expansion of `zrpConfigWeight`. -/
theorem zrpConfigWeight_def (u : ℕ → ℝ) {L : ℕ} (c : Fin L → ℕ) :
    zrpConfigWeight u c = ∏ i : Fin L, zrpWeight u (c i) := rfl

/-- Positivity of `zrpConfigWeight u c` whenever `∀ m ≥ 1, 0 < u m`. -/
theorem zrpConfigWeight_pos {u : ℕ → ℝ} (hu : ∀ m : ℕ, 1 ≤ m → 0 < u m) {L : ℕ}
    (c : Fin L → ℕ) : 0 < zrpConfigWeight u c :=
  Finset.prod_pos fun i _ ↦ zrpWeight_pos hu (c i)

/-- Nonnegativity of `zrpConfigWeight u c` whenever `∀ m ≥ 1, 0 ≤ u m`. -/
theorem zrpConfigWeight_nonneg {u : ℕ → ℝ} (hu : ∀ m : ℕ, 1 ≤ m → 0 ≤ u m) {L : ℕ}
    (c : Fin L → ℕ) : 0 ≤ zrpConfigWeight u c :=
  Finset.prod_nonneg fun i _ ↦ zrpWeight_nonneg hu (c i)

/-- Canonical `N`-particle ZRP partition function `Z_L(N) = ∑_{∑ c = N} ∏ i, v(c i)`. -/
noncomputable def zrpPartition (u : ℕ → ℝ) (L N : ℕ) : ℝ :=
  ∑ c ∈ Finset.finAntidiagonal L N, zrpConfigWeight u c

/-- Definitional expansion of `zrpPartition`. -/
theorem zrpPartition_def (u : ℕ → ℝ) (L N : ℕ) :
    zrpPartition u L N = ∑ c ∈ Finset.finAntidiagonal L N, zrpConfigWeight u c := rfl

/-- `zrpPartition u L N > 0` whenever `1 ≤ L` and `∀ m ≥ 1, 0 < u m`. -/
theorem zrpPartition_pos {u : ℕ → ℝ} (hu : ∀ m : ℕ, 1 ≤ m → 0 < u m) {L : ℕ} (hL : 1 ≤ L)
    (N : ℕ) : 0 < zrpPartition u L N := by
  let c₀ : Fin L → ℕ := fun i ↦ if i.1 = 0 then N else 0
  have hc₀ : c₀ ∈ Finset.finAntidiagonal L N := by
    rw [Finset.mem_finAntidiagonal]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin L)]
    · simp [c₀]
    · intro j _ hj
      have hne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [c₀, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [zrpPartition_def]
  exact Finset.sum_pos' (fun c _ ↦ zrpConfigWeight_nonneg (fun m hm ↦ (hu m hm).le) c)
    ⟨c₀, hc₀, zrpConfigWeight_pos hu c₀⟩

/-- Canonical invariant distribution `Pro(c) = zrpConfigWeight u c.1 / zrpPartition u L N` on
`ZrpConfig L N`. -/
noncomputable def zrpInvProb (u : ℕ → ℝ) (L N : ℕ) (c : ZrpConfig L N) : ℝ :=
  zrpConfigWeight u c.1 / zrpPartition u L N

/-- Definitional expansion of `zrpInvProb`. -/
theorem zrpInvProb_def (u : ℕ → ℝ) (L N : ℕ) (c : ZrpConfig L N) :
    zrpInvProb u L N c = zrpConfigWeight u c.1 / zrpPartition u L N := rfl

/-- `zrpInvProb u L N` sums to `1` over `ZrpConfig L N` when `1 ≤ L` and `∀ m ≥ 1, 0 < u m`. -/
theorem sum_zrpInvProb {u : ℕ → ℝ} (hu : ∀ m : ℕ, 1 ≤ m → 0 < u m) {L : ℕ} (hL : 1 ≤ L)
    (N : ℕ) : ∑ c : ZrpConfig L N, zrpInvProb u L N c = 1 := by
  simp only [zrpInvProb_def, ← Finset.sum_div, Finset.sum_coe_sort, ← zrpPartition_def]
  exact div_self (zrpPartition_pos hu hL N).ne'

/-- Directed ZRP hop generator from site `i` to site `j` at rate `u (n_i)` (when `i ≠ j` and
`0 < n_i`). -/
noncomputable def zrpDirHopGenerator (u : ℕ → ℝ) (L N : ℕ) (i j : Fin L) :
    Matrix (ZrpConfig L N) (ZrpConfig L N) ℝ := fun c' c ↦
  if h : i ≠ j ∧ 0 < c.1 i then
    if c' = c then -u (c.1 i) else if c' = zrpHop c h.1 h.2 then u (c.1 i) else 0
  else 0

/-- Definitional expansion of `zrpDirHopGenerator`. -/
theorem zrpDirHopGenerator_def (u : ℕ → ℝ) (L N : ℕ) (i j : Fin L) :
    zrpDirHopGenerator u L N i j = fun c' c ↦
      if h : i ≠ j ∧ 0 < c.1 i then
        if c' = c then -u (c.1 i) else if c' = zrpHop c h.1 h.2 then u (c.1 i) else 0
      else 0 := rfl

@[simp]
private theorem zrpDirHopGenerator_apply (u : ℕ → ℝ) (L N : ℕ) (i j : Fin L)
    (c' c : ZrpConfig L N) :
    zrpDirHopGenerator u L N i j c' c =
      if h : i ≠ j ∧ 0 < c.1 i then
        if c' = c then -u (c.1 i) else if c' = zrpHop c h.1 h.2 then u (c.1 i) else 0
      else 0 := rfl

private theorem zrpDirHopGenerator_of_pos (u : ℕ → ℝ) (L N : ℕ) {i j : Fin L}
    {c' c : ZrpConfig L N} (hij : i ≠ j) (hi : 0 < c.1 i) :
    zrpDirHopGenerator u L N i j c' c =
      if c' = c then -u (c.1 i) else if c' = zrpHop c hij hi then u (c.1 i) else 0 := by
  have h : i ≠ j ∧ 0 < c.1 i := ⟨hij, hi⟩
  rw [zrpDirHopGenerator_apply, dite_eq_left_of_eq_true (eq_true h)]

private theorem zrpDirHopGenerator_of_not (u : ℕ → ℝ) (L N : ℕ) {i j : Fin L}
    {c' c : ZrpConfig L N} (h : ¬ (i ≠ j ∧ 0 < c.1 i)) :
    zrpDirHopGenerator u L N i j c' c = 0 := by
  rw [zrpDirHopGenerator_apply, dite_eq_right_of_eq_false (eq_false h)]

/-- `zrpDirHopGenerator` is a column-Markov generator whenever `∀ n, 0 ≤ u n`. -/
theorem isColMarkovGenerator_zrpDirHopGenerator {u : ℕ → ℝ} (hu : ∀ n : ℕ, 0 ≤ u n)
    (L N : ℕ) (i j : Fin L) : IsColMarkovGenerator (zrpDirHopGenerator u L N i j) := by
  classical
  refine ⟨fun c' c hc'c ↦ ?_, fun c ↦ ?_⟩
  · by_cases h : i ≠ j ∧ 0 < c.1 i
    · rw [zrpDirHopGenerator_of_pos u L N h.1 h.2]
      simp only [hc'c, ↓reduceIte]
      split_ifs
      · exact hu (c.1 i)
      · exact le_rfl
    · rw [zrpDirHopGenerator_of_not u L N h]
  · by_cases h : i ≠ j ∧ 0 < c.1 i
    · have hne : zrpHop c h.1 h.2 ≠ c := zrpHop_ne c h.1 h.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
      have h0 : ∑ x ∈ (Finset.univ.erase c).erase (zrpHop c h.1 h.2),
          zrpDirHopGenerator u L N i j x c = 0 := Finset.sum_eq_zero fun x hx ↦ by
        have hx2 := Finset.ne_of_mem_erase hx
        have hx1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        simp [zrpDirHopGenerator_apply, h, hx1, hx2]
      have hd : zrpDirHopGenerator u L N i j c c = -u (c.1 i) := by
        simp [zrpDirHopGenerator_apply, h]
      have hs : zrpDirHopGenerator u L N i j (zrpHop c h.1 h.2) c = u (c.1 i) := by
        simp [zrpDirHopGenerator_apply, h, hne]
      rw [hd, hs, h0, add_zero, neg_add_cancel]
    · refine Finset.sum_eq_zero fun c' _ ↦ ?_
      simp [zrpDirHopGenerator_apply, h]

/-- Symmetric nearest-neighbor ZRP bond generator on `(i, j)`. -/
noncomputable def zrpBondGenerator (u : ℕ → ℝ) (L N : ℕ) (i j : Fin L) :
    Matrix (ZrpConfig L N) (ZrpConfig L N) ℝ :=
  zrpDirHopGenerator u L N i j + zrpDirHopGenerator u L N j i

/-- Definitional expansion of `zrpBondGenerator`. -/
theorem zrpBondGenerator_def (u : ℕ → ℝ) (L N : ℕ) (i j : Fin L) :
    zrpBondGenerator u L N i j =
      zrpDirHopGenerator u L N i j + zrpDirHopGenerator u L N j i := rfl

/-- Full nearest-neighbor open-chain ZRP Markov generator on `ZrpConfig L N`. -/
noncomputable def zrpChainGenerator (u : ℕ → ℝ) (L N : ℕ) :
    Matrix (ZrpConfig L N) (ZrpConfig L N) ℝ :=
  ∑ k : Fin (L - 1), zrpBondGenerator u L N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩

/-- Definitional expansion of `zrpChainGenerator`. -/
theorem zrpChainGenerator_def (u : ℕ → ℝ) (L N : ℕ) :
    zrpChainGenerator u L N =
      ∑ k : Fin (L - 1), zrpBondGenerator u L N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := rfl

/-- `zrpChainGenerator u L N` is a column-Markov generator whenever `∀ n, 0 ≤ u n`. -/
theorem isColMarkovGenerator_zrpChainGenerator {u : ℕ → ℝ} (hu : ∀ n : ℕ, 0 ≤ u n)
    (L N : ℕ) : IsColMarkovGenerator (zrpChainGenerator u L N) :=
  isColMarkovGenerator_sum fun _ _ ↦
    (isColMarkovGenerator_zrpDirHopGenerator hu L N _ _).add
      (isColMarkovGenerator_zrpDirHopGenerator hu L N _ _)

private theorem zrpConfigWeight_zrpHop_mul {u : ℕ → ℝ} (hu : ∀ m : ℕ, 1 ≤ m → u m ≠ 0)
    {L N : ℕ} (c : ZrpConfig L N) {i j : Fin L} (hij : i ≠ j) (hi : 0 < c.1 i) :
    u ((zrpHop c hij hi).1 j) * zrpConfigWeight u (zrpHop c hij hi).1 =
      u (c.1 i) * zrpConfigWeight u c.1 := by
  let d := zrpHop c hij hi
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, zrpWeight u (d.1 k) =
      ∏ k ∈ (Finset.univ.erase i).erase j, zrpWeight u (c.1 k) :=
    Finset.prod_congr rfl fun k hk ↦ by
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      change zrpWeight u (zrpHopVal c.1 i j k) = zrpWeight u (c.1 k)
      simp [zrpHopVal, hki, hkj]
  have hd_prod : zrpConfigWeight u d.1 = zrpWeight u (d.1 i) * (zrpWeight u (d.1 j) *
      ∏ k ∈ (Finset.univ.erase i).erase j, zrpWeight u (d.1 k)) := by
    rw [zrpConfigWeight_def,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ zrpWeight u (d.1 k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun k ↦ zrpWeight u (d.1 k))
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hc_prod : zrpConfigWeight u c.1 = zrpWeight u (c.1 i) * (zrpWeight u (c.1 j) *
      ∏ k ∈ (Finset.univ.erase i).erase j, zrpWeight u (c.1 k)) := by
    rw [zrpConfigWeight_def,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ zrpWeight u (c.1 k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun k ↦ zrpWeight u (c.1 k))
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hdi : d.1 i = c.1 i - 1 := by change zrpHopVal c.1 i j i = c.1 i - 1; simp [zrpHopVal]
  have hdj : d.1 j = c.1 j + 1 := by
    change zrpHopVal c.1 i j j = c.1 j + 1; simp [zrpHopVal, hij.symm]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hi
  rw [hd_prod, hc_prod, hrest, hdi, hdj, hm, Nat.add_sub_cancel]
  have hu1 : u (c.1 j + 1) * zrpWeight u (c.1 j + 1) = zrpWeight u (c.1 j) :=
    mul_zrpWeight_succ (hu (c.1 j + 1) (by omega))
  have hu2 : u (m + 1) * zrpWeight u (m + 1) = zrpWeight u m :=
    mul_zrpWeight_succ (hu (m + 1) (by omega))
  calc u (c.1 j + 1) * (zrpWeight u m * (zrpWeight u (c.1 j + 1) *
        ∏ k ∈ (Finset.univ.erase i).erase j, zrpWeight u (c.1 k)))
      = zrpWeight u m * ((u (c.1 j + 1) * zrpWeight u (c.1 j + 1)) *
          ∏ k ∈ (Finset.univ.erase i).erase j, zrpWeight u (c.1 k)) := by ring
    _ = zrpWeight u m * (zrpWeight u (c.1 j) *
          ∏ k ∈ (Finset.univ.erase i).erase j, zrpWeight u (c.1 k)) := by rw [hu1]
    _ = (u (m + 1) * zrpWeight u (m + 1)) * (zrpWeight u (c.1 j) *
          ∏ k ∈ (Finset.univ.erase i).erase j, zrpWeight u (c.1 k)) := by rw [hu2]
    _ = u (m + 1) * (zrpWeight u (m + 1) * (zrpWeight u (c.1 j) *
          ∏ k ∈ (Finset.univ.erase i).erase j, zrpWeight u (c.1 k))) := by ring

private theorem zrpDirHop_offDiag_balance {u : ℕ → ℝ} (hu : ∀ m : ℕ, 1 ≤ m → u m ≠ 0)
    {L N : ℕ} (i j : Fin L) {c c' : ZrpConfig L N} (hcc' : c' ≠ c) :
    zrpDirHopGenerator u L N i j c' c * zrpConfigWeight u c.1 =
      zrpDirHopGenerator u L N j i c c' * zrpConfigWeight u c'.1 := by
  by_cases h : i ≠ j ∧ 0 < c.1 i
  · by_cases hhop : c' = zrpHop c h.1 h.2
    · subst hhop
      have hj : 0 < (zrpHop c h.1 h.2).1 j := by
        change 0 < zrpHopVal c.1 i j j; simp [zrpHopVal, h.1.symm]
      have h1 : zrpDirHopGenerator u L N i j (zrpHop c h.1 h.2) c = u (c.1 i) := by
        simp [zrpDirHopGenerator_apply, h, hcc']
      have hback : c = zrpHop (zrpHop c h.1 h.2) h.1.symm hj := (zrpHop_zrpHop c h.1 h.2).symm
      have hji : j ≠ i := h.1.symm
      have h2 : zrpDirHopGenerator u L N j i c (zrpHop c h.1 h.2) =
          u ((zrpHop c h.1 h.2).1 j) := by
        rw [zrpDirHopGenerator_of_pos u L N hji hj]
        simp only [hcc'.symm, ↓reduceIte]
        split_ifs with h_eq
        · rfl
        · exact absurd hback h_eq
      rw [h1, h2, zrpConfigWeight_zrpHop_mul hu c h.1 h.2]
    · have h1 : zrpDirHopGenerator u L N i j c' c = 0 := by
        simp [zrpDirHopGenerator_apply, h, hcc', hhop]
      have h2 : zrpDirHopGenerator u L N j i c c' = 0 := by
        by_cases h' : j ≠ i ∧ 0 < c'.1 j
        · rw [zrpDirHopGenerator_of_pos u L N h'.1 h'.2]
          simp only [hcc'.symm, ↓reduceIte]
          split_ifs with hback
          · subst hback
            exact absurd (zrpHop_zrpHop c' h'.1 h'.2).symm hhop
          · rfl
        · exact zrpDirHopGenerator_of_not u L N h'
      rw [h1, h2, zero_mul, zero_mul]
  · have h1 : zrpDirHopGenerator u L N i j c' c = 0 := zrpDirHopGenerator_of_not u L N h
    have h2 : zrpDirHopGenerator u L N j i c c' = 0 := by
      by_cases h' : j ≠ i ∧ 0 < c'.1 j
      · rw [zrpDirHopGenerator_of_pos u L N h'.1 h'.2]
        simp only [hcc'.symm, ↓reduceIte]
        split_ifs with hback
        · exfalso
          have hi : 0 < c.1 i := by
            rw [hback]; change 0 < zrpHopVal c'.1 j i i; simp [zrpHopVal, h'.1.symm]
          exact h ⟨h'.1.symm, hi⟩
        · rfl
      · exact zrpDirHopGenerator_of_not u L N h'
    rw [h1, h2, zero_mul, zero_mul]

/-- **Detailed balance for ZRP weights**: on every hop edge `(i, j)`,
`(zrpBondGenerator u L N i j c' c) * zrpConfigWeight u c.1` is symmetric in `c, c'`. -/
theorem zrpBondGenerator_detailedBalance_weight {u : ℕ → ℝ} (hu : ∀ m : ℕ, 1 ≤ m → u m ≠ 0)
    (L N : ℕ) (i j : Fin L) (c c' : ZrpConfig L N) :
    zrpBondGenerator u L N i j c' c * zrpConfigWeight u c.1 =
      zrpBondGenerator u L N i j c c' * zrpConfigWeight u c'.1 := by
  by_cases hcc' : c' = c
  · subst hcc'; rfl
  · simp only [zrpBondGenerator_def, Matrix.add_apply, add_mul]
    rw [zrpDirHop_offDiag_balance hu i j hcc', zrpDirHop_offDiag_balance hu j i hcc', add_comm]

/-- **`HasDetailedBalance` for `zrpChainGenerator`** at inverse temperature `β = 1` with respect
to energy `E c = -Real.log (zrpConfigWeight u c.1)` when `∀ m ≥ 1, 0 < u m`. -/
theorem hasDetailedBalance_zrpChainGenerator {u : ℕ → ℝ} (hu : ∀ m : ℕ, 1 ≤ m → 0 < u m)
    (L N : ℕ) :
    HasDetailedBalance (zrpChainGenerator u L N)
      (fun c : ZrpConfig L N ↦ -Real.log (zrpConfigWeight u c.1)) 1 := by
  have hu0 : ∀ m : ℕ, 1 ≤ m → u m ≠ 0 := fun m hm ↦ (hu m hm).ne'
  intro c c'
  have hexp : ∀ x : ZrpConfig L N,
      Real.exp (-1 * -Real.log (zrpConfigWeight u x.1)) = zrpConfigWeight u x.1 := fun x ↦ by
    rw [neg_mul, one_mul, neg_neg, Real.exp_log (zrpConfigWeight_pos hu x.1)]
  rw [hexp c, hexp c', zrpChainGenerator_def]
  simp only [Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦
    zrpBondGenerator_detailedBalance_weight hu0 L N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c c'

/-- **Stationarity of `zrpInvProb` under `zrpChainGenerator`** when `1 ≤ L`, `u 0 ≥ 0`, and
`∀ m ≥ 1, 0 < u m`. -/
theorem zrpChainGenerator_mulVec_zrpInvProb_eq_zero {u : ℕ → ℝ} (hu0 : 0 ≤ u 0)
    (hu : ∀ m : ℕ, 1 ≤ m → 0 < u m) {L : ℕ} (hL : 1 ≤ L) (N : ℕ) :
    zrpChainGenerator u L N *ᵥ zrpInvProb u L N = 0 := by
  have hu_nn : ∀ m : ℕ, 0 ≤ u m := fun m ↦ by
    rcases m with _ | m
    · exact hu0
    · exact (hu (m + 1) (by omega)).le
  have hu_ne : ∀ m : ℕ, 1 ≤ m → u m ≠ 0 := fun m hm ↦ (hu m hm).ne'
  have hgen := isColMarkovGenerator_zrpChainGenerator hu_nn L N
  ext c'
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  simp only [zrpInvProb_def, mul_div_assoc', ← Finset.sum_div]
  rw [div_eq_zero_iff]
  left
  have hbal : ∀ c : ZrpConfig L N,
      zrpChainGenerator u L N c' c * zrpConfigWeight u c.1 =
        zrpChainGenerator u L N c c' * zrpConfigWeight u c'.1 := fun c ↦ by
    rw [zrpChainGenerator_def]
    simp only [Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦
      zrpBondGenerator_detailedBalance_weight hu_ne L N ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c c'
  rw [Finset.sum_congr rfl fun c _ ↦ hbal c, ← Finset.sum_mul, hgen.2 c', zero_mul]

/-- Microscopic ZRP bond current across `(k, k + 1)`: `⟨u(n_k) - u(n_{k+1})⟩_p`. -/
noncomputable def zrpBondCurrentMean (u : ℕ → ℝ) {L N : ℕ} (p : ZrpConfig L N → ℝ)
    (k : Fin (L - 1)) : ℝ :=
  (∑ c : ZrpConfig L N, u (c.1 ⟨k.1, by omega⟩) * p c) -
    (∑ c : ZrpConfig L N, u (c.1 ⟨k.1 + 1, by omega⟩) * p c)

/-- Definitional expansion of `zrpBondCurrentMean`. -/
theorem zrpBondCurrentMean_def (u : ℕ → ℝ) {L N : ℕ} (p : ZrpConfig L N → ℝ)
    (k : Fin (L - 1)) :
    zrpBondCurrentMean u p k =
      (∑ c : ZrpConfig L N, u (c.1 ⟨k.1, by omega⟩) * p c) -
        (∑ c : ZrpConfig L N, u (c.1 ⟨k.1 + 1, by omega⟩) * p c) := rfl

private theorem sum_mul_zrpDirHop_mulVec {u : ℕ → ℝ} {L N : ℕ} {i j : Fin L} (hij : i ≠ j)
    (f p : ZrpConfig L N → ℝ) :
    ∑ c' : ZrpConfig L N, f c' * (zrpDirHopGenerator u L N i j *ᵥ p) c' =
      ∑ c : ZrpConfig L N,
        (if h : 0 < c.1 i then u (c.1 i) * (f (zrpHop c hij h) - f c) else 0) * p c := by
  classical
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hi : 0 < c.1 i
  · simp only [hi, ↓reduceDIte]
    have hne : zrpHop c hij hi ≠ c := zrpHop_ne c hij hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    have h0 : ∑ x ∈ (Finset.univ.erase c).erase (zrpHop c hij hi),
        f x * (zrpDirHopGenerator u L N i j x c * p c) = 0 := Finset.sum_eq_zero fun x hx ↦ by
      have hx2 := Finset.ne_of_mem_erase hx
      have hx1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      simp [zrpDirHopGenerator_apply, hij, hi, hx1, hx2]
    have hd : zrpDirHopGenerator u L N i j c c = -u (c.1 i) := by
      simp [zrpDirHopGenerator_apply, hij, hi]
    have hs : zrpDirHopGenerator u L N i j (zrpHop c hij hi) c = u (c.1 i) := by
      simp [zrpDirHopGenerator_apply, hij, hi, hne]
    rw [hd, hs, h0, add_zero]; ring
  · simp only [hi, ↓reduceDIte, zero_mul]
    exact Finset.sum_eq_zero fun c' _ ↦ by
      simp [zrpDirHopGenerator_apply, hi]

private noncomputable def zrpRightMass {L N : ℕ} (k : ℕ) (c : ZrpConfig L N) : ℝ :=
  ∑ j : Fin L, if k < j.1 then (c.1 j : ℝ) else 0

private theorem zrpRightMass_hop_of_le {L N : ℕ} {k : ℕ} {c : ZrpConfig L N} {i j : Fin L}
    (hij : i ≠ j) (hi0 : 0 < c.1 i) (hi : i.1 ≤ k) (hj : j.1 ≤ k) :
    zrpRightMass k (zrpHop c hij hi0) = zrpRightMass k c := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs with hm
  · have hmi : m ≠ i := fun h ↦ by subst h; omega
    have hmj : m ≠ j := fun h ↦ by subst h; omega
    change (zrpHopVal c.1 i j m : ℝ) = (c.1 m : ℝ)
    simp [zrpHopVal, hmi, hmj]
  · rfl

private theorem zrpRightMass_hop_of_gt {L N : ℕ} {k : ℕ} {c : ZrpConfig L N} {i j : Fin L}
    (hij : i ≠ j) (hi0 : 0 < c.1 i) (hi : k < i.1) (hj : k < j.1) :
    zrpRightMass k (zrpHop c hij hi0) = zrpRightMass k c := by
  simp only [zrpRightMass]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ m ∈ (Finset.univ.erase i).erase j,
        (if k < m.1 then ((zrpHop c hij hi0).1 m : ℝ) else 0) =
      ∑ m ∈ (Finset.univ.erase i).erase j, (if k < m.1 then (c.1 m : ℝ) else 0) :=
    Finset.sum_congr rfl fun m hm ↦ by
      have hmj : m ≠ j := Finset.ne_of_mem_erase hm
      have hmi : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
      split_ifs
      · change (zrpHopVal c.1 i j m : ℝ) = (c.1 m : ℝ)
        simp [zrpHopVal, hmi, hmj]
      · rfl
  have h1 : (zrpHop c hij hi0).1 i = c.1 i - 1 := by
    change zrpHopVal c.1 i j i = c.1 i - 1; simp [zrpHopVal]
  have h2 : (zrpHop c hij hi0).1 j = c.1 j + 1 := by
    change zrpHopVal c.1 i j j = c.1 j + 1; simp [zrpHopVal, hij.symm]
  simp only [hi, hj, ↓reduceIte, h1, h2, hrest]
  rw [Nat.cast_sub hi0, Nat.cast_add, Nat.cast_one]; ring

private theorem zrpRightMass_hop_forward {L N : ℕ} {k : ℕ} {c : ZrpConfig L N} {i j : Fin L}
    (hij : i ≠ j) (hi0 : 0 < c.1 i) (hi : i.1 ≤ k) (hj : k < j.1) :
    zrpRightMass k (zrpHop c hij hi0) - zrpRightMass k c = 1 := by
  simp only [zrpRightMass, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · have h2 : (zrpHop c hij hi0).1 j = c.1 j + 1 := by
      change zrpHopVal c.1 i j j = c.1 j + 1; simp [zrpHopVal, hij.symm]
    simp [hj, h2]
  · intro m _ hmj
    by_cases hmi : m = i
    · have hni : ¬ k < m.1 := by rw [hmi]; omega
      simp [hni]
    · change (if k < m.1 then (zrpHopVal c.1 i j m : ℝ) else 0) -
        (if k < m.1 then (c.1 m : ℝ) else 0) = 0
      simp [zrpHopVal, hmi, hmj]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem zrpRightMass_hop_backward {L N : ℕ} {k : ℕ} {c : ZrpConfig L N} {i j : Fin L}
    (hij : i ≠ j) (hj0 : 0 < c.1 j) (hi : i.1 ≤ k) (hj : k < j.1) :
    zrpRightMass k (zrpHop c hij.symm hj0) - zrpRightMass k c = -1 := by
  simp only [zrpRightMass, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · have h2 : (zrpHop c hij.symm hj0).1 j = c.1 j - 1 := by
      change zrpHopVal c.1 j i j = c.1 j - 1; simp [zrpHopVal]
    simp [hj, h2, Nat.cast_sub hj0]
  · intro m _ hmj
    by_cases hmi : m = i
    · have hni : ¬ k < m.1 := by rw [hmi]; omega
      simp [hni]
    · change (if k < m.1 then (zrpHopVal c.1 j i m : ℝ) else 0) -
        (if k < m.1 then (c.1 m : ℝ) else 0) = 0
      simp [zrpHopVal, hmj, hmi]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **Generator derivation of ZRP gradient current**: the rate of change of
right-side particle mass across bond `(k, k + 1)` under `zrpChainGenerator u L N` equals
`zrpBondCurrentMean u p k = ⟨u(n_k)⟩_p - ⟨u(n_{k+1})⟩_p`. -/
theorem zrpBondCurrentMean_eq_generator_rightMass {u : ℕ → ℝ} (hu0 : u 0 = 0) {L N : ℕ}
    (p : ZrpConfig L N → ℝ) (k : Fin (L - 1)) :
    ∑ c' : ZrpConfig L N,
        (∑ j : Fin L, if k.1 < j.1 then (c'.1 j : ℝ) else 0) *
          (zrpChainGenerator u L N *ᵥ p) c' =
      zrpBondCurrentMean u p k := by
  have hk_ne : ∀ m : Fin (L - 1), (⟨m.1, by omega⟩ : Fin L) ≠ ⟨m.1 + 1, by omega⟩ := fun m h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hterm : ∀ m : Fin (L - 1),
      ∑ c' : ZrpConfig L N, zrpRightMass k.1 c' *
          (zrpBondGenerator u L N ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩ *ᵥ p) c' =
        if m = k then zrpBondCurrentMean u p k else 0 := fun m ↦ by
    rw [zrpBondGenerator_def, Matrix.add_mulVec]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [sum_mul_zrpDirHop_mulVec (hk_ne m), sum_mul_zrpDirHop_mulVec (hk_ne m).symm,
      ← Finset.sum_add_distrib]
    by_cases hmk : m = k
    · subst hmk
      simp only [↓reduceIte]
      rw [zrpBondCurrentMean_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← sub_mul, ← add_mul]
      congr 1
      have ha : (if h : 0 < c.1 ⟨m.1, by omega⟩ then u (c.1 ⟨m.1, by omega⟩) *
            (zrpRightMass m.1 (zrpHop c (hk_ne m) h) - zrpRightMass m.1 c) else 0) =
          u (c.1 ⟨m.1, by omega⟩) := by
        split_ifs with h
        · rw [zrpRightMass_hop_forward (hk_ne m) h (by dsimp; omega) (by dsimp; omega), mul_one]
        · have hz : c.1 ⟨m.1, by omega⟩ = 0 := by omega
          rw [hz, hu0]
      have hb : (if h : 0 < c.1 ⟨m.1 + 1, by omega⟩ then u (c.1 ⟨m.1 + 1, by omega⟩) *
            (zrpRightMass m.1 (zrpHop c (hk_ne m).symm h) - zrpRightMass m.1 c) else 0) =
          -u (c.1 ⟨m.1 + 1, by omega⟩) := by
        split_ifs with h
        · rw [zrpRightMass_hop_backward (hk_ne m) h (by dsimp; omega) (by dsimp; omega)]
          ring
        · have hz : c.1 ⟨m.1 + 1, by omega⟩ = 0 := by omega
          rw [hz, hu0, neg_zero]
      rw [ha, hb, sub_eq_add_neg]
    · simp only [hmk, ↓reduceIte]
      have hne : m.1 ≠ k.1 := fun h ↦ hmk (Fin.ext h)
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (if h : 0 < c.1 ⟨m.1, by omega⟩ then u (c.1 ⟨m.1, by omega⟩) *
              (zrpRightMass k.1 (zrpHop c (hk_ne m) h) - zrpRightMass k.1 c) else 0) = 0 := by
          split_ifs with h
          · rw [zrpRightMass_hop_of_le (hk_ne m) h (by dsimp; omega) (by dsimp; omega),
              sub_self, mul_zero]
          · rfl
        have h2 : (if h : 0 < c.1 ⟨m.1 + 1, by omega⟩ then u (c.1 ⟨m.1 + 1, by omega⟩) *
              (zrpRightMass k.1 (zrpHop c (hk_ne m).symm h) - zrpRightMass k.1 c) else 0) = 0 := by
          split_ifs with h
          · rw [zrpRightMass_hop_of_le (hk_ne m).symm h (by dsimp; omega) (by dsimp; omega),
              sub_self, mul_zero]
          · rfl
        rw [h1, h2]; ring
      · have h1 : (if h : 0 < c.1 ⟨m.1, by omega⟩ then u (c.1 ⟨m.1, by omega⟩) *
              (zrpRightMass k.1 (zrpHop c (hk_ne m) h) - zrpRightMass k.1 c) else 0) = 0 := by
          split_ifs with h
          · rw [zrpRightMass_hop_of_gt (hk_ne m) h (by dsimp; omega) (by dsimp; omega),
              sub_self, mul_zero]
          · rfl
        have h2 : (if h : 0 < c.1 ⟨m.1 + 1, by omega⟩ then u (c.1 ⟨m.1 + 1, by omega⟩) *
              (zrpRightMass k.1 (zrpHop c (hk_ne m).symm h) - zrpRightMass k.1 c) else 0) = 0 := by
          split_ifs with h
          · rw [zrpRightMass_hop_of_gt (hk_ne m).symm h (by dsimp; omega) (by dsimp; omega),
              sub_self, mul_zero]
          · rfl
        rw [h1, h2]; ring
  rw [zrpChainGenerator_def, Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  change ∑ m : Fin (L - 1), ∑ c' : ZrpConfig L N, zrpRightMass k.1 c' *
    (zrpBondGenerator u L N ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩ *ᵥ p) c' = _
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Interior site occupation rate for ZRP equals discrete divergence of `zrpBondCurrentMean`:
`d/dt ⟨n_i⟩ = J_{i-1} - J_i = ⟨u(n_{i-1})⟩ + ⟨u(n_{i+1})⟩ - 2 ⟨u(n_i)⟩`. -/
theorem zrpSiteMean_chainGenerator_interior {u : ℕ → ℝ} (hu0 : u 0 = 0) {L N : ℕ}
    (p : ZrpConfig L N → ℝ) {i : Fin L} (hi0 : 0 < i.1) (hiL : i.1 + 1 < L) :
    ∑ c' : ZrpConfig L N, (c'.1 i : ℝ) * (zrpChainGenerator u L N *ᵥ p) c' =
      zrpBondCurrentMean u p ⟨i.1 - 1, by omega⟩ - zrpBondCurrentMean u p ⟨i.1, by omega⟩ := by
  rw [← zrpBondCurrentMean_eq_generator_rightMass hu0 p ⟨i.1 - 1, by omega⟩,
    ← zrpBondCurrentMean_eq_generator_rightMass hu0 p ⟨i.1, by omega⟩, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [← sub_mul]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · have h1 : i.1 - 1 < i.1 := by omega
    simp [h1]
  · intro j _ hji
    have hjne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
    have hiff : (i.1 - 1 < j.1) ↔ (i.1 < j.1) := by omega
    by_cases hj : i.1 < j.1
    · simp [hiff.mpr hj, hj]
    · simp [show ¬ i.1 - 1 < j.1 from fun h ↦ hj (hiff.mp h), hj]
  · intro h; exact absurd (Finset.mem_univ i) h

private def zrpSplitEquiv (L N : ℕ) :
    ZrpConfig (L + 1) N ≃ Σ m : ↥(Finset.range (N + 1)), ZrpConfig L (N - m.1) where
  toFun c :=
    have hsum : c.1 0 + ∑ i : Fin L, c.1 i.succ = N := by
      rw [← Fin.sum_univ_succ c.1]
      exact Finset.mem_finAntidiagonal.mp c.2
    ⟨⟨c.1 0, Finset.mem_range.mpr (by omega)⟩, ⟨Fin.tail c.1, Finset.mem_finAntidiagonal.mpr (by
      change ∑ i : Fin L, c.1 i.succ = N - c.1 0; omega)⟩⟩
  invFun p :=
    ⟨Fin.cons (α := fun _ ↦ ℕ) p.1.1 p.2.1, Finset.mem_finAntidiagonal.mpr (by
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      have hrest : ∑ i : Fin L, Fin.cons (α := fun _ ↦ ℕ) p.1.1 p.2.1 i.succ = N - p.1.1 := by
        simpa [Fin.cons_succ] using Finset.mem_finAntidiagonal.mp p.2.2
      have hm : p.1.1 < N + 1 := Finset.mem_range.mp p.1.2
      omega)⟩
  left_inv c := Subtype.ext (Fin.cons_self_tail c.1)
  right_inv p := by
    rcases p with ⟨⟨m, hm⟩, d⟩
    ext
    · simp
    · simp

private theorem zrpConfigWeight_cons (u : ℕ → ℝ) {L : ℕ} (m : ℕ) (d : Fin L → ℕ) :
    zrpConfigWeight u (Fin.cons m d) = zrpWeight u m * zrpConfigWeight u d := by
  simp only [zrpConfigWeight_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- **Appendix A convolution identity**: weighted sum of `g (c 0) * zrpConfigWeight u c` over
`finAntidiagonal (L + 1) N` splits as `∑_{m ≤ N} g m * zrpWeight u m * zrpPartition u L (N - m)`.
-/
theorem sum_finAntidiagonal_zero_mul (u : ℕ → ℝ) (g : ℕ → ℝ) (L N : ℕ) :
    ∑ c ∈ Finset.finAntidiagonal (L + 1) N, g (c 0) * zrpConfigWeight u c =
      ∑ m ∈ Finset.range (N + 1), (g m * zrpWeight u m) * zrpPartition u L (N - m) := by
  rw [← Finset.sum_coe_sort (Finset.finAntidiagonal (L + 1) N)]
  have heq : (∑ c : ZrpConfig (L + 1) N, g (c.1 0) * zrpConfigWeight u c.1) =
      ∑ p : (Σ m : ↥(Finset.range (N + 1)), ZrpConfig L (N - m.1)),
        g p.1.1 * (zrpWeight u p.1.1 * zrpConfigWeight u p.2.1) := by
    refine Fintype.sum_equiv (zrpSplitEquiv L N) _ _ fun c ↦ ?_
    simp [zrpSplitEquiv, zrpConfigWeight_def, Fin.prod_univ_succ, Fin.tail]
  rw [heq, Fintype.sum_sigma]
  have hinner : ∀ m : ↥(Finset.range (N + 1)),
      (∑ d : ZrpConfig L (N - m.1), g m.1 * (zrpWeight u m.1 * zrpConfigWeight u d.1)) =
        (g m.1 * zrpWeight u m.1) * zrpPartition u L (N - m.1) := fun m ↦ by
    simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_coe_sort, zrpPartition_def]
  simp_rw [hinner]
  exact Finset.sum_coe_sort (Finset.range (N + 1))
    (fun m ↦ (g m * zrpWeight u m) * zrpPartition u L (N - m))

/-- **ZRP partition-function convolution recurrence** (`main.tex` line 2003):
`Z_{L+1}(N) = ∑_{m=0}^N v(m) * Z_L(N - m)`. -/
theorem zrpPartition_succ (u : ℕ → ℝ) (L N : ℕ) :
    zrpPartition u (L + 1) N =
      ∑ m ∈ Finset.range (N + 1), zrpWeight u m * zrpPartition u L (N - m) := by
  simpa [zrpPartition_def] using sum_finAntidiagonal_zero_mul u (fun _ ↦ 1) L N

/-- Site permutation symmetry on `finAntidiagonal L N`: marginal sums of `g (c i)` agree with
`g (c 0)`. -/
theorem sum_finAntidiagonal_site_eq_zero (u : ℕ → ℝ) (g : ℕ → ℝ) {L : ℕ} [NeZero L]
    (N : ℕ) (i : Fin L) :
    ∑ c ∈ Finset.finAntidiagonal L N, g (c i) * zrpConfigWeight u c =
      ∑ c ∈ Finset.finAntidiagonal L N, g (c 0) * zrpConfigWeight u c := by
  classical
  let e : (Fin L → ℕ) ≃ (Fin L → ℕ) :=
    { toFun := fun c ↦ c ∘ Equiv.swap i 0
      invFun := fun c ↦ c ∘ Equiv.swap i 0
      left_inv := fun c ↦ by ext k; simp
      right_inv := fun c ↦ by ext k; simp }
  refine Finset.sum_bij (fun c _ ↦ e c) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_finAntidiagonal] at hc ⊢
    simpa [e] using (Fintype.sum_equiv (Equiv.swap i 0) _ _ (fun _ ↦ rfl)).trans hc
  · intro _ _ _ _ h; exact e.injective h
  · intro d hd
    refine ⟨e.symm d, ?_, e.apply_symm_apply d⟩
    rw [Finset.mem_finAntidiagonal] at hd ⊢
    change ∑ k : Fin L, d (Equiv.swap i 0 k) = N
    exact (Fintype.sum_equiv (Equiv.swap i 0) _ _ (fun _ ↦ rfl)).trans hd
  · intro c _
    have hwt : zrpConfigWeight u (e c) = zrpConfigWeight u c := by
      simp only [zrpConfigWeight_def, e]
      exact Fintype.prod_equiv (Equiv.swap i 0) _ _ (fun _ ↦ rfl)
    have hg : g (e c 0) = g (c i) := by simp [e]
    rw [hg, hwt]

/-- **Appendix A exact expectation identity (`main.tex` lines 2012–2013)**: for `1 ≤ L`, `1 ≤ N`,
`u 0 = 0`, and `∀ m ≥ 1, u m ≠ 0`,
`(∑_{∑ c = N} u(c i) ∏ j, v(c j)) / Z_L(N) = Z_L(N - 1) / Z_L(N)`. -/
theorem zrpExpectation_u_eq_partition_ratio {u : ℕ → ℝ} (hu0 : u 0 = 0)
    (hu : ∀ m : ℕ, 1 ≤ m → u m ≠ 0) {L : ℕ} (hL : 1 ≤ L) {N : ℕ} (hN : 1 ≤ N) (i : Fin L) :
    (∑ c ∈ Finset.finAntidiagonal L N, u (c i) * zrpConfigWeight u c) / zrpPartition u L N =
      zrpPartition u L (N - 1) / zrpPartition u L N := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hL
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [@sum_finAntidiagonal_site_eq_zero u u (K + 1) ⟨Nat.succ_ne_zero K⟩ (M + 1) i,
    sum_finAntidiagonal_zero_mul, Finset.sum_range_succ', hu0, zero_mul, zero_mul, add_zero,
    Nat.add_sub_cancel]
  have hcongr : ∑ m ∈ Finset.range (M + 1),
        (u (m + 1) * zrpWeight u (m + 1)) * zrpPartition u K (M + 1 - (m + 1)) =
      ∑ m ∈ Finset.range (M + 1), zrpWeight u m * zrpPartition u K (M - m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_zrpWeight_succ (hu (m + 1) (by omega)), Nat.succ_sub_succ]
  rw [hcongr, ← zrpPartition_succ u K M]

/-- Invariant-measure form of `zrpExpectation_u_eq_partition_ratio` on `ZrpConfig L N`. -/
theorem zrpInvProb_u_eq_partition_ratio {u : ℕ → ℝ} (hu0 : u 0 = 0)
    (hu : ∀ m : ℕ, 1 ≤ m → u m ≠ 0) {L : ℕ} (hL : 1 ≤ L) {N : ℕ} (hN : 1 ≤ N) (i : Fin L) :
    ∑ c : ZrpConfig L N, u (c.1 i) * zrpInvProb u L N c =
      zrpPartition u L (N - 1) / zrpPartition u L N := by
  have hsum : ∑ c : ZrpConfig L N, u (c.1 i) * zrpInvProb u L N c =
      (∑ c ∈ Finset.finAntidiagonal L N, u (c i) * zrpConfigWeight u c) /
        zrpPartition u L N := by
    simp only [zrpInvProb_def, ← mul_div_assoc, ← Finset.sum_div]
    rw [← Finset.sum_coe_sort (Finset.finAntidiagonal L N)]
  rw [hsum, zrpExpectation_u_eq_partition_ratio hu0 hu hL hN i]

/-- **Zero-range hydrodynamic diffusivity**: if `⟨u(n)⟩_eq = exp(f'(ρ))`, then
`D(ρ) = d/dρ exp(f'(ρ)) = f''(ρ) * exp(f'(ρ))`. -/
theorem zrp_diffusivity_eq {f : ℝ → ℝ} {ρ f' f'' : ℝ}
    (hf' : HasDerivAt f f' ρ) (hf'' : HasDerivAt (deriv f) f'' ρ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (deriv f r)) (f'' * Real.exp f') ρ ∧
      deriv (fun r : ℝ ↦ Real.exp (deriv f r)) ρ = deriv (deriv f) ρ * Real.exp (deriv f ρ) := by
  have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (deriv f r)) (Real.exp (deriv f ρ) * f'') ρ :=
    hf''.exp
  have hf'_eq : deriv f ρ = f' := hf'.deriv
  refine ⟨by rw [← hf'_eq]; exact hd.congr_deriv (mul_comm _ _), ?_⟩
  rw [hd.deriv, ← hf''.deriv]; ring

/-- **Zero-range mobility and Einstein relation**: when `σ(ρ) = 2 exp(f'(ρ))`
and `D(ρ) = f''(ρ) exp(f'(ρ))`, we have `2 D(ρ) = σ(ρ) f''(ρ)` and `σ'(ρ) / 2 = D(ρ)`. -/
theorem zrp_mobility_einstein {f : ℝ → ℝ} {ρ f'' : ℝ} (hf'' : HasDerivAt (deriv f) f'' ρ) :
    let D := deriv (fun r : ℝ ↦ Real.exp (deriv f r)) ρ
    let σ := fun r : ℝ ↦ 2 * Real.exp (deriv f r)
    2 * D = σ ρ * f'' ∧ deriv σ ρ / 2 = D := by
  dsimp only
  have hD : deriv (fun r : ℝ ↦ Real.exp (deriv f r)) ρ = Real.exp (deriv f ρ) * f'' :=
    hf''.exp.deriv
  have hσ : HasDerivAt (fun r : ℝ ↦ 2 * Real.exp (deriv f r))
      (2 * (Real.exp (deriv f ρ) * f'')) ρ := hf''.exp.const_mul 2
  refine ⟨by rw [hD]; ring, by rw [hσ.deriv, hD]; ring⟩

/-- True grand-canonical saddle-point normalization (`main.tex` line 2006 with `v(m)` included):
`exp(f(ρ) - ρ f'(ρ)) * ∑' m, v(m) * exp(m f'(ρ))`. -/
noncomputable def zrpGrandNormTrue (u : ℕ → ℝ) (f : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Real.exp (f ρ - ρ * deriv f ρ) *
    ∑' m : ℕ, zrpWeight u m * Real.exp ((m : ℝ) * deriv f ρ)

/-- Definitional expansion of `zrpGrandNormTrue`. -/
theorem zrpGrandNormTrue_def (u : ℕ → ℝ) (f : ℝ → ℝ) (ρ : ℝ) :
    zrpGrandNormTrue u f ρ =
      Real.exp (f ρ - ρ * deriv f ρ) *
        ∑' m : ℕ, zrpWeight u m * Real.exp ((m : ℝ) * deriv f ρ) := rfl

/-- Printed grand-canonical saddle-point normalization (`main.tex` line 2006, omitting `v(m)`):
`exp(f(ρ) - ρ f'(ρ)) * ∑' m, exp(m f'(ρ))`. -/
noncomputable def zrpGrandNormPrinted (f : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Real.exp (f ρ - ρ * deriv f ρ) * ∑' m : ℕ, Real.exp ((m : ℝ) * deriv f ρ)

/-- Definitional expansion of `zrpGrandNormPrinted`. -/
theorem zrpGrandNormPrinted_def (f : ℝ → ℝ) (ρ : ℝ) :
    zrpGrandNormPrinted f ρ =
      Real.exp (f ρ - ρ * deriv f ρ) * ∑' m : ℕ, Real.exp ((m : ℝ) * deriv f ρ) := rfl

end ZeroRangeProcess

/-! ### Section 8.2: Non-Interacting Particles (Random Walk) and Erratum 6 -/

section NonInteractingParticles

/-- For non-interacting particles `u(n) = n`, `zrpWeight (fun n ↦ n) m = 1 / m!`. -/
theorem zrpWeight_natCast (m : ℕ) :
    zrpWeight (fun n : ℕ ↦ (n : ℝ)) m = 1 / (m ! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [zrpWeight_succ, ih, Nat.factorial_succ, Nat.cast_mul, div_div, mul_comm (m ! : ℝ)]

/-- **Multinomial closed form of the non-interacting ZRP partition function**:
`zrpPartition (fun n ↦ n) L N = L ^ N / N!`. -/
theorem zrpPartition_natCast (L N : ℕ) :
    zrpPartition (fun n : ℕ ↦ (n : ℝ)) L N = (L : ℝ) ^ N / (N ! : ℝ) := by
  have hpi : Finset.piAntidiag (Finset.univ : Finset (Fin L)) N = Finset.finAntidiagonal L N := by
    ext c; simp [Finset.mem_piAntidiag, Finset.mem_finAntidiagonal]
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin L))
    (fun _ : Fin L ↦ (1 : ℝ)) N
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, one_pow,
    Finset.prod_const_one, hpi] at hpow
  have hfac : (N ! : ℝ) * zrpPartition (fun n : ℕ ↦ (n : ℝ)) L N = (L : ℝ) ^ N := by
    rw [zrpPartition_def, Finset.mul_sum, hpow]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hsum_c : ∑ i : Fin L, c i = N := Finset.mem_finAntidiagonal.mp hc
    have hspec : ((∏ i : Fin L, (c i)! : ℕ) : ℝ) *
        (Nat.multinomial Finset.univ c : ℝ) = (N ! : ℝ) := by
      exact_mod_cast (Nat.multinomial_spec Finset.univ c).trans (by rw [hsum_c])
    have hprod_ne : (∏ i : Fin L, ((c i)! : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Nat.cast_pos.mpr (Nat.factorial_pos (c i))).ne'
    have hwt : zrpConfigWeight (fun n : ℕ ↦ (n : ℝ)) c =
        (∏ i : Fin L, ((c i)! : ℝ))⁻¹ := by
      rw [zrpConfigWeight_def]
      simp_rw [zrpWeight_natCast, one_div, Finset.prod_inv_distrib]
    rw [hwt, ← hspec, Nat.cast_prod]
    field_simp [hprod_ne]
  rw [eq_div_iff (Nat.cast_pos.mpr (Nat.factorial_pos N)).ne', mul_comm, hfac]

/-- Under `u(n) = n`, the stationary mean site occupation `⟨n_i⟩` in `ZrpConfig L N` equals
`N / L` (`1 ≤ L`, `1 ≤ N`). -/
theorem zrpInvProb_u_natCast_eq {L : ℕ} (hL : 1 ≤ L) {N : ℕ} (hN : 1 ≤ N) (i : Fin L) :
    ∑ c : ZrpConfig L N, (c.1 i : ℝ) * zrpInvProb (fun n : ℕ ↦ (n : ℝ)) L N c =
      (N : ℝ) / (L : ℝ) := by
  have hu0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  have hu : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≠ 0 := fun m hm ↦ Nat.cast_ne_zero.mpr (by omega)
  rw [zrpInvProb_u_eq_partition_ratio hu0 hu hL hN i, zrpPartition_natCast, zrpPartition_natCast]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Nat.succ_eq_add_one M]
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMfac : (M ! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos M)).ne'
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ']
  field_simp [hLne, hMfac]

/-- Free energy per site for non-interacting particles (`main.tex` line 1185):
`f(ρ) = ρ * log ρ - ρ`. -/
noncomputable def rwFreeEnergy (ρ : ℝ) : ℝ := ρ * Real.log ρ - ρ

/-- Definitional expansion of `rwFreeEnergy`. -/
theorem rwFreeEnergy_def (ρ : ℝ) : rwFreeEnergy ρ = ρ * Real.log ρ - ρ := rfl

/-- Pointwise evaluation of `rwFreeEnergy`. -/
@[simp, grind =]
theorem rwFreeEnergy_apply (ρ : ℝ) : rwFreeEnergy ρ = ρ * Real.log ρ - ρ := rfl

/-- Random-walk diffusivity `D(ρ) = 1`. -/
noncomputable def rwDiffusivity (_ρ : ℝ) : ℝ := 1

/-- Definitional expansion of `rwDiffusivity`. -/
theorem rwDiffusivity_def (ρ : ℝ) : rwDiffusivity ρ = 1 := rfl

/-- Pointwise evaluation of `rwDiffusivity`. -/
@[simp, grind =]
theorem rwDiffusivity_apply (ρ : ℝ) : rwDiffusivity ρ = 1 := rfl

/-- Random-walk mobility `σ(ρ) = 2 * ρ`. -/
noncomputable def rwMobility (ρ : ℝ) : ℝ := 2 * ρ

/-- Definitional expansion of `rwMobility`. -/
theorem rwMobility_def (ρ : ℝ) : rwMobility ρ = 2 * ρ := rfl

/-- Pointwise evaluation of `rwMobility`. -/
@[simp, grind =]
theorem rwMobility_apply (ρ : ℝ) : rwMobility ρ = 2 * ρ := rfl

/-- First derivative of `rwFreeEnergy` for `ρ ≠ 0`: `f'(ρ) = log ρ`. -/
theorem hasDerivAt_rwFreeEnergy {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt rwFreeEnergy (Real.log ρ) ρ := by
  have hd : HasDerivAt (fun x : ℝ ↦ x * Real.log x - x) (1 * Real.log ρ + ρ * ρ⁻¹ - 1) ρ :=
    ((hasDerivAt_id ρ).mul (Real.hasDerivAt_log hρ)).sub (hasDerivAt_id ρ)
  refine hd.congr_deriv ?_
  field_simp [hρ]; ring

/-- `deriv` form of `hasDerivAt_rwFreeEnergy`: `f'(ρ) = log ρ`. -/
theorem deriv_rwFreeEnergy {ρ : ℝ} (hρ : ρ ≠ 0) : deriv rwFreeEnergy ρ = Real.log ρ :=
  (hasDerivAt_rwFreeEnergy hρ).deriv

/-- Activity `exp(f'(ρ)) = ρ` for non-interacting particles (`0 < ρ`). -/
theorem exp_deriv_rwFreeEnergy {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (deriv rwFreeEnergy ρ) = ρ := by
  rw [deriv_rwFreeEnergy hρ.ne', Real.exp_log hρ]

/-- Second derivative of `rwFreeEnergy` for `ρ ≠ 0`: `f''(ρ) = 1 / ρ`. -/
theorem hasDerivAt_deriv_rwFreeEnergy {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (deriv rwFreeEnergy) (1 / ρ) ρ := by
  have heq : deriv rwFreeEnergy =ᶠ[𝓝 ρ] Real.log := by
    filter_upwards [isOpen_ne.mem_nhds hρ] with x hx; exact deriv_rwFreeEnergy hx
  exact ((Real.hasDerivAt_log hρ).congr_of_eventuallyEq heq).congr_deriv (one_div ρ).symm

/-- `deriv` form of `hasDerivAt_deriv_rwFreeEnergy`: `f''(ρ) = 1 / ρ`. -/
theorem deriv_deriv_rwFreeEnergy {ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (deriv rwFreeEnergy) ρ = 1 / ρ :=
  (hasDerivAt_deriv_rwFreeEnergy hρ).deriv

/-- **Non-interacting particle transport coefficients**:
`D(ρ) = f''(ρ) * exp(f'(ρ)) = 1` and `σ(ρ) = 2 * exp(f'(ρ)) = 2 * ρ` satisfy the Einstein
relation `2 * D(ρ) = σ(ρ) * f''(ρ)` for all `ρ > 0`. -/
theorem rw_einstein_relation {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (fun r : ℝ ↦ Real.exp (deriv rwFreeEnergy r)) ρ = rwDiffusivity ρ ∧
      2 * Real.exp (deriv rwFreeEnergy ρ) = rwMobility ρ ∧
      2 * rwDiffusivity ρ = rwMobility ρ * deriv (deriv rwFreeEnergy) ρ := by
  have hdiff := (zrp_diffusivity_eq (hasDerivAt_rwFreeEnergy hρ.ne')
    (hasDerivAt_deriv_rwFreeEnergy hρ.ne')).2
  rw [deriv_deriv_rwFreeEnergy hρ.ne', exp_deriv_rwFreeEnergy hρ] at hdiff ⊢
  rw [rwDiffusivity_apply, rwMobility_apply]
  refine ⟨?_, rfl, ?_⟩
  · rw [hdiff]; field_simp [hρ.ne']
  · field_simp [hρ.ne']

/-- **Erratum 6 (true identity verified)**: with `zrpWeight u m = 1 / m!` included,
`zrpGrandNormTrue (fun n ↦ n) rwFreeEnergy ρ = 1` for every `ρ > 0`. -/
theorem zrpGrandNormTrue_natCast_rwFreeEnergy {ρ : ℝ} (hρ : 0 < ρ) :
    zrpGrandNormTrue (fun n : ℕ ↦ (n : ℝ)) rwFreeEnergy ρ = 1 := by
  rw [zrpGrandNormTrue_def, deriv_rwFreeEnergy hρ.ne', rwFreeEnergy_apply]
  have hpre : ρ * Real.log ρ - ρ - ρ * Real.log ρ = -ρ := by ring
  have hterm : ∀ m : ℕ,
      zrpWeight (fun n : ℕ ↦ (n : ℝ)) m * Real.exp ((m : ℝ) * Real.log ρ) =
        ρ ^ m / (m ! : ℝ) := fun m ↦ by
    rw [zrpWeight_natCast, Real.exp_nat_mul, Real.exp_log hρ]; ring
  simp_rw [hterm]
  rw [hpre, ← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ρ,
    ← congrFun Real.exp_eq_exp_ℝ ρ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- **Erratum 6 (`main.tex:2006`, convergent counterexample)**: at `ρ = 1 / 2`, the printed
equation without `v(m)` evaluates to `2 / √e > 1`, refuting `zrpGrandNormPrinted = 1`. -/
theorem zrpGrandNormPrinted_rwFreeEnergy_half_ne_one :
    zrpGrandNormPrinted rwFreeEnergy (1 / 2) = 2 / Real.sqrt (Real.exp 1) ∧
      1 < 2 / Real.sqrt (Real.exp 1) ∧
      zrpGrandNormPrinted rwFreeEnergy (1 / 2) ≠ 1 := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (∑' m : ℕ, Real.exp ((m : ℝ) * deriv rwFreeEnergy (1 / 2))) = 2 := by
    have hpow : ∀ m : ℕ, Real.exp ((m : ℝ) * deriv rwFreeEnergy (1 / 2)) = (1 / 2 : ℝ) ^ m :=
      fun m ↦ by rw [deriv_rwFreeEnergy hhalf.ne', Real.exp_nat_mul, Real.exp_log hhalf]
    simp_rw [hpow, tsum_geometric_two]
  have hsqrt_e : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) :=
    (Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le).mpr
      (by rw [sq, ← Real.exp_add]; norm_num)
  have hexp : Real.exp (rwFreeEnergy (1 / 2) - (1 / 2 : ℝ) * deriv rwFreeEnergy (1 / 2)) =
      1 / Real.sqrt (Real.exp 1) := by
    rw [deriv_rwFreeEnergy hhalf.ne', rwFreeEnergy_apply,
      show (1 / 2 : ℝ) * Real.log (1 / 2) - 1 / 2 - 1 / 2 * Real.log (1 / 2) = -(1 / 2 : ℝ) by
        ring,
      hsqrt_e, Real.exp_neg, one_div]
    norm_num
  have hval : zrpGrandNormPrinted rwFreeEnergy (1 / 2) = 2 / Real.sqrt (Real.exp 1) := by
    rw [zrpGrandNormPrinted_def, hexp, hsum]; ring
  have hlt : Real.sqrt (Real.exp 1) < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (Real.exp_pos 1).le (Real.exp_one_lt_three.trans (by norm_num))
  have hgt : 1 < 2 / Real.sqrt (Real.exp 1) :=
    (one_lt_div (Real.sqrt_pos.mpr (Real.exp_pos 1))).mpr hlt
  exact ⟨hval, hgt, by rw [hval]; exact hgt.ne'⟩

/-- **Erratum 6 (`main.tex:2006`, divergence for `ρ ≥ 1`)**: for `1 ≤ ρ`, the series in
`zrpGrandNormPrinted rwFreeEnergy ρ` is not summable and `zrpGrandNormPrinted` equals `0 ≠ 1`. -/
theorem not_summable_zrpGrandNormPrinted_rwFreeEnergy {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ¬ Summable (fun m : ℕ ↦ Real.exp ((m : ℝ) * deriv rwFreeEnergy ρ)) ∧
      zrpGrandNormPrinted rwFreeEnergy ρ = 0 ∧
      zrpGrandNormPrinted rwFreeEnergy ρ ≠ 1 := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hpow : (fun m : ℕ ↦ Real.exp ((m : ℝ) * deriv rwFreeEnergy ρ)) = fun m : ℕ ↦ ρ ^ m := by
    ext m; rw [deriv_rwFreeEnergy hρ0.ne', Real.exp_nat_mul, Real.exp_log hρ0]
  have hns : ¬ Summable (fun m : ℕ ↦ Real.exp ((m : ℝ) * deriv rwFreeEnergy ρ)) := by
    rw [hpow, summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg hρ0.le]
    exact not_lt.mpr hρ
  have hz : zrpGrandNormPrinted rwFreeEnergy ρ = 0 := by
    rw [zrpGrandNormPrinted_def, tsum_eq_zero_of_not_summable hns, mul_zero]
  exact ⟨hns, hz, by rw [hz]; exact zero_ne_one⟩

end NonInteractingParticles

end Papers.arxiv_2505_15618
