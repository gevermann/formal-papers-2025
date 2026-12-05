module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216 (v2), https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.AnalyticEstimatesAux
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import PaperLib.Algebra.ContinuedFractions.Approximation
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Fib.Basic

/-!
# One-Dimensional Bruno Condition, Jump Sequence, and Continued Fractions

This module formalizes §2.4 (`\subsection{Remark on the one-dimensional case}`) of
Fauvet–Menous–Sauzin (`arXiv:2507.13216v2`):

- 1D small-divisor formulas (`distInt_ofReal_*`, `omegaDiff_one_eq_inf_distInt`,
  `isNonResonantDiff_one_of_irrational`, `tendsto_omegaDiff_one_zero`).
- The strictly increasing Bruno jump sequence `(k_j)_{j ≥ 0}` (`brunoJumpSeq`, `IsBrunoJumpSeq`,
  `brunoJumpSeq_isBrunoJumpSeq`, `isBrunoJumpSeq_unique`), partial-sum and infinite-series
  rewriting (`brunoSeriesDiff_partialSum_eq_jumpSeq`, `isBrunoDiff_iff_summable_jumpSeq`,
  `brunoSeriesDiff_eq_tsum_jumpSeq`), and the counterexample to the `j ≥ 1` indexing typo at
  `\label{eqaltcBq}` (`eqaltcBq_j_ge_one_counterexample`).
- Counterexample and `cfShift`-repaired identification of `(k_j)` with continued-fraction
  convergent denominators `(q_{j + cfShift λ})` (`lem_onedim_convergents_counterexample`,
  `cfShift`, `lem_onedim_convergents_of_fract_lt_half`, `lem_onedim_convergents`).
- Comparison with the 1D Bruno function `\label{eqdefBrfcn}` (`brunoFunctionTerm`,
  `brunoFunction`, `onedimBrunoDiffBound`, `cor_onedim_brunoFunction_summable_iff`,
  `cor_onedim_brunoFunction_partialSum_diff_le`, `cor_onedim_brunoFunction_diff_le`).

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2026_08_04.tex:1803-1940`.

## Formalization notes

- At `\label{eqaltcBq}` (`L1831`), the source writes `∑_{j=1}^∞` instead of `∑_{j=0}^∞`,
  missing the positive `j = 0` term (`eqaltcBq_j_ge_one_counterexample`).
- At the 1D lemma (`L1835–1854`) and corollary proof (`L1897–1898`), the identification
  `k_j = q_j` and `d(q_j λ, ℤ) = |q_j λ - p_j|` holds as stated when `{λ} < 1 / 2`, whereas for
  `{λ} > 1 / 2` one has `q_0 = q_1 = 1` and `d(q_0 λ, ℤ) = 1 - {λ} < |q_0 λ - p_0|`; shifting by
  `cfShift λ` (`0` if `{λ} < 1 / 2`, `1` otherwise) repairs all identities
  (`lem_onedim_convergents_counterexample`, `lem_onedim_convergents`).
-/

namespace Papers.arxiv_2507_13216

public section

/-! ### 1D small-divisor helpers -/

/-- For a real number `x`, `distInt (x : ℂ)` is `|x - round x|`. -/
theorem distInt_ofReal_eq_abs_sub_round (x : ℝ) :
    distInt (x : ℂ) = |x - (round x : ℝ)| := by
  rw [distInt_eq_norm_sub_round (x : ℂ), Complex.ofReal_re]
  rw [show (x : ℂ) - (round x : ℂ) = ((x - (round x : ℝ) : ℝ) : ℂ) by push_cast; rfl]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- For any integer `m`, `distInt (x : ℂ) ≤ |x - m|`. -/
theorem distInt_ofReal_le_abs_sub_int (x : ℝ) (m : ℤ) :
    distInt (x : ℂ) ≤ |x - (m : ℝ)| := by
  rw [distInt_def]
  have h := Metric.infDist_le_dist_of_mem (x := (x : ℂ)) (Set.mem_range_self (f := Int.cast) m)
  rw [dist_eq_norm, show (x : ℂ) - (m : ℂ) = ((x - (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- `distInt (x : ℂ) ≤ 1 / 2` for every real `x`. -/
theorem distInt_ofReal_le_half (x : ℝ) : distInt (x : ℂ) ≤ 1 / 2 := by
  rw [distInt_ofReal_eq_abs_sub_round]
  exact abs_sub_round x

private theorem distInt_ofReal_eq_abs_sub_of_le_half {x : ℝ} {m : ℤ}
    (h : |x - (m : ℝ)| ≤ 1 / 2) : distInt (x : ℂ) = |x - (m : ℝ)| := by
  have hz : distInt ((x - (m : ℝ) : ℝ) : ℂ) = ‖((x - (m : ℝ) : ℝ) : ℂ)‖ :=
    distInt_eq_norm_of_abs_re_le_half (by simpa [Complex.ofReal_re] using h)
  have hshift : distInt (x : ℂ) = distInt ((x - (m : ℝ) : ℝ) : ℂ) := by
    have heq : (x : ℂ) = ((x - (m : ℝ) : ℝ) : ℂ) + (m : ℂ) := by push_cast; ring
    rw [heq, distInt_add_intCast]
  rw [hshift, hz, Complex.norm_real, Real.norm_eq_abs]

/-- When `|x - m| < 1 / 2` for an integer `m`, `distInt (x : ℂ) = |x - m|`. -/
theorem distInt_ofReal_eq_abs_sub_of_lt_half {x : ℝ} {m : ℤ} (h : |x - (m : ℝ)| < 1 / 2) :
    distInt (x : ℂ) = |x - (m : ℝ)| :=
  distInt_ofReal_eq_abs_sub_of_le_half h.le

private lemma ofReal_nat_mul (r : ℕ) (x : ℝ) :
    ((r : ℝ) * x : ℂ) = (((r : ℝ) * x : ℝ) : ℂ) := by
  push_cast; rfl

/-- In dimension `ν = 1`, for `q = fun _ ↦ exp(2πi λ)` and `1 ≤ k`,
`omegaDiff q k = min_{1 ≤ r ≤ k} distInt (r * λ)`. -/
theorem omegaDiff_one_eq_inf_distInt (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    omegaDiff (fun _ : Fin 1 ↦ Complex.exp (2 * Real.pi * Complex.I * lam)) k =
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) fun r : ℕ ↦
        distInt ((r : ℝ) * lam : ℂ) := by
  let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
  let lamC : Fin 1 → ℂ := fun _ ↦ (lam : ℂ)
  have hlamq : omegaDiff q k = omegaDiffViaLam lamC k :=
    (omegaDiffViaLam_eq_omegaDiff (q := q) (lam := lamC) (fun _ ↦ rfl) k).symm
  rw [hlamq, omegaDiffViaLam_def]
  have hp0 : ((0 : Fin 1), Finsupp.single (0 : Fin 1) 2) ∈ smallDivisorFinset 1 k := by
    rw [mem_smallDivisorFinset_iff]
    simp only [Finsupp.degree_single]
    exact ⟨le_rfl, by omega⟩
  have hne : (smallDivisorFinset 1 k).Nonempty := ⟨_, hp0⟩
  rw [dite_eq_left hne]
  let f : Fin 1 × (Fin 1 →₀ ℕ) → ℝ := fun p ↦
    distInt ((∑ r : Fin 1, (p.2 r : ℂ) * lamC r) - lamC p.1)
  let g : ℕ → ℝ := fun r ↦ distInt ((r : ℝ) * lam : ℂ)
  have hf_eq : ∀ p : Fin 1 × (Fin 1 →₀ ℕ), p ∈ smallDivisorFinset 1 k →
      f p = g (p.2 0 - 1) ∧ p.2 0 - 1 ∈ Finset.Icc 1 k := by
    intro p hp
    rw [mem_smallDivisorFinset_iff] at hp
    have hdeg : p.2.degree = p.2 0 := by
      rw [Finsupp.degree_eq_sum]
      exact Fin.sum_univ_one _
    have h2 : 2 ≤ p.2 0 := hdeg ▸ hp.1
    have hk1 : p.2 0 ≤ k + 1 := hdeg ▸ hp.2
    have hp1 : p.1 = 0 := Fin.eq_zero p.1
    have harg : (∑ r : Fin 1, (p.2 r : ℂ) * lamC r) - lamC p.1 =
        ((p.2 0 - 1 : ℕ) : ℝ) * lam := by
      rw [Fin.sum_univ_one, hp1]
      dsimp only [lamC]
      have h1 : 1 ≤ p.2 0 := by omega
      push_cast [h1]
      ring
    refine ⟨?_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    dsimp only [f, g]
    rw [harg]
  have hg_mem : ∀ r ∈ Finset.Icc 1 k, ∃ p ∈ smallDivisorFinset 1 k, f p = g r := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hmem : ((0 : Fin 1), Finsupp.single (0 : Fin 1) (r + 1)) ∈ smallDivisorFinset 1 k := by
      rw [mem_smallDivisorFinset_iff]
      simp only [Finsupp.degree_single]
      exact ⟨by omega, by omega⟩
    refine ⟨((0 : Fin 1), Finsupp.single (0 : Fin 1) (r + 1)), hmem, ?_⟩
    have hsub := (hf_eq _ hmem).1
    simp only [Finsupp.single_eq_same, Nat.add_sub_cancel] at hsub
    exact hsub
  have hinf : (smallDivisorFinset 1 k).inf' hne f =
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) g := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun r hr ↦ ?_
      rcases hg_mem r hr with ⟨p, hp, hp_eq⟩
      rw [← hp_eq]
      exact Finset.inf'_le f hp
    · refine Finset.le_inf' _ _ fun p hp ↦ ?_
      rcases hf_eq p hp with ⟨heq, hmem⟩
      rw [heq]
      exact Finset.inf'_le g hmem
  rw [hinf]
  refine min_eq_right ?_
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  refine (Finset.inf'_le g h1mem).trans ?_
  dsimp only [g]
  rw [ofReal_nat_mul]
  exact (distInt_ofReal_le_half _).trans (by norm_num)

/-- An irrational `λ : ℝ` yields a non-resonant 1D multiplier `q = (exp(2πi λ))`. -/
theorem isNonResonantDiff_one_of_irrational {lam : ℝ} (hlam : Irrational lam) :
    IsNonResonantDiff (fun _ : Fin 1 ↦ Complex.exp (2 * Real.pi * Complex.I * lam)) := by
  let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
  let lamC : Fin 1 → ℂ := fun _ ↦ (lam : ℂ)
  rw [isNonResonantDiff_iff_cPowZ]
  refine ⟨fun _ ↦ Complex.exp_ne_zero _, fun n ↦ ?_⟩
  rw [cPowZ_ne_one_iff_distInt_ne_zero (q := q) (lam := lamC) (fun _ ↦ rfl) n]
  rw [ne_eq, distInt_eq_zero_iff]
  rintro ⟨m, hm⟩
  have h1 : 1 ≤ vecSum (n : Fin 1 → ℤ) := n.one_le_vecSum
  have hn0 : (n 0 : ℤ) = vecSum (n : Fin 1 → ℤ) := by rw [vecSum_def, Fin.sum_univ_one]
  have hdot : cDotZ lamC n = ((((n 0 : ℤ) : ℝ) * lam : ℝ) : ℂ) := by
    rw [cDotZ_def, Fin.sum_univ_one]
    dsimp only [lamC]
    push_cast
    ring
  rw [hdot] at hm
  have hre := congrArg Complex.re hm
  simp only [Complex.intCast_re, Complex.ofReal_re] at hre
  have hn0_ne : (n 0 : ℤ) ≠ 0 := by omega
  have hrat : lam = ((m / n 0 : ℚ) : ℝ) := by
    push_cast
    have hn0_r : ((n 0 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0_ne
    field_simp [hn0_r]
    linarith [hre]
  exact hlam.ne_rat (m / n 0) hrat

/-- For every `λ : ℝ`, `omegaDiff (fun _ ↦ exp(2πi λ)) k → 0` as `k → ∞`. -/
theorem tendsto_omegaDiff_one_zero (lam : ℝ) :
    Filter.Tendsto
      (omegaDiff (fun _ : Fin 1 ↦ Complex.exp (2 * Real.pi * Complex.I * lam)))
      Filter.atTop (nhds 0) := by
  let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
  have h_le : ∀ k : ℕ, 1 ≤ k → omegaDiff q k ≤ 1 / ((k : ℝ) + 1) := by
    intro k hk
    obtain ⟨r, hr_pos, hr_le, hdir⟩ := Real.exists_nat_abs_mul_sub_round_le lam hk
    rw [omegaDiff_one_eq_inf_distInt lam hk]
    refine (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩)).trans ?_
    rw [ofReal_nat_mul, distInt_ofReal_eq_abs_sub_round]
    exact hdir
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ?_ ?_
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    rw [omegaDiff_def, omegaDiffViaLam_def]
    split_ifs
    · exact le_min zero_le_one (Finset.le_inf' _ _ fun _ _ ↦ distInt_nonneg _)
    · exact zero_le_one
  · exact Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ h_le k hk⟩

/-! ### Bruno jump sequence `(k_j)_{j ≥ 0}` and `eqaltcBq` (`L1808-1833`) -/

/-- The Bruno jump sequence `(k_j)_{j ≥ 0}` starting at `k_0 = 1`, where `k_{j+1}` is the first
index `m > k_j` with `Ω(m) < Ω(k_j)` (defaulting to `k_j + 1` if no strict drop exists). -/
noncomputable def brunoJumpSeq {ν : ℕ} (q : Fin ν → ℂ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    @dite ℕ (∃ m, brunoJumpSeq q j < m ∧ omegaDiff q m < omegaDiff q (brunoJumpSeq q j))
      (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ brunoJumpSeq q j + 1)

@[simp]
theorem brunoJumpSeq_zero {ν : ℕ} (q : Fin ν → ℂ) : brunoJumpSeq q 0 = 1 := by rfl

theorem brunoJumpSeq_succ {ν : ℕ} (q : Fin ν → ℂ) (j : ℕ) :
    brunoJumpSeq q (j + 1) =
      @dite ℕ (∃ m, brunoJumpSeq q j < m ∧ omegaDiff q m < omegaDiff q (brunoJumpSeq q j))
        (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ brunoJumpSeq q j + 1) := by
  rfl

/-- Characterization predicate for the Bruno jump sequence `(k_j)_{j ≥ 0}` of `q`. -/
def IsBrunoJumpSeq {ν : ℕ} (q : Fin ν → ℂ) (k : ℕ → ℕ) : Prop :=
  k 0 = 1 ∧ StrictMono k ∧
    (∀ j r, k j ≤ r → r < k (j + 1) → omegaDiff q r = omegaDiff q (k j)) ∧
    ∀ j, omegaDiff q (k (j + 1)) < omegaDiff q (k j)

theorem isBrunoJumpSeq_def {ν : ℕ} (q : Fin ν → ℂ) (k : ℕ → ℕ) :
    IsBrunoJumpSeq q k =
      (k 0 = 1 ∧ StrictMono k ∧
        (∀ j r, k j ≤ r → r < k (j + 1) → omegaDiff q r = omegaDiff q (k j)) ∧
        ∀ j, omegaDiff q (k (j + 1)) < omegaDiff q (k j)) := by rfl

@[simp, grind =]
theorem isBrunoJumpSeq_iff {ν : ℕ} {q : Fin ν → ℂ} {k : ℕ → ℕ} :
    IsBrunoJumpSeq q k ↔
      k 0 = 1 ∧ StrictMono k ∧
        (∀ j r, k j ≤ r → r < k (j + 1) → omegaDiff q r = omegaDiff q (k j)) ∧
        ∀ j, omegaDiff q (k (j + 1)) < omegaDiff q (k j) := Iff.rfl

/-- If `q` is non-resonant and `Ω(k) → 0`, then `brunoJumpSeq q` satisfies `IsBrunoJumpSeq q`. -/
theorem brunoJumpSeq_isBrunoJumpSeq {ν : ℕ} {q : Fin ν → ℂ}
    (hq : IsNonResonantDiff q) (htend : Filter.Tendsto (omegaDiff q) Filter.atTop (nhds 0)) :
    IsBrunoJumpSeq q (brunoJumpSeq q) := by
  have hex : ∀ n : ℕ, ∃ m, n < m ∧ omegaDiff q m < omegaDiff q n := by
    intro n
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually_lt_const (omegaDiff_pos hq n))
    exact ⟨max (n + 1) M, by omega, hM _ (le_max_right _ _)⟩
  have hstep_lt : ∀ j : ℕ, brunoJumpSeq q j < brunoJumpSeq q (j + 1) := fun j ↦ by
    rw [brunoJumpSeq_succ, dite_eq_left (hex (brunoJumpSeq q j))]
    exact (Nat.find_spec (hex (brunoJumpSeq q j))).1
  have hstep_drop : ∀ j : ℕ, omegaDiff q (brunoJumpSeq q (j + 1)) <
      omegaDiff q (brunoJumpSeq q j) := fun j ↦ by
    rw [brunoJumpSeq_succ, dite_eq_left (hex (brunoJumpSeq q j))]
    exact (Nat.find_spec (hex (brunoJumpSeq q j))).2
  refine ⟨brunoJumpSeq_zero q, strictMono_nat_of_lt_succ hstep_lt, fun j r hkr hrk ↦ ?_,
    hstep_drop⟩
  refine le_antisymm (omegaDiff_antitone q hkr) ?_
  by_contra hlt
  push Not at hlt
  have hgt : brunoJumpSeq q j < r := lt_of_le_of_ne hkr (fun h ↦ by subst h; exact lt_irrefl _ hlt)
  have hfind : brunoJumpSeq q (j + 1) ≤ r := by
    rw [brunoJumpSeq_succ, dite_eq_left (hex (brunoJumpSeq q j))]
    exact Nat.find_min' (hex (brunoJumpSeq q j)) ⟨hgt, hlt⟩
  omega

/-- Uniqueness of the Bruno jump sequence satisfying `IsBrunoJumpSeq q`. -/
theorem isBrunoJumpSeq_unique {ν : ℕ} {q : Fin ν → ℂ} {k₁ k₂ : ℕ → ℕ}
    (hk₁ : IsBrunoJumpSeq q k₁) (hk₂ : IsBrunoJumpSeq q k₂) : k₁ = k₂ := by
  funext j
  induction j with
  | zero => exact hk₁.1.trans hk₂.1.symm
  | succ j ih =>
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hle : k₂ j ≤ k₁ (j + 1) := ih ▸ (hk₁.2.1 j.lt_succ_self).le
      have heq := hk₂.2.2.1 j (k₁ (j + 1)) hle h12
      rw [← ih] at heq
      exact (hk₁.2.2.2 j).ne heq
    · have hle : k₁ j ≤ k₂ (j + 1) := ih.symm ▸ (hk₂.2.1 j.lt_succ_self).le
      have heq := hk₁.2.2.1 j (k₂ (j + 1)) hle h21
      rw [ih] at heq
      exact (hk₂.2.2.2 j).ne heq

/-- Partial-sum telescoping identity rewriting `∑_{m=1}^{k_N - 1}` as `∑_{j=0}^{N-1}` along
the Bruno jump sequence `brunoJumpSeq q`. -/
theorem brunoSeriesDiff_partialSum_eq_jumpSeq {ν : ℕ} {q : Fin ν → ℂ}
    (hk : IsBrunoJumpSeq q (brunoJumpSeq q)) (N : ℕ) :
    ∑ m ∈ Finset.range (brunoJumpSeq q N - 1),
        (1 / (m + 1 : ℝ) - 1 / (m + 2 : ℝ)) * Real.log (1 / omegaDiff q (m + 1)) =
      ∑ j ∈ Finset.range N,
        (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
          Real.log (1 / omegaDiff q (brunoJumpSeq q j)) := by
  have hge1 : ∀ j : ℕ, 1 ≤ brunoJumpSeq q j := fun j ↦ by
    simpa [hk.1] using hk.2.1.monotone j.zero_le
  induction N with
  | zero => simp [hk.1]
  | succ N ih =>
    let a : ℕ := brunoJumpSeq q N
    let b : ℕ := brunoJumpSeq q (N + 1)
    have ha1 : 1 ≤ a := hge1 N
    have hab : a < b := hk.2.1 N.lt_succ_self
    have hsplit : b - 1 = (a - 1) + (b - a) := by omega
    rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    have hconst :
        ∑ t ∈ Finset.range (b - a),
            (1 / (((a - 1 + t : ℕ) : ℝ) + 1) - 1 / (((a - 1 + t : ℕ) : ℝ) + 2)) *
              Real.log (1 / omegaDiff q ((a - 1 + t) + 1)) =
          ∑ t ∈ Finset.range (b - a),
            (1 / ((a : ℝ) + (t : ℝ)) - 1 / ((a : ℝ) + ((t + 1 : ℕ) : ℝ))) *
              Real.log (1 / omegaDiff q a) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      have hω : omegaDiff q ((a - 1 + t) + 1) = omegaDiff q a := by
        rw [show (a - 1 + t) + 1 = a + t by omega]
        exact hk.2.2.1 N (a + t) (by omega) (by omega)
      have hcast1 : ((a - 1 + t : ℕ) : ℝ) + 1 = (a : ℝ) + (t : ℝ) := by
        exact_mod_cast (show a - 1 + t + 1 = a + t by omega)
      have hcast2 : ((a - 1 + t : ℕ) : ℝ) + 2 = (a : ℝ) + ((t + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show a - 1 + t + 2 = a + (t + 1) by omega)
      rw [hω, hcast1, hcast2]
    rw [hconst, ← Finset.sum_mul, Finset.sum_range_sub' (fun t : ℕ ↦ 1 / ((a : ℝ) + (t : ℝ)))]
    have hadd : (a : ℝ) + ((b - a : ℕ) : ℝ) = (b : ℝ) := by
      exact_mod_cast (show a + (b - a) = b by omega)
    rw [Nat.cast_zero, add_zero, hadd]

private lemma brunoJumpSeq_term_nonneg {ν : ℕ} {q : Fin ν → ℂ} (hq : IsNonResonantDiff q)
    (hk : IsBrunoJumpSeq q (brunoJumpSeq q)) (j : ℕ) :
    0 ≤ (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
      Real.log (1 / omegaDiff q (brunoJumpSeq q j)) := by
  have h1 : 1 ≤ brunoJumpSeq q j := by simpa [hk.1] using hk.2.1.monotone j.zero_le
  have hlt : brunoJumpSeq q j < brunoJumpSeq q (j + 1) := hk.2.1 j.lt_succ_self
  have hdiff : 0 ≤ 1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < brunoJumpSeq q j))
      (by exact_mod_cast hlt.le))
  exact mul_nonneg hdiff (Real.log_nonneg ((one_le_div (omegaDiff_pos hq _)).mpr
    (omegaDiff_le_one q _)))

private lemma brunoSeriesDiff_term_nonneg {ν : ℕ} {q : Fin ν → ℂ} (hq : IsNonResonantDiff q)
    (m : ℕ) :
    0 ≤ (1 / (m + 1 : ℝ) - 1 / (m + 2 : ℝ)) * Real.log (1 / omegaDiff q (m + 1)) :=
  mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))
    (Real.log_nonneg ((one_le_div (omegaDiff_pos hq _)).mpr (omegaDiff_le_one q _)))

private lemma strictMono_nat_add_le {k : ℕ → ℕ} (hk0 : k 0 = 1) (hk : StrictMono k) (n : ℕ) :
    n + 1 ≤ k n := by
  induction n with
  | zero => exact hk0.ge
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hk n.lt_succ_self))

/-- `IsBrunoDiff q` holds iff the jump-sequence series (`j ≥ 0`) is summable. -/
theorem isBrunoDiff_iff_summable_jumpSeq {ν : ℕ} {q : Fin ν → ℂ}
    (hq : IsNonResonantDiff q) (htend : Filter.Tendsto (omegaDiff q) Filter.atTop (nhds 0)) :
    IsBrunoDiff q ↔
      Summable fun j : ℕ ↦
        (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
          Real.log (1 / omegaDiff q (brunoJumpSeq q j)) := by
  have hk := brunoJumpSeq_isBrunoJumpSeq hq htend
  let f : ℕ → ℝ := fun m ↦
    (1 / (m + 1 : ℝ) - 1 / (m + 2 : ℝ)) * Real.log (1 / omegaDiff q (m + 1))
  let g : ℕ → ℝ := fun j ↦
    (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
      Real.log (1 / omegaDiff q (brunoJumpSeq q j))
  have hf0 : ∀ m, 0 ≤ f m := brunoSeriesDiff_term_nonneg hq
  have hg0 : ∀ j, 0 ≤ g j := brunoJumpSeq_term_nonneg hq hk
  rw [isBrunoDiff_def]
  constructor
  · rintro ⟨_, hsum⟩
    refine summable_of_sum_range_le (c := ∑' m, f m) hg0 fun N ↦ ?_
    rw [← brunoSeriesDiff_partialSum_eq_jumpSeq hk N]
    exact hsum.sum_le_tsum (Finset.range _) (fun m _ ↦ hf0 m)
  · intro hsum
    refine ⟨hq, summable_of_sum_range_le (c := ∑' j, g j) hf0 fun M ↦ ?_⟩
    have hM_le : M ≤ brunoJumpSeq q M - 1 := by
      have h1 := strictMono_nat_add_le hk.1 hk.2.1 M
      omega
    have hmono : ∑ m ∈ Finset.range M, f m ≤ ∑ m ∈ Finset.range (brunoJumpSeq q M - 1), f m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM_le) (fun m _ _ ↦ hf0 m)
    rw [brunoSeriesDiff_partialSum_eq_jumpSeq hk M] at hmono
    exact hmono.trans (hsum.sum_le_tsum (Finset.range M) (fun j _ ↦ hg0 j))

/-- Sharp `j ≥ 0` form of `\label{eqaltcBq}`:
`ℬ(q) = ∑'_{j ≥ 0} (1 / k_j - 1 / k_{j+1}) log(1 / Ω(k_j))`. -/
theorem brunoSeriesDiff_eq_tsum_jumpSeq {ν : ℕ} {q : Fin ν → ℂ}
    (hq : IsNonResonantDiff q) (htend : Filter.Tendsto (omegaDiff q) Filter.atTop (nhds 0)) :
    brunoSeriesDiff q =
      ∑' j : ℕ,
        (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
          Real.log (1 / omegaDiff q (brunoJumpSeq q j)) := by
  have hk := brunoJumpSeq_isBrunoJumpSeq hq htend
  let f : ℕ → ℝ := fun m ↦
    (1 / (m + 1 : ℝ) - 1 / (m + 2 : ℝ)) * Real.log (1 / omegaDiff q (m + 1))
  let g : ℕ → ℝ := fun j ↦
    (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
      Real.log (1 / omegaDiff q (brunoJumpSeq q j))
  rw [brunoSeriesDiff_def]
  change ∑' m, f m = ∑' j, g j
  by_cases hsum : Summable f
  · have hsum_g : Summable g :=
      (isBrunoDiff_iff_summable_jumpSeq hq htend).mp ((isBrunoDiff_def q).mpr ⟨hq, hsum⟩)
    have htend_idx : Filter.Tendsto (fun N ↦ brunoJumpSeq q N - 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun N hN ↦ by
        have := strictMono_nat_add_le hk.1 hk.2.1 N; omega⟩
    have htend_f : Filter.Tendsto (fun N ↦ ∑ m ∈ Finset.range (brunoJumpSeq q N - 1), f m)
        Filter.atTop (nhds (∑' m, f m)) :=
      hsum.hasSum.tendsto_sum_nat.comp htend_idx
    have heq_fun :
        (fun N ↦ ∑ m ∈ Finset.range (brunoJumpSeq q N - 1), f m) =
          fun N ↦ ∑ j ∈ Finset.range N, g j :=
      funext (brunoSeriesDiff_partialSum_eq_jumpSeq hk)
    rw [heq_fun] at htend_f
    exact tendsto_nhds_unique htend_f hsum_g.hasSum.tendsto_sum_nat
  · have hnsum_g : ¬ Summable g := fun hg ↦
      hsum ((isBrunoDiff_def q).mp ((isBrunoDiff_iff_summable_jumpSeq hq htend).mpr hg)).2
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hnsum_g]

/-- Counterexample refuting the `j ≥ 1` indexing typo at `\label{eqaltcBq}` (`L1831`):
for `lam₀ := (√2 - 1) / 2`, `q₀` satisfies `IsBrunoDiff q₀` and `Ω(k) → 0`, yet starting the
jump-sequence series at `j = 1` omits the strictly positive `j = 0` term. -/
theorem eqaltcBq_j_ge_one_counterexample :
    ∃ lam₀ : ℝ, Irrational lam₀ ∧
      let q₀ : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam₀)
      IsBrunoDiff q₀ ∧ Filter.Tendsto (omegaDiff q₀) Filter.atTop (nhds 0) ∧
        (∑' j : ℕ, (1 / (brunoJumpSeq q₀ (j + 1) : ℝ) -
          1 / (brunoJumpSeq q₀ (j + 2) : ℝ)) *
            Real.log (1 / omegaDiff q₀ (brunoJumpSeq q₀ (j + 1)))) <
          brunoSeriesDiff q₀ := by
  let lam₀ : ℝ := (Real.sqrt 2 - 1) / 2
  have hirr : Irrational lam₀ := by
    simpa [lam₀] using (irrational_sqrt_two.sub_ratCast 1).div_ratCast (by norm_num : (2 : ℚ) ≠ 0)
  let q₀ : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam₀)
  have hnr : IsNonResonantDiff q₀ := isNonResonantDiff_one_of_irrational hirr
  have htend : Filter.Tendsto (omegaDiff q₀) Filter.atTop (nhds 0) :=
    tendsto_omegaDiff_one_zero lam₀
  have hk := brunoJumpSeq_isBrunoJumpSeq hnr htend
  have hsqrt_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdist_lb : ∀ {r : ℕ}, 1 ≤ r → 1 / (8 * (r : ℝ)) ≤ distInt ((r : ℝ) * lam₀ : ℂ) := by
    intro r hr
    let m : ℤ := round ((r : ℝ) * lam₀)
    let u : ℤ := 2 * m + (r : ℤ)
    have hu_ne : (2 : ℤ) * (r : ℤ) ^ 2 - u ^ 2 ≠ 0 := by
      intro hz
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hzr : (2 : ℝ) * (r : ℝ) ^ 2 - (u : ℝ) ^ 2 = 0 := by exact_mod_cast hz
      have hsq : ((u : ℝ) / (r : ℝ)) ^ 2 = 2 := by field_simp [hr_ne]; linarith
      have hrat : (Real.sqrt 2) ^ 2 = (((u / r : ℚ) : ℝ) ^ 2) := by
        rw [Real.sq_sqrt (by norm_num)]; push_cast; exact hsq.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrat with hpos | hneg
      · exact irrational_sqrt_two.ne_rat (u / r) hpos
      · exact irrational_sqrt_two.ne_rat (-(u / r)) (by simpa using hneg)
    have h1_le_int : (1 : ℝ) ≤ |(2 : ℝ) * (r : ℝ) ^ 2 - (u : ℝ) ^ 2| := by
      exact_mod_cast Int.one_le_abs hu_ne
    have hfactor : (2 : ℝ) * (r : ℝ) ^ 2 - (u : ℝ) ^ 2 =
        ((r : ℝ) * Real.sqrt 2 - (u : ℝ)) * ((r : ℝ) * Real.sqrt 2 + (u : ℝ)) := by
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [hsq]
    have hdiff_eq : (r : ℝ) * Real.sqrt 2 - (u : ℝ) = 2 * ((r : ℝ) * lam₀ - (m : ℝ)) := by
      dsimp only [lam₀, u]; push_cast; ring
    have hm_le : |(r : ℝ) * lam₀ - (m : ℝ)| ≤ 1 / 2 := abs_sub_round ((r : ℝ) * lam₀)
    have hsum_le : |(r : ℝ) * Real.sqrt 2 + (u : ℝ)| ≤ 4 * (r : ℝ) := by
      have htri : |(r : ℝ) * Real.sqrt 2 + (u : ℝ)| ≤
          |2 * (r : ℝ) * Real.sqrt 2| + |(r : ℝ) * Real.sqrt 2 - (u : ℝ)| := by
        rw [show (r : ℝ) * Real.sqrt 2 + (u : ℝ) =
            2 * (r : ℝ) * Real.sqrt 2 - ((r : ℝ) * Real.sqrt 2 - (u : ℝ)) by ring]
        exact abs_sub _ _
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hdiff_le : |(r : ℝ) * Real.sqrt 2 - (u : ℝ)| ≤ 1 := by
        rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (r : ℝ) * Real.sqrt 2)] at htri
      nlinarith
    have hprod : (1 : ℝ) ≤ 8 * (r : ℝ) * |(r : ℝ) * lam₀ - (m : ℝ)| := by
      have hmul : |(r : ℝ) * Real.sqrt 2 - (u : ℝ)| * |(r : ℝ) * Real.sqrt 2 + (u : ℝ)| ≤
          (2 * |(r : ℝ) * lam₀ - (m : ℝ)|) * (4 * (r : ℝ)) := by
        refine mul_le_mul ?_ hsum_le (abs_nonneg _) (by positivity)
        rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hfactor, abs_mul] at h1_le_int
      linarith
    rw [ofReal_nat_mul, distInt_ofReal_eq_abs_sub_round, div_le_iff₀ (by positivity)]
    linarith
  have hω_lb : ∀ k : ℕ, 1 / (8 * ((k + 1 : ℕ) : ℝ)) ≤ omegaDiff q₀ (k + 1) := by
    intro k
    rw [omegaDiff_one_eq_inf_distInt lam₀ (Nat.succ_pos k), Finset.le_inf'_iff]
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr_le : 1 / (8 * ((k + 1 : ℕ) : ℝ)) ≤ 1 / (8 * (r : ℝ)) :=
      one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < 8 * r))
        (by exact_mod_cast Nat.mul_le_mul_left 8 hr.2)
    exact hr_le.trans (hdist_lb hr.1)
  have hsum_telesc : Summable fun k : ℕ ↦ (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) := by
    refine summable_of_sum_range_le (c := 1) (fun k ↦ sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by linarith))) fun N ↦ ?_
    have hsub : (∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))) =
        ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    rw [hsub, Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) N]
    have hpos : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
    norm_num
    linarith
  have hbr : IsBrunoDiff q₀ := by
    rw [isBrunoDiff_def]
    refine ⟨hnr, Summable.of_nonneg_of_le (brunoSeriesDiff_term_nonneg hnr) (fun k ↦ ?_)
      ((hsum_telesc.mul_left (Real.log 8)).add brunoGamma_summable)⟩
    have hω_pos : 0 < omegaDiff q₀ (k + 1) := omegaDiff_pos hnr (k + 1)
    have h1 : 1 / omegaDiff q₀ (k + 1) ≤ 8 * ((k + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hω_pos]
      have h := hω_lb k
      rw [div_le_iff₀ (by positivity)] at h
      linarith
    have hlog_le : Real.log (1 / omegaDiff q₀ (k + 1)) ≤ Real.log 8 + Real.log (k + 3 : ℝ) := by
      calc Real.log (1 / omegaDiff q₀ (k + 1))
          ≤ Real.log (8 * ((k + 1 : ℕ) : ℝ)) := Real.log_le_log (one_div_pos.mpr hω_pos) h1
        _ = Real.log 8 + Real.log ((k + 1 : ℕ) : ℝ) :=
            Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)
        _ ≤ Real.log 8 + Real.log (k + 3 : ℝ) := by gcongr; push_cast; linarith
    have hdiff0 : 0 ≤ 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
    nlinarith [mul_le_mul_of_nonneg_left hlog_le hdiff0]
  let g : ℕ → ℝ := fun j ↦
    (1 / (brunoJumpSeq q₀ j : ℝ) - 1 / (brunoJumpSeq q₀ (j + 1) : ℝ)) *
      Real.log (1 / omegaDiff q₀ (brunoJumpSeq q₀ j))
  have hsum_g : Summable g := (isBrunoDiff_iff_summable_jumpSeq hnr htend).mp hbr
  have hg0_pos : 0 < g 0 := by
    have hk1 : 2 ≤ brunoJumpSeq q₀ 1 := by
      have hlt := hk.2.1 Nat.zero_lt_one; rw [brunoJumpSeq_zero] at hlt; exact hlt
    have hdiff_pos : 0 < 1 / (brunoJumpSeq q₀ 0 : ℝ) - 1 / (brunoJumpSeq q₀ 1 : ℝ) := by
      rw [brunoJumpSeq_zero, Nat.cast_one, one_div_one, sub_pos,
        div_lt_one (by exact_mod_cast (by omega : 0 < brunoJumpSeq q₀ 1))]
      exact_mod_cast (by omega : 1 < brunoJumpSeq q₀ 1)
    have hlam0_pos : 0 < lam₀ := by dsimp [lam₀]; linarith
    have hlam0_half : lam₀ < 1 / 2 := by dsimp [lam₀]; linarith
    have hω1 : omegaDiff q₀ (brunoJumpSeq q₀ 0) < 1 := by
      rw [brunoJumpSeq_zero, omegaDiff_one_eq_inf_distInt lam₀ le_rfl]
      refine (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)).trans_lt ?_
      rw [ofReal_nat_mul, Nat.cast_one, one_mul]
      refine (distInt_ofReal_le_abs_sub_int lam₀ 0).trans_lt ?_
      rw [Int.cast_zero, sub_zero, abs_of_pos hlam0_pos]
      linarith
    exact mul_pos hdiff_pos (Real.log_pos ((one_lt_div (omegaDiff_pos hnr _)).mpr hω1))
  refine ⟨lam₀, hirr, hbr, htend, ?_⟩
  change ∑' j : ℕ, g (j + 1) < brunoSeriesDiff q₀
  rw [brunoSeriesDiff_eq_tsum_jumpSeq hnr htend]
  change ∑' j : ℕ, g (j + 1) < ∑' j : ℕ, g j
  rw [hsum_g.tsum_eq_zero_add]
  linarith

/-! ### Continued-fraction convergent denominators (`lem:onedim_convergents`, `L1835-1854`) -/

private lemma abs_sub_convergent_lt_of_irrational {lam : ℝ} (hlam : Irrational lam) (n : ℕ) :
    |lam - (lam.convergent n : ℝ)| <
      1 / (((lam.convergent n).den : ℝ) * ((lam.convergent (n + 1)).den : ℝ)) := by
  have hsum := PaperLib.GenContFract.abs_sub_of_convs_add_abs_sub_of_convs_succ lam n
  have hdiff := PaperLib.ContFract.convs_succ_sub_convs (c := ContFract.of lam)
    (n := n) (hlam.not_of_terminatedAt n)
  have hpos_next : 0 < |lam - (lam.convergent (n + 1) : ℝ)| := by
    rw [abs_pos, sub_ne_zero]; exact hlam.ne_rat (lam.convergent (n + 1))
  have hden0 : 0 < ((ContFract.of lam : SimpContFract ℝ) : GenContFract ℝ).dens n :=
    PaperLib.ContFract.dens_pos (ContFract.of lam) n
  have hden1 : 0 < ((ContFract.of lam : SimpContFract ℝ) : GenContFract ℝ).dens (n + 1) :=
    PaperLib.ContFract.dens_pos (ContFract.of lam) (n + 1)
  have hstep_abs : |(GenContFract.of lam).convs (n + 1) - (GenContFract.of lam).convs n| =
      1 / (((lam.convergent n).den : ℝ) * ((lam.convergent (n + 1)).den : ℝ)) := by
    change |((ContFract.of lam : SimpContFract ℝ) : GenContFract ℝ).convs (n + 1) -
        ((ContFract.of lam : SimpContFract ℝ) : GenContFract ℝ).convs n| = _
    rw [hdiff, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hden0 hden1)]
    have h0 : ((ContFract.of lam : SimpContFract ℝ) : GenContFract ℝ).dens n =
        ((lam.convergent n).den : ℝ) := (Real.den_convergent lam n).symm
    have h1 : ((ContFract.of lam : SimpContFract ℝ) : GenContFract ℝ).dens (n + 1) =
        ((lam.convergent (n + 1)).den : ℝ) := (Real.den_convergent lam (n + 1)).symm
    rw [h0, h1]
  rw [Real.convs_eq_convergent lam n, Real.convs_eq_convergent lam (n + 1)] at hsum
  rw [Real.convs_eq_convergent lam n, Real.convs_eq_convergent lam (n + 1)] at hstep_abs
  linarith

private lemma den_convergent_lt_succ_of_one_le {lam : ℝ} (hlam : Irrational lam) {n : ℕ}
    (hn : 1 ≤ n) : (lam.convergent n).den < (lam.convergent (n + 1)).den := by
  refine lt_of_le_of_ne (Real.monotone_den_convergent lam n.le_succ) ?_
  intro heq
  have hdetR : (GenContFract.of lam).nums n * (GenContFract.of lam).dens (n + 1) -
      (GenContFract.of lam).dens n * (GenContFract.of lam).nums (n + 1) = (-1 : ℝ) ^ (n + 1) :=
    (ContFract.of lam : SimpContFract ℝ).determinant (hlam.not_of_terminatedAt n)
  rw [← Real.num_convergent, ← Real.num_convergent,
    ← Real.den_convergent, ← Real.den_convergent] at hdetR
  have hdet : (lam.convergent (n + 1)).num * ((lam.convergent n).den : ℤ) -
      (lam.convergent n).num * ((lam.convergent (n + 1)).den : ℤ) = (-1 : ℤ) ^ n := by
    have hneg : ((-1 : ℤ) ^ n : ℝ) = -((-1 : ℝ) ^ (n + 1)) := by
      push_cast; rw [pow_succ]; ring
    exact_mod_cast (by linarith :
      ((lam.convergent (n + 1)).num : ℝ) * ((lam.convergent n).den : ℝ) -
        ((lam.convergent n).num : ℝ) * ((lam.convergent (n + 1)).den : ℝ) =
        ((-1 : ℤ) ^ n : ℝ))
  rw [heq] at hdet
  have hfac : ((lam.convergent (n + 1)).den : ℤ) *
      ((lam.convergent (n + 1)).num - (lam.convergent n).num) = (-1 : ℤ) ^ n := by
    linarith [hdet]
  have habs := congrArg Int.natAbs hfac
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow] at habs
  have hden1 : (lam.convergent (n + 1)).den = 1 := Nat.eq_one_of_mul_eq_one_right habs
  have hfib : Nat.fib 3 ≤ (lam.convergent (n + 1)).den :=
    (Nat.fib_mono (by omega : 3 ≤ n + 2)).trans (Real.fib_succ_le_den_convergent hlam (n + 1))
  have hfib3 : Nat.fib 3 = 2 := by decide
  omega

private lemma convergent_one_of_half_lt_fract {lam : ℝ} (hfract : 1 / 2 < Int.fract lam) :
    lam.convergent 1 = ((⌊lam⌋ + 1 : ℤ) : ℚ) := by
  have hlt1 : Int.fract lam < 1 := Int.fract_lt_one lam
  have hinv_gt : 1 < (Int.fract lam)⁻¹ := (one_lt_inv₀ (by linarith)).mpr hlt1
  have hinv_lt : (Int.fract lam)⁻¹ < 2 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have hfl : ⌊(Int.fract lam)⁻¹⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; exact hinv_gt.le, by norm_num; exact hinv_lt⟩
  rw [Real.convergent_succ, Real.convergent_zero, hfl]
  push_cast
  norm_num

private lemma two_le_den_convergent_one_of_fract_lt_half {lam : ℝ} (hlam : Irrational lam)
    (hfract : Int.fract lam < 1 / 2) : 2 ≤ (lam.convergent 1).den := by
  have hfr_ne : Int.fract lam ≠ 0 := by
    intro h0
    rw [Int.fract_eq_zero_iff] at h0
    rcases h0 with ⟨m, rfl⟩
    exact hlam.ne_int m rfl
  have hfr_pos : 0 < Int.fract lam := (Int.fract_nonneg lam).lt_of_ne' hfr_ne
  have hinv_gt : 2 < (Int.fract lam)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hfr_pos]
    linarith
  have hfl : (2 : ℤ) ≤ ⌊(Int.fract lam)⁻¹⌋ := Int.le_floor.mpr (by norm_num; exact hinv_gt.le)
  have hc1 : lam.convergent 1 = (⌊lam⌋ : ℚ) + (⌊(Int.fract lam)⁻¹⌋ : ℚ)⁻¹ := by
    rw [Real.convergent_succ, Real.convergent_zero]
  have hne1 : (lam.convergent 1).den ≠ 1 := by
    intro hden1
    have hint : lam.convergent 1 = ((lam.convergent 1).num : ℚ) := by
      exact_mod_cast (Rat.num_div_den (lam.convergent 1)).symm.trans (by rw [hden1]; simp)
    rw [hint] at hc1
    have hinv_int : (⌊(Int.fract lam)⁻¹⌋ : ℚ)⁻¹ = (((lam.convergent 1).num - ⌊lam⌋ : ℤ) : ℚ) := by
      push_cast; linarith
    have h0 : (0 : ℤ) < (lam.convergent 1).num - ⌊lam⌋ := by
      exact_mod_cast (show (0 : ℚ) < (((lam.convergent 1).num - ⌊lam⌋ : ℤ) : ℚ) by
        rw [← hinv_int, inv_pos]; exact_mod_cast (by omega : (0 : ℤ) < ⌊(Int.fract lam)⁻¹⌋))
    have h1 : (lam.convergent 1).num - ⌊lam⌋ < (1 : ℤ) := by
      exact_mod_cast (show (((lam.convergent 1).num - ⌊lam⌋ : ℤ) : ℚ) < 1 by
        rw [← hinv_int, inv_lt_one_iff₀]; right
        exact_mod_cast (by omega : (1 : ℤ) < ⌊(Int.fract lam)⁻¹⌋))
    omega
  have hpos : 0 < (lam.convergent 1).den := (lam.convergent 1).pos
  omega

/-- Counterexample showing that for `lam = 2 - √2` (`{lam} > 1 / 2`), the unshifted sequence
`(q_j)_{j ≥ 0}` of convergent denominators fails strict monotonicity (`q_0 = q_1 = 1`), differs
from `brunoJumpSeq q`, violates `d(q_0 λ, ℤ) = |q_0 λ - p_0|`, and violates
`1 / (q_0 + q_1) ≤ Ω(q_0)`. -/
theorem lem_onedim_convergents_counterexample :
    ∃ lam : ℝ, Irrational lam ∧ 1 / 2 < Int.fract lam ∧
      (lam.convergent 0).den = 1 ∧ (lam.convergent 1).den = 1 ∧
      ¬ StrictMono (fun j ↦ (lam.convergent j).den) ∧
      let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
      (fun j ↦ (lam.convergent j).den) ≠ brunoJumpSeq q ∧
      distInt (((lam.convergent 0).den : ℝ) * lam : ℂ) ≠
        |((lam.convergent 0).den : ℝ) * lam - (lam.convergent 0).num| ∧
      omegaDiff q (lam.convergent 0).den <
        1 / (((lam.convergent 0).den : ℝ) + ((lam.convergent 1).den : ℝ)) := by
  let lam : ℝ := 2 - Real.sqrt 2
  have hirr : Irrational lam := by simpa [lam] using irrational_sqrt_two.ratCast_sub 2
  have hsqrt_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlam_gt : 1 / 2 < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < 1 := by dsimp [lam]; linarith
  have hfl : ⌊lam⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hfr : Int.fract lam = lam := Int.fract_eq_self.mpr ⟨by linarith, hlam_lt⟩
  have hfr_gt : 1 / 2 < Int.fract lam := hfr.symm ▸ hlam_gt
  have hc0 : lam.convergent 0 = 0 := by rw [Real.convergent_zero, hfl, Int.cast_zero]
  have hc1 : lam.convergent 1 = 1 := by
    rw [convergent_one_of_half_lt_fract hfr_gt, hfl, zero_add, Int.cast_one]
  have hden0 : (lam.convergent 0).den = 1 := by rw [hc0]; rfl
  have hden1 : (lam.convergent 1).den = 1 := by rw [hc1]; rfl
  have hnum0 : (lam.convergent 0).num = 0 := by rw [hc0]; rfl
  have hnstrict : ¬ StrictMono (fun j ↦ (lam.convergent j).den) := by
    intro hs
    have hlt : (lam.convergent 0).den < (lam.convergent 1).den := hs Nat.zero_lt_one
    rw [hden0, hden1] at hlt
    exact lt_irrefl 1 hlt
  let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
  have hk := brunoJumpSeq_isBrunoJumpSeq (isNonResonantDiff_one_of_irrational hirr)
    (tendsto_omegaDiff_one_zero lam)
  have hneq_seq : (fun j ↦ (lam.convergent j).den) ≠ brunoJumpSeq q := fun heq ↦
    hnstrict (heq ▸ hk.2.1)
  have hdist_val : distInt (lam : ℂ) = 1 - lam := by
    have h1 : |lam - (1 : ℤ)| < 1 / 2 := by
      rw [Int.cast_one, abs_of_neg (by linarith)]; linarith
    rw [distInt_ofReal_eq_abs_sub_of_lt_half h1, Int.cast_one, abs_of_neg (by linarith)]
    ring
  have hneq_dist : distInt (((lam.convergent 0).den : ℝ) * lam : ℂ) ≠
      |((lam.convergent 0).den : ℝ) * lam - (lam.convergent 0).num| := by
    rw [hden0, hnum0, Nat.cast_one, Complex.ofReal_one, one_mul, one_mul, Int.cast_zero, sub_zero,
      hdist_val, abs_of_pos (by linarith)]
    linarith
  have hω_lt : omegaDiff q (lam.convergent 0).den <
      1 / (((lam.convergent 0).den : ℝ) + ((lam.convergent 1).den : ℝ)) := by
    rw [hden0, hden1, omegaDiff_one_eq_inf_distInt lam le_rfl]
    refine (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)).trans_lt ?_
    rw [Nat.cast_one, Complex.ofReal_one, one_mul, hdist_val]
    norm_num
    linarith
  exact ⟨lam, hirr, hfr_gt, hden0, hden1, hnstrict, hneq_seq, hneq_dist, hω_lt⟩

/-- Index shift correcting `(q_j)` when `{λ} ≥ 1 / 2` (`0` if `{λ} < 1 / 2`, `1` otherwise). -/
noncomputable def cfShift (lam : ℝ) : ℕ :=
  if Int.fract lam < 1 / 2 then 0 else 1

theorem cfShift_def (lam : ℝ) :
    cfShift lam = if Int.fract lam < 1 / 2 then 0 else 1 := by rfl

theorem cfShift_of_fract_lt_half {lam : ℝ} (h : Int.fract lam < 1 / 2) :
    cfShift lam = 0 := by
  rw [cfShift_def]
  split_ifs
  rfl

theorem cfShift_of_half_lt_fract {lam : ℝ} (h : 1 / 2 < Int.fract lam) :
    cfShift lam = 1 := by
  rw [cfShift_def]
  split_ifs with hc
  · linarith
  · rfl

/-- Sharp 1D continued-fraction identification (`\label{seconedim}`, `L1835–1854`) valid for all
irrational `λ : ℝ` using the index shift `cfShift λ`. -/
theorem lem_onedim_convergents {lam : ℝ} (hlam : Irrational lam) :
    let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
    (∀ j : ℕ, brunoJumpSeq q j = (lam.convergent (j + cfShift lam)).den) ∧
    (∀ j : ℕ, omegaDiff q (lam.convergent (j + cfShift lam)).den =
      distInt (((lam.convergent (j + cfShift lam)).den : ℝ) * lam : ℂ)) ∧
    (∀ j : ℕ, distInt (((lam.convergent (j + cfShift lam)).den : ℝ) * lam : ℂ) =
      |((lam.convergent (j + cfShift lam)).den : ℝ) * lam -
        (lam.convergent (j + cfShift lam)).num|) ∧
    (∀ j k : ℕ, (lam.convergent (j + cfShift lam)).den ≤ k →
      k < (lam.convergent (j + 1 + cfShift lam)).den →
      omegaDiff q k = distInt (((lam.convergent (j + cfShift lam)).den : ℝ) * lam : ℂ)) := by
  let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
  let s : ℕ := cfShift lam
  let K : ℕ → ℕ := fun j ↦ (lam.convergent (j + s)).den
  let P : ℕ → ℤ := fun j ↦ (lam.convergent (j + s)).num
  have hfr_ne : Int.fract lam ≠ 1 / 2 := fun hhalf ↦ by
    have h := Int.floor_add_fract lam
    exact hlam.ne_rat ((⌊lam⌋ : ℚ) + 1 / 2) (by push_cast; linarith)
  have hK0 : K 0 = 1 := by
    dsimp only [K, s]
    rcases lt_or_gt_of_ne hfr_ne with hlt | hgt
    · rw [cfShift_of_fract_lt_half hlt, zero_add, Real.convergent_zero, Rat.den_intCast]
    · rw [cfShift_of_half_lt_fract hgt, zero_add, convergent_one_of_half_lt_fract hgt,
        Rat.den_intCast]
  have hK_strict : StrictMono K := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    dsimp only [K]
    rw [show j + 1 + s = (j + s) + 1 by omega]
    rcases Nat.eq_zero_or_pos (j + s) with h0 | hpos
    · have hlt : Int.fract lam < 1 / 2 := by
        by_contra hge
        push Not at hge
        have : s = 1 := cfShift_of_half_lt_fract (lt_of_le_of_ne hge hfr_ne.symm)
        omega
      rw [h0, zero_add, Real.convergent_zero, Rat.den_intCast]
      exact two_le_den_convergent_one_of_fract_lt_half hlam hlt
    · exact den_convergent_lt_succ_of_one_le hlam hpos
  have hK1_ge_two : ∀ j : ℕ, 2 ≤ K (j + 1) := fun j ↦ by
    have hlt : K 0 < K (j + 1) := hK_strict (Nat.zero_lt_succ j); omega
  have hlin_lt_half : ∀ j : ℕ, |(K j : ℝ) * lam - (P j : ℝ)| < 1 / 2 := fun j ↦ by
    have herr := abs_sub_convergent_lt_of_irrational hlam (j + s)
    have hKj_pos : (0 : ℝ) < (K j : ℝ) := by exact_mod_cast (lam.convergent (j + s)).pos
    have hlin : |(K j : ℝ) * lam - (P j : ℝ)| =
        (K j : ℝ) * |lam - (lam.convergent (j + s) : ℝ)| := by
      have hconv : ((lam.convergent (j + s) : ℚ) : ℝ) = (P j : ℝ) / (K j : ℝ) := by
        dsimp only [P, K]
        rw [← Rat.cast_def, ← Rat.num_div_den (lam.convergent (j + s))]
      have hmul : (K j : ℝ) * |lam - (lam.convergent (j + s) : ℝ)| =
          |(K j : ℝ) * (lam - (P j : ℝ) / (K j : ℝ))| := by
        rw [hconv, abs_mul, abs_of_pos hKj_pos]
      rw [hmul]
      congr 1
      rw [mul_sub, mul_div_cancel₀ _ hKj_pos.ne']
    have hKj1 : (lam.convergent (j + s + 1)).den = K (j + 1) := by
      dsimp only [K]; rw [show j + 1 + s = j + s + 1 by omega]
    have hbound : (K j : ℝ) * |lam - (lam.convergent (j + s) : ℝ)| < 1 / (K (j + 1) : ℝ) := by
      have hm := mul_lt_mul_of_pos_left herr hKj_pos
      have h1 : (lam.convergent (j + s)).den = K j := rfl
      rw [h1, hKj1] at hm
      have heq : (K j : ℝ) * (1 / ((K j : ℝ) * (K (j + 1) : ℝ))) = 1 / (K (j + 1) : ℝ) := by
        field_simp [hKj_pos.ne']
      exact hm.trans_eq heq
    have hhalf : 1 / (K (j + 1) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK1_ge_two j)
    exact (hlin ▸ hbound).trans_le hhalf
  have hdist_eq : ∀ j : ℕ, distInt ((K j : ℝ) * lam : ℂ) = |(K j : ℝ) * lam - (P j : ℝ)| :=
    fun j ↦ by
      rw [ofReal_nat_mul]
      exact distInt_ofReal_eq_abs_sub_of_lt_half (hlin_lt_half j)
  have hbest_le : ∀ j r : ℕ, 1 ≤ r → r < K (j + 1) →
      distInt ((K j : ℝ) * lam : ℂ) ≤ distInt ((r : ℝ) * lam : ℂ) := by
    intro j r hr1 hrlt
    rw [hdist_eq j, ofReal_nat_mul, distInt_ofReal_eq_abs_sub_round]
    let m : ℤ := round ((r : ℝ) * lam)
    by_cases hprop : (K j : ℤ) * m = (P j : ℤ) * (r : ℤ)
    · have hcop : IsCoprime (P j) (K j : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (lam.convergent (j + s)).reduced
      have hdvd : (K j : ℤ) ∣ (r : ℤ) := hcop.symm.dvd_of_dvd_mul_left ⟨m, hprop.symm⟩
      have hKj_le_r : K j ≤ r := by exact_mod_cast Int.le_of_dvd (by exact_mod_cast hr1) hdvd
      have hKj_pos : (0 : ℝ) < (K j : ℝ) := by exact_mod_cast (lam.convergent (j + s)).pos
      have hm_eq : (m : ℝ) = ((r : ℝ) / (K j : ℝ)) * (P j : ℝ) := by
        have hpr : ((K j : ℤ) : ℝ) * (m : ℝ) = ((P j : ℤ) : ℝ) * ((r : ℤ) : ℝ) := by
          exact_mod_cast hprop
        push_cast at hpr
        field_simp [hKj_pos.ne']
        linarith
      have hscale : |(r : ℝ) * lam - (m : ℝ)| =
          ((r : ℝ) / (K j : ℝ)) * |(K j : ℝ) * lam - (P j : ℝ)| := by
        rw [hm_eq, show (r : ℝ) * lam - (r : ℝ) / (K j : ℝ) * (P j : ℝ) =
          ((r : ℝ) / (K j : ℝ)) * ((K j : ℝ) * lam - (P j : ℝ)) by
            field_simp [hKj_pos.ne'], abs_mul, abs_of_pos (by positivity)]
      rw [hscale]
      exact le_mul_of_one_le_left (abs_nonneg _)
        ((one_le_div hKj_pos).mpr (by exact_mod_cast hKj_le_r))
    · have hne : (GenContFract.of lam).dens (j + s) * (m : ℝ) ≠
          (GenContFract.of lam).nums (j + s) * ((r : ℤ) : ℝ) := by
        rw [← Real.den_convergent, ← Real.num_convergent]
        intro heq; apply hprop; exact_mod_cast heq
      have hlt_dens : ((r : ℤ) : ℝ) < (GenContFract.of lam).dens ((j + s) + 1) := by
        rw [← Real.den_convergent]
        exact_mod_cast (show r < K (j + 1) from hrlt).trans_eq
          (congrArg (fun idx ↦ (lam.convergent idx).den) (by omega))
      have hle := PaperLib.GenContFract.abs_dens_mul_sub_nums_le_of_lt_dens_succ
        (v := lam) (n := j + s) (p' := m) (q' := (r : ℤ)) (by exact_mod_cast hr1) hlt_dens hne
      rwa [← Real.den_convergent, ← Real.num_convergent] at hle
  have hω_interval : ∀ j k : ℕ, K j ≤ k → k < K (j + 1) →
      omegaDiff q k = distInt ((K j : ℝ) * lam : ℂ) := by
    intro j k hjk hkj1
    have hKj1 : 1 ≤ K j := by simpa [hK0] using hK_strict.monotone j.zero_le
    rw [omegaDiff_one_eq_inf_distInt lam (hKj1.trans hjk)]
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hKj1, hjk⟩)) ?_
    rw [Finset.le_inf'_iff]
    intro r hr
    rw [Finset.mem_Icc] at hr
    exact hbest_le j r hr.1 (lt_of_le_of_lt hr.2 hkj1)
  have hω_at_K : ∀ j : ℕ, omegaDiff q (K j) = distInt ((K j : ℝ) * lam : ℂ) :=
    fun j ↦ hω_interval j (K j) le_rfl (hK_strict j.lt_succ_self)
  have hω_drop : ∀ j : ℕ, omegaDiff q (K (j + 1)) < omegaDiff q (K j) := fun j ↦ by
    rw [hω_at_K j, hω_at_K (j + 1), hdist_eq j, hdist_eq (j + 1)]
    have hsucc := PaperLib.GenContFract.abs_dens_mul_sub_nums_succ_lt (v := lam) (n := j + s)
      (hlam.not_of_terminatedAt (j + s))
    rw [← Real.den_convergent, ← Real.num_convergent, ← Real.den_convergent,
      ← Real.num_convergent] at hsucc
    simpa only [K, P, show j + s + 1 = j + 1 + s by omega] using hsucc
  have hK_is_jump : IsBrunoJumpSeq q K :=
    ⟨hK0, hK_strict, fun j r hjr hrj1 ↦ (hω_interval j r hjr hrj1).trans (hω_at_K j).symm,
      hω_drop⟩
  have hjump_eq : brunoJumpSeq q = K :=
    isBrunoJumpSeq_unique
      (brunoJumpSeq_isBrunoJumpSeq (isNonResonantDiff_one_of_irrational hlam)
        (tendsto_omegaDiff_one_zero lam))
      hK_is_jump
  refine ⟨fun j ↦ congr_fun hjump_eq j, hω_at_K, hdist_eq, hω_interval⟩

/-- Special case `{λ} < 1 / 2` of `lem_onedim_convergents` with `cfShift λ = 0`. -/
theorem lem_onedim_convergents_of_fract_lt_half {lam : ℝ} (hlam : Irrational lam)
    (hfract : Int.fract lam < 1 / 2) :
    let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
    (∀ j : ℕ, brunoJumpSeq q j = (lam.convergent j).den) ∧
    (∀ j : ℕ, omegaDiff q (lam.convergent j).den =
      distInt (((lam.convergent j).den : ℝ) * lam : ℂ)) ∧
    (∀ j : ℕ, distInt (((lam.convergent j).den : ℝ) * lam : ℂ) =
      |((lam.convergent j).den : ℝ) * lam - (lam.convergent j).num|) ∧
    (∀ j k : ℕ, (lam.convergent j).den ≤ k → k < (lam.convergent (j + 1)).den →
      omegaDiff q k = distInt (((lam.convergent j).den : ℝ) * lam : ℂ)) := by
  have h := lem_onedim_convergents hlam
  simpa only [cfShift_of_fract_lt_half hfract, add_zero] using h

/-! ### Comparison with the classical 1D Bruno function (`\label{eqdefBrfcn}`, `L1877-1922`) -/

/-- The `j`-th term `(1 / q_j) log(q_{j+1})` of the classical 1D Bruno function. -/
noncomputable def brunoFunctionTerm (lam : ℝ) (j : ℕ) : ℝ :=
  ((lam.convergent j).den : ℝ)⁻¹ * Real.log ((lam.convergent (j + 1)).den : ℝ)

theorem brunoFunctionTerm_def (lam : ℝ) :
    brunoFunctionTerm lam = fun j : ℕ ↦
      ((lam.convergent j).den : ℝ)⁻¹ * Real.log ((lam.convergent (j + 1)).den : ℝ) := by rfl

@[simp]
theorem brunoFunctionTerm_apply (lam : ℝ) (j : ℕ) :
    brunoFunctionTerm lam j =
      ((lam.convergent j).den : ℝ)⁻¹ * Real.log ((lam.convergent (j + 1)).den : ℝ) := by rfl

/-- The classical 1D Bruno function `∑_{j=0}^∞ (1 / q_j) log(q_{j+1})`. -/
noncomputable def brunoFunction (lam : ℝ) : ℝ :=
  ∑' j : ℕ, brunoFunctionTerm lam j

theorem brunoFunction_def (lam : ℝ) :
    brunoFunction lam = ∑' j : ℕ, brunoFunctionTerm lam j := by rfl

/-- When `1 / 2 < {λ}`, `q_0 = q_1 = 1`, so the `j = 0` term of `brunoFunction` vanishes. -/
theorem brunoFunctionTerm_zero_of_half_lt_fract {lam : ℝ} (hfract : 1 / 2 < Int.fract lam) :
    brunoFunctionTerm lam 0 = 0 := by
  have hc1 : lam.convergent 1 = ((⌊lam⌋ + 1 : ℤ) : ℚ) := convergent_one_of_half_lt_fract hfract
  have hden1 : (lam.convergent 1).den = 1 := by rw [hc1, Rat.den_intCast]
  simp only [brunoFunctionTerm_apply, zero_add, hden1, Nat.cast_one, Real.log_one, mul_zero]

/-- For every irrational `λ`, `brunoFunction λ = ∑' j, brunoFunctionTerm lam (j + cfShift λ)`. -/
theorem brunoFunction_eq_tsum_cfShift {lam : ℝ} (hlam : Irrational lam) :
    brunoFunction lam = ∑' j : ℕ, brunoFunctionTerm lam (j + cfShift lam) := by
  rw [brunoFunction_def]
  have hfr_ne : Int.fract lam ≠ 1 / 2 := fun hhalf ↦ by
    have h := Int.floor_add_fract lam
    exact hlam.ne_rat ((⌊lam⌋ : ℚ) + 1 / 2) (by push_cast; linarith)
  rcases lt_or_gt_of_ne hfr_ne with hlt | hgt
  · simp [cfShift_of_fract_lt_half hlt]
  · rw [cfShift_of_half_lt_fract hgt]
    by_cases hsum : Summable (brunoFunctionTerm lam)
    · rw [hsum.tsum_eq_zero_add, brunoFunctionTerm_zero_of_half_lt_fract hgt, zero_add]
    · have hnsum : ¬ Summable (fun j : ℕ ↦ brunoFunctionTerm lam (j + 1)) := fun hs ↦
        hsum ((summable_nat_add_iff 1).mp hs)
      rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hnsum]

/-- Explicit universal bound `log 2 + 2 / (1 - √(2 / 3))` on
`|ℬ(q) - ∑_{j≥0} (1/q_j) log q_{j+1}|`. -/
noncomputable def onedimBrunoDiffBound : ℝ :=
  Real.log 2 + 2 / (1 - Real.sqrt (2 / 3))

theorem onedimBrunoDiffBound_def :
    onedimBrunoDiffBound = Real.log 2 + 2 / (1 - Real.sqrt (2 / 3)) := by rfl

private lemma fib_add_three_ge (n : ℕ) : (3 / 2 : ℝ) ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h3 : Nat.fib 3 = 2 := by decide
    rw [zero_add, h3]
    norm_num
  | one =>
    have h4 : Nat.fib 4 = 3 := by decide
    rw [h4]
    norm_num
  | more n ih0 ih1 =>
    rw [show n + 2 + 3 = (n + 3) + 2 by omega, Nat.fib_add_two, Nat.cast_add]
    rw [show n + 1 + 3 = n + 3 + 1 by omega] at ih1
    rw [show n + 1 + 1 = n + 2 by omega, pow_succ] at ih1
    rw [show n + 2 + 1 = n + 3 by omega, pow_succ, pow_succ]
    linarith

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hr : Real.log (x ^ (1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_rpow hx] at hr
  rw [Real.sqrt_eq_rpow]
  linarith

private lemma den_shift_succ_ge_rpow {lam : ℝ} (hlam : Irrational lam) (j : ℕ) :
    (3 / 2 : ℝ) ^ j ≤ ((lam.convergent (j + 1 + cfShift lam)).den : ℝ) := by
  have h := lem_onedim_convergents hlam
  let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
  have hk := brunoJumpSeq_isBrunoJumpSeq (isNonResonantDiff_one_of_irrational hlam)
    (tendsto_omegaDiff_one_zero lam)
  rcases j with _ | j
  · have hlt : brunoJumpSeq q 0 < brunoJumpSeq q 1 := hk.2.1 Nat.zero_lt_one
    rw [brunoJumpSeq_zero, h.1 1] at hlt
    rw [pow_zero, zero_add]
    exact_mod_cast (by omega : 1 ≤ (lam.convergent (1 + cfShift lam)).den)
  · have hfib : Nat.fib (j + 3) ≤ (lam.convergent (j + 2 + cfShift lam)).den := by
      rw [show j + 2 + cfShift lam = (j + 1 + cfShift lam) + 1 by omega]
      have hle : j + 3 ≤ (j + 1 + cfShift lam) + 2 := by omega
      exact (Nat.fib_mono hle).trans
        (Real.fib_succ_le_den_convergent hlam ((j + 1 + cfShift lam) + 1))
    rw [show j + 1 + 1 = j + 2 by omega]
    exact (fib_add_three_ge j).trans (by exact_mod_cast hfib)

private lemma bruno_diff_term_bounds {lam : ℝ} (hlam : Irrational lam) (j : ℕ) :
    let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
    let K := fun n ↦ (lam.convergent (n + cfShift lam)).den
    let B := (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
      Real.log (1 / omegaDiff q (brunoJumpSeq q j))
    let F := brunoFunctionTerm lam (j + cfShift lam)
    0 ≤ B ∧ 0 ≤ F ∧
    F - ((K (j + 1) : ℝ)⁻¹ * Real.log (K (j + 1) : ℝ)) ≤ B ∧
    B ≤ F + (1 / (K j : ℝ) - 1 / (K (j + 1) : ℝ)) * Real.log 2 := by
  let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
  let K : ℕ → ℕ := fun n ↦ (lam.convergent (n + cfShift lam)).den
  let P : ℕ → ℤ := fun n ↦ (lam.convergent (n + cfShift lam)).num
  have hconv := lem_onedim_convergents hlam
  have hnr := isNonResonantDiff_one_of_irrational hlam
  have hk := brunoJumpSeq_isBrunoJumpSeq hnr (tendsto_omegaDiff_one_zero lam)
  have hKj_eq : brunoJumpSeq q j = K j := hconv.1 j
  have hKj1_eq : brunoJumpSeq q (j + 1) = K (j + 1) := hconv.1 (j + 1)
  have hKj_pos : (0 : ℝ) < (K j : ℝ) := by exact_mod_cast (lam.convergent (j + cfShift lam)).pos
  have hKj1_pos : (0 : ℝ) < (K (j + 1) : ℝ) := by
    exact_mod_cast (lam.convergent (j + 1 + cfShift lam)).pos
  have hKj1_ge2 : 2 ≤ K (j + 1) := by
    have hlt := hk.2.1 (Nat.zero_lt_succ j); rw [brunoJumpSeq_zero, hKj1_eq] at hlt; omega
  have hKj_lt_Kj1 : K j < K (j + 1) := by
    rw [← hKj_eq, ← hKj1_eq]; exact hk.2.1 j.lt_succ_self
  have hdiff0 : 0 ≤ 1 / (K j : ℝ) - 1 / (K (j + 1) : ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hKj_pos (by exact_mod_cast hKj_lt_Kj1.le))
  have hlogK1_nonneg : 0 ≤ Real.log (K (j + 1) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K (j + 1)))
  have hω_pos : 0 < omegaDiff q (K j) := omegaDiff_pos hnr (K j)
  have hω_eq : omegaDiff q (K j) = |(K j : ℝ) * lam - (P j : ℝ)| :=
    (hconv.2.1 j).trans (hconv.2.2.1 j)
  have hlin_eq : |(K j : ℝ) * lam - (P j : ℝ)| =
      (K j : ℝ) * |lam - (lam.convergent (j + cfShift lam) : ℝ)| := by
    have hrat : ((lam.convergent (j + cfShift lam) : ℚ) : ℝ) = (P j : ℝ) / (K j : ℝ) := by
      dsimp only [P, K]
      rw [← Rat.cast_def, ← Rat.num_div_den (lam.convergent (j + cfShift lam))]
    have hmul : (K j : ℝ) * |lam - (lam.convergent (j + cfShift lam) : ℝ)| =
        |(K j : ℝ) * (lam - (P j : ℝ) / (K j : ℝ))| := by
      rw [hrat, abs_mul, abs_of_pos hKj_pos]
    rw [hmul]
    congr 1
    rw [mul_sub, mul_div_cancel₀ _ hKj_pos.ne']
  have hω_ub : omegaDiff q (K j) ≤ 1 / (K (j + 1) : ℝ) := by
    rw [hω_eq, hlin_eq]
    have hle : |lam - (lam.convergent (j + cfShift lam) : ℝ)| ≤
        1 / ((K j : ℝ) * (K (j + 1) : ℝ)) := by
      simpa only [K, Nat.add_right_comm] using Real.abs_sub_convergent_le lam (j + cfShift lam)
    exact (mul_le_mul_of_nonneg_left hle hKj_pos.le).trans_eq (by field_simp [hKj_pos.ne'])
  have hω_lb : 1 / (2 * (K (j + 1) : ℝ)) < omegaDiff q (K j) := by
    rw [hω_eq, hlin_eq]
    have hlt : 1 / ((K j : ℝ) * ((K j : ℝ) + (K (j + 1) : ℝ))) <
        |lam - (lam.convergent (j + cfShift lam) : ℝ)| := by
      simpa only [K, Nat.add_right_comm] using
        Real.one_div_lt_abs_sub_convergent hlam (j + cfShift lam)
    have hm := mul_lt_mul_of_pos_left hlt hKj_pos
    have heq1 : (K j : ℝ) * (1 / ((K j : ℝ) * ((K j : ℝ) + (K (j + 1) : ℝ)))) =
        1 / ((K j : ℝ) + (K (j + 1) : ℝ)) := by field_simp [hKj_pos.ne']
    have heq2 : 1 / (2 * (K (j + 1) : ℝ)) < 1 / ((K j : ℝ) + (K (j + 1) : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity)
        (by linarith [show (K j : ℝ) < (K (j + 1) : ℝ) by exact_mod_cast hKj_lt_Kj1])
    exact heq2.trans (heq1 ▸ hm)
  have hlog_lb : Real.log (K (j + 1) : ℝ) ≤ Real.log (1 / omegaDiff q (K j)) := by
    refine Real.log_le_log hKj1_pos ?_
    rw [le_div_iff₀ hω_pos]
    have h := mul_le_mul_of_nonneg_left hω_ub hKj1_pos.le
    rwa [mul_one_div_cancel hKj1_pos.ne'] at h
  have hlog_ub : Real.log (1 / omegaDiff q (K j)) ≤ Real.log 2 + Real.log (K (j + 1) : ℝ) := by
    have hlt : 1 / omegaDiff q (K j) < 2 * (K (j + 1) : ℝ) := by
      rw [div_lt_iff₀ hω_pos]
      have h := mul_lt_mul_of_pos_left hω_lb (by positivity : (0 : ℝ) < 2 * (K (j + 1) : ℝ))
      rwa [mul_one_div_cancel (by positivity)] at h
    calc Real.log (1 / omegaDiff q (K j))
        ≤ Real.log (2 * (K (j + 1) : ℝ)) := (Real.log_lt_log (one_div_pos.mpr hω_pos) hlt).le
      _ = Real.log 2 + Real.log (K (j + 1) : ℝ) := Real.log_mul (by norm_num) hKj1_pos.ne'
  have hF_eq : brunoFunctionTerm lam (j + cfShift lam) =
      (K j : ℝ)⁻¹ * Real.log (K (j + 1) : ℝ) := by
    simp [brunoFunctionTerm_apply, K, Nat.add_right_comm]
  have hsplit_F : (1 / (K j : ℝ) - 1 / (K (j + 1) : ℝ)) * Real.log (K (j + 1) : ℝ) =
      brunoFunctionTerm lam (j + cfShift lam) - (K (j + 1) : ℝ)⁻¹ * Real.log (K (j + 1) : ℝ) := by
    rw [hF_eq, one_div, one_div]; ring
  have hlower : brunoFunctionTerm lam (j + cfShift lam) -
      (K (j + 1) : ℝ)⁻¹ * Real.log (K (j + 1) : ℝ) ≤
      (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
        Real.log (1 / omegaDiff q (brunoJumpSeq q j)) := by
    rw [← hsplit_F, hKj_eq, hKj1_eq]
    exact mul_le_mul_of_nonneg_left hlog_lb hdiff0
  have hupper : (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
      Real.log (1 / omegaDiff q (brunoJumpSeq q j)) ≤
      brunoFunctionTerm lam (j + cfShift lam) +
        (1 / (K j : ℝ) - 1 / (K (j + 1) : ℝ)) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_ub hdiff0
    have hnonneg_tail : 0 ≤ (K (j + 1) : ℝ)⁻¹ * Real.log (K (j + 1) : ℝ) :=
      mul_nonneg (inv_nonneg.mpr hKj1_pos.le) hlogK1_nonneg
    rw [hKj_eq, hKj1_eq]
    linarith [hsplit_F, h1, hnonneg_tail]
  exact ⟨brunoJumpSeq_term_nonneg hnr hk j,
    by rw [hF_eq]; exact mul_nonneg (inv_nonneg.mpr hKj_pos.le) hlogK1_nonneg, hlower, hupper⟩

private lemma bruno_tail_le_geo {lam : ℝ} (hlam : Irrational lam) (j : ℕ) :
    ((lam.convergent (j + 1 + cfShift lam)).den : ℝ)⁻¹ *
      Real.log ((lam.convergent (j + 1 + cfShift lam)).den : ℝ) ≤
      2 * (Real.sqrt (2 / 3)) ^ j := by
  have hpos : (0 : ℝ) < ((lam.convergent (j + 1 + cfShift lam)).den : ℝ) := by
    exact_mod_cast (lam.convergent (j + 1 + cfShift lam)).pos
  have hlog := log_le_two_sqrt hpos
  have hsqrt_pos : 0 < Real.sqrt ((lam.convergent (j + 1 + cfShift lam)).den : ℝ) :=
    Real.sqrt_pos.mpr hpos
  have hmul_eq : ((lam.convergent (j + 1 + cfShift lam)).den : ℝ)⁻¹ *
      (2 * Real.sqrt ((lam.convergent (j + 1 + cfShift lam)).den : ℝ)) =
      2 * (Real.sqrt ((lam.convergent (j + 1 + cfShift lam)).den : ℝ))⁻¹ := by
    have hsq := Real.sq_sqrt hpos.le
    field_simp [hpos.ne', hsqrt_pos.ne']
    nlinarith [hsq]
  have hinv_le : (Real.sqrt ((lam.convergent (j + 1 + cfShift lam)).den : ℝ))⁻¹ ≤
      (Real.sqrt (2 / 3)) ^ j := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    have hden := den_shift_succ_ge_rpow hlam j
    have hsq1 : ((Real.sqrt ((lam.convergent (j + 1 + cfShift lam)).den : ℝ))⁻¹) ^ 2 =
        ((lam.convergent (j + 1 + cfShift lam)).den : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hpos.le]
    have hsq2 : ((Real.sqrt (2 / 3)) ^ j) ^ 2 = ((3 / 2 : ℝ) ^ j)⁻¹ := by
      rw [← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num), ← inv_pow, inv_div]
    rw [hsq1, hsq2]
    exact inv_anti₀ (pow_pos (by norm_num) j) hden
  calc ((lam.convergent (j + 1 + cfShift lam)).den : ℝ)⁻¹ *
        Real.log ((lam.convergent (j + 1 + cfShift lam)).den : ℝ)
      ≤ ((lam.convergent (j + 1 + cfShift lam)).den : ℝ)⁻¹ *
          (2 * Real.sqrt ((lam.convergent (j + 1 + cfShift lam)).den : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hpos.le)
    _ = 2 * (Real.sqrt ((lam.convergent (j + 1 + cfShift lam)).den : ℝ))⁻¹ := hmul_eq
    _ ≤ 2 * (Real.sqrt (2 / 3)) ^ j := mul_le_mul_of_nonneg_left hinv_le (by norm_num)

private lemma bruno_tail_summable {lam : ℝ} (hlam : Irrational lam) :
    Summable fun j : ℕ ↦
      ((lam.convergent (j + 1 + cfShift lam)).den : ℝ)⁻¹ *
        Real.log ((lam.convergent (j + 1 + cfShift lam)).den : ℝ) := by
  have hr_lt : Real.sqrt (2 / 3) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (bruno_tail_le_geo hlam)
    ((summable_geometric_of_lt_one (Real.sqrt_nonneg _) hr_lt).mul_left 2)
  have hpos : (0 : ℝ) < ((lam.convergent (j + 1 + cfShift lam)).den : ℝ) := by
    exact_mod_cast (lam.convergent (j + 1 + cfShift lam)).pos
  have h1 : (1 : ℝ) ≤ ((lam.convergent (j + 1 + cfShift lam)).den : ℝ) := by
    exact_mod_cast (lam.convergent (j + 1 + cfShift lam)).pos
  exact mul_nonneg (inv_nonneg.mpr hpos.le) (Real.log_nonneg h1)

/-- For every irrational `λ : ℝ`, `q = (exp(2πi λ))` satisfies the Bruno condition iff the 1D
Bruno function `∑_{j=0}^∞ (1 / q_j) log(q_{j+1})` converges. -/
theorem cor_onedim_brunoFunction_summable_iff {lam : ℝ} (hlam : Irrational lam) :
    IsBrunoDiff (fun _ : Fin 1 ↦ Complex.exp (2 * Real.pi * Complex.I * lam)) ↔
      Summable (brunoFunctionTerm lam) := by
  let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
  let B : ℕ → ℝ := fun j ↦
    (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
      Real.log (1 / omegaDiff q (brunoJumpSeq q j))
  let F : ℕ → ℝ := fun j ↦ brunoFunctionTerm lam (j + cfShift lam)
  let K : ℕ → ℕ := fun j ↦ (lam.convergent (j + cfShift lam)).den
  let A : ℕ → ℝ := fun j ↦ (1 / (K j : ℝ) - 1 / (K (j + 1) : ℝ)) * Real.log 2
  let C : ℕ → ℝ := fun j ↦ (K (j + 1) : ℝ)⁻¹ * Real.log (K (j + 1) : ℝ)
  have hconv := lem_onedim_convergents hlam
  have hnr := isNonResonantDiff_one_of_irrational hlam
  have htend := tendsto_omegaDiff_one_zero lam
  have hk := brunoJumpSeq_isBrunoJumpSeq hnr htend
  have hA_sum : Summable A := by
    refine summable_of_sum_range_le (c := Real.log 2) (fun j ↦ ?_) fun N ↦ ?_
    · have hlt : K j < K (j + 1) := by
        dsimp only [K]; rw [← hconv.1 j, ← hconv.1 (j + 1)]; exact hk.2.1 j.lt_succ_self
      have hpos : (0 : ℝ) < (K j : ℝ) := by exact_mod_cast (lam.convergent (j + cfShift lam)).pos
      exact mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hpos (by exact_mod_cast hlt.le)))
        (Real.log_nonneg (by norm_num))
    · change (∑ j ∈ Finset.range N, (1 / (K j : ℝ) - 1 / (K (j + 1) : ℝ)) * Real.log 2) ≤
        Real.log 2
      rw [← Finset.sum_mul, Finset.sum_range_sub' (fun j : ℕ ↦ 1 / (K j : ℝ)) N]
      have hK0 : (K 0 : ℝ) = 1 := by
        have := hconv.1 0; rw [brunoJumpSeq_zero] at this; exact_mod_cast this.symm
      have hKN_pos : 0 ≤ 1 / (K N : ℝ) := by positivity
      rw [hK0, one_div_one]
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hC_sum : Summable C := by
    simpa only [C, K, Nat.add_right_comm] using bruno_tail_summable hlam
  have hiff_jump : IsBrunoDiff q ↔ Summable B := isBrunoDiff_iff_summable_jumpSeq hnr htend
  have hiff_shift : Summable (brunoFunctionTerm lam) ↔ Summable F :=
    (summable_nat_add_iff (cfShift lam)).symm
  rw [hiff_jump, hiff_shift]
  constructor
  · intro hB
    refine Summable.of_nonneg_of_le (fun j ↦ (bruno_diff_term_bounds hlam j).2.1)
      (fun j ↦ ?_) (hB.add hC_sum)
    have hb := (bruno_diff_term_bounds hlam j).2.2.1
    change F j - C j ≤ B j at hb
    linarith
  · intro hF
    refine Summable.of_nonneg_of_le (fun j ↦ (bruno_diff_term_bounds hlam j).1)
      (fun j ↦ (bruno_diff_term_bounds hlam j).2.2.2) (hF.add hA_sum)

/-- Unconditional partial-sum bound comparing the Bruno series and the shifted Bruno function
for every irrational `λ : ℝ` and every `N : ℕ`. -/
theorem cor_onedim_brunoFunction_partialSum_diff_le {lam : ℝ} (hlam : Irrational lam) (N : ℕ) :
    let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
    |(∑ j ∈ Finset.range N,
        (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
          Real.log (1 / omegaDiff q (brunoJumpSeq q j))) -
      ∑ j ∈ Finset.range N, brunoFunctionTerm lam (j + cfShift lam)| ≤ onedimBrunoDiffBound := by
  let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
  let K : ℕ → ℕ := fun n ↦ (lam.convergent (n + cfShift lam)).den
  let B : ℕ → ℝ := fun j ↦
    (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
      Real.log (1 / omegaDiff q (brunoJumpSeq q j))
  let F : ℕ → ℝ := fun j ↦ brunoFunctionTerm lam (j + cfShift lam)
  let A : ℕ → ℝ := fun j ↦ (1 / (K j : ℝ) - 1 / (K (j + 1) : ℝ)) * Real.log 2
  let C : ℕ → ℝ := fun j ↦ (K (j + 1) : ℝ)⁻¹ * Real.log (K (j + 1) : ℝ)
  have hconv := lem_onedim_convergents hlam
  have hterm_upper : ∑ j ∈ Finset.range N, (B j - F j) ≤ ∑ j ∈ Finset.range N, A j :=
    Finset.sum_le_sum fun j _ ↦ by
      have h := (bruno_diff_term_bounds hlam j).2.2.2; change B j ≤ F j + A j at h; linarith
  have hterm_lower : -(∑ j ∈ Finset.range N, C j) ≤ ∑ j ∈ Finset.range N, (B j - F j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := (bruno_diff_term_bounds hlam j).2.2.1; change F j - C j ≤ B j at h; linarith
  have hA_le : ∑ j ∈ Finset.range N, A j ≤ Real.log 2 := by
    dsimp only [A]
    rw [← Finset.sum_mul, Finset.sum_range_sub' (fun j : ℕ ↦ 1 / (K j : ℝ)) N]
    have hK0 : (K 0 : ℝ) = 1 := by
      have := hconv.1 0; rw [brunoJumpSeq_zero] at this; exact_mod_cast this.symm
    have hKN_nonneg : 0 ≤ 1 / (K N : ℝ) := by positivity
    rw [hK0, one_div_one]
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hC_sum : Summable C := by
    simpa only [C, K, Nat.add_right_comm] using bruno_tail_summable hlam
  have hC_nonneg : ∀ j, 0 ≤ C j := fun j ↦ by
    have hpos : (0 : ℝ) < (K (j + 1) : ℝ) := by
      exact_mod_cast (lam.convergent (j + 1 + cfShift lam)).pos
    have h1 : (1 : ℝ) ≤ (K (j + 1) : ℝ) := by
      exact_mod_cast (lam.convergent (j + 1 + cfShift lam)).pos
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (Real.log_nonneg h1)
  have hC_le_geo : ∀ j, C j ≤ 2 * (Real.sqrt (2 / 3)) ^ j := fun j ↦ by
    simpa only [C, K, Nat.add_right_comm] using bruno_tail_le_geo hlam j
  have hr0 : 0 ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg _
  have hr1 : Real.sqrt (2 / 3) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hgeo_sum : (∑' j : ℕ, 2 * (Real.sqrt (2 / 3)) ^ j) = 2 / (1 - Real.sqrt (2 / 3)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv]
  have hC_le : ∑ j ∈ Finset.range N, C j ≤ 2 / (1 - Real.sqrt (2 / 3)) := by
    have h1 := hC_sum.sum_le_tsum (Finset.range N) (fun j _ ↦ hC_nonneg j)
    have h2 := hC_sum.tsum_le_tsum hC_le_geo ((summable_geometric_of_lt_one hr0 hr1).mul_left 2)
    exact h1.trans (h2.trans_eq hgeo_sum)
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hgeom_nonneg : 0 ≤ 2 / (1 - Real.sqrt (2 / 3)) :=
    div_nonneg (by norm_num) (sub_nonneg.mpr hr1.le)
  change |(∑ j ∈ Finset.range N, B j) - ∑ j ∈ Finset.range N, F j| ≤ onedimBrunoDiffBound
  rw [← Finset.sum_sub_distrib, abs_le, onedimBrunoDiffBound_def]
  exact ⟨by linarith, by linarith⟩

/-- Corollary (`\label{eqdefBrfcn}`, `L1877–1922`): for every Bruno irrational `λ : ℝ`, the
difference between `ℬ(q)` and the 1D Bruno function `brunoFunction λ` is bounded by the
universal constant `onedimBrunoDiffBound`. -/
theorem cor_onedim_brunoFunction_diff_le {lam : ℝ} (hlam : Irrational lam)
    (hbr : IsBrunoDiff (fun _ : Fin 1 ↦ Complex.exp (2 * Real.pi * Complex.I * lam))) :
    |brunoSeriesDiff (fun _ : Fin 1 ↦ Complex.exp (2 * Real.pi * Complex.I * lam)) -
      brunoFunction lam| ≤ onedimBrunoDiffBound := by
  let q : Fin 1 → ℂ := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * lam)
  let B : ℕ → ℝ := fun j ↦
    (1 / (brunoJumpSeq q j : ℝ) - 1 / (brunoJumpSeq q (j + 1) : ℝ)) *
      Real.log (1 / omegaDiff q (brunoJumpSeq q j))
  let F : ℕ → ℝ := fun j ↦ brunoFunctionTerm lam (j + cfShift lam)
  have hnr := isNonResonantDiff_one_of_irrational hlam
  have htend := tendsto_omegaDiff_one_zero lam
  have hsum_B : Summable B := (isBrunoDiff_iff_summable_jumpSeq hnr htend).mp hbr
  have hsum_F : Summable F :=
    (summable_nat_add_iff (cfShift lam)).mpr ((cor_onedim_brunoFunction_summable_iff hlam).mp hbr)
  have hB_eq : brunoSeriesDiff q = ∑' j, B j := brunoSeriesDiff_eq_tsum_jumpSeq hnr htend
  have hF_eq : brunoFunction lam = ∑' j, F j := brunoFunction_eq_tsum_cfShift hlam
  have htend_diff : Filter.Tendsto
      (fun N : ℕ ↦ |(∑ j ∈ Finset.range N, B j) - ∑ j ∈ Finset.range N, F j|)
      Filter.atTop (nhds |brunoSeriesDiff q - brunoFunction lam|) := by
    rw [hB_eq, hF_eq]
    exact (hsum_B.hasSum.tendsto_sum_nat.sub hsum_F.hasSum.tendsto_sum_nat).abs
  exact le_of_tendsto htend_diff
    (Filter.Eventually.of_forall (cor_onedim_brunoFunction_partialSum_diff_le hlam))

end

end Papers.arxiv_2507_13216
