module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2502_16355.MomentSystem

/-!
# One-Dimensional Moment-Matching Bias Distributions

This module formalizes Lemma `\label{lem:one-dim-dist}` from Section 3.2
of Deeparnab Chakrabarty, Xi Chen, Simeon Ristic, C. Seshadhri, and Erik Waingarten, *Monotonicity
Testing of High-Dimensional Distributions with Subcube Conditioning* (`arXiv:2502.16355v1`),
constructing the one-dimensional integer bias distributions used in the monotonicity testing
query-complexity lower bound under standard Lean axioms.

Building on the Vandermonde moment-system vector `momentSystemVec` and uniform $\ell_1$-norm bound
`momentSystemL1Bound` from `Papers.arxiv_2502_16355.MomentSystem`, we define shifted weights
$u_0 = 1$ and $u_{i + 1} = -z_{i + 1} / (i + 1)^3$ (`momentShiftedVec`), construct both
finite-index probability mass functions (`biasYesIdxPMF`, `biasNoIdxPMF` with value map
`biasIdxVal`) on $\mathrm{Fin}\,(\ell + 2)$ and pushforward distributions (`biasYesPMF`,
`biasNoPMF`) on $\mathbb{Z}$, and prove support bounds, a universal lower bound on the probability
of $-1$, exact moment matching for all $0 \le k \le \ell$, and polynomial expectation equality for
every $P \in \mathbb{R}[X]$ with $\mathrm{natDegree}\,P \le \ell$
(`sum_biasYesIdxPMF_eval_mul_eq_biasNoIdxPMF`).

## Main declarations

- `momentShiftedVec`, `sum_momentShiftedVec_mul_pow_eq_zero`, `momentShiftedNorm`,
  `momentShiftedNorm_le_l1Bound`: shifted moment-matching weights and uniform $\ell_1$-norm bound.
- `biasIdxVal`, `biasYesIdxPMF`, `biasNoIdxPMF`, `biasNegProbLowerBound`,
  `biasNegProbLowerBound_lt_toProbDist_biasNoIdxPMF_zero`: finite-index integer value map,
  nonnegative-bias and negative-bias probability mass functions on $\mathrm{Fin}\,(\ell + 2)$, and
  universal lower bound at index $0$ (value $-1$).
- `sum_biasYesIdxPMF_moment_eq_biasNoIdxPMF`, `sum_biasYesIdxPMF_eval_mul_eq_biasNoIdxPMF`:
  power-moment equality for $k \le \ell$ and expectation equality for degree-$\le \ell$ polynomials
  evaluated on scaled bias values.
- `biasYesPMF`, `biasNoPMF`, `support_biasYesPMF_subset`, `support_biasNoPMF_subset`,
  `biasNegProbLowerBound_lt_toReal_biasNoPMF_neg_one`, `tsum_biasYesPMF_moment_eq_biasNoPMF`,
  `sum_biasYesPMF_moment_eq_biasNoPMF`, `exists_one_dim_bias_pmf`: pushforward distributions on
  $\mathbb{Z}$ witnessing Lemma `\label{lem:one-dim-dist}`.

## Source correspondence

Source file: `lower-bound.tex` (`arXiv:2502.16355v1`):

- Lemma `\label{lem:one-dim-dist}`: `momentShiftedVec`, `sum_momentShiftedVec_mul_pow_eq_zero`,
  `momentShiftedNorm`, `one_le_momentShiftedNorm`, `momentShiftedNorm_pos`,
  `momentShiftedNorm_le_l1Bound`, `biasIdxVal`, `strictMono_biasIdxVal`, `biasIdxVal_injective`,
  `biasYesIdxPMF`, `biasNoIdxPMF`, `biasNegProbLowerBound`, `biasNegProbLowerBound_pos`,
  `biasNegProbLowerBound_lt_toProbDist_biasNoIdxPMF_zero`,
  `sum_biasYesIdxPMF_moment_eq_biasNoIdxPMF`, `sum_biasYesIdxPMF_eval_mul_eq_biasNoIdxPMF`,
  `biasYesPMF`, `biasNoPMF`, `support_biasYesPMF_subset`, `support_biasNoPMF_subset`,
  `biasNegProbLowerBound_lt_toReal_biasNoPMF_neg_one`, `summable_biasYesPMF_moment`,
  `summable_biasNoPMF_moment`, `tsum_biasYesPMF_moment_eq_biasNoPMF`,
  `sum_biasYesPMF_moment_eq_biasNoPMF`, `exists_one_dim_bias_pmf`.

## Formalization notes

Lemma `\label{lem:one-dim-dist}` holds verbatim in `arXiv:2502.16355v1`. In the proof sketch of
Lemma `\label{lem:one-dim-dist}` (`lower-bound.tex`, lines 103--111), negative coordinates
$i \in N$ take mass $-z_i / \|z\|_1$, and scaling $u_i = -z_i / \alpha_i$ for
$i \in \{1, \dots, \ell\}$ (with residual mass at $0$) extends moment matching from degree
$\ell - 1$ through degree $\ell$.
-/

public section

open scoped BigOperators ENNReal Finset Polynomial

namespace Papers.arxiv_2502_16355

open ProbabilityTheory

section OneDimBiasDistributions

/-- Shifted moment-matching weights $u \in \mathbb{R}^{\ell + 1}$ defined by $u_0 = 1$ and
$u_{i + 1} = - z_{i + 1} / (i + 1)^3$ for $i \in \mathrm{Fin}\,\ell$. -/
noncomputable def momentShiftedVec (ℓ : ℕ) : Fin (ℓ + 1) → ℝ :=
  Fin.cases 1 fun i ↦ - momentSystemVec ℓ i.succ / ((i.1 + 1 : ℝ) ^ 3)

/-- Unfolding formula for `momentShiftedVec`. -/
lemma momentShiftedVec_def (ℓ : ℕ) :
    momentShiftedVec ℓ = Fin.cases 1 fun i ↦ - momentSystemVec ℓ i.succ / ((i.1 + 1 : ℝ) ^ 3) := by
  rfl

@[simp, grind =] lemma momentShiftedVec_zero (ℓ : ℕ) : momentShiftedVec ℓ 0 = 1 := by rfl
@[simp, grind =] lemma momentShiftedVec_succ (ℓ : ℕ) (i : Fin ℓ) :
    momentShiftedVec ℓ i.succ = - momentSystemVec ℓ i.succ / ((i.1 + 1 : ℝ) ^ 3) := by rfl

/-- For every $1 \le k \le \ell$, `momentShiftedVec ℓ` annihilates the $k$-th power moment row on
$-1$ and $(i + 1)^3$ ($i \in \mathrm{Fin}\,\ell$). -/
theorem sum_momentShiftedVec_mul_pow_eq_zero {ℓ k : ℕ} (hk1 : 1 ≤ k) (hkℓ : k ≤ ℓ) :
    (-1 : ℝ) ^ k * momentShiftedVec ℓ 0 +
      ∑ i : Fin ℓ, (((i : ℕ) + 1 : ℝ) ^ 3) ^ k * momentShiftedVec ℓ i.succ = 0 := by
  let r : Fin ℓ := ⟨k - 1, by omega⟩
  have hrow := congr_fun (momentSystemMatrix_mulVec_momentSystemVec ℓ) r.succ
  rw [Pi.single_eq_of_ne (Fin.succ_ne_zero r)] at hrow
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, momentSystemMatrix_succ_zero,
    momentSystemVec_zero, mul_one, momentSystemMatrix_succ_succ] at hrow
  rw [show k = (r : ℕ) + 1 by dsimp [r]; omega, pow_succ (-1 : ℝ), momentShiftedVec_zero]
  have hterms :
      (∑ i : Fin ℓ, (((i : ℕ) + 1 : ℝ) ^ 3) ^ ((r : ℕ) + 1) * momentShiftedVec ℓ i.succ) =
        - ∑ i : Fin ℓ, (((i : ℕ) + 1 : ℝ) ^ 3) ^ (r : ℕ) * momentSystemVec ℓ i.succ := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcube_ne : (((i : ℕ) + 1 : ℝ) ^ 3) ≠ 0 := by positivity
    rw [pow_succ, momentShiftedVec_succ]; field_simp [hcube_ne]
  rw [hterms]; linarith

/-- Total $\ell_1$-mass $\sum_{\mathrm{idx}} |u_{\mathrm{idx}}|$ of `momentShiftedVec ℓ`. -/
noncomputable def momentShiftedNorm (ℓ : ℕ) : ℝ := ∑ idx : Fin (ℓ + 1), |momentShiftedVec ℓ idx|

/-- Unfolding formula for `momentShiftedNorm`. -/
lemma momentShiftedNorm_def (ℓ : ℕ) :
    momentShiftedNorm ℓ = ∑ idx : Fin (ℓ + 1), |momentShiftedVec ℓ idx| := by rfl

/-- `momentShiftedNorm ℓ` is at least $1$. -/
lemma one_le_momentShiftedNorm (ℓ : ℕ) : 1 ≤ momentShiftedNorm ℓ := by
  rw [momentShiftedNorm_def, Fin.sum_univ_succ, momentShiftedVec_zero, abs_one]
  have h0 : 0 ≤ ∑ i : Fin ℓ, |momentShiftedVec ℓ i.succ| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

/-- `momentShiftedNorm ℓ` is strictly positive. -/
lemma momentShiftedNorm_pos (ℓ : ℕ) : 0 < momentShiftedNorm ℓ :=
  lt_of_lt_of_le zero_lt_one (one_le_momentShiftedNorm ℓ)

/-- `momentShiftedNorm ℓ` is bounded above by `momentSystemL1Bound`. -/
lemma momentShiftedNorm_le_l1Bound (ℓ : ℕ) : momentShiftedNorm ℓ ≤ momentSystemL1Bound := by
  refine (Finset.sum_le_sum fun idx _ ↦ ?_).trans (sum_abs_momentSystemVec_le ℓ)
  refine Fin.cases (by simp) (fun i ↦ ?_) idx
  rw [momentShiftedVec_succ, abs_div, abs_neg]
  have h1 : (1 : ℝ) ≤ ((i.1 + 1 : ℝ) ^ 3) :=
    one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (i.1 : ℝ) from Nat.cast_nonneg _])
  rw [abs_of_pos (lt_of_lt_of_le zero_lt_one h1)]; exact div_le_self (abs_nonneg _) h1

private lemma sum_fin_add_two (ℓ : ℕ) (f : Fin (ℓ + 2) → ℝ) :
    (∑ idx : Fin (ℓ + 2), f idx) =
      f 0 + f (Fin.succ (0 : Fin (ℓ + 1))) + ∑ j : Fin ℓ, f j.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; ring

/-- Finite-index integer value map on $\mathrm{Fin}\,(\ell + 2)$ sending $0 \mapsto -1$,
$1 \mapsto 0$, and $j + 2 \mapsto (j + 1)^3$ ($j \in \mathrm{Fin}\,\ell$). -/
def biasIdxVal (ℓ : ℕ) (idx : Fin (ℓ + 2)) : ℤ := ((idx : ℕ) - 1 : ℤ) ^ 3

/-- Unfolding formula for `biasIdxVal`. -/
lemma biasIdxVal_def (ℓ : ℕ) (idx : Fin (ℓ + 2)) :
    biasIdxVal ℓ idx = ((idx : ℕ) - 1 : ℤ) ^ 3 := by rfl

@[simp, grind =] lemma biasIdxVal_zero (ℓ : ℕ) : biasIdxVal ℓ 0 = -1 := by simp [biasIdxVal]
@[simp, grind =] lemma biasIdxVal_one (ℓ : ℕ) : biasIdxVal ℓ 1 = 0 := by simp [biasIdxVal]
@[simp, grind =] lemma biasIdxVal_succ_succ (ℓ : ℕ) (j : Fin ℓ) :
    biasIdxVal ℓ j.succ.succ = ((j : ℤ) + 1) ^ 3 := by simp [biasIdxVal]

private lemma strictMono_int_cube : StrictMono fun x : ℤ ↦ x ^ 3 := by
  intro x y hxy
  have h1 : 1 ≤ y - x := by omega
  have hsq : 1 ≤ x ^ 2 + y ^ 2 := by
    rcases (by omega : x ≠ 0 ∨ y ≠ 0) with hx | hy
    · have hp := sq_pos_of_ne_zero hx; have hy0 := sq_nonneg y; omega
    · have hp := sq_pos_of_ne_zero hy; have hx0 := sq_nonneg x; omega
  have h3 : 1 ≤ (y - x) * (x ^ 2 + x * y + y ^ 2) :=
    mul_le_mul h1 (by nlinarith [sq_nonneg (x + y)]) zero_le_one (by omega)
  linarith [show y ^ 3 - x ^ 3 = (y - x) * (x ^ 2 + x * y + y ^ 2) by ring]

/-- `biasIdxVal ℓ` is strictly monotone on $\mathrm{Fin}\,(\ell + 2)$. -/
theorem strictMono_biasIdxVal (ℓ : ℕ) : StrictMono (biasIdxVal ℓ) := fun a b hab ↦
  strictMono_int_cube (by have h : (a : ℕ) < (b : ℕ) := hab; omega)

/-- `biasIdxVal ℓ` is injective. -/
theorem biasIdxVal_injective (ℓ : ℕ) : Function.Injective (biasIdxVal ℓ) :=
  (strictMono_biasIdxVal ℓ).injective

@[simp, grind =] lemma biasIdxVal_eq_neg_one_iff (ℓ : ℕ) (idx : Fin (ℓ + 2)) :
    biasIdxVal ℓ idx = -1 ↔ idx = 0 :=
  ⟨fun h ↦ biasIdxVal_injective ℓ (h.trans (biasIdxVal_zero ℓ).symm),
    fun h ↦ h ▸ biasIdxVal_zero ℓ⟩

/-- Every nonzero index in $\mathrm{Fin}\,(\ell + 2)$ has nonnegative value under `biasIdxVal ℓ`. -/
lemma biasIdxVal_nonneg_of_ne_zero {ℓ : ℕ} {idx : Fin (ℓ + 2)} (hidx : idx ≠ 0) :
    0 ≤ biasIdxVal ℓ idx :=
  pow_nonneg (by have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hidx); omega) 3

/-- Every value of `biasIdxVal ℓ` is at least $-1$. -/
lemma neg_one_le_biasIdxVal (ℓ : ℕ) (idx : Fin (ℓ + 2)) : -1 ≤ biasIdxVal ℓ idx := by
  rw [← biasIdxVal_zero ℓ]; exact (strictMono_biasIdxVal ℓ).monotone (Fin.zero_le idx)

/-- Every value of `biasIdxVal ℓ` is at most $\ell^3$. -/
lemma biasIdxVal_le_cube (ℓ : ℕ) (idx : Fin (ℓ + 2)) : biasIdxVal ℓ idx ≤ (ℓ : ℤ) ^ 3 :=
  strictMono_int_cube.monotone (by have h := idx.isLt; omega)

/-- Every value of `biasIdxVal ℓ` belongs to $\{-1, 0\} \cup [1, \ell^3]$. -/
lemma biasIdxVal_mem_noSupport (ℓ : ℕ) (idx : Fin (ℓ + 2)) :
    biasIdxVal ℓ idx ∈ ({-1, 0} : Set ℤ) ∪ Set.Icc 1 ((ℓ : ℤ) ^ 3) := by
  rcases eq_or_ne (idx : ℕ) 0 with h0 | h0
  · exact Or.inl (by rw [show idx = 0 from Fin.ext h0]; simp)
  · rcases eq_or_ne (idx : ℕ) 1 with h1 | h1
    · exact Or.inl (by rw [show idx = 1 from Fin.ext (by simp [h1])]; simp)
    · exact Or.inr ⟨one_le_pow₀ (by omega), biasIdxVal_le_cube ℓ idx⟩

/-- For every nonzero index $\mathrm{idx} \ne 0$, `biasIdxVal ℓ idx` belongs to
$\{0\} \cup [1, \ell^3]$. -/
lemma biasIdxVal_mem_yesSupport_of_ne_zero {ℓ : ℕ} {idx : Fin (ℓ + 2)} (hidx : idx ≠ 0) :
    biasIdxVal ℓ idx ∈ ({0} : Set ℤ) ∪ Set.Icc 1 ((ℓ : ℤ) ^ 3) := by
  have hpos : 1 ≤ (idx : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hidx)
  rcases eq_or_lt_of_le hpos with h1 | h2
  · exact Or.inl (by rw [show idx = 1 from Fin.ext (by simp [← h1]), biasIdxVal_one]; rfl)
  · exact Or.inr ⟨one_le_pow₀ (by omega), biasIdxVal_le_cube ℓ idx⟩

private noncomputable def biasSplitWeights (ℓ : ℕ) (s c : ℝ) : Fin (ℓ + 2) → ℝ :=
  Fin.cases (c / momentShiftedNorm ℓ) <| Fin.cases
    (1 - (c / momentShiftedNorm ℓ +
      ∑ j : Fin ℓ, max (s * momentShiftedVec ℓ j.succ) 0 / momentShiftedNorm ℓ))
    (fun j ↦ max (s * momentShiftedVec ℓ j.succ) 0 / momentShiftedNorm ℓ)

private lemma isProbDist_biasSplitWeights (ℓ : ℕ) {s c : ℝ} (hs : |s| = 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) : IsProbDist (biasSplitWeights ℓ s c) := by
  have hS : 0 < momentShiftedNorm ℓ := momentShiftedNorm_pos ℓ
  rw [isProbDist_iff]
  refine ⟨fun idx ↦ ?_, ?_⟩
  · induction idx using Fin.cases with
    | zero => exact div_nonneg hc0 hS.le
    | succ k =>
      induction k using Fin.cases with
      | zero =>
        change 0 ≤ 1 - (c / momentShiftedNorm ℓ +
          ∑ j : Fin ℓ, max (s * momentShiftedVec ℓ j.succ) 0 / momentShiftedNorm ℓ)
        rw [sub_nonneg, ← Finset.sum_div, ← add_div, div_le_one hS, momentShiftedNorm_def,
          Fin.sum_univ_succ, momentShiftedVec_zero, abs_one]
        have hle : (∑ j : Fin ℓ, max (s * momentShiftedVec ℓ j.succ) 0) ≤
            ∑ j : Fin ℓ, |momentShiftedVec ℓ j.succ| := Finset.sum_le_sum fun j _ ↦ by
          refine max_le ?_ (abs_nonneg _)
          calc s * momentShiftedVec ℓ j.succ ≤ |s * momentShiftedVec ℓ j.succ| := le_abs_self _
            _ = |momentShiftedVec ℓ j.succ| := by rw [abs_mul, hs, one_mul]
        linarith
      | succ j => exact div_nonneg (le_max_right _ _) hS.le
  · rw [sum_fin_add_two]
    have h0 : biasSplitWeights ℓ s c 0 = c / momentShiftedNorm ℓ := rfl
    have h1 : biasSplitWeights ℓ s c (Fin.succ (0 : Fin (ℓ + 1))) = 1 - (c / momentShiftedNorm ℓ +
        ∑ j : Fin ℓ, max (s * momentShiftedVec ℓ j.succ) 0 / momentShiftedNorm ℓ) := rfl
    have h2 : ∀ j : Fin ℓ, biasSplitWeights ℓ s c j.succ.succ =
        max (s * momentShiftedVec ℓ j.succ) 0 / momentShiftedNorm ℓ := fun _ ↦ rfl
    simp_rw [h0, h1, h2]; ring

/-- Finite-index probability mass function on $\mathrm{Fin}\,(\ell + 2)$ representing the
nonnegative-bias one-dimensional moment-matching distribution $\mathcal{A}$. -/
noncomputable def biasYesIdxPMF (ℓ : ℕ) : PMF (Fin (ℓ + 2)) :=
  (isProbDist_biasSplitWeights ℓ (s := -1) (c := 0) (by norm_num) le_rfl zero_le_one).toPMF

@[grind =] lemma toReal_biasYesIdxPMF_zero (ℓ : ℕ) : (biasYesIdxPMF ℓ 0).toReal = 0 := by
  rw [biasYesIdxPMF, IsProbDist.toReal_toPMF_apply]; exact zero_div _

/-- `biasYesIdxPMF ℓ` assigns zero probability to index $0$ (value $-1$). -/
lemma toProbDist_biasYesIdxPMF_zero (ℓ : ℕ) : (biasYesIdxPMF ℓ).toProbDist 0 = 0 :=
  toReal_biasYesIdxPMF_zero ℓ

@[simp, grind =] lemma biasYesIdxPMF_zero (ℓ : ℕ) : biasYesIdxPMF ℓ 0 = 0 := by
  rw [biasYesIdxPMF, IsProbDist.toPMF_apply]
  change ENNReal.ofReal (0 / momentShiftedNorm ℓ) = 0; simp

/-- Every index in the support of `biasYesIdxPMF ℓ` has nonnegative integer value. -/
lemma biasIdxVal_nonneg_of_mem_support_biasYesIdxPMF {ℓ : ℕ} {idx : Fin (ℓ + 2)}
    (h : idx ∈ (biasYesIdxPMF ℓ).support) : 0 ≤ biasIdxVal ℓ idx :=
  biasIdxVal_nonneg_of_ne_zero fun h0 ↦ (PMF.mem_support_iff _ _).mp h (h0 ▸ biasYesIdxPMF_zero ℓ)

/-- Every index in the support of `biasYesIdxPMF ℓ` maps into $\{0\} \cup [1, \ell^3]$. -/
lemma biasIdxVal_mem_of_mem_support_biasYesIdxPMF {ℓ : ℕ} {idx : Fin (ℓ + 2)}
    (h : idx ∈ (biasYesIdxPMF ℓ).support) :
    biasIdxVal ℓ idx ∈ ({0} : Set ℤ) ∪ Set.Icc 1 ((ℓ : ℤ) ^ 3) :=
  biasIdxVal_mem_yesSupport_of_ne_zero
    fun h0 ↦ (PMF.mem_support_iff _ _).mp h (h0 ▸ biasYesIdxPMF_zero ℓ)

/-- Finite-index probability mass function on $\mathrm{Fin}\,(\ell + 2)$ representing the
negative-bias one-dimensional moment-matching distribution $\mathcal{B}$. -/
noncomputable def biasNoIdxPMF (ℓ : ℕ) : PMF (Fin (ℓ + 2)) :=
  (isProbDist_biasSplitWeights ℓ (s := 1) (c := 1) (by norm_num) zero_le_one le_rfl).toPMF

@[simp, grind =] lemma toReal_biasNoIdxPMF_zero (ℓ : ℕ) :
    (biasNoIdxPMF ℓ 0).toReal = 1 / momentShiftedNorm ℓ := by
  rw [biasNoIdxPMF, IsProbDist.toReal_toPMF_apply]; rfl

/-- Universal positive constant $c_0 = 1 / (1 + (1 + 24 e^2))$ strictly lower-bounding the
probability of $-1$ under `biasNoIdxPMF ℓ` across all $\ell \in \mathbb{N}$. -/
noncomputable def biasNegProbLowerBound : ℝ := 1 / (1 + momentSystemL1Bound)

/-- Unfolding formula for `biasNegProbLowerBound`. -/
lemma biasNegProbLowerBound_def : biasNegProbLowerBound = 1 / (1 + momentSystemL1Bound) := by rfl

/-- `biasNegProbLowerBound` is strictly positive. -/
lemma biasNegProbLowerBound_pos : 0 < biasNegProbLowerBound := by
  rw [biasNegProbLowerBound_def]; have h1 := one_le_momentSystemL1Bound; positivity

/-- For every $\ell \in \mathbb{N}$, the probability assigned to index $0$ (value $-1$) by
`biasNoIdxPMF ℓ` strictly exceeds `biasNegProbLowerBound`. -/
theorem biasNegProbLowerBound_lt_toProbDist_biasNoIdxPMF_zero (ℓ : ℕ) :
    biasNegProbLowerBound < (biasNoIdxPMF ℓ).toProbDist 0 := by
  rw [PMF.toProbDist_apply, toReal_biasNoIdxPMF_zero, biasNegProbLowerBound_def]
  exact one_div_lt_one_div_of_lt (momentShiftedNorm_pos ℓ)
    (by linarith [momentShiftedNorm_le_l1Bound ℓ])

/-- Finite-index moment equality: for every $\ell \in \mathbb{N}$ and every $k \le \ell$, the $k$-th
moments of `biasIdxVal ℓ` under `biasYesIdxPMF ℓ` and `biasNoIdxPMF ℓ` coincide. -/
theorem sum_biasYesIdxPMF_moment_eq_biasNoIdxPMF {ℓ k : ℕ} (hk : k ≤ ℓ) :
    (∑ idx : Fin (ℓ + 2), (biasYesIdxPMF ℓ).toProbDist idx * (biasIdxVal ℓ idx : ℝ) ^ k) =
      ∑ idx : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist idx * (biasIdxVal ℓ idx : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [pow_zero, mul_one]
    rw [(biasYesIdxPMF ℓ).isProbDist_toProbDist.sum_eq_one,
      (biasNoIdxPMF ℓ).isProbDist_toProbDist.sum_eq_one]
  · rw [biasYesIdxPMF, biasNoIdxPMF, IsProbDist.toProbDist_toPMF, IsProbDist.toProbDist_toPMF,
      sum_fin_add_two, sum_fin_add_two]
    simp only [Fin.succ_zero_eq_one, biasIdxVal_zero, Int.cast_neg, Int.cast_one, biasIdxVal_one,
      Int.cast_zero, zero_pow hk1.ne', mul_zero, add_zero, biasIdxVal_succ_succ, Int.cast_pow,
      Int.cast_add, Int.cast_natCast]
    change (0 / momentShiftedNorm ℓ) * (-1 : ℝ) ^ k +
          (∑ j : Fin ℓ, max ((-1 : ℝ) * momentShiftedVec ℓ j.succ) 0 /
            momentShiftedNorm ℓ * (((j : ℕ) + 1 : ℝ) ^ 3) ^ k) =
        1 / momentShiftedNorm ℓ * (-1 : ℝ) ^ k +
          ∑ j : Fin ℓ, max (1 * momentShiftedVec ℓ j.succ) 0 /
            momentShiftedNorm ℓ * (((j : ℕ) + 1 : ℝ) ^ 3) ^ k
    symm; rw [zero_div, zero_mul, zero_add, ← sub_eq_zero]
    have hdiff : 1 / momentShiftedNorm ℓ * (-1 : ℝ) ^ k +
          (∑ j : Fin ℓ, max (1 * momentShiftedVec ℓ j.succ) 0 / momentShiftedNorm ℓ *
              (((j : ℕ) + 1 : ℝ) ^ 3) ^ k) -
          (∑ j : Fin ℓ, max ((-1 : ℝ) * momentShiftedVec ℓ j.succ) 0 /
              momentShiftedNorm ℓ * (((j : ℕ) + 1 : ℝ) ^ 3) ^ k) =
        (1 / momentShiftedNorm ℓ) * ((-1 : ℝ) ^ k * momentShiftedVec ℓ 0 +
            ∑ j : Fin ℓ, (((j : ℕ) + 1 : ℝ) ^ 3) ^ k * momentShiftedVec ℓ j.succ) := by
      rw [momentShiftedVec_zero, mul_one, mul_add,
        mul_comm (1 / momentShiftedNorm ℓ) ((-1 : ℝ) ^ k), add_sub_assoc, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_mul, neg_one_mul]
      have hmax : max (momentShiftedVec ℓ j.succ) 0 - max (- momentShiftedVec ℓ j.succ) 0 =
          momentShiftedVec ℓ j.succ := by
        rcases le_total 0 (momentShiftedVec ℓ j.succ) with h | h
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
      calc max (momentShiftedVec ℓ j.succ) 0 / momentShiftedNorm ℓ * (((j : ℕ) + 1 : ℝ) ^ 3) ^ k -
            max (- momentShiftedVec ℓ j.succ) 0 / momentShiftedNorm ℓ * (((j : ℕ) + 1 : ℝ) ^ 3) ^ k
        = (max (momentShiftedVec ℓ j.succ) 0 - max (- momentShiftedVec ℓ j.succ) 0) /
            momentShiftedNorm ℓ * (((j : ℕ) + 1 : ℝ) ^ 3) ^ k := by ring
        _ = 1 / momentShiftedNorm ℓ *
              ((((j : ℕ) + 1 : ℝ) ^ 3) ^ k * momentShiftedVec ℓ j.succ) := by
          rw [hmax]; ring
    rw [hdiff, sum_momentShiftedVec_mul_pow_eq_zero hk1 hk, mul_zero]

/-- Polynomial expectation equality on $\mathrm{Fin}\,(\ell + 2)$: for every $P \in \mathbb{R}[X]$
with `P.natDegree ≤ ℓ` and every scaling $s \in \mathbb{R}$, the expectations of
$P(s \cdot \mathrm{biasIdxVal}\,\ell\,\mathrm{idx})$ under `biasYesIdxPMF ℓ` and `biasNoIdxPMF ℓ`
are equal. -/
theorem sum_biasYesIdxPMF_eval_mul_eq_biasNoIdxPMF {ℓ : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ ℓ)
    (s : ℝ) :
    (∑ idx : Fin (ℓ + 2),
        (biasYesIdxPMF ℓ).toProbDist idx * P.eval (s * (biasIdxVal ℓ idx : ℝ))) =
      ∑ idx : Fin (ℓ + 2),
        (biasNoIdxPMF ℓ).toProbDist idx * P.eval (s * (biasIdxVal ℓ idx : ℝ)) := by
  have heval : ∀ x : ℝ,
      P.eval (s * x) = ∑ k ∈ Finset.range (ℓ + 1), (P.coeff k * s ^ k) * x ^ k := fun x ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
  simp_rw [heval, Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkℓ : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hlin : ∀ Q : PMF (Fin (ℓ + 2)),
      (∑ idx : Fin (ℓ + 2), Q.toProbDist idx * (P.coeff k * s ^ k * (biasIdxVal ℓ idx : ℝ) ^ k)) =
        (P.coeff k * s ^ k) *
          ∑ idx : Fin (ℓ + 2), Q.toProbDist idx * (biasIdxVal ℓ idx : ℝ) ^ k := fun Q ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, hlin, sum_biasYesIdxPMF_moment_eq_biasNoIdxPMF hkℓ]

/-- Pushforward probability mass function on $\mathbb{Z}$ for the nonnegative-bias distribution
$\mathcal{A}$. -/
noncomputable def biasYesPMF (ℓ : ℕ) : PMF ℤ := (biasYesIdxPMF ℓ).map (biasIdxVal ℓ)

/-- Unfolding formula for `biasYesPMF`. -/
lemma biasYesPMF_def (ℓ : ℕ) : biasYesPMF ℓ = (biasYesIdxPMF ℓ).map (biasIdxVal ℓ) := by rfl

/-- Pushforward probability mass function on $\mathbb{Z}$ for the negative-bias distribution
$\mathcal{B}$. -/
noncomputable def biasNoPMF (ℓ : ℕ) : PMF ℤ := (biasNoIdxPMF ℓ).map (biasIdxVal ℓ)

/-- Unfolding formula for `biasNoPMF`. -/
lemma biasNoPMF_def (ℓ : ℕ) : biasNoPMF ℓ = (biasNoIdxPMF ℓ).map (biasIdxVal ℓ) := by rfl

private lemma map_biasIdxVal_apply (ℓ : ℕ) (P : PMF (Fin (ℓ + 2))) (idx : Fin (ℓ + 2)) :
    (P.map (biasIdxVal ℓ)) (biasIdxVal ℓ idx) = P idx := by
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single idx (fun idx' _ hne ↦ ?_) (by simp)]
  · simp
  · split_ifs with h
    · exact absurd (biasIdxVal_injective ℓ h).symm hne
    · rfl

private lemma map_biasIdxVal_apply_of_notMem_range {ℓ : ℕ} (P : PMF (Fin (ℓ + 2))) {z : ℤ}
    (hz : z ∉ Set.range (biasIdxVal ℓ)) : (P.map (biasIdxVal ℓ)) z = 0 := by
  rw [PMF.map_apply, tsum_fintype]; refine Finset.sum_eq_zero fun idx _ ↦ ?_
  split_ifs with h
  · exact absurd ⟨idx, h.symm⟩ hz
  · rfl

@[simp, grind =] lemma biasYesPMF_apply_biasIdxVal (ℓ : ℕ) (idx : Fin (ℓ + 2)) :
    biasYesPMF ℓ (biasIdxVal ℓ idx) = biasYesIdxPMF ℓ idx :=
  map_biasIdxVal_apply ℓ (biasYesIdxPMF ℓ) idx

@[simp, grind =] lemma biasNoPMF_apply_biasIdxVal (ℓ : ℕ) (idx : Fin (ℓ + 2)) :
    biasNoPMF ℓ (biasIdxVal ℓ idx) = biasNoIdxPMF ℓ idx :=
  map_biasIdxVal_apply ℓ (biasNoIdxPMF ℓ) idx

@[simp, grind =] lemma biasYesPMF_neg_one (ℓ : ℕ) : biasYesPMF ℓ (-1) = 0 := by
  rw [← biasIdxVal_zero ℓ, biasYesPMF_apply_biasIdxVal, biasYesIdxPMF_zero]

/-- `biasYesPMF ℓ` is supported in $\{0\} \cup [1, \ell^3]$. -/
theorem support_biasYesPMF_subset (ℓ : ℕ) :
    (biasYesPMF ℓ).support ⊆ ({0} : Set ℤ) ∪ Set.Icc 1 ((ℓ : ℤ) ^ 3) := by
  rw [biasYesPMF_def, PMF.support_map]; rintro _ ⟨idx, hidx, rfl⟩
  exact biasIdxVal_mem_of_mem_support_biasYesIdxPMF hidx

/-- `biasNoPMF ℓ` is supported in $\{-1, 0\} \cup [1, \ell^3]$. -/
theorem support_biasNoPMF_subset (ℓ : ℕ) :
    (biasNoPMF ℓ).support ⊆ ({-1, 0} : Set ℤ) ∪ Set.Icc 1 ((ℓ : ℤ) ^ 3) := by
  rw [biasNoPMF_def, PMF.support_map]; rintro _ ⟨idx, _, rfl⟩
  exact biasIdxVal_mem_noSupport ℓ idx

/-- For every $\ell \in \mathbb{N}$, the probability of $-1$ under `biasNoPMF ℓ` strictly exceeds
`biasNegProbLowerBound`. -/
theorem biasNegProbLowerBound_lt_toReal_biasNoPMF_neg_one (ℓ : ℕ) :
    biasNegProbLowerBound < (biasNoPMF ℓ (-1)).toReal := by
  rw [← biasIdxVal_zero ℓ, biasNoPMF_apply_biasIdxVal, ← PMF.toProbDist_apply]
  exact biasNegProbLowerBound_lt_toProbDist_biasNoIdxPMF_zero ℓ

private lemma tsum_map_biasIdxVal_toReal_mul (ℓ : ℕ) (P : PMF (Fin (ℓ + 2))) (g : ℤ → ℝ) :
    Summable (fun z : ℤ ↦ ((P.map (biasIdxVal ℓ)) z).toReal * g z) ∧
      (∑' z : ℤ, ((P.map (biasIdxVal ℓ)) z).toReal * g z) =
        ∑ idx : Fin (ℓ + 2), P.toProbDist idx * g (biasIdxVal ℓ idx) := by
  have hzero : ∀ z ∉ Finset.univ.image (biasIdxVal ℓ),
      ((P.map (biasIdxVal ℓ)) z).toReal * g z = 0 := fun z hz ↦ by
    have hz' : z ∉ Set.range (biasIdxVal ℓ) := fun ⟨idx, h⟩ ↦
      hz (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ idx))
    rw [map_biasIdxVal_apply_of_notMem_range P hz', ENNReal.toReal_zero, zero_mul]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero, Finset.sum_image (fun a _ b _ hab ↦ biasIdxVal_injective ℓ hab)]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [map_biasIdxVal_apply, PMF.toProbDist_apply]

/-- Every $k$-th moment series under `biasYesPMF ℓ` is summable. -/
theorem summable_biasYesPMF_moment (ℓ k : ℕ) :
    Summable fun z : ℤ ↦ (biasYesPMF ℓ z).toReal * (z : ℝ) ^ k :=
  (tsum_map_biasIdxVal_toReal_mul ℓ (biasYesIdxPMF ℓ) fun z ↦ (z : ℝ) ^ k).1

/-- Every $k$-th moment series under `biasNoPMF ℓ` is summable. -/
theorem summable_biasNoPMF_moment (ℓ k : ℕ) :
    Summable fun z : ℤ ↦ (biasNoPMF ℓ z).toReal * (z : ℝ) ^ k :=
  (tsum_map_biasIdxVal_toReal_mul ℓ (biasNoIdxPMF ℓ) fun z ↦ (z : ℝ) ^ k).1

/-- Infinite-sum moment equality on $\mathbb{Z}$ for all $k \le \ell$. -/
theorem tsum_biasYesPMF_moment_eq_biasNoPMF {ℓ k : ℕ} (hk : k ≤ ℓ) :
    (∑' z : ℤ, (biasYesPMF ℓ z).toReal * (z : ℝ) ^ k) =
      ∑' z : ℤ, (biasNoPMF ℓ z).toReal * (z : ℝ) ^ k := by
  rw [biasYesPMF_def, biasNoPMF_def, (tsum_map_biasIdxVal_toReal_mul ℓ _ _).2,
    (tsum_map_biasIdxVal_toReal_mul ℓ _ _).2]
  exact sum_biasYesIdxPMF_moment_eq_biasNoIdxPMF hk

/-- Finite-sum moment equality on $\{0\} \cup [1, \ell^3]$ and $\{-1, 0\} \cup [1, \ell^3]$ for all
$k \le \ell$. -/
theorem sum_biasYesPMF_moment_eq_biasNoPMF {ℓ k : ℕ} (hk : k ≤ ℓ) :
    (∑ z ∈ insert (0 : ℤ) (Finset.Icc 1 ((ℓ : ℤ) ^ 3)), (biasYesPMF ℓ z).toReal * (z : ℝ) ^ k) =
      ∑ z ∈ insert (-1 : ℤ) (insert 0 (Finset.Icc 1 ((ℓ : ℤ) ^ 3))),
        (biasNoPMF ℓ z).toReal * (z : ℝ) ^ k := by
  have hyes : (∑ z ∈ insert (0 : ℤ) (Finset.Icc 1 ((ℓ : ℤ) ^ 3)),
        (biasYesPMF ℓ z).toReal * (z : ℝ) ^ k) = ∑' z : ℤ, (biasYesPMF ℓ z).toReal * (z : ℝ) ^ k :=
    (tsum_eq_sum fun z hz ↦ by
      have hz0 : biasYesPMF ℓ z = 0 := PMF.mem_support_iff _ _ |>.not_left.mp fun hm ↦
        hz (by simpa using support_biasYesPMF_subset ℓ hm)
      rw [hz0, ENNReal.toReal_zero, zero_mul]).symm
  have hno : (∑ z ∈ insert (-1 : ℤ) (insert 0 (Finset.Icc 1 ((ℓ : ℤ) ^ 3))),
        (biasNoPMF ℓ z).toReal * (z : ℝ) ^ k) = ∑' z : ℤ, (biasNoPMF ℓ z).toReal * (z : ℝ) ^ k :=
    (tsum_eq_sum fun z hz ↦ by
      have hz0 : biasNoPMF ℓ z = 0 := PMF.mem_support_iff _ _ |>.not_left.mp fun hm ↦ hz <| by
        have hs := support_biasNoPMF_subset ℓ hm
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc] at hs
        simp only [Finset.mem_insert, Finset.mem_Icc]; tauto
      rw [hz0, ENNReal.toReal_zero, zero_mul]).symm
  rw [hyes, hno, tsum_biasYesPMF_moment_eq_biasNoPMF hk]

/-- Existence of one-dimensional moment-matching bias distributions: there exists a universal
positive constant $c_0 > 0$ such that for every $\ell \in \mathbb{N}$, there exist discrete
distributions $\mathcal{A}, \mathcal{B}$ on $\mathbb{Z}$ supported in $\{0\} \cup [1, \ell^3]$ and
$\{-1, 0\} \cup [1, \ell^3]$ respectively, matching all moments of order $k \le \ell$ and
satisfying $\Pr_{j \sim \mathcal{B}}[j = -1] > c_0$. -/
theorem exists_one_dim_bias_pmf :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ℓ : ℕ, ∃ A B : PMF ℤ,
      A.support ⊆ ({0} : Set ℤ) ∪ Set.Icc 1 ((ℓ : ℤ) ^ 3) ∧
      B.support ⊆ ({-1, 0} : Set ℤ) ∪ Set.Icc 1 ((ℓ : ℤ) ^ 3) ∧
      (∀ k : ℕ, k ≤ ℓ →
        Summable (fun i : ℤ ↦ (A i).toReal * (i : ℝ) ^ k) ∧
        Summable (fun j : ℤ ↦ (B j).toReal * (j : ℝ) ^ k) ∧
        (∑' i : ℤ, (A i).toReal * (i : ℝ) ^ k) =
          ∑' j : ℤ, (B j).toReal * (j : ℝ) ^ k) ∧
      c₀ < (B (-1)).toReal :=
  ⟨biasNegProbLowerBound, biasNegProbLowerBound_pos, fun ℓ ↦
    ⟨biasYesPMF ℓ, biasNoPMF ℓ, support_biasYesPMF_subset ℓ, support_biasNoPMF_subset ℓ,
      fun k hk ↦ ⟨summable_biasYesPMF_moment ℓ k, summable_biasNoPMF_moment ℓ k,
        tsum_biasYesPMF_moment_eq_biasNoPMF hk⟩,
      biasNegProbLowerBound_lt_toReal_biasNoPMF_neg_one ℓ⟩⟩

end OneDimBiasDistributions

end Papers.arxiv_2502_16355
