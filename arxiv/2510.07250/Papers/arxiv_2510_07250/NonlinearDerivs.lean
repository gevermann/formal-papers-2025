module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.Defs
public import Papers.arxiv_2510_07250.FaaDiBruno

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Link Constants and Derivative Bounds for Nonlinear-Mean Gaussian Targets (`arXiv:2510.07250`)

Supporting constants and Faà di Bruno Hermite derivative bounds for Section 2.3 of
`arXiv:2510.07250`:
- `constCLinkB`, `linkL`, `linkLTilde` with `bddAbove_linkL`,
  `sum_iteratedDeriv_div_le_linkL`, `linkL_mono`, `bddAbove_linkLTilde_of_le`, and
  `linkLTilde_mono_of_bddAbove`;
- `linkDerivs_gaussian_eq` and `aux_derivative_bound_nonlinear`
  (`\label{lemma:aux-derivative-bound-nonlinear}`, using the repaired scaling
  $g(x) = (f(x/\tau) - y)/\sqrt{2}$ and $h_j(x)/\sqrt{2}$).

## Implementation notes

- In `proof-thm-2.tex:10,18`, $g(x)$ and $h_j(x)$ had $1/2$ instead of $1/\sqrt{2}$;
  `linkDerivs_gaussian_eq` formalizes the exact identity with $1/\sqrt{2}$.
-/

@[expose] public section

noncomputable section

open Filter PaperLib MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma ntd_eq (f : ℝ → ℝ) (τ y θ : ℝ) :
    nonlinearTargetDensity f τ y θ =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (θ / τ)) ^ 2 / 2)) := by
  change ProbabilityTheory.gaussianPDFReal (f (θ / τ)) 1 y = _
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp [neg_div]

private lemma pTuples_eq (n : ℕ) :
    partitionTuples n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
        fun m ↦ ∑ j : Fin n, (j.1 + 1) * m j = n := rfl

private lemma fin_sum_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ j : Fin n, f (j.1 + 1)) = ∑ j ∈ Finset.Icc 1 n, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (j + 1)) n]
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by rw [Finset.mem_range] at hj; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
      by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ rfl)

private lemma fin_prod_Icc {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∏ j : Fin n, f (j.1 + 1)) = ∏ j ∈ Finset.Icc 1 n, f j := by
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ f (j + 1)) n]
  refine Finset.prod_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by rw [Finset.mem_range] at hj; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
      by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ rfl)

/-- Multinomial bound comparing weighted partition-tuple monomials to `(∑ j ∈ Icc 1 n, a j)^K`. -/
theorem multinomial_prod_le_sum_Icc_pow {n : ℕ} (m : Fin n → ℕ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) :
    (((∑ j : Fin n, m j)! : ℝ) / ∏ j : Fin n, ((m j)! : ℝ)) *
      ∏ j : Fin n, a (j.1 + 1) ^ (m j) ≤
      (∑ j ∈ Finset.Icc 1 n, a j) ^ (∑ j : Fin n, m j) := by
  set K : ℕ := ∑ j : Fin n, m j
  have hcast : (∏ j : Fin n, ((m j)! : ℝ)) * (Nat.multinomial Finset.univ m : ℝ) = (K ! : ℝ) := by
    exact_mod_cast Nat.multinomial_spec Finset.univ m
  have hdiv : (K ! : ℝ) / ∏ j : Fin n, ((m j)! : ℝ) = (Nat.multinomial Finset.univ m : ℝ) := by
    rw [← hcast, mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity)]
  rw [hdiv, ← fin_sum_Icc n a,
    Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun j : Fin n ↦ a (j.1 + 1)) K]
  exact Finset.single_le_sum (f := fun g ↦ (Nat.multinomial Finset.univ g : ℝ) *
      ∏ j : Fin n, a (j.1 + 1) ^ g j)
    (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (ha _) _))
    (Finset.mem_piAntidiag.mpr ⟨rfl, fun j _ ↦ Finset.mem_univ j⟩)

/-! ### Link constants `constCLinkB`, `linkL`, `linkLTilde` -/

/-- Universal prefactor $\overline{C}_f = 32\pi^2 (2e)^{4(1 + C_f)} e^{4(1 + C_f)^2}$. -/
def constCLinkB (cLink : ℕ) : ℝ :=
  32 * Real.pi ^ 2 * (2 * Real.exp 1) ^ (4 * (1 + cLink)) * Real.exp (4 * (1 + cLink) ^ 2)

/-- Local derivative supremum $L_f(n) = \sup_{|x| \le 1} \sum_{j=1}^n |f^{(j)}(x)| /
(\widetilde{C}_f^j j!)$. -/
def linkL (f : ℝ → ℝ) (cTildeLink : ℝ) (n : ℕ) : ℝ :=
  sSup ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
    |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ))) '' Set.Icc (-1) 1)

/-- Tail weighted derivative supremum $\widetilde{L}_f(n, \tau) = \sup_{|x| \ge 1}
\sum_{j=1}^n |f^{(j)}(x)| / (\widetilde{C}_f^j j!) \cdot \exp(-\tau^2 x^2 / (8n))$. -/
def linkLTilde (f : ℝ → ℝ) (cTildeLink : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
    |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
      Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|})

theorem constCLinkB_def (cLink : ℕ) :
    constCLinkB cLink =
      32 * Real.pi ^ 2 * (2 * Real.exp 1) ^ (4 * (1 + cLink)) *
        Real.exp (4 * (1 + cLink) ^ 2) := rfl

theorem linkL_def (f : ℝ → ℝ) (cTildeLink : ℝ) (n : ℕ) :
    linkL f cTildeLink n =
      sSup ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ))) '' Set.Icc (-1) 1) := rfl

theorem linkLTilde_def (f : ℝ → ℝ) (cTildeLink : ℝ) (n : ℕ) (τ : ℝ) :
    linkLTilde f cTildeLink n τ =
      sSup ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
          Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|}) := rfl

/-- Positivity of `constCLinkB`. -/
theorem constCLinkB_pos (cLink : ℕ) : 0 < constCLinkB cLink := by
  rw [constCLinkB_def]
  positivity

/-- Lower bound `1000 ≤ constCLinkB cLink`. -/
theorem constCLinkB_ge_thousand (cLink : ℕ) : 1000 ≤ constCLinkB cLink := by
  rw [constCLinkB_def]
  have hpi : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2e1 : (4 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (256 : ℝ) ≤ (2 * Real.exp 1) ^ (4 * (1 + cLink)) := by
    have h1 := (pow_le_pow_right₀ (by norm_num) (by omega : 4 ≤ 4 * (1 + cLink))).trans
      (pow_le_pow_left₀ (by positivity) h2e1 _)
    norm_num at h1; exact h1
  have hexp : 1 ≤ Real.exp (4 * (1 + cLink) ^ 2) := Real.one_le_exp (by positivity)
  have h12 : (288 : ℝ) * 256 ≤ 32 * Real.pi ^ 2 * (2 * Real.exp 1) ^ (4 * (1 + cLink)) :=
    mul_le_mul (by linarith) hpow (by norm_num) (by positivity)
  calc (1000 : ℝ) ≤ 288 * 256 * 1 := by norm_num
    _ ≤ 32 * Real.pi ^ 2 * (2 * Real.exp 1) ^ (4 * (1 + cLink)) *
        Real.exp (4 * (1 + cLink) ^ 2) := mul_le_mul h12 hexp zero_le_one (by positivity)

/-- Boundedness from above of the image defining `linkL f cTildeLink n` for smooth `f`. -/
theorem bddAbove_linkL {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (cTildeLink : ℝ) (n : ℕ) :
    BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ))) '' Set.Icc (-1) 1) := by
  have hd : ∀ j, Continuous fun x : ℝ ↦ |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) :=
    fun j ↦ ((hf.continuous_iteratedDeriv j (by simp)).abs).div_const _
  exact isCompact_Icc.bddAbove_image
    ((by fun_prop : Continuous fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ))).continuousOn)

/-- Nonnegativity of `linkL`. -/
theorem linkL_nonneg (f : ℝ → ℝ) {cTildeLink : ℝ} (hcT : 0 ≤ cTildeLink) (n : ℕ) :
    0 ≤ linkL f cTildeLink n := by
  rw [linkL_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Pointwise bound by `linkL` for `|x| ≤ 1` when `f` is smooth. -/
theorem sum_iteratedDeriv_div_le_linkL {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (cTildeLink : ℝ) (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) ≤
      linkL f cTildeLink n := by
  rw [linkL_def]
  exact le_csSup (bddAbove_linkL hf cTildeLink n) ⟨x, abs_le.mp hx, rfl⟩

/-- Monotonicity of `linkL` in `n` for smooth `f`. -/
theorem linkL_mono {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {cTildeLink : ℝ} (hcT : 0 ≤ cTildeLink)
    {m n : ℕ} (hmn : m ≤ n) : linkL f cTildeLink m ≤ linkL f cTildeLink n := by
  rw [linkL_def]
  refine Real.sSup_le ?_ (linkL_nonneg f hcT n)
  rintro _ ⟨x, hx, rfl⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
    fun _ _ _ ↦ by positivity).trans
      (sum_iteratedDeriv_div_le_linkL hf cTildeLink n (abs_le.mpr hx))

/-- Nonnegativity of `linkLTilde`. -/
theorem linkLTilde_nonneg (f : ℝ → ℝ) {cTildeLink : ℝ} (hcT : 0 ≤ cTildeLink) (n : ℕ) (τ : ℝ) :
    0 ≤ linkLTilde f cTildeLink n τ := by
  rw [linkLTilde_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma linkLTilde_term_le {f : ℝ → ℝ} {cTildeLink : ℝ} (hcT : 0 ≤ cTildeLink) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (τ x : ℝ) :
    ∑ j ∈ Finset.Icc 1 m,
        |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
          Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (m : ℝ)))) ≤
      ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
          Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ)))) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hexp : Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (m : ℝ)))) ≤
      Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ)))) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) (by positivity))))
  exact (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left hexp (by positivity)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn) fun _ _ _ ↦ by
      positivity)

/-- Boundedness from above of the `m`-th `linkLTilde` image inherits from `n ≥ m`. -/
theorem bddAbove_linkLTilde_of_le (f : ℝ → ℝ) {cTildeLink : ℝ} (hcT : 0 ≤ cTildeLink) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (τ : ℝ)
    (hbdd : BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|})) :
    BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 m,
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (m : ℝ))))) '' {x : ℝ | 1 ≤ |x|}) := by
  obtain ⟨B, hB⟩ := hbdd
  exact ⟨B, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ (linkLTilde_term_le hcT hm hmn τ x).trans
    (hB ⟨x, hx, rfl⟩)⟩

/-- Monotonicity of `linkLTilde` in `n` under `BddAbove`. -/
theorem linkLTilde_mono_of_bddAbove (f : ℝ → ℝ) {cTildeLink : ℝ} (hcT : 0 ≤ cTildeLink) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (τ : ℝ)
    (hbdd : BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|})) :
    linkLTilde f cTildeLink m τ ≤ linkLTilde f cTildeLink n τ := by
  rw [linkLTilde_def]
  refine Real.sSup_le ?_ (linkLTilde_nonneg f hcT n τ)
  rintro _ ⟨x, hx, rfl⟩
  exact (linkLTilde_term_le hcT hm hmn τ x).trans (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- Pointwise bound by `linkLTilde` for `1 ≤ |x|` under `BddAbove`. -/
theorem sum_iteratedDeriv_mul_exp_le_linkLTilde (f : ℝ → ℝ) (cTildeLink : ℝ)
    (n : ℕ) (τ : ℝ) {x : ℝ} (hx : 1 ≤ |x|)
    (hbdd : BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|})) :
    (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ))) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ)))) ≤
      linkLTilde f cTildeLink n τ := by
  rw [linkLTilde_def, Finset.sum_mul]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-! ### Exact Faà di Bruno Hermite identity and derivative bound -/

private lemma ordBellPoly_eq_sum_partitionTuples (n : ℕ) (b c : ℕ → ℝ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (c k / (k ! : ℝ)) * ordBellPoly n k b =
      ∑ m ∈ partitionTuples n, (c (∑ j : Fin n, m j) / ∏ j : Fin n, ((m j)! : ℝ)) *
        ∏ j : Fin n, (b (j.1 + 1)) ^ (m j) := by
  classical
  let P : Polynomial ℝ := ∑ j ∈ Finset.Icc 1 n, Polynomial.C (b j) * Polynomial.X ^ j
  have hcoeff : ∀ k : ℕ, ordBellPoly n k b =
      ∑ g ∈ (Finset.Icc 1 n).piAntidiag k with (∑ j ∈ Finset.Icc 1 n, j * g j = n),
        (Nat.multinomial (Finset.Icc 1 n) g : ℝ) * ∏ j ∈ Finset.Icc 1 n, b j ^ g j := fun k ↦ by
    have h1 := coeff_pow_sum_Icc_of_le b (M := n) (n := n) le_rfl k
    have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.Icc 1 n)
      (fun j ↦ Polynomial.C (b j) * Polynomial.X ^ j) k
    change (P ^ k).coeff n = _ at h1
    change P ^ k = _ at hpow
    have hterm : ∀ g ∈ (Finset.Icc 1 n).piAntidiag k,
        (Polynomial.C ((Nat.multinomial (Finset.Icc 1 n) g : ℕ) : ℝ) *
          ∏ j ∈ Finset.Icc 1 n, (Polynomial.C (b j) * Polynomial.X ^ j) ^ g j).coeff n =
        if ∑ j ∈ Finset.Icc 1 n, j * g j = n then
          (Nat.multinomial (Finset.Icc 1 n) g : ℝ) * ∏ j ∈ Finset.Icc 1 n, b j ^ g j
        else 0 := fun g _ ↦ by
      have hprod : ∏ j ∈ Finset.Icc 1 n, (Polynomial.C (b j) * Polynomial.X ^ j) ^ g j =
          Polynomial.C (∏ j ∈ Finset.Icc 1 n, b j ^ g j) *
            Polynomial.X ^ (∑ j ∈ Finset.Icc 1 n, j * g j) := by
        simp only [mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, map_prod,
          ← pow_mul, Finset.prod_pow_eq_pow_sum, mul_comm _ (g _)]
      rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases h : ∑ j ∈ Finset.Icc 1 n, j * g j = n
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    have hpow_cast : P ^ k = ∑ g ∈ (Finset.Icc 1 n).piAntidiag k,
        Polynomial.C ((Nat.multinomial (Finset.Icc 1 n) g : ℕ) : ℝ) *
          ∏ j ∈ Finset.Icc 1 n, (Polynomial.C (b j) * Polynomial.X ^ j) ^ g j := by
      rw [hpow]
      exact Finset.sum_congr rfl fun g _ ↦ by simp only [Polynomial.C_eq_natCast]
    rw [← h1, hpow_cast, Polynomial.finsetSum_coeff, Finset.sum_congr rfl hterm,
      ← Finset.sum_filter]
  let phi : (Fin n → ℕ) → (ℕ → ℕ) := fun m j ↦
    if hj : 1 ≤ j ∧ j ≤ n then m ⟨j - 1, by omega⟩ else 0
  let S : Finset (ℕ → ℕ) := (partitionTuples n).image phi
  have hphi_sum : ∀ m : Fin n → ℕ, ∑ j ∈ Finset.Icc 1 n, phi m j = ∑ j : Fin n, m j := fun m ↦ by
    rw [← fin_sum_Icc n (phi m)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [phi, j.2]
  have hphi_w : ∀ m : Fin n → ℕ,
      ∑ j ∈ Finset.Icc 1 n, j * phi m j = ∑ j : Fin n, (j.1 + 1) * m j := fun m ↦ by
    rw [← fin_sum_Icc n (fun j ↦ j * phi m j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [phi, j.2]
  have hbij : ∀ k ∈ Finset.Icc 1 n,
      ∑ g ∈ (Finset.Icc 1 n).piAntidiag k with (∑ j ∈ Finset.Icc 1 n, j * g j = n),
        (c k / (k ! : ℝ)) * ((Nat.multinomial (Finset.Icc 1 n) g : ℝ) *
          ∏ j ∈ Finset.Icc 1 n, b j ^ g j) =
      ∑ g ∈ S with (∑ j ∈ Finset.Icc 1 n, g j = k),
        (c k / (k ! : ℝ)) * ((Nat.multinomial (Finset.Icc 1 n) g : ℝ) *
          ∏ j ∈ Finset.Icc 1 n, b j ^ g j) := fun k _ ↦ by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext g
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, S, Finset.mem_image]
    constructor
    · rintro ⟨⟨hgsum, hg0⟩, hgw⟩
      refine ⟨⟨fun j ↦ g (j.1 + 1), mem_partitionTuples.mpr ?_, ?_⟩, hgsum⟩
      · rw [fin_sum_Icc n (fun j ↦ j * g j), hgw]
      · ext j
        by_cases hj : 1 ≤ j ∧ j ≤ n
        · simp [phi, hj]
        · simp only [phi, dite_eq_right hj]
          by_contra hne
          exact hj (Finset.mem_Icc.mp (hg0 j fun h0 ↦ hne h0.symm))
    · rintro ⟨⟨m, hm, rfl⟩, hgs⟩
      rw [mem_partitionTuples] at hm
      refine ⟨⟨hgs, fun j hj ↦ ?_⟩, (hphi_w m).trans hm⟩
      rw [Finset.mem_Icc]
      by_contra h
      exact hj (by simp [phi, h])
  calc ∑ k ∈ Finset.Icc 1 n, (c k / (k ! : ℝ)) * ordBellPoly n k b
      = ∑ k ∈ Finset.Icc 1 n, ∑ g ∈ S with (∑ j ∈ Finset.Icc 1 n, g j = k),
          (c k / (k ! : ℝ)) * ((Nat.multinomial (Finset.Icc 1 n) g : ℝ) *
            ∏ j ∈ Finset.Icc 1 n, b j ^ g j) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hcoeff k, Finset.mul_sum]
          exact hbij k hk
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ g ∈ S with (∑ j ∈ Finset.Icc 1 n, g j = k),
          (c (∑ j ∈ Finset.Icc 1 n, g j) / ((∑ j ∈ Finset.Icc 1 n, g j)! : ℝ)) *
            ((Nat.multinomial (Finset.Icc 1 n) g : ℝ) * ∏ j ∈ Finset.Icc 1 n, b j ^ g j) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun g hg ↦ by
            rw [(Finset.mem_filter.mp hg).2]
    _ = ∑ g ∈ S, (c (∑ j ∈ Finset.Icc 1 n, g j) / ((∑ j ∈ Finset.Icc 1 n, g j)! : ℝ)) *
          ((Nat.multinomial (Finset.Icc 1 n) g : ℝ) * ∏ j ∈ Finset.Icc 1 n, b j ^ g j) := by
          refine Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.Icc 1 n)
            (fun g hg ↦ ?_) _
          rcases Finset.mem_image.mp hg with ⟨m, hm, rfl⟩
          rw [mem_partitionTuples] at hm
          rw [hphi_sum m, Finset.mem_Icc]
          have hle : ∑ j : Fin n, m j ≤ ∑ j : Fin n, (j.1 + 1) * m j :=
            Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          have hne : ∑ j : Fin n, m j ≠ 0 := by
            intro hz
            have hall : ∀ j : Fin n, m j = 0 :=
              fun j ↦ Finset.sum_eq_zero_iff.mp hz j (Finset.mem_univ j)
            simp [hall] at hm; omega
          exact ⟨Nat.pos_of_ne_zero hne, hle.trans_eq hm⟩
    _ = ∑ m ∈ partitionTuples n, (c (∑ j : Fin n, m j) / ∏ j : Fin n, ((m j)! : ℝ)) *
          ∏ j : Fin n, (b (j.1 + 1)) ^ (m j) := by
          dsimp only [S]
          refine (Finset.sum_bij (fun m _ ↦ phi m) (fun m hm ↦ Finset.mem_image.mpr ⟨m, hm, rfl⟩)
            ?_ ?_ ?_).symm
          · intro m₁ _ m₂ _ heq
            ext j
            have hj1 : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n := ⟨Nat.succ_pos _, j.2⟩
            simpa [phi, hj1] using congr_fun heq (j.1 + 1)
          · intro g hg
            rcases Finset.mem_image.mp hg with ⟨m, hm, rfl⟩
            exact ⟨m, hm, rfl⟩
          · intro m _
            have hfac : ∏ j ∈ Finset.Icc 1 n, ((phi m j)! : ℝ) = ∏ j : Fin n, ((m j)! : ℝ) := by
              rw [← fin_prod_Icc n (fun j ↦ ((phi m j)! : ℝ))]
              exact Finset.prod_congr rfl fun j _ ↦ by simp [phi, j.2]
            have hpow : ∏ j ∈ Finset.Icc 1 n, b j ^ phi m j =
                ∏ j : Fin n, b (j.1 + 1) ^ (m j) := by
              rw [← fin_prod_Icc n (fun j ↦ b j ^ phi m j)]
              exact Finset.prod_congr rfl fun j _ ↦ by simp [phi, j.2]
            have hmspec : (∏ j ∈ Finset.Icc 1 n, ((phi m j)! : ℝ)) *
                (Nat.multinomial (Finset.Icc 1 n) (phi m) : ℝ) =
                ((∑ j ∈ Finset.Icc 1 n, phi m j)! : ℝ) := by
              exact_mod_cast Nat.multinomial_spec (Finset.Icc 1 n) (phi m)
            have hpf_ne : ∏ j : Fin n, ((m j)! : ℝ) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
            rw [hphi_sum m, hpow]
            rw [hphi_sum m, hfac] at hmspec
            have hm_ne : (Nat.multinomial (Finset.Icc 1 n) (phi m) : ℝ) ≠ 0 := by
              intro hz
              have h0 : ((∑ j : Fin n, m j)! : ℝ) = 0 := by
                rw [← hmspec, hz, mul_zero]
              exact (by positivity : (0 : ℝ) < ((∑ j : Fin n, m j)! : ℝ)).ne' h0
            rw [← hmspec]
            field_simp [hpf_ne, hm_ne]

private lemma iteratedDeriv_phi (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2)) t =
      (-1 : ℝ) ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2)) *
        physHermite k t := by
  have hrod := physHermite_eq_rodrigues k t
  rw [iteratedDeriv_const_mul_field]
  have hexp : Real.exp (-t ^ 2) * Real.exp (t ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hiter : iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) t =
      (-1 : ℝ) ^ k * Real.exp (-t ^ 2) * physHermite k t := by
    rw [hrod]
    calc iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) t
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (Real.exp (-t ^ 2) * Real.exp (t ^ 2)) *
            iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) t := by
              rw [hsign, hexp, one_mul, one_mul]
      _ = (-1 : ℝ) ^ k * Real.exp (-t ^ 2) *
            ((-1 : ℝ) ^ k * Real.exp (t ^ 2) *
              iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) t) := by ring
  rw [hiter]; ring

private lemma iteratedDeriv_add_const_of_pos {f : ℝ → ℝ} (c : ℝ) :
    ∀ {j : ℕ}, 1 ≤ j → ∀ x : ℝ, iteratedDeriv j (fun t ↦ f t + c) x = iteratedDeriv j f x
  | 0, hj, _ => absurd hj (by omega)
  | 1, _, x => by simp [iteratedDeriv_one]
  | j + 2, _, x => by
    have ih : iteratedDeriv (j + 1) (fun t ↦ f t + c) = iteratedDeriv (j + 1) f :=
      funext (iteratedDeriv_add_const_of_pos c (by omega))
    rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ]

/-- Repaired exact Faà di Bruno Hermite identity for the $n$-th derivative of
`nonlinearTargetDensity f τ y ·`. -/
theorem linkDerivs_gaussian_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {cTildeLink τ : ℝ} (hcT : cTildeLink ≠ 0) (hτ : τ ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (y x : ℝ) :
    iteratedDeriv n (fun t ↦ nonlinearTargetDensity f τ y t) x =
      (cTildeLink / τ) ^ n * (n ! : ℝ) *
        ∑ m ∈ partitionTuples n,
          ((-1 : ℝ) ^ (∑ j : Fin n, m j) *
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2))) *
            physHermite (∑ j : Fin n, m j) ((f (x / τ) - y) / Real.sqrt 2) /
            ∏ j : Fin n, ((m j)! : ℝ)) *
            ∏ j : Fin n,
              ((iteratedDeriv (j.1 + 1) f (x / τ) /
                (cTildeLink ^ (j.1 + 1) * ((j.1 + 1)! : ℝ))) / Real.sqrt 2) ^ (m j) := by
  let g : ℝ → ℝ := fun t ↦ (f (t / τ) - y) / Real.sqrt 2
  let phi : ℝ → ℝ := fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2)
  have hg_cd : ContDiff ℝ ⊤ g :=
    ((hf.comp (contDiff_id.div_const τ)).sub contDiff_const).div_const (Real.sqrt 2)
  have hphi_cd : ContDiff ℝ ⊤ phi :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)
  have hfun : (fun t ↦ nonlinearTargetDensity f τ y t) = fun t ↦ phi (g t) := by
    ext t; rw [ntd_eq]; dsimp only [phi, g]; congr 2
    rw [div_pow, Real.sq_sqrt zero_lt_two.le]; ring
  have hg_deriv : ∀ j : ℕ, 1 ≤ j → iteratedDeriv j g x / (j ! : ℝ) = (cTildeLink / τ) ^ j *
      ((iteratedDeriv j f (x / τ) / (cTildeLink ^ j * (j ! : ℝ))) / Real.sqrt 2) := by
    intro j hj
    have h1 : g = fun t ↦ (Real.sqrt 2)⁻¹ * f (τ⁻¹ * t + 0) + (-(y / Real.sqrt 2)) := by
      ext t; simp [g, div_eq_inv_mul]; ring
    rw [h1, iteratedDeriv_add_const_of_pos (-(y / Real.sqrt 2)) hj x, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_affine hf j τ⁻¹ 0 x, add_zero, ← div_eq_inv_mul, inv_pow, div_pow]
    field_simp [hcT, hτ, Real.sqrt_ne_zero'.mpr zero_lt_two]
  rw [hfun, iteratedDeriv_comp_eq_sum_Icc_bell hphi_cd hg_cd hn x]
  have hbell : ∀ k ∈ Finset.Icc 1 n,
      ordBellPoly n k (fun j ↦ iteratedDeriv j g x / (j ! : ℝ)) =
        (cTildeLink / τ) ^ n *
          ordBellPoly n k (fun j ↦
            (iteratedDeriv j f (x / τ) / (cTildeLink ^ j * (j ! : ℝ))) / Real.sqrt 2) := by
    intro k _
    rw [ordBellPoly_congr fun j hj _ ↦ hg_deriv j hj, ordBellPoly_pow_mul]
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n,
      (iteratedDeriv k phi (g x) / (k ! : ℝ)) *
        ordBellPoly n k (fun j ↦ iteratedDeriv j g x / (j ! : ℝ)) =
      (cTildeLink / τ) ^ n * ∑ k ∈ Finset.Icc 1 n, (iteratedDeriv k phi (g x) / (k ! : ℝ)) *
          ordBellPoly n k (fun j ↦
            (iteratedDeriv j f (x / τ) / (cTildeLink ^ j * (j ! : ℝ))) / Real.sqrt 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ by rw [hbell k hk]; ring
  rw [hsum_eq, ← mul_assoc, mul_comm (n ! : ℝ) ((cTildeLink / τ) ^ n), mul_assoc,
    ordBellPoly_eq_sum_partitionTuples n _ (fun k ↦ iteratedDeriv k phi (g x)) hn,
    ← mul_assoc ((cTildeLink / τ) ^ n)]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [iteratedDeriv_phi]

/-- Uniform exponential bound on derivatives of `nonlinearTargetDensity f τ y ·`. -/
theorem aux_derivative_bound_nonlinear {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {cTildeLink τ : ℝ} (hcT : 0 < cTildeLink) (hτ : 0 < τ)
    {n : ℕ} (hn : 1 ≤ n) (y x : ℝ) :
    |iteratedDeriv n (fun t ↦ nonlinearTargetDensity f τ y t) x| ≤
      Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2 / 2)) *
        ((2 * cTildeLink) ^ n / τ ^ n) * (n ! : ℝ) * Real.exp n *
        max ((∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j f (x / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ n) 1 := by
  let g : ℝ := (f (x / τ) - y) / Real.sqrt 2
  let h : ℕ → ℝ := fun j ↦ |iteratedDeriv j f (x / τ)| / (cTildeLink ^ j * (j ! : ℝ))
  let S : ℝ := ∑ j ∈ Finset.Icc 1 n, h j
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [linkDerivs_gaussian_eq hf hcT.ne' hτ.ne' hn y x, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (div_nonneg hcT.le hτ.le) n), abs_of_nonneg (Nat.cast_nonneg _)]
  have hterm : ∀ m ∈ partitionTuples n,
      |((-1 : ℝ) ^ (∑ j : Fin n, m j) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-g ^ 2)) *
          physHermite (∑ j : Fin n, m j) g / ∏ j : Fin n, ((m j)! : ℝ)) *
          ∏ j : Fin n, ((iteratedDeriv (j.1 + 1) f (x / τ) /
            (cTildeLink ^ (j.1 + 1) * ((j.1 + 1)! : ℝ))) / Real.sqrt 2) ^ (m j)| ≤
        Real.exp (-(g ^ 2 / 2)) * (2 : ℝ) ^ n * max (S ^ n) 1 := by
    intro m hm
    rw [mem_partitionTuples] at hm
    set K : ℕ := ∑ j : Fin n, m j
    have hKn : K ≤ n := (Finset.sum_le_sum fun j _ ↦
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_eq hm
    have hHerm : |((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-g ^ 2)) * physHermite K g| *
        ((Real.sqrt 2) ^ K)⁻¹ ≤ Real.exp (-(g ^ 2 / 2)) * (K ! : ℝ) := by
      have hcr := abs_normHermite_mul_exp_le_one K g
      have hnh : normHermite K g =
          physHermite K g / Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ K * (K ! : ℝ)) := rfl
      rw [hnh, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
        abs_of_pos (Real.exp_pos _), div_mul_eq_mul_div,
        div_le_one (Real.sqrt_pos.mpr (by positivity))] at hcr
      have h2pow : Real.sqrt ((2 : ℝ) ^ K) = (Real.sqrt 2) ^ K := by
        rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) K), ← pow_mul, mul_comm K 2, pow_mul,
          Real.sq_sqrt zero_lt_two.le]
      have hden : Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ K * (K ! : ℝ)) =
          (Real.sqrt 2) ^ K * Real.sqrt (Real.sqrt Real.pi * (K ! : ℝ)) := by
        rw [show Real.sqrt Real.pi * (2 : ℝ) ^ K * (K ! : ℝ) =
            (2 : ℝ) ^ K * (Real.sqrt Real.pi * (K ! : ℝ)) by ring,
          Real.sqrt_mul (by positivity), h2pow]
      have hpi : Real.sqrt (Real.sqrt Real.pi) ≤ Real.sqrt (2 * Real.pi) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.pi_gt_three]⟩)
      have hfac : Real.sqrt (K ! : ℝ) ≤ (K ! : ℝ) := by
        have h1 : (1 : ℝ) ≤ (K ! : ℝ) := by exact_mod_cast Nat.factorial_pos K
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg K !), Real.sqrt_nonneg (K ! : ℝ)]
      have hexp : Real.exp (-g ^ 2) = Real.exp (-(g ^ 2 / 2)) * Real.exp (-(g ^ 2 / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
        abs_of_pos (Real.exp_pos _), hexp]
      calc (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-(g ^ 2 / 2)) * Real.exp (-(g ^ 2 / 2))) * |physHermite K g| *
            ((Real.sqrt 2) ^ K)⁻¹
          = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(g ^ 2 / 2)) *
              (|physHermite K g| * Real.exp (-(g ^ 2 / 2))) * ((Real.sqrt 2) ^ K)⁻¹ := by ring
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(g ^ 2 / 2)) *
              Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ K * (K ! : ℝ)) *
              ((Real.sqrt 2) ^ K)⁻¹ := by gcongr
        _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.sqrt Real.pi)) *
              Real.exp (-(g ^ 2 / 2)) * Real.sqrt (K ! : ℝ) *
              ((Real.sqrt 2) ^ K * ((Real.sqrt 2) ^ K)⁻¹) := by
            rw [hden, Real.sqrt_mul (Real.sqrt_pos.mpr Real.pi_pos).le (K ! : ℝ)]; ring
        _ ≤ 1 * Real.exp (-(g ^ 2 / 2)) * (K ! : ℝ) * 1 := by
            gcongr
            · rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by positivity)), mul_one]; exact hpi
            · rw [mul_inv_cancel₀ (by positivity)]
        _ = Real.exp (-(g ^ 2 / 2)) * (K ! : ℝ) := by ring
    have hmult := multinomial_prod_le_sum_Icc_pow m h (fun _ ↦ by positivity)
    have hSK : S ^ K ≤ max (S ^ n) 1 := by
      rcases le_or_gt S 1 with hS1 | hS1
      · exact (pow_le_one₀ hS0 hS1).trans (le_max_right _ _)
      · exact (pow_le_pow_right₀ hS1.le hKn).trans (le_max_left _ _)
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hprod_sqrt : ∏ j : Fin n, (h (j.1 + 1) / Real.sqrt 2) ^ (m j) =
        ((Real.sqrt 2) ^ K)⁻¹ * ∏ j : Fin n, h (j.1 + 1) ^ (m j) := by
      simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
        show ∑ j : Fin n, m j = K from rfl, div_eq_inv_mul]
    have hLHS :
        |((-1 : ℝ) ^ K * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-g ^ 2)) *
            physHermite K g / ∏ j : Fin n, ((m j)! : ℝ)) *
          ∏ j : Fin n, ((iteratedDeriv (j.1 + 1) f (x / τ) /
            (cTildeLink ^ (j.1 + 1) * ((j.1 + 1)! : ℝ))) / Real.sqrt 2) ^ (m j)| =
        (|((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-g ^ 2)) * physHermite K g| *
          ((Real.sqrt 2) ^ K)⁻¹) *
          ((∏ j : Fin n, ((m j)! : ℝ))⁻¹ * ∏ j : Fin n, h (j.1 + 1) ^ (m j)) := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-g ^ 2)),
        abs_of_pos (Finset.prod_pos fun _ _ ↦ by positivity :
          (0 : ℝ) < ∏ j : Fin n, ((m j)! : ℝ)),
        Finset.abs_prod]
      have hjpos : ∀ j : ℕ, 0 < cTildeLink ^ j * (j ! : ℝ) := fun j ↦ by positivity
      have hden : ∀ j : ℕ, |cTildeLink ^ j * (j ! : ℝ)| = cTildeLink ^ j * (j ! : ℝ) :=
        fun j ↦ abs_of_pos (hjpos j)
      simp_rw [abs_pow, abs_div, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two), hden]
      dsimp only [h]
      rw [hprod_sqrt, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-g ^ 2)),
        div_eq_mul_inv]
      ring
    rw [hLHS]
    calc (|((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-g ^ 2)) * physHermite K g| *
            ((Real.sqrt 2) ^ K)⁻¹) *
            ((∏ j : Fin n, ((m j)! : ℝ))⁻¹ * ∏ j : Fin n, h (j.1 + 1) ^ (m j))
        ≤ (Real.exp (-(g ^ 2 / 2)) * (K ! : ℝ)) *
            ((∏ j : Fin n, ((m j)! : ℝ))⁻¹ * ∏ j : Fin n, h (j.1 + 1) ^ (m j)) := by gcongr
      _ = Real.exp (-(g ^ 2 / 2)) *
            (((K ! : ℝ) / ∏ j : Fin n, ((m j)! : ℝ)) * ∏ j : Fin n, h (j.1 + 1) ^ (m j)) := by
          ring
      _ ≤ Real.exp (-(g ^ 2 / 2)) * S ^ K := by gcongr
      _ ≤ Real.exp (-(g ^ 2 / 2)) * max (S ^ n) 1 := by gcongr
      _ ≤ Real.exp (-(g ^ 2 / 2)) * (2 : ℝ) ^ n * max (S ^ n) 1 := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h2pow)
            (Real.exp_nonneg _)
  have hsum_le : |∑ m ∈ partitionTuples n, _| ≤
      ((partitionTuples n).card : ℝ) * (Real.exp (-(g ^ 2 / 2)) * (2 : ℝ) ^ n * max (S ^ n) 1) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun m hm ↦ hterm m hm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  calc (cTildeLink / τ) ^ n * (n ! : ℝ) * |∑ m ∈ partitionTuples n, _|
      ≤ (cTildeLink / τ) ^ n * (n ! : ℝ) *
          (((partitionTuples n).card : ℝ) *
            (Real.exp (-(g ^ 2 / 2)) * (2 : ℝ) ^ n * max (S ^ n) 1)) := by gcongr
    _ ≤ (cTildeLink / τ) ^ n * (n ! : ℝ) *
          (Real.exp n * (Real.exp (-(g ^ 2 / 2)) * (2 : ℝ) ^ n * max (S ^ n) 1)) := by
          gcongr; exact card_partitionTuples_le n
    _ = Real.exp (-(g ^ 2 / 2)) * ((2 * cTildeLink) ^ n / τ ^ n) * (n ! : ℝ) * Real.exp n *
          max (S ^ n) 1 := by rw [mul_pow, div_pow]; ring

/-- Polynomial bound on probabilist's Hermite polynomial `He_m(w)` on `|w| ≤ r` with `1 ≤ r`. -/
theorem abs_aeval_hermite_le_of_le (m : ℕ) {w r : ℝ} (hr : 1 ≤ r) (hw : |w| ≤ r) :
    |Polynomial.aeval w (Polynomial.hermite m)| ≤ 2 * (m ! : ℝ) * r ^ m := by
  have hev : Polynomial.aeval w (Polynomial.hermite m) =
      ∑ k ∈ Finset.range (m + 1), ((Polynomial.hermite m).coeff k : ℝ) * w ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (n := m + 1)
      (Nat.lt_succ_of_le (by simp [Polynomial.natDegree_hermite])) w]
    simp
  rw [hev]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      |((Polynomial.hermite m).coeff k : ℝ) * w ^ k| ≤
        (m ! : ℝ) * (if Even (m + k) then ((2 : ℝ) ^ ((m - k) / 2) * (((m - k) / 2)! : ℝ) *
          (k ! : ℝ))⁻¹ else 0) * r ^ m := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_hermite, abs_mul, abs_pow]
    by_cases hev_mk : Even (m + k)
    · rw [ite_eq_left hev_mk, ite_eq_left hev_mk]
      obtain ⟨s, hmk⟩ := (Nat.even_sub hkm).mpr (Nat.even_add.mp hev_mk)
      have hmk2 : m - k = 2 * s := by omega
      have hnat : (2 * s - 1)‼ * (2 ^ s * s !) * k ! * Nat.choose m k = m ! := by
        have hdf : (2 * s - 1)‼ * (2 ^ s * s !) = (2 * s)! := by
          cases s with
          | zero => simp
          | succ s' =>
            rw [show 2 * (s' + 1) - 1 = 2 * s' + 1 by omega, ← Nat.doubleFactorial_two_mul,
              mul_comm ((2 * s' + 1)‼), show 2 * (s' + 1) = (2 * s' + 1) + 1 by omega,
              ← Nat.factorial_eq_mul_doubleFactorial (2 * s' + 1)]
        rw [hdf, ← hmk2,
          show (m - k)! * k ! * Nat.choose m k = Nat.choose m k * k ! * (m - k)! by ring,
          Nat.choose_mul_factorial_mul_factorial hkm]
      have hcast : (((m - k - 1)‼ : ℕ) : ℝ) * (Nat.choose m k : ℝ) =
          (m ! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ) * (k ! : ℝ)) := by
        have hnat' : ((m - k - 1)‼ * Nat.choose m k) * (2 ^ s * s ! * k !) = m ! := by
          rw [hmk2]
          exact (by calc ((2 * s - 1)‼ * Nat.choose m k) * (2 ^ s * s ! * k !)
              = (2 * s - 1)‼ * (2 ^ s * s !) * k ! * Nat.choose m k := by ring
            _ = m ! := hnat)
        rw [eq_div_iff (by positivity : (2 : ℝ) ^ s * (s ! : ℝ) * (k ! : ℝ) ≠ 0)]
        exact_mod_cast hnat'
      have hsign : |((-1 : ℝ) ^ ((m - k) / 2))| = 1 := by simp
      rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, Int.cast_natCast, abs_mul, abs_mul, hsign, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), hcast,
        show (m - k) / 2 = s by omega]
      have hpow : |w| ^ k ≤ r ^ m :=
        (pow_le_pow_left₀ (abs_nonneg w) hw k).trans (pow_le_pow_right₀ hr hkm)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    · rw [ite_eq_right hev_mk, ite_eq_right hev_mk]
      simp
  have hsum_term : ∑ k ∈ Finset.range (m + 1), (if Even (m + k) then ((2 : ℝ) ^ ((m - k) / 2) *
      (((m - k) / 2)! : ℝ) * (k ! : ℝ))⁻¹ else 0) ≤ 2 := by
    have hinj : ∑ k ∈ Finset.range (m + 1), (if Even (m + k) then ((2 : ℝ) ^ ((m - k) / 2) *
          (((m - k) / 2)! : ℝ) * (k ! : ℝ))⁻¹ else 0) ≤
        ∑ s ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ s := by
      let S := (Finset.range (m + 1)).filter (fun k ↦ Even (m + k))
      rw [← Finset.sum_filter]
      calc ∑ k ∈ S, ((2 : ℝ) ^ ((m - k) / 2) * (((m - k) / 2)! : ℝ) * (k ! : ℝ))⁻¹
          ≤ ∑ k ∈ S, (1 / 2 : ℝ) ^ ((m - k) / 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hden : (1 : ℝ) ≤ (((m - k) / 2)! : ℝ) * (k ! : ℝ) :=
              one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos _)
                (by exact_mod_cast Nat.factorial_pos _)
            rw [one_div, inv_pow]
            exact inv_anti₀ (by positivity)
              (by rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) hden)
        _ = ∑ s ∈ S.image (fun k ↦ (m - k) / 2), (1 / 2 : ℝ) ^ s := by
            symm
            refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
            obtain ⟨s₁, hs₁⟩ := (Nat.even_sub (Nat.lt_succ_iff.mp hk₁.1)).mpr
              (Nat.even_add.mp hk₁.2)
            obtain ⟨s₂, hs₂⟩ := (Nat.even_sub (Nat.lt_succ_iff.mp hk₂.1)).mpr
              (Nat.even_add.mp hk₂.2)
            omega
        _ ≤ ∑ s ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ s := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun k hk ↦ ?_)
              fun _ _ _ ↦ by positivity
            rw [Finset.mem_filter, Finset.mem_range] at hk
            exact Finset.mem_range.mpr (by omega)
    have hgeom := mul_geom_sum (1 / 2 : ℝ) (m + 1)
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
    linarith
  calc |∑ k ∈ Finset.range (m + 1), ((Polynomial.hermite m).coeff k : ℝ) * w ^ k|
      ≤ ∑ k ∈ Finset.range (m + 1), |((Polynomial.hermite m).coeff k : ℝ) * w ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (m + 1), (m ! : ℝ) * (if Even (m + k) then ((2 : ℝ) ^ ((m - k) / 2) *
          (((m - k) / 2)! : ℝ) * (k ! : ℝ))⁻¹ else 0) * r ^ m := Finset.sum_le_sum hterm
    _ = (m ! : ℝ) * (∑ k ∈ Finset.range (m + 1), (if Even (m + k) then ((2 : ℝ) ^ ((m - k) / 2) *
          (((m - k) / 2)! : ℝ) * (k ! : ℝ))⁻¹ else 0)) * r ^ m := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (m ! : ℝ) * 2 * r ^ m := by gcongr
    _ = 2 * (m ! : ℝ) * r ^ m := by ring

/-- Uniform Gaussian tail integral bound for `b > 0` and `a ≥ 0`. -/
theorem integral_tail_exp_neg_mul_sq {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a) :
    (∫ t in Set.Ioi a, Real.exp (-b * t ^ 2)) +
      (∫ t in Set.Iio (-a), Real.exp (-b * t ^ 2)) ≤
      Real.sqrt (Real.pi / b) * Real.exp (-b * a ^ 2) := by
  have hint : Integrable (fun u : ℝ ↦ Real.exp (-b * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hIoi_eq : (∫ t in Set.Ioi a, Real.exp (-b * t ^ 2)) =
      ∫ u in Set.Ioi 0, Real.exp (-b * (u + a) ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun u ↦ (Set.Ioi 0).indicator
        (fun w ↦ Real.exp (-b * (w + a) ^ 2)) u) (-a)]
    congr 1; ext t
    by_cases ht : a < t
    · simp [Set.mem_Ioi.mpr ht, show 0 < t + -a by linarith]
    · simp [ht, show ¬ 0 < t + -a by linarith]
  have hIio_eq : (∫ t in Set.Iio (-a), Real.exp (-b * t ^ 2)) =
      ∫ t in Set.Ioi a, Real.exp (-b * t ^ 2) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self (fun t ↦ (Set.Ioi a).indicator (fun w ↦ Real.exp (-b * w ^ 2)) t)]
    congr 1; ext t
    by_cases ht : t < -a
    · simp [Set.mem_Iio.mpr ht, Set.mem_Ioi.mpr (by linarith : a < -t)]
    · simp [ht, show ¬ a < -t by linarith]
  have hmono : ∫ u in Set.Ioi 0, Real.exp (-b * (u + a) ^ 2) ≤
      Real.exp (-b * a ^ 2) * ∫ u in Set.Ioi 0, Real.exp (-b * u ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint.comp_add_right a).integrableOn
      (hint.const_mul _).integrableOn measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (mul_nonneg hb.le ha) hu.le])
  have hhalf : 2 * ∫ u in Set.Ioi 0, Real.exp (-b * u ^ 2) ≤ Real.sqrt (Real.pi / b) := by
    have hneg : ∫ u in Set.Iio 0, Real.exp (-b * u ^ 2) =
        ∫ u in Set.Ioi 0, Real.exp (-b * u ^ 2) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self (fun u ↦ (Set.Ioi 0).indicator (fun w ↦ Real.exp (-b * w ^ 2)) u)]
      congr 1; ext u
      by_cases hu : u < 0
      · simp [hu, Set.mem_Ioi.mpr (neg_pos.mpr hu)]
      · simp [hu, show ¬ 0 < -u by linarith]
    have hsum : (∫ u in Set.Iio 0, Real.exp (-b * u ^ 2)) +
        (∫ u in Set.Ioi 0, Real.exp (-b * u ^ 2)) ≤ Real.sqrt (Real.pi / b) := by
      rw [← setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)
        measurableSet_Ioi hint.integrableOn hint.integrableOn, ← integral_gaussian b]
      exact setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    linarith
  rw [hIio_eq, hIoi_eq, ← two_mul, mul_comm (Real.sqrt _)]
  exact ((mul_le_mul_of_nonneg_left hmono two_pos.le).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le)

end Papers.arxiv_2510_07250
