module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mee Seong Im, Clement Kam, Caden Pici,
   "Diagrammatics of information", arXiv:2502.01983 (v1), https://arxiv.org/abs/2502.01983v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Tsallis
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2502_01983.Cathelineau

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shannon Entropy, Joint Entropy, and Real Evaluation of Cathelineau Spaces

Formalization of Sections 3, 4, 8 (entropy and mutual information formulas), and 9 of
`arXiv:2502.01983v1`.

## Main declarations

- `binEntropy_eq_neg_mul_log_abs`, `binEntropy_continuous_on_real`, `binEntropy_symm`,
  `binEntropy_inv`, `binEntropy_four_term`: properties of `Real.binEntropy` on $\mathbb{R}$.
- `entropyBracket`, `entropyBracket_eq_negMulLog`, `entropyBracket_comm`, `entropyBracket_smul`,
  `entropyBracket_cocycle`: diagrammatic entropy bracket and its coboundary identity.
- `evalRealJ`, `evalRealEntropy`, `evalRealBeta`, `evalRealJ_rhoMap`, `evalRealJ_betaEquivJ`,
  `evalRealJ_bracket_half`: real evaluation homomorphisms and nontriviality of `CathelineauJ ℝ`,
  `EntropySpace ℝ`, and `CathelineauBeta ℝ`.
- `finiteShannonEntropy_eq_sum_mul_log_inv`, `sum_entropyBracket_prefix`,
  `shannonEntropy_eq_sum_entropyBracket`, `pmfShannonEntropyReal_eq_sum_entropyBracket`: bridges
  and telescoping expansion on canonical `InformationTheory.finiteShannonEntropy`,
  `InformationTheory.pmfShannonEntropyReal`, and `InformationTheory.shannonEntropyReal`.
- `jointShannonEntropy`, `joint_entropyBracket_properties`, `jointShannonEntropy_two_eq`,
  `jointShannonEntropy_eq_sum_entropyBracket`, `joint_entropy_literal_index_counterexample`,
  `jointEntropyMulti_pmf_eq`, `jointEntropyMulti_entropyBracket_properties`: two-variable and
  $u$-variable joint entropy identities and the erratum counterexample/repair.
- `condEntropyReal_eq_neg_sum_log_div`, `joint_entropy_eq_cond_snd_add_fst`,
  `toReal_mutualInfo_eq_fst_sub_cond`, `toReal_mutualInfo_eq_joint_sub_cond_sub_cond_swap`:
  Section 8 conditional entropy and mutual information identities on canonical `InformationTheory`
  carriers.
- `inv_add_mul_entropyBracket`, `entropyBracket_self`, `half_mul_entropyBracket_one_one`,
  `entropyBracket_not_linear_left`, `bracket_not_linear_left_real`: Section 9 identities and
  non-linearity.

## Source correspondence

Formalizes Section 3 (`lemma_entropy_basic`, `prop:4_term_relation_entropy`,
`lemma_Cath_properties`, Lemma at `main.tex:786-792`, `thm_entropy_inner_prod`), Section 4
(`proposition:joint_entropy_inner_product`, `prop_joint_entropy_two`,
`thm_relating_entropy_inner_2`, `proposition:joint_entropy_general_inner_product`), Section 8
conditional entropy and mutual information formulas (`main.tex:1443-1484`), and Section 9
(`section_basic_properties`, `main.tex:1487-1529`) of `arXiv:2502.01983v1`.

## Formalization Notes

In `main.tex:1143-1151` (Theorem `thm_relating_entropy_inner_2`), the second arguments in the two
sums contain indexing typos ($p_{i, j+1}$ in place of $p_{i, k+1}$ and $p_{i \ell}$ in place of
$p_{k+1, \ell}$). Both the repaired identity (`jointShannonEntropy_eq_sum_entropyBracket`) and a
concrete counterexample on a $2 \times 2$ distribution with strictly positive entries
(`joint_entropy_literal_index_counterexample`) are proved below.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_01983

open scoped BigOperators

/-! ### Section 3.1: Extended binary entropy and the 4-term functional equation -/

section BinaryEntropy

private lemma negMulLog_neg (x : ℝ) : Real.negMulLog (-x) = -Real.negMulLog x := by
  simp [Real.negMulLog, Real.log_neg_eq_log]

private lemma mul_negMulLog_div {x y : ℝ} (hy : y ≠ 0) :
    y * Real.negMulLog (x / y) = Real.negMulLog x - (x / y) * Real.negMulLog y := by
  have h := Real.negMulLog_mul (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  linarith

private lemma mul_binEntropy_div {x y : ℝ} (hy : y ≠ 0) :
    y * Real.binEntropy (x / y) =
      Real.negMulLog x + Real.negMulLog (y - x) - Real.negMulLog y := by
  have hsub : 1 - x / y = (y - x) / y := by field_simp [hy]
  have hcoeff : x / y + (y - x) / y = 1 := by field_simp [hy]; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hsub, mul_add,
    mul_negMulLog_div hy, mul_negMulLog_div hy]
  calc
    Real.negMulLog x - x / y * Real.negMulLog y +
        (Real.negMulLog (y - x) - (y - x) / y * Real.negMulLog y)
        = Real.negMulLog x + Real.negMulLog (y - x) -
            (x / y + (y - x) / y) * Real.negMulLog y := by ring
    _ = Real.negMulLog x + Real.negMulLog (y - x) - Real.negMulLog y := by
          rw [hcoeff, one_mul]

/-- Extended binary entropy on $\mathbb{R}$ (`main.tex:581-585`, Eq. `eqn:two_term_entropy`):
`Real.binEntropy p` coincides with $-p \log |p| - (1 - p) \log |1 - p|$ on all of $\mathbb{R}$. -/
theorem binEntropy_eq_neg_mul_log_abs (p : ℝ) :
    Real.binEntropy p = -p * Real.log |p| - (1 - p) * Real.log |1 - p| := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    Real.log_abs, Real.log_abs]
  ring

/-- Continuity of extended binary entropy $H : \mathbb{R} \to \mathbb{R}$ (`main.tex:586`). -/
theorem binEntropy_continuous_on_real : Continuous Real.binEntropy :=
  Real.binEntropy_continuous

/-- Reflection symmetry (`main.tex:590-594`, Lemma `lemma_entropy_basic`): $H(a) = H(1 - a)$. -/
theorem binEntropy_symm (a : ℝ) : Real.binEntropy a = Real.binEntropy (1 - a) :=
  (Real.binEntropy_one_sub a).symm

/-- Inversion identity (`main.tex:590-594`, Lemma `lemma_entropy_basic`):
$H(a^{-1}) = -a^{-1} H(a)$ for $a \ne 0$. -/
theorem binEntropy_inv {a : ℝ} (ha : a ≠ 0) :
    Real.binEntropy a⁻¹ = -a⁻¹ * Real.binEntropy a := by
  have hmul : a * Real.binEntropy a⁻¹ = -Real.binEntropy a := by
    rw [← one_div, mul_binEntropy_div ha, Real.negMulLog_one, zero_add]
    have hneg : a - 1 = -(1 - a) := by ring
    rw [hneg, negMulLog_neg, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  calc
    Real.binEntropy a⁻¹ = a⁻¹ * (a * Real.binEntropy a⁻¹) := by
      rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ = -a⁻¹ * Real.binEntropy a := by rw [hmul]; ring

/-- Proposition `prop:4_term_relation_entropy` (`main.tex:628-631`, Eq.
`eq_four_term_relation_entropy`): for $p \ne 0, 1$ and $q \in \mathbb{R}$,
$H(p) - H(q) + p H(q / p) + (1 - p) H((1 - q) / (1 - p)) = 0$. -/
theorem binEntropy_four_term {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (q : ℝ) :
    Real.binEntropy p - Real.binEntropy q + p * Real.binEntropy (q / p) +
      (1 - p) * Real.binEntropy ((1 - q) / (1 - p)) = 0 := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have hsub : 1 - p - (1 - q) = -(p - q) := by ring
  rw [mul_binEntropy_div hp0, mul_binEntropy_div h1p,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub q, hsub, negMulLog_neg]
  ring

end BinaryEntropy

/-! ### Section 3.1: Diagrammatic entropy bracket and real evaluation of Cathelineau spaces -/

section EntropyBracket

/-- Diagrammatic entropy bracket $\langle p_1, p_2 \rangle$ on $\mathbb{R}$
(`main.tex:673-680`, Eq. `eqn_diagrammatic_entropy`). -/
def entropyBracket (p₁ p₂ : ℝ) : ℝ :=
  if p₁ + p₂ = 0 then 0 else (p₁ + p₂) * Real.binEntropy (p₁ / (p₁ + p₂))

/-- Evaluation of `entropyBracket` when $p_1 + p_2 = 0$. -/
theorem entropyBracket_of_add_eq_zero {p₁ p₂ : ℝ} (h : p₁ + p₂ = 0) :
    entropyBracket p₁ p₂ = 0 := by
  simp [entropyBracket, h]

/-- Evaluation of `entropyBracket` when $p_1 + p_2 \ne 0$. -/
theorem entropyBracket_of_add_ne_zero {p₁ p₂ : ℝ} (h : p₁ + p₂ ≠ 0) :
    entropyBracket p₁ p₂ = (p₁ + p₂) * Real.binEntropy (p₁ / (p₁ + p₂)) := by
  simp [entropyBracket, h]

/-- Coboundary identity for `entropyBracket`:
$\langle p_1, p_2 \rangle = \mathrm{negMulLog}(p_1) + \mathrm{negMulLog}(p_2)
  - \mathrm{negMulLog}(p_1 + p_2)$. -/
theorem entropyBracket_eq_negMulLog (p₁ p₂ : ℝ) :
    entropyBracket p₁ p₂ =
      Real.negMulLog p₁ + Real.negMulLog p₂ - Real.negMulLog (p₁ + p₂) := by
  by_cases h : p₁ + p₂ = 0
  · have hp₂ : p₂ = -p₁ := eq_neg_of_add_eq_zero_right h
    rw [entropyBracket_of_add_eq_zero h, h, Real.negMulLog_zero, sub_zero, hp₂, negMulLog_neg,
      add_neg_cancel]
  · rw [entropyBracket_of_add_ne_zero h, mul_binEntropy_div h]
    have hsub : p₁ + p₂ - p₁ = p₂ := by ring
    rw [hsub]

/-- Right vanishing of `entropyBracket`: $\langle p, 0 \rangle = 0$. -/
@[simp]
theorem entropyBracket_zero_right (p : ℝ) : entropyBracket p 0 = 0 := by
  rw [entropyBracket_eq_negMulLog, Real.negMulLog_zero, add_zero, add_zero, sub_self]

/-- Left vanishing of `entropyBracket`: $\langle 0, p \rangle = 0$. -/
@[simp]
theorem entropyBracket_zero_left (p : ℝ) : entropyBracket 0 p = 0 := by
  rw [entropyBracket_eq_negMulLog, Real.negMulLog_zero, zero_add, zero_add, sub_self]

/-- Complementary bracket evaluation: $\langle p, 1 - p \rangle = H(p)$. -/
@[simp]
theorem entropyBracket_one_sub (p : ℝ) : entropyBracket p (1 - p) = Real.binEntropy p := by
  have h1 : p + (1 - p) = 1 := by ring
  rw [entropyBracket_of_add_ne_zero (h1.symm ▸ one_ne_zero), h1, one_mul, div_one]

/-- Symmetry (`main.tex:685-688`, Lemma `lemma_Cath_properties`):
$\langle p_1, p_2 \rangle = \langle p_2, p_1 \rangle$. -/
theorem entropyBracket_comm (p₁ p₂ : ℝ) : entropyBracket p₁ p₂ = entropyBracket p₂ p₁ := by
  rw [entropyBracket_eq_negMulLog, entropyBracket_eq_negMulLog, add_comm p₁ p₂,
    add_comm (Real.negMulLog p₁)]

/-- Scaling (`main.tex:685-688`, Lemma `lemma_Cath_properties`):
$\langle c p_1, c p_2 \rangle = c \langle p_1, p_2 \rangle$. -/
theorem entropyBracket_smul (c p₁ p₂ : ℝ) :
    entropyBracket (c * p₁) (c * p₂) = c * entropyBracket p₁ p₂ := by
  rw [entropyBracket_eq_negMulLog, entropyBracket_eq_negMulLog, ← mul_add,
    Real.negMulLog_mul, Real.negMulLog_mul, Real.negMulLog_mul]
  ring

/-- The $2$-cocycle relation (`main.tex:685-688`, Lemma `lemma_Cath_properties`):
$\langle p_1, p_2 + p_3 \rangle + \langle p_2, p_3 \rangle =
  \langle p_1 + p_2, p_3 \rangle + \langle p_1, p_2 \rangle$. -/
theorem entropyBracket_cocycle (p₁ p₂ p₃ : ℝ) :
    entropyBracket p₁ (p₂ + p₃) + entropyBracket p₂ p₃ =
      entropyBracket (p₁ + p₂) p₃ + entropyBracket p₁ p₂ := by
  rw [entropyBracket_eq_negMulLog, entropyBracket_eq_negMulLog,
    entropyBracket_eq_negMulLog, entropyBracket_eq_negMulLog, add_assoc]
  ring

/-- Canonical $\mathbb{R}$-linear evaluation homomorphism $J(\mathbb{R}) \to_{\mathbb{R}}
\mathbb{R}$ sending $\langle p_1, p_2 \rangle \mapsto \mathrm{entropyBracket}\, p_1\, p_2$. -/
def evalRealJ : CathelineauJ ℝ →ₗ[ℝ] ℝ :=
  liftJ entropyBracket entropyBracket_comm
    (fun c a b ↦ by simpa [smul_eq_mul] using entropyBracket_smul c a b)
    entropyBracket_cocycle

/-- Evaluation of `evalRealJ` on a generator $\langle p_1, p_2 \rangle$. -/
@[simp]
theorem evalRealJ_bracket (p₁ p₂ : ℝ) : evalRealJ (bracket p₁ p₂) = entropyBracket p₁ p₂ :=
  liftJ_bracket _ _ _ _ p₁ p₂

/-- Canonical $\mathbb{R}$-linear evaluation homomorphism $H(\mathbb{R}) \to_{\mathbb{R}}
\mathbb{R}$ sending $H(a) \mapsto \mathrm{Real.binEntropy}\, a$. -/
def evalRealEntropy : EntropySpace ℝ →ₗ[ℝ] ℝ :=
  liftEntropy Real.binEntropy Real.binEntropy_zero Real.binEntropy_one
    binEntropy_symm
    (fun _ ha ↦ by simpa [smul_eq_mul] using binEntropy_inv ha)
    (fun _ b ha0 ha1 ↦ by simpa [smul_eq_mul] using binEntropy_four_term ha0 ha1 b)

/-- Evaluation of `evalRealEntropy` on a generator $H(a)$. -/
@[simp]
theorem evalRealEntropy_entropyGen (a : ℝ) :
    evalRealEntropy (entropyGen a) = Real.binEntropy a :=
  liftEntropy_entropyGen _ _ _ _ _ _ a

/-- Canonical $\mathbb{R}$-linear evaluation homomorphism $\beta(\mathbb{R}) \to_{\mathbb{R}}
\mathbb{R}$ sending $[a] \mapsto \mathrm{Real.binEntropy}\, a$. -/
def evalRealBeta : CathelineauBeta ℝ →ₗ[ℝ] ℝ :=
  liftBeta Real.binEntropy Real.binEntropy_zero Real.binEntropy_one
    (fun _ b ha0 ha1 _ ↦ by simpa [smul_eq_mul] using binEntropy_four_term ha0 ha1 b)

/-- Evaluation of `evalRealBeta` on a generator $[a]$. -/
@[simp]
theorem evalRealBeta_betaGen (a : ℝ) : evalRealBeta (betaGen a) = Real.binEntropy a :=
  liftBeta_betaGen _ _ _ _ a

/-- Compatibility of `evalRealJ` and `evalRealEntropy` along $\rho : H(\mathbb{R}) \to
J(\mathbb{R})$. -/
@[simp]
theorem evalRealJ_rhoMap (x : EntropySpace ℝ) : evalRealJ (rhoMap x) = evalRealEntropy x := by
  have h : evalRealJ.comp rhoMap = evalRealEntropy := hom_ext_entropy (fun a ↦ by simp)
  exact congrArg (fun φ ↦ φ x) h

/-- Compatibility of `evalRealJ` and `evalRealBeta` along `betaEquivJ`. -/
@[simp]
theorem evalRealJ_betaEquivJ (x : CathelineauBeta ℝ) :
    evalRealJ (betaEquivJ x) = evalRealBeta x := by
  have h : evalRealJ.comp betaEquivJ.toLinearMap = evalRealBeta := hom_ext_beta (fun a ↦ by simp)
  exact congrArg (fun φ ↦ φ x) h

/-- Evaluation of `evalRealJ` on $\langle 1/2, 1/2 \rangle$ equals $\log 2$. -/
theorem evalRealJ_bracket_half : evalRealJ (bracket (1 / 2 : ℝ) (1 / 2)) = Real.log 2 := by
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [evalRealJ_bracket, entropyBracket_of_add_ne_zero (hsum.symm ▸ one_ne_zero), hsum, one_mul,
    div_one, one_div, Real.binEntropy_two_inv]

/-- Nontriviality of $J(\mathbb{R})$, witnessed by $\langle 1/2, 1/2 \rangle \ne 0$. -/
instance instNontrivialCathelineauJReal : Nontrivial (CathelineauJ ℝ) :=
  ⟨bracket (1 / 2 : ℝ) (1 / 2), 0, fun h ↦ by
    have hv := congrArg evalRealJ h
    rw [evalRealJ_bracket_half, map_zero] at hv
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' hv⟩

/-- Nontriviality of $H(\mathbb{R})$, witnessed by $H(1/2) \ne 0$. -/
instance instNontrivialEntropySpaceReal : Nontrivial (EntropySpace ℝ) :=
  ⟨entropyGen (1 / 2 : ℝ), 0, fun h ↦
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' <| by
      simpa [one_div] using congrArg evalRealEntropy h⟩

/-- Nontriviality of $\beta(\mathbb{R})$, witnessed by $[1/2] \ne 0$. -/
instance instNontrivialCathelineauBetaReal : Nontrivial (CathelineauBeta ℝ) :=
  ⟨betaGen (1 / 2 : ℝ), 0, fun h ↦
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' <| by
      simpa [one_div] using congrArg evalRealBeta h⟩

/-- Lemma (`main.tex:786-792`): if $p_1 + p_2 = 1$, then $H(p_1) = H(p_2)$. -/
theorem binEntropy_eq_of_add_eq_one {p₁ p₂ : ℝ} (h : p₁ + p₂ = 1) :
    Real.binEntropy p₁ = Real.binEntropy p₂ := by
  have h1 : entropyBracket p₁ p₂ = Real.binEntropy p₁ := by
    rw [entropyBracket_of_add_ne_zero (h.symm ▸ one_ne_zero), h, one_mul, div_one]
  have h' : p₂ + p₁ = 1 := by linarith
  have h2 : entropyBracket p₂ p₁ = Real.binEntropy p₂ := by
    rw [entropyBracket_of_add_ne_zero (h'.symm ▸ one_ne_zero), h', one_mul, div_one]
  rw [← h1, ← h2, entropyBracket_comm]

end EntropyBracket

/-! ### Section 3.1: Finite Shannon entropy and telescoping bracket expansion -/

section FiniteShannonEntropy

/-- Self-information expectation identity (`main.tex:1476-1477`):
$H(p) = \sum_i p_i \log(1 / p_i) = \mathbb{E}[I(X)]$. -/
theorem finiteShannonEntropy_eq_sum_mul_log_inv {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    InformationTheory.finiteShannonEntropy p = ∑ i : ι, p i * Real.log (1 / p i) := by
  rw [InformationTheory.finiteShannonEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_div, Real.log_inv]
  ring

/-- Bridge between `InformationTheory.finiteShannonEntropy` and
`InformationTheory.pmfShannonEntropyReal`. -/
theorem finiteShannonEntropy_pmf_eq {ι : Type*} [Fintype ι] (p : PMF ι) :
    InformationTheory.finiteShannonEntropy (fun i ↦ (p i).toReal) =
      InformationTheory.pmfShannonEntropyReal p := by
  rw [InformationTheory.finiteShannonEntropy_eq_sum_negMulLog,
    InformationTheory.pmfShannonEntropyReal_def]

/-- Bridge between `InformationTheory.finiteShannonEntropy` and
`InformationTheory.shannonEntropyReal`. -/
theorem finiteShannonEntropy_measure_eq {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (μ : MeasureTheory.Measure ι) :
    InformationTheory.finiteShannonEntropy (fun i ↦ μ.real {i}) =
      InformationTheory.shannonEntropyReal μ := by
  rw [InformationTheory.finiteShannonEntropy_eq_sum_negMulLog,
    InformationTheory.shannonEntropyReal_def]

private lemma pmf_sum_toReal_eq_one {ι : Type*} [Fintype ι] (p : PMF ι) :
    ∑ i : ι, (p i).toReal = 1 := by
  have h1 : ∑ i : ι, p i = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun i _ ↦ p.apply_ne_top i), h1, ENNReal.toReal_one]

/-- General telescoping identity for `entropyBracket` along prefix sums for any `n : ℕ` and
`p : Fin n → ℝ`. -/
theorem sum_entropyBracket_prefix (n : ℕ) (p : Fin n → ℝ) :
    ∑ j : Fin (n - 1),
        entropyBracket (∑ i : Fin n with i.val ≤ j.val, p i) (p ⟨j.val + 1, by omega⟩) =
      (∑ i : Fin n, Real.negMulLog (p i)) - Real.negMulLog (∑ i : Fin n, p i) := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      let q : Fin (k + 1) → ℝ := fun i ↦ p i.castSucc
      change ∑ j : Fin (k + 1),
          entropyBracket (∑ i : Fin (k + 2) with i.val ≤ j.val, p i)
            (p ⟨j.val + 1, by omega⟩) =
        (∑ i : Fin (k + 2), Real.negMulLog (p i)) - Real.negMulLog (∑ i : Fin (k + 2), p i)
      rw [Fin.sum_univ_castSucc]
      have hprefix_lt : ∀ j : Fin k,
          (∑ i : Fin (k + 2) with i.val ≤ j.castSucc.val, p i) =
            ∑ i : Fin (k + 1) with i.val ≤ j.val, q i := fun j ↦ by
        have hlast : ¬ (Fin.last (k + 1)).val ≤ j.castSucc.val := by
          simp only [Fin.val_last, Fin.val_castSucc]; omega
        rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
        simp only [hlast, ↓reduceIte, add_zero]
        rfl
      have hprefix_last :
          (∑ i : Fin (k + 2) with i.val ≤ (Fin.last k).val, p i) = ∑ i : Fin (k + 1), q i := by
        have hlast : ¬ (Fin.last (k + 1)).val ≤ (Fin.last k).val := by simp
        rw [Finset.sum_filter, Fin.sum_univ_castSucc]
        simp only [hlast, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i.castSucc.val ≤ (Fin.last k).val := by
          simp only [Fin.val_castSucc, Fin.val_last]; omega
        simp only [hi, ↓reduceIte, q]
      have hhead :
          ∑ j : Fin k,
              entropyBracket (∑ i : Fin (k + 2) with i.val ≤ j.castSucc.val, p i)
                (p ⟨j.castSucc.val + 1, by omega⟩) =
            (∑ i : Fin (k + 1), Real.negMulLog (q i)) -
              Real.negMulLog (∑ i : Fin (k + 1), q i) := by
        have hcongr :
            ∑ j : Fin k,
                entropyBracket (∑ i : Fin (k + 2) with i.val ≤ j.castSucc.val, p i)
                  (p ⟨j.castSucc.val + 1, by omega⟩) =
              ∑ j : Fin k,
                entropyBracket (∑ i : Fin (k + 1) with i.val ≤ j.val, q i)
                  (q ⟨j.val + 1, by omega⟩) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hprefix_lt j]; rfl
        rw [hcongr]
        exact ih q
      have hlast_idx : (⟨(Fin.last k).val + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
        ext; simp
      rw [hhead, hprefix_last, hlast_idx, entropyBracket_eq_negMulLog,
        Fin.sum_univ_castSucc (f := p), Fin.sum_univ_castSucc (f := fun i ↦ Real.negMulLog (p i))]
      change (∑ i : Fin (k + 1), Real.negMulLog (q i)) - Real.negMulLog (∑ i : Fin (k + 1), q i) +
          (Real.negMulLog (∑ i : Fin (k + 1), q i) + Real.negMulLog (p (Fin.last (k + 1))) -
            Real.negMulLog ((∑ i : Fin (k + 1), q i) + p (Fin.last (k + 1)))) =
        (∑ i : Fin (k + 1), Real.negMulLog (q i)) + Real.negMulLog (p (Fin.last (k + 1))) -
          Real.negMulLog ((∑ i : Fin (k + 1), q i) + p (Fin.last (k + 1)))
      ring

/-- Proposition `thm_entropy_inner_prod` (`main.tex:943-952`, Eq. `eqn_relating_entropy_inner`):
for any family $p : \mathrm{Fin}\, n \to \mathbb{R}$ summing to $1$ (in particular $n \ge 3$),
$H(p_1, \ldots, p_n) = \sum_{j=2}^{n} \langle \sum_{i=1}^{j-1} p_i, p_j \rangle$. -/
theorem shannonEntropy_eq_sum_entropyBracket {n : ℕ} (p : Fin n → ℝ)
    (hsum : ∑ i : Fin n, p i = 1) :
    InformationTheory.finiteShannonEntropy p =
      ∑ j : Fin (n - 1),
        entropyBracket (∑ i : Fin n with i.val ≤ j.val, p i) (p ⟨j.val + 1, by omega⟩) := by
  rw [sum_entropyBracket_prefix, hsum, Real.negMulLog_one, sub_zero,
    InformationTheory.finiteShannonEntropy_eq_sum_negMulLog]

/-- Canonical `PMF` form of Proposition `thm_entropy_inner_prod` on `Fin n`. -/
theorem pmfShannonEntropyReal_eq_sum_entropyBracket {n : ℕ} (p : PMF (Fin n)) :
    InformationTheory.pmfShannonEntropyReal p =
      ∑ j : Fin (n - 1),
        entropyBracket (∑ i : Fin n with i.val ≤ j.val, (p i).toReal)
          (p ⟨j.val + 1, by omega⟩).toReal := by
  rw [← finiteShannonEntropy_pmf_eq]
  exact shannonEntropy_eq_sum_entropyBracket (fun i ↦ (p i).toReal) (pmf_sum_toReal_eq_one p)

end FiniteShannonEntropy

/-! ### Section 4: Joint entropy of two and $u$ random variables -/

section JointEntropy

/-- Joint Shannon entropy $H(p_X, p_Y) = -\sum_i \sum_j p_{ij} \log p_{ij}$
(`main.tex:1040-1044`, Eq. `eqn:joint_entropy_prob`), defined directly via canonical
`InformationTheory.finiteShannonEntropy` on the product alphabet. -/
def jointShannonEntropy {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → κ → ℝ) : ℝ :=
  InformationTheory.finiteShannonEntropy (Function.uncurry p)

/-- Expression of `jointShannonEntropy` in terms of `Real.negMulLog`. -/
theorem jointShannonEntropy_eq_sum_negMulLog {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → κ → ℝ) :
    jointShannonEntropy p = ∑ i : ι, ∑ j : κ, Real.negMulLog (p i j) := by
  rw [jointShannonEntropy, InformationTheory.finiteShannonEntropy_eq_sum_negMulLog,
    Fintype.sum_prod_type]
  rfl

/-- Bridge between `jointShannonEntropy` and `InformationTheory.pmfShannonEntropyReal`. -/
theorem jointShannonEntropy_pmf_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (p : PMF (ι × κ)) :
    jointShannonEntropy (fun i j ↦ (p (i, j)).toReal) =
      InformationTheory.pmfShannonEntropyReal p := by
  rw [jointShannonEntropy_eq_sum_negMulLog, InformationTheory.pmfShannonEntropyReal_def,
    Fintype.sum_prod_type]

/-- Bridge between `jointShannonEntropy` and `InformationTheory.shannonEntropyReal`. -/
theorem jointShannonEntropy_measure_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace ι] [MeasurableSpace κ] (ρ : MeasureTheory.Measure (ι × κ)) :
    jointShannonEntropy (fun i j ↦ ρ.real {(i, j)}) =
      InformationTheory.shannonEntropyReal ρ := by
  rw [jointShannonEntropy_eq_sum_negMulLog, InformationTheory.shannonEntropyReal_def,
    Fintype.sum_prod_type]

/-- Proposition `proposition:joint_entropy_inner_product` (`main.tex:1055-1058`, Eq.
`eqn:joint_entropy_inner_product`): `entropyBracket` on joint probabilities satisfies symmetry,
scaling, and the $2$-cocycle relation. -/
theorem joint_entropyBracket_properties {ι κ : Type*} (p : ι → κ → ℝ) :
    (∀ i j l k, entropyBracket (p i j) (p l k) = entropyBracket (p l k) (p i j)) ∧
    (∀ (c : ℝ) i j l k,
      entropyBracket (c * p i j) (c * p l k) = c * entropyBracket (p i j) (p l k)) ∧
    (∀ i₁ j₁ i₂ j₂ i₃ j₃,
      entropyBracket (p i₁ j₁) (p i₂ j₂ + p i₃ j₃) + entropyBracket (p i₂ j₂) (p i₃ j₃) =
        entropyBracket (p i₁ j₁ + p i₂ j₂) (p i₃ j₃) + entropyBracket (p i₁ j₁) (p i₂ j₂)) :=
  ⟨fun i j l k ↦ entropyBracket_comm (p i j) (p l k),
   fun c i j l k ↦ entropyBracket_smul c (p i j) (p l k),
   fun i₁ j₁ i₂ j₂ i₃ j₃ ↦ entropyBracket_cocycle (p i₁ j₁) (p i₂ j₂) (p i₃ j₃)⟩

/-- Proposition `prop_joint_entropy_two` (`main.tex:1063-1069`): for a $2 \times 2$ joint
distribution summing to $1$,
$H(p_X, p_Y) = \langle p_{11}, p_{21} \rangle + \langle p_{12}, p_{22} \rangle
  + \langle p_{11} + p_{21}, p_{12} + p_{22} \rangle$. -/
theorem jointShannonEntropy_two_eq (p : Fin 2 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 2, ∑ j : Fin 2, p i j = 1) :
    jointShannonEntropy p =
      entropyBracket (p 0 0) (p 1 0) + entropyBracket (p 0 1) (p 1 1) +
        entropyBracket (p 0 0 + p 1 0) (p 0 1 + p 1 1) := by
  simp only [Fin.sum_univ_two] at hsum
  have hsum' : p 0 0 + p 1 0 + (p 0 1 + p 1 1) = 1 := by linarith
  rw [jointShannonEntropy_eq_sum_negMulLog, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    entropyBracket_eq_negMulLog, entropyBracket_eq_negMulLog, entropyBracket_eq_negMulLog, hsum',
    Real.negMulLog_one]
  ring

/-- Theorem `thm_relating_entropy_inner_2` (repaired, `main.tex:1143-1151`): for
$p : \mathrm{Fin}\, n \to \mathrm{Fin}\, m \to \mathbb{R}$ summing to $1$,
$H(p_X, p_Y) = \sum_{i=1}^n \sum_{k=1}^{m-1} \langle \sum_{j=1}^k p_{ij}, p_{i, k+1} \rangle +
  \sum_{k=1}^{n-1} \langle \sum_{i=1}^k \sum_{j=1}^m p_{ij}, \sum_{\ell=1}^m p_{k+1,\ell} \rangle$.
-/
theorem jointShannonEntropy_eq_sum_entropyBracket {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (hsum : ∑ i : Fin n, ∑ j : Fin m, p i j = 1) :
    jointShannonEntropy p =
      (∑ i : Fin n, ∑ k : Fin (m - 1),
        entropyBracket (∑ j : Fin m with j.val ≤ k.val, p i j)
          (p i ⟨k.val + 1, by omega⟩)) +
      ∑ k : Fin (n - 1),
        entropyBracket (∑ i : Fin n with i.val ≤ k.val, ∑ j : Fin m, p i j)
          (∑ l : Fin m, p ⟨k.val + 1, by omega⟩ l) := by
  have hrows :
      ∑ i : Fin n, ∑ k : Fin (m - 1),
          entropyBracket (∑ j : Fin m with j.val ≤ k.val, p i j)
            (p i ⟨k.val + 1, by omega⟩) =
        (∑ i : Fin n, ∑ j : Fin m, Real.negMulLog (p i j)) -
          ∑ i : Fin n, Real.negMulLog (∑ j : Fin m, p i j) := by
    simp_rw [sum_entropyBracket_prefix m]
    rw [Finset.sum_sub_distrib]
  have hmarg :
      ∑ k : Fin (n - 1),
          entropyBracket (∑ i : Fin n with i.val ≤ k.val, ∑ j : Fin m, p i j)
            (∑ l : Fin m, p ⟨k.val + 1, by omega⟩ l) =
        (∑ i : Fin n, Real.negMulLog (∑ j : Fin m, p i j)) -
          Real.negMulLog (∑ i : Fin n, ∑ j : Fin m, p i j) :=
    sum_entropyBracket_prefix n (fun i ↦ ∑ j : Fin m, p i j)
  rw [hrows, hmarg, hsum, Real.negMulLog_one, jointShannonEntropy_eq_sum_negMulLog]
  ring

/-- Canonical `PMF` form of Theorem `thm_relating_entropy_inner_2` on `Fin n × Fin m`. -/
theorem pmfShannonEntropyReal_prod_eq_sum_entropyBracket {n m : ℕ} (p : PMF (Fin n × Fin m)) :
    InformationTheory.pmfShannonEntropyReal p =
      (∑ i : Fin n, ∑ k : Fin (m - 1),
        entropyBracket (∑ j : Fin m with j.val ≤ k.val, (p (i, j)).toReal)
          (p (i, ⟨k.val + 1, by omega⟩)).toReal) +
      ∑ k : Fin (n - 1),
        entropyBracket (∑ i : Fin n with i.val ≤ k.val, ∑ j : Fin m, (p (i, j)).toReal)
          (∑ l : Fin m, (p (⟨k.val + 1, by omega⟩, l)).toReal) := by
  rw [← jointShannonEntropy_pmf_eq]
  refine jointShannonEntropy_eq_sum_entropyBracket (fun i j ↦ (p (i, j)).toReal) ?_
  rw [← Fintype.sum_prod_type (f := fun z : Fin n × Fin m ↦ (p z).toReal)]
  exact pmf_sum_toReal_eq_one p

/-- Concrete counterexample to the literal indexing in Theorem `thm_relating_entropy_inner_2`
(`main.tex:1143-1151`): on the genuine $2 \times 2$ probability distribution
$p_{11} = p_{12} = 1/6$, $p_{21} = p_{22} = 1/3$ (strictly in $(0, 1)$, summing to $1$), using
index $k$ rather than $k + 1$ in the second sum disagrees with $H(p)$. -/
theorem joint_entropy_literal_index_counterexample :
    ∃ p : Fin 2 → Fin 2 → ℝ,
      (∀ i j, 0 < p i j ∧ p i j < 1) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, p i j = 1) ∧
      jointShannonEntropy p ≠
        (∑ i : Fin 2, ∑ k : Fin 1,
          entropyBracket (∑ j : Fin 2 with j.val ≤ k.val, p i j)
            (p i ⟨k.val + 1, by omega⟩)) +
        ∑ k : Fin 1,
          entropyBracket (∑ i : Fin 2 with i.val ≤ k.val, ∑ j : Fin 2, p i j)
            (∑ l : Fin 2, p ⟨k.val, by omega⟩ l) := by
  let p : Fin 2 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then (1 / 6 : ℝ) else 1 / 3
  refine ⟨p, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [p],
    by simp only [Fin.sum_univ_two, p]; norm_num, ?_⟩
  intro heq
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2, p i j = 1 := by simp only [Fin.sum_univ_two, p]; norm_num
  rw [jointShannonEntropy_eq_sum_entropyBracket p hsum] at heq
  have hsub := add_left_cancel heq
  have hbr_eq : entropyBracket (1 / 3 : ℝ) (2 / 3) = entropyBracket (1 / 3 : ℝ) (1 / 3) := by
    change (∑ k : Fin 1, entropyBracket (∑ i : Fin 2 with i.val ≤ k.val, ∑ j : Fin 2, p i j)
        (∑ l : Fin 2, p ⟨k.val + 1, by omega⟩ l)) =
      ∑ k : Fin 1, entropyBracket (∑ i : Fin 2 with i.val ≤ k.val, ∑ j : Fin 2, p i j)
        (∑ l : Fin 2, p ⟨k.val, by omega⟩ l) at hsub
    simp only [Fin.sum_univ_one, Fin.val_zero] at hsub
    have h1 : (∑ i : Fin 2 with i.val ≤ 0, ∑ j : Fin 2, p i j) = (1 / 3 : ℝ) := by
      have h0 : (0 : Fin 2).val ≤ 0 := by simp
      have h1' : ¬ (1 : Fin 2).val ≤ 0 := by simp
      rw [Finset.sum_filter, Fin.sum_univ_two]
      simp only [h0, h1', ↓reduceIte, add_zero, Fin.sum_univ_two]
      norm_num [p]
    have h2 : (∑ l : Fin 2, p ⟨0 + 1, by omega⟩ l) = (2 / 3 : ℝ) := by
      rw [Fin.sum_univ_two]
      change (if (1 : Fin 2) = 0 then (1 / 6 : ℝ) else 1 / 3) +
        (if (1 : Fin 2) = 0 then (1 / 6 : ℝ) else 1 / 3) = 2 / 3
      norm_num
    have h3 : (∑ l : Fin 2, p ⟨0, by omega⟩ l) = (1 / 3 : ℝ) := by
      rw [Fin.sum_univ_two]
      change (if (0 : Fin 2) = 0 then (1 / 6 : ℝ) else 1 / 3) +
        (if (0 : Fin 2) = 0 then (1 / 6 : ℝ) else 1 / 3) = 1 / 3
      norm_num
    rw [h1, h2, h3] at hsub
    exact hsub
  have hlhs : entropyBracket (1 / 3 : ℝ) (2 / 3) = Real.log 3 - (2 / 3 : ℝ) * Real.log 2 := by
    have h13 : (1 / 3 : ℝ) + 2 / 3 = 1 := by norm_num
    rw [entropyBracket_eq_negMulLog, h13, Real.negMulLog_one, sub_zero, Real.negMulLog,
      Real.negMulLog, Real.log_div one_ne_zero (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0), Real.log_one]
    ring
  have hrhs : entropyBracket (1 / 3 : ℝ) (1 / 3) = (2 / 3 : ℝ) * Real.log 2 := by
    have hhalf : (1 / 3 : ℝ) / (1 / 3 + 1 / 3) = 2⁻¹ := by norm_num
    rw [entropyBracket_of_add_ne_zero (by norm_num : (1 / 3 : ℝ) + 1 / 3 ≠ 0), hhalf,
      Real.binEntropy_two_inv]
    ring
  rw [hlhs, hrhs] at hbr_eq
  have hlog : Real.log ((3 : ℝ) ^ 3) = Real.log ((2 : ℝ) ^ 4) := by
    rw [Real.log_pow, Real.log_pow]; push_cast; linarith
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
  norm_num at hexp

/-- Joint Shannon entropy $H(p_{X_1}, \ldots, p_{X_u}) = -\sum_J p_{I_J} \log p_{I_J}$ of $u$
discrete random variables (`main.tex:1179-1194`, Eqs. `eqn:joint_entropy_generalized`,
`eqn_joint_entropy_u_cmpt`), expressed directly via canonical
`InformationTheory.finiteShannonEntropy` and bridged to `InformationTheory.pmfShannonEntropyReal`.
-/
theorem jointEntropyMulti_pmf_eq {u : ℕ} {k : Fin u → ℕ} (p : PMF (∀ r : Fin u, Fin (k r))) :
    InformationTheory.finiteShannonEntropy (fun J ↦ (p J).toReal) =
      InformationTheory.pmfShannonEntropyReal p :=
  finiteShannonEntropy_pmf_eq p

/-- Proposition `proposition:joint_entropy_general_inner_product` (`main.tex:1197-1207`, Eq.
`eqn:joint_entropy_u_rv`): for $u$ discrete random variables with joint distribution $p$,
`entropyBracket` satisfies symmetry, scaling, and the $2$-cocycle relation. -/
theorem jointEntropyMulti_entropyBracket_properties {u : ℕ} {k : Fin u → ℕ}
    (p : (∀ r : Fin u, Fin (k r)) → ℝ) :
    (∀ J J', entropyBracket (p J) (p J') = entropyBracket (p J') (p J)) ∧
    (∀ (c : ℝ) J J',
      entropyBracket (c * p J) (c * p J') = c * entropyBracket (p J) (p J')) ∧
    (∀ J₁ J₂ J₃,
      entropyBracket (p J₁) (p J₂ + p J₃) + entropyBracket (p J₂) (p J₃) =
        entropyBracket (p J₁ + p J₂) (p J₃) + entropyBracket (p J₁) (p J₂)) :=
  ⟨fun J J' ↦ entropyBracket_comm (p J) (p J'),
   fun c J J' ↦ entropyBracket_smul c (p J) (p J'),
   fun J₁ J₂ J₃ ↦ entropyBracket_cocycle (p J₁) (p J₂) (p J₃)⟩

end JointEntropy

/-! ### Section 8: Conditional entropy and mutual information formulas -/

section ConditionalAndMutualInfo

variable {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]

/-- Equation `eqn:cond_entropy` (`main.tex:1446-1449`): conditional entropy $H(X \mid Y)$ written
in terms of conditional probabilities $P(x \mid y) = \rho(\{(x, y)\}) / \rho_Y(\{y\})$. -/
theorem condEntropyReal_eq_neg_sum_log_div (ρ : MeasureTheory.Measure (X × Y)) :
    InformationTheory.condEntropyReal ρ =
      -∑ x : X, ∑ y : Y,
        ρ.real {(x, y)} * Real.log (ρ.real {(x, y)} / ρ.snd.real {y}) := by
  rw [InformationTheory.condEntropyReal_def, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← inv_div (ρ.real {(x, y)}), Real.log_inv]
  ring

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

/-- Chain rule $H(X, Y) = H(Y \mid X) + H(X)$ (`main.tex:1451-1454`, Eq. `eqn:joint_entropy`). -/
theorem joint_entropy_eq_cond_snd_add_fst (ρ : MeasureTheory.Measure (X × Y))
    [MeasureTheory.IsFiniteMeasure ρ] :
    InformationTheory.shannonEntropyReal ρ =
      InformationTheory.condEntropyReal (ρ.map Prod.swap) +
        InformationTheory.shannonEntropyReal ρ.fst := by
  rw [InformationTheory.shannonEntropyReal_eq_fst_add_condEntropyReal_swap ρ, add_comm]

/-- Chain rule $H(X, Y) = H(X \mid Y) + H(Y)$ (`main.tex:1468`, Figure `fig7_001`). -/
theorem joint_entropy_eq_cond_fst_add_snd (ρ : MeasureTheory.Measure (X × Y))
    [MeasureTheory.IsFiniteMeasure ρ] :
    InformationTheory.shannonEntropyReal ρ =
      InformationTheory.condEntropyReal ρ + InformationTheory.shannonEntropyReal ρ.snd := by
  rw [InformationTheory.shannonEntropyReal_eq_snd_add_condEntropyReal ρ, add_comm]

/-- Conditional entropy difference $H(Y \mid X) = H(X, Y) - H(X)$ (`main.tex:1465`). -/
theorem condEntropy_snd_given_fst_eq_sub (ρ : MeasureTheory.Measure (X × Y))
    [MeasureTheory.IsFiniteMeasure ρ] :
    InformationTheory.condEntropyReal (ρ.map Prod.swap) =
      InformationTheory.shannonEntropyReal ρ - InformationTheory.shannonEntropyReal ρ.fst := by
  linarith [joint_entropy_eq_cond_snd_add_fst ρ]

/-- Conditional entropy difference $H(X \mid Y) = H(X, Y) - H(Y)$ (`main.tex:1468`). -/
theorem condEntropy_fst_given_snd_eq_sub (ρ : MeasureTheory.Measure (X × Y))
    [MeasureTheory.IsFiniteMeasure ρ] :
    InformationTheory.condEntropyReal ρ =
      InformationTheory.shannonEntropyReal ρ - InformationTheory.shannonEntropyReal ρ.snd := by
  linarith [joint_entropy_eq_cond_fst_add_snd ρ]

/-- Mutual information formula $I(X, Y) = H(X) - H(X \mid Y)$ (`main.tex:1480`). -/
theorem toReal_mutualInfo_eq_fst_sub_cond (ρ : MeasureTheory.Measure (X × Y))
    [MeasureTheory.IsProbabilityMeasure ρ] :
    (InformationTheory.mutualInfo ρ).toReal =
      InformationTheory.shannonEntropyReal ρ.fst - InformationTheory.condEntropyReal ρ := by
  linarith [InformationTheory.toReal_mutualInfo_eq ρ,
    InformationTheory.shannonEntropyReal_eq_snd_add_condEntropyReal ρ]

/-- Mutual information formula $I(X, Y) = H(Y) - H(Y \mid X)$ (`main.tex:1480`). -/
theorem toReal_mutualInfo_eq_snd_sub_cond_swap (ρ : MeasureTheory.Measure (X × Y))
    [MeasureTheory.IsProbabilityMeasure ρ] :
    (InformationTheory.mutualInfo ρ).toReal =
      InformationTheory.shannonEntropyReal ρ.snd -
        InformationTheory.condEntropyReal (ρ.map Prod.swap) := by
  linarith [InformationTheory.toReal_mutualInfo_eq ρ,
    InformationTheory.shannonEntropyReal_eq_fst_add_condEntropyReal_swap ρ]

/-- Mutual information formula $I(X, Y) = H(X) + H(Y) - H(X, Y)$ (`main.tex:1481`). -/
theorem toReal_mutualInfo_eq_fst_add_snd_sub_joint (ρ : MeasureTheory.Measure (X × Y))
    [MeasureTheory.IsProbabilityMeasure ρ] :
    (InformationTheory.mutualInfo ρ).toReal =
      InformationTheory.shannonEntropyReal ρ.fst + InformationTheory.shannonEntropyReal ρ.snd -
        InformationTheory.shannonEntropyReal ρ :=
  InformationTheory.toReal_mutualInfo_eq ρ

/-- Mutual information formula $I(X, Y) = H(X, Y) - H(X \mid Y) - H(Y \mid X)$
(`main.tex:1482`). -/
theorem toReal_mutualInfo_eq_joint_sub_cond_sub_cond_swap (ρ : MeasureTheory.Measure (X × Y))
    [MeasureTheory.IsProbabilityMeasure ρ] :
    (InformationTheory.mutualInfo ρ).toReal =
      InformationTheory.shannonEntropyReal ρ - InformationTheory.condEntropyReal ρ -
        InformationTheory.condEntropyReal (ρ.map Prod.swap) := by
  linarith [InformationTheory.toReal_mutualInfo_eq ρ,
    InformationTheory.shannonEntropyReal_eq_snd_add_condEntropyReal ρ,
    InformationTheory.shannonEntropyReal_eq_fst_add_condEntropyReal_swap ρ]

end ConditionalAndMutualInfo

/-! ### Section 9: Additional properties of $J(\mathbf{k})$ and non-linearity -/

section AdditionalProperties

/-- Rescaled bracket identity (`main.tex:1496-1498`): for $a + b \ne 0$,
$(a + b)^{-1} \langle a, b \rangle = H(a / (a + b))$. -/
theorem inv_add_mul_entropyBracket {a b : ℝ} (hab : a + b ≠ 0) :
    (a + b)⁻¹ * entropyBracket a b = Real.binEntropy (a / (a + b)) := by
  rw [entropyBracket_of_add_ne_zero hab, ← mul_assoc, inv_mul_cancel₀ hab, one_mul]

/-- Symmetric rescaled bracket identity (`main.tex:1496-1498`): for $a + b \ne 0$,
$(a + b)^{-1} \langle a, b \rangle = H(b / (a + b))$. -/
theorem inv_add_mul_entropyBracket_right {a b : ℝ} (hab : a + b ≠ 0) :
    (a + b)⁻¹ * entropyBracket a b = Real.binEntropy (b / (a + b)) := by
  have hba : b + a ≠ 0 := by rwa [add_comm]
  rw [entropyBracket_comm, add_comm a b, inv_add_mul_entropyBracket hba]

/-- Diagonal bracket identity (`main.tex:1500-1503`, Eq. `equation:inner_product_a_with_a`):
$\langle a, a \rangle = 2 a H(1 / 2)$. -/
theorem entropyBracket_self (a : ℝ) : entropyBracket a a = 2 * a * Real.binEntropy (1 / 2) := by
  by_cases ha : a = 0
  · subst ha; simp
  · have h2a : a + a ≠ 0 := fun h ↦ ha (by linarith)
    have hdiv : a / (a + a) = 1 / 2 := by field_simp [ha]; ring
    rw [entropyBracket_of_add_ne_zero h2a, hdiv]
    ring

/-- Equivalent rescaled diagonal identity (`main.tex:1505-1509`): for $a \ne 0$,
$(2 a)^{-1} \langle a, a \rangle = H(1 / 2)$. -/
theorem inv_two_mul_entropyBracket_self {a : ℝ} (ha : a ≠ 0) :
    (2 * a)⁻¹ * entropyBracket a a = Real.binEntropy (1 / 2) := by
  rw [entropyBracket_self, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero ha), one_mul]

/-- Unit diagonal identity (`main.tex:1508`): $\frac{1}{2} \langle 1, 1 \rangle = H(1 / 2)$. -/
theorem half_mul_entropyBracket_one_one :
    (2 : ℝ)⁻¹ * entropyBracket 1 1 = Real.binEntropy (1 / 2) := by
  simpa using inv_two_mul_entropyBracket_self (one_ne_zero (α := ℝ))

/-- Non-linearity of `entropyBracket` in its first argument (`main.tex:1529`):
$\langle 1 + 1, 1 \rangle \ne \langle 1, 1 \rangle + \langle 1, 1 \rangle$. -/
theorem entropyBracket_not_linear_left :
    entropyBracket (1 + 1 : ℝ) 1 ≠ entropyBracket 1 1 + entropyBracket 1 1 := by
  intro heq
  have h2 : (1 + 1 : ℝ) = 2 := by norm_num
  have h3 : (2 + 1 : ℝ) = 3 := by norm_num
  rw [entropyBracket_eq_negMulLog, entropyBracket_eq_negMulLog, h2, h3, Real.negMulLog_one,
    Real.negMulLog, Real.negMulLog] at heq
  have hlog : Real.log ((3 : ℝ) ^ 3) = Real.log ((2 : ℝ) ^ 6) := by
    rw [Real.log_pow, Real.log_pow]; push_cast; linarith
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
  norm_num at hexp

/-- Non-linearity of the formal bracket $\langle \cdot, \cdot \rangle$ in $J(\mathbb{R})$
(`main.tex:1529`): $\langle 1 + 1, 1 \rangle \ne \langle 1, 1 \rangle + \langle 1, 1 \rangle$. -/
theorem bracket_not_linear_left_real :
    bracket (1 + 1 : ℝ) 1 ≠ bracket 1 1 + bracket 1 1 := by
  intro h
  have hv := congrArg evalRealJ h
  simp only [map_add, evalRealJ_bracket] at hv
  exact entropyBracket_not_linear_left hv

end AdditionalProperties

end Papers.arxiv_2502_01983
