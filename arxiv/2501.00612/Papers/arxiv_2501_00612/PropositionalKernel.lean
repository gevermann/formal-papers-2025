module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Lastras, Barry M. Trager, Jonathan
   Lenchner, Wojciech Szpankowski, Chai Wah Wu, Mark S. Squillante, Alexander Gray, "Breaking
   through the classical Shannon entropy limit: A new frontier through logical semantics",
   arXiv:2501.00612 (v1), https://arxiv.org/abs/2501.00612v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Logic.Propositional.Basic
public import Mathlib.Algebra.Group.Nat.Even

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Propositional Logic Kernels and Deductive Communication Protocols

Formalization of the propositional logic setup, semantic kernels, normalized kernel sizes,
fixed-length binary encodings, one-way and multi-round interactive deductive communication
protocols, and concrete $m = 2$ worked examples from Lastras et al., "Breaking through the
classical Shannon entropy limit: A new frontier through logical semantics" (`arXiv:2501.00612v1`).

## Main declarations

- `Papers.arxiv_2501_00612.Assignment`, `Papers.arxiv_2501_00612.Formula`,
  `Papers.arxiv_2501_00612.kernel`: the $m$-variable propositional language $\mathcal{L}_m$,
  binary truth assignments, and semantic kernels $\kappa(\varphi)$.
- `Papers.arxiv_2501_00612.semEquiv_iff_kernel_eq`,
  `Papers.arxiv_2501_00612.entails_iff_kernel_subset`,
  `Papers.arxiv_2501_00612.disjoint_kernel_iff_entails_and_bot`: kernel characterizations of
  semantic equivalence, entailment, and mutual inconsistency.
- `Papers.arxiv_2501_00612.formulaOfKernel`,
  `Papers.arxiv_2501_00612.kernel_formulaOfKernel`: exemplary formula map $\ell$ inverting
  $\kappa$ up to semantic equivalence.
- `Papers.arxiv_2501_00612.normKernelSize`,
  `Papers.arxiv_2501_00612.expectedNormKernelSize`,
  `Papers.arxiv_2501_00612.expectedNormKernelSize_eq_sum_kernel`,
  `Papers.arxiv_2501_00612.query_entails_receiver_wlog`: normalized kernel sizes, expected
  normalized kernel sizes over joint distributions, finite kernel-sum reduction, and the
  without-loss-of-generality reduction $Q_m' = Q_m \land R_m$.
- `Papers.arxiv_2501_00612.natToBits`, `Papers.arxiv_2501_00612.bitsToNat`,
  `Papers.arxiv_2501_00612.bitsToNat_natToBits`,
  `Papers.arxiv_2501_00612.isPrefixFree_concat_fixed`: fixed-length binary word encoding and
  prefix-free concatenation.
- `Papers.arxiv_2501_00612.IsOneWayCorrect`,
  `Papers.arxiv_2501_00612.IsOneWayWeakCorrect`,
  `Papers.arxiv_2501_00612.IsOneWayPrefixFree`,
  `Papers.arxiv_2501_00612.InteractiveProtocol`,
  `Papers.arxiv_2501_00612.IsInteractiveCorrect`,
  `Papers.arxiv_2501_00612.IsInteractiveWeakCorrect`,
  `Papers.arxiv_2501_00612.IsInteractivePrefixFree`: one-way and $K$-round interactive
  deductive communication protocols, correctness predicates, and prefix-free transcript properties.
- `Papers.arxiv_2501_00612.exOr2`, `Papers.arxiv_2501_00612.exNot2`,
  `Papers.arxiv_2501_00612.exAnd2`, `Papers.arxiv_2501_00612.exNegAnd2`,
  `Papers.arxiv_2501_00612.exProtocol2`: concrete $m = 2$ kernel and protocol benchmarks.

## Source correspondence

- `science_arxiv_submission_12-31-24.tex` (`arXiv:2501.00612v1`,
  "Mathematical setup" and "Overview of results", plus Figure 1(b)–(d)): propositional language
  $\mathcal{L}_m$, kernels $\kappa(\cdot)$, normalized kernel sizes, exemplary formula map $\ell$,
  one-way and multi-round interactive deductive protocols, and $m = 2$ examples.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00612

open scoped BigOperators ENNReal

/-! ### Propositional Language, Kernels, and Exemplary Formula Map -/

section Kernels

/-- A binary truth assignment to `m` propositional variables indexed by `Fin m`. -/
abbrev Assignment (m : ℕ) := Fin m → Bool

/-- A formula in the propositional language $\mathcal{L}_m$ over `m` propositional variables. -/
abbrev Formula (m : ℕ) := PropositionalLogic.PropFormula (Fin m)

/-- The semantic kernel $\kappa(\varphi)$ of a formula $\varphi \in \mathcal{L}_m$, consisting of
all binary truth assignments satisfying $\varphi$. -/
def kernel {m : ℕ} (φ : Formula m) : Finset (Assignment m) :=
  (Finset.univ : Finset (Assignment m)).filter (fun v ↦ PropositionalLogic.eval v φ = true)

/-- Definitional unfolding of `kernel`. -/
lemma kernel_def {m : ℕ} (φ : Formula m) :
    kernel φ =
      (Finset.univ : Finset (Assignment m)).filter (fun v ↦ PropositionalLogic.eval v φ = true) :=
  rfl

/-- Membership in `kernel φ` is equivalent to `PropositionalLogic.eval v φ = true`. -/
@[simp, grind =]
lemma mem_kernel_iff {m : ℕ} (v : Assignment m) (φ : Formula m) :
    v ∈ kernel φ ↔ PropositionalLogic.eval v φ = true := by
  simp [kernel_def]

/-- The kernel of `⊤` is the full set of truth assignments `Finset.univ`. -/
@[simp]
lemma kernel_top {m : ℕ} : kernel (.top : Formula m) = Finset.univ := by
  ext v; simp

/-- The kernel of `⊥` is empty. -/
@[simp]
lemma kernel_bot {m : ℕ} : kernel (.bot : Formula m) = ∅ := by
  ext v; simp

/-- The kernel of `¬ φ` is the complement of `kernel φ`. -/
@[simp]
lemma kernel_neg {m : ℕ} (φ : Formula m) : kernel (.neg φ) = (kernel φ)ᶜ := by
  ext v; simp

/-- The kernel of `φ ∧ ψ` is the intersection `kernel φ ∩ kernel ψ`. -/
@[simp]
lemma kernel_and {m : ℕ} (φ ψ : Formula m) : kernel (.and φ ψ) = kernel φ ∩ kernel ψ := by
  ext v; simp

/-- The kernel of `φ ∨ ψ` is the union `kernel φ ∪ kernel ψ`. -/
@[simp]
lemma kernel_or {m : ℕ} (φ ψ : Formula m) : kernel (.or φ ψ) = kernel φ ∪ kernel ψ := by
  ext v; simp

/-- The kernel of material implication `φ → ψ` is `(kernel φ)ᶜ ∪ kernel ψ`. -/
@[simp]
lemma kernel_imp {m : ℕ} (φ ψ : Formula m) :
    kernel (PropositionalLogic.imp φ ψ) = (kernel φ)ᶜ ∪ kernel ψ := by
  ext v
  simp only [mem_kernel_iff, PropositionalLogic.eval_imp, Bool.or_eq_true, Bool.not_eq_true',
    Finset.mem_union, Finset.mem_compl]
  cases PropositionalLogic.eval v φ <;> simp

/-- Two formulas in $\mathcal{L}_m$ are semantically equivalent iff they have the same kernel. -/
theorem semEquiv_iff_kernel_eq {m : ℕ} (φ ψ : Formula m) :
    PropositionalLogic.SemEquiv φ ψ ↔ kernel φ = kernel ψ := by
  rw [PropositionalLogic.semEquiv_iff_eval, Finset.ext_iff]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · simp [h v]
  · have hv := h v
    simp only [mem_kernel_iff] at hv
    cases hφ : PropositionalLogic.eval v φ <;> cases hψ : PropositionalLogic.eval v ψ
    · rfl
    · exact absurd (hv.mpr hψ) (by rw [hφ]; decide)
    · exact absurd (hv.mp hφ) (by rw [hψ]; decide)
    · rfl

/-- Semantic entailment `φ ⊢ ψ` holds iff `kernel φ ⊆ kernel ψ`. -/
theorem entails_iff_kernel_subset {m : ℕ} (φ ψ : Formula m) :
    PropositionalLogic.Entails φ ψ ↔ kernel φ ⊆ kernel ψ := by
  rw [PropositionalLogic.entails_iff_eval, Finset.subset_iff]
  simp

/-- Two formulas have disjoint kernels iff their conjunction entails `⊥`. -/
theorem disjoint_kernel_iff_entails_and_bot {m : ℕ} (φ ψ : Formula m) :
    Disjoint (kernel φ) (kernel ψ) ↔ PropositionalLogic.Entails (.and φ ψ) .bot := by
  rw [Finset.disjoint_left, PropositionalLogic.entails_iff_eval]
  refine ⟨fun h v hv ↦ ?_, fun h v hφ hψ ↦ ?_⟩
  · simp only [PropositionalLogic.eval_and, Bool.and_eq_true] at hv
    exact absurd ((mem_kernel_iff v ψ).mpr hv.2) (h ((mem_kernel_iff v φ).mpr hv.1))
  · have hbot := h v (by
      simp only [PropositionalLogic.eval_and, Bool.and_eq_true]
      exact ⟨(mem_kernel_iff v φ).mp hφ, (mem_kernel_iff v ψ).mp hψ⟩)
    simp at hbot

private lemma entails_and_left {m : ℕ} (φ ψ : Formula m) :
    PropositionalLogic.Entails (.and φ ψ) φ := by
  rw [PropositionalLogic.entails_iff_eval]
  intro v hv
  simp only [PropositionalLogic.eval_and, Bool.and_eq_true] at hv
  exact hv.1

private lemma entails_and_right {m : ℕ} (φ ψ : Formula m) :
    PropositionalLogic.Entails (.and φ ψ) ψ := by
  rw [PropositionalLogic.entails_iff_eval]
  intro v hv
  simp only [PropositionalLogic.eval_and, Bool.and_eq_true] at hv
  exact hv.2

/-- Exemplary formula map $\ell$ taking a subset of assignments `K : Finset (Assignment m)` to a
canonical disjunctive normal form formula in $\mathcal{L}_m$. -/
noncomputable def formulaOfKernel {m : ℕ} (K : Finset (Assignment m)) : Formula m :=
  PropositionalLogic.disjFinset
    (K.image fun v ↦ PropositionalLogic.atomFormula (Finset.univ.filter fun i ↦ v i = true))

/-- Definitional unfolding of `formulaOfKernel`. -/
lemma formulaOfKernel_def {m : ℕ} (K : Finset (Assignment m)) :
    formulaOfKernel K =
      PropositionalLogic.disjFinset
        (K.image fun v ↦ PropositionalLogic.atomFormula (Finset.univ.filter fun i ↦ v i = true)) :=
  rfl

/-- Applying `kernel` to `formulaOfKernel K` recovers `K` identically. -/
@[simp]
theorem kernel_formulaOfKernel {m : ℕ} (K : Finset (Assignment m)) :
    kernel (formulaOfKernel K) = K := by
  ext w
  rw [mem_kernel_iff, formulaOfKernel_def, PropositionalLogic.eval_disjFinset_eq_true_iff]
  simp only [Finset.mem_image, exists_exists_and_eq_and]
  refine ⟨?_, fun hwK ↦ ⟨w, hwK, ?_⟩⟩
  · rintro ⟨v, hvK, hval⟩
    rw [PropositionalLogic.eval_atomFormula_iff] at hval
    have hwv : w = v := by
      funext i
      have hi := hval i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hwi : w i <;> cases hvi : v i
      · rfl
      · exact absurd (hi.mpr hvi) (by rw [hwi]; decide)
      · exact absurd (hi.mp hwi) (by rw [hvi]; decide)
      · rfl
    rwa [hwv]
  · rw [PropositionalLogic.eval_atomFormula_iff]
    intro i; simp

/-- Every formula `φ` is semantically equivalent to `formulaOfKernel (kernel φ)`. -/
theorem semEquiv_formulaOfKernel_kernel {m : ℕ} (φ : Formula m) :
    PropositionalLogic.SemEquiv (formulaOfKernel (kernel φ)) φ :=
  (semEquiv_iff_kernel_eq _ _).mpr (kernel_formulaOfKernel (kernel φ))

end Kernels

/-! ### Normalized Kernel Sizes and Expectations -/

section NormalizedSizes

private lemma card_assignment (m : ℕ) : Fintype.card (Assignment m) = 2 ^ m := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Normalized kernel size $|\kappa(\varphi)| / 2^m \in [0, 1]$ of a formula $\varphi \in
\mathcal{L}_m$. -/
noncomputable def normKernelSize {m : ℕ} (φ : Formula m) : ℝ :=
  ((kernel φ).card : ℝ) / ((2 : ℝ) ^ m)

/-- Definitional unfolding of `normKernelSize`. -/
lemma normKernelSize_def {m : ℕ} (φ : Formula m) :
    normKernelSize φ = ((kernel φ).card : ℝ) / ((2 : ℝ) ^ m) :=
  rfl

/-- Semantically equivalent formulas have equal normalized kernel sizes. -/
theorem normKernelSize_congr {m : ℕ} {φ ψ : Formula m} (h : PropositionalLogic.SemEquiv φ ψ) :
    normKernelSize φ = normKernelSize ψ := by
  rw [normKernelSize_def, normKernelSize_def, (semEquiv_iff_kernel_eq φ ψ).mp h]

/-- Normalized kernel sizes are nonnegative. -/
theorem normKernelSize_nonneg {m : ℕ} (φ : Formula m) : 0 ≤ normKernelSize φ := by
  rw [normKernelSize_def]; positivity

/-- Normalized kernel sizes are at most `1`. -/
theorem normKernelSize_le_one {m : ℕ} (φ : Formula m) : normKernelSize φ ≤ 1 := by
  rw [normKernelSize_def, div_le_one (by positivity)]
  have hcard : (kernel φ).card ≤ 2 ^ m := by
    simpa [card_assignment m] using Finset.card_le_univ (kernel φ)
  exact_mod_cast hcard

/-- Semantic entailment is monotone with respect to normalized kernel size. -/
theorem normKernelSize_mono {m : ℕ} {φ ψ : Formula m} (h : PropositionalLogic.Entails φ ψ) :
    normKernelSize φ ≤ normKernelSize ψ := by
  rw [normKernelSize_def, normKernelSize_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card ((entails_iff_kernel_subset φ ψ).mp h)))
    (by positivity)

/-- Normalized kernel size of `¬ φ` equals `1 - normKernelSize φ`. -/
theorem normKernelSize_neg {m : ℕ} (φ : Formula m) :
    normKernelSize (.neg φ) = 1 - normKernelSize φ := by
  have hsum : (kernel φ)ᶜ.card + (kernel φ).card = 2 ^ m := by
    simp [card_assignment m]
  have hreal : (((kernel φ)ᶜ.card : ℝ) + ((kernel φ).card : ℝ)) = (2 : ℝ) ^ m := by
    exact_mod_cast hsum
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [normKernelSize_def, normKernelSize_def, kernel_neg]
  field_simp [hpow]
  linarith

/-- When `φ ⊢ ψ`, the normalized kernel size of `ψ ∧ ¬ φ` equals `normKernelSize ψ -
normKernelSize φ`. -/
theorem normKernelSize_and_compl {m : ℕ} {φ ψ : Formula m} (h : PropositionalLogic.Entails φ ψ) :
    normKernelSize (.and ψ (.neg φ)) = normKernelSize ψ - normKernelSize φ := by
  have hsub : kernel φ ⊆ kernel ψ := (entails_iff_kernel_subset φ ψ).mp h
  have hdiff : kernel (.and ψ (.neg φ)) = kernel ψ \ kernel φ := by
    ext v; simp [Finset.mem_sdiff]
  have hcard : (kernel ψ \ kernel φ).card + (kernel φ).card = (kernel ψ).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hreal : (((kernel ψ \ kernel φ).card : ℝ) + ((kernel φ).card : ℝ)) =
      ((kernel ψ).card : ℝ) := by
    exact_mod_cast hcard
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [normKernelSize_def, normKernelSize_def, normKernelSize_def, hdiff]
  field_simp [hpow]
  linarith

/-- Expected normalized kernel size $\mathbb{E}_\mu[|\kappa(\mathrm{proj}(X))| / 2^m]$ under a
joint distribution `μ : PMF (Formula m × Formula m × Formula m)`. -/
noncomputable def expectedNormKernelSize {m : ℕ}
    (μ : PMF (Formula m × Formula m × Formula m))
    (proj : Formula m × Formula m × Formula m → Formula m) : ℝ :=
  ∑' x, (μ x).toReal * normKernelSize (proj x)

/-- Definitional unfolding of `expectedNormKernelSize`. -/
lemma expectedNormKernelSize_def {m : ℕ}
    (μ : PMF (Formula m × Formula m × Formula m))
    (proj : Formula m × Formula m × Formula m → Formula m) :
    expectedNormKernelSize μ proj = ∑' x, (μ x).toReal * normKernelSize (proj x) :=
  rfl

/-- The series defining `expectedNormKernelSize` is summable for every `μ` and `proj`. -/
theorem summable_expectedNormKernelSize {m : ℕ}
    (μ : PMF (Formula m × Formula m × Formula m))
    (proj : Formula m × Formula m × Formula m → Formula m) :
    Summable (fun x ↦ (μ x).toReal * normKernelSize (proj x)) := by
  refine Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (normKernelSize_nonneg (proj x)))
    (fun x ↦ ?_)
    (ENNReal.summable_toReal μ.tsum_coe_ne_top)
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (normKernelSize_le_one (proj x))

/-- Expected normalized kernel size is nonnegative. -/
theorem expectedNormKernelSize_nonneg {m : ℕ}
    (μ : PMF (Formula m × Formula m × Formula m))
    (proj : Formula m × Formula m × Formula m → Formula m) :
    0 ≤ expectedNormKernelSize μ proj :=
  tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (normKernelSize_nonneg (proj x))

/-- Expected normalized kernel size is at most `1`. -/
theorem expectedNormKernelSize_le_one {m : ℕ}
    (μ : PMF (Formula m × Formula m × Formula m))
    (proj : Formula m × Formula m × Formula m → Formula m) :
    expectedNormKernelSize μ proj ≤ 1 := by
  have hsum_one : ∑' x, (μ x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one]
  calc
    expectedNormKernelSize μ proj ≤ ∑' x, (μ x).toReal :=
      (summable_expectedNormKernelSize μ proj).tsum_le_tsum
        (fun x ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (normKernelSize_le_one (proj x)))
        (ENNReal.summable_toReal μ.tsum_coe_ne_top)
    _ = 1 := hsum_one

/-- Pointwise entailment on the support of `μ` implies inequality of expected normalized kernel
sizes. -/
theorem expectedNormKernelSize_mono {m : ℕ}
    (μ : PMF (Formula m × Formula m × Formula m))
    {proj₁ proj₂ : Formula m × Formula m × Formula m → Formula m}
    (h : ∀ x ∈ μ.support, PropositionalLogic.Entails (proj₁ x) (proj₂ x)) :
    expectedNormKernelSize μ proj₁ ≤ expectedNormKernelSize μ proj₂ := by
  refine (summable_expectedNormKernelSize μ proj₁).tsum_le_tsum (fun x ↦ ?_)
    (summable_expectedNormKernelSize μ proj₂)
  by_cases hx : x ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (normKernelSize_mono (h x hx)) ENNReal.toReal_nonneg
  · have hμ0 : μ x = 0 := (μ.apply_eq_zero_iff x).mpr hx
    simp [hμ0]

/-- Real probability mass of a kernel `K : Finset (Assignment m)` under the pushforward of `μ`
along `x ↦ kernel (proj x)`. -/
lemma map_kernel_toReal_apply {m : ℕ}
    (μ : PMF (Formula m × Formula m × Formula m))
    (proj : Formula m × Formula m × Formula m → Formula m)
    (K : Finset (Assignment m)) :
    (μ.map (fun x ↦ kernel (proj x)) K).toReal =
      ∑' x, if kernel (proj x) = K then (μ x).toReal else 0 := by
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun x ↦ ?_
    by_cases h : kernel (proj x) = K
    · simp only [h, ↓reduceIte]
    · have h' : ¬ K = kernel (proj x) := fun heq ↦ h heq.symm
      simp only [h, h', ↓reduceIte, ENNReal.toReal_zero]
  · intro x
    by_cases h : K = kernel (proj x) <;> simp [h, μ.apply_ne_top x]

/-- Expresses `expectedNormKernelSize μ proj` as a finite sum over `K : Finset (Assignment m)`. -/
theorem expectedNormKernelSize_eq_sum_kernel {m : ℕ}
    (μ : PMF (Formula m × Formula m × Formula m))
    (proj : Formula m × Formula m × Formula m → Formula m) :
    expectedNormKernelSize μ proj =
      ∑ K : Finset (Assignment m),
        (μ.map (fun x ↦ kernel (proj x)) K).toReal * ((K.card : ℝ) / (2 : ℝ) ^ m) := by
  have hfib := ((summable_expectedNormKernelSize μ proj).hasSum.tsum_fiberwise
    (fun x ↦ kernel (proj x))).tsum_eq.symm
  rw [expectedNormKernelSize_def, hfib, tsum_fintype]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hsub : (∑' x : (fun x ↦ kernel (proj x)) ⁻¹' {K},
      (μ x.1).toReal * normKernelSize (proj x.1)) =
      (∑' x : (fun x ↦ kernel (proj x)) ⁻¹' {K}, (μ x.1).toReal) *
        ((K.card : ℝ) / (2 : ℝ) ^ m) := by
    rw [← tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    have hx : kernel (proj x.1) = K := x.2
    rw [normKernelSize_def, hx]
  rw [hsub, map_kernel_toReal_apply]
  congr 1
  rw [tsum_subtype ((fun x ↦ kernel (proj x)) ⁻¹' {K}) (fun x ↦ (μ x).toReal)]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : kernel (proj x) = K <;> simp [Set.indicator, hx]

/-- Without-loss-of-generality reduction when Alice knows Bob's formula `r`: if `s ⊢ q` and
`s ⊢ r`, replacing `q` by `q' := q ∧ r` preserves `s ⊢ q'`, yields `q' ⊢ r`, and leaves the
recovery condition `(s ⊢ sHat ∧ (sHat ∧ r) ⊢ q)` unchanged for every `sHat`. -/
theorem query_entails_receiver_wlog {m : ℕ} {s q r : Formula m}
    (hsq : PropositionalLogic.Entails s q) (hsr : PropositionalLogic.Entails s r) :
    let q' : Formula m := .and q r
    PropositionalLogic.Entails s q' ∧ PropositionalLogic.Entails q' r ∧
      ∀ sHat : Formula m,
        (PropositionalLogic.Entails s sHat ∧ PropositionalLogic.Entails (.and sHat r) q) ↔
          (PropositionalLogic.Entails s sHat ∧ PropositionalLogic.Entails (.and sHat r) q') := by
  dsimp only
  have hsq' : PropositionalLogic.Entails s (.and q r) := by
    rw [PropositionalLogic.entails_iff_eval] at hsq hsr ⊢
    intro v hv; simp [hsq v hv, hsr v hv]
  refine ⟨hsq', entails_and_right q r, fun sHat ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [PropositionalLogic.entails_iff_eval] at h ⊢
    intro v hv
    have hq := h v hv
    simp only [PropositionalLogic.eval_and, Bool.and_eq_true] at hv ⊢
    exact ⟨hq, hv.2⟩
  · exact h.trans (entails_and_left q r)

end NormalizedSizes

/-! ### Fixed-Length Binary Word Encoding and Prefix-Free Concatenation -/

section BinaryWords

/-- Fixed-length `L`-bit little-endian binary encoding of a natural number `n`. -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, n => (n % 2 == 1) :: natToBits L (n / 2)

/-- Evaluates a little-endian binary word `List Bool` back to a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

@[simp]
lemma bitsToNat_nil : bitsToNat [] = 0 := rfl

@[simp]
lemma bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := rfl

/-- `natToBits L n` always produces a word of length `L`. -/
@[simp]
theorem natToBits_length (L n : ℕ) : (natToBits L n).length = L := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih => simp [natToBits, ih]

/-- `bitsToNat` is a left inverse to `natToBits L` on `n < 2 ^ L`. -/
theorem bitsToNat_natToBits {L n : ℕ} (hn : n < 2 ^ L) : bitsToNat (natToBits L n) = n := by
  induction L generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    subst hn; rfl
  | succ L ih =>
    have hn2 : n / 2 < 2 ^ L := by
      rw [pow_succ'] at hn
      omega
    simp only [natToBits, bitsToNat_cons, ih hn2]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- Every binary word `bs` decodes under `bitsToNat` to a natural number `< 2 ^ bs.length`. -/
theorem bitsToNat_lt (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases b <;> simp [pow_succ'] <;> omega

/-- `natToBits L` is injective on `{n | n < 2 ^ L}`. -/
theorem natToBits_injective {L n₁ n₂ : ℕ} (h₁ : n₁ < 2 ^ L) (h₂ : n₂ < 2 ^ L)
    (heq : natToBits L n₁ = natToBits L n₂) : n₁ = n₂ := by
  rw [← bitsToNat_natToBits h₁, ← bitsToNat_natToBits h₂, heq]

/-- The set of `L`-bit encodings `{natToBits L n | n < 2 ^ L}` is prefix-free. -/
theorem isPrefixFree_natToBits (L : ℕ) :
    InformationTheory.IsPrefixFree {w : List Bool | ∃ n < 2 ^ L, natToBits L n = w} := by
  rintro _ ⟨n₁, _, rfl⟩ _ ⟨n₂, _, rfl⟩ ⟨t, ht⟩
  have hlen : (natToBits L n₁ ++ t).length = (natToBits L n₂).length := congrArg List.length ht
  simp only [List.length_append, natToBits_length] at hlen
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [ht0] using ht

/-- Two-part prefix-free concatenation when the first block has fixed length and the second block
is prefix-free once the first blocks agree. -/
theorem isPrefixFree_concat_of_prefixFree {α : Type*} {u₁ u₂ v₁ v₂ : List α}
    (hu : u₁.length = u₂.length) (hv : u₁ = u₂ → v₁ <+: v₂ → v₁ = v₂)
    (hpref : u₁ ++ v₁ <+: u₂ ++ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  rcases hpref with ⟨t, ht⟩
  rw [List.append_assoc] at ht
  obtain ⟨hu_eq, hv_eq⟩ := List.append_inj ht hu
  exact ⟨hu_eq, hv hu_eq ⟨t, hv_eq⟩⟩

/-- Two-part prefix-free concatenation when the first block has fixed length and the second block
has fixed length once the first blocks agree. -/
theorem isPrefixFree_concat_fixed {α : Type*} {u₁ u₂ v₁ v₂ : List α}
    (hu : u₁.length = u₂.length) (hv : u₁ = u₂ → v₁.length = v₂.length)
    (hpref : u₁ ++ v₁ <+: u₂ ++ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  refine isPrefixFree_concat_of_prefixFree hu (fun hu_eq ⟨t, ht⟩ ↦ ?_) hpref
  have hlen : (v₁ ++ t).length = v₂.length := congrArg List.length ht
  rw [List.length_append, hv hu_eq] at hlen
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [ht0] using ht

end BinaryWords

/-! ### One-Way and Multi-Round Interactive Deductive Communication Protocols -/

section Protocols

/-- Strong one-way correctness for encoder `f(q, s, r)` and decoder `g(r, w)` when Alice knows
Bob's formula `r`: `s ⊢ g(r, f(q, s, r))` and `g(r, f(q, s, r)) ⊢ q`. -/
def IsOneWayCorrect (m : ℕ) (f : Formula m → Formula m → Formula m → List Bool)
    (g : Formula m → List Bool → Formula m) (s q r : Formula m) : Prop :=
  PropositionalLogic.Entails s (g r (f q s r)) ∧
    PropositionalLogic.Entails (g r (f q s r)) q

/-- Definitional unfolding of `IsOneWayCorrect`. -/
lemma isOneWayCorrect_def (m : ℕ) (f : Formula m → Formula m → Formula m → List Bool)
    (g : Formula m → List Bool → Formula m) (s q r : Formula m) :
    IsOneWayCorrect m f g s q r =
      (PropositionalLogic.Entails s (g r (f q s r)) ∧
        PropositionalLogic.Entails (g r (f q s r)) q) :=
  rfl

/-- Weak one-way correctness where Bob combines the decoded message `g(r, f(q, s, r))` with his
side information `r` to deduce `q`: `s ⊢ g(r, f(q, s, r))` and `(g(r, f(q, s, r)) ∧ r) ⊢ q`. -/
def IsOneWayWeakCorrect (m : ℕ) (f : Formula m → Formula m → Formula m → List Bool)
    (g : Formula m → List Bool → Formula m) (s q r : Formula m) : Prop :=
  PropositionalLogic.Entails s (g r (f q s r)) ∧
    PropositionalLogic.Entails (.and (g r (f q s r)) r) q

/-- Definitional unfolding of `IsOneWayWeakCorrect`. -/
lemma isOneWayWeakCorrect_def (m : ℕ) (f : Formula m → Formula m → Formula m → List Bool)
    (g : Formula m → List Bool → Formula m) (s q r : Formula m) :
    IsOneWayWeakCorrect m f g s q r =
      (PropositionalLogic.Entails s (g r (f q s r)) ∧
        PropositionalLogic.Entails (.and (g r (f q s r)) r) q) :=
  rfl

/-- Strong one-way correctness implies weak one-way correctness. -/
theorem IsOneWayCorrect.toWeak {m : ℕ} {f : Formula m → Formula m → Formula m → List Bool}
    {g : Formula m → List Bool → Formula m} {s q r : Formula m}
    (h : IsOneWayCorrect m f g s q r) : IsOneWayWeakCorrect m f g s q r :=
  ⟨h.1, (entails_and_left (g r (f q s r)) r).trans h.2⟩

/-- Under `s ⊢ r`, weak one-way correctness for `(f, g)` is equivalent to strong one-way
correctness for `(f, fun r' w ↦ .and (g r' w) r')`. -/
theorem isOneWayWeakCorrect_iff_isOneWayCorrect_and {m : ℕ}
    {f : Formula m → Formula m → Formula m → List Bool}
    {g : Formula m → List Bool → Formula m} {s q r : Formula m}
    (hsr : PropositionalLogic.Entails s r) :
    IsOneWayWeakCorrect m f g s q r ↔ IsOneWayCorrect m f (fun r' w ↦ .and (g r' w) r') s q r := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  · rw [PropositionalLogic.entails_iff_eval] at h1 hsr ⊢
    intro v hv; simp [h1 v hv, hsr v hv]
  · exact h1.trans (entails_and_left (g r (f q s r)) r)

/-- Prefix-free condition for a one-way encoder `f(q, s, r)` conditioned on Bob's formula `r`. -/
def IsOneWayPrefixFree (m : ℕ) (f : Formula m → Formula m → Formula m → List Bool)
    (supp : Set (Formula m × Formula m × Formula m)) : Prop :=
  ∀ r : Formula m,
    InformationTheory.IsPrefixFree {w : List Bool | ∃ s q, (s, q, r) ∈ supp ∧ f q s r = w}

/-- Definitional unfolding of `IsOneWayPrefixFree`. -/
lemma isOneWayPrefixFree_def (m : ℕ) (f : Formula m → Formula m → Formula m → List Bool)
    (supp : Set (Formula m × Formula m × Formula m)) :
    IsOneWayPrefixFree m f supp =
      ∀ r : Formula m,
        InformationTheory.IsPrefixFree {w : List Bool | ∃ s q, (s, q, r) ∈ supp ∧ f q s r = w} :=
  rfl

/-- When `q = s`, `s ⊢ r`, and `(f, g)` is weakly correct at `(s, s, r)`, conjoining the decoded
formula with `r` recovers `kernel s` exactly. -/
theorem kernel_and_eq_of_isOneWayWeakCorrect_self {m : ℕ}
    {f : Formula m → Formula m → Formula m → List Bool}
    {g : Formula m → List Bool → Formula m} {s r : Formula m}
    (hcorr : IsOneWayWeakCorrect m f g s s r) (hsr : PropositionalLogic.Entails s r) :
    kernel (.and (g r (f s s r)) r) = kernel s := by
  have heq : PropositionalLogic.SemEquiv (.and (g r (f s s r)) r) s := by
    rw [PropositionalLogic.semEquiv_iff_entails_and_entails]
    refine ⟨hcorr.2, ?_⟩
    rw [PropositionalLogic.entails_iff_eval]
    intro v hv
    simp [PropositionalLogic.entails_iff_eval.mp hcorr.1 v hv,
      PropositionalLogic.entails_iff_eval.mp hsr v hv]
  exact (semEquiv_iff_kernel_eq _ _).mp heq

/-- Under `IsOneWayPrefixFree` and weak self-correctness (`q = s`, `s ⊢ r`), any representative
family with distinct kernels induces an injective prefix-free binary code. -/
theorem isPrefixFreeCode_oneWay_of_rep {m : ℕ}
    (f : Formula m → Formula m → Formula m → List Bool)
    (g : Formula m → List Bool → Formula m)
    {supp : Set (Formula m × Formula m × Formula m)} (hpf : IsOneWayPrefixFree m f supp)
    (r : Formula m) {ι : Type*} (rep : ι → Formula m)
    (hsupp : ∀ i, (rep i, rep i, r) ∈ supp)
    (hcorr : ∀ i, IsOneWayWeakCorrect m f g (rep i) (rep i) r)
    (hsr : ∀ i, PropositionalLogic.Entails (rep i) r)
    (hinj : Function.Injective (fun i ↦ kernel (rep i))) :
    InformationTheory.IsPrefixFreeCode (fun i ↦ f (rep i) (rep i) r) := by
  rw [InformationTheory.isPrefixFreeCode_iff_forall_prefix]
  intro i₁ i₂ hpref
  have hfeq : f (rep i₁) (rep i₁) r = f (rep i₂) (rep i₂) r :=
    hpf r _ ⟨rep i₁, rep i₁, hsupp i₁, rfl⟩ _ ⟨rep i₂, rep i₂, hsupp i₂, rfl⟩ hpref
  have hker₁ := kernel_and_eq_of_isOneWayWeakCorrect_self (hcorr i₁) (hsr i₁)
  have hker₂ := kernel_and_eq_of_isOneWayWeakCorrect_self (hcorr i₂) (hsr i₂)
  exact hinj (by dsimp only; rw [← hker₁, ← hker₂, hfeq])

/-- A `K`-round interactive deductive communication protocol over $\mathcal{L}_m$: Alice speaks on
even rounds (`Even t.1`), Bob speaks on odd rounds (`¬ Even t.1`), and Bob outputs a decoded
formula `decode r τ` from his side information `r` and the `K`-round transcript `τ`. -/
structure InteractiveProtocol (m K : ℕ) where
  /-- Message sent by Alice at an even-indexed round `t : Fin K`. -/
  aliceSend : (t : Fin K) → Even t.1 → Formula m → Formula m → (Fin t.1 → List Bool) → List Bool
  /-- Message sent by Bob at an odd-indexed round `t : Fin K`. -/
  bobSend : (t : Fin K) → ¬ Even t.1 → Formula m → (Fin t.1 → List Bool) → List Bool
  /-- Bob's final decoder producing an updated formula from `r` and the full transcript. -/
  decode : Formula m → (Fin K → List Bool) → Formula m

/-- Recursive `k`-round prefix transcript of `P` on `(s, q, r)` for `k ≤ K`. -/
def InteractiveProtocol.transcript {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) : ∀ k ≤ K, Fin k → List Bool
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i =>
    if hi : i.1 < k then
      P.transcript s q r k (Nat.le_of_succ_le hk) ⟨i.1, hi⟩
    else
      let τ : Fin k → List Bool := P.transcript s q r k (Nat.le_of_succ_le hk)
      if ht : Even k then
        P.aliceSend ⟨k, hk⟩ ht s q τ
      else
        P.bobSend ⟨k, hk⟩ ht r τ

/-- Prefix transcripts of `P` agree on all earlier rounds `i : Fin k₁` for `k₁ ≤ k₂ ≤ K`. -/
lemma InteractiveProtocol.transcript_eq_of_lt {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ K) (i : Fin k₁) :
    P.transcript s q r k₂ hk₂ ⟨i.1, lt_of_lt_of_le i.2 hk₁₂⟩ =
      P.transcript s q r k₁ (le_trans hk₁₂ hk₂) i := by
  induction k₂ with
  | zero =>
    have hk₁ : k₁ = 0 := Nat.le_zero.mp hk₁₂
    subst hk₁; exact Fin.elim0 i
  | succ k₂ ih =>
    rcases Nat.lt_or_eq_of_le hk₁₂ with hlt | rfl
    · have hk₁_le : k₁ ≤ k₂ := Nat.lt_succ_iff.mp hlt
      have hi : i.1 < k₂ := lt_of_lt_of_le i.2 hk₁_le
      simp only [InteractiveProtocol.transcript, hi, ↓reduceDIte]
      exact ih hk₁_le (Nat.le_of_succ_le hk₂)
    · rfl

/-- Evaluation of `P.transcript` at an even-indexed round `i`. -/
lemma InteractiveProtocol.transcript_apply_even {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) {k : ℕ} (hk : k ≤ K) (i : Fin k) (ht : Even i.1) :
    P.transcript s q r k hk i =
      P.aliceSend ⟨i.1, lt_of_lt_of_le i.2 hk⟩ ht s q
        (P.transcript s q r i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 hk))) := by
  have hstep := P.transcript_eq_of_lt s q r i.2 hk ⟨i.1, Nat.lt_succ_self i.1⟩
  have hfin : (⟨i.1, lt_of_lt_of_le (Nat.lt_succ_self i.1) i.2⟩ : Fin k) = i := Fin.ext rfl
  rw [hfin] at hstep
  refine hstep.trans ?_
  simp [InteractiveProtocol.transcript, ht]

/-- Evaluation of `P.transcript` at an odd-indexed round `i`. -/
lemma InteractiveProtocol.transcript_apply_odd {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) {k : ℕ} (hk : k ≤ K) (i : Fin k) (ht : ¬ Even i.1) :
    P.transcript s q r k hk i =
      P.bobSend ⟨i.1, lt_of_lt_of_le i.2 hk⟩ ht r
        (P.transcript s q r i.1 (Nat.le_of_lt (lt_of_lt_of_le i.2 hk))) := by
  have hstep := P.transcript_eq_of_lt s q r i.2 hk ⟨i.1, Nat.lt_succ_self i.1⟩
  have hfin : (⟨i.1, lt_of_lt_of_le (Nat.lt_succ_self i.1) i.2⟩ : Fin k) = i := Fin.ext rfl
  rw [hfin] at hstep
  refine hstep.trans ?_
  simp [InteractiveProtocol.transcript, ht]

/-- Full `K`-round transcript of `P` on `(s, q, r)`. -/
def InteractiveProtocol.fullTranscript {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) : Fin K → List Bool :=
  P.transcript s q r K le_rfl

/-- Definitional unfolding of `InteractiveProtocol.fullTranscript`. -/
lemma InteractiveProtocol.fullTranscript_def {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) : P.fullTranscript s q r = P.transcript s q r K le_rfl :=
  rfl

/-- Evaluation of `P.fullTranscript` at an even round `t : Fin K`. -/
lemma InteractiveProtocol.fullTranscript_apply_even {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) (t : Fin K) (ht : Even t.1) :
    P.fullTranscript s q r t =
      P.aliceSend t ht s q (P.transcript s q r t.1 (Nat.le_of_lt t.2)) :=
  P.transcript_apply_even s q r le_rfl t ht

/-- Evaluation of `P.fullTranscript` at an odd round `t : Fin K`. -/
lemma InteractiveProtocol.fullTranscript_apply_odd {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) (t : Fin K) (ht : ¬ Even t.1) :
    P.fullTranscript s q r t =
      P.bobSend t ht r (P.transcript s q r t.1 (Nat.le_of_lt t.2)) :=
  P.transcript_apply_odd s q r le_rfl t ht

/-- Any `k`-round prefix transcript equals the restriction of `fullTranscript` to `Fin k`. -/
lemma InteractiveProtocol.transcript_eq_fullTranscript_comp {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) (k : ℕ) (hk : k ≤ K) (i : Fin k) :
    P.transcript s q r k hk i = P.fullTranscript s q r ⟨i.1, lt_of_lt_of_le i.2 hk⟩ :=
  (P.transcript_eq_of_lt s q r hk le_rfl i).symm

/-- Decoded output formula `P.decode r (P.fullTranscript s q r)` produced by Bob. -/
def InteractiveProtocol.output {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) : Formula m :=
  P.decode r (P.fullTranscript s q r)

/-- Definitional unfolding of `InteractiveProtocol.output`. -/
lemma InteractiveProtocol.output_def {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) : P.output s q r = P.decode r (P.fullTranscript s q r) :=
  rfl

/-- Total number of bits exchanged across all `K` rounds of `P` on `(s, q, r)`. -/
def InteractiveProtocol.totalBits {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) : ℕ :=
  ∑ t : Fin K, (P.fullTranscript s q r t).length

/-- Definitional unfolding of `InteractiveProtocol.totalBits`. -/
lemma InteractiveProtocol.totalBits_def {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) : P.totalBits s q r = ∑ t : Fin K, (P.fullTranscript s q r t).length :=
  rfl

/-- Strong interactive correctness: `s ⊢ P.output s q r` and `P.output s q r ⊢ q`. -/
def IsInteractiveCorrect {m K : ℕ} (P : InteractiveProtocol m K) (s q r : Formula m) : Prop :=
  PropositionalLogic.Entails s (P.output s q r) ∧ PropositionalLogic.Entails (P.output s q r) q

/-- Definitional unfolding of `IsInteractiveCorrect`. -/
lemma isInteractiveCorrect_def {m K : ℕ} (P : InteractiveProtocol m K) (s q r : Formula m) :
    IsInteractiveCorrect P s q r =
      (PropositionalLogic.Entails s (P.output s q r) ∧
        PropositionalLogic.Entails (P.output s q r) q) :=
  rfl

/-- Weak interactive correctness where Bob combines `P.output s q r` with `r` to deduce `q`:
`s ⊢ P.output s q r` and `(P.output s q r ∧ r) ⊢ q`. -/
def IsInteractiveWeakCorrect {m K : ℕ} (P : InteractiveProtocol m K) (s q r : Formula m) : Prop :=
  PropositionalLogic.Entails s (P.output s q r) ∧
    PropositionalLogic.Entails (.and (P.output s q r) r) q

/-- Definitional unfolding of `IsInteractiveWeakCorrect`. -/
lemma isInteractiveWeakCorrect_def {m K : ℕ} (P : InteractiveProtocol m K) (s q r : Formula m) :
    IsInteractiveWeakCorrect P s q r =
      (PropositionalLogic.Entails s (P.output s q r) ∧
        PropositionalLogic.Entails (.and (P.output s q r) r) q) :=
  rfl

/-- Strong interactive correctness implies weak interactive correctness. -/
theorem IsInteractiveCorrect.toWeak {m K : ℕ} {P : InteractiveProtocol m K} {s q r : Formula m}
    (h : IsInteractiveCorrect P s q r) : IsInteractiveWeakCorrect P s q r :=
  ⟨h.1, (entails_and_left (P.output s q r) r).trans h.2⟩

private lemma transcript_with_decode {m K : ℕ} (P : InteractiveProtocol m K)
    (f : Formula m → (Fin K → List Bool) → Formula m) (s q r : Formula m) :
    ∀ k (hk : k ≤ K), ({ P with decode := f } : InteractiveProtocol m K).transcript s q r k hk =
      P.transcript s q r k hk
  | 0, _ => rfl
  | k + 1, hk => by
    funext i
    simp only [InteractiveProtocol.transcript,
      transcript_with_decode P f s q r k (Nat.le_of_succ_le hk)]

/-- Under `s ⊢ r`, weak interactive correctness for `P` is equivalent to strong interactive
correctness for `{ P with decode := fun r' τ ↦ .and (P.decode r' τ) r' }`. -/
theorem isInteractiveWeakCorrect_iff_isInteractiveCorrect_and {m K : ℕ}
    (P : InteractiveProtocol m K) {s q r : Formula m} (hsr : PropositionalLogic.Entails s r) :
    IsInteractiveWeakCorrect P s q r ↔
      IsInteractiveCorrect { P with decode := fun r' τ ↦ .and (P.decode r' τ) r' } s q r := by
  have hout : ({ P with decode := fun r' τ ↦ .and (P.decode r' τ) r' } :
      InteractiveProtocol m K).output s q r = .and (P.output s q r) r := by
    simp only [InteractiveProtocol.output_def, InteractiveProtocol.fullTranscript_def]
    exact congrArg (fun τ ↦ PropositionalLogic.PropFormula.and (P.decode r τ) r)
      (transcript_with_decode P _ s q r K le_rfl)
  rw [isInteractiveWeakCorrect_def, isInteractiveCorrect_def, hout]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  · rw [PropositionalLogic.entails_iff_eval] at h1 hsr ⊢
    intro v hv; simp [h1 v hv, hsr v hv]
  · exact h1.trans (entails_and_left (P.output s q r) r)

/-- Round-by-round prefix-free condition for an interactive protocol `P` on `supp`: conditioned on
any prior transcript `τ` (and the non-speaking party's input), the active speaker's message set
is prefix-free. -/
def IsInteractivePrefixFree {m K : ℕ} (P : InteractiveProtocol m K)
    (supp : Set (Formula m × Formula m × Formula m)) : Prop :=
  ∀ (t : Fin K) (τ : Fin t.1 → List Bool),
    (∀ (ht : Even t.1) (r : Formula m),
      InformationTheory.IsPrefixFree
        {w : List Bool | ∃ s q, (s, q, r) ∈ supp ∧
          P.transcript s q r t.1 (Nat.le_of_lt t.2) = τ ∧ P.aliceSend t ht s q τ = w}) ∧
    (∀ (ht : ¬ Even t.1) (s q : Formula m),
      InformationTheory.IsPrefixFree
        {w : List Bool | ∃ r, (s, q, r) ∈ supp ∧
          P.transcript s q r t.1 (Nat.le_of_lt t.2) = τ ∧ P.bobSend t ht r τ = w})

/-- Definitional unfolding of `IsInteractivePrefixFree`. -/
lemma isInteractivePrefixFree_def {m K : ℕ} (P : InteractiveProtocol m K)
    (supp : Set (Formula m × Formula m × Formula m)) :
    IsInteractivePrefixFree P supp =
      ∀ (t : Fin K) (τ : Fin t.1 → List Bool),
        (∀ (ht : Even t.1) (r : Formula m),
          InformationTheory.IsPrefixFree
            {w : List Bool | ∃ s q, (s, q, r) ∈ supp ∧
              P.transcript s q r t.1 (Nat.le_of_lt t.2) = τ ∧ P.aliceSend t ht s q τ = w}) ∧
        (∀ (ht : ¬ Even t.1) (s q : Formula m),
          InformationTheory.IsPrefixFree
            {w : List Bool | ∃ r, (s, q, r) ∈ supp ∧
              P.transcript s q r t.1 (Nat.le_of_lt t.2) = τ ∧ P.bobSend t ht r τ = w}) :=
  rfl

/-- Concatenation of the first `k` round messages of `P` on `(s, q, r)`. -/
def InteractiveProtocol.concatPrefix {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) : ∀ k ≤ K, List Bool
  | 0, _ => []
  | k + 1, hk =>
    P.concatPrefix s q r k (Nat.le_of_succ_le hk) ++ P.fullTranscript s q r ⟨k, hk⟩

/-- Concatenation of all `K` round messages of `P` into a single binary codeword. -/
def InteractiveProtocol.concatTranscript {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) : List Bool :=
  P.concatPrefix s q r K le_rfl

/-- The length of `P.concatPrefix s q r k hk` equals the partial sum of round lengths. -/
lemma InteractiveProtocol.concatPrefix_length {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) (k : ℕ) (hk : k ≤ K) :
    (P.concatPrefix s q r k hk).length =
      ∑ i : Fin k, (P.fullTranscript s q r ⟨i.1, lt_of_lt_of_le i.2 hk⟩).length := by
  induction k with
  | zero => simp [InteractiveProtocol.concatPrefix]
  | succ k ih =>
    simp [InteractiveProtocol.concatPrefix, ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc]

/-- The length of `P.concatTranscript s q r` equals `P.totalBits s q r`. -/
@[simp]
theorem InteractiveProtocol.concatTranscript_length {m K : ℕ} (P : InteractiveProtocol m K)
    (s q r : Formula m) :
    (P.concatTranscript s q r).length = P.totalBits s q r := by
  rw [InteractiveProtocol.concatTranscript, P.concatPrefix_length s q r K le_rfl,
    InteractiveProtocol.totalBits_def]

private lemma concatPrefix_eq_of_prefix_fixed_r {m K : ℕ} (P : InteractiveProtocol m K)
    {supp : Set (Formula m × Formula m × Formula m)} (hpf : IsInteractivePrefixFree P supp)
    {s₁ q₁ s₂ q₂ r : Formula m} (h₁ : (s₁, q₁, r) ∈ supp) (h₂ : (s₂, q₂, r) ∈ supp) :
    ∀ (k : ℕ) (hk : k ≤ K),
      P.concatPrefix s₁ q₁ r k hk <+: P.concatPrefix s₂ q₂ r k hk →
        P.transcript s₁ q₁ r k hk = P.transcript s₂ q₂ r k hk ∧
          P.concatPrefix s₁ q₁ r k hk = P.concatPrefix s₂ q₂ r k hk
  | 0, _, _ => ⟨funext fun i ↦ Fin.elim0 i, rfl⟩
  | k + 1, hk, hpref => by
    have hk' : k ≤ K := Nat.le_of_succ_le hk
    simp only [InteractiveProtocol.concatPrefix] at hpref ⊢
    rcases hpref with ⟨t, ht⟩
    rw [List.append_assoc] at ht
    have hsplit : P.concatPrefix s₁ q₁ r k hk' <+: P.concatPrefix s₂ q₂ r k hk' ∨
        P.concatPrefix s₂ q₂ r k hk' <+: P.concatPrefix s₁ q₁ r k hk' := by
      rcases List.append_eq_append_iff.mp ht with ⟨a, ha, _⟩ | ⟨a, ha, _⟩
      · exact Or.inl ⟨a, ha.symm⟩
      · exact Or.inr ⟨a, ha.symm⟩
    have ⟨hτ, hu⟩ : P.transcript s₁ q₁ r k hk' = P.transcript s₂ q₂ r k hk' ∧
        P.concatPrefix s₁ q₁ r k hk' = P.concatPrefix s₂ q₂ r k hk' := by
      rcases hsplit with hp₁₂ | hp₂₁
      · exact concatPrefix_eq_of_prefix_fixed_r P hpf h₁ h₂ k hk' hp₁₂
      · obtain ⟨hτ', hu'⟩ := concatPrefix_eq_of_prefix_fixed_r P hpf h₂ h₁ k hk' hp₂₁
        exact ⟨hτ'.symm, hu'.symm⟩
    have hw_pref : P.fullTranscript s₁ q₁ r ⟨k, hk⟩ <+: P.fullTranscript s₂ q₂ r ⟨k, hk⟩ :=
      ⟨t, List.append_cancel_left (hu ▸ ht)⟩
    have hw : P.fullTranscript s₁ q₁ r ⟨k, hk⟩ = P.fullTranscript s₂ q₂ r ⟨k, hk⟩ := by
      by_cases hev : Even k
      · rw [P.fullTranscript_apply_even s₁ q₁ r ⟨k, hk⟩ hev,
          P.fullTranscript_apply_even s₂ q₂ r ⟨k, hk⟩ hev] at hw_pref ⊢
        exact (hpf ⟨k, hk⟩ (P.transcript s₁ q₁ r k hk')).1 hev r
          _ ⟨s₁, q₁, h₁, rfl, rfl⟩
          _ ⟨s₂, q₂, h₂, hτ.symm, by rw [hτ]⟩
          hw_pref
      · rw [P.fullTranscript_apply_odd s₁ q₁ r ⟨k, hk⟩ hev,
          P.fullTranscript_apply_odd s₂ q₂ r ⟨k, hk⟩ hev, hτ]
    refine ⟨funext fun i ↦ ?_, by rw [hu, hw]⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hi | hi_eq
    · simp only [InteractiveProtocol.transcript, hi, ↓reduceDIte]
      exact congrFun hτ ⟨i.1, hi⟩
    · have hi_fin : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi_eq
      rw [hi_fin, P.transcript_eq_fullTranscript_comp s₁ q₁ r (k + 1) hk ⟨k, Nat.lt_succ_self k⟩,
        P.transcript_eq_fullTranscript_comp s₂ q₂ r (k + 1) hk ⟨k, Nat.lt_succ_self k⟩]
      exact hw

/-- For fixed `r` and `IsInteractivePrefixFree P supp`, if `P.concatTranscript s₁ q₁ r` is a
prefix of `P.concatTranscript s₂ q₂ r`, then the full transcripts coincide. -/
theorem InteractiveProtocol.fullTranscript_eq_of_concatTranscript_prefix {m K : ℕ}
    (P : InteractiveProtocol m K) {supp : Set (Formula m × Formula m × Formula m)}
    (hpf : IsInteractivePrefixFree P supp) {s₁ q₁ s₂ q₂ r : Formula m}
    (h₁ : (s₁, q₁, r) ∈ supp) (h₂ : (s₂, q₂, r) ∈ supp)
    (hpref : P.concatTranscript s₁ q₁ r <+: P.concatTranscript s₂ q₂ r) :
    P.fullTranscript s₁ q₁ r = P.fullTranscript s₂ q₂ r :=
  (concatPrefix_eq_of_prefix_fixed_r P hpf h₁ h₂ K le_rfl hpref).1

/-- When `q = s`, `s ⊢ r`, and `P` is weakly interactive correct at `(s, s, r)`, conjoining
`P.output s s r` with `r` recovers `kernel s` identically. -/
theorem kernel_and_eq_of_isInteractiveWeakCorrect_self {m K : ℕ}
    (P : InteractiveProtocol m K) {s r : Formula m}
    (hcorr : IsInteractiveWeakCorrect P s s r) (hsr : PropositionalLogic.Entails s r) :
    kernel (.and (P.output s s r) r) = kernel s := by
  have heq : PropositionalLogic.SemEquiv (.and (P.output s s r) r) s := by
    rw [PropositionalLogic.semEquiv_iff_entails_and_entails]
    refine ⟨hcorr.2, ?_⟩
    rw [PropositionalLogic.entails_iff_eval]
    intro v hv
    simp [PropositionalLogic.entails_iff_eval.mp hcorr.1 v hv,
      PropositionalLogic.entails_iff_eval.mp hsr v hv]
  exact (semEquiv_iff_kernel_eq _ _).mp heq

/-- Under `IsInteractivePrefixFree` and weak self-correctness (`q = s`, `s ⊢ r`), any
representative family with distinct kernels induces an injective prefix-free binary code via
`P.concatTranscript`. -/
theorem isPrefixFreeCode_concatTranscript_of_rep {m K : ℕ} (P : InteractiveProtocol m K)
    {supp : Set (Formula m × Formula m × Formula m)} (hpf : IsInteractivePrefixFree P supp)
    (r : Formula m) {ι : Type*} (rep : ι → Formula m)
    (hsupp : ∀ i, (rep i, rep i, r) ∈ supp)
    (hcorr : ∀ i, IsInteractiveWeakCorrect P (rep i) (rep i) r)
    (hsr : ∀ i, PropositionalLogic.Entails (rep i) r)
    (hinj : Function.Injective (fun i ↦ kernel (rep i))) :
    InformationTheory.IsPrefixFreeCode (fun i ↦ P.concatTranscript (rep i) (rep i) r) := by
  rw [InformationTheory.isPrefixFreeCode_iff_forall_prefix]
  intro i₁ i₂ hpref
  have hft : P.fullTranscript (rep i₁) (rep i₁) r = P.fullTranscript (rep i₂) (rep i₂) r :=
    P.fullTranscript_eq_of_concatTranscript_prefix hpf (hsupp i₁) (hsupp i₂) hpref
  have hout : P.output (rep i₁) (rep i₁) r = P.output (rep i₂) (rep i₂) r := by
    simp only [InteractiveProtocol.output_def, hft]
  have hker₁ := kernel_and_eq_of_isInteractiveWeakCorrect_self P (hcorr i₁) (hsr i₁)
  have hker₂ := kernel_and_eq_of_isInteractiveWeakCorrect_self P (hcorr i₂) (hsr i₂)
  exact hinj (by dsimp only; rw [← hker₁, ← hker₂, hout])

end Protocols

/-! ### Concrete $m = 2$ Worked Examples and Protocol Benchmark -/

section ConcreteExamples

/-- Concrete two-variable disjunction $X_0 \lor X_1$. -/
def exOr2 : Formula 2 := .or (.var 0) (.var 1)

/-- Concrete two-variable negation $\neg X_0$. -/
def exNot2 : Formula 2 := .neg (.var 0)

/-- Concrete two-variable conjunction $X_0 \land X_1$. -/
def exAnd2 : Formula 2 := .and (.var 0) (.var 1)

/-- Concrete two-variable conjunction $(\neg X_0) \land X_1$. -/
def exNegAnd2 : Formula 2 := .and (.neg (.var 0)) (.var 1)

/-- The normalized kernel size of $X_0 \lor X_1$ in $\mathcal{L}_2$ is $3/4$. -/
theorem normKernelSize_exOr2 : normKernelSize exOr2 = 3 / 4 := by
  have hcard : (kernel exOr2).card = 3 := by decide
  rw [normKernelSize_def, hcard]
  norm_num

/-- The normalized kernel size of $\neg X_0$ in $\mathcal{L}_2$ is $1/2$. -/
theorem normKernelSize_exNot2 : normKernelSize exNot2 = 1 / 2 := by
  have hcard : (kernel exNot2).card = 2 := by decide
  rw [normKernelSize_def, hcard]
  norm_num

/-- The normalized kernel size of $X_0 \land X_1$ in $\mathcal{L}_2$ is $1/4$. -/
theorem normKernelSize_exAnd2 : normKernelSize exAnd2 = 1 / 4 := by
  have hcard : (kernel exAnd2).card = 1 := by decide
  rw [normKernelSize_def, hcard]
  norm_num

/-- The normalized kernel size of $(\neg X_0) \land X_1$ in $\mathcal{L}_2$ is $1/4$. -/
theorem normKernelSize_exNegAnd2 : normKernelSize exNegAnd2 = 1 / 4 := by
  have hcard : (kernel exNegAnd2).card = 1 := by decide
  rw [normKernelSize_def, hcard]
  norm_num

/-- The kernel of $(X_0 \lor X_1) \land (\neg X_0)$ equals the kernel of $(\neg X_0) \land X_1$. -/
theorem kernel_and_exOr2_exNot2 : kernel (.and exOr2 exNot2) = kernel exNegAnd2 := by
  decide

/-- Positive entailment check: $X_0 \land X_1 \vdash X_0 \lor X_1$. -/
theorem entails_exAnd2_exOr2 : PropositionalLogic.Entails exAnd2 exOr2 := by
  rw [PropositionalLogic.entails_iff_eval]
  intro v hv
  simp only [exAnd2, exOr2, PropositionalLogic.eval_and, PropositionalLogic.eval_or,
    PropositionalLogic.eval_var, Bool.and_eq_true, Bool.or_eq_true] at hv ⊢
  exact Or.inl hv.1

/-- Negative entailment check: $X_0 \land X_1 \not\vdash \neg X_0$. -/
theorem not_entails_exAnd2_exNot2 : ¬ PropositionalLogic.Entails exAnd2 exNot2 := by
  rw [PropositionalLogic.entails_iff_eval]
  intro h
  have hv := h (fun _ ↦ true) (by simp [exAnd2])
  simp [exNot2] at hv

/-- Negative entailment check: $\neg X_0 \not\vdash X_0 \lor X_1$ (witnessed by `(false, false)`).
-/
theorem not_entails_exNot2_exOr2 : ¬ PropositionalLogic.Entails exNot2 exOr2 := by
  rw [PropositionalLogic.entails_iff_eval]
  intro h
  have hv := h (fun _ ↦ false) (by simp [exNot2])
  simp [exOr2] at hv

/-- Positive entailment check: $(\neg X_0) \land X_1 \vdash \neg X_0$. -/
theorem entails_exNegAnd2_exNot2 : PropositionalLogic.Entails exNegAnd2 exNot2 := by
  rw [PropositionalLogic.entails_iff_eval]
  intro v hv
  simp only [exNegAnd2, PropositionalLogic.eval_and, Bool.and_eq_true] at hv
  exact hv.1

/-- Positive entailment check: $(\neg X_0) \land X_1 \vdash X_0 \lor X_1$. -/
theorem entails_exNegAnd2_exOr2 : PropositionalLogic.Entails exNegAnd2 exOr2 := by
  rw [PropositionalLogic.entails_iff_eval]
  intro v hv
  simp only [exNegAnd2, exOr2, PropositionalLogic.eval_and, PropositionalLogic.eval_or,
    PropositionalLogic.eval_var, Bool.and_eq_true, Bool.or_eq_true] at hv ⊢
  exact Or.inr hv.2

/-- Figure 1(b) implication formula $X_1 \Rightarrow X_2$ in $\mathcal{L}_2$
(with ordered variables $X_1, X_2$ indexed by `0, 1 : Fin 2`). -/
def fig1Imp2 : Formula 2 := PropositionalLogic.imp (.var 0) (.var 1)

/-- Figure 1(b) disjunctive formula $\neg X_1 \lor X_2$ in $\mathcal{L}_2$. -/
def fig1NegOr2 : Formula 2 := .or (.neg (.var 0)) (.var 1)

/-- Figure 1(c) negation formula $\neg X_2$ in $\mathcal{L}_2$. -/
def fig1NotX2 : Formula 2 := .neg (.var 1)

/-- Figure 1(d)–(e) conjunction $(X_1 \Rightarrow X_2) \land \neg X_2$ in $\mathcal{L}_2$. -/
def fig1Conj2 : Formula 2 := .and fig1Imp2 fig1NotX2

/-- Figure 1(e) conclusion $\neg X_1$ in $\mathcal{L}_2$. -/
def fig1NotX1 : Formula 2 := .neg (.var 0)

/-- Figure 1(b): $X_1 \Rightarrow X_2$ and $\neg X_1 \lor X_2$ are logically equivalent and have
identical kernels $\kappa(X_1 \Rightarrow X_2) = \kappa(\neg X_1 \lor X_2)$. -/
theorem kernel_fig1Imp2_eq_kernel_fig1NegOr2 :
    kernel fig1Imp2 = kernel fig1NegOr2 ∧ PropositionalLogic.SemEquiv fig1Imp2 fig1NegOr2 := by
  have hk : kernel fig1Imp2 = kernel fig1NegOr2 := by decide
  exact ⟨hk, (semEquiv_iff_kernel_eq fig1Imp2 fig1NegOr2).mpr hk⟩

/-- Figure 1(b): the normalized kernel size of $X_1 \Rightarrow X_2$ in $\mathcal{L}_2$ is $3/4$. -/
theorem normKernelSize_fig1Imp2 : normKernelSize fig1Imp2 = 3 / 4 := by
  have hcard : (kernel fig1Imp2).card = 3 := by decide
  rw [normKernelSize_def, hcard]; norm_num

/-- Figure 1(c): the normalized kernel size of $\neg X_2$ in $\mathcal{L}_2$ is $1/2$. -/
theorem normKernelSize_fig1NotX2 : normKernelSize fig1NotX2 = 1 / 2 := by
  have hcard : (kernel fig1NotX2).card = 2 := by decide
  rw [normKernelSize_def, hcard]; norm_num

/-- Figure 1(d): the kernel of $(X_1 \Rightarrow X_2) \land \neg X_2$ is the intersection
$\kappa(X_1 \Rightarrow X_2) \cap \kappa(\neg X_2)$ and has normalized kernel size $1/4$. -/
theorem kernel_and_normKernelSize_fig1Conj2 :
    kernel fig1Conj2 = kernel fig1Imp2 ∩ kernel fig1NotX2 ∧
      normKernelSize fig1Conj2 = 1 / 4 := by
  have hcard : (kernel fig1Conj2).card = 1 := by decide
  refine ⟨kernel_and fig1Imp2 fig1NotX2, ?_⟩
  rw [normKernelSize_def, hcard]; norm_num

/-- Figure 1(e): $(X_1 \Rightarrow X_2) \land \neg X_2 \vdash \neg X_1$, corresponding to the
strict kernel inclusion $\kappa((X_1 \Rightarrow X_2) \land \neg X_2) \subset \kappa(\neg X_1)$. -/
theorem entails_fig1Conj2_fig1NotX1 :
    PropositionalLogic.Entails fig1Conj2 fig1NotX1 ∧
      kernel fig1Conj2 ⊂ kernel fig1NotX1 := by
  have hsub : kernel fig1Conj2 ⊆ kernel fig1NotX1 := by decide
  have hssub : kernel fig1Conj2 ⊂ kernel fig1NotX1 := by decide
  exact ⟨(entails_iff_kernel_subset fig1Conj2 fig1NotX1).mpr hsub, hssub⟩

/-- Concrete two-round interactive protocol on `m = 2` variables where Alice sends 1 bit
testing whether `s` holds on the all-true assignment, Bob sends 1 bit testing `r` on the
all-false assignment, and Bob decodes `.var 0` or `.neg (.var 0)`. -/
def exProtocol2 : InteractiveProtocol 2 2 where
  aliceSend _ _ s _ _ := [PropositionalLogic.eval (fun _ ↦ true) s]
  bobSend _ _ r _ := [PropositionalLogic.eval (fun _ ↦ false) r]
  decode _ τ := if τ 0 = [true] then .var 0 else .neg (.var 0)

/-- Support set `{(exAnd2, exOr2, exOr2), (exNegAnd2, exNot2, exOr2)}` for `exProtocol2`. -/
def exSupp2 : Set (Formula 2 × Formula 2 × Formula 2) :=
  {(exAnd2, exOr2, exOr2), (exNegAnd2, exNot2, exOr2)}

/-- `exProtocol2` is strongly interactive correct on every triple in `exSupp2`. -/
theorem exProtocol2_correct :
    ∀ x ∈ exSupp2, IsInteractiveCorrect exProtocol2 x.1 x.2.1 x.2.2 := by
  rintro x (rfl | rfl)
  · have hout : exProtocol2.output exAnd2 exOr2 exOr2 = .var 0 := by
      simp [InteractiveProtocol.output_def, InteractiveProtocol.fullTranscript_def,
        InteractiveProtocol.transcript, exProtocol2, exAnd2]
    rw [isInteractiveCorrect_def, hout]
    refine ⟨?_, ?_⟩
    · rw [PropositionalLogic.entails_iff_eval]
      intro v hv
      simp only [exAnd2, PropositionalLogic.eval_and, PropositionalLogic.eval_var,
        Bool.and_eq_true] at hv ⊢
      exact hv.1
    · rw [PropositionalLogic.entails_iff_eval]
      intro v hv
      simp only [exOr2, PropositionalLogic.eval_or, PropositionalLogic.eval_var,
        Bool.or_eq_true] at hv ⊢
      exact Or.inl hv
  · have hout : exProtocol2.output exNegAnd2 exNot2 exOr2 = exNot2 := by
      simp [InteractiveProtocol.output_def, InteractiveProtocol.fullTranscript_def,
        InteractiveProtocol.transcript, exProtocol2, exNegAnd2, exNot2]
    rw [isInteractiveCorrect_def, hout]
    exact ⟨entails_exNegAnd2_exNot2, PropositionalLogic.Entails.refl exNot2⟩

/-- `exProtocol2` satisfies `IsInteractivePrefixFree` on `exSupp2`. -/
theorem exProtocol2_prefixFree : IsInteractivePrefixFree exProtocol2 exSupp2 := by
  intro t τ
  refine ⟨fun ht r w₁ ⟨s₁, q₁, h₁, _, hw₁⟩ w₂ ⟨s₂, q₂, h₂, _, hw₂⟩ hpref ↦ ?_,
    fun ht s q w₁ ⟨r₁, h₁, _, hw₁⟩ w₂ ⟨r₂, h₂, _, hw₂⟩ _ ↦ ?_⟩
  · simp only [exSupp2, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨hs₁, hq₁, _⟩ | ⟨hs₁, hq₁, _⟩ <;>
      rcases h₂ with ⟨hs₂, hq₂, _⟩ | ⟨hs₂, hq₂, _⟩
    · rw [hs₁, hq₁] at hw₁
      rw [hs₂, hq₂] at hw₂
      exact hw₁.symm.trans hw₂
    · rw [hs₁, hq₁] at hw₁
      rw [hs₂, hq₂] at hw₂
      change [true] = w₁ at hw₁
      change [false] = w₂ at hw₂
      rw [← hw₁, ← hw₂] at hpref
      cases hpref with
      | intro _ hnil => cases hnil
    · rw [hs₁, hq₁] at hw₁
      rw [hs₂, hq₂] at hw₂
      change [false] = w₁ at hw₁
      change [true] = w₂ at hw₂
      rw [← hw₁, ← hw₂] at hpref
      cases hpref with
      | intro _ hnil => cases hnil
    · rw [hs₁, hq₁] at hw₁
      rw [hs₂, hq₂] at hw₂
      exact hw₁.symm.trans hw₂
  · simp only [exSupp2, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨_, _, hr₁⟩ | ⟨_, _, hr₁⟩ <;>
      rcases h₂ with ⟨_, _, hr₂⟩ | ⟨_, _, hr₂⟩ <;>
      · rw [hr₁] at hw₁
        rw [hr₂] at hw₂
        exact hw₁.symm.trans hw₂

/-- `exProtocol2` uses exactly `2` bits on every input triple. -/
theorem exProtocol2_totalBits (s q r : Formula 2) : exProtocol2.totalBits s q r = 2 := by
  simp [InteractiveProtocol.totalBits_def, Fin.sum_univ_two,
    InteractiveProtocol.fullTranscript_def, InteractiveProtocol.transcript, exProtocol2]

end ConcreteExamples

end Papers.arxiv_2501_00612
