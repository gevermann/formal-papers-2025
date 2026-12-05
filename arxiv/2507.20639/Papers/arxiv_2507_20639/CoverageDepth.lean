module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Matteo Bertuzzo, Alberto Ravagnani, Eitan Yaakobi,
  "The Coverage Depth Problem in DNA Storage Over Small Alphabets",
  arXiv:2507.20639 (v1), https://arxiv.org/abs/2507.20639.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2507.20639/README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# The Coverage Depth Problem, Coupon-Collector Expectation Formula, Duality, and the MDS Bound

This module formalizes Sections II and IV of Bertuzzo, Ravagnani, and Yaakobi,
*The Coverage Depth Problem in DNA Storage Over Small Alphabets* (`arXiv:2507.20639v1`):

1. **Information sets of arbitrary cardinality (`IsSpanningColSet`, `IsCodeInformationSet`,
   `alphaMatrix`, `alphaCode`)**: coordinate subsets $S \subseteq \iota$ on which the punctured code
   $\pi_S(\mathcal{C})$ has full dimension $\dim(\mathcal{C})$ (equivalently, the columns of any
   full-row-rank generator matrix $G$ indexed by $S$ span $\mathbb{F}_q^k$ or form a submatrix of
   rank $k$), the information-set counts $\alpha(G, s)$ and $\alpha(\mathcal{C}, s)$, row-space
   invariance $\alpha(G, s) = \alpha(\mathcal{C}, s)$, and vanishing $\alpha(\mathcal{C}, s) = 0$
   for $0 \le s < k$.
2. **The Coverage Depth Problem and row-space invariance (`nonSpanningDrawCount`,
   `expectedReadsMatrix`, `nonInfoDrawCount`, `expectedReadsCode`, `optimalExpectedReads`)**:
   first-principles probabilistic definition of $\mathbb{E}[G]$ and $\mathbb{E}[\mathcal{C}]$ as the
   expected number of uniformly random independent column draws with replacement needed until the
   drawn columns span $\mathbb{F}_q^k$ (Problem A), row-space invariance $\mathbb{E}[G] =
   \mathbb{E}[G']$ (Proposition 1), the optimal coverage depth $\mathbb{E}_{\mathrm{opt}}[n, k]_q$
   and attainment existence over finite fields (Problem B), and the combinatorial formula
   $$\mathbb{E}[\mathcal{C}] =
     n H_n - \sum_{s=k}^{n-1} \frac{\alpha(\mathcal{C}, s)}{\binom{n-1}{s}}$$
   (Proposition 2).
3. **Support-constrained subcodes and duality (`supportedSubcode`, `betaCode`,
   `betaCode_eq_betaCode_euclideanDual`, `alphaCode_eq_betaCode_euclideanDual`)**:
   the subcode $\mathcal{C}(S) = \{x \in \mathcal{C} \mid \sigma(x) \subseteq S\}$, rank-nullity
   $\dim(\pi_S(\mathcal{C})) + \dim(\mathcal{C}(S^{\mathsf{c}})) = k$, Ravagnani's duality identity
   $\dim(\mathcal{C}(S)) + n = k + s + \dim(\mathcal{C}^\perp(S^{\mathsf{c}}))$ and
   $|\mathcal{C}(S)| \cdot q^{n-s} = |\mathcal{C}| \cdot |\mathcal{C}^\perp(S^{\mathsf{c}})|$,
   the counts $\beta_\ell(\mathcal{C}, s)$, and Lemma 1:
   $$\beta_\ell(\mathcal{C}, s) = \beta_{\ell + s - k}(\mathcal{C}^\perp, n - s), \qquad
     \alpha(\mathcal{C}, s) = \beta_{s - k}(\mathcal{C}^\perp, n - s).$$
4. **The MDS coverage-depth lower bound and equality characterization (Theorem 1, Remark 1,
   Example 2)**: for every $[n, k]_q$ code $\mathcal{C}$ and generator matrix $G$,
   $$\mathbb{E}[G] = \mathbb{E}[\mathcal{C}] \ge \sum_{i=0}^{k-1} \frac{n}{n - i} =
     n(H_n - H_{n-k}),$$
   with equality for $C \neq \bot$ if and only if $\mathcal{C}$ is Maximum Distance Separable
   (`TauCeti.IsMDS C`).

## Main declarations

* `Papers.«arxiv-2507.20639».IsSpanningColSet`, `Papers.«arxiv-2507.20639».IsCodeInformationSet`,
  `Papers.«arxiv-2507.20639».isCodeInformationSet_iff_isSpanningColSet`,
  `Papers.«arxiv-2507.20639».isCodeInformationSet_iff_rank_submatrix_eq`.
* `Papers.«arxiv-2507.20639».alphaMatrix`, `Papers.«arxiv-2507.20639».alphaCode`,
  `Papers.«arxiv-2507.20639».alphaMatrix_eq_alphaCode`,
  `Papers.«arxiv-2507.20639».alphaCode_eq_zero_of_lt`.
* `Papers.«arxiv-2507.20639».expectedReadsMatrix`, `Papers.«arxiv-2507.20639».expectedReadsCode`,
  `Papers.«arxiv-2507.20639».expectedReadsMatrix_eq_expectedReadsCode`,
  `Papers.«arxiv-2507.20639».expectedReadsMatrix_eq_of_generatedBy_eq`,
  `Papers.«arxiv-2507.20639».expectedReadsCode_eq_sub_sum_alphaCode`,
  `Papers.«arxiv-2507.20639».optimalExpectedReads`,
  `Papers.«arxiv-2507.20639».exists_code_optimalExpectedReads`.
* `Papers.«arxiv-2507.20639».supportedSubcode`, `Papers.«arxiv-2507.20639».betaCode`,
  `Papers.«arxiv-2507.20639».finrank_puncture_add_finrank_supportedSubcode_compl`,
  `Papers.«arxiv-2507.20639».finrank_supportedSubcode_add_card`,
  `Papers.«arxiv-2507.20639».natCard_supportedSubcode_mul_pow`,
  `Papers.«arxiv-2507.20639».betaCode_eq_betaCode_euclideanDual`,
  `Papers.«arxiv-2507.20639».alphaCode_eq_betaCode_euclideanDual`.
* `Papers.«arxiv-2507.20639».alphaCode_eq_choose_of_isMDS`,
  `Papers.«arxiv-2507.20639».expectedReadsCode_eq_of_isMDS`,
  `Papers.«arxiv-2507.20639».le_expectedReadsCode_of_harmonic`,
  `Papers.«arxiv-2507.20639».expectedReadsCode_eq_harmonic_iff_isMDS`,
  `Papers.«arxiv-2507.20639».optimalExpectedReads_eq_of_exists_isMDS`.

## Source correspondence

* `final_version_isit.tex`:
  * `\label{first_problem}` (Problem A): `expectedReadsMatrix`, `expectedReadsCode`.
  * `\label{independence_from_G_proposition}` (Proposition 1):
    `expectedReadsMatrix_eq_of_generatedBy_eq`, `expectedReadsMatrix_eq_expectedReadsCode`.
  * `\label{second_problem}` (Problem B): `optimalExpectedReads`,
    `exists_code_optimalExpectedReads`.
  * `\label{thm_MDS_bound}` (Theorem 1): `le_expectedReadsCode_of_harmonic`,
    `sum_div_le_expectedReadsCode`, `expectedReadsCode_eq_harmonic_iff_isMDS`,
    `expectedReadsMatrix_eq_harmonic_iff_isMDS`.
  * Section II Remark 1: `optimalExpectedReads_eq_of_exists_isMDS`.
  * Section IV Definition 1 & Definition 2: `IsCodeInformationSet`, `IsSpanningColSet`,
    `isCodeInformationSet_iff_isSpanningColSet`, `isCodeInformationSet_iff_rank_submatrix_eq`,
    `alphaMatrix`, `alphaCode`, `alphaMatrix_eq_alphaCode`.
  * `\label{E_k[C]_general_formula}` (Proposition 2): `expectedReadsCode_eq_sub_sum_alphaCode`,
    `expectedReadsMatrix_eq_sub_sum_alphaMatrix`.
  * Section IV Remark 2 & Example 2: `alphaCode_eq_zero_of_lt`, `alphaCode_eq_choose_of_isMDS`,
    `expectedReadsCode_eq_of_isMDS`.
  * `\label{beta_definition}` (Notation 1): `supportedSubcode`, `betaCode`.
  * `\label{rank_nullity}`, `\label{rank_nullity_2}`, `\label{rank_nullity_dual}`,
    `\label{beta_relation}`, `\label{alpha_beta_formula}` (Lemma 1):
    `finrank_puncture_add_finrank_supportedSubcode_compl`,
    `finrank_supportedSubcode_add_card`, `natCard_supportedSubcode_mul_pow`,
    `betaCode_eq_betaCode_euclideanDual`, `alphaCode_eq_betaCode_euclideanDual`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2507_20639

/-! ### Support-constrained subcodes $\mathcal{C}(S)$ and rank-nullity -/

section SupportedSubcode

variable {F ι : Type*} [Field F]

/-- For a linear code $\mathcal{C} \subseteq \mathbb{F}_q^\iota$ and a coordinate subset
$S \subseteq \iota$, `supportedSubcode C S` is the subcode
$\mathcal{C}(S) = \{x \in \mathcal{C} \mid \sigma(x) \subseteq S\}$ of codewords supported in
$S$. -/
def supportedSubcode (C : TauCeti.LinearCode F ι) (S : Finset ι) : TauCeti.LinearCode F ι :=
  C ⊓ Submodule.pi ((S : Set ι)ᶜ) (fun _ ↦ (⊥ : Submodule F F))

/-- Definitional expansion of `supportedSubcode`. -/
theorem supportedSubcode_def (C : TauCeti.LinearCode F ι) (S : Finset ι) :
    supportedSubcode C S = C ⊓ Submodule.pi ((S : Set ι)ᶜ) (fun _ ↦ (⊥ : Submodule F F)) := by
  unfold supportedSubcode
  rfl

/-- A word belongs to `supportedSubcode C S` if and only if it lies in `C` and its Hamming support
is contained in `S`. -/
@[simp, grind =]
theorem mem_supportedSubcode_iff {C : TauCeti.LinearCode F ι} {S : Finset ι} {x : ι → F} :
    x ∈ supportedSubcode C S ↔ x ∈ C ∧ Function.support x ⊆ (S : Set ι) := by
  rw [supportedSubcode_def, Submodule.mem_inf, Submodule.mem_pi]
  refine and_congr_right' ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · by_contra his
    exact hi ((Submodule.mem_bot F).mp (h i his))
  · rw [Submodule.mem_bot]
    by_contra hne
    exact hi (h hne)

/-- The dimension of `supportedSubcode C S` equals the dimension of the shortened code
`TauCeti.shorten C S`. -/
theorem finrank_supportedSubcode_eq_finrank_shorten (C : TauCeti.LinearCode F ι) (S : Finset ι) :
    Module.finrank F (supportedSubcode C S) = Module.finrank F (TauCeti.shorten C (S : Set ι)) :=
  (TauCeti.finrank_shorten_eq C (S : Set ι)).symm

/-- **Rank-nullity for coordinate projection**: for any finite-length linear code $\mathcal{C}$ and
coordinate subset $S$, $\dim(\pi_S(\mathcal{C})) + \dim(\mathcal{C}(S^{\mathsf{c}})) =
\dim(\mathcal{C})$. -/
theorem finrank_puncture_add_finrank_supportedSubcode_compl [Fintype ι] [DecidableEq ι]
    (C : TauCeti.LinearCode F ι) (S : Finset ι) :
    Module.finrank F (TauCeti.puncture C (S : Set ι)) +
      Module.finrank F (supportedSubcode C Sᶜ) = Module.finrank F C := by
  rw [finrank_supportedSubcode_eq_finrank_shorten, Finset.coe_compl]
  exact TauCeti.finrank_puncture_add_finrank_shorten_compl C (S : Set ι)

/-- **Dimension duality for support-constrained subcodes**:
$\dim(\mathcal{C}(S)) + n = \dim(\mathcal{C}) + |S| + \dim(\mathcal{C}^\perp(S^{\mathsf{c}}))$. -/
theorem finrank_supportedSubcode_add_card [Fintype ι] [DecidableEq ι]
    (C : TauCeti.LinearCode F ι) (S : Finset ι) :
    Module.finrank F (supportedSubcode C S) + Fintype.card ι =
      Module.finrank F C + S.card +
        Module.finrank F (supportedSubcode (Submodule.euclideanDual C) Sᶜ) := by
  have hrn := TauCeti.finrank_shorten_add_finrank_puncture_compl C (S : Set ι)
  have hdual := Submodule.finrank_add_finrank_euclideanDual (TauCeti.puncture C (S : Set ι)ᶜ)
  rw [TauCeti.euclideanDual_puncture (S : Set ι)ᶜ C] at hdual
  have hcard : Fintype.card ↥((S : Set ι)ᶜ) = Fintype.card ι - S.card := by
    rw [Fintype.card_compl_set]
    exact congrArg (Fintype.card ι - ·) (Fintype.card_coe S)
  have hle : S.card ≤ Fintype.card ι := S.card_le_univ
  rw [finrank_supportedSubcode_eq_finrank_shorten, finrank_supportedSubcode_eq_finrank_shorten,
    Finset.coe_compl]
  omega

/-- **Cardinality duality for support-constrained subcodes**: over a finite field $F$,
$|\mathcal{C}(S)| \cdot |F|^{n - |S|} = |\mathcal{C}| \cdot
|\mathcal{C}^\perp(S^{\mathsf{c}})|$. -/
theorem natCard_supportedSubcode_mul_pow [Fintype F] [Fintype ι] [DecidableEq ι]
    (C : TauCeti.LinearCode F ι) (S : Finset ι) :
    Nat.card (supportedSubcode C S) * Fintype.card F ^ (Fintype.card ι - S.card) =
      Nat.card C * Nat.card (supportedSubcode (Submodule.euclideanDual C) Sᶜ) := by
  have hdim := finrank_supportedSubcode_add_card C S
  have hle : S.card ≤ Fintype.card ι := S.card_le_univ
  have hpow :
      Module.finrank F (supportedSubcode C S) + (Fintype.card ι - S.card) =
        Module.finrank F C +
          Module.finrank F (supportedSubcode (Submodule.euclideanDual C) Sᶜ) := by
    omega
  rw [Module.natCard_eq_pow_finrank (K := F) (V := supportedSubcode C S),
    Module.natCard_eq_pow_finrank (K := F) (V := C),
    Module.natCard_eq_pow_finrank (K := F)
      (V := supportedSubcode (Submodule.euclideanDual C) Sᶜ),
    Nat.card_eq_fintype_card, ← pow_add, ← pow_add, hpow]

end SupportedSubcode

/-! ### Information sets of arbitrary cardinality and $\alpha(G, s)$, $\alpha(\mathcal{C}, s)$ -/

section InformationSets

variable {F κ ι : Type*} [Field F]

/-- A subset of column indices $S \subseteq \iota$ of a matrix $G \in F^{\kappa \times \iota}$ is a
**spanning column set** if the columns $\{g_j : j \in S\}$ span $F^\kappa$. -/
def IsSpanningColSet (G : Matrix κ ι F) (S : Finset ι) : Prop :=
  Submodule.span F (G.col '' (S : Set ι)) = ⊤

/-- Definitional expansion of `IsSpanningColSet`. -/
theorem isSpanningColSet_def (G : Matrix κ ι F) (S : Finset ι) :
    IsSpanningColSet G S ↔ Submodule.span F (G.col '' (S : Set ι)) = ⊤ :=
  Iff.rfl

/-- Pointwise simplification of `IsSpanningColSet`. -/
@[simp, grind =]
theorem isSpanningColSet_iff (G : Matrix κ ι F) (S : Finset ι) :
    IsSpanningColSet G S ↔ Submodule.span F (G.col '' (S : Set ι)) = ⊤ :=
  Iff.rfl

/-- A column subset spans $F^\kappa$ iff every standard basis vector lies in its span. -/
theorem isSpanningColSet_iff_forall_single_mem [Finite κ] [DecidableEq κ]
    (G : Matrix κ ι F) (S : Finset ι) :
    IsSpanningColSet G S ↔
      ∀ i : κ, Pi.single i (1 : F) ∈ Submodule.span F (G.col '' (S : Set ι)) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [isSpanningColSet_def, eq_top_iff]
  refine ⟨fun h i ↦ h trivial, fun h v _ ↦ ?_⟩
  rw [← Finset.univ_sum_single v]
  exact Submodule.sum_mem _ fun i _ ↦ by
    have hs : v i • Pi.single i (1 : F) = Pi.single i (v i) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [← hs]; exact Submodule.smul_mem _ (v i) (h i)

/-- A coordinate subset $S \subseteq \iota$ is an **information set** for a linear code
$\mathcal{C} \subseteq F^\iota$ if the punctured code
$\pi_S(\mathcal{C})$ has dimension equal to $\dim(\mathcal{C})$. -/
def IsCodeInformationSet (C : TauCeti.LinearCode F ι) (S : Finset ι) : Prop :=
  Module.finrank F (TauCeti.puncture C (S : Set ι)) = Module.finrank F C

/-- Definitional expansion of `IsCodeInformationSet`. -/
theorem isCodeInformationSet_def (C : TauCeti.LinearCode F ι) (S : Finset ι) :
    IsCodeInformationSet C S ↔
      Module.finrank F (TauCeti.puncture C (S : Set ι)) = Module.finrank F C :=
  Iff.rfl

/-- Pointwise simplification of `IsCodeInformationSet`. -/
@[simp, grind =]
theorem isCodeInformationSet_iff (C : TauCeti.LinearCode F ι) (S : Finset ι) :
    IsCodeInformationSet C S ↔
      Module.finrank F (TauCeti.puncture C (S : Set ι)) = Module.finrank F C :=
  Iff.rfl

/-- A coordinate subset $S$ is an information set for $\mathcal{C}$ if and only if the
complementary support-constrained subcode $\mathcal{C}(S^{\mathsf{c}})$ has dimension $0$. -/
theorem isCodeInformationSet_iff_finrank_supportedSubcode_compl_eq_zero
    [Fintype ι] [DecidableEq ι] (C : TauCeti.LinearCode F ι) (S : Finset ι) :
    IsCodeInformationSet C S ↔ Module.finrank F (supportedSubcode C Sᶜ) = 0 := by
  have hrn := finrank_puncture_add_finrank_supportedSubcode_compl C S
  rw [isCodeInformationSet_def]
  omega

/-- A superset of an information set is again an information set. -/
theorem IsCodeInformationSet.mono [Finite ι] {C : TauCeti.LinearCode F ι} {S T : Finset ι}
    (h : IsCodeInformationSet C S) (hST : S ⊆ T) : IsCodeInformationSet C T := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [isCodeInformationSet_iff_finrank_supportedSubcode_compl_eq_zero] at h ⊢
  have hle : supportedSubcode C Tᶜ ≤ supportedSubcode C Sᶜ := by
    intro x hx
    rw [mem_supportedSubcode_iff] at hx ⊢
    refine ⟨hx.1, hx.2.trans ?_⟩
    rw [Finset.coe_compl, Finset.coe_compl]
    exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hST)
  have hdim := Submodule.finrank_mono hle
  omega

/-- The full coordinate set `Finset.univ` is always an information set for any linear code. -/
theorem isCodeInformationSet_univ [Fintype ι] (C : TauCeti.LinearCode F ι) :
    IsCodeInformationSet C Finset.univ := by
  classical
  rw [isCodeInformationSet_iff_finrank_supportedSubcode_compl_eq_zero, Finset.compl_univ]
  have hbot : supportedSubcode C ∅ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [mem_supportedSubcode_iff] at hx
    simpa using hx.2
  rw [hbot, finrank_bot]

/-- Every information set of a linear code $\mathcal{C}$ has cardinality at least
$\dim(\mathcal{C})$. -/
theorem IsCodeInformationSet.finrank_le_card {C : TauCeti.LinearCode F ι}
    {S : Finset ι} (h : IsCodeInformationSet C S) :
    Module.finrank F C ≤ S.card := by
  rw [← h]
  calc
    Module.finrank F (TauCeti.puncture C (S : Set ι))
      ≤ Module.finrank F (↥(S : Set ι) → F) := Submodule.finrank_le _
    _ = S.card := by
      rw [Module.finrank_fintype_fun_eq_card]
      exact Fintype.card_coe S

/-- When $|S| = \dim(\mathcal{C})$, `IsCodeInformationSet C S` agrees with
`TauCeti.IsInformationSet C (S : Set ι)`. -/
theorem isCodeInformationSet_iff_isInformationSet [Finite ι] {C : TauCeti.LinearCode F ι}
    {S : Finset ι} (hS : S.card = Module.finrank F C) :
    IsCodeInformationSet C S ↔ TauCeti.IsInformationSet C (S : Set ι) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [TauCeti.isInformationSet_iff_puncture_eq_top_and_shorten_compl_eq_bot,
    isCodeInformationSet_def]
  constructor
  · intro hdim
    have htop : TauCeti.puncture C (S : Set ι) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hdim, Module.finrank_fintype_fun_eq_card, ← hS]
      exact (Fintype.card_coe S).symm
    have hrn := TauCeti.finrank_puncture_add_finrank_shorten_compl C (S : Set ι)
    have hzero : Module.finrank F (TauCeti.shorten C (S : Set ι)ᶜ) = 0 := by omega
    exact ⟨htop, Submodule.finrank_eq_zero.mp hzero⟩
  · rintro ⟨htop, -⟩
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, ← hS]
    exact Fintype.card_coe S

private lemma puncture_eq_generatedBy_submatrix [Fintype κ] {C : TauCeti.LinearCode F ι}
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) (S : Finset ι) :
    TauCeti.puncture C (S : Set ι) =
      (G.submatrix id (Subtype.val : ↥(S : Set ι) → ι)).generatedBy := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG
  subst hG
  ext y
  rw [TauCeti.mem_puncture, Matrix.mem_generatedBy_iff]
  simp only [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨x, ⟨a, rfl⟩, hxy⟩
    refine ⟨a, ?_⟩
    ext j
    simpa [Matrix.vecMul, dotProduct] using hxy j
  · rintro ⟨a, rfl⟩
    exact ⟨a ᵥ* G, ⟨a, rfl⟩, fun j ↦ by simp [Matrix.vecMul, dotProduct]⟩

/-- **Equivalence with submatrix rank**: for any generator matrix $G$ of
$\mathcal{C}$, $S$ is an information set for $\mathcal{C}$ if and only if the columns of $G$
indexed by $S$ form a submatrix of rank $\dim(\mathcal{C})$. -/
theorem isCodeInformationSet_iff_rank_submatrix_eq [Fintype κ]
    {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) (S : Finset ι) :
    IsCodeInformationSet C S ↔
      (G.submatrix id (Subtype.val : ↥(S : Set ι) → ι)).rank = Module.finrank F C := by
  rw [isCodeInformationSet_def, puncture_eq_generatedBy_submatrix hG S, Matrix.finrank_generatedBy]

/-- **Equivalence with spanning columns**: for any full-row-rank
generator matrix $G$ of $\mathcal{C}$, $S$ is an information set for $\mathcal{C}$ if and only if
the columns of $G$ indexed by $S$ span $F^\kappa$. -/
theorem isCodeInformationSet_iff_isSpanningColSet [Fintype κ]
    {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (S : Finset ι) :
    IsCodeInformationSet C S ↔ IsSpanningColSet G S := by
  rw [isCodeInformationSet_iff_rank_submatrix_eq hG S, isSpanningColSet_def]
  let M : Matrix κ ↥(S : Set ι) F := G.submatrix id (Subtype.val : ↥(S : Set ι) → ι)
  have hM : M.rank = Module.finrank F (Submodule.span F (G.col '' (S : Set ι))) := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
    have hrange : Set.range Mᵀ.row = G.col '' (S : Set ι) :=
      (Set.image_eq_range G.col (S : Set ι)).symm
    rw [hrange]
  have hκ : Fintype.card κ = Module.finrank F C :=
    TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  change M.rank = Module.finrank F C ↔ _
  rw [hM, ← hκ]
  constructor
  · intro hdim
    apply Submodule.eq_top_of_finrank_eq
    rw [hdim, Module.finrank_fintype_fun_eq_card]
  · intro htop
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- The number $\alpha(G, s)$ of $s$-element column subsets of $G \in F^{\kappa \times \iota}$
whose columns span $F^\kappa$. -/
noncomputable def alphaMatrix [Fintype ι] (G : Matrix κ ι F) (s : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset ι).powersetCard s).filter (IsSpanningColSet G)).card

/-- Definitional expansion of `alphaMatrix`. -/
theorem alphaMatrix_def [Fintype ι] (G : Matrix κ ι F)
    [DecidablePred (IsSpanningColSet G)] (s : ℕ) :
    alphaMatrix G s =
      (((Finset.univ : Finset ι).powersetCard s).filter (IsSpanningColSet G)).card := by
  unfold alphaMatrix; congr!

/-- The number $\alpha(\mathcal{C}, s)$ of information sets of cardinality $s$ of a linear code
$\mathcal{C} \subseteq F^\iota$. -/
noncomputable def alphaCode [Fintype ι] (C : TauCeti.LinearCode F ι) (s : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset ι).powersetCard s).filter (IsCodeInformationSet C)).card

/-- Definitional expansion of `alphaCode`. -/
theorem alphaCode_def [Fintype ι] (C : TauCeti.LinearCode F ι)
    [DecidablePred (IsCodeInformationSet C)] (s : ℕ) :
    alphaCode C s =
      (((Finset.univ : Finset ι).powersetCard s).filter (IsCodeInformationSet C)).card := by
  unfold alphaCode; congr!

/-- For any full-row-rank generator matrix $G$ of $\mathcal{C}$,
$\alpha(G, s) = \alpha(\mathcal{C}, s)$. -/
theorem alphaMatrix_eq_alphaCode [Fintype κ] [Fintype ι] {C : TauCeti.LinearCode F ι}
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (s : ℕ) :
    alphaMatrix G s = alphaCode C s := by
  classical
  rw [alphaMatrix_def, alphaCode_def]
  refine congrArg Finset.card (Finset.filter_congr fun S _ ↦ ?_)
  exact (isCodeInformationSet_iff_isSpanningColSet hG hli S).symm

/-- Two full-row-rank matrices with the same row space have the same spanning-subset counts
$\alpha(G, s) = \alpha(G', s)$. -/
theorem alphaMatrix_eq_of_generatedBy_eq {κ' : Type*} [Fintype κ] [Fintype κ'] [Fintype ι]
    {G : Matrix κ ι F} {G' : Matrix κ' ι F}
    (hli : LinearIndependent F G.row) (hli' : LinearIndependent F G'.row)
    (hgen : G.generatedBy = G'.generatedBy) (s : ℕ) :
    alphaMatrix G s = alphaMatrix G' s := by
  rw [alphaMatrix_eq_alphaCode (Matrix.isGeneratorMatrix_generatedBy G) hli,
    alphaMatrix_eq_alphaCode (C := G.generatedBy)
      (by rwa [TauCeti.LinearCode.isGeneratorMatrix_def, eq_comm]) hli']

/-- The number of information sets of size $s$ is at most $\binom{n}{s}$. -/
theorem alphaCode_le_choose [Fintype ι] (C : TauCeti.LinearCode F ι) (s : ℕ) :
    alphaCode C s ≤ (Fintype.card ι).choose s := by
  classical
  rw [alphaCode_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- At $s = n = |\iota|$, $\alpha(\mathcal{C}, n) = 1$. -/
@[simp]
theorem alphaCode_card_univ [Fintype ι] (C : TauCeti.LinearCode F ι) :
    alphaCode C (Fintype.card ι) = 1 := by
  classical
  rw [alphaCode_def]
  have hpow : (Finset.univ : Finset ι).powersetCard (Fintype.card ι) = {Finset.univ} :=
    Finset.powersetCard_self Finset.univ
  rw [hpow, Finset.filter_singleton]
  simp only [isCodeInformationSet_univ C, ↓reduceIte, Finset.card_singleton]

/-- $\alpha(\mathcal{C}, s) = 0$ for $0 \le s < \dim(\mathcal{C})$. -/
theorem alphaCode_eq_zero_of_lt [Fintype ι] {C : TauCeti.LinearCode F ι} {s : ℕ}
    (hs : s < Module.finrank F C) :
    alphaCode C s = 0 := by
  classical
  rw [alphaCode_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hinfo
  have hcard : S.card = s := (Finset.mem_powersetCard.mp hS).2
  have hle := hinfo.finrank_le_card
  omega

/-- Generator-matrix form of $\alpha(G, s) = 0$ for $0 \le s < \mathrm{rank}(G)$ when
$G$ has linearly independent rows. -/
theorem alphaMatrix_eq_zero_of_lt [Fintype κ] [Fintype ι] {G : Matrix κ ι F}
    (hli : LinearIndependent F G.row) {s : ℕ} (hs : s < Fintype.card κ) :
    alphaMatrix G s = 0 := by
  rw [alphaMatrix_eq_alphaCode (Matrix.isGeneratorMatrix_generatedBy G) hli]
  apply alphaCode_eq_zero_of_lt
  rwa [← TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy G) hli]

/-- Monomial equivalence preserves `alphaCode`. -/
theorem alphaCode_eq_of_isMonomialEquivalent {κ : Type*} [Fintype ι] [Fintype κ]
    {C : TauCeti.LinearCode F ι} {D : TauCeti.LinearCode F κ}
    (h : TauCeti.IsMonomialEquivalent C D) (s : ℕ) :
    alphaCode C s = alphaCode D s := by
  classical
  obtain ⟨u, e, rfl⟩ := TauCeti.isMonomialEquivalent_iff.mp h
  rw [alphaCode_def, alphaCode_def]
  let f : Finset ι → Finset κ := fun S ↦ S.map e.toEmbedding
  refine Finset.card_bij (fun S _ ↦ f S) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    refine ⟨by simp [f, hS.1], ?_⟩
    rw [isCodeInformationSet_iff_finrank_supportedSubcode_compl_eq_zero]
    have hS0 :=
      (isCodeInformationSet_iff_finrank_supportedSubcode_compl_eq_zero C S).mp hS.2
    let φ : (ι → F) ≃ₗ[F] (κ → F) := TauCeti.monomialEquiv u e
    have hmap : (supportedSubcode C Sᶜ).map (φ : (ι → F) →ₗ[F] (κ → F)) =
        supportedSubcode (C.map (φ : (ι → F) →ₗ[F] (κ → F))) (f S)ᶜ := by
      ext y
      rw [Submodule.mem_map_equiv, mem_supportedSubcode_iff, mem_supportedSubcode_iff,
        Submodule.mem_map_equiv]
      refine and_congr_right fun _ ↦ ?_
      simp only [Function.support_subset_iff, ne_eq, Finset.mem_coe, Finset.mem_compl, f,
        Finset.mem_map_equiv, φ, TauCeti.monomialEquiv_symm_apply, mul_eq_zero,
        Units.ne_zero, false_or]
      exact ⟨fun hy k hk ↦ hy (e.symm k) (by simpa using hk),
        fun hy i hi ↦ by simpa using hy (e i) hi⟩
    rw [← hmap, LinearEquiv.finrank_map_eq, hS0]
  · intro S₁ _ S₂ _ h12
    exact Finset.map_injective e.toEmbedding h12
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    let S : Finset ι := T.map e.symm.toEmbedding
    have hfS : f S = T := by
      ext k
      simp [f, S]
    refine ⟨S, ?_, hfS⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨by simp [S, hT.1], ?_⟩
    rw [isCodeInformationSet_iff_finrank_supportedSubcode_compl_eq_zero]
    have hT0 := (isCodeInformationSet_iff_finrank_supportedSubcode_compl_eq_zero _ T).mp hT.2
    let φ : (ι → F) ≃ₗ[F] (κ → F) := TauCeti.monomialEquiv u e
    have hmap : (supportedSubcode C Sᶜ).map (φ : (ι → F) →ₗ[F] (κ → F)) =
        supportedSubcode (C.map (φ : (ι → F) →ₗ[F] (κ → F))) Tᶜ := by
      rw [← hfS]
      ext y
      rw [Submodule.mem_map_equiv, mem_supportedSubcode_iff, mem_supportedSubcode_iff,
        Submodule.mem_map_equiv]
      refine and_congr_right fun _ ↦ ?_
      simp only [Function.support_subset_iff, ne_eq, Finset.mem_coe, Finset.mem_compl, f,
        Finset.mem_map_equiv, φ, TauCeti.monomialEquiv_symm_apply, mul_eq_zero,
        Units.ne_zero, false_or]
      exact ⟨fun hy k hk ↦ hy (e.symm k) (by simpa using hk),
        fun hy i hi ↦ by simpa using hy (e i) hi⟩
    rw [← LinearEquiv.finrank_map_eq φ (supportedSubcode C Sᶜ), hmap, hT0]

end InformationSets

/-! ### Duality for $\beta_\ell(\mathcal{C}, s)$ and $\alpha(\mathcal{C}, s)$ (Lemma 1) -/

section BetaDuality

variable {F ι : Type*} [Field F] [Fintype ι]

/-- $\beta_\ell(\mathcal{C}, s)$ counts the number of coordinate
subsets $S \subseteq \iota$ of cardinality $s$ such that
$\dim(\mathcal{C}(S^{\mathsf{c}})) = \ell$. -/
noncomputable def betaCode (C : TauCeti.LinearCode F ι) (l s : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset ι).powersetCard s).filter
    (fun S ↦ Module.finrank F (supportedSubcode C Sᶜ) = l)).card

/-- Definitional expansion of `betaCode`. -/
theorem betaCode_def [DecidableEq ι] (C : TauCeti.LinearCode F ι) (l s : ℕ) :
    betaCode C l s =
      (((Finset.univ : Finset ι).powersetCard s).filter
        (fun S ↦ Module.finrank F (supportedSubcode C Sᶜ) = l)).card := by
  unfold betaCode
  congr!

/-- The count $\alpha(\mathcal{C}, s)$ of information sets of cardinality $s$ equals
$\beta_0(\mathcal{C}, s)$. -/
theorem alphaCode_eq_betaCode_zero (C : TauCeti.LinearCode F ι) (s : ℕ) :
    alphaCode C s = betaCode C 0 s := by
  classical
  rw [alphaCode_def, betaCode_def]
  refine congrArg Finset.card (Finset.filter_congr fun S _ ↦ ?_)
  exact isCodeInformationSet_iff_finrank_supportedSubcode_compl_eq_zero C S

/-- For any $[n, k]_q$ linear code
$\mathcal{C}$ with $k \le \ell + s$ and $s \le n$,
$\beta_\ell(\mathcal{C}, s) = \beta_{\ell + s - k}(\mathcal{C}^\perp, n - s)$. -/
theorem betaCode_eq_betaCode_euclideanDual (C : TauCeti.LinearCode F ι) {l s : ℕ}
    (hks : Module.finrank F C ≤ l + s) (hsn : s ≤ Fintype.card ι) :
    betaCode C l s =
      betaCode (Submodule.euclideanDual C) (l + s - Module.finrank F C) (Fintype.card ι - s) := by
  classical
  rw [betaCode_def, betaCode_def]
  refine Finset.card_bij (fun S _ ↦ Sᶜ) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    refine ⟨by rw [Finset.card_compl, hS.1], ?_⟩
    rw [compl_compl]
    have hdual := finrank_supportedSubcode_add_card C Sᶜ
    rw [Finset.card_compl, compl_compl, hS.1, hS.2] at hdual
    omega
  · intro S₁ _ S₂ _ h12
    exact compl_injective h12
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    refine ⟨Tᶜ, ?_, compl_compl T⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    have hTcard : Tᶜ.card = s := by
      rw [Finset.card_compl, hT.1]
      omega
    refine ⟨hTcard, ?_⟩
    rw [compl_compl]
    have hdual := finrank_supportedSubcode_add_card C T
    rw [hT.1, hT.2] at hdual
    omega

/-- For any $[n, k]_q$ linear code
$\mathcal{C}$ and $k \le s \le n$,
$\alpha(\mathcal{C}, s) = \beta_{s - k}(\mathcal{C}^\perp, n - s)$. -/
theorem alphaCode_eq_betaCode_euclideanDual (C : TauCeti.LinearCode F ι) {s : ℕ}
    (hks : Module.finrank F C ≤ s) (hsn : s ≤ Fintype.card ι) :
    alphaCode C s =
      betaCode (Submodule.euclideanDual C) (s - Module.finrank F C) (Fintype.card ι - s) := by
  rw [alphaCode_eq_betaCode_zero,
    betaCode_eq_betaCode_euclideanDual C (by omega) hsn, zero_add]

end BetaDuality

/-! ### The Coverage Depth Problem, Row-Space Invariance, and Proposition 2 -/

section CoverageDepth

variable {F κ ι : Type*} [Field F] [Fintype ι]

/-- The number of length-$t$ column draw sequences $\omega : \mathrm{Fin}\,t \to \iota$ from
$G \in F^{\kappa \times \iota}$ whose drawn columns fail to span $F^\kappa$. -/
noncomputable def nonSpanningDrawCount (G : Matrix κ ι F) (t : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin t → ι)).filter
    (fun ω ↦ ¬ IsSpanningColSet G (Finset.univ.image ω)))).card

/-- Definitional expansion of `nonSpanningDrawCount`. -/
theorem nonSpanningDrawCount_def [DecidableEq ι] (G : Matrix κ ι F) (t : ℕ)
    [DecidablePred (fun ω : Fin t → ι ↦ ¬ IsSpanningColSet G (Finset.univ.image ω))] :
    nonSpanningDrawCount G t =
      (((Finset.univ : Finset (Fin t → ι)).filter
        (fun ω ↦ ¬ IsSpanningColSet G (Finset.univ.image ω)))).card := by
  unfold nonSpanningDrawCount
  congr!

/-- The expected number of uniformly random independent
column draws with replacement from $G \in F^{\kappa \times \iota}$ needed until the drawn columns
span $F^\kappa$, given by the tail-sum expectation
$\mathbb{E}[G] = \sum_{t=0}^\infty \mathbb{P}(\tau > t)$. -/
noncomputable def expectedReadsMatrix (G : Matrix κ ι F) : ℝ :=
  ∑' t : ℕ, (nonSpanningDrawCount G t : ℝ) / (Fintype.card ι : ℝ) ^ t

/-- Definitional expansion of `expectedReadsMatrix`. -/
theorem expectedReadsMatrix_def (G : Matrix κ ι F) :
    expectedReadsMatrix G =
      ∑' t : ℕ, (nonSpanningDrawCount G t : ℝ) / (Fintype.card ι : ℝ) ^ t := by
  unfold expectedReadsMatrix; rfl

/-- The number of length-$t$ coordinate draw sequences $\omega : \mathrm{Fin}\,t \to \iota$ whose
set of drawn coordinates is not an information set for $\mathcal{C}$. -/
noncomputable def nonInfoDrawCount (C : TauCeti.LinearCode F ι) (t : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin t → ι)).filter
    (fun ω ↦ ¬ IsCodeInformationSet C (Finset.univ.image ω)))).card

/-- Definitional expansion of `nonInfoDrawCount`. -/
theorem nonInfoDrawCount_def [DecidableEq ι] (C : TauCeti.LinearCode F ι) (t : ℕ)
    [DecidablePred (fun ω : Fin t → ι ↦ ¬ IsCodeInformationSet C (Finset.univ.image ω))] :
    nonInfoDrawCount C t =
      (((Finset.univ : Finset (Fin t → ι)).filter
        (fun ω ↦ ¬ IsCodeInformationSet C (Finset.univ.image ω)))).card := by
  unfold nonInfoDrawCount; congr!

/-- The expected number of uniformly random coordinate draws with replacement needed to recover an
information set of a linear code $\mathcal{C} \subseteq F^\iota$, denoted
$\mathbb{E}[\mathcal{C}]$. -/
noncomputable def expectedReadsCode (C : TauCeti.LinearCode F ι) : ℝ :=
  ∑' t : ℕ, (nonInfoDrawCount C t : ℝ) / (Fintype.card ι : ℝ) ^ t

/-- Definitional expansion of `expectedReadsCode`. -/
theorem expectedReadsCode_def (C : TauCeti.LinearCode F ι) :
    expectedReadsCode C =
      ∑' t : ℕ, (nonInfoDrawCount C t : ℝ) / (Fintype.card ι : ℝ) ^ t := by
  unfold expectedReadsCode; rfl

/-- For any full-row-rank generator matrix $G$ of $\mathcal{C}$, `nonSpanningDrawCount G t` equals
`nonInfoDrawCount C t`. -/
theorem nonSpanningDrawCount_eq_nonInfoDrawCount [Fintype κ] {C : TauCeti.LinearCode F ι}
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (t : ℕ) :
    nonSpanningDrawCount G t = nonInfoDrawCount C t := by
  classical
  rw [nonSpanningDrawCount_def, nonInfoDrawCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun ω _ ↦ ?_)
  exact not_congr (isCodeInformationSet_iff_isSpanningColSet hG hli (Finset.univ.image ω)).symm

/-- For any full-row-rank generator matrix
$G$ of a linear code $\mathcal{C}$, $\mathbb{E}[G] = \mathbb{E}[\mathcal{C}]$. -/
theorem expectedReadsMatrix_eq_expectedReadsCode [Fintype κ] {C : TauCeti.LinearCode F ι}
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    expectedReadsMatrix G = expectedReadsCode C := by
  simp only [expectedReadsMatrix_def, expectedReadsCode_def,
    nonSpanningDrawCount_eq_nonInfoDrawCount hG hli]

/-- If two full-row-rank
matrices $G$ and $G'$ generate the same row space, then $\mathbb{E}[G] = \mathbb{E}[G']$. -/
theorem expectedReadsMatrix_eq_of_generatedBy_eq {κ' : Type*} [Fintype κ] [Fintype κ']
    {G : Matrix κ ι F} {G' : Matrix κ' ι F}
    (hli : LinearIndependent F G.row) (hli' : LinearIndependent F G'.row)
    (hgen : G.generatedBy = G'.generatedBy) :
    expectedReadsMatrix G = expectedReadsMatrix G' := by
  rw [expectedReadsMatrix_eq_expectedReadsCode (Matrix.isGeneratorMatrix_generatedBy G) hli,
    expectedReadsMatrix_eq_expectedReadsCode (C := G.generatedBy)
      (by rwa [TauCeti.LinearCode.isGeneratorMatrix_def, eq_comm]) hli']

/-! #### Coupon-collector subset reachability and proof of Proposition 2 -/

private noncomputable def reachDrawCount (S : Finset ι) (t : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin t → ι)).filter (fun ω ↦ Finset.univ.image ω = S))).card

private lemma reachDrawCount_def [DecidableEq ι] (S : Finset ι) (t : ℕ) :
    reachDrawCount S t =
      (((Finset.univ : Finset (Fin t → ι)).filter (fun ω ↦ Finset.univ.image ω = S))).card := by
  unfold reachDrawCount
  congr!

private lemma reachDrawCount_empty_zero : reachDrawCount (∅ : Finset ι) 0 = 1 := by
  classical
  rw [reachDrawCount_def]
  have hflt : ((Finset.univ : Finset (Fin 0 → ι)).filter
      (fun ω ↦ Finset.univ.image ω = ∅)) = Finset.univ := by
    ext ω
    simp
  rw [hflt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

private lemma reachDrawCount_empty_succ (t : ℕ) :
    reachDrawCount (∅ : Finset ι) (t + 1) = 0 := by
  classical
  rw [reachDrawCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _ h
  have hmem : ω 0 ∈ (∅ : Finset ι) := by
    rw [← h]
    exact Finset.mem_image_of_mem ω (Finset.mem_univ 0)
  exact Finset.notMem_empty (ω 0) hmem

private lemma reachDrawCount_zero_of_nonempty {S : Finset ι} (hS : S.Nonempty) :
    reachDrawCount S 0 = 0 := by
  classical
  rw [reachDrawCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _ h
  obtain ⟨x, hx⟩ := hS
  rw [← h] at hx
  obtain ⟨i, -, _⟩ := Finset.mem_image.mp hx
  exact Fin.elim0 i

omit [Fintype ι] in
private lemma image_univ_fin_succ [DecidableEq ι] {t : ℕ} (ω : Fin (t + 1) → ι) :
    (Finset.univ : Finset (Fin (t + 1))).image ω =
      insert (ω (Fin.last t)) ((Finset.univ : Finset (Fin t)).image (ω ∘ Fin.castSucc)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last t, rfl⟩
    · exact ⟨j.castSucc, rfl⟩

omit [Fintype ι] in
private lemma insert_eq_iff_eq_or_eq_erase [DecidableEq ι] {S T : Finset ι} {a : ι} :
    insert a T = S ↔ a ∈ S ∧ (T = S ∨ T = S.erase a) := by
  constructor
  · intro h
    have ha : a ∈ S := by
      rw [← h]
      exact Finset.mem_insert_self a T
    by_cases haT : a ∈ T
    · exact ⟨ha, Or.inl ((Finset.insert_eq_of_mem haT).symm.trans h)⟩
    · refine ⟨ha, Or.inr ?_⟩
      rw [← h, Finset.erase_insert haT]
  · rintro ⟨ha, rfl | rfl⟩
    · exact Finset.insert_eq_of_mem ha
    · exact Finset.insert_erase ha

private lemma reachDrawCount_succ [DecidableEq ι] (S : Finset ι) (t : ℕ) :
    reachDrawCount S (t + 1) =
      S.card * reachDrawCount S t + ∑ a ∈ S, reachDrawCount (S.erase a) t := by
  rw [reachDrawCount_def]
  let e : (Fin (t + 1) → ι) ≃ ι × (Fin t → ι) :=
    { toFun := fun ω ↦ (ω (Fin.last t), ω ∘ Fin.castSucc)
      invFun := fun p ↦ Fin.snoc p.2 p.1
      left_inv := fun ω ↦ by
        ext i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun p ↦ Prod.ext (by simp) (funext fun i ↦ by simp) }
  have he_img : ∀ ω : Fin (t + 1) → ι,
      (Finset.univ : Finset (Fin (t + 1))).image ω =
        insert (e ω).1 ((Finset.univ : Finset (Fin t)).image (e ω).2) :=
    image_univ_fin_succ
  have hcard_prod :
      (((Finset.univ : Finset (Fin (t + 1) → ι)).filter
        (fun ω ↦ Finset.univ.image ω = S))).card =
      (((Finset.univ : Finset (ι × (Fin t → ι))).filter
        (fun p ↦ insert p.1 (Finset.univ.image p.2) = S))).card := by
    refine Finset.card_bij (fun ω _ ↦ e ω) ?_ ?_ ?_
    · intro ω hω
      rw [Finset.mem_filter] at hω ⊢
      exact ⟨Finset.mem_univ _, (he_img ω).symm.trans hω.2⟩
    · intro ω₁ _ ω₂ _ h12
      exact e.injective h12
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [he_img (e.symm p), e.apply_symm_apply]
      exact hp.2
  rw [hcard_prod, ← Finset.univ_product_univ, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_product]
  have hinner : ∀ a : ι,
      (∑ ω₀ : Fin t → ι, if insert a (Finset.univ.image ω₀) = S then 1 else 0) =
        if a ∈ S then reachDrawCount S t + reachDrawCount (S.erase a) t else 0 := by
    intro a
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte]
      have hsplit : ∀ ω₀ : Fin t → ι,
          (if insert a (Finset.univ.image ω₀) = S then 1 else 0) =
            (if Finset.univ.image ω₀ = S then 1 else 0) +
              (if Finset.univ.image ω₀ = S.erase a then 1 else 0) := by
        intro ω₀
        have hne : S ≠ S.erase a := fun h ↦ (Finset.notMem_erase a S) (h ▸ ha)
        have hiff : insert a (Finset.univ.image ω₀) = S ↔
            Finset.univ.image ω₀ = S ∨ Finset.univ.image ω₀ = S.erase a := by
          rw [insert_eq_iff_eq_or_eq_erase]
          exact and_iff_right ha
        by_cases h1 : Finset.univ.image ω₀ = S
        · rw [h1]
          simp [ha, hne]
        · by_cases h2 : Finset.univ.image ω₀ = S.erase a
          · rw [h2, Finset.insert_erase ha]
            simp [hne.symm]
          · simp [hiff, h1, h2]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        ← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones,
        ← reachDrawCount_def, ← reachDrawCount_def]
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun ω₀ _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (ha (insert_eq_iff_eq_or_eq_erase.mp h).1)
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]

private lemma reachDrawCount_le_pow (S : Finset ι) (t : ℕ) :
    reachDrawCount S t ≤ S.card ^ t := by
  classical
  rw [reachDrawCount_def]
  let H : Finset (Fin t → ι) :=
    (Finset.univ : Finset (Fin t → ι)).filter (fun ω ↦ ∀ i : Fin t, ω i ∈ S)
  have hsub : ((Finset.univ : Finset (Fin t → ι)).filter
      (fun ω ↦ Finset.univ.image ω = S)) ⊆ H := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    rw [← hω.2]
    exact Finset.mem_image_of_mem ω (Finset.mem_univ i)
  have hHcard : H.card = S.card ^ t := by
    have hbij : H.card = Fintype.card (Fin t → S) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun ω i ↦ ⟨ω.1 i, (Finset.mem_filter.mp ω.2).2 i⟩,
        fun f ↦ ⟨fun i ↦ (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (f i).2⟩⟩,
        fun ω ↦ Subtype.ext (funext fun _ ↦ rfl),
        fun f ↦ funext fun _ ↦ Subtype.ext rfl⟩
    rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  exact (Finset.card_le_card hsub).trans hHcard.le

private lemma summable_reachDrawCount_div_pow {S : Finset ι}
    (hS : S.card < Fintype.card ι) :
    Summable (fun t : ℕ ↦ (reachDrawCount S t : ℝ) / (Fintype.card ι : ℝ) ^ t) := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hS)
  have hr_nonneg : 0 ≤ (S.card : ℝ) / (Fintype.card ι : ℝ) := by positivity
  have hr_lt : (S.card : ℝ) / (Fintype.card ι : ℝ) < 1 := by
    rw [div_lt_one hn_pos]
    exact Nat.cast_lt.mpr hS
  refine Summable.of_nonneg_of_le (fun t ↦ by positivity) (fun t ↦ ?_)
    (summable_geometric_of_lt_one hr_nonneg hr_lt)
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast reachDrawCount_le_pow S t

private lemma tsum_reachDrawCount_div_pow :
    ∀ {s : ℕ} {S : Finset ι}, S.card = s → s < Fintype.card ι →
      (∑' t : ℕ, (reachDrawCount S t : ℝ) / (Fintype.card ι : ℝ) ^ t) =
        1 / ((Fintype.card ι - 1).choose s : ℝ)
  | 0, S, hScard, hlt => by
      obtain rfl : S = ∅ := Finset.card_eq_zero.mp hScard
      rw [(summable_reachDrawCount_div_pow (by simpa [hScard] using hlt)).tsum_eq_zero_add]
      have htail : (∑' t : ℕ, (reachDrawCount (∅ : Finset ι) (t + 1) : ℝ) /
          (Fintype.card ι : ℝ) ^ (t + 1)) = 0 := by
        simp [reachDrawCount_empty_succ]
      rw [htail, add_zero, reachDrawCount_empty_zero]
      simp
  | s + 1, S, hScard, hlt => by
      classical
      have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
        Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hlt)
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hsum_S : Summable (fun t : ℕ ↦ (reachDrawCount S t : ℝ) / (Fintype.card ι : ℝ) ^ t) :=
        summable_reachDrawCount_div_pow (hScard ▸ hlt)
      have hsum_a : ∀ a ∈ S,
          Summable (fun t : ℕ ↦ (reachDrawCount (S.erase a) t : ℝ) / (Fintype.card ι : ℝ) ^ t) :=
        fun a ha ↦ summable_reachDrawCount_div_pow (by
          rw [Finset.card_erase_of_mem ha, hScard]
          omega)
      have htsum_a : ∀ a ∈ S,
          (∑' t : ℕ, (reachDrawCount (S.erase a) t : ℝ) / (Fintype.card ι : ℝ) ^ t) =
            1 / ((Fintype.card ι - 1).choose s : ℝ) :=
        fun a ha ↦ tsum_reachDrawCount_div_pow
          (by rw [Finset.card_erase_of_mem ha, hScard]; rfl) (by omega)
      have h0 : (reachDrawCount S 0 : ℝ) / (Fintype.card ι : ℝ) ^ 0 = 0 := by
        simp [reachDrawCount_zero_of_nonempty hS_ne]
      have hstep : ∀ t : ℕ,
          (reachDrawCount S (t + 1) : ℝ) / (Fintype.card ι : ℝ) ^ (t + 1) =
            ((s + 1 : ℝ) / (Fintype.card ι : ℝ)) *
              ((reachDrawCount S t : ℝ) / (Fintype.card ι : ℝ) ^ t) +
            (1 / (Fintype.card ι : ℝ)) *
              ∑ a ∈ S, (reachDrawCount (S.erase a) t : ℝ) / (Fintype.card ι : ℝ) ^ t := by
        intro t
        rw [reachDrawCount_succ, hScard, pow_succ']
        push_cast
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        ring
      have htsum_eq := hsum_S.tsum_eq_zero_add
      rw [h0, zero_add] at htsum_eq
      simp_rw [hstep] at htsum_eq
      have hsum_finset : Summable (fun t : ℕ ↦
          ∑ a ∈ S, (reachDrawCount (S.erase a) t : ℝ) / (Fintype.card ι : ℝ) ^ t) :=
        summable_sum fun a ha ↦ hsum_a a ha
      rw [Summable.tsum_add (hsum_S.mul_left _) (hsum_finset.mul_left _),
        tsum_mul_left, tsum_mul_left, Summable.tsum_finsetSum (fun a ha ↦ hsum_a a ha)] at htsum_eq
      have hsum_const :
          (∑ a ∈ S, ∑' t : ℕ, (reachDrawCount (S.erase a) t : ℝ) / (Fintype.card ι : ℝ) ^ t) =
            (s + 1 : ℝ) * (1 / ((Fintype.card ι - 1).choose s : ℝ)) := by
        rw [Finset.sum_congr rfl htsum_a, Finset.sum_const, hScard, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
      rw [hsum_const] at htsum_eq
      set X := ∑' t : ℕ, (reachDrawCount S t : ℝ) / (Fintype.card ι : ℝ) ^ t
      have hlin : ((Fintype.card ι : ℝ) - (s + 1 : ℝ)) * X =
          (s + 1 : ℝ) / ((Fintype.card ι - 1).choose s : ℝ) := by
        have hmul := congrArg ((Fintype.card ι : ℝ) * ·) htsum_eq
        have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
        calc ((Fintype.card ι : ℝ) - (s + 1 : ℝ)) * X
            = (Fintype.card ι : ℝ) * X - (Fintype.card ι : ℝ) *
                (((s + 1 : ℝ) / (Fintype.card ι : ℝ)) * X) := by
              rw [← mul_assoc, mul_div_cancel₀ _ hn_ne]
              ring
          _ = (Fintype.card ι : ℝ) *
                ((1 / (Fintype.card ι : ℝ)) *
                  ((s + 1 : ℝ) * (1 / ((Fintype.card ι - 1).choose s : ℝ)))) := by
              linarith [hmul]
          _ = (s + 1 : ℝ) / ((Fintype.card ι - 1).choose s : ℝ) := by
              rw [← mul_assoc, mul_one_div_cancel hn_ne, one_mul, mul_one_div]
      have hchoose_nat :
          (Fintype.card ι - 1).choose (s + 1) * (s + 1) =
            (Fintype.card ι - 1).choose s * (Fintype.card ι - (s + 1)) := by
        have h1 := Nat.choose_succ_right_eq (Fintype.card ι - 1) s
        have h2 : Fintype.card ι - 1 - s = Fintype.card ι - (s + 1) := by omega
        rw [h2] at h1
        exact h1
      have hchoose_cast :
          ((Fintype.card ι - 1).choose (s + 1) : ℝ) * (s + 1 : ℝ) =
            ((Fintype.card ι - 1).choose s : ℝ) * ((Fintype.card ι : ℝ) - (s + 1 : ℝ)) := by
        have hsub : ((Fintype.card ι - (s + 1) : ℕ) : ℝ) =
            (Fintype.card ι : ℝ) - (s + 1 : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        rw [← hsub]
        exact_mod_cast hchoose_nat
      have hdiff_ne : (Fintype.card ι : ℝ) - (s + 1 : ℝ) ≠ 0 := by
        have : (s + 1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hlt
        linarith
      have hcs_pos : (0 : ℝ) < ((Fintype.card ι - 1).choose s : ℝ) := by
        exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hcs1_pos : (0 : ℝ) < ((Fintype.card ι - 1).choose (s + 1) : ℝ) := by
        exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      rw [eq_div_iff hcs1_pos.ne']
      apply mul_left_cancel₀ hdiff_ne
      calc ((Fintype.card ι : ℝ) - (s + 1 : ℝ)) *
          (X * ((Fintype.card ι - 1).choose (s + 1) : ℝ))
          = (((Fintype.card ι : ℝ) - (s + 1 : ℝ)) * X) *
              ((Fintype.card ι - 1).choose (s + 1) : ℝ) := by ring
        _ = ((s + 1 : ℝ) / ((Fintype.card ι - 1).choose s : ℝ)) *
              ((Fintype.card ι - 1).choose (s + 1) : ℝ) := by rw [hlin]
        _ = (((Fintype.card ι - 1).choose (s + 1) : ℝ) * (s + 1 : ℝ)) /
              ((Fintype.card ι - 1).choose s : ℝ) := by ring
        _ = (((Fintype.card ι - 1).choose s : ℝ) * ((Fintype.card ι : ℝ) - (s + 1 : ℝ))) /
              ((Fintype.card ι - 1).choose s : ℝ) := by rw [hchoose_cast]
        _ = ((Fintype.card ι : ℝ) - (s + 1 : ℝ)) * 1 := by
              rw [mul_div_cancel_left₀ _ hcs_pos.ne', mul_one]

private lemma nonInfoDrawCount_eq_sum_nonInfoSets
    (C : TauCeti.LinearCode F ι) [DecidablePred (IsCodeInformationSet C)] (t : ℕ) :
    nonInfoDrawCount C t =
      ∑ S ∈ (Finset.univ : Finset ι).powerset.filter (fun S ↦ ¬ IsCodeInformationSet C S),
        reachDrawCount S t := by
  classical
  rw [nonInfoDrawCount_def]
  simp_rw [reachDrawCount_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powerset]
    exact ⟨fun h ↦ ⟨Finset.univ.image ω, ⟨Finset.subset_univ _, h⟩, rfl⟩,
      fun ⟨S, ⟨_, hS⟩, hω⟩ ↦ hω ▸ hS⟩
  · intro S₁ _ S₂ _ hne
    refine Finset.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
    rw [Finset.mem_filter] at h₁ h₂
    exact h₁.2.symm.trans h₂.2

private lemma choose_div_pred_choose {n s : ℕ} (hs : s < n) :
    (n.choose s : ℝ) / ((n - 1).choose s : ℝ) = (n : ℝ) / ((n : ℝ) - (s : ℝ)) := by
  have h1 : (n - 1).choose s * n = n.choose s * (n - s) := by
    have h := Nat.choose_mul_succ_eq (n - 1) s
    have hn : n - 1 + 1 = n := by omega
    rw [hn] at h
    linarith
  have h1_cast : ((n - 1).choose s : ℝ) * (n : ℝ) = (n.choose s : ℝ) * ((n : ℝ) - (s : ℝ)) := by
    have hsub : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hs.le
    rw [← hsub]
    exact_mod_cast h1
  have hcs_ne : ((n - 1).choose s : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hns_ne : (n : ℝ) - (s : ℝ) ≠ 0 := by
    have : (s : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hs
    linarith
  rw [div_eq_div_iff hcs_ne hns_ne]
  linarith [h1_cast]

/-- Identity $\sum_{s=0}^{k-1} \frac{n}{n - s} = n(H_n - H_{n-k})$ for $k \le n$. -/
theorem sum_div_sub_eq_mul_harmonic_sub {n k : ℕ} (hkn : k ≤ n) :
    (∑ i ∈ Finset.range k, (n : ℝ) / ((n : ℝ) - (i : ℝ))) =
      (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk_lt : k < n := by omega
      rw [Finset.sum_range_succ, ih hk_lt.le]
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hcast : (((n - (k + 1)) + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
        rw [← hsub, Nat.cast_sub hk_lt.le]
      rw [hcast]
      ring

/-- For any $k$-dimensional linear
code $\mathcal{C} \subseteq F^\iota$ on $n = |\iota| \ge 1$ coordinates,
$$\mathbb{E}[\mathcal{C}] =
  n H_n - \sum_{s=k}^{n-1} \frac{\alpha(\mathcal{C}, s)}{\binom{n-1}{s}}.$$ -/
theorem expectedReadsCode_eq_sub_sum_alphaCode [Nonempty ι] (C : TauCeti.LinearCode F ι) :
    expectedReadsCode C =
      (Fintype.card ι : ℝ) * (harmonic (Fintype.card ι) : ℝ) -
        ∑ s ∈ Finset.Ico (Module.finrank F C) (Fintype.card ι),
          (alphaCode C s : ℝ) / ((Fintype.card ι - 1).choose s : ℝ) := by
  classical
  let n := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  let nonInfoSets : Finset (Finset ι) :=
    (Finset.univ : Finset ι).powerset.filter (fun S ↦ ¬ IsCodeInformationSet C S)
  have hlt_n : ∀ S ∈ nonInfoSets, S.card < n := by
    intro S hS
    rw [Finset.mem_filter] at hS
    by_contra hge
    have heq : S.card = n := le_antisymm S.card_le_univ (by omega)
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S heq
    exact hS.2 (hSuniv ▸ isCodeInformationSet_univ C)
  rw [expectedReadsCode_def]
  have hterm : ∀ t : ℕ,
      (nonInfoDrawCount C t : ℝ) / (Fintype.card ι : ℝ) ^ t =
        ∑ S ∈ nonInfoSets, (reachDrawCount S t : ℝ) / (n : ℝ) ^ t := by
    intro t
    rw [nonInfoDrawCount_eq_sum_nonInfoSets, Nat.cast_sum]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rfl
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun S hS ↦ summable_reachDrawCount_div_pow (hlt_n S hS))]
  have hS_tsum : ∀ S ∈ nonInfoSets,
      (∑' t : ℕ, (reachDrawCount S t : ℝ) / (n : ℝ) ^ t) =
        1 / ((n - 1).choose S.card : ℝ) :=
    fun S hS ↦ tsum_reachDrawCount_div_pow rfl (hlt_n S hS)
  rw [Finset.sum_congr rfl hS_tsum]
  have hpart : nonInfoSets =
      (Finset.range n).biUnion (fun s ↦
        ((Finset.univ : Finset ι).powersetCard s).filter (fun S ↦ ¬ IsCodeInformationSet C S)) := by
    ext S
    simp only [nonInfoSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨S.card, hlt_n S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.subset_univ S), h⟩), ⟨rfl, h⟩⟩, fun ⟨_, _, ⟨_, h⟩⟩ ↦ h⟩
  rw [hpart, Finset.sum_biUnion]
  · have hlayer : ∀ s ∈ Finset.range n,
        (∑ S ∈ ((Finset.univ : Finset ι).powersetCard s).filter
            (fun S ↦ ¬ IsCodeInformationSet C S),
          1 / ((n - 1).choose S.card : ℝ)) =
        (n : ℝ) / ((n : ℝ) - (s : ℝ)) - (alphaCode C s : ℝ) / ((n - 1).choose s : ℝ) := by
      intro s hs
      have hs_lt : s < n := Finset.mem_range.mp hs
      have hcongr :
          (∑ S ∈ ((Finset.univ : Finset ι).powersetCard s).filter
              (fun S ↦ ¬ IsCodeInformationSet C S),
            1 / ((n - 1).choose S.card : ℝ)) =
          ∑ _S ∈ ((Finset.univ : Finset ι).powersetCard s).filter
              (fun S ↦ ¬ IsCodeInformationSet C S),
            1 / ((n - 1).choose s : ℝ) :=
        Finset.sum_congr rfl fun S hS ↦ by
          rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard_compl :
          (((Finset.univ : Finset ι).powersetCard s).filter
            (fun S ↦ ¬ IsCodeInformationSet C S)).card + alphaCode C s = n.choose s := by
        rw [alphaCode_def, add_comm]
        exact (Finset.card_filter_add_card_filter_not (IsCodeInformationSet C)).trans
          (Finset.card_powersetCard s Finset.univ)
      have hcast_diff :
          ((((Finset.univ : Finset ι).powersetCard s).filter
            (fun S ↦ ¬ IsCodeInformationSet C S)).card : ℝ) =
          (n.choose s : ℝ) - (alphaCode C s : ℝ) := by
        exact eq_sub_of_add_eq (by exact_mod_cast hcard_compl)
      rw [hcast_diff, sub_mul, mul_one_div, mul_one_div, choose_div_pred_choose hs_lt]
    rw [Finset.sum_congr rfl hlayer, Finset.sum_sub_distrib]
    have hfirst : (∑ s ∈ Finset.range n, (n : ℝ) / ((n : ℝ) - (s : ℝ))) =
        (n : ℝ) * (harmonic n : ℝ) := by
      have h := sum_div_sub_eq_mul_harmonic_sub (le_rfl : n ≤ n)
      simpa using h
    rw [hfirst]
    congr 1
    have hk_le : Module.finrank F C ≤ n := by
      simpa [n, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
    rw [← Finset.sum_range_add_sum_Ico _ hk_le]
    have hzero_low : (∑ s ∈ Finset.range (Module.finrank F C),
        (alphaCode C s : ℝ) / ((n - 1).choose s : ℝ)) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rw [alphaCode_eq_zero_of_lt (Finset.mem_range.mp hs), Nat.cast_zero, zero_div]
    rw [hzero_low, zero_add]
  · intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.mpr fun S h₁ h₂ ↦ hne ?_
    have hc₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₁).1).2
    have hc₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₂).1).2
    exact hc₁.symm.trans hc₂

/-- Generator-matrix version of `expectedReadsCode_eq_sub_sum_alphaCode`: for any full-row-rank
generator matrix $G$ of $\mathcal{C}$ on $n = |\iota| \ge 1$ columns,
$$\mathbb{E}[G] = n H_n - \sum_{s=k}^{n-1} \frac{\alpha(G, s)}{\binom{n-1}{s}}.$$ -/
theorem expectedReadsMatrix_eq_sub_sum_alphaMatrix [Fintype κ] [Nonempty ι]
    {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    expectedReadsMatrix G =
      (Fintype.card ι : ℝ) * (harmonic (Fintype.card ι) : ℝ) -
        ∑ s ∈ Finset.Ico (Fintype.card κ) (Fintype.card ι),
          (alphaMatrix G s : ℝ) / ((Fintype.card ι - 1).choose s : ℝ) := by
  rw [expectedReadsMatrix_eq_expectedReadsCode hG hli, expectedReadsCode_eq_sub_sum_alphaCode,
    TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli]
  simp_rw [alphaMatrix_eq_alphaCode hG hli]

/-- Monomial equivalence preserves $\mathbb{E}[\mathcal{C}]$. -/
theorem expectedReadsCode_eq_of_isMonomialEquivalent {κ : Type*} [Fintype κ] [Nonempty ι]
    {C : TauCeti.LinearCode F ι} {D : TauCeti.LinearCode F κ}
    (h : TauCeti.IsMonomialEquivalent C D) :
    expectedReadsCode C = expectedReadsCode D := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    obtain ⟨_, e, _⟩ := TauCeti.isMonomialEquivalent_iff.mp h
    exact Fintype.card_congr e
  have _ : Nonempty κ := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  rw [expectedReadsCode_eq_sub_sum_alphaCode, expectedReadsCode_eq_sub_sum_alphaCode,
    h.finrank_eq, hcard]
  simp_rw [alphaCode_eq_of_isMonomialEquivalent h]

end CoverageDepth

/-! ### Problem B: The Optimal Coverage Depth $\mathbb{E}_{\mathrm{opt}}[n, k]_q$ -/

section OptimalCoverageDepth

variable (F : Type*) [Field F]

/-- The minimum expected number of reads
$\mathbb{E}_{\mathrm{opt}}[n, k]_q = \min\{\mathbb{E}[\mathcal{C}] : \mathcal{C} \text{ is an }
[n, k]_q \text{ code}\}$. -/
noncomputable def optimalExpectedReads (n k : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ C : TauCeti.LinearCode F (Fin n),
    Module.finrank F C = k ∧ expectedReadsCode C = x}

/-- Definitional expansion of `optimalExpectedReads`. -/
theorem optimalExpectedReads_def (n k : ℕ) :
    optimalExpectedReads F n k =
      sInf {x : ℝ | ∃ C : TauCeti.LinearCode F (Fin n),
        Module.finrank F C = k ∧ expectedReadsCode C = x} := by
  unfold optimalExpectedReads
  rfl

variable {F}

/-- Every $[n, k]_q$ code $\mathcal{C}$ over a finite field satisfies
$\mathbb{E}_{\mathrm{opt}}[n, k]_q \le \mathbb{E}[\mathcal{C}]$. -/
theorem optimalExpectedReads_le_expectedReadsCode [Finite F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    optimalExpectedReads F n (Module.finrank F C) ≤ expectedReadsCode C := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let S : Set ℝ :=
    {x : ℝ | ∃ D : TauCeti.LinearCode F (Fin n),
      Module.finrank F D = Module.finrank F C ∧ expectedReadsCode D = x}
  have hfin : S.Finite :=
    (Set.Finite.image expectedReadsCode
      (Set.toFinite (Set.univ : Set (TauCeti.LinearCode F (Fin n))))).subset
      fun _ ⟨D, _, hD⟩ ↦ ⟨D, Set.mem_univ D, hD⟩
  exact csInf_le hfin.bddBelow ⟨C, rfl, rfl⟩

/-- For every $k \le n$ over a finite field $F$, there exists an $[n, k]_q$ linear code
$\mathcal{C} \subseteq F^n$ attaining
$\mathbb{E}[\mathcal{C}] = \mathbb{E}_{\mathrm{opt}}[n, k]_q$. -/
theorem exists_code_optimalExpectedReads [Finite F] {n k : ℕ} (hkn : k ≤ n) :
    ∃ C : TauCeti.LinearCode F (Fin n),
      Module.finrank F C = k ∧ expectedReadsCode C = optimalExpectedReads F n k := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let f : Fin k → (Fin n → F) :=
    fun i ↦ Pi.single (M := fun _ : Fin n ↦ F) (Fin.castLE hkn i) (1 : F)
  let C₀ : TauCeti.LinearCode F (Fin n) := Submodule.span F (Set.range f)
  have hli₀ : LinearIndependent F f := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hgi := congrFun hg (Fin.castLE hkn i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi
    rw [Finset.sum_eq_single i] at hgi
    · simpa [f] using hgi
    · intro j _ hji
      have hne : Fin.castLE hkn i ≠ Fin.castLE hkn j :=
        fun h ↦ hji ((Fin.castLE_injective hkn h).symm)
      simp [f, Pi.single_eq_of_ne hne]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hC₀_dim : Module.finrank F C₀ = k := by
    dsimp only [C₀]
    rw [finrank_span_eq_card hli₀, Fintype.card_fin]
  let S : Set ℝ :=
    {x : ℝ | ∃ D : TauCeti.LinearCode F (Fin n),
      Module.finrank F D = k ∧ expectedReadsCode D = x}
  have hfin : S.Finite :=
    (Set.Finite.image expectedReadsCode
      (Set.toFinite (Set.univ : Set (TauCeti.LinearCode F (Fin n))))).subset
      fun _ ⟨D, _, hD⟩ ↦ ⟨D, Set.mem_univ D, hD⟩
  have hne : S.Nonempty := ⟨expectedReadsCode C₀, C₀, hC₀_dim, rfl⟩
  exact Set.Nonempty.csInf_mem hne hfin

end OptimalCoverageDepth

/-! ### The MDS Lower Bound, Attainment Characterization, Remark 1, and Example 2 -/

section MDSBound

variable {F κ ι : Type*} [Field F] [Fintype ι]

/-- For an $[n, k]_q$ MDS code
$\mathcal{C}$, every coordinate subset of size $s \ge k$ is an information set, so
$\alpha(\mathcal{C}, s) = \binom{n}{s}$ for $k \le s \le n$. -/
theorem alphaCode_eq_choose_of_isMDS [DecidableEq F] {C : TauCeti.LinearCode F ι}
    (hmds : TauCeti.IsMDS C) {s : ℕ} (hks : Module.finrank F C ≤ s) :
    alphaCode C s = (Fintype.card ι).choose s := by
  classical
  rw [alphaCode_def]
  have hfilter : ((Finset.univ : Finset ι).powersetCard s).filter (IsCodeInformationSet C) =
      (Finset.univ : Finset ι).powersetCard s := by
    rw [Finset.filter_eq_self]
    intro S hS
    have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq (hScard ▸ hks)
    have hinfo₀ : TauCeti.IsInformationSet C (S₀ : Set ι) :=
      (TauCeti.isMDS_iff_forall_isInformationSet hmds.ne_bot).mp hmds (S₀ : Set ι)
        (by rwa [Set.ncard_coe_finset])
    have hcode₀ : IsCodeInformationSet C S₀ :=
      (isCodeInformationSet_iff_isInformationSet hS₀_card).mpr hinfo₀
    exact hcode₀.mono hS₀_sub
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ]

private lemma sum_Ico_div_sub_eq_mul_harmonic {n k : ℕ} (hkn : k ≤ n) :
    (∑ s ∈ Finset.Ico k n, (n : ℝ) / ((n : ℝ) - (s : ℝ))) =
      (n : ℝ) * (harmonic (n - k) : ℝ) := by
  have hfull := sum_div_sub_eq_mul_harmonic_sub (le_rfl : n ≤ n)
  simp only [Nat.sub_self, harmonic_zero, Rat.cast_zero, sub_zero] at hfull
  have hlow := sum_div_sub_eq_mul_harmonic_sub hkn
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun s ↦ (n : ℝ) / ((n : ℝ) - (s : ℝ))) hkn
  linarith

/-- For an $[n, k]_q$ MDS code
$\mathcal{C}$ on $n \ge 1$ coordinates, $\mathbb{E}[\mathcal{C}] = n(H_n - H_{n-k})$. -/
theorem expectedReadsCode_eq_of_isMDS [DecidableEq F] [Nonempty ι] {C : TauCeti.LinearCode F ι}
    (hmds : TauCeti.IsMDS C) :
    expectedReadsCode C =
      (Fintype.card ι : ℝ) *
        ((harmonic (Fintype.card ι) : ℝ) -
          (harmonic (Fintype.card ι - Module.finrank F C) : ℝ)) := by
  let n := Fintype.card ι
  let k := Module.finrank F C
  have hk_le : k ≤ n := by
    simpa [n, k, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [expectedReadsCode_eq_sub_sum_alphaCode]
  have hsum :
      (∑ s ∈ Finset.Ico k n, (alphaCode C s : ℝ) / ((n - 1).choose s : ℝ)) =
        ∑ s ∈ Finset.Ico k n, (n : ℝ) / ((n : ℝ) - (s : ℝ)) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    rw [alphaCode_eq_choose_of_isMDS hmds hs.1, choose_div_pred_choose hs.2]
  change (n : ℝ) * (harmonic n : ℝ) -
      ∑ s ∈ Finset.Ico k n, (alphaCode C s : ℝ) / ((n - 1).choose s : ℝ) =
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ))
  rw [hsum, sum_Ico_div_sub_eq_mul_harmonic hk_le]
  ring

/-- For every linear
code $\mathcal{C} \subseteq F^\iota$ on $n = |\iota| \ge 1$ coordinates of dimension
$k = \dim(\mathcal{C})$,
$$\mathbb{E}[\mathcal{C}] \ge n(H_n - H_{n-k}).$$ -/
theorem le_expectedReadsCode_of_harmonic [Nonempty ι] (C : TauCeti.LinearCode F ι) :
    (Fintype.card ι : ℝ) *
        ((harmonic (Fintype.card ι) : ℝ) -
          (harmonic (Fintype.card ι - Module.finrank F C) : ℝ)) ≤
      expectedReadsCode C := by
  let n := Fintype.card ι
  let k := Module.finrank F C
  have hk_le : k ≤ n := by
    simpa [n, k, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [expectedReadsCode_eq_sub_sum_alphaCode]
  have hsum_le :
      (∑ s ∈ Finset.Ico k n, (alphaCode C s : ℝ) / ((n - 1).choose s : ℝ)) ≤
        ∑ s ∈ Finset.Ico k n, (n : ℝ) / ((n : ℝ) - (s : ℝ)) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    rw [← choose_div_pred_choose hs.2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast alphaCode_le_choose C s
  have hIco := sum_Ico_div_sub_eq_mul_harmonic hk_le
  change (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) ≤
    (n : ℝ) * (harmonic n : ℝ) -
      ∑ s ∈ Finset.Ico k n, (alphaCode C s : ℝ) / ((n - 1).choose s : ℝ)
  linarith

/-- $\sum_{i=0}^{k-1} \frac{n}{n - i} \le \mathbb{E}[\mathcal{C}]$. -/
theorem sum_div_le_expectedReadsCode [Nonempty ι] (C : TauCeti.LinearCode F ι) :
    (∑ i ∈ Finset.range (Module.finrank F C),
        (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - (i : ℝ))) ≤
      expectedReadsCode C := by
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [sum_div_sub_eq_mul_harmonic_sub hk_le]
  exact le_expectedReadsCode_of_harmonic C

/-- Generator-matrix version of `le_expectedReadsCode_of_harmonic`: for any full-row-rank generator
matrix $G$ of an $[n, k]_q$ code $\mathcal{C}$, $\mathbb{E}[G] \ge n(H_n - H_{n-k})$. -/
theorem le_expectedReadsMatrix_of_harmonic [Fintype κ] [Nonempty ι]
    {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    (Fintype.card ι : ℝ) *
        ((harmonic (Fintype.card ι) : ℝ) -
          (harmonic (Fintype.card ι - Module.finrank F C) : ℝ)) ≤
      expectedReadsMatrix G := by
  rw [expectedReadsMatrix_eq_expectedReadsCode hG hli]
  exact le_expectedReadsCode_of_harmonic C

/-- A nonzero linear
code $\mathcal{C} \subseteq F^\iota$ ($n = |\iota| \ge 1$) attains the coverage-depth lower bound
$\mathbb{E}[\mathcal{C}] = n(H_n - H_{n-k})$ if and only if $\mathcal{C}$ is an MDS code. -/
theorem expectedReadsCode_eq_harmonic_iff_isMDS [DecidableEq F] [Nonempty ι]
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    expectedReadsCode C =
        (Fintype.card ι : ℝ) *
           ((harmonic (Fintype.card ι) : ℝ) -
            (harmonic (Fintype.card ι - Module.finrank F C) : ℝ)) ↔
      TauCeti.IsMDS C := by
  refine ⟨fun heq ↦ ?_, expectedReadsCode_eq_of_isMDS⟩
  let n := Fintype.card ι
  let k := Module.finrank F C
  have hk_le : k ≤ n := by
    simpa [n, k, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  by_cases hkn : k = n
  · have htop : C = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card]
      exact hkn
    rw [htop]
    exact TauCeti.isMDS_top
  · have hk_lt : k < n := lt_of_le_of_ne hk_le hkn
    rw [expectedReadsCode_eq_sub_sum_alphaCode] at heq
    have hIco := sum_Ico_div_sub_eq_mul_harmonic hk_le
    have hsum_eq :
        (∑ s ∈ Finset.Ico k n, (alphaCode C s : ℝ) / ((n - 1).choose s : ℝ)) =
          ∑ s ∈ Finset.Ico k n, (n.choose s : ℝ) / ((n - 1).choose s : ℝ) := by
      have h1 : (∑ s ∈ Finset.Ico k n, (n.choose s : ℝ) / ((n - 1).choose s : ℝ)) =
          ∑ s ∈ Finset.Ico k n, (n : ℝ) / ((n : ℝ) - (s : ℝ)) :=
        Finset.sum_congr rfl fun s hs ↦ choose_div_pred_choose (Finset.mem_Ico.mp hs).2
      change (n : ℝ) * (harmonic n : ℝ) -
          ∑ s ∈ Finset.Ico k n, (alphaCode C s : ℝ) / ((n - 1).choose s : ℝ) =
        (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) at heq
      linarith
    have hdiff_zero :
        (∑ s ∈ Finset.Ico k n,
          ((n.choose s : ℝ) - (alphaCode C s : ℝ)) / ((n - 1).choose s : ℝ)) = 0 := by
      simp_rw [sub_div]
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hterm_nonneg : ∀ s ∈ Finset.Ico k n,
        0 ≤ ((n.choose s : ℝ) - (alphaCode C s : ℝ)) / ((n - 1).choose s : ℝ) := by
      intro s _
      refine div_nonneg ?_ (by positivity)
      have hle : (alphaCode C s : ℝ) ≤ (n.choose s : ℝ) := by
        exact_mod_cast alphaCode_le_choose C s
      linarith
    have hk_term := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff_zero k
      (Finset.mem_Ico.mpr ⟨le_rfl, hk_lt⟩)
    have hck_pos : (0 : ℝ) < ((n - 1).choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have halpha_k_real : (alphaCode C k : ℝ) = (n.choose k : ℝ) := by
      have := (div_eq_zero_iff.mp hk_term).resolve_right hck_pos.ne'
      linarith
    have halpha_k : alphaCode C k = n.choose k := by exact_mod_cast halpha_k_real
    rw [TauCeti.isMDS_iff_forall_isInformationSet hC]
    intro s hs
    classical
    let S : Finset ι := s.toFinset
    have hS_card : S.card = k := by
      dsimp only [S]
      rwa [← Set.ncard_eq_toFinset_card']
    have hfilter_eq :
        ((Finset.univ : Finset ι).powersetCard k).filter (IsCodeInformationSet C) =
          (Finset.univ : Finset ι).powersetCard k := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      rw [Finset.card_powersetCard, Finset.card_univ, ← alphaCode_def, halpha_k]
    have hS_mem :
        S ∈ ((Finset.univ : Finset ι).powersetCard k).filter (IsCodeInformationSet C) := by
      rw [hfilter_eq, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ S, hS_card⟩
    have hS_info : IsCodeInformationSet C S := (Finset.mem_filter.mp hS_mem).2
    have htau := (isCodeInformationSet_iff_isInformationSet hS_card).mp hS_info
    simpa [S] using htau

/-- A full-row-rank generator
matrix $G$ of a nonzero code $\mathcal{C}$ attains $\mathbb{E}[G] = n(H_n - H_{n-k})$ if and only
if $\mathcal{C}$ is an MDS code. -/
theorem expectedReadsMatrix_eq_harmonic_iff_isMDS [DecidableEq F] [Fintype κ] [Nonempty ι]
    {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hC : C ≠ ⊥) (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    expectedReadsMatrix G =
        (Fintype.card ι : ℝ) *
          ((harmonic (Fintype.card ι) : ℝ) -
            (harmonic (Fintype.card ι - Module.finrank F C) : ℝ)) ↔
      TauCeti.IsMDS C := by
  rw [expectedReadsMatrix_eq_expectedReadsCode hG hli,
    expectedReadsCode_eq_harmonic_iff_isMDS hC]

/-- Whenever an $[n, k]_q$ MDS code exists ($n \ge 1$), the optimal
coverage depth is $\mathbb{E}_{\mathrm{opt}}[n, k]_q = n(H_n - H_{n-k})$. -/
theorem optimalExpectedReads_eq_of_exists_isMDS [Finite F] [DecidableEq F] {n k : ℕ}
    (hn : 1 ≤ n)
    (hmds : ∃ C : TauCeti.LinearCode F (Fin n), Module.finrank F C = k ∧ TauCeti.IsMDS C) :
    optimalExpectedReads F n k = (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨C, hdim, hC_mds⟩ := hmds
  have hkn : k ≤ n := by
    rw [← hdim]
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  apply le_antisymm
  · have hle := optimalExpectedReads_le_expectedReadsCode C
    rw [expectedReadsCode_eq_of_isMDS hC_mds, Fintype.card_fin, hdim] at hle
    exact hle
  · obtain ⟨D, hD_dim, hD_opt⟩ := exists_code_optimalExpectedReads (F := F) hkn
    rw [← hD_opt]
    have hle := le_expectedReadsCode_of_harmonic D
    simpa [hD_dim] using hle

/-! ### Non-vacuity witness -/

local instance instFactPrimeTwoCoverage : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Concrete non-vacuity witness on the $[3, 2, 2]_2$ binary single-parity-check MDS code:
$\mathbb{E}[\mathcal{C}] = 3(H_3 - H_1) = 5/2$. -/
theorem expectedReadsCode_singleParityCheckCode_fin_three_zmod_two :
    TauCeti.IsMDS (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) ∧
      expectedReadsCode (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) = 5 / 2 := by
  have hmds : TauCeti.IsMDS (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) :=
    TauCeti.isMDS_singleParityCheckCode (by decide)
  refine ⟨hmds, ?_⟩
  rw [expectedReadsCode_eq_of_isMDS hmds, TauCeti.finrank_singleParityCheckCode, Fintype.card_fin]
  norm_num [harmonic, Finset.sum_range_succ]

end MDSBound

end Papers.arxiv_2507_20639
