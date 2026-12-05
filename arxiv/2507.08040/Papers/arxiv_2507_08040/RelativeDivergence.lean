module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny,
"Conditional Probability formula as a consequence of the Insufficient Reason Principle",
arXiv:2507.08040 (v1), https://arxiv.org/abs/2507.08040v1.
Original paper copyright (c) 2025 Alexander Dukhovny, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2507_08040/README.md.
-/

public import Papers.arxiv_2507_08040.Defs

/-!
# Grading Functions, Chain Relative Divergence, and MRDP (Section 2)

Paper-scoped recalls of the Section 2 grading-function, covering-step / $\mathbb{Z}$-chain /
finite-chain relative divergence, discrete Shannon entropy reduction, and Maximum Relative
Divergence Principle (MRDP) results from `PaperLib.InformationTheory.Divergence` for
arXiv:2507.08040 (v1), together with a concrete strictly positive geometric $\mathbb{Z}$-chain
witness `intGeomPMF`. All results use standard Lean axioms.

## Source correspondence

In `main.tex` (arXiv:2507.08040v1, Section 2, lines 36–71):
- Order-comonotonic grading functions and indexing gradings (`\label{Basics}`, lines 38–42):
  `isGradingFunction_iff_strictMono`, `isGradingFunction_iff_strictMono_comp`,
  `isGradingFunction_intIndexingGrading`, `isGradingFunction_finIndexingGrading`.
- Chain relative divergence (`\label{RDcountable}`, lines 43–49): `chainRelDiv_self`,
  `summableChainRelDiv_of_finite`, `summableChainRelDiv_self`, `chainRelDiv_eq_intChainRelDiv`,
  `summableChainRelDiv_iff_int`, `summableChainRelDiv_iff_abs_int`, `summableChainRelDiv_fin`,
  `chainRelDiv_eq_sum_fin`, `chainRelDiv_eq_two_step`.
- Reduction to discrete Shannon entropy (`\label{RD-Shannon}`, lines 50–58):
  `chainRelDiv_intIndexingGrading`, `intChainIncrement_chainCDF`, `isGradingFunction_chainCDF_iff`,
  `isGLB_range_chainCDF`, `isLUB_range_chainCDF`, `shannonEntropy_ne_top_iff_summable`,
  `summableChainRelDiv_chainCDF_intIndexingGrading_iff`, `chainRelDiv_chainCDF_intIndexingGrading`,
  `chainRelDiv_chainCDF_eq_toReal_shannonEntropy`, `isGradingFunction_finChainCDF_iff`,
  `finChainCDF_mem_gradingFunctionsWithBounds`, `chainRelDiv_finChainCDF_finIndexingGrading`,
  `intGeomPMF`, `chainRelDiv_chainCDF_intGeomPMF_pos`.
- Maximum Relative Divergence Principle (MRDP, lines 59–71):
  `mem_gradingFunctionsWithBounds_fin_iff`, `rescaledGrading_mem_gradingFunctionsWithBounds`,
  `chainRelDiv_rescaledGrading`, `chainRelDiv_le_rescaledGrading`,
  `chainRelDiv_eq_rescaledGrading_iff`, `isMaxRelDivGrading_fin_iff`,
  `isMaxRelDivGrading_self_iff`, `rescaledGrading_finIndexingGrading_eq_finChainCDF_uniform`.
-/

public section

open InformationTheory Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2507_08040

/-! ### Grading functions and indexing gradings -/

/-- On a linear order, `IsGradingFunction F` is equivalent to `StrictMono F`. -/
theorem isGradingFunction_iff_strictMono {W : Type*} [LinearOrder W] {F : W → ℝ} :
    IsGradingFunction F ↔ StrictMono F :=
  InformationTheory.isGradingFunction_iff_strictMono

/-- On a preorder $W$ order-isomorphic to a linear order $\alpha$, `IsGradingFunction F` is
equivalent to `StrictMono (F ∘ w)`. -/
theorem isGradingFunction_iff_strictMono_comp {α W : Type*} [LinearOrder α] [Preorder W]
    (w : α ≃o W) {F : W → ℝ} : IsGradingFunction F ↔ StrictMono (F ∘ w) :=
  InformationTheory.isGradingFunction_iff_strictMono_comp w

/-- The $\mathbb{Z}$-indexing grading function `intIndexingGrading w` is a grading function. -/
theorem isGradingFunction_intIndexingGrading {W : Type*} [Preorder W] (w : ℤ ≃o W) :
    IsGradingFunction (intIndexingGrading w) :=
  InformationTheory.isGradingFunction_intIndexingGrading w

/-- The finite indexing grading function `finIndexingGrading w` is a grading function. -/
theorem isGradingFunction_finIndexingGrading {W : Type*} [Preorder W] {n : ℕ} (w : Fin n ≃o W) :
    IsGradingFunction (finIndexingGrading w) :=
  InformationTheory.isGradingFunction_finIndexingGrading w

/-! ### Covering-step, $\mathbb{Z}$-chain, and finite-chain relative divergence -/

/-- The relative divergence $\mathcal{D}(F \Vert F)\vert_W$ of a grading function from itself
vanishes. -/
theorem chainRelDiv_self {W : Type*} [Preorder W] {F : W → ℝ} (hF : IsGradingFunction F) :
    chainRelDiv F F = 0 :=
  InformationTheory.chainRelDiv_self hF

/-- On any finite preorder $W$, `SummableChainRelDiv F G` holds unconditionally. -/
theorem summableChainRelDiv_of_finite {W : Type*} [Preorder W] [Finite W] (F G : W → ℝ) :
    SummableChainRelDiv F G :=
  InformationTheory.summableChainRelDiv_of_finite F G

/-- For any grading function $F$ on a preorder $W$, `SummableChainRelDiv F F` holds. -/
theorem summableChainRelDiv_self {W : Type*} [Preorder W] {F : W → ℝ}
    (hF : IsGradingFunction F) : SummableChainRelDiv F F :=
  InformationTheory.summableChainRelDiv_self hF

/-- Along $w : \mathbb{Z} \simeq_o W$, `chainRelDiv F G` coincides with `intChainRelDiv w F G`. -/
theorem chainRelDiv_eq_intChainRelDiv {W : Type*} [Preorder W] (w : ℤ ≃o W) (F G : W → ℝ) :
    chainRelDiv F G = intChainRelDiv w F G :=
  InformationTheory.chainRelDiv_eq_intChainRelDiv w F G

/-- Along $w : \mathbb{Z} \simeq_o W$, `SummableChainRelDiv F G` is equivalent to summability of
the $\mathbb{Z}$-indexed relative-divergence series. -/
theorem summableChainRelDiv_iff_int {W : Type*} [Preorder W] (w : ℤ ≃o W) (F G : W → ℝ) :
    SummableChainRelDiv F G ↔
      Summable fun k : ℤ ↦ Real.log (intChainIncrement w F k / intChainIncrement w G k) *
        intChainIncrement w F k :=
  InformationTheory.summableChainRelDiv_iff_int w F G

/-- Along $w : \mathbb{Z} \simeq_o W$, `SummableChainRelDiv F G` is equivalent to absolute
summability of the $\mathbb{Z}$-indexed relative-divergence series. -/
theorem summableChainRelDiv_iff_abs_int {W : Type*} [Preorder W] (w : ℤ ≃o W) (F G : W → ℝ) :
    SummableChainRelDiv F G ↔
      Summable fun k : ℤ ↦ |Real.log (intChainIncrement w F k / intChainIncrement w G k) *
        intChainIncrement w F k| :=
  InformationTheory.summableChainRelDiv_iff_abs_int w F G

/-- Along a finite chain $w : \mathrm{Fin}(n + 1) \simeq_o W$, `SummableChainRelDiv F G` holds. -/
theorem summableChainRelDiv_fin {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (F G : W → ℝ) : SummableChainRelDiv F G :=
  InformationTheory.summableChainRelDiv_fin w F G

/-- Explicit finite-sum representation of `chainRelDiv F G` along
$w : \mathrm{Fin}(n + 1) \simeq_o W$. -/
theorem chainRelDiv_eq_sum_fin {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (F G : W → ℝ) :
    chainRelDiv F G =
      - ∑ i : Fin n,
        Real.log ((F (w i.succ) - F (w i.castSucc)) / (G (w i.succ) - G (w i.castSucc))) *
          (F (w i.succ) - F (w i.castSucc)) :=
  InformationTheory.chainRelDiv_eq_sum_fin w F G

/-- Two-step expansion of `chainRelDiv F G` along $w : \mathrm{Fin}\,3 \simeq_o W$. -/
theorem chainRelDiv_eq_two_step {W : Type*} [Preorder W] (w : Fin 3 ≃o W) (F G : W → ℝ) :
    chainRelDiv F G =
      - (F (w 1) - F (w 0)) * Real.log ((F (w 1) - F (w 0)) / (G (w 1) - G (w 0))) -
        (F (w 2) - F (w 1)) * Real.log ((F (w 2) - F (w 1)) / (G (w 2) - G (w 1))) :=
  InformationTheory.chainRelDiv_eq_two_step w F G

/-! ### Reduction to discrete Shannon entropy -/

/-- Relative divergence of $F$ from `intIndexingGrading w` equals
$-\sum_{k \in \mathbb{Z}} \Delta_k F \log(\Delta_k F)$. -/
theorem chainRelDiv_intIndexingGrading {W : Type*} [Preorder W] (w : ℤ ≃o W) (F : W → ℝ) :
    chainRelDiv F (intIndexingGrading w) =
      - ∑' k : ℤ, intChainIncrement w F k * Real.log (intChainIncrement w F k) :=
  InformationTheory.chainRelDiv_intIndexingGrading w F

/-- Along $w : \mathbb{Z} \simeq_o W$, the $k$-th increment of `chainCDF μ` equals
$\mu_{\mathbb{R}}(\{w_k\})$. -/
theorem intChainIncrement_chainCDF {W : Type*} [Preorder W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : ℤ ≃o W) (μ : Measure W) [IsFiniteMeasure μ] (k : ℤ) :
    intChainIncrement w (chainCDF μ) k = μ.real {w k} :=
  InformationTheory.intChainIncrement_chainCDF w μ k

/-- Along $w : \mathbb{Z} \simeq_o W$, `chainCDF μ` is a grading function if and only if every
singleton has nonzero $\mu$-measure. -/
theorem isGradingFunction_chainCDF_iff {W : Type*} [Preorder W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : ℤ ≃o W) (μ : Measure W) [IsFiniteMeasure μ] :
    IsGradingFunction (chainCDF μ) ↔ ∀ x : W, μ {x} ≠ 0 :=
  InformationTheory.isGradingFunction_chainCDF_iff w μ

/-- For a probability measure $\mu$ on a measurable singleton $\mathbb{Z}$-chain, the greatest
lower bound of `Set.range (chainCDF μ)` is $0$. -/
theorem isGLB_range_chainCDF {W : Type*} [Preorder W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : ℤ ≃o W) (μ : Measure W) [IsProbabilityMeasure μ] :
    IsGLB (Set.range (chainCDF μ)) 0 :=
  InformationTheory.isGLB_range_chainCDF w μ

/-- For a probability measure $\mu$ on a $\mathbb{Z}$-chain, the least upper bound of
`Set.range (chainCDF μ)` is $1$. -/
theorem isLUB_range_chainCDF {W : Type*} [Preorder W] [MeasurableSpace W]
    (w : ℤ ≃o W) (μ : Measure W) [IsProbabilityMeasure μ] :
    IsLUB (Set.range (chainCDF μ)) 1 :=
  InformationTheory.isLUB_range_chainCDF w μ

/-- Along $w : \mathbb{Z} \simeq_o W$, `shannonEntropy μ ≠ ⊤` is equivalent to summability of
$k \mapsto \mu_{\mathbb{R}}(\{w_k\}) \log \mu_{\mathbb{R}}(\{w_k\})$. -/
theorem shannonEntropy_ne_top_iff_summable {W : Type*} [LE W] [MeasurableSpace W] (w : ℤ ≃o W)
    (μ : Measure W) [IsProbabilityMeasure μ] :
    shannonEntropy μ ≠ ⊤ ↔
      Summable fun k : ℤ ↦ μ.real {w k} * Real.log (μ.real {w k}) :=
  InformationTheory.shannonEntropy_ne_top_iff_summable w μ

/-- Summability of the relative-divergence series for `(chainCDF μ, intIndexingGrading w)` is
equivalent to `shannonEntropy μ ≠ ⊤`. -/
theorem summableChainRelDiv_chainCDF_intIndexingGrading_iff {W : Type*} [Preorder W]
    [MeasurableSpace W] [MeasurableSingletonClass W] (w : ℤ ≃o W) (μ : Measure W)
    [IsProbabilityMeasure μ] :
    SummableChainRelDiv (chainCDF μ) (intIndexingGrading w) ↔ shannonEntropy μ ≠ ⊤ :=
  InformationTheory.summableChainRelDiv_chainCDF_intIndexingGrading_iff w μ

/-- Reduction of `chainRelDiv (chainCDF μ) (intIndexingGrading w)` to the Shannon entropy
series. -/
theorem chainRelDiv_chainCDF_intIndexingGrading {W : Type*} [Preorder W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : ℤ ≃o W) (μ : Measure W) [IsProbabilityMeasure μ] :
    chainRelDiv (chainCDF μ) (intIndexingGrading w) =
      - ∑' k : ℤ, μ.real {w k} * Real.log (μ.real {w k}) :=
  InformationTheory.chainRelDiv_chainCDF_intIndexingGrading w μ

/-- When `shannonEntropy μ ≠ ⊤`, `chainRelDiv (chainCDF μ) (intIndexingGrading w)` equals
`(shannonEntropy μ).toReal`. -/
theorem chainRelDiv_chainCDF_eq_toReal_shannonEntropy {W : Type*} [Preorder W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : ℤ ≃o W) {μ : Measure W} [IsProbabilityMeasure μ]
    (hH : shannonEntropy μ ≠ ⊤) :
    chainRelDiv (chainCDF μ) (intIndexingGrading w) = (shannonEntropy μ).toReal :=
  InformationTheory.chainRelDiv_chainCDF_eq_toReal_shannonEntropy w hH

/-- `finChainCDF w p` is a grading function if and only if every mass `p i` is nonzero. -/
theorem isGradingFunction_finChainCDF_iff {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) (p : PMF (Fin n)) :
    IsGradingFunction (finChainCDF w p) ↔ ∀ i : Fin n, p i ≠ 0 :=
  InformationTheory.isGradingFunction_finChainCDF_iff w p

/-- For a strictly positive finite PMF $p$, `finChainCDF w p` lies in
`gradingFunctionsWithBounds W 0 1`. -/
theorem finChainCDF_mem_gradingFunctionsWithBounds {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) {p : PMF (Fin n)} (hp : ∀ i : Fin n, p i ≠ 0) :
    finChainCDF w p ∈ gradingFunctionsWithBounds W 0 1 :=
  InformationTheory.finChainCDF_mem_gradingFunctionsWithBounds w hp

/-- Finite-chain reduction of relative divergence from `finIndexingGrading w` to
`pmfShannonEntropyReal p`. -/
theorem chainRelDiv_finChainCDF_finIndexingGrading {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) (p : PMF (Fin n)) :
    chainRelDiv (finChainCDF w p) (finIndexingGrading w) = pmfShannonEntropyReal p :=
  InformationTheory.chainRelDiv_finChainCDF_finIndexingGrading w p

/-! ### Maximum Relative Divergence Principle (MRDP) for finite chains -/

/-- Endpoint characterization of `gradingFunctionsWithBounds W a b` on a finite chain. -/
theorem mem_gradingFunctionsWithBounds_fin_iff {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) {a b : ℝ} {F : W → ℝ} :
    F ∈ gradingFunctionsWithBounds W a b ↔
      IsGradingFunction F ∧ F (w 0) = a ∧ F (w (Fin.last n)) = b :=
  InformationTheory.mem_gradingFunctionsWithBounds_fin_iff w

/-- For $n \ge 1$, a grading function $G$, and $a < b$, `rescaledGrading w G a b` belongs to
`gradingFunctionsWithBounds W a b`. -/
theorem rescaledGrading_mem_gradingFunctionsWithBounds {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) (hn : 1 ≤ n) {G : W → ℝ} (hG : IsGradingFunction G) {a b : ℝ}
    (hab : a < b) : rescaledGrading w G a b ∈ gradingFunctionsWithBounds W a b :=
  InformationTheory.rescaledGrading_mem_gradingFunctionsWithBounds w hn hG hab

/-- Explicit relative divergence value of `rescaledGrading w G a b` from $G$ for $a < b$. -/
theorem chainRelDiv_rescaledGrading {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (hn : 1 ≤ n) {G : W → ℝ} (hG : IsGradingFunction G) {a b : ℝ} (hab : a < b) :
    chainRelDiv (rescaledGrading w G a b) G =
      - (b - a) * Real.log ((b - a) / (G (w (Fin.last n)) - G (w 0))) :=
  InformationTheory.chainRelDiv_rescaledGrading w hn hG hab

/-- Finite-chain MRDP upper bound: `rescaledGrading w G a b` maximizes `chainRelDiv · G` over
`gradingFunctionsWithBounds W a b`. -/
theorem chainRelDiv_le_rescaledGrading {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (hn : 1 ≤ n) {G : W → ℝ} (hG : IsGradingFunction G) {a b : ℝ} {F : W → ℝ}
    (hF : F ∈ gradingFunctionsWithBounds W a b) :
    chainRelDiv F G ≤ chainRelDiv (rescaledGrading w G a b) G :=
  InformationTheory.chainRelDiv_le_rescaledGrading w hn hG hF

/-- Equality in the finite-chain MRDP bound holds if and only if
`F = rescaledGrading w G a b`. -/
theorem chainRelDiv_eq_rescaledGrading_iff {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) (hn : 1 ≤ n) {G : W → ℝ} (hG : IsGradingFunction G) {a b : ℝ}
    {F : W → ℝ} (hF : F ∈ gradingFunctionsWithBounds W a b) :
    chainRelDiv F G = chainRelDiv (rescaledGrading w G a b) G ↔
      F = rescaledGrading w G a b :=
  InformationTheory.chainRelDiv_eq_rescaledGrading_iff w hn hG hF

/-- Unique maximizer characterization for finite-chain MRDP on `gradingFunctionsWithBounds`. -/
theorem isMaxRelDivGrading_fin_iff {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (hn : 1 ≤ n) {G : W → ℝ} (hG : IsGradingFunction G) {a b : ℝ} (hab : a < b) {F : W → ℝ} :
    IsMaxRelDivGrading G a b (gradingFunctionsWithBounds W a b) F ↔
      F = rescaledGrading w G a b :=
  InformationTheory.isMaxRelDivGrading_fin_iff w hn hG hab

/-- Self-maximizer characterization: when $G$ has bounds $[a, b]$, $G$ is the unique MRDP
maximizer relative to $G$. -/
theorem isMaxRelDivGrading_self_iff {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (hn : 1 ≤ n) {G : W → ℝ} {a b : ℝ} (hG : G ∈ gradingFunctionsWithBounds W a b) {F : W → ℝ} :
    IsMaxRelDivGrading G a b (gradingFunctionsWithBounds W a b) F ↔ F = G :=
  InformationTheory.isMaxRelDivGrading_self_iff w hn hG

/-- Relative to `finIndexingGrading w`, the $[0, 1]$-MRDP maximizer coincides with the uniform
finite-chain CDF. -/
theorem rescaledGrading_finIndexingGrading_eq_finChainCDF_uniform {W : Type*} [LE W] {n : ℕ}
    [Nonempty (Fin n)] (w : Fin (n + 1) ≃o W) :
    rescaledGrading w (finIndexingGrading w) 0 1 = finChainCDF w (PMF.uniformFintype (Fin n)) :=
  InformationTheory.rescaledGrading_finIndexingGrading_eq_finChainCDF_uniform w

/-! ### Concrete doubly infinite $\mathbb{Z}$-chain witness -/

/-- Concrete strictly positive geometric probability mass function on $\mathbb{Z}$, assigning mass
$2^{-(\mathrm{intEquivNat}(k) + 1)}$ to each integer $k \in \mathbb{Z}$. -/
noncomputable def intGeomPMF : PMF ℤ :=
  ⟨fun k ↦ (2⁻¹ : ℝ≥0∞) ^ (Equiv.intEquivNat k + 1), by
    rw [show (fun k : ℤ ↦ (2⁻¹ : ℝ≥0∞) ^ (Equiv.intEquivNat k + 1)) =
        (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1)) ∘ Equiv.intEquivNat from rfl,
      Equiv.intEquivNat.hasSum_iff]
    refine CompleteLattice.summable.hasSum_iff.2 ?_
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    rw [show (1 - (2⁻¹ : ℝ≥0∞)) = 2⁻¹ by norm_num, inv_inv]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- Definitional unfolding of `intGeomPMF`. -/
theorem intGeomPMF_def (k : ℤ) : intGeomPMF k = (2⁻¹ : ℝ≥0∞) ^ (Equiv.intEquivNat k + 1) := by
  rfl

@[simp, grind =]
theorem intGeomPMF_apply (k : ℤ) : intGeomPMF k = (2⁻¹ : ℝ≥0∞) ^ (Equiv.intEquivNat k + 1) := by
  rfl

/-- Every integer carries nonzero mass under `intGeomPMF`. -/
theorem intGeomPMF_ne_zero (k : ℤ) : intGeomPMF k ≠ 0 := by
  rw [intGeomPMF_apply]
  exact pow_ne_zero _ (by norm_num)

/-- Every singleton in $\mathbb{Z}$ carries nonzero measure under `intGeomPMF.toMeasure`. -/
theorem measure_singleton_intGeomPMF_ne_zero (k : ℤ) : intGeomPMF.toMeasure {k} ≠ 0 := by
  rw [intGeomPMF.toMeasure_apply_singleton k (measurableSet_singleton k)]
  exact intGeomPMF_ne_zero k

/-- The cumulative distribution function `chainCDF intGeomPMF.toMeasure` is a genuine grading
function on $\mathbb{Z}$. -/
theorem isGradingFunction_chainCDF_intGeomPMF :
    IsGradingFunction (chainCDF intGeomPMF.toMeasure) :=
  (isGradingFunction_chainCDF_iff (OrderIso.refl ℤ) intGeomPMF.toMeasure).2
    measure_singleton_intGeomPMF_ne_zero

/-- The measure `intGeomPMF.toMeasure` on $\mathbb{Z}$ has finite discrete Shannon entropy. -/
theorem shannonEntropy_intGeomPMF_ne_top : shannonEntropy intGeomPMF.toMeasure ≠ ⊤ := by
  rw [shannonEntropy_ne_top_iff_summable (OrderIso.refl ℤ),
    ← Equiv.intEquivNat.symm.summable_iff]
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) ^ 1 * (2⁻¹ : ℝ) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)
  have h0 : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hcomb : Summable fun n : ℕ ↦ -Real.log 2 * (2⁻¹ : ℝ) *
      ((n : ℝ) ^ 1 * (2⁻¹ : ℝ) ^ n + (2⁻¹ : ℝ) ^ n) := (h1.add h0).mul_left _
  refine hcomb.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, OrderIso.refl_apply]
  rw [Measure.real, intGeomPMF.toMeasure_apply_singleton _ (measurableSet_singleton _),
    intGeomPMF_apply, Equiv.apply_symm_apply, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, Real.log_pow, Real.log_inv, pow_succ]
  push_cast
  ring

/-- The infinite-chain relative divergence of `chainCDF intGeomPMF.toMeasure` from
`intIndexingGrading (OrderIso.refl ℤ)` is summable. -/
theorem summableChainRelDiv_chainCDF_intGeomPMF :
    SummableChainRelDiv (chainCDF intGeomPMF.toMeasure) (intIndexingGrading (OrderIso.refl ℤ)) :=
  InformationTheory.summableChainRelDiv_chainCDF_intIndexingGrading (OrderIso.refl ℤ)
    shannonEntropy_intGeomPMF_ne_top

/-- The infinite-chain relative divergence of `chainCDF intGeomPMF.toMeasure` from
`intIndexingGrading (OrderIso.refl ℤ)` is strictly positive. -/
theorem chainRelDiv_chainCDF_intGeomPMF_pos :
    0 < chainRelDiv (chainCDF intGeomPMF.toMeasure) (intIndexingGrading (OrderIso.refl ℤ)) := by
  rw [chainRelDiv_chainCDF_eq_toReal_shannonEntropy (OrderIso.refl ℤ)
    shannonEntropy_intGeomPMF_ne_top]
  refine ENNReal.toReal_pos ?_ shannonEntropy_intGeomPMF_ne_top
  let k₀ : ℤ := Equiv.intEquivNat.symm 0
  have hk₀_real : intGeomPMF.toMeasure.real {k₀} = 2⁻¹ := by
    rw [Measure.real, intGeomPMF.toMeasure_apply_singleton k₀ (measurableSet_singleton k₀),
      intGeomPMF_apply, Equiv.apply_symm_apply, zero_add, pow_one, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
  have hterm_pos : 0 < ENNReal.ofReal (Real.negMulLog (intGeomPMF.toMeasure.real {k₀})) := by
    rw [hk₀_real, ENNReal.ofReal_pos, Real.negMulLog, Real.log_inv]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  rw [shannonEntropy_def]
  exact (hterm_pos.trans_le (le_tsum
    (fun x : ℤ ↦ ENNReal.ofReal (Real.negMulLog (intGeomPMF.toMeasure.real {x}))) k₀)).ne'

end Papers.arxiv_2507_08040
