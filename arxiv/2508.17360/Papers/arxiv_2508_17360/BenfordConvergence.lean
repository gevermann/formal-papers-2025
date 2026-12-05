module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Fang, Ava Irons, Ella Lippelman,
   Steven J. Miller, "Benford Behavior in Stick Fragmentation Problems", arXiv:2508.17360,
   https://arxiv.org/abs/2508.17360v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Benford.StrongConvergence
public import Papers.arxiv_2508_17360.Defs

/-!
# Strong Benford Convergence, Equidistribution Modulo One, and Leading Digits

1-to-1 paper recall of strong Benford convergence, equidistribution modulo $1$, weak leading-digit
law, and scale invariance from Section 1.1 and Section 2 of `arXiv:2508.17360` (*Benford Behavior in
Stick Fragmentation Problems*, Fang–Irons–Lippelman–Miller), proved in
`PaperLib.Probability.Benford.StrongConvergence` under standard Lean axioms.

## Main declarations

* `leadingDigit`, `existsUnique_mantissa_baseTen`: leading digit and base-10 significand
  factorization (`defi: sig`, `eqn:sigeq`).
* `IsStrongBenford`, `isStrongBenford_iff_Ico`: strong Benford convergence
  (`eq:StrongBenfordBehavior`).
* `IsEquidistributedModOneRV`, `isStrongBenford_iff_isEquidistributedModOneRV_logb`:
  equidistribution modulo $1$ and Uniform Characterization Theorem (`defi: unifmod1`,
  `eqn:unifdis`, `thm:unithm`).
* `HasBenfordLeadingDigit`, `isStrongBenford_hasBenfordLeadingDigit`,
  `isStrongBenford_hasBenfordLeadingDigit_ten`: weak Benford's law (`defi: benflaw`).
* `isStrongBenford_const_mul`, `isStrongBenford_const_benfordMeasure`, `not_isStrongBenford_const`:
  scale invariance (`Benford_group_paper.tex`, line 412) and non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2508_17360

open MeasureTheory Filter Topology PaperLib

/-! ### Base-`b` leading digit and base-10 significand (`defi: sig`, `eqn:sigeq`) -/

/-- The base-$b$ leading digit $\lfloor S_b(x) \rfloor$, recalled from `Real.leadingDigit`. -/
public noncomputable abbrev leadingDigit (b x : ℝ) : ℕ := Real.leadingDigit b x

/-- Definitional unfolding of `leadingDigit`. -/
theorem leadingDigit_def (b x : ℝ) : leadingDigit b x = ⌊Real.mantissa b x⌋₊ :=
  Real.leadingDigit_def b x

/-- The base-$b$ leading digit of $1$ is $1$. -/
theorem leadingDigit_one (b : ℝ) : leadingDigit b 1 = 1 := Real.leadingDigit_one b

/-- For $b \ge 1$, `leadingDigit b x = d` iff `Real.mantissa b x ∈ Set.Ico d (d + 1)`. -/
theorem leadingDigit_eq_iff {b x : ℝ} (hb : 1 ≤ b) (d : ℕ) :
    leadingDigit b x = d ↔ Real.mantissa b x ∈ Set.Ico (d : ℝ) (d + 1) :=
  Real.leadingDigit_eq_iff hb d

/-- For $b \ge 1$, the base-$b$ leading digit is at least $1$. -/
theorem one_le_leadingDigit {b : ℝ} (hb : 1 ≤ b) (x : ℝ) : 1 ≤ leadingDigit b x :=
  Real.one_le_leadingDigit hb x

/-- For $b > 1$, the base-$b$ leading digit is strictly below $b$. -/
theorem leadingDigit_lt_base {b : ℝ} (hb : 1 < b) (x : ℝ) : (leadingDigit b x : ℝ) < b :=
  Real.leadingDigit_lt_base hb x

/-- Uniqueness of the base-10 significand factorization $x = S_{10}(x) \cdot 10^k$ for $x > 0$. -/
theorem existsUnique_mantissa_baseTen {x : ℝ} (hx : 0 < x) :
    ∃! p : ℝ × ℤ, p.1 ∈ Set.Ico 1 10 ∧ x = p.1 * (10 : ℝ) ^ p.2 :=
  Real.existsUnique_mantissa_baseTen hx

/-! ### Strong Benford convergence, equidistribution modulo 1, and leading digits -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Strong Benford convergence in base $b$, recalled from `ProbabilityTheory.IsStrongBenford`. -/
public abbrev IsStrongBenford (b : ℝ) (X : ℕ → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ProbabilityTheory.IsStrongBenford b X P

/-- Definitional equality for `IsStrongBenford`. -/
theorem isStrongBenford_def (b : ℝ) (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsStrongBenford b X P =
      (∀ s ∈ Set.Icc (1 : ℝ) b,
        Tendsto (fun N ↦ P.real {ω | Real.mantissa b (X N ω) ≤ s}) atTop (nhds (Real.logb b s))) :=
  ProbabilityTheory.isStrongBenford_def b X P

/-- Definitional characterization of `IsStrongBenford`. -/
theorem isStrongBenford_iff (b : ℝ) (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsStrongBenford b X P ↔
      ∀ s ∈ Set.Icc (1 : ℝ) b,
        Tendsto (fun N ↦ P.real {ω | Real.mantissa b (X N ω) ≤ s}) atTop (nhds (Real.logb b s)) :=
  ProbabilityTheory.isStrongBenford_iff b X P

/-- Equivalence of strong Benford convergence on $[1, b]$ and $[1, b)$ for $b > 1$. -/
theorem isStrongBenford_iff_Ico {b : ℝ} (hb : 1 < b) (X : ℕ → Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsStrongBenford b X P ↔
      ∀ s ∈ Set.Ico (1 : ℝ) b,
        Tendsto (fun N ↦ P.real {ω | Real.mantissa b (X N ω) ≤ s}) atTop (nhds (Real.logb b s)) :=
  ProbabilityTheory.isStrongBenford_iff_Ico hb X P

/-- Equidistribution modulo $1$, recalled from `ProbabilityTheory.IsEquidistributedModOneRV`. -/
public abbrev IsEquidistributedModOneRV (X : ℕ → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ProbabilityTheory.IsEquidistributedModOneRV X P

/-- Definitional equality for `IsEquidistributedModOneRV`. -/
theorem isEquidistributedModOneRV_def (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsEquidistributedModOneRV X P =
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun N ↦ P.real {ω | Int.fract (X N ω) ≤ s}) atTop (nhds s)) :=
  ProbabilityTheory.isEquidistributedModOneRV_def X P

/-- Definitional characterization of `IsEquidistributedModOneRV`. -/
theorem isEquidistributedModOneRV_iff (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsEquidistributedModOneRV X P ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun N ↦ P.real {ω | Int.fract (X N ω) ≤ s}) atTop (nhds s) :=
  ProbabilityTheory.isEquidistributedModOneRV_iff X P

/-- Equivalence of equidistribution modulo $1$ on $[0, 1]$ and $[0, 1)$. -/
theorem isEquidistributedModOneRV_iff_Ico (X : ℕ → Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsEquidistributedModOneRV X P ↔
      ∀ s ∈ Set.Ico (0 : ℝ) 1,
        Tendsto (fun N ↦ P.real {ω | Int.fract (X N ω) ≤ s}) atTop (nhds s) :=
  ProbabilityTheory.isEquidistributedModOneRV_iff_Ico X P

/-- Weak Benford's law for leading digits (`ProbabilityTheory.HasBenfordLeadingDigit`). -/
public abbrev HasBenfordLeadingDigit (b : ℝ) (X : ℕ → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop :=
  ProbabilityTheory.HasBenfordLeadingDigit b X P

/-- Definitional equality for `HasBenfordLeadingDigit`. -/
theorem hasBenfordLeadingDigit_def (b : ℝ) (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    HasBenfordLeadingDigit b X P =
      (∀ d : ℕ, 1 ≤ d → (d : ℝ) + 1 ≤ b →
        Tendsto (fun N ↦ P.real {ω | leadingDigit b (X N ω) = d}) atTop
          (nhds (Real.logb b (((d : ℝ) + 1) / d)))) :=
  ProbabilityTheory.hasBenfordLeadingDigit_def b X P

/-- Definitional characterization of `HasBenfordLeadingDigit`. -/
theorem hasBenfordLeadingDigit_iff (b : ℝ) (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    HasBenfordLeadingDigit b X P ↔
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) + 1 ≤ b →
        Tendsto (fun N ↦ P.real {ω | leadingDigit b (X N ω) = d}) atTop
          (nhds (Real.logb b (((d : ℝ) + 1) / d))) :=
  ProbabilityTheory.hasBenfordLeadingDigit_iff b X P

/-- Base-10 specialization of `HasBenfordLeadingDigit`: digits $d \in \{1, \dots, 9\}$. -/
theorem hasBenfordLeadingDigit_iff_ten (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    HasBenfordLeadingDigit 10 X P ↔
      ∀ d : ℕ, 1 ≤ d → d ≤ 9 →
        Tendsto (fun N ↦ P.real {ω | leadingDigit 10 (X N ω) = d}) atTop
          (nhds (Real.logb 10 (((d : ℝ) + 1) / d))) :=
  ProbabilityTheory.hasBenfordLeadingDigit_iff_ten X P

/-! ### Uniform characterization, Fourier criterion, leading-digit law, and scale invariance -/

/-- **Uniform Characterization Theorem** (`thm:unithm`). -/
theorem isStrongBenford_iff_isEquidistributedModOneRV_logb {b : ℝ} (hb : 1 < b)
    (X : ℕ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsStrongBenford b X P ↔ IsEquidistributedModOneRV (fun N ω ↦ Real.logb b (X N ω)) P :=
  ProbabilityTheory.isStrongBenford_iff_isEquidistributedModOneRV_logb hb X P

/-- Equivalence with weak convergence of base-$b$ mantissas to `benfordMeasure b`. -/
theorem isStrongBenford_iff_tendsToBenford {b : ℝ} (hb : 1 < b) {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ N, AEMeasurable (X N) P) :
    IsStrongBenford b X P ↔ ProbabilityTheory.TendsToBenford b X P :=
  ProbabilityTheory.isStrongBenford_iff_tendsToBenford hb hX

/-- Fourier criterion for strong Benford convergence in base $b > 1$. -/
theorem isStrongBenford_iff_forall_tendsto_integral_stdExp_logb_zero {b : ℝ} (hb : 1 < b)
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ N, AEMeasurable (X N) P) :
    IsStrongBenford b X P ↔
      ∀ h : ℕ, 1 ≤ h →
        Tendsto (fun N : ℕ ↦ ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (X N ω)) ∂P)
          atTop (nhds 0) :=
  ProbabilityTheory.isStrongBenford_iff_forall_tendsto_integral_stdExp_logb_zero hb hX

/-- Strong Benford convergence in base $b > 1$ implies Benford's law for leading digits. -/
theorem isStrongBenford_hasBenfordLeadingDigit {b : ℝ} (hb : 1 < b) {X : ℕ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ N, AEMeasurable (X N) P)
    (hB : IsStrongBenford b X P) : HasBenfordLeadingDigit b X P :=
  ProbabilityTheory.IsStrongBenford.hasBenfordLeadingDigit hb hX hB

/-- Base-10 specialization of `isStrongBenford_hasBenfordLeadingDigit`. -/
theorem isStrongBenford_hasBenfordLeadingDigit_ten {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ N, AEMeasurable (X N) P) (hB : IsStrongBenford 10 X P) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 9 →
      Tendsto (fun N ↦ P.real {ω | leadingDigit 10 (X N ω) = d}) atTop
        (nhds (Real.logb 10 (((d : ℝ) + 1) / d))) :=
  ProbabilityTheory.IsStrongBenford.hasBenfordLeadingDigit_ten hX hB

/-- **Scale invariance** of strong Benford convergence under positive rescaling ($c > 0$). -/
theorem isStrongBenford_const_mul {b c : ℝ} (hb : 1 < b) (hc : 0 < c) {X : ℕ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ N, AEMeasurable (X N) P)
    (hpos : ∀ N, ∀ᵐ ω ∂P, 0 < X N ω) (hB : IsStrongBenford b X P) :
    IsStrongBenford b (fun N ω ↦ c * X N ω) P :=
  ProbabilityTheory.IsStrongBenford.const_mul hb hc hX hpos hB

/-- Positive witness: constant identity copies on `(ℝ, ProbabilityTheory.benfordMeasure b)`. -/
theorem isStrongBenford_const_benfordMeasure {b : ℝ} (hb : 1 < b) :
    IsStrongBenford b (fun _ x ↦ x) (ProbabilityTheory.benfordMeasure b) :=
  ProbabilityTheory.isStrongBenford_const_benfordMeasure hb

/-- Negative witness: no constant deterministic sequence $(c)$ satisfies `IsStrongBenford b`. -/
theorem not_isStrongBenford_const {b : ℝ} (hb : 1 < b) (c : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] : ¬ IsStrongBenford b (fun _ _ ↦ c) P :=
  ProbabilityTheory.not_isStrongBenford_const hb c P

end Papers.arxiv_2508_17360
