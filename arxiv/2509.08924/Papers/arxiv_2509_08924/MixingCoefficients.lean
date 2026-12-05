module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.Statistics.TimeSeries.MixingCovariance
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Real.Sqrt

/-!
# Sub-Sigma-Algebra Mixing Coefficients and Independence Characterizations

Formalizes the two-sub-$\sigma$-algebra mixing coefficients $\rho(\mathcal{A}, \mathcal{B})$
(reusing `ProbabilityTheory.pearsonCorr` from `PaperLib`), $\psi(\mathcal{A}, \mathcal{B})$, and
the conditional-probability formulation of `ProbabilityTheory.phiMixing`, together with their
characterizations of stochastic independence from Section 4.1 of Pathirana and Schenker
(`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».abs_covariance_eq_abs_pearsonCorr_mul_sqrt_variance`: variance
  identity linking covariance and `ProbabilityTheory.pearsonCorr`.
* `Papers.«arxiv-2509.08924».rhoMixing`, `psiMixing`, `phiMixing_eq_sSup_cond`: maximal correlation
  $\rho(\mathcal{A}, \mathcal{B}) \in \mathbb{R}$, $\psi$-mixing coefficient
  $\psi(\mathcal{A}, \mathcal{B}) \in \mathbb{R}_{\ge 0}^\infty$, and conditional-probability
  formulation of `ProbabilityTheory.phiMixing`.
* `Papers.«arxiv-2509.08924».rhoMixing_eq_zero_iff_indep`, `psiMixing_eq_zero_iff_indep`:
  equivalence of $\rho(\mathcal{A}, \mathcal{B}) = 0$ and $\psi(\mathcal{A}, \mathcal{B}) = 0$
  with `ProbabilityTheory.Indep`.

## Source correspondence

Corresponds to `Sections/4_mixing.tex`, Section
`\label{section:mixing}`, Subsection 4.1 (lines 11–63): `rhoMixing`, `psiMixing`,
`phiMixing_eq_sSup_cond`, `rhoMixing_symm`, `psiMixing_symm`, `rhoMixing_nonneg`,
`rhoMixing_le_one`, `rhoMixing_eq_zero_iff_indep`, `psiMixing_eq_zero_iff_indep`.

-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2509_08924

section Correlation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Identity $|\mathrm{cov}(X, Y)| = |\mathrm{corr}(X, Y)| \sqrt{\mathrm{Var}(X)}
\sqrt{\mathrm{Var}(Y)}$ for square-integrable random variables. -/
lemma abs_covariance_eq_abs_pearsonCorr_mul_sqrt_variance [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| =
      |ProbabilityTheory.pearsonCorr X Y μ| * Real.sqrt Var[X; μ] * Real.sqrt Var[Y; μ] := by
  by_cases h0 : Var[X; μ] = 0 ∨ Var[Y; μ] = 0
  · have hcov : cov[X, Y; μ] = 0 := by
      have hle := ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hX hY
      rcases h0 with hX0 | hY0 <;> simp_all
    rcases h0 with hX0 | hY0
    · simp [hcov, hX0]
    · simp [hcov, hY0]
  · push Not at h0
    have hpos : Real.sqrt Var[X; μ] * Real.sqrt Var[Y; μ] ≠ 0 :=
      (mul_pos (Real.sqrt_pos.mpr
          (lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) h0.1.symm))
        (Real.sqrt_pos.mpr
          (lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) h0.2.symm))).ne'
    rw [ProbabilityTheory.pearsonCorr_def, abs_div,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      mul_assoc, div_mul_cancel₀ _ hpos]

end Correlation

section SubSigmaMixing

/-- Maximal correlation ($\rho$-mixing coefficient) between two sub-$\sigma$-algebras `mA` and
`mB`: $\rho(\mathcal{A}, \mathcal{B}) = \sup \{ |\mathrm{corr}(X, Y)| :
X \in L^2(\mathcal{B}),\, Y \in L^2(\mathcal{A}),\, X \not\equiv 0,\, Y \not\equiv 0 \}$. -/
noncomputable def rhoMixing {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) : ℝ :=
  sSup {r : ℝ | ∃ (X Y : Ω → ℝ), StronglyMeasurable[mB] X ∧ StronglyMeasurable[mA] Y ∧
    MemLp X 2 μ ∧ MemLp Y 2 μ ∧ ¬ (X =ᵐ[μ] 0) ∧ ¬ (Y =ᵐ[μ] 0) ∧
    r = |ProbabilityTheory.pearsonCorr X Y μ|}

/-- Definitional equality for `rhoMixing`. -/
lemma rhoMixing_def {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    rhoMixing mA mB μ =
      sSup {r : ℝ | ∃ (X Y : Ω → ℝ), StronglyMeasurable[mB] X ∧ StronglyMeasurable[mA] Y ∧
        MemLp X 2 μ ∧ MemLp Y 2 μ ∧ ¬ (X =ᵐ[μ] 0) ∧ ¬ (Y =ᵐ[μ] 0) ∧
        r = |ProbabilityTheory.pearsonCorr X Y μ|} := by rfl

/-- The $\psi$-mixing coefficient between two sub-$\sigma$-algebras `mA` and `mB`, valued in
$\mathbb{R}_{\ge 0}^\infty$: $\psi(\mathcal{A}, \mathcal{B}) = \sup \{ |1 -
\mu(A \cap B) / (\mu(A)\mu(B))| : A \in \mathcal{A},\, B \in \mathcal{B},\,
\mu(A), \mu(B) \ne 0 \}$. -/
noncomputable def psiMixing {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) : ℝ≥0∞ :=
  ⨆ (A : Set Ω) (_ : MeasurableSet[mA] A) (_ : μ A ≠ 0)
    (B : Set Ω) (_ : MeasurableSet[mB] B) (_ : μ B ≠ 0),
    ENNReal.ofReal |1 - (μ (A ∩ B)).toReal / ((μ A).toReal * (μ B).toReal)|

/-- Definitional equality for `psiMixing`. -/
lemma psiMixing_def {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    psiMixing mA mB μ =
      ⨆ (A : Set Ω) (_ : MeasurableSet[mA] A) (_ : μ A ≠ 0)
        (B : Set Ω) (_ : MeasurableSet[mB] B) (_ : μ B ≠ 0),
        ENNReal.ofReal |1 - (μ (A ∩ B)).toReal / ((μ A).toReal * (μ B).toReal)| := by rfl

variable {Ω : Type*} {mA mB mA₁ mA₂ mB₁ mB₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma nonempty_rhoMixing_set (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    {r : ℝ | ∃ (X Y : Ω → ℝ), StronglyMeasurable[mB] X ∧ StronglyMeasurable[mA] Y ∧
      MemLp X 2 μ ∧ MemLp Y 2 μ ∧ ¬ (X =ᵐ[μ] 0) ∧ ¬ (Y =ᵐ[μ] 0) ∧
      r = |ProbabilityTheory.pearsonCorr X Y μ|}.Nonempty := by
  have hne1 : ¬ ((fun _ : Ω ↦ (1 : ℝ)) =ᵐ[μ] 0) := fun h ↦ by
    have h0 : ∫ _ : Ω, (1 : ℝ) ∂μ = 0 := by simpa using integral_congr_ae h
    simp at h0
  exact ⟨0, fun _ ↦ 1, fun _ ↦ 1, stronglyMeasurable_const, stronglyMeasurable_const,
    memLp_const 1, memLp_const 1, hne1, hne1, by simp⟩

private lemma bddAbove_rhoMixing_set (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    BddAbove {r : ℝ | ∃ (X Y : Ω → ℝ), StronglyMeasurable[mB] X ∧ StronglyMeasurable[mA] Y ∧
      MemLp X 2 μ ∧ MemLp Y 2 μ ∧ ¬ (X =ᵐ[μ] 0) ∧ ¬ (Y =ᵐ[μ] 0) ∧
      r = |ProbabilityTheory.pearsonCorr X Y μ|} :=
  ⟨1, fun _ ⟨_, _, _, _, hX, hY, _, _, hr⟩ ↦
    hr ▸ ProbabilityTheory.abs_pearsonCorr_le_one hX hY⟩

/-- Pointwise correlation bound $|\mathrm{corr}(X, Y)| \le \rho(\mathcal{A}, \mathcal{B})$ for
$X \in L^2(\mathcal{A})$ and $Y \in L^2(\mathcal{B})$. -/
lemma abs_pearsonCorr_le_rhoMixing [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : StronglyMeasurable[mA] X) (hY : StronglyMeasurable[mB] Y)
    (hX2 : MemLp X 2 μ) (hY2 : MemLp Y 2 μ) :
    |ProbabilityTheory.pearsonCorr X Y μ| ≤ rhoMixing mA mB μ := by
  by_cases hX0 : X =ᵐ[μ] 0
  · have hvar : Var[X; μ] = 0 := by rw [ProbabilityTheory.variance_congr hX0]; simp
    rw [ProbabilityTheory.pearsonCorr_def, hvar, Real.sqrt_zero, zero_mul, div_zero, abs_zero]
    exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
  by_cases hY0 : Y =ᵐ[μ] 0
  · have hvar : Var[Y; μ] = 0 := by rw [ProbabilityTheory.variance_congr hY0]; simp
    rw [ProbabilityTheory.pearsonCorr_def, hvar, Real.sqrt_zero, mul_zero, div_zero, abs_zero]
    exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
  rw [ProbabilityTheory.pearsonCorr_comm, rhoMixing_def]
  exact le_csSup (bddAbove_rhoMixing_set mA mB μ) ⟨Y, X, hY, hX, hY2, hX2, hY0, hX0, rfl⟩

/-- Least-upper-bound characterization of `rhoMixing mA mB μ ≤ c` on a probability space. -/
lemma rhoMixing_le_iff [IsProbabilityMeasure μ] {c : ℝ} :
    rhoMixing mA mB μ ≤ c ↔
      ∀ (X Y : Ω → ℝ), StronglyMeasurable[mA] X → StronglyMeasurable[mB] Y →
        MemLp X 2 μ → MemLp Y 2 μ → |ProbabilityTheory.pearsonCorr X Y μ| ≤ c := by
  rw [rhoMixing_def, csSup_le_iff (bddAbove_rhoMixing_set mA mB μ) (nonempty_rhoMixing_set mA mB μ)]
  constructor
  · intro h X Y hX hY hX2 hY2
    rcases nonempty_rhoMixing_set mA mB μ with ⟨r, hr⟩
    have hr0 : 0 ≤ r := by rcases hr with ⟨_, _, _, _, _, _, _, _, rfl⟩; exact abs_nonneg _
    have hc0 : 0 ≤ c := hr0.trans (h r hr)
    by_cases hX0 : X =ᵐ[μ] 0
    · have hvar : Var[X; μ] = 0 := by rw [ProbabilityTheory.variance_congr hX0]; simp
      rwa [ProbabilityTheory.pearsonCorr_def, hvar, Real.sqrt_zero, zero_mul, div_zero, abs_zero]
    by_cases hY0 : Y =ᵐ[μ] 0
    · have hvar : Var[Y; μ] = 0 := by rw [ProbabilityTheory.variance_congr hY0]; simp
      rwa [ProbabilityTheory.pearsonCorr_def, hvar, Real.sqrt_zero, mul_zero, div_zero, abs_zero]
    rw [ProbabilityTheory.pearsonCorr_comm]; exact h _ ⟨Y, X, hY, hX, hY2, hX2, hY0, hX0, rfl⟩
  · rintro h _ ⟨X, Y, hX, hY, hX2, hY2, _, _, rfl⟩
    rw [ProbabilityTheory.pearsonCorr_comm]; exact h Y X hY hX hY2 hX2

/-- Nonnegativity $0 \le \rho(\mathcal{A}, \mathcal{B})$. -/
theorem rhoMixing_nonneg (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    0 ≤ rhoMixing mA mB μ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Universal upper bound $\rho(\mathcal{A}, \mathcal{B}) \le 1$ on a probability space. -/
theorem rhoMixing_le_one (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : rhoMixing mA mB μ ≤ 1 :=
  rhoMixing_le_iff.mpr fun _ _ _ _ hX2 hY2 ↦ ProbabilityTheory.abs_pearsonCorr_le_one hX2 hY2

/-- Symmetry of maximal correlation:
$\rho(\mathcal{A}, \mathcal{B}) = \rho(\mathcal{B}, \mathcal{A})$. -/
theorem rhoMixing_symm (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    rhoMixing mA mB μ = rhoMixing mB mA μ := by
  rw [rhoMixing_def, rhoMixing_def]; congr 1; ext r
  constructor <;> rintro ⟨X, Y, hX, hY, hX2, hY2, hX0, hY0, rfl⟩ <;>
    exact ⟨Y, X, hY, hX, hY2, hX2, hY0, hX0, by rw [ProbabilityTheory.pearsonCorr_comm]⟩

/-- Monotonicity of `rhoMixing` in both sub-$\sigma$-algebras. -/
theorem rhoMixing_mono [IsProbabilityMeasure μ] (hA : mA₁ ≤ mA₂) (hB : mB₁ ≤ mB₂) :
    rhoMixing mA₁ mB₁ μ ≤ rhoMixing mA₂ mB₂ μ :=
  rhoMixing_le_iff.mpr fun _ _ hX hY hX2 hY2 ↦
    abs_pearsonCorr_le_rhoMixing (hX.mono hA) (hY.mono hB) hX2 hY2

/-- Symmetry of the $\psi$-mixing coefficient:
$\psi(\mathcal{A}, \mathcal{B}) = \psi(\mathcal{B}, \mathcal{A})$. -/
theorem psiMixing_symm (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    psiMixing mA mB μ = psiMixing mB mA μ := by
  rw [psiMixing_def, psiMixing_def]
  refine le_antisymm ?_ ?_ <;>
    refine iSup₂_le fun A hA ↦ iSup_le fun hA0 ↦ iSup₂_le fun B hB ↦ iSup_le fun hB0 ↦ ?_ <;>
    (rw [Set.inter_comm, mul_comm (μ _).toReal];
     exact le_iSup_of_le B <| le_iSup_of_le hB <| le_iSup_of_le hB0 <|
       le_iSup_of_le A <| le_iSup_of_le hA <| le_iSup_of_le hA0 le_rfl)

/-- Monotonicity of `psiMixing` in both sub-$\sigma$-algebras. -/
theorem psiMixing_mono (hA : mA₁ ≤ mA₂) (hB : mB₁ ≤ mB₂) :
    psiMixing mA₁ mB₁ μ ≤ psiMixing mA₂ mB₂ μ := by
  rw [psiMixing_def, psiMixing_def]
  refine iSup₂_le fun A hmA ↦ iSup_le fun hA0 ↦ iSup₂_le fun B hmB ↦ iSup_le fun hB0 ↦ ?_
  exact le_iSup_of_le A <| le_iSup_of_le (hA A hmA) <| le_iSup_of_le hA0 <|
    le_iSup_of_le B <| le_iSup_of_le (hB B hmB) <| le_iSup_of_le hB0 le_rfl

/-- Division-free event covariance inequality for `psiMixing`. -/
lemma ofReal_abs_measureReal_inter_sub_mul_le_psiMixing [IsFiniteMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    ENNReal.ofReal |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ psiMixing mA mB μ * μ A * μ B := by
  by_cases hA0 : μ A = 0
  · simp [Measure.real, hA0, measure_mono_null Set.inter_subset_left hA0]
  by_cases hB0 : μ B = 0
  · simp [Measure.real, hB0, measure_mono_null Set.inter_subset_right hB0]
  have hApos : 0 < (μ A).toReal := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hBpos : 0 < (μ B).toReal := ENNReal.toReal_pos hB0 (measure_ne_top μ B)
  have hABpos : 0 < (μ A).toReal * (μ B).toReal := mul_pos hApos hBpos
  have hpsi : ENNReal.ofReal |1 - (μ (A ∩ B)).toReal / ((μ A).toReal * (μ B).toReal)| ≤
      psiMixing mA mB μ := by
    rw [psiMixing_def]
    exact le_iSup_of_le A <| le_iSup_of_le hA <| le_iSup_of_le hA0 <|
      le_iSup_of_le B <| le_iSup_of_le hB <| le_iSup_of_le hB0 le_rfl
  have hid : |μ.real (A ∩ B) - μ.real A * μ.real B| =
      |1 - (μ (A ∩ B)).toReal / ((μ A).toReal * (μ B).toReal)| *
        ((μ A).toReal * (μ B).toReal) := by
    set p := (μ A).toReal * (μ B).toReal; set q := (μ (A ∩ B)).toReal
    calc |μ.real (A ∩ B) - μ.real A * μ.real B| = |p - q| := abs_sub_comm q p
      _ = |(1 - q / p) * p| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hABpos.ne']
      _ = |1 - q / p| * p := by rw [abs_mul, abs_of_pos hABpos]
  rw [hid, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hApos.le,
    ENNReal.ofReal_toReal (measure_ne_top μ A), ENNReal.ofReal_toReal (measure_ne_top μ B),
    mul_assoc]
  gcongr

/-- Compatibility between `ProbabilityTheory.phiMixing` and the conditional-probability supremum
$\sup \{ |\mathbb{P}(B \mid A) - \mathbb{P}(B)| : A \in \mathcal{A},\, B \in \mathcal{B},\,
\mathbb{P}(A) > 0 \}$. -/
theorem phiMixing_eq_sSup_cond [IsProbabilityMeasure μ] (hmA : mA ≤ mΩ) :
    ProbabilityTheory.phiMixing mA mB μ =
      sSup {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ 0 < μ A ∧ MeasurableSet[mB] B ∧
        r = |(μ[B | A]).toReal - (μ B).toReal|} := by
  rw [ProbabilityTheory.phiMixing_def]; congr 1; ext r
  constructor
  · rintro ⟨A, B, hA, hApos, hB, rfl⟩
    refine ⟨A, B, hA, pos_iff_ne_zero.mpr fun h0 ↦ by simp [Measure.real, h0] at hApos, hB, ?_⟩
    rw [ProbabilityTheory.cond_apply (hmA A hA) μ B, ENNReal.toReal_mul, ENNReal.toReal_inv,
      inv_mul_eq_div]; rfl
  · rintro ⟨A, B, hA, hApos, hB, rfl⟩
    refine ⟨A, B, hA, ENNReal.toReal_pos hApos.ne' (measure_ne_top μ A), hB, ?_⟩
    rw [ProbabilityTheory.cond_apply (hmA A hA) μ B, ENNReal.toReal_mul, ENNReal.toReal_inv,
      inv_mul_eq_div]; rfl

/-- Maximal correlation vanishes if and only if `mA` and `mB` are independent under `μ`. -/
theorem rhoMixing_eq_zero_iff_indep [IsProbabilityMeasure μ] (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    rhoMixing mA mB μ = 0 ↔ ProbabilityTheory.Indep mA mB μ := by
  constructor
  · intro h0; rw [ProbabilityTheory.Indep_iff]; intro A B hA hB
    have hAm := hmA A hA; have hBm := hmB B hB
    let f : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
    let g : Ω → ℝ := B.indicator fun _ ↦ (1 : ℝ)
    have hf2 := memLp_indicator_const 2 hAm.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ A))
    have hg2 := memLp_indicator_const 2 hBm.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ B))
    have hcorr0 : ProbabilityTheory.pearsonCorr f g μ = 0 := abs_nonpos_iff.mp <|
      (abs_pearsonCorr_le_rhoMixing (stronglyMeasurable_const.indicator hA)
        (stronglyMeasurable_const.indicator hB) hf2 hg2).trans_eq h0
    have hcov0 : cov[f, g; μ] = 0 := by
      have heq := abs_covariance_eq_abs_pearsonCorr_mul_sqrt_variance hf2 hg2
      rw [hcorr0, abs_zero, zero_mul, zero_mul] at heq; exact abs_eq_zero.mp heq
    have hmul : (f * g) = (A ∩ B).indicator fun _ ↦ (1 : ℝ) := by
      ext ω; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [f, g, h1, h2]
    rw [ProbabilityTheory.covariance_eq_sub hf2 hg2, hmul,
      integral_indicator_const _ (hAm.inter hBm), integral_indicator_const _ hAm,
      integral_indicator_const _ hBm, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, mul_one, sub_eq_zero] at hcov0
    rw [← ofReal_measureReal (μ := μ) (s := A ∩ B), hcov0, ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal, ofReal_measureReal]
  · intro hindep
    refine le_antisymm (rhoMixing_le_iff.mpr fun X Y hX hY hX2 hY2 ↦ ?_) (rhoMixing_nonneg mA mB μ)
    have hindepXY : X ⟂ᵢ[μ] Y := by
      rw [ProbabilityTheory.IndepFun_iff_Indep]
      exact ProbabilityTheory.indep_of_indep_of_le hindep hX.measurable.comap_le
        hY.measurable.comap_le
    rw [hindepXY.pearsonCorr_eq_zero hX2 hY2, abs_zero]

/-- The $\psi$-mixing coefficient vanishes if and only if `mA` and `mB` are independent
under `μ`. -/
theorem psiMixing_eq_zero_iff_indep [IsProbabilityMeasure μ] :
    psiMixing mA mB μ = 0 ↔ ProbabilityTheory.Indep mA mB μ := by
  rw [ProbabilityTheory.Indep_iff]
  constructor
  · intro h0 A B hA hB
    have hle := ofReal_abs_measureReal_inter_sub_mul_le_psiMixing (μ := μ) hA hB
    rw [h0, zero_mul, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    have heq : μ.real (A ∩ B) = μ.real A * μ.real B := sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    rw [← ofReal_measureReal (μ := μ) (s := A ∩ B), heq, ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal, ofReal_measureReal]
  · intro hindep; rw [psiMixing_def]; simp_rw [ENNReal.iSup_eq_zero]
    intro A hA hA0 B hB hB0
    have hpos : (μ A).toReal * (μ B).toReal ≠ 0 :=
      (mul_pos (ENNReal.toReal_pos hA0 (measure_ne_top μ A))
        (ENNReal.toReal_pos hB0 (measure_ne_top μ B))).ne'
    rw [hindep A B hA hB, ENNReal.toReal_mul, div_self hpos, sub_self, abs_zero,
      ENNReal.ofReal_zero]

end SubSigmaMixing

end Papers.arxiv_2509_08924
