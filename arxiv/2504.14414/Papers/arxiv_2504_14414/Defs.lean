module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "A Smooth Analytical
   Approximation of the Prime Characteristic Function", arXiv:2504.14414 (v1),
   https://arxiv.org/abs/2504.14414v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Data.Nat.Prime.Basic

/-!
# Core Definitions for Semenov's Smooth Prime Characteristic Approximation

This module defines the standing analytical objects from Section 1 (`Definition`, `Examples`, and
`Examples of Kernels`, `main.tex:100-185`) of Stanislav Semenov, *A Smooth Analytical Approximation
of the Prime Characteristic Function* (`arXiv:2504.14414v1`).

## Main declarations

- `Papers.arxiv_2504_14414.unitCube`, `unitIntervalMeasure`, `cubeMeasure`: the integration
  domain `[0, 1]^3` and its normalized product Lebesgue measure.
- `Papers.arxiv_2504_14414.bumpPsi`: the smooth periodic bump `ψ(s) = sin^2(π s)`.
- `Papers.arxiv_2504_14414.xPerturb`, `yPerturb`, `zRatio`, `zZero`: the perturbed numerator
  `n + δ ψ(t)`, denominator `2 + (n - 2) u + δ ψ(v)`, ratio `x(t) / y(u, v)`, and unperturbed
  ratio `n / (2 + (n - 2) u)`.
- `Papers.arxiv_2504_14414.chiPrime`: the discrete prime characteristic function `χ_prime(n)`.
- `Papers.arxiv_2504_14414.IsAdmissibleDensity`, `IsAdmissibleKernel`: standing regularity,
  positivity, normalization, and boundary-limit hypotheses on `φ` and `K`.
- `Papers.arxiv_2504_14414.sineKernel`, `modifiedGaussianKernel`, `singularExpKernel`,
  `singularExpKernelRaw`, `inversePolyKernel`: the four concrete kernels listed in Section 1.3
  (`main.tex:165-181`).
- `Papers.arxiv_2504_14414.smoothPrimeIndicator`: the triple-integral approximation `P(n)`.
-/

namespace Papers.arxiv_2504_14414

open Filter MeasureTheory Set Topology

public section

/-- The unit cube `[0, 1]^3 ⊆ ℝ^3` serving as the integration domain in `P(n)`. -/
@[expose] def unitCube : Set (ℝ × ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- Lebesgue measure restricted to `[0, 1]`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

/-- Normalized product Lebesgue measure on `[0, 1]^3`. -/
noncomputable def cubeMeasure : Measure (ℝ × ℝ × ℝ) :=
  unitIntervalMeasure.prod (unitIntervalMeasure.prod unitIntervalMeasure)

/-- The smooth periodic bump function `ψ(s) = sin^2(π s)`. -/
@[expose] noncomputable def bumpPsi (s : ℝ) : ℝ :=
  (Real.sin (Real.pi * s)) ^ 2

/-- The perturbed numerator `x(t) = n + δ * ψ(t)`. -/
@[expose] noncomputable def xPerturb (n δ t : ℝ) : ℝ :=
  n + δ * bumpPsi t

/-- The perturbed denominator `y(u, v) = 2 + (n - 2) * u + δ * ψ(v)`. -/
@[expose] noncomputable def yPerturb (n δ u v : ℝ) : ℝ :=
  2 + (n - 2) * u + δ * bumpPsi v

/-- The perturbed ratio `z(t, u, v) = x(t) / y(u, v)`. -/
@[expose] noncomputable def zRatio (n δ t u v : ℝ) : ℝ :=
  xPerturb n δ t / yPerturb n δ u v

/-- The unperturbed ratio `z₀(u) = n / (2 + (n - 2) * u)` at `δ = 0`. -/
@[expose] noncomputable def zZero (n u : ℝ) : ℝ :=
  n / (2 + (n - 2) * u)

/-- The discrete prime characteristic function `χ_prime(n)`. -/
@[expose] noncomputable def chiPrime (n : ℕ) : ℝ :=
  if n.Prime then 1 else 0

/-- The uniform probability density `φ ≡ 1` on `[0, 1]^3`. -/
@[expose] def constDensity (_ : ℝ × ℝ × ℝ) : ℝ := 1

/-- Standing admissibility predicate for the density `φ : ℝ^3 → ℝ`: `φ` is `C^∞` on `[0, 1]^3`,
strictly positive on `[0, 1]^3`, and integrates to `1` over `[0, 1]^3`. -/
def IsAdmissibleDensity (φ : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) φ unitCube ∧
    (∀ p ∈ unitCube, 0 < φ p) ∧
    (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, φ (t, u, v)) = 1

/-- Standing admissibility predicate for a kernel family `K ε p z`: for `ε > 0` and `p ≥ 1`,
`K ε p` is `C^∞`, valued in `[0, 1]`, vanishes in the limit `ε → 0⁺` at integers, and converges
to `1` as `ε → 0⁺` away from integers. -/
def IsAdmissibleKernel (K : ℝ → ℕ → ℝ → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ p : ℕ, 1 ≤ p → ContDiff ℝ (⊤ : ℕ∞) (K ε p)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ p : ℕ, 1 ≤ p → ∀ z : ℝ, K ε p z ∈ Icc (0 : ℝ) 1) ∧
    (∀ k : ℤ, ∀ p : ℕ, 1 ≤ p → Tendsto (fun ε ↦ K ε p (k : ℝ)) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ z : ℝ, (∀ k : ℤ, z ≠ (k : ℝ)) → ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun ε ↦ K ε p z) (𝓝[>] 0) (𝓝 1))

/-- The sine kernel `K_{ε, p}(z) = (sin^2(π z) / (sin^2(π z) + ε))^p`. -/
@[expose] noncomputable def sineKernel (ε : ℝ) (p : ℕ) (z : ℝ) : ℝ :=
  ((Real.sin (Real.pi * z)) ^ 2 / ((Real.sin (Real.pi * z)) ^ 2 + ε)) ^ p

/-- The modified Gaussian kernel `K_ε(z) = 1 - exp(-sin^2(π z) / ε)`. -/
@[expose] noncomputable def modifiedGaussianKernel (ε : ℝ) (_ : ℕ) (z : ℝ) : ℝ :=
  1 - Real.exp (-((Real.sin (Real.pi * z)) ^ 2 / ε))

/-- The singular exponential kernel `K_ε(z) = exp(-C / (ε sin^2(π z)))`, extended by `0` on `ℤ`. -/
@[expose] noncomputable def singularExpKernel (C ε : ℝ) (z : ℝ) : ℝ :=
  if Real.sin (Real.pi * z) = 0 then 0
  else Real.exp (-(C / (ε * (Real.sin (Real.pi * z)) ^ 2)))

/-- The unguarded singular exponential formula `exp(-C / (ε sin^2(π z)))` from `main.tex:175`. -/
@[expose] noncomputable def singularExpKernelRaw (C ε z : ℝ) : ℝ :=
  Real.exp (-(C / (ε * (Real.sin (Real.pi * z)) ^ 2)))

/-- The inverse polynomial kernel `1 / (1 + (sin^2(π z) / ε)^p)`. -/
@[expose] noncomputable def inversePolyKernel (ε : ℝ) (p : ℕ) (z : ℝ) : ℝ :=
  1 / (1 + ((Real.sin (Real.pi * z)) ^ 2 / ε) ^ p)

/-- Semenov's triple-integral smooth analytical approximation `P(n)` of `χ_prime(n)`. -/
noncomputable def smoothPrimeIndicator (φ : ℝ × ℝ × ℝ → ℝ) (K : ℝ → ℕ → ℝ → ℝ)
    (δ ε : ℝ) (p : ℕ) (n : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    φ (t, u, v) * K ε p (zRatio n δ t u v)

/-! ### Definitional equations and normalized measure basics -/

theorem unitCube_def :
    unitCube = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := rfl

@[simp]
theorem mem_unitCube_iff {p : ℝ × ℝ × ℝ} :
    p ∈ unitCube ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.2 ∈ Icc (0 : ℝ) 1 := by
  simp [unitCube, Prod.le_def]
  tauto

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Icc (0 : ℝ) 1) := by
  unfold unitIntervalMeasure
  rfl

theorem cubeMeasure_def :
    cubeMeasure = unitIntervalMeasure.prod (unitIntervalMeasure.prod unitIntervalMeasure) := by
  unfold cubeMeasure
  rfl

theorem bumpPsi_eq (s : ℝ) : bumpPsi s = (Real.sin (Real.pi * s)) ^ 2 := rfl

theorem xPerturb_eq (n δ t : ℝ) : xPerturb n δ t = n + δ * bumpPsi t := rfl

theorem yPerturb_eq (n δ u v : ℝ) :
    yPerturb n δ u v = 2 + (n - 2) * u + δ * bumpPsi v := rfl

theorem zRatio_eq (n δ t u v : ℝ) :
    zRatio n δ t u v = xPerturb n δ t / yPerturb n δ u v := rfl

theorem zZero_eq (n u : ℝ) : zZero n u = n / (2 + (n - 2) * u) := rfl

theorem chiPrime_eq (n : ℕ) : chiPrime n = if n.Prime then 1 else 0 := rfl

@[simp]
theorem chiPrime_of_prime {n : ℕ} (hn : n.Prime) : chiPrime n = 1 := by
  simp [chiPrime, hn]

@[simp]
theorem chiPrime_of_not_prime {n : ℕ} (hn : ¬ n.Prime) : chiPrime n = 0 := by
  simp [chiPrime, hn]

@[simp]
theorem constDensity_apply (p : ℝ × ℝ × ℝ) : constDensity p = 1 := rfl

theorem isAdmissibleDensity_iff {φ : ℝ × ℝ × ℝ → ℝ} :
    IsAdmissibleDensity φ ↔
      ContDiffOn ℝ (⊤ : ℕ∞) φ unitCube ∧
        (∀ p ∈ unitCube, 0 < φ p) ∧
        (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, φ (t, u, v)) = 1 := by
  unfold IsAdmissibleDensity
  rfl

theorem isAdmissibleKernel_iff {K : ℝ → ℕ → ℝ → ℝ} :
    IsAdmissibleKernel K ↔
      (∀ ε : ℝ, 0 < ε → ∀ p : ℕ, 1 ≤ p → ContDiff ℝ (⊤ : ℕ∞) (K ε p)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ p : ℕ, 1 ≤ p → ∀ z : ℝ, K ε p z ∈ Icc (0 : ℝ) 1) ∧
        (∀ k : ℤ, ∀ p : ℕ, 1 ≤ p → Tendsto (fun ε ↦ K ε p (k : ℝ)) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ z : ℝ, (∀ k : ℤ, z ≠ (k : ℝ)) → ∀ p : ℕ, 1 ≤ p →
          Tendsto (fun ε ↦ K ε p z) (𝓝[>] 0) (𝓝 1)) := by
  unfold IsAdmissibleKernel
  rfl

theorem sineKernel_eq (ε : ℝ) (p : ℕ) (z : ℝ) :
    sineKernel ε p z =
      ((Real.sin (Real.pi * z)) ^ 2 / ((Real.sin (Real.pi * z)) ^ 2 + ε)) ^ p := rfl

theorem modifiedGaussianKernel_eq (ε : ℝ) (p : ℕ) (z : ℝ) :
    modifiedGaussianKernel ε p z = 1 - Real.exp (-((Real.sin (Real.pi * z)) ^ 2 / ε)) := rfl

theorem singularExpKernel_eq (C ε z : ℝ) :
    singularExpKernel C ε z =
      if Real.sin (Real.pi * z) = 0 then 0
      else Real.exp (-(C / (ε * (Real.sin (Real.pi * z)) ^ 2))) := rfl

theorem singularExpKernelRaw_eq (C ε z : ℝ) :
    singularExpKernelRaw C ε z =
      Real.exp (-(C / (ε * (Real.sin (Real.pi * z)) ^ 2))) := rfl

theorem inversePolyKernel_eq (ε : ℝ) (p : ℕ) (z : ℝ) :
    inversePolyKernel ε p z = 1 / (1 + ((Real.sin (Real.pi * z)) ^ 2 / ε) ^ p) := rfl

theorem smoothPrimeIndicator_eq (φ : ℝ × ℝ × ℝ → ℝ) (K : ℝ → ℕ → ℝ → ℝ)
    (δ ε : ℝ) (p : ℕ) (n : ℝ) :
    smoothPrimeIndicator φ K δ ε p n =
      ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        φ (t, u, v) * K ε p (zRatio n δ t u v) := by
  unfold smoothPrimeIndicator
  rfl

@[simp]
theorem bumpPsi_zero : bumpPsi 0 = 0 := by simp [bumpPsi]

@[simp]
theorem bumpPsi_one : bumpPsi 1 = 0 := by simp [bumpPsi]

@[simp]
theorem unitIntervalMeasure_univ : unitIntervalMeasure univ = 1 := by
  simp [unitIntervalMeasure]

/-- `unitIntervalMeasure` is a finite measure on `ℝ`. -/
instance instIsFiniteMeasureUnitInterval : IsFiniteMeasure unitIntervalMeasure :=
  ⟨by simp⟩

/-- `cubeMeasure` is a finite measure on `ℝ × ℝ × ℝ`. -/
instance instIsFiniteMeasureCube : IsFiniteMeasure cubeMeasure := by
  unfold cubeMeasure
  infer_instance

theorem cubeMeasure_univ : cubeMeasure univ = 1 := by
  simp [cubeMeasure, Measure.prod_apply]

theorem unitIntervalMeasure_real_univ : unitIntervalMeasure.real univ = 1 := by
  simp [Measure.real]

theorem cubeMeasure_real_univ : cubeMeasure.real univ = 1 := by
  simp [Measure.real, cubeMeasure_univ]

end

end Papers.arxiv_2504_14414
