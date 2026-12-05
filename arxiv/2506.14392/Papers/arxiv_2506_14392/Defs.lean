module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Continuous Functions by a Modified Meyer-König and
   Zeller-Type Operator", arXiv:2506.14392, https://arxiv.org/abs/2506.14392. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import PaperLib.Analysis.Convolution.WeightedMollification

/-!
# Core Definitions for the Modified MKZ-GS Operator (`arXiv:2506.14392`)

Defines the canonical function spaces, weights, differential operators, Baskakov/MKZ
transformations, Meyer-König and Zeller (MKZ) operators `M_n^[MKZ]`, MKZ Goodman-Sharma
operators `M_n`, modified MKZ-GS operators `\widetilde{M}_n`, Baskakov operators `B_n`,
Finta's Baskakov-GS operators `V_n`, modified Baskakov-GS operators `\widetilde{V}_n`,
the K-functional `K(f, t)`, and auxiliary sequences `\lambda(n)` and `\theta(n)` from
Gadjev, Parvanov, and Uluchev (`arXiv:2506.14392`).
-/

namespace Papers.arxiv_2506_14392

public section

open Filter MeasureTheory Topology
open scoped ENNReal

/-- Abbreviation for the Banach space `C[0, 1)` of bounded continuous real-valued functions on
`[0, 1)` equipped with the uniform supremum norm. -/
abbrev CB01 : Type := BoundedContinuousFunction (Set.Ico (0 : ℝ) 1) ℝ

/-- Zero-extension of a bounded continuous function on `[0, 1)` to `ℝ`. -/
noncomputable def extendIco (f : CB01) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Ico (0 : ℝ) 1 then f ⟨x, hx⟩ else 0

@[simp]
theorem extendIco_of_mem (f : CB01) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    extendIco f x = f ⟨x, hx⟩ := by
  simp [extendIco, hx]

@[simp]
theorem extendIco_of_not_mem (f : CB01) {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1) :
    extendIco f x = 0 := by
  simp [extendIco, hx]

theorem extendIco_zero : extendIco 0 = fun _ => (0 : ℝ) := by
  ext x
  by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [extendIco, hx]

theorem extendIco_add (f g : CB01) (x : ℝ) :
    extendIco (f + g) x = extendIco f x + extendIco g x := by
  by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [extendIco, hx]

theorem extendIco_sub (f g : CB01) (x : ℝ) :
    extendIco (f - g) x = extendIco f x - extendIco g x := by
  by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [extendIco, hx]

theorem extendIco_smul (c : ℝ) (f : CB01) (x : ℝ) :
    extendIco (c • f) x = c * extendIco f x := by
  by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [extendIco, hx]

theorem extendIco_continuousOn (f : CB01) : ContinuousOn (extendIco f) (Set.Ico (0 : ℝ) 1) := by
  intro x hx
  have hc : ContinuousAt f ⟨x, hx⟩ := f.continuous.continuousAt
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rcases Metric.continuousAt_iff.mp hc ε hε with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun y hy hdist => ?_⟩
  rw [extendIco_of_mem f hx, extendIco_of_mem f hy]
  exact h (x := ⟨y, hy⟩) hdist

theorem abs_extendIco_le (f : CB01) (x : ℝ) : |extendIco f x| ≤ ‖f‖ := by
  by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
  · rw [extendIco_of_mem f hx]
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨x, hx⟩
  · rw [extendIco_of_not_mem f hx, abs_zero]
    exact norm_nonneg f

/-- Essential supremum norm `‖g‖_{L_∞[0, 1)}` of a real function on `[0, 1)`. -/
noncomputable def essSupIco (g : ℝ → ℝ) : ℝ :=
  (eLpNorm g ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1))).toReal

theorem essSupIco_def (g : ℝ → ℝ) :
    essSupIco g = (eLpNorm g ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1))).toReal := by rfl

theorem essSupIco_nonneg (g : ℝ → ℝ) : 0 ≤ essSupIco g := by
  exact ENNReal.toReal_nonneg

/-- Essential supremum norm `‖F‖_{L_∞[0, ∞)}` of a real function on `[0, ∞)`. -/
noncomputable def essSupIci (F : ℝ → ℝ) : ℝ :=
  (eLpNorm F ⊤ (volume.restrict (Set.Ici (0 : ℝ)))).toReal

theorem essSupIci_def (F : ℝ → ℝ) :
    essSupIci F = (eLpNorm F ⊤ (volume.restrict (Set.Ici (0 : ℝ)))).toReal := by rfl

theorem essSupIci_nonneg (F : ℝ → ℝ) : 0 ≤ essSupIci F := by
  exact ENNReal.toReal_nonneg

/-- Uniform supremum norm `‖g‖_{[0, 1)}` of a real function on `[0, 1)`. -/
noncomputable def supNormIco (g : ℝ → ℝ) : ℝ :=
  ⨆ x : Set.Ico (0 : ℝ) 1, |g x.1|

theorem supNormIco_def (g : ℝ → ℝ) :
    supNormIco g = ⨆ x : Set.Ico (0 : ℝ) 1, |g x.1| := by rfl

/-- Uniform supremum norm `‖F‖_{[0, ∞)}` of a real function on `[0, ∞)`. -/
noncomputable def supNormIci (F : ℝ → ℝ) : ℝ :=
  ⨆ x : Set.Ici (0 : ℝ), |F x.1|

theorem supNormIci_def (F : ℝ → ℝ) :
    supNormIci F = ⨆ x : Set.Ici (0 : ℝ), |F x.1| := by rfl

/-- Weight function `\varphi(x) = x(1 - x)^2` associated with MKZ-type operators. -/
def phiWeight (x : ℝ) : ℝ := x * (1 - x) ^ 2

@[simp]
theorem phiWeight_apply (x : ℝ) : phiWeight x = x * (1 - x) ^ 2 := by rfl

/-- Weight function `\psi(\x) = \x(1 + \x)` associated with Baskakov-type operators. -/
def psiWeight (x : ℝ) : ℝ := x * (1 + x)

@[simp]
theorem psiWeight_apply (x : ℝ) : psiWeight x = x * (1 + x) := by rfl

/-- Weight function `\w(\x) = (1 + \x)^{-1}` on `[0, ∞)`. -/
noncomputable def weightW (x : ℝ) : ℝ := (1 + x)⁻¹

@[simp]
theorem weightW_apply (x : ℝ) : weightW x = (1 + x)⁻¹ := by rfl

/-- Second-order weighted differential operator `\widetilde{D} f(x) = \varphi(x) f''(x)`
(eq. (1.4)). -/
noncomputable def wD (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  phiWeight x * deriv (deriv f) x

@[simp]
theorem wD_apply (f : ℝ → ℝ) (x : ℝ) : wD f x = phiWeight x * deriv (deriv f) x := by rfl

/-- Second-order weighted differential operator `\widetilde{\mathcal{D}} F(\x) = \psi(\x) F''(\x)`
on `[0, ∞)`. -/
noncomputable def wcD (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  psiWeight x * deriv (deriv F) x

@[simp]
theorem wcD_apply (F : ℝ → ℝ) (x : ℝ) : wcD F x = psiWeight x * deriv (deriv F) x := by rfl

/-- Change of variables `\sigma : [0, 1) → [0, ∞)` given by `\sigma(x) = x / (1 - x)`. -/
noncomputable def sigmaMap (x : ℝ) : ℝ := x / (1 - x)

@[simp]
theorem sigmaMap_apply (x : ℝ) : sigmaMap x = x / (1 - x) := by rfl

/-- Inverse change of variables `\sigma^{-1} : [0, ∞) → [0, 1)` given by
`\sigma^{-1}(\x) = \x / (1 + \x)`. -/
noncomputable def sigmaInv (x : ℝ) : ℝ := x / (1 + x)

@[simp]
theorem sigmaInv_apply (x : ℝ) : sigmaInv x = x / (1 + x) := by rfl

/-- Operator `\mathcal{T}` transforming `F : [0, ∞) → ℝ` into `f : [0, 1) → ℝ` (eq. (2.1)):
`(\mathcal{T} F)(x) = (1 - x) F(x / (1 - x))`. -/
noncomputable def transformT (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - x) * F (sigmaMap x)

@[simp]
theorem transformT_apply (F : ℝ → ℝ) (x : ℝ) :
    transformT F x = (1 - x) * F (x / (1 - x)) := by rfl

/-- Inverse operator `\mathcal{T}^{-1}` transforming `f : [0, 1) → ℝ` into `F : [0, ∞) → ℝ`
(eq. (2.2)): `(\mathcal{T}^{-1} f)(\x) = (1 + \x) f(\x / (1 + \x))`. -/
noncomputable def transformTInv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + x) * f (sigmaInv x)

@[simp]
theorem transformTInv_apply (f : ℝ → ℝ) (x : ℝ) :
    transformTInv f x = (1 + x) * f (x / (1 + x)) := by rfl

/-- Weighted Sobolev space `W^2(\varphi)[0, 1)`: functions `g` continuous on `[0, 1)` with
`g, g' ∈ AC_loc(0, 1)` and `\widetilde{D} g ∈ L_∞[0, 1)`. -/
def InW2Phi (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Ico (0 : ℝ) 1) ∧
    LocallyAbsolutelyContinuousOn g (Set.Ioo (0 : ℝ) 1) ∧
    LocallyAbsolutelyContinuousOn (deriv g) (Set.Ioo (0 : ℝ) 1) ∧
    MemLp (wD g) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1))

theorem inW2Phi_iff (g : ℝ → ℝ) :
    InW2Phi g ↔
      ContinuousOn g (Set.Ico (0 : ℝ) 1) ∧
      LocallyAbsolutelyContinuousOn g (Set.Ioo (0 : ℝ) 1) ∧
      LocallyAbsolutelyContinuousOn (deriv g) (Set.Ioo (0 : ℝ) 1) ∧
      MemLp (wD g) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) := by rfl

/-- Subspace `W^2_0(\varphi)[0, 1)` of functions `g ∈ W^2(\varphi)[0, 1)` satisfying the
boundary condition `\lim_{x → 0^+} \widetilde{D} g(x) = 0`. -/
def InW2PhiZero (g : ℝ → ℝ) : Prop :=
  InW2Phi g ∧ Tendsto (wD g) (𝓝[>] (0 : ℝ)) (𝓝 0)

theorem inW2PhiZero_iff (g : ℝ → ℝ) :
    InW2PhiZero g ↔ InW2Phi g ∧ Tendsto (wD g) (𝓝[>] (0 : ℝ)) (𝓝 0) := by rfl

/-- Weighted Sobolev space `W^2(\w \psi)[0, ∞)`: functions `F` continuous on `[0, ∞)` with
`F, F' ∈ AC_loc(0, ∞)` and `\w \widetilde{\mathcal{D}} F ∈ L_∞[0, ∞)`. -/
def InW2WPsi (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Set.Ici (0 : ℝ)) ∧
    LocallyAbsolutelyContinuousOn F (Set.Ioi (0 : ℝ)) ∧
    LocallyAbsolutelyContinuousOn (deriv F) (Set.Ioi (0 : ℝ)) ∧
    MemLp (fun x => weightW x * wcD F x) ⊤ (volume.restrict (Set.Ici (0 : ℝ)))

theorem inW2WPsi_iff (F : ℝ → ℝ) :
    InW2WPsi F ↔
      ContinuousOn F (Set.Ici (0 : ℝ)) ∧
      LocallyAbsolutelyContinuousOn F (Set.Ioi (0 : ℝ)) ∧
      LocallyAbsolutelyContinuousOn (deriv F) (Set.Ioi (0 : ℝ)) ∧
      MemLp (fun x => weightW x * wcD F x) ⊤ (volume.restrict (Set.Ici (0 : ℝ))) := by rfl

/-- The K-functional `K(f, t)` for `f ∈ C[0, 1)` and `t > 0` (eq. (1.6)):
`K(f, t) = inf { ‖f - g‖ + t ‖\widetilde{D}^2 g‖ : g ∈ W^2_0(\varphi)[0, 1),
\widetilde{D} g ∈ W^2(\varphi)[0, 1) }`. Since `f` is bounded on `[0, 1)`, any `g` with
finite `‖f - g‖` is bounded and continuous on `[0, 1)`, i.e. lies in `CB01`. -/
noncomputable def kFunctional (f : CB01) (t : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ g : CB01,
    InW2PhiZero (extendIco g) ∧ InW2Phi (wD (extendIco g)) ∧
    r = ‖f - g‖ + t * essSupIco (wD (wD (extendIco g))) }

theorem kFunctional_def (f : CB01) (t : ℝ) :
    kFunctional f t =
      sInf { r : ℝ | ∃ g : CB01,
        InW2PhiZero (extendIco g) ∧ InW2Phi (wD (extendIco g)) ∧
        r = ‖f - g‖ + t * essSupIco (wD (wD (extendIco g))) } := by rfl

/-- MKZ basis function `P_{n,k}(x) = \binom{n+k}{k} x^k (1 - x)^{n+1}` (eq. (1.1)). -/
def mkzBasis (n k : ℕ) (x : ℝ) : ℝ :=
  ((n + k).choose k : ℝ) * x ^ k * (1 - x) ^ (n + 1)

@[simp]
theorem mkzBasis_apply (n k : ℕ) (x : ℝ) :
    mkzBasis n k x = ((n + k).choose k : ℝ) * x ^ k * (1 - x) ^ (n + 1) := by rfl

/-- Classical Meyer-König and Zeller operator `M_n^{[MKZ]}(f, x)` (eq. (1.1)). -/
noncomputable def mkzOp (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, f ((k : ℝ) / ((k : ℝ) + (n : ℝ))) * mkzBasis n k x

theorem mkzOp_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    mkzOp n f x = ∑' k : ℕ, f ((k : ℝ) / ((k : ℝ) + (n : ℝ))) * mkzBasis n k x := by rfl

/-- Durrmeyer coefficient `u_{n,k}(f)` for the MKZ-GS operator (eq. (1.3)):
`u_{n,0}(f) = f(0)`, and for `k ≥ 1`,
`u_{n,k}(f) = n ∫_0^1 \binom{n+k-1}{k-1} t^{k-1} (1 - t)^{n-1} f(t) dt`,
which equals `n ∫_0^1 P_{n,k-1}(t) (1 - t)^{-2} f(t) dt` for `n ≥ 1`. -/
noncomputable def mkzDurrmeyerCoeff (n k : ℕ) (f : ℝ → ℝ) : ℝ :=
  if k = 0 then f 0
  else (n : ℝ) * ∫ t in (0 : ℝ)..1,
    ((n + (k - 1)).choose (k - 1) : ℝ) * t ^ (k - 1) * (1 - t) ^ (n - 1) * f t

@[simp]
theorem mkzDurrmeyerCoeff_zero (n : ℕ) (f : ℝ → ℝ) :
    mkzDurrmeyerCoeff n 0 f = f 0 := by
  simp [mkzDurrmeyerCoeff]

theorem mkzDurrmeyerCoeff_succ (n k : ℕ) (f : ℝ → ℝ) :
    mkzDurrmeyerCoeff n (k + 1) f =
      (n : ℝ) * ∫ t in (0 : ℝ)..1,
        ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t := by
  simp [mkzDurrmeyerCoeff]

/-- Goodman-Sharma modification of the MKZ operator `M_n(f, x)` (eq. (1.3)). -/
noncomputable def mkzGSOp (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, mkzDurrmeyerCoeff n k f * mkzBasis n k x

theorem mkzGSOp_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    mkzGSOp n f x = ∑' k : ℕ, mkzDurrmeyerCoeff n k f * mkzBasis n k x := by rfl

/-- Modified MKZ basis function
`\widetilde{P}_{n,k}(x) = P_{n,k}(x) - (1/n) \widetilde{D} P_{n,k}(x)` (eq. (1.5)). -/
noncomputable def modMKZBasis (n k : ℕ) (x : ℝ) : ℝ :=
  mkzBasis n k x - (n : ℝ)⁻¹ * wD (mkzBasis n k) x

@[simp]
theorem modMKZBasis_apply (n k : ℕ) (x : ℝ) :
    modMKZBasis n k x = mkzBasis n k x - (n : ℝ)⁻¹ * wD (mkzBasis n k) x := by rfl

/-- Modified MKZ-GS operator `\widetilde{M}_n(f, x)` (eq. (1.5)). -/
noncomputable def modMKZGSOp (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, mkzDurrmeyerCoeff n k f * modMKZBasis n k x

theorem modMKZGSOp_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    modMKZGSOp n f x = ∑' k : ℕ, mkzDurrmeyerCoeff n k f * modMKZBasis n k x := by rfl

/-- Baskakov basis function `\mathcal{P}_{n,k}(\x) = \binom{n+k-1}{k} \x^k (1 + \x)^{-(n+k)}`
(eq. (2.6)). -/
noncomputable def baskakovBasis (n k : ℕ) (x : ℝ) : ℝ :=
  ((n + k - 1).choose k : ℝ) * x ^ k * (1 + x) ^ (-(n + k : ℤ))

@[simp]
theorem baskakovBasis_apply (n k : ℕ) (x : ℝ) :
    baskakovBasis n k x = ((n + k - 1).choose k : ℝ) * x ^ k * (1 + x) ^ (-(n + k : ℤ)) := by rfl

/-- Classical Baskakov operator `\mathcal{B}_n(F, \x)` (eq. (2.6)). -/
noncomputable def baskakovOp (n : ℕ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, F ((k : ℝ) / (n : ℝ)) * baskakovBasis n k x

theorem baskakovOp_def (n : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    baskakovOp n F x = ∑' k : ℕ, F ((k : ℝ) / (n : ℝ)) * baskakovBasis n k x := by rfl

/-- Coefficient `v_{n,k}(F)` for Finta's Baskakov-GS operator (eq. (2.8)):
`v_{n,0}(F) = F(0)`, and for `k ≥ 1`,
`v_{n,k}(F) = (n + 1) ∫_0^∞ \mathcal{P}_{n+2, k-1}(t) F(t) dt`. -/
noncomputable def baskakovGSCoeff (n k : ℕ) (F : ℝ → ℝ) : ℝ :=
  if k = 0 then F 0
  else ((n : ℝ) + 1) * ∫ t in Set.Ioi (0 : ℝ), baskakovBasis (n + 2) (k - 1) t * F t

@[simp]
theorem baskakovGSCoeff_zero (n : ℕ) (F : ℝ → ℝ) :
    baskakovGSCoeff n 0 F = F 0 := by
  simp [baskakovGSCoeff]

theorem baskakovGSCoeff_succ (n k : ℕ) (F : ℝ → ℝ) :
    baskakovGSCoeff n (k + 1) F =
      ((n : ℝ) + 1) * ∫ t in Set.Ioi (0 : ℝ), baskakovBasis (n + 2) k t * F t := by
  simp [baskakovGSCoeff]

/-- Finta's Goodman-Sharma modification of the Baskakov operator `V_n(F, \x)` (eq. (2.8)). -/
noncomputable def baskakovGSOp (n : ℕ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, baskakovGSCoeff n k F * baskakovBasis n k x

theorem baskakovGSOp_def (n : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    baskakovGSOp n F x = ∑' k : ℕ, baskakovGSCoeff n k F * baskakovBasis n k x := by rfl

/-- Modified Baskakov basis function
`\widetilde{\mathcal{P}}_{n,k}(\x) = \mathcal{P}_{n,k}(\x) - (1/n) \widetilde{\mathcal{D}}
\mathcal{P}_{n,k}(\x)` (eq. (2.10)). -/
noncomputable def modBaskakovBasis (n k : ℕ) (x : ℝ) : ℝ :=
  baskakovBasis n k x - (n : ℝ)⁻¹ * wcD (baskakovBasis n k) x

@[simp]
theorem modBaskakovBasis_apply (n k : ℕ) (x : ℝ) :
    modBaskakovBasis n k x = baskakovBasis n k x - (n : ℝ)⁻¹ * wcD (baskakovBasis n k) x := by rfl

/-- Modified Baskakov-GS operator `\widetilde{V}_n(F, \x)` (eq. (2.10)). -/
noncomputable def modBaskakovGSOp (n : ℕ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, baskakovGSCoeff n k F * modBaskakovBasis n k x

theorem modBaskakovGSOp_def (n : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    modBaskakovGSOp n F x = ∑' k : ℕ, baskakovGSCoeff n k F * modBaskakovBasis n k x := by rfl

/-- Central moment `\mu_{n,j}(\x) = \sum_{k=0}^∞ (k/n - \x)^j \mathcal{P}_{n,k}(\x)` of the
Baskakov operator (Section 4). -/
noncomputable def baskakovMoment (n j : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) / (n : ℝ) - x) ^ j * baskakovBasis n k x

theorem baskakovMoment_def (n j : ℕ) (x : ℝ) :
    baskakovMoment n j x = ∑' k : ℕ, ((k : ℝ) / (n : ℝ) - x) ^ j * baskakovBasis n k x := by rfl

/-- Auxiliary rational function `T_{n,k}(\x)` relating `\widetilde{\mathcal{D}} \mathcal{P}_{n,k}`
and `\mathcal{P}_{n,k}` (eq. (4.3)). -/
noncomputable def baskakovT (n k : ℕ) (x : ℝ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1) * ((1 + x) / x) - 2 * (k : ℝ) * ((n : ℝ) + (k : ℝ)) +
    ((n : ℝ) + (k : ℝ)) * ((n : ℝ) + (k : ℝ) + 1) * (x / (1 + x))

@[simp]
theorem baskakovT_apply (n k : ℕ) (x : ℝ) :
    baskakovT n k x =
      (k : ℝ) * ((k : ℝ) - 1) * ((1 + x) / x) - 2 * (k : ℝ) * ((n : ℝ) + (k : ℝ)) +
        ((n : ℝ) + (k : ℝ)) * ((n : ℝ) + (k : ℝ) + 1) * (x / (1 + x)) := by rfl

/-- Auxiliary sum `\Phi_n(\alpha) = \sum_{k=0}^∞ (\alpha - (1/n) T_{n,k}(\x))^2
\mathcal{P}_{n,k}(\x)` (Proposition 4.1(b)). -/
noncomputable def baskakovPhi (n : ℕ) (α x : ℝ) : ℝ :=
  ∑' k : ℕ, (α - (n : ℝ)⁻¹ * baskakovT n k x) ^ 2 * baskakovBasis n k x

theorem baskakovPhi_def (n : ℕ) (α x : ℝ) :
    baskakovPhi n α x = ∑' k : ℕ, (α - (n : ℝ)⁻¹ * baskakovT n k x) ^ 2 * baskakovBasis n k x := by
  rfl

/-- Sequence `\lambda(n) = \sum_{k=n}^∞ 1 / (k (k + 1)^2)` from Lemma 6.1. -/
noncomputable def lambdaSeq (n : ℕ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / (((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1) ^ 2)

theorem lambdaSeq_def (n : ℕ) :
    lambdaSeq n = ∑' k : ℕ, (1 : ℝ) / (((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1) ^ 2) := by rfl

/-- Sequence `\theta(n) = \sum_{k=n}^∞ 1 / (k^2 (k + 1)^2)` from Lemma 6.1. -/
noncomputable def thetaSeq (n : ℕ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / (((k + n : ℕ) : ℝ) ^ 2 * (((k + n : ℕ) : ℝ) + 1) ^ 2)

theorem thetaSeq_def (n : ℕ) :
    thetaSeq n = ∑' k : ℕ, (1 : ℝ) / (((k + n : ℕ) : ℝ) ^ 2 * (((k + n : ℕ) : ℝ) + 1) ^ 2) := by
  rfl

end

end Papers.arxiv_2506_14392
