module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "Parametric General
   Fractional Calculus: Nonlocal Operators Acting on Function with Respect to Another Function",
   arXiv:2509.12218 (v1), https://arxiv.org/abs/2509.12218, DOI:
   https://doi.org/10.1007/s40314-024-02725-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12218.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Economic Interpretation of Parametric GF Derivatives

Formalizes Section 5 of Vasily E. Tarasov, *Parametric General Fractional Calculus: Nonlocal
Operators Acting on Function with Respect to Another Function* (`arXiv:2509.12218v1`,
Computational and Applied Mathematics 43 (2024) 183):

- Definition 8: standard parametric marginal value
  $MY_X(t) = (dY/dt)/(dX/dt)$ and its chain-rule equivalence with $dY/dX$.
- Definition 9: Caputo parametric fractional marginal value
  $MY_X(\alpha, t) = (D^\alpha_{X(t)} Y)(t)$ (built on canonical
  `MeasureTheory.psiCaputoDeriv`), its reduction to the standard Caputo derivative at $X(t) = t$,
  its power rule, its self-evaluation $MX_X(\alpha, t)$,
  and the normalized fractional marginal value $MY^*_X(\alpha, t)$ with
  $MX^*_X(\alpha, t) = 1$.
- General fractional marginal values $MY_X(K, t)$ and $MY^*_X(K, t)$, their exact specialization
  to $MY_X(\alpha, t)$ and $MY^*_X(\alpha, t)$
  at $K = h_{1-\alpha}$ and $a = 0$, and general fractional elasticity
  $E_{(K)}(Y(t); X(t)) = (D^{(K),*}_{a+, \ln X(t)} \ln Y)(t)$.

## Main declarations

- `Papers.arxiv_2509_12218.standardMarginalValue`,
  `Papers.arxiv_2509_12218.standardMarginalValue_comp`
- `Papers.arxiv_2509_12218.fractionalMarginalValue`,
  `Papers.arxiv_2509_12218.fractionalMarginalValue_power_rule`,
  `Papers.arxiv_2509_12218.fractionalMarginalValue_self`,
  `Papers.arxiv_2509_12218.normalizedFractionalMarginalValue`,
  `Papers.arxiv_2509_12218.normalizedFractionalMarginalValue_self`
- `Papers.arxiv_2509_12218.gfMarginalValue`,
  `Papers.arxiv_2509_12218.normalizedGFMarginalValue`,
  `Papers.arxiv_2509_12218.gfMarginalValue_powerKernel`,
  `Papers.arxiv_2509_12218.normalizedGFMarginalValue_powerKernel`,
  `Papers.arxiv_2509_12218.gfElasticity`

## Source correspondence

* `arXiv:2509.12218v1`:
  - Section 5, Definition 8: `standardMarginalValue`, `standardMarginalValue_comp`.
  - Section 5, Definition 9: `fractionalMarginalValue`, `fractionalMarginalValue_id`,
    `fractionalMarginalValue_power_rule`, `fractionalMarginalValue_self`,
    `fractionalMarginalValue_sub_const_self`, `normalizedFractionalMarginalValue`,
    `normalizedFractionalMarginalValue_self`.
  - Section 5: `gfMarginalValue`, `normalizedGFMarginalValue`, `gfMarginalValue_powerKernel`,
    `normalizedGFMarginalValue_powerKernel`, `gfElasticity`, `isPsiScale_log_comp`.
-/

public section

open Filter Set MeasureTheory PaperLib.MeasureTheory
open scoped Topology

namespace Papers.arxiv_2509_12218

/-! ### Definition 8: Standard Parametric Marginal Value -/

section StandardMarginalValue

/-- Standard parametric marginal value of an indicator $Y(t)$ with respect to a factor $X(t)$
(Definition 8): $MY_X(t) = (dY(t)/dt) / (dX(t)/dt)$. -/
noncomputable def standardMarginalValue (X Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv Y t / deriv X t

lemma standardMarginalValue_def (X Y : ℝ → ℝ) :
    standardMarginalValue X Y = fun t ↦ deriv Y t / deriv X t := by
  ext t; rw [standardMarginalValue]

@[simp, grind =] theorem standardMarginalValue_apply (X Y : ℝ → ℝ) (t : ℝ) :
    standardMarginalValue X Y t = deriv Y t / deriv X t := by
  rw [standardMarginalValue]

/-- Chain-rule equivalence (`\label{New-1}`, L1600–1609): when $Y(t) = F(X(t))$
with $F$ differentiable at $X(t)$, $X$ differentiable at $t$, and $X'(t) \ne 0$, the parametric
marginal value coincides with $F'(X(t))$. -/
theorem standardMarginalValue_comp {X F : ℝ → ℝ} {t : ℝ}
    (hX : DifferentiableAt ℝ X t) (hX' : deriv X t ≠ 0) (hF : DifferentiableAt ℝ F (X t)) :
    standardMarginalValue X (F ∘ X) t = deriv F (X t) := by
  rw [standardMarginalValue_apply, (hF.hasDerivAt.comp t hX.hasDerivAt).deriv]
  field_simp [hX']

end StandardMarginalValue

/-! ### Definition 9: Fractional Marginal Value and Normalization -/

section FractionalMarginalValue

/-- Caputo parametric fractional marginal value of order $\alpha \ge 0$
(Definition 9, using `\label{EQ12C-1}`):
$MY_X(\alpha, t) = (D^{\alpha}_{X(t)} Y)(t)$ via canonical `MeasureTheory.psiCaputoDeriv`. -/
noncomputable def fractionalMarginalValue (α : ℝ) (X Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  psiCaputoDeriv α 0 X Y t

lemma fractionalMarginalValue_def (α : ℝ) (X Y : ℝ → ℝ) :
    fractionalMarginalValue α X Y = psiCaputoDeriv α 0 X Y := by
  ext t; rw [fractionalMarginalValue]

@[simp, grind =] theorem fractionalMarginalValue_apply (α : ℝ) (X Y : ℝ → ℝ) (t : ℝ) :
    fractionalMarginalValue α X Y t = psiCaputoDeriv α 0 X Y t := by
  rw [fractionalMarginalValue]

/-- Reduction to the classical Caputo derivative when $X(t) = t$ (L1656–1660). -/
theorem fractionalMarginalValue_id {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (Y : ℝ → ℝ) (t : ℝ) :
    fractionalMarginalValue α id Y t = caputoDeriv α 0 Y t := by
  rw [fractionalMarginalValue_apply, psiCaputoDeriv_id hα0 hα1]

/-- Power rule for the Caputo parametric derivative (`\label{EQ12C-2}`, L1661–1667):
for $0 < \alpha < 1$, $\beta > 0$ (in particular $\beta > \alpha$),
$X \in \mathrm{IsPsiScale}(0, b)$, and $t \in (0, b]$,
$D^\alpha_{X(t)} ((X(\cdot) - X(0))^\beta)(t) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta - \alpha + 1)} (X(t) - X(0))^{\beta - \alpha}$. -/
theorem fractionalMarginalValue_power_rule {α β b t : ℝ} {X : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hX : IsPsiScale X 0 b) (ht : t ∈ Ioc 0 b) :
    fractionalMarginalValue α X (fun τ ↦ (X τ - X 0) ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (β - α + 1) * (X t - X 0) ^ (β - α) := by
  rw [fractionalMarginalValue_apply, psiCaputoDeriv_of_mem_Ioo_zero_one hα0 hα1]
  have hcongr : psiRiemannLiouvilleIntegral X (1 - α) 0
      (psiDeriv X (fun τ ↦ (X τ - X 0) ^ β)) t =
      psiRiemannLiouvilleIntegral X (1 - α) 0 (fun τ ↦ β • (X τ - X 0) ^ (β - 1)) t := by
    refine psiRiemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
    have hτ_oo : τ ∈ Ioo 0 b := ⟨hτ.1, hτ.2.trans_le ht.2⟩
    have hpos : 0 < X τ - X 0 :=
      sub_pos.mpr (hX.strictMonoOn ⟨le_rfl, hX.lt.le⟩ (Ioo_subset_Icc_self hτ_oo) hτ.1)
    have hX' : HasDerivAt X (deriv X τ) τ := hX.hasDerivAt_of_mem_Ioo hτ_oo
    have hd : HasDerivAt (fun s ↦ (X s - X 0) ^ β)
        (β * (X τ - X 0) ^ (β - 1) * deriv X τ) τ := by
      have hsub : HasDerivAt (fun s ↦ X s - X 0) (deriv X τ) τ := hX'.sub_const (X 0)
      simpa [mul_assoc, mul_comm, mul_left_comm] using hsub.rpow_const (Or.inl hpos.ne')
    have hXpos : deriv X τ ≠ 0 := (hX.deriv_pos τ (Ioo_subset_Icc_self hτ_oo)).ne'
    rw [psiDeriv_def, hd.deriv, smul_eq_mul, smul_eq_mul]
    field_simp [hXpos]
  rw [hcongr, psiRiemannLiouvilleIntegral_const_smul,
    psiRiemannLiouvilleIntegral_sub_rpow hX (by linarith) hβ ht, smul_eq_mul]
  have hG : Real.Gamma (β + 1) = β * Real.Gamma β := Real.Gamma_add_one hβ.ne'
  have h1 : 1 - α + β = β - α + 1 := by ring
  have h2 : β - α + 1 - 1 = β - α := by ring
  rw [hG, h1, h2]
  ring

/-- Self fractional marginal value (`\label{EQ12C-15-1}`, L1683–1687):
for $0 < \alpha < 1$, $X \in \mathrm{IsPsiScale}(0, b)$, and $t \in (0, b]$,
$MX_X(\alpha, t) = \frac{1}{\Gamma(2 - \alpha)} (X(t) - X(0))^{1 - \alpha}$. -/
theorem fractionalMarginalValue_self {α b t : ℝ} {X : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hX : IsPsiScale X 0 b) (ht : t ∈ Ioc 0 b) :
    fractionalMarginalValue α X X t = (X t - X 0) ^ (1 - α) / Real.Gamma (2 - α) := by
  rw [fractionalMarginalValue_apply, psiCaputoDeriv_of_mem_Ioo_zero_one hα0 hα1]
  have hcongr : psiRiemannLiouvilleIntegral X (1 - α) 0 (psiDeriv X X) t =
      psiRiemannLiouvilleIntegral X (1 - α) 0 (fun _ ↦ (1 : ℝ)) t := by
    refine psiRiemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
    have hτ_cc : τ ∈ Icc 0 b := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
    rw [psiDeriv_def, smul_eq_mul, inv_mul_cancel₀ (hX.deriv_pos τ hτ_cc).ne']
  rw [hcongr, psiRiemannLiouvilleIntegral_const hX (by linarith) (Ioc_subset_Icc_self ht) (1 : ℝ),
    smul_eq_mul, mul_one]
  congr 2
  ring

/-- Variant of `\label{EQ12C-15-1}` for $Y(t) = X(t) - X(0)$ (L1683). -/
theorem fractionalMarginalValue_sub_const_self {α b t : ℝ} {X : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hX : IsPsiScale X 0 b) (ht : t ∈ Ioc 0 b) :
    fractionalMarginalValue α X (fun τ ↦ X τ - X 0) t =
      (X t - X 0) ^ (1 - α) / Real.Gamma (2 - α) := by
  have h := fractionalMarginalValue_power_rule hα0 hα1 (β := 1) (by norm_num) hX ht
  have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have h2 : (1 : ℝ) - α + 1 = 2 - α := by ring
  rw [hG2, h2] at h
  simpa [div_eq_mul_inv, mul_comm] using h

/-- Normalized fractional marginal value (`\label{EQ12C-15-2}`, L1688–1693):
$MY^*_X(\alpha, t) = (D^\alpha_{X(t)} Y)(t) / (D^\alpha_{X(t)} X)(t)$. -/
noncomputable def normalizedFractionalMarginalValue (α : ℝ) (X Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  fractionalMarginalValue α X Y t / fractionalMarginalValue α X X t

lemma normalizedFractionalMarginalValue_def (α : ℝ) (X Y : ℝ → ℝ) :
    normalizedFractionalMarginalValue α X Y =
      fun t ↦ fractionalMarginalValue α X Y t / fractionalMarginalValue α X X t := by
  ext t; rw [normalizedFractionalMarginalValue]

@[simp, grind =] theorem normalizedFractionalMarginalValue_apply (α : ℝ) (X Y : ℝ → ℝ) (t : ℝ) :
    normalizedFractionalMarginalValue α X Y t =
      fractionalMarginalValue α X Y t / fractionalMarginalValue α X X t := by
  rw [normalizedFractionalMarginalValue]

/-- Normalization property $MX^*_X(\alpha, t) = 1$ (L1688–1693) for $0 < \alpha < 1$,
$X \in \mathrm{IsPsiScale}(0, b)$, and $t \in (0, b]$. -/
theorem normalizedFractionalMarginalValue_self {α b t : ℝ} {X : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hX : IsPsiScale X 0 b) (ht : t ∈ Ioc 0 b) :
    normalizedFractionalMarginalValue α X X t = 1 := by
  rw [normalizedFractionalMarginalValue_apply, fractionalMarginalValue_self hα0 hα1 hX ht]
  have hXpos : 0 < X t - X 0 :=
    sub_pos.mpr (hX.strictMonoOn ⟨le_rfl, hX.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1)
  have hden : (X t - X 0) ^ (1 - α) / Real.Gamma (2 - α) ≠ 0 :=
    (div_pos (Real.rpow_pos_of_pos hXpos _) (Real.Gamma_pos_of_pos (by linarith))).ne'
  exact div_self hden

end FractionalMarginalValue

/-! ### General Fractional Marginal Values and GF Elasticity -/

section GFMarginalValueAndElasticity

/-- General fractional marginal value (`\label{EQ12C-15GF1}`, L1698–1701):
$MY_X(K, t) = (D^{(K),*}_{a+, X(t)} Y)(t)$. -/
noncomputable def gfMarginalValue (K : ℝ → ℝ) (a : ℝ) (X Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  paramLeftGFDCaputo K a X Y t

lemma gfMarginalValue_def (K : ℝ → ℝ) (a : ℝ) (X Y : ℝ → ℝ) :
    gfMarginalValue K a X Y = paramLeftGFDCaputo K a X Y := by
  ext t; rw [gfMarginalValue]

@[simp, grind =] theorem gfMarginalValue_apply (K : ℝ → ℝ) (a : ℝ) (X Y : ℝ → ℝ) (t : ℝ) :
    gfMarginalValue K a X Y t = paramLeftGFDCaputo K a X Y t := by
  rw [gfMarginalValue]

/-- Normalized general fractional marginal value (`\label{EQ12C-15GF2}`, L1702–1706):
$MY^*_X(K, t) = MY_X(K, t) / MX_X(K, t)$. -/
noncomputable def normalizedGFMarginalValue (K : ℝ → ℝ) (a : ℝ) (X Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  gfMarginalValue K a X Y t / gfMarginalValue K a X X t

lemma normalizedGFMarginalValue_def (K : ℝ → ℝ) (a : ℝ) (X Y : ℝ → ℝ) :
    normalizedGFMarginalValue K a X Y =
      fun t ↦ gfMarginalValue K a X Y t / gfMarginalValue K a X X t := by
  ext t; rw [normalizedGFMarginalValue]

@[simp, grind =] theorem normalizedGFMarginalValue_apply (K : ℝ → ℝ) (a : ℝ) (X Y : ℝ → ℝ)
    (t : ℝ) :
    normalizedGFMarginalValue K a X Y t =
      gfMarginalValue K a X Y t / gfMarginalValue K a X X t := by
  rw [normalizedGFMarginalValue]

/-- Power-law kernel specialization (L1708–1715): for $0 < \alpha < 1$, $K = h_{1-\alpha}$,
$a = 0$, $X \in \mathrm{IsPsiScale}(0, b)$, and $t \in [0, b]$,
$MY_X(h_{1-\alpha}, t) = MY_X(\alpha, t)$. -/
theorem gfMarginalValue_powerKernel {α b t : ℝ} {X Y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hX : IsPsiScale X 0 b) (ht : t ∈ Icc 0 b) :
    gfMarginalValue (soninPowerKernel (1 - α) 1) 0 X Y t =
      fractionalMarginalValue α X Y t := by
  rw [gfMarginalValue_apply, fractionalMarginalValue_apply,
    paramLeftGFDCaputo_powerKernel_eq_psiCaputoDeriv hα0 hα1 hX ht]

/-- Power-law kernel specialization for the normalized GF marginal value (L1708–1715):
$MY^*_X(h_{1-\alpha}, t) = MY^*_X(\alpha, t)$. -/
theorem normalizedGFMarginalValue_powerKernel {α b t : ℝ} {X Y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hX : IsPsiScale X 0 b) (ht : t ∈ Icc 0 b) :
    normalizedGFMarginalValue (soninPowerKernel (1 - α) 1) 0 X Y t =
      normalizedFractionalMarginalValue α X Y t := by
  rw [normalizedGFMarginalValue_apply, normalizedFractionalMarginalValue_apply,
    gfMarginalValue_powerKernel hα0 hα1 hX ht, gfMarginalValue_powerKernel hα0 hα1 hX ht]

/-- General fractional elasticity (`\label{EQ12C-15GF-E}`, L1725–1728):
$E_{(K)}(Y(t); X(t)) = (D^{(K),*}_{a+, \ln X(t)} \ln Y)(t)$. -/
noncomputable def gfElasticity (K : ℝ → ℝ) (a : ℝ) (X Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  paramLeftGFDCaputo K a (fun τ ↦ Real.log (X τ)) (fun τ ↦ Real.log (Y τ)) t

lemma gfElasticity_def (K : ℝ → ℝ) (a : ℝ) (X Y : ℝ → ℝ) :
    gfElasticity K a X Y =
      paramLeftGFDCaputo K a (fun τ ↦ Real.log (X τ)) (fun τ ↦ Real.log (Y τ)) := by
  ext t; rw [gfElasticity]

@[simp, grind =] theorem gfElasticity_apply (K : ℝ → ℝ) (a : ℝ) (X Y : ℝ → ℝ) (t : ℝ) :
    gfElasticity K a X Y t =
      paramLeftGFDCaputo K a (fun τ ↦ Real.log (X τ)) (fun τ ↦ Real.log (Y τ)) t := by
  rw [gfElasticity]

/-- If $X \in \mathrm{IsPsiScale}(a, b)$ is differentiable at every point of $[a, b]$ with
$X(a) > 0$, then $\tau \mapsto \ln X(\tau)$ is itself a valid `MeasureTheory.IsPsiScale` on
$[a, b]$ (justifying the logarithmic scale in `gfElasticity`). -/
theorem isPsiScale_log_comp {X : ℝ → ℝ} {a b : ℝ} (hX : IsPsiScale X a b)
    (hXdiff : ∀ τ ∈ Icc a b, DifferentiableAt ℝ X τ) (hXa : 0 < X a) :
    IsPsiScale (fun τ ↦ Real.log (X τ)) a b := by
  have hXpos : ∀ τ ∈ Icc a b, 0 < X τ := fun τ hτ ↦
    hXa.trans_le (hX.strictMonoOn.monotoneOn ⟨le_rfl, hX.lt.le⟩ hτ hτ.1)
  have hd : ∀ τ ∈ Icc a b, HasDerivAt (fun s ↦ Real.log (X s)) (deriv X τ / X τ) τ :=
    fun τ hτ ↦ (hXdiff τ hτ).hasDerivAt.log (hXpos τ hτ).ne'
  refine IsPsiScale.of_hasDerivAt hX.lt (fun τ hτ ↦ (hd τ hτ).differentiableAt) ?_ ?_
  · exact (hX.continuousOn_deriv.div hX.continuousOn fun τ hτ ↦ (hXpos τ hτ).ne').congr
      fun τ hτ ↦ (hd τ hτ).deriv
  · intro τ hτ
    rw [(hd τ hτ).deriv]
    exact div_pos (hX.deriv_pos τ hτ) (hXpos τ hτ)

end GFMarginalValueAndElasticity

end Papers.arxiv_2509_12218
