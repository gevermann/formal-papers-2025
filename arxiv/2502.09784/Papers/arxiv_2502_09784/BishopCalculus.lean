module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bishop Continuity and Differentiability on Compact Sets (`arXiv:2502.09784v1`)

Foundational definitions and properties of Bishop-style continuity and differentiability on
compact sets in `ℝ` or `ℂ` from Douglas S. Bridges, *On the Constructive Theory of Jordan
Curves* (`arXiv:2502.09784v1`), proved under standard Lean axioms on canonical `Mathlib`
carriers, together with the equivalence to `ContDiffOn ℝ 1` on proper closed intervals `[a, b]`.

## Main declarations

* `Papers.«arxiv-2502.09784».IsBishopContinuousOnCompact`: compactness of `K` together with
  uniform continuity of `f : 𝔽 → ℂ` on `K`.
* `Papers.«arxiv-2502.09784».IsBishopDifferentiableOnCompactWith` and
  `Papers.«arxiv-2502.09784».IsBishopDifferentiableOnCompact`: uniform-remainder differentiability
  on compact sets, with algebraic closure (`add`, `sub`, `const_mul`, `inv`) and bridges to
  `HasDerivWithinAt`, `HasFDerivWithinAt`, `ContinuousOn`, and `deriv`.
* `Papers.«arxiv-2502.09784».isBishopDifferentiableOnCompact_Icc_iff_contDiffOn`: equivalence with
  `ContDiffOn ℝ 1 γ (Set.Icc a b)` for `a < b`.

## Source correspondence

* `main.tex` (`arXiv:2502.09784v1`):
  * Section 2, Bishop continuity and differentiability (`\label{no1}`, lines 266–312):
    `IsBishopContinuousOnCompact`, `IsBishopDifferentiableOnCompactWith`,
    `IsBishopDifferentiableOnCompact`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Filter Metric Set Topology
open scoped ContDiff

/-! ### 1. Bishop continuity on compact sets -/

section BishopContinuous

variable {𝔽 : Type*} [RCLike 𝔽] {f : 𝔽 → ℂ} {K : Set 𝔽}

/-- Bishop continuity of `f : 𝔽 → ℂ` on a compact set `K`: `K` is compact and `f` is uniformly
continuous on `K`. -/
def IsBishopContinuousOnCompact (f : 𝔽 → ℂ) (K : Set 𝔽) : Prop :=
  IsCompact K ∧ UniformContinuousOn f K

/-- Definitional equation for `IsBishopContinuousOnCompact`. -/
theorem isBishopContinuousOnCompact_def (f : 𝔽 → ℂ) (K : Set 𝔽) :
    IsBishopContinuousOnCompact f K = (IsCompact K ∧ UniformContinuousOn f K) := by rfl

/-- Characterization of `IsBishopContinuousOnCompact` as compactness and uniform continuity. -/
@[simp, grind =]
theorem isBishopContinuousOnCompact_iff :
    IsBishopContinuousOnCompact f K ↔ IsCompact K ∧ UniformContinuousOn f K := Iff.rfl

/-- By the Heine–Cantor theorem, Bishop continuity on `K` is equivalent to compactness of `K`
together with pointwise continuity on `K`. -/
theorem isBishopContinuousOnCompact_iff_continuousOn :
    IsBishopContinuousOnCompact f K ↔ IsCompact K ∧ ContinuousOn f K :=
  ⟨fun ⟨hK, huc⟩ ↦ ⟨hK, huc.continuousOn⟩,
    fun ⟨hK, hc⟩ ↦ ⟨hK, hK.uniformContinuousOn_of_continuous hc⟩⟩

end BishopContinuous

/-! ### 2. Bishop differentiability on compact sets -/

section BishopDifferentiable

variable {𝔽 : Type*} [RCLike 𝔽] [NormedSpace 𝔽 ℂ] {f g f₁ g₁ f₂ g₂ : 𝔽 → ℂ} {K L : Set 𝔽}

/-- Bishop differentiability of `f : 𝔽 → ℂ` on a compact set `K` with derivative `g : 𝔽 → ℂ`:
`K` is compact, `g` is uniformly continuous on `K`, and `f z - f ζ - (z - ζ) • g ζ` is uniformly
`o(‖z - ζ‖)` across `ζ, z ∈ K`. -/
def IsBishopDifferentiableOnCompactWith (f g : 𝔽 → ℂ) (K : Set 𝔽) : Prop :=
  IsCompact K ∧ UniformContinuousOn g K ∧
    ∀ ε > 0, ∃ δ > 0, ∀ ζ ∈ K, ∀ z ∈ K,
      ‖z - ζ‖ ≤ δ → ‖f z - f ζ - (z - ζ) • g ζ‖ ≤ ε * ‖z - ζ‖

/-- Bishop differentiability of `f : 𝔽 → ℂ` on a compact set `K`: there exists a derivative
`g : 𝔽 → ℂ` satisfying `IsBishopDifferentiableOnCompactWith f g K`. -/
def IsBishopDifferentiableOnCompact (f : 𝔽 → ℂ) (K : Set 𝔽) : Prop :=
  ∃ g : 𝔽 → ℂ, IsBishopDifferentiableOnCompactWith f g K

/-- Definitional equation for `IsBishopDifferentiableOnCompactWith`. -/
theorem isBishopDifferentiableOnCompactWith_def (f g : 𝔽 → ℂ) (K : Set 𝔽) :
    IsBishopDifferentiableOnCompactWith f g K =
      (IsCompact K ∧ UniformContinuousOn g K ∧
        ∀ ε > 0, ∃ δ > 0, ∀ ζ ∈ K, ∀ z ∈ K,
          ‖z - ζ‖ ≤ δ → ‖f z - f ζ - (z - ζ) • g ζ‖ ≤ ε * ‖z - ζ‖) := by rfl

/-- Unfolded characterization of `IsBishopDifferentiableOnCompactWith`. -/
theorem isBishopDifferentiableOnCompactWith_iff :
    IsBishopDifferentiableOnCompactWith f g K ↔
      IsCompact K ∧ UniformContinuousOn g K ∧
        ∀ ε > 0, ∃ δ > 0, ∀ ζ ∈ K, ∀ z ∈ K,
          ‖z - ζ‖ ≤ δ → ‖f z - f ζ - (z - ζ) • g ζ‖ ≤ ε * ‖z - ζ‖ := Iff.rfl

/-- Definitional equation for `IsBishopDifferentiableOnCompact`. -/
theorem isBishopDifferentiableOnCompact_def (f : 𝔽 → ℂ) (K : Set 𝔽) :
    IsBishopDifferentiableOnCompact f K =
      ∃ g : 𝔽 → ℂ, IsBishopDifferentiableOnCompactWith f g K := by rfl

/-- Unfolded characterization of `IsBishopDifferentiableOnCompact`. -/
theorem isBishopDifferentiableOnCompact_iff :
    IsBishopDifferentiableOnCompact f K ↔
      ∃ g : 𝔽 → ℂ, IsBishopDifferentiableOnCompactWith f g K := Iff.rfl

/-- Compactness of the domain `K` from `IsBishopDifferentiableOnCompactWith f g K`. -/
theorem IsBishopDifferentiableOnCompactWith.isCompact
    (h : IsBishopDifferentiableOnCompactWith f g K) : IsCompact K := h.1

/-- Uniform continuity of the Bishop derivative `g` on `K`. -/
theorem IsBishopDifferentiableOnCompactWith.uniformContinuousOn_deriv
    (h : IsBishopDifferentiableOnCompactWith f g K) : UniformContinuousOn g K := h.2.1

/-- Continuity of the Bishop derivative `g` on `K`. -/
theorem IsBishopDifferentiableOnCompactWith.continuousOn_deriv
    (h : IsBishopDifferentiableOnCompactWith f g K) : ContinuousOn g K := h.2.1.continuousOn

/-- Pointwise within-set derivative `HasDerivWithinAt f (g ζ) K ζ` at every `ζ ∈ K`. -/
theorem IsBishopDifferentiableOnCompactWith.hasDerivWithinAt {ζ : 𝔽}
    (h : IsBishopDifferentiableOnCompactWith f g K) (hζ : ζ ∈ K) :
    HasDerivWithinAt f (g ζ) K ζ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h.2.2 ε hε
  filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds ζ hδ), self_mem_nhdsWithin] with
    z hz hzK
  rw [mem_closedBall, dist_eq_norm] at hz
  exact hbound ζ hζ z hzK hz

/-- Pointwise within-set Fréchet derivative of `f` on `K` at `ζ ∈ K`. -/
theorem IsBishopDifferentiableOnCompactWith.hasFDerivWithinAt {ζ : 𝔽}
    (h : IsBishopDifferentiableOnCompactWith f g K) (hζ : ζ ∈ K) :
    HasFDerivWithinAt f (ContinuousLinearMap.toSpanSingleton 𝔽 (g ζ)) K ζ :=
  (h.hasDerivWithinAt hζ).hasFDerivWithinAt

/-- Continuity of `f` on `K` from `IsBishopDifferentiableOnCompactWith f g K`. -/
theorem IsBishopDifferentiableOnCompactWith.continuousOn
    (h : IsBishopDifferentiableOnCompactWith f g K) : ContinuousOn f K :=
  fun _ hζ ↦ (h.hasDerivWithinAt hζ).continuousWithinAt

/-- Continuity of `f` on `K` from `IsBishopDifferentiableOnCompact f K`. -/
theorem IsBishopDifferentiableOnCompact.continuousOn (h : IsBishopDifferentiableOnCompact f K) :
    ContinuousOn f K := let ⟨_, hg⟩ := h; hg.continuousOn

/-- Every function Bishop-differentiable on `K` is Bishop-continuous on `K`. -/
theorem IsBishopDifferentiableOnCompact.isBishopContinuousOnCompact
    (h : IsBishopDifferentiableOnCompact f K) : IsBishopContinuousOnCompact f K :=
  let ⟨_, hg⟩ := h
  isBishopContinuousOnCompact_iff_continuousOn.mpr ⟨hg.1, hg.continuousOn⟩

/-- Restriction of `IsBishopDifferentiableOnCompactWith` to a compact subset `L ⊆ K`. -/
theorem IsBishopDifferentiableOnCompactWith.mono
    (h : IsBishopDifferentiableOnCompactWith f g K) (hL : IsCompact L) (hLK : L ⊆ K) :
    IsBishopDifferentiableOnCompactWith f g L := by
  refine ⟨hL, h.2.1.mono hLK, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hbound⟩ := h.2.2 ε hε
  exact ⟨δ, hδ, fun ζ hζ z hz hle ↦ hbound ζ (hLK hζ) z (hLK hz) hle⟩

/-- Restriction of `IsBishopDifferentiableOnCompact` to a compact subset `L ⊆ K`. -/
theorem IsBishopDifferentiableOnCompact.mono
    (h : IsBishopDifferentiableOnCompact f K) (hL : IsCompact L) (hLK : L ⊆ K) :
    IsBishopDifferentiableOnCompact f L :=
  let ⟨_, hg⟩ := h; ⟨_, hg.mono hL hLK⟩

/-- Sum of two functions Bishop-differentiable on `K` with explicit derivatives. -/
theorem IsBishopDifferentiableOnCompactWith.add
    (h₁ : IsBishopDifferentiableOnCompactWith f₁ g₁ K)
    (h₂ : IsBishopDifferentiableOnCompactWith f₂ g₂ K) :
    IsBishopDifferentiableOnCompactWith (fun z ↦ f₁ z + f₂ z) (fun ζ ↦ g₁ ζ + g₂ ζ) K := by
  refine ⟨h₁.1, h₁.1.uniformContinuousOn_of_continuous
    (h₁.2.1.continuousOn.add h₂.2.1.continuousOn), fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := h₁.2.2 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := h₂.2.2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ζ hζ z hz hle ↦ ?_⟩
  have heq : (f₁ z + f₂ z) - (f₁ ζ + f₂ ζ) - (z - ζ) • (g₁ ζ + g₂ ζ) =
      (f₁ z - f₁ ζ - (z - ζ) • g₁ ζ) + (f₂ z - f₂ ζ - (z - ζ) • g₂ ζ) := by
    rw [smul_add]; abel
  rw [heq]
  have h₁' := hb₁ ζ hζ z hz (hle.trans (min_le_left _ _))
  have h₂' := hb₂ ζ hζ z hz (hle.trans (min_le_right _ _))
  exact (norm_add_le _ _).trans (by linarith)

/-- Sum of two functions Bishop-differentiable on `K`. -/
theorem IsBishopDifferentiableOnCompact.add
    (h₁ : IsBishopDifferentiableOnCompact f₁ K) (h₂ : IsBishopDifferentiableOnCompact f₂ K) :
    IsBishopDifferentiableOnCompact (fun z ↦ f₁ z + f₂ z) K :=
  let ⟨_, hg₁⟩ := h₁; let ⟨_, hg₂⟩ := h₂; ⟨_, hg₁.add hg₂⟩

private theorem IsBishopDifferentiableOnCompactWith.neg
    (h : IsBishopDifferentiableOnCompactWith f g K) :
    IsBishopDifferentiableOnCompactWith (fun z ↦ -f z) (fun ζ ↦ -g ζ) K := by
  refine ⟨h.1, h.1.uniformContinuousOn_of_continuous h.2.1.continuousOn.neg, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hb⟩ := h.2.2 ε hε
  refine ⟨δ, hδ, fun ζ hζ z hz hle ↦ ?_⟩
  have heq : -f z - -f ζ - (z - ζ) • -g ζ = -(f z - f ζ - (z - ζ) • g ζ) := by
    rw [smul_neg]; abel
  rw [heq, norm_neg]; exact hb ζ hζ z hz hle

/-- Difference of two functions Bishop-differentiable on `K` with explicit derivatives. -/
theorem IsBishopDifferentiableOnCompactWith.sub
    (h₁ : IsBishopDifferentiableOnCompactWith f₁ g₁ K)
    (h₂ : IsBishopDifferentiableOnCompactWith f₂ g₂ K) :
    IsBishopDifferentiableOnCompactWith (fun z ↦ f₁ z - f₂ z) (fun ζ ↦ g₁ ζ - g₂ ζ) K := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Difference of two functions Bishop-differentiable on `K`. -/
theorem IsBishopDifferentiableOnCompact.sub
    (h₁ : IsBishopDifferentiableOnCompact f₁ K) (h₂ : IsBishopDifferentiableOnCompact f₂ K) :
    IsBishopDifferentiableOnCompact (fun z ↦ f₁ z - f₂ z) K :=
  let ⟨_, hg₁⟩ := h₁; let ⟨_, hg₂⟩ := h₂; ⟨_, hg₁.sub hg₂⟩

/-- Constant complex multiple of a function Bishop-differentiable on `K` with explicit
derivative. -/
theorem IsBishopDifferentiableOnCompactWith.const_mul [IsScalarTower 𝔽 ℂ ℂ] (c : ℂ)
    (h : IsBishopDifferentiableOnCompactWith f g K) :
    IsBishopDifferentiableOnCompactWith (fun z ↦ c * f z) (fun ζ ↦ c * g ζ) K := by
  refine ⟨h.1, h.1.uniformContinuousOn_of_continuous (continuousOn_const.mul h.2.1.continuousOn),
    fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hb⟩ := h.2.2 (ε / (‖c‖ + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun ζ hζ z hz hle ↦ ?_⟩
  have heq : c * f z - c * f ζ - (z - ζ) • (c * g ζ) = c * (f z - f ζ - (z - ζ) • g ζ) := by
    rw [mul_comm c (g ζ), ← smul_mul_assoc, mul_comm ((z - ζ) • g ζ) c, mul_sub, mul_sub]
  rw [heq, norm_mul]
  calc
    ‖c‖ * ‖f z - f ζ - (z - ζ) • g ζ‖
      ≤ (‖c‖ + 1) * (ε / (‖c‖ + 1) * ‖z - ζ‖) :=
        mul_le_mul (by linarith) (hb ζ hζ z hz hle) (norm_nonneg _) (by positivity)
    _ = ε * ‖z - ζ‖ := by field_simp [show ‖c‖ + 1 ≠ 0 by positivity]

/-- Constant complex multiple of a function Bishop-differentiable on `K`. -/
theorem IsBishopDifferentiableOnCompact.const_mul [IsScalarTower 𝔽 ℂ ℂ] (c : ℂ)
    (h : IsBishopDifferentiableOnCompact f K) :
    IsBishopDifferentiableOnCompact (fun z ↦ c * f z) K :=
  let ⟨_, hg⟩ := h; ⟨_, hg.const_mul c⟩

/-- Pointwise reciprocal of a function Bishop-differentiable on `K` that is nonvanishing (hence
bounded away from `0`) on the compact set `K`, with explicit derivative `-g ζ / f ζ ^ 2`. -/
theorem IsBishopDifferentiableOnCompactWith.inv [IsScalarTower 𝔽 ℂ ℂ]
    (h : IsBishopDifferentiableOnCompactWith f g K) (hf0 : ∀ z ∈ K, f z ≠ 0) :
    IsBishopDifferentiableOnCompactWith (fun z ↦ (f z)⁻¹) (fun ζ ↦ -g ζ / f ζ ^ 2) K := by
  have hg'_cont : ContinuousOn (fun ζ ↦ -g ζ / f ζ ^ 2) K :=
    h.2.1.continuousOn.neg.div (h.continuousOn.pow 2) fun ζ hζ ↦ pow_ne_zero 2 (hf0 ζ hζ)
  refine ⟨h.1, h.1.uniformContinuousOn_of_continuous hg'_cont, fun ε hε ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ hζ ↦ False.elim hζ⟩
  obtain ⟨z₀, hz₀K, hmin⟩ := h.1.exists_isMinOn hKne
    (continuous_norm.comp_continuousOn h.continuousOn)
  have hc_pos : 0 < ‖f z₀‖ := norm_pos_iff.mpr (hf0 z₀ hz₀K)
  set c := ‖f z₀‖
  obtain ⟨ζ₁, -, hmax⟩ := h.1.exists_isMaxOn hKne
    (continuous_norm.comp_continuousOn h.2.1.continuousOn)
  set M := ‖g ζ₁‖ + 1
  have hM_pos : 0 < M := by positivity
  have hfinv_uc : UniformContinuousOn (fun w ↦ (f w)⁻¹) K :=
    h.1.uniformContinuousOn_of_continuous (h.continuousOn.inv₀ hf0)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := h.2.2 (ε / 2 * c ^ 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.uniformContinuousOn_iff_le.mp hfinv_uc
    (ε * c / (2 * M)) (div_pos (by positivity) (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ζ hζ z hz hle ↦ ?_⟩
  have hfz : f z ≠ 0 := hf0 z hz
  have hfζ : f ζ ≠ 0 := hf0 ζ hζ
  have hid : (f z)⁻¹ - (f ζ)⁻¹ - (z - ζ) • (-g ζ / f ζ ^ 2) =
      -(f z - f ζ - (z - ζ) • g ζ) / (f z * f ζ) +
        ((z - ζ) • g ζ) * ((f ζ)⁻¹ * ((f ζ)⁻¹ - (f z)⁻¹)) := by
    have hsmul : (z - ζ) • (-g ζ / f ζ ^ 2) = -(((z - ζ) • g ζ) / f ζ ^ 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul, smul_neg, smul_mul_assoc]
    rw [hsmul]; field_simp [hfz, hfζ]; ring
  rw [hid]
  have hprod_ge : c ^ 2 ≤ ‖f z * f ζ‖ := by
    rw [norm_mul, sq]; exact mul_le_mul (hmin hz) (hmin hζ) hc_pos.le (norm_nonneg _)
  have ht₁ : ‖-(f z - f ζ - (z - ζ) • g ζ) / (f z * f ζ)‖ ≤ ε / 2 * ‖z - ζ‖ := by
    rw [norm_div, norm_neg]
    exact (div_le_div₀ (by positivity) (hb₁ ζ hζ z hz (hle.trans (min_le_left _ _)))
      (by positivity) hprod_ge).trans_eq (by field_simp [hc_pos.ne'])
  have ht₂ : ‖((z - ζ) • g ζ) * ((f ζ)⁻¹ * ((f ζ)⁻¹ - (f z)⁻¹))‖ ≤ ε / 2 * ‖z - ζ‖ := by
    rw [norm_mul, norm_smul, norm_mul, norm_inv]
    have hgζ : ‖g ζ‖ ≤ M := le_trans (hmax hζ) (le_add_of_nonneg_right zero_le_one)
    have hdiff_le : ‖(f ζ)⁻¹ - (f z)⁻¹‖ ≤ ε * c / (2 * M) := by
      have hd : dist ζ z ≤ δ₂ := by
        rw [dist_comm, dist_eq_norm]; exact hle.trans (min_le_right _ _)
      simpa only [dist_eq_norm] using hb₂ ζ hζ z hz hd
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hgζ (norm_nonneg _))
      (mul_le_mul (inv_anti₀ hc_pos (hmin hζ)) hdiff_le (norm_nonneg _)
        (inv_nonneg.mpr hc_pos.le))
      (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) hM_pos.le)).trans_eq (by field_simp [hc_pos.ne', hM_pos.ne'])
  exact (norm_add_le _ _).trans (by linarith)

/-- Pointwise reciprocal of a function Bishop-differentiable on `K` that is nonvanishing (hence
bounded away from `0`) on the compact set `K`. -/
theorem IsBishopDifferentiableOnCompact.inv [IsScalarTower 𝔽 ℂ ℂ]
    (h : IsBishopDifferentiableOnCompact f K) (hf0 : ∀ z ∈ K, f z ≠ 0) :
    IsBishopDifferentiableOnCompact (fun z ↦ (f z)⁻¹) K :=
  let ⟨_, hg⟩ := h; ⟨_, hg.inv hf0⟩

end BishopDifferentiable

/-! ### 3. Equivalence with `ContDiffOn ℝ 1` on closed intervals -/

/-- On the interior `(a, b)` of `[a, b]`, any Bishop derivative `g` of `γ` on `[a, b]` agrees with
`deriv γ`. -/
theorem IsBishopDifferentiableOnCompactWith.eq_deriv_of_mem_Ioo {γ g : ℝ → ℂ} {a b t : ℝ}
    (h : IsBishopDifferentiableOnCompactWith γ g (Icc a b)) (ht : t ∈ Ioo a b) :
    g t = deriv γ t :=
  ((h.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv.symm

/-- On a proper closed interval `[a, b]` (`a < b`), Bishop differentiability of `γ : ℝ → ℂ` is
equivalent to `ContDiffOn ℝ 1 γ (Set.Icc a b)`. -/
theorem isBishopDifferentiableOnCompact_Icc_iff_contDiffOn {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) :
    IsBishopDifferentiableOnCompact γ (Icc a b) ↔ ContDiffOn ℝ 1 γ (Icc a b) := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  constructor
  · rintro ⟨g, h⟩
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_derivWithin hud]
    refine ⟨fun t ht ↦ (h.hasDerivWithinAt ht).differentiableWithinAt, by simp, ?_⟩
    rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiffOn_zero]
    exact h.2.1.continuousOn.congr fun t ht ↦ (h.hasDerivWithinAt ht).derivWithin (hud t ht)
  · intro hC1
    set g := derivWithin γ (Icc a b)
    have hg_uc : UniformContinuousOn g (Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hC1.continuousOn_derivWithin hud le_rfl)
    refine ⟨g, isCompact_Icc, hg_uc, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.uniformContinuousOn_iff_le.mp hg_uc ε hε
    refine ⟨δ, hδ, fun ζ hζ z hz hle ↦ ?_⟩
    let φ : ℝ → ℂ := fun t ↦ γ t - (t - ζ) • g ζ
    have hsub : uIcc ζ z ⊆ Icc a b := uIcc_subset_Icc hζ hz
    have hderiv : ∀ t ∈ uIcc ζ z, HasDerivWithinAt φ (g t - g ζ) (uIcc ζ z) t := fun t ht ↦ by
      have hdγ : HasDerivWithinAt γ (g t) (uIcc ζ z) t :=
        ((hC1.differentiableOn one_ne_zero t (hsub ht)).hasDerivWithinAt).mono hsub
      have hdlin : HasDerivWithinAt (fun s : ℝ ↦ (s - ζ) • g ζ) (g ζ) (uIcc ζ z) t := by
        have h1 := (((hasDerivAt_id' t).sub_const ζ).smul_const (g ζ)).hasDerivWithinAt
          (s := uIcc ζ z)
        rwa [one_smul] at h1
      exact hdγ.sub hdlin
    have hnorm : ∀ t ∈ uIcc ζ z, ‖g t - g ζ‖ ≤ ε := fun t ht ↦ by
      have hdist : dist t ζ ≤ δ := by
        rw [Real.dist_eq]
        obtain ⟨hlo, hhi⟩ := abs_le.mp (by rwa [← Real.norm_eq_abs] : |z - ζ| ≤ δ)
        rcases mem_uIcc.mp ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      simpa only [dist_eq_norm] using hb t (hsub ht) ζ hζ hdist
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun t ↦ g t - g ζ) hderiv hnorm (convex_uIcc ζ z) left_mem_uIcc
      right_mem_uIcc
    have hφ : φ z - φ ζ = γ z - γ ζ - (z - ζ) • g ζ := by
      simp only [φ, sub_self, zero_smul, sub_zero]; abel
    rwa [hφ] at hmvt

end Papers.arxiv_2502_09784

end

end
