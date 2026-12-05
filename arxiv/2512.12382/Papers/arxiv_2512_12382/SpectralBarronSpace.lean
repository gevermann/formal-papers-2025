module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, Isiaka Aremua, "Spectral
   Barron spaces of vector-valued functions on compact groups", arXiv:2512.12382,
   https://arxiv.org/abs/2512.12382v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12382.AssiamouaSpace

import Mathlib.Analysis.MeanInequalities

/-!
# Spectral Barron Spaces of Vector-Valued Functions on Compact Groups

This module formalizes the definition, Banach-space structure, completeness, Bessel-type
isometric isomorphism `(I - Δ)^s`, log-convex interpolation, and boundedness of
pseudo-differential operators on spectral Barron spaces `𝔅^s_γ(G, A)`, following Sections 3.1
and 3.2 (Definition 3.1 and Theorems 3.4--3.6) of Yaogan Mensah and Isiaka Aremua, *Spectral
Barron spaces of vector-valued functions on compact groups* (`arXiv:2512.12382v4`), together with
completeness results for `𝔅^0_γ(G, A)` and `𝔅^s_γ(G, A)` when `A` is a Banach space.

## Main definitions

* `Papers.arxiv_2512_12382.barronWeight`: the spectral weight `(1 + γ(σ)^2)^(s / 2)`.
* `Papers.arxiv_2512_12382.weightedSesq`: pointwise scaling of a sesquilinear Fourier
  coefficient family by `barronWeight γ s`.
* `Papers.arxiv_2512_12382.MemSpectralBarronSpace` and
  `Papers.arxiv_2512_12382.SpectralBarronSpace`: the spectral Barron space `𝔅^s_γ(G, A)` of
  order `s ≥ 0` on a compact Hausdorff group `G` valued in a complex Banach space `A`, equipped
  with `NormedAddCommGroup`, `NormedSpace ℂ`, and `CompleteSpace` instances.
* `Papers.arxiv_2512_12382.SpectralBarronSpace.fourierIsometryEquiv`: the isometric isomorphism
  `𝔅^s_γ(G, A) ≃ₗᵢ[ℂ] 𝒮_1(Ĝ, A)` sending `f` to `(1 + γ(σ)^2)^(s / 2) f̂(σ)`.
* `Papers.arxiv_2512_12382.SpectralBarronSpace.besselPotentialEquiv`: the isometric isomorphism
  `(I - Δ)^s : 𝔅^(2s)_γ(G, A) ≃ₗᵢ[ℂ] 𝔅^0_γ(G, A)` for `s > 0`.
* `Papers.arxiv_2512_12382.SpectralBarronSpace.pseudoDiffCLM` and
  `Papers.arxiv_2512_12382.SpectralBarronSpace.pseudoDiffAlgebraCLM`: bounded linear
  pseudo-differential operators `𝔅^t_γ(G, A) →L[ℂ] 𝔅^s_γ(G, A)` for scalar and Banach-algebra
  symbols.

## Main statements

* `Papers.arxiv_2512_12382.SpectralBarronSpace.completeSpace_zero`: completeness of `𝔅^0_γ(G, A)`
  via Cauchy sequences in `𝒮_1(Ĝ, A)` and Fourier inversion.
* `Papers.arxiv_2512_12382.SpectralBarronSpace.completeSpace_pos`: completeness of `𝔅^s_γ(G, A)`
  for `s > 0` deduced via the isometric isomorphism `(I - Δ)^(s/2)`.
* `Papers.arxiv_2512_12382.SpectralBarronSpace.norm_interpolation`: log-convex interpolation
  `‖f‖_{𝔅^s_γ} ≤ ‖f‖_{𝔅^r_γ}^α * ‖f‖_{𝔅^t_γ}^(1 - α)` for `r ≤ t` and
  `s = α r + (1 - α) t` (`0 ≤ α ≤ 1`).
* `Papers.arxiv_2512_12382.SpectralBarronSpace.norm_pseudoDiffCLM_le` and
  `Papers.arxiv_2512_12382.SpectralBarronSpace.norm_pseudoDiffAlgebraCLM_le`: operator norm
  bounds for pseudo-differential operators on `𝔅^t_γ(G, A) →L[ℂ] 𝔅^s_γ(G, A)`.

## Source correspondence

Formalizes Section 3.1 (Definition 3.1, lines 215--225) and Section 3.2 (Theorems 3.4, 3.5, and
3.6, lines 287--342) of `Spectral_Barron_space_Assiamoua.tex`, and proves completeness of
`𝔅^s_γ(G, A)` under `[CompleteSpace A]` (whereas line 282 of the v4 preprint remarks that
completeness need not hold in general without specifying Banach completeness of the completion).

## Formalization notes

See `Papers/arxiv_2512_12382/README.md` (`## Formalization Notes`, item 3) for domain and notation
alignments in Theorem 3.5 (assuming `f ∈ 𝔅^t_γ(G, A)` so `‖f‖_{𝔅^t_γ}` is finite for `r ≤ s ≤ t`)
and Theorem 3.6 (formalizing both scalar symbols `a : ι → ℂ` and Banach-algebra symbols
`a : ι → A`).

## References

* Y. Mensah, I. Aremua, *Spectral Barron spaces of vector-valued functions on compact groups*,
  arXiv:2512.12382v4 (2026).
-/

public section

namespace Papers.arxiv_2512_12382

open MeasureTheory Filter
open scoped Topology ENNReal

/-! ### Spectral Barron weights and space definition -/

section Weights

variable {ι : Type*}

/-- The spectral weight `(1 + γ(σ)^2)^(s / 2)` associated with a weight function `γ : ι → ℝ`
and order `s : ℝ`. -/
noncomputable def barronWeight (γ : ι → ℝ) (s : ℝ) (σ : ι) : ℝ :=
  (1 + γ σ ^ 2) ^ (s / 2)

theorem barronWeight_def (γ : ι → ℝ) (s : ℝ) (σ : ι) :
    barronWeight γ s σ = (1 + γ σ ^ 2) ^ (s / 2) := by
  unfold barronWeight; rfl

theorem one_add_sq_pos (γ : ι → ℝ) (σ : ι) : 0 < 1 + γ σ ^ 2 := by
  have h : 0 ≤ γ σ ^ 2 := sq_nonneg (γ σ)
  linarith

theorem one_le_one_add_sq (γ : ι → ℝ) (σ : ι) : 1 ≤ 1 + γ σ ^ 2 := by
  have h : 0 ≤ γ σ ^ 2 := sq_nonneg (γ σ)
  linarith

theorem barronWeight_pos (γ : ι → ℝ) (s : ℝ) (σ : ι) : 0 < barronWeight γ s σ := by
  rw [barronWeight_def]
  exact Real.rpow_pos_of_pos (one_add_sq_pos γ σ) _

theorem one_le_barronWeight (γ : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) (σ : ι) :
    1 ≤ barronWeight γ s σ := by
  rw [barronWeight_def]
  exact Real.one_le_rpow (one_le_one_add_sq γ σ) (by positivity)

@[simp]
theorem barronWeight_zero (γ : ι → ℝ) (σ : ι) : barronWeight γ 0 σ = 1 := by
  rw [barronWeight_def, zero_div, Real.rpow_zero]

theorem barronWeight_two_mul (γ : ι → ℝ) (s : ℝ) (σ : ι) :
    barronWeight γ (2 * s) σ = (1 + γ σ ^ 2) ^ s := by
  rw [barronWeight_def, mul_div_cancel_left₀ s two_ne_zero]

theorem barronWeight_add (γ : ι → ℝ) (s₁ s₂ : ℝ) (σ : ι) :
    barronWeight γ (s₁ + s₂) σ = barronWeight γ s₁ σ * barronWeight γ s₂ σ := by
  rw [barronWeight_def, barronWeight_def, barronWeight_def, add_div,
    Real.rpow_add (one_add_sq_pos γ σ)]

theorem barronWeight_sub (γ : ι → ℝ) (s₁ s₂ : ℝ) (σ : ι) :
    barronWeight γ (s₁ - s₂) σ = barronWeight γ s₁ σ / barronWeight γ s₂ σ := by
  rw [barronWeight_def, barronWeight_def, barronWeight_def, sub_div,
    Real.rpow_sub (one_add_sq_pos γ σ)]

theorem barronWeight_le_barronWeight (γ : ι → ℝ) {s t : ℝ} (hst : s ≤ t) (σ : ι) :
    barronWeight γ s σ ≤ barronWeight γ t σ := by
  rw [barronWeight_def, barronWeight_def]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq γ σ)
    (div_le_div_of_nonneg_right hst (by norm_num))

theorem barronWeight_mul_neg (γ : ι → ℝ) (s : ℝ) (σ : ι) :
    barronWeight γ s σ * barronWeight γ (-s) σ = 1 := by
  rw [← barronWeight_add, add_neg_cancel, barronWeight_zero]

end Weights

section SpectralBarronDef

variable {G ι A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Pointwise scaling of a sesquilinear Fourier coefficient family by the spectral Barron weight
`barronWeight γ s`. -/
noncomputable def weightedSesq {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) (φ : CompactGroupHarmonic.SchattenSesq models A) :
    CompactGroupHarmonic.SchattenSesq models A :=
  fun σ ↦ (barronWeight γ s σ : ℂ) • φ σ

@[simp]
theorem weightedSesq_apply {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) (φ : CompactGroupHarmonic.SchattenSesq models A) (σ : ι) :
    weightedSesq γ s φ σ = (barronWeight γ s σ : ℂ) • φ σ := by
  unfold weightedSesq; rfl

theorem weightedSesq_apply_apply {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) (φ : CompactGroupHarmonic.SchattenSesq models A) (σ : ι)
    (ξ η : EuclideanSpace ℂ (Fin (models σ).dim)) :
    weightedSesq γ s φ σ ξ η = (barronWeight γ s σ : ℂ) • φ σ ξ η := by
  unfold weightedSesq; rfl

@[simp]
theorem weightedSesq_zero {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) :
    weightedSesq (models := models) (A := A) γ s 0 = 0 := by
  ext σ
  simp

theorem weightedSesq_add {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) (φ ψ : CompactGroupHarmonic.SchattenSesq models A) :
    weightedSesq γ s (φ + ψ) = weightedSesq γ s φ + weightedSesq γ s ψ := by
  ext σ
  simp [smul_add]

theorem weightedSesq_neg {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) (φ : CompactGroupHarmonic.SchattenSesq models A) :
    weightedSesq γ s (-φ) = -weightedSesq γ s φ := by
  ext σ
  simp

theorem weightedSesq_sub {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) (φ ψ : CompactGroupHarmonic.SchattenSesq models A) :
    weightedSesq γ s (φ - ψ) = weightedSesq γ s φ - weightedSesq γ s ψ := by
  ext σ
  simp [smul_sub]

theorem weightedSesq_smul {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) (c : ℂ) (φ : CompactGroupHarmonic.SchattenSesq models A) :
    weightedSesq γ s (c • φ) = c • weightedSesq γ s φ := by
  ext σ
  rw [weightedSesq_apply, Pi.smul_apply, Pi.smul_apply, weightedSesq_apply, smul_comm]

theorem weightedSesq_weightedSesq {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s₁ s₂ : ℝ) (φ : CompactGroupHarmonic.SchattenSesq models A) :
    weightedSesq γ s₁ (weightedSesq γ s₂ φ) = weightedSesq γ (s₁ + s₂) φ := by
  ext σ
  rw [weightedSesq_apply, weightedSesq_apply, weightedSesq_apply, smul_smul,
    ← Complex.ofReal_mul, ← barronWeight_add]

@[simp]
theorem weightedSesq_zero_order {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (φ : CompactGroupHarmonic.SchattenSesq models A) :
    weightedSesq γ 0 φ = φ := by
  ext σ
  rw [weightedSesq_apply, barronWeight_zero, Complex.ofReal_one, one_smul]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Membership predicate for the spectral Barron space `𝔅^s_γ(G, A)`: `f ∈ L¹(G, A)` belongs to
`𝔅^s_γ(G, A)` when `(1 + γ(σ)^2)^(s / 2) f̂(σ)` lies in the Assiamoua space `𝒮_1(Ĝ, A)`. -/
def MemSpectralBarronSpace (models : ι → TauCeti.IrrepModel ℂ G)
    (γ : ι → ℝ) (s : ℝ) (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) : Prop :=
  MemAssiamouaSpace models 1 (weightedSesq γ s (fourierSesqOfLp models f))

theorem MemSpectralBarronSpace_def (models : ι → TauCeti.IrrepModel ℂ G)
    (γ : ι → ℝ) (s : ℝ) (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    MemSpectralBarronSpace models γ s f ↔
      MemAssiamouaSpace models 1 (weightedSesq γ s (fourierSesqOfLp models f)) := by
  unfold MemSpectralBarronSpace; rfl

/-- Sigma-indexed summability characterization of `MemSpectralBarronSpace models γ s f`. -/
theorem memSpectralBarronSpace_iff_summable (models : ι → TauCeti.IrrepModel ℂ G)
    (γ : ι → ℝ) (s : ℝ) (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    MemSpectralBarronSpace models γ s f ↔
      Summable fun x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim ↦
        ((models x.1).dim : ℝ) * barronWeight γ s x.1 *
          ‖fourierCoeffBasis f (models x.1) x.2.1 x.2.2‖ := by
  rw [MemSpectralBarronSpace_def, memAssiamouaSpace_one_iff_summable]
  refine summable_congr fun x ↦ ?_
  simp only [weightedSesq_apply, LinearMap.smul_apply, fourierSesqOfLp_apply_basis,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (barronWeight_pos γ s x.1).le, mul_assoc]

/-- Every function in `𝔅^s_γ(G, A)` (`s ≥ 0`) has unweighted Fourier coefficients in
`𝒮_1(Ĝ, A)`. -/
theorem MemSpectralBarronSpace.memAssiamouaSpace_one
    {models : ι → TauCeti.IrrepModel ℂ G} {γ : ι → ℝ} {s : ℝ} (hs : 0 ≤ s)
    {f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)}
    (hf : MemSpectralBarronSpace models γ s f) :
    MemAssiamouaSpace models 1 (fourierSesqOfLp models f) := by
  refine (memAssiamouaSpace_one_iff_summable _).mpr ?_
  rw [memSpectralBarronSpace_iff_summable] at hf
  refine Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (fun x ↦ ?_) hf
  simp only [fourierSesqOfLp_apply_basis]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_barronWeight γ hs x.1))
    (norm_nonneg _)

end SpectralBarronDef

section SpectralBarronStruct

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **The spectral Barron space `𝔅^s_γ(G, A)`** of order `s` on a compact Hausdorff group `G`
valued in a complex Banach space `A`, with spectral weight `γ : ι → ℝ` (`γ(σ) > 0`). -/
structure SpectralBarronSpace (models : ι → TauCeti.IrrepModel ℂ G)
    (γ : ι → ℝ) (s : ℝ) (A : Type*)
    [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A] where
  /-- The underlying `L¹(G, A)` function class. -/
  toLp : MeasureTheory.Lp A 1 (TauCeti.haarProb G)
  /-- Summability of the weighted Fourier coefficients in `𝒮_1(Ĝ, A)`. -/
  property : MemSpectralBarronSpace models γ s toLp

end SpectralBarronStruct

section SpectralBarronDef

variable {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]

namespace SpectralBarronSpace

variable {models : ι → TauCeti.IrrepModel ℂ G} {γ : ι → ℝ} {s : ℝ}

@[ext]
theorem ext {f g : SpectralBarronSpace models γ s A} (h : f.toLp = g.toLp) : f = g := by
  rcases f with ⟨f₁, _⟩
  rcases g with ⟨g₁, _⟩
  cases h
  rfl

/-- The weighted sesquilinear Fourier coefficient family in `𝒮_1(Ĝ, A)` attached to
`f ∈ 𝔅^s_γ(G, A)`. -/
noncomputable def toAssiamoua (f : SpectralBarronSpace models γ s A) :
    AssiamouaSpace models 1 A where
  toSesq := weightedSesq γ s (fourierSesqOfLp models f.toLp)
  mem_schatten := f.property

theorem toAssiamoua_toSesq (f : SpectralBarronSpace models γ s A) :
    (toAssiamoua f).toSesq = weightedSesq γ s (fourierSesqOfLp models f.toLp) := by
  unfold toAssiamoua; rfl

@[simp]
theorem toAssiamoua_toSesq_basis (f : SpectralBarronSpace models γ s A) (σ : ι)
    (i j : Fin (models σ).dim) :
    (toAssiamoua f).toSesq σ ((models σ).basis i) ((models σ).basis j) =
      barronWeight γ s σ • fourierCoeffBasis f.toLp (models σ) j i := by
  simp only [toAssiamoua_toSesq, weightedSesq_apply, LinearMap.smul_apply,
    fourierSesqOfLp_apply_basis, Complex.coe_smul]

noncomputable instance instNorm : Norm (SpectralBarronSpace models γ s A) where
  norm f := ‖toAssiamoua f‖

theorem norm_def (f : SpectralBarronSpace models γ s A) :
    ‖f‖ = ‖toAssiamoua f‖ :=
  rfl

theorem norm_nonneg' (f : SpectralBarronSpace models γ s A) : 0 ≤ ‖f‖ := by
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  rw [norm_def]
  exact norm_nonneg (toAssiamoua f)

theorem norm_eq_tsum (f : SpectralBarronSpace models γ s A) :
    ‖f‖ =
      ∑' x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim,
        ((models x.1).dim : ℝ) * barronWeight γ s x.1 *
          ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ := by
  rw [norm_def, AssiamouaSpace.norm_one_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  simp only [toAssiamoua_toSesq_basis, norm_smul,
    Real.norm_of_nonneg (barronWeight_pos γ s x.1).le, mul_assoc]

omit [CompleteSpace A] in
theorem zero_mem :
    MemSpectralBarronSpace models γ s (0 : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) := by
  rw [MemSpectralBarronSpace_def, fourierSesqOfLp_zero, weightedSesq_zero]
  exact (0 : AssiamouaSpace models 1 A).mem_schatten

omit [CompleteSpace A] in
theorem add_mem {f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)}
    (hf : MemSpectralBarronSpace models γ s f)
    (hg : MemSpectralBarronSpace models γ s g) :
    MemSpectralBarronSpace models γ s (f + g) := by
  rw [MemSpectralBarronSpace_def, fourierSesqOfLp_add, weightedSesq_add]
  exact ((⟨_, hf⟩ : AssiamouaSpace models 1 A) + ⟨_, hg⟩).mem_schatten

omit [CompleteSpace A] in
theorem neg_mem {f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)}
    (hf : MemSpectralBarronSpace models γ s f) :
    MemSpectralBarronSpace models γ s (-f) := by
  rw [MemSpectralBarronSpace_def, fourierSesqOfLp_neg, weightedSesq_neg]
  exact (-(⟨_, hf⟩ : AssiamouaSpace models 1 A)).mem_schatten

omit [CompleteSpace A] in
theorem sub_mem {f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)}
    (hf : MemSpectralBarronSpace models γ s f)
    (hg : MemSpectralBarronSpace models γ s g) :
    MemSpectralBarronSpace models γ s (f - g) := by
  rw [sub_eq_add_neg]
  exact add_mem hf (neg_mem hg)

omit [CompleteSpace A] in
theorem smul_mem (c : ℂ) {f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)}
    (hf : MemSpectralBarronSpace models γ s f) :
    MemSpectralBarronSpace models γ s (c • f) := by
  rw [MemSpectralBarronSpace_def, fourierSesqOfLp_smul, weightedSesq_smul]
  exact (c • (⟨_, hf⟩ : AssiamouaSpace models 1 A)).mem_schatten

noncomputable instance instZero : Zero (SpectralBarronSpace models γ s A) :=
  ⟨⟨0, zero_mem⟩⟩

noncomputable instance instAdd : Add (SpectralBarronSpace models γ s A) :=
  ⟨fun f g ↦ ⟨f.toLp + g.toLp, add_mem f.property g.property⟩⟩

noncomputable instance instNeg : Neg (SpectralBarronSpace models γ s A) :=
  ⟨fun f ↦ ⟨-f.toLp, neg_mem f.property⟩⟩

noncomputable instance instSub : Sub (SpectralBarronSpace models γ s A) :=
  ⟨fun f g ↦ ⟨f.toLp - g.toLp, sub_mem f.property g.property⟩⟩

noncomputable instance instSMul : SMul ℂ (SpectralBarronSpace models γ s A) :=
  ⟨fun c f ↦ ⟨c • f.toLp, smul_mem c f.property⟩⟩

@[simp]
theorem toLp_zero : (0 : SpectralBarronSpace models γ s A).toLp = 0 := rfl

@[simp]
theorem toLp_add (f g : SpectralBarronSpace models γ s A) :
    (f + g).toLp = f.toLp + g.toLp := rfl

@[simp]
theorem toLp_neg (f : SpectralBarronSpace models γ s A) : (-f).toLp = -f.toLp := rfl

@[simp]
theorem toLp_sub (f g : SpectralBarronSpace models γ s A) :
    (f - g).toLp = f.toLp - g.toLp := rfl

@[simp]
theorem toLp_smul (c : ℂ) (f : SpectralBarronSpace models γ s A) :
    (c • f).toLp = c • f.toLp := rfl

@[simp]
theorem toAssiamoua_zero :
    (0 : SpectralBarronSpace models γ s A).toAssiamoua = 0 := by
  ext1
  simp only [toAssiamoua_toSesq, toLp_zero, fourierSesqOfLp_zero, weightedSesq_zero,
    CompactGroupHarmonic.SchattenSeq.zero_toSesq]

@[simp]
theorem toAssiamoua_add (f g : SpectralBarronSpace models γ s A) :
    (f + g).toAssiamoua = f.toAssiamoua + g.toAssiamoua := by
  ext1
  simp only [toAssiamoua_toSesq, toLp_add, fourierSesqOfLp_add, weightedSesq_add,
    CompactGroupHarmonic.SchattenSeq.add_toSesq]

@[simp]
theorem toAssiamoua_neg (f : SpectralBarronSpace models γ s A) :
    (-f).toAssiamoua = -f.toAssiamoua := by
  ext1
  simp only [toAssiamoua_toSesq, toLp_neg, fourierSesqOfLp_neg, weightedSesq_neg,
    CompactGroupHarmonic.SchattenSeq.neg_toSesq]

@[simp]
theorem toAssiamoua_sub (f g : SpectralBarronSpace models γ s A) :
    (f - g).toAssiamoua = f.toAssiamoua - g.toAssiamoua := by
  ext1
  simp only [toAssiamoua_toSesq, toLp_sub, fourierSesqOfLp_sub, weightedSesq_sub,
    CompactGroupHarmonic.SchattenSeq.sub_toSesq]

@[simp]
theorem toAssiamoua_smul (c : ℂ) (f : SpectralBarronSpace models γ s A) :
    (c • f).toAssiamoua = c • f.toAssiamoua := by
  ext1
  simp only [toAssiamoua_toSesq, toLp_smul, fourierSesqOfLp_smul, weightedSesq_smul,
    CompactGroupHarmonic.SchattenSeq.smul_toSesq]

noncomputable instance instAddCommGroup :
    AddCommGroup (SpectralBarronSpace models γ s A) where
  add := (· + ·)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero := 0
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

noncomputable instance instModule : Module ℂ (SpectralBarronSpace models γ s A) where
  smul := (· • ·)
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

noncomputable instance instNormedAddCommGroup
    [hskel : Fact (TauCeti.IsIrrepSkeleton models)] :
    NormedAddCommGroup (SpectralBarronSpace models γ s A) :=
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def, toAssiamoua_zero, norm_zero]
      neg' := fun f ↦ by
        rw [norm_def, toAssiamoua_neg, norm_neg, norm_def]
      add_le' := fun f g ↦ by
        rw [norm_def, toAssiamoua_add]
        exact norm_add_le _ _
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        rw [norm_def, norm_eq_zero] at hf
        ext1
        refine eq_zero_of_fourierCoeffBasis_eq_zero hskel.out fun σ j i ↦ ?_
        have h0 :
            (toAssiamoua f).toSesq σ ((models σ).basis i) ((models σ).basis j) = 0 := by
          rw [hf, CompactGroupHarmonic.SchattenSeq.zero_toSesq]
          rfl
        simp only [toAssiamoua_toSesq_basis, smul_eq_zero] at h0
        exact h0.resolve_left (barronWeight_pos γ s σ).ne' }

noncomputable instance instNormedSpace
    [hskel : Fact (TauCeti.IsIrrepSkeleton models)] :
    NormedSpace ℂ (SpectralBarronSpace models γ s A) where
  norm_smul_le c f := by
    have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    rw [norm_def, toAssiamoua_smul, norm_smul, norm_def]

/-! ### Isometric isomorphism onto `𝒮_1(Ĝ, A)` and completeness -/

section IsometricEquiv

/-- Inverse weight rescaling: dividing an element `φ ∈ 𝒮_1(Ĝ, A)` by `(1 + γ(σ)^2)^(s / 2)`
produces an element of `𝒮_1(Ĝ, A)` whenever `s ≥ 0`. -/
noncomputable def unweightAssiamoua (γ : ι → ℝ) (hs : 0 ≤ s) (φ : AssiamouaSpace models 1 A) :
    AssiamouaSpace models 1 A where
  toSesq := weightedSesq γ (-s) φ.toSesq
  mem_schatten := by
    refine (memAssiamouaSpace_one_iff_summable _).mpr ?_
    have hφ := (memAssiamouaSpace_one_iff_summable φ.toSesq).mp φ.mem_schatten
    refine Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (fun x ↦ ?_) hφ
    simp only [weightedSesq_apply, LinearMap.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (barronWeight_pos γ (-s) x.1).le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hle : barronWeight γ (-s) x.1 ≤ 1 := by
      have h1 : 1 ≤ barronWeight γ s x.1 := one_le_barronWeight γ hs x.1
      have hmul := barronWeight_mul_neg γ s x.1
      nlinarith [barronWeight_pos γ (-s) x.1]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hle

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompleteSpace A] in
@[simp]
theorem unweightAssiamoua_toSesq (γ : ι → ℝ) (hs : 0 ≤ s) (φ : AssiamouaSpace models 1 A) :
    (unweightAssiamoua γ hs φ).toSesq = weightedSesq γ (-s) φ.toSesq := by
  unfold unweightAssiamoua; rfl

private theorem fourierSesqOfLp_toLp_fourierSynthesisCont
    (hskel : TauCeti.IsIrrepSkeleton models) (ψ : AssiamouaSpace models 1 A) :
    fourierSesqOfLp models (continuousMapToLp 1 (fourierSynthesisCont ψ)) = ψ.toSesq := by
  ext σ ξ η
  rw [CompactGroupHarmonic.sesq_basis_reconstruct (models σ).basis
      (fourierSesqOfLp models (continuousMapToLp 1 (fourierSynthesisCont ψ)) σ) ξ η,
    CompactGroupHarmonic.sesq_basis_reconstruct (models σ).basis (ψ.toSesq σ) ξ η]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [fourierSesqOfLp_apply_basis,
    fourierCoeffBasis_toLp_fourierSynthesisCont hskel ψ σ a b]

/-- **Isometric isomorphism `𝔅^s_γ(G, A) ≃ₗᵢ[ℂ] 𝒮_1(Ĝ, A)`** for `s ≥ 0`: the weighted Fourier
transform maps `𝔅^s_γ(G, A)` isometrically onto the Assiamoua space `𝒮_1(Ĝ, A)`, with inverse
given by Fourier synthesis of the unweighted coefficients. -/
noncomputable def fourierIsometryEquiv (hskel : TauCeti.IsIrrepSkeleton models) (hs : 0 ≤ s) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    SpectralBarronSpace models γ s A ≃ₗᵢ[ℂ] AssiamouaSpace models 1 A :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  { toFun := toAssiamoua
    invFun := fun φ ↦
      ⟨continuousMapToLp 1 (fourierSynthesisCont (unweightAssiamoua γ hs φ)), by
        rw [MemSpectralBarronSpace_def,
          fourierSesqOfLp_toLp_fourierSynthesisCont hskel (unweightAssiamoua γ hs φ),
          unweightAssiamoua_toSesq, weightedSesq_weightedSesq, add_neg_cancel,
          weightedSesq_zero_order]
        exact φ.mem_schatten⟩
    left_inv := fun f ↦ by
      ext1
      let ψ : AssiamouaSpace models 1 A :=
        ⟨fourierSesqOfLp models f.toLp, f.property.memAssiamouaSpace_one hs⟩
      have hφ : unweightAssiamoua γ hs (toAssiamoua f) = ψ := by
        ext1
        rw [unweightAssiamoua_toSesq, toAssiamoua_toSesq, weightedSesq_weightedSesq,
          neg_add_cancel, weightedSesq_zero_order]
      dsimp only
      rw [hφ]
      refine toLp_fourierSynthesisCont_eq hskel ψ fun σ j i ↦ ?_
      exact fourierSesqOfLp_apply_basis models f.toLp σ i j
    right_inv := fun φ ↦ by
      ext1
      dsimp only
      rw [toAssiamoua_toSesq,
        fourierSesqOfLp_toLp_fourierSynthesisCont hskel (unweightAssiamoua γ hs φ),
        unweightAssiamoua_toSesq, weightedSesq_weightedSesq, add_neg_cancel,
        weightedSesq_zero_order]
    map_add' := toAssiamoua_add
    map_smul' := toAssiamoua_smul
    norm_map' := fun _ ↦ rfl }

@[simp]
theorem fourierIsometryEquiv_apply (hskel : TauCeti.IsIrrepSkeleton models) (hs : 0 ≤ s)
    (f : SpectralBarronSpace models γ s A) :
    fourierIsometryEquiv hskel hs f = toAssiamoua f := by
  unfold fourierIsometryEquiv
  rfl

/-- **Completeness of `𝔅^0_γ(G, A)`**: every Cauchy sequence in `𝔅^0_γ(G, A)` converges in
`𝔅^0_γ(G, A)` via completeness of `𝒮_1(Ĝ, A)` and Fourier inversion. -/
theorem completeSpace_zero (hskel : TauCeti.IsIrrepSkeleton models) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    CompleteSpace (SpectralBarronSpace models γ 0 A) := by
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have huS : CauchySeq (fun n ↦ toAssiamoua (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← toAssiamoua_sub, ← norm_def]
    simpa [dist_eq_norm] using hN m hm n hn
  obtain ⟨φ, hφ⟩ := cauchySeq_tendsto_of_complete huS
  let g : SpectralBarronSpace models γ 0 A :=
    (fourierIsometryEquiv (γ := γ) (A := A) hskel le_rfl).symm φ
  refine ⟨g, ?_⟩
  have hg : toAssiamoua g = φ :=
    (fourierIsometryEquiv (γ := γ) (A := A) hskel le_rfl).apply_symm_apply φ
  rw [Metric.tendsto_nhds] at hφ ⊢
  intro ε hε
  filter_upwards [hφ ε hε] with n hn
  rw [dist_eq_norm, norm_def, toAssiamoua_sub, hg]
  simpa [dist_eq_norm] using hn

/-- **Bessel-type isometric isomorphism `(I - Δ)^s : 𝔅^(2s)_γ(G, A) ≃ₗᵢ[ℂ] 𝔅^0_γ(G, A)`** for
`s > 0`, mapping `f ∈ 𝔅^(2s)_γ(G, A)` to `ℱ⁻¹((1 + γ(σ)^2)^s f̂)`. -/
noncomputable def besselPotentialEquiv (hskel : TauCeti.IsIrrepSkeleton models) {s : ℝ}
    (hs : 0 < s) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    SpectralBarronSpace models γ (2 * s) A ≃ₗᵢ[ℂ] SpectralBarronSpace models γ 0 A :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  (fourierIsometryEquiv hskel (by positivity)).trans
    (fourierIsometryEquiv hskel le_rfl).symm

theorem toAssiamoua_besselPotentialEquiv (hskel : TauCeti.IsIrrepSkeleton models) {s : ℝ}
    (hs : 0 < s) (f : SpectralBarronSpace models γ (2 * s) A) (σ : ι)
    (i j : Fin (models σ).dim) :
    (toAssiamoua (besselPotentialEquiv hskel hs f)).toSesq σ
        ((models σ).basis i) ((models σ).basis j) =
      (1 + γ σ ^ 2) ^ s • fourierCoeffBasis f.toLp (models σ) j i := by
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have h : toAssiamoua (besselPotentialEquiv hskel hs f) = toAssiamoua f :=
    (fourierIsometryEquiv hskel le_rfl).apply_symm_apply _
  have h1 := DFunLike.congr_fun (DFunLike.congr_fun
    (congrFun (congrArg CompactGroupHarmonic.SchattenSeq.toSesq h) σ)
    ((models σ).basis i)) ((models σ).basis j)
  simpa [toAssiamoua_toSesq_basis, barronWeight_two_mul] using h1

/-- **Completeness of `𝔅^s_γ(G, A)` for `s > 0`**: deduced from completeness of `𝔅^0_γ(G, A)` via
the isometric isomorphism `(I - Δ)^(s / 2) : 𝔅^s_γ(G, A) ≃ₗᵢ[ℂ] 𝔅^0_γ(G, A)`. -/
theorem completeSpace_pos (hskel : TauCeti.IsIrrepSkeleton models) {s : ℝ} (hs : 0 < s) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    CompleteSpace (SpectralBarronSpace models γ s A) := by
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  have hcomp0 : CompleteSpace (SpectralBarronSpace models γ 0 A) := completeSpace_zero hskel
  have hs2 : 2 * (s / 2) = s := mul_div_cancel₀ s two_ne_zero
  have e : SpectralBarronSpace models γ s A ≃ₗᵢ[ℂ] SpectralBarronSpace models γ 0 A :=
    hs2 ▸ besselPotentialEquiv hskel (half_pos hs)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu0 : CauchySeq (fun n ↦ e (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, e.norm_map, ← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hu0
  refine ⟨e.symm g₀, ?_⟩
  rw [Metric.tendsto_nhds] at hg₀ ⊢
  intro ε hε
  filter_upwards [hg₀ ε hε] with n hn
  rw [dist_eq_norm, ← e.norm_map, map_sub, e.apply_symm_apply]
  simpa [dist_eq_norm] using hn

noncomputable instance instCompleteSpace [hskel : Fact (TauCeti.IsIrrepSkeleton models)]
    [hs : Fact (0 ≤ s)] :
    CompleteSpace (SpectralBarronSpace models γ s A) := by
  rcases eq_or_lt_of_le hs.out with rfl | hpos
  · exact completeSpace_zero hskel.out
  · exact completeSpace_pos hskel.out hpos

end IsometricEquiv

/-! ### Log-convex interpolation between spectral Barron spaces -/

section Interpolation

/-- **Log-convexity (interpolation) of spectral Barron norms**: for `r ≤ t` and
`s = α r + (1 - α) t` with `0 ≤ α ≤ 1`, every `f ∈ 𝔅^t_γ(G, A)` satisfies
`‖f‖_{𝔅^s_γ} ≤ ‖f‖_{𝔅^r_γ}^α * ‖f‖_{𝔅^t_γ}^(1 - α)`. -/
theorem norm_interpolation {r t α : ℝ} (hrt : r ≤ t)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f : SpectralBarronSpace models γ t A) :
    let s := α * r + (1 - α) * t
    have hsr : MemSpectralBarronSpace models γ r f.toLp := by
      rw [memSpectralBarronSpace_iff_summable]
      refine Summable.of_nonneg_of_le
        (fun x ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ r x.1).le)
          (norm_nonneg _))
        (fun x ↦ ?_) ((memSpectralBarronSpace_iff_summable models γ t f.toLp).mp f.property)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (barronWeight_le_barronWeight γ hrt x.1) (Nat.cast_nonneg _))
        (norm_nonneg _)
    have hst : s ≤ t := by nlinarith
    have hss : MemSpectralBarronSpace models γ s f.toLp := by
      rw [memSpectralBarronSpace_iff_summable]
      refine Summable.of_nonneg_of_le
        (fun x ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ s x.1).le)
          (norm_nonneg _))
        (fun x ↦ ?_) ((memSpectralBarronSpace_iff_summable models γ t f.toLp).mp f.property)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (barronWeight_le_barronWeight γ hst x.1) (Nat.cast_nonneg _))
        (norm_nonneg _)
    ‖(⟨f.toLp, hss⟩ : SpectralBarronSpace models γ s A)‖ ≤
      ‖(⟨f.toLp, hsr⟩ : SpectralBarronSpace models γ r A)‖ ^ α * ‖f‖ ^ (1 - α) := by
  intro s hsr hst hss
  rcases eq_or_lt_of_le hα0 with rfl | hα0_pos
  · have hnorm_eq :
        ‖(⟨f.toLp, hss⟩ : SpectralBarronSpace models γ s A)‖ = ‖f‖ := by
      rw [norm_eq_tsum, norm_eq_tsum]
      refine tsum_congr fun x ↦ ?_
      have hs_eq : s = t := by simp [s]
      congr 2
      exact congrArg (fun u ↦ barronWeight γ u x.1) hs_eq
    rw [hnorm_eq]
    simp
  · rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
    · have hnorm_eq :
          ‖(⟨f.toLp, hss⟩ : SpectralBarronSpace models γ s A)‖ =
            ‖(⟨f.toLp, hsr⟩ : SpectralBarronSpace models γ r A)‖ := by
        rw [norm_eq_tsum, norm_eq_tsum]
        refine tsum_congr fun x ↦ ?_
        have hs_eq : s = r := by simp [s]
        congr 2
        exact congrArg (fun u ↦ barronWeight γ u x.1) hs_eq
      rw [hnorm_eq]
      simp
    · have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1_lt
      let p : ℝ := α⁻¹
      let q : ℝ := (1 - α)⁻¹
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_inv₀ hα0_pos).mpr hα1_lt, ?_⟩
        simp [p, q, add_sub_cancel]
      let u : (Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim) → ℝ :=
        fun x ↦ (((models x.1).dim : ℝ) * barronWeight γ r x.1 *
          ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) ^ α
      let v : (Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim) → ℝ :=
        fun x ↦ (((models x.1).dim : ℝ) * barronWeight γ t x.1 *
          ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) ^ (1 - α)
      have hu_nonneg : ∀ x, 0 ≤ u x := fun x ↦
        Real.rpow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (barronWeight_pos γ r x.1).le) (norm_nonneg _)) _
      have hv_nonneg : ∀ x, 0 ≤ v x := fun x ↦
        Real.rpow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (barronWeight_pos γ t x.1).le) (norm_nonneg _)) _
      have hu_pow : ∀ x, u x ^ p =
          ((models x.1).dim : ℝ) * barronWeight γ r x.1 *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ := by
        intro x
        dsimp only [u, p]
        have hbase : 0 ≤ ((models x.1).dim : ℝ) * barronWeight γ r x.1 *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ r x.1).le) (norm_nonneg _)
        rw [← Real.rpow_mul hbase, mul_inv_cancel₀ hα0_pos.ne', Real.rpow_one]
      have hv_pow : ∀ x, v x ^ q =
          ((models x.1).dim : ℝ) * barronWeight γ t x.1 *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ := by
        intro x
        dsimp only [v, q]
        have hbase : 0 ≤ ((models x.1).dim : ℝ) * barronWeight γ t x.1 *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ t x.1).le) (norm_nonneg _)
        rw [← Real.rpow_mul hbase, mul_inv_cancel₀ h1α_pos.ne', Real.rpow_one]
      have hu_sum : Summable (fun x ↦ u x ^ p) := by
        simp_rw [hu_pow]
        exact (memSpectralBarronSpace_iff_summable models γ r f.toLp).mp hsr
      have hv_sum : Summable (fun x ↦ v x ^ q) := by
        simp_rw [hv_pow]
        exact (memSpectralBarronSpace_iff_summable models γ t f.toLp).mp f.property
      have huv_eq : ∀ x,
          ((models x.1).dim : ℝ) * barronWeight γ s x.1 *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ = u x * v x := by
        intro x
        dsimp only [u, v]
        have hd0 : 0 ≤ ((models x.1).dim : ℝ) := Nat.cast_nonneg _
        have hn0 : 0 ≤ ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ := norm_nonneg _
        have hbr0 : 0 ≤ barronWeight γ r x.1 := (barronWeight_pos γ r x.1).le
        have hbt0 : 0 ≤ barronWeight γ t x.1 := (barronWeight_pos γ t x.1).le
        rw [Real.mul_rpow (by positivity) hn0, Real.mul_rpow hd0 hbr0,
          Real.mul_rpow (by positivity) hn0, Real.mul_rpow hd0 hbt0]
        have hd_pow : ((models x.1).dim : ℝ) ^ α * ((models x.1).dim : ℝ) ^ (1 - α) =
            ((models x.1).dim : ℝ) := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr (models x.1).dim_pos), add_sub_cancel,
            Real.rpow_one]
        have hn_pow :
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ ^ α *
              ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ ^ (1 - α) =
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ := by
          rcases eq_or_lt_of_le hn0 with hn_eq | hn_pos
          · simp [← hn_eq, Real.zero_rpow hα0_pos.ne']
          · rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
        have hw_pow : barronWeight γ r x.1 ^ α * barronWeight γ t x.1 ^ (1 - α) =
            barronWeight γ s x.1 := by
          simp only [barronWeight_def, s]
          rw [← Real.rpow_mul (one_add_sq_pos γ x.1).le,
            ← Real.rpow_mul (one_add_sq_pos γ x.1).le,
            ← Real.rpow_add (one_add_sq_pos γ x.1)]
          congr 1
          ring
        calc
          ((models x.1).dim : ℝ) * barronWeight γ s x.1 *
              ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖
              = (((models x.1).dim : ℝ) ^ α * ((models x.1).dim : ℝ) ^ (1 - α)) *
                  (barronWeight γ r x.1 ^ α * barronWeight γ t x.1 ^ (1 - α)) *
                  (‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ ^ α *
                    ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ ^ (1 - α)) := by
                rw [hd_pow, hw_pow, hn_pow]
          _ = (((models x.1).dim : ℝ) ^ α * barronWeight γ r x.1 ^ α *
                  ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ ^ α) *
                (((models x.1).dim : ℝ) ^ (1 - α) * barronWeight γ t x.1 ^ (1 - α) *
                  ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ ^ (1 - α)) := by
                ring
      rw [norm_eq_tsum (⟨f.toLp, hss⟩ : SpectralBarronSpace models γ s A),
        norm_eq_tsum (⟨f.toLp, hsr⟩ : SpectralBarronSpace models γ r A), norm_eq_tsum f]
      simp_rw [huv_eq, ← hu_pow, ← hv_pow]
      refine Real.tsum_le_of_sum_le
        (fun x ↦ mul_nonneg (hu_nonneg x) (hv_nonneg x)) fun S ↦ ?_
      calc
        ∑ x ∈ S, u x * v x
            ≤ (∑ x ∈ S, u x ^ p) ^ (1 / p) * (∑ x ∈ S, v x ^ q) ^ (1 / q) :=
          Real.inner_le_Lp_mul_Lq_of_nonneg S hpq
            (fun x _ ↦ hu_nonneg x) (fun x _ ↦ hv_nonneg x)
        _ ≤ (∑' x, u x ^ p) ^ α * (∑' x, v x ^ q) ^ (1 - α) := by
          have hp_inv : 1 / p = α := by simp [p]
          have hq_inv : 1 / q = 1 - α := by simp [q]
          rw [hp_inv, hq_inv]
          refine mul_le_mul
            (Real.rpow_le_rpow
              (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hu_nonneg x) p)
              (hu_sum.sum_le_tsum S (fun x _ ↦ Real.rpow_nonneg (hu_nonneg x) p)) hα0)
            (Real.rpow_le_rpow
              (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hv_nonneg x) q)
              (hv_sum.sum_le_tsum S (fun x _ ↦ Real.rpow_nonneg (hv_nonneg x) q)) h1α_pos.le)
            (Real.rpow_nonneg
              (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hv_nonneg x) q) (1 - α))
            (Real.rpow_nonneg
              (tsum_nonneg fun x ↦ Real.rpow_nonneg (hu_nonneg x) p) α)

end Interpolation

/-! ### Boundedness of pseudo-differential operators -/

section PseudoDifferential

/-- Helper bound: if `(1 + γ(σ)^2)^((s - t)/2) * ‖a σ‖ ≤ M` for all `σ`, then
`(1 + γ(σ)^2)^(s / 2) * ‖a σ‖ ≤ M * (1 + γ(σ)^2)^(t / 2)`. -/
private theorem barronWeight_mul_norm_le {β : Type*} [Norm β]
    {γ : ι → ℝ} {s t M : ℝ} {a : ι → β}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M) (σ : ι) :
    barronWeight γ s σ * ‖a σ‖ ≤ M * barronWeight γ t σ := by
  have hw_eq : barronWeight γ s σ = barronWeight γ (s - t) σ * barronWeight γ t σ := by
    rw [← barronWeight_add, sub_add_cancel]
  calc
    barronWeight γ s σ * ‖a σ‖
        = (barronWeight γ (s - t) σ * ‖a σ‖) * barronWeight γ t σ := by
          rw [hw_eq]
          ring
    _ ≤ M * barronWeight γ t σ :=
          mul_le_mul_of_nonneg_right (hM σ) (barronWeight_pos γ t σ).le

/-- Auxiliary element of `𝒮_1(Ĝ, A)` obtained by multiplying Fourier coefficients by a scalar symbol
`a : ι → ℂ`. -/
noncomputable def pseudoDiffScalarAssiamoua (hs : 0 ≤ s) {t : ℝ} (a : ι → ℂ) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M)
    (f : SpectralBarronSpace models γ t A) :
    AssiamouaSpace models 1 A where
  toSesq σ := a σ • fourierSesqOfLp models f.toLp σ
  mem_schatten := by
    refine (memAssiamouaSpace_one_iff_summable _).mpr ?_
    have hfp := (memSpectralBarronSpace_iff_summable models γ t f.toLp).mp f.property
    refine (hfp.mul_left M).of_nonneg_of_le
      (fun x ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) fun x ↦ ?_
    simp only [LinearMap.smul_apply, fourierSesqOfLp_apply_basis, norm_smul]
    have hle : ‖a x.1‖ ≤ M * barronWeight γ t x.1 :=
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_barronWeight γ hs x.1)).trans
        (barronWeight_mul_norm_le hM x.1)
    calc
      ((models x.1).dim : ℝ) *
          (‖a x.1‖ * ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖)
          ≤ ((models x.1).dim : ℝ) * ((M * barronWeight γ t x.1) *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (Nat.cast_nonneg _)
      _ = M * (((models x.1).dim : ℝ) * barronWeight γ t x.1 *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) := by ring

@[simp]
theorem pseudoDiffScalarAssiamoua_toSesq (hs : 0 ≤ s) {t : ℝ} (a : ι → ℂ) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M)
    (f : SpectralBarronSpace models γ t A) :
    (pseudoDiffScalarAssiamoua hs a hM f).toSesq =
      fun σ ↦ a σ • fourierSesqOfLp models f.toLp σ := by
  unfold pseudoDiffScalarAssiamoua; rfl

/-- Pseudo-differential operator `𝔓` with scalar symbol `a : ι → ℂ` acting on
`f ∈ 𝔅^t_γ(G, A)`:
`𝔓 f(x) = ∑_{σ} d_σ a(σ) ∑_{i, j} f̂(σ)(ξ_j^σ, ξ_i^σ) u^σ_{ji}(x)`. -/
noncomputable def pseudoDiffOp (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) {t : ℝ} (a : ι → ℂ) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M)
    (f : SpectralBarronSpace models γ t A) :
    SpectralBarronSpace models γ s A where
  toLp := continuousMapToLp 1
    (fourierSynthesisCont (pseudoDiffScalarAssiamoua hs a hM f))
  property := by
    rw [memSpectralBarronSpace_iff_summable]
    have hfp := (memSpectralBarronSpace_iff_summable models γ t f.toLp).mp f.property
    refine (hfp.mul_left M).of_nonneg_of_le
      (fun x ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ s x.1).le)
        (norm_nonneg _))
      fun x ↦ ?_
    rw [fourierCoeffBasis_toLp_fourierSynthesisCont hskel, pseudoDiffScalarAssiamoua_toSesq]
    simp only [LinearMap.smul_apply, fourierSesqOfLp_apply_basis, norm_smul]
    calc
      ((models x.1).dim : ℝ) * barronWeight γ s x.1 *
          (‖a x.1‖ * ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖)
          = ((models x.1).dim : ℝ) * (barronWeight γ s x.1 * ‖a x.1‖) *
              ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ := by ring
      _ ≤ ((models x.1).dim : ℝ) * (M * barronWeight γ t x.1) *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (barronWeight_mul_norm_le hM x.1)
              (Nat.cast_nonneg (models x.1).dim))
            (norm_nonneg (fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2))
      _ = M * (((models x.1).dim : ℝ) * barronWeight γ t x.1 *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) := by ring

@[simp]
theorem fourierCoeffBasis_pseudoDiffOp (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) {t : ℝ} (a : ι → ℂ) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M)
    (f : SpectralBarronSpace models γ t A) (σ : ι) (j i : Fin (models σ).dim) :
    fourierCoeffBasis (pseudoDiffOp hskel hs a hM f).toLp (models σ) j i =
      a σ • fourierCoeffBasis f.toLp (models σ) j i := by
  unfold pseudoDiffOp
  rw [fourierCoeffBasis_toLp_fourierSynthesisCont hskel, pseudoDiffScalarAssiamoua_toSesq]
  simp only [LinearMap.smul_apply, fourierSesqOfLp_apply_basis]

/-- Norm bound `‖𝔓 f‖_{𝔅^s_γ} ≤ M * ‖f‖_{𝔅^t_γ}` for a pseudo-differential operator with scalar
symbol satisfying `(1 + γ(σ)^2)^((s - t)/2) * ‖a(σ)‖ ≤ M`. -/
theorem norm_pseudoDiffOp_le (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) {t : ℝ} (a : ι → ℂ) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M)
    (f : SpectralBarronSpace models γ t A) :
    ‖pseudoDiffOp hskel hs a hM f‖ ≤ M * ‖f‖ := by
  rw [norm_eq_tsum, norm_eq_tsum, ← tsum_mul_left]
  have hfp := (memSpectralBarronSpace_iff_summable models γ t f.toLp).mp f.property
  have hgp := (memSpectralBarronSpace_iff_summable models γ s
    (pseudoDiffOp hskel hs a hM f).toLp).mp (pseudoDiffOp hskel hs a hM f).property
  refine Summable.tsum_le_tsum (fun x ↦ ?_) hgp (hfp.mul_left M)
  calc
    ((models x.1).dim : ℝ) * barronWeight γ s x.1 *
        ‖fourierCoeffBasis (pseudoDiffOp hskel hs a hM f).toLp
          (models x.1) x.2.1 x.2.2‖
        = ((models x.1).dim : ℝ) * (barronWeight γ s x.1 * ‖a x.1‖) *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ := by
          rw [fourierCoeffBasis_pseudoDiffOp, norm_smul]
          ring
    _ ≤ ((models x.1).dim : ℝ) * (M * barronWeight γ t x.1) *
          ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (barronWeight_mul_norm_le hM x.1)
            (Nat.cast_nonneg (models x.1).dim))
          (norm_nonneg (fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2))
    _ = M * (((models x.1).dim : ℝ) * barronWeight γ t x.1 *
          ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) := by ring

/-- **Boundedness of pseudo-differential operators `𝔓 : 𝔅^t_γ(G, A) →L[ℂ] 𝔅^s_γ(G, A)`** for a
scalar symbol `a : ι → ℂ` satisfying `(1 + γ(σ)^2)^((s - t)/2) * ‖a(σ)‖ ≤ M`. -/
noncomputable def pseudoDiffCLM (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) {t : ℝ} (a : ι → ℂ) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    SpectralBarronSpace models γ t A →L[ℂ] SpectralBarronSpace models γ s A :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous
    { toFun := pseudoDiffOp hskel hs a hM
      map_add' := fun f g ↦ by
        ext1
        refine sub_eq_zero.mp (eq_zero_of_fourierCoeffBasis_eq_zero hskel fun σ j i ↦ ?_)
        simp only [fourierCoeffBasis_sub, toLp_add, fourierCoeffBasis_add,
          fourierCoeffBasis_pseudoDiffOp, smul_add, sub_self]
      map_smul' := fun c f ↦ by
        ext1
        refine sub_eq_zero.mp (eq_zero_of_fourierCoeffBasis_eq_zero hskel fun σ j i ↦ ?_)
        simp only [fourierCoeffBasis_sub, toLp_smul, fourierCoeffBasis_smul,
          fourierCoeffBasis_pseudoDiffOp, RingHom.id_apply]
        rw [smul_comm, sub_self] }
    M
    (norm_pseudoDiffOp_le hskel hs a hM)

@[simp]
theorem pseudoDiffCLM_apply (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) {t : ℝ} (a : ι → ℂ) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M)
    (f : SpectralBarronSpace models γ t A) :
    pseudoDiffCLM hskel hs a hM f = pseudoDiffOp hskel hs a hM f := by
  unfold pseudoDiffCLM
  rfl

/-- Operator norm bound `‖pseudoDiffCLM ...‖ ≤ M` for scalar-symbol pseudo-differential
operators. -/
theorem norm_pseudoDiffCLM_le (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) {t : ℝ} (a : ι → ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    ‖pseudoDiffCLM hskel hs a hM (A := A)‖ ≤ M :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous_norm_le _ hM0 (norm_pseudoDiffOp_le hskel hs a hM)

end PseudoDifferential

end SpectralBarronSpace

end SpectralBarronDef

section PseudoDiffAlgebra

variable {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [SMulCommClass ℂ A A] [CompleteSpace A]
  {models : ι → TauCeti.IrrepModel ℂ G} {γ : ι → ℝ} {s : ℝ}

private def leftMulSesq {models : ι → TauCeti.IrrepModel ℂ G}
    (a : ι → A) (φ : CompactGroupHarmonic.SchattenSesq models A) :
    CompactGroupHarmonic.SchattenSesq models A :=
  fun σ ↦
    { toFun := fun ξ ↦
        { toFun := fun η ↦ a σ * φ σ ξ η
          map_add' := fun η₁ η₂ ↦ by rw [map_add, mul_add]
          map_smul' := fun c η ↦ by rw [map_smul, RingHom.id_apply, mul_smul_comm] }
      map_add' := fun ξ₁ ξ₂ ↦ LinearMap.ext fun η ↦ by
        change a σ * φ σ (ξ₁ + ξ₂) η = a σ * φ σ ξ₁ η + a σ * φ σ ξ₂ η
        rw [map_add, LinearMap.add_apply, mul_add]
      map_smul' := fun c ξ ↦ LinearMap.ext fun η ↦ by
        change a σ * φ σ (c • ξ) η = (starRingEnd ℂ c) • (a σ * φ σ ξ η)
        rw [map_smulₛₗ, LinearMap.smul_apply, mul_smul_comm] }

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompleteSpace A] in
private theorem leftMulSesq_apply {models : ι → TauCeti.IrrepModel ℂ G}
    (a : ι → A) (φ : CompactGroupHarmonic.SchattenSesq models A) (σ : ι)
    (ξ η : EuclideanSpace ℂ (Fin (models σ).dim)) :
    leftMulSesq a φ σ ξ η = a σ * φ σ ξ η := by
  unfold leftMulSesq; rfl

private noncomputable def pseudoDiffAlgebraAssiamoua (hs : 0 ≤ s) {t : ℝ} (a : ι → A) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M)
    (f : SpectralBarronSpace models γ t A) :
    AssiamouaSpace models 1 A where
  toSesq := leftMulSesq a (fourierSesqOfLp models f.toLp)
  mem_schatten := by
    refine (memAssiamouaSpace_one_iff_summable _).mpr ?_
    have hfp := (memSpectralBarronSpace_iff_summable models γ t f.toLp).mp f.property
    refine (hfp.mul_left M).of_nonneg_of_le
      (fun x ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) fun x ↦ ?_
    simp only [leftMulSesq_apply, fourierSesqOfLp_apply_basis]
    have hnorm : ‖a x.1 * fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ ≤
        ‖a x.1‖ * ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ := norm_mul_le _ _
    have hle : ‖a x.1‖ ≤ M * barronWeight γ t x.1 :=
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_barronWeight γ hs x.1)).trans
        (SpectralBarronSpace.barronWeight_mul_norm_le hM x.1)
    calc
      ((models x.1).dim : ℝ) *
          ‖a x.1 * fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖
          ≤ ((models x.1).dim : ℝ) *
              (‖a x.1‖ * ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) :=
        mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
      _ ≤ ((models x.1).dim : ℝ) * ((M * barronWeight γ t x.1) *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (Nat.cast_nonneg _)
      _ = M * (((models x.1).dim : ℝ) * barronWeight γ t x.1 *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) := by ring

private theorem pseudoDiffAlgebraAssiamoua_toSesq (hs : 0 ≤ s) {t : ℝ} (a : ι → A) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M)
    (f : SpectralBarronSpace models γ t A) :
    (pseudoDiffAlgebraAssiamoua hs a hM f).toSesq =
      leftMulSesq a (fourierSesqOfLp models f.toLp) := by
  unfold pseudoDiffAlgebraAssiamoua; rfl

private noncomputable def pseudoDiffAlgebraOp (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) {t : ℝ} (a : ι → A) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M)
    (f : SpectralBarronSpace models γ t A) :
    SpectralBarronSpace models γ s A where
  toLp := continuousMapToLp 1 (fourierSynthesisCont (pseudoDiffAlgebraAssiamoua hs a hM f))
  property := by
    rw [memSpectralBarronSpace_iff_summable]
    have hfp := (memSpectralBarronSpace_iff_summable models γ t f.toLp).mp f.property
    refine (hfp.mul_left M).of_nonneg_of_le
      (fun x ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ s x.1).le)
        (norm_nonneg _))
      fun x ↦ ?_
    rw [fourierCoeffBasis_toLp_fourierSynthesisCont hskel,
      pseudoDiffAlgebraAssiamoua_toSesq, leftMulSesq_apply, fourierSesqOfLp_apply_basis]
    calc
      ((models x.1).dim : ℝ) * barronWeight γ s x.1 *
          ‖a x.1 * fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖
          = ((models x.1).dim : ℝ) * (barronWeight γ s x.1 *
              ‖a x.1 * fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) := by ring
      _ ≤ ((models x.1).dim : ℝ) * (barronWeight γ s x.1 *
              (‖a x.1‖ * ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (barronWeight_pos γ s x.1).le)
          (Nat.cast_nonneg _)
      _ = ((models x.1).dim : ℝ) * (barronWeight γ s x.1 * ‖a x.1‖) *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ := by ring
      _ ≤ ((models x.1).dim : ℝ) * (M * barronWeight γ t x.1) *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (SpectralBarronSpace.barronWeight_mul_norm_le hM x.1)
            (Nat.cast_nonneg _)) (norm_nonneg _)
      _ = M * (((models x.1).dim : ℝ) * barronWeight γ t x.1 *
            ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) := by ring

private theorem fourierCoeffBasis_pseudoDiffAlgebraOp
    (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) {t : ℝ} (a : ι → A) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M)
    (f : SpectralBarronSpace models γ t A) (σ : ι) (j i : Fin (models σ).dim) :
    fourierCoeffBasis (pseudoDiffAlgebraOp hskel hs a hM f).toLp (models σ) j i =
      a σ * fourierCoeffBasis f.toLp (models σ) j i := by
  unfold pseudoDiffAlgebraOp
  rw [fourierCoeffBasis_toLp_fourierSynthesisCont hskel,
    pseudoDiffAlgebraAssiamoua_toSesq, leftMulSesq_apply, fourierSesqOfLp_apply_basis]

private theorem norm_pseudoDiffAlgebraOp_le (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) {t : ℝ} (a : ι → A) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M)
    (f : SpectralBarronSpace models γ t A) :
    ‖pseudoDiffAlgebraOp hskel hs a hM f‖ ≤ M * ‖f‖ := by
  rw [SpectralBarronSpace.norm_eq_tsum, SpectralBarronSpace.norm_eq_tsum, ← tsum_mul_left]
  have hfp := (memSpectralBarronSpace_iff_summable models γ t f.toLp).mp f.property
  have hgp := (memSpectralBarronSpace_iff_summable models γ s
    (pseudoDiffAlgebraOp hskel hs a hM f).toLp).mp
    (pseudoDiffAlgebraOp hskel hs a hM f).property
  refine Summable.tsum_le_tsum (fun x ↦ ?_) hgp (hfp.mul_left M)
  rw [fourierCoeffBasis_pseudoDiffAlgebraOp]
  calc
    ((models x.1).dim : ℝ) * barronWeight γ s x.1 *
        ‖a x.1 * fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖
        = ((models x.1).dim : ℝ) * (barronWeight γ s x.1 *
            ‖a x.1 * fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) := by ring
    _ ≤ ((models x.1).dim : ℝ) * (barronWeight γ s x.1 *
            (‖a x.1‖ * ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (barronWeight_pos γ s x.1).le)
        (Nat.cast_nonneg _)
    _ = ((models x.1).dim : ℝ) * (barronWeight γ s x.1 * ‖a x.1‖) *
          ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ := by ring
    _ ≤ ((models x.1).dim : ℝ) * (M * barronWeight γ t x.1) *
          ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (SpectralBarronSpace.barronWeight_mul_norm_le hM x.1)
          (Nat.cast_nonneg _)) (norm_nonneg _)
    _ = M * (((models x.1).dim : ℝ) * barronWeight γ t x.1 *
          ‖fourierCoeffBasis f.toLp (models x.1) x.2.1 x.2.2‖) := by ring

/-- **Boundedness of pseudo-differential operators `𝔓 : 𝔅^t_γ(G, A) →L[ℂ] 𝔅^s_γ(G, A)`** for a
Banach-algebra-valued symbol `a : ι → A` acting by left multiplication when
`(1 + γ(σ)^2)^((s - t)/2) * ‖a(σ)‖_A ≤ M`. -/
noncomputable def SpectralBarronSpace.pseudoDiffAlgebraCLM
    (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) {t : ℝ} (a : ι → A) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    SpectralBarronSpace models γ t A →L[ℂ] SpectralBarronSpace models γ s A :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous
    { toFun := pseudoDiffAlgebraOp hskel hs a hM
      map_add' := fun f g ↦ by
        ext1
        refine sub_eq_zero.mp (eq_zero_of_fourierCoeffBasis_eq_zero hskel fun σ j i ↦ ?_)
        simp only [fourierCoeffBasis_sub, SpectralBarronSpace.toLp_add, fourierCoeffBasis_add,
          fourierCoeffBasis_pseudoDiffAlgebraOp, mul_add, sub_self]
      map_smul' := fun c f ↦ by
        ext1
        refine sub_eq_zero.mp (eq_zero_of_fourierCoeffBasis_eq_zero hskel fun σ j i ↦ ?_)
        simp only [fourierCoeffBasis_sub, SpectralBarronSpace.toLp_smul, fourierCoeffBasis_smul,
          fourierCoeffBasis_pseudoDiffAlgebraOp, RingHom.id_apply, mul_smul_comm, sub_self] }
    M
    (norm_pseudoDiffAlgebraOp_le hskel hs a hM)

@[simp]
theorem SpectralBarronSpace.fourierCoeffBasis_pseudoDiffAlgebraCLM
    (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) {t : ℝ} (a : ι → A) {M : ℝ}
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M)
    (f : SpectralBarronSpace models γ t A) (σ : ι) (j i : Fin (models σ).dim) :
    fourierCoeffBasis (SpectralBarronSpace.pseudoDiffAlgebraCLM hskel hs a hM f).toLp
        (models σ) j i =
      a σ * fourierCoeffBasis f.toLp (models σ) j i := by
  unfold SpectralBarronSpace.pseudoDiffAlgebraCLM
  exact fourierCoeffBasis_pseudoDiffAlgebraOp hskel hs a hM f σ j i

/-- Operator norm bound `‖pseudoDiffAlgebraCLM ...‖ ≤ M` for Banach-algebra-symbol
pseudo-differential operators. -/
theorem SpectralBarronSpace.norm_pseudoDiffAlgebraCLM_le
    (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) {t : ℝ} (a : ι → A) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ σ : ι, barronWeight γ (s - t) σ * ‖a σ‖ ≤ M) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    ‖SpectralBarronSpace.pseudoDiffAlgebraCLM (models := models) (γ := γ) hskel hs a hM‖ ≤ M := by
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  exact LinearMap.mkContinuous_norm_le _ hM0 (norm_pseudoDiffAlgebraOp_le hskel hs a hM)

end PseudoDiffAlgebra

end Papers.arxiv_2512_12382
