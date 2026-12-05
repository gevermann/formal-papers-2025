module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf and Humberto Rafeiro,
   "Integral Operators on Generalized Weighted Central Morrey Spaces over Local Fields",
   arXiv:2506.11494 (v1), https://arxiv.org/abs/2506.11494. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11494.LocalFieldHaar

/-!
# Homogeneous Integral Kernels, Radialization, and Kernel Series Constants over Local Fields

Over a nonarchimedean local field $K$ with normalized absolute value $\lvert \cdot \rvert_K$,
residue cardinality $q = \lvert \kappa_K \rvert$, and normalized additive Haar measure $\mu_K$, a
nonnegative measurable kernel $\mathscr{K} : (0, \infty) \times (0, \infty) \to \mathbb{R}$
homogeneous of degree $-1$ (`Papers.arxiv_2506_11494.IsHardyHilbertKernel`) induces the
Hardy--Hilbert-type integral operator (`Papers.arxiv_2506_11494.hardyHilbertOp` and
`Papers.arxiv_2506_11494.eHardyHilbertOp`)
$$\mathscr{T} f(s) = \int_{K \setminus \{0\}} \mathscr{K}(\lvert s \rvert_K, \lvert t \rvert_K)
  \,f(t)\,d\mu_K(t) \qquad (s \in K \setminus \{0\}).$$
Because $\lvert \cdot \rvert_K$ takes values in $q^{\mathbb{Z}} \cup \{0\}$ with clopen spherical
fibers $S^k$, every composition $(s, t) \mapsto \mathscr{K}(\lvert s \rvert_K, \lvert t \rvert_K)$
and every radial function (`Papers.arxiv_2506_11494.IsRadial`) is Borel measurable. Specializing
$\mathscr{K}$ recovers the local-field Hardy, Hilbert, and Hardy--Littlewood--P\'olya operators
(`Papers.arxiv_2506_11494.localHardyOp`, `Papers.arxiv_2506_11494.localHilbertOp`,
`Papers.arxiv_2506_11494.localHLPOp`).
Spherical averaging (`Papers.arxiv_2506_11494.sphericalAvg`,
`Papers.arxiv_2506_11494.eSphericalAvg`) satisfies $\mathscr{T}\bar{f} = \mathscr{T}f$ by Haar
scaling and Tonelli--Fubini interchange, and the series constant $C_{r, q}$
(`Papers.arxiv_2506_11494.kernelConst`, `Papers.arxiv_2506_11494.eKernelConst`) converges with
explicit closed forms for $1 < r < \infty$, $\alpha > 0$, and $\alpha + 1 < r$.

## Main declarations

* `Papers.arxiv_2506_11494.IsHardyHilbertKernel`,
  `Papers.arxiv_2506_11494.measurable_comp_normalizedAbsoluteValue`,
  `Papers.arxiv_2506_11494.measurable_kernel_normalizedAbsoluteValue_prod`,
  `Papers.arxiv_2506_11494.hardyHilbertOp`,
  `Papers.arxiv_2506_11494.eHardyHilbertOp`,
  `Papers.arxiv_2506_11494.enorm_hardyHilbertOp_le_eHardyHilbertOp`,
  `Papers.arxiv_2506_11494.integrableOn_hardyHilbert_iff_eHardyHilbertOp_lt_top`,
  `Papers.arxiv_2506_11494.eHardyHilbertOp_eq_lintegral_mulLeft`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_eq_integral_mulLeft`,
  `Papers.arxiv_2506_11494.eHardyHilbertOp_eq_tsum_valuationSphere`: homogeneous kernels of degree
  $-1$, measurability on $K$ and $K \times K$, Hardy--Hilbert-type operators, and multiplicative
  scaling.
* `Papers.arxiv_2506_11494.hardyKernel`,
  `Papers.arxiv_2506_11494.isHardyHilbertKernel_hardyKernel`,
  `Papers.arxiv_2506_11494.localHardyOp`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_hardyKernel_eq`,
  `Papers.arxiv_2506_11494.hilbertKernel`,
  `Papers.arxiv_2506_11494.isHardyHilbertKernel_hilbertKernel`,
  `Papers.arxiv_2506_11494.localHilbertOp`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_hilbertKernel_eq`,
  `Papers.arxiv_2506_11494.hlpKernel`,
  `Papers.arxiv_2506_11494.isHardyHilbertKernel_hlpKernel`,
  `Papers.arxiv_2506_11494.localHLPOp`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_hlpKernel_eq`,
  `Papers.arxiv_2506_11494.localHLPOp_eq_integral_univ`: Hardy, Hilbert, and
  Hardy--Littlewood--P\'olya kernels and operators.
* `Papers.arxiv_2506_11494.IsRadial`, `Papers.arxiv_2506_11494.sphericalAvg`,
  `Papers.arxiv_2506_11494.eSphericalAvg`, `Papers.arxiv_2506_11494.isRadial_sphericalAvg`,
  `Papers.arxiv_2506_11494.sphericalAvg_eq_self_of_isRadial`,
  `Papers.arxiv_2506_11494.sphericalAvg_eq_setIntegral_valuationSphere_zero`,
  `Papers.arxiv_2506_11494.aestronglyMeasurable_sphericalAvg`,
  `Papers.arxiv_2506_11494.sphericalAvg_congr_ae`,
  `Papers.arxiv_2506_11494.norm_sphericalAvg_le_sphericalAvg_abs`,
  `Papers.arxiv_2506_11494.eHardyHilbertOp_eSphericalAvg_eq`,
  `Papers.arxiv_2506_11494.ofReal_sphericalAvg_abs_eq_eSphericalAvg`,
  `Papers.arxiv_2506_11494.eHardyHilbertOp_sphericalAvg_abs_eq`,
  `Papers.arxiv_2506_11494.integrableOn_hardyHilbert_sphericalAvg_of_integrableOn`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_sphericalAvg_eq`: radial functions, spherical average,
  unit-sphere formula, and Tonelli/Fubini radialization identities.
* `Papers.arxiv_2506_11494.kernelSeriesTerm`, `Papers.arxiv_2506_11494.eKernelConst`,
  `Papers.arxiv_2506_11494.SummableKernelSeries`, `Papers.arxiv_2506_11494.kernelConst`,
  `Papers.arxiv_2506_11494.eKernelConst_lt_top_iff_summable`,
  `Papers.arxiv_2506_11494.ofReal_kernelConst`, `Papers.arxiv_2506_11494.toReal_eKernelConst`,
  `Papers.arxiv_2506_11494.summableKernelSeries_hlpKernel`,
  `Papers.arxiv_2506_11494.eKernelConst_hlpKernel_lt_top`,
  `Papers.arxiv_2506_11494.kernelConst_hlpKernel_eq`,
  `Papers.arxiv_2506_11494.summableKernelSeries_hardyKernel`,
  `Papers.arxiv_2506_11494.eKernelConst_hardyKernel_lt_top`,
  `Papers.arxiv_2506_11494.kernelConst_hardyKernel_eq`,
  `Papers.arxiv_2506_11494.summableKernelSeries_hilbertKernel`,
  `Papers.arxiv_2506_11494.eKernelConst_hilbertKernel_lt_top`: series constant $C_{r, q}$ and
  evaluations.

## Source correspondence

* `Central_Morrey_spaces_with_power_weights.tex`
  (`arXiv:2506.11494v1`):
  - Section 1 (`\label{Behera1}`, `\label{Behera2}`): local-field Hardy and
    Hardy--Littlewood--P\'olya operators over $K$.
  - Section 4 (`\label{sec:4}`, `\label{H1}`, `\label{ch4_homo}`, `\label{ch4_Hardy}`,
    `\label{ch4_Hilbert}`, `\label{Hardy_Littlewood}`, `\label{samegandf}`): homogeneous kernels of
    degree $-1$, operator $\mathscr{T}$, Hardy/Hilbert/HLP specializations, radial functions,
    spherical average $\bar{f}$, and $\mathscr{T}\bar{f} = \mathscr{T}f$.
  - Section 5 (`\label{sec:5}`, `\label{Main_Thm_1}`): multiplicative change of variables, shell
    expansion of $\mathscr{T}f$, and series constant $C_{r, q}$.
  - Section 6: convergence and closed-form evaluation of $C_{r, q}$ when $\alpha + 1 < r$.
-/

public section

open Filter MeasureTheory Set Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise

namespace Papers.arxiv_2506_11494

open scoped Papers.arxiv_2506_11494

/-! ### 1. Homogeneous Kernels of Degree $-1$ and Hardy--Hilbert-Type Operators -/

section HomogeneousKernels

/-- A kernel $K_{\mathrm{ker}} : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a Hardy--Hilbert
kernel if on $(0, \infty) \times (0, \infty)$ it is nonnegative, Borel measurable, and homogeneous
of degree $-1$. -/
@[expose] def IsHardyHilbertKernel (K_ker : ℝ → ℝ → ℝ) : Prop :=
  (∀ s > 0, ∀ t > 0, 0 ≤ K_ker s t) ∧
    Measurable ((Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).domRestrict (Function.uncurry K_ker)) ∧
    ∀ ξ > 0, ∀ s > 0, ∀ t > 0, K_ker (ξ * s) (ξ * t) = ξ⁻¹ * K_ker s t

/-- Defining formula for `IsHardyHilbertKernel`. -/
theorem isHardyHilbertKernel_def (K_ker : ℝ → ℝ → ℝ) :
    IsHardyHilbertKernel K_ker = ((∀ s > 0, ∀ t > 0, 0 ≤ K_ker s t) ∧
      Measurable ((Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).domRestrict (Function.uncurry K_ker)) ∧
      ∀ ξ > 0, ∀ s > 0, ∀ t > 0, K_ker (ξ * s) (ξ * t) = ξ⁻¹ * K_ker s t) := rfl

@[simp, grind =] theorem isHardyHilbertKernel_iff {K_ker : ℝ → ℝ → ℝ} :
    IsHardyHilbertKernel K_ker ↔ (∀ s > 0, ∀ t > 0, 0 ≤ K_ker s t) ∧
      Measurable ((Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).domRestrict (Function.uncurry K_ker)) ∧
      ∀ ξ > 0, ∀ s > 0, ∀ t > 0, K_ker (ξ * s) (ξ * t) = ξ⁻¹ * K_ker s t := Iff.rfl

/-- Nonnegativity of a Hardy--Hilbert kernel on $(0, \infty) \times (0, \infty)$. -/
theorem IsHardyHilbertKernel.nonneg {K_ker : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K_ker)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : 0 ≤ K_ker s t := hK.1 s hs t ht
/-- Measurability of a Hardy--Hilbert kernel restricted to $(0, \infty) \times (0, \infty)$. -/
theorem IsHardyHilbertKernel.measurable_restrict {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) :
    Measurable ((Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).domRestrict (Function.uncurry K_ker)) :=
  hK.2.1
/-- Degree-$(-1)$ homogeneity of a Hardy--Hilbert kernel on $(0, \infty) \times (0, \infty)$. -/
theorem IsHardyHilbertKernel.homog {K_ker : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K_ker)
    {ξ s t : ℝ} (hξ : 0 < ξ) (hs : 0 < s) (ht : 0 < t) :
    K_ker (ξ * s) (ξ * t) = ξ⁻¹ * K_ker s t := hK.2.2 ξ hξ s hs t ht

section DiscreteShellMeasurability
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (K) in
private def shellPiece : Option ℤ → Set K | none => {0} | some k => TauCeti.valuationSphere K k

variable (K) in
private noncomputable def shellAbsVal : Option ℤ → ℝ
  | none => 0 | some k => (Nat.card 𝓀[K] : ℝ) ^ (-k)

private lemma coe_real_normalizedAbsoluteValue_pos {x : K} (hx : x ≠ 0) :
    (0 : ℝ) < (TauCeti.normalizedAbsoluteValue K x : ℝ) := by
  exact_mod_cast (TauCeti.normalizedAbsoluteValue K).pos hx
private lemma ofReal_coe_normalizedAbsoluteValue (x : K) :
    ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K x : ℝ) =
      (TauCeti.normalizedAbsoluteValue K x : ℝ≥0∞) := by
  change ENNReal.ofReal (((TauCeti.normalizedAbsoluteValue K x : ℚ≥0) : ℝ≥0) : ℝ) =
    (((TauCeti.normalizedAbsoluteValue K x : ℚ≥0) : ℝ≥0) : ℝ≥0∞)
  exact ENNReal.ofReal_coe_nnreal
private lemma setOf_normalizedAbsoluteValue_eq_valuationSphere {k : ℤ} {x : K}
    (hx : x ∈ TauCeti.valuationSphere K k) :
    {y : K | TauCeti.normalizedAbsoluteValue K y = TauCeti.normalizedAbsoluteValue K x} =
      TauCeti.valuationSphere K k := by
  ext y; rw [mem_ofPred_eq, TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hx,
    TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq]
private lemma one_sub_inv_residueCard_ennreal_ne_zero :
    (1 : ℝ≥0∞) - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≠ 0 :=
  (tsub_pos_iff_lt.mpr (ENNReal.inv_lt_one.mpr (by exact_mod_cast one_lt_residueCard (K := K)))).ne'
private lemma one_sub_inv_residueCard_ennreal_ne_top :
    (1 : ℝ≥0∞) - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≠ ∞ := (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
private lemma measurableSet_singleton_zero [MeasurableSpace K] [OpensMeasurableSpace K] :
    MeasurableSet ({0} : Set K) := by
  rw [← compl_compl ({0} : Set K), ← iUnion_valuationSphere_eq_compl_zero]
  exact (MeasurableSet.iUnion measurableSet_valuationSphere).compl
private lemma measurableSet_shellPiece [MeasurableSpace K] [OpensMeasurableSpace K] (o : Option ℤ) :
    MeasurableSet (shellPiece K o) := by
  cases o with
  | none => exact measurableSet_singleton_zero
  | some k => exact measurableSet_valuationSphere k
private lemma mem_shellPiece_exists (x : K) : ∃ o : Option ℤ, x ∈ shellPiece K o := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨none, rfl⟩
  · obtain ⟨k, hk⟩ := exists_mem_valuationSphere_of_ne_zero hx; exact ⟨some k, hk⟩
private lemma normalizedAbsoluteValue_eq_shellAbsVal {o : Option ℤ} {x : K}
    (hx : x ∈ shellPiece K o) :
    (TauCeti.normalizedAbsoluteValue K x : ℝ) = shellAbsVal K o := by
  cases o with
  | none => rcases hx with rfl; simp [shellAbsVal]
  | some k => exact mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq.mp hx

/-- Every composition $x \mapsto g(\lvert x \rvert_K)$ with $g : \mathbb{R} \to \beta$ is measurable
on $K$. -/
theorem measurable_comp_normalizedAbsoluteValue [MeasurableSpace K] [OpensMeasurableSpace K]
    {β : Type*} [MeasurableSpace β] (g : ℝ → β) :
    Measurable (fun x : K ↦ g (TauCeti.normalizedAbsoluteValue K x : ℝ)) := by
  intro E _
  have hpre : (fun x : K ↦ g (TauCeti.normalizedAbsoluteValue K x : ℝ)) ⁻¹' E =
      ⋃ o : Option ℤ, ⋃ (_ : g (shellAbsVal K o) ∈ E), shellPiece K o := by
    ext x; simp only [mem_preimage, mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨o, hoE, hxo⟩ ↦ by rwa [normalizedAbsoluteValue_eq_shellAbsVal hxo]⟩
    obtain ⟨o, hxo⟩ := mem_shellPiece_exists x
    rw [normalizedAbsoluteValue_eq_shellAbsVal hxo] at hx; exact ⟨o, hx, hxo⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun o ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_shellPiece o

/-- Joint measurability of $(s, t) \mapsto K_{\mathrm{ker}}(\lvert s \rvert_K, \lvert t \rvert_K)$
on $K \times K$. -/
theorem measurable_kernel_normalizedAbsoluteValue_prod [MeasurableSpace K] [OpensMeasurableSpace K]
    {β : Type*} [MeasurableSpace β] (K_ker : ℝ → ℝ → β) :
    Measurable (fun p : K × K ↦ K_ker (TauCeti.normalizedAbsoluteValue K p.1 : ℝ)
      (TauCeti.normalizedAbsoluteValue K p.2 : ℝ)) := by
  intro E _
  have hpre : (fun p : K × K ↦ K_ker (TauCeti.normalizedAbsoluteValue K p.1 : ℝ)
        (TauCeti.normalizedAbsoluteValue K p.2 : ℝ)) ⁻¹' E =
      ⋃ q : Option ℤ × Option ℤ, ⋃ (_ : K_ker (shellAbsVal K q.1) (shellAbsVal K q.2) ∈ E),
        shellPiece K q.1 ×ˢ shellPiece K q.2 := by
    ext ⟨x, y⟩; simp only [mem_preimage, mem_iUnion, mem_prod, exists_prop]
    refine ⟨fun hxy ↦ ?_, fun ⟨⟨o₁, o₂⟩, hE, hx, hy⟩ ↦ ?_⟩
    · obtain ⟨o₁, hx⟩ := mem_shellPiece_exists x; obtain ⟨o₂, hy⟩ := mem_shellPiece_exists y
      rw [normalizedAbsoluteValue_eq_shellAbsVal hx,
        normalizedAbsoluteValue_eq_shellAbsVal hy] at hxy
      exact ⟨(o₁, o₂), hxy, hx, hy⟩
    · rwa [normalizedAbsoluteValue_eq_shellAbsVal hx, normalizedAbsoluteValue_eq_shellAbsVal hy]
  rw [hpre]; exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
    (measurableSet_shellPiece q.1).prod (measurableSet_shellPiece q.2)

/-- Right-slice measurability of $t \mapsto K_{\mathrm{ker}}(\lvert s \rvert_K, \lvert t \rvert_K)$
on $K$. -/
theorem measurable_kernel_normalizedAbsoluteValue_right [MeasurableSpace K] [OpensMeasurableSpace K]
    (K_ker : ℝ → ℝ → ℝ) (s : K) :
    Measurable (fun t : K ↦ K_ker (TauCeti.normalizedAbsoluteValue K s : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ)) :=
  measurable_comp_normalizedAbsoluteValue (K_ker (TauCeti.normalizedAbsoluteValue K s : ℝ))

/-- Left-slice measurability of $s \mapsto K_{\mathrm{ker}}(\lvert s \rvert_K, \lvert t \rvert_K)$
on $K$. -/
theorem measurable_kernel_normalizedAbsoluteValue_left [MeasurableSpace K] [OpensMeasurableSpace K]
    (K_ker : ℝ → ℝ → ℝ) (t : K) :
    Measurable (fun s : K ↦ K_ker (TauCeti.normalizedAbsoluteValue K s : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ)) :=
  measurable_comp_normalizedAbsoluteValue (K_ker · (TauCeti.normalizedAbsoluteValue K t : ℝ))

private lemma kernel_normalizedAbsoluteValue_mulLeft {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {x τ : K} (hx : x ≠ 0) (hτ : τ ≠ 0) :
    K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
        (TauCeti.normalizedAbsoluteValue K (x * τ) : ℝ) =
      (TauCeti.normalizedAbsoluteValue K x : ℝ)⁻¹ *
        K_ker 1 (TauCeti.normalizedAbsoluteValue K τ : ℝ) := by
  have h := hK.homog (coe_real_normalizedAbsoluteValue_pos hx) zero_lt_one
    (coe_real_normalizedAbsoluteValue_pos hτ)
  rwa [mul_one, ← NNRat.cast_mul, ← map_mul] at h
end DiscreteShellMeasurability

section HardyHilbertOperators
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma ae_ne_zero : ∀ᵐ x ∂(TauCeti.localAddHaar K), x ≠ 0 := by
  rw [ae_iff, show {a : K | ¬ a ≠ 0} = {0} by ext; simp]
  exact TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField (TauCeti.localAddHaar K) 0
private lemma measurableSet_compl_zero : MeasurableSet ({0}ᶜ : Set K) :=
  measurableSet_singleton_zero.compl

variable (K) in
/-- The Hardy--Hilbert-type integral operator $\mathscr{T}$ on a nonarchimedean local field $K$,
defined for $s \ne 0$ by $\int_{K \setminus \{0\}} K_{\mathrm{ker}}(\lvert s \rvert_K,
\lvert t \rvert_K)\,f(t)\,d\mu_K(t)$ and guarded to $0$ at $s = 0$. -/
@[expose] noncomputable def hardyHilbertOp (K_ker : ℝ → ℝ → ℝ) (f : K → ℝ) (s : K) : ℝ :=
  @ite ℝ (s = 0) (Classical.propDecidable (s = 0)) 0
    (∫ t in ({0}ᶜ : Set K), K_ker (TauCeti.normalizedAbsoluteValue K s : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t ∂(TauCeti.localAddHaar K))

/-- Defining formula for `hardyHilbertOp`. -/
theorem hardyHilbertOp_def (K_ker : ℝ → ℝ → ℝ) (f : K → ℝ) (s : K) :
    hardyHilbertOp K K_ker f s = @ite ℝ (s = 0) (Classical.propDecidable (s = 0)) 0
      (∫ t in ({0}ᶜ : Set K), K_ker (TauCeti.normalizedAbsoluteValue K s : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t ∂(TauCeti.localAddHaar K)) := rfl
@[simp, grind =] theorem hardyHilbertOp_zero (K_ker : ℝ → ℝ → ℝ) (f : K → ℝ) :
    hardyHilbertOp K K_ker f 0 = 0 := by simp [hardyHilbertOp_def]
/-- Evaluation of `hardyHilbertOp` away from $0$. -/
theorem hardyHilbertOp_of_ne_zero (K_ker : ℝ → ℝ → ℝ) (f : K → ℝ) {s : K} (hs : s ≠ 0) :
    hardyHilbertOp K K_ker f s = ∫ t in ({0}ᶜ : Set K),
      K_ker (TauCeti.normalizedAbsoluteValue K s : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t ∂(TauCeti.localAddHaar K) := by
  simp [hardyHilbertOp_def, hs]

/-- Almost-everywhere congruence for `hardyHilbertOp` under `localAddHaar K`. -/
theorem hardyHilbertOp_congr_ae (K_ker : ℝ → ℝ → ℝ) {f₁ f₂ : K → ℝ}
    (h : f₁ =ᵐ[TauCeti.localAddHaar K] f₂) :
    hardyHilbertOp K K_ker f₁ = hardyHilbertOp K K_ker f₂ := by
  ext s; rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [hardyHilbertOp_of_ne_zero _ _ hs, hardyHilbertOp_of_ne_zero _ _ hs]
    exact setIntegral_congr_ae measurableSet_compl_zero (h.mono fun _ ht _ ↦ by rw [ht])

variable (K) in
/-- Extended-nonnegative-real majorant of `hardyHilbertOp`. -/
@[expose] noncomputable def eHardyHilbertOp (K_ker : ℝ → ℝ → ℝ) (f : K → ℝ) (s : K) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (s = 0) (Classical.propDecidable (s = 0)) 0
    (∫⁻ t in ({0}ᶜ : Set K), ENNReal.ofReal (K_ker (TauCeti.normalizedAbsoluteValue K s : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ)) * ‖f t‖ₑ ∂(TauCeti.localAddHaar K))

/-- Defining formula for `eHardyHilbertOp`. -/
theorem eHardyHilbertOp_def (K_ker : ℝ → ℝ → ℝ) (f : K → ℝ) (s : K) :
    eHardyHilbertOp K K_ker f s = @ite ℝ≥0∞ (s = 0) (Classical.propDecidable (s = 0)) 0
      (∫⁻ t in ({0}ᶜ : Set K), ENNReal.ofReal (K_ker (TauCeti.normalizedAbsoluteValue K s : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ)) * ‖f t‖ₑ ∂(TauCeti.localAddHaar K)) := rfl
@[simp, grind =] theorem eHardyHilbertOp_zero (K_ker : ℝ → ℝ → ℝ) (f : K → ℝ) :
    eHardyHilbertOp K K_ker f 0 = 0 := by simp [eHardyHilbertOp_def]
/-- Evaluation of `eHardyHilbertOp` away from $0$. -/
theorem eHardyHilbertOp_of_ne_zero (K_ker : ℝ → ℝ → ℝ) (f : K → ℝ) {s : K} (hs : s ≠ 0) :
    eHardyHilbertOp K K_ker f s = ∫⁻ t in ({0}ᶜ : Set K),
      ENNReal.ofReal (K_ker (TauCeti.normalizedAbsoluteValue K s : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ)) * ‖f t‖ₑ ∂(TauCeti.localAddHaar K) := by
  simp [eHardyHilbertOp_def, hs]

/-- Almost-everywhere congruence for `eHardyHilbertOp`. -/
theorem eHardyHilbertOp_congr_ae (K_ker : ℝ → ℝ → ℝ) {f₁ f₂ : K → ℝ}
    (h : f₁ =ᵐ[TauCeti.localAddHaar K] f₂) :
    eHardyHilbertOp K K_ker f₁ = eHardyHilbertOp K K_ker f₂ := by
  ext s; rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [eHardyHilbertOp_of_ne_zero _ _ hs, eHardyHilbertOp_of_ne_zero _ _ hs]
    exact lintegral_congr_ae ((ae_restrict_of_ae h).mono fun _ ht ↦ by dsimp only; rw [ht])

/-- Pointwise extended-norm bound
$\lVert \mathscr{T}f(s) \rVert_e \le \mathrm{eHardyHilbertOp}(f)(s)$ for any Hardy--Hilbert kernel.
-/
theorem enorm_hardyHilbertOp_le_eHardyHilbertOp {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) (f : K → ℝ) (s : K) :
    ‖hardyHilbertOp K K_ker f s‖ₑ ≤ eHardyHilbertOp K K_ker f s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [hardyHilbertOp_of_ne_zero _ _ hs, eHardyHilbertOp_of_ne_zero _ _ hs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq
      (setLIntegral_congr_fun measurableSet_compl_zero fun t ht ↦ ?_)
    rw [eNorm_mul, Real.eNorm_eq_ofReal (hK.nonneg (coe_real_normalizedAbsoluteValue_pos hs)
      (coe_real_normalizedAbsoluteValue_pos ht))]

/-- For almost-everywhere strongly measurable $f$, a Hardy--Hilbert kernel $K_{\mathrm{ker}}$, and
$s \ne 0$, the integrand of $\mathscr{T}f(s)$ is integrable on $K \setminus \{0\}$ iff
`eHardyHilbertOp K K_ker f s < ∞`. -/
theorem integrableOn_hardyHilbert_iff_eHardyHilbertOp_lt_top {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {f : K → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.localAddHaar K)) {s : K} (hs : s ≠ 0) :
    IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K s : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t) ({0}ᶜ : Set K) (TauCeti.localAddHaar K) ↔
      eHardyHilbertOp K K_ker f s < ∞ := by
  have hmeas : AEStronglyMeasurable (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K s : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t)
      ((TauCeti.localAddHaar K).restrict ({0}ᶜ : Set K)) :=
    ((measurable_kernel_normalizedAbsoluteValue_right K_ker s).aestronglyMeasurable.mul hf).restrict
  have hcongr : ∫⁻ t in ({0}ᶜ : Set K),
      ‖K_ker (TauCeti.normalizedAbsoluteValue K s : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t‖ₑ ∂(TauCeti.localAddHaar K) =
      eHardyHilbertOp K K_ker f s := by
    rw [eHardyHilbertOp_of_ne_zero _ _ hs]
    refine setLIntegral_congr_fun measurableSet_compl_zero fun t ht ↦ ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal (hK.nonneg (coe_real_normalizedAbsoluteValue_pos hs)
      (coe_real_normalizedAbsoluteValue_pos ht))]
  rw [IntegrableOn, Integrable, and_iff_right hmeas, HasFiniteIntegral, hcongr]

/-- Multiplicative change-of-variables representation for `eHardyHilbertOp` away from $0$. -/
theorem eHardyHilbertOp_eq_lintegral_mulLeft {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) (f : K → ℝ) {x : K} (hx : x ≠ 0) :
    eHardyHilbertOp K K_ker f x = ∫⁻ τ in ({0}ᶜ : Set K),
      ENNReal.ofReal (K_ker 1 (TauCeti.normalizedAbsoluteValue K τ : ℝ)) *
        ‖f (τ * x)‖ₑ ∂(TauCeti.localAddHaar K) := by
  have hx_pos := coe_real_normalizedAbsoluteValue_pos hx
  rw [eHardyHilbertOp_of_ne_zero _ _ hx, setLIntegral_compl_zero_localAddHaar,
    lintegral_localAddHaar_eq_mul_lintegral_mulLeft hx, ← setLIntegral_compl_zero_localAddHaar,
    ← lintegral_const_mul' (TauCeti.normalizedAbsoluteValue K x : ℝ≥0∞) _ ENNReal.coe_ne_top]
  refine setLIntegral_congr_fun measurableSet_compl_zero fun τ hτ ↦ ?_
  rw [kernel_normalizedAbsoluteValue_mulLeft hK hx hτ, mul_comm x τ,
    ← ofReal_coe_normalizedAbsoluteValue x, ← mul_assoc, ← ENNReal.ofReal_mul hx_pos.le,
    mul_inv_cancel_left₀ hx_pos.ne']

/-- Multiplicative change-of-variables representation for `hardyHilbertOp` away from $0$:
for $x \ne 0$, $\mathscr{T}f(x) = \int_{K \setminus \{0\}} K_{\mathrm{ker}}(1, \lvert \tau \rvert_K)
\,f(\tau x)\,d\mu_K(\tau)$. -/
theorem hardyHilbertOp_eq_integral_mulLeft {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) (f : K → ℝ) {x : K} (hx : x ≠ 0) :
    hardyHilbertOp K K_ker f x = ∫ τ in ({0}ᶜ : Set K),
      K_ker 1 (TauCeti.normalizedAbsoluteValue K τ : ℝ) * f (τ * x) ∂(TauCeti.localAddHaar K) := by
  have hx_pos := coe_real_normalizedAbsoluteValue_pos hx
  rw [hardyHilbertOp_of_ne_zero _ _ hx, setIntegral_compl_zero_localAddHaar,
    integral_localAddHaar_eq_mul_integral_mulLeft hx, ← setIntegral_compl_zero_localAddHaar,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_compl_zero fun τ hτ ↦ ?_
  rw [kernel_normalizedAbsoluteValue_mulLeft hK hx hτ, mul_comm x τ, ← mul_assoc,
    mul_inv_cancel_left₀ hx_pos.ne']

/-- Shell-series decomposition of `eHardyHilbertOp` over valuation spheres $S^l$
($l \in \mathbb{Z}$) for $x \ne 0$. -/
theorem eHardyHilbertOp_eq_tsum_valuationSphere {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) (f : K → ℝ) {x : K} (hx : x ≠ 0) :
    eHardyHilbertOp K K_ker f x =
      ∑' l : ℤ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-l))) *
        ∫⁻ τ in TauCeti.valuationSphere K l, ‖f (τ * x)‖ₑ ∂(TauCeti.localAddHaar K) := by
  rw [eHardyHilbertOp_eq_lintegral_mulLeft hK f hx, setLIntegral_compl_zero_localAddHaar,
    lintegral_localAddHaar_eq_tsum_valuationSphere]
  refine tsum_congr fun l ↦ ?_
  rw [setLIntegral_congr_fun (measurableSet_valuationSphere l) fun τ hτ ↦ by
      rw [mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq.mp hτ],
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
end HardyHilbertOperators
end HomogeneousKernels

/-! ### 2. Concrete Operators: Hardy, Hilbert, and Hardy--Littlewood--P\'olya -/

section ConcreteOperators

/-- The scalar Hardy kernel $K_{\mathrm{Hardy}}(s, t) = s^{-1}\,\mathbf{1}_{t \le s}$. -/
@[expose] noncomputable def hardyKernel (s t : ℝ) : ℝ := if t ≤ s then s⁻¹ else 0
/-- Defining formula for `hardyKernel`. -/
theorem hardyKernel_def (s t : ℝ) : hardyKernel s t = if t ≤ s then s⁻¹ else 0 := rfl

/-- `hardyKernel` is a nonnegative measurable homogeneous kernel of degree $-1$. -/
theorem isHardyHilbertKernel_hardyKernel : IsHardyHilbertKernel hardyKernel := by
  refine ⟨fun s hs t _ ↦ ?_, ?_, fun ξ hξ s _ t _ ↦ ?_⟩
  · rw [hardyKernel_def]; split_ifs; exacts [inv_nonneg.mpr hs.le, le_rfl]
  · exact (Measurable.ite (isClosed_le continuous_snd continuous_fst).measurableSet
      measurable_fst.inv measurable_const).comp measurable_subtype_coe
  · simp only [hardyKernel_def, mul_le_mul_iff_right₀ hξ, mul_inv_rev, mul_comm _ ξ⁻¹]
    split_ifs <;> ring

/-- The scalar Hilbert kernel $K_{\mathrm{Hilbert}}(s, t) = (s + t)^{-1}$. -/
@[expose] noncomputable def hilbertKernel (s t : ℝ) : ℝ := (s + t)⁻¹
/-- Defining formula for `hilbertKernel`. -/
theorem hilbertKernel_def (s t : ℝ) : hilbertKernel s t = (s + t)⁻¹ := rfl

/-- `hilbertKernel` is a nonnegative measurable homogeneous kernel of degree $-1$. -/
theorem isHardyHilbertKernel_hilbertKernel : IsHardyHilbertKernel hilbertKernel := by
  refine ⟨fun s hs t ht ↦ inv_nonneg.mpr (add_pos hs ht).le,
    ((measurable_fst.add measurable_snd).inv).comp measurable_subtype_coe, fun ξ _ s _ t _ ↦ ?_⟩
  rw [hilbertKernel_def, hilbertKernel_def, ← mul_add, mul_inv, mul_comm]

/-- The scalar Hardy--Littlewood--P\'olya kernel $K_{\mathrm{HLP}}(s, t) = (\max(s, t))^{-1}$. -/
@[expose] noncomputable def hlpKernel (s t : ℝ) : ℝ := (max s t)⁻¹
/-- Defining formula for `hlpKernel`. -/
theorem hlpKernel_def (s t : ℝ) : hlpKernel s t = (max s t)⁻¹ := rfl

/-- `hlpKernel` is a nonnegative measurable homogeneous kernel of degree $-1$. -/
theorem isHardyHilbertKernel_hlpKernel : IsHardyHilbertKernel hlpKernel := by
  refine ⟨fun s hs t _ ↦ inv_nonneg.mpr (hs.le.trans (le_max_left s t)),
    ((measurable_fst.max measurable_snd).inv).comp measurable_subtype_coe, fun ξ hξ s _ t _ ↦ ?_⟩
  rw [hlpKernel_def, hlpKernel_def, ← mul_max_of_nonneg s t hξ.le, mul_inv, mul_comm]

section LocalFieldConcreteOperators
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- The local-field Hardy operator $\mathcal{H}f(s) = \lvert s \rvert_K^{-1}
\int_{\{\lvert t \rvert_K \le \lvert s \rvert_K\}} f(t)\,d\mu_K(t)$ for $s \ne 0$, and $0$ at $0$.
-/
@[expose] noncomputable def localHardyOp (f : K → ℝ) (s : K) : ℝ :=
  @ite ℝ (s = 0) (Classical.propDecidable (s = 0)) 0 ((TauCeti.normalizedAbsoluteValue K s : ℝ)⁻¹ *
    ∫ t in {t : K | (TauCeti.normalizedAbsoluteValue K t : ℝ) ≤
      (TauCeti.normalizedAbsoluteValue K s : ℝ)}, f t ∂(TauCeti.localAddHaar K))

/-- Defining formula for `localHardyOp`. -/
theorem localHardyOp_def (f : K → ℝ) (s : K) :
    localHardyOp K f s = @ite ℝ (s = 0) (Classical.propDecidable (s = 0)) 0
      ((TauCeti.normalizedAbsoluteValue K s : ℝ)⁻¹ *
        ∫ t in {t : K | (TauCeti.normalizedAbsoluteValue K t : ℝ) ≤
          (TauCeti.normalizedAbsoluteValue K s : ℝ)}, f t ∂(TauCeti.localAddHaar K)) := rfl
@[simp, grind =] theorem localHardyOp_zero (f : K → ℝ) : localHardyOp K f 0 = 0 := by
  simp [localHardyOp_def]
/-- Evaluation of `localHardyOp` away from $0$. -/
theorem localHardyOp_of_ne_zero (f : K → ℝ) {s : K} (hs : s ≠ 0) :
    localHardyOp K f s = (TauCeti.normalizedAbsoluteValue K s : ℝ)⁻¹ *
      ∫ t in {t : K | (TauCeti.normalizedAbsoluteValue K t : ℝ) ≤
        (TauCeti.normalizedAbsoluteValue K s : ℝ)}, f t ∂(TauCeti.localAddHaar K) := by
  simp [localHardyOp_def, hs]

/-- Specializing `hardyHilbertOp` to `hardyKernel` yields `localHardyOp`. -/
theorem hardyHilbertOp_hardyKernel_eq (f : K → ℝ) :
    hardyHilbertOp K hardyKernel f = localHardyOp K f := by
  ext s; rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [hardyHilbertOp_of_ne_zero _ _ hs, localHardyOp_of_ne_zero _ _ hs,
      setIntegral_compl_zero_localAddHaar, ← integral_const_mul,
      ← integral_indicator (measurableSet_le measurable_coe_normalizedAbsoluteValue
        measurable_const)]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      simp only [indicator_apply, mem_ofPred_eq, hardyKernel_def, ite_mul, zero_mul])

/-- The local-field Hilbert operator $\mathscr{H}f(s) = \int_{K \setminus \{0\}}
f(t) / (\lvert s \rvert_K + \lvert t \rvert_K)\,d\mu_K(t)$ for $s \ne 0$, and $0$ at $0$. -/
@[expose] noncomputable def localHilbertOp (f : K → ℝ) (s : K) : ℝ :=
  @ite ℝ (s = 0) (Classical.propDecidable (s = 0)) 0
    (∫ t in ({0}ᶜ : Set K), f t / ((TauCeti.normalizedAbsoluteValue K s : ℝ) +
      (TauCeti.normalizedAbsoluteValue K t : ℝ)) ∂(TauCeti.localAddHaar K))

/-- Defining formula for `localHilbertOp`. -/
theorem localHilbertOp_def (f : K → ℝ) (s : K) :
    localHilbertOp K f s = @ite ℝ (s = 0) (Classical.propDecidable (s = 0)) 0
      (∫ t in ({0}ᶜ : Set K), f t / ((TauCeti.normalizedAbsoluteValue K s : ℝ) +
        (TauCeti.normalizedAbsoluteValue K t : ℝ)) ∂(TauCeti.localAddHaar K)) := rfl
@[simp, grind =] theorem localHilbertOp_zero (f : K → ℝ) : localHilbertOp K f 0 = 0 := by
  simp [localHilbertOp_def]
/-- Evaluation of `localHilbertOp` away from $0$. -/
theorem localHilbertOp_of_ne_zero (f : K → ℝ) {s : K} (hs : s ≠ 0) :
    localHilbertOp K f s = ∫ t in ({0}ᶜ : Set K),
      f t / ((TauCeti.normalizedAbsoluteValue K s : ℝ) +
        (TauCeti.normalizedAbsoluteValue K t : ℝ)) ∂(TauCeti.localAddHaar K) := by
  simp [localHilbertOp_def, hs]

/-- Specializing `hardyHilbertOp` to `hilbertKernel` yields `localHilbertOp`. -/
theorem hardyHilbertOp_hilbertKernel_eq (f : K → ℝ) :
    hardyHilbertOp K hilbertKernel f = localHilbertOp K f := by
  ext s; simp only [hardyHilbertOp_def, localHilbertOp_def, hilbertKernel_def, inv_mul_eq_div]

/-- The local-field Hardy--Littlewood--P\'olya operator $\mathscr{P}f(s) = \int_{K \setminus \{0\}}
f(t) / \max(\lvert s \rvert_K, \lvert t \rvert_K)\,d\mu_K(t)$ for $s \ne 0$, and $0$ at $0$. -/
@[expose] noncomputable def localHLPOp (f : K → ℝ) (s : K) : ℝ :=
  @ite ℝ (s = 0) (Classical.propDecidable (s = 0)) 0
    (∫ t in ({0}ᶜ : Set K), f t / max (TauCeti.normalizedAbsoluteValue K s : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ) ∂(TauCeti.localAddHaar K))

/-- Defining formula for `localHLPOp`. -/
theorem localHLPOp_def (f : K → ℝ) (s : K) :
    localHLPOp K f s = @ite ℝ (s = 0) (Classical.propDecidable (s = 0)) 0
      (∫ t in ({0}ᶜ : Set K), f t / max (TauCeti.normalizedAbsoluteValue K s : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ) ∂(TauCeti.localAddHaar K)) := rfl
@[simp, grind =] theorem localHLPOp_zero (f : K → ℝ) : localHLPOp K f 0 = 0 := by
  simp [localHLPOp_def]
/-- Evaluation of `localHLPOp` away from $0$. -/
theorem localHLPOp_of_ne_zero (f : K → ℝ) {s : K} (hs : s ≠ 0) :
    localHLPOp K f s = ∫ t in ({0}ᶜ : Set K),
      f t / max (TauCeti.normalizedAbsoluteValue K s : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ) ∂(TauCeti.localAddHaar K) := by
  simp [localHLPOp_def, hs]

/-- Specializing `hardyHilbertOp` to `hlpKernel` yields `localHLPOp`. -/
theorem hardyHilbertOp_hlpKernel_eq (f : K → ℝ) :
    hardyHilbertOp K hlpKernel f = localHLPOp K f := by
  ext s; simp only [hardyHilbertOp_def, localHLPOp_def, hlpKernel_def, inv_mul_eq_div]

/-- Away from $0$, the integral over $K \setminus \{0\}$ defining `localHLPOp` coincides with the
full-space integral $\int_K f(t) / \max(\lvert s \rvert_K, \lvert t \rvert_K)\,d\mu_K(t)$. -/
theorem localHLPOp_eq_integral_univ (f : K → ℝ) {s : K} (hs : s ≠ 0) :
    localHLPOp K f s = ∫ t, f t / max (TauCeti.normalizedAbsoluteValue K s : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ) ∂(TauCeti.localAddHaar K) := by
  rw [localHLPOp_of_ne_zero K f hs, setIntegral_compl_zero_localAddHaar]
end LocalFieldConcreteOperators
end ConcreteOperators

/-! ### 3. Radial Functions, Spherical Average $\bar{f}$, and $\mathscr{T}\bar{f} = \mathscr{T}f$ -/

section RadialAndSphericalAverage
section IsRadialDefs
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A function $f : K \to \alpha$ on a nonarchimedean local field $K$ is radial if $f(x) = f(y)$
whenever $\lvert x \rvert_K = \lvert y \rvert_K$. -/
@[expose] def IsRadial {α : Type*} (f : K → α) : Prop :=
  ∀ x y : K, TauCeti.normalizedAbsoluteValue K x = TauCeti.normalizedAbsoluteValue K y → f x = f y
/-- Defining formula for `IsRadial`. -/
theorem isRadial_def {α : Type*} (f : K → α) : IsRadial K f = (∀ x y : K,
    TauCeti.normalizedAbsoluteValue K x = TauCeti.normalizedAbsoluteValue K y → f x = f y) := rfl
@[simp, grind =] theorem isRadial_iff {α : Type*} {f : K → α} : IsRadial K f ↔ ∀ x y : K,
    TauCeti.normalizedAbsoluteValue K x = TauCeti.normalizedAbsoluteValue K y → f x = f y := Iff.rfl
end IsRadialDefs

section IsRadialAPI
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Constant functions on $K$ are radial. -/
theorem IsRadial.const {α : Type*} (c : α) : IsRadial K (fun _ ↦ c) := fun _ _ _ ↦ rfl
/-- Pointwise sums of radial functions are radial. -/
theorem IsRadial.add {α : Type*} [Add α] {f g : K → α}
    (hf : IsRadial K f) (hg : IsRadial K g) : IsRadial K (f + g) :=
  fun x y hxy ↦ congrArg₂ (· + ·) (hf x y hxy) (hg x y hxy)
/-- Scalar multiples of radial functions are radial. -/
theorem IsRadial.smul {R α : Type*} [SMul R α] {f : K → α}
    (hf : IsRadial K f) (c : R) : IsRadial K (c • f) :=
  fun x y hxy ↦ congrArg (c • ·) (hf x y hxy)
/-- Pointwise absolute value preserves radiality. -/
theorem IsRadial.abs {f : K → ℝ} (hf : IsRadial K f) : IsRadial K (fun x ↦ |f x|) :=
  fun x y hxy ↦ congrArg (fun r : ℝ ↦ |r|) (hf x y hxy)

/-- Multiplication by a unit $u \in S^0$ ($\lvert u \rvert_K = 1$) leaves any radial function
invariant. -/
theorem IsRadial.apply_mul_mem_valuationSphere_zero {α : Type*} {f : K → α} (hf : IsRadial K f)
    {u : K} (hu : u ∈ TauCeti.valuationSphere K 0) (x : K) : f (u * x) = f x := by
  apply hf; rw [map_mul, TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hu,
    neg_zero, zpow_zero, one_mul]

/-- Every radial function $f : K \to \alpha$ on a nonarchimedean local field is measurable. -/
theorem IsRadial.measurable [MeasurableSpace K] [OpensMeasurableSpace K]
    {α : Type*} [MeasurableSpace α] {f : K → α} (hf : IsRadial K f) : Measurable f := by
  classical
  let g : ℝ → α := fun r ↦
    if h : ∃ y : K, (TauCeti.normalizedAbsoluteValue K y : ℝ) = r then f h.choose else f 0
  have hfg : f = fun x : K ↦ g (TauCeti.normalizedAbsoluteValue K x : ℝ) := by
    ext x
    have hex : ∃ y : K, (TauCeti.normalizedAbsoluteValue K y : ℝ) =
        (TauCeti.normalizedAbsoluteValue K x : ℝ) := ⟨x, rfl⟩
    simpa only [g, dite_eq_left hex] using hf x hex.choose (NNRat.cast_inj.mp hex.choose_spec.symm)
  exact hfg ▸ measurable_comp_normalizedAbsoluteValue g

/-- Every real-valued radial function on $K$ is almost-everywhere strongly measurable. -/
theorem IsRadial.aestronglyMeasurable [MeasurableSpace K] [OpensMeasurableSpace K]
    {f : K → ℝ} (hf : IsRadial K f) (μ : Measure K) : AEStronglyMeasurable f μ :=
  hf.measurable.aestronglyMeasurable
end IsRadialAPI

section SphericalAverageAndTonelliFubini
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- For every kernel $K_{\mathrm{ker}}$ and input $f$, `hardyHilbertOp K K_ker f` is radial. -/
theorem isRadial_hardyHilbertOp (K_ker : ℝ → ℝ → ℝ) (f : K → ℝ) :
    IsRadial K (hardyHilbertOp K K_ker f) := by
  intro x y hxy; rcases eq_or_ne x 0 with rfl | hx
  · have hy : y = 0 := by simpa using hxy.symm
    subst hy; rfl
  · have hy : y ≠ 0 := fun hy0 ↦ hx (by simpa [hy0] using hxy)
    rw [hardyHilbertOp_of_ne_zero _ _ hx, hardyHilbertOp_of_ne_zero _ _ hy, hxy]

/-- For every kernel $K_{\mathrm{ker}}$ and input $f$, `eHardyHilbertOp K K_ker f` is radial. -/
theorem isRadial_eHardyHilbertOp (K_ker : ℝ → ℝ → ℝ) (f : K → ℝ) :
    IsRadial K (eHardyHilbertOp K K_ker f) := by
  intro x y hxy; rcases eq_or_ne x 0 with rfl | hx
  · have hy : y = 0 := by simpa using hxy.symm
    subst hy; rfl
  · have hy : y ≠ 0 := fun hy0 ↦ hx (by simpa [hy0] using hxy)
    rw [eHardyHilbertOp_of_ne_zero _ _ hx, eHardyHilbertOp_of_ne_zero _ _ hy, hxy]

/-- `hardyHilbertOp K K_ker f` is Borel measurable on $K$ for every $K_{\mathrm{ker}}$ and $f$. -/
@[fun_prop] theorem measurable_hardyHilbertOp (K_ker : ℝ → ℝ → ℝ) (f : K → ℝ) :
    Measurable (hardyHilbertOp K K_ker f) := (isRadial_hardyHilbertOp K_ker f).measurable
/-- `eHardyHilbertOp K K_ker f` is Borel measurable on $K$ for every $K_{\mathrm{ker}}$ and $f$. -/
@[fun_prop] theorem measurable_eHardyHilbertOp (K_ker : ℝ → ℝ → ℝ) (f : K → ℝ) :
    Measurable (eHardyHilbertOp K K_ker f) := (isRadial_eHardyHilbertOp K_ker f).measurable

variable (K) in
/-- Spherical average $\bar{f}$ of $f : K \to \mathbb{R}$ over concentric valuation spheres:
$\bar{f}(x) = (\lvert x \rvert_K (1 - q^{-1}))^{-1}
\int_{\{\lvert y \rvert_K = \lvert x \rvert_K\}} f(y)\,d\mu_K(y)$ for $x \ne 0$, and $f(0)$ at $0$.
-/
@[expose] noncomputable def sphericalAvg (f : K → ℝ) (x : K) : ℝ :=
  @ite ℝ (x = 0) (Classical.propDecidable (x = 0)) (f 0)
    (((TauCeti.normalizedAbsoluteValue K x : ℝ) * (1 - (Nat.card 𝓀[K] : ℝ)⁻¹))⁻¹ *
      ∫ y in {y : K | TauCeti.normalizedAbsoluteValue K y = TauCeti.normalizedAbsoluteValue K x},
        f y ∂(TauCeti.localAddHaar K))

/-- Defining formula for `sphericalAvg`. -/
theorem sphericalAvg_def (f : K → ℝ) (x : K) :
    sphericalAvg K f x = @ite ℝ (x = 0) (Classical.propDecidable (x = 0)) (f 0)
      (((TauCeti.normalizedAbsoluteValue K x : ℝ) * (1 - (Nat.card 𝓀[K] : ℝ)⁻¹))⁻¹ *
        ∫ y in {y : K | TauCeti.normalizedAbsoluteValue K y = TauCeti.normalizedAbsoluteValue K x},
          f y ∂(TauCeti.localAddHaar K)) := rfl
@[simp, grind =] theorem sphericalAvg_zero (f : K → ℝ) : sphericalAvg K f 0 = f 0 := by
  simp [sphericalAvg_def]
/-- Evaluation of `sphericalAvg` away from $0$. -/
theorem sphericalAvg_of_ne_zero (f : K → ℝ) {x : K} (hx : x ≠ 0) :
    sphericalAvg K f x =
      ((TauCeti.normalizedAbsoluteValue K x : ℝ) * (1 - (Nat.card 𝓀[K] : ℝ)⁻¹))⁻¹ *
        ∫ y in {y : K | TauCeti.normalizedAbsoluteValue K y = TauCeti.normalizedAbsoluteValue K x},
          f y ∂(TauCeti.localAddHaar K) := by simp [sphericalAvg_def, hx]

/-- For $x \in S^k$, `sphericalAvg K f x` equals the normalized integral of $f$ over $S^k$. -/
theorem sphericalAvg_eq_on_valuationSphere (f : K → ℝ) {k : ℤ} {x : K}
    (hx : x ∈ TauCeti.valuationSphere K k) :
    sphericalAvg K f x = ((TauCeti.localAddHaar K).real (TauCeti.valuationSphere K k))⁻¹ *
      ∫ y in TauCeti.valuationSphere K k, f y ∂(TauCeti.localAddHaar K) := by
  rw [sphericalAvg_of_ne_zero f (ne_zero_of_mem_valuationSphere hx),
    setOf_normalizedAbsoluteValue_eq_valuationSphere hx,
    mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq.mp hx, localAddHaar_real_valuationSphere]

/-- The spherical average $\bar{f}$ is radial for every $f : K \to \mathbb{R}$. -/
theorem isRadial_sphericalAvg (f : K → ℝ) : IsRadial K (sphericalAvg K f) := by
  intro x₁ x₂ h; rcases eq_or_ne x₁ 0 with rfl | hx₁
  · have hx₂ : x₂ = 0 := by simpa using h.symm
    subst hx₂; rfl
  · have hx₂ : x₂ ≠ 0 := fun h0 ↦ hx₁ (by simpa [h0] using h)
    rw [sphericalAvg_of_ne_zero f hx₁, sphericalAvg_of_ne_zero f hx₂, h]

/-- If $f : K \to \mathbb{R}$ is radial, its spherical average equals $f$ everywhere. -/
theorem sphericalAvg_eq_self_of_isRadial {f : K → ℝ} (hf : IsRadial K f) :
    sphericalAvg K f = f := by
  ext x; rcases eq_or_ne x 0 with rfl | hx
  · exact sphericalAvg_zero f
  · obtain ⟨k, hxk⟩ := exists_mem_valuationSphere_of_ne_zero hx
    rw [sphericalAvg_eq_on_valuationSphere f hxk,
      setIntegral_congr_fun (measurableSet_valuationSphere k) fun y hy ↦ hf y x (by
        rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hy,
          TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hxk]),
      setIntegral_const, smul_eq_mul,
      inv_mul_cancel_left₀ (localAddHaar_real_valuationSphere_pos k).ne']

/-- Unit-sphere representation of the spherical average: for every $x \in K$,
$\bar{f}(x) = (1 - q^{-1})^{-1} \int_{S^0} f(u x)\,d\mu_K(u)$. -/
theorem sphericalAvg_eq_setIntegral_valuationSphere_zero (f : K → ℝ) (x : K) :
    sphericalAvg K f x = (1 - (Nat.card 𝓀[K] : ℝ)⁻¹)⁻¹ *
      ∫ u in TauCeti.valuationSphere K 0, f (u * x) ∂(TauCeti.localAddHaar K) := by
  have h1_ne : (1 : ℝ) - (Nat.card 𝓀[K] : ℝ)⁻¹ ≠ 0 :=
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ one_lt_residueCard_real)).ne'
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [sphericalAvg_zero, mul_zero, setIntegral_const, localAddHaar_real_valuationSphere,
      neg_zero, zpow_zero, one_mul, smul_eq_mul]
    rw [inv_mul_cancel_left₀ h1_ne]
  · obtain ⟨k, hxk⟩ := exists_mem_valuationSphere_of_ne_zero hx
    have hemb : MeasurableEmbedding (fun u : K ↦ x * u) :=
      (Homeomorph.mulLeft₀ x hx).toMeasurableEquiv.measurableEmbedding
    have hpre : (fun u : K ↦ x * u) ⁻¹' TauCeti.valuationSphere K k =
        TauCeti.valuationSphere K 0 := by simpa using preimage_mul_valuationSphere hxk 0
    have htoReal : (((TauCeti.normalizedAbsoluteValue K x : ℝ≥0∞))⁻¹).toReal =
        (TauCeti.normalizedAbsoluteValue K x : ℝ)⁻¹ := by rw [ENNReal.toReal_inv]; rfl
    have hconv : ∫ u in TauCeti.valuationSphere K 0, f (u * x) ∂(TauCeti.localAddHaar K) =
        (TauCeti.normalizedAbsoluteValue K x : ℝ)⁻¹ *
          ∫ y in TauCeti.valuationSphere K k, f y ∂(TauCeti.localAddHaar K) := by
      simp_rw [mul_comm _ x]
      rw [← hpre, ← hemb.integral_map, ← hemb.restrict_map, localAddHaar_map_mulLeft hx,
        Measure.restrict_smul, integral_smul_measure, htoReal, smul_eq_mul]
    rw [hconv, sphericalAvg_of_ne_zero f hx, setOf_normalizedAbsoluteValue_eq_valuationSphere hxk,
      mul_inv, mul_comm ((TauCeti.normalizedAbsoluteValue K x : ℝ)⁻¹), mul_assoc]

/-- `sphericalAvg K f` is Borel measurable on $K$ for every $f : K \to \mathbb{R}$. -/
@[fun_prop] theorem measurable_sphericalAvg (f : K → ℝ) : Measurable (sphericalAvg K f) :=
  (isRadial_sphericalAvg f).measurable
/-- `sphericalAvg K f` is almost-everywhere strongly measurable with respect to `localAddHaar K`. -/
theorem aestronglyMeasurable_sphericalAvg (f : K → ℝ) :
    AEStronglyMeasurable (sphericalAvg K f) (TauCeti.localAddHaar K) :=
  (measurable_sphericalAvg f).aestronglyMeasurable

/-- If $f_1 =^{\mathrm{a.e.}} f_2$ under `localAddHaar K`, then $\bar{f}_1(x) = \bar{f}_2(x)$ for
every $x \ne 0$. -/
theorem sphericalAvg_congr_ae_of_ne_zero {f₁ f₂ : K → ℝ}
    (h : f₁ =ᵐ[TauCeti.localAddHaar K] f₂) {x : K} (hx : x ≠ 0) :
    sphericalAvg K f₁ x = sphericalAvg K f₂ x := by
  obtain ⟨k, hxk⟩ := exists_mem_valuationSphere_of_ne_zero hx
  rw [sphericalAvg_eq_on_valuationSphere f₁ hxk, sphericalAvg_eq_on_valuationSphere f₂ hxk]
  exact congrArg _ (setIntegral_congr_ae (measurableSet_valuationSphere k) (h.mono fun _ hy _ ↦ hy))

/-- Almost-everywhere congruence for `sphericalAvg` under `localAddHaar K`. -/
theorem sphericalAvg_congr_ae {f₁ f₂ : K → ℝ} (h : f₁ =ᵐ[TauCeti.localAddHaar K] f₂) :
    sphericalAvg K f₁ =ᵐ[TauCeti.localAddHaar K] sphericalAvg K f₂ :=
  ae_ne_zero.mono fun _ hx ↦ sphericalAvg_congr_ae_of_ne_zero h hx

/-- Nonnegativity of `sphericalAvg` for pointwise nonnegative functions. -/
theorem sphericalAvg_nonneg {f : K → ℝ} (hf : ∀ y : K, 0 ≤ f y) (x : K) :
    0 ≤ sphericalAvg K f x := by
  rw [sphericalAvg_eq_setIntegral_valuationSphere_zero]
  exact mul_nonneg
    (inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ one_lt_residueCard_real.le)))
    (integral_nonneg fun u ↦ hf (u * x))

/-- Pointwise triangle inequality $\lvert \bar{f}(x) \rvert \le \overline{\lvert f \rvert}(x)$ for
every $f : K \to \mathbb{R}$ and $x \in K$. -/
theorem norm_sphericalAvg_le_sphericalAvg_abs (f : K → ℝ) (x : K) :
    |sphericalAvg K f x| ≤ sphericalAvg K (fun y ↦ |f y|) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨k, hxk⟩ := exists_mem_valuationSphere_of_ne_zero hx
    by_cases hint : IntegrableOn f (TauCeti.valuationSphere K k) (TauCeti.localAddHaar K)
    · have hc := inv_nonneg.mpr (localAddHaar_real_valuationSphere_pos (K := K) k).le
      rw [sphericalAvg_eq_on_valuationSphere f hxk,
        sphericalAvg_eq_on_valuationSphere (fun y ↦ |f y|) hxk, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm f) hc
    · rw [sphericalAvg_eq_on_valuationSphere f hxk, integral_undef hint, mul_zero, abs_zero]
      exact sphericalAvg_nonneg (fun y ↦ abs_nonneg (f y)) x

variable (K) in
/-- Extended-nonnegative-real spherical average over the unit valuation sphere $S^0$. -/
@[expose] noncomputable def eSphericalAvg (f : K → ℝ) (x : K) : ℝ≥0∞ :=
  (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹)⁻¹ *
    ∫⁻ u in TauCeti.valuationSphere K 0, ‖f (u * x)‖ₑ ∂(TauCeti.localAddHaar K)

/-- Defining formula for `eSphericalAvg`. -/
theorem eSphericalAvg_def (f : K → ℝ) (x : K) :
    eSphericalAvg K f x = (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹)⁻¹ *
      ∫⁻ u in TauCeti.valuationSphere K 0, ‖f (u * x)‖ₑ ∂(TauCeti.localAddHaar K) := rfl
@[simp, grind =] theorem eSphericalAvg_zero (f : K → ℝ) : eSphericalAvg K f 0 = ‖f 0‖ₑ := by
  simp only [eSphericalAvg_def, mul_zero, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter, TauCeti.localAddHaar_valuationSphere, neg_zero, zpow_zero,
    mul_one]
  rw [mul_comm ‖f 0‖ₑ, ENNReal.inv_mul_cancel_left one_sub_inv_residueCard_ennreal_ne_zero
    one_sub_inv_residueCard_ennreal_ne_top]

/-- For $x \in S^k$, `eSphericalAvg K f x` equals the normalized lower Lebesgue integral of
$\lVert f \rVert_e$ over $S^k$. -/
theorem eSphericalAvg_eq_on_valuationSphere (f : K → ℝ) {k : ℤ} {x : K}
    (hx : x ∈ TauCeti.valuationSphere K k) :
    eSphericalAvg K f x = (TauCeti.localAddHaar K (TauCeti.valuationSphere K k))⁻¹ *
      ∫⁻ y in TauCeti.valuationSphere K k, ‖f y‖ₑ ∂(TauCeti.localAddHaar K) := by
  have hx0 : x ≠ 0 := ne_zero_of_mem_valuationSphere hx
  have hemb : MeasurableEmbedding (fun u : K ↦ x * u) :=
    (Homeomorph.mulLeft₀ x hx0).toMeasurableEquiv.measurableEmbedding
  have hpre : (fun u : K ↦ x * u) ⁻¹' TauCeti.valuationSphere K k =
      TauCeti.valuationSphere K 0 := by simpa using preimage_mul_valuationSphere hx 0
  have hx_abs : (TauCeti.normalizedAbsoluteValue K x : ℝ≥0∞) =
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-k : ℤ) := by
    change (((TauCeti.normalizedAbsoluteValue K x : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = _
    rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hx, NNRat.cast_zpow,
      NNRat.cast_natCast, ENNReal.coe_zpow (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      ENNReal.coe_natCast]
  let g : K → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ
  have hconv : ∫⁻ u in TauCeti.valuationSphere K 0, g (x * u) ∂(TauCeti.localAddHaar K) =
      ((TauCeti.normalizedAbsoluteValue K x : ℝ≥0∞))⁻¹ *
        ∫⁻ y in TauCeti.valuationSphere K k, g y ∂(TauCeti.localAddHaar K) := by
    rw [← hpre, ← hemb.lintegral_map, ← hemb.restrict_map, localAddHaar_map_mulLeft hx0,
      Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hcomm : (∫⁻ u in TauCeti.valuationSphere K 0, ‖f (u * x)‖ₑ ∂(TauCeti.localAddHaar K)) =
      ∫⁻ u in TauCeti.valuationSphere K 0, g (x * u) ∂(TauCeti.localAddHaar K) := by
    simp_rw [g, mul_comm _ x]
  rw [eSphericalAvg_def, hcomm, hconv, hx_abs, TauCeti.localAddHaar_valuationSphere,
    ENNReal.mul_inv (Or.inl one_sub_inv_residueCard_ennreal_ne_zero)
      (Or.inl one_sub_inv_residueCard_ennreal_ne_top), mul_assoc]

/-- `eSphericalAvg K f` is radial on $K$ for every $f : K \to \mathbb{R}$. -/
theorem isRadial_eSphericalAvg (f : K → ℝ) : IsRadial K (eSphericalAvg K f) := by
  intro x₁ x₂ h; rcases eq_or_ne x₁ 0 with rfl | hx₁
  · have hx₂ : x₂ = 0 := by simpa using h.symm
    subst hx₂; rfl
  · obtain ⟨k, hxk₁⟩ := exists_mem_valuationSphere_of_ne_zero hx₁
    have hxk₂ : x₂ ∈ TauCeti.valuationSphere K k := by
      rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq, ← h]
      exact TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hxk₁
    rw [eSphericalAvg_eq_on_valuationSphere f hxk₁, eSphericalAvg_eq_on_valuationSphere f hxk₂]

/-- `eSphericalAvg K f` is Borel measurable on $K$ for every $f : K \to \mathbb{R}$. -/
@[fun_prop] theorem measurable_eSphericalAvg (f : K → ℝ) : Measurable (eSphericalAvg K f) :=
  (isRadial_eSphericalAvg f).measurable

private lemma eSphericalAvg_congr_ae_of_ne_zero {f₁ f₂ : K → ℝ}
    (h : f₁ =ᵐ[TauCeti.localAddHaar K] f₂) {y : K} (hy : y ≠ 0) :
    eSphericalAvg K f₁ y = eSphericalAvg K f₂ y := by
  obtain ⟨k, hyk⟩ := exists_mem_valuationSphere_of_ne_zero hy
  rw [eSphericalAvg_eq_on_valuationSphere f₁ hyk, eSphericalAvg_eq_on_valuationSphere f₂ hyk]
  exact congrArg _ (lintegral_congr_ae ((ae_restrict_of_ae h).mono fun _ hz ↦ by
    dsimp only; rw [hz]))

/-- Unconditional Tonelli radialization identity for `eSphericalAvg` away from $0$. -/
theorem eHardyHilbertOp_eSphericalAvg_eq (K_ker : ℝ → ℝ → ℝ) {f : K → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.localAddHaar K)) {x : K} (hx : x ≠ 0) :
    ∫⁻ y in ({0}ᶜ : Set K), ENNReal.ofReal (K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
      (TauCeti.normalizedAbsoluteValue K y : ℝ)) * eSphericalAvg K f y
      ∂(TauCeti.localAddHaar K) = eHardyHilbertOp K K_ker f x := by
  let g : K → ℝ := hf.mk f
  have hg_meas : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[TauCeti.localAddHaar K] g := hf.ae_eq_mk
  rw [setLIntegral_congr_fun measurableSet_compl_zero fun y hy ↦ by
      rw [eSphericalAvg_congr_ae_of_ne_zero hfg hy], eHardyHilbertOp_congr_ae K_ker hfg]
  have hjoint : Measurable (Function.uncurry fun y u : K ↦
      ENNReal.ofReal (K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
        (TauCeti.normalizedAbsoluteValue K y : ℝ)) * ‖g (u * y)‖ₑ) :=
    ((measurable_kernel_normalizedAbsoluteValue_right K_ker x).comp
      measurable_fst).ennreal_ofReal.mul
      ((hg_meas.comp (continuous_snd.mul continuous_fst).measurable).eNorm)
  have hpull (y : K) :
      ENNReal.ofReal (K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
        (TauCeti.normalizedAbsoluteValue K y : ℝ)) * eSphericalAvg K g y =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹)⁻¹ * ∫⁻ u in TauCeti.valuationSphere K 0,
        ENNReal.ofReal (K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
          (TauCeti.normalizedAbsoluteValue K y : ℝ)) * ‖g (u * y)‖ₑ ∂(TauCeti.localAddHaar K) := by
    rw [eSphericalAvg_def, mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hpull]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr one_sub_inv_residueCard_ennreal_ne_zero),
    lintegral_lintegral_swap hjoint.aemeasurable]
  have hinner : ∀ u ∈ TauCeti.valuationSphere K 0,
      ∫⁻ y in ({0}ᶜ : Set K), ENNReal.ofReal (K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
        (TauCeti.normalizedAbsoluteValue K y : ℝ)) * ‖g (u * y)‖ₑ ∂(TauCeti.localAddHaar K) =
      eHardyHilbertOp K K_ker g x := by
    intro u hu; have hu0 : u ≠ 0 := ne_zero_of_mem_valuationSphere hu
    have hu_inv : TauCeti.normalizedAbsoluteValue K u⁻¹ = 1 := by
      rw [map_inv₀, show TauCeti.normalizedAbsoluteValue K u = 1 by
        simpa using TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hu, inv_one]
    have hu_coe : (TauCeti.normalizedAbsoluteValue K u⁻¹ : ℝ≥0∞) = 1 := by
      change (((TauCeti.normalizedAbsoluteValue K u⁻¹ : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = 1
      rw [hu_inv, NNRat.cast_one, ENNReal.coe_one]
    rw [setLIntegral_compl_zero_localAddHaar,
      lintegral_localAddHaar_eq_mul_lintegral_mulLeft (inv_ne_zero hu0), hu_coe, one_mul,
      eHardyHilbertOp_of_ne_zero _ _ hx, setLIntegral_compl_zero_localAddHaar]
    congr 1; ext z; rw [mul_inv_cancel_left₀ hu0, map_mul, hu_inv, one_mul]
  rw [setLIntegral_congr_fun (measurableSet_valuationSphere 0) hinner, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, TauCeti.localAddHaar_valuationSphere,
    neg_zero, zpow_zero, mul_one, mul_comm (eHardyHilbertOp K K_ker g x),
    ENNReal.inv_mul_cancel_left one_sub_inv_residueCard_ennreal_ne_zero
      one_sub_inv_residueCard_ennreal_ne_top]

/-- When $f$ is Haar integrable on every valuation sphere $S^k$ ($k \in \mathbb{Z}$),
$\mathrm{ofReal}(\overline{\lvert f \rvert}(y)) = \mathrm{eSphericalAvg}(f)(y)$ for every $y \ne 0$.
-/
theorem ofReal_sphericalAvg_abs_eq_eSphericalAvg {f : K → ℝ}
    (hf_loc : ∀ k : ℤ, IntegrableOn f (TauCeti.valuationSphere K k) (TauCeti.localAddHaar K))
    {y : K} (hy : y ≠ 0) :
    ENNReal.ofReal (sphericalAvg K (fun z ↦ |f z|) y) = eSphericalAvg K f y := by
  obtain ⟨k, hyk⟩ := exists_mem_valuationSphere_of_ne_zero hy
  have hS_pos := localAddHaar_real_valuationSphere_pos (K := K) k
  rw [sphericalAvg_eq_on_valuationSphere (fun z ↦ |f z|) hyk,
    ENNReal.ofReal_mul (inv_nonneg.mpr hS_pos.le), ENNReal.ofReal_inv_of_pos hS_pos, Measure.real,
    ENNReal.ofReal_toReal (isCompact_valuationSphere k).measure_lt_top.ne,
    show (fun z : K ↦ |f z|) = fun z ↦ ‖f z‖ from rfl,
    ofReal_integral_norm_eq_lintegral_eNorm (hf_loc k), eSphericalAvg_eq_on_valuationSphere f hyk]

private lemma aestronglyMeasurable_of_integrableOn_valuationSphere {f : K → ℝ}
    (hf_loc : ∀ k : ℤ, IntegrableOn f (TauCeti.valuationSphere K k) (TauCeti.localAddHaar K)) :
    AEStronglyMeasurable f (TauCeti.localAddHaar K) := by
  have hiU : AEStronglyMeasurable f
      ((TauCeti.localAddHaar K).restrict (⋃ k : ℤ, TauCeti.valuationSphere K k)) :=
    AEStronglyMeasurable.iUnion fun k ↦ (hf_loc k).aestronglyMeasurable
  rwa [iUnion_valuationSphere_eq_compl_zero, Measure.restrict_eq_self_of_ae_mem ae_ne_zero] at hiU

/-- Tonelli radialization identity for $\overline{\lvert f \rvert}$ when $f$ is integrable on
every valuation sphere $S^k$ ($k \in \mathbb{Z}$). -/
theorem eHardyHilbertOp_sphericalAvg_abs_eq (K_ker : ℝ → ℝ → ℝ) {f : K → ℝ}
    (hf_loc : ∀ k : ℤ, IntegrableOn f (TauCeti.valuationSphere K k) (TauCeti.localAddHaar K))
    (x : K) :
    eHardyHilbertOp K K_ker (sphericalAvg K (fun y ↦ |f y|)) x = eHardyHilbertOp K K_ker f x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← eHardyHilbertOp_eSphericalAvg_eq K_ker
        (aestronglyMeasurable_of_integrableOn_valuationSphere hf_loc) hx,
      eHardyHilbertOp_of_ne_zero _ _ hx]
    refine setLIntegral_congr_fun measurableSet_compl_zero fun y hy ↦ ?_
    rw [Real.eNorm_eq_ofReal (sphericalAvg_nonneg (fun z ↦ abs_nonneg (f z)) y),
      ofReal_sphericalAvg_abs_eq_eSphericalAvg hf_loc hy]

/-- Integrability of the radialized integrand $t \mapsto K_{\mathrm{ker}}(\lvert x \rvert_K,
\lvert t \rvert_K)\,\bar{f}(t)$ on $K \setminus \{0\}$ ($x \ne 0$). -/
theorem integrableOn_hardyHilbert_sphericalAvg_of_integrableOn {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {f : K → ℝ}
    (hf_loc : ∀ k : ℤ, IntegrableOn f (TauCeti.valuationSphere K k) (TauCeti.localAddHaar K))
    {x : K} (hx : x ≠ 0)
    (hint : IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t) ({0}ᶜ : Set K) (TauCeti.localAddHaar K)) :
    IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ) * sphericalAvg K f t) ({0}ᶜ : Set K)
      (TauCeti.localAddHaar K) := by
  rw [integrableOn_hardyHilbert_iff_eHardyHilbertOp_lt_top hK
    (aestronglyMeasurable_of_integrableOn_valuationSphere hf_loc) hx] at hint
  rw [integrableOn_hardyHilbert_iff_eHardyHilbertOp_lt_top hK (aestronglyMeasurable_sphericalAvg f)
    hx]
  refine lt_of_le_of_lt ?_ hint
  rw [← eHardyHilbertOp_sphericalAvg_abs_eq K_ker hf_loc x,
    eHardyHilbertOp_of_ne_zero _ _ hx, eHardyHilbertOp_of_ne_zero _ _ hx]
  refine lintegral_mono fun y ↦ ?_
  gcongr
  rw [Real.eNorm_eq_ofReal_abs,
    Real.eNorm_eq_ofReal (sphericalAvg_nonneg (fun z ↦ abs_nonneg (f z)) y)]
  exact ENNReal.ofReal_le_ofReal (norm_sphericalAvg_le_sphericalAvg_abs f y)

private lemma hardyHilbertOp_sphericalAvg_eq_of_nonneg {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {g : K → ℝ} (hg : ∀ z : K, 0 ≤ g z)
    (hg_loc : ∀ k : ℤ, IntegrableOn g (TauCeti.valuationSphere K k) (TauCeti.localAddHaar K))
    {x : K} (hx : x ≠ 0) :
    hardyHilbertOp K K_ker (sphericalAvg K g) x = hardyHilbertOp K K_ker g x := by
  have hg_meas := aestronglyMeasurable_of_integrableOn_valuationSphere hg_loc
  have hnn {h : K → ℝ} (hh : ∀ t, 0 ≤ h t) :
      0 ≤ᵐ[(TauCeti.localAddHaar K).restrict ({0}ᶜ : Set K)] fun t ↦
        K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
          (TauCeti.normalizedAbsoluteValue K t : ℝ) * h t :=
    (ae_restrict_mem measurableSet_compl_zero).mono fun t ht ↦ mul_nonneg
      (hK.nonneg (coe_real_normalizedAbsoluteValue_pos hx)
        (coe_real_normalizedAbsoluteValue_pos ht)) (hh t)
  have hlint {h : K → ℝ} (hh : ∀ t, 0 ≤ h t) :
      ∫⁻ t in ({0}ᶜ : Set K), ENNReal.ofReal (K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ) * h t) ∂(TauCeti.localAddHaar K) =
      eHardyHilbertOp K K_ker h x := by
    rw [eHardyHilbertOp_of_ne_zero _ _ hx]
    refine setLIntegral_congr_fun measurableSet_compl_zero fun t ht ↦ ?_
    rw [ENNReal.ofReal_mul (hK.nonneg (coe_real_normalizedAbsoluteValue_pos hx)
      (coe_real_normalizedAbsoluteValue_pos ht)), Real.eNorm_eq_ofReal (hh t)]
  rw [hardyHilbertOp_of_ne_zero _ _ hx, hardyHilbertOp_of_ne_zero _ _ hx,
    integral_eq_lintegral_of_nonneg_ae (hnn (sphericalAvg_nonneg hg))
      (((measurable_kernel_normalizedAbsoluteValue_right K_ker x).mul
        (measurable_sphericalAvg g)).aestronglyMeasurable),
    integral_eq_lintegral_of_nonneg_ae (hnn hg)
      (((measurable_kernel_normalizedAbsoluteValue_right K_ker x).aestronglyMeasurable.mul
        hg_meas).restrict), hlint (sphericalAvg_nonneg hg), hlint hg]
  have habs_g : (fun y ↦ |g y|) = g := funext fun y ↦ abs_of_nonneg (hg y)
  rw [← habs_g, eHardyHilbertOp_sphericalAvg_abs_eq K_ker (habs_g.symm ▸ hg_loc) x, habs_g]

/-- Fubini radialization identity $\mathscr{T}\bar{f}(x) = \mathscr{T}f(x)$ for $x \ne 0$, whenever
$f$ is integrable on every valuation sphere $S^k$ ($k \in \mathbb{Z}$) and the integrand of
$\mathscr{T}f(x)$ is integrable on $K \setminus \{0\}$. -/
theorem hardyHilbertOp_sphericalAvg_eq {K_ker : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K_ker)
    {f : K → ℝ}
    (hf_loc : ∀ k : ℤ, IntegrableOn f (TauCeti.valuationSphere K k) (TauCeti.localAddHaar K))
    {x : K} (hx : x ≠ 0)
    (hint : IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t) ({0}ᶜ : Set K) (TauCeti.localAddHaar K)) :
    hardyHilbertOp K K_ker (sphericalAvg K f) x = hardyHilbertOp K K_ker f x := by
  let fPos : K → ℝ := fun z ↦ max (f z) 0
  let fNeg : K → ℝ := fun z ↦ max (-f z) 0
  have hf_meas := aestronglyMeasurable_of_integrableOn_valuationSphere hf_loc
  have hfPos_nn : ∀ z, 0 ≤ fPos z := fun _ ↦ le_max_right _ _
  have hfNeg_nn : ∀ z, 0 ≤ fNeg z := fun _ ↦ le_max_right _ _
  have hf_decomp : ∀ z, f z = fPos z - fNeg z := fun _ ↦ (max_zero_sub_max_neg_zero_eq_self _).symm
  have hfPos_loc : ∀ k : ℤ, IntegrableOn fPos (TauCeti.valuationSphere K k)
      (TauCeti.localAddHaar K) := fun k ↦ (hf_loc k).sup (integrable_zero _ _ _)
  have hfNeg_loc : ∀ k : ℤ, IntegrableOn fNeg (TauCeti.valuationSphere K k)
      (TauCeti.localAddHaar K) := fun k ↦ (hf_loc k).neg.sup (integrable_zero _ _ _)
  have havg_sub : sphericalAvg K f = fun y ↦ sphericalAvg K fPos y - sphericalAvg K fNeg y := by
    ext y; rcases eq_or_ne y 0 with rfl | hy
    · simp [hf_decomp 0]
    · obtain ⟨k, hyk⟩ := exists_mem_valuationSphere_of_ne_zero hy
      rw [sphericalAvg_eq_on_valuationSphere f hyk, sphericalAvg_eq_on_valuationSphere fPos hyk,
        sphericalAvg_eq_on_valuationSphere fNeg hyk, ← mul_sub,
        ← integral_sub (hfPos_loc k) (hfNeg_loc k)]
      exact congrArg (_ * ·) (congrArg _ (funext hf_decomp))
  have hpart_int (g : K → ℝ) (hg_m : AEStronglyMeasurable g (TauCeti.localAddHaar K))
      (hg_nn : ∀ t, 0 ≤ g t) (hg_le : ∀ t, g t ≤ |f t|) :
      IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ) * g t) ({0}ᶜ : Set K)
        (TauCeti.localAddHaar K) := by
    refine hint.norm.mono' (((measurable_kernel_normalizedAbsoluteValue_right K_ker
      x).aestronglyMeasurable.mul hg_m).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_compl_zero] with t _
    rw [Real.norm_eq_abs, abs_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hg_nn t)]
    exact mul_le_mul_of_nonneg_left (hg_le t) (abs_nonneg _)
  have hfPos_int := hpart_int fPos (hf_meas.sup aestronglyMeasurable_const) hfPos_nn
    fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)
  have hfNeg_int := hpart_int fNeg (hf_meas.neg.sup aestronglyMeasurable_const) hfNeg_nn
    fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)
  have hlhs : hardyHilbertOp K K_ker (sphericalAvg K f) x =
      hardyHilbertOp K K_ker (sphericalAvg K fPos) x -
        hardyHilbertOp K K_ker (sphericalAvg K fNeg) x := by
    rw [havg_sub, hardyHilbertOp_of_ne_zero _ _ hx, hardyHilbertOp_of_ne_zero _ _ hx,
      hardyHilbertOp_of_ne_zero _ _ hx, ← integral_sub
        (integrableOn_hardyHilbert_sphericalAvg_of_integrableOn hK hfPos_loc hx hfPos_int)
        (integrableOn_hardyHilbert_sphericalAvg_of_integrableOn hK hfNeg_loc hx hfNeg_int)]
    exact setIntegral_congr_fun measurableSet_compl_zero fun _ _ ↦ by ring
  have hrhs : hardyHilbertOp K K_ker f x =
      hardyHilbertOp K K_ker fPos x - hardyHilbertOp K K_ker fNeg x := by
    rw [hardyHilbertOp_of_ne_zero _ _ hx, hardyHilbertOp_of_ne_zero _ _ hx,
      hardyHilbertOp_of_ne_zero _ _ hx, ← integral_sub hfPos_int hfNeg_int]
    exact setIntegral_congr_fun measurableSet_compl_zero fun t _ ↦ by rw [hf_decomp t]; ring
  rw [hlhs, hrhs, hardyHilbertOp_sphericalAvg_eq_of_nonneg hK hfPos_nn hfPos_loc hx,
    hardyHilbertOp_sphericalAvg_eq_of_nonneg hK hfNeg_nn hfNeg_loc hx]
end SphericalAverageAndTonelliFubini
end RadialAndSphericalAverage

/-! ### 4. Kernel Series Constant $C_{r, q}$ and Concrete Evaluations -/

section KernelSeriesConstant

/-- The $l$-th summand ($l \ge 0$, shell index $l + 1 \ge 1$) in the series constant $C_{r, q}$. -/
@[expose] noncomputable def kernelSeriesTerm (q : ℕ) (r α : ℝ)
    (K_ker : ℝ → ℝ → ℝ) (l : ℕ) : ℝ :=
  K_ker 1 ((q : ℝ) ^ (l + 1 : ℕ)) * (q : ℝ) ^ ((l + 1 : ℝ) * (1 - α / r)) +
    K_ker 1 (((q : ℝ) ^ (l + 1 : ℕ))⁻¹) * (q : ℝ) ^ ((l + 1 : ℝ) * (α / r + 1 / r - 1))
/-- Defining formula for `kernelSeriesTerm`. -/
theorem kernelSeriesTerm_def (q : ℕ) (r α : ℝ) (K_ker : ℝ → ℝ → ℝ) (l : ℕ) :
    kernelSeriesTerm q r α K_ker l =
      K_ker 1 ((q : ℝ) ^ (l + 1 : ℕ)) * (q : ℝ) ^ ((l + 1 : ℝ) * (1 - α / r)) +
        K_ker 1 (((q : ℝ) ^ (l + 1 : ℕ))⁻¹) * (q : ℝ) ^ ((l + 1 : ℝ) * (α / r + 1 / r - 1)) := rfl

/-- Nonnegativity of `kernelSeriesTerm` for $q \ge 1$ and any Hardy--Hilbert kernel. -/
theorem kernelSeriesTerm_nonneg {q : ℕ} (hq : 0 < q) (r α : ℝ)
    {K_ker : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K_ker) (l : ℕ) :
    0 ≤ kernelSeriesTerm q r α K_ker l := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (l + 1 : ℕ) := pow_pos hq_pos _
  rw [kernelSeriesTerm_def]
  exact add_nonneg
    (mul_nonneg (hK.nonneg zero_lt_one hpow_pos) (Real.rpow_nonneg hq_pos.le _))
    (mul_nonneg (hK.nonneg zero_lt_one (inv_pos.mpr hpow_pos)) (Real.rpow_nonneg hq_pos.le _))

/-- Extended-nonnegative-real kernel series constant $C_{r, q}$. -/
@[expose] noncomputable def eKernelConst (q : ℕ) (r α : ℝ) (K_ker : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  (1 - (q : ℝ≥0∞)⁻¹) *
    (ENNReal.ofReal (K_ker 1 1) + ∑' l : ℕ, ENNReal.ofReal (kernelSeriesTerm q r α K_ker l))
/-- Defining formula for `eKernelConst`. -/
theorem eKernelConst_def (q : ℕ) (r α : ℝ) (K_ker : ℝ → ℝ → ℝ) :
    eKernelConst q r α K_ker = (1 - (q : ℝ≥0∞)⁻¹) *
      (ENNReal.ofReal (K_ker 1 1) + ∑' l : ℕ, ENNReal.ofReal (kernelSeriesTerm q r α K_ker l)) :=
  rfl

/-- Summability predicate for the kernel series `kernelSeriesTerm q r α K_ker`. -/
@[expose] def SummableKernelSeries (q : ℕ) (r α : ℝ) (K_ker : ℝ → ℝ → ℝ) : Prop :=
  Summable (kernelSeriesTerm q r α K_ker)
/-- Defining formula for `SummableKernelSeries`. -/
theorem summableKernelSeries_def (q : ℕ) (r α : ℝ) (K_ker : ℝ → ℝ → ℝ) :
    SummableKernelSeries q r α K_ker = Summable (kernelSeriesTerm q r α K_ker) := rfl
@[simp, grind =] theorem summableKernelSeries_iff {q : ℕ} {r α : ℝ} {K_ker : ℝ → ℝ → ℝ} :
    SummableKernelSeries q r α K_ker ↔ Summable (kernelSeriesTerm q r α K_ker) := Iff.rfl

/-- Real-valued quantitative kernel series constant $C_{r, q}$. -/
@[expose] noncomputable def kernelConst (q : ℕ) (r α : ℝ) (K_ker : ℝ → ℝ → ℝ) : ℝ :=
  (1 - (q : ℝ)⁻¹) * (K_ker 1 1 + ∑' l : ℕ, kernelSeriesTerm q r α K_ker l)
/-- Defining formula for `kernelConst`. -/
theorem kernelConst_def (q : ℕ) (r α : ℝ) (K_ker : ℝ → ℝ → ℝ) :
    kernelConst q r α K_ker =
      (1 - (q : ℝ)⁻¹) * (K_ker 1 1 + ∑' l : ℕ, kernelSeriesTerm q r α K_ker l) := rfl

/-- Nonnegativity of `kernelConst` for $1 < q$ and any Hardy--Hilbert kernel. -/
theorem kernelConst_nonneg {q : ℕ} (hq : 1 < q) (r α : ℝ)
    {K_ker : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K_ker) :
    0 ≤ kernelConst q r α K_ker := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [kernelConst_def]
  exact mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1.le))
    (add_nonneg (hK.nonneg zero_lt_one zero_lt_one)
      (tsum_nonneg (kernelSeriesTerm_nonneg (zero_lt_one.trans hq) r α hK)))

private lemma kernelSeriesTerm_le_of_le {q : ℕ} (hq : 0 < q) (r α : ℝ) {K₁ K₂ : ℝ → ℝ → ℝ}
    (hle : ∀ s > 0, ∀ t > 0, K₁ s t ≤ K₂ s t) (l : ℕ) :
    kernelSeriesTerm q r α K₁ l ≤ kernelSeriesTerm q r α K₂ l := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (l + 1 : ℕ) := pow_pos hq_pos _
  rw [kernelSeriesTerm_def, kernelSeriesTerm_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (hle 1 zero_lt_one _ hpow_pos) (Real.rpow_nonneg hq_pos.le _))
    (mul_le_mul_of_nonneg_right (hle 1 zero_lt_one _ (inv_pos.mpr hpow_pos))
      (Real.rpow_nonneg hq_pos.le _))

/-- Comparison principle for `SummableKernelSeries` under pointwise domination on
$(0, \infty) \times (0, \infty)$. -/
theorem SummableKernelSeries.mono {q : ℕ} (hq : 0 < q) {r α : ℝ}
    {K₁ K₂ : ℝ → ℝ → ℝ} (hK₁ : IsHardyHilbertKernel K₁)
    (hle : ∀ s > 0, ∀ t > 0, K₁ s t ≤ K₂ s t) (hsum : SummableKernelSeries q r α K₂) :
    SummableKernelSeries q r α K₁ :=
  Summable.of_nonneg_of_le (kernelSeriesTerm_nonneg hq r α hK₁)
    (kernelSeriesTerm_le_of_le hq r α hle) hsum

/-- Monotonicity of `kernelConst` under pointwise kernel domination. -/
theorem kernelConst_mono {q : ℕ} (hq : 1 < q) {r α : ℝ}
    {K₁ K₂ : ℝ → ℝ → ℝ} (hK₁ : IsHardyHilbertKernel K₁)
    (hle : ∀ s > 0, ∀ t > 0, K₁ s t ≤ K₂ s t) (hsum : SummableKernelSeries q r α K₂) :
    kernelConst q r α K₁ ≤ kernelConst q r α K₂ := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [kernelConst_def, kernelConst_def]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (hle 1 zero_lt_one 1 zero_lt_one)
      ((hsum.mono hq0 hK₁ hle).tsum_le_tsum (kernelSeriesTerm_le_of_le hq0 r α hle) hsum))
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1.le))

/-- For $1 < q$ and a Hardy--Hilbert kernel $K_{\mathrm{ker}}$, `eKernelConst q r α K_ker < ∞` iff
`SummableKernelSeries q r α K_ker`. -/
theorem eKernelConst_lt_top_iff_summable {q : ℕ} (hq : 1 < q) {r α : ℝ}
    {K_ker : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K_ker) :
    eKernelConst q r α K_ker < ∞ ↔ SummableKernelSeries q r α K_ker := by
  have h1_pos : (0 : ℝ≥0∞) < 1 - (q : ℝ≥0∞)⁻¹ :=
    tsub_pos_iff_lt.mpr (ENNReal.inv_lt_one.mpr (by exact_mod_cast hq))
  have h1_lt_top : (1 : ℝ≥0∞) - (q : ℝ≥0∞)⁻¹ < ∞ := lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top
  have hnn := kernelSeriesTerm_nonneg (zero_lt_one.trans hq) r α hK
  have hmul : eKernelConst q r α K_ker < ∞ ↔
      (∑' l : ℕ, ENNReal.ofReal (kernelSeriesTerm q r α K_ker l)) < ∞ := by
    simp [eKernelConst_def, lt_top_iff_ne_top, ENNReal.mul_eq_top, h1_pos.ne', h1_lt_top.ne]
  rw [hmul, summableKernelSeries_iff]
  refine ⟨fun hlt ↦ ?_, fun hsum ↦ ?_⟩
  · have hcoe : (fun l ↦ ENNReal.ofReal (kernelSeriesTerm q r α K_ker l)) =
        fun l ↦ (Real.toNNReal (kernelSeriesTerm q r α K_ker l) : ℝ≥0∞) := rfl
    rw [hcoe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable] at hlt
    exact (NNReal.summable_coe.mpr hlt).congr fun l ↦ Real.coe_toNNReal _ (hnn l)
  · rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]; exact ENNReal.ofReal_lt_top

/-- When `SummableKernelSeries q r α K_ker` holds ($1 < q$), `ENNReal.ofReal` of `kernelConst`
equals `eKernelConst`. -/
theorem ofReal_kernelConst {q : ℕ} (hq : 1 < q) {r α : ℝ} {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) (h : SummableKernelSeries q r α K_ker) :
    ENNReal.ofReal (kernelConst q r α K_ker) = eKernelConst q r α K_ker := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hnn := kernelSeriesTerm_nonneg (zero_lt_one.trans hq) r α hK
  have hfactor : ENNReal.ofReal (1 - (q : ℝ)⁻¹) = 1 - (q : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_sub 1 (inv_nonneg.mpr (by positivity)), ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  rw [kernelConst_def, eKernelConst_def,
    ENNReal.ofReal_mul (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1.le)), hfactor,
    ENNReal.ofReal_add (hK.nonneg zero_lt_one zero_lt_one) (tsum_nonneg hnn),
    ENNReal.ofReal_tsum_of_nonneg hnn h]

/-- When `SummableKernelSeries q r α K_ker` holds ($1 < q$), `(eKernelConst q r α K_ker).toReal`
equals `kernelConst q r α K_ker`. -/
theorem toReal_eKernelConst {q : ℕ} (hq : 1 < q) {r α : ℝ} {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) (h : SummableKernelSeries q r α K_ker) :
    (eKernelConst q r α K_ker).toReal = kernelConst q r α K_ker := by
  rw [← ofReal_kernelConst hq hK h, ENNReal.toReal_ofReal (kernelConst_nonneg hq r α hK)]

private lemma hasSum_rpow_neg_succ {q β : ℝ} (hq : 1 < q) (hβ : 0 < β) :
    HasSum (fun l : ℕ ↦ q ^ (-((l + 1 : ℝ) * β))) ((q ^ β - 1)⁻¹) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  set u : ℝ := q ^ (-β)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hq0.le _
  have hu1 : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hβ)
  have hterm : (fun l : ℕ ↦ q ^ (-((l + 1 : ℝ) * β))) = fun l : ℕ ↦ u * u ^ l := by
    ext l; rw [← pow_succ', ← Real.rpow_natCast u (l + 1), ← Real.rpow_mul hq0.le]
    congr 1; push_cast; ring
  have hval : u * (1 - u)⁻¹ = (q ^ β - 1)⁻¹ := by
    have hprod : u⁻¹ * (1 - u) = q ^ β - 1 := by
      rw [show u⁻¹ = q ^ β by rw [← Real.rpow_neg hq0.le, neg_neg], mul_sub, mul_one,
        ← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero]
    rw [← hprod, mul_inv, inv_inv]
  rw [hterm, ← hval]; exact (hasSum_geometric_of_lt_one hu0 hu1).mul_left u

private lemma kernelSeriesTerm_hlpKernel_eq {q : ℕ} (hq : 1 < q) (r α : ℝ) (l : ℕ) :
    kernelSeriesTerm q r α hlpKernel l =
      (q : ℝ) ^ (-((l + 1 : ℝ) * (α / r))) +
        (q : ℝ) ^ (-((l + 1 : ℝ) * (1 - (α + 1) / r))) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hq0 : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans_le hq1
  have hpow_ge : (1 : ℝ) ≤ (q : ℝ) ^ (l + 1 : ℕ) := one_le_pow₀ hq1
  rw [kernelSeriesTerm_def, hlpKernel_def, hlpKernel_def, max_eq_right hpow_ge,
    max_eq_left (inv_le_one_of_one_le₀ hpow_ge), inv_one, one_mul,
    ← Real.rpow_natCast (q : ℝ) (l + 1), ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]
  congr 1 <;> (congr 1; push_cast; ring)

/-- Convergence of the Hardy--Littlewood--P\'olya kernel series when $1 < q$, $1 < r$, $0 < \alpha$,
and $\alpha + 1 < r$. -/
theorem summableKernelSeries_hlpKernel {q : ℕ} (hq : 1 < q) {r α : ℝ}
    (hr : 1 < r) (hα : 0 < α) (hαr : α + 1 < r) : SummableKernelSeries q r α hlpKernel := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  rw [summableKernelSeries_iff, funext (kernelSeriesTerm_hlpKernel_eq hq r α)]
  exact (hasSum_rpow_neg_succ hq1 (div_pos hα hr0)).summable.add
    (hasSum_rpow_neg_succ hq1 (sub_pos.mpr ((div_lt_one hr0).mpr hαr))).summable

/-- Finiteness of `eKernelConst` for `hlpKernel` when $1 < q$, $1 < r$, $0 < \alpha$, and
$\alpha + 1 < r$. -/
theorem eKernelConst_hlpKernel_lt_top {q : ℕ} (hq : 1 < q) {r α : ℝ}
    (hr : 1 < r) (hα : 0 < α) (hαr : α + 1 < r) : eKernelConst q r α hlpKernel < ∞ :=
  (eKernelConst_lt_top_iff_summable hq isHardyHilbertKernel_hlpKernel).mpr
    (summableKernelSeries_hlpKernel hq hr hα hαr)

/-- Exact closed-form evaluation of `kernelConst` for `hlpKernel` when $1 < q$, $1 < r$,
$0 < \alpha$, and $\alpha + 1 < r$. -/
theorem kernelConst_hlpKernel_eq {q : ℕ} (hq : 1 < q) {r α : ℝ}
    (hr : 1 < r) (hα : 0 < α) (hαr : α + 1 < r) :
    kernelConst q r α hlpKernel = (1 - (q : ℝ)⁻¹) *
      (1 + ((q : ℝ) ^ (α / r) - 1)⁻¹ + ((q : ℝ) ^ (1 - (α + 1) / r) - 1)⁻¹) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs₁ := hasSum_rpow_neg_succ hq1 (div_pos hα hr0)
  have hs₂ := hasSum_rpow_neg_succ hq1 (sub_pos.mpr ((div_lt_one hr0).mpr hαr))
  have h11 : hlpKernel 1 1 = 1 := by simp [hlpKernel_def]
  rw [kernelConst_def, h11, funext (kernelSeriesTerm_hlpKernel_eq hq r α),
    (hs₁.add hs₂).tsum_eq, add_assoc]

private lemma hardyKernel_le_hlpKernel {s t : ℝ} (hs : 0 < s) :
    hardyKernel s t ≤ hlpKernel s t := by
  rw [hardyKernel_def, hlpKernel_def]; split_ifs with hts
  · rw [max_eq_left hts]
  · exact inv_nonneg.mpr (hs.le.trans (le_max_left s t))

private lemma hilbertKernel_le_hlpKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    hilbertKernel s t ≤ hlpKernel s t := by
  rw [hilbertKernel_def, hlpKernel_def]
  exact inv_anti₀ (lt_max_of_lt_left hs)
    (max_le (le_add_of_nonneg_right ht.le) (le_add_of_nonneg_left hs.le))

/-- Convergence of the Hardy kernel series when $1 < q$, $1 < r$, $0 < \alpha$, and
$\alpha + 1 < r$. -/
theorem summableKernelSeries_hardyKernel {q : ℕ} (hq : 1 < q) {r α : ℝ}
    (hr : 1 < r) (hα : 0 < α) (hαr : α + 1 < r) : SummableKernelSeries q r α hardyKernel :=
  (summableKernelSeries_hlpKernel hq hr hα hαr).mono (zero_lt_one.trans hq)
    isHardyHilbertKernel_hardyKernel (fun _ hs _ _ ↦ hardyKernel_le_hlpKernel hs)

/-- Finiteness of `eKernelConst` for `hardyKernel` when $1 < q$, $1 < r$, $0 < \alpha$, and
$\alpha + 1 < r$. -/
theorem eKernelConst_hardyKernel_lt_top {q : ℕ} (hq : 1 < q) {r α : ℝ}
    (hr : 1 < r) (hα : 0 < α) (hαr : α + 1 < r) : eKernelConst q r α hardyKernel < ∞ :=
  (eKernelConst_lt_top_iff_summable hq isHardyHilbertKernel_hardyKernel).mpr
    (summableKernelSeries_hardyKernel hq hr hα hαr)

/-- Exact closed-form evaluation of `kernelConst` for `hardyKernel` when $1 < q$, $0 < r$, and
$\alpha + 1 < r$. -/
theorem kernelConst_hardyKernel_eq {q : ℕ} (hq : 1 < q) {r α : ℝ}
    (hr : 0 < r) (hαr : α + 1 < r) :
    kernelConst q r α hardyKernel =
      (1 - (q : ℝ)⁻¹) * (1 + ((q : ℝ) ^ (1 - (α + 1) / r) - 1)⁻¹) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h11 : hardyKernel 1 1 = 1 := by simp [hardyKernel_def]
  have hterm : kernelSeriesTerm q r α hardyKernel =
      fun l : ℕ ↦ (q : ℝ) ^ (-((l + 1 : ℝ) * (1 - (α + 1) / r))) := by
    ext l
    have hpow_gt : (1 : ℝ) < (q : ℝ) ^ (l + 1 : ℕ) := one_lt_pow₀ hq1 (Nat.succ_ne_zero l)
    have hinv_le : ((q : ℝ) ^ (l + 1 : ℕ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_gt.le
    simp only [kernelSeriesTerm_def, hardyKernel_def, not_le_of_gt hpow_gt, ↓reduceIte, hinv_le,
      zero_mul, zero_add, inv_one, one_mul]
    congr 1; ring
  rw [kernelConst_def, h11, hterm,
    (hasSum_rpow_neg_succ hq1 (sub_pos.mpr ((div_lt_one hr).mpr hαr))).tsum_eq]

/-- Convergence of the Hilbert kernel series when $1 < q$, $1 < r$, $0 < \alpha$, and
$\alpha + 1 < r$. -/
theorem summableKernelSeries_hilbertKernel {q : ℕ} (hq : 1 < q) {r α : ℝ}
    (hr : 1 < r) (hα : 0 < α) (hαr : α + 1 < r) : SummableKernelSeries q r α hilbertKernel :=
  (summableKernelSeries_hlpKernel hq hr hα hαr).mono (zero_lt_one.trans hq)
    isHardyHilbertKernel_hilbertKernel (fun _ hs _ ht ↦ hilbertKernel_le_hlpKernel hs ht)

/-- Finiteness of `eKernelConst` for `hilbertKernel` when $1 < q$, $1 < r$, $0 < \alpha$, and
$\alpha + 1 < r$. -/
theorem eKernelConst_hilbertKernel_lt_top {q : ℕ} (hq : 1 < q) {r α : ℝ}
    (hr : 1 < r) (hα : 0 < α) (hαr : α + 1 < r) : eKernelConst q r α hilbertKernel < ∞ :=
  (eKernelConst_lt_top_iff_summable hq isHardyHilbertKernel_hilbertKernel).mpr
    (summableKernelSeries_hilbertKernel hq hr hα hαr)
end KernelSeriesConstant

/-! ### 5. Concrete Non-Vacuity Benchmark on $\mathbb{Q}_2$ -/

section PadicTwoBenchmark

/-- Concrete non-vacuity benchmark on $\mathbb{Q}_2$ ($q = 2$) with $r = 3$ and $\alpha = 1$:
`hlpKernel` satisfies `SummableKernelSeries 2 3 1 hlpKernel` with exact constant
$C_{3, 2}(\mathrm{HLP}) = \frac{1}{2} + \frac{1}{2^{1/3} - 1}$, and applying `localHLPOp` to the
indicator of $\mathbb{Z}_2 = B^0$ at $1 \in \mathbb{Q}_2$ evaluates to $1$. -/
theorem localHLPOp_valuationBall_zero_padic_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    SummableKernelSeries 2 3 1 hlpKernel ∧
      kernelConst 2 3 1 hlpKernel = 1 / 2 + (2 ^ (1 / 3 : ℝ) - 1)⁻¹ ∧
      localHLPOp ℚ_[2] ((TauCeti.valuationBall ℚ_[2] 0).indicator (fun _ ↦ (1 : ℝ))) 1 = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  refine ⟨summableKernelSeries_hlpKernel one_lt_two (by norm_num) one_pos (by norm_num), ?_, ?_⟩
  · rw [kernelConst_hlpKernel_eq one_lt_two (by norm_num) one_pos (by norm_num)]
    push_cast
    have hsub : (1 : ℝ) - (1 + 1) / 3 = 1 / 3 := by norm_num
    have hhalf : (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    rw [hsub, hhalf]; ring
  · rw [localHLPOp_eq_integral_univ ℚ_[2] _ one_ne_zero]
    have hcongr : (fun t : ℚ_[2] ↦
          (TauCeti.valuationBall ℚ_[2] 0).indicator (fun _ ↦ (1 : ℝ)) t /
            max (TauCeti.normalizedAbsoluteValue ℚ_[2] 1 : ℝ)
              (TauCeti.normalizedAbsoluteValue ℚ_[2] t : ℝ)) =
        (TauCeti.valuationBall ℚ_[2] 0).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t; by_cases ht : t ∈ TauCeti.valuationBall ℚ_[2] 0
      · have hle : (TauCeti.normalizedAbsoluteValue ℚ_[2] t : ℝ) ≤ 1 := by
          simpa using mem_valuationBall_iff_coe_normalizedAbsoluteValue_le.mp ht
        rw [indicator_of_mem ht, map_one, NNRat.cast_one, max_eq_left hle, div_one]
      · rw [indicator_of_notMem ht, zero_div]
    rw [hcongr, integral_indicator (measurableSet_valuationBall 0), setIntegral_const,
      localAddHaar_real_valuationBall_zero, smul_eq_mul, mul_one]
end PadicTwoBenchmark

end Papers.arxiv_2506_11494
