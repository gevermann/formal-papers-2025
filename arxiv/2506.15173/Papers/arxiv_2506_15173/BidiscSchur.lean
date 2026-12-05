module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Aleksandrov, Vladimir Peller,
   "Analytic Schur multipliers", arXiv:2506.15173, https://arxiv.org/abs/2506.15173. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_15173/README.md.
-/

public import PaperLib.Analysis.Complex.RadialPoisson.Bidisc
public import PaperLib.Analysis.OperatorIdeal.DoubleOperatorIntegral.Basic
public import PaperLib.Analysis.OperatorSpace.HaagerupTensor.Haagerup

/-!
# Section 4: Analytic Schur Multipliers on the Bidisc

Formalizes Section 4 of A. B. Aleksandrov and V. V. Peller,
*"Analytic Schur multipliers"* (`arXiv:2506.15173v1`):

* The bidisc function spaces `H^\infty_{\mathrm{r}}(\mathbb{D})`,
  `H^\infty_{\mathrm{r}}(\mathbb{D}^2)`, the disc algebra `C_{\mathrm{A}}(\mathbb{D})`,
  the slice-wise disc algebra `C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2)`, and the analytic Schur
  multiplier class `\mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2)` with circle Borel Schur norm
  `\|\Phi\|_{\mathfrak{M}(\mathbb{T}^2)}`.
* **Theorem 4.1**: `\mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2) \cap
  \mathrm{C}^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2) = \mathrm{C}_{\mathrm{A}}
  \otimes_{\mathrm{h}} \mathrm{C}_{\mathrm{A}}` isometrically, with
  `\|\Phi\|_{\mathrm{C}_{\mathrm{A}} \otimes_{\mathrm{h}} \mathrm{C}_{\mathrm{A}}} =
  \|\Phi\|_{\mathfrak{M}(\mathbb{T}^2)} = \|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{T}^2)}`.
* **Lemma 4.2**: Every `\Phi \in \mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2)`
  belongs to `\mathfrak{M}_{\mathrm{d}}(\mathbb{D}^2)` with
  `\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{D}^2)} \le
  \|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{T}^2)}`, proved via rotation-invariant 2D disc
  Poisson averaging on `(0, 2\pi]^2` and Theorem 4.1.
* **Theorem 4.3**: `\mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2) =
  H^\infty_{\mathrm{r}}(\mathbb{D}) \otimes_{\mathrm{h}}
  H^\infty_{\mathrm{r}}(\mathbb{D})` isometrically, proved via Lemma 4.2, Pisier's factorization
  on `\mathbb{D}^2`, weakly continuous separable Hilbert realization, weak-limit radial extension
  to `\overline{\mathbb{D}}`, and closed-subspace orthonormal series lifting.

## Main declarations

* `Papers.arxiv_2506_15173.IsBorelSchurMultiplierCircle`,
  `Papers.arxiv_2506_15173.borelSchurNormCircle`,
  `Papers.arxiv_2506_15173.diskRadialOneSet`,
  `Papers.arxiv_2506_15173.diskAlgebraOneSet`,
  `Papers.arxiv_2506_15173.MemBidiscRadialTwo`,
  `Papers.arxiv_2506_15173.MemBidiscSliceDiskAlgTwo`,
  `Papers.arxiv_2506_15173.IsAnalyticSchurMultiplierBidisc`,
  `Papers.arxiv_2506_15173.analyticSchurNormBidisc`.
* `Papers.arxiv_2506_15173.analyticSchurBidisc_sliceDiskAlg_iff_haagerup`,
  `Papers.arxiv_2506_15173.haagerupNorm_bidisc_diskAlg_eq`: Theorem 4.1.
* `Papers.arxiv_2506_15173.isDiscreteSchurMultiplier_openBidisc_of_analyticSchur`,
  `Papers.arxiv_2506_15173.discreteSchurNorm_openBidisc_le_circle`: Lemma 4.2.
* `Papers.arxiv_2506_15173.isAnalyticSchurMultiplierBidisc_iff_haagerup`,
  `Papers.arxiv_2506_15173.haagerupNorm_diskRadial_eq`: Theorem 4.3.

## Source correspondence

* `AnalMult.tex`: Section 4 (lines 565--764). See `README.md` (`## Formalization Notes`) for
  discussion of the closed-boundary diagonal convergence remark at lines 676 and 724.
-/

public section

noncomputable section

open Complex DoubleOperatorIntegral Filter HaagerupTensor InnerProductSpace MeasureTheory Metric
  SchurMultiplier Set Topology
open scoped ENNReal InnerProductSpace Real lp

namespace Papers.arxiv_2506_15173

/-! ## Section 4.1: Borel Schur Multipliers on the Torus and Bidisc Function Spaces -/

section BidiscSpaces

/-- Universal Borel Schur multipliers on the two-torus `\mathbb{T}^2`
(`\mathfrak{M}(\mathbb{T}^2)`). -/
abbrev IsBorelSchurMultiplierCircle (Φ : Circle → Circle → ℂ) : Prop :=
  IsBorelSchurMultiplier Φ

/-- Universal Borel Schur multiplier norm `\|\Phi\|_{\mathfrak{M}(\mathbb{T}^2)}`. -/
abbrev borelSchurNormCircle (Φ : Circle → Circle → ℂ) : ℝ :=
  borelSchurNorm Φ

/-- Every universal Borel Schur multiplier on `\mathbb{T}^2` is a discrete Schur multiplier with
contractive norm `\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{T}^2)} \le
\|\Phi\|_{\mathfrak{M}(\mathbb{T}^2)}`. -/
theorem isDiscreteSchurMultiplier_and_norm_le_of_borelCircle {Φ : Circle → Circle → ℂ}
    (hΦ : IsBorelSchurMultiplierCircle Φ) :
    IsDiscreteSchurMultiplier Φ ∧ discreteSchurNorm Φ ≤ borelSchurNormCircle Φ :=
  ⟨hΦ.isDiscreteSchurMultiplier, discreteSchurNorm_le_borelSchurNorm hΦ⟩

/-- Haagerup-series sufficiency on `\mathbb{T}^2`: a pointwise Haagerup series of measurable
square-bounded columns on `Circle` belongs to `\mathfrak{M}(\mathbb{T}^2)` with norm at most
`M₁ * M₂`. -/
theorem borelSchurCircle_of_hasSum_mul {φ ψ : ℕ → Circle → ℂ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hφ_meas : ∀ n, Measurable (φ n)) (hψ_meas : ∀ n, Measurable (ψ n))
    (hφ_sum : ∀ ζ, Summable fun n ↦ ‖φ n ζ‖ ^ 2) (hψ_sum : ∀ ξ, Summable fun n ↦ ‖ψ n ξ‖ ^ 2)
    (hφ_sq : ∀ ζ, (∑' n, ‖φ n ζ‖ ^ 2) ≤ M₁ ^ 2)
    (hψ_sq : ∀ ξ, (∑' n, ‖ψ n ξ‖ ^ 2) ≤ M₂ ^ 2)
    {Φ : Circle → Circle → ℂ} (hΦ_sum : ∀ ζ ξ, HasSum (fun n ↦ φ n ζ * ψ n ξ) (Φ ζ ξ)) :
    IsBorelSchurMultiplierCircle Φ ∧ borelSchurNormCircle Φ ≤ M₁ * M₂ :=
  isBorelSchurMultiplier_of_hasSum_mul hM₁ hM₂ hφ_meas hψ_meas hφ_sum hψ_sum hφ_sq hψ_sq hΦ_sum

/-- The one-variable radial-limit Hardy space `H^\infty_{\mathrm{r}}(\mathbb{D})` as a subset
of `closedUnitDisk → ℂ`. -/
def diskRadialOneSet : Set (closedUnitDisk → ℂ) :=
  { f : closedUnitDisk → ℂ | MemDiskRadial f }

@[simp] theorem mem_diskRadialOneSet_iff {f : closedUnitDisk → ℂ} :
    f ∈ diskRadialOneSet ↔ MemDiskRadial f := Iff.rfl

/-- `diskRadialOneSet` is a uniformly closed subspace of `closedUnitDisk → ℂ`. -/
theorem isUniformlyClosedSubspace_diskRadialOneSet :
    IsUniformlyClosedSubspace diskRadialOneSet := by
  rw [isUniformlyClosedSubspace_def]
  refine ⟨memDiskRadial_zero, fun _ hf _ hg ↦ hf.add hg, fun c _ hf ↦ hf.smul c,
    fun f g hf hunif ↦ ?_⟩
  let F : ℕ → DiskRadialAlg := fun n ↦ toDiskRadialAlg (hf n)
  have hF_apply (n : ℕ) (z : closedUnitDisk) : (F n).1 z = f n z := rfl
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hunif 1 one_pos).exists
  have hg_bdd : ∃ B : ℝ, ∀ z : closedUnitDisk, ‖g z‖ ≤ B := by
    refine ⟨‖F N‖ + 1, fun z ↦ ?_⟩
    have hz : ‖g z - (F N).1 z‖ < 1 := by
      simpa only [dist_eq_norm, hF_apply] using hN z
    linarith [norm_sub_norm_le (g z) ((F N).1 z), norm_diskRadialAlg_apply_le (F N) z]
  let G : lp (fun _ : closedUnitDisk ↦ ℂ) ∞ := ⟨g, memℓp_infty ⟨hg_bdd.choose, by
    rintro _ ⟨z, rfl⟩; exact hg_bdd.choose_spec z⟩⟩
  have hconv : Tendsto (fun n ↦ (F n).1) atTop (𝓝 G) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le fun z ↦ ?_) (half_lt_self hε)
    rw [lp.coeFn_sub, Pi.sub_apply]
    change ‖(F n).1 z - g z‖ ≤ ε / 2
    rw [← dist_eq_norm, dist_comm]
    exact (hn z).le
  have hmem : G ∈ DiskRadialAlg :=
    isClosed_diskRadialAlg.mem_of_tendsto hconv (Eventually.of_forall fun n ↦ (F n).2)
  exact mem_diskRadialAlg_iff.mp hmem

/-- The disc algebra `\mathrm{C}_{\mathrm{A}}(\mathbb{D}) = A(\mathbb{D})` as a subset of
`closedUnitDisk → ℂ`. -/
def diskAlgebraOneSet : Set (closedUnitDisk → ℂ) :=
  { f : closedUnitDisk → ℂ | ∃ F : DiskAlgebra, ∀ z, F.1 z = f z }

@[simp] theorem mem_diskAlgebraOneSet_iff {f : closedUnitDisk → ℂ} :
    f ∈ diskAlgebraOneSet ↔ ∃ F : DiskAlgebra, ∀ z, F.1 z = f z := Iff.rfl

/-- Circle boundary-trace subspace of `\mathrm{C}_{\mathrm{A}}(\mathbb{D})` inside `Circle → ℂ`. -/
def diskAlgebraCircleTraceSet : Set (Circle → ℂ) :=
  Set.range (fun F : DiskAlgebra ↦ ⇑(diskAlgebraToCircle F))

/-- Boundary-trace characterization of `diskAlgebraCircleTraceSet` on `Circle`. -/
theorem diskAlgebraCircleTraceSet_iff (g : Circle → ℂ) :
    g ∈ diskAlgebraCircleTraceSet ↔
      ∃ F : DiskAlgebra, ∀ ζ : Circle, F.1 (circleToClosedDisk ζ) = g ζ := by
  simp only [diskAlgebraCircleTraceSet, Set.mem_range, funext_iff, coe_diskAlgebraToCircle_apply]

/-- `diskAlgebraOneSet` is a uniformly closed subspace of `closedUnitDisk → ℂ`. -/
theorem isUniformlyClosedSubspace_diskAlgebraOneSet :
    IsUniformlyClosedSubspace diskAlgebraOneSet := by
  rw [isUniformlyClosedSubspace_def]
  refine ⟨⟨0, fun _ ↦ rfl⟩, ?_, ?_, fun f g hf hunif ↦ ?_⟩
  · rintro _ ⟨F, hF⟩ _ ⟨G, hG⟩; exact ⟨F + G, fun z ↦ congrArg₂ (· + ·) (hF z) (hG z)⟩
  · rintro c _ ⟨F, hF⟩; exact ⟨c • F, fun z ↦ congrArg (c * ·) (hF z)⟩
  · choose F hF using hf
    have hg_cont : Continuous g := hunif.continuous
      ((Eventually.of_forall fun n ↦ by
        rw [show f n = ⇑(F n).1 from funext fun z ↦ (hF n z).symm]
        exact (F n).1.continuous).frequently)
    let Gc : C(closedUnitDisk, ℂ) := ⟨g, hg_cont⟩
    have hFG : Tendsto (fun n ↦ (F n).1) atTop (𝓝 Gc) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
      refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr fun z ↦ ?_)
        (half_lt_self hε)
      change dist ((F n).1 z) (g z) ≤ ε / 2
      rw [hF n z, dist_comm]; exact (hn z).le
    have hmem : Gc ∈ DiskAlgebra :=
      isClosed_diskAlgebra.mem_of_tendsto hFG (Eventually.of_forall fun n ↦ (F n).2)
    exact ⟨⟨Gc, hmem⟩, fun _ ↦ rfl⟩

private def diskAlgebraCircleSubmodule : Submodule ℂ C(Circle, ℂ) where
  carrier := Set.range diskAlgebraToCircle
  add_mem' := by rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩; exact ⟨F + G, map_add _ F G⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by rintro c _ ⟨F, rfl⟩; exact ⟨c • F, map_smul _ c F⟩

/-- `diskAlgebraCircleTraceSet` is a uniformly closed subspace of `Circle → ℂ`. -/
theorem isUniformlyClosedSubspace_diskAlgebraCircleTraceSet :
    IsUniformlyClosedSubspace diskAlgebraCircleTraceSet := by
  have hS_closed : IsClosed (diskAlgebraCircleSubmodule : Set C(Circle, ℂ)) :=
    isClosed_range_diskAlgebraToCircle
  have him : DFunLike.coe '' (diskAlgebraCircleSubmodule : Set C(Circle, ℂ)) =
      diskAlgebraCircleTraceSet := by
    ext g
    simp only [Set.mem_image, SetLike.mem_coe, diskAlgebraCircleTraceSet, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨F, rfl⟩, rfl⟩; exact ⟨F, rfl⟩
    · rintro ⟨F, rfl⟩; exact ⟨diskAlgebraToCircle F, ⟨F, rfl⟩, rfl⟩
  rw [← him]
  exact isUniformlyClosedSubspace_image_closed_continuousMap diskAlgebraCircleSubmodule hS_closed

/-- The class `H^\infty_{\mathrm{r}}(\mathbb{D}^2)` of bounded holomorphic functions on
`\mathbb{D}^2` admitting coordinatewise radial limits everywhere on `\overline{\mathbb{D}}^2`. -/
abbrev MemBidiscRadialTwo (Φ : closedUnitDisk × closedUnitDisk → ℂ) : Prop :=
  MemDiskRadialTwo Φ

/-- The class `\mathrm{C}^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2)` of bounded analytic
functions on `\mathbb{D}^2` whose coordinate slices belong to the disc algebra
`\mathrm{C}_{\mathrm{A}}`. -/
abbrev MemBidiscSliceDiskAlgTwo (Φ : closedUnitDisk × closedUnitDisk → ℂ) : Prop :=
  MemDiskContBoundaryTwo Φ

/-- **Definition (bidisc analytic Schur multipliers, Section 4)**:
`\mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2)` consists of functions
`\Phi \in H^\infty_{\mathrm{r}}(\mathbb{D}^2)` whose boundary trace `\Phi|_{\mathbb{T}^2}`
belongs to `\mathfrak{M}(\mathbb{T}^2)`. -/
def IsAnalyticSchurMultiplierBidisc (Φ : closedUnitDisk × closedUnitDisk → ℂ) : Prop :=
  MemBidiscRadialTwo Φ ∧
    IsBorelSchurMultiplierCircle (fun ζ ξ : Circle ↦
      Φ (circleToClosedDisk ζ, circleToClosedDisk ξ))

/-- Definitional expansion of `IsAnalyticSchurMultiplierBidisc`. -/
theorem isAnalyticSchurMultiplierBidisc_def
    (Φ : closedUnitDisk × closedUnitDisk → ℂ) :
    IsAnalyticSchurMultiplierBidisc Φ ↔
      MemBidiscRadialTwo Φ ∧
        IsBorelSchurMultiplierCircle (fun ζ ξ : Circle ↦
          Φ (circleToClosedDisk ζ, circleToClosedDisk ξ)) := by
  rfl

/-- Torus Borel Schur norm `\|\Phi\|_{\mathfrak{M}(\mathbb{T}^2)}` of an analytic Schur
multiplier on `\overline{\mathbb{D}}^2`. -/
def analyticSchurNormBidisc (Φ : closedUnitDisk × closedUnitDisk → ℂ) : ℝ :=
  borelSchurNormCircle (fun ζ ξ : Circle ↦ Φ (circleToClosedDisk ζ, circleToClosedDisk ξ))

/-- Definitional expansion of `analyticSchurNormBidisc`. -/
theorem analyticSchurNormBidisc_def (Φ : closedUnitDisk × closedUnitDisk → ℂ) :
    analyticSchurNormBidisc Φ =
      borelSchurNormCircle (fun ζ ξ : Circle ↦
        Φ (circleToClosedDisk ζ, circleToClosedDisk ξ)) := by
  rfl

/-- Every `IsAnalyticSchurMultiplierBidisc Φ` has discrete Schur boundary trace on
`\mathbb{T}^2` with `discreteSchurNorm (Φ|_{\mathbb{T}^2}) ≤ analyticSchurNormBidisc Φ`. -/
theorem IsAnalyticSchurMultiplierBidisc.discreteSchur_circle
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : IsAnalyticSchurMultiplierBidisc Φ) :
    IsDiscreteSchurMultiplier (fun ζ ξ : Circle ↦
        Φ (circleToClosedDisk ζ, circleToClosedDisk ξ)) ∧
      discreteSchurNorm (fun ζ ξ : Circle ↦ Φ (circleToClosedDisk ζ, circleToClosedDisk ξ)) ≤
        analyticSchurNormBidisc Φ :=
  isDiscreteSchurMultiplier_and_norm_le_of_borelCircle hΦ.2

/-- Non-trivial positive witness on the bidisc:
`\Phi(z, w) = z w` lies in `\mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2) \cap
\mathrm{C}^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2)` with `analyticSchurNormBidisc Φ ≤ 1` and
`\Phi(1, 1) = 1 \neq 0`. -/
theorem witness_diskCoordTwoProd_isAnalyticSchurMultiplierBidisc :
    IsAnalyticSchurMultiplierBidisc (fun p ↦ diskCoordTwoProd p) ∧
      MemBidiscSliceDiskAlgTwo (fun p ↦ diskCoordTwoProd p) ∧
      analyticSchurNormBidisc (fun p ↦ diskCoordTwoProd p) ≤ 1 ∧
      diskCoordTwoProd (circleToClosedDisk 1, circleToClosedDisk 1) ≠ 0 := by
  have hslice : MemBidiscSliceDiskAlgTwo (fun p ↦ diskCoordTwoProd p) :=
    mem_diskContBoundaryTwoAlg_iff.mp diskCoordTwoProd_mem_diskContBoundaryTwoAlg
  have hrad : MemBidiscRadialTwo (fun p ↦ diskCoordTwoProd p) := hslice.memDiskRadialTwo
  let φ : ℕ → Circle → ℂ := fun n ζ ↦ if n = 0 then (ζ : ℂ) else 0
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      have hfun : φ 0 = fun ζ : Circle ↦ diskRadialCoord.1 (circleToClosedDisk ζ) := by
        ext ζ; rfl
      exact hfun ▸ measurable_restrict_of_memDiskRadial diskRadialCoord.2
    · simp [φ, hn, measurable_const]
  have hbor := borelSchurCircle_of_hasSum_mul (φ := φ) (ψ := φ) zero_le_one zero_le_one
    hφ_meas hφ_meas
    (fun ζ ↦ summable_of_ne_finset_zero (f := fun n ↦ ‖φ n ζ‖ ^ 2) (s := {0}) fun n hn ↦ by
      simp [φ, Finset.mem_singleton.not.mp hn])
    (fun ξ ↦ summable_of_ne_finset_zero (f := fun n ↦ ‖φ n ξ‖ ^ 2) (s := {0}) fun n hn ↦ by
      simp [φ, Finset.mem_singleton.not.mp hn])
    (fun ζ ↦ le_of_eq_of_le (tsum_eq_single 0 fun n hn ↦ by simp [φ, hn])
      (by simp [φ]))
    (fun ξ ↦ le_of_eq_of_le (tsum_eq_single 0 fun n hn ↦ by simp [φ, hn])
      (by simp [φ]))
    (Φ := fun ζ ξ : Circle ↦ diskCoordTwoProd (circleToClosedDisk ζ, circleToClosedDisk ξ))
    fun ζ ξ ↦ by
      have h0 : (fun n : ℕ ↦ φ n ζ * φ n ξ) = fun n ↦
          if n = 0 then diskCoordTwoProd (circleToClosedDisk ζ, circleToClosedDisk ξ) else 0 := by
        ext n; by_cases hn : n = 0 <;> simp [φ, hn]
      exact h0 ▸ hasSum_ite_eq 0 _
  refine ⟨(isAnalyticSchurMultiplierBidisc_def _).mpr ⟨hrad, hbor.1⟩, hslice,
    by rw [analyticSchurNormBidisc_def]; exact hbor.2.trans (by norm_num), ?_⟩
  simp

end BidiscSpaces

/-! ## Section 4.2: Theorem 4.1, Lemma 4.2, and Theorem 4.3 on the Bidisc -/

section BidiscSchur

private def bidiscCircleTrace (Φ : closedUnitDisk × closedUnitDisk → ℂ) : Circle → Circle → ℂ :=
  fun ζ ξ ↦ Φ (circleToClosedDisk ζ, circleToClosedDisk ξ)

private lemma memBidiscRadialTwo_and_norm_le_of_memHaagerupTensor
    {X : Set (closedUnitDisk → ℂ)} (hX_sub : X ⊆ diskRadialOneSet)
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : MemHaagerupTensor X X (Function.curry Φ)) :
    IsAnalyticSchurMultiplierBidisc Φ ∧
      analyticSchurNormBidisc Φ ≤ haagerupNorm X X (Function.curry Φ) := by
  have hΦ_rad : MemHaagerupTensor diskRadialOneSet diskRadialOneSet (Function.curry Φ) :=
    hΦ.mono hX_sub hX_sub
  have hℓp : Memℓp Φ ∞ := memℓp_infty ⟨haagerupNorm X X (Function.curry Φ), by
    rintro _ ⟨⟨z, w⟩, rfl⟩; exact norm_apply_le_haagerupNorm hΦ z w⟩
  have hrad2 : MemBidiscRadialTwo Φ := (memDiskRadialTwo_iff_separately Φ).mpr ⟨hℓp,
    fun w ↦ mem_diskRadialOneSet_iff.mp
      (hΦ_rad.slice_left_mem isUniformlyClosedSubspace_diskRadialOneSet w),
    fun z ↦ mem_diskRadialOneSet_iff.mp
      (hΦ_rad.slice_right_mem isUniformlyClosedSubspace_diskRadialOneSet z)⟩
  have hbor_rep {φ ψ : ℕ → closedUnitDisk → ℂ}
      (hrep : IsHaagerupRepresentation X X (Function.curry Φ) φ ψ) :
      IsBorelSchurMultiplierCircle (bidiscCircleTrace Φ) ∧
        borelSchurNormCircle (bidiscCircleTrace Φ) ≤ seqSquareNorm φ * seqSquareNorm ψ := by
    rw [isHaagerupRepresentation_def] at hrep
    refine borelSchurCircle_of_hasSum_mul (seqSquareNorm_nonneg φ) (seqSquareNorm_nonneg ψ)
      (fun n ↦ measurable_restrict_of_memDiskRadial
        (mem_diskRadialOneSet_iff.mp (hX_sub (hrep.1 n))))
      (fun n ↦ measurable_restrict_of_memDiskRadial
        (mem_diskRadialOneSet_iff.mp (hX_sub (hrep.2.1 n))))
      (fun ζ ↦ ((isSquareBoundedSeq_def φ).mp hrep.2.2.1).1 (circleToClosedDisk ζ))
      (fun ξ ↦ ((isSquareBoundedSeq_def ψ).mp hrep.2.2.2.1).1 (circleToClosedDisk ξ))
      (fun ζ ↦ hrep.2.2.1.tsum_norm_sq_le_seqSquareNorm_sq (circleToClosedDisk ζ))
      (fun ξ ↦ hrep.2.2.2.1.tsum_norm_sq_le_seqSquareNorm_sq (circleToClosedDisk ξ))
      (fun ζ ξ ↦ hrep.2.2.2.2 (circleToClosedDisk ζ) (circleToClosedDisk ξ))
  obtain ⟨φ₀, ψ₀, hrep₀⟩ := (memHaagerupTensor_def _ _ _).mp hΦ
  have hbor0 : IsBorelSchurMultiplierCircle (bidiscCircleTrace Φ) := (hbor_rep hrep₀).1
  have hnorm_le : analyticSchurNormBidisc Φ ≤ haagerupNorm X X (Function.curry Φ) := by
    rw [haagerupNorm_def, analyticSchurNormBidisc_def]
    exact le_csInf ⟨_, φ₀, ψ₀, hrep₀, rfl⟩ fun _ ⟨φ, ψ, hrep, hr⟩ ↦ hr ▸ (hbor_rep hrep).2
  exact ⟨(isAnalyticSchurMultiplierBidisc_def Φ).mpr ⟨hrad2, hbor0⟩, hnorm_le⟩

private lemma bidisc_haagerup_lift {X : Set (closedUnitDisk → ℂ)} {X_c : Set (Circle → ℂ)}
    (hX_sub : X ⊆ diskRadialOneSet)
    (hX_lift : ∀ g ∈ X_c,
      ∃ f : closedUnitDisk → ℂ, f ∈ X ∧ ∀ ζ : Circle, f (circleToClosedDisk ζ) = g ζ)
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ_rad : MemBidiscRadialTwo Φ)
    {φ_c ψ_c : ℕ → Circle → ℂ}
    (hrep_c : IsHaagerupRepresentation X_c X_c (bidiscCircleTrace Φ) φ_c ψ_c) :
    ∃ φ ψ, IsHaagerupRepresentation X X (Function.curry Φ) φ ψ ∧
      seqSquareNorm φ ≤ seqSquareNorm φ_c ∧ seqSquareNorm ψ ≤ seqSquareNorm ψ_c := by
  rw [isHaagerupRepresentation_def] at hrep_c
  choose φ hφX hφ_eq using fun n ↦ hX_lift (φ_c n) (hrep_c.1 n)
  choose ψ hψX hψ_eq using fun n ↦ hX_lift (ψ_c n) (hrep_c.2.1 n)
  have hφ_row : IsRowSquareBounded φ (seqSquareNorm φ_c) := by
    rw [isRowSquareBounded_def]
    refine ⟨seqSquareNorm_nonneg φ_c, tsum_norm_sq_le_of_forall_circle_diskRadial
      (fun n ↦ mem_diskRadialOneSet_iff.mp (hX_sub (hφX n))) fun ζ ↦ by
        simp_rw [hφ_eq]
        exact ⟨((isSquareBoundedSeq_def φ_c).mp hrep_c.2.2.1).1 ζ,
          hrep_c.2.2.1.tsum_norm_sq_le_seqSquareNorm_sq ζ⟩⟩
  have hψ_row : IsRowSquareBounded ψ (seqSquareNorm ψ_c) := by
    rw [isRowSquareBounded_def]
    refine ⟨seqSquareNorm_nonneg ψ_c, tsum_norm_sq_le_of_forall_circle_diskRadial
      (fun n ↦ mem_diskRadialOneSet_iff.mp (hX_sub (hψX n))) fun ξ ↦ by
        simp_rw [hψ_eq]
        exact ⟨((isSquareBoundedSeq_def ψ_c).mp hrep_c.2.2.2.1).1 ξ,
          hrep_c.2.2.2.1.tsum_norm_sq_le_seqSquareNorm_sq ξ⟩⟩
  have hφ_sb := hφ_row.isSquareBoundedSeq
  have hψ_sb := hψ_row.isSquareBoundedSeq
  let Ψ : closedUnitDisk × closedUnitDisk → ℂ := fun p ↦ ∑' n, φ n p.1 * ψ n p.2
  have hD_sub := isUniformlyClosedSubspace_def _ |>.mp isUniformlyClosedSubspace_diskRadialOneSet
  have hΨ_left (w : closedUnitDisk) : MemDiskRadial (fun z ↦ Ψ (z, w)) := by
    rw [← mem_diskRadialOneSet_iff]
    refine hD_sub.2.2.2 (fun N z ↦ ∑ n ∈ Finset.range N, φ n z * ψ n w)
      (fun z ↦ Ψ (z, w)) (fun N ↦ ?_) (hφ_sb.tendstoUniformly_left hψ_sb w)
    induction N with
    | zero =>
      exact (show (fun z : closedUnitDisk ↦ ∑ n ∈ Finset.range 0, φ n z * ψ n w) = 0 from
        funext fun _ ↦ Finset.sum_range_zero _) ▸ hD_sub.1
    | succ N ih =>
      exact (show (fun z ↦ ∑ n ∈ Finset.range (N + 1), φ n z * ψ n w) =
          (fun z ↦ ∑ n ∈ Finset.range N, φ n z * ψ n w) + (ψ N w • φ N) from funext fun z ↦ by
        rw [Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]) ▸
        (hD_sub.2.1 _ ih _ (hD_sub.2.2.1 _ _ (hX_sub (hφX N))))
  have hΨ_right (z : closedUnitDisk) : MemDiskRadial (fun w ↦ Ψ (z, w)) := by
    rw [← mem_diskRadialOneSet_iff]
    refine hD_sub.2.2.2 (fun N w ↦ ∑ n ∈ Finset.range N, φ n z * ψ n w)
      (fun w ↦ Ψ (z, w)) (fun N ↦ ?_) (hφ_sb.tendstoUniformly_right hψ_sb z)
    induction N with
    | zero =>
      exact (show (fun w : closedUnitDisk ↦ ∑ n ∈ Finset.range 0, φ n z * ψ n w) = 0 from
        funext fun _ ↦ Finset.sum_range_zero _) ▸ hD_sub.1
    | succ N ih =>
      exact (show (fun w ↦ ∑ n ∈ Finset.range (N + 1), φ n z * ψ n w) =
          (fun w ↦ ∑ n ∈ Finset.range N, φ n z * ψ n w) + (φ N z • ψ N) from funext fun w ↦ by
        rw [Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]) ▸
        (hD_sub.2.1 _ ih _ (hD_sub.2.2.1 _ _ (hX_sub (hψX N))))
  have heq_circle (ζ ξ : Circle) : Φ (circleToClosedDisk ζ, circleToClosedDisk ξ) =
      Ψ (circleToClosedDisk ζ, circleToClosedDisk ξ) := by
    change bidiscCircleTrace Φ ζ ξ = ∑' n, φ n (circleToClosedDisk ζ) * ψ n (circleToClosedDisk ξ)
    simp_rw [hφ_eq, hψ_eq]
    exact (hrep_c.2.2.2.2 ζ ξ).tsum_eq.symm
  have hΦΨ : Φ = Ψ := eq_of_eqOn_circle_of_separately_memDiskRadial
    hΦ_rad.memDiskRadial_left hΦ_rad.memDiskRadial_right hΨ_left hΨ_right heq_circle
  refine ⟨φ, ψ, ?_, hφ_row.seqSquareNorm_le, hψ_row.seqSquareNorm_le⟩
  rw [isHaagerupRepresentation_def]
  refine ⟨hφX, hψX, hφ_sb, hψ_sb, fun z w ↦ ?_⟩
  have hpt : Function.curry Φ z w = ∑' n, φ n z * ψ n w := congrFun hΦΨ (z, w)
  exact hpt ▸ (hφ_sb.summable_mul hψ_sb z w).hasSum

private lemma diskAlgebraOneSet_sub : diskAlgebraOneSet ⊆ diskRadialOneSet := by
  intro f hf
  rw [mem_diskAlgebraOneSet_iff] at hf
  obtain ⟨F, hF⟩ := hf
  rw [mem_diskRadialOneSet_iff]
  exact (funext fun z ↦ ((coe_diskAlgebraToDiskRadial_apply F z).trans (hF z)).symm) ▸
    (diskAlgebraToDiskRadial F).2

private lemma sliceDiskAlg_forward
    {Φ : closedUnitDisk × closedUnitDisk → ℂ}
    (hΦ : MemHaagerupTensor diskAlgebraOneSet diskAlgebraOneSet (Function.curry Φ)) :
    IsAnalyticSchurMultiplierBidisc Φ ∧ MemBidiscSliceDiskAlgTwo Φ ∧
      analyticSchurNormBidisc Φ ≤
        haagerupNorm diskAlgebraOneSet diskAlgebraOneSet (Function.curry Φ) := by
  obtain ⟨hA, hle⟩ := memBidiscRadialTwo_and_norm_le_of_memHaagerupTensor diskAlgebraOneSet_sub hΦ
  have hA' := hA
  rw [isAnalyticSchurMultiplierBidisc_def] at hA'
  have hℓp : Memℓp Φ ∞ := hA'.1.memℓp
  refine ⟨hA, ?_, hle⟩
  change MemDiskContBoundaryTwo Φ
  rw [memDiskContBoundaryTwo_iff]
  refine ⟨hℓp, fun w ↦ ?_, fun z ↦ ?_⟩
  · have hm := hΦ.slice_left_mem isUniformlyClosedSubspace_diskAlgebraOneSet w
    rw [mem_diskAlgebraOneSet_iff] at hm
    exact hm
  · have hm := hΦ.slice_right_mem isUniformlyClosedSubspace_diskAlgebraOneSet z
    rw [mem_diskAlgebraOneSet_iff] at hm
    exact hm

private lemma sliceDiskAlg_backward
    {Φ : closedUnitDisk × closedUnitDisk → ℂ}
    (hA : IsAnalyticSchurMultiplierBidisc Φ) (hS : MemBidiscSliceDiskAlgTwo Φ) :
    MemHaagerupTensor diskAlgebraOneSet diskAlgebraOneSet (Function.curry Φ) ∧
      haagerupNorm diskAlgebraOneSet diskAlgebraOneSet (Function.curry Φ) ≤
        discreteSchurNorm (bidiscCircleTrace Φ) := by
  have hdisc := hA.discreteSchur_circle.1
  rw [isAnalyticSchurMultiplierBidisc_def] at hA
  change MemDiskContBoundaryTwo Φ at hS
  rw [memDiskContBoundaryTwo_iff] at hS
  have h_circ_mem : (∀ ξ, (fun ζ ↦ bidiscCircleTrace Φ ζ ξ) ∈ diskAlgebraCircleTraceSet) ∧
      (∀ ζ, (fun ξ ↦ bidiscCircleTrace Φ ζ ξ) ∈ diskAlgebraCircleTraceSet) := by
    refine ⟨fun ξ ↦ ?_, fun ζ ↦ ?_⟩
    · rw [diskAlgebraCircleTraceSet_iff]
      obtain ⟨F, hF⟩ := hS.2.1 (circleToClosedDisk ξ)
      exact ⟨F, fun ζ ↦ hF (circleToClosedDisk ζ)⟩
    · rw [diskAlgebraCircleTraceSet_iff]
      obtain ⟨G, hG⟩ := hS.2.2 (circleToClosedDisk ζ)
      exact ⟨G, fun ξ ↦ hG (circleToClosedDisk ξ)⟩
  have hcont₁ (ξ : Circle) : Continuous fun ζ ↦ bidiscCircleTrace Φ ζ ξ := by
    have hmem := h_circ_mem.1 ξ
    rw [diskAlgebraCircleTraceSet_iff] at hmem
    obtain ⟨F, hF⟩ := hmem
    exact (diskAlgebraToCircle F).continuous.congr fun ζ ↦ by
      rw [coe_diskAlgebraToCircle_apply, hF ζ]
  have hcont₂ (ζ : Circle) : Continuous fun ξ ↦ bidiscCircleTrace Φ ζ ξ := by
    have hmem := h_circ_mem.2 ζ
    rw [diskAlgebraCircleTraceSet_iff] at hmem
    obtain ⟨G, hG⟩ := hmem
    exact (diskAlgebraToCircle G).continuous.congr fun ξ ↦ by
      rw [coe_diskAlgebraToCircle_apply, hG ξ]
  obtain ⟨φ_c, ψ_c, hrep_c, _, _, hprod⟩ :=
    exists_isHaagerupRepresentation_norm_eq_of_separatelyContinuous (Or.inl inferInstance)
      isUniformlyClosedSubspace_diskAlgebraCircleTraceSet
      isUniformlyClosedSubspace_diskAlgebraCircleTraceSet hdisc hcont₁ hcont₂
      h_circ_mem.1 h_circ_mem.2
  have hX_lift : ∀ g ∈ diskAlgebraCircleTraceSet,
      ∃ f : closedUnitDisk → ℂ, f ∈ diskAlgebraOneSet ∧
        ∀ ζ : Circle, f (circleToClosedDisk ζ) = g ζ := fun g hg ↦ by
    rw [diskAlgebraCircleTraceSet_iff] at hg
    obtain ⟨F, hF⟩ := hg
    exact ⟨⇑F.1, (mem_diskAlgebraOneSet_iff).mpr ⟨F, fun _ ↦ rfl⟩, hF⟩
  obtain ⟨φ, ψ, hrep, hle1, hle2⟩ :=
    bidisc_haagerup_lift diskAlgebraOneSet_sub hX_lift hA.1 hrep_c
  refine ⟨(memHaagerupTensor_def _ _ _).mpr ⟨φ, ψ, hrep⟩, hrep.haagerupNorm_le.trans ?_⟩
  calc seqSquareNorm φ * seqSquareNorm ψ
      ≤ seqSquareNorm φ_c * seqSquareNorm ψ_c :=
        mul_le_mul hle1 hle2 (seqSquareNorm_nonneg ψ) (seqSquareNorm_nonneg φ_c)
    _ = discreteSchurNorm (bidiscCircleTrace Φ) := hprod

/-- **Theorem 4.1**:
`\mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2) \cap
\mathrm{C}^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2) =
\mathrm{C}_{\mathrm{A}} \otimes_{\mathrm{h}} \mathrm{C}_{\mathrm{A}}`. -/
theorem analyticSchurBidisc_sliceDiskAlg_iff_haagerup
    (Φ : closedUnitDisk × closedUnitDisk → ℂ) :
    (IsAnalyticSchurMultiplierBidisc Φ ∧ MemBidiscSliceDiskAlgTwo Φ) ↔
      MemHaagerupTensor diskAlgebraOneSet diskAlgebraOneSet (Function.curry Φ) :=
  ⟨fun ⟨hA, hS⟩ ↦ (sliceDiskAlg_backward hA hS).1,
   fun hH ↦ ⟨(sliceDiskAlg_forward hH).1, (sliceDiskAlg_forward hH).2.1⟩⟩

/-- **Theorem 4.1 norm identity**:
`\|\Phi\|_{\mathrm{C}_{\mathrm{A}} \otimes_{\mathrm{h}} \mathrm{C}_{\mathrm{A}}} =
\|\Phi\|_{\mathfrak{M}(\mathbb{T}^2)} = \|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{T}^2)}`. -/
theorem haagerupNorm_bidisc_diskAlg_eq
    {Φ : closedUnitDisk × closedUnitDisk → ℂ}
    (hΦ : MemHaagerupTensor diskAlgebraOneSet diskAlgebraOneSet (Function.curry Φ)) :
    haagerupNorm diskAlgebraOneSet diskAlgebraOneSet (Function.curry Φ) =
        analyticSchurNormBidisc Φ ∧
      haagerupNorm diskAlgebraOneSet diskAlgebraOneSet (Function.curry Φ) =
        discreteSchurNorm (fun ζ ξ : Circle ↦ Φ (circleToClosedDisk ζ, circleToClosedDisk ξ)) := by
  obtain ⟨hA, hS, hbor_le⟩ := sliceDiskAlg_forward hΦ
  have hback := (sliceDiskAlg_backward hA hS).2
  have hdisc_le : discreteSchurNorm (bidiscCircleTrace Φ) ≤ analyticSchurNormBidisc Φ :=
    hA.discreteSchur_circle.2
  have h1 : haagerupNorm diskAlgebraOneSet diskAlgebraOneSet (Function.curry Φ) =
      analyticSchurNormBidisc Φ := le_antisymm (hback.trans hdisc_le) hbor_le
  have h2 : haagerupNorm diskAlgebraOneSet diskAlgebraOneSet (Function.curry Φ) =
      discreteSchurNorm (bidiscCircleTrace Φ) := le_antisymm hback (hdisc_le.trans hbor_le)
  exact ⟨h1, h2⟩

private lemma diskDilateTwo_discreteSchur_le
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : IsAnalyticSchurMultiplierBidisc Φ)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    let hΦ_rad : MemBidiscRadialTwo Φ := (isAnalyticSchurMultiplierBidisc_def Φ).mp hΦ |>.1
    let Φ_alg : DiskRadialTwoAlg := DiskRadialTwoAlg.of hΦ_rad
    let Φ_r : closedUnitDisk × closedUnitDisk → ℂ := ⇑(diskDilateTwo r hr Φ_alg.1)
    IsDiscreteSchurMultiplier (Function.curry Φ_r) ∧
      discreteSchurNorm (Function.curry Φ_r) ≤ discreteSchurNorm (bidiscCircleTrace Φ) := by
  intro hΦ_rad Φ_alg Φ_r
  have hΦ_r_mem : diskDilateTwo r hr Φ_alg.1 ∈ DiskContBoundaryTwoAlg :=
    diskDilateTwo_mem_diskContBoundaryTwoAlg Φ_alg.2 hr
  have hΦ_r_cont : MemBidiscSliceDiskAlgTwo Φ_r := mem_diskContBoundaryTwoAlg_iff.mp hΦ_r_mem
  have hdisc_circ : IsDiscreteSchurMultiplier (bidiscCircleTrace Φ) := hΦ.discreteSchur_circle.1
  rw [isAnalyticSchurMultiplierBidisc_def] at hΦ
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2
  let S : Set (ℝ × ℝ) := Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)
  let μ : Measure (ℝ × ℝ) := volume.restrict S
  let wK : ℝ × ℝ → ℝ := fun p ↦
    ((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.1)) *
      ((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.2))
  let K : ℝ × ℝ → Circle → Circle → ℂ := fun p ζ ξ ↦
    (wK p : ℂ) * bidiscCircleTrace Φ (ζ * Circle.exp p.1) (ξ * Circle.exp p.2)
  have hK_rot (p : ℝ × ℝ) :
      IsDiscreteSchurMultiplier
          (fun ζ ξ : Circle ↦ bidiscCircleTrace Φ (ζ * Circle.exp p.1) (ξ * Circle.exp p.2)) ∧
        discreteSchurNorm
          (fun ζ ξ : Circle ↦ bidiscCircleTrace Φ (ζ * Circle.exp p.1) (ξ * Circle.exp p.2)) =
          discreteSchurNorm (bidiscCircleTrace Φ) := by
    have hm : IsDiscreteSchurMultiplier
        (fun ζ ξ : Circle ↦ bidiscCircleTrace Φ (ζ * Circle.exp p.1) (ξ * Circle.exp p.2)) :=
      isDiscreteSchurMultiplier_comp hdisc_circ (· * Circle.exp p.1) (· * Circle.exp p.2)
    have hle1 : discreteSchurNorm
        (fun ζ ξ : Circle ↦ bidiscCircleTrace Φ (ζ * Circle.exp p.1) (ξ * Circle.exp p.2)) ≤
          discreteSchurNorm (bidiscCircleTrace Φ) :=
      discreteSchurNorm_comp_le hdisc_circ (· * Circle.exp p.1) (· * Circle.exp p.2)
    have hle2 : discreteSchurNorm (bidiscCircleTrace Φ) ≤
        discreteSchurNorm
          (fun ζ ξ : Circle ↦ bidiscCircleTrace Φ (ζ * Circle.exp p.1) (ξ * Circle.exp p.2)) := by
      have hsub := discreteSchurNorm_comp_le hm (· * (Circle.exp p.1)⁻¹) (· * (Circle.exp p.2)⁻¹)
      have heq_f : (fun ζ ξ : Circle ↦
          bidiscCircleTrace Φ ((ζ * (Circle.exp p.1)⁻¹) * Circle.exp p.1)
            ((ξ * (Circle.exp p.2)⁻¹) * Circle.exp p.2)) = bidiscCircleTrace Φ := by
        ext ζ ξ; simp
      simpa only [heq_f] using hsub
    exact ⟨hm, le_antisymm hle1 hle2⟩
  have hK_mult (p : ℝ × ℝ) : IsDiscreteSchurMultiplier (K p) :=
    isDiscreteSchurMultiplier_smul _ (hK_rot p).1
  have hK_norm (p : ℝ × ℝ) :
      discreteSchurNorm (K p) = wK p * discreteSchurNorm (bidiscCircleTrace Φ) := by
    have hc : K p = (wK p : ℂ) • fun ζ ξ : Circle ↦
        bidiscCircleTrace Φ (ζ * Circle.exp p.1) (ξ * Circle.exp p.2) := rfl
    rw [hc, discreteSchurNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (poissonKernelDiskTwo_nonneg hr_ball hr_ball p), (hK_rot p).2]
  have hK_int : Integrable (fun p : ℝ × ℝ ↦ discreteSchurNorm (K p)) μ := by
    simp_rw [hK_norm]
    exact (integrableOn_poissonKernelDiskTwo hr_ball hr_ball).mul_const _
  have hwK_cont : Continuous (fun p : ℝ × ℝ ↦ (wK p : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    have hc_exp : Continuous (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) :=
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).congr
        fun θ ↦ (Circle.coe_exp θ).symm
    have hker : Continuous (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp θ)) :=
      continuous_const.mul ((TauCeti.continuousOn_poissonKernel (c := 0) (w := (r : ℂ))
        (s := Metric.sphere (0 : ℂ) 1) fun h ↦
          (mem_ball_zero_iff.mp hr_ball).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous hc_exp
        fun θ ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe (Circle.exp θ)))
    exact (hker.comp continuous_fst).mul (hker.comp continuous_snd)
  have hK_meas (ζ ξ : Circle) : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p ζ ξ) μ := by
    have hΦ_meas : Measurable (fun p : ℝ × ℝ ↦
        bidiscCircleTrace Φ (ζ * Circle.exp p.1) (ξ * Circle.exp p.2)) :=
      (measurable_restrict_of_memDiskRadialTwo hΦ.1).comp
        (((continuous_const.mul (Circle.exp.continuous.comp continuous_fst)).prodMk
          (continuous_const.mul (Circle.exp.continuous.comp continuous_snd))).measurable)
    exact hwK_cont.aestronglyMeasurable.mul hΦ_meas.aestronglyMeasurable
  have hint_eq : (fun ζ ξ : Circle ↦ ∫ p : ℝ × ℝ, K p ζ ξ ∂μ) = bidiscCircleTrace Φ_r := by
    ext ζ ξ
    have hconv := (diskDilateTwo_circle_eq_poissonConv Φ_alg.2 hr ζ ξ).symm
    dsimp only [Φ_alg] at hconv
    simp_rw [DiskRadialTwoAlg.of_apply] at hconv
    simpa only [K, wK, bidiscCircleTrace, Φ_r, μ, S, Complex.ofReal_mul] using hconv
  have hcirc_r_mult : IsDiscreteSchurMultiplier (bidiscCircleTrace Φ_r) :=
    hint_eq ▸ isDiscreteSchurMultiplier_integral_of_integrable K hK_meas hK_mult hK_int
  have hcirc_r_norm :
      discreteSchurNorm (bidiscCircleTrace Φ_r) ≤ discreteSchurNorm (bidiscCircleTrace Φ) := by
    rw [← hint_eq]
    refine (discreteSchurNorm_integral_le_of_integrable K hK_meas hK_mult hK_int).trans_eq ?_
    simp_rw [hK_norm]
    rw [integral_mul_const]
    exact (congrArg (· * discreteSchurNorm (bidiscCircleTrace Φ))
      (setIntegral_poissonKernelDiskTwo hr_ball hr_ball)).trans (one_mul _)
  change MemDiskContBoundaryTwo Φ_r at hΦ_r_cont
  rw [memDiskContBoundaryTwo_iff] at hΦ_r_cont
  have h_circ_mem : (∀ ξ, (fun ζ ↦ bidiscCircleTrace Φ_r ζ ξ) ∈ diskAlgebraCircleTraceSet) ∧
      (∀ ζ, (fun ξ ↦ bidiscCircleTrace Φ_r ζ ξ) ∈ diskAlgebraCircleTraceSet) := by
    refine ⟨fun ξ ↦ ?_, fun ζ ↦ ?_⟩
    · rw [diskAlgebraCircleTraceSet_iff]
      obtain ⟨F, hF⟩ := hΦ_r_cont.2.1 (circleToClosedDisk ξ)
      exact ⟨F, fun ζ ↦ hF (circleToClosedDisk ζ)⟩
    · rw [diskAlgebraCircleTraceSet_iff]
      obtain ⟨G, hG⟩ := hΦ_r_cont.2.2 (circleToClosedDisk ζ)
      exact ⟨G, fun ξ ↦ hG (circleToClosedDisk ξ)⟩
  have hcont₁ (ξ : Circle) : Continuous fun ζ ↦ bidiscCircleTrace Φ_r ζ ξ := by
    have hmem := h_circ_mem.1 ξ
    rw [diskAlgebraCircleTraceSet_iff] at hmem
    obtain ⟨F, hF⟩ := hmem
    exact (diskAlgebraToCircle F).continuous.congr fun ζ ↦ by
      rw [coe_diskAlgebraToCircle_apply, hF ζ]
  have hcont₂ (ζ : Circle) : Continuous fun ξ ↦ bidiscCircleTrace Φ_r ζ ξ := by
    have hmem := h_circ_mem.2 ζ
    rw [diskAlgebraCircleTraceSet_iff] at hmem
    obtain ⟨G, hG⟩ := hmem
    exact (diskAlgebraToCircle G).continuous.congr fun ξ ↦ by
      rw [coe_diskAlgebraToCircle_apply, hG ξ]
  obtain ⟨φ_c, ψ_c, hrep_c, _, _, hprod⟩ :=
    exists_isHaagerupRepresentation_norm_eq_of_separatelyContinuous (Or.inl inferInstance)
      isUniformlyClosedSubspace_diskAlgebraCircleTraceSet
      isUniformlyClosedSubspace_diskAlgebraCircleTraceSet hcirc_r_mult hcont₁ hcont₂
      h_circ_mem.1 h_circ_mem.2
  have hX_lift : ∀ g ∈ diskAlgebraCircleTraceSet,
      ∃ f : closedUnitDisk → ℂ, f ∈ diskAlgebraOneSet ∧
        ∀ ζ : Circle, f (circleToClosedDisk ζ) = g ζ := fun g hg ↦ by
    rw [diskAlgebraCircleTraceSet_iff] at hg; obtain ⟨F, hF⟩ := hg
    exact ⟨⇑F.1, (mem_diskAlgebraOneSet_iff).mpr ⟨F, fun _ ↦ rfl⟩, hF⟩
  have hΦ_r_rad : MemBidiscRadialTwo Φ_r :=
    (mem_diskContBoundaryTwoAlg_iff.mp hΦ_r_mem).memDiskRadialTwo
  obtain ⟨φ, ψ, hrep, hle1, hle2⟩ :=
    bidisc_haagerup_lift diskAlgebraOneSet_sub hX_lift hΦ_r_rad hrep_c
  have hm_r : MemHaagerupTensor diskAlgebraOneSet diskAlgebraOneSet (Function.curry Φ_r) :=
    (memHaagerupTensor_def _ _ _).mpr ⟨φ, ψ, hrep⟩
  refine ⟨isDiscreteSchurMultiplier_of_memHaagerupTensor hm_r, ?_⟩
  refine (discreteSchurNorm_le_haagerupNorm hm_r).trans (hrep.haagerupNorm_le.trans ?_)
  calc seqSquareNorm φ * seqSquareNorm ψ
      ≤ seqSquareNorm φ_c * seqSquareNorm ψ_c :=
        mul_le_mul hle1 hle2 (seqSquareNorm_nonneg ψ) (seqSquareNorm_nonneg φ_c)
    _ = discreteSchurNorm (bidiscCircleTrace Φ_r) := hprod
    _ ≤ discreteSchurNorm (bidiscCircleTrace Φ) := hcirc_r_norm

/-- **Lemma 4.2**: Every analytic Schur multiplier
`\Phi \in \mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2)` restricts on the open bidisc
`\mathbb{D}^2` to a discrete Schur multiplier `\mathfrak{M}_{\mathrm{d}}(\mathbb{D}^2)`
with `\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{D}^2)} \le
\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{T}^2)}`. -/
theorem isDiscreteSchurMultiplier_and_norm_le_openBidisc_of_analyticSchur
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : IsAnalyticSchurMultiplierBidisc Φ) :
    IsDiscreteSchurMultiplier (fun z w : Metric.ball (0 : ℂ) 1 ↦
        Φ (ofOpenDiskClosed z, ofOpenDiskClosed w)) ∧
      discreteSchurNorm (fun z w : Metric.ball (0 : ℂ) 1 ↦
        Φ (ofOpenDiskClosed z, ofOpenDiskClosed w)) ≤
          discreteSchurNorm (fun ζ ξ : Circle ↦
            Φ (circleToClosedDisk ζ, circleToClosedDisk ξ)) := by
  have hΦ_rad : MemBidiscRadialTwo Φ := by
    rw [isAnalyticSchurMultiplierBidisc_def] at hΦ; exact hΦ.1
  let Φ_alg : DiskRadialTwoAlg := DiskRadialTwoAlg.of hΦ_rad
  let l : Filter ℝ := 𝓝[<] (1 : ℝ)
  let K : ℝ → Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1 → ℂ := fun r z w ↦
    if hr : r ∈ Set.Ico (0 : ℝ) 1 then
      diskDilateTwo r hr Φ_alg.1 (ofOpenDiskClosed z, ofOpenDiskClosed w) else 0
  have hK_mult : ∀ᶠ r in l, IsDiscreteSchurMultiplier (K r) := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hshift := (diskDilateTwo_discreteSchur_le hΦ hr).1
    have hcomp := isDiscreteSchurMultiplier_comp hshift ofOpenDiskClosed ofOpenDiskClosed
    have heq : (fun z w ↦ Function.curry (⇑(diskDilateTwo r hr Φ_alg.1))
        (ofOpenDiskClosed z) (ofOpenDiskClosed w)) = K r := by
      ext z w; dsimp only [Function.curry, K]; rw [dite_eq_left hr]
    exact heq ▸ hcomp
  have hK_le : ∀ᶠ r in l, discreteSchurNorm (K r) ≤ discreteSchurNorm (bidiscCircleTrace Φ) := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have ⟨hshift, hle⟩ := diskDilateTwo_discreteSchur_le hΦ hr
    have hcomp := discreteSchurNorm_comp_le hshift ofOpenDiskClosed ofOpenDiskClosed
    have heq : K r = fun z w ↦
        (diskDilateTwo r hr Φ_alg.1) (ofOpenDiskClosed z, ofOpenDiskClosed w) := by
      ext z w; exact dite_eq_left hr
    exact heq ▸ hcomp.trans hle
  have h_tend (z w : Metric.ball (0 : ℂ) 1) :
      Tendsto (fun r ↦ K r z w) l (𝓝 (Φ (ofOpenDiskClosed z, ofOpenDiskClosed w))) := by
    have hmem : ((ofOpenDiskClosed z).1, (ofOpenDiskClosed w).1) ∈ openUnitDiskSq := by
      rw [mem_openUnitDiskSq_iff, coe_ofOpenDiskClosed, coe_ofOpenDiskClosed]
      exact ⟨z.2, w.2⟩
    have hlim := tendsto_diskDilateTwo_of_mem_openUnitDiskSq Φ_alg.2 hmem
    dsimp only [Φ_alg] at hlim
    rw [DiskRadialTwoAlg.of_apply] at hlim
    exact hlim.congr' (by
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      change (if hr' : r ∈ Set.Ico (0 : ℝ) 1 then
          diskDilateTwo r hr' (DiskRadialTwoAlg.of hΦ_rad).1
            (ofOpenDiskClosed z, ofOpenDiskClosed w) else 0) =
          if hr' : r ∈ Set.Ico (0 : ℝ) 1 then
          diskDilateTwo r hr' Φ_alg.1 (ofOpenDiskClosed z, ofOpenDiskClosed w) else 0
      rw [dite_eq_left hr])
  exact ⟨isDiscreteSchurMultiplier_of_tendsto hK_mult hK_le h_tend,
    discreteSchurNorm_le_of_tendsto hK_mult hK_le h_tend⟩

/-- Projection form of Lemma 4.2: membership in
`\mathfrak{M}_{\mathrm{d}}(\mathbb{D}^2)`. -/
theorem isDiscreteSchurMultiplier_openBidisc_of_analyticSchur
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : IsAnalyticSchurMultiplierBidisc Φ) :
    IsDiscreteSchurMultiplier (fun z w : Metric.ball (0 : ℂ) 1 ↦
      Φ (ofOpenDiskClosed z, ofOpenDiskClosed w)) :=
  (isDiscreteSchurMultiplier_and_norm_le_openBidisc_of_analyticSchur hΦ).1

/-- Projection norm inequality of Lemma 4.2:
`\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{D}^2)} \le
\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{T}^2)}`. -/
theorem discreteSchurNorm_openBidisc_le_circle
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : IsAnalyticSchurMultiplierBidisc Φ) :
    discreteSchurNorm (fun z w : Metric.ball (0 : ℂ) 1 ↦
        Φ (ofOpenDiskClosed z, ofOpenDiskClosed w)) ≤
      discreteSchurNorm (fun ζ ξ : Circle ↦ Φ (circleToClosedDisk ζ, circleToClosedDisk ξ)) :=
  (isDiscreteSchurMultiplier_and_norm_le_openBidisc_of_analyticSchur hΦ).2

private lemma bidisc_weakLimit_extend_closed
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : MemBidiscRadialTwo Φ) :
    let Φ_open : Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1 → ℂ :=
      fun z w ↦ Φ (ofOpenDiskClosed z, ofOpenDiskClosed w)
    have hΦ_cont₁ : ∀ w, Continuous fun z ↦ Φ_open z w := fun w ↦ by
      have hc1 : Continuous (fun z : Metric.ball (0 : ℂ) 1 ↦ (ofOpenDiskClosed z : ℂ)) :=
        continuous_subtype_val.congr fun z ↦ (coe_ofOpenDiskClosed z).symm
      have hc : Continuous (fun z : Metric.ball (0 : ℂ) 1 ↦
          ((ofOpenDiskClosed z).1, (ofOpenDiskClosed w).1)) :=
        hc1.prodMk continuous_const
      refine (hΦ.differentiableOn.continuousOn.comp_continuous hc fun z ↦ ?_).congr fun z ↦
        closedDiskTwoZeroExtend_coe Φ (ofOpenDiskClosed z) (ofOpenDiskClosed w)
      rw [mem_openUnitDiskSq_iff, coe_ofOpenDiskClosed, coe_ofOpenDiskClosed]
      exact ⟨z.2, w.2⟩
    have hΦ_cont₂ : ∀ z, Continuous fun w ↦ Φ_open z w := fun z ↦ by
      have hc2 : Continuous (fun w : Metric.ball (0 : ℂ) 1 ↦ (ofOpenDiskClosed w : ℂ)) :=
        continuous_subtype_val.congr fun w ↦ (coe_ofOpenDiskClosed w).symm
      have hc : Continuous (fun w : Metric.ball (0 : ℂ) 1 ↦
          ((ofOpenDiskClosed z).1, (ofOpenDiskClosed w).1)) :=
        continuous_const.prodMk hc2
      refine (hΦ.differentiableOn.continuousOn.comp_continuous hc fun w ↦ ?_).congr fun w ↦
        closedDiskTwoZeroExtend_coe Φ (ofOpenDiskClosed z) (ofOpenDiskClosed w)
      rw [mem_openUnitDiskSq_iff, coe_ofOpenDiskClosed, coe_ofOpenDiskClosed]
      exact ⟨z.2, w.2⟩
    IsDiscreteSchurMultiplier Φ_open →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H)
      (u v : closedUnitDisk → H),
      (∀ z w, Φ (z, w) = ⟪u z, v w⟫_ℂ) ∧
      (∀ z, ‖u z‖ ^ 2 ≤ discreteSchurNorm Φ_open) ∧
      (∀ w, ‖v w‖ ^ 2 ≤ discreteSchurNorm Φ_open) ∧
      Dense (Submodule.span ℂ (Set.range u) : Set H) ∧
      Dense (Submodule.span ℂ (Set.range v) : Set H) := by
  intro Φ_open hΦ_cont₁ hΦ_cont₂ hmult
  obtain ⟨H₀, _, _, _, u₀, v₀, h_eq₀, hu₀, hv₀⟩ := exists_hilbert_inner_eq hmult
  obtain ⟨H', u', v', hH'_closed, h_eq', hu', hv', hu'_wc, hv'_wc, hu'_dense, hv'_dense, hs, _⟩ :=
    exists_weaklyContinuous_dense_inner_eq hΦ_cont₁ hΦ_cont₂ h_eq₀ hu₀ hv₀
  let H : Type := H'
  have hcompH : CompleteSpace H := hH'_closed.completeSpace_coe
  have hsepH : TopologicalSpace.SeparableSpace H := hs inferInstance
  let M : ℝ := √(discreteSchurNorm Φ_open)
  have hM_sq : M ^ 2 = discreteSchurNorm Φ_open :=
    Real.sq_sqrt (discreteSchurNorm_nonneg Φ_open)
  have hu'_norm (z : Metric.ball (0 : ℂ) 1) : ‖u' z‖ ≤ M := Real.le_sqrt_of_sq_le (hu' z)
  have hv'_norm (w : Metric.ball (0 : ℂ) 1) : ‖v' w‖ ≤ M := Real.le_sqrt_of_sq_le (hv' w)
  let scaleBall (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) (z : closedUnitDisk) :
      Metric.ball (0 : ℂ) 1 :=
    ⟨(radialScaleClosedDisk r z : ℂ), coe_radialScaleClosedDisk_mem_ball hr z⟩
  have hscaleBall (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) (z : closedUnitDisk) :
      ofOpenDiskClosed (scaleBall r hr z) = radialScaleClosedDisk r z := by
    apply Subtype.ext; simp [coe_ofOpenDiskClosed, scaleBall]
  have hu_ext (z : closedUnitDisk) : ∃ u_z : H, ‖u_z‖ ≤ M ∧
      ∀ h : H, Tendsto (fun r : ℝ ↦
        if hr : r ∈ Set.Ico (0 : ℝ) 1 then ⟪u' (scaleBall r hr z), h⟫_ℂ else 0)
        (𝓝[<] (1 : ℝ)) (𝓝 ⟪u_z, h⟫_ℂ) := by
    let u_path : ℝ → H := fun r ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then u' (scaleBall r hr z) else 0
    have hu_path : ∃ u₀ : H, ‖u₀‖ ≤ M ∧
        ∀ h : H, Tendsto (fun r : ℝ ↦ ⟪u_path r, h⟫_ℂ) (𝓝[<] (1 : ℝ)) (𝓝 ⟪u₀, h⟫_ℂ) := by
      refine exists_weakLimit_left (l := 𝓝[<] (1 : ℝ)) ?_ hv'_dense ?_
      · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        simp only [u_path, hr, ↓reduceDIte]; exact hu'_norm _
      · rintro _ ⟨w, rfl⟩
        refine ⟨Φ (z, ofOpenDiskClosed w), ?_⟩
        refine (hΦ.tendsto_radial_left z (ofOpenDiskClosed w)).congr' ?_
        filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        simp only [u_path, hr, ↓reduceDIte]
        rw [← hscaleBall r hr z]
        exact h_eq' (scaleBall r hr z) w
    obtain ⟨u_z, hu_z, hlim⟩ := hu_path
    refine ⟨u_z, hu_z, fun h ↦ (hlim h).congr fun r ↦ ?_⟩
    by_cases hr : r ∈ Set.Ico (0 : ℝ) 1
    · simp only [u_path, hr, ↓reduceDIte]
    · simp only [u_path, hr, ↓reduceDIte, inner_zero_left]
  choose u hu_norm hu_lim using hu_ext
  have hv_ext (w : closedUnitDisk) : ∃ v_w : H, ‖v_w‖ ≤ M ∧
      ∀ h : H, Tendsto (fun r : ℝ ↦
        if hr : r ∈ Set.Ico (0 : ℝ) 1 then ⟪h, v' (scaleBall r hr w)⟫_ℂ else 0)
        (𝓝[<] (1 : ℝ)) (𝓝 ⟪h, v_w⟫_ℂ) := by
    let v_path : ℝ → H := fun r ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then v' (scaleBall r hr w) else 0
    have hv_path : ∃ v₀ : H, ‖v₀‖ ≤ M ∧
        ∀ h : H, Tendsto (fun r : ℝ ↦ ⟪h, v_path r⟫_ℂ) (𝓝[<] (1 : ℝ)) (𝓝 ⟪h, v₀⟫_ℂ) := by
      refine exists_weakLimit_right (l := 𝓝[<] (1 : ℝ)) ?_ hu'_dense ?_
      · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        simp only [v_path, hr, ↓reduceDIte]; exact hv'_norm _
      · rintro _ ⟨z, rfl⟩
        refine ⟨Φ (ofOpenDiskClosed z, w), ?_⟩
        refine (hΦ.tendsto_radial_right (ofOpenDiskClosed z) w).congr' ?_
        filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        simp only [v_path, hr, ↓reduceDIte]
        rw [← hscaleBall r hr w]
        exact h_eq' z (scaleBall r hr w)
    obtain ⟨v_w, hv_w, hlim⟩ := hv_path
    refine ⟨v_w, hv_w, fun h ↦ (hlim h).congr fun r ↦ ?_⟩
    by_cases hr : r ∈ Set.Ico (0 : ℝ) 1
    · simp only [v_path, hr, ↓reduceDIte]
    · simp only [v_path, hr, ↓reduceDIte, inner_zero_right]
  choose v hv_norm hv_lim using hv_ext
  have h_open_right (z : Metric.ball (0 : ℂ) 1) (w : closedUnitDisk) :
      Φ (ofOpenDiskClosed z, w) = ⟪u' z, v w⟫_ℂ := by
    refine tendsto_nhds_unique (hΦ.tendsto_radial_right (ofOpenDiskClosed z) w) ?_
    refine (hv_lim w (u' z)).congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    simp only [hr, ↓reduceDIte]
    rw [← hscaleBall r hr w]
    exact (h_eq' z (scaleBall r hr w)).symm
  have h_all (z w : closedUnitDisk) : Φ (z, w) = ⟪u z, v w⟫_ℂ := by
    refine tendsto_nhds_unique (hΦ.tendsto_radial_left z w) ?_
    refine (hu_lim z (v w)).congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    simp only [hr, ↓reduceDIte]
    rw [← hscaleBall r hr z, h_open_right]
  have hpath_open (z : Metric.ball (0 : ℂ) 1) :
      Tendsto (fun r : ℝ ↦
        if hr : r ∈ Set.Ico (0 : ℝ) 1 then scaleBall r hr (ofOpenDiskClosed z) else z)
        (𝓝[<] (1 : ℝ)) (𝓝 z) := by
    rw [tendsto_subtype_rng]
    have ht : Tendsto (fun r : ℝ ↦ (radialScaleClosedDisk r (ofOpenDiskClosed z) : ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 z.1) := by
      have ht0 := (continuous_subtype_val.tendsto (ofOpenDiskClosed z)).comp
        (tendsto_radialScaleClosedDisk_nhdsLT (ofOpenDiskClosed z))
      rwa [coe_ofOpenDiskClosed] at ht0
    refine ht.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    simp only [hr, ↓reduceDIte, scaleBall]
  have hu'_range_eq (z : Metric.ball (0 : ℂ) 1) : u (ofOpenDiskClosed z) = u' z := by
    refine ext_inner_right ℂ fun h ↦ ?_
    have hcont : ContinuousAt (fun ζ : Metric.ball (0 : ℂ) 1 ↦ ⟪u' ζ, h⟫_ℂ) z :=
      (continuous_toWeakSpace_iff_forall_inner_left.mp hu'_wc h).continuousAt
    have htend1 : Tendsto (fun r : ℝ ↦
        if hr : r ∈ Set.Ico (0 : ℝ) 1 then ⟪u' (scaleBall r hr (ofOpenDiskClosed z)), h⟫_ℂ else 0)
        (𝓝[<] (1 : ℝ)) (𝓝 ⟪u' z, h⟫_ℂ) := by
      refine (hcont.tendsto.comp (hpath_open z)).congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      simp only [Function.comp_apply, hr, ↓reduceDIte]
    exact tendsto_nhds_unique (hu_lim (ofOpenDiskClosed z) h) htend1
  have hv'_range_eq (w : Metric.ball (0 : ℂ) 1) : v (ofOpenDiskClosed w) = v' w := by
    refine ext_inner_left ℂ fun h ↦ ?_
    have hcont : ContinuousAt (fun ζ : Metric.ball (0 : ℂ) 1 ↦ ⟪h, v' ζ⟫_ℂ) w :=
      (continuous_toWeakSpace_iff_forall_inner_right.mp hv'_wc h).continuousAt
    have htend1 : Tendsto (fun r : ℝ ↦
        if hr : r ∈ Set.Ico (0 : ℝ) 1 then ⟪h, v' (scaleBall r hr (ofOpenDiskClosed w))⟫_ℂ else 0)
        (𝓝[<] (1 : ℝ)) (𝓝 ⟪h, v' w⟫_ℂ) := by
      refine (hcont.tendsto.comp (hpath_open w)).congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      simp only [Function.comp_apply, hr, ↓reduceDIte]
    exact tendsto_nhds_unique (hv_lim (ofOpenDiskClosed w) h) htend1
  have hu_dense : Dense (Submodule.span ℂ (Set.range u) : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    rw [Submodule.dense_iff_topologicalClosure_eq_top] at hu'_dense
    refine hu'_dense.symm.le.trans (Submodule.topologicalClosure_mono (Submodule.span_mono ?_))
    rintro _ ⟨z, rfl⟩
    exact ⟨ofOpenDiskClosed z, hu'_range_eq z⟩
  have hv_dense : Dense (Submodule.span ℂ (Set.range v) : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    rw [Submodule.dense_iff_topologicalClosure_eq_top] at hv'_dense
    refine hv'_dense.symm.le.trans (Submodule.topologicalClosure_mono (Submodule.span_mono ?_))
    rintro _ ⟨w, rfl⟩
    exact ⟨ofOpenDiskClosed w, hv'_range_eq w⟩
  exact ⟨H, inferInstance, inferInstance, hcompH, hsepH, u, v, h_all,
    fun z ↦ (pow_le_pow_left₀ (norm_nonneg _) (hu_norm z) 2).trans_eq hM_sq,
    fun w ↦ (pow_le_pow_left₀ (norm_nonneg _) (hv_norm w) 2).trans_eq hM_sq,
    hu_dense, hv_dense⟩

private lemma bidiscRadial_backward
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : IsAnalyticSchurMultiplierBidisc Φ) :
    MemHaagerupTensor diskRadialOneSet diskRadialOneSet (Function.curry Φ) ∧
      haagerupNorm diskRadialOneSet diskRadialOneSet (Function.curry Φ) ≤
        discreteSchurNorm (bidiscCircleTrace Φ) := by
  let Φ_open : Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1 → ℂ :=
    fun z w ↦ Φ (ofOpenDiskClosed z, ofOpenDiskClosed w)
  have ⟨hopen_mult, hopen_le⟩ :=
    isDiscreteSchurMultiplier_and_norm_le_openBidisc_of_analyticSchur hΦ
  rw [isAnalyticSchurMultiplierBidisc_def] at hΦ
  obtain ⟨H, _, _, _, _, u, v, h_eq, hu_sq, hv_sq, hu_dense, hv_dense⟩ :=
    bidisc_weakLimit_extend_closed hΦ.1 hopen_mult
  have hD_sub := isUniformlyClosedSubspace_def diskRadialOneSet |>.mp
    isUniformlyClosedSubspace_diskRadialOneSet
  obtain ⟨φ, ψ, hmem, hsum, hφ_sq, hψ_sq⟩ := exists_nat_series_mem_of_hilbert_inner_eq
    (fun z ↦ Real.le_sqrt_of_sq_le (hu_sq z)) (fun w ↦ Real.le_sqrt_of_sq_le (hv_sq w))
    hu_dense hv_dense hD_sub.1 hD_sub.2.1 hD_sub.2.2.1 hD_sub.2.2.2
    hD_sub.1 hD_sub.2.1 hD_sub.2.2.1 hD_sub.2.2.2
    (fun w ↦ (mem_diskRadialOneSet_iff).mpr
      ((funext fun z ↦ (h_eq z w).symm) ▸ hΦ.1.memDiskRadial_left w))
    (fun z ↦ (mem_diskRadialOneSet_iff).mpr
      ((funext fun w ↦ (h_eq z w).symm) ▸ hΦ.1.memDiskRadial_right z))
  have ⟨hrep, hnorm_le⟩ := isHaagerupRepresentation_and_haagerupNorm_le_of_hasSum_sq_le
    (discreteSchurNorm_nonneg Φ_open)
    (fun n ↦ (hmem n).1) (fun n ↦ (hmem n).2)
    (fun z w ↦ (h_eq z w).symm ▸ hsum z w)
    (fun z ↦ ⟨‖u z‖ ^ 2, hu_sq z, hφ_sq z⟩)
    (fun w ↦ ⟨‖v w‖ ^ 2, hv_sq w, hψ_sq w⟩)
  refine ⟨?_, hnorm_le.trans hopen_le⟩
  rw [memHaagerupTensor_def]
  exact ⟨φ, ψ, hrep⟩

/-- **Theorem 4.3**:
`\mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2) =
H^\infty_{\mathrm{r}}(\mathbb{D}) \otimes_{\mathrm{h}} H^\infty_{\mathrm{r}}(\mathbb{D})`. -/
theorem isAnalyticSchurMultiplierBidisc_iff_haagerup
    (Φ : closedUnitDisk × closedUnitDisk → ℂ) :
    IsAnalyticSchurMultiplierBidisc Φ ↔
      MemHaagerupTensor diskRadialOneSet diskRadialOneSet (Function.curry Φ) :=
  ⟨fun hΦ ↦ (bidiscRadial_backward hΦ).1,
   fun hΦ ↦ (memBidiscRadialTwo_and_norm_le_of_memHaagerupTensor Subset.rfl hΦ).1⟩

/-- **Theorem 4.3 norm identity**:
`\|\Phi\|_{H^\infty_{\mathrm{r}}(\mathbb{D}) \otimes_{\mathrm{h}}
H^\infty_{\mathrm{r}}(\mathbb{D})} = \|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{T}^2)} =
\|\Phi\|_{\mathfrak{M}(\mathbb{T}^2)}` for all
`\Phi \in \mathfrak{M}_{\mathrm{A}}(\mathbb{D}^2)`. -/
theorem haagerupNorm_diskRadial_eq
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : IsAnalyticSchurMultiplierBidisc Φ) :
    haagerupNorm diskRadialOneSet diskRadialOneSet (Function.curry Φ) =
        discreteSchurNorm (fun ζ ξ : Circle ↦ Φ (circleToClosedDisk ζ, circleToClosedDisk ξ)) ∧
      haagerupNorm diskRadialOneSet diskRadialOneSet (Function.curry Φ) =
        analyticSchurNormBidisc Φ := by
  have hmem : MemHaagerupTensor diskRadialOneSet diskRadialOneSet (Function.curry Φ) :=
    (isAnalyticSchurMultiplierBidisc_iff_haagerup Φ).mp hΦ
  have hback := (bidiscRadial_backward hΦ).2
  have hdisc_le : discreteSchurNorm (bidiscCircleTrace Φ) ≤ analyticSchurNormBidisc Φ :=
    hΦ.discreteSchur_circle.2
  have hbor_le :
      analyticSchurNormBidisc Φ ≤
        haagerupNorm diskRadialOneSet diskRadialOneSet (Function.curry Φ) :=
    (memBidiscRadialTwo_and_norm_le_of_memHaagerupTensor Subset.rfl hmem).2
  exact ⟨le_antisymm hback (hdisc_le.trans hbor_le),
    le_antisymm (hback.trans hdisc_le) hbor_le⟩

end BidiscSchur

end Papers.arxiv_2506_15173
