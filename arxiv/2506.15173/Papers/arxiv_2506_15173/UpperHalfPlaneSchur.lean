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

public import Papers.arxiv_2506_15173.UpperHalfPlaneSpaces

/-!
# Sections 2 and 3: Haagerup Tensor Product Characterizations on the Upper Half-Plane

Formalizes Sections 2 and 3 of A. B. Aleksandrov and
V. V. Peller, *"Analytic Schur multipliers"* (`arXiv:2506.15173`):

* **Theorem 1**: `\mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2) \cap
  \mathrm{C}^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2) =
  \mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+) \otimes_{\mathrm{h}}
  \mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)` isometrically.
* **Theorem 2**: `\mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2) \cap
  \mathrm{C}^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2) =
  \mathrm{C}_{\mathrm{A}}(\mathbb{C}_+) \otimes_{\mathrm{h}}
  \mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)` isometrically.
* **Lemma 1**: Every `\Phi \in \mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2)` belongs
  to `\mathfrak{M}_{\mathrm{d}}(\mathbb{C}_+^2)` with
  `\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{C}_+^2)} \le
  \|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{R}^2)}`, proved via 2D Poisson translation averaging
  and Theorem 1.
* **Theorem 3**: `\mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2) =
  H^\infty_{\mathrm{r}}(\mathbb{C}_+) \otimes_{\mathrm{h}}
  H^\infty_{\mathrm{r}}(\mathbb{C}_+)` isometrically, proved via Lemma 1, Pisier's
  factorization on `\mathbb{C}_+^2`, weak-continuous separable reduction, weak-limit boundary
  extension to `\mathbb{R}`, and closed-subspace lifting.

## Main declarations

* `Papers.arxiv_2506_15173.analyticSchur_sliceContBoundary_iff_haagerup`,
  `Papers.arxiv_2506_15173.haagerupNorm_uhpContBoundary_eq`: Theorem 1.
* `Papers.arxiv_2506_15173.analyticSchur_sliceVanishing_iff_haagerup`,
  `Papers.arxiv_2506_15173.haagerupNorm_uhpVanishing_eq`: Theorem 2.
* `Papers.arxiv_2506_15173.isDiscreteSchurMultiplier_openUHP_of_analyticSchur`,
  `Papers.arxiv_2506_15173.discreteSchurNorm_openUHP_le_real`: Lemma 1.
* `Papers.arxiv_2506_15173.isAnalyticSchurMultiplierUHP_iff_haagerup`,
  `Papers.arxiv_2506_15173.haagerupNorm_uhpRadial_eq`: Theorem 3.

## Source correspondence

* `AnalMult.tex`: Section 2 (lines 288--451) and Section 3
  (lines 456--560).
-/

public section

noncomputable section

open BoundedContinuousFunction Complex DoubleOperatorIntegral Filter HaagerupTensor
  InnerProductSpace MeasureTheory Metric SchurMultiplier Set Topology
open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2506_15173

private def uhpRealTrace (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) : ℝ → ℝ → ℂ :=
  fun x y ↦ Φ (ofRealClosedUHP x, ofRealClosedUHP y)

private lemma memUHPRadialTwo_and_norm_le_of_memHaagerupTensor {X : Set (closedUpperHalfPlane → ℂ)}
    (hX_sub : X ⊆ uhpRadialOneSet) {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : MemHaagerupTensor X X (Function.curry Φ)) :
    IsAnalyticSchurMultiplierUHP Φ ∧
      analyticSchurNormUHP Φ ≤ haagerupNorm X X (Function.curry Φ) := by
  have hΦ_rad : MemHaagerupTensor uhpRadialOneSet uhpRadialOneSet (Function.curry Φ) :=
    hΦ.mono hX_sub hX_sub
  have hℓp : Memℓp Φ ∞ := memℓp_infty ⟨haagerupNorm X X (Function.curry Φ), by
    rintro _ ⟨⟨z, w⟩, rfl⟩; exact norm_apply_le_haagerupNorm hΦ z w⟩
  have hrad2 : MemUHPRadialTwo Φ := (memHalfPlaneRadialTwo_iff_separately Φ).mpr ⟨hℓp,
    fun w ↦ mem_uhpRadialOneSet_iff.mp
      (hΦ_rad.slice_left_mem isUniformlyClosedSubspace_uhpRadialOneSet w),
    fun z ↦ mem_uhpRadialOneSet_iff.mp
      (hΦ_rad.slice_right_mem isUniformlyClosedSubspace_uhpRadialOneSet z)⟩
  have hbor_rep {φ ψ : ℕ → closedUpperHalfPlane → ℂ}
      (hrep : IsHaagerupRepresentation X X (Function.curry Φ) φ ψ) :
      IsBorelSchurMultiplierReal (uhpRealTrace Φ) ∧
        borelSchurNormReal (uhpRealTrace Φ) ≤ seqSquareNorm φ * seqSquareNorm ψ := by
    rw [isHaagerupRepresentation_def] at hrep
    refine borelSchur_of_hasSum_mul (seqSquareNorm_nonneg φ) (seqSquareNorm_nonneg ψ)
      (fun n ↦ measurable_restrict_of_memHalfPlaneRadial
        (mem_uhpRadialOneSet_iff.mp (hX_sub (hrep.1 n))))
      (fun n ↦ measurable_restrict_of_memHalfPlaneRadial
        (mem_uhpRadialOneSet_iff.mp (hX_sub (hrep.2.1 n))))
      (fun x ↦ ((isSquareBoundedSeq_def φ).mp hrep.2.2.1).1 (ofRealClosedUHP x))
      (fun y ↦ ((isSquareBoundedSeq_def ψ).mp hrep.2.2.2.1).1 (ofRealClosedUHP y))
      (fun x ↦ hrep.2.2.1.tsum_norm_sq_le_seqSquareNorm_sq (ofRealClosedUHP x))
      (fun y ↦ hrep.2.2.2.1.tsum_norm_sq_le_seqSquareNorm_sq (ofRealClosedUHP y))
      (fun x y ↦ hrep.2.2.2.2 (ofRealClosedUHP x) (ofRealClosedUHP y))
  obtain ⟨φ₀, ψ₀, hrep₀⟩ := (memHaagerupTensor_def _ _ _).mp hΦ
  have hbor0 : IsBorelSchurMultiplierReal (uhpRealTrace Φ) := (hbor_rep hrep₀).1
  have hnorm_le : analyticSchurNormUHP Φ ≤ haagerupNorm X X (Function.curry Φ) := by
    rw [haagerupNorm_def, analyticSchurNormUHP_def]
    exact le_csInf ⟨_, φ₀, ψ₀, hrep₀, rfl⟩ fun _ ⟨φ, ψ, hrep, hr⟩ ↦ hr ▸ (hbor_rep hrep).2
  exact ⟨(isAnalyticSchurMultiplierUHP_def Φ).mpr ⟨hrad2, hbor0⟩, hnorm_le⟩

private lemma uhp_haagerup_lift {X : Set (closedUpperHalfPlane → ℂ)} {X_r : Set (ℝ → ℂ)}
    (hX_sub : X ⊆ uhpRadialOneSet)
    (hX_lift : ∀ g ∈ X_r,
      ∃ f : closedUpperHalfPlane → ℂ, f ∈ X ∧ ∀ x : ℝ, f (ofRealClosedUHP x) = g x)
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ} (hΦ_rad : MemUHPRadialTwo Φ)
    {φ_r ψ_r : ℕ → ℝ → ℂ}
    (hrep_r : IsHaagerupRepresentation X_r X_r (uhpRealTrace Φ) φ_r ψ_r) :
    ∃ φ ψ, IsHaagerupRepresentation X X (Function.curry Φ) φ ψ ∧
      seqSquareNorm φ ≤ seqSquareNorm φ_r ∧ seqSquareNorm ψ ≤ seqSquareNorm ψ_r := by
  rw [isHaagerupRepresentation_def] at hrep_r
  choose φ hφX hφ_eq using fun n ↦ hX_lift (φ_r n) (hrep_r.1 n)
  choose ψ hψX hψ_eq using fun n ↦ hX_lift (ψ_r n) (hrep_r.2.1 n)
  have hφ_row : IsRowSquareBounded φ (seqSquareNorm φ_r) := by
    rw [isRowSquareBounded_def]
    refine ⟨seqSquareNorm_nonneg φ_r, tsum_norm_sq_le_of_forall_ofReal_halfPlaneRadial
      (fun n ↦ mem_uhpRadialOneSet_iff.mp (hX_sub (hφX n))) fun x ↦ by
        simp_rw [hφ_eq]
        exact ⟨((isSquareBoundedSeq_def φ_r).mp hrep_r.2.2.1).1 x,
          hrep_r.2.2.1.tsum_norm_sq_le_seqSquareNorm_sq x⟩⟩
  have hψ_row : IsRowSquareBounded ψ (seqSquareNorm ψ_r) := by
    rw [isRowSquareBounded_def]
    refine ⟨seqSquareNorm_nonneg ψ_r, tsum_norm_sq_le_of_forall_ofReal_halfPlaneRadial
      (fun n ↦ mem_uhpRadialOneSet_iff.mp (hX_sub (hψX n))) fun y ↦ by
        simp_rw [hψ_eq]
        exact ⟨((isSquareBoundedSeq_def ψ_r).mp hrep_r.2.2.2.1).1 y,
          hrep_r.2.2.2.1.tsum_norm_sq_le_seqSquareNorm_sq y⟩⟩
  have hφ_sb := hφ_row.isSquareBoundedSeq
  have hψ_sb := hψ_row.isSquareBoundedSeq
  let Ψ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ := fun p ↦ ∑' n, φ n p.1 * ψ n p.2
  have hU_sub := isUniformlyClosedSubspace_def _ |>.mp isUniformlyClosedSubspace_uhpRadialOneSet
  have hΨ_left (w : closedUpperHalfPlane) : MemHalfPlaneRadial (fun z ↦ Ψ (z, w)) := by
    rw [← mem_uhpRadialOneSet_iff]
    refine hU_sub.2.2.2 (fun N z ↦ ∑ n ∈ Finset.range N, φ n z * ψ n w)
      (fun z ↦ Ψ (z, w)) (fun N ↦ ?_) (hφ_sb.tendstoUniformly_left hψ_sb w)
    induction N with
    | zero =>
      exact (show (fun z : closedUpperHalfPlane ↦ ∑ n ∈ Finset.range 0, φ n z * ψ n w) = 0 from
        funext fun _ ↦ Finset.sum_range_zero _) ▸ hU_sub.1
    | succ N ih =>
      exact (show (fun z ↦ ∑ n ∈ Finset.range (N + 1), φ n z * ψ n w) =
          (fun z ↦ ∑ n ∈ Finset.range N, φ n z * ψ n w) + (ψ N w • φ N) from funext fun z ↦ by
        rw [Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]) ▸
        (hU_sub.2.1 _ ih _ (hU_sub.2.2.1 _ _ (hX_sub (hφX N))))
  have hΨ_right (z : closedUpperHalfPlane) : MemHalfPlaneRadial (fun w ↦ Ψ (z, w)) := by
    rw [← mem_uhpRadialOneSet_iff]
    refine hU_sub.2.2.2 (fun N w ↦ ∑ n ∈ Finset.range N, φ n z * ψ n w)
      (fun w ↦ Ψ (z, w)) (fun N ↦ ?_) (hφ_sb.tendstoUniformly_right hψ_sb z)
    induction N with
    | zero =>
      exact (show (fun w : closedUpperHalfPlane ↦ ∑ n ∈ Finset.range 0, φ n z * ψ n w) = 0 from
        funext fun _ ↦ Finset.sum_range_zero _) ▸ hU_sub.1
    | succ N ih =>
      exact (show (fun w ↦ ∑ n ∈ Finset.range (N + 1), φ n z * ψ n w) =
          (fun w ↦ ∑ n ∈ Finset.range N, φ n z * ψ n w) + (φ N z • ψ N) from funext fun w ↦ by
        rw [Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]) ▸
        (hU_sub.2.1 _ ih _ (hU_sub.2.2.1 _ _ (hX_sub (hψX N))))
  have heq_real (x y : ℝ) : Φ (ofRealClosedUHP x, ofRealClosedUHP y) =
      Ψ (ofRealClosedUHP x, ofRealClosedUHP y) := by
    change uhpRealTrace Φ x y = ∑' n, φ n (ofRealClosedUHP x) * ψ n (ofRealClosedUHP y)
    simp_rw [hφ_eq, hψ_eq]
    exact (hrep_r.2.2.2.2 x y).tsum_eq.symm
  have hΦΨ : Φ = Ψ := eq_of_eqOn_ofReal_of_separately_memHalfPlaneRadial
    hΦ_rad.memHalfPlaneRadial_left hΦ_rad.memHalfPlaneRadial_right hΨ_left hΨ_right heq_real
  refine ⟨φ, ψ, ?_, hφ_row.seqSquareNorm_le, hψ_row.seqSquareNorm_le⟩
  rw [isHaagerupRepresentation_def]
  refine ⟨hφX, hψX, hφ_sb, hψ_sb, fun z w ↦ ?_⟩
  have hpt : Function.curry Φ z w = ∑' n, φ n z * ψ n w := congrFun hΦΨ (z, w)
  exact hpt ▸ (hφ_sb.summable_mul hψ_sb z w).hasSum

/-! ## Section 2: Analytic Schur Multipliers with Continuous and Vanishing Slices -/

section Section2

private lemma uhpContBoundaryOneSet_sub : uhpContBoundaryOneSet ⊆ uhpRadialOneSet := by
  intro f hf
  rw [mem_uhpContBoundaryOneSet_iff] at hf
  obtain ⟨F, hF⟩ := hf
  rw [mem_uhpRadialOneSet_iff]
  exact (funext fun z ↦ ((HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg_apply F z).trans
    (hF z)).symm) ▸ (HalfPlaneContBoundaryAlg.toHalfPlaneRadialAlg F).2

private lemma uhpVanishingOneSet_sub : uhpVanishingOneSet ⊆ uhpRadialOneSet := by
  intro f hf
  rw [mem_uhpVanishingOneSet_iff] at hf
  obtain ⟨F, hF⟩ := hf
  exact uhpContBoundaryOneSet_sub ((mem_uhpContBoundaryOneSet_iff).mpr ⟨F.1, hF⟩)

private lemma sliceContBoundary_forward
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : MemHaagerupTensor uhpContBoundaryOneSet uhpContBoundaryOneSet (Function.curry Φ)) :
    IsAnalyticSchurMultiplierUHP Φ ∧ MemUHPSliceContBoundaryTwo Φ ∧
      analyticSchurNormUHP Φ ≤
        haagerupNorm uhpContBoundaryOneSet uhpContBoundaryOneSet (Function.curry Φ) := by
  obtain ⟨hA, hle⟩ := memUHPRadialTwo_and_norm_le_of_memHaagerupTensor uhpContBoundaryOneSet_sub hΦ
  have hA' := hA
  rw [isAnalyticSchurMultiplierUHP_def] at hA'
  have hℓp : Memℓp Φ ∞ := hA'.1.memℓp
  refine ⟨hA, ?_, hle⟩
  change MemHalfPlaneContBoundaryTwo Φ
  rw [memHalfPlaneContBoundaryTwo_iff]
  refine ⟨hℓp, fun w ↦ ?_, fun z ↦ ?_⟩
  · have hm := hΦ.slice_left_mem isUniformlyClosedSubspace_uhpContBoundaryOneSet w
    rw [mem_uhpContBoundaryOneSet_iff] at hm
    exact hm
  · have hm := hΦ.slice_right_mem isUniformlyClosedSubspace_uhpContBoundaryOneSet z
    rw [mem_uhpContBoundaryOneSet_iff] at hm
    exact hm

private lemma sliceContBoundary_backward
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hA : IsAnalyticSchurMultiplierUHP Φ) (hS : MemUHPSliceContBoundaryTwo Φ) :
    MemHaagerupTensor uhpContBoundaryOneSet uhpContBoundaryOneSet (Function.curry Φ) ∧
      haagerupNorm uhpContBoundaryOneSet uhpContBoundaryOneSet (Function.curry Φ) ≤
        discreteSchurNorm (uhpRealTrace Φ) := by
  have hdisc := hA.discreteSchur_real.1
  rw [isAnalyticSchurMultiplierUHP_def] at hA
  change MemHalfPlaneContBoundaryTwo Φ at hS
  rw [memHalfPlaneContBoundaryTwo_iff] at hS
  have h_real_mem : (∀ y, (fun x ↦ uhpRealTrace Φ x y) ∈ uhpContBoundaryRealTraceSet) ∧
      (∀ x, (fun y ↦ uhpRealTrace Φ x y) ∈ uhpContBoundaryRealTraceSet) := by
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [uhpContBoundaryRealTraceSet_iff]
      obtain ⟨F, hF⟩ := hS.2.1 (ofRealClosedUHP y)
      exact ⟨F, fun x ↦ hF (ofRealClosedUHP x)⟩
    · rw [uhpContBoundaryRealTraceSet_iff]
      obtain ⟨G, hG⟩ := hS.2.2 (ofRealClosedUHP x)
      exact ⟨G, fun y ↦ hG (ofRealClosedUHP y)⟩
  have hcont₁ (y : ℝ) : Continuous fun x ↦ uhpRealTrace Φ x y := by
    have hmem := h_real_mem.1 y
    rw [uhpContBoundaryRealTraceSet_iff] at hmem
    obtain ⟨F, hF⟩ := hmem
    exact (HalfPlaneContBoundaryAlg.toRealBCF F).continuous.congr fun x ↦ by
      rw [HalfPlaneContBoundaryAlg.toRealBCF_apply, hF x]
  have hcont₂ (x : ℝ) : Continuous fun y ↦ uhpRealTrace Φ x y := by
    have hmem := h_real_mem.2 x
    rw [uhpContBoundaryRealTraceSet_iff] at hmem
    obtain ⟨G, hG⟩ := hmem
    exact (HalfPlaneContBoundaryAlg.toRealBCF G).continuous.congr fun y ↦ by
      rw [HalfPlaneContBoundaryAlg.toRealBCF_apply, hG y]
  obtain ⟨φ_r, ψ_r, hrep_r, _, _, hprod⟩ :=
    exists_isHaagerupRepresentation_norm_eq_of_separatelyContinuous (Or.inl inferInstance)
      isUniformlyClosedSubspace_uhpContBoundaryRealTraceSet
      isUniformlyClosedSubspace_uhpContBoundaryRealTraceSet hdisc hcont₁ hcont₂
      h_real_mem.1 h_real_mem.2
  have hX_lift : ∀ g ∈ uhpContBoundaryRealTraceSet,
      ∃ f : closedUpperHalfPlane → ℂ, f ∈ uhpContBoundaryOneSet ∧
        ∀ x : ℝ, f (ofRealClosedUHP x) = g x := fun g hg ↦ by
    rw [uhpContBoundaryRealTraceSet_iff] at hg
    obtain ⟨F, hF⟩ := hg
    exact ⟨⇑F.1, (mem_uhpContBoundaryOneSet_iff).mpr ⟨F, fun _ ↦ rfl⟩, hF⟩
  obtain ⟨φ, ψ, hrep, hle1, hle2⟩ :=
    uhp_haagerup_lift uhpContBoundaryOneSet_sub hX_lift hA.1 hrep_r
  refine ⟨(memHaagerupTensor_def _ _ _).mpr ⟨φ, ψ, hrep⟩, hrep.haagerupNorm_le.trans ?_⟩
  calc seqSquareNorm φ * seqSquareNorm ψ
      ≤ seqSquareNorm φ_r * seqSquareNorm ψ_r :=
        mul_le_mul hle1 hle2 (seqSquareNorm_nonneg ψ) (seqSquareNorm_nonneg φ_r)
    _ = discreteSchurNorm (uhpRealTrace Φ) := hprod

/-- **Theorem 1**:
`\mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2) \cap
\mathrm{C}^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2) =
\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+) \otimes_{\mathrm{h}}
\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)`. -/
theorem analyticSchur_sliceContBoundary_iff_haagerup
    (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    (IsAnalyticSchurMultiplierUHP Φ ∧ MemUHPSliceContBoundaryTwo Φ) ↔
      MemHaagerupTensor uhpContBoundaryOneSet uhpContBoundaryOneSet (Function.curry Φ) :=
  ⟨fun ⟨hA, hS⟩ ↦ (sliceContBoundary_backward hA hS).1,
   fun hH ↦ ⟨(sliceContBoundary_forward hH).1, (sliceContBoundary_forward hH).2.1⟩⟩

/-- **Theorem 1 norm identity**:
`\|\Phi\|_{\mathrm{C}_{\mathrm{A},\infty} \otimes_{\mathrm{h}} \mathrm{C}_{\mathrm{A},\infty}} =
\|\Phi\|_{\mathfrak{M}(\mathbb{R}^2)} = \|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{R}^2)}`. -/
theorem haagerupNorm_uhpContBoundary_eq
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : MemHaagerupTensor uhpContBoundaryOneSet uhpContBoundaryOneSet (Function.curry Φ)) :
    haagerupNorm uhpContBoundaryOneSet uhpContBoundaryOneSet (Function.curry Φ) =
        analyticSchurNormUHP Φ ∧
      haagerupNorm uhpContBoundaryOneSet uhpContBoundaryOneSet (Function.curry Φ) =
        discreteSchurNorm (fun x y : ℝ ↦ Φ (ofRealClosedUHP x, ofRealClosedUHP y)) := by
  obtain ⟨hA, hS, hbor_le⟩ := sliceContBoundary_forward hΦ
  have hback := (sliceContBoundary_backward hA hS).2
  have hdisc_le : discreteSchurNorm (uhpRealTrace Φ) ≤ analyticSchurNormUHP Φ :=
    hA.discreteSchur_real.2
  have h1 : haagerupNorm uhpContBoundaryOneSet uhpContBoundaryOneSet (Function.curry Φ) =
      analyticSchurNormUHP Φ := le_antisymm (hback.trans hdisc_le) hbor_le
  have h2 : haagerupNorm uhpContBoundaryOneSet uhpContBoundaryOneSet (Function.curry Φ) =
      discreteSchurNorm (uhpRealTrace Φ) := le_antisymm hback (hdisc_le.trans hbor_le)
  exact ⟨h1, h2⟩

private lemma sliceVanishing_forward
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : MemHaagerupTensor uhpVanishingOneSet uhpVanishingOneSet (Function.curry Φ)) :
    IsAnalyticSchurMultiplierUHP Φ ∧ MemUHPSliceVanishingTwo Φ ∧
      analyticSchurNormUHP Φ ≤
        haagerupNorm uhpVanishingOneSet uhpVanishingOneSet (Function.curry Φ) := by
  obtain ⟨hA, hle⟩ := memUHPRadialTwo_and_norm_le_of_memHaagerupTensor uhpVanishingOneSet_sub hΦ
  have hA' := hA
  rw [isAnalyticSchurMultiplierUHP_def] at hA'
  have hℓp : Memℓp Φ ∞ := hA'.1.memℓp
  refine ⟨hA, ?_, hle⟩
  change MemHalfPlaneVanishingTwo Φ
  rw [memHalfPlaneVanishingTwo_iff]
  refine ⟨hℓp, fun w ↦ ?_, fun z ↦ ?_⟩
  · have hm := hΦ.slice_left_mem isUniformlyClosedSubspace_uhpVanishingOneSet w
    rw [mem_uhpVanishingOneSet_iff] at hm
    exact hm
  · have hm := hΦ.slice_right_mem isUniformlyClosedSubspace_uhpVanishingOneSet z
    rw [mem_uhpVanishingOneSet_iff] at hm
    exact hm

private lemma sliceVanishing_backward
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hA : IsAnalyticSchurMultiplierUHP Φ) (hV : MemUHPSliceVanishingTwo Φ) :
    MemHaagerupTensor uhpVanishingOneSet uhpVanishingOneSet (Function.curry Φ) ∧
      haagerupNorm uhpVanishingOneSet uhpVanishingOneSet (Function.curry Φ) ≤
        discreteSchurNorm (uhpRealTrace Φ) := by
  have hdisc := hA.discreteSchur_real.1
  rw [isAnalyticSchurMultiplierUHP_def] at hA
  change MemHalfPlaneVanishingTwo Φ at hV
  rw [memHalfPlaneVanishingTwo_iff] at hV
  have h_real_mem : (∀ y, (fun x ↦ uhpRealTrace Φ x y) ∈ uhpVanishingRealTraceSet) ∧
      (∀ x, (fun y ↦ uhpRealTrace Φ x y) ∈ uhpVanishingRealTraceSet) := by
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [uhpVanishingRealTraceSet_iff]
      obtain ⟨F, hF⟩ := hV.2.1 (ofRealClosedUHP y)
      exact ⟨F, fun x ↦ hF (ofRealClosedUHP x)⟩
    · rw [uhpVanishingRealTraceSet_iff]
      obtain ⟨G, hG⟩ := hV.2.2 (ofRealClosedUHP x)
      exact ⟨G, fun y ↦ hG (ofRealClosedUHP y)⟩
  have hcont₁ (y : ℝ) : Continuous fun x ↦ uhpRealTrace Φ x y := by
    have hmem := h_real_mem.1 y
    rw [uhpVanishingRealTraceSet_iff] at hmem
    obtain ⟨F, hF⟩ := hmem
    exact (HalfPlaneContBoundaryAlg.toRealBCF F.1).continuous.congr fun x ↦ by
      rw [HalfPlaneContBoundaryAlg.toRealBCF_apply, hF x]
  have hcont₂ (x : ℝ) : Continuous fun y ↦ uhpRealTrace Φ x y := by
    have hmem := h_real_mem.2 x
    rw [uhpVanishingRealTraceSet_iff] at hmem
    obtain ⟨G, hG⟩ := hmem
    exact (HalfPlaneContBoundaryAlg.toRealBCF G.1).continuous.congr fun y ↦ by
      rw [HalfPlaneContBoundaryAlg.toRealBCF_apply, hG y]
  obtain ⟨φ_r, ψ_r, hrep_r, _, _, hprod⟩ :=
    exists_isHaagerupRepresentation_norm_eq_of_separatelyContinuous (Or.inl inferInstance)
      isUniformlyClosedSubspace_uhpVanishingRealTraceSet
      isUniformlyClosedSubspace_uhpVanishingRealTraceSet hdisc hcont₁ hcont₂
      h_real_mem.1 h_real_mem.2
  have hX_lift : ∀ g ∈ uhpVanishingRealTraceSet,
      ∃ f : closedUpperHalfPlane → ℂ, f ∈ uhpVanishingOneSet ∧
        ∀ x : ℝ, f (ofRealClosedUHP x) = g x := fun g hg ↦ by
    rw [uhpVanishingRealTraceSet_iff] at hg
    obtain ⟨F, hF⟩ := hg
    exact ⟨⇑F.1.1, (mem_uhpVanishingOneSet_iff).mpr ⟨F, fun _ ↦ rfl⟩, hF⟩
  obtain ⟨φ, ψ, hrep, hle1, hle2⟩ :=
    uhp_haagerup_lift uhpVanishingOneSet_sub hX_lift hA.1 hrep_r
  refine ⟨(memHaagerupTensor_def _ _ _).mpr ⟨φ, ψ, hrep⟩, hrep.haagerupNorm_le.trans ?_⟩
  calc seqSquareNorm φ * seqSquareNorm ψ
      ≤ seqSquareNorm φ_r * seqSquareNorm ψ_r :=
        mul_le_mul hle1 hle2 (seqSquareNorm_nonneg ψ) (seqSquareNorm_nonneg φ_r)
    _ = discreteSchurNorm (uhpRealTrace Φ) := hprod

/-- **Theorem 2**:
`\mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2) \cap
\mathrm{C}^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2) =
\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+) \otimes_{\mathrm{h}}
\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)`. -/
theorem analyticSchur_sliceVanishing_iff_haagerup
    (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    (IsAnalyticSchurMultiplierUHP Φ ∧ MemUHPSliceVanishingTwo Φ) ↔
      MemHaagerupTensor uhpVanishingOneSet uhpVanishingOneSet (Function.curry Φ) :=
  ⟨fun ⟨hA, hV⟩ ↦ (sliceVanishing_backward hA hV).1,
   fun hH ↦ ⟨(sliceVanishing_forward hH).1, (sliceVanishing_forward hH).2.1⟩⟩

/-- **Theorem 2 norm identity**:
`\|\Phi\|_{\mathrm{C}_{\mathrm{A}} \otimes_{\mathrm{h}} \mathrm{C}_{\mathrm{A}}} =
\|\Phi\|_{\mathfrak{M}(\mathbb{R}^2)} = \|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{R}^2)}`. -/
theorem haagerupNorm_uhpVanishing_eq
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : MemHaagerupTensor uhpVanishingOneSet uhpVanishingOneSet (Function.curry Φ)) :
    haagerupNorm uhpVanishingOneSet uhpVanishingOneSet (Function.curry Φ) =
        analyticSchurNormUHP Φ ∧
      haagerupNorm uhpVanishingOneSet uhpVanishingOneSet (Function.curry Φ) =
        discreteSchurNorm (fun x y : ℝ ↦ Φ (ofRealClosedUHP x, ofRealClosedUHP y)) := by
  obtain ⟨hA, hV, hbor_le⟩ := sliceVanishing_forward hΦ
  have hback := (sliceVanishing_backward hA hV).2
  have hdisc_le : discreteSchurNorm (uhpRealTrace Φ) ≤ analyticSchurNormUHP Φ :=
    hA.discreteSchur_real.2
  have h1 : haagerupNorm uhpVanishingOneSet uhpVanishingOneSet (Function.curry Φ) =
      analyticSchurNormUHP Φ := le_antisymm (hback.trans hdisc_le) hbor_le
  have h2 : haagerupNorm uhpVanishingOneSet uhpVanishingOneSet (Function.curry Φ) =
      discreteSchurNorm (uhpRealTrace Φ) := le_antisymm hback (hdisc_le.trans hbor_le)
  exact ⟨h1, h2⟩

end Section2

/-! ## Section 3: Analytic Schur Multipliers as `H^\infty_r(C_+) \otimes_h H^\infty_r(C_+)` -/

section Section3

open PaperLib.Analysis.Complex (poissonKernelUHP poissonKernelUHP_def)

private lemma uhpShiftTwo_discreteSchur_le
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : IsAnalyticSchurMultiplierUHP Φ) {t : ℝ} (ht : 0 < t) :
    let hΦ_rad : MemUHPRadialTwo Φ := (isAnalyticSchurMultiplierUHP_def Φ).mp hΦ |>.1
    let Φ_alg : HalfPlaneRadialTwoAlg := HalfPlaneRadialTwoAlg.of hΦ_rad
    let Φ_t : closedUpperHalfPlane × closedUpperHalfPlane → ℂ := ⇑(uhpShiftTwo t ht Φ_alg.1)
    IsDiscreteSchurMultiplier (Function.curry Φ_t) ∧
      discreteSchurNorm (Function.curry Φ_t) ≤ discreteSchurNorm (uhpRealTrace Φ) := by
  intro hΦ_rad Φ_alg Φ_t
  have hΦ_t_mem : uhpShiftTwo t ht Φ_alg.1 ∈ HalfPlaneContBoundaryTwoAlg :=
    uhpShiftTwo_mem_halfPlaneContBoundaryTwoAlg Φ_alg.2 ht
  have hΦ_t_cont : MemUHPSliceContBoundaryTwo Φ_t :=
    mem_halfPlaneContBoundaryTwoAlg_iff.mp hΦ_t_mem
  have hdisc_real : IsDiscreteSchurMultiplier (uhpRealTrace Φ) := hΦ.discreteSchur_real.1
  rw [isAnalyticSchurMultiplierUHP_def] at hΦ
  have ht_im : 0 < ((t : ℂ) * I).im := by simpa using ht
  let K : ℝ × ℝ → ℝ → ℝ → ℂ := fun p x y ↦
    ((poissonKernelUHP ((t : ℂ) * I) p.1 *
      poissonKernelUHP ((t : ℂ) * I) p.2 : ℝ) : ℂ) *
      uhpRealTrace Φ (x - p.1) (y - p.2)
  have hK_shift (p : ℝ × ℝ) :
      IsDiscreteSchurMultiplier (fun x y : ℝ ↦ uhpRealTrace Φ (x - p.1) (y - p.2)) ∧
      discreteSchurNorm (fun x y : ℝ ↦ uhpRealTrace Φ (x - p.1) (y - p.2)) =
        discreteSchurNorm (uhpRealTrace Φ) := by
    have hm : IsDiscreteSchurMultiplier (fun x y : ℝ ↦ uhpRealTrace Φ (x - p.1) (y - p.2)) :=
      isDiscreteSchurMultiplier_comp hdisc_real (· - p.1) (· - p.2)
    have hle1 : discreteSchurNorm (fun x y : ℝ ↦ uhpRealTrace Φ (x - p.1) (y - p.2)) ≤
        discreteSchurNorm (uhpRealTrace Φ) :=
      discreteSchurNorm_comp_le hdisc_real (· - p.1) (· - p.2)
    have hle2 : discreteSchurNorm (uhpRealTrace Φ) ≤
        discreteSchurNorm (fun x y : ℝ ↦ uhpRealTrace Φ (x - p.1) (y - p.2)) := by
      have hsub := discreteSchurNorm_comp_le hm (· + p.1) (· + p.2)
      have heq_f : (fun i' j' : ℝ ↦ uhpRealTrace Φ (i' + p.1 - p.1) (j' + p.2 - p.2)) =
          uhpRealTrace Φ := by
        ext x y; simp [add_sub_cancel_right]
      simpa only [heq_f] using hsub
    exact ⟨hm, le_antisymm hle1 hle2⟩
  have hK_mult (p : ℝ × ℝ) : IsDiscreteSchurMultiplier (K p) :=
    isDiscreteSchurMultiplier_smul _ (hK_shift p).1
  have hK_norm (p : ℝ × ℝ) : discreteSchurNorm (K p) =
      (poissonKernelUHP ((t : ℂ) * I) p.1 * poissonKernelUHP ((t : ℂ) * I) p.2) *
        discreteSchurNorm (uhpRealTrace Φ) := by
    let c : ℂ := ((poissonKernelUHP ((t : ℂ) * I) p.1 *
      poissonKernelUHP ((t : ℂ) * I) p.2 : ℝ) : ℂ)
    have hc : K p = c • fun x y : ℝ ↦ uhpRealTrace Φ (x - p.1) (y - p.2) := rfl
    rw [hc, discreteSchurNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (poissonKernelUHPTwo_nonneg ht_im ht_im p), (hK_shift p).2]
  have hK_int : Integrable (fun p : ℝ × ℝ ↦ discreteSchurNorm (K p)) := by
    simp_rw [hK_norm]
    exact (integrable_poissonKernelUHPTwo ht_im ht_im).mul_const _
  have hP_cont : Continuous (fun p : ℝ × ℝ ↦
      ((poissonKernelUHP ((t : ℂ) * I) p.1 *
        poissonKernelUHP ((t : ℂ) * I) p.2 : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    simp_rw [poissonKernelUHP_def]
    refine (continuous_const.mul (continuous_const.div ?_ fun p ↦ ?_)).mul
      (continuous_const.mul (continuous_const.div ?_ fun p ↦ ?_))
    · exact ((continuous_const.sub continuous_fst).pow 2).add continuous_const
    · have : 0 < ((t : ℂ) * I).im := ht_im; positivity
    · exact ((continuous_const.sub continuous_snd).pow 2).add continuous_const
    · have : 0 < ((t : ℂ) * I).im := ht_im; positivity
  have hK_meas (x y : ℝ) : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p x y) volume := by
    have hΦ_meas : Measurable (fun p : ℝ × ℝ ↦ uhpRealTrace Φ (x - p.1) (y - p.2)) :=
      (measurable_restrict_of_memHalfPlaneRadialTwo hΦ.1).comp
        ((continuous_const.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd)).measurable
    exact hP_cont.aestronglyMeasurable.mul hΦ_meas.aestronglyMeasurable
  have hint_eq : (fun x y : ℝ ↦ ∫ p : ℝ × ℝ, K p x y) = uhpRealTrace Φ_t := by
    ext x y
    have hconv := (uhpShiftTwo_ofReal_eq_poissonConv Φ_alg.2 ht x y).symm
    dsimp only [Φ_alg] at hconv
    simp_rw [HalfPlaneRadialTwoAlg.of_apply] at hconv
    simpa only [K, uhpRealTrace, Φ_t, Complex.ofReal_mul] using hconv
  have hreal_t_mult : IsDiscreteSchurMultiplier (uhpRealTrace Φ_t) :=
    hint_eq ▸ isDiscreteSchurMultiplier_integral_of_integrable K hK_meas hK_mult hK_int
  have hreal_t_norm :
      discreteSchurNorm (uhpRealTrace Φ_t) ≤ discreteSchurNorm (uhpRealTrace Φ) := by
    rw [← hint_eq]
    refine (discreteSchurNorm_integral_le_of_integrable K hK_meas hK_mult hK_int).trans_eq ?_
    simp_rw [hK_norm]
    rw [integral_mul_const, integral_poissonKernelUHPTwo ht_im ht_im, one_mul]
  change MemHalfPlaneContBoundaryTwo Φ_t at hΦ_t_cont
  rw [memHalfPlaneContBoundaryTwo_iff] at hΦ_t_cont
  have h_real_mem : (∀ y, (fun x ↦ uhpRealTrace Φ_t x y) ∈ uhpContBoundaryRealTraceSet) ∧
      (∀ x, (fun y ↦ uhpRealTrace Φ_t x y) ∈ uhpContBoundaryRealTraceSet) := by
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [uhpContBoundaryRealTraceSet_iff]
      obtain ⟨F, hF⟩ := hΦ_t_cont.2.1 (ofRealClosedUHP y)
      exact ⟨F, fun x ↦ hF (ofRealClosedUHP x)⟩
    · rw [uhpContBoundaryRealTraceSet_iff]
      obtain ⟨G, hG⟩ := hΦ_t_cont.2.2 (ofRealClosedUHP x)
      exact ⟨G, fun y ↦ hG (ofRealClosedUHP y)⟩
  have hcont₁ (y : ℝ) : Continuous fun x ↦ uhpRealTrace Φ_t x y := by
    have hmem := h_real_mem.1 y
    rw [uhpContBoundaryRealTraceSet_iff] at hmem
    obtain ⟨F, hF⟩ := hmem
    exact (HalfPlaneContBoundaryAlg.toRealBCF F).continuous.congr fun x ↦ by
      rw [HalfPlaneContBoundaryAlg.toRealBCF_apply, hF x]
  have hcont₂ (x : ℝ) : Continuous fun y ↦ uhpRealTrace Φ_t x y := by
    have hmem := h_real_mem.2 x
    rw [uhpContBoundaryRealTraceSet_iff] at hmem
    obtain ⟨G, hG⟩ := hmem
    exact (HalfPlaneContBoundaryAlg.toRealBCF G).continuous.congr fun y ↦ by
      rw [HalfPlaneContBoundaryAlg.toRealBCF_apply, hG y]
  obtain ⟨φ_r, ψ_r, hrep_r, _, _, hprod⟩ :=
    exists_isHaagerupRepresentation_norm_eq_of_separatelyContinuous (Or.inl inferInstance)
      isUniformlyClosedSubspace_uhpContBoundaryRealTraceSet
      isUniformlyClosedSubspace_uhpContBoundaryRealTraceSet hreal_t_mult hcont₁ hcont₂
      h_real_mem.1 h_real_mem.2
  have hX_lift : ∀ g ∈ uhpContBoundaryRealTraceSet,
      ∃ f : closedUpperHalfPlane → ℂ, f ∈ uhpContBoundaryOneSet ∧
        ∀ x : ℝ, f (ofRealClosedUHP x) = g x := fun g hg ↦ by
    rw [uhpContBoundaryRealTraceSet_iff] at hg; obtain ⟨F, hF⟩ := hg
    exact ⟨⇑F.1, (mem_uhpContBoundaryOneSet_iff).mpr ⟨F, fun _ ↦ rfl⟩, hF⟩
  have hΦ_t_rad : MemUHPRadialTwo Φ_t :=
    (mem_halfPlaneContBoundaryTwoAlg_iff.mp hΦ_t_mem).memHalfPlaneRadialTwo
  obtain ⟨φ, ψ, hrep, hle1, hle2⟩ :=
    uhp_haagerup_lift uhpContBoundaryOneSet_sub hX_lift hΦ_t_rad hrep_r
  have hm_t : MemHaagerupTensor uhpContBoundaryOneSet uhpContBoundaryOneSet (Function.curry Φ_t) :=
    (memHaagerupTensor_def _ _ _).mpr ⟨φ, ψ, hrep⟩
  refine ⟨isDiscreteSchurMultiplier_of_memHaagerupTensor hm_t, ?_⟩
  refine (discreteSchurNorm_le_haagerupNorm hm_t).trans (hrep.haagerupNorm_le.trans ?_)
  calc seqSquareNorm φ * seqSquareNorm ψ
      ≤ seqSquareNorm φ_r * seqSquareNorm ψ_r :=
        mul_le_mul hle1 hle2 (seqSquareNorm_nonneg ψ) (seqSquareNorm_nonneg φ_r)
    _ = discreteSchurNorm (uhpRealTrace Φ_t) := hprod
    _ ≤ discreteSchurNorm (uhpRealTrace Φ) := hreal_t_norm

/-- **Lemma 1**: Every analytic Schur multiplier
`\Phi \in \mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2)` restricts on the open product
`\mathbb{C}_+^2` to a discrete Schur multiplier `\mathfrak{M}_{\mathrm{d}}(\mathbb{C}_+^2)`
with `\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{C}_+^2)} \le
\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{R}^2)}`. -/
theorem isDiscreteSchurMultiplier_and_norm_le_openUHP_of_analyticSchur
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : IsAnalyticSchurMultiplierUHP Φ) :
    IsDiscreteSchurMultiplier (fun z w : UpperHalfPlane.upperHalfPlaneSet ↦
        Φ (ofOpenUHPClosed z, ofOpenUHPClosed w)) ∧
      discreteSchurNorm (fun z w : UpperHalfPlane.upperHalfPlaneSet ↦
        Φ (ofOpenUHPClosed z, ofOpenUHPClosed w)) ≤
          discreteSchurNorm (fun x y : ℝ ↦ Φ (ofRealClosedUHP x, ofRealClosedUHP y)) := by
  have hΦ_rad : MemUHPRadialTwo Φ := by rw [isAnalyticSchurMultiplierUHP_def] at hΦ; exact hΦ.1
  let Φ_alg : HalfPlaneRadialTwoAlg := HalfPlaneRadialTwoAlg.of hΦ_rad
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  let K : ℝ → UpperHalfPlane.upperHalfPlaneSet → UpperHalfPlane.upperHalfPlaneSet → ℂ :=
    fun t z w ↦ if ht : 0 < t then
      uhpShiftTwo t ht Φ_alg.1 (ofOpenUHPClosed z, ofOpenUHPClosed w) else 0
  have hK_mult : ∀ᶠ t in l, IsDiscreteSchurMultiplier (K t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hshift := (uhpShiftTwo_discreteSchur_le hΦ ht).1
    have hcomp := isDiscreteSchurMultiplier_comp hshift ofOpenUHPClosed ofOpenUHPClosed
    have heq : (fun z w ↦ Function.curry (⇑((uhpShiftTwo t ht) ↑Φ_alg))
        (ofOpenUHPClosed z) (ofOpenUHPClosed w)) = K t := by
      ext z w; simp [K, ht]
    exact heq ▸ hcomp
  have hK_le : ∀ᶠ t in l,
      discreteSchurNorm (K t) ≤ discreteSchurNorm (uhpRealTrace Φ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ⟨hshift, hle⟩ := uhpShiftTwo_discreteSchur_le hΦ ht
    have hcomp := discreteSchurNorm_comp_le hshift ofOpenUHPClosed ofOpenUHPClosed
    have heq : K t = fun z w ↦
        (uhpShiftTwo t ht Φ_alg.1) (ofOpenUHPClosed z, ofOpenUHPClosed w) := by
      ext z w; simp [K, ht]
    exact heq ▸ hcomp.trans hle
  have h_tend (z w : UpperHalfPlane.upperHalfPlaneSet) :
      Tendsto (fun t ↦ K t z w) l (𝓝 (Φ (ofOpenUHPClosed z, ofOpenUHPClosed w))) := by
    have hmem : ((ofOpenUHPClosed z).1, (ofOpenUHPClosed w).1) ∈ openUpperHalfPlaneSq :=
      mem_openUpperHalfPlaneSq_iff.mpr ⟨z.2, w.2⟩
    have hlim := tendsto_uhpShiftTwo_of_mem_openUpperHalfPlaneSq Φ_alg.2 hmem
    dsimp only [Φ_alg] at hlim
    rw [HalfPlaneRadialTwoAlg.of_apply] at hlim
    exact hlim
  exact ⟨isDiscreteSchurMultiplier_of_tendsto hK_mult hK_le h_tend,
    discreteSchurNorm_le_of_tendsto hK_mult hK_le h_tend⟩

/-- Projection form of Lemma 1: membership in
`\mathfrak{M}_{\mathrm{d}}(\mathbb{C}_+^2)`. -/
theorem isDiscreteSchurMultiplier_openUHP_of_analyticSchur
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : IsAnalyticSchurMultiplierUHP Φ) :
    IsDiscreteSchurMultiplier (fun z w : UpperHalfPlane.upperHalfPlaneSet ↦
      Φ (ofOpenUHPClosed z, ofOpenUHPClosed w)) :=
  (isDiscreteSchurMultiplier_and_norm_le_openUHP_of_analyticSchur hΦ).1

/-- Projection norm inequality of Lemma 1:
`\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{C}_+^2)} \le
\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{R}^2)}`. -/
theorem discreteSchurNorm_openUHP_le_real
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : IsAnalyticSchurMultiplierUHP Φ) :
    discreteSchurNorm (fun z w : UpperHalfPlane.upperHalfPlaneSet ↦
      Φ (ofOpenUHPClosed z, ofOpenUHPClosed w)) ≤
        discreteSchurNorm (fun x y : ℝ ↦ Φ (ofRealClosedUHP x, ofRealClosedUHP y)) :=
  (isDiscreteSchurMultiplier_and_norm_le_openUHP_of_analyticSchur hΦ).2

private lemma uhp_weakLimit_extend_closed
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ} (hΦ : MemUHPRadialTwo Φ) :
    let Φ_open : UpperHalfPlane.upperHalfPlaneSet → UpperHalfPlane.upperHalfPlaneSet → ℂ :=
      fun z w ↦ Φ (ofOpenUHPClosed z, ofOpenUHPClosed w)
    have hΦ_cont₁ : ∀ w, Continuous fun z ↦ Φ_open z w := fun w ↦ by
      have hc : Continuous (fun z : UpperHalfPlane.upperHalfPlaneSet ↦ (z.1, w.1)) :=
        continuous_subtype_val.prodMk continuous_const
      refine (hΦ.differentiableOn.continuousOn.comp_continuous hc fun z ↦
        mem_openUpperHalfPlaneSq_iff.mpr ⟨z.2, w.2⟩).congr fun z ↦ ?_
      change uhpTwoZeroExtend Φ (z.1, w.1) = Φ (ofOpenUHPClosed z, ofOpenUHPClosed w)
      exact uhpTwoZeroExtend_of_mem Φ (openUpperHalfPlaneSq_subset_closedUpperHalfPlaneSq
        (mem_openUpperHalfPlaneSq_iff.mpr ⟨z.2, w.2⟩))
    have hΦ_cont₂ : ∀ z, Continuous fun w ↦ Φ_open z w := fun z ↦ by
      have hc : Continuous (fun w : UpperHalfPlane.upperHalfPlaneSet ↦ (z.1, w.1)) :=
        continuous_const.prodMk continuous_subtype_val
      refine (hΦ.differentiableOn.continuousOn.comp_continuous hc fun w ↦
        mem_openUpperHalfPlaneSq_iff.mpr ⟨z.2, w.2⟩).congr fun w ↦ ?_
      change uhpTwoZeroExtend Φ (z.1, w.1) = Φ (ofOpenUHPClosed z, ofOpenUHPClosed w)
      exact uhpTwoZeroExtend_of_mem Φ (openUpperHalfPlaneSq_subset_closedUpperHalfPlaneSq
        (mem_openUpperHalfPlaneSq_iff.mpr ⟨z.2, w.2⟩))
    IsDiscreteSchurMultiplier Φ_open →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H)
      (u v : closedUpperHalfPlane → H),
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
  have hu'_norm (z : UpperHalfPlane.upperHalfPlaneSet) : ‖u' z‖ ≤ M :=
    Real.le_sqrt_of_sq_le (hu' z)
  have hv'_norm (w : UpperHalfPlane.upperHalfPlaneSet) : ‖v' w‖ ≤ M :=
    Real.le_sqrt_of_sq_le (hv' w)
  have hu_ext (z : closedUpperHalfPlane) : ∃ u_z : H, ‖u_z‖ ≤ M ∧
      ∀ h : H, Tendsto (fun t : ℝ ↦ if ht : 0 < t then ⟪u' (shiftOpenUHP z ht), h⟫_ℂ else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪u_z, h⟫_ℂ) := by
    let u_path : ℝ → H := fun t ↦ if ht : 0 < t then u' (shiftOpenUHP z ht) else 0
    have hu_path : ∃ u₀ : H, ‖u₀‖ ≤ M ∧
        ∀ h : H, Tendsto (fun t : ℝ ↦ ⟪u_path t, h⟫_ℂ) (𝓝[>] (0 : ℝ)) (𝓝 ⟪u₀, h⟫_ℂ) := by
      refine exists_weakLimit_left (l := 𝓝[>] (0 : ℝ)) ?_ hv'_dense ?_
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp only [u_path, ht, ↓reduceDIte]; exact hu'_norm _
      · rintro _ ⟨w, rfl⟩
        refine ⟨Φ (z, ofOpenUHPClosed w), ?_⟩
        refine (hΦ.tendsto_vertical_left z (ofOpenUHPClosed w)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp only [u_path, ht, ↓reduceDIte, ← ofOpenUHPClosed_shiftOpenUHP]
        exact h_eq' (shiftOpenUHP z ht) w
    obtain ⟨u_z, hu_z, hlim⟩ := hu_path
    refine ⟨u_z, hu_z, fun h ↦ (hlim h).congr fun t ↦ ?_⟩
    by_cases ht : 0 < t
    · simp only [u_path, ht, ↓reduceDIte]
    · simp [u_path, ht]
  choose u hu_norm hu_lim using hu_ext
  have hv_ext (w : closedUpperHalfPlane) : ∃ v_w : H, ‖v_w‖ ≤ M ∧
      ∀ h : H, Tendsto (fun t : ℝ ↦ if ht : 0 < t then ⟪h, v' (shiftOpenUHP w ht)⟫_ℂ else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪h, v_w⟫_ℂ) := by
    let v_path : ℝ → H := fun t ↦ if ht : 0 < t then v' (shiftOpenUHP w ht) else 0
    have hv_path : ∃ v₀ : H, ‖v₀‖ ≤ M ∧
        ∀ h : H, Tendsto (fun t : ℝ ↦ ⟪h, v_path t⟫_ℂ) (𝓝[>] (0 : ℝ)) (𝓝 ⟪h, v₀⟫_ℂ) := by
      refine exists_weakLimit_right (l := 𝓝[>] (0 : ℝ)) ?_ hu'_dense ?_
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp only [v_path, ht, ↓reduceDIte]; exact hv'_norm _
      · rintro _ ⟨z, rfl⟩
        refine ⟨Φ (ofOpenUHPClosed z, w), ?_⟩
        refine (hΦ.tendsto_vertical_right (ofOpenUHPClosed z) w).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp only [v_path, ht, ↓reduceDIte, ← ofOpenUHPClosed_shiftOpenUHP]
        exact h_eq' z (shiftOpenUHP w ht)
    obtain ⟨v_w, hv_w, hlim⟩ := hv_path
    refine ⟨v_w, hv_w, fun h ↦ (hlim h).congr fun t ↦ ?_⟩
    by_cases ht : 0 < t
    · simp only [v_path, ht, ↓reduceDIte]
    · simp [v_path, ht]
  choose v hv_norm hv_lim using hv_ext
  have h_open_right (z : UpperHalfPlane.upperHalfPlaneSet) (w : closedUpperHalfPlane) :
      Φ (ofOpenUHPClosed z, w) = ⟪u' z, v w⟫_ℂ := by
    refine tendsto_nhds_unique (hΦ.tendsto_vertical_right (ofOpenUHPClosed z) w) ?_
    refine (hv_lim w (u' z)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [ht, ↓reduceDIte, ← ofOpenUHPClosed_shiftOpenUHP]
    exact (h_eq' z (shiftOpenUHP w ht)).symm
  have h_all (z w : closedUpperHalfPlane) : Φ (z, w) = ⟪u z, v w⟫_ℂ := by
    refine tendsto_nhds_unique (hΦ.tendsto_vertical_left z w) ?_
    refine (hu_lim z (v w)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [ht, ↓reduceDIte, ← ofOpenUHPClosed_shiftOpenUHP, h_open_right]
  have hpath_open (z : UpperHalfPlane.upperHalfPlaneSet) :
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then shiftOpenUHP (ofOpenUHPClosed z) ht else z)
        (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    rw [tendsto_subtype_rng]
    refine (show Tendsto (fun t : ℝ ↦ z.1 + (t : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 z.1) by
      simpa using tendsto_const_nhds.add
        (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).mul_const I)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [ht]
  have hu'_range_eq (z : UpperHalfPlane.upperHalfPlaneSet) : u (ofOpenUHPClosed z) = u' z := by
    refine ext_inner_right ℂ fun h ↦ ?_
    have hcont : ContinuousAt (fun ζ : UpperHalfPlane.upperHalfPlaneSet ↦ ⟪u' ζ, h⟫_ℂ) z :=
      (continuous_toWeakSpace_iff_forall_inner_left.mp hu'_wc h).continuousAt
    have htend1 : Tendsto
        (fun t : ℝ ↦ if ht : 0 < t then ⟪u' (shiftOpenUHP (ofOpenUHPClosed z) ht), h⟫_ℂ else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪u' z, h⟫_ℂ) := by
      refine (hcont.tendsto.comp (hpath_open z)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [ht]
    exact tendsto_nhds_unique (hu_lim (ofOpenUHPClosed z) h) htend1
  have hv'_range_eq (w : UpperHalfPlane.upperHalfPlaneSet) : v (ofOpenUHPClosed w) = v' w := by
    refine ext_inner_left ℂ fun h ↦ ?_
    have hcont : ContinuousAt (fun ζ : UpperHalfPlane.upperHalfPlaneSet ↦ ⟪h, v' ζ⟫_ℂ) w :=
      (continuous_toWeakSpace_iff_forall_inner_right.mp hv'_wc h).continuousAt
    have htend1 : Tendsto
        (fun t : ℝ ↦ if ht : 0 < t then ⟪h, v' (shiftOpenUHP (ofOpenUHPClosed w) ht)⟫_ℂ else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪h, v' w⟫_ℂ) := by
      refine (hcont.tendsto.comp (hpath_open w)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [ht]
    exact tendsto_nhds_unique (hv_lim (ofOpenUHPClosed w) h) htend1
  have hu_dense : Dense (Submodule.span ℂ (Set.range u) : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    rw [Submodule.dense_iff_topologicalClosure_eq_top] at hu'_dense
    refine hu'_dense.symm.le.trans (Submodule.topologicalClosure_mono (Submodule.span_mono ?_))
    rintro _ ⟨z, rfl⟩
    exact ⟨ofOpenUHPClosed z, hu'_range_eq z⟩
  have hv_dense : Dense (Submodule.span ℂ (Set.range v) : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    rw [Submodule.dense_iff_topologicalClosure_eq_top] at hv'_dense
    refine hv'_dense.symm.le.trans (Submodule.topologicalClosure_mono (Submodule.span_mono ?_))
    rintro _ ⟨w, rfl⟩
    exact ⟨ofOpenUHPClosed w, hv'_range_eq w⟩
  exact ⟨H, inferInstance, inferInstance, hcompH, hsepH, u, v, h_all,
    fun z ↦ (pow_le_pow_left₀ (norm_nonneg _) (hu_norm z) 2).trans_eq hM_sq,
    fun w ↦ (pow_le_pow_left₀ (norm_nonneg _) (hv_norm w) 2).trans_eq hM_sq,
    hu_dense, hv_dense⟩

private lemma uhpRadial_backward
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : IsAnalyticSchurMultiplierUHP Φ) :
    MemHaagerupTensor uhpRadialOneSet uhpRadialOneSet (Function.curry Φ) ∧
      haagerupNorm uhpRadialOneSet uhpRadialOneSet (Function.curry Φ) ≤
        discreteSchurNorm (uhpRealTrace Φ) := by
  let Φ_open : UpperHalfPlane.upperHalfPlaneSet → UpperHalfPlane.upperHalfPlaneSet → ℂ :=
    fun z w ↦ Φ (ofOpenUHPClosed z, ofOpenUHPClosed w)
  have ⟨hopen_mult, hopen_le⟩ := isDiscreteSchurMultiplier_and_norm_le_openUHP_of_analyticSchur hΦ
  rw [isAnalyticSchurMultiplierUHP_def] at hΦ
  obtain ⟨H, _, _, _, _, u, v, h_eq, hu_sq, hv_sq, hu_dense, hv_dense⟩ :=
    uhp_weakLimit_extend_closed hΦ.1 hopen_mult
  have hU_sub := isUniformlyClosedSubspace_def uhpRadialOneSet |>.mp
    isUniformlyClosedSubspace_uhpRadialOneSet
  obtain ⟨φ, ψ, hmem, hsum, hφ_sq, hψ_sq⟩ := exists_nat_series_mem_of_hilbert_inner_eq
    (fun z ↦ Real.le_sqrt_of_sq_le (hu_sq z)) (fun w ↦ Real.le_sqrt_of_sq_le (hv_sq w))
    hu_dense hv_dense hU_sub.1 hU_sub.2.1 hU_sub.2.2.1 hU_sub.2.2.2
    hU_sub.1 hU_sub.2.1 hU_sub.2.2.1 hU_sub.2.2.2
    (fun w ↦ (mem_uhpRadialOneSet_iff).mpr
      ((funext fun z ↦ (h_eq z w).symm) ▸ hΦ.1.memHalfPlaneRadial_left w))
    (fun z ↦ (mem_uhpRadialOneSet_iff).mpr
      ((funext fun w ↦ (h_eq z w).symm) ▸ hΦ.1.memHalfPlaneRadial_right z))
  have ⟨hrep, hnorm_le⟩ := isHaagerupRepresentation_and_haagerupNorm_le_of_hasSum_sq_le
    (discreteSchurNorm_nonneg Φ_open)
    (fun n ↦ (hmem n).1) (fun n ↦ (hmem n).2)
    (fun z w ↦ (h_eq z w).symm ▸ hsum z w)
    (fun z ↦ ⟨‖u z‖ ^ 2, hu_sq z, hφ_sq z⟩)
    (fun w ↦ ⟨‖v w‖ ^ 2, hv_sq w, hψ_sq w⟩)
  refine ⟨?_, hnorm_le.trans hopen_le⟩
  rw [memHaagerupTensor_def]
  exact ⟨φ, ψ, hrep⟩

/-- **Theorem 3**:
`\mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2) =
H^\infty_{\mathrm{r}}(\mathbb{C}_+) \otimes_{\mathrm{h}}
H^\infty_{\mathrm{r}}(\mathbb{C}_+)`. -/
theorem isAnalyticSchurMultiplierUHP_iff_haagerup
    (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    IsAnalyticSchurMultiplierUHP Φ ↔
      MemHaagerupTensor uhpRadialOneSet uhpRadialOneSet (Function.curry Φ) :=
  ⟨fun hΦ ↦ (uhpRadial_backward hΦ).1,
   fun hΦ ↦ (memUHPRadialTwo_and_norm_le_of_memHaagerupTensor Subset.rfl hΦ).1⟩

/-- **Theorem 3 norm identity**:
`\|\Phi\|_{H^\infty_{\mathrm{r}}(\mathbb{C}_+) \otimes_{\mathrm{h}}
H^\infty_{\mathrm{r}}(\mathbb{C}_+)} = \|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{R}^2)} =
\|\Phi\|_{\mathfrak{M}(\mathbb{R}^2)}` for all
`\Phi \in \mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2)`. -/
theorem haagerupNorm_uhpRadial_eq
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : IsAnalyticSchurMultiplierUHP Φ) :
    haagerupNorm uhpRadialOneSet uhpRadialOneSet (Function.curry Φ) =
        discreteSchurNorm (fun x y : ℝ ↦ Φ (ofRealClosedUHP x, ofRealClosedUHP y)) ∧
      haagerupNorm uhpRadialOneSet uhpRadialOneSet (Function.curry Φ) = analyticSchurNormUHP Φ := by
  have hmem : MemHaagerupTensor uhpRadialOneSet uhpRadialOneSet (Function.curry Φ) :=
    (isAnalyticSchurMultiplierUHP_iff_haagerup Φ).mp hΦ
  have hback := (uhpRadial_backward hΦ).2
  have hdisc_le : discreteSchurNorm (uhpRealTrace Φ) ≤ analyticSchurNormUHP Φ :=
    hΦ.discreteSchur_real.2
  have hbor_le :
      analyticSchurNormUHP Φ ≤ haagerupNorm uhpRadialOneSet uhpRadialOneSet (Function.curry Φ) :=
    (memUHPRadialTwo_and_norm_le_of_memHaagerupTensor Subset.rfl hmem).2
  exact ⟨le_antisymm hback (hdisc_le.trans hbor_le),
    le_antisymm (hback.trans hdisc_le) hbor_le⟩

end Section3

end Papers.arxiv_2506_15173
