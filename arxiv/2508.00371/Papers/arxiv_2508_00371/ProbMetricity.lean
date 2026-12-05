module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bauer, Alice Le Brigant, Cy Maor,
   "A Riemannian viewpoint on the Amari-Cencov α-connections and Proudman-Johnson equations",
   arXiv:2508.00371 (v1), https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.FisherRao
public import PaperLib.Geometry.Manifold.PositiveDensity
public import Papers.arxiv_2508_00371.ProbCurvature

import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Metricity Dichotomy of the $\alpha$-Connections on $\mathrm{Prob}(M)$

Existence of positive and probability densities on compact oriented manifolds and the adapted
Riemannian metric $\tilde{G}^1$ whose Levi-Civita connection is $\overline{\nabla}^{(1)}$ on
$\mathrm{Prob}(M)$, formalized under standard Lean axioms for `arXiv:2508.00371v1`
(`alpha_v2.tex`, Section 4.1).

Main declarations:
- `exists_positiveDensity`, `exists_probabilityDensity`: existence of smooth positive and
  probability densities on any compact nonempty oriented manifold.
- `probTildeG1Metric`, `isProbRiemannianMetric_probTildeG1Metric`,
  `isProbLeviCivita_probTildeG1Metric_probAlphaConn_one`: adapted Riemannian metric $\tilde{G}^1$
  for $\alpha = 1$ with Levi-Civita connection $\overline{\nabla}^{(1)}$.
- See `Papers.arxiv_2508_00371.ProbMetricityOne` for Remark 4.3 (`probTildePhi1`,
  `probTildePhi1Equiv`, `l2Metric_probTildePhi1Deriv_eq_probTildeG1Metric`, `probExpGeodesicOne`,
  `existsUnique_probAlphaGeodesic_one_ivp`, `existsUnique_probAlphaGeodesic_one_bvp`).
- See `Papers.arxiv_2508_00371.ProbMetricityNonmetric` for Theorem 4.2
  (`alpha_nonmetric_compatible_iff`, `alpha_nonmetric_iff`, `alpha_metric_witnesses`).

Source correspondence (`arXiv:2508.00371v1`, `alpha_v2.tex`):
- `\label{thm:alpha_nonmetric}` (metric witness for $\alpha = 1$, eq. `\eqref{eq:tildeG1}`) ->
  `probTildeG1Metric`, `isProbRiemannianMetric_probTildeG1Metric`,
  `isProbLeviCivita_probTildeG1Metric_probAlphaConn_one` (Remark 4.3 in
  `Papers.arxiv_2508_00371.ProbMetricityOne`; full non-metricity dichotomy in
  `Papers.arxiv_2508_00371.ProbMetricityNonmetric`)

Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section ExistenceOfDensity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

private noncomputable def basisDetContinuousAlternatingMap
    (b : Module.Basis (Fin k) ℝ E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  let L : Fin k → E →L[ℝ] ℝ := fun i ↦ (b.coord i).toContinuousLinearMap
  let B : ℝ := ∑ i : Fin k, ‖L i‖ + 1
  AlternatingMap.mkContinuous b.det ((Nat.factorial k : ℝ) * B ^ k) fun m ↦ by
    have hL_nonneg : 0 ≤ B := by positivity
    have hcoord (i : Fin k) (v : E) : ‖b.repr v i‖ ≤ B * ‖v‖ := by
      have h1 : ‖L i v‖ ≤ ‖L i‖ * ‖v‖ := (L i).le_opNorm v
      have h2 : ‖L i‖ ≤ B :=
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (L j)) (Finset.mem_univ i)).trans
          (by linarith)
      have hlv : L i v = b.repr v i := rfl
      rw [← hlv]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
    rw [Module.Basis.det_apply, Matrix.det_apply']
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin k),
          ‖((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, b.toMatrix m (σ i) i‖
        = ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, ‖b.repr (m i) (σ i)‖ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [norm_mul, norm_prod]
          have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, one_mul]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Module.Basis.toMatrix_apply]
      _ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, (B * ‖m i‖) := by
          gcongr with σ _ i _
          exact hcoord (σ i) (m i)
      _ = ∑ _σ : Equiv.Perm (Fin k), B ^ k * ∏ i : Fin k, ‖m i‖ := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (Nat.factorial k : ℝ) * B ^ k * ∏ i : Fin k, ‖m i‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
            mul_assoc]

private lemma basisDetContinuousAlternatingMap_apply
    (b : Module.Basis (Fin k) ℝ E) (m : Fin k → E) :
    basisDetContinuousAlternatingMap b m = b.det m :=
  rfl

/-- Every compact oriented manifold admits a smooth positive top-degree density. -/
theorem exists_positiveDensity [NeZero k] [CompactSpace M] [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) : Nonempty (PositiveDensity o) := by
  classical
  have : Nonempty (Fin k) := ⟨0⟩
  have hcard : Fintype.card (Fin k) = Module.finrank ℝ E := o.card_eq
  let b₀ : Module.Basis (Fin k) ℝ E := Module.finBasisOfFinrankEq ℝ E (by simpa using hcard.symm)
  have hx_mem (x : M) : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have hloc (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ hU : U ⊆ (trivializationAt E (TangentSpace I) x).baseSet,
      ∀ y (hy : y ∈ U),
        _root_.Orientation.map (Fin k)
          ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ y (hU hy))
          (o.orientationAt y) =
        _root_.Orientation.map (Fin k)
          ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x (hx_mem x))
          (o.orientationAt x) := by
    let e := trivializationAt E (TangentSpace I) x
    have hx : x ∈ e.baseSet := hx_mem x
    have hev := TauCeti.VectorBundleOrientation.eventually_mapOrientation_eq hcard
      o.toVectorBundleOrientation e hx
    have hmem : ∀ᶠ y in 𝓝 x, y ∈ e.baseSet := e.open_baseSet.mem_nhds hx
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.eventually_nhds_iff.mp (hmem.and hev)
    refine ⟨U, hU_open, hxU, fun y hy ↦ (hU_sub y hy).1, fun y hy ↦ ?_⟩
    have h2 := (hU_sub y hy).2 (hU_sub y hy).1
    simpa only [TauCeti.Manifold.Orientation.toVectorBundleOrientation_apply,
      Bundle.Trivialization.mapOrientation_apply] using h2
  choose U hU_open hxU hU_base hU_ori using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩
  let U' : s → Set M := fun i ↦ U i.1
  have hU'_open : ∀ i : s, IsOpen (U' i) := fun i ↦ hU_open i.1
  have hcov : (univ : Set M) ⊆ ⋃ i : s, U' i := fun y _ ↦ by
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hs (mem_univ y))
    obtain ⟨hxs, hyU⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨x, hxs⟩, hyU⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ U' hU'_open
    hcov
  let b_at : M → Module.Basis (Fin k) ℝ E := fun x ↦
    b₀.adjustToOrientation (_root_.Orientation.map (Fin k)
      ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x (hx_mem x))
      (o.orientationAt x))
  let ω₀ : M → E [⋀^Fin k]→L[ℝ] ℝ := fun x ↦ basisDetContinuousAlternatingMap (b_at x)
  let φ : RoughForm I M ℝ k := fun y ↦ ∑ i : s, ρ i y •
    (ω₀ i.1).compContinuousLinearMap
      ((trivializationAt E (TangentSpace I) i.1).continuousLinearMapAt ℝ y)
  have hφ : IsSmoothForm I ∞ φ := by
    have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
    intro z w
    let ez := trivializationAt E (TangentSpace I) z
    have hfun : (fun y ↦ φ y (⇑(ez.symmL ℝ y) ∘ w)) =
        fun y ↦ ∑ i : s, ρ i y * (ω₀ i.1) (fun j ↦
          (trivializationAt E (TangentSpace I) i.1).continuousLinearMapAt ℝ y
            (ez.symmL ℝ y (w j))) := by
      ext y
      simp only [φ, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
    rw [hfun]
    refine ContMDiffAt.sum fun i _ ↦ ?_
    by_cases hz : z ∈ tsupport (ρ i)
    · have hzi : z ∈ (trivializationAt E (TangentSpace I) i.1).baseSet :=
        hU_base i.1 (hρ i hz)
      have hzz : z ∈ ez.baseSet := hx_mem z
      let ei := trivializationAt E (TangentSpace I) i.1
      have hev_eq : (fun y ↦ ρ i y * (ω₀ i.1) (fun j ↦
            ei.continuousLinearMapAt ℝ y (ez.symmL ℝ y (w j)))) =ᶠ[𝓝 z]
          fun y ↦ ρ i y * (ω₀ i.1) (fun j ↦ ez.coordChangeL ℝ ei y (w j)) := by
        have hnhds : ∀ᶠ y in 𝓝 z, y ∈ ez.baseSet ∧ y ∈ ei.baseSet :=
          Filter.inter_mem (ez.open_baseSet.mem_nhds hzz) (ei.open_baseSet.mem_nhds hzi)
        filter_upwards [hnhds] with y hy
        congr 2; ext j
        rw [Bundle.Trivialization.coordChangeL_apply' ez ei ⟨hy.1, hy.2⟩,
          Bundle.Trivialization.continuousLinearMapAt_apply,
          Bundle.Trivialization.symmL_apply ez hy.1,
          Bundle.Trivialization.coe_linearMapAt_of_mem ei hy.2]
        dsimp only
        rw [Bundle.Trivialization.mk_symm ez hy.1 (w j)]
      have hcoord : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
          (fun y ↦ (ez.coordChangeL ℝ ei y : E →L[ℝ] E)) z :=
        contMDiffAt_coordChangeL hzz hzi
      have hmap : ContMDiffAt I 𝓘(ℝ, Fin k → E) ∞
          (fun y ↦ fun j ↦ ez.coordChangeL ℝ ei y (w j)) z :=
        (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.apply ℝ E (w j)).contDiff.contMDiff
          |>.contMDiffAt.comp z hcoord
      have hω : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun y ↦ (ω₀ i.1) (fun j ↦ ez.coordChangeL ℝ ei y (w j))) z :=
        (ω₀ i.1).contDiff.contMDiff.contMDiffAt.comp z hmap
      have hρ_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ρ i y) z := (ρ i).contMDiff.contMDiffAt
      exact (hρ_at.mul hω).congr_of_eventuallyEq hev_eq
    · have hev0 : (fun y ↦ ρ i y * (ω₀ i.1) (fun j ↦
            (trivializationAt E (TangentSpace I) i.1).continuousLinearMapAt ℝ y
              (ez.symmL ℝ y (w j)))) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        have hnhds : ∀ᶠ y in 𝓝 z, y ∉ tsupport (ρ i) :=
          (isClosed_tsupport _).isOpen_compl.mem_nhds hz
        filter_upwards [hnhds] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq hev0
  let form : SmoothForm I M ℝ k := ⟨φ, hφ.mem_smoothBundleForms⟩
  refine ⟨⟨form, ?_⟩⟩
  rw [isPositiveTopForm_iff]
  intro y v hv
  have hval : (form : RoughForm I M ℝ k) y v = ∑ i : s, ρ i y * (ω₀ i.1)
      (fun j ↦ (trivializationAt E (TangentSpace I) i.1).continuousLinearMapAt ℝ y (v j)) := by
    change φ y v = _
    simp only [φ, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
  rw [hval]
  have hpos_on (i : s) (hyU : y ∈ U i.1) : 0 < (ω₀ i.1)
      (fun j ↦ (trivializationAt E (TangentSpace I) i.1).continuousLinearMapAt ℝ y (v j)) := by
    have hyb : y ∈ (trivializationAt E (TangentSpace I) i.1).baseSet := hU_base i.1 hyU
    let L := (trivializationAt E (TangentSpace I) i.1).linearEquivAt ℝ y hyb
    let vy : Module.Basis (Fin k) ℝ E := v.map L
    have hvy_ori : vy.orientation = (b_at i.1).orientation := by
      calc vy.orientation = _root_.Orientation.map (Fin k) L v.orientation :=
            Module.Basis.orientation_map v L
        _ = _root_.Orientation.map (Fin k) L (o.orientationAt y) := by rw [hv]
        _ = _root_.Orientation.map (Fin k)
            ((trivializationAt E (TangentSpace I) i.1).linearEquivAt ℝ i.1 (hx_mem i.1))
            (o.orientationAt i.1) := hU_ori i.1 y hyU
        _ = (b_at i.1).orientation := (b₀.orientation_adjustToOrientation _).symm
    have hdet_pos : 0 < (b_at i.1).det vy :=
      (Module.Basis.orientation_eq_iff_det_pos (b_at i.1) vy).mp hvy_ori.symm
    have hvy_eq : (fun j ↦ (trivializationAt E (TangentSpace I) i.1).continuousLinearMapAt ℝ y
        (v j)) = vy := by
      ext j
      change (trivializationAt E (TangentSpace I) i.1).continuousLinearMapAt ℝ y (v j) = L (v j)
      rw [← Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hyb]
      rfl
    rw [hvy_eq, show (ω₀ i.1) vy = (b_at i.1).det vy from
      basisDetContinuousAlternatingMap_apply (b_at i.1) vy]
    exact hdet_pos
  have hterm_nonneg (i : s) : 0 ≤ ρ i y * (ω₀ i.1)
      (fun j ↦ (trivializationAt E (TangentSpace I) i.1).continuousLinearMapAt ℝ y (v j)) := by
    by_cases hρ0 : ρ i y = 0
    · rw [hρ0, zero_mul]
    · exact mul_nonneg (ρ.nonneg i y)
        (hpos_on i (hρ i (subset_tsupport _ hρ0))).le
  have hsum1 : ∑ i : s, ρ i y = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ y)
  have hex : ∃ i : s, 0 < ρ i y := by
    by_contra hall
    push Not at hall
    have h0 : ∀ i : s, ρ i y = 0 := fun i ↦ le_antisymm (hall i) (ρ.nonneg i y)
    have hsum0 : ∑ i : s, ρ i y = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ ↦ hterm_nonneg i)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hpos_on i₀ (hρ i₀ (subset_tsupport _ hi₀.ne')))⟩

/-- Every compact nonempty oriented manifold admits a smooth probability density. -/
theorem exists_probabilityDensity [NeZero k] [CompactSpace M] [T2Space M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) : Nonempty (ProbabilityDensity o) :=
  let ⟨μ⟩ := exists_positiveDensity o
  ⟨μ.normalize⟩

end ExistenceOfDensity

section TildeG1Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_apply (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (SmoothForm.funSMulₗ f μ).1 x v = f x * μ.1 x v := by
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_add_apply (A B : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (A + B).1 x v = A.1 x v + B.1 x v := by
  rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_smul_apply (r : ℝ) (A : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (r • A).1 x v = r * A.1 x v := by
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_sub_apply (A B : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (A - B).1 x v = A.1 x v - B.1 x v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B, smoothForm_add_apply, smoothForm_smul_apply]
  ring

private lemma hasSmoothFormDerivAt_of_hasDensDirDerivAt [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)}
    {b : PositiveDensity o → SmoothForm I M ℝ k} {μ : PositiveDensity o}
    {a w : SmoothForm I M ℝ k} (h : HasDensDirDerivAt o b μ a w) :
    HasSmoothFormDerivAt (fun t ↦ b (densRay o μ a t)) w 0 :=
  (hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ _ _ _).mpr
    ((hasDensDirDerivAt_iff_smoothTopFormRatio o μ _ _ _ _).mp h)

/-- Adapted Riemannian metric $\tilde{G}^1_\mu(a, b) = \int_M \frac{a}{\mu}\frac{b}{\mu}\lambda -
(\int_M \frac{a}{\mu}\lambda)(\int_M \frac{b}{\mu}\lambda)$ on $\mathrm{Prob}(M)$ for
$\alpha = 1$. -/
def probTildeG1Metric [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam μ : ProbabilityDensity o) (a b : SmoothForm I M ℝ k) : ℝ :=
  let ra := smoothTopFormRatio o a μ.toPositiveDensity
  let rb := smoothTopFormRatio o b μ.toPositiveDensity
  integralTopForm o (SmoothForm.funSMulₗ (ra * rb) lam.toSmoothForm).1 -
    integralTopForm o (SmoothForm.funSMulₗ ra lam.toSmoothForm).1 *
      integralTopForm o (SmoothForm.funSMulₗ rb lam.toSmoothForm).1

theorem probTildeG1Metric_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam μ : ProbabilityDensity o) (a b : SmoothForm I M ℝ k) :
    probTildeG1Metric o lam μ a b =
      integralTopForm o (SmoothForm.funSMulₗ
        (smoothTopFormRatio o a μ.toPositiveDensity *
          smoothTopFormRatio o b μ.toPositiveDensity) lam.toSmoothForm).1 -
      integralTopForm o (SmoothForm.funSMulₗ
        (smoothTopFormRatio o a μ.toPositiveDensity) lam.toSmoothForm).1 *
      integralTopForm o (SmoothForm.funSMulₗ
        (smoothTopFormRatio o b μ.toPositiveDensity) lam.toSmoothForm).1 := (rfl)

theorem probTildeG1Metric_symm [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam μ : ProbabilityDensity o) (a b : SmoothForm I M ℝ k) :
    probTildeG1Metric o lam μ a b = probTildeG1Metric o lam μ b a := by
  simp only [probTildeG1Metric_def, mul_comm]

theorem probTildeG1Metric_add_left [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o)
    (a₁ a₂ b : SmoothForm I M ℝ k) :
    probTildeG1Metric o lam μ (a₁ + a₂) b =
      probTildeG1Metric o lam μ a₁ b + probTildeG1Metric o lam μ a₂ b := by
  simp only [probTildeG1Metric_def, smoothTopFormRatio_add, add_mul]
  have h1 : SmoothForm.funSMulₗ
      (smoothTopFormRatio o a₁ μ.toPositiveDensity * smoothTopFormRatio o b μ.toPositiveDensity +
        smoothTopFormRatio o a₂ μ.toPositiveDensity * smoothTopFormRatio o b μ.toPositiveDensity)
      lam.toSmoothForm =
      SmoothForm.funSMulₗ
        (smoothTopFormRatio o a₁ μ.toPositiveDensity * smoothTopFormRatio o b μ.toPositiveDensity)
        lam.toSmoothForm +
      SmoothForm.funSMulₗ
        (smoothTopFormRatio o a₂ μ.toPositiveDensity * smoothTopFormRatio o b μ.toPositiveDensity)
        lam.toSmoothForm := by
    ext x v; simp only [smoothForm_add_apply, funSMulₗ_apply, ContMDiffMap.coe_add, Pi.add_apply]
    ring
  have h2 : SmoothForm.funSMulₗ
      (smoothTopFormRatio o a₁ μ.toPositiveDensity + smoothTopFormRatio o a₂ μ.toPositiveDensity)
      lam.toSmoothForm =
      SmoothForm.funSMulₗ (smoothTopFormRatio o a₁ μ.toPositiveDensity) lam.toSmoothForm +
      SmoothForm.funSMulₗ (smoothTopFormRatio o a₂ μ.toPositiveDensity) lam.toSmoothForm := by
    ext x v; simp only [smoothForm_add_apply, funSMulₗ_apply, ContMDiffMap.coe_add, Pi.add_apply]
    ring
  rw [h1, h2, SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace o (SmoothForm.isSmoothForm _ |>.of_le (by simp))
      (SmoothForm.isSmoothForm _ |>.of_le (by simp)),
    integralTopForm_add_of_compactSpace o (SmoothForm.isSmoothForm _ |>.of_le (by simp))
      (SmoothForm.isSmoothForm _ |>.of_le (by simp))]
  ring

theorem probTildeG1Metric_add_right [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o)
    (a b₁ b₂ : SmoothForm I M ℝ k) :
    probTildeG1Metric o lam μ a (b₁ + b₂) =
      probTildeG1Metric o lam μ a b₁ + probTildeG1Metric o lam μ a b₂ := by
  rw [probTildeG1Metric_symm, probTildeG1Metric_add_left,
    probTildeG1Metric_symm o lam μ b₁ a, probTildeG1Metric_symm o lam μ b₂ a]

theorem probTildeG1Metric_smul_left [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o)
    (r : ℝ) (a b : SmoothForm I M ℝ k) :
    probTildeG1Metric o lam μ (r • a) b = r * probTildeG1Metric o lam μ a b := by
  simp only [probTildeG1Metric_def, smoothTopFormRatio_smul]
  have h1 : SmoothForm.funSMulₗ
      ((r • smoothTopFormRatio o a μ.toPositiveDensity) *
        smoothTopFormRatio o b μ.toPositiveDensity) lam.toSmoothForm =
      r • SmoothForm.funSMulₗ
        (smoothTopFormRatio o a μ.toPositiveDensity * smoothTopFormRatio o b μ.toPositiveDensity)
        lam.toSmoothForm := by
    ext x v
    simp only [smoothForm_smul_apply, funSMulₗ_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul,
      Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : SmoothForm.funSMulₗ (r • smoothTopFormRatio o a μ.toPositiveDensity)
      lam.toSmoothForm =
      r • SmoothForm.funSMulₗ (smoothTopFormRatio o a μ.toPositiveDensity) lam.toSmoothForm := by
    ext x v
    simp only [smoothForm_smul_apply, funSMulₗ_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [h1, h2, SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm, integralTopForm_smul,
    integralTopForm_smul]
  ring

theorem probTildeG1Metric_smul_right [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o)
    (r : ℝ) (a b : SmoothForm I M ℝ k) :
    probTildeG1Metric o lam μ a (r • b) = r * probTildeG1Metric o lam μ a b := by
  rw [probTildeG1Metric_symm, probTildeG1Metric_smul_left, probTildeG1Metric_symm]

@[simp, grind =]
theorem probTildeG1Metric_toSmoothForm_left [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o)
    (b : SmoothForm I M ℝ k) :
    probTildeG1Metric o lam μ μ.toSmoothForm b = 0 := by
  rw [probTildeG1Metric_def, smoothTopFormRatio_self]
  have h1 : SmoothForm.funSMulₗ (1 * smoothTopFormRatio o b μ.toPositiveDensity)
      lam.toSmoothForm =
      SmoothForm.funSMulₗ (smoothTopFormRatio o b μ.toPositiveDensity) lam.toSmoothForm := by
    ext x v; rw [funSMulₗ_apply, funSMulₗ_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_one,
      Pi.mul_apply, Pi.one_apply, one_mul]
  have h2 : SmoothForm.funSMulₗ (1 : C^∞⟮I, M; ℝ⟯) lam.toSmoothForm = lam.toSmoothForm := by
    ext x v; rw [funSMulₗ_apply, ContMDiffMap.coe_one, Pi.one_apply, one_mul]
  rw [h1, h2, lam.integral_eq_one, one_mul, sub_self]

@[simp, grind =]
theorem probTildeG1Metric_toSmoothForm_right [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) :
    probTildeG1Metric o lam μ a μ.toSmoothForm = 0 := by
  rw [probTildeG1Metric_symm, probTildeG1Metric_toSmoothForm_left]

/-- Variance representation of $\tilde{G}^1_\mu(a, a)$ with respect to the probability measure
$\lambda$. -/
theorem probTildeG1Metric_eq_variance [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) :
    let m := integralTopForm o (SmoothForm.funSMulₗ
      (smoothTopFormRatio o a μ.toPositiveDensity) lam.toSmoothForm).1
    let d := smoothTopFormRatio o a μ.toPositiveDensity - m • (1 : C^∞⟮I, M; ℝ⟯)
    probTildeG1Metric o lam μ a a =
      integralTopForm o (SmoothForm.funSMulₗ (d * d) lam.toSmoothForm).1 := by
  intro m d
  rw [probTildeG1Metric_def]
  let f := SmoothForm.funSMulₗ
    (smoothTopFormRatio o a μ.toPositiveDensity * smoothTopFormRatio o a μ.toPositiveDensity)
    lam.toSmoothForm
  let g := (-2 * m) • SmoothForm.funSMulₗ
    (smoothTopFormRatio o a μ.toPositiveDensity) lam.toSmoothForm
  let h := (m ^ 2) • lam.toSmoothForm
  have hsplit : SmoothForm.funSMulₗ (d * d) lam.toSmoothForm = f + g + h := by
    ext x v
    simp only [d, f, g, h, smoothForm_add_apply, smoothForm_smul_apply, funSMulₗ_apply,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_one,
      Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    ring
  rw [hsplit, SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace o ((f + g).isSmoothForm.of_le (by simp))
      (h.isSmoothForm.of_le (by simp)),
    SmoothForm.add_toRoughForm,
    integralTopForm_add_of_compactSpace o (f.isSmoothForm.of_le (by simp))
      (g.isSmoothForm.of_le (by simp)),
    SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm,
    integralTopForm_smul, integralTopForm_smul, lam.integral_eq_one]
  change integralTopForm o f.1 - m * m = integralTopForm o f.1 + (-2 * m) * m + m ^ 2 * 1
  ring

theorem probTildeG1Metric_self_pos [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o)
    {a : SmoothForm I M ℝ k} (ha : IsProbTangent o a) (hne : a ≠ 0) :
    0 < probTildeG1Metric o lam μ a a := by
  rw [probTildeG1Metric_eq_variance]
  set m := integralTopForm o (SmoothForm.funSMulₗ
    (smoothTopFormRatio o a μ.toPositiveDensity) lam.toSmoothForm).1
  set d : C^∞⟮I, M; ℝ⟯ := smoothTopFormRatio o a μ.toPositiveDensity - m • (1 : C^∞⟮I, M; ℝ⟯)
  have hnn : ∀ x, 0 ≤ (d * d) x := fun x ↦ by
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply]
    exact mul_self_nonneg (d x)
  have hex : ∃ x₀ : M, 0 < (d * d) x₀ := by
    by_contra hall
    push Not at hall
    have hd0 : ∀ x, d x = 0 := fun x ↦ mul_self_eq_zero.mp (le_antisymm (hall x) (hnn x))
    have hra : ∀ x, smoothTopFormRatio o a μ.toPositiveDensity x = m := fun x ↦ by
      have hx := hd0 x
      simp only [d, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_one,
        Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sub_eq_zero] at hx
      exact hx
    have ha_eq : a = m • μ.toSmoothForm := by
      ext x v
      have h := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o a μ.toPositiveDensity x) v
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h
      rw [hra x] at h
      rw [smoothForm_smul_apply, ← h]
    have hm0 : m = 0 := by
      have ht := (isProbTangent_iff o a).mp ha
      rw [ha_eq, SmoothForm.smul_toRoughForm, integralTopForm_smul, μ.integral_eq_one, mul_one]
        at ht
      exact ht
    rw [hm0, zero_smul] at ha_eq
    exact hne ha_eq
  obtain ⟨x₀, hx₀⟩ := hex
  exact integralTopForm_funSMulₗ_pos lam.isPositive hnn hx₀

/-- `probTildeG1Metric o lam` is a smooth Riemannian metric on $\mathrm{Prob}(M)$. -/
theorem isProbRiemannianMetric_probTildeG1Metric [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o) :
    IsProbRiemannianMetric o (probTildeG1Metric o lam) where
  symm μ := probTildeG1Metric_symm o lam μ
  add_left μ := probTildeG1Metric_add_left o lam μ
  smul_left μ := probTildeG1Metric_smul_left o lam μ
  pos_def μ _ ha hne := probTildeG1Metric_self_pos o lam μ ha hne
  contDiffAt_plane μ a b ha hb u v hu hv := by
    let P : ℝ × ℝ → ProbabilityDensity o := fun p ↦ probPlane o μ a b ha hb p.1 p.2
    have hP : IsSmoothDensFamilyAt o (fun p ↦ (P p).toPositiveDensity) (0, 0) :=
      isSmoothDensFamilyAt_probPlane o μ a b ha hb
    have hu_fam : IsSmoothFormFamilyAt o (fun p ↦ u (P p)) (0, 0) := by
      have heq : (fun p ↦ u (P p)) = fun p ↦ u (P p).toPositiveDensity.normalize := by
        ext p x w; rw [ProbabilityDensity.normalize_toPositiveDensity]
      rw [heq]
      exact hu.smooth_normalize.smooth_comp _ (0, 0) hP
    have hv_fam : IsSmoothFormFamilyAt o (fun p ↦ v (P p)) (0, 0) := by
      have heq : (fun p ↦ v (P p)) = fun p ↦ v (P p).toPositiveDensity.normalize := by
        ext p x w; rw [ProbabilityDensity.normalize_toPositiveDensity]
      rw [heq]
      exact hv.smooth_normalize.smooth_comp _ (0, 0) hP
    let ru : ℝ × ℝ → SmoothForm I M ℝ k :=
      fun p ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (u (P p)) (P p).toPositiveDensity)
        lam.toSmoothForm
    let rv : ℝ × ℝ → SmoothForm I M ℝ k :=
      fun p ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (v (P p)) (P p).toPositiveDensity)
        lam.toSmoothForm
    let ruv : ℝ × ℝ → SmoothForm I M ℝ k :=
      fun p ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (u (P p)) (P p).toPositiveDensity)
        (SmoothForm.funSMulₗ (smoothTopFormRatio o (v (P p)) (P p).toPositiveDensity)
          lam.toSmoothForm)
    have hru_fam : IsSmoothFormFamilyAt o ru (0, 0) :=
      hu_fam.funSMulₗ_ratio_mul
        (isSmoothFormFamilyAt_const o lam.toPositiveDensity lam.toSmoothForm (0, 0)) hP
    have hrv_fam : IsSmoothFormFamilyAt o rv (0, 0) :=
      hv_fam.funSMulₗ_ratio_mul
        (isSmoothFormFamilyAt_const o lam.toPositiveDensity lam.toSmoothForm (0, 0)) hP
    have hruv_fam : IsSmoothFormFamilyAt o ruv (0, 0) :=
      hu_fam.funSMulₗ_ratio_mul hrv_fam hP
    have heq : (fun p ↦ probTildeG1Metric o lam (P p) (u (P p)) (v (P p))) =
        fun p ↦ integralTopForm o (ruv p).1 -
          integralTopForm o (ru p).1 * integralTopForm o (rv p).1 := by
      ext p
      rw [probTildeG1Metric_def]
      congr 2
      congr 1; ext x w
      simp only [ruv, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
      ring
    rw [heq]
    exact hruv_fam.contDiffAt_integralTopForm.sub
      (hru_fam.contDiffAt_integralTopForm.mul hrv_fam.contDiffAt_integralTopForm)

private lemma hasDerivAt_ratio_at_prob [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    {μ : ℝ → ProbabilityDensity o} {A : ℝ → SmoothForm I M ℝ k}
    {μ' A' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hμ : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) μ' t₀)
    (hA : HasSmoothFormDerivAt A A' t₀) (x : M) :
    HasDerivAt (fun t ↦ smoothTopFormRatio o (A t) (μ t).toPositiveDensity x)
      (smoothTopFormRatio o A' (μ t₀).toPositiveDensity x -
        smoothTopFormRatio o (A t₀) (μ t₀).toPositiveDensity x *
          smoothTopFormRatio o μ' (μ t₀).toPositiveDensity x) t₀ := by
  let μ₀ := (μ t₀).toPositiveDensity
  rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀] at hμ hA
  have heq (t : ℝ) : smoothTopFormRatio o (A t) (μ t).toPositiveDensity x =
      smoothTopFormRatio o (A t) μ₀ x / smoothTopFormRatio o (μ t).toSmoothForm μ₀ x :=
    smoothTopFormRatio_eq_div o (A t) (μ t).toPositiveDensity μ₀ x
  simp_rw [heq]
  have hm₀ : smoothTopFormRatio o (μ t₀).toSmoothForm μ₀ x = 1 := by
    simp [μ₀, smoothTopFormRatio_self]
  have hd := (hA x).div (hμ x) (by simp [hm₀])
  refine hd.congr_deriv ?_
  simp only [hm₀, div_one]
  ring

private lemma hasSmoothFormDerivAt_ratio_lam [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o)
    {μ : ℝ → ProbabilityDensity o} {A : ℝ → SmoothForm I M ℝ k}
    {μ' A' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hμ : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) μ' t₀)
    (hA : HasSmoothFormDerivAt A A' t₀) :
    HasSmoothFormDerivAt
      (fun t ↦ SmoothForm.funSMulₗ (smoothTopFormRatio o (A t) (μ t).toPositiveDensity)
        lam.toSmoothForm)
      (SmoothForm.funSMulₗ (smoothTopFormRatio o A' (μ t₀).toPositiveDensity) lam.toSmoothForm -
        SmoothForm.funSMulₗ
          (smoothTopFormRatio o (A t₀) (μ t₀).toPositiveDensity *
            smoothTopFormRatio o μ' (μ t₀).toPositiveDensity) lam.toSmoothForm) t₀ := by
  rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam.toPositiveDensity]
  intro x
  simp_rw [smoothTopFormRatio_funSMulₗ]
  rw [smoothTopFormRatio_sub, smoothTopFormRatio_funSMulₗ, smoothTopFormRatio_funSMulₗ]
  exact hasDerivAt_ratio_at_prob o hμ hA x

private lemma hasSmoothFormDerivAt_ratio_mul_lam [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o)
    {μ : ℝ → ProbabilityDensity o} {A B : ℝ → SmoothForm I M ℝ k}
    {μ' A' B' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hμ : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) μ' t₀)
    (hA : HasSmoothFormDerivAt A A' t₀) (hB : HasSmoothFormDerivAt B B' t₀) :
    HasSmoothFormDerivAt
      (fun t ↦ SmoothForm.funSMulₗ
        (smoothTopFormRatio o (A t) (μ t).toPositiveDensity *
          smoothTopFormRatio o (B t) (μ t).toPositiveDensity) lam.toSmoothForm)
      (SmoothForm.funSMulₗ
          (smoothTopFormRatio o A' (μ t₀).toPositiveDensity *
            smoothTopFormRatio o (B t₀) (μ t₀).toPositiveDensity) lam.toSmoothForm +
        SmoothForm.funSMulₗ
          (smoothTopFormRatio o (A t₀) (μ t₀).toPositiveDensity *
            smoothTopFormRatio o B' (μ t₀).toPositiveDensity) lam.toSmoothForm -
        SmoothForm.funSMulₗ
          (smoothTopFormRatio o (SmoothForm.funSMulₗ
              (smoothTopFormRatio o μ' (μ t₀).toPositiveDensity) (A t₀)) (μ t₀).toPositiveDensity *
            smoothTopFormRatio o (B t₀) (μ t₀).toPositiveDensity) lam.toSmoothForm -
        SmoothForm.funSMulₗ
          (smoothTopFormRatio o (A t₀) (μ t₀).toPositiveDensity *
            smoothTopFormRatio o (SmoothForm.funSMulₗ
              (smoothTopFormRatio o μ' (μ t₀).toPositiveDensity) (B t₀)) (μ t₀).toPositiveDensity)
          lam.toSmoothForm)
      t₀ := by
  rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam.toPositiveDensity]
  intro x
  simp_rw [smoothTopFormRatio_funSMulₗ, ContMDiffMap.coe_mul, Pi.mul_apply]
  have hd := (hasDerivAt_ratio_at_prob o hμ hA x).mul (hasDerivAt_ratio_at_prob o hμ hB x)
  refine hd.congr_deriv ?_
  simp only [smoothTopFormRatio_sub, smoothTopFormRatio_add, smoothTopFormRatio_funSMulₗ_left,
    smoothTopFormRatio_self, ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_one, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.one_apply]
  ring

/-- Time derivative of $\tilde{G}^1$ along smooth probability-density and form curves. -/
theorem hasDerivAt_probTildeG1Metric [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o)
    {μ : ℝ → ProbabilityDensity o} {A B : ℝ → SmoothForm I M ℝ k}
    {μ' A' B' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hμ_fam : IsSmoothDensFamilyAt o (fun t ↦ (μ t).toPositiveDensity) t₀)
    (hA_fam : IsSmoothFormFamilyAt o A t₀) (hB_fam : IsSmoothFormFamilyAt o B t₀)
    (hμ : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) μ' t₀)
    (hA : HasSmoothFormDerivAt A A' t₀) (hB : HasSmoothFormDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ probTildeG1Metric o lam (μ t) (A t) (B t))
      (probTildeG1Metric o lam (μ t₀) A' (B t₀) + probTildeG1Metric o lam (μ t₀) (A t₀) B' -
        probTildeG1Metric o lam (μ t₀)
          (SmoothForm.funSMulₗ (smoothTopFormRatio o μ' (μ t₀).toPositiveDensity) (A t₀))
          (B t₀) -
        probTildeG1Metric o lam (μ t₀) (A t₀)
          (SmoothForm.funSMulₗ (smoothTopFormRatio o μ' (μ t₀).toPositiveDensity) (B t₀)))
      t₀ := by
  have hlam_fam : IsSmoothFormFamilyAt o (fun _ : ℝ ↦ lam.toSmoothForm) t₀ :=
    isSmoothFormFamilyAt_const o lam.toPositiveDensity lam.toSmoothForm t₀
  let I1 : ℝ → SmoothForm I M ℝ k := fun t ↦
    SmoothForm.funSMulₗ (smoothTopFormRatio o (A t) (μ t).toPositiveDensity) lam.toSmoothForm
  let I2 : ℝ → SmoothForm I M ℝ k := fun t ↦
    SmoothForm.funSMulₗ (smoothTopFormRatio o (B t) (μ t).toPositiveDensity) lam.toSmoothForm
  let I12 : ℝ → SmoothForm I M ℝ k := fun t ↦
    SmoothForm.funSMulₗ (smoothTopFormRatio o (A t) (μ t).toPositiveDensity *
      smoothTopFormRatio o (B t) (μ t).toPositiveDensity) lam.toSmoothForm
  have hI1_fam : IsSmoothFormFamilyAt o I1 t₀ := hA_fam.funSMulₗ_ratio_mul hlam_fam hμ_fam
  have hI2_fam : IsSmoothFormFamilyAt o I2 t₀ := hB_fam.funSMulₗ_ratio_mul hlam_fam hμ_fam
  have hI12_fam : IsSmoothFormFamilyAt o I12 t₀ :=
    (hA_fam.funSMulₗ_ratio_mul hI2_fam hμ_fam).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        ext x v
        simp only [I2, I12, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
        ring)
  have hd1 := hasDerivAt_integralTopForm_of_hasSmoothFormDerivAt hI1_fam
    (hasSmoothFormDerivAt_ratio_lam o lam hμ hA)
  have hd2 := hasDerivAt_integralTopForm_of_hasSmoothFormDerivAt hI2_fam
    (hasSmoothFormDerivAt_ratio_lam o lam hμ hB)
  have hd12 := hasDerivAt_integralTopForm_of_hasSmoothFormDerivAt hI12_fam
    (hasSmoothFormDerivAt_ratio_mul_lam o lam hμ hA hB)
  have heq : (fun t ↦ probTildeG1Metric o lam (μ t) (A t) (B t)) =
      fun t ↦ integralTopForm o (I12 t).1 -
        integralTopForm o (I1 t).1 * integralTopForm o (I2 t).1 := rfl
  rw [heq]
  refine (hd12.sub (hd1.mul hd2)).congr_deriv ?_
  have hint_sub (P Q : SmoothForm I M ℝ k) :
      integralTopForm o (P - Q).1 = integralTopForm o P.1 - integralTopForm o Q.1 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ Q, SmoothForm.add_toRoughForm,
      integralTopForm_add_of_compactSpace o (P.isSmoothForm.of_le (by simp))
        (((-1 : ℝ) • Q).isSmoothForm.of_le (by simp)),
      SmoothForm.smul_toRoughForm, integralTopForm_smul]
    ring
  have hint_add (P Q : SmoothForm I M ℝ k) :
      integralTopForm o (P + Q).1 = integralTopForm o P.1 + integralTopForm o Q.1 :=
    integralTopForm_add_of_compactSpace o (P.isSmoothForm.of_le (by simp))
      (Q.isSmoothForm.of_le (by simp))
  have hsplit1 : SmoothForm.funSMulₗ
      (smoothTopFormRatio o (A t₀) (μ t₀).toPositiveDensity *
        smoothTopFormRatio o μ' (μ t₀).toPositiveDensity) lam.toSmoothForm =
      SmoothForm.funSMulₗ
        (smoothTopFormRatio o (SmoothForm.funSMulₗ
          (smoothTopFormRatio o μ' (μ t₀).toPositiveDensity) (A t₀)) (μ t₀).toPositiveDensity)
        lam.toSmoothForm := by
    ext x v
    simp only [funSMulₗ_apply, smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul, Pi.mul_apply]
    ring
  have hsplit2 : SmoothForm.funSMulₗ
      (smoothTopFormRatio o (B t₀) (μ t₀).toPositiveDensity *
        smoothTopFormRatio o μ' (μ t₀).toPositiveDensity) lam.toSmoothForm =
      SmoothForm.funSMulₗ
        (smoothTopFormRatio o (SmoothForm.funSMulₗ
          (smoothTopFormRatio o μ' (μ t₀).toPositiveDensity) (B t₀)) (μ t₀).toPositiveDensity)
        lam.toSmoothForm := by
    ext x v
    simp only [funSMulₗ_apply, smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul, Pi.mul_apply]
    ring
  rw [hint_sub, hint_sub, hint_sub, hint_sub, hint_add, hsplit1, hsplit2]
  simp only [probTildeG1Metric_def, I1, I2]
  ring

/-- The $1$-connection $\overline{\nabla}^{(1)}$ on $\mathrm{Prob}(M)$ is the Levi-Civita
connection of $\tilde{G}^1$. -/
theorem isProbLeviCivita_probTildeG1Metric_probAlphaConn_one [NeZero k] [CompactSpace M]
    [Nonempty M] (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o) :
    IsProbLeviCivita o (probTildeG1Metric o lam) (probAlphaConn o 1) := by
  rw [isProbLeviCivita_def, isProbMetricCompatible_def]
  refine ⟨fun _ _ ha hb μ ↦ isProbTangent_probAlphaConn o 1 ha.isProbTangent hb μ,
    isProbTorsionFree_probAlphaConn o 1, fun a b c ha hb hc μ ↦ ?_⟩
  have hray : IsSmoothDensFamilyAt o
      (fun t ↦ (probRay o μ (a μ) (ha.isProbTangent μ) t).toPositiveDensity) 0 :=
    isSmoothDensFamilyAt_probRay o μ (a μ) (ha.isProbTangent μ)
  have hray_norm : ∀ t, (densRay o μ.toPositiveDensity (a μ) t).normalize =
      probRay o μ (a μ) (ha.isProbTangent μ) t :=
    normalize_densRay_prob o μ (a μ) (ha.isProbTangent μ)
  have hray_dens : IsSmoothDensFamilyAt o (densRay o μ.toPositiveDensity (a μ)) 0 :=
    (isSmoothDensFamilyAt_def o _ 0).mpr (isSmoothFormFamilyAt_densRay o μ.toPositiveDensity (a μ))
  have hb_fam : IsSmoothFormFamilyAt o
      (fun t ↦ b (probRay o μ (a μ) (ha.isProbTangent μ) t)) 0 := by
    have heq : (fun t ↦ b (probRay o μ (a μ) (ha.isProbTangent μ) t)) =
        fun t ↦ b (densRay o μ.toPositiveDensity (a μ) t).normalize := by
      ext t x v; rw [hray_norm]
    rw [heq]
    exact hb.smooth_normalize.smooth_comp _ 0 hray_dens
  have hc_fam : IsSmoothFormFamilyAt o
      (fun t ↦ c (probRay o μ (a μ) (ha.isProbTangent μ) t)) 0 := by
    have heq : (fun t ↦ c (probRay o μ (a μ) (ha.isProbTangent μ) t)) =
        fun t ↦ c (densRay o μ.toPositiveDensity (a μ) t).normalize := by
      ext t x v; rw [hray_norm]
    rw [heq]
    exact hc.smooth_normalize.smooth_comp _ 0 hray_dens
  have hμ_d : HasSmoothFormDerivAt
      (fun t ↦ (probRay o μ (a μ) (ha.isProbTangent μ) t).toPositiveDensity.toSmoothForm)
      (a μ) 0 := by
    have heq : (fun t ↦ (probRay o μ (a μ) (ha.isProbTangent μ) t).toPositiveDensity.toSmoothForm) =
        fun t ↦ (densRay o μ.toPositiveDensity (a μ) t).toSmoothForm := by
      ext t x v; rw [toPositiveDensity_probRay]
    rw [heq]
    exact hasSmoothFormDerivAt_of_hasDensDirDerivAt
      (hasDensDirDerivAt_toSmoothForm o μ.toPositiveDensity (a μ))
  have hb_d : HasSmoothFormDerivAt (fun t ↦ b (probRay o μ (a μ) (ha.isProbTangent μ) t))
      (probDirDeriv o b μ (a μ) (ha.isProbTangent μ)) 0 :=
    (hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ.toPositiveDensity _ _ _).mpr
      ((hasProbDirDerivAt_iff_smoothTopFormRatio o μ.toPositiveDensity b μ (a μ)
        (ha.isProbTangent μ) _).mp (hb.hasProbDirDerivAt μ (a μ) (ha.isProbTangent μ)))
  have hc_d : HasSmoothFormDerivAt (fun t ↦ c (probRay o μ (a μ) (ha.isProbTangent μ) t))
      (probDirDeriv o c μ (a μ) (ha.isProbTangent μ)) 0 :=
    (hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ.toPositiveDensity _ _ _).mpr
      ((hasProbDirDerivAt_iff_smoothTopFormRatio o μ.toPositiveDensity c μ (a μ)
        (ha.isProbTangent μ) _).mp (hc.hasProbDirDerivAt μ (a μ) (ha.isProbTangent μ)))
  have hd := hasDerivAt_probTildeG1Metric o lam hray hb_fam hc_fam hμ_d hb_d hc_d
  refine hd.congr_deriv ?_
  rw [probRay_zero, probAlphaConn_def, probAlphaConn_def]
  have h1 : (1 + (1 : ℝ)) / 2 = 1 := by ring
  rw [h1, one_smul, one_smul]
  have hneg (X Y : SmoothForm I M ℝ k) :
      probTildeG1Metric o lam μ (-X) Y = -probTildeG1Metric o lam μ X Y := by
    rw [← neg_one_smul ℝ X, probTildeG1Metric_smul_left, neg_one_mul]
  have hneg_r (X Y : SmoothForm I M ℝ k) :
      probTildeG1Metric o lam μ X (-Y) = -probTildeG1Metric o lam μ X Y := by
    rw [probTildeG1Metric_symm, hneg, probTildeG1Metric_symm]
  simp_rw [sub_eq_add_neg]
  rw [probTildeG1Metric_add_left, probTildeG1Metric_add_right, hneg, hneg_r,
    probTildeG1Metric_add_left, probTildeG1Metric_add_right, hneg, hneg_r,
    probTildeG1Metric_smul_left, probTildeG1Metric_smul_right,
    probTildeG1Metric_toSmoothForm_left, probTildeG1Metric_toSmoothForm_right]
  ring

end TildeG1Metric

end Papers.arxiv_2508_00371
