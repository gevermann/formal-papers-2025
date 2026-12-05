module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krisanu Sarkar, "Learning Beyond Euclid:
   Curvature-Adaptive Generalization for Neural Networks on Manifolds", arXiv:2507.02999 (v1),
   https://arxiv.org/abs/2507.02999. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.FlatTorus
public import Papers.arxiv_2507_02999.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Sphere.Connected

import PaperLib.Geometry.Riemannian.AsymptoticVolume
import PaperLib.Probability.EmpiricalProcess.LipschitzCovering
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

/-!
# Genuine-Carrier Counterexamples for Statement Discrepancies (`arXiv:2507.02999v1`)

Constructs domain-authentic counterexamples on compact smooth boundaryless two-dimensional
Riemannian manifolds — the round unit two-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`
(constant sectional curvature `+1`) and the compact flat two-torus
`TauCeti.WithMetric (UnitAddTorus.flatMetric 2)` (constant sectional curvature `0`, total volume
`1`) — satisfying all Section 3.1 standing assumptions of `arXiv:2507.02999v1` while avoiding
all Mathlib totalized junk-value regimes (`Real.log` on `(0, ∞)`, finite covering numbers before
`ENat.toNat`, integrable losses and entropy integrands):

1. **Large-$\varepsilon$ sign reversal without $\varepsilon \le 4 B$**: when
   $0 < 4 B < \varepsilon < \mathrm{inj}(\mathcal{M}) / (2 L)$ on `S²`, $\{0\}$ is a uniform
   $\varepsilon$-net for $\mathrm{Lip}_L^B(S^2)$, giving
   $\log N_\infty(\varepsilon, \mathcal{F}) = 0$, whereas $N(S^2, \varepsilon / (2 L), d_g) \ge 1$
   and $\log(4 B / \varepsilon) < 0$.
2. **Missing exponential on the manifold covering factor**: on the flat $2$-torus, Kolmogorov
   metric entropy grows as $\Omega(\varepsilon^{-2})$, exceeding the polylogarithmic expression
   $[d \log(2 L / \varepsilon) + c \sqrt{|\kappa_{\max}|} (\varepsilon / L) +
   \log(\mathrm{Vol}(\mathcal{M}) / \omega_d)] \log(4 B / \varepsilon)$ for all $c \in \mathbb{R}$.
3. **Two-dimensional Dudley integral scaling**: at $\alpha = n^{-1/2}$ on the flat $2$-torus
   ($d = 2, \kappa_{\max} = 0, L = B = 1$), `dudleyObjective` grows as
   $\Omega(\log n / \sqrt{n})$, strictly faster than
   `rademacherRateTerm 2 0 1 n` $= \sqrt{\log n} / \sqrt{n}$.
4. **Unscaled confidence term for unbounded-range $L_\ell$-Lipschitz losses**: on `S²` with
   $L = B = 1$ and linear loss $\ell(t) = 100 t$ ($L_\ell = 100$), the high-probability event
   bounded by $2 L_\ell \mathrm{Rad}_n(\mathcal{F}) + 3 B \sqrt{\log(2 / \delta) / (2 n)}$ fails
   with probability exceeding $\delta$.
5. **Appendix Step 3 confidence-term numerical bound (`main.tex:606`)**: $3 / \sqrt{2} > 2.12$ and
   $\log(2 / \delta) > \log(1 / \delta)$ for all $\delta \in (0, 1)$, so
   $3 B \sqrt{\log(2 / \delta) / (2 n)} \le 2.12 B \sqrt{\log(1 / \delta) / n}$ fails for every
   $B > 0$, $n \ge 1$, and $\delta \in (0, 1)$; the corrected constant for $\delta \in (0, 1 / 2]$
   is $3 B \sqrt{\log(1 / \delta) / n}$.

## Main declarations (in `Papers.«arxiv-2507.02999»`)

- `counterexample_thm_function_covering_large_eps`
- `counterexample_combined_covering_missing_exp`
- `counterexample_dudley_integral_dim_two_not_sqrt_log`
- `counterexample_corollary_generalization_unscaled_confidence`
- `counterexample_appendix_corollary_confidence_step`

## Source correspondence

- `main.tex` (`arXiv:2507.02999v1`):
  - `\label{thm:function_covering}` (`main.tex:107–113, 400–404`):
    `counterexample_thm_function_covering_large_eps`.
  - Section 3.2 combined covering display (`main.tex:117`):
    `counterexample_combined_covering_missing_exp`.
  - `\label{thm:rademacher}` (`main.tex:128–134, 497–560`):
    `counterexample_dudley_integral_dim_two_not_sqrt_log`.
  - Section 3.3 generalization corollary (`main.tex:137–141, 572–576`):
    `counterexample_corollary_generalization_unscaled_confidence`.
  - Appendix Step 3 confidence bound (`main.tex:606`):
    `counterexample_appendix_corollary_confidence_step`.

## Formalization notes

Documents and verifies the five statement discrepancies catalogued in
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_02999

open Asymptotics Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module
  ProbabilityTheory Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace
  TauCeti Topology

/-! ### 1. Compact Covering Helpers and Large-$\varepsilon$ Function Covering Counterexample -/

section LargeEpsFunctionCovering

private lemma exists_finset_isCover_univ_of_compact {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Finset X, Metric.IsCover (Real.toNNReal δ) (univ : Set X) (C : Set X) := by
  obtain ⟨C, -, hcov⟩ := isCompact_univ.elim_nhds_subcover (fun x : X ↦ Metric.ball x δ)
    fun x _ ↦ Metric.ball_mem_nhds x hδ
  refine ⟨C, fun y hy ↦ ?_⟩
  obtain ⟨x, hxC, hyx⟩ := mem_iUnion₂.mp (hcov hy)
  refine ⟨x, Finset.mem_coe.mpr hxC, ?_⟩
  change edist y x ≤ (Real.toNNReal δ : ℝ≥0∞)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal δ hδ.le]
  exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hyx).le

private lemma coveringNumber_univ_lt_top_of_compact {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {δ : ℝ} (hδ : 0 < δ) :
    Metric.coveringNumber (Real.toNNReal δ) (univ : Set X) < ⊤ := by
  obtain ⟨C, hC⟩ := exists_finset_isCover_univ_of_compact (X := X) hδ
  refine (hC.coveringNumber_le_encard (subset_univ _)).trans_lt ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact ENat.natCast_lt_top C.card

private lemma hasSectionalCurvatureBounds_unitTwoSphere :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    HasSectionalCurvatureBounds (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1 1 := by
  intro _
  rw [hasSectionalCurvatureBounds_iff]
  intro x u w hli
  rw [((TauCeti.hasConstantSectionalCurvature_sphere
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).hasSectionalCurvatureAt x).sectionalCurvature_eq
    u w hli]
  exact ⟨le_rfl, le_rfl⟩

/-- On the round unit $2$-sphere $S^2$ equipped with its canonical Riemannian distance, all
Section 3.1 standing hypotheses hold with constant sectional curvature $+1$, yet there exist
$L > 0$, $B > 0$, and $\varepsilon > 0$ satisfying
$\varepsilon < \mathrm{inj}(S^2) / (2 L)$ and $4 B / \varepsilon = 4 / 5 > 0$ for which
$N(S^2, \varepsilon / (2 L), d_g) \cdot \log(4 B / \varepsilon) <
\log N_\infty(\varepsilon, \mathrm{Lip}_L^B(S^2))$, showing that the upper bound requires
$\varepsilon \le 4 B$. -/
theorem counterexample_thm_function_covering_large_eps :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let _ : ConnectedSpace S2 := TauCeti.connectedSpace_euclideanSphere (by omega : 1 < 2 + 1)
    let ms : MetricSpace S2 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      CompactSpace S2 ∧ Nonempty S2 ∧
      @IsRiemannianManifold _ _ _ _ _ (𝓡 2) S2 _ ms.toPseudoEMetricSpace _ _ ∧
      HasSectionalCurvatureBounds (𝓡 2) S2 1 1 ∧
      0 < @injectivityRadius _ _ _ _ _ _ (𝓡 2) S2 ms _ _ _ _ ∧
      TauCeti.riemannianVolume (𝓡 2) S2 univ < ⊤ ∧
      0 < TauCeti.riemannianTotalVolume (𝓡 2) S2 ∧
      (∃ μ : Measure S2, IsProbabilityMeasure μ) ∧
      ∃ L B ε : ℝ,
        let ℱ := @Metric.lipschitzBoundedBySet S2 ms.toPseudoMetricSpace L B
        0 < L ∧ 0 < B ∧ 0 < ε ∧ ℱ.Nonempty ∧
          ENNReal.ofReal ε <
            @injectivityRadius _ _ _ _ _ _ (𝓡 2) S2 ms _ _ _ _ / ENNReal.ofReal (2 * L) ∧
          supCoveringNumber univ ε ℱ = 1 ∧
          (supCoveringNumber univ ε ℱ).toNat = 1 ∧
          @Metric.coveringNumber S2 ms.toPseudoEMetricSpace (Real.toNNReal (ε / (2 * L)))
              (univ : Set S2) < ⊤ ∧
          1 ≤ (@Metric.coveringNumber S2 ms.toPseudoEMetricSpace (Real.toNNReal (ε / (2 * L)))
              (univ : Set S2)).toNat ∧
          4 * B / ε = 4 / 5 ∧
          ((@Metric.coveringNumber S2 ms.toPseudoEMetricSpace (Real.toNNReal (ε / (2 * L)))
              (univ : Set S2)).toNat : ℝ) * Real.log (4 * B / ε) <
            Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ) := by
  intro _ S2 _ ms
  have hriem : @IsRiemannianManifold _ _ _ _ _ (𝓡 2) S2 _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 2) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  obtain ⟨hinj_pos, hvol_fin, hvol_pos⟩ := @compact_manifold_setup_properties _ _ _ _ _ _
    (𝓡 2) inferInstance S2 ms inferInstance inferInstance _ _ _ _ hriem _ _ _
  obtain ⟨p₀⟩ := (inferInstance : Nonempty S2)
  obtain ⟨r, -, hr_pos_enn, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hinj_pos
  have hr_pos : 0 < r := ENNReal.ofReal_pos.mp hr_pos_enn
  let L : ℝ := 1
  let ε : ℝ := r / 2
  let B : ℝ := r / 10
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hε_lt_inj : ENNReal.ofReal ε <
      @injectivityRadius _ _ _ _ _ _ (𝓡 2) S2 ms _ _ _ _ / ENNReal.ofReal (2 * L) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr (by dsimp [L]; norm_num)).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hε_pos.le]
    have hmul : ε * (2 * L) = r := by dsimp [ε, L]; ring
    rwa [hmul]
  let ℱ := @Metric.lipschitzBoundedBySet S2 ms.toPseudoMetricSpace L B
  have hℱ_ne : ℱ.Nonempty :=
    ⟨0, @Metric.zero_mem_lipschitzBoundedBySet S2 ms.toPseudoMetricSpace L B zero_le_one hB_pos.le⟩
  have hsup_eq : supCoveringNumber univ ε ℱ = 1 :=
    @supCoveringNumber_lipschitzBoundedBySet_eq_one_of_le S2 ms.toPseudoMetricSpace L B ε
      zero_le_one hB_pos.le (by dsimp [B, ε]; linarith)
  have hsup_nat : (supCoveringNumber univ ε ℱ).toNat = 1 := by rw [hsup_eq]; rfl
  have hcov_fin :
      @Metric.coveringNumber S2 ms.toPseudoEMetricSpace (Real.toNNReal (ε / (2 * L)))
        (univ : Set S2) < ⊤ :=
    @coveringNumber_univ_lt_top_of_compact S2 ms.toPseudoMetricSpace inferInstance (ε / (2 * L))
      (by dsimp [L]; positivity)
  have hcov_pos :
      0 < @Metric.coveringNumber S2 ms.toPseudoEMetricSpace (Real.toNNReal (ε / (2 * L)))
        (univ : Set S2) :=
    (@Metric.coveringNumber_pos_iff S2 ms.toPseudoEMetricSpace _ _).mpr univ_nonempty
  have hcov_ge_one :
      1 ≤ (@Metric.coveringNumber S2 ms.toPseudoEMetricSpace (Real.toNNReal (ε / (2 * L)))
        (univ : Set S2)).toNat := by
    have h1 : (1 : ℕ∞) ≤ @Metric.coveringNumber S2 ms.toPseudoEMetricSpace
        (Real.toNNReal (ε / (2 * L))) (univ : Set S2) := Order.one_le_iff_pos.mpr hcov_pos
    rw [← ENat.natCast_toNat hcov_fin.ne] at h1
    exact_mod_cast h1
  have hratio : 4 * B / ε = 4 / 5 := by dsimp [B, ε]; field_simp [hr_pos.ne']; ring
  have hstrict :
      ((@Metric.coveringNumber S2 ms.toPseudoEMetricSpace (Real.toNNReal (ε / (2 * L)))
          (univ : Set S2)).toNat : ℝ) * Real.log (4 * B / ε) <
        Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ) := by
    rw [hsup_nat, Nat.cast_one, Real.log_one, hratio]
    have hlog_neg : Real.log (4 / 5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hnat_pos : (0 : ℝ) < (@Metric.coveringNumber S2 ms.toPseudoEMetricSpace
        (Real.toNNReal (ε / (2 * L))) (univ : Set S2)).toNat :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hcov_ge_one))
    exact mul_neg_of_pos_of_neg hnat_pos hlog_neg
  exact ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, hriem,
    hasSectionalCurvatureBounds_unitTwoSphere, hinj_pos, hvol_fin, hvol_pos,
    ⟨Measure.dirac p₀, inferInstance⟩, L, B, ε, zero_lt_one, hB_pos, hε_pos, hℱ_ne,
    hε_lt_inj, hsup_eq, hsup_nat, hcov_fin, hcov_ge_one, hratio, hstrict⟩

end LargeEpsFunctionCovering

/-! ### 2. Flat 2-Torus Kolmogorov Lower Bound, Combined Display & $d = 2$ Dudley Counterexamples -/

section FlatTorusCounterexamples

private abbrev torusTwoModel := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
private abbrev FlatTorusTwo := TauCeti.WithMetric (UnitAddTorus.flatMetric 2)
private abbrev flatTorusTwoT3 : T3Space FlatTorusTwo :=
  (TauCeti.WithMetric.homeomorph _).symm.t3Space
private abbrev flatTorusTwoConn : ConnectedSpace FlatTorusTwo :=
  (TauCeti.WithMetric.homeomorph _).symm.connectedSpace_iff.mp inferInstance
private abbrev flatTorusTwoMS : MetricSpace FlatTorusTwo :=
  let _ := flatTorusTwoT3
  let _ := flatTorusTwoConn
  TauCeti.MetricSpace.ofRiemannianMetric torusTwoModel FlatTorusTwo

private lemma sectionalCurvature_flatTorusTwo_eq_zero :
    let J₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    let M := TauCeti.WithMetric (UnitAddTorus.flatMetric 2)
    let _ : T3Space M := (TauCeti.WithMetric.homeomorph _).symm.t3Space
    ∀ (x : M) (u w : TangentSpace J₂ x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection J₂ M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J₂) x u w = 0 := by
  intro J₂ M _
  let fE : EuclideanSpace ℝ (Fin 2) → M :=
    TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2) ∘ UnitAddTorus.ofEuclidean 2
  have hsurj : Function.Surjective fE := fun x ↦ by
    obtain ⟨y, hy⟩ := UnitAddTorus.surjective_ofEuclidean 2 x.ofWithMetric
    exact ⟨y, TauCeti.WithMetric.ofWithMetric_injective hy⟩
  have hmfd : ∀ x : EuclideanSpace ℝ (Fin 2),
      mfderiv (𝓡 2) J₂ fE x = mfderiv (𝓡 2) J₂ (UnitAddTorus.ofEuclidean 2) x := fun x ↦ by
    rw [mfderiv_comp x
      (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := UnitAddTorus.flatMetric 2)
        (UnitAddTorus.ofEuclidean 2 x)).mdifferentiableAt
      ((UnitAddTorus.contMDiff_ofEuclidean (∞ : ℕ∞ω)).mdifferentiableAt (by simp)),
      TauCeti.WithMetric.mfderiv_toWithMetric (g := UnitAddTorus.flatMetric 2)]
    rfl
  have hE : TauCeti.IsLocalRiemannianIsometry (𝓡 2) J₂ fE := by
    refine
      { contMDiff := TauCeti.WithMetric.contMDiff_toWithMetric.comp
          (UnitAddTorus.contMDiff_ofEuclidean ∞)
        isInvertible_mfderiv := fun x ↦ by
          rw [hmfd x]
          exact (UnitAddTorus.isLocalDiffeomorph_ofEuclidean ∞ x).isInvertible_mfderiv (by simp)
        inner_mfderiv := fun x v w ↦ ?_ }
    let vE : EuclideanSpace ℝ (Fin 2) := v
    let wE : EuclideanSpace ℝ (Fin 2) := w
    rw [TauCeti.WithMetric.inner_def]
    refine (UnitAddTorus.flatMetric_inner (fE x).ofWithMetric _ _).trans ?_
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    have hv : (mfderiv (𝓡 2) J₂ fE x v : Fin 2 → ℝ) = vE.ofLp :=
      (congrFun (congrArg DFunLike.coe (hmfd x)) v).trans
        (UnitAddTorus.mfderiv_ofEuclidean_apply x vE)
    have hw : (mfderiv (𝓡 2) J₂ fE x w : Fin 2 → ℝ) = wE.ofLp :=
      (congrFun (congrArg DFunLike.coe (hmfd x)) w).trans
        (UnitAddTorus.mfderiv_ofEuclidean_apply x wE)
    rw [hv, hw]
    change ∑ i, vE.ofLp i * wE.ofLp i = inner ℝ vE wE
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  intro x u w hli
  obtain ⟨y, rfl⟩ := hsurj x
  let Ly : TangentSpace (𝓡 2) y →L[ℝ] TangentSpace J₂ (fE y) := mfderiv (𝓡 2) J₂ fE y
  obtain ⟨u0, hu0⟩ := (hE.isInvertible_mfderiv y).surjective u
  obtain ⟨w0, hw0⟩ := (hE.isInvertible_mfderiv y).surjective w
  have hsec := hE.sectionalCurvature_mfderiv y u0 w0
  change (leviCivitaConnection J₂ M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection J₂) (fE y) u w = 0
  rw [← hu0, ← hw0, hsec]
  have hli0 : LinearIndependent ℝ ![u0, w0] := by
    refine LinearIndependent.of_comp Ly.toLinearMap ?_
    have hfm : Ly.toLinearMap ∘ ![u0, w0] = ![u, w] := by
      ext i; fin_cases i <;> simp [Ly, hu0, hw0]
    rwa [hfm]
  exact ((TauCeti.hasConstantSectionalCurvature_euclideanSpace 1).hasSectionalCurvatureAt
    y).sectionalCurvature_eq u0 w0 hli0

private lemma hasSectionalCurvatureBounds_flatTorusTwo :
    let J₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    let M := TauCeti.WithMetric (UnitAddTorus.flatMetric 2)
    let _ : T3Space M := (TauCeti.WithMetric.homeomorph _).symm.t3Space
    HasSectionalCurvatureBounds J₂ M 0 0 := by
  intro J₂ M _
  rw [hasSectionalCurvatureBounds_iff]
  intro x u w hli
  rw [sectionalCurvature_flatTorusTwo_eq_zero x u w hli]
  exact ⟨le_rfl, le_rfl⟩

private lemma riemannianVolume_flatTorusTwo_univ :
    let J₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    let M := TauCeti.WithMetric (UnitAddTorus.flatMetric 2)
    TauCeti.riemannianVolume J₂ M univ = 1 ∧
      TauCeti.riemannianTotalVolume J₂ M = 1 ∧
      IsProbabilityMeasure (TauCeti.riemannianVolume J₂ M) := by
  intro J₂ M
  let _ : T3Space M := (TauCeti.WithMetric.homeomorph _).symm.t3Space
  have huniv : TauCeti.riemannianVolume J₂ M univ = 1 := by
    let _ := UnitAddTorus.flatRiemannianBundle 2
    let _ := UnitAddTorus.flatIsContMDiffRiemannianBundle 2
    let _ := UnitAddTorus.flatIsContinuousRiemannianBundle 2
    have hmp := (TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric 2))
      |>.measurePreserving_riemannianVolume (I := J₂) (I' := J₂)
      (fun x v w ↦ by
        have hcoe : (⇑(TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric 2))) =
            TauCeti.WithMetric.ofWithMetric := by ext y; simp
        rw [hcoe, TauCeti.WithMetric.inner_def, UnitAddTorus.inner_flatTorus]
        exact (UnitAddTorus.flatMetric_inner x.ofWithMetric _ _).symm)
    calc TauCeti.riemannianVolume J₂ M univ
        = TauCeti.riemannianVolume J₂ (UnitAddTorus (Fin 2)) univ := by
          rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, preimage_univ]
      _ = 1 := UnitAddTorus.riemannianVolume_flatMetric_univ
  have htot : TauCeti.riemannianTotalVolume J₂ M = 1 := by
    have h := TauCeti.ofReal_riemannianTotalVolume (I := J₂) (M := M)
    rw [huniv] at h
    exact ENNReal.ofReal_eq_one.mp h
  exact ⟨huniv, htot, ⟨huniv⟩⟩

private lemma riemannianVolume_ball_flatTorusTwo_le :
    let _ := flatTorusTwoT3
    let _ := flatTorusTwoConn
    ∀ (x : FlatTorusTwo) {r : ℝ}, 0 < r →
      (TauCeti.riemannianVolume torusTwoModel FlatTorusTwo).real
          (@Metric.ball FlatTorusTwo flatTorusTwoMS.toPseudoMetricSpace x r) ≤
        euclideanUnitBallVolume 2 * r ^ 2 := by
  intro _ _ x r hr
  let J₂ := torusTwoModel
  let M := FlatTorusTwo
  let ms := flatTorusTwoMS
  have hbd : J₂.Boundaryless :=
    inferInstanceAs (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).Boundaryless
  have hc : @CompleteSpace M ms.toUniformSpace :=
    (@completeSpace_iff_isComplete_univ _ ms.toUniformSpace).mpr
      (@IsCompact.isComplete _ ms.toUniformSpace (s := Set.univ) isCompact_univ)
  have hriem : @IsRiemannianManifold _ _ _ _ _ J₂ M _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ J₂ _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  have hRic : ∀ (p : M) (w : TangentSpace J₂ p),
      ((Module.finrank ℝ (Fin 2 → ℝ) : ℝ) - 1) * (0 : ℝ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection J₂ M).ricciTensor p w w := fun p w ↦
    (leviCivitaConnection J₂ M).le_ricciTensor_of_le_sectionalCurvature
      (isMetricCompatible_leviCivitaConnection J₂)
      (fun u v hli ↦ (sectionalCurvature_flatTorusTwo_eq_zero p u v hli).ge) w
  have hbg := @riemannianVolume_ball_le_modelBallVolume _ _ _ _ _ _ J₂ hbd M ms _ _ _ _
    hriem hc _ _ _ _ (by rw [Module.finrank_fin_fun]) 0 hRic x r hr.le
  rw [Module.finrank_fin_fun] at hbg
  have hvol_eq : modelBallVolume 2 0 r = euclideanUnitBallVolume 2 * r ^ 2 := by
    rw [modelBallVolume_def, modelBallRadius_of_nonpos le_rfl hr.le,
      euclideanUnitBallVolume_eq_unitSphereVolume_div (by omega : 1 ≤ 2)]
    simp_rw [modelSine_zero_left]
    rw [integral_pow, Nat.sub_add_cancel (by omega : 1 ≤ 2), zero_pow (by omega), sub_zero,
      show (((2 - 1 : ℕ) : ℝ) + 1) = (2 : ℝ) by norm_num]
    ring
  exact hbg.trans_eq hvol_eq

private lemma exists_separated_finset_flatTorusTwo :
    let _ := flatTorusTwoT3
    let _ := flatTorusTwoConn
    ∀ {ε : ℝ}, 0 < ε → ∀ k : ℕ,
      (k : ℝ) * (euclideanUnitBallVolume 2 * (4 * ε) ^ 2) < 1 →
      ∃ S : Finset FlatTorusTwo, S.card = k + 1 ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 * ε ≤ @dist FlatTorusTwo flatTorusTwoMS.toDist x y := by
  intro _ _ ε hε
  let J₂ := torusTwoModel
  let M := FlatTorusTwo
  let ms := flatTorusTwoMS
  classical
  have hvol_pos : 0 < euclideanUnitBallVolume 2 * (4 * ε) ^ 2 :=
    mul_pos (euclideanUnitBallVolume_pos (by omega)) (by positivity)
  have huniv_real : (TauCeti.riemannianVolume J₂ M).real univ = 1 := by
    rw [Measure.real, riemannianVolume_flatTorusTwo_univ.1, ENNReal.toReal_one]
  have _ : IsProbabilityMeasure (TauCeti.riemannianVolume J₂ M) :=
    riemannianVolume_flatTorusTwo_univ.2.2
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    exact ⟨{x₀}, Finset.card_singleton x₀, fun x hx y hy hne ↦ by
      rw [Finset.mem_singleton] at hx hy; exact False.elim (hne (hx.trans hy.symm))⟩
  | succ k ih =>
    intro hk_lt
    have hk_prev : (k : ℝ) * (euclideanUnitBallVolume 2 * (4 * ε) ^ 2) < 1 := by
      have hcast : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      exact (mul_lt_mul_of_pos_right hcast hvol_pos).trans hk_lt
    obtain ⟨S, hScard, hSsep⟩ := ih hk_prev
    let U : Set M := ⋃ x ∈ S, @Metric.ball M ms.toPseudoMetricSpace x (4 * ε)
    have hU_lt : (TauCeti.riemannianVolume J₂ M).real U < 1 := by
      calc (TauCeti.riemannianVolume J₂ M).real U
          ≤ ∑ x ∈ S, (TauCeti.riemannianVolume J₂ M).real
              (@Metric.ball M ms.toPseudoMetricSpace x (4 * ε)) := measureReal_biUnion_finset_le S _
        _ ≤ ∑ _x ∈ S, (euclideanUnitBallVolume 2 * (4 * ε) ^ 2) :=
            Finset.sum_le_sum fun x _ ↦ riemannianVolume_ball_flatTorusTwo_le x (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * (euclideanUnitBallVolume 2 * (4 * ε) ^ 2) := by
            rw [Finset.sum_const, hScard, nsmul_eq_mul]
        _ < 1 := hk_lt
    have hnot_univ : U ≠ univ := fun heq ↦ by
      rw [heq, huniv_real] at hU_lt; exact lt_irrefl 1 hU_lt
    obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr hnot_univ
    have hz_dist : ∀ x ∈ S, 4 * ε ≤ @dist M ms.toDist z x := fun x hxS ↦ by
      have hnot_ball : z ∉ @Metric.ball M ms.toPseudoMetricSpace x (4 * ε) := fun hmem ↦
        hz (mem_iUnion₂.mpr ⟨x, hxS, hmem⟩)
      exact not_lt.mp (by simpa only [@Metric.mem_ball M ms.toPseudoMetricSpace] using hnot_ball)
    have hz_not_mem : z ∉ S := fun hzS ↦ by
      have h0 := hz_dist z hzS; rw [@dist_self M ms.toPseudoMetricSpace] at h0; linarith
    refine ⟨insert z S, by rw [Finset.card_insert_of_notMem hz_not_mem, hScard], ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxS <;>
      rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact False.elim (hxy rfl)
    · linarith [hz_dist y hyS]
    · rw [@dist_comm M ms.toPseudoMetricSpace x y]; linarith [hz_dist x hxS]
    · exact hSsep x hxS y hyS hxy

private lemma log_supCoveringNumber_flatTorusTwo_ge :
    let _ := flatTorusTwoT3
    let _ := flatTorusTwoConn
    let ℱ := @Metric.lipschitzBoundedBySet FlatTorusTwo flatTorusTwoMS.toPseudoMetricSpace 1 1
    let c₀ := Real.log 2 / (32 * euclideanUnitBallVolume 2)
    0 < c₀ ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 3 →
        supCoveringNumber univ ε ℱ < ⊤ ∧
          1 ≤ (supCoveringNumber univ ε ℱ).toNat ∧
          c₀ / ε ^ 2 ≤ Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ) := by
  intro _ _ ℱ c₀
  let M := FlatTorusTwo
  let ms := flatTorusTwoMS
  classical
  have hω₂ : 0 < euclideanUnitBallVolume 2 := euclideanUnitBallVolume_pos (by omega)
  have hc₀ : 0 < c₀ := div_pos (Real.log_pos one_lt_two) (by positivity)
  refine ⟨hc₀, fun {ε} hε hε3 ↦ ?_⟩
  obtain ⟨Ccov, hCcov⟩ := @exists_finset_isCover_univ_of_compact M ms.toPseudoMetricSpace
    inferInstance (ε / (2 * 1)) (by positivity)
  have hsup_le_enn := @supCoveringNumber_lipschitzBoundedBySet_le M ms.toPseudoMetricSpace
    1 1 ε zero_lt_one zero_lt_one hε (by linarith) Ccov hCcov
  have hsup_lt_top : supCoveringNumber univ ε ℱ < ⊤ := by
    by_contra htop
    rw [eq_top_iff.mpr (not_lt.mp htop)] at hsup_le_enn
    exact ENNReal.top_ne_ofReal (le_top.antisymm hsup_le_enn).symm
  let v : ℝ := euclideanUnitBallVolume 2 * (4 * ε) ^ 2
  have hv_pos : 0 < v := mul_pos hω₂ (by positivity)
  let k : ℕ := Nat.floor (1 / (2 * v))
  have hk_mul : (k : ℝ) * v < 1 := by
    have hfl : (k : ℝ) ≤ 1 / (2 * v) := Nat.floor_le (by positivity)
    calc (k : ℝ) * v ≤ (1 / (2 * v)) * v := mul_le_mul_of_nonneg_right hfl hv_pos.le
      _ = 1 / 2 := by field_simp [hv_pos.ne']
      _ < 1 := by norm_num
  obtain ⟨S, hScard, hSsep⟩ := exists_separated_finset_flatTorusTwo hε k hk_mul
  have hScard_gt : 1 / (32 * euclideanUnitBallVolume 2 * ε ^ 2) < (S.card : ℝ) := by
    have h1 : 1 / (2 * v) < ((k + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / (2 * v))
    have hv_eq : 2 * v = 32 * euclideanUnitBallVolume 2 * ε ^ 2 := by dsimp [v]; ring
    rwa [hScard, ← hv_eq]
  let g : Finset ↥S → ↥S → ℝ := fun A q ↦ if q ∈ A then 3 * ε else 0
  let F : Finset ↥S → M → ℝ := fun A ↦
    @Metric.mcShaneApprox ↥S M ms.toPseudoMetricSpace Subtype.val 1 1 (g A)
  have hg_bdd : ∀ (A : Finset ↥S) (q : ↥S), |g A q| ≤ 1 := fun A q ↦ by
    dsimp [g]; split_ifs <;> [rw [abs_of_pos (by positivity)]; rw [abs_zero]] <;> linarith
  have hg_lip : ∀ (A : Finset ↥S) (q₁ q₂ : ↥S),
      |g A q₁ - g A q₂| ≤ 1 * @dist M ms.toDist q₁.1 q₂.1 + 0 := fun A q₁ q₂ ↦ by
    by_cases hqq : q₁ = q₂
    · subst hqq; rw [sub_self, abs_zero, @dist_self M ms.toPseudoMetricSpace, mul_zero, add_zero]
    · have hdist := hSsep q₁.1 q₁.2 q₂.1 q₂.2 (Subtype.coe_ne_coe.mpr hqq)
      have habs : |g A q₁ - g A q₂| ≤ 3 * ε := by
        dsimp [g]
        split_ifs <;> [simp [hε.le]; (rw [sub_zero, abs_of_pos (by positivity)]);
          (rw [zero_sub, abs_neg, abs_of_pos (by positivity)]); simp [hε.le]]
      linarith
  have hF_mem : ∀ A : Finset ↥S, F A ∈ ℱ := fun A ↦
    @Metric.mcShaneApprox_mem_lipschitzBoundedBySet ↥S M ms.toPseudoMetricSpace
      Subtype.val 1 1 zero_le_one zero_le_one (g A) (hg_bdd A)
  have hF_eval : ∀ (A : Finset ↥S) (q : ↥S), F A q.1 = g A q := fun A q ↦ by
    have herr := @Metric.abs_sub_mcShaneApprox_comp_le ↥S M ms.toPseudoMetricSpace
      Subtype.val 1 1 0 zero_le_one le_rfl (g A) (hg_bdd A) (hg_lip A) q
    exact (eq_of_abs_sub_eq_zero (le_antisymm herr (abs_nonneg _))).symm
  have hcard_le : ∀ 𝒩 : Finset (M → ℝ), IsSupNet univ ε ℱ 𝒩 → 2 ^ S.card ≤ 𝒩.card := by
    intro 𝒩 hnet
    have hex : ∀ A : Finset ↥S, ∃ h : ↥𝒩, ∀ x : M, |F A x - h.1 x| ≤ ε := fun A ↦ by
      obtain ⟨h, hh𝒩, hbd⟩ := hnet (F A) (hF_mem A)
      exact ⟨⟨h, hh𝒩⟩, fun x ↦ hbd x (mem_univ x)⟩
    choose φ hφ using hex
    have hinj : Function.Injective φ := fun A₁ A₂ hφeq ↦ by
      by_contra hne
      have hex_q : ∃ q : ↥S, ¬ (q ∈ A₁ ↔ q ∈ A₂) := by
        by_contra hall
        exact hne (Finset.ext fun q ↦ Classical.not_not.mp fun h ↦ hall ⟨q, h⟩)
      obtain ⟨q, hq⟩ := hex_q
      have hgap : |F A₁ q.1 - F A₂ q.1| = 3 * ε := by
        rw [hF_eval, hF_eval]
        by_cases hq1 : q ∈ A₁
        · have hq2 : q ∉ A₂ := fun h2 ↦ hq ⟨fun _ ↦ h2, fun _ ↦ hq1⟩
          simp [g, hq1, hq2, abs_of_pos (by positivity : 0 < 3 * ε)]
        · have hq2 : q ∈ A₂ := Classical.not_not.mp fun h2 ↦
            hq ⟨fun h1 ↦ False.elim (hq1 h1), fun h2' ↦ False.elim (h2 h2')⟩
          simp [g, hq1, hq2, abs_of_pos (by positivity : 0 < 3 * ε)]
      have htri : |F A₁ q.1 - F A₂ q.1| ≤ 2 * ε := by
        have h1 := hφ A₁ q.1; have h2 := hφ A₂ q.1; rw [hφeq] at h1
        calc |F A₁ q.1 - F A₂ q.1|
            ≤ |F A₁ q.1 - (φ A₂).1 q.1| + |(φ A₂).1 q.1 - F A₂ q.1| := abs_sub_le ..
          _ = |F A₁ q.1 - (φ A₂).1 q.1| + |F A₂ q.1 - (φ A₂).1 q.1| := by
              rw [abs_sub_comm ((φ A₂).1 q.1)]
          _ ≤ ε + ε := add_le_add h1 h2
          _ = 2 * ε := by ring
      linarith
    simpa only [Fintype.card_finset, Fintype.card_coe] using Fintype.card_le_of_injective φ hinj
  have hpow_le_enat : ((2 ^ S.card : ℕ) : ℕ∞) ≤ supCoveringNumber univ ε ℱ :=
    le_iInf₂ fun 𝒩 hnet ↦ mod_cast hcard_le 𝒩 hnet
  rw [← ENat.natCast_toNat hsup_lt_top.ne] at hpow_le_enat
  have hpow_le_nat : 2 ^ S.card ≤ (supCoveringNumber univ ε ℱ).toNat := by
    exact_mod_cast hpow_le_enat
  have hlog_ge : c₀ / ε ^ 2 ≤ Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ) := by
    calc c₀ / ε ^ 2
        = Real.log 2 * (1 / (32 * euclideanUnitBallVolume 2 * ε ^ 2)) := by dsimp [c₀]; ring
      _ ≤ Real.log 2 * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_left hScard_gt.le (Real.log_pos one_lt_two).le
      _ = Real.log (((2 ^ S.card : ℕ) : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_comm]
      _ ≤ Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ) :=
          Real.log_le_log (by positivity) (Nat.cast_le.mpr hpow_le_nat)
  exact ⟨hsup_lt_top, Nat.one_le_two_pow.trans hpow_le_nat, hlog_ge⟩

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx
  have hlog : 2 * Real.log √x = Real.log x := by
    rw [← Nat.cast_ofNat, ← Real.log_pow, Real.sq_sqrt hx.le]
  linarith [Real.log_le_sub_one_of_pos hsx]

/-- On the compact flat $2$-torus ($\kappa_{\min} = \kappa_{\max} = 0$, total volume $1$), all
Section 3.1 standing hypotheses hold for $L = B = 1$, yet there exists $\varepsilon \in (0, 1)$
satisfying $\varepsilon < \mathrm{inj}(\mathcal{M}) / (2 L)$ such that for every $c \in \mathbb{R}$,
the unexponentiated bracketed covering expression
$[2 \log(2 L / \varepsilon) + c \sqrt{|0|} (\varepsilon / L) +
\log(\mathrm{Vol}(\mathcal{M}) / \omega_2)] \log(4 B / \varepsilon)$ is strictly smaller than
$\log N_\infty(\varepsilon, \mathrm{Lip}_1^1(\mathcal{M}))$. -/
theorem counterexample_combined_covering_missing_exp :
    let J₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    let M := TauCeti.WithMetric (UnitAddTorus.flatMetric 2)
    let _ : T3Space M := (TauCeti.WithMetric.homeomorph _).symm.t3Space
    let _ : ConnectedSpace M :=
      (TauCeti.WithMetric.homeomorph _).symm.connectedSpace_iff.mp inferInstance
    let ms : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric J₂ M
    let ℱ := @Metric.lipschitzBoundedBySet M ms.toPseudoMetricSpace 1 1
    Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      CompactSpace M ∧ Nonempty M ∧
      @IsRiemannianManifold _ _ _ _ _ J₂ M _ ms.toPseudoEMetricSpace _ _ ∧
      HasSectionalCurvatureBounds J₂ M 0 0 ∧
      0 < @injectivityRadius _ _ _ _ _ _ J₂ M ms _ _ _ _ ∧
      TauCeti.riemannianVolume J₂ M univ < ⊤ ∧
      TauCeti.riemannianTotalVolume J₂ M = 1 ∧
      IsProbabilityMeasure (TauCeti.riemannianVolume J₂ M) ∧
      ℱ.Nonempty ∧
      ∃ ε : ℝ,
        0 < ε ∧ ε < 1 ∧
          ENNReal.ofReal ε <
            @injectivityRadius _ _ _ _ _ _ J₂ M ms _ _ _ _ / ENNReal.ofReal (2 * (1 : ℝ)) ∧
          supCoveringNumber univ ε ℱ < ⊤ ∧
          1 ≤ (supCoveringNumber univ ε ℱ).toNat ∧
          0 < TauCeti.riemannianTotalVolume J₂ M / euclideanUnitBallVolume 2 ∧
          ∀ c : ℝ,
            (2 * Real.log (2 * 1 / ε) + c * √|(0 : ℝ)| * (ε / 1) +
                Real.log (TauCeti.riemannianTotalVolume J₂ M / euclideanUnitBallVolume 2)) *
              Real.log (4 * 1 / ε) <
            Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ) := by
  intro J₂ M _ _ ms ℱ
  have hbd : J₂.Boundaryless :=
    inferInstanceAs (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).Boundaryless
  have hriem : @IsRiemannianManifold _ _ _ _ _ J₂ M _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ J₂ _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  obtain ⟨hinj_pos, hvol_fin, _⟩ := @compact_manifold_setup_properties _ _ _ _ _ _
    J₂ hbd M ms inferInstance inferInstance _ _ _ _ hriem _ _ _
  obtain ⟨_, htot_eq, hprob⟩ := riemannianVolume_flatTorusTwo_univ
  obtain ⟨r_inj, -, hr_pos_enn, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hinj_pos
  have hr_pos : 0 < r_inj := ENNReal.ofReal_pos.mp hr_pos_enn
  obtain ⟨hc₀_pos, hkolm⟩ := log_supCoveringNumber_flatTorusTwo_ge
  let c₀ := Real.log 2 / (32 * euclideanUnitBallVolume 2)
  have hω₂ : 0 < euclideanUnitBallVolume 2 := euclideanUnitBallVolume_pos (by omega)
  let K₁ : ℝ := 32 + 8 * √(1 / euclideanUnitBallVolume 2)
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  let ε : ℝ := min (1 / 6) (min (r_inj / 4) (c₀ / (2 * K₁)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε_le_six : ε ≤ 1 / 6 := min_le_left _ _
  have hε_le_rinj : ε ≤ r_inj / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_K : ε ≤ c₀ / (2 * K₁) := (min_le_right _ _).trans (min_le_right _ _)
  have hε_lt_inj : ENNReal.ofReal ε <
      @injectivityRadius _ _ _ _ _ _ J₂ M ms _ _ _ _ / ENNReal.ofReal (2 * (1 : ℝ)) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hε_pos.le]
    exact (ENNReal.ofReal_le_ofReal (by linarith : ε * (2 * 1) ≤ r_inj)).trans_lt hr_lt
  obtain ⟨hsup_fin, hsup_ge, hsup_lb⟩ := hkolm hε_pos (by linarith)
  have hℱ_ne : ℱ.Nonempty :=
    ⟨0, @Metric.zero_mem_lipschitzBoundedBySet M ms.toPseudoMetricSpace 1 1 zero_le_one
      zero_le_one⟩
  refine ⟨Module.finrank_fin_fun ℝ, inferInstance, inferInstance, hriem,
    hasSectionalCurvatureBounds_flatTorusTwo, hinj_pos, hvol_fin, htot_eq, hprob, hℱ_ne,
    ε, hε_pos, by linarith, hε_lt_inj, hsup_fin, hsup_ge,
    by rw [htot_eq]; positivity, fun c ↦ ?_⟩
  rw [abs_zero, Real.sqrt_zero, mul_zero, zero_mul, add_zero, htot_eq]
  have hsε : 0 < √ε := Real.sqrt_pos.mpr hε_pos
  have hsε_le : √ε ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hs4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog2 : Real.log (2 * 1 / ε) ≤ 4 / √ε := by
    calc Real.log (2 * 1 / ε) ≤ 2 * √(2 / ε) :=
          by simpa only [mul_one] using log_le_two_mul_sqrt (div_pos zero_lt_two hε_pos)
      _ = 2 * √2 / √ε := by rw [Real.sqrt_div zero_le_two, mul_div_assoc]
      _ ≤ 4 / √ε := by
          refine div_le_div_of_nonneg_right ?_ hsε.le
          have h2le : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          linarith
  have hlog4 : Real.log (4 * 1 / ε) ≤ 4 / √ε := by
    calc Real.log (4 * 1 / ε) ≤ 2 * √(4 / ε) :=
          by simpa only [mul_one] using log_le_two_mul_sqrt (div_pos (by norm_num) hε_pos)
      _ = 4 / √ε := by rw [Real.sqrt_div (by norm_num), hs4]; ring
  have hlog4_pos : 0 < Real.log (4 * 1 / ε) :=
    Real.log_pos ((one_lt_div hε_pos).mpr (by linarith))
  have hlog_vol : Real.log (1 / euclideanUnitBallVolume 2) ≤
      (2 * √(1 / euclideanUnitBallVolume 2)) / √ε :=
    (log_le_two_mul_sqrt (by positivity)).trans (le_div_self (by positivity) hsε hsε_le)
  have hprod_le :
      (2 * Real.log (2 * 1 / ε) + Real.log (1 / euclideanUnitBallVolume 2)) *
        Real.log (4 * 1 / ε) ≤ K₁ / ε := by
    have hbr_le : 2 * Real.log (2 * 1 / ε) + Real.log (1 / euclideanUnitBallVolume 2) ≤
        (8 + 2 * √(1 / euclideanUnitBallVolume 2)) / √ε := by
      have h2l : 2 * Real.log (2 * 1 / ε) ≤ 8 / √ε :=
        (mul_le_mul_of_nonneg_left hlog2 zero_le_two).trans_eq (by ring)
      linarith [add_div (8 : ℝ) (2 * √(1 / euclideanUnitBallVolume 2)) √ε]
    calc (2 * Real.log (2 * 1 / ε) + Real.log (1 / euclideanUnitBallVolume 2)) *
            Real.log (4 * 1 / ε)
        ≤ ((8 + 2 * √(1 / euclideanUnitBallVolume 2)) / √ε) * (4 / √ε) :=
          mul_le_mul hbr_le hlog4 hlog4_pos.le (by positivity)
      _ = K₁ / (√ε * √ε) := by dsimp [K₁]; ring
      _ = K₁ / ε := by rw [Real.mul_self_sqrt hε_pos.le]
  have hK_lt : K₁ / ε < c₀ / ε ^ 2 := by
    rw [div_lt_div_iff₀ hε_pos (sq_pos_of_pos hε_pos)]
    have hmul_le : ε * (2 * K₁) ≤ c₀ := (le_div_iff₀ (mul_pos two_pos hK₁_pos)).mp hε_le_K
    have h2 : K₁ * ε < c₀ := by linarith
    calc K₁ * ε ^ 2 = (K₁ * ε) * ε := by ring
      _ < c₀ * ε := mul_lt_mul_of_pos_right h2 hε_pos
  exact (hprod_le.trans_lt hK_lt).trans_le hsup_lb

private lemma dudleyObjective_flatTorusTwo_ge {n : ℕ} (hn81 : 81 ≤ n) :
    let _ := flatTorusTwoT3
    let _ := flatTorusTwoConn
    let ℱ := @Metric.lipschitzBoundedBySet FlatTorusTwo flatTorusTwoMS.toPseudoMetricSpace 1 1
    let c₀ := Real.log 2 / (32 * euclideanUnitBallVolume 2)
    let α := (n : ℝ) ^ (-(1 / (2 : ℝ)))
    IntervalIntegrable
        (fun ε ↦ √(Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ))) volume α 1 ∧
      3 * √c₀ * Real.log (n : ℝ) / √(n : ℝ) ≤ dudleyObjective ℱ 1 n α := by
  intro _ _ ℱ c₀ α
  let M := FlatTorusTwo
  let ms := flatTorusTwoMS
  obtain ⟨hc₀_pos, hkolm⟩ := log_supCoveringNumber_flatTorusTwo_ge
  have hsc₀ : 0 < √c₀ := Real.sqrt_pos.mpr hc₀_pos
  have hℱ_ne : ℱ.Nonempty :=
    ⟨0, @Metric.zero_mem_lipschitzBoundedBySet M ms.toPseudoMetricSpace 1 1 zero_le_one
      zero_le_one⟩
  have hn_real_ge : (81 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn81
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hs81 : √(81 : ℝ) = 9 := by rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs9 : √(9 : ℝ) = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsn_ge : 9 ≤ √(n : ℝ) := hs81 ▸ Real.sqrt_le_sqrt hn_real_ge
  have hsn_pos : 0 < √(n : ℝ) := by linarith
  have hα_eq : α = (√(n : ℝ))⁻¹ := by
    dsimp [α]; rw [Real.rpow_neg hn_real_pos.le, ← Real.sqrt_eq_rpow]
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hα_le_ninth : α ≤ 1 / 9 := by rw [hα_eq, one_div]; exact inv_anti₀ (by norm_num) hsn_ge
  have hα_lt_one : α < 1 := by linarith
  let g : ℝ → ℝ := fun ε ↦ √(Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ))
  have hg_anti : ∀ {a b : ℝ}, α ≤ a → a ≤ b → g b ≤ g a := fun {a b} ha hab ↦ by
    have ha_pos : 0 < a := hα_pos.trans_le ha
    obtain ⟨Ccov_a, hCcov_a⟩ := @exists_finset_isCover_univ_of_compact M ms.toPseudoMetricSpace
      inferInstance (a / (2 * 1)) (by positivity)
    have ha_fin : supCoveringNumber univ a ℱ < ⊤ := by
      by_cases ha4 : a ≤ 4 * 1
      · have hle := @supCoveringNumber_lipschitzBoundedBySet_le M ms.toPseudoMetricSpace
          1 1 a zero_lt_one zero_lt_one ha_pos ha4 Ccov_a hCcov_a
        by_contra htop
        rw [eq_top_iff.mpr (not_lt.mp htop)] at hle
        exact ENNReal.top_ne_ofReal (le_top.antisymm hle).symm
      · push Not at ha4
        rw [@supCoveringNumber_lipschitzBoundedBySet_eq_one_of_le M ms.toPseudoMetricSpace
          1 1 a zero_le_one zero_le_one (by linarith)]
        exact ENat.one_lt_top
    have hanti_enat : supCoveringNumber univ b ℱ ≤ supCoveringNumber univ a ℱ :=
      supCoveringNumber_anti univ hab ℱ
    have hb_fin : supCoveringNumber univ b ℱ < ⊤ := hanti_enat.trans_lt ha_fin
    have hb_ge1 : (1 : ℕ∞) ≤ supCoveringNumber univ b ℱ :=
      Order.one_le_iff_pos.mpr (supCoveringNumber_pos_iff.mpr hℱ_ne)
    rw [← ENat.natCast_toNat hb_fin.ne] at hb_ge1 hanti_enat
    rw [← ENat.natCast_toNat ha_fin.ne] at hanti_enat
    have hnat_le : (supCoveringNumber univ b ℱ).toNat ≤ (supCoveringNumber univ a ℱ).toNat := by
      exact_mod_cast hanti_enat
    have hb_nat_pos : (0 : ℝ) < (supCoveringNumber univ b ℱ).toNat := by
      have h1 : 1 ≤ (supCoveringNumber univ b ℱ).toNat := by exact_mod_cast hb_ge1
      positivity
    exact Real.sqrt_le_sqrt (Real.log_le_log hb_nat_pos (Nat.cast_le.mpr hnat_le))
  have hg_antiOn : AntitoneOn g (uIcc α 1) := by
    rw [uIcc_of_le hα_lt_one.le]; intro a ha _ _ hab; exact hg_anti ha.1 hab
  have hint_α1 : IntervalIntegrable g volume α 1 := hg_antiOn.intervalIntegrable
  have hint_α3 : IntervalIntegrable g volume α (1 / 3) :=
    hint_α1.mono_set (uIcc_subset_uIcc_left (by
      rw [uIcc_of_le hα_lt_one.le]; constructor <;> linarith))
  have hint_31 : IntervalIntegrable g volume (1 / 3) 1 :=
    hint_α1.mono_set (uIcc_subset_uIcc_right (by
      rw [uIcc_of_le hα_lt_one.le]; constructor <;> linarith))
  have hint_inv : IntervalIntegrable (fun ε : ℝ ↦ √c₀ * ε⁻¹) volume α (1 / 3) := by
    have hcont : ContinuousOn (fun ε : ℝ ↦ √c₀ / ε) (uIcc α (1 / 3)) :=
      continuousOn_const.div continuousOn_id fun ε hε ↦ by
        rw [uIcc_of_le (by linarith)] at hε; linarith [hε.1]
    simpa only [div_eq_mul_inv] using hcont.intervalIntegrable
  have hsplit : ∫ ε in α..1, g ε = (∫ ε in α..(1 / 3), g ε) + ∫ ε in (1 / 3)..1, g ε :=
    (intervalIntegral.integral_add_adjacent_intervals hint_α3 hint_31).symm
  have hnonneg_tail : 0 ≤ ∫ ε in (1 / 3)..1, g ε :=
    intervalIntegral.integral_nonneg (by norm_num) fun ε _ ↦ Real.sqrt_nonneg _
  have hlow_int : √c₀ * Real.log ((1 / 3) / α) ≤ ∫ ε in α..(1 / 3), g ε := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : α ≤ 1 / 3) hint_inv hint_α3
      fun ε hε ↦ by
        have hε_pos : 0 < ε := hα_pos.trans_le hε.1
        calc √c₀ * ε⁻¹ = √(c₀ / ε ^ 2) := by
              rw [div_eq_mul_inv, Real.sqrt_mul hc₀_pos.le, ← inv_pow,
                Real.sqrt_sq (inv_nonneg.mpr hε_pos.le)]
          _ ≤ g ε := Real.sqrt_le_sqrt (hkolm hε_pos hε.2).2.2
    rwa [intervalIntegral.integral_const_mul, integral_inv_of_pos hα_pos (by norm_num)] at hmono
  have hlog_quarter : (1 / 4) * Real.log (n : ℝ) ≤ Real.log ((1 / 3) / α) := by
    let q : ℝ := √(√(n : ℝ))
    have hq_ge : 3 ≤ q := hs9 ▸ Real.sqrt_le_sqrt hsn_ge
    have hq_pos : 0 < q := by linarith
    have hq4 : q ^ 4 = (n : ℝ) := by
      dsimp [q]
      calc (√(√(n : ℝ))) ^ 4 = ((√(√(n : ℝ))) ^ 2) ^ 2 := by ring
        _ = (√(n : ℝ)) ^ 2 := by rw [Real.sq_sqrt hsn_pos.le]
        _ = (n : ℝ) := Real.sq_sqrt hn_real_pos.le
    have hq_le_div : q ≤ (1 / 3) / α := by
      rw [hα_eq, div_inv_eq_mul]
      have hq2 : q * q = √(n : ℝ) := Real.mul_self_sqrt hsn_pos.le
      nlinarith
    have hlog_n : Real.log (n : ℝ) = 4 * Real.log q := by
      rw [← hq4, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_log hq_pos hq_le_div]
  refine ⟨hint_α1, ?_⟩
  rw [dudleyObjective_def]
  have hI_ge : √c₀ * ((1 / 4) * Real.log (n : ℝ)) ≤ ∫ ε in α..1, g ε := by
    have h1 : √c₀ * ((1 / 4) * Real.log (n : ℝ)) ≤ √c₀ * Real.log ((1 / 3) / α) :=
      mul_le_mul_of_nonneg_left hlog_quarter hsc₀.le
    linarith [hsplit, hnonneg_tail, hlow_int]
  have hmul := mul_le_mul_of_nonneg_left hI_ge (by positivity : 0 ≤ 12 / √(n : ℝ))
  have hsimp : (12 / √(n : ℝ)) * (√c₀ * ((1 / 4) * Real.log (n : ℝ))) =
      3 * √c₀ * Real.log (n : ℝ) / √(n : ℝ) := by ring
  linarith

/-- On the compact flat $2$-torus ($d = 2$, $\kappa_{\min} = \kappa_{\max} = 0$, $L = B = 1$),
all Section 3.1 standing hypotheses hold, yet evaluating `dudleyObjective` at the prescribed
truncation $\alpha = n^{-1/2}$ grows as $\Omega(\log n / \sqrt{n})$ and therefore fails to be
$\mathcal{O}($`rademacherRateTerm 2 0 1 n`$)$ as $n \to \infty$. -/
theorem counterexample_dudley_integral_dim_two_not_sqrt_log :
    let J₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    let M := TauCeti.WithMetric (UnitAddTorus.flatMetric 2)
    let _ : T3Space M := (TauCeti.WithMetric.homeomorph _).symm.t3Space
    let _ : ConnectedSpace M :=
      (TauCeti.WithMetric.homeomorph _).symm.connectedSpace_iff.mp inferInstance
    let ms : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric J₂ M
    let ℱ := @Metric.lipschitzBoundedBySet M ms.toPseudoMetricSpace 1 1
    Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      CompactSpace M ∧ Nonempty M ∧
      @IsRiemannianManifold _ _ _ _ _ J₂ M _ ms.toPseudoEMetricSpace _ _ ∧
      HasSectionalCurvatureBounds J₂ M 0 0 ∧
      0 < @injectivityRadius _ _ _ _ _ _ J₂ M ms _ _ _ _ ∧
      TauCeti.riemannianVolume J₂ M univ < ⊤ ∧
      TauCeti.riemannianTotalVolume J₂ M = 1 ∧
      IsProbabilityMeasure (TauCeti.riemannianVolume J₂ M) ∧
      ℱ.Nonempty ∧
      (∀ (C : ℝ), 0 < C → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ 0 < n ∧
        let α := (n : ℝ) ^ (-(1 / (2 : ℝ)))
        0 < α ∧ α < 1 ∧
          ENNReal.ofReal α <
            @injectivityRadius _ _ _ _ _ _ J₂ M ms _ _ _ _ / ENNReal.ofReal (2 * (1 : ℝ)) ∧
          IntervalIntegrable
            (fun ε ↦ √(Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ))) volume α 1 ∧
          0 < rademacherRateTerm 2 0 1 n ∧
          C * rademacherRateTerm 2 0 1 n < dudleyObjective ℱ 1 n α) ∧
      ¬ ((fun n : ℕ ↦ dudleyObjective ℱ 1 n ((n : ℝ) ^ (-(1 / (2 : ℝ))))) =O[atTop]
          (fun n : ℕ ↦ rademacherRateTerm 2 0 1 n)) := by
  intro J₂ M _ _ ms ℱ
  have hbd : J₂.Boundaryless :=
    inferInstanceAs (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).Boundaryless
  have hriem : @IsRiemannianManifold _ _ _ _ _ J₂ M _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ J₂ _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  obtain ⟨hinj_pos, hvol_fin, _⟩ := @compact_manifold_setup_properties _ _ _ _ _ _
    J₂ hbd M ms inferInstance inferInstance _ _ _ _ hriem _ _ _
  obtain ⟨_, htot_eq, hprob⟩ := riemannianVolume_flatTorusTwo_univ
  obtain ⟨r_inj, -, hr_pos_enn, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hinj_pos
  have hr_pos : 0 < r_inj := ENNReal.ofReal_pos.mp hr_pos_enn
  have hc₀_pos : 0 < Real.log 2 / (32 * euclideanUnitBallVolume 2) :=
    log_supCoveringNumber_flatTorusTwo_ge.1
  let c₀ := Real.log 2 / (32 * euclideanUnitBallVolume 2)
  have hℱ_ne : ℱ.Nonempty :=
    ⟨0, @Metric.zero_mem_lipschitzBoundedBySet M ms.toPseudoMetricSpace 1 1 zero_le_one
      zero_le_one⟩
  have hquant : ∀ (C : ℝ), 0 < C → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ 0 < n ∧
      let α := (n : ℝ) ^ (-(1 / (2 : ℝ)))
      0 < α ∧ α < 1 ∧
        ENNReal.ofReal α <
          @injectivityRadius _ _ _ _ _ _ J₂ M ms _ _ _ _ / ENNReal.ofReal (2 * (1 : ℝ)) ∧
        IntervalIntegrable
          (fun ε ↦ √(Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ))) volume α 1 ∧
        0 < rademacherRateTerm 2 0 1 n ∧
        C * rademacherRateTerm 2 0 1 n < dudleyObjective ℱ 1 n α := by
    intro C hC N₀
    have hsc₀ : 0 < √c₀ := Real.sqrt_pos.mpr hc₀_pos
    let n : ℕ := max (max N₀ 81)
      (max (Nat.ceil ((4 / r_inj) ^ 2) + 1) (Nat.ceil (Real.exp ((C / (3 * √c₀)) ^ 2)) + 1))
    have hn_N₀ : N₀ ≤ n := (le_max_left N₀ 81).trans (le_max_left _ _)
    have hn_81 : 81 ≤ n := (le_max_right N₀ 81).trans (le_max_left _ _)
    have hn_pos : 0 < n := by omega
    have hn_real_ge : (81 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_81
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hs81 : √(81 : ℝ) = 9 := by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsn_ge : 9 ≤ √(n : ℝ) := hs81 ▸ Real.sqrt_le_sqrt hn_real_ge
    have hsn_pos : 0 < √(n : ℝ) := by linarith
    let α : ℝ := (n : ℝ) ^ (-(1 / (2 : ℝ)))
    have hα_eq : α = (√(n : ℝ))⁻¹ := by
      dsimp [α]; rw [Real.rpow_neg hn_real_pos.le, ← Real.sqrt_eq_rpow]
    have hα_pos : 0 < α := by rw [hα_eq]; positivity
    have hα_le_ninth : α ≤ 1 / 9 := by rw [hα_eq, one_div]; exact inv_anti₀ (by norm_num) hsn_ge
    have hα_lt_one : α < 1 := by linarith
    have hα_lt_rinj : α * 2 ≤ r_inj := by
      have hceil_lt : (4 / r_inj) ^ 2 < (n : ℝ) := by
        have h1 : Nat.ceil ((4 / r_inj) ^ 2) + 1 ≤ n :=
          (le_max_left _ _).trans (le_max_right _ _)
        exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
      have h4_lt : 4 / r_inj < √(n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / r_inj)]
        exact Real.sqrt_lt_sqrt (by positivity) hceil_lt
      have hmul : 4 < √(n : ℝ) * r_inj := (div_lt_iff₀ hr_pos).mp h4_lt
      have hα_lt_r4 : α < r_inj / 4 := by
        rw [hα_eq, inv_eq_one_div, div_lt_div_iff₀ hsn_pos (by norm_num)]
        linarith
      linarith
    have hα_lt_inj : ENNReal.ofReal α <
        @injectivityRadius _ _ _ _ _ _ J₂ M ms _ _ _ _ / ENNReal.ofReal (2 * (1 : ℝ)) := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hα_pos.le]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hr_lt
    obtain ⟨hint_α1, hdud_ge⟩ := dudleyObjective_flatTorusTwo_ge hn_81
    have hrate_eq : rademacherRateTerm 2 0 1 n = √(Real.log (n : ℝ)) / √(n : ℝ) := by
      rw [rademacherRateTerm_zero_curvature, one_mul, Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
      congr 2
      rw [← Nat.cast_ofNat, ← Real.log_pow, Real.sq_sqrt hn_real_pos.le]
    have hlogn_gt_exp : (C / (3 * √c₀)) ^ 2 < Real.log (n : ℝ) := by
      have hexp_lt : Real.exp ((C / (3 * √c₀)) ^ 2) < (n : ℝ) := by
        have h1 : Nat.ceil (Real.exp ((C / (3 * √c₀)) ^ 2)) + 1 ≤ n :=
          (le_max_right _ _).trans (le_max_right _ _)
        exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
      have hlt := Real.log_lt_log (Real.exp_pos _) hexp_lt
      rwa [Real.log_exp] at hlt
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hrate_pos : 0 < rademacherRateTerm 2 0 1 n := by
      rw [hrate_eq]; exact div_pos (Real.sqrt_pos.mpr hlogn_pos) hsn_pos
    have hC_lt : C < 3 * √c₀ * √(Real.log (n : ℝ)) := by
      have hdiv_lt : C / (3 * √c₀) < √(Real.log (n : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ C / (3 * √c₀))]
        exact Real.sqrt_lt_sqrt (by positivity) hlogn_gt_exp
      have hmul_lt := (div_lt_iff₀ (by positivity : 0 < 3 * √c₀)).mp hdiv_lt
      linarith
    have hstrict : C * rademacherRateTerm 2 0 1 n < dudleyObjective ℱ 1 n α := by
      rw [hrate_eq]
      have h1 : C * (√(Real.log (n : ℝ)) / √(n : ℝ)) <
          (3 * √c₀ * √(Real.log (n : ℝ))) * (√(Real.log (n : ℝ)) / √(n : ℝ)) :=
        mul_lt_mul_of_pos_right hC_lt (div_pos (Real.sqrt_pos.mpr hlogn_pos) hsn_pos)
      have h2 : (3 * √c₀ * √(Real.log (n : ℝ))) * (√(Real.log (n : ℝ)) / √(n : ℝ)) =
          3 * √c₀ * Real.log (n : ℝ) / √(n : ℝ) := by
        calc (3 * √c₀ * √(Real.log (n : ℝ))) * (√(Real.log (n : ℝ)) / √(n : ℝ))
            = 3 * √c₀ * (√(Real.log (n : ℝ)) * √(Real.log (n : ℝ))) / √(n : ℝ) := by ring
          _ = 3 * √c₀ * Real.log (n : ℝ) / √(n : ℝ) := by rw [Real.mul_self_sqrt hlogn_pos.le]
      exact (h1.trans_eq h2).trans_le hdud_ge
    exact ⟨n, hn_N₀, hn_pos, hα_pos, hα_lt_one, hα_lt_inj, hint_α1, hrate_pos, hstrict⟩
  have hnot_bigO :
      ¬ ((fun n : ℕ ↦ dudleyObjective ℱ 1 n ((n : ℝ) ^ (-(1 / (2 : ℝ))))) =O[atTop]
          (fun n : ℕ ↦ rademacherRateTerm 2 0 1 n)) := by
    intro hO
    obtain ⟨c, hc⟩ := hO.bound
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hc
    let C : ℝ := max c 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
    obtain ⟨n, hn_ge, _, _, _, _, _, hrate_pos, hstrict⟩ := hquant C hC_pos N₀
    have hbd := hN₀ n hn_ge
    have hdud_pos : 0 < dudleyObjective ℱ 1 n ((n : ℝ) ^ (-(1 / (2 : ℝ)))) :=
      (mul_pos hC_pos hrate_pos).trans hstrict
    rw [Real.norm_of_nonneg hdud_pos.le, Real.norm_of_nonneg hrate_pos.le] at hbd
    have hcle : c * rademacherRateTerm 2 0 1 n ≤ C * rademacherRateTerm 2 0 1 n :=
      mul_le_mul_of_nonneg_right (le_max_left c 1) hrate_pos.le
    linarith
  exact ⟨Module.finrank_fin_fun ℝ, inferInstance, inferInstance, hriem,
    hasSectionalCurvatureBounds_flatTorusTwo, hinj_pos, hvol_fin, htot_eq, hprob, hℱ_ne,
    hquant, hnot_bigO⟩

end FlatTorusCounterexamples

/-! ### 3. Unit 2-Sphere Unscaled Confidence Term Counterexample -/

section UnscaledConfidenceCounterexample

private lemma expect_sq_rademacher_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Finset κ) :
    (𝔼 ε : κ → ℤˣ, (∑ i ∈ A, ((ε i : ℤ) : ℝ)) ^ 2) = (A.card : ℝ) := by
  have hpair : ∀ i j : κ,
      (𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h1 : ∀ ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      simp [h1]
    · simp only [hij, ite_false]
      let flip : (κ → ℤˣ) ≃ (κ → ℤˣ) :=
        { toFun := fun ε k ↦ if k = i then -ε k else ε k
          invFun := fun ε k ↦ if k = i then -ε k else ε k
          left_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk]
          right_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
      have heq : (𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
          -(𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
        rw [← Finset.expect_neg_distrib]
        refine Fintype.expect_equiv flip.symm _ _ fun ε ↦ ?_
        have hji : j ≠ i := Ne.symm hij
        simp [flip, hji]
      linarith
  have hexpand : ∀ ε : κ → ℤˣ,
      (∑ i ∈ A, ((ε i : ℤ) : ℝ)) ^ 2 =
        ∑ i ∈ A, ∑ j ∈ A, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) := fun ε ↦ by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hexpand]
  rw [Finset.expect_sum_comm]
  simp_rw [Finset.expect_sum_comm, hpair]
  have hinner : ∀ i ∈ A, (∑ j ∈ A, if i = j then (1 : ℝ) else 0) = 1 := fun i hi ↦ by simp [hi]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma expect_sq_ge_sq_expect {ι : Type*} [Fintype ι] [Nonempty ι] (Y : ι → ℝ) :
    (𝔼 u : ι, Y u) ^ 2 ≤ 𝔼 u : ι, (Y u) ^ 2 := by
  let m : ℝ := 𝔼 u : ι, Y u
  have hnn : 0 ≤ 𝔼 u : ι, (Y u - m) ^ 2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (𝔼 u : ι, (Y u - m) ^ 2) = (𝔼 u : ι, (Y u) ^ 2) - m ^ 2 := by
    have hpt : ∀ u : ι, (Y u - m) ^ 2 = (Y u) ^ 2 + ((-2 * m) * Y u + m ^ 2) := fun u ↦ by ring
    simp_rw [hpt, Finset.expect_add_distrib, ← Finset.mul_expect,
      Finset.expect_const Finset.univ_nonempty]
    change (𝔼 u : ι, Y u ^ 2) + (-2 * m * m + m ^ 2) = _
    ring
  linarith

private lemma empiricalRademacherComplexity_twoPoint_le {α κ : Type*} [Fintype κ] [Nonempty κ]
    {p q : α} {ℱ : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ ℱ) (hbdd : ∀ f ∈ ℱ, ∀ x : α, |f x| ≤ 1)
    {S : κ → α} (hS : ∀ i : κ, S i = p ∨ S i = q) :
    empiricalRademacherComplexity ℱ S ≤ √(2 / (Fintype.card κ : ℝ)) := by
  let _ : DecidableEq κ := Classical.decEq κ
  let _ : DecidablePred (fun i : κ ↦ S i = p) := fun i ↦ Classical.propDecidable (S i = p)
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let Ap : Finset κ := Finset.univ.filter fun i ↦ S i = p
  let Aq : Finset κ := Finset.univ.filter fun i ↦ S i ≠ p
  let Xp : (κ → ℤˣ) → ℝ := fun ε ↦ ∑ i ∈ Ap, ((ε i : ℤ) : ℝ)
  let Xq : (κ → ℤˣ) → ℝ := fun ε ↦ ∑ i ∈ Aq, ((ε i : ℤ) : ℝ)
  let Z : (κ → ℤˣ) → ℝ := fun ε ↦ |Xp ε| + |Xq ε|
  have hsup_le : ∀ ε : κ → ℤˣ,
      sSup ((fun f : α → ℝ ↦ (Fintype.card κ : ℝ)⁻¹ *
        ∑ i : κ, ((ε i : ℤ) : ℝ) * f (S i)) '' ℱ) ≤ (Fintype.card κ : ℝ)⁻¹ * Z ε := fun ε ↦ by
    refine csSup_le ⟨_, mem_image_of_mem _ h0⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard_pos.le)
    have hpart : (∑ i : κ, ((ε i : ℤ) : ℝ) * f (S i)) = Xp ε * f p + Xq ε * f q := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset κ)
        (fun i : κ ↦ S i = p) (fun i ↦ ((ε i : ℤ) : ℝ) * f (S i))).symm
      have hp_sum : (∑ i ∈ Ap, ((ε i : ℤ) : ℝ) * f (S i)) = Xp ε * f p := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      have hq_sum : (∑ i ∈ Aq, ((ε i : ℤ) : ℝ) * f (S i)) = Xq ε * f q := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [(hS i).resolve_left (Finset.mem_filter.mp hi).2]
      exact hsplit.trans (by rw [hp_sum, hq_sum])
    rw [hpart]
    calc Xp ε * f p + Xq ε * f q
        ≤ |Xp ε * f p| + |Xq ε * f q| := add_le_add (le_abs_self _) (le_abs_self _)
      _ = |Xp ε| * |f p| + |Xq ε| * |f q| := by rw [abs_mul, abs_mul]
      _ ≤ |Xp ε| * 1 + |Xq ε| * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hbdd f hf p) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hbdd f hf q) (abs_nonneg _))
      _ = Z ε := by dsimp [Z]; ring
  have hZ_sq : (𝔼 ε : κ → ℤˣ, Z ε) ^ 2 ≤ 2 * (Fintype.card κ : ℝ) := by
    have hpt : ∀ ε : κ → ℤˣ, (Z ε) ^ 2 ≤ 2 * ((Xp ε) ^ 2 + (Xq ε) ^ 2) := fun ε ↦ by
      have hp2 : |Xp ε| ^ 2 = (Xp ε) ^ 2 := sq_abs _
      have hq2 : |Xq ε| ^ 2 = (Xq ε) ^ 2 := sq_abs _
      dsimp [Z]; nlinarith [sq_nonneg (|Xp ε| - |Xq ε|)]
    have hexp_le : (𝔼 ε : κ → ℤˣ, (Z ε) ^ 2) ≤
        2 * ((𝔼 ε : κ → ℤˣ, (Xp ε) ^ 2) + 𝔼 ε : κ → ℤˣ, (Xq ε) ^ 2) := by
      refine (Finset.expect_le_expect fun ε _ ↦ hpt ε).trans_eq ?_
      rw [← Finset.mul_expect, Finset.expect_add_distrib]
    have hcards : (Ap.card : ℝ) + (Aq.card : ℝ) = (Fintype.card κ : ℝ) := by
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ))
        (p := fun i : κ ↦ S i = p)
      have hc' : Ap.card + Aq.card = Fintype.card κ := by simpa [Ap, Aq] using hc
      exact_mod_cast hc'
    rw [expect_sq_rademacher_sum Ap, expect_sq_rademacher_sum Aq, hcards] at hexp_le
    exact (expect_sq_ge_sq_expect Z).trans hexp_le
  have hZ_nn : 0 ≤ 𝔼 ε : κ → ℤˣ, Z ε :=
    Finset.expect_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hZ_le : (𝔼 ε : κ → ℤˣ, Z ε) ≤ √(2 * (Fintype.card κ : ℝ)) := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * (Fintype.card κ : ℝ))] at hZ_sq
    exact (sq_le_sq₀ hZ_nn (Real.sqrt_nonneg _)).mp hZ_sq
  rw [empiricalRademacherComplexity_def]
  calc (𝔼 ε : κ → ℤˣ, sSup ((fun f : α → ℝ ↦ (Fintype.card κ : ℝ)⁻¹ *
          ∑ i : κ, ((ε i : ℤ) : ℝ) * f (S i)) '' ℱ))
      ≤ 𝔼 ε : κ → ℤˣ, (Fintype.card κ : ℝ)⁻¹ * Z ε :=
          Finset.expect_le_expect fun ε _ ↦ hsup_le ε
    _ = (Fintype.card κ : ℝ)⁻¹ * (𝔼 ε : κ → ℤˣ, Z ε) := (Finset.mul_expect _ _ _).symm
    _ ≤ (Fintype.card κ : ℝ)⁻¹ * √(2 * (Fintype.card κ : ℝ)) :=
          mul_le_mul_of_nonneg_left hZ_le (inv_nonneg.mpr hcard_pos.le)
    _ = √(2 / (Fintype.card κ : ℝ)) := by
        refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hcard_pos.ne']

private lemma exists_antipodal_height_unitTwoSphere :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let _ : ConnectedSpace S2 := TauCeti.connectedSpace_euclideanSphere (by omega : 1 < 2 + 1)
    let ms : MetricSpace S2 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
    let ℱ := @Metric.lipschitzBoundedBySet S2 ms.toPseudoMetricSpace 1 1
    ∃ (p q : S2) (f₀ : S2 → ℝ), p ≠ q ∧ f₀ ∈ ℱ ∧ f₀ p = 1 ∧ f₀ q = -1 := by
  intro _ S2 _ ms ℱ
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let p : S2 := ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩
  let q : S2 := ⟨-e₀, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, he₀_norm])⟩
  have hpq : p ≠ q := by
    intro heq
    have h0 := congrArg (fun z : S2 ↦ (z : EuclideanSpace ℝ (Fin 3)) 0) heq
    simp [p, q, e₀] at h0; norm_num at h0
  let f₀ : S2 → ℝ := fun x ↦ inner ℝ (p : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
  have hf₀_mem : f₀ ∈ ℱ := by
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hnx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      calc |f₀ x| ≤ ‖(p : EuclideanSpace ℝ (Fin 3))‖ * ‖(x : EuclideanSpace ℝ (Fin 3))‖ :=
            abs_real_inner_le_norm _ _
        _ = 1 := by rw [he₀_norm, hnx, mul_one]
    · have hchord : ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ≤
          @dist S2 ms.toDist x y := by
        have hed := TauCeti.edist_le_riemannianEDist_sphere
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2) x y
        have hed_ms : @edist S2 ms.toPseudoEMetricSpace.toEDist x y =
            Manifold.riemannianEDist (𝓡 2) x y := rfl
        have h1 : ENNReal.ofReal ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ≤
            ENNReal.ofReal (@dist S2 ms.toDist x y) := by
          rw [← @edist_dist S2 ms.toPseudoMetricSpace x y, hed_ms, ← dist_eq_norm,
            ← Subtype.dist_eq, ← edist_dist]
          exact hed
        exact (ENNReal.ofReal_le_ofReal_iff (@dist_nonneg S2 ms.toPseudoMetricSpace x y)).mp h1
      calc |f₀ x - f₀ y|
          = |inner ℝ (p : EuclideanSpace ℝ (Fin 3))
              ((x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)))| := by
            dsimp [f₀]; rw [inner_sub_right]
        _ ≤ ‖(p : EuclideanSpace ℝ (Fin 3))‖ *
              ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
            abs_real_inner_le_norm _ _
        _ = 1 * ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
            rw [he₀_norm]
        _ ≤ 1 * @dist S2 ms.toDist x y := mul_le_mul_of_nonneg_left hchord zero_le_one
  refine ⟨p, q, f₀, hpq, hf₀_mem, ?_, ?_⟩
  · dsimp [f₀]; rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  · change inner ℝ e₀ (-e₀) = -1
    rw [inner_neg_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow]

/-- On the round unit $2$-sphere $S^2$ ($\kappa_{\min} = \kappa_{\max} = 1$, $L = B = 1$), all
Section 3.1 standing hypotheses hold for $\mathcal{F} = \mathrm{Lip}_1^1(S^2)$, yet there exist a
probability measure $\mu$ on $S^2$, sample size $n = 9$, confidence level
$\delta = 1 / 1024 \in (0, 1)$, Lipschitz constant $L_\ell = 100 > 0$, and a centered
$L_\ell$-Lipschitz loss $\ell : \mathbb{R} \to \mathbb{R}$ ($\ell(0) = 0$) such that
$\mu^{\otimes n}\{S \mid \forall f \in \mathcal{F},\;
|R(f) - \hat{R}_n(S, f)| \le 2 L_\ell \mathrm{Rad}_n(\mathcal{F}) +
3 B \sqrt{\log(2 / \delta) / (2 n)}\} < 1 - \delta$, showing that the confidence term must scale
with a loss-range bound (such as $L_\ell B$ when $\ell(0) = 0$). -/
theorem counterexample_corollary_generalization_unscaled_confidence :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let _ : ConnectedSpace S2 := TauCeti.connectedSpace_euclideanSphere (by omega : 1 < 2 + 1)
    let ms : MetricSpace S2 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
    let ℱ := @Metric.lipschitzBoundedBySet S2 ms.toPseudoMetricSpace 1 1
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      CompactSpace S2 ∧ Nonempty S2 ∧
      @IsRiemannianManifold _ _ _ _ _ (𝓡 2) S2 _ ms.toPseudoEMetricSpace _ _ ∧
      HasSectionalCurvatureBounds (𝓡 2) S2 1 1 ∧
      0 < @injectivityRadius _ _ _ _ _ _ (𝓡 2) S2 ms _ _ _ _ ∧
      TauCeti.riemannianVolume (𝓡 2) S2 univ < ⊤ ∧
      0 < TauCeti.riemannianTotalVolume (𝓡 2) S2 ∧
      ℱ.Nonempty ∧
      ∃ (μ : Measure S2) (n : ℕ) (δ L_ℓ : ℝ) (ℓ : ℝ → ℝ),
        IsProbabilityMeasure μ ∧
          n = 9 ∧ 0 < n ∧
          δ = 1 / 1024 ∧ 0 < δ ∧ δ < 1 ∧
          L_ℓ = 100 ∧ 0 < L_ℓ ∧
          ℓ ∈ Metric.lipschitzSet ℝ L_ℓ ∧ ℓ 0 = 0 ∧
          (∀ f ∈ ℱ, Integrable (fun x ↦ ℓ (f x)) μ) ∧
          populationRademacherComplexity (Fin n) μ ℱ ≤ √2 / 3 ∧
          (Measure.pi fun _ : Fin n ↦ μ).real
            {S : Fin n → S2 | ∀ f ∈ ℱ,
              |unaryPopulationRisk μ ℓ f - unaryEmpiricalRisk S ℓ f| ≤
                2 * L_ℓ * populationRademacherComplexity (Fin n) μ ℱ +
                  3 * 1 * √(Real.log (2 / δ) / (2 * (n : ℝ)))} < 1 - δ := by
  intro _ S2 _ ms ℱ
  have hriem : @IsRiemannianManifold _ _ _ _ _ (𝓡 2) S2 _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 2) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  obtain ⟨hinj_pos, hvol_fin, hvol_pos⟩ := @compact_manifold_setup_properties _ _ _ _ _ _
    (𝓡 2) inferInstance S2 ms inferInstance inferInstance _ _ _ _ hriem _ _ _
  have h0_mem : (0 : S2 → ℝ) ∈ ℱ :=
    @Metric.zero_mem_lipschitzBoundedBySet S2 ms.toPseudoMetricSpace 1 1 zero_le_one zero_le_one
  obtain ⟨p, q, f₀, hpq, hf₀_mem, hf₀_p, hf₀_q⟩ := exists_antipodal_height_unitTwoSphere
  let μ : Measure S2 := (1 / 2 : ℝ≥0∞) • Measure.dirac p + (1 / 2 : ℝ≥0∞) • Measure.dirac q
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    change ((1 / 2 : ℝ≥0∞) • Measure.dirac p + (1 / 2 : ℝ≥0∞) • Measure.dirac q) univ = 1
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  let Ω : Set S2 := {p, q}
  have hΩ_compl : μ Ωᶜ = 0 := by
    have hΩc_meas : MeasurableSet Ωᶜ :=
      (isClosed_singleton.union isClosed_singleton).isOpen_compl.measurableSet
    have hp_not : p ∉ Ωᶜ := fun h ↦ h (Or.inl rfl)
    have hq_not : q ∉ Ωᶜ := fun h ↦ h (Or.inr rfl)
    change ((1 / 2 : ℝ≥0∞) • Measure.dirac p + (1 / 2 : ℝ≥0∞) • Measure.dirac q) Ωᶜ = 0
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hΩc_meas,
      Measure.dirac_apply' _ hΩc_meas, indicator_of_notMem hp_not, indicator_of_notMem hq_not]
    simp
  have hsep : HasCountablePointwiseDense ℱ :=
    @hasCountablePointwiseDense_lipschitzBoundedBySet_of_separableSpace S2 ms.toPseudoMetricSpace
      inferInstance 1 1
  have hmeas_ℱ : ∀ f ∈ ℱ, Measurable f := fun f hf ↦
    (@Metric.continuous_of_mem_lipschitzSet S2 ms.toPseudoMetricSpace 1 f hf.2).measurable
  have hpop_rad : populationRademacherComplexity (Fin 9) μ ℱ ≤ √2 / 3 := by
    obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
    have hbdd_all : ∀ f ∈ ℱ, ∀ z : S2, |f z| ≤ 1 := fun f hf z ↦ hf.1 z
    rw [populationRademacherComplexity_eq_of_pointwiseDense μ (Fin 9) hsub hbdd_all hlim,
      populationRademacherComplexity_def]
    let Pn : Measure (Fin 9 → S2) := Measure.pi fun _ : Fin 9 ↦ μ
    have hPnae : ∀ᵐ S ∂Pn, ∀ i : Fin 9, S i ∈ Ω := ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin 9 ↦ μ) i).map_eq.symm ▸ (mem_ae_iff.mpr hΩ_compl))
    refine (integral_mono_ae
      (integrable_empiricalRademacherComplexity_of_bdd μ hcnt
        (fun f hf ↦ hmeas_ℱ f (hsub hf)) zero_le_one (fun f hf ↦ hbdd_all f (hsub hf)))
      (integrable_const (√2 / 3))
      (hPnae.mono fun S hS ↦ ?_)).trans_eq (by simp)
    dsimp only
    rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd_all hlim S]
    have hs9 : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine (empiricalRademacherComplexity_twoPoint_le h0_mem hbdd_all
      fun i ↦ by simpa [Ω] using hS i).trans_eq ?_
    rw [Fintype.card_fin, Nat.cast_ofNat, Real.sqrt_div zero_le_two, hs9]
  let L_ℓ : ℝ := 100
  let ℓ : ℝ → ℝ := fun t ↦ L_ℓ * t
  have hℓ_lip : ℓ ∈ Metric.lipschitzSet ℝ L_ℓ := fun a b ↦ by
    dsimp [ℓ, L_ℓ]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100), Real.dist_eq]
  have hint_ℱ : ∀ f ∈ ℱ, Integrable (fun x ↦ ℓ (f x)) μ := fun f hf ↦
    Integrable.of_bound
      ((continuous_const.mul
        (@Metric.continuous_of_mem_lipschitzSet S2 ms.toPseudoMetricSpace 1 f hf.2))
        |>.aestronglyMeasurable)
      100 (ae_of_all μ fun x ↦ by
        rw [Real.norm_eq_abs]; dsimp [ℓ, L_ℓ]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
        linarith [hf.1 x])
  have hpop_f₀ : unaryPopulationRisk μ ℓ f₀ = 0 := by
    obtain ⟨hp_int, hq_int⟩ := integrable_add_measure.mp (hint_ℱ f₀ hf₀_mem)
    rw [unaryPopulationRisk_def]
    dsimp only [μ]
    rw [integral_add_measure hp_int hq_int, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, hf₀_p, hf₀_q]
    simp [ℓ, L_ℓ]
  let S_p : Fin 9 → S2 := fun _ ↦ p
  have hemp_f₀ : unaryEmpiricalRisk S_p ℓ f₀ = 100 := by
    rw [unaryEmpiricalRisk_def, empiricalExpectation_def]; simp [S_p, hf₀_p, ℓ, L_ℓ]
  let δ : ℝ := 1 / 1024
  have hRHS_lt :
      2 * L_ℓ * populationRademacherComplexity (Fin 9) μ ℱ +
        3 * 1 * √(Real.log (2 / δ) / (2 * (9 : ℝ))) < 100 := by
    have hrad_part : 2 * L_ℓ * populationRademacherComplexity (Fin 9) μ ℱ < 850 / 9 := by
      have hs2 : √2 < 17 / 12 := by
        rw [show (17 / 12 : ℝ) = √((17 / 12) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      dsimp [L_ℓ]; linarith
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog_part : Real.log (2 / δ) ≤ 11 := by
      have h2δ : (2 / δ : ℝ) = (2 : ℝ) ^ (11 : ℕ) := by dsimp [δ]; norm_num
      rw [h2δ, Real.log_pow, Nat.cast_ofNat]; linarith
    have hconf_part : 3 * 1 * √(Real.log (2 / δ) / (2 * (9 : ℝ))) < 12 / 5 := by
      have hle : √(Real.log (2 / δ) / (2 * (9 : ℝ))) ≤ √(11 / 18) :=
        Real.sqrt_le_sqrt (by linarith)
      have hlt : √(11 / 18 : ℝ) < 4 / 5 := by
        rw [show (4 / 5 : ℝ) = √((4 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    linarith
  let Pn : Measure (Fin 9 → S2) := Measure.pi fun _ : Fin 9 ↦ μ
  let Good : Set (Fin 9 → S2) := {S : Fin 9 → S2 | ∀ f ∈ ℱ,
    |unaryPopulationRisk μ ℓ f - unaryEmpiricalRisk S ℓ f| ≤
      2 * L_ℓ * populationRademacherComplexity (Fin 9) μ ℱ +
        3 * 1 * √(Real.log (2 / δ) / (2 * (9 : ℝ)))}
  have hsub_compl : Good ⊆ ({S_p} : Set (Fin 9 → S2))ᶜ := fun S hS hSp ↦ by
    rw [mem_singleton_iff.mp hSp] at hS
    have hgap := hS f₀ hf₀_mem
    rw [hpop_f₀, hemp_f₀, zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 100)] at hgap
    linarith
  have hSp_eq_pi : ({S_p} : Set (Fin 9 → S2)) = Set.univ.pi fun _ : Fin 9 ↦ ({p} : Set S2) := by
    ext S; simp [S_p, funext_iff]
  have hSp_meas : MeasurableSet ({S_p} : Set (Fin 9 → S2)) := by
    rw [hSp_eq_pi]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton p
  have hμ_p : μ {p} = 1 / 2 := by
    have hqp : q ∉ ({p} : Set S2) := fun h ↦ hpq (mem_singleton_iff.mp h).symm
    change ((1 / 2 : ℝ≥0∞) • Measure.dirac p + (1 / 2 : ℝ≥0∞) • Measure.dirac q) {p} = 1 / 2
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton p),
      Measure.dirac_apply' _ (measurableSet_singleton p), indicator_of_mem (mem_singleton p),
      indicator_of_notMem hqp, Pi.one_apply]
    simp
  have hPn_Sp : Pn.real {S_p} = 1 / 512 := by
    rw [Measure.real, hSp_eq_pi, Measure.pi_pi]; simp [hμ_p]; norm_num
  have hPn_good : Pn.real Good < 1 - δ := by
    calc Pn.real Good
        ≤ Pn.real ({S_p} : Set (Fin 9 → S2))ᶜ := measureReal_mono hsub_compl
      _ = Pn.real univ - Pn.real {S_p} := measureReal_compl hSp_meas
      _ = 1 - 1 / 512 := by rw [probReal_univ, hPn_Sp]
      _ < 1 - δ := by dsimp [δ]; norm_num
  exact ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, hriem,
    hasSectionalCurvatureBounds_unitTwoSphere, hinj_pos, hvol_fin, hvol_pos, ⟨0, h0_mem⟩,
    μ, 9, δ, L_ℓ, ℓ, hμ_prob, rfl, by omega, rfl, by dsimp [δ]; norm_num, by dsimp [δ]; norm_num,
    rfl, by dsimp [L_ℓ]; norm_num, hℓ_lip, by simp [ℓ], hint_ℱ, hpop_rad, hPn_good⟩

end UnscaledConfidenceCounterexample

/-! ### 4. Appendix Step 3 Confidence Numerical Bound Counterexample (`main.tex:606`) -/

section AppendixConfidenceConstant

/-- In Appendix Proof of Corollary 1 (`main.tex:606`), the Step 3 inequality
$3 B \sqrt{\log(2 / \delta) / (2 n)} \le 2.12 B \sqrt{\log(1 / \delta) / n}$ fails for every
$B > 0$, $n \ge 1$, and $\delta \in (0, 1)$, since $3 / \sqrt{2} > 2.12$ and
$\log(2 / \delta) = \log 2 + \log(1 / \delta) > \log(1 / \delta)$. -/
theorem counterexample_appendix_corollary_confidence_step
    {B : ℝ} (hB : 0 < B) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (212 / 100 : ℝ) * B * √(Real.log (1 / δ) / (n : ℝ)) <
      3 * B * √(Real.log (2 / δ) / (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog1_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hlog_lt : Real.log (1 / δ) < Real.log (2 / δ) :=
    Real.log_lt_log (one_div_pos.mpr hδ0) (div_lt_div_of_pos_right one_lt_two hδ0)
  have hrad_pos : 0 < √(Real.log (1 / δ) / (n : ℝ)) := Real.sqrt_pos.mpr (div_pos hlog1_pos hn_pos)
  have hcoef : (212 / 100 : ℝ) < 3 / √2 := by
    have hsq : (212 / 100 : ℝ) ^ 2 < (3 / √2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt zero_le_two]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hstep1 : (212 / 100 : ℝ) * B * √(Real.log (1 / δ) / (n : ℝ)) <
      (3 / √2) * B * √(Real.log (1 / δ) / (n : ℝ)) := by
    refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcoef hB) hrad_pos
  have hstep2 : (3 / √2) * B * √(Real.log (1 / δ) / (n : ℝ)) =
      3 * B * √(Real.log (1 / δ) / (2 * (n : ℝ))) := by
    rw [show Real.log (1 / δ) / (2 * (n : ℝ)) = (Real.log (1 / δ) / (n : ℝ)) / 2 by ring,
      Real.sqrt_div (div_nonneg hlog1_pos.le hn_pos.le)]
    ring
  have hstep3 : 3 * B * √(Real.log (1 / δ) / (2 * (n : ℝ))) <
      3 * B * √(Real.log (2 / δ) / (2 * (n : ℝ))) :=
    mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (div_nonneg hlog1_pos.le (by positivity))
        (div_lt_div_of_pos_right hlog_lt (by positivity)))
      (by positivity)
  exact hstep1.trans (hstep2 ▸ hstep3)

/-- Sharp repaired confidence bound for $\delta \in (0, 1 / 2]$: since
$\log 2 \le \log(1 / \delta)$, $\log(2 / \delta) \le 2 \log(1 / \delta)$ and thus
$3 B \sqrt{\log(2 / \delta) / (2 n)} \le 3 B \sqrt{\log(1 / \delta) / n}$. -/
theorem appendix_corollary_confidence_repair
    {B : ℝ} (hB : 0 ≤ B) {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    3 * B * √(Real.log (2 / δ) / (2 * (n : ℝ))) ≤
      3 * B * √(Real.log (1 / δ) / (n : ℝ)) := by
  have hlog2 : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hδ0).mpr (by linarith))
  have hlog_le : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    rw [show (2 / δ : ℝ) = 2 * (1 / δ) by ring, Real.log_mul two_ne_zero (one_div_pos.mpr hδ0).ne']
    linarith
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  exact (div_le_div_of_nonneg_right hlog_le (by positivity)).trans_eq (by ring)

end AppendixConfidenceConstant

end Papers.arxiv_2507_02999

end
