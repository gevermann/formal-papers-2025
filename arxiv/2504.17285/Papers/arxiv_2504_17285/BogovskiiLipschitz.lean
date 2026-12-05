module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.StokesOseenExterior.DomainGeometry
public import Papers.arxiv_2504_17285.BogovskiiStarLq
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.Data.List.Chain
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bounded Connected Lipschitz $L^q_0 \to W^{1,q}_0$ Bogovskii Operator ($1 < q < \infty$)

This module glues the star-shaped Bogovskii right inverse `exists_bogovskii_starShaped_lq` to any
bounded connected Lipschitz domain in $\mathbb{R}^3$ for every $1 < q < \infty$ (proving the
general-domain linear operator part of Lemma 2.1 of `arXiv:2504.17285v1` under standard Lean
axioms):

1. **Extension by zero of $W^{1,p}_0(\Omega; \mathbb{R}^3)$ (`1 ≤ p`)**: `w1p0VecExtendByZeroL`,
   its norm preservation `norm_w1p0VecExtendByZeroL`, and divergence commutation
   `sobolevDivW1p0L_extendByZeroL`.
2. **Zero-cutoff two-domain gluing (`1 < q < ∞`)**: `exists_bogovskii_union_lq` glues Bogovskii
   right inverses on bounded open sets `A` and `B` with nonempty intersection by transferring
   excess mass across `A ∩ B` using `lpSetIntegralSubsetL`.
3. **Finite-graph leaf peeling**: `exists_bogovskii_isBoundedLipschitzDomain_lq` peels non-cut
   vertices from the nerve of the finite star-shaped cover supplied by
   `TauCeti.PDE.exists_starShaped_cover_of_isBoundedLipschitzDomain`.

## Main declarations

* `Papers.«arxiv-2504.17285».w1p0VecExtendByZeroL`,
  `Papers.«arxiv-2504.17285».sobolevDivW1p0L_extendByZeroL`: zero extension on $W_0^{1,p}$ vector
  fields and divergence commutation.
* `Papers.«arxiv-2504.17285».exists_bogovskii_union_lq`: two-domain gluing of $L_0^q \to W_0^{1,q}$
  Bogovskii operators.
* `Papers.«arxiv-2504.17285».exists_bogovskii_isBoundedLipschitzDomain_lq`: bounded linear
  Bogovskii right inverse on every bounded connected Lipschitz domain in $\mathbb{R}^3$ for
  $1 < q < \infty$.

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Lemma 2.1 (`\label{Lem2.1}`,
  lines 356–367).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter Function MeasureTheory Metric Set Real TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Zero Extension of $W^{1,p}_0$ Vector Fields and Divergence Commutation -/

section ExtendZeroVecLq

private def piLpMap3ExtendL {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    PiLp 2 (fun _ : Fin 3 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ T (u i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add T (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul T c (u i) }
    ‖T‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))

/-- Extension by zero $W^{1,p}_0(\Omega; \mathbb{R}^3) \to W^{1,p}_0(\Omega'; \mathbb{R}^3)$
for $\Omega \le \Omega'$ and $1 \le p \le \infty$. -/
def w1p0VecExtendByZeroL {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 3))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hsub : Ω ≤ Ω') :
    W1p0Vec Ω p →L[ℝ] W1p0Vec Ω' p :=
  piLpMap3ExtendL (W1p0.extendByZeroL hsub)

@[simp]
theorem w1p0VecExtendByZeroL_apply {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 3))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hsub : Ω ≤ Ω') (u : W1p0Vec Ω p) (i : Fin 3) :
    w1p0VecExtendByZeroL hsub u i = W1p0.extendByZeroL hsub (u i) := by
  rfl

/-- Extension by zero of $W^{1,p}_0(\Omega; \mathbb{R}^3)$ preserves norms. -/
theorem norm_w1p0VecExtendByZeroL {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 3))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hsub : Ω ≤ Ω') (u : W1p0Vec Ω p) :
    ‖w1p0VecExtendByZeroL hsub u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [w1p0VecExtendByZeroL_apply, W1p0.norm_extendByZeroL]

private lemma w1pPartialDerivLpL_extendByZeroL {Ω Ω' : Opens Euc3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hsub : Ω ≤ Ω') (i : Fin 3) (v : W1p0 volume Ω p) :
    w1pPartialDerivLpL i ((W1p0.extendByZeroL hsub v : W1p0 volume Ω' p) : W1p volume Ω' p) =
      extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub)
        (w1pPartialDerivLpL i (v : W1p volume Ω p)) := by
  apply Lp.ext
  have hL : (fun w : Euc3 ↦ ⟪w, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) 0 = 0 := inner_zero_left _
  have hcomp := coeFn_extendByZeroLpₗᵢ_comp ℝ (p := p) (q := p)
    Ω.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub)
    (fun w : Euc3 ↦ ⟪w, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)
    hL (w1pPartialDerivLpL_apply_ae i (v : W1p volume Ω p))
  filter_upwards [w1pPartialDerivLpL_apply_ae i
      ((W1p0.extendByZeroL hsub v : W1p0 volume Ω' p) : W1p volume Ω' p), hcomp] with x h1 h2
  rw [h1, W1p0.gradient_extendByZeroL, h2]

private lemma sobolevDivW1p0L_eq_sum {Ω : Opens Euc3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p0Vec Ω p) :
    sobolevDivW1p0L (Ω := Ω) u =
      ∑ i : Fin 3, w1pPartialDerivLpL i ((u i : W1p0 volume Ω p) : W1p volume Ω p) :=
  (sobolevDivW1p0L_apply (Ω := Ω) u).trans
    ((sobolevDivW1pL_apply (Ω := Ω) (w1p0VecInclL (Ω := Ω) u)).trans
      (Finset.sum_congr rfl fun i _ ↦
        congrArg (w1pPartialDerivLpL i) (w1p0VecInclL_apply (Ω := Ω) u i)))

/-- Weak divergence commutes with zero extension on $W^{1,p}_0(\Omega; \mathbb{R}^3)$. -/
theorem sobolevDivW1p0L_extendByZeroL {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 3))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hsub : Ω ≤ Ω') (u : W1p0Vec Ω p) :
    sobolevDivW1p0L (Ω := Ω') (w1p0VecExtendByZeroL hsub u) =
      extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub)
        (sobolevDivW1p0L (Ω := Ω) u) := by
  have hL : sobolevDivW1p0L (Ω := Ω') (w1p0VecExtendByZeroL hsub u) =
      ∑ i : Fin 3, w1pPartialDerivLpL i ((W1p0.extendByZeroL hsub (u i) : W1p0 volume Ω' p) :
        W1p volume Ω' p) :=
    (sobolevDivW1p0L_eq_sum (w1p0VecExtendByZeroL hsub u)).trans
      (Finset.sum_congr rfl fun i _ ↦ congrArg (w1pPartialDerivLpL i)
        (congrArg Subtype.val (w1p0VecExtendByZeroL_apply hsub u i)))
  exact hL.trans
    ((Finset.sum_congr rfl fun i _ ↦ w1pPartialDerivLpL_extendByZeroL hsub i (u i)).trans
      ((map_sum (extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr hsub)) _ _).symm.trans
        (congrArg (extendByZeroLpₗᵢ ℝ volume Ω.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr hsub)) (sobolevDivW1p0L_eq_sum u).symm)))

private lemma sobolevDivW1p0L_add_extend {A B U : Opens Euc3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hA : A ≤ U) (hB : B ≤ U) (uA : W1p0Vec A p) (uB : W1p0Vec B p) :
    sobolevDivW1p0L (Ω := U)
      (w1p0VecExtendByZeroL hA uA + w1p0VecExtendByZeroL hB uB) =
      extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hA)
        (sobolevDivW1p0L (Ω := A) uA) +
      extendByZeroLpₗᵢ ℝ volume B.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hB)
        (sobolevDivW1p0L (Ω := B) uB) :=
  (map_add (sobolevDivW1p0L (Ω := U))
      (w1p0VecExtendByZeroL hA uA) (w1p0VecExtendByZeroL hB uB)).trans
    (congrArg₂ (· + ·) (sobolevDivW1p0L_extendByZeroL hA uA)
      (sobolevDivW1p0L_extendByZeroL hB uB))

end ExtendZeroVecLq

/-! ## Section 2: Zero-Cutoff Two-Domain $L^q$ Bogovskii Gluing -/

section UnionGluingLq

private lemma memLp_indicator_restrict_lp {S T M : Set Euc3} {p : ℝ≥0∞}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T) (f : Lp ℝ p (volume.restrict T)) :
    MemLp (M.indicator (f : Euc3 → ℝ)) p (volume.restrict S) := by
  rw [memLp_indicator_iff_restrict hM.nullMeasurableSet, Measure.restrict_restrict_of_subset hMS]
  exact (Lp.memLp f).mono_measure (Measure.restrict_mono hMT le_rfl)

private lemma indicatorRestrict_add_lp {S T M : Set Euc3} {p : ℝ≥0∞}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T) (f g : Lp ℝ p (volume.restrict T)) :
    (memLp_indicator_restrict_lp hM hMS hMT (f + g)).toLp _ =
      (memLp_indicator_restrict_lp hM hMS hMT f).toLp _ +
        (memLp_indicator_restrict_lp hM hMS hMT g).toLp _ := by
  apply Lp.ext
  filter_upwards [(memLp_indicator_restrict_lp hM hMS hMT (f + g)).coeFn_toLp,
    Lp.coeFn_add ((memLp_indicator_restrict_lp hM hMS hMT f).toLp _)
      ((memLp_indicator_restrict_lp hM hMS hMT g).toLp _),
    (memLp_indicator_restrict_lp hM hMS hMT f).coeFn_toLp,
    (memLp_indicator_restrict_lp hM hMS hMT g).coeFn_toLp,
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hM).mp
      ((Lp.coeFn_add f g).filter_mono (ae_mono (Measure.restrict_mono hMT le_rfl))))]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5]
  by_cases hx : x ∈ M <;> simp [hx]

private lemma indicatorRestrict_smul_lp {S T M : Set Euc3} {p : ℝ≥0∞}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T)
    (c : ℝ) (f : Lp ℝ p (volume.restrict T)) :
    (memLp_indicator_restrict_lp hM hMS hMT (c • f)).toLp _ =
      c • (memLp_indicator_restrict_lp hM hMS hMT f).toLp _ := by
  apply Lp.ext
  filter_upwards [(memLp_indicator_restrict_lp hM hMS hMT (c • f)).coeFn_toLp,
    Lp.coeFn_smul c ((memLp_indicator_restrict_lp hM hMS hMT f).toLp _),
    (memLp_indicator_restrict_lp hM hMS hMT f).coeFn_toLp,
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hM).mp
      ((Lp.coeFn_smul c f).filter_mono (ae_mono (Measure.restrict_mono hMT le_rfl))))]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4]
  by_cases hx : x ∈ M <;> simp [hx]

private lemma norm_indicatorRestrict_le_lp {S T M : Set Euc3} {p : ℝ≥0∞}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T) (f : Lp ℝ p (volume.restrict T)) :
    ‖(memLp_indicator_restrict_lp hM hMS hMT f).toLp
      (M.indicator (f : Euc3 → ℝ))‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hM.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hMS, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono hMT le_rfl))

private def indicatorRestrictLinLq {S T M : Set Euc3} {p : ℝ≥0∞}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T) :
    Lp ℝ p (volume.restrict T) →ₗ[ℝ] Lp ℝ p (volume.restrict S) where
  toFun f := (memLp_indicator_restrict_lp hM hMS hMT f).toLp
    (M.indicator (f : Euc3 → ℝ))
  map_add' := indicatorRestrict_add_lp hM hMS hMT
  map_smul' := indicatorRestrict_smul_lp hM hMS hMT

private def indicatorRestrictLqL {S T M : Set Euc3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T) :
    Lp ℝ p (volume.restrict T) →L[ℝ] Lp ℝ p (volume.restrict S) :=
  (indicatorRestrictLinLq hM hMS hMT).mkContinuous 1 fun f ↦ by
    rw [one_mul]; exact norm_indicatorRestrict_le_lp hM hMS hMT f

private lemma coeFn_indicatorRestrictLqL {S T M : Set Euc3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hMT : M ⊆ T) (f : Lp ℝ p (volume.restrict T)) :
    (indicatorRestrictLqL hM hMS hMT f : Euc3 → ℝ) =ᵐ[volume.restrict S]
      M.indicator (f : Euc3 → ℝ) :=
  (memLp_indicator_restrict_lp hM hMS hMT f).coeFn_toLp

private lemma restrict_measure_ne_top_of_subset_lp {S M : Set Euc3}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hM_fin : volume M < ⊤) :
    (volume.restrict S) M ≠ ∞ := by
  rw [Measure.restrict_apply hM, inter_eq_left.mpr hMS]
  exact hM_fin.ne

private lemma setIntegral_indicatorConstLp_one_lp {S M : Set Euc3} {p : ℝ≥0∞}
    (hM : MeasurableSet M) (hMS : M ⊆ S) (hM_fin : volume M < ⊤) :
    ∫ x in S,
      (indicatorConstLp p hM (restrict_measure_ne_top_of_subset_lp hM hMS hM_fin) (1 : ℝ) :
        Euc3 → ℝ) x = volume.real M := by
  rw [integral_congr_ae indicatorConstLp_coeFn, integral_indicator hM,
    Measure.restrict_restrict_of_subset hMS, setIntegral_const, smul_eq_mul, mul_one]

private lemma exists_bogovskii_of_eq_lq {Ω₁ Ω₂ : Opens Euc3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : Ω₁ = Ω₂)
    (h : ∃ B : lpZeroMeanSubmodule Ω₁ p →L[ℝ] W1p0Vec Ω₁ p,
      ∀ f : lpZeroMeanSubmodule Ω₁ p, sobolevDivW1p0L (Ω := Ω₁) (B f) =
        (f : Lp ℝ p (volume.restrict (Ω₁ : Set Euc3)))) :
    ∃ B : lpZeroMeanSubmodule Ω₂ p →L[ℝ] W1p0Vec Ω₂ p,
      ∀ f : lpZeroMeanSubmodule Ω₂ p, sobolevDivW1p0L (Ω := Ω₂) (B f) =
        (f : Lp ℝ p (volume.restrict (Ω₂ : Set Euc3))) := by
  subst hΩ
  exact h

/-- Transport existence of a $W^{1,p}_0$ Bogovskii right inverse across equal carrier sets. -/
theorem exists_bogovskii_of_opens_eq_lq {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)]
    (heq : (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))) = (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))
    (h : ∃ B : lpZeroMeanSubmodule Ω₁ p →L[ℝ] W1p0Vec Ω₁ p,
      ∀ f : lpZeroMeanSubmodule Ω₁ p, sobolevDivW1p0L (Ω := Ω₁) (B f) =
        (f : Lp ℝ p (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 3)))))) :
    ∃ B : lpZeroMeanSubmodule Ω₂ p →L[ℝ] W1p0Vec Ω₂ p,
      ∀ f : lpZeroMeanSubmodule Ω₂ p, sobolevDivW1p0L (Ω := Ω₂) (B f) =
        (f : Lp ℝ p (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))) :=
  exists_bogovskii_of_eq_lq (Opens.ext heq) h

private lemma union_zeroMean_split_sum_lq {A B : Opens Euc3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : Lp ℝ p (volume.restrict ((A ⊔ B : Opens _) : Set Euc3)))
    (sA : Lp ℝ p (volume.restrict (A : Set Euc3)))
    (sB : Lp ℝ p (volume.restrict (B : Set Euc3))) (α : ℝ)
    (hsA : (sA : Euc3 → ℝ) =ᵐ[volume.restrict (A : Set _)]
      fun x ↦ ((A : Set Euc3) \ (B : Set _)).indicator (g : Euc3 → ℝ) x -
        α * ((A : Set Euc3) ∩ (B : Set _)).indicator (fun _ ↦ (1 : ℝ)) x)
    (hsB : (sB : Euc3 → ℝ) =ᵐ[volume.restrict (B : Set _)]
      fun x ↦ (B : Set Euc3).indicator (g : Euc3 → ℝ) x +
        α * ((A : Set Euc3) ∩ (B : Set _)).indicator (fun _ ↦ (1 : ℝ)) x) :
    extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_sup_left : A ≤ A ⊔ B)) sA +
    extendByZeroLpₗᵢ ℝ volume B.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_sup_right : B ≤ A ⊔ B)) sB = g := by
  let eA := extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (le_sup_left : A ≤ A ⊔ B)) sA
  let eB := extendByZeroLpₗᵢ ℝ volume B.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (le_sup_right : B ≤ A ⊔ B)) sB
  apply Lp.ext
  filter_upwards [Lp.coeFn_add eA eB,
    coeFn_extendByZeroLpₗᵢ ℝ A.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr le_sup_left) sA,
    coeFn_extendByZeroLpₗᵢ ℝ B.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr le_sup_right) sB,
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq A.isOpen.measurableSet).mp hsA),
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq B.isOpen.measurableSet).mp hsB),
    ae_restrict_mem (A ⊔ B).isOpen.measurableSet] with x hadd heA heB hiA hiB hxU
  rw [hadd, Pi.add_apply, heA, heB, hiA, hiB]
  rcases hxU with hxA | hxB
  · by_cases hxB : x ∈ (B : Set Euc3) <;> simp [hxA, hxB]
  · by_cases hxA : x ∈ (A : Set Euc3) <;> simp [hxA, hxB]

private lemma union_zeroMean_split_aux_lq {A B : Opens Euc3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hA_fin : volume (A : Set Euc3) < ⊤) (hB_fin : volume (B : Set Euc3) < ⊤)
    (hU_fin : volume ((A ⊔ B : Opens _) : Set Euc3) < ⊤)
    (T_A' : Lp ℝ p (volume.restrict ((A ⊔ B : Opens _) : Set Euc3)) →L[ℝ]
      Lp ℝ p (volume.restrict (A : Set Euc3)))
    (T_B : Lp ℝ p (volume.restrict ((A ⊔ B : Opens _) : Set Euc3)) →L[ℝ]
      Lp ℝ p (volume.restrict (B : Set Euc3)))
    (intA' : Lp ℝ p (volume.restrict ((A ⊔ B : Opens _) : Set Euc3)) →L[ℝ] ℝ)
    (χ_V_A : Lp ℝ p (volume.restrict (A : Set Euc3)))
    (χ_V_B : Lp ℝ p (volume.restrict (B : Set Euc3))) (c : ℝ)
    (splitA_raw : lpZeroMeanSubmodule (A ⊔ B) p →L[ℝ]
      Lp ℝ p (volume.restrict (A : Set Euc3)))
    (splitB_raw : lpZeroMeanSubmodule (A ⊔ B) p →L[ℝ]
      Lp ℝ p (volume.restrict (B : Set Euc3)))
    (hsplitA_eq : ∀ f : lpZeroMeanSubmodule (A ⊔ B) p,
      splitA_raw f = T_A' f.1 - (c * intA' f.1) • χ_V_A)
    (hsplitB_eq : ∀ f : lpZeroMeanSubmodule (A ⊔ B) p,
      splitB_raw f = T_B f.1 + (c * intA' f.1) • χ_V_B)
    (hTA : ∀ g, (T_A' g : Euc3 → ℝ) =ᵐ[volume.restrict (A : Set _)]
      ((A : Set Euc3) \ (B : Set _)).indicator (g : Euc3 → ℝ))
    (hTB : ∀ g, (T_B g : Euc3 → ℝ) =ᵐ[volume.restrict (B : Set _)]
      (B : Set Euc3).indicator (g : Euc3 → ℝ))
    (hintA' : ∀ g, intA' g = ∫ x in (A : Set Euc3) \ (B : Set _), (g : Euc3 → ℝ) x)
    (hχA : (χ_V_A : Euc3 → ℝ) =ᵐ[volume.restrict (A : Set _)]
      ((A : Set Euc3) ∩ (B : Set _)).indicator (fun _ ↦ (1 : ℝ)))
    (hχB : (χ_V_B : Euc3 → ℝ) =ᵐ[volume.restrict (B : Set _)]
      ((A : Set Euc3) ∩ (B : Set _)).indicator (fun _ ↦ (1 : ℝ)))
    (hintχA : ∫ x in (A : Set Euc3), (χ_V_A : Euc3 → ℝ) x =
      volume.real ((A : Set Euc3) ∩ (B : Set _)))
    (hintχB : ∫ x in (B : Set Euc3), (χ_V_B : Euc3 → ℝ) x =
      volume.real ((A : Set Euc3) ∩ (B : Set _)))
    (hcV : c * volume.real ((A : Set Euc3) ∩ (B : Set _)) = 1) :
    ∃ (splitA : lpZeroMeanSubmodule (A ⊔ B) p →L[ℝ] lpZeroMeanSubmodule A p)
      (splitB : lpZeroMeanSubmodule (A ⊔ B) p →L[ℝ] lpZeroMeanSubmodule B p),
      ∀ f : lpZeroMeanSubmodule (A ⊔ B) p,
        extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (le_sup_left : A ≤ A ⊔ B)) (splitA f).1 +
        extendByZeroLpₗᵢ ℝ volume B.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (le_sup_right : B ≤ A ⊔ B)) (splitB f).1 = f.1 := by
  have hfinA : IsFiniteMeasure (volume.restrict (A : Set _)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hA_fin⟩
  have hfinB : IsFiniteMeasure (volume.restrict (B : Set _)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hB_fin⟩
  have hfinU : IsFiniteMeasure (volume.restrict ((A ⊔ B : Opens _) : Set _)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hU_fin⟩
  have hA'_meas : MeasurableSet ((A : Set Euc3) \ (B : Set _)) :=
    A.isOpen.measurableSet.diff B.isOpen.measurableSet
  have hsplitA_ae : ∀ f : lpZeroMeanSubmodule (A ⊔ B) p,
      (splitA_raw f : Euc3 → ℝ) =ᵐ[volume.restrict (A : Set _)]
        fun x ↦ (T_A' f.1 : Euc3 → ℝ) x -
          (c * intA' f.1) * (χ_V_A : Euc3 → ℝ) x := fun f ↦ by
    filter_upwards [Lp.coeFn_sub (T_A' f.1) ((c * intA' f.1) • χ_V_A),
      Lp.coeFn_smul (c * intA' f.1) χ_V_A] with x h1 h2
    exact (congrArg (fun g : Lp ℝ p (volume.restrict (A : Set Euc3)) ↦
        (g : Euc3 → ℝ) x) (hsplitA_eq f)).trans
      (h1.trans (congrArg ((T_A' f.1 : Euc3 → ℝ) x - ·) h2))
  have hsplitB_ae : ∀ f : lpZeroMeanSubmodule (A ⊔ B) p,
      (splitB_raw f : Euc3 → ℝ) =ᵐ[volume.restrict (B : Set _)]
        fun x ↦ (T_B f.1 : Euc3 → ℝ) x +
          (c * intA' f.1) * (χ_V_B : Euc3 → ℝ) x := fun f ↦ by
    filter_upwards [Lp.coeFn_add (T_B f.1) ((c * intA' f.1) • χ_V_B),
      Lp.coeFn_smul (c * intA' f.1) χ_V_B] with x h1 h2
    exact (congrArg (fun g : Lp ℝ p (volume.restrict (B : Set Euc3)) ↦
        (g : Euc3 → ℝ) x) (hsplitB_eq f)).trans
      (h1.trans (congrArg ((T_B f.1 : Euc3 → ℝ) x + ·) h2))
  have hsplitA_mem : ∀ f : lpZeroMeanSubmodule (A ⊔ B) p,
      splitA_raw f ∈ lpZeroMeanSubmodule A p := fun f ↦ by
    rw [mem_lpZeroMeanSubmodule_iff_of_measure_lt_top hA_fin, integral_congr_ae (hsplitA_ae f),
      integral_sub ((Lp.memLp (T_A' f.1)).integrable Fact.out)
        (((Lp.memLp χ_V_A).integrable Fact.out).const_mul _),
      integral_const_mul, hintχA, integral_congr_ae (hTA f.1), integral_indicator hA'_meas,
      Measure.restrict_restrict_of_subset sdiff_subset, ← hintA' f.1]
    linear_combination -intA' f.1 * hcV
  have hsplitB_mem : ∀ f : lpZeroMeanSubmodule (A ⊔ B) p,
      splitB_raw f ∈ lpZeroMeanSubmodule B p := fun f ↦ by
    rw [mem_lpZeroMeanSubmodule_iff_of_measure_lt_top hB_fin]
    have hf_intU : Integrable (f.1 : Euc3 → ℝ)
        (volume.restrict ((A ⊔ B : Opens Euc3) : Set _)) :=
      (Lp.memLp f.1).integrable Fact.out
    have hf_union : ∫ x in ((A ⊔ B : Opens Euc3) : Set _), (f.1 : Euc3 → ℝ) x =
        (∫ x in (A : Set Euc3) \ (B : Set _), (f.1 : Euc3 → ℝ) x) +
          ∫ x in (B : Set Euc3), (f.1 : Euc3 → ℝ) x := by
      have hunion : ((A : Set Euc3) \ (B : Set _)) ∪ (B : Set _) =
          ((A ⊔ B : Opens Euc3) : Set _) := by simp
      have h1 := setIntegral_union (f := (f.1 : Euc3 → ℝ))
        disjoint_sdiff_self_left B.isOpen.measurableSet
        (hf_intU.mono_measure (Measure.restrict_mono (sdiff_subset.trans subset_union_left) le_rfl))
        (hf_intU.mono_measure (Measure.restrict_mono subset_union_right le_rfl))
      rwa [hunion] at h1
    have hf0 : ∫ x in ((A ⊔ B : Opens Euc3) : Set _), (f.1 : Euc3 → ℝ) x = 0 :=
      (mem_lpZeroMeanSubmodule_iff_of_measure_lt_top hU_fin f.1).mp f.2
    have hB_eq : ∫ x in (B : Set Euc3), (f.1 : Euc3 → ℝ) x = -intA' f.1 := by
      rw [hintA' f.1]; linarith
    rw [integral_congr_ae (hsplitB_ae f), integral_add ((Lp.memLp (T_B f.1)).integrable Fact.out)
      (((Lp.memLp χ_V_B).integrable Fact.out).const_mul _),
      integral_const_mul, hintχB, integral_congr_ae (hTB f.1),
      integral_indicator B.isOpen.measurableSet, Measure.restrict_restrict_of_subset Subset.rfl,
      hB_eq]
    linear_combination intA' f.1 * hcV
  refine ⟨splitA_raw.codRestrict (lpZeroMeanSubmodule A p) hsplitA_mem,
    splitB_raw.codRestrict (lpZeroMeanSubmodule B p) hsplitB_mem, fun f ↦
      union_zeroMean_split_sum_lq f.1 (splitA_raw f) (splitB_raw f) (c * intA' f.1) ?_ ?_⟩
  · filter_upwards [hsplitA_ae f, hTA f.1, hχA] with x h1 h2 h3
    exact h1.trans (congrArg₂ Sub.sub h2 (congrArg ((c * intA' f.1) * ·) h3))
  · filter_upwards [hsplitB_ae f, hTB f.1, hχB] with x h1 h2 h3
    exact h1.trans (congrArg₂ HAdd.hAdd h2 (congrArg ((c * intA' f.1) * ·) h3))

private lemma exists_union_zeroMean_split_lq {A B : Opens Euc3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hA_bdd : Bornology.IsBounded (A : Set Euc3))
    (hB_bdd : Bornology.IsBounded (B : Set Euc3))
    (hAB : ((A : Set Euc3) ∩ (B : Set Euc3)).Nonempty) :
    ∃ (splitA : lpZeroMeanSubmodule (A ⊔ B) p →L[ℝ] lpZeroMeanSubmodule A p)
      (splitB : lpZeroMeanSubmodule (A ⊔ B) p →L[ℝ] lpZeroMeanSubmodule B p),
      ∀ f : lpZeroMeanSubmodule (A ⊔ B) p,
        extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (le_sup_left : A ≤ A ⊔ B)) (splitA f).1 +
        extendByZeroLpₗᵢ ℝ volume B.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (le_sup_right : B ≤ A ⊔ B)) (splitB f).1 = f.1 := by
  have hV_open : IsOpen ((A : Set Euc3) ∩ (B : Set _)) := A.isOpen.inter B.isOpen
  have hV_meas := hV_open.measurableSet
  have hA'_meas : MeasurableSet ((A : Set Euc3) \ (B : Set _)) :=
    A.isOpen.measurableSet.diff B.isOpen.measurableSet
  have hA_fin : volume (A : Set Euc3) < ⊤ := hA_bdd.measure_lt_top
  have hB_fin : volume (B : Set Euc3) < ⊤ := hB_bdd.measure_lt_top
  have hU_fin : volume ((A ⊔ B : Opens _) : Set Euc3) < ⊤ := (hA_bdd.union hB_bdd).measure_lt_top
  have hV_fin : volume ((A : Set Euc3) ∩ (B : Set _)) < ⊤ :=
    (hA_bdd.subset inter_subset_left).measure_lt_top
  have hA'_fin : volume ((A : Set Euc3) \ (B : Set _)) < ⊤ :=
    (hA_bdd.subset sdiff_subset).measure_lt_top
  have hV_pos : 0 < volume.real ((A : Set Euc3) ∩ (B : Set _)) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]; exact ⟨hV_open.measure_pos volume hAB, hV_fin⟩
  have hA'_sub_U : (A : Set Euc3) \ (B : Set _) ⊆ ((A ⊔ B : Opens _) : Set _) :=
    sdiff_subset.trans (subset_union_left (s := (A : Set Euc3)))
  have hB_sub_U : (B : Set Euc3) ⊆ ((A ⊔ B : Opens _) : Set _) := subset_union_right
  let T_A' := indicatorRestrictLqL (p := p) hA'_meas sdiff_subset hA'_sub_U
  let T_B := indicatorRestrictLqL (p := p) B.isOpen.measurableSet Subset.rfl hB_sub_U
  let χ_V_A : Lp ℝ p (volume.restrict (A : Set Euc3)) :=
    indicatorConstLp p hV_meas
      (restrict_measure_ne_top_of_subset_lp hV_meas inter_subset_left hV_fin) 1
  let χ_V_B : Lp ℝ p (volume.restrict (B : Set Euc3)) :=
    indicatorConstLp p hV_meas
      (restrict_measure_ne_top_of_subset_lp hV_meas inter_subset_right hV_fin) 1
  let intA' : Lp ℝ p (volume.restrict ((A ⊔ B : Opens _) : Set Euc3)) →L[ℝ] ℝ :=
    lpSetIntegralSubsetL (A ⊔ B) p hA'_meas hA'_sub_U hA'_fin
  let c : ℝ := (volume.real ((A : Set Euc3) ∩ (B : Set _)))⁻¹
  refine union_zeroMean_split_aux_lq hA_fin hB_fin hU_fin T_A' T_B intA' χ_V_A χ_V_B c
    ((T_A' - (c • intA').smulRight χ_V_A).comp (lpZeroMeanSubmodule (A ⊔ B) p).subtypeL)
    ((T_B + (c • intA').smulRight χ_V_B).comp (lpZeroMeanSubmodule (A ⊔ B) p).subtypeL)
    (fun f ↦ by simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      Submodule.coe_subtypeL, Submodule.coe_subtype])
    (fun f ↦ by simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      Submodule.coe_subtypeL, Submodule.coe_subtype])
    (fun g ↦ coeFn_indicatorRestrictLqL hA'_meas sdiff_subset hA'_sub_U g)
    (fun g ↦ coeFn_indicatorRestrictLqL B.isOpen.measurableSet Subset.rfl hB_sub_U g)
    (fun g ↦ lpSetIntegralSubsetL_apply (A ⊔ B) p hA'_meas hA'_sub_U hA'_fin g)
    indicatorConstLp_coeFn indicatorConstLp_coeFn
    (setIntegral_indicatorConstLp_one_lp hV_meas inter_subset_left hV_fin)
    (setIntegral_indicatorConstLp_one_lp hV_meas inter_subset_right hV_fin)
    (inv_mul_cancel₀ hV_pos.ne')

private lemma glue_right_inverse_lq {X Y₁ Y₂ Z₁ Z₂ Z W W₁ W₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Add W]
    (E₁ : Z₁ →L[ℝ] Z) (E₂ : Z₂ →L[ℝ] Z) (D₁ : Z₁ → W₁) (D₂ : Z₂ → W₂) (D : Z → W)
    (ι₁ : W₁ → W) (ι₂ : W₂ → W) (proj₁ : Y₁ → W₁) (proj₂ : Y₂ → W₂) (proj : X → W)
    (hD : ∀ u₁ u₂, D (E₁ u₁ + E₂ u₂) = ι₁ (D₁ u₁) + ι₂ (D₂ u₂))
    (h1 : ∃ B₁ : Y₁ →L[ℝ] Z₁, ∀ y, D₁ (B₁ y) = proj₁ y)
    (h2 : ∃ B₂ : Y₂ →L[ℝ] Z₂, ∀ y, D₂ (B₂ y) = proj₂ y)
    (hsplit : ∃ (s₁ : X →L[ℝ] Y₁) (s₂ : X →L[ℝ] Y₂),
      ∀ x, ι₁ (proj₁ (s₁ x)) + ι₂ (proj₂ (s₂ x)) = proj x) :
    ∃ B : X →L[ℝ] Z, ∀ x, D (B x) = proj x := by
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  obtain ⟨s₁, s₂, hsp⟩ := hsplit
  refine ⟨E₁.comp (B₁.comp s₁) + E₂.comp (B₂.comp s₂), fun x ↦ ?_⟩
  change D (E₁ (B₁ (s₁ x)) + E₂ (B₂ (s₂ x))) = proj x
  rw [hD, hB₁, hB₂, hsp]

/-- **Zero-cutoff two-domain Bogovskii gluing (`1 ≤ p ≤ ∞`):** if bounded open sets
$A, B \subset \mathbb{R}^3$ have nonempty intersection and each admits a bounded linear right
inverse of `sobolevDivW1p0L`, then so does `A ⊔ B`. -/
theorem exists_bogovskii_union_lq {A B : Opens (EuclideanSpace ℝ (Fin 3))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)]
    (hA_bdd : Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin 3))))
    (hB_bdd : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin 3))))
    (hAB : ((A : Set (EuclideanSpace ℝ (Fin 3))) ∩ (B : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (hA : ∃ BA : lpZeroMeanSubmodule A p →L[ℝ] W1p0Vec A p,
      ∀ f : lpZeroMeanSubmodule A p, sobolevDivW1p0L (Ω := A) (BA f) =
        (f : Lp ℝ p (volume.restrict (A : Set (EuclideanSpace ℝ (Fin 3))))))
    (hB : ∃ BB : lpZeroMeanSubmodule B p →L[ℝ] W1p0Vec B p,
      ∀ f : lpZeroMeanSubmodule B p, sobolevDivW1p0L (Ω := B) (BB f) =
        (f : Lp ℝ p (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))))) :
    ∃ BU : lpZeroMeanSubmodule (A ⊔ B) p →L[ℝ] W1p0Vec (A ⊔ B) p,
      ∀ f : lpZeroMeanSubmodule (A ⊔ B) p, sobolevDivW1p0L (Ω := A ⊔ B) (BU f) =
        (f : Lp ℝ p (volume.restrict
          ((A ⊔ B : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))) :=
  glue_right_inverse_lq
    (X := lpZeroMeanSubmodule (A ⊔ B) p)
    (Y₁ := lpZeroMeanSubmodule A p) (Y₂ := lpZeroMeanSubmodule B p)
    (Z₁ := W1p0Vec A p) (Z₂ := W1p0Vec B p) (Z := W1p0Vec (A ⊔ B) p)
    (w1p0VecExtendByZeroL (le_sup_left : A ≤ A ⊔ B))
    (w1p0VecExtendByZeroL (le_sup_right : B ≤ A ⊔ B))
    (sobolevDivW1p0L (Ω := A)) (sobolevDivW1p0L (Ω := B)) (sobolevDivW1p0L (Ω := A ⊔ B))
    (extendByZeroLpₗᵢ ℝ volume A.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_sup_left : A ≤ A ⊔ B)))
    (extendByZeroLpₗᵢ ℝ volume B.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_sup_right : B ≤ A ⊔ B)))
    Subtype.val Subtype.val Subtype.val
    (sobolevDivW1p0L_add_extend (le_sup_left : A ≤ A ⊔ B) (le_sup_right : B ≤ A ⊔ B))
    hA hB (exists_union_zeroMean_split_lq hA_bdd hB_bdd hAB)

end UnionGluingLq

/-! ## Section 3: Finite-Graph Leaf Peeling and Bounded Connected Lipschitz Bogovskii -/

section LipschitzBogovskiiLq

private def IsGraphWalk {ι : Type*} (Adj : ι → ι → Prop) (s : Finset ι)
    (u v : ι) (L : List ι) : Prop :=
  L ≠ [] ∧ L.head? = some u ∧ L.getLast? = some v ∧ (∀ x ∈ L, x ∈ s) ∧ L.IsChain Adj

private def GraphConnected {ι : Type*} (Adj : ι → ι → Prop) (s : Finset ι) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, ∃ L : List ι, IsGraphWalk Adj s u v L

private lemma isGraphWalk_reverse {ι : Type*} {Adj : ι → ι → Prop}
    (hsym : ∀ a b, Adj a b → Adj b a) {s : Finset ι} {u v : ι} {L : List ι}
    (hL : IsGraphWalk Adj s u v L) : IsGraphWalk Adj s v u L.reverse := by
  obtain ⟨hne, hhead, hlast, hsub, hchain⟩ := hL
  refine ⟨List.reverse_ne_nil_iff.mpr hne, ?_, ?_, fun x hx ↦ hsub x (List.mem_reverse.mp hx), ?_⟩
  · rwa [List.head?_reverse]
  · rwa [List.getLast?_reverse]
  · rw [List.isChain_reverse]
    exact hchain.imp fun {a b} hab ↦ hsym a b hab

private lemma isGraphWalk_trans {ι : Type*} {Adj : ι → ι → Prop} {s : Finset ι}
    {u w v : ι} {L₁ L₂ : List ι}
    (h1 : IsGraphWalk Adj s u w L₁) (h2 : IsGraphWalk Adj s w v L₂) :
    ∃ L : List ι, IsGraphWalk Adj s u v L := by
  obtain ⟨hne1, hh1, hl1, hs1, hc1⟩ := h1
  obtain ⟨hne2, hh2, hl2, hs2, hc2⟩ := h2
  cases L₂ with
  | nil => exact absurd rfl hne2
  | cons x rest =>
    have hxw : x = w := Option.some.inj (by simpa using hh2)
    rcases hxw with rfl
    cases rest with
    | nil =>
      have hvw : x = v := Option.some.inj (by simpa using hl2)
      rcases hvw with rfl
      exact ⟨L₁, hne1, hh1, hl1, hs1, hc1⟩
    | cons y rest' =>
      refine ⟨L₁ ++ y :: rest', by simp [hne1], ?_, ?_, ?_, ?_⟩
      · rwa [List.head?_append_of_ne_nil _ hne1]
      · simpa [List.getLast?_append_of_ne_nil] using hl2
      · intro z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · exact hs1 z hz1
        · exact hs2 z (List.mem_cons_of_mem _ hz2)
      · rw [List.isChain_append]
        refine ⟨hc1, (List.isChain_cons_cons.mp hc2).2, fun a ha b hb ↦ ?_⟩
        have haw : a = x := Option.some.inj (ha.symm.trans hl1)
        have hby : b = y := (Option.some.inj (by simpa using hb)).symm
        rw [haw, hby]
        exact (List.isChain_cons_cons.mp hc2).1

private lemma isGraphWalk_split_first {ι : Type*} [DecidableEq ι] {Adj : ι → ι → Prop}
    {s : Finset ι} {a : ι} :
    ∀ {L : List ι} {u v : ι}, IsGraphWalk Adj s u v L → a ∈ L → u ≠ a →
      ∃ w ∈ s.erase a, Adj w a ∧ ∃ M : List ι, IsGraphWalk Adj (s.erase a) u w M := by
  intro L
  induction L with
  | nil => intro u v hL; exact absurd rfl hL.1
  | cons x rest ih =>
    intro u v hL ha hua
    obtain ⟨_, hh, hl, hsub, hchain⟩ := hL
    have hxu : x = u := Option.some.inj (by simpa using hh)
    rcases hxu with rfl
    cases rest with
    | nil =>
      rcases List.mem_singleton.mp ha with rfl
      exact absurd rfl hua
    | cons y rest' =>
      have hxy : Adj x y := (List.isChain_cons_cons.mp hchain).1
      have hrest : IsGraphWalk Adj s y v (y :: rest') :=
        ⟨List.cons_ne_nil _ _, rfl, by simpa using hl,
          fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz), (List.isChain_cons_cons.mp hchain).2⟩
      by_cases hya : y = a
      · subst hya
        have hx_er : x ∈ s.erase y := Finset.mem_erase.mpr ⟨hua, hsub x (List.mem_cons_self ..)⟩
        exact ⟨x, hx_er, hxy, [x], List.cons_ne_nil _ _, rfl, rfl,
          fun z hz ↦ by rcases List.mem_singleton.mp hz with rfl; exact hx_er,
          List.isChain_singleton _⟩
      · have ha_rest : a ∈ y :: rest' := by
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact absurd rfl hua
          · exact hmem
        obtain ⟨w, hw_er, hwa, M, hM⟩ := ih hrest ha_rest hya
        have hx_er : x ∈ s.erase a := Finset.mem_erase.mpr ⟨hua, hsub x (List.mem_cons_self ..)⟩
        refine ⟨w, hw_er, hwa, x :: M, List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
        · rw [List.getLast?_cons, hM.2.2.1]; rfl
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzm
          · exact hx_er
          · exact hM.2.2.2.1 z hzm
        · rw [List.isChain_cons]
          refine ⟨fun z hz ↦ ?_, hM.2.2.2.2⟩
          have hzy : z = y := Option.some.inj (hz.symm.trans hM.2.1)
          rwa [hzy]

private lemma isGraphWalk_prefix_of_mem {ι : Type*} {Adj : ι → ι → Prop} {t : Finset ι} :
    ∀ {L : List ι} {r v w : ι}, IsGraphWalk Adj t r v L → w ∈ L →
      ∃ M : List ι, IsGraphWalk Adj t r w M := by
  intro L
  induction L with
  | nil => intro r v w hL; exact absurd rfl hL.1
  | cons x rest ih =>
    intro r v w hL hw
    obtain ⟨_, hh, hl, hsub, hchain⟩ := hL
    have hxr : x = r := Option.some.inj (by simpa using hh)
    rcases List.mem_cons.mp hw with hwx | hw_rest
    · exact ⟨[x], List.cons_ne_nil _ _, by simp [hxr], by simp [hwx],
        fun z hz ↦ by
          rw [List.mem_singleton.mp hz]
          exact hsub x (List.mem_cons_self ..),
        List.isChain_singleton _⟩
    · cases rest with
      | nil => exact absurd hw_rest (List.not_mem_nil)
      | cons y rest' =>
        have hxy : Adj x y := (List.isChain_cons_cons.mp hchain).1
        have hrest : IsGraphWalk Adj t y v (y :: rest') :=
          ⟨List.cons_ne_nil _ _, rfl, by simpa using hl,
            fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz), (List.isChain_cons_cons.mp hchain).2⟩
        obtain ⟨M, hM⟩ := ih hrest hw_rest
        refine ⟨x :: M, List.cons_ne_nil _ _, by simp [hxr], ?_, ?_, ?_⟩
        · rw [List.getLast?_cons, hM.2.2.1]; rfl
        · intro z hz
          rcases List.mem_cons.mp hz with hzx | hzm
          · rw [hzx]; exact hsub x (List.mem_cons_self ..)
          · exact hM.2.2.2.1 z hzm
        · rw [List.isChain_cons]
          refine ⟨fun z hz ↦ ?_, hM.2.2.2.2⟩
          have hzy : z = y := Option.some.inj (hz.symm.trans hM.2.1)
          rwa [hzy]

private lemma exists_nonCutVertex_of_graphConnected {ι : Type*} [DecidableEq ι]
    {Adj : ι → ι → Prop} (hsym : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a)
    {s : Finset ι} (hconn : GraphConnected Adj s) (hcard : 2 ≤ s.card) :
    ∃ a ∈ s, (∃ b ∈ s.erase a, Adj a b) ∧ GraphConnected Adj (s.erase a) := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ L : List ι, L.length = k ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ s) ∧ L.IsChain Adj
  have hP1 : P 1 := by
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact ⟨[x₀], rfl, List.nodup_singleton _, fun x hx ↦ by
      rcases List.mem_singleton.mp hx with rfl; exact hx₀, List.isChain_singleton _⟩
  let m : ℕ := Nat.findGreatest P s.card
  have hm_ge1 : 1 ≤ m := Nat.le_findGreatest (by omega) hP1
  have hm_P : P m := Nat.findGreatest_spec (m := 1) (by omega) hP1
  have hm_max : ∀ k, m < k → ¬ P k := fun k hk hPk ↦ by
    obtain ⟨M, hMlen, hMnodup, hMsub, hMchain⟩ := hPk
    have hk_le : k ≤ s.card := by
      rw [← hMlen, ← List.toFinset_card_of_nodup hMnodup]
      exact Finset.card_le_card fun x hx ↦ hMsub x (List.mem_toFinset.mp hx)
    exact Nat.findGreatest_is_greatest hk hk_le ⟨M, hMlen, hMnodup, hMsub, hMchain⟩
  obtain ⟨L, hL_len, hL_nodup, hL_sub, hL_chain⟩ := hm_P
  have hL_ne : L ≠ [] := by intro h; rw [h, List.length_nil] at hL_len; omega
  let a : ι := L.getLast hL_ne
  have ha_mem : a ∈ L := List.getLast_mem hL_ne
  have ha_s : a ∈ s := hL_sub a ha_mem
  have hnbr_in_L : ∀ w ∈ s, Adj a w → w ∈ L := fun w hw haw ↦ by
    by_contra hwL
    have hPsucc : P (m + 1) := by
      refine ⟨L ++ [w], by simp [hL_len], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hL_nodup, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
        rcases List.mem_singleton.mp hy with rfl
        exact hwL (hxy ▸ hx)
      · intro x hx
        rcases List.mem_append.mp hx with hxL | hxw
        · exact hL_sub x hxL
        · rcases List.mem_singleton.mp hxw with rfl; exact hw
      · rw [List.isChain_append]
        refine ⟨hL_chain, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
        have hxa : x = a :=
          (Option.some.inj ((List.getLast?_eq_some_getLast hL_ne).symm.trans hx)).symm
        have hyw : y = w := (Option.some.inj (by simpa using hy)).symm
        rwa [hxa, hyw]
    exact hm_max (m + 1) (Nat.lt_succ_self m) hPsucc
  have hL_split : L = L.dropLast ++ [a] := (List.dropLast_append_getLast hL_ne).symm
  have ha_notMem_drop : a ∉ L.dropLast := by
    have hnd := hL_nodup
    rw [hL_split, List.nodup_append] at hnd
    intro ha_d
    exact hnd.2.2 a ha_d a (List.mem_singleton_self a) rfl
  have hnbr_in_drop : ∀ w ∈ s, Adj a w → w ∈ L.dropLast := fun w hw haw ↦ by
    have hwL := hnbr_in_L w hw haw
    rw [hL_split, List.mem_append, List.mem_singleton] at hwL
    rcases hwL with hwd | rfl
    · exact hwd
    · exact absurd haw (hirr a)
  have hdeg : ∃ b ∈ s.erase a, Adj a b := by
    obtain ⟨v, hv_s, hva⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) a
    obtain ⟨M, hMne, hMh, hMl, hMsub, hMc⟩ := hconn a ha_s v hv_s
    cases M with
    | nil => exact absurd rfl hMne
    | cons x rest =>
      have hxa : x = a := Option.some.inj (by simpa using hMh)
      subst hxa
      cases rest with
      | nil =>
        have hav : a = v := Option.some.inj (by simpa using hMl)
        exact absurd hav.symm hva
      | cons b rest' =>
        have hab : Adj a b := (List.isChain_cons_cons.mp hMc).1
        have hba : b ≠ a := fun h ↦ hirr a (h ▸ hab)
        have hb_mem : b ∈ s := hMsub b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact ⟨b, Finset.mem_erase.mpr ⟨hba, hb_mem⟩, hab⟩
  obtain ⟨b₀, hb₀_er, hab₀⟩ := hdeg
  have hdrop_ne : L.dropLast ≠ [] := by
    intro hemp
    have hb₀_d := hnbr_in_drop b₀ (Finset.mem_of_mem_erase hb₀_er) hab₀
    rw [hemp] at hb₀_d
    exact List.not_mem_nil hb₀_d
  let r : ι := L.dropLast.head hdrop_ne
  let r' : ι := L.dropLast.getLast hdrop_ne
  have hdrop_walk : IsGraphWalk Adj (s.erase a) r r' L.dropLast := by
    refine ⟨hdrop_ne, List.head?_eq_some_head hdrop_ne, List.getLast?_eq_some_getLast hdrop_ne,
      fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxa ↦ ha_notMem_drop (hxa ▸ hx),
        hL_sub x (List.dropLast_subset L hx)⟩, ?_⟩
    have hc := hL_chain
    rw [hL_split, List.isChain_append] at hc
    exact hc.1
  have hr_er : r ∈ s.erase a := hdrop_walk.2.2.2.1 r (List.head_mem hdrop_ne)
  have hr_s : r ∈ s := Finset.mem_of_mem_erase hr_er
  have hreach_r : ∀ u ∈ s.erase a, ∃ M : List ι, IsGraphWalk Adj (s.erase a) u r M := by
    intro u hu_er
    obtain ⟨hua, hu_s⟩ := Finset.mem_erase.mp hu_er
    obtain ⟨M, hM⟩ := hconn u hu_s r hr_s
    by_cases haM : a ∈ M
    · obtain ⟨w, hw_er, hwa, M₁, hM₁⟩ := isGraphWalk_split_first hM haM hua
      have hw_drop : w ∈ L.dropLast :=
        hnbr_in_drop w (Finset.mem_of_mem_erase hw_er) (hsym w a hwa)
      obtain ⟨M₂, hM₂⟩ := isGraphWalk_prefix_of_mem hdrop_walk hw_drop
      exact isGraphWalk_trans hM₁ (isGraphWalk_reverse hsym hM₂)
    · refine ⟨M, hM.1, hM.2.1, hM.2.2.1, fun x hx ↦ Finset.mem_erase.mpr ?_, hM.2.2.2.2⟩
      exact ⟨fun hxa ↦ haM (hxa ▸ hx), hM.2.2.2.1 x hx⟩
  refine ⟨a, ha_s, ⟨b₀, hb₀_er, hab₀⟩, fun u hu v hv ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := hreach_r u hu
  obtain ⟨M₂, hM₂⟩ := hreach_r v hv
  exact isGraphWalk_trans hM₁ (isGraphWalk_reverse hsym hM₂)

private lemma graphConnected_cover_of_isConnected {N : ℕ} {D : Set Euc3}
    {U : Fin N → Set Euc3} (hU_open : ∀ i, IsOpen (U i))
    (hU_ne : ∀ i, (U i).Nonempty) (hU_union : (⋃ i, U i) = D) (hconn : IsConnected D) :
    GraphConnected (fun i j : Fin N ↦ i ≠ j ∧ (U i ∩ U j).Nonempty) Finset.univ := by
  classical
  let Adj : Fin N → Fin N → Prop := fun i j ↦ i ≠ j ∧ (U i ∩ U j).Nonempty
  intro u _ v _
  let C : Finset (Fin N) :=
    Finset.univ.filter fun w ↦ ∃ L : List (Fin N), IsGraphWalk Adj Finset.univ u w L
  have huC : u ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨[u], List.cons_ne_nil _ _, rfl, rfl, fun _ _ ↦ Finset.mem_univ _,
      List.isChain_singleton _⟩
  let O₁ : Set Euc3 := ⋃ i ∈ C, U i
  let O₂ : Set Euc3 := ⋃ i ∈ Finset.univ \ C, U i
  have hO₁_open : IsOpen O₁ := isOpen_biUnion fun i _ ↦ hU_open i
  have hO₂_open : IsOpen O₂ := isOpen_biUnion fun i _ ↦ hU_open i
  have hD_sub : D ⊆ O₁ ∪ O₂ := by
    intro x hx
    rw [← hU_union] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    by_cases hiC : i ∈ C
    · exact Or.inl (mem_biUnion hiC hi)
    · exact Or.inr (mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiC⟩) hi)
  have hdisj : Disjoint O₁ O₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, hiC, hxi⟩ := mem_iUnion₂.mp hx1
    obtain ⟨j, hjC, hxj⟩ := mem_iUnion₂.mp hx2
    have hj_not : j ∉ C := (Finset.mem_sdiff.mp hjC).2
    have hij : i ≠ j := fun h ↦ hj_not (h ▸ hiC)
    have hadj : Adj i j := ⟨hij, ⟨x, hxi, hxj⟩⟩
    obtain ⟨L, hL⟩ := (Finset.mem_filter.mp hiC).2
    have hwalk_ij : IsGraphWalk Adj Finset.univ i j [i, j] :=
      ⟨List.cons_ne_nil _ _, rfl, rfl, fun _ _ ↦ Finset.mem_univ _,
        List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩⟩
    obtain ⟨L', hL'⟩ := isGraphWalk_trans hL hwalk_ij
    exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, L', hL'⟩)
  have hO₁_ne : (D ∩ O₁).Nonempty := by
    obtain ⟨x, hx⟩ := hU_ne u
    exact ⟨x, hU_union ▸ mem_iUnion.mpr ⟨u, hx⟩, mem_biUnion huC hx⟩
  have hD_O₁ : D ⊆ O₁ := by
    have hnot : ¬ (D ∩ O₂).Nonempty := by
      intro hO₂_ne
      have hinter := hconn.isPreconnected O₁ O₂ hO₁_open hO₂_open hD_sub hO₁_ne hO₂_ne
      obtain ⟨x, _, hx1, hx2⟩ := hinter
      exact Set.disjoint_left.mp hdisj hx1 hx2
    intro x hx
    rcases hD_sub hx with hx1 | hx2
    · exact hx1
    · exact absurd ⟨x, hx, hx2⟩ hnot
  obtain ⟨x, hxv⟩ := hU_ne v
  have hxO₁ : x ∈ O₁ := hD_O₁ (hU_union ▸ mem_iUnion.mpr ⟨v, hxv⟩)
  obtain ⟨i, hiC, hxi⟩ := mem_iUnion₂.mp hxO₁
  obtain ⟨L, hL⟩ := (Finset.mem_filter.mp hiC).2
  by_cases hiv : i = v
  · subst hiv; exact ⟨L, hL⟩
  · have hwalk_iv : IsGraphWalk Adj Finset.univ i v [i, v] :=
      ⟨List.cons_ne_nil _ _, rfl, rfl, fun _ _ ↦ Finset.mem_univ _,
        List.isChain_cons_cons.mpr ⟨⟨hiv, ⟨x, hxi, hxv⟩⟩, List.isChain_singleton _⟩⟩
    exact isGraphWalk_trans hL hwalk_iv

private def HasBogovskiiLqOn (q : ℝ) (U : Set Euc3) : Prop :=
  ∃ (hU : IsOpen U) (hq1 : 1 ≤ ENNReal.ofReal q),
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨hq1⟩
    let Ω : Opens Euc3 := ⟨U, hU⟩
    ∃ B : lpZeroMeanSubmodule Ω (ENNReal.ofReal q) →L[ℝ] W1p0Vec Ω (ENNReal.ofReal q),
      ∀ f : lpZeroMeanSubmodule Ω (ENNReal.ofReal q),
        sobolevDivW1p0L (B f) = (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict U))

private lemma hasBogovskiiLqOn_of_starShaped {U : Set Euc3}
    {x₀ : Euc3} {r₀ R₁ q : ℝ} (hU : IsStarShapedBall U x₀ r₀ R₁) (hq : 1 < q) :
    HasBogovskiiLqOn q U := by
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  exact ⟨(isStarShapedBall_iff.mp hU).1, hq1, exists_bogovskii_starShaped_lq hU hq⟩

private lemma hasBogovskiiLqOn_union {q : ℝ} {A B : Set Euc3}
    (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B)
    (hAB : (A ∩ B).Nonempty) (hA : HasBogovskiiLqOn q A) (hB : HasBogovskiiLqOn q B) :
    HasBogovskiiLqOn q (A ∪ B) := by
  obtain ⟨hAo, hq1, hBA⟩ := hA
  obtain ⟨hBo, hq1', hBB⟩ := hB
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hq1⟩
  let ΩA : Opens Euc3 := ⟨A, hAo⟩
  let ΩB : Opens Euc3 := ⟨B, hBo⟩
  refine ⟨hAo.union hBo, hq1, exists_bogovskii_of_opens_eq_lq (Ω₁ := ΩA ⊔ ΩB) rfl
    (exists_bogovskii_union_lq (A := ΩA) (B := ΩB) hA_bdd hB_bdd hAB hBA hBB)⟩

private lemma exists_bogovskii_finset_iUnion_lq {N : ℕ} {U : Fin N → Set Euc3}
    {x₀ : Fin N → Euc3} {r₀ R₁ : Fin N → ℝ}
    (hstar : ∀ i, IsStarShapedBall (U i) (x₀ i) (r₀ i) (R₁ i)) {q : ℝ} (hq : 1 < q) :
    ∀ (n : ℕ) (s : Finset (Fin N)),
      s.card = n + 1 →
      GraphConnected (fun i j : Fin N ↦ i ≠ j ∧ (U i ∩ U j).Nonempty) s →
      HasBogovskiiLqOn q (⋃ i ∈ s, U i) := by
  classical
  let Adj : Fin N → Fin N → Prop := fun i j ↦ i ≠ j ∧ (U i ∩ U j).Nonempty
  have hsym : ∀ a b, Adj a b → Adj b a := fun a b ⟨hne, hne'⟩ ↦
    ⟨hne.symm, by rwa [inter_comm]⟩
  have hirr : ∀ a, ¬ Adj a a := fun a ⟨hne, _⟩ ↦ hne rfl
  have hU_bdd : ∀ i, Bornology.IsBounded (U i) := fun i ↦
    isBounded_ball.subset (isStarShapedBall_iff.mp (hstar i)).2.2.2.2.1
  intro n
  induction n with
  | zero =>
    intro s hcard _
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    simpa only [Finset.mem_singleton, iUnion_iUnion_eq_left] using
      hasBogovskiiLqOn_of_starShaped (hstar i) hq
  | succ n ih =>
    intro s hcard hconn
    obtain ⟨a, ha_s, ⟨b, hb_er, hab⟩, hconn_er⟩ :=
      exists_nonCutVertex_of_graphConnected hsym hirr hconn (by omega)
    have hcard_er : (s.erase a).card = n + 1 := by
      rw [Finset.card_erase_of_mem ha_s, hcard]; omega
    have hB_bdd : Bornology.IsBounded (⋃ i ∈ s.erase a, U i) :=
      (Bornology.isBounded_biUnion_finset (s.erase a)).mpr fun i _ ↦ hU_bdd i
    have hAB : (U a ∩ ⋃ i ∈ s.erase a, U i).Nonempty := by
      obtain ⟨x, hxa, hxb⟩ := hab.2
      exact ⟨x, hxa, mem_biUnion hb_er hxb⟩
    have hunion_eq : U a ∪ (⋃ i ∈ s.erase a, U i) = ⋃ i ∈ s, U i := by
      ext x
      simp only [mem_union, mem_iUnion, exists_prop]
      constructor
      · rintro (hxa | ⟨i, hi_er, hxi⟩)
        · exact ⟨a, ha_s, hxa⟩
        · exact ⟨i, Finset.mem_of_mem_erase hi_er, hxi⟩
      · rintro ⟨i, hi_s, hxi⟩
        by_cases hia : i = a
        · exact Or.inl (hia ▸ hxi)
        · exact Or.inr ⟨i, Finset.mem_erase.mpr ⟨hia, hi_s⟩, hxi⟩
    rw [← hunion_eq]
    exact hasBogovskiiLqOn_union (hU_bdd a) hB_bdd hAB
      (hasBogovskiiLqOn_of_starShaped (hstar a) hq) (ih (s.erase a) hcard_er hconn_er)

/-- **Bogovskii right inverse on every bounded connected Lipschitz domain (`1 < q < ∞`):**
for every bounded connected Lipschitz domain $D \subset \mathbb{R}^3$ and every $1 < q < \infty$,
there exists a continuous linear operator $\mathrm{Bog} : L^q_0(D) \to W^{1,q}_0(D; \mathbb{R}^3)$
satisfying $\mathrm{div}(\mathrm{Bog}\, f) = f$ for all $f \in L^q_0(D)$ (Lemma 2.1 of
`arXiv:2504.17285v1`). -/
theorem exists_bogovskii_isBoundedLipschitzDomain_lq {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsBoundedLipschitzDomain D) (hconn : IsConnected D) {q : ℝ} (hq : 1 < q) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨D, hD.isOpen⟩
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
    ∃ B : lpZeroMeanSubmodule Ω (ENNReal.ofReal q) →L[ℝ] W1p0Vec Ω (ENNReal.ofReal q),
      ∀ f : lpZeroMeanSubmodule Ω (ENNReal.ofReal q),
        sobolevDivW1p0L (B f) = (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict D)) := by
  intro Ω
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  obtain ⟨N, V, x₀, r₀, R₁, _, _, hV_cov, hstar, _, _⟩ :=
    exists_starShaped_cover_of_isBoundedLipschitzDomain hD
  let U : Fin N → Set Euc3 := fun i ↦ D ∩ V i
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ (isStarShapedBall_iff.mp (hstar i)).1
  have hU_ne : ∀ i, (U i).Nonempty := fun i ↦ by
    obtain ⟨_, hr₀, _, hin, _, _⟩ := isStarShapedBall_iff.mp (hstar i)
    exact ⟨x₀ i, hin (mem_ball_self hr₀)⟩
  have hU_union : (⋃ i, U i) = D := by
    ext x
    simp only [U, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨_, hxD, _⟩; exact hxD
    · intro hxD
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hV_cov (subset_closure hxD))
      exact ⟨i, hxD, hxi⟩
  have hN_pos : 0 < N := by
    obtain ⟨x, hxD⟩ := hconn.nonempty
    obtain ⟨i, _⟩ := mem_iUnion.mp (hU_union ▸ hxD)
    exact Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i)
  have hcard : (Finset.univ : Finset (Fin N)).card = (N - 1) + 1 := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hgc := graphConnected_cover_of_isConnected hU_open hU_ne hU_union hconn
  have hRes := exists_bogovskii_finset_iUnion_lq hstar hq (N - 1) Finset.univ hcard hgc
  have hbi : (⋃ i ∈ (Finset.univ : Finset (Fin N)), U i) = D := by
    simpa only [Finset.mem_univ, iUnion_true] using hU_union
  rw [hbi] at hRes
  obtain ⟨_, _, B, hB⟩ := hRes
  exact ⟨B, hB⟩

end LipschitzBogovskiiLq

end Papers.arxiv_2504_17285

end
end
