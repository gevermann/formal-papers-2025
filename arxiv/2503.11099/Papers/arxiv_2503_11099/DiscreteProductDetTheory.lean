module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2503_11099.DiscreteProductIS
public import Papers.arxiv_2503_11099.ExtensionDistance
public import Papers.arxiv_2503_11099.Preliminaries

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Theory and Cell Recurrence for Deterministic Product TV Algorithm

Formalization of the abstract sequential discretization algorithm,
the sub-`σ`-algebra conditional-expectation invariant (Section 7.5), its correctness theorem,
and the deterministic two-pointer dynamic programming
cell-mass recurrence used by the deterministic `RealRAMProg` algorithm
in `DiscreteProductDet.lean` for `arXiv:2503.11099v1`.

## Main declarations

* `disProdRatio`, `disProdY`, `disProdYtilde`, `disProdCoordSigma`, `disProdPrefixSigma`:
  coordinate Radon–Nikodym ratios, sequentially discretized product ratios, and coordinate / prefix
  sub-`σ`-algebras on `Fin n → Fin M`.
* `disProdY_exists_subSigma_condExp`, `tvFunctional_disProdY_le_probTVDist`: Section 7.5
  inductive invariant showing `Y_i` is a conditional expectation of `∏ j ≤ i, R j` and satisfies
  `TV(Y_i) ≤ d_TV(P, Q)`.
* `abs_tvFunctional_disProdYtilde_sub_le`, `isDisProdTVApprox_disProdYtilde`: telescoping
  extension-distance correctness proof.
* `disProdCellQ`, `disProdCellP`, `disProdCellMean`, `disProdCell_zero`, `disProdCell_succ`,
  `disProdCellMean_strictMono`, `tvFunctional_disProdYtilde_eq_sum_max`: DP cell-mass
  recurrence, strict monotonicity of cell means, and discretized TV functional decomposition.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 2 (lines 417–419): `\label{lem:alg1}`.
* Section 3 (`sec:tv-dist-estim`, lines 672–742): `\label{thm-alg-dis-prod-correct}`,
  `\label{alg-dis-prod-tv}`.
* Section 7.5 (lines 2091–2158): omitted conditional-expectation induction for
  `\label{thm-alg-dis-prod-correct}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2503_11099

/-! ### 1. Abstract Sequential Discretization and Sub-`σ`-Algebra Invariant -/

section AbstractAlgDisProd

private lemma finite_setIntegral_setOf {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (p : Ω → Prop)
    [DecidablePred p] :
    ∫ x in {x | p x}, f x ∂μ = ∑ x : Ω, if p x then μ.real {x} * f x else 0 := by
  rw [show {x | p x} = ⋃ x ∈ Finset.univ.filter p, ({x} : Set Ω) by ext x; simp,
    integral_biUnion_finset (Finset.univ.filter p) (fun x _ ↦ measurableSet_singleton x)
      (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h) (fun _ _ ↦ Integrable.of_finite.integrableOn),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs; swap; · rfl
  rw [setIntegral_congr_fun (measurableSet_singleton x) (g := fun _ ↦ f x)
    fun _ hy ↦ by rw [Set.mem_singleton_iff.mp hy], setIntegral_const, smul_eq_mul]

private lemma finite_measureReal_setOf {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (p : Ω → Prop)
    [DecidablePred p] : μ.real {x | p x} = ∑ x : Ω, if p x then μ.real {x} else 0 := by
  simpa [setIntegral_const, smul_eq_mul, Measure.real] using
    finite_setIntegral_setOf μ (fun _ ↦ 1) p

private lemma gdCellMean_eq_setIntegral_div {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) {Q : Measure Ω}
    [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R) {c : GdCell (gdNumSteps γ δ)}
    (hpos : Q.real {x | gdCellIndex γ δ (R x) = c} ≠ 0) :
    gdCellMean γ δ Q R c = (∫ x in {x | gdCellIndex γ δ (R x) = c}, R x ∂Q) /
      Q.real {x | gdCellIndex γ δ (R x) = c} := by
  let E := {x | gdCellIndex γ δ (R x) = c}
  let B := {x | gdCellIndex γ δ (Q[R | gdSigmaAlgebra γ δ R] x) = c}
  have hae : E =ᵐ[Q] B := by
    simpa only [E, B, gdDiscretize_def] using ae_eq_gdCellIndex_gdDiscretize hγ₀ hγ₁ hδ₀ hR c
  have hmE : MeasurableSet E :=
    ((measurable_gdCellIndex hγ₀ hγ₁ hδ₀).comp hR.measurable) (measurableSet_singleton c)
  have hmB : MeasurableSet[gdSigmaAlgebra γ δ R] B := ((measurable_gdCellIndex hγ₀ hγ₁ hδ₀).comp
    stronglyMeasurable_condExp.measurable) (measurableSet_singleton c)
  have hint : ∫ x in E, gdDiscretize γ δ Q R x ∂Q = ∫ x in E, R x ∂Q := by
    rw [setIntegral_congr_set hae, gdDiscretize_def, setIntegral_condExp
        (gdSigmaAlgebra_le hγ₀ hγ₁ hδ₀ hR.measurable) hR.integrable hmB,
      setIntegral_congr_set hae.symm]
  have hE : ∫ x in E, gdDiscretize γ δ Q R x ∂Q = Q.real E * gdCellMean γ δ Q R c := by
    have hae_E : ∀ᵐ x ∂Q, x ∈ E → gdDiscretize γ δ Q R x = gdCellMean γ δ Q R c := by
      filter_upwards [gdDiscretize_ae_eq_gdCellMean hγ₀ hγ₁ hδ₀ hR] with x hx hxE
      exact hx.trans (congrArg (gdCellMean γ δ Q R) hxE)
    rw [setIntegral_congr_ae hmE hae_E, setIntegral_const, smul_eq_mul]
  rw [← hE.symm.trans hint]; exact (mul_div_cancel_left₀ _ hpos).symm

private lemma eq_of_measurable_comap {α β γ : Type*} [mβ : MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {f : α → β} {h : α → γ}
    (hm : @Measurable α γ (MeasurableSpace.comap f mβ) _ h) {x x' : α} (hf : f x = f x') :
    h x = h x' := by
  obtain ⟨T, _, hT⟩ := hm (measurableSet_singleton (h x'))
  exact (Set.ext_iff.mp hT x).mp
    (by simpa only [Set.mem_preimage, hf] using (Set.ext_iff.mp hT x').mpr rfl)

/-- Coordinate Radon–Nikodym ratio `R_i(x) = ratio (P i).toMeasure (Q i).toMeasure (x i)` on
`Fin n → Fin M`. -/
def disProdRatio {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (i : Fin n) (x : Fin n → Fin M) : ℝ :=
  ratio (P i).toMeasure (Q i).toMeasure (x i)
lemma disProdRatio_def {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (i : Fin n) (x : Fin n → Fin M) :
    disProdRatio P Q i x = ratio (P i).toMeasure (Q i).toMeasure (x i) := by rfl
lemma disProdRatio_nonneg {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (i : Fin n) (x : Fin n → Fin M) :
    0 ≤ disProdRatio P Q i x := ratio_nonneg _ _ _
lemma measurable_disProdRatio {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (i : Fin n) :
    Measurable (disProdRatio P Q i) := (measurable_ratio _ _).comp (measurable_pi_apply i)
/-- Sub-`σ`-algebra generated by coordinate ratio `R_i` on `Fin n → Fin M`. -/
@[instance_reducible]
def disProdCoordSigma {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (i : Fin n) :
    MeasurableSpace (Fin n → Fin M) :=
  MeasurableSpace.comap (disProdRatio P Q i) inferInstance
/-- Prefix projection onto coordinates `{j : Fin n // j.1 ≤ i}`. -/
def disProdPrefixProj (n M i : ℕ) (x : Fin n → Fin M) : {j : Fin n // j.1 ≤ i} → Fin M :=
  fun j ↦ x j.1
/-- Prefix sub-`σ`-algebra `H_i` generated by coordinates `j ≤ i` on `Fin n → Fin M`. -/
@[instance_reducible]
def disProdPrefixSigma (n M i : ℕ) : MeasurableSpace (Fin n → Fin M) :=
  MeasurableSpace.comap (disProdPrefixProj n M i) inferInstance
/-- Sequential ratio sequence `Y_i` of `alg-dis-prod-tv` on
`(Fin n → Fin M, discreteProdMeasure Q)`, indexed by `i : ℕ` (`0 ≤ i < n`). -/
def disProdY {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (γ δ : ℝ) : ℕ → (Fin n → Fin M) → ℝ
  | 0, x => if h : 0 < n then disProdRatio P Q ⟨0, h⟩ x else 1
  | i + 1, x => if h : i + 1 < n then
      gdDiscretize γ δ (discreteProdMeasure Q) (disProdY P Q γ δ i) x *
        disProdRatio P Q ⟨i + 1, h⟩ x else 1
/-- `(γ, δ)`-discretization `Ytilde_i = gdDiscretize γ δ (discreteProdMeasure Q) (disProdY ... i)`
at step `i`. -/
def disProdYtilde {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (γ δ : ℝ) (i : ℕ)
    (x : Fin n → Fin M) : ℝ :=
  gdDiscretize γ δ (discreteProdMeasure Q) (disProdY P Q γ δ i) x
lemma disProdY_zero {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (γ δ : ℝ) (hn : 0 < n) :
    disProdY P Q γ δ 0 = disProdRatio P Q ⟨0, hn⟩ := by ext x; simp [disProdY, hn]
lemma disProdY_succ {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (γ δ : ℝ) {i : ℕ} (hi : i + 1 < n) :
    disProdY P Q γ δ (i + 1) =
      fun x ↦ disProdYtilde P Q γ δ i x * disProdRatio P Q ⟨i + 1, hi⟩ x := by
  ext x; simp [disProdY, disProdYtilde, hi]
lemma disProdYtilde_def {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (γ δ : ℝ) (i : ℕ) :
    disProdYtilde P Q γ δ i = gdDiscretize γ δ (discreteProdMeasure Q) (disProdY P Q γ δ i) := by
  rfl
/-- Prefix product ratio `∏ j : Fin (i + 1), R ⟨j.1, _⟩` on `Fin n → Fin M`. -/
def disProdPrefixProdRatio {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (i : ℕ) (hi : i < n)
    (x : Fin n → Fin M) : ℝ :=
  ∏ j : Fin (i + 1), disProdRatio P Q ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩ x
/-- Suffix product ratio `S_i = ∏ j > i, R_j` on `Fin n → Fin M`. -/
def disProdTailRatio {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (i : ℕ) (x : Fin n → Fin M) : ℝ :=
  ∏ j : Fin n, if i < j.1 then disProdRatio P Q j x else 1

private lemma measurePreserving_prefix {n M : ℕ} (Q : Fin n → PMF (Fin M)) (i : ℕ) :
    MeasurePreserving
      (Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Fin M) (·.1 ≤ i))
      (discreteProdMeasure Q) (Measure.pi fun j : {j : Fin n // j.1 ≤ i} ↦ (Q j.1).toMeasure) :=
  (⟨measurable_fst, by simp⟩ : MeasurePreserving Prod.fst _ _).comp
    (measurePreserving_piEquivPiSubtypeProd (fun j ↦ (Q j).toMeasure) _)
private lemma disProdCoordSigma_le_prefix {n M : ℕ} (P Q : Fin n → PMF (Fin M))
    {j : Fin n} {i : ℕ} (hji : j.1 ≤ i) : disProdCoordSigma P Q j ≤ disProdPrefixSigma n M i := by
  rw [disProdCoordSigma, show disProdRatio P Q j = (fun u : {k : Fin n // k.1 ≤ i} → Fin M ↦
      ratio (P j).toMeasure (Q j).toMeasure (u ⟨j, hji⟩)) ∘ disProdPrefixProj n M i from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
private lemma disProdPrefixSigma_le_pi (n M i : ℕ) :
    disProdPrefixSigma n M i ≤ (inferInstance : MeasurableSpace (Fin n → Fin M)) :=
  (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1).comap_le
private lemma disProdPrefixSigma_mono {n M i k : ℕ} (hik : i ≤ k) :
    disProdPrefixSigma n M i ≤ disProdPrefixSigma n M k := by
  rw [disProdPrefixSigma, show disProdPrefixProj n M i = (fun (u : {j : Fin n // j.1 ≤ k} → Fin M)
      (j : {j : Fin n // j.1 ≤ i}) ↦ u ⟨j.1, j.2.trans hik⟩) ∘ disProdPrefixProj n M k from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
private lemma measurable_disProdPrefixProdRatio {n M : ℕ} (P Q : Fin n → PMF (Fin M))
    (i : ℕ) (hi : i < n) :
    Measurable[disProdPrefixSigma n M i] (disProdPrefixProdRatio P Q i hi) := by
  rw [show disProdPrefixProdRatio P Q i hi = (fun u : {k : Fin n // k.1 ≤ i} → Fin M ↦
      ∏ j : Fin (i + 1), ratio (P ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩).toMeasure
        (Q ⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩).toMeasure
        (u ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hi⟩, Nat.lt_succ_iff.mp j.2⟩)) ∘
      disProdPrefixProj n M i from rfl]
  exact (measurable_of_countable _).comp
    (@Measurable.of_comap_le _ _ (disProdPrefixSigma n M i) _ (disProdPrefixProj n M i) le_rfl)
private lemma isValidRatio_disProdPrefixProdRatio {n M : ℕ} (P Q : Fin n → PMF (Fin M))
    (i : ℕ) (hi : i < n) :
    IsValidRatio (discreteProdMeasure Q) (disProdPrefixProdRatio P Q i hi) := by
  rw [show disProdPrefixProdRatio P Q i hi = nFoldIndepProd (fun j : Fin n ↦
      if j.1 ≤ i then ratio (P j).toMeasure (Q j).toMeasure else fun _ ↦ 1) from by
    ext x; rw [disProdPrefixProdRatio, nFoldIndepProd_apply]
    simp_rw [fun j : Fin n ↦ show (if j.1 ≤ i then ratio (P j).toMeasure (Q j).toMeasure else
        fun _ ↦ 1) (x j) = if j.1 ≤ i then disProdRatio P Q j x else 1 by split_ifs <;> rfl,
      ← Finset.prod_filter (fun j : Fin n ↦ j.1 ≤ i) (fun j ↦ disProdRatio P Q j x)]
    exact Finset.prod_bij (fun (j : Fin (i + 1)) _ ↦ ⟨j.1, by omega⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)) (fun b hb ↦
        ⟨⟨b.1, Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl), discreteProdMeasure_def]
  exact IsValidRatio.nFoldIndepProd fun j ↦ by
    split_ifs; exacts [isValidRatio_ratio _ _, isValidRatio_const_one _]

private lemma setIntegral_inter_indep_prefix {n M : ℕ} (P Q : Fin n → PMF (Fin M))
    {i : ℕ} (hi : i + 1 < n) {h : (Fin n → Fin M) → ℝ}
    (hh : StronglyMeasurable[disProdPrefixSigma n M i] h)
    {A B : Set (Fin n → Fin M)} (hA : MeasurableSet[disProdPrefixSigma n M i] A)
    (hB : MeasurableSet[disProdCoordSigma P Q ⟨i + 1, hi⟩] B) :
    ∫ x in A ∩ B, h x ∂(discreteProdMeasure Q) =
      (discreteProdMeasure Q).real B * ∫ x in A, h x ∂(discreteProdMeasure Q) := by
  classical
  obtain ⟨A', _, rfl⟩ := hA; obtain ⟨B₀, _, rfl⟩ := hB; let p : Fin n → Prop := (·.1 ≤ i)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Fin M) p
  let h' u := h (e.symm (u, fun _ ↦ (P ⟨i + 1, hi⟩).support_nonempty.some))
  let B' : Set ({j : Fin n // ¬ p j} → Fin M) := {v | ratio (P ⟨i + 1, hi⟩).toMeasure
    (Q ⟨i + 1, hi⟩).toMeasure (v ⟨⟨i + 1, hi⟩, by dsimp [p]; omega⟩) ∈ B₀}
  let qLe (u : {j : Fin n // p j} → Fin M) := ∏ j, (Q j.1).toProbDist (u j)
  let qGt (v : {j : Fin n // ¬ p j} → Fin M) := ∏ j, (Q j.1).toProbDist (v j)
  have he₁ u v j : e.symm (u, v) j.1 = u j := congrFun (congrArg Prod.fst (e.apply_symm_apply _)) j
  have he₂ u v j : e.symm (u, v) j.1 = v j := congrFun (congrArg Prod.snd (e.apply_symm_apply _)) j
  have hqLe1 : ∑ u, qLe u = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ ↦ (Q _).isProbDist_toProbDist.sum_eq_one
  have hqGt1 : ∑ v, qGt v = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ ↦ (Q _).isProbDist_toProbDist.sum_eq_one
  have hh_eq x : h x = h' (disProdPrefixProj n M i x) :=
    eq_of_measurable_comap hh.measurable (funext fun j ↦ (he₁ _ _ j).symm)
  have hsum : ∀ (pA : ({j : Fin n // p j} → Fin M) → Prop) [DecidablePred pA]
      (pB : ({j : Fin n // ¬ p j} → Fin M) → Prop) [DecidablePred pB]
      (g : ({j : Fin n // p j} → Fin M) → ℝ),
      ∫ x in {x | pA (disProdPrefixProj n M i x) ∧ pB (fun j ↦ x j.1)},
        g (disProdPrefixProj n M i x) ∂discreteProdMeasure Q =
      (∑ u, if pA u then qLe u * g u else 0) * (∑ v, if pB v then qGt v else 0) :=
    fun pA _ pB _ g ↦ by
      rw [finite_setIntegral_setOf, ← Fintype.sum_equiv e.symm.toEquiv (fun r ↦
          if pA (disProdPrefixProj n M i (e.symm r)) ∧ pB (fun j ↦ e.symm r j.1)
          then (discreteProdMeasure Q).real {e.symm r} * g (disProdPrefixProj n M i (e.symm r))
          else 0) _ fun _ ↦ rfl, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [show disProdPrefixProj n M i (e.symm (u, v)) = u from funext (he₁ u v),
        show (fun j : {j : Fin n // ¬ p j} ↦ e.symm (u, v) j.1) = v from funext (he₂ u v),
        show (discreteProdMeasure Q).real {e.symm (u, v)} = qLe u * qGt v from by
          rw [discreteProdMeasure_real_singleton, ← Fintype.prod_subtype_mul_prod_subtype p]
          simp_rw [he₁, he₂]; rfl]
      by_cases hu : pA u <;> by_cases hv : pB v <;> simp [hu, hv]; ring
  have hAB : ∫ x in disProdPrefixProj n M i ⁻¹' A' ∩ disProdRatio P Q ⟨i + 1, hi⟩ ⁻¹' B₀,
      h x ∂discreteProdMeasure Q =
      (∑ u, if u ∈ A' then qLe u * h' u else 0) * (∑ v, if v ∈ B' then qGt v else 0) := by
    simp_rw [hh_eq]; rw [show disProdPrefixProj n M i ⁻¹' A' ∩ disProdRatio P Q ⟨i + 1, hi⟩ ⁻¹' B₀ =
        {x | disProdPrefixProj n M i x ∈ A' ∧ (fun j : {j : Fin n // ¬ p j} ↦ x j.1) ∈ B'} by
      ext x; simp [B', disProdRatio_def]]; exact hsum (· ∈ A') (· ∈ B') h'
  have hB' : (discreteProdMeasure Q).real (disProdRatio P Q ⟨i + 1, hi⟩ ⁻¹' B₀) =
      ∑ v, if v ∈ B' then qGt v else 0 := by
    have h1 := hsum (fun _ ↦ True) (· ∈ B') (fun _ ↦ 1)
    simp only [true_and, ite_true, mul_one, setIntegral_const, smul_eq_mul] at h1
    rw [hqLe1, one_mul] at h1
    rw [show disProdRatio P Q ⟨i + 1, hi⟩ ⁻¹' B₀ =
        {x | (fun j : {j : Fin n // ¬ p j} ↦ x j.1) ∈ B'} by
      ext x; simp [B', disProdRatio_def]]
    exact h1
  have hA' : ∫ x in disProdPrefixProj n M i ⁻¹' A', h x ∂discreteProdMeasure Q =
      ∑ u, if u ∈ A' then qLe u * h' u else 0 := by
    simp_rw [hh_eq]; have h1 := hsum (· ∈ A') (fun _ ↦ True) h'
    simp only [and_true, ite_true] at h1; rw [hqGt1, mul_one] at h1; exact h1
  rw [hAB, hB', hA']; ring

private lemma condExp_sup_indep_eq {n M : ℕ} (P Q : Fin n → PMF (Fin M))
    {i : ℕ} (hi : i + 1 < n) {m₁ : MeasurableSpace (Fin n → Fin M)}
    (hm₁ : m₁ ≤ disProdPrefixSigma n M i) {f : (Fin n → Fin M) → ℝ}
    (hf : StronglyMeasurable[disProdPrefixSigma n M i] f) :
    (discreteProdMeasure Q)[f | m₁ ⊔ disProdCoordSigma P Q ⟨i + 1, hi⟩] =ᵐ[discreteProdMeasure Q]
      (discreteProdMeasure Q)[f | m₁] := by
  classical
  let Qp := discreteProdMeasure Q; let m₂ := disProdCoordSigma P Q ⟨i + 1, hi⟩
  have hm₁_pi : m₁ ≤ MeasurableSpace.pi := hm₁.trans (disProdPrefixSigma_le_pi n M i)
  have hsup_pi : m₁ ⊔ m₂ ≤ MeasurableSpace.pi := sup_le hm₁_pi
    ((disProdCoordSigma_le_prefix P Q (le_refl _)).trans (disProdPrefixSigma_le_pi n M (i + 1)))
  have hg_sm0 : StronglyMeasurable[m₁] (Qp[f | m₁]) := stronglyMeasurable_condExp (m := m₁)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hsup_pi Integrable.of_finite
    (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
    (hg_sm0.mono le_sup_left).aestronglyMeasurable).symm
  let 𝒮 : Set (Set (Fin n → Fin M)) :=
    {s | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ s = A ∩ B}
  have h𝒮_pi : IsPiSystem 𝒮 := fun _ ⟨A₁, B₁, hA₁, hB₁, hs₁⟩ _ ⟨A₂, B₂, hA₂, hB₂, hs₂⟩ _ ↦
    ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by rw [hs₁, hs₂, Set.inter_inter_inter_comm]⟩
  have hgen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom 𝒮 := le_antisymm
    (sup_le (fun A hA ↦ MeasurableSpace.measurableSet_generateFrom ⟨A, .univ, hA, .univ, by simp⟩)
      (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom ⟨.univ, B, .univ, hB, by simp⟩))
    (MeasurableSpace.generateFrom_le fun _ ⟨A, B, hA, hB, hs⟩ ↦
      hs ▸ ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) A hA).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) B hB))
  intro s hs _; refine MeasurableSpace.induction_on_inter hgen h𝒮_pi
    (C := fun s _ ↦ ∫ x in s, Qp[f | m₁] x ∂Qp = ∫ x in s, f x ∂Qp) (by simp)
    (fun _ ⟨A, B, hA, hB, hs⟩ ↦ by rw [hs, setIntegral_inter_indep_prefix P Q hi (hg_sm0.mono hm₁)
      (hm₁ A hA) hB, setIntegral_inter_indep_prefix P Q hi hf (hm₁ A hA) hB,
      setIntegral_condExp hm₁_pi Integrable.of_finite hA])
    (fun t ht _ ↦ by
      have h1 := integral_add_compl (hsup_pi t ht) (integrable_condExp (μ := Qp) (m := m₁) (f := f))
      have h2 := integral_add_compl (hsup_pi t ht) (Integrable.of_finite (μ := Qp) (f := f))
      linarith [h1, h2, integral_condExp (μ := Qp) (f := f) hm₁_pi])
    (fun g hdisj hg_meas ih ↦ by
      rw [integral_iUnion (fun k ↦ hsup_pi _ (hg_meas k)) hdisj integrable_condExp.integrableOn,
        integral_iUnion (fun k ↦ hsup_pi _ (hg_meas k)) hdisj Integrable.of_finite.integrableOn]
      exact tsum_congr ih) s hs

private lemma isValidRatio_of_condExp_ae {Ω : Type*} [Finite Ω]
    (G : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {P Y : Ω → ℝ}
    (hP : IsValidRatio Q P) (hG : G ≤ m₀) (hY_sm : StronglyMeasurable[G] Y)
    (hY_ce : Y =ᵐ[Q] Q[P | G]) : IsValidRatio Q Y := by
  have hce := hP.condExp hG
  rw [isValidRatio_iff]; refine ⟨(hY_sm.mono hG).measurable, ?_, Integrable.of_finite, ?_⟩
  · filter_upwards [hY_ce, hce.ae_nonneg] with x hx1 hx2; rwa [hx1]
  · rw [integral_congr_ae hY_ce]; exact hce.integral_le_one

/-- **Section 7.5 Sub-`σ`-Algebra Induction**: for every `i < n`, `disProdY P Q γ δ i` is a
valid ratio and there exists a sub-`σ`-algebra `G ≤ disProdPrefixSigma n M i` such that
`disProdY P Q γ δ i` is `G`-strongly measurable and agrees `discreteProdMeasure Q`-almost everywhere
with the conditional expectation of `∏ j : Fin (i + 1), R ⟨j.1, _⟩` given `G`. -/
theorem disProdY_exists_subSigma_condExp {n M : ℕ} (P Q : Fin n → PMF (Fin M))
    {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) :
    ∀ (i : ℕ) (hi : i < n), IsValidRatio (discreteProdMeasure Q) (disProdY P Q γ δ i) ∧
      ∃ G : MeasurableSpace (Fin n → Fin M),
        G ≤ disProdPrefixSigma n M i ∧ StronglyMeasurable[G] (disProdY P Q γ δ i) ∧
        disProdY P Q γ δ i =ᵐ[discreteProdMeasure Q]
          (discreteProdMeasure Q)[disProdPrefixProdRatio P Q i hi | G] := by
  intro i; induction i with
  | zero =>
      intro hn; let G0 := disProdCoordSigma P Q ⟨0, hn⟩
      have hP0 : disProdPrefixProdRatio P Q 0 hn = disProdRatio P Q ⟨0, hn⟩ := by
        ext x; simp [disProdPrefixProdRatio]
      have hRm : @Measurable (Fin n → Fin M) ℝ G0 _ (disProdRatio P Q ⟨0, hn⟩) :=
        @Measurable.of_comap_le _ _ G0 _ _ le_rfl
      refine ⟨?_, G0, disProdCoordSigma_le_prefix P Q (Nat.zero_le 0), ?_, ?_⟩
      · rw [disProdY_zero P Q γ δ hn, ← hP0]; exact isValidRatio_disProdPrefixProdRatio P Q 0 hn
      · rw [disProdY_zero P Q γ δ hn]; exact hRm.stronglyMeasurable
      · rw [disProdY_zero P Q γ δ hn, hP0, condExp_of_stronglyMeasurable
          ((disProdCoordSigma_le_prefix P Q (Nat.zero_le 0)).trans (disProdPrefixSigma_le_pi n M 0))
          hRm.stronglyMeasurable Integrable.of_finite]
  | succ i ih =>
      intro hi_succ; have hi : i < n := Nat.lt_of_succ_lt hi_succ
      obtain ⟨_, Gi, hGi_pref, hYi_sm, hYi_ce⟩ := ih hi
      let Qp := discreteProdMeasure Q; let Gi' := gdSigmaAlgebra γ δ (disProdY P Q γ δ i)
      let Fi1 := disProdCoordSigma P Q ⟨i + 1, hi_succ⟩; let G_next := Gi' ⊔ Fi1
      have hGi'_le : Gi' ≤ Gi :=
        @gdSigmaAlgebra_le (Fin n → Fin M) Gi γ δ hγ₀ hγ₁ hδ₀ _ hYi_sm.measurable
      have hGi'_pref : Gi' ≤ disProdPrefixSigma n M i := hGi'_le.trans hGi_pref
      have hYtilde_ce : disProdYtilde P Q γ δ i =ᵐ[Qp]
          Qp[disProdPrefixProdRatio P Q i hi | Gi'] := by
        rw [disProdYtilde_def, gdDiscretize_def (m₀ := MeasurableSpace.pi)]
        exact (condExp_congr_ae (m₀ := MeasurableSpace.pi) hYi_ce).trans (condExp_condExp_of_le
          (m₀ := MeasurableSpace.pi) hGi'_le (hGi_pref.trans (disProdPrefixSigma_le_pi n M i)))
      have hGnext_pref : G_next ≤ disProdPrefixSigma n M (i + 1) := sup_le
        (hGi'_pref.trans (disProdPrefixSigma_mono (Nat.le_succ i)))
        (disProdCoordSigma_le_prefix P Q (le_refl _))
      have hR_sm : StronglyMeasurable[G_next] (disProdRatio P Q ⟨i + 1, hi_succ⟩) :=
        (@Measurable.of_comap_le _ _ Fi1 _ _ le_rfl).stronglyMeasurable.mono le_sup_right
      have hYnext_sm : StronglyMeasurable[G_next] (disProdY P Q γ δ (i + 1)) := by
        rw [disProdY_succ P Q γ δ hi_succ, disProdYtilde_def,
          gdDiscretize_def (m₀ := MeasurableSpace.pi)]
        exact ((stronglyMeasurable_condExp (m := Gi')).mono (le_sup_left : Gi' ≤ G_next)).mul hR_sm
      have hYnext_ce : disProdY P Q γ δ (i + 1) =ᵐ[Qp]
          Qp[disProdPrefixProdRatio P Q (i + 1) hi_succ | G_next] := by
        rw [disProdY_succ P Q γ δ hi_succ, show disProdPrefixProdRatio P Q (i + 1) hi_succ =
            disProdPrefixProdRatio P Q i hi * disProdRatio P Q ⟨i + 1, hi_succ⟩ from by
          ext x; simp only [disProdPrefixProdRatio, Pi.mul_apply, Fin.prod_univ_castSucc]; rfl]
        exact ((hYtilde_ce.trans (condExp_sup_indep_eq P Q hi_succ hGi'_pref
            (measurable_disProdPrefixProdRatio P Q i hi).stronglyMeasurable).symm).mul
          EventuallyEq.rfl).trans (condExp_mul_of_stronglyMeasurable_right (μ := Qp)
            (mΩ := MeasurableSpace.pi) hR_sm (Integrable.of_finite (μ := Qp))
            (Integrable.of_finite (μ := Qp)) (f := disProdPrefixProdRatio P Q i hi)).symm
      exact ⟨isValidRatio_of_condExp_ae (m₀ := MeasurableSpace.pi) G_next
          (isValidRatio_disProdPrefixProdRatio P Q (i + 1) hi_succ)
          (hGnext_pref.trans (disProdPrefixSigma_le_pi n M (i + 1))) hYnext_sm hYnext_ce,
        G_next, hGnext_pref, hYnext_sm, hYnext_ce⟩

private lemma tvFunctional_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂} (hmp : MeasurePreserving f μ₁ μ₂)
    {g : Ω₂ → ℝ} (hg : Measurable g) : tvFunctional μ₁ (g ∘ f) = tvFunctional μ₂ g :=
  tvFunctional_eq_of_map_eq (hg.comp hmp.measurable) hg
    (by rw [← Measure.map_map hg hmp.measurable, hmp.map_eq])

/-- Upper bound `tvFunctional Q_prod (disProdY P Q γ δ i) ≤ d_TV(P, Q)` via Section 7.5
conditional expectation and independent-product monotonicity (`ms.tex:700-714`). -/
theorem tvFunctional_disProdY_le_probTVDist {n M : ℕ} (P Q : Fin n → PMF (Fin M))
    {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) {i : ℕ} (hi : i < n) :
    tvFunctional (discreteProdMeasure Q) (disProdY P Q γ δ i) ≤
      probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) := by
  classical
  have htv_ce : tvFunctional (discreteProdMeasure Q) (disProdY P Q γ δ i) ≤
      tvFunctional (discreteProdMeasure Q) (disProdPrefixProdRatio P Q i hi) := by
    obtain ⟨G, hG_pref, _, hY_ce⟩ := (disProdY_exists_subSigma_condExp P Q hγ₀ hγ₁ hδ₀ i hi).2
    exact (@tvFunctional_congr_ae (Fin n → Fin M) MeasurableSpace.pi (discreteProdMeasure Q)
        (disProdY P Q γ δ i) _ hY_ce).trans_le (@tvFunctional_condExp_le (Fin n → Fin M) G
      MeasurableSpace.pi (discreteProdMeasure Q) _ (disProdPrefixProdRatio P Q i hi)
      (isValidRatio_disProdPrefixProdRatio P Q i hi)
      (hG_pref.trans (disProdPrefixSigma_le_pi n M i)))
  let p : Fin n → Prop := (·.1 ≤ i)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Fin M) p
  let Qle := Measure.pi (fun j : {j : Fin n // p j} ↦ (Q j.1).toMeasure)
  let Qgt := Measure.pi (fun j : {j : Fin n // ¬ p j} ↦ (Q j.1).toMeasure)
  let Ple := nFoldIndepProd fun j : {j : Fin n // p j} ↦ ratio (P j.1).toMeasure (Q j.1).toMeasure
  let Sgt := nFoldIndepProd fun j : {j : Fin n // ¬ p j} ↦ ratio (P j.1).toMeasure (Q j.1).toMeasure
  have hPle_v : IsValidRatio Qle Ple := IsValidRatio.nFoldIndepProd fun _ ↦ isValidRatio_ratio _ _
  have hSgt_v : IsValidRatio Qgt Sgt := IsValidRatio.nFoldIndepProd fun _ ↦ isValidRatio_ratio _ _
  let e_idx : Fin (i + 1) ≃ {j : Fin n // p j} :=
    { toFun := fun j ↦ ⟨⟨j.1, by omega⟩, Nat.lt_succ_iff.mp j.2⟩
      invFun := fun j ↦ ⟨j.1.1, Nat.lt_succ_iff.mpr j.2⟩
      left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  have hPle_comp : disProdPrefixProdRatio P Q i hi = Ple ∘ (Prod.fst ∘ e) := by
    ext x; simp only [disProdPrefixProdRatio, Function.comp_apply, Ple, nFoldIndepProd_apply]
    exact Fintype.prod_equiv e_idx _ _ fun _ ↦ rfl
  have hProd_eq : nFoldIndepProd (fun j : Fin n ↦ ratio (P j).toMeasure (Q j).toMeasure) =
      indepProd Ple Sgt ∘ e := by
    ext x; simp only [nFoldIndepProd_apply, Function.comp_apply, indepProd_apply, Ple, Sgt]
    exact (Fintype.prod_subtype_mul_prod_subtype p
      (fun j ↦ ratio (P j).toMeasure (Q j).toMeasure (x j))).symm
  refine (htv_ce.trans_eq (hPle_comp ▸ tvFunctional_comp_mp (measurePreserving_prefix Q i)
    hPle_v.measurable)).trans (tvFunctional_le_indepProd hPle_v hSgt_v) |>.trans_eq ?_
  rw [discreteProdMeasure_def P, discreteProdMeasure_def Q,
    probTVDist_pi_eq_tvFunctional_nFoldIndepProd, hProd_eq]
  exact (tvFunctional_comp_mp (measurePreserving_piEquivPiSubtypeProd (fun j ↦ (Q j).toMeasure) p)
    (measurable_indepProd hPle_v.measurable hSgt_v.measurable)).symm

private lemma disProdY_factor_prefix {n M : ℕ} (P Q : Fin n → PMF (Fin M))
    {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) {i : ℕ} (hi : i < n) :
    let p : Fin n → Prop := (·.1 ≤ i)
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Fin M) p
    let Qle := Measure.pi (fun j : {j : Fin n // p j} ↦ (Q j.1).toMeasure)
    ∃ Yle : ({j : Fin n // p j} → Fin M) → ℝ, IsValidRatio Qle Yle ∧
      (disProdY P Q γ δ i = fun x ↦ Yle (e x).1) ∧
      (disProdYtilde P Q γ δ i =ᵐ[discreteProdMeasure Q]
        fun x ↦ gdDiscretize γ δ Qle Yle (e x).1) := by
  classical
  intro p e Qle
  let a₀ : Fin M := ⟨0, Fin.pos (P ⟨0, Nat.zero_lt_of_lt hi⟩).support_nonempty.some⟩
  let Yle (u : {j : Fin n // p j} → Fin M) := disProdY P Q γ δ i (e.symm (u, fun _ ↦ a₀))
  have hYi_valid := (disProdY_exists_subSigma_condExp P Q hγ₀ hγ₁ hδ₀ i hi).1
  have hYi_sm_pref : StronglyMeasurable[disProdPrefixSigma n M i] (disProdY P Q γ δ i) := by
    obtain ⟨G, hG_pref, hYi_sm, _⟩ := (disProdY_exists_subSigma_condExp P Q hγ₀ hγ₁ hδ₀ i hi).2
    exact hYi_sm.mono hG_pref
  have hYi_eq : disProdY P Q γ δ i = fun x ↦ Yle (e x).1 := by
    ext x; exact eq_of_measurable_comap hYi_sm_pref.measurable (funext fun j ↦
      (congrFun (congrArg Prod.fst (e.apply_symm_apply ((e x).1, fun _ ↦ a₀))) j).symm)
  have hπ_le := measurePreserving_prefix Q i
  have hYle_valid : IsValidRatio Qle Yle := by
    rw [isValidRatio_iff]; refine ⟨measurable_of_countable Yle, ?_, Integrable.of_finite, ?_⟩
    · change ∀ᵐ u ∂Qle, u ∈ {u | 0 ≤ Yle u}; dsimp only [Qle]
      rw [← hπ_le.map_eq, ae_map_iff hπ_le.measurable.aemeasurable (Set.toFinite _).measurableSet]
      filter_upwards [hYi_valid.ae_nonneg] with x hx
      change 0 ≤ Yle (e x).1; rwa [← congrFun hYi_eq x]
    · dsimp only [Qle]; rw [← hπ_le.map_eq, integral_map hπ_le.measurable.aemeasurable
        (measurable_of_countable Yle).aestronglyMeasurable,
        show (fun x ↦ Yle ((Prod.fst ∘ e) x)) = disProdY P Q γ δ i from hYi_eq.symm]
      exact hYi_valid.integral_le_one
  let Qp := discreteProdMeasure Q; let cell x := gdCellIndex γ δ (disProdY P Q γ δ i x)
  have hcell_eq c (hc_pos : Qp.real {x | cell x = c} ≠ 0) :
      gdCellMean γ δ Qp (disProdY P Q γ δ i) c = gdCellMean γ δ Qle Yle c := by
    let E : Set ({j : Fin n // p j} → Fin M) := {u | gdCellIndex γ δ (Yle u) = c}
    have hE : MeasurableSet E := E.toFinite.measurableSet
    have hpre : (Prod.fst ∘ e) ⁻¹' E = {x | cell x = c} := by
      ext x; simp [E, cell, congrFun hYi_eq x]
    have hQreal : Qp.real {x | cell x = c} = Qle.real E := by
      dsimp only [Qle]; rw [← hpre, Measure.real, Measure.real, ← hπ_le.map_eq,
        Measure.map_apply hπ_le.measurable hE]
    have hint : ∫ x in {x | cell x = c}, disProdY P Q γ δ i x ∂Qp = ∫ u in E, Yle u ∂Qle := by
      dsimp only [Qp, Qle]; rw [← hpre, ← hπ_le.map_eq, setIntegral_map hE
        (measurable_of_countable Yle).aestronglyMeasurable hπ_le.measurable.aemeasurable]
      exact integral_congr_ae (ae_of_all _ fun x ↦ congrFun hYi_eq x)
    rw [gdCellMean_eq_setIntegral_div hγ₀ hγ₁ hδ₀ hYi_valid hc_pos,
      gdCellMean_eq_setIntegral_div hγ₀ hγ₁ hδ₀ hYle_valid (hQreal ▸ hc_pos), hQreal, hint]
  have hae_pos : ∀ᵐ x ∂Qp, Qp.real {y | cell y = cell x} ≠ 0 := by
    rw [ae_iff, show {x | ¬ Qp.real {y | cell y = cell x} ≠ 0} = ⋃ c ∈ Finset.univ.filter
        (fun c ↦ Qp.real {y | cell y = c} = 0), {y | cell y = c} by ext x; simp]
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun c hc ↦
      (ENNReal.toReal_eq_zero_iff _).mp (Finset.mem_filter.mp hc).2 |>.resolve_right
        (measure_ne_top _ _)
  refine ⟨Yle, hYle_valid, hYi_eq, ?_⟩
  filter_upwards [gdDiscretize_ae_eq_gdCellMean hγ₀ hγ₁ hδ₀ hYi_valid,
    QuasiMeasurePreserving.ae hπ_le.quasiMeasurePreserving
      (gdDiscretize_ae_eq_gdCellMean hγ₀ hγ₁ hδ₀ hYle_valid), hae_pos] with x hx₁ hx₂ hxpos
  dsimp only [Function.comp_apply] at hx₂; rw [disProdYtilde_def, hx₁, hx₂, hcell_eq _ hxpos]
  dsimp only [cell]; rw [congrFun hYi_eq x]

/-- Upper bound `ε * Δ / (2 * n) < 1` for `1 ≤ n`, `ε ∈ (0, 1)`, and `0 < Δ ≤ 1`. -/
lemma gamma_lt_one {n : ℕ} (hn : 1 ≤ n) {ε Δ : ℝ} (hε₁ : ε < 1) (hΔ₁ : Δ ≤ 1)
    (hε₀ : 0 < ε) (hΔ₀ : 0 < Δ) : ε * Δ / (2 * (n : ℝ)) < 1 :=
  (div_lt_one (by positivity)).mpr <| calc ε * Δ ≤ 1 * 1 := mul_le_mul hε₁.le hΔ₁ hΔ₀.le zero_le_one
    _ < 2 * (n : ℝ) := by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith

/-- Maximum coordinate TV distance is bounded above by the product TV distance. -/
lemma sup_tv_le_prod {n M : ℕ} (hn : 1 ≤ n) (P Q : Fin n → PMF (Fin M)) :
    (⨆ i : Fin n, probTVDist (P i).toMeasure (Q i).toMeasure) ≤
      probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; refine ciSup_le fun i ↦ ?_
  rw [← (measurePreserving_eval (μ := fun j ↦ (P j).toMeasure) i).map_eq,
    ← (measurePreserving_eval (μ := fun j ↦ (Q j).toMeasure) i).map_eq,
    ← discreteProdMeasure_def P, ← discreteProdMeasure_def Q]
  exact probTVDist_map_le _ _ (measurable_pi_apply i)

/-- **Theorem**: For `1 ≤ n`, `ε ∈ (0, 1)`, and
`Δ = sup_i d_TV(P_i, Q_i) > 0`, the final `(γ, δ)`-discretization `disProdYtilde P Q γ δ (n - 1)`
with `γ = ε * Δ / (2 * n)` and `δ = ε / (2 * n)` satisfies
`|TV(Ytilde_{n - 1}) - d_TV(P, Q)| ≤ ε * d_TV(P, Q)`. -/
theorem abs_tvFunctional_disProdYtilde_sub_le {n M : ℕ} (hn : 1 ≤ n)
    (P Q : Fin n → PMF (Fin M)) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hΔpos : 0 < ⨆ i : Fin n, probTVDist (P i).toMeasure (Q i).toMeasure) :
    let Δ := ⨆ i : Fin n, probTVDist (P i).toMeasure (Q i).toMeasure
    let γ := ε * Δ / (2 * (n : ℝ))
    let δ := ε / (2 * (n : ℝ))
    |tvFunctional (discreteProdMeasure Q) (disProdYtilde P Q γ δ (n - 1)) -
      probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)| ≤
      ε * probTVDist (discreteProdMeasure P) (discreteProdMeasure Q) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set Δ := ⨆ i : Fin n, probTVDist (P i).toMeasure (Q i).toMeasure
  set γ := ε * Δ / (2 * (n : ℝ)); set δ := ε / (2 * (n : ℝ))
  set D := probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)
  have hΔle1 : Δ ≤ 1 := ciSup_le fun i ↦ probTVDist_le_one (P i).toMeasure (Q i).toMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast hn); have hγ₀ : 0 < γ := (by positivity)
  have hγ₁ : γ < 1 := gamma_lt_one hn hε₁ hΔle1 hε₀ hΔpos; have hδ₀ : 0 < δ := (by positivity)
  have hΔleD : Δ ≤ D := sup_tv_le_prod hn P Q; let Qp := discreteProdMeasure Q
  let a i := tvFunctional Qp (fun x ↦ disProdY P Q γ δ i x * disProdTailRatio P Q i x)
  let b i := tvFunctional Qp (fun x ↦ disProdYtilde P Q γ δ i x * disProdTailRatio P Q i x)
  have ha0 : a 0 = D := by
    have hprod : (fun x ↦ disProdY P Q γ δ 0 x * disProdTailRatio P Q 0 x) =
        nFoldIndepProd (fun j : Fin n ↦ ratio (P j).toMeasure (Q j).toMeasure) := by
      ext x; rw [disProdY_zero P Q γ δ hn, disProdTailRatio, nFoldIndepProd_apply]
      simp_rw [← disProdRatio_def P Q]
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n ↦ disProdRatio P Q j x)
          (Finset.mem_univ ⟨0, hn⟩), ← Finset.prod_filter (fun j : Fin n ↦ 0 < j.1) _]
      congr 1; exact Finset.prod_congr (by ext j; simp [Fin.ext_iff, Nat.pos_iff_ne_zero])
        fun _ _ ↦ rfl
    dsimp only [a, D, Qp]; rw [hprod, discreteProdMeasure_def P, discreteProdMeasure_def Q,
      probTVDist_pi_eq_tvFunctional_nFoldIndepProd]
  have hbn : b (n - 1) = tvFunctional Qp (disProdYtilde P Q γ δ (n - 1)) := by
    simp [b, show disProdTailRatio P Q (n - 1) = fun _ ↦ 1 from by
      ext x; exact Finset.prod_eq_one fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
  have hlink i (hi : i + 1 < n) : b i = a (i + 1) := by
    dsimp only [a, b]; congr 1; ext x; rw [disProdY_succ P Q γ δ hi, mul_assoc]; congr 1
    rw [disProdTailRatio, disProdTailRatio,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨i + 1, hi⟩)]
    simp only [Nat.lt_succ_self, ↓reduceIte]; congr 1
    rw [← Finset.prod_filter (fun j : Fin n ↦ i < j.1) _,
      ← Finset.prod_filter (fun j : Fin n ↦ i + 1 < j.1) _]
    exact Finset.prod_congr (by ext j; simp [Fin.ext_iff]; omega) fun _ _ ↦ rfl
  have htele : a 0 - b (n - 1) = ∑ i ∈ Finset.range n, (a i - b i) := by
    suffices h : ∀ m, 1 ≤ m → m ≤ n → ∑ i ∈ Finset.range m, (a i - b i) = a 0 - b (m - 1) from
      (h n hn le_rfl).symm
    intro m hm1 _; induction m with
    | zero => omega
    | succ k ih => cases k with | zero => simp | succ j =>
        rw [Finset.sum_range_succ, ih (by omega) (by omega), Nat.add_sub_cancel,
          Nat.add_sub_cancel, hlink j (by omega)]; ring
  have hstep i (hi_mem : i ∈ Finset.range n) : |a i - b i| ≤ γ + δ * D := by
    have hi := Finset.mem_range.mp hi_mem; let p : Fin n → Prop := (·.1 ≤ i)
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Fin M) p
    let Qle := Measure.pi (fun j : {j : Fin n // p j} ↦ (Q j.1).toMeasure)
    let Qgt := Measure.pi (fun j : {j : Fin n // ¬ p j} ↦ (Q j.1).toMeasure)
    let Sgt := nFoldIndepProd fun j : {j : Fin n // ¬ p j} ↦
      ratio (P j.1).toMeasure (Q j.1).toMeasure
    have hSgt_v : IsValidRatio Qgt Sgt := IsValidRatio.nFoldIndepProd fun _ ↦ isValidRatio_ratio _ _
    obtain ⟨Yle, hYle_v, hYi_eq, hYtilde_ae⟩ := disProdY_factor_prefix P Q hγ₀ hγ₁ hδ₀ hi
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun j : Fin n ↦ (Q j).toMeasure) p
    have htail_eq : disProdTailRatio P Q i = fun x ↦ Sgt (e x).2 := by
      ext x; dsimp only [Sgt]; rw [disProdTailRatio, nFoldIndepProd_apply,
        ← Finset.prod_filter (fun j : Fin n ↦ i < j.1) (fun j ↦ disProdRatio P Q j x)]
      symm; refine Finset.prod_bij (fun (j : {j : Fin n // ¬ p j}) _ ↦ j.1)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge j.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, Nat.not_le_of_gt (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hdisc_v := isValidRatio_gdDiscretize hγ₀ hγ₁ hδ₀ hYle_v
    have ha_eq : a i = tvFunctional (Qle.prod Qgt) (indepProd Yle Sgt) := by
      dsimp only [a, Qp]; rw [show (fun x ↦ disProdY P Q γ δ i x * disProdTailRatio P Q i x) =
          indepProd Yle Sgt ∘ e from by
        ext x; dsimp only [Function.comp_apply]
        rw [indepProd_apply, congrFun hYi_eq x, congrFun htail_eq x]]
      exact tvFunctional_comp_mp hmp (measurable_indepProd hYle_v.measurable hSgt_v.measurable)
    have hb_eq : b i = tvFunctional (Qle.prod Qgt) (indepProd (gdDiscretize γ δ Qle Yle) Sgt) := by
      dsimp only [b]; rw [tvFunctional_congr_ae (show (fun x ↦ disProdYtilde P Q γ δ i x *
          disProdTailRatio P Q i x) =ᵐ[Qp] indepProd (gdDiscretize γ δ Qle Yle) Sgt ∘ e from by
        filter_upwards [hYtilde_ae] with x hx
        dsimp only [Function.comp_apply]; rw [indepProd_apply, hx, congrFun htail_eq x])]
      exact tvFunctional_comp_mp hmp (measurable_indepProd hdisc_v.measurable hSgt_v.measurable)
    have hTV_le : tvFunctional Qle Yle ≤ D := (show tvFunctional Qle Yle =
        tvFunctional Qp (disProdY P Q γ δ i) from by rw [hYi_eq]; exact
      (tvFunctional_comp_mp (measurePreserving_prefix Q i) hYle_v.measurable).symm) ▸
      tvFunctional_disProdY_le_probTVDist P Q hγ₀ hγ₁ hδ₀ hi
    rw [ha_eq, hb_eq]
    exact (abs_tvFunctional_indepProd_right_sub_le_extDist hYle_v hdisc_v Qgt hSgt_v).trans
      ((extDist_gdDiscretize_le hγ₀ hγ₁ hδ₀ hYle_v).trans (by nlinarith))
  calc |tvFunctional Qp (disProdYtilde P Q γ δ (n - 1)) - D|
      = |∑ i ∈ Finset.range n, (a i - b i)| := by rw [← ha0, ← hbn, abs_sub_comm, htele]
    _ ≤ ∑ i ∈ Finset.range n, |a i - b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, (γ + δ * D) := Finset.sum_le_sum hstep
    _ = (ε / 2) * Δ + (ε / 2) * D := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp only [γ, δ]; field_simp [hn_pos.ne']
    _ ≤ ε * D := by nlinarith

/-- `IsDisProdTVApprox` form of `abs_tvFunctional_disProdYtilde_sub_le`. -/
theorem isDisProdTVApprox_disProdYtilde {n M : ℕ} (hn : 1 ≤ n)
    (P Q : Fin n → PMF (Fin M)) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hΔpos : 0 < ⨆ i : Fin n, probTVDist (P i).toMeasure (Q i).toMeasure) :
    let Δ := ⨆ i : Fin n, probTVDist (P i).toMeasure (Q i).toMeasure
    let γ := ε * Δ / (2 * (n : ℝ))
    let δ := ε / (2 * (n : ℝ))
    IsDisProdTVApprox P Q ε
      (tvFunctional (discreteProdMeasure Q) (disProdYtilde P Q γ δ (n - 1))) := by
  have h := abs_tvFunctional_disProdYtilde_sub_le hn P Q hε₀ hε₁ hΔpos
  rw [abs_le] at h; rw [isDisProdTVApprox_iff]; exact ⟨by linarith, by linarith⟩

end AbstractAlgDisProd

/-! ### 2. Cell-Mass Recurrence and Strict Monotonicity of Cell Means -/

section CellMassRecurrence

private lemma ratio_pmf_eq_div_of_pos {M : ℕ} (P Q : PMF (Fin M)) {a : Fin M}
    (ha : 0 < Q.toProbDist a) :
    ratio P.toMeasure Q.toMeasure a = P.toProbDist a / Q.toProbDist a := by
  have hm (R : PMF (Fin M)) : R.toMeasure.real {a} = R.toProbDist a := by
    rw [Measure.real, R.toMeasure_apply_singleton a (measurableSet_singleton a)]; rfl
  have hsm := Measure.mutuallySingular_singularPart P.toMeasure Q.toMeasure
  have ha_in : a ∈ hsm.nullSet := by_contra fun hnot ↦ by
    have : Q.toMeasure.real {a} = 0 := by
      simp [Measure.real, measure_mono_null (Set.singleton_subset_iff.mpr hnot)
        hsm.measure_compl_nullSet]
    linarith [ha, hm Q]
  have hdec := measureReal_eq_singularPart_add_setIntegral_ratio P.toMeasure Q.toMeasure
    (measurableSet_singleton a)
  have hint : ∫ x in ({a} : Set (Fin M)), ratio P.toMeasure Q.toMeasure x ∂Q.toMeasure =
      Q.toMeasure.real {a} * ratio P.toMeasure Q.toMeasure a := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_congr_fun (measurableSet_singleton a) fun _ h ↦ by rw [mem_singleton_iff.mp h]
  have hp0 : (P.toMeasure.singularPart Q.toMeasure).real {a} = 0 := by
    simp [Measure.real, measure_mono_null (singleton_subset_iff.mpr ha_in) hsm.measure_nullSet]
  rw [hm P, hp0, zero_add, hint, hm Q] at hdec
  exact eq_div_of_mul_eq ha.ne' ((mul_comm _ _).trans hdec.symm)
/-- Total `Q`-measure in cell `b` at step `i` of `alg-dis-prod-tv`. -/
def disProdCellQ {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (γ δ : ℝ) (i : ℕ)
    (b : Fin (2 * gdNumSteps γ δ + 1)) : ℝ :=
  (discreteProdMeasure Q).real
    {x | gdCellOrderEquiv (gdNumSteps γ δ) (gdCellIndex γ δ (disProdY P Q γ δ i x)) = b}
/-- Conditional `P`-mass integral in cell `b` at step `i` of `alg-dis-prod-tv`. -/
def disProdCellP {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (γ δ : ℝ) (i : ℕ)
    (b : Fin (2 * gdNumSteps γ δ + 1)) : ℝ :=
  ∫ x in {x | gdCellOrderEquiv (gdNumSteps γ δ) (gdCellIndex γ δ (disProdY P Q γ δ i x)) = b},
    disProdY P Q γ δ i x ∂(discreteProdMeasure Q)
/-- Conditional likelihood-ratio mean `disProdCellP / disProdCellQ` in cell `b`. -/
def disProdCellMean {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (γ δ : ℝ) (i : ℕ)
    (b : Fin (2 * gdNumSteps γ δ + 1)) : ℝ := disProdCellP P Q γ δ i b / disProdCellQ P Q γ δ i b
lemma disProdCellMean_def {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (γ δ : ℝ) (i : ℕ)
    (b : Fin (2 * gdNumSteps γ δ + 1)) :
    disProdCellMean P Q γ δ i b = disProdCellP P Q γ δ i b / disProdCellQ P Q γ δ i b := by rfl
private lemma disProdCellQ_nonneg {n M : ℕ} (P Q : Fin n → PMF (Fin M)) (γ δ : ℝ) (i : ℕ)
    (b : Fin (2 * gdNumSteps γ δ + 1)) : 0 ≤ disProdCellQ P Q γ δ i b := measureReal_nonneg
/-- Nonnegativity of `disProdCellP`. -/
lemma disProdCellP_nonneg {n M : ℕ} (P Q : Fin n → PMF (Fin M)) {γ δ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (hδ₀ : 0 < δ) {i : ℕ} (hi : i < n) (b : Fin (2 * gdNumSteps γ δ + 1)) :
    0 ≤ disProdCellP P Q γ δ i b :=
  setIntegral_nonneg_of_ae (disProdY_exists_subSigma_condExp P Q hγ₀ hγ₁ hδ₀ i hi).1.ae_nonneg
private lemma disProdCellMean_eq_gdCellMean {n M : ℕ} (P Q : Fin n → PMF (Fin M)) {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) {i : ℕ} (hi : i < n)
    {b : Fin (2 * gdNumSteps γ δ + 1)} (hb : 0 < disProdCellQ P Q γ δ i b) :
    disProdCellMean P Q γ δ i b = gdCellMean γ δ (discreteProdMeasure Q) (disProdY P Q γ δ i)
      ((gdCellOrderEquiv (gdNumSteps γ δ)).symm b) := by
  have hset : {x | gdCellOrderEquiv (gdNumSteps γ δ) (gdCellIndex γ δ (disProdY P Q γ δ i x)) = b}
      = {x | gdCellIndex γ δ (disProdY P Q γ δ i x) =
        (gdCellOrderEquiv (gdNumSteps γ δ)).symm b} := by ext x; simp [Equiv.eq_symm_apply]
  rw [gdCellMean_eq_setIntegral_div hγ₀ hγ₁ hδ₀ (disProdY_exists_subSigma_condExp P Q hγ₀ hγ₁ hδ₀ i
    hi).1 (by rw [← hset]; exact hb.ne'), ← hset]; rfl
private lemma ae_eval_of_measureReal_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : Ω → Prop} (hp : ∀ᵐ x ∂μ, p x) {x : Ω} (hx : 0 < μ.real {x}) :
    p x := by_contra fun hnot ↦ by
  have : μ.real {x} = 0 := by
    simp [Measure.real, measure_mono_null (Set.singleton_subset_iff.mpr hnot) hp]
  linarith
/-- Cell-sum representation of `tvFunctional Q (disProdYtilde P Q γ δ i)`. -/
lemma tvFunctional_disProdYtilde_eq_sum_max {n M : ℕ} (P Q : Fin n → PMF (Fin M))
    {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) {i : ℕ} (hi : i < n) :
    tvFunctional (discreteProdMeasure Q) (disProdYtilde P Q γ δ i) =
      ∑ b : Fin (2 * gdNumSteps γ δ + 1),
        max (disProdCellQ P Q γ δ i b - disProdCellP P Q γ δ i b) 0 := by
  let Qp := discreteProdMeasure Q; let e := gdCellOrderEquiv (gdNumSteps γ δ)
  let cell (x : Fin n → Fin M) := e (gdCellIndex γ δ (disProdY P Q γ δ i x))
  have hvalid := (disProdY_exists_subSigma_condExp P Q hγ₀ hγ₁ hδ₀ i hi).1
  rw [disProdYtilde_def, tvFunctional_congr_ae (gdDiscretize_ae_eq_gdCellMean hγ₀ hγ₁ hδ₀ hvalid),
    tvFunctional_def, ← setIntegral_univ (μ := Qp),
    show (Set.univ : Set (Fin n → Fin M)) = {x | True} by rfl, finite_setIntegral_setOf]
  simp only [↓reduceIte]
  have hswap : (∑ x : Fin n → Fin M, Qp.real {x} * max (1 - gdCellMean γ δ Qp
      (disProdY P Q γ δ i) (gdCellIndex γ δ (disProdY P Q γ δ i x))) 0) = ∑ b, ∑ x,
      if cell x = b then Qp.real {x} * max (1 - disProdCellMean P Q γ δ i b) 0 else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (cell x) (fun _ _ hne ↦ by simp [hne.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp only [↓reduceIte]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := Qp) (s := {x})) with h0 | hpos; · simp [← h0]
    · have hc : 0 < disProdCellQ P Q γ δ i (cell x) := by
        rw [disProdCellQ, finite_measureReal_setOf]; refine lt_of_lt_of_le hpos ?_
        simpa only [↓reduceIte] using Finset.single_le_sum (f := fun y : Fin n → Fin M ↦
          if cell y = cell x then Qp.real {y} else 0)
          (fun y _ ↦ by split_ifs <;> [exact measureReal_nonneg; rfl]) (Finset.mem_univ x)
      rw [disProdCellMean_eq_gdCellMean P Q hγ₀ hγ₁ hδ₀ hi hc]; dsimp only [cell]
      rw [e.symm_apply_apply]
  rw [hswap]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hQeq : ∑ x, (if cell x = b then Qp.real {x} else 0) = disProdCellQ P Q γ δ i b := by
    rw [disProdCellQ, finite_measureReal_setOf]
  rcases eq_or_lt_of_le (disProdCellQ_nonneg P Q γ δ i b) with hq0 | hq_pos
  · have ht x (hxb : cell x = b) : Qp.real {x} = 0 := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
        split_ifs <;> [exact measureReal_nonneg; rfl]).mp
        (hQeq.trans hq0.symm) x (Finset.mem_univ x)
      simpa [hxb] using hz
    have hP0 : disProdCellP P Q γ δ i b = 0 := by
      rw [disProdCellP, finite_setIntegral_setOf]
      exact Finset.sum_eq_zero fun x _ ↦ by split_ifs with hx <;> [rw [ht x hx, zero_mul]; rfl]
    rw [← hq0, hP0, sub_zero, max_self]
    exact Finset.sum_eq_zero fun x _ ↦ by split_ifs with hx <;> [rw [ht x hx, zero_mul]; rfl]
  · have hmul : (∑ x, if cell x = b then Qp.real {x} * max (1 - disProdCellMean P Q γ δ i b) 0
        else 0) = (∑ x, if cell x = b then Qp.real {x} else 0) *
        max (1 - disProdCellMean P Q γ δ i b) 0 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    rw [hmul, hQeq, disProdCellMean, mul_comm, max_mul_of_nonneg _ _ hq_pos.le,
      sub_mul, zero_mul, one_mul, div_mul_cancel₀ _ hq_pos.ne']
/-- Strict monotonicity of populated cell means `disProdCellMean` across ordered cells. -/
lemma disProdCellMean_strictMono {n M : ℕ} (P Q : Fin n → PMF (Fin M))
    {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) {i : ℕ} (hi : i < n)
    {c₁ c₂ : Fin (2 * gdNumSteps γ δ + 1)} (hc : c₁ < c₂)
    (hq₁ : 0 < disProdCellQ P Q γ δ i c₁) (hq₂ : 0 < disProdCellQ P Q γ δ i c₂) :
    disProdCellMean P Q γ δ i c₁ < disProdCellMean P Q γ δ i c₂ := by
  let Qp := discreteProdMeasure Q; let e := gdCellOrderEquiv (gdNumSteps γ δ)
  let Y := disProdY P Q γ δ i
  let S (c : Fin (2 * gdNumSteps γ δ + 1)) :=
    Finset.univ.filter fun x ↦ 0 < Qp.real {x} ∧ e (gdCellIndex γ δ (Y x)) = c
  have hS_sum c (f : (Fin n → Fin M) → ℝ) :
      (∑ x, if e (gdCellIndex γ δ (Y x)) = c then Qp.real {x} * f x else 0) =
      ∑ x ∈ S c, Qp.real {x} * f x := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := Qp) (s := {x})) with h0 | hpos
    · split_ifs <;> simp [← h0]
    · simp [hpos]
  have hQ c : disProdCellQ P Q γ δ i c = ∑ x ∈ S c, Qp.real {x} := by
    rw [disProdCellQ, finite_measureReal_setOf]; simpa only [mul_one] using hS_sum c (fun _ ↦ 1)
  have hP c : disProdCellP P Q γ δ i c = ∑ x ∈ S c, Qp.real {x} * Y x := by
    rw [disProdCellP, finite_setIntegral_setOf]; exact hS_sum c Y
  have hS_ne c (hc0 : 0 < disProdCellQ P Q γ δ i c) : (S c).Nonempty := by_contra fun h ↦ by
    have hq := hQ c; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hq; linarith
  have hae_nn := (disProdY_exists_subSigma_condExp P Q hγ₀ hγ₁ hδ₀ i hi).1.ae_nonneg
  have hprod_lt := Finset.sum_lt_sum_of_nonempty ((hS_ne c₁ hq₁).product (hS_ne c₂ hq₂))
    (f := fun p : (Fin n → Fin M) × (Fin n → Fin M) ↦ Qp.real {p.1} * Qp.real {p.2} * Y p.1)
    (g := fun p : (Fin n → Fin M) × (Fin n → Fin M) ↦ Qp.real {p.1} * Qp.real {p.2} * Y p.2)
    fun p hp ↦ by
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp; rw [Finset.mem_filter] at hx hy
      exact mul_lt_mul_of_pos_left (gdCellSet_lt_of_gdCellOrderEquiv_lt hγ₀ hγ₁ hδ₀
        (by rw [hx.2.2, hy.2.2]; exact hc) ((mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀
          (ae_eval_of_measureReal_pos hae_nn hx.2.1) _).mpr rfl) ((mem_gdCellSet_iff_gdCellIndex_eq
          hγ₀ hγ₁ hδ₀ (ae_eval_of_measureReal_pos hae_nn hy.2.1) _).mpr rfl))
        (mul_pos hx.2.1 hy.2.1)
  have hmulL : ∑ p ∈ S c₁ ×ˢ S c₂, Qp.real {p.1} * Qp.real {p.2} * Y p.1 =
      disProdCellP P Q γ δ i c₁ * disProdCellQ P Q γ δ i c₂ := by
    rw [Finset.sum_product, hP c₁, hQ c₂, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmulR : ∑ p ∈ S c₁ ×ˢ S c₂, Qp.real {p.1} * Qp.real {p.2} * Y p.2 =
      disProdCellP P Q γ δ i c₂ * disProdCellQ P Q γ δ i c₁ := by
    rw [Finset.sum_product_right, hP c₂, hQ c₁, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmulL, hmulR] at hprod_lt; exact (div_lt_div_iff₀ hq₁ hq₂).mpr hprod_lt
private lemma discreteProdMeasure_real_succAbove {n' M : ℕ} (Q : Fin (n' + 1) → PMF (Fin M))
    (k : Fin (n' + 1)) (a : Fin M) (y : Fin n' → Fin M) :
    (discreteProdMeasure Q).real
      {(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ Fin M) k).symm (a, y)} =
      (Q k).toProbDist a * ∏ l : Fin n', (Q (k.succAbove l)).toProbDist (y l) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ Fin M) k
  rw [discreteProdMeasure_real_singleton, Fin.prod_univ_succAbove _ k]; congr 1
  · exact congrArg ((Q k).toProbDist) (congrArg Prod.fst (e.apply_symm_apply (a, y)))
  · exact Finset.prod_congr rfl fun l _ ↦ congrArg ((Q (k.succAbove l)).toProbDist)
      (congrFun (congrArg Prod.snd (e.apply_symm_apply (a, y))) l)
/-- Base-case (`i = 0`) cell-mass formulas for `disProdCellQ` and `disProdCellP`. -/
lemma disProdCell_zero {n M : ℕ} (hn : 0 < n) (P Q : Fin n → PMF (Fin M))
    {γ δ : ℝ} (b : Fin (2 * gdNumSteps γ δ + 1)) :
    disProdCellQ P Q γ δ 0 b = (∑ a : Fin M, if 0 < (Q ⟨0, hn⟩).toProbDist a ∧
      gdCellOrderEquiv (gdNumSteps γ δ)
        (gdCellIndex γ δ ((P ⟨0, hn⟩).toProbDist a / (Q ⟨0, hn⟩).toProbDist a)) = b
      then (Q ⟨0, hn⟩).toProbDist a else 0) ∧
    disProdCellP P Q γ δ 0 b = (∑ a : Fin M, if 0 < (Q ⟨0, hn⟩).toProbDist a ∧
      gdCellOrderEquiv (gdNumSteps γ δ)
        (gdCellIndex γ δ ((P ⟨0, hn⟩).toProbDist a / (Q ⟨0, hn⟩).toProbDist a)) = b
      then (P ⟨0, hn⟩).toProbDist a else 0) := by
  rcases n with _ | n'; · omega
  let k0 : Fin (n' + 1) := ⟨0, hn⟩; let e_ord := gdCellOrderEquiv (gdNumSteps γ δ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ Fin M) k0
  let Qp := discreteProdMeasure Q; let r0 (a : Fin M) := (P k0).toProbDist a / (Q k0).toProbDist a
  let Q' (y : Fin n' → Fin M) := ∏ l : Fin n', (Q (k0.succAbove l)).toProbDist (y l)
  have he0 a y : e.symm (a, y) k0 = a := congrArg Prod.fst (e.apply_symm_apply (a, y))
  have hQp a (y : Fin n' → Fin M) := discreteProdMeasure_real_succAbove Q k0 a y
  have hQ'_sum : ∑ y, Q' y = 1 := by
    simp_rw [Q', ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ ↦ (Q _).isProbDist_toProbDist.sum_eq_one
  have hgen (g : (Fin (n' + 1) → Fin M) → ℝ) (g₀ : Fin M → ℝ)
      (hg : ∀ a (y : Fin n' → Fin M), 0 < (Q k0).toProbDist a → g (e.symm (a, y)) = g₀ a) :
      (∑ x, if e_ord (gdCellIndex γ δ (disProdY P Q γ δ 0 x)) = b then Qp.real {x} * g x else 0) =
      ∑ a : Fin M, if 0 < (Q k0).toProbDist a ∧ e_ord (gdCellIndex γ δ (r0 a)) = b
      then (Q k0).toProbDist a * g₀ a else 0 := by
    rw [← Fintype.sum_equiv e.symm.toEquiv (fun p ↦ if e_ord (gdCellIndex γ δ
        (disProdY P Q γ δ 0 (e.symm p))) = b then Qp.real {e.symm p} * g (e.symm p) else 0)
      _ fun _ ↦ rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases eq_or_lt_of_le ((Q k0).toProbDist_nonneg a) with ha0 | ha_pos
    · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.1]]
      exact Finset.sum_eq_zero fun y _ ↦ by rw [hQp a y, ← ha0, zero_mul, zero_mul, ite_self]
    · simp_rw [fun y ↦ show disProdY P Q γ δ 0 (e.symm (a, y)) = r0 a by
        rw [disProdY_zero P Q γ δ hn, disProdRatio_def, he0 a y]
        exact ratio_pmf_eq_div_of_pos _ _ ha_pos]
      by_cases hb' : e_ord (gdCellIndex γ δ (r0 a)) = b
      · simp only [ha_pos, hb', and_self, ↓reduceIte]
        have hsum : (∑ y, Qp.real {e.symm (a, y)} * g (e.symm (a, y))) =
            ((Q k0).toProbDist a * g₀ a) * ∑ y, Q' y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hQp a y, hg a y ha_pos]; ring
        rw [hsum, hQ'_sum, mul_one]
      · simp only [hb', and_false, ↓reduceIte, Finset.sum_const_zero]
  refine ⟨?_, ?_⟩
  · rw [disProdCellQ, finite_measureReal_setOf]
    simpa only [mul_one] using hgen (fun _ ↦ 1) (fun _ ↦ 1) fun _ _ _ ↦ rfl
  · rw [disProdCellP, finite_setIntegral_setOf, hgen (disProdY P Q γ δ 0) r0 fun a y ha ↦ by
        rw [disProdY_zero P Q γ δ hn, disProdRatio_def, he0 a y, ratio_pmf_eq_div_of_pos _ _ ha]]
    exact Finset.sum_congr rfl fun a _ ↦ by
      split_ifs with h <;> [exact mul_div_cancel₀ _ h.1.ne'; rfl]
/-- Inductive (`i + 1`) cell-mass recurrence for `disProdCellQ` and `disProdCellP`. -/
lemma disProdCell_succ {n M : ℕ} (P Q : Fin n → PMF (Fin M))
    {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) {i : ℕ} (hi : i + 1 < n)
    (b : Fin (2 * gdNumSteps γ δ + 1)) :
    let k : Fin n := ⟨i + 1, hi⟩
    let idx := fun r : ℝ ↦ gdCellOrderEquiv (gdNumSteps γ δ) (gdCellIndex γ δ r)
    disProdCellQ P Q γ δ (i + 1) b = (∑ a : Fin M, if 0 < (Q k).toProbDist a then
      ∑ c : Fin (2 * gdNumSteps γ δ + 1), if 0 < disProdCellQ P Q γ δ i c ∧
        idx (disProdCellMean P Q γ δ i c * ((P k).toProbDist a / (Q k).toProbDist a)) = b
      then (Q k).toProbDist a * disProdCellQ P Q γ δ i c else 0 else 0) ∧
    disProdCellP P Q γ δ (i + 1) b = (∑ a : Fin M, if 0 < (Q k).toProbDist a then
      ∑ c : Fin (2 * gdNumSteps γ δ + 1), if 0 < disProdCellQ P Q γ δ i c ∧
        idx (disProdCellMean P Q γ δ i c * ((P k).toProbDist a / (Q k).toProbDist a)) = b
      then (P k).toProbDist a * disProdCellP P Q γ δ i c else 0 else 0) := by
  rcases n with _ | n'; · omega
  have hi_n : i < n' + 1 := Nat.lt_of_succ_lt hi
  let k : Fin (n' + 1) := ⟨i + 1, hi⟩; let e := MeasurableEquiv.piFinSuccAbove (fun _ ↦ Fin M) k
  let e_ord := gdCellOrderEquiv (gdNumSteps γ δ); let a₀ : Fin M := (P k).support_nonempty.some
  let c_of (y : Fin n' → Fin M) := e_ord (gdCellIndex γ δ (disProdY P Q γ δ i (e.symm (a₀, y))))
  let Q' (y : Fin n' → Fin M) := ∏ l : Fin n', (Q (k.succAbove l)).toProbDist (y l)
  let rat (a : Fin M) := (P k).toProbDist a / (Q k).toProbDist a
  have hek a y : e.symm (a, y) k = a := congrArg Prod.fst (e.apply_symm_apply (a, y))
  have hQp a (y : Fin n' → Fin M) := discreteProdMeasure_real_succAbove Q k a y
  have hYi_indep a (y : Fin n' → Fin M) :
      disProdY P Q γ δ i (e.symm (a, y)) = disProdY P Q γ δ i (e.symm (a₀, y)) := by
    obtain ⟨Yle, _, hYi_eq, _⟩ := disProdY_factor_prefix P Q hγ₀ hγ₁ hδ₀ hi_n
    rw [congrFun hYi_eq _, congrFun hYi_eq _]; congr 1; funext j
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt (Nat.lt_succ_of_le j.2) : j.1 ≠ k)
    change e.symm (a, y) j.1 = e.symm (a₀, y) j.1; rw [← hl]
    exact (congrFun (congrArg Prod.snd (e.apply_symm_apply (a, y))) l).trans
      (congrFun (congrArg Prod.snd (e.apply_symm_apply (a₀, y))) l).symm
  have hQ'_sum c₀ : (∑ y : Fin n' → Fin M, if c_of y = c₀ then Q' y else 0) =
      disProdCellQ P Q γ δ i c₀ := by
    rw [disProdCellQ, finite_measureReal_setOf, ← Fintype.sum_equiv e.symm.toEquiv (fun p ↦
        if e_ord (gdCellIndex γ δ (disProdY P Q γ δ i (e.symm p))) = c₀
        then (discreteProdMeasure Q).real {e.symm p} else 0) _ fun _ ↦ rfl,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [show ∀ a, (if e_ord (gdCellIndex γ δ (disProdY P Q γ δ i (e.symm (a, y)))) = c₀
        then (discreteProdMeasure Q).real {e.symm (a, y)} else 0) =
        if c_of y = c₀ then (Q k).toProbDist a * Q' y else 0 from
      fun a ↦ by rw [hQp a y, hYi_indep a y]]
    by_cases hy : c_of y = c₀
    · simp only [hy, ↓reduceIte, ← Finset.sum_mul, (Q k).isProbDist_toProbDist.sum_eq_one, one_mul]
    · simp only [hy, ↓reduceIte, Finset.sum_const_zero]
  have hQ'_nn y : 0 ≤ Q' y := Finset.prod_nonneg fun l _ ↦ (Q _).toProbDist_nonneg (y l)
  have hQ'_zero c₀ (hc0 : disProdCellQ P Q γ δ i c₀ = 0) y (hy : c_of y = c₀) : Q' y = 0 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
      split_ifs <;> [exact hQ'_nn z; rfl]).mp ((hQ'_sum c₀).trans hc0) y (Finset.mem_univ y)
    simpa [hy] using hz
  have hae_tilde := gdDiscretize_ae_eq_gdCellMean hγ₀ hγ₁ hδ₀
    (disProdY_exists_subSigma_condExp P Q hγ₀ hγ₁ hδ₀ i hi_n).1
  have hY_next_eq a (y : Fin n' → Fin M) (ha_pos : 0 < (Q k).toProbDist a) (hy_pos : 0 < Q' y) :
      disProdY P Q γ δ (i + 1) (e.symm (a, y)) = disProdCellMean P Q γ δ i (c_of y) * rat a := by
    have hc_pos : 0 < disProdCellQ P Q γ δ i (c_of y) := by
      rw [← hQ'_sum (c_of y)]; refine lt_of_lt_of_le hy_pos ?_
      simpa only [↓reduceIte] using Finset.single_le_sum (f := fun z ↦
        if c_of z = c_of y then Q' z else 0)
        (fun z _ ↦ by split_ifs <;> [exact hQ'_nn z; rfl]) (Finset.mem_univ y)
    have ht := ae_eval_of_measureReal_pos hae_tilde (by rw [hQp a y]; exact mul_pos ha_pos hy_pos)
    dsimp only at ht
    have htilde : disProdYtilde P Q γ δ i (e.symm (a, y)) = disProdCellMean P Q γ δ i (c_of y) := by
      rw [disProdYtilde_def, ht, disProdCellMean_eq_gdCellMean P Q hγ₀ hγ₁ hδ₀ hi_n hc_pos,
        hYi_indep a y]; dsimp only [c_of]; rw [Equiv.symm_apply_apply]
    rw [disProdY_succ P Q γ δ hi]; dsimp only
    rw [htilde, disProdRatio_def, show (⟨i + 1, hi⟩ : Fin (n' + 1)) = k from rfl,
      hek a y, ratio_pmf_eq_div_of_pos (P k) (Q k) ha_pos]
  have hgen (f : (Fin (n' + 1) → Fin M) → ℝ) (g₀ : Fin M → Fin (2 * gdNumSteps γ δ + 1) → ℝ)
      (hfg : ∀ a (y : Fin n' → Fin M), 0 < (Q k).toProbDist a → 0 < Q' y →
        f (e.symm (a, y)) = g₀ a (c_of y)) :
      (∑ x, if e_ord (gdCellIndex γ δ (disProdY P Q γ δ (i + 1) x)) = b
        then (discreteProdMeasure Q).real {x} * f x else 0) =
      ∑ a : Fin M, if 0 < (Q k).toProbDist a then
        ∑ c₀ : Fin (2 * gdNumSteps γ δ + 1), if 0 < disProdCellQ P Q γ δ i c₀ ∧
          e_ord (gdCellIndex γ δ (disProdCellMean P Q γ δ i c₀ * rat a)) = b
        then (Q k).toProbDist a * disProdCellQ P Q γ δ i c₀ * g₀ a c₀ else 0 else 0 := by
    rw [← Fintype.sum_equiv e.symm.toEquiv (fun p ↦ if e_ord (gdCellIndex γ δ
        (disProdY P Q γ δ (i + 1) (e.symm p))) = b
        then (discreteProdMeasure Q).real {e.symm p} * f (e.symm p) else 0) _ fun _ ↦ rfl,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases eq_or_lt_of_le ((Q k).toProbDist_nonneg a) with ha0 | ha_pos
    · rw [ite_eq_right_iff.mpr fun h ↦ by linarith]
      exact Finset.sum_eq_zero fun y _ ↦ by rw [hQp a y, ← ha0, zero_mul, zero_mul, ite_self]
    · simp only [ha_pos, ↓reduceIte]
      have hpart : (∑ y : Fin n' → Fin M, if e_ord (gdCellIndex γ δ
          (disProdY P Q γ δ (i + 1) (e.symm (a, y)))) = b
          then (discreteProdMeasure Q).real {e.symm (a, y)} * f (e.symm (a, y)) else 0) =
          ∑ c₀ : Fin (2 * gdNumSteps γ δ + 1), ∑ y : Fin n' → Fin M, if c_of y = c₀ then
            if e_ord (gdCellIndex γ δ (disProdCellMean P Q γ δ i c₀ * rat a)) = b
            then (Q k).toProbDist a * Q' y * g₀ a c₀ else 0 else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_eq_single (c_of y) (fun z _ hne ↦ by simp [hne.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp only [↓reduceIte]
        rcases eq_or_lt_of_le (hQ'_nn y) with hy0 | hy_pos
        · have hy0' : (∏ l : Fin n', (Q (k.succAbove l)).toProbDist (y l)) = 0 := hy0.symm
          rw [hQp a y, hy0', ← hy0]; simp
        · rw [hY_next_eq a y ha_pos hy_pos, hfg a y ha_pos hy_pos, hQp a y]
      rw [hpart]; refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
      rcases eq_or_lt_of_le (disProdCellQ_nonneg P Q γ δ i c₀) with hc0 | hc_pos
      · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.1]]
        exact Finset.sum_eq_zero fun y _ ↦ by
          by_cases hy : c_of y = c₀ <;> simp [hy, hQ'_zero c₀ hc0.symm y]
      · by_cases hb' : e_ord (gdCellIndex γ δ (disProdCellMean P Q γ δ i c₀ * rat a)) = b
        · simp only [hc_pos, hb', and_self, ↓reduceIte]
          have hmul : (∑ y : Fin n' → Fin M, if c_of y = c₀ then
              (Q k).toProbDist a * Q' y * g₀ a c₀ else 0) =
              ((Q k).toProbDist a * g₀ a c₀) * ∑ y, if c_of y = c₀ then Q' y else 0 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> [ring; simp]
          rw [hmul, hQ'_sum c₀]; ring
        · simp only [hb', and_false, ↓reduceIte, ite_self, Finset.sum_const_zero]
  refine ⟨?_, ?_⟩
  · rw [disProdCellQ, finite_measureReal_setOf]
    simpa only [mul_one] using hgen (fun _ ↦ 1) (fun _ _ ↦ 1) fun _ _ _ _ ↦ rfl
  · rw [disProdCellP, finite_setIntegral_setOf, hgen (disProdY P Q γ δ (i + 1))
      (fun a c₀ ↦ disProdCellMean P Q γ δ i c₀ * rat a) hY_next_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs with ha_pos; swap; · rfl
    refine Finset.sum_congr rfl fun c₀ _ ↦ ?_; split_ifs with h; swap; · rfl
    have hmul : (Q k).toProbDist a * disProdCellQ P Q γ δ i c₀ *
        (disProdCellMean P Q γ δ i c₀ * rat a) = ((Q k).toProbDist a * rat a) *
          (disProdCellQ P Q γ δ i c₀ * disProdCellMean P Q γ δ i c₀) := by ring
    rw [hmul, mul_div_cancel₀ _ ha_pos.ne', disProdCellMean, mul_div_cancel₀ _ h.1.ne']

end CellMassRecurrence

end Papers.arxiv_2503_11099
