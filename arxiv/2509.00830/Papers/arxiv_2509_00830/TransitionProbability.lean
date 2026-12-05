module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00830.MasterEquation
public import Papers.arxiv_2509_00830.ContourVanishing
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Contour-Integral Transition Probability Formula (Theorem 3.14)

This module formalizes Section 3.3 of Eunghyun Lee, *Multispecies totally asymmetric simple
exclusion process with long-range swap* (`arXiv:2509.00830v1`) under standard Lean axioms, proving
differentiation under iterated contour integrals, showing that `contourMatrix n N R Y` satisfies
both `freeEvolODE` and `pairwiseBC` for every radius $R > 1$, and concluding Theorem 3.14
(`\label{352pm830}`, `\eqref{1227pm824}`) via Proposition 3.5 and forward master ODE uniqueness.
It also commits a genuine counterexample exhibiting the index typo at line 1931 of the proof sketch
and verifies joint non-vacuity of all hypotheses on a three-species, three-particle configuration.

## Main declarations

* `Papers.arxiv_2509_00830.hasDerivAt_dashCircleIntegral`,
  `Papers.arxiv_2509_00830.hasDerivAt_iteratedContourIntegral`: Leibniz differentiation under 1D
  and $n$-fold normalized contour integrals.
* `Papers.arxiv_2509_00830.contourMatrix_freeEvolODE`,
  `Papers.arxiv_2509_00830.contourMatrix_pairwiseBC`: verification that `contourMatrix n N R Y`
  satisfies `\eqref{514pm817}` and `\eqref{122pm816}` for $R > 1$.
* `Papers.arxiv_2509_00830.transitionMatrix_eq_contourMatrix`,
  `Papers.arxiv_2509_00830.transitionMatrix_eq_contourIntegral`,
  `Papers.arxiv_2509_00830.transitionProb_eq_contourIntegral`: Theorem `\label{352pm830}` and the
  explicit contour-integral formulas `\eqref{1227pm824}` for $\mathbf{P}_Y(X; t)$ and
  $P_{(Y,\nu)}(X,\pi; t)$.
* `Papers.arxiv_2509_00830.theorem_3_15_proof_sketch_typo_counterexample`,
  `Papers.arxiv_2509_00830.transitionProbability_nonvacuity_witness`: proof-sketch line 1931
  counterexample and concrete joint non-vacuity witness.

## Source correspondence

* Section 3.3, Theorem 3.14 (`\label{352pm830}`, `\eqref{1227pm824}`,
  `Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:1883-1937`):
  all declarations in this module.

## Formalization Notes

* Line 1931 in the proof sketch of Theorem `\label{352pm830}` writes $\xi_i^{x_i - y_i - 1}$
  instead of $\xi_{\sigma(i)}^{x_i - y_{\sigma(i)} - 1}$ in the non-identity sum at $t = 0$;
  `theorem_3_15_proof_sketch_typo_counterexample` proves that with the unpermuted exponent the
  2-particle ($N = 1$, $X = Y = (0, 1)$) integral equals $-1 \ne 0$.
-/

public section

namespace Papers.arxiv_2509_00830

open Matrix BigOperators Finset TauCeti TauCeti.BraidGroup

/-! ### Differentiation under iterated normalized contour integrals -/

private theorem continuous_fin_cons' {P : Type*} [TopologicalSpace P] {n : ℕ}
    {z : P → ℂ} {tail : P → (Fin n → ℂ)} (hz : Continuous z) (htail : Continuous tail) :
    Continuous (fun p ↦ (Fin.cons (z p) (tail p) : Fin (n + 1) → ℂ)) :=
  continuous_pi_iff.mpr <| Fin.cases (by simpa only [Fin.cons_zero] using hz)
    fun j ↦ by simp only [Fin.cons_succ]; exact (continuous_apply j).comp htail

private theorem continuousOn_iteratedContourIntegral' {P : Type*} [TopologicalSpace P] {n : ℕ}
    {F : P → (Fin n → ℂ) → ℂ} {U : Set P} {R : ℝ}
    (hF : ContinuousOn (fun q : P × (Fin n → ℂ) ↦ F q.1 q.2)
      (U ×ˢ {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|})) :
    ContinuousOn (fun p ↦ iteratedContourIntegral n (F p) R) U := by
  induction n generalizing P with
  | zero =>
      simp only [iteratedContourIntegral_zero]
      exact hF.comp (Continuous.prodMk continuous_id
        (continuous_const (y := (Fin.elim0 : Fin 0 → ℂ)))).continuousOn
        fun p hp ↦ ⟨hp, fun k ↦ k.elim0⟩
  | succ n ih =>
      simp only [iteratedContourIntegral_succ]
      simp_rw [dashCircleIntegral_def]
      refine continuousOn_const.mul ?_
      have hsub := ih (P := P × ℂ) (F := fun q tail ↦ F q.1 (Fin.cons q.2 tail))
        (U := U ×ˢ Metric.sphere (0 : ℂ) |R|) (hF.comp (Continuous.prodMk
          (continuous_fst.comp continuous_fst) (continuous_fin_cons'
            (continuous_snd.comp continuous_fst) continuous_snd)).continuousOn
          fun ⟨⟨p, z⟩, tail⟩ ⟨⟨hp, hz⟩, htail⟩ ↦ ⟨hp, Fin.cases hz htail⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      let G : U → ℝ → ℂ := fun p θ ↦ (circleMap 0 R θ * Complex.I) *
        iteratedContourIntegral n (fun tail ↦ F p.1 (Fin.cons (circleMap 0 R θ) tail)) R
      have hG : Continuous (Function.uncurry G) :=
        (((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const).mul
          (hsub.comp_continuous (Continuous.prodMk continuous_subtype_val.fst'
            ((continuous_circleMap 0 R).comp continuous_snd))
            fun q ↦ ⟨q.1.2, circleMap_mem_sphere' 0 R q.2⟩)
      have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) hG 0 (2 * Real.pi)
      rwa [show (U.domRestrict fun p ↦ ∮ z in C(0, R),
            iteratedContourIntegral n (fun tail ↦ F p (Fin.cons z tail)) R) =
          fun p : U ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, G p θ from funext fun p ↦ by
            simp [Set.domRestrict, circleIntegral, G, deriv_circleMap, smul_eq_mul]]

/-- Differentiation under a 1D normalized circle integral `dashCircleIntegral` on an open
interval around `t₀`. -/
theorem hasDerivAt_dashCircleIntegral {f f' : ℝ → ℂ → ℂ} {t₀ t : ℝ} {R : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℂ ↦ f p.1 p.2)
      (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Metric.sphere (0 : ℂ) |R|))
    (hf' : ContinuousOn (fun p : ℝ × ℂ ↦ f' p.1 p.2)
      (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Metric.sphere (0 : ℂ) |R|))
    (hdiff : ∀ z ∈ Metric.sphere (0 : ℂ) |R|, ∀ s ∈ Set.Ioo (t₀ - 1) (t₀ + 1),
      HasDerivAt (fun x ↦ f x z) (f' s z) s)
    (ht : t ∈ Set.Ioo (t₀ - 1) (t₀ + 1)) :
    HasDerivAt (fun s ↦ dashCircleIntegral (f s) R) (dashCircleIntegral (f' t) R) t := by
  have hc : IsCompact (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Metric.sphere (0 : ℂ) |R|) :=
    isCompact_Icc.prod (isCompact_sphere 0 |R|)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf'
  let G : ℝ → ℝ → ℂ := fun s θ ↦ (circleMap 0 R θ * Complex.I) * f s (circleMap 0 R θ)
  let G' : ℝ → ℝ → ℂ := fun s θ ↦ (circleMap 0 R θ * Complex.I) * f' s (circleMap 0 R θ)
  have hG_cont : ∀ s ∈ Set.Ioo (t₀ - 1) (t₀ + 1), Continuous (G s) := fun s hs ↦
    ((continuous_circleMap 0 R).mul continuous_const).mul
      (hf.comp_continuous (continuous_const.prodMk (continuous_circleMap 0 R)) fun θ ↦
        ⟨Set.Ioo_subset_Icc_self hs, circleMap_mem_sphere' 0 R θ⟩)
  have hG'_cont : Continuous (G' t) :=
    ((continuous_circleMap 0 R).mul continuous_const).mul
      (hf'.comp_continuous (continuous_const.prodMk (continuous_circleMap 0 R)) fun θ ↦
        ⟨Set.Ioo_subset_Icc_self ht, circleMap_mem_sphere' 0 R θ⟩)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi) (F := G) (F' := G')
    (x₀ := t) (s := Set.Ioo (t₀ - 1) (t₀ + 1)) (bound := fun _ ↦ |R| * C)
    (isOpen_Ioo.mem_nhds ht)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
      (hG_cont s hs).aestronglyMeasurable)
    ((hG_cont t ht).intervalIntegrable 0 (2 * Real.pi))
    hG'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ s hs ↦ by
      dsimp only [G']
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero]
      exact mul_le_mul_of_nonneg_left
        (hC (s, circleMap 0 R θ) ⟨Set.Ioo_subset_Icc_self hs, circleMap_mem_sphere' 0 R θ⟩)
        (abs_nonneg R))
    _root_.intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ s hs ↦
      (hdiff (circleMap 0 R θ) (circleMap_mem_sphere' 0 R θ) s hs).const_mul _)
  have hd := hmain.2.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  convert hd using 1
  · ext s; simp only [dashCircleIntegral_def, circleIntegral, G, deriv_circleMap, smul_eq_mul]
  · simp only [dashCircleIntegral_def, circleIntegral, G', deriv_circleMap, smul_eq_mul]

/-- Differentiation under the $n$-fold normalized contour integral `iteratedContourIntegral`. -/
theorem hasDerivAt_iteratedContourIntegral {n : ℕ} {f f' : ℝ → (Fin n → ℂ) → ℂ} {t₀ t : ℝ} {R : ℝ}
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℂ) ↦ f p.1 p.2)
      (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|}))
    (hf' : ContinuousOn (fun p : ℝ × (Fin n → ℂ) ↦ f' p.1 p.2)
      (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|}))
    (hdiff : ∀ ξ : Fin n → ℂ, (∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|) →
      ∀ s ∈ Set.Ioo (t₀ - 1) (t₀ + 1), HasDerivAt (fun x ↦ f x ξ) (f' s ξ) s)
    (ht : t ∈ Set.Ioo (t₀ - 1) (t₀ + 1)) :
    HasDerivAt (fun s ↦ iteratedContourIntegral n (f s) R)
      (iteratedContourIntegral n (f' t) R) t := by
  induction n generalizing t with
  | zero =>
      simpa only [iteratedContourIntegral_zero] using
        hdiff Fin.elim0 (fun k ↦ k.elim0) t ht
  | succ n ih =>
      simp only [iteratedContourIntegral_succ]
      let g : ℝ → ℂ → ℂ := fun s z ↦
        iteratedContourIntegral n (fun tail ↦ f s (Fin.cons z tail)) R
      let g' : ℝ → ℂ → ℂ := fun s z ↦
        iteratedContourIntegral n (fun tail ↦ f' s (Fin.cons z tail)) R
      have hg : ContinuousOn (fun p : ℝ × ℂ ↦ g p.1 p.2)
          (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Metric.sphere (0 : ℂ) |R|) :=
        continuousOn_iteratedContourIntegral' (P := ℝ × ℂ)
          (F := fun p tail ↦ f p.1 (Fin.cons p.2 tail))
          (U := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Metric.sphere (0 : ℂ) |R|)
          (hf.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
            (continuous_fin_cons' (continuous_snd.comp continuous_fst) continuous_snd)).continuousOn
            fun ⟨⟨s, z⟩, tail⟩ ⟨⟨hs, hz⟩, htail⟩ ↦ ⟨hs, Fin.cases hz htail⟩)
      have hg' : ContinuousOn (fun p : ℝ × ℂ ↦ g' p.1 p.2)
          (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Metric.sphere (0 : ℂ) |R|) :=
        continuousOn_iteratedContourIntegral' (P := ℝ × ℂ)
          (F := fun p tail ↦ f' p.1 (Fin.cons p.2 tail))
          (U := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Metric.sphere (0 : ℂ) |R|)
          (hf'.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
            (continuous_fin_cons' (continuous_snd.comp continuous_fst) continuous_snd)).continuousOn
            fun ⟨⟨s, z⟩, tail⟩ ⟨⟨hs, hz⟩, htail⟩ ↦ ⟨hs, Fin.cases hz htail⟩)
      have hgd : ∀ z ∈ Metric.sphere (0 : ℂ) |R|, ∀ s ∈ Set.Ioo (t₀ - 1) (t₀ + 1),
          HasDerivAt (fun x ↦ g x z) (g' s z) s := fun z hz s hs ↦
        ih (hf.comp (Continuous.prodMk continuous_fst
            (continuous_fin_cons' (continuous_const (y := z)) continuous_snd)).continuousOn
            fun ⟨x, tail⟩ ⟨hx, htail⟩ ↦ ⟨hx, Fin.cases hz htail⟩)
          (hf'.comp (Continuous.prodMk continuous_fst
            (continuous_fin_cons' (continuous_const (y := z)) continuous_snd)).continuousOn
            fun ⟨x, tail⟩ ⟨hx, htail⟩ ↦ ⟨hx, Fin.cases hz htail⟩)
          (fun tail htail x hx ↦ hdiff (Fin.cons z tail) (Fin.cases hz htail) x hx) hs
      exact hasDerivAt_dashCircleIntegral hg hg' hgd ht

/-! ### Torus continuity and master hypotheses for `contourMatrix` -/

private theorem torus_ne_zero_ne_one {n : ℕ} {R : ℝ} (hR : 1 < R) {ξ : Fin n → ℂ}
    (hξ : ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|) (k : Fin n) : ξ k ≠ 0 ∧ ξ k ≠ 1 := by
  have hk : ‖ξ k‖ = R := by simpa [abs_of_pos (zero_lt_one.trans hR)] using hξ k
  exact ⟨fun h0 ↦ by simp [h0] at hk; linarith, fun h1 ↦ by simp [h1] at hk; linarith⟩

private theorem continuousOn_betheAnsatz_mul {n N : ℕ} {R : ℝ} (hR : 1 < R)
    (Y : OrderedPos n) (X : PosVec n) (π ν : Word n N) :
    ContinuousOn
      (fun p : ℝ × (Fin n → ℂ) ↦
        betheAnsatz n N p.2 X p.1 π ν * ∏ i : Fin n, p.2 i ^ (-Y.1 i - 1))
      (Set.univ ×ˢ {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|}) := by
  let S : Set (ℝ × (Fin n → ℂ)) :=
    (Set.univ : Set ℝ) ×ˢ {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|}
  let G : ℝ × (Fin n → ℂ) → ℂ := fun p ↦
    (∑ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, p.2 (σ i) ^ X i * Complex.exp (betheEps (p.2 i) * (p.1 : ℂ))) *
        (if π = ν ∘ σ then
          ∏ q ∈ Finset.univ.inversions σ,
            scatterFactor (p.2 (σ q.1)) (p.2 (σ q.2)) (ν (σ q.2)) (ν (σ q.1))
         else 0)) *
      ∏ i : Fin n, p.2 i ^ (-Y.1 i - 1)
  have hG : ContinuousOn G S := by
    refine ContinuousOn.mul (continuousOn_finsetSum Finset.univ (t := S) fun σ _ ↦ ?_) ?_
    · refine ContinuousOn.mul ?_ ?_
      · refine continuousOn_finsetProd Finset.univ (t := S) fun i _ ↦ ContinuousOn.mul ?_ ?_
        · exact ((continuous_apply (σ i)).comp continuous_snd).continuousOn.zpow₀ _
            fun (p : ℝ × (Fin n → ℂ)) (hp : p ∈ S) ↦
              Or.inl (torus_ne_zero_ne_one hR hp.2 (σ i)).1
        · refine ContinuousOn.cexp (ContinuousOn.mul ?_ ?_)
          · simp_rw [betheEps_def]
            exact (((continuous_apply i).comp continuous_snd).continuousOn.inv₀
              fun (p : ℝ × (Fin n → ℂ)) (hp : p ∈ S) ↦
                (torus_ne_zero_ne_one hR hp.2 i).1).sub (continuousOn_const (c := (1 : ℂ)))
          · exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn
      · by_cases hπ : π = ν ∘ σ
        · simp only [hπ, ↓reduceIte]
          refine continuousOn_finsetProd _ (t := S) fun q _ ↦ ?_
          simp_rw [scatterFactor_def]
          by_cases hab : ν (σ q.2) = ν (σ q.1)
          · simp only [hab, ↓reduceIte]
            refine ContinuousOn.div (ContinuousOn.neg ?_) ?_
              fun (p : ℝ × (Fin n → ℂ)) (hp : p ∈ S) ↦ ?_
            · exact ((continuousOn_const (c := (1 : ℂ))).sub
                ((continuous_apply (σ q.2)).comp continuous_snd).continuousOn).mul
                ((continuous_apply (σ q.1)).comp continuous_snd).continuousOn
            · exact ((continuousOn_const (c := (1 : ℂ))).sub
                ((continuous_apply (σ q.1)).comp continuous_snd).continuousOn).mul
                ((continuous_apply (σ q.2)).comp continuous_snd).continuousOn
            · exact mul_ne_zero
                (sub_ne_zero.mpr (torus_ne_zero_ne_one hR hp.2 (σ q.1)).2.symm)
                (torus_ne_zero_ne_one hR hp.2 (σ q.2)).1
          · simp only [hab, ↓reduceIte]
            by_cases hba : ν (σ q.1) < ν (σ q.2)
            · simp only [hba, ↓reduceIte]
              exact ((continuous_apply (σ q.1)).comp continuous_snd).continuousOn
            · simp only [hba, ↓reduceIte]
              exact ((continuous_apply (σ q.2)).comp continuous_snd).continuousOn.inv₀
                fun (p : ℝ × (Fin n → ℂ)) (hp : p ∈ S) ↦
                  (torus_ne_zero_ne_one hR hp.2 (σ q.2)).1
        · simp only [hπ, ↓reduceIte]; exact continuousOn_const
    · exact continuousOn_finsetProd Finset.univ (t := S) fun i _ ↦
        ((continuous_apply i).comp continuous_snd).continuousOn.zpow₀ _
          fun (p : ℝ × (Fin n → ℂ)) (hp : p ∈ S) ↦
            Or.inl (torus_ne_zero_ne_one hR hp.2 i).1
  refine hG.congr fun p hp ↦ ?_
  dsimp only [G]
  rw [betheAnsatz_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  congr 1
  ext σ
  rw [scatterA_apply σ (torus_ne_zero_ne_one hR hp.2) π ν]

private theorem continuousOn_betheAnsatz_mul_at {n N : ℕ} {R : ℝ} (hR : 1 < R)
    (Y : OrderedPos n) (X : PosVec n) (t : ℝ) (π ν : Word n N) :
    ContinuousOn
      (fun ξ : Fin n → ℂ ↦ betheAnsatz n N ξ X t π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1))
      {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|} :=
  (continuousOn_betheAnsatz_mul hR Y X π ν).comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ hξ ↦ ⟨Set.mem_univ t, hξ⟩

private theorem iteratedContourIntegral_sub' {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {R : ℝ}
    (hf : ContinuousOn f {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|})
    (hg : ContinuousOn g {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|}) :
    iteratedContourIntegral n (fun ξ ↦ f ξ - g ξ) R =
      iteratedContourIntegral n f R - iteratedContourIntegral n g R := by
  let F : Fin 2 → (Fin n → ℂ) → ℂ := ![f, fun ξ ↦ (-1 : ℂ) * g ξ]
  have hF := iteratedContourIntegral_sum Finset.univ F R fun j _ ↦ by
    fin_cases j; exacts [hf, continuousOn_const.mul hg]
  simp only [Fin.sum_univ_two, F, Matrix.cons_val_zero, Matrix.cons_val_one] at hF
  rw [iteratedContourIntegral_const_mul] at hF
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hF

private theorem iteratedContourIntegral_add' {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {R : ℝ}
    (hf : ContinuousOn f {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|})
    (hg : ContinuousOn g {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|}) :
    iteratedContourIntegral n (fun ξ ↦ f ξ + g ξ) R =
      iteratedContourIntegral n f R + iteratedContourIntegral n g R := by
  let F : Fin 2 → (Fin n → ℂ) → ℂ := ![f, g]
  have hF := iteratedContourIntegral_sum Finset.univ F R fun j _ ↦ by
    fin_cases j; exacts [hf, hg]
  simpa [Fin.sum_univ_two, F] using hF

/-- For any radius $R > 1$, `contourMatrix n N R Y` satisfies the free-evolution differential
equation `freeEvolODE` (`\eqref{514pm817}`). -/
theorem contourMatrix_freeEvolODE {n N : ℕ} {R : ℝ} (hR : 1 < R) (Y : OrderedPos n) :
    freeEvolODE (contourMatrix n N R Y) := by
  rw [freeEvolODE_iff]
  intro X t
  rw [hasMatrixDerivAt_iff]
  intro π ν
  let f : ℝ → (Fin n → ℂ) → ℂ := fun s ξ ↦
    betheAnsatz n N ξ X s π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1)
  let f' : ℝ → (Fin n → ℂ) → ℂ := fun s ξ ↦
    ((∑ k : Fin n, betheAnsatz n N ξ (shiftLeftAt X k) s -
      (n : ℂ) • betheAnsatz n N ξ X s) π ν) * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1)
  have hf : ContinuousOn (fun p : ℝ × (Fin n → ℂ) ↦ f p.1 p.2)
      (Set.Icc (t - 1) (t + 1) ×ˢ {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|}) :=
    (continuousOn_betheAnsatz_mul hR Y X π ν).mono fun p hp ↦ ⟨Set.mem_univ p.1, hp.2⟩
  have hf'eq : (fun p : ℝ × (Fin n → ℂ) ↦ f' p.1 p.2) = fun p ↦
      (∑ k : Fin n,
        betheAnsatz n N p.2 (shiftLeftAt X k) p.1 π ν * ∏ i : Fin n, p.2 i ^ (-Y.1 i - 1)) -
        (n : ℂ) * (betheAnsatz n N p.2 X p.1 π ν * ∏ i : Fin n, p.2 i ^ (-Y.1 i - 1)) := by
    funext p
    simp only [f', Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, sub_mul, mul_assoc]
  have hf' : ContinuousOn (fun p : ℝ × (Fin n → ℂ) ↦ f' p.1 p.2)
      (Set.Icc (t - 1) (t + 1) ×ˢ {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|}) := by
    rw [hf'eq]
    exact ContinuousOn.sub
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        (continuousOn_betheAnsatz_mul hR Y (shiftLeftAt X k) π ν).mono
          fun p hp ↦ ⟨Set.mem_univ p.1, hp.2⟩)
      (continuousOn_const.mul ((continuousOn_betheAnsatz_mul hR Y X π ν).mono
        fun p hp ↦ ⟨Set.mem_univ p.1, hp.2⟩))
  have hdiff : ∀ ξ : Fin n → ℂ, (∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|) →
      ∀ s ∈ Set.Ioo (t - 1) (t + 1), HasDerivAt (fun x ↦ f x ξ) (f' s ξ) s := by
    intro ξ hξ s _
    exact (betheAnsatz_hasDerivAt (fun k ↦ (torus_ne_zero_ne_one hR hξ k).1) X s π ν).mul_const
      (∏ i : Fin n, ξ i ^ (-Y.1 i - 1))
  have hderiv := hasDerivAt_iteratedContourIntegral (t₀ := t) (t := t)
    hf hf' hdiff ⟨by linarith, by linarith⟩
  have hsub := iteratedContourIntegral_sub' (R := R)
    (f := fun ξ ↦ ∑ k : Fin n,
      betheAnsatz n N ξ (shiftLeftAt X k) t π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1))
    (g := fun ξ ↦ (n : ℂ) * (betheAnsatz n N ξ X t π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1)))
    (continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_betheAnsatz_mul_at hR Y (shiftLeftAt X k) t π ν)
    (continuousOn_const.mul (continuousOn_betheAnsatz_mul_at hR Y X t π ν))
  have hsum := iteratedContourIntegral_sum Finset.univ
    (fun k ξ ↦ betheAnsatz n N ξ (shiftLeftAt X k) t π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1)) R
    fun k _ ↦ continuousOn_betheAnsatz_mul_at hR Y (shiftLeftAt X k) t π ν
  have hval : iteratedContourIntegral n (f' t) R =
      (∑ k : Fin n, contourMatrix n N R Y (shiftLeftAt X k) t -
        (n : ℂ) • contourMatrix n N R Y X t) π ν := by
    rw [show f' t = fun ξ ↦
        (∑ k : Fin n, betheAnsatz n N ξ (shiftLeftAt X k) t π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1)) -
          (n : ℂ) * (betheAnsatz n N ξ X t π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1)) from
        funext fun ξ ↦ congrFun hf'eq (t, ξ),
      hsub, hsum, iteratedContourIntegral_const_mul]
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      contourMatrix_apply]
  rw [← hval]
  exact hderiv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ contourMatrix_apply n N R Y X s π ν)

/-- For any radius $R > 1$, `contourMatrix n N R Y` satisfies the general-$n$ pairwise boundary
conditions `pairwiseBC` (`\eqref{122pm816}`). -/
theorem contourMatrix_pairwiseBC {n N : ℕ} {R : ℝ} (hR : 1 < R) (Y : OrderedPos n) :
    pairwiseBC (contourMatrix n N R Y) := by
  rw [pairwiseBC_iff]
  intro i X t hX
  ext π ν
  simp only [Matrix.add_apply, Matrix.mul_apply, contourMatrix_apply]
  let X_L := shiftLeftAt X (strand i)
  let X_R := Function.update X (strandSucc i) (X (strandSucc i) + 1)
  let P : (Fin n → ℂ) → ℂ := fun ξ ↦ ∏ j : Fin n, ξ j ^ (-Y.1 j - 1)
  let g₁ : Word n N → (Fin n → ℂ) → ℂ := fun μ ξ ↦
    matBOp n N ℂ i π μ * (betheAnsatz n N ξ X_L t μ ν * P ξ)
  let g₂ : Word n N → (Fin n → ℂ) → ℂ := fun μ ξ ↦
    matB'Op n N ℂ i π μ * (betheAnsatz n N ξ X_R t μ ν * P ξ)
  have hg₁ : ∀ μ ∈ (Finset.univ : Finset (Word n N)), ContinuousOn (g₁ μ)
      {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|} := fun μ _ ↦
    continuousOn_const.mul (continuousOn_betheAnsatz_mul_at hR Y X_L t μ ν)
  have hg₂ : ∀ μ ∈ (Finset.univ : Finset (Word n N)), ContinuousOn (g₂ μ)
      {ξ : Fin n → ℂ | ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R|} := fun μ _ ↦
    continuousOn_const.mul (continuousOn_betheAnsatz_mul_at hR Y X_R t μ ν)
  have hs₁ : (∑ μ : Word n N, matBOp n N ℂ i π μ *
      iteratedContourIntegral n (fun ξ ↦ betheAnsatz n N ξ X_L t μ ν * P ξ) R) =
      iteratedContourIntegral n (fun ξ ↦ ∑ μ : Word n N, g₁ μ ξ) R := by
    rw [iteratedContourIntegral_sum Finset.univ g₁ R hg₁]
    exact Finset.sum_congr rfl fun μ _ ↦ (iteratedContourIntegral_const_mul _ _ _).symm
  have hs₂ : (∑ μ : Word n N, matB'Op n N ℂ i π μ *
      iteratedContourIntegral n (fun ξ ↦ betheAnsatz n N ξ X_R t μ ν * P ξ) R) =
      iteratedContourIntegral n (fun ξ ↦ ∑ μ : Word n N, g₂ μ ξ) R := by
    rw [iteratedContourIntegral_sum Finset.univ g₂ R hg₂]
    exact Finset.sum_congr rfl fun μ _ ↦ (iteratedContourIntegral_const_mul _ _ _).symm
  rw [hs₁, hs₂, ← iteratedContourIntegral_add' (continuousOn_finsetSum Finset.univ hg₁)
    (continuousOn_finsetSum Finset.univ hg₂)]
  refine iteratedContourIntegral_congr (by linarith) fun ξ hξ ↦ ?_
  have hξabs : ∀ k, ξ k ∈ Metric.sphere (0 : ℂ) |R| := by
    simpa [abs_of_pos (zero_lt_one.trans hR)] using hξ
  have hbc := betheAnsatz_boundary (N := N) (torus_ne_zero_ne_one hR hξabs) i hX t
  have hbc_entry := congrFun (congrFun hbc π) ν
  rw [hbc_entry]
  simp only [g₁, g₂, Matrix.add_apply, Matrix.mul_apply, add_mul, Finset.sum_mul, mul_assoc]
  rfl

/-! ### Theorem 3.14 (`\label{352pm830}`, `\eqref{1227pm824}`) -/

/-- Theorem 3.14: the transition probability matrix `transitionMatrix Y X t`
equals `contourMatrix n N R Y X.1 t` for every radius `R > 1` and all ordered positions
`Y X : OrderedPos n` and `t : ℝ`. -/
theorem transitionMatrix_eq_contourMatrix {n N : ℕ} {R : ℝ} (hR : 1 < R)
    (Y X : OrderedPos n) (t : ℝ) :
    transitionMatrix (N := N) Y X t = contourMatrix n N R Y X.1 t := by
  symm
  exact transitionMatrix_eq_of_masterODE Y (fun Z s ↦ contourMatrix n N R Y Z.1 s)
    (fun Z s hlt ↦ contourMatrix_eq_zero_of_lt hR Z Y hlt s)
    (fun Z s π ν _ ↦ prop_3_5_masterEq (contourMatrix n N R Y)
      (contourMatrix_freeEvolODE hR Y) (contourMatrix_pairwiseBC hR Y) Z s π ν)
    (fun Z _ ↦ contourMatrix_zero hR Z Y) X t

/-- Explicit matrix formula `\eqref{1227pm824}` for `transitionMatrix Y X t`:
$\mathbf{P}_Y(X; t) = \dashint_C \cdots \dashint_C \sum_{\sigma \in \mathcal{S}_n}
\mathbf{A}_\sigma \prod_{i=1}^n \big(\xi_{\sigma(i)}^{x_i - y_{\sigma(i)} - 1}
e^{\varepsilon(\xi_i) t}\big)\, d\xi_1 \cdots d\xi_n$. -/
theorem transitionMatrix_eq_contourIntegral {n N : ℕ} {R : ℝ} (hR : 1 < R)
    (Y X : OrderedPos n) (t : ℝ) :
    transitionMatrix (N := N) Y X t = Matrix.of fun π ν ↦
      iteratedContourIntegral n (fun ξ ↦
        ∑ σ : Equiv.Perm (Fin n),
          scatterA n N σ ξ π ν *
            ∏ i : Fin n, ξ (σ i) ^ (X.1 i - Y.1 (σ i) - 1) *
              Complex.exp (betheEps (ξ i) * (t : ℂ))) R := by
  rw [transitionMatrix_eq_contourMatrix hR Y X t]
  ext π ν
  rw [contourMatrix_apply]
  refine iteratedContourIntegral_congr (by linarith) fun ξ hξ ↦ ?_
  have hξ0 : ∀ k, ξ k ≠ 0 := fun k ↦
    (torus_ne_zero_ne_one hR (by simpa [abs_of_pos (zero_lt_one.trans hR)] using hξ) k).1
  rw [betheAnsatz_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hy : (∏ i : Fin n, ξ i ^ (-Y.1 i - 1)) = ∏ i : Fin n, ξ (σ i) ^ (-Y.1 (σ i) - 1) :=
    (Equiv.prod_comp σ fun i ↦ ξ i ^ (-Y.1 i - 1)).symm
  have hlhs : (∏ i : Fin n, ξ (σ i) ^ X.1 i * Complex.exp (betheEps (ξ i) * (t : ℂ))) *
      scatterA n N σ ξ π ν * ∏ i : Fin n, ξ i ^ (-Y.1 i - 1) =
      scatterA n N σ ξ π ν *
        ∏ i : Fin n, (ξ (σ i) ^ X.1 i * Complex.exp (betheEps (ξ i) * (t : ℂ))) *
          ξ (σ i) ^ (-Y.1 (σ i) - 1) := by
    rw [hy, mul_right_comm _ (scatterA n N σ ξ π ν), mul_comm _ (scatterA n N σ ξ π ν),
      ← Finset.prod_mul_distrib]
  rw [hlhs]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_right_comm, ← zpow_add₀ (hξ0 (σ i))]
  congr 2; ring

/-- Explicit scalar formula of Theorem 3.14 for each individual transition
probability $P_{(Y,\nu)}(X,\pi; t)$. -/
theorem transitionProb_eq_contourIntegral {n N : ℕ} {R : ℝ} (hR : 1 < R)
    (Y X : OrderedPos n) (t : ℝ) (π ν : Word n N) :
    (transitionProb (Y, ν) (X, π) t : ℂ) =
      iteratedContourIntegral n (fun ξ ↦
        ∑ σ : Equiv.Perm (Fin n),
          scatterA n N σ ξ π ν *
            ∏ i : Fin n, ξ (σ i) ^ (X.1 i - Y.1 (σ i) - 1) *
              Complex.exp (betheEps (ξ i) * (t : ℂ))) R := by
  have h := congrFun (congrFun (transitionMatrix_eq_contourIntegral (N := N) hR Y X t) π) ν
  simpa [transitionMatrix_apply] using h

/-! ### Proof-sketch line 1931 typo counterexample and joint non-vacuity witness -/

/-- Counterexample for the proof-sketch typo at `line 1931` (`\xi_i^{x_i - y_i - 1}` instead of
`\xi_{\sigma(i)}^{x_i - y_{\sigma(i)} - 1}`): for `n = 2`, `N = 1`, `X = Y = ![0, 1]`, and any
circle of radius `R > 1`, the unpermuted non-identity integral in the proof sketch equals `-1 ≠ 0`,
whereas the true Proposition A.1 integrand (`\xi_{\sigma(i)}^{x_i - y_{\sigma(i)} - 1}`) gives `0`.
-/
theorem theorem_3_15_proof_sketch_typo_counterexample {R : ℝ} (hR : 1 < R) :
    let X : OrderedPos 2 :=
      ⟨![0, 1], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
    let w : Word 2 1 := fun _ ↦ 0
    iteratedContourIntegral 2 (fun ξ ↦
      ∑ σ ∈ (Finset.univ.filter (· ≠ (1 : Equiv.Perm (Fin 2)))),
        scatterA 2 1 σ ξ w w * ∏ i : Fin 2, ξ i ^ (X.1 i - X.1 i - 1)) R = -1 ∧
      (-1 : ℂ) ≠ 0 ∧
      iteratedContourIntegral 2 (fun ξ ↦
        ∑ σ ∈ (Finset.univ.filter (· ≠ (1 : Equiv.Perm (Fin 2)))),
          scatterA 2 1 σ ξ w w * ∏ i : Fin 2, ξ (σ i) ^ (X.1 i - X.1 (σ i) - 1)) R = 0 := by
  intro X w
  let s₀ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hfilt : (Finset.univ.filter (· ≠ (1 : Equiv.Perm (Fin 2)))) = {s₀} := by decide
  have hinv : Finset.univ.inversions s₀ = {(0, 1)} := by
    ext ⟨a, b⟩
    rw [Finset.mem_singleton, mem_inversions_iff, Prod.mk.injEq]
    fin_cases a <;> fin_cases b <;> decide
  have hs₀ : ∀ {ξ : Fin 2 → ℂ}, (∀ k, ξ k ≠ 0 ∧ ξ k ≠ 1) →
      scatterA 2 1 s₀ ξ w w = -((1 - ξ 0) * ξ 1) / ((1 - ξ 1) * ξ 0) := by
    intro ξ hξ
    have hww : w = w ∘ s₀ := funext fun _ ↦ rfl
    rw [scatterA_apply s₀ hξ w w, hinv, Finset.prod_singleton]
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd hww hne]
    have h0 : s₀ 0 = 1 := by decide
    have h1 : s₀ 1 = 0 := by decide
    rw [h0, h1, scatterFactor_same]
  have htypo :
      iteratedContourIntegral 2 (fun ξ ↦
        ∑ σ ∈ (Finset.univ.filter (· ≠ (1 : Equiv.Perm (Fin 2)))),
          scatterA 2 1 σ ξ w w * ∏ i : Fin 2, ξ i ^ (X.1 i - X.1 i - 1)) R = -1 := by
    simp_rw [hfilt, Finset.sum_singleton]
    let g : Fin 2 → ℂ → ℂ := ![fun z ↦ z ^ (-1 : ℤ) - z ^ (-2 : ℤ), fun z ↦ -(z - 1)⁻¹]
    have hcongr := iteratedContourIntegral_congr (n := 2)
      (f := fun ξ ↦ scatterA 2 1 s₀ ξ w w * ∏ i : Fin 2, ξ i ^ (X.1 i - X.1 i - 1))
      (g := fun ξ ↦ ∏ k : Fin 2, g k (ξ k)) (by linarith) fun ξ hξ ↦ by
        have hξ' : ∀ k : Fin 2, ξ k ≠ 0 ∧ ξ k ≠ 1 := torus_ne_zero_ne_one (n := 2) hR
          fun k ↦ by simpa [abs_of_pos (zero_lt_one.trans hR)] using hξ k
        rw [hs₀ hξ', Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [sub_self, zero_sub, _root_.zpow_neg_one, g, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have h10 : 1 - ξ 0 ≠ 0 := sub_ne_zero.mpr (hξ' 0).2.symm
        have h11 : 1 - ξ 1 ≠ 0 := sub_ne_zero.mpr (hξ' 1).2.symm
        have hz0 : ξ 0 ≠ 0 := (hξ' 0).1
        have hz1 : ξ 1 ≠ 0 := (hξ' 1).1
        have heq1 : (ξ 1 - 1)⁻¹ = -((1 - ξ 1)⁻¹) := by
          rw [← neg_sub (1 : ℂ) (ξ 1), inv_neg]
        have hz2 : (ξ 0) ^ (-2 : ℤ) = ((ξ 0) ^ 2)⁻¹ := zpow_neg _ 2
        rw [hz2, heq1]
        field_simp [hz0, hz1, h10, h11]
        ring
    rw [hcongr, iteratedContourIntegral_prod, Fin.prod_univ_two]
    have hi0 : dashCircleIntegral (g 0) R = 1 := by
      dsimp only [g, Matrix.cons_val_zero]
      have h0eq : (fun z : ℂ ↦ z ^ (-1 : ℤ) - z ^ (-2 : ℤ)) =
          fun z ↦ z ^ (-1 : ℤ) + (-1 : ℂ) * z ^ (-2 : ℤ) := funext fun z ↦ by
        simp [sub_eq_add_neg]
      rw [h0eq]
      have hnz : ∀ z ∈ Metric.sphere (0 : ℂ) |R|, z ≠ 0 := fun z hz h0 ↦ by
        have hnorm : ‖z‖ = R := by simpa [abs_of_pos (zero_lt_one.trans hR)] using hz
        simp [h0] at hnorm; linarith
      have hci1 : CircleIntegrable (fun z : ℂ ↦ z ^ (-1 : ℤ)) 0 R :=
        (continuousOn_id.zpow₀ (-1) fun z hz ↦ Or.inl (hnz z hz)).circleIntegrable'
      have hci2 : CircleIntegrable (fun z : ℂ ↦ (-1 : ℂ) * z ^ (-2 : ℤ)) 0 R :=
        (continuousOn_const.mul
          (continuousOn_id.zpow₀ (-2) fun z hz ↦ Or.inl (hnz z hz))).circleIntegrable'
      let F : Fin 2 → ℂ → ℂ := ![fun z ↦ z ^ (-1 : ℤ), fun z ↦ (-1 : ℂ) * z ^ (-2 : ℤ)]
      have hsum := dashCircleIntegral_sum Finset.univ F R fun j _ ↦ by
        fin_cases j; exacts [hci1, hci2]
      simp only [Fin.sum_univ_two, F, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
      have hsum' : dashCircleIntegral (fun z ↦ z ^ (-1 : ℤ) + (-1 : ℂ) * z ^ (-2 : ℤ)) R =
          dashCircleIntegral (fun z ↦ z ^ (-1 : ℤ)) R +
            (-1 : ℂ) * dashCircleIntegral (fun z ↦ z ^ (-2 : ℤ)) R := by
        rw [hsum, dashCircleIntegral_const_mul]
      rw [hsum', dashCircleIntegral_zpow (by linarith), dashCircleIntegral_zpow (by linarith)]
      simp
    have hi1 : dashCircleIntegral (g 1) R = -1 := by
      have h1eq : g 1 = fun z : ℂ ↦ (-1 : ℂ) * (z - 1)⁻¹ := funext fun z ↦ by
        simp [g]
      rw [h1eq, dashCircleIntegral_const_mul, dashCircleIntegral_def]
      have hmem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball, dist_zero_right]
      rw [circleIntegral.integral_sub_inv_of_mem_ball hmem]
      have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [inv_mul_cancel₀ hne, mul_one]
    rw [hi0, hi1, mul_neg_one]
  refine ⟨htypo, by norm_num, ?_⟩
  simp_rw [hfilt, Finset.sum_singleton]
  have hvan := prop_A_2_contour_vanish (n := 2) (N := 1) hR X X (fun _ ↦ le_rfl)
    (by decide : s₀ ≠ 1) w w
  rw [← hvan]
  refine iteratedContourIntegral_congr (by linarith) fun ξ hξ ↦ ?_
  have hξ0 : ∀ k : Fin 2, ξ k ≠ 0 := fun k ↦
    (torus_ne_zero_ne_one (n := 2) hR (by simpa [abs_of_pos (zero_lt_one.trans hR)] using hξ) k).1
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hy : (∏ i : Fin 2, ξ i ^ (-X.1 i - 1)) = ∏ i : Fin 2, ξ (s₀ i) ^ (-X.1 (s₀ i) - 1) :=
    (Equiv.prod_comp s₀ fun i ↦ ξ i ^ (-X.1 i - 1)).symm
  have hlhs : (∏ i : Fin 2, ξ (s₀ i) ^ X.1 i) * scatterA 2 1 s₀ ξ w w *
      ∏ i : Fin 2, ξ i ^ (-X.1 i - 1) =
      scatterA 2 1 s₀ ξ w w *
        ∏ i : Fin 2, ξ (s₀ i) ^ X.1 i * ξ (s₀ i) ^ (-X.1 (s₀ i) - 1) := by
    rw [hy, mul_right_comm _ (scatterA 2 1 s₀ ξ w w), mul_comm _ (scatterA 2 1 s₀ ξ w w),
      ← Finset.prod_mul_distrib]
  rw [hlhs]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← zpow_add₀ (hξ0 (s₀ i))]
  congr 2; ring

/-- Concrete non-vacuity check witnessing jointly that for `n = 3`, `N = 3`, `R = 2`, `t = 1`,
distinct initial and terminal positions `Y = ![0, 1, 3]` and `X = ![0, 2, 4]`, and non-constant
word `ν = ![2, 0, 1]`, the transition probability `transitionProb (Y, ν) (X, ν) 1` is strictly
positive and coincides with the Theorem 3.14 contour integral `\eqref{1227pm824}`. -/
theorem transitionProbability_nonvacuity_witness :
    let Y : OrderedPos 3 :=
      ⟨![0, 1, 3], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
    let X : OrderedPos 3 :=
      ⟨![0, 2, 4], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
    let ν : Word 3 3 := ![2, 0, 1]
    0 < transitionProb (Y, ν) (X, ν) 1 ∧
      (transitionProb (Y, ν) (X, ν) 1 : ℂ) =
        iteratedContourIntegral 3 (fun ξ ↦
          ∑ σ : Equiv.Perm (Fin 3),
            scatterA 3 3 σ ξ ν ν *
              ∏ i : Fin 3, ξ (σ i) ^ (X.1 i - Y.1 (σ i) - 1) *
                Complex.exp (betheEps (ξ i) * (1 : ℂ))) 2 := by
  intro Y X ν
  let Z : OrderedPos 3 :=
    ⟨![0, 2, 3], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  have hbeY : blockEnd Y 1 = 1 := by
    refine le_antisymm ?_ (le_blockEnd Y 1)
    by_contra hgt; push Not at hgt
    have h2 : blockEnd Y 1 = 2 := Fin.ext (by omega)
    have hc := blockEnd_consec Y 1; rw [h2] at hc; simp [Y] at hc
  have hnwY : nearestWeakerIdx (Y, ν) 1 = none :=
    (nearestWeakerIdx_eq_none_iff (Y, ν) 1).mpr fun j hj1 hj2 ↦ by
      rw [hbeY] at hj2; exact absurd (lt_of_lt_of_le hj1 hj2) (lt_irrefl _)
  have hjY : jumpStep (Y, ν) 1 = (Z, ν) := by
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) (funext fun i ↦ ?_)
    · rw [jumpStep_of_none_pos hnwY i, hbeY]
      fin_cases i <;> simp [Y, Z]
    · simp only [jumpStep_of_none_word hnwY i, hbeY]
      split_ifs with h1 h2
      · exact absurd (lt_of_le_of_lt h1.1 h1.2) (lt_irrefl _)
      · rw [h2]
      · rfl
  have hbeZ : blockEnd Z 2 = 2 := le_antisymm (Fin.le_last _) (le_blockEnd Z 2)
  have hnwZ : nearestWeakerIdx (Z, ν) 2 = none :=
    (nearestWeakerIdx_eq_none_iff (Z, ν) 2).mpr fun j hj1 hj2 ↦ by
      rw [hbeZ] at hj2; exact absurd (lt_of_lt_of_le hj1 hj2) (lt_irrefl _)
  have hjZ : jumpStep (Z, ν) 2 = (X, ν) := by
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) (funext fun i ↦ ?_)
    · rw [jumpStep_of_none_pos hnwZ i, hbeZ]
      fin_cases i <;> simp [Z, X]
    · simp only [jumpStep_of_none_word hnwZ i, hbeZ]
      split_ifs with h1 h2
      · exact absurd (lt_of_le_of_lt h1.1 h1.2) (lt_irrefl _)
      · rw [h2]
      · rfl
  have hsc : 1 ≤ stepCount 2 (Y, ν) (X, ν) := by
    have h1 : 1 ≤ stepCount 1 (Z, ν) (X, ν) := by
      rw [stepCount_succ]
      refine le_trans ?_
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (2 : Fin 3)))
      rw [hjZ, stepCount_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [stepCount_succ]
    refine le_trans h1 ?_
    refine le_trans ?_
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (1 : Fin 3)))
    rw [hjY]
  have hs : Summable fun m : ℕ ↦
      ((1 : ℝ) ^ m / (m.factorial : ℝ)) * (stepCount m (Y, ν) (X, ν) : ℝ) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      (Real.summable_pow_div_factorial (3 : ℝ))
    have hle : (stepCount m (Y, ν) (X, ν) : ℝ) ≤ (3 : ℝ) ^ m := by
      exact_mod_cast stepCount_le_pow m (Y, ν) (X, ν)
    rw [one_pow, one_div, div_eq_mul_inv, mul_comm ((3 : ℝ) ^ m)]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hterm : (0 : ℝ) < ((1 : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ)) *
      (stepCount 2 (Y, ν) (X, ν) : ℝ) := by
    have : (1 : ℝ) ≤ (stepCount 2 (Y, ν) (X, ν) : ℝ) := by exact_mod_cast hsc
    positivity
  have htsum : (0 : ℝ) < ∑' m : ℕ,
      ((1 : ℝ) ^ m / (m.factorial : ℝ)) * (stepCount m (Y, ν) (X, ν) : ℝ) :=
    lt_of_lt_of_le hterm (hs.le_tsum 2 fun m _ ↦ by positivity)
  refine ⟨?_, ?_⟩
  · rw [transitionProb_def]
    exact mul_pos (Real.exp_pos _) htsum
  · exact transitionProb_eq_contourIntegral (R := 2) (by norm_num) Y X 1 ν ν

end Papers.arxiv_2509_00830
