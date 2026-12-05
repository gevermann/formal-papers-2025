module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21887.ExamplesMatrix
public import Papers.arxiv_2507_21887.TreeRealization

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Example 3.2: Model Construction, Laplace Transform, Pole Matrices, and $L^q$ Convergence

This module constructs the multi-type branching process of Example 3.2 of Kolesko, Meiners, and
Tomic (`arXiv:2507.21887v1`, Section 3, lines 882–943) on canonical `Mathlib` / `TauCeti` /
`PaperLib` carriers and proves Standing Assumptions **(A1)–(A3)**, the double-pole resolvent
matrices, $L^q$-convergence, and the explicit coming-generation formula:

- Two types (`0` = paper type $1$, `1` = paper type $2$): for any parameter $\alpha > 0$, type `0`
  gives birth to type-`0` offspring according to a rate-$\alpha$ homogeneous Poisson point process
  on $[0, \infty)$ together with one immediate type-`1` child at birth time $0$; type `1` gives
  birth independently to type-`1` offspring according to a rate-$\alpha$ homogeneous Poisson point
  process on $[0, \infty)$ and produces no type-`0` offspring.
- Intensity matrix Laplace transform:
  $\mathcal{L}\boldsymbol{\mu}(z) = \begin{pmatrix} \alpha/z & 1 \\ 0 & \alpha/z \end{pmatrix}$
  on $\mathcal{D}(\mathcal{L}\boldsymbol{\mu}) = \{\mathrm{Re}(z) > 0\}$.
- Standing Assumptions **(A1)** ($\rho_{\boldsymbol{\mu}(0)} = 0 < 1$) and **(A2)** with
  Malthusian parameter $\alpha$, double pole order $\mathtt{k}_\alpha = 2$, exact pole
  matrices $A_{\alpha, 1} = \begin{pmatrix} \alpha & 2\alpha \\ 0 & \alpha \end{pmatrix}$ and
  $A_{\alpha, 2} = \begin{pmatrix} 0 & \alpha^2 \\ 0 & 0 \end{pmatrix}$, Assumption **(A3)** for
  every $1 < q \le 2$, $L^q$-convergence, and the explicit coming-generation formula
  (`arxiv.tex`, lines 931–935) together with row proportionality (`lines 937–941`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Generic Complex Exponential and Block-List Helpers -/

private lemma measurable_pppBlockList_map {α : Type*} [MeasurableSpace α]
    (n : ℕ) (a : α) (d : ℝ × α) (k : ℕ) :
    Measurable fun b : BlockSample ↦
      ((pppBlockList n b).map fun s ↦ (s, a)).getD k d := by
  have hfn : (fun b : BlockSample ↦ ((pppBlockList n b).map fun s ↦ (s, a)).getD k d) =
      fun b : BlockSample ↦
        if k < b.1 then ((n : ℝ) + blockClip (b.2 k), a) else d := by
    funext b
    by_cases hk : k < b.1
    · simp only [hk, ↓reduceIte, List.getD_eq_getElem?_getD, pppBlockList_def, List.map_map,
        Function.comp_def]
      have hlen :
          k < ((List.range b.1).map fun m ↦ ((n : ℝ) + blockClip (b.2 m), a)).length := by
        simpa using hk
      rw [List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_map, List.getElem_range]
    · have hlen : ((pppBlockList n b).map fun s ↦ (s, a)).length ≤ k := by
        rw [List.length_map, length_pppBlockList]
        exact not_lt.mp hk
      simp only [hk, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
  rw [hfn]
  have hcond : MeasurableSet {b : BlockSample | k < b.1} :=
    measurableSet_lt measurable_const measurable_fst
  exact Measurable.ite hcond
    ((measurable_const.add
      (measurable_blockClip.comp ((measurable_pi_apply k).comp measurable_snd))).prodMk
      measurable_const)
    measurable_const

private lemma lintegral_pppCountMeasure_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ} {r : ℝ≥0}
    (hPRM : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ))))
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ ω, N ω s ∂P = ((r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ))) s := by
  let f : ℝ → ℝ≥0∞ := s.indicator fun _ ↦ 1
  have hf : Measurable f := measurable_const.indicator hs
  have h1 : ∀ ω, N ω s = ∫⁻ x, f x ∂(N ω) := fun ω ↦ by
    dsimp [f]; rw [lintegral_indicator hs, setLIntegral_one]
  simp_rw [h1]
  rw [hPRM.lintegral_lintegral_eq hf]
  dsimp [f]
  rw [lintegral_indicator hs, setLIntegral_one]
  simp

private lemma integrableOn_cexp_neg_mul_Ioi {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ))) (Set.Ioi 0) volume := by
  have hfin : ∫⁻ x in Set.Ioi (0 : ℝ), ‖Complex.exp (-w * (x : ℂ))‖ₑ ∂volume < ⊤ := by
    have hle1 : ∫⁻ x in Set.Ioi (0 : ℝ), ‖Complex.exp (-w * (x : ℂ))‖ₑ ∂volume ≤
        ∫⁻ x in Set.Ici (0 : ℝ), ‖Complex.exp (-w * (x : ℂ))‖ₑ ∂volume :=
      lintegral_mono_set Set.Ioi_subset_Ici_self
    have hle2 : ∫⁻ x in Set.Ici (0 : ℝ), ‖Complex.exp (-w * (x : ℂ))‖ₑ ∂volume ≤
        ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (x ^ 0 * Real.exp (-w.re * x)) ∂volume := by
      refine setLIntegral_mono' measurableSet_Ici fun x _ ↦ ?_
      have hnorm : ‖Complex.exp (-w * (x : ℂ))‖ = Real.exp (-w.re * x) := by
        rw [Complex.norm_exp]; simp
      rw [← ofReal_norm, hnorm, pow_zero, one_mul]
    exact (hle1.trans hle2).trans_lt (lintegral_pow_mul_exp_lt_top 0 hw)
  exact ⟨(Continuous.aestronglyMeasurable (by fun_prop)).restrict, hfin⟩

private lemma integral_cexp_neg_mul_Ici {w : ℂ} (hw : 0 < w.re) :
    ∫ x in Set.Ici (0 : ℝ), Complex.exp (-w * (x : ℂ)) ∂volume = 1 / w := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hvol : volume.restrict (Set.Ici (0 : ℝ)) = volume.restrict (Set.Ioi (0 : ℝ)) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  change ∫ x : ℝ, Complex.exp (-w * (x : ℂ)) ∂(volume.restrict (Set.Ici (0 : ℝ))) = 1 / w
  rw [hvol]
  let F : ℝ → ℂ := fun x ↦ -Complex.exp (-w * (x : ℂ)) / w
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (-w * (x : ℂ))) x := fun x _ ↦ by
    have hcoe : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hx : HasDerivAt (fun t : ℝ ↦ -w * (t : ℂ)) (-w * 1) x := hcoe.const_mul (-w)
    have hexp := hx.cexp
    have hdiv := (hexp.neg).div_const w
    have hval : -((Complex.exp (-w * (x : ℂ)) * (-w * 1))) / w = Complex.exp (-w * (x : ℂ)) := by
      field_simp [hw0]
    exact hval ▸ hdiv
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun x : ℝ ↦ ‖F x‖) = fun x : ℝ ↦ Real.exp (-w.re * x) / ‖w‖ := by
      ext x
      dsimp [F]
      rw [norm_div, norm_neg, Complex.norm_exp]
      simp
    rw [hnorm]
    have hexp_tend : Tendsto (fun x : ℝ ↦ Real.exp (-w.re * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hw)))
    simpa [zero_div] using hexp_tend.div_const ‖w‖
  have hint :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_cexp_neg_mul_Ioi hw) htend
  dsimp [F] at hint
  rw [hint]
  simp [neg_div]

private lemma lintegral_exp_neg_mul_Ici_eq_top {θ : ℝ} (hθ : θ ≤ 0) :
    ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-θ * x)) ∂volume = ⊤ := by
  have h1 : ∫⁻ _x in Set.Ici (0 : ℝ), (1 : ℝ≥0∞) ∂volume ≤
      ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-θ * x)) ∂volume := by
    refine setLIntegral_mono' measurableSet_Ici fun x hx ↦ ?_
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    have hnonneg : 0 ≤ -θ * x := mul_nonneg (neg_nonneg.mpr hθ) hx0
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hnonneg)
  have htop : ∫⁻ _x in Set.Ici (0 : ℝ), (1 : ℝ≥0∞) ∂volume = ⊤ := by
    simp [Real.volume_Ici]
  rw [htop] at h1
  exact top_le_iff.mp h1

/-- Integrability of `s ^ m * Real.exp (-θ * s)` on `[0, ∞)` for `0 < θ`. -/
theorem integrable_pow_mul_exp_Ici (m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun s : ℝ ↦ s ^ m * Real.exp (-θ * s)) (volume.restrict (Set.Ici (0 : ℝ))) := by
  have hfin : ∫⁻ s in Set.Ici (0 : ℝ), ‖s ^ m * Real.exp (-θ * s)‖ₑ ∂volume < ⊤ := by
    have hle : ∫⁻ s in Set.Ici (0 : ℝ), ‖s ^ m * Real.exp (-θ * s)‖ₑ ∂volume ≤
        ∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal (s ^ m * Real.exp (-θ * s)) ∂volume := by
      refine setLIntegral_mono' measurableSet_Ici fun s hs ↦ ?_
      have hs0 : 0 ≤ s := Set.mem_Ici.mp hs
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0 m) (Real.exp_pos _).le)]
    exact hle.trans_lt (lintegral_pow_mul_exp_lt_top m hθ)
  exact ⟨(Continuous.aestronglyMeasurable (by fun_prop)).restrict, hfin⟩

/-- Exact Lebesgue integral $\int_{[0, \infty)} e^{-\theta s}\,\mathrm{d}s = 1/\theta$ for
$\theta > 0$. -/
theorem integral_exp_neg_mul_Ici_real {θ : ℝ} (hθ : 0 < θ) :
    ∫ s in Set.Ici (0 : ℝ), Real.exp (-θ * s) ∂volume = 1 / θ := by
  have hint : Integrable (fun s : ℝ ↦ Complex.exp (-(θ : ℂ) * (s : ℂ)))
      (volume.restrict (Set.Ici (0 : ℝ))) := by
    have hI := integrableOn_cexp_neg_mul_Ioi (w := (θ : ℂ)) (by simpa using hθ)
    have hvol : volume.restrict (Set.Ici (0 : ℝ)) = volume.restrict (Set.Ioi (0 : ℝ)) :=
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
    change Integrable _ (volume.restrict (Set.Ici (0 : ℝ)))
    rw [hvol]
    exact hI
  have hre : (fun s : ℝ ↦ Complex.reCLM (Complex.exp (-(θ : ℂ) * (s : ℂ)))) =
      fun s : ℝ ↦ Real.exp (-θ * s) := funext fun s ↦ by
    change (Complex.exp (-(θ : ℂ) * (s : ℂ))).re = _
    rw [show -(θ : ℂ) * (s : ℂ) = ((-θ * s : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
  calc ∫ s in Set.Ici (0 : ℝ), Real.exp (-θ * s) ∂volume
      = ∫ s in Set.Ici (0 : ℝ), Complex.reCLM (Complex.exp (-(θ : ℂ) * (s : ℂ))) ∂volume := by
        rw [hre]
    _ = Complex.reCLM (∫ s in Set.Ici (0 : ℝ), Complex.exp (-(θ : ℂ) * (s : ℂ)) ∂volume) :=
        Complex.reCLM.integral_comp_comm hint
    _ = 1 / θ := by
        rw [integral_cexp_neg_mul_Ici (w := (θ : ℂ)) (by simpa using hθ)]
        change (1 / (θ : ℂ)).re = 1 / θ
        norm_cast

/-! ### 2. Realization of Example 3.2 on `TreeOmega 2 Ex32Node` -/

/-- Single-node reproduction data for Example 3.2: two independent Poisson point process block
sequences `x.1` (type `0` producing type `0` at rate $\alpha$) and `x.2` (type `1` producing
type `1` at rate $\alpha$). -/
abbrev Ex32Node : Type :=
  (ℕ → BlockSample) × (ℕ → BlockSample)

/-- Single-node product probability measure $\mathrm{PPP}(r) \otimes \mathrm{PPP}(r)$ for
Example 3.2 (`r = α`). -/
def ex32NodeLaw (r : ℝ≥0) : Measure Ex32Node :=
  (pppMeasure r).prod (pppMeasure r)

instance isProbabilityMeasure_ex32NodeLaw (r : ℝ≥0) :
    IsProbabilityMeasure (ex32NodeLaw r) := by
  dsimp [ex32NodeLaw]
  infer_instance

private def ex32BlocksZero (x : Ex32Node) (n : ℕ) : List (ℝ × Fin 2) :=
  sortBlocksByFst ((pppBlockList n (x.1 n)).map fun s ↦ (s, (0 : Fin 2)))

private def ex32BlocksOne (x : Ex32Node) (n : ℕ) : List (ℝ × Fin 2) :=
  sortBlocksByFst ((pppBlockList n (x.2 n)).map fun s ↦ (s, (1 : Fin 2)))

private lemma ex32BlocksZero_sort (x : Ex32Node) (n : ℕ) :
    (ex32BlocksZero x n).Pairwise (fun a b : ℝ × Fin 2 ↦ a.1 ≤ b.1) :=
  pairwise_sortBlocksByFst _

private lemma ex32BlocksOne_sort (x : Ex32Node) (n : ℕ) :
    (ex32BlocksOne x n).Pairwise (fun a b : ℝ × Fin 2 ↦ a.1 ≤ b.1) :=
  pairwise_sortBlocksByFst _

private lemma ex32BlocksZero_bound (x : Ex32Node) (n : ℕ) :
    ∀ p ∈ ex32BlocksZero x n, (n : ℝ) ≤ p.1 ∧ p.1 < (n : ℝ) + 1 := by
  intro p hp
  dsimp [ex32BlocksZero] at hp
  have hm := ((perm_sortBlocksByFst _).mem_iff).mp hp
  rcases List.mem_map.mp hm with ⟨s, hs, rfl⟩
  exact mem_pppBlockList_Ico hs

private lemma ex32BlocksOne_bound (x : Ex32Node) (n : ℕ) :
    ∀ p ∈ ex32BlocksOne x n, (n : ℝ) ≤ p.1 ∧ p.1 < (n : ℝ) + 1 := by
  intro p hp
  dsimp [ex32BlocksOne] at hp
  have hm := ((perm_sortBlocksByFst _).mem_iff).mp hp
  rcases List.mem_map.mp hm with ⟨s, hs, rfl⟩
  exact mem_pppBlockList_Ico hs

private lemma ex32BlocksZero_len_meas (n : ℕ) :
    Measurable fun x : Ex32Node ↦ (ex32BlocksZero x n).length := by
  have hfn : (fun x : Ex32Node ↦ (ex32BlocksZero x n).length) = fun x : Ex32Node ↦ (x.1 n).1 := by
    funext x
    dsimp [ex32BlocksZero]
    rw [(perm_sortBlocksByFst _).length_eq, List.length_map, length_pppBlockList]
  rw [hfn]
  exact measurable_fst.comp ((measurable_pi_apply n).comp measurable_fst)

private lemma ex32BlocksOne_len_meas (n : ℕ) :
    Measurable fun x : Ex32Node ↦ (ex32BlocksOne x n).length := by
  have hfn : (fun x : Ex32Node ↦ (ex32BlocksOne x n).length) = fun x : Ex32Node ↦ (x.2 n).1 := by
    funext x
    dsimp [ex32BlocksOne]
    rw [(perm_sortBlocksByFst _).length_eq, List.length_map, length_pppBlockList]
  rw [hfn]
  exact measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd)

private lemma ex32BlocksZero_getD_meas (n idx : ℕ) :
    Measurable fun x : Ex32Node ↦ (ex32BlocksZero x n).getD idx (0, (0 : Fin 2)) := by
  let L : Ex32Node → List (ℝ × Fin 2) :=
    fun x ↦ (pppBlockList n (x.1 n)).map fun s ↦ (s, (0 : Fin 2))
  have hlen : Measurable fun x : Ex32Node ↦ (L x).length := by
    have hfn : (fun x : Ex32Node ↦ (L x).length) = fun x ↦ (x.1 n).1 := by
      funext x; simp [L, length_pppBlockList]
    rw [hfn]
    exact measurable_fst.comp ((measurable_pi_apply n).comp measurable_fst)
  have hget : ∀ k, Measurable fun x : Ex32Node ↦ (L x).getD k (0, (0 : Fin 2)) := fun k ↦
    (measurable_pppBlockList_map n (0 : Fin 2) (0, (0 : Fin 2)) k).comp
      ((measurable_pi_apply n).comp measurable_fst)
  exact measurable_sortBlocksByFst_getD (0, (0 : Fin 2)) L hlen hget idx

private lemma ex32BlocksOne_getD_meas (n idx : ℕ) :
    Measurable fun x : Ex32Node ↦ (ex32BlocksOne x n).getD idx (0, (0 : Fin 2)) := by
  let L : Ex32Node → List (ℝ × Fin 2) :=
    fun x ↦ (pppBlockList n (x.2 n)).map fun s ↦ (s, (1 : Fin 2))
  have hlen : Measurable fun x : Ex32Node ↦ (L x).length := by
    have hfn : (fun x : Ex32Node ↦ (L x).length) = fun x ↦ (x.2 n).1 := by
      funext x; simp [L, length_pppBlockList]
    rw [hfn]
    exact measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd)
  have hget : ∀ k, Measurable fun x : Ex32Node ↦ (L x).getD k (0, (0 : Fin 2)) := fun k ↦
    (measurable_pppBlockList_map n (1 : Fin 2) (0, (0 : Fin 2)) k).comp
      ((measurable_pi_apply n).comp measurable_snd)
  exact measurable_sortBlocksByFst_getD (0, (0 : Fin 2)) L hlen hget idx

private def ex32Delay : Fin 2 → ℕ → Ex32Node → ℝ≥0∞
  | 0, 0, _ => 0
  | 0, k + 1, x => blockConcatDelay (0 : Fin 2) ex32BlocksZero x k
  | 1, k, x => blockConcatDelay (0 : Fin 2) ex32BlocksOne x k

private def ex32Type : Fin 2 → ℕ → Ex32Node → Fin 2
  | 0, 0, _ => (1 : Fin 2)
  | 0, _ + 1, _ => (0 : Fin 2)
  | 1, _, _ => (1 : Fin 2)

private lemma ex32Delay_mono (i : Fin 2) (x : Ex32Node) :
    Monotone (fun k ↦ ex32Delay i k x) := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · intro a b hab
    cases a with
    | zero =>
      dsimp [ex32Delay]
      exact bot_le
    | succ a =>
      cases b with
      | zero => exact absurd hab (Nat.not_succ_le_zero a)
      | succ b =>
        dsimp [ex32Delay]
        exact monotone_blockConcatDelay (0 : Fin 2) ex32BlocksZero ex32BlocksZero_sort
          ex32BlocksZero_bound x (Nat.succ_le_succ_iff.mp hab)
  · exact monotone_blockConcatDelay (0 : Fin 2) ex32BlocksOne ex32BlocksOne_sort
      ex32BlocksOne_bound x

private lemma ex32Delay_meas (i : Fin 2) (k : ℕ) : Measurable (ex32Delay i k) := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · cases k with
    | zero => exact measurable_const
    | succ k =>
      exact (measurable_blockConcat (0 : Fin 2) ex32BlocksZero ex32BlocksZero_len_meas
        ex32BlocksZero_getD_meas k).1
  · exact (measurable_blockConcat (0 : Fin 2) ex32BlocksOne ex32BlocksOne_len_meas
      ex32BlocksOne_getD_meas k).1

private lemma ex32Type_meas (i : Fin 2) (k : ℕ) : Measurable (ex32Type i k) := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · cases k <;> exact measurable_const
  · exact measurable_const

/-- Constructive multi-type general branching process realization for Example 3.2
(`arXiv:2507.21887v1`, lines 882–943) on `TreeOmega 2 Ex32Node`. -/
def ex32Process : MultitypeBranchingProcess 2 (TreeOmega 2 Ex32Node) :=
  treeBranchingProcess ex32Delay ex32Type ex32Delay_mono ex32Delay_meas ex32Type_meas

private lemma ex32Process_eq :
    ex32Process =
      treeBranchingProcess ex32Delay ex32Type ex32Delay_mono ex32Delay_meas ex32Type_meas := rfl

/-- Ancestor type of `ex32Process` on `ω : TreeOmega 2 Ex32Node`. -/
theorem ex32Process_ancestorType (ω : TreeOmega 2 Ex32Node) :
    ex32Process.ancestorType ω = ω.1 := by
  rw [ex32Process_eq, treeBranchingProcess_ancestorType]

/-- Child `0` of a type-`0` node has birth delay `0` in `ex32Process`. -/
theorem ex32Process_birthDelay_zero_zero (u : List ℕ) (ω : TreeOmega 2 Ex32Node) :
    ex32Process.birthDelay u 0 0 ω = 0 := by
  rw [ex32Process_eq, treeBranchingProcess_birthDelay]; rfl

/-- Child `0` of a type-`0` node has type `1` in `ex32Process`. -/
theorem ex32Process_childType_zero_zero (u : List ℕ) (ω : TreeOmega 2 Ex32Node) :
    ex32Process.childType u 0 0 ω = 1 := by
  rw [ex32Process_eq, treeBranchingProcess_childType]; rfl

/-- Child `k + 1` of a type-`0` node has type `0` in `ex32Process`. -/
theorem ex32Process_childType_zero_succ (u : List ℕ) (k : ℕ) (ω : TreeOmega 2 Ex32Node) :
    ex32Process.childType u 0 (k + 1) ω = 0 := by
  rw [ex32Process_eq, treeBranchingProcess_childType]; rfl

/-- Every child of a type-`1` node has type `1` in `ex32Process`. -/
theorem ex32Process_childType_one (u : List ℕ) (k : ℕ) (ω : TreeOmega 2 Ex32Node) :
    ex32Process.childType u 1 k ω = 1 := by
  rw [ex32Process_eq, treeBranchingProcess_childType]; rfl

/-- Product probability law on `TreeOmega 2 Ex32Node` for Example 3.2 with rate `r = α` and
ancestor-type distribution `μ_anc`. -/
def ex32Measure (r : ℝ≥0) (μ_anc : Measure (Fin 2)) : Measure (TreeOmega 2 Ex32Node) :=
  treeMeasure μ_anc (ex32NodeLaw r)

/-- Unfolding identity for `ex32Measure`. -/
theorem ex32Measure_eq (r : ℝ≥0) (μ_anc : Measure (Fin 2)) :
    ex32Measure r μ_anc = treeMeasure μ_anc (ex32NodeLaw r) := by rfl

instance isProbabilityMeasure_ex32Measure (r : ℝ≥0) (μ_anc : Measure (Fin 2))
    [IsProbabilityMeasure μ_anc] : IsProbabilityMeasure (ex32Measure r μ_anc) := by
  rw [ex32Measure_eq]
  infer_instance

/-- I.i.d. branching law property for Example 3.2. -/
theorem isIIDBranchingLaw_ex32 (r : ℝ≥0) (μ_anc : Measure (Fin 2)) [IsProbabilityMeasure μ_anc] :
    ex32Process.IsIIDBranchingLaw (ex32Measure r μ_anc) :=
  isIIDBranchingLaw_treeBranchingProcess ex32Delay ex32Type ex32Delay_mono
    ex32Delay_meas ex32Type_meas

private lemma ex32BlocksZero_type_all (x : Ex32Node) (k : ℕ)
    (hk : blockConcatDelay (0 : Fin 2) ex32BlocksZero x k < ⊤) :
    blockConcatType (0 : Fin 2) ex32BlocksZero x k = (0 : Fin 2) := by
  classical
  by_contra hne
  have hm_ne :
      (Measure.sum fun k' : ℕ ↦
        {m : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksZero x m < ⊤ ∧
          blockConcatType (0 : Fin 2) ex32BlocksZero x m = (1 : Fin 2)}.indicator
          (fun m ↦ Measure.dirac
            (blockConcatDelay (0 : Fin 2) ex32BlocksZero x m).toReal) k') Set.univ = 0 := by
    have h1 := offspringPointProcess_blockConcat_eq (0 : Fin 2) ex32BlocksZero
      (fun y n p hp ↦ (Nat.cast_nonneg n).trans (ex32BlocksZero_bound y n p hp).1) x 1
    have h0 : (Measure.sum fun n : ℕ ↦
        ((ex32BlocksZero x n).map fun p ↦
          if p.2 = (1 : Fin 2) then Measure.dirac p.1 else 0).sum) = 0 := by
      have hterm : ∀ n : ℕ, ((ex32BlocksZero x n).map fun p ↦
          if p.2 = (1 : Fin 2) then Measure.dirac p.1 else 0).sum = 0 := fun n ↦ by
        have hperm := list_sum_map_measure_of_perm
          (perm_sortBlocksByFst ((pppBlockList n (x.1 n)).map fun s ↦ (s, (0 : Fin 2))))
          (fun p : ℝ × Fin 2 ↦ if p.2 = (1 : Fin 2) then Measure.dirac p.1 else 0)
        dsimp [ex32BlocksZero]
        rw [hperm, List.map_map]
        simp only [Function.comp_def, ↓reduceIte, zero_ne_one, List.map_const',
          List.sum_replicate, smul_zero]
      simp_rw [hterm]
      simp
    rw [h1, h0]
    simp
  have ht1 : blockConcatType (0 : Fin 2) ex32BlocksZero x k = (1 : Fin 2) := by
    have hval := (blockConcatType (0 : Fin 2) ex32BlocksZero x k).2
    have hne0 : (blockConcatType (0 : Fin 2) ex32BlocksZero x k).1 ≠ 0 :=
      fun h ↦ hne (Fin.ext h)
    ext
    omega
  have hge : (1 : ℝ≥0∞) ≤
      (Measure.sum fun k' : ℕ ↦
        {m : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksZero x m < ⊤ ∧
          blockConcatType (0 : Fin 2) ex32BlocksZero x m = (1 : Fin 2)}.indicator
          (fun m ↦ Measure.dirac
            (blockConcatDelay (0 : Fin 2) ex32BlocksZero x m).toReal) k') Set.univ := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    calc (1 : ℝ≥0∞)
        = ({m : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksZero x m < ⊤ ∧
            blockConcatType (0 : Fin 2) ex32BlocksZero x m = (1 : Fin 2)}.indicator
            (fun m ↦ Measure.dirac
              (blockConcatDelay (0 : Fin 2) ex32BlocksZero x m).toReal) k) Set.univ := by
          rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr ⟨hk, ht1⟩)]
          simp
      _ ≤ _ := le_tsum (fun m ↦
          ({m' : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksZero x m' < ⊤ ∧
            blockConcatType (0 : Fin 2) ex32BlocksZero x m' = (1 : Fin 2)}.indicator
            (fun m' ↦ Measure.dirac
              (blockConcatDelay (0 : Fin 2) ex32BlocksZero x m').toReal) m) Set.univ) k
  rw [hm_ne] at hge
  exact not_le_of_gt zero_lt_one hge

private lemma ex32BlocksOne_type_all (x : Ex32Node) (k : ℕ)
    (hk : blockConcatDelay (0 : Fin 2) ex32BlocksOne x k < ⊤) :
    blockConcatType (0 : Fin 2) ex32BlocksOne x k = (1 : Fin 2) := by
  classical
  by_contra hne
  have hm_ne :
      (Measure.sum fun k' : ℕ ↦
        {m : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksOne x m < ⊤ ∧
          blockConcatType (0 : Fin 2) ex32BlocksOne x m = (0 : Fin 2)}.indicator
          (fun m ↦ Measure.dirac
            (blockConcatDelay (0 : Fin 2) ex32BlocksOne x m).toReal) k') Set.univ = 0 := by
    have h1 := offspringPointProcess_blockConcat_eq (0 : Fin 2) ex32BlocksOne
      (fun y n p hp ↦ (Nat.cast_nonneg n).trans (ex32BlocksOne_bound y n p hp).1) x 0
    have h0 : (Measure.sum fun n : ℕ ↦
        ((ex32BlocksOne x n).map fun p ↦
          if p.2 = (0 : Fin 2) then Measure.dirac p.1 else 0).sum) = 0 := by
      have hterm : ∀ n : ℕ, ((ex32BlocksOne x n).map fun p ↦
          if p.2 = (0 : Fin 2) then Measure.dirac p.1 else 0).sum = 0 := fun n ↦ by
        have hperm := list_sum_map_measure_of_perm
          (perm_sortBlocksByFst ((pppBlockList n (x.2 n)).map fun s ↦ (s, (1 : Fin 2))))
          (fun p : ℝ × Fin 2 ↦ if p.2 = (0 : Fin 2) then Measure.dirac p.1 else 0)
        dsimp [ex32BlocksOne]
        rw [hperm, List.map_map]
        simp only [Function.comp_def, ↓reduceIte, one_ne_zero, List.map_const',
          List.sum_replicate, smul_zero]
      simp_rw [hterm]
      simp
    rw [h1, h0]
    simp
  have ht0 : blockConcatType (0 : Fin 2) ex32BlocksOne x k = (0 : Fin 2) := by
    have hval := (blockConcatType (0 : Fin 2) ex32BlocksOne x k).2
    have hne1 : (blockConcatType (0 : Fin 2) ex32BlocksOne x k).1 ≠ 1 :=
      fun h ↦ hne (Fin.ext h)
    ext
    omega
  have hge : (1 : ℝ≥0∞) ≤
      (Measure.sum fun k' : ℕ ↦
        {m : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksOne x m < ⊤ ∧
          blockConcatType (0 : Fin 2) ex32BlocksOne x m = (0 : Fin 2)}.indicator
          (fun m ↦ Measure.dirac
            (blockConcatDelay (0 : Fin 2) ex32BlocksOne x m).toReal) k') Set.univ := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    calc (1 : ℝ≥0∞)
        = ({m : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksOne x m < ⊤ ∧
            blockConcatType (0 : Fin 2) ex32BlocksOne x m = (0 : Fin 2)}.indicator
            (fun m ↦ Measure.dirac
              (blockConcatDelay (0 : Fin 2) ex32BlocksOne x m).toReal) k) Set.univ := by
          rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr ⟨hk, ht0⟩)]
          simp
      _ ≤ _ := le_tsum (fun m ↦
          ({m' : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksOne x m' < ⊤ ∧
            blockConcatType (0 : Fin 2) ex32BlocksOne x m' = (0 : Fin 2)}.indicator
            (fun m' ↦ Measure.dirac
              (blockConcatDelay (0 : Fin 2) ex32BlocksOne x m').toReal) m) Set.univ) k
  rw [hm_ne] at hge
  exact not_le_of_gt zero_lt_one hge

/-- Type `0` → `0` offspring point process in Example 3.2 equals `pppCountMeasure (ω.2 u).1`. -/
theorem ex32_offspringPointProcess_zero_zero (u : List ℕ) (ω : TreeOmega 2 Ex32Node) :
    ex32Process.offspringPointProcess u 0 0 ω = pppCountMeasure (ω.2 u).1 := by
  rw [ex32Process_eq, MultitypeBranchingProcess.offspringPointProcess_def]
  have hblocks : (Measure.sum fun k : ℕ ↦
      {k' : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksZero (ω.2 u) k' < ⊤ ∧
        blockConcatType (0 : Fin 2) ex32BlocksZero (ω.2 u) k' = (0 : Fin 2)}.indicator
        (fun k' ↦ Measure.dirac (blockConcatDelay (0 : Fin 2) ex32BlocksZero (ω.2 u) k').toReal)
        k) = pppCountMeasure (ω.2 u).1 := by
    have h1 := offspringPointProcess_blockConcat_eq (0 : Fin 2) ex32BlocksZero
      (fun x n p hp ↦ (Nat.cast_nonneg n).trans (ex32BlocksZero_bound x n p hp).1) (ω.2 u) 0
    rw [h1, pppCountMeasure_def]
    congr 1
    ext n
    have hperm := list_sum_map_measure_of_perm
      (perm_sortBlocksByFst ((pppBlockList n ((ω.2 u).1 n)).map fun s ↦ (s, (0 : Fin 2))))
      (fun p : ℝ × Fin 2 ↦ if p.2 = (0 : Fin 2) then Measure.dirac p.1 else 0)
    dsimp [ex32BlocksZero]
    rw [hperm, List.map_map]
    simp only [Function.comp_def, ↓reduceIte, ← pppBlockMeasure_eq_list_sum]
  rw [← hblocks]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  let T := treeBranchingProcess ex32Delay ex32Type ex32Delay_mono ex32Delay_meas ex32Type_meas
  have hshift : ∀ f : ℕ → ℝ≥0∞, f 0 = 0 → (∑' k : ℕ, f k) = ∑' k : ℕ, f (k + 1) := fun f hf0 ↦ by
    have heq : (∑' k : ℕ, f (k + 1)) = ∑' k : {k : ℕ // k ≠ 0}, f k.1 := by
      let e : ℕ ≃ {k : ℕ // k ≠ 0} :=
        { toFun := fun k ↦ ⟨k + 1, Nat.succ_ne_zero k⟩
          invFun := fun k ↦ k.1 - 1
          left_inv := fun k ↦ Nat.add_sub_cancel k 1
          right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero k.2)) }
      exact e.tsum_eq (fun k : {k : ℕ // k ≠ 0} ↦ f k.1)
    rw [heq]
    symm
    refine tsum_subtype_eq_of_support_subset (s := {k : ℕ | k ≠ 0}) fun k hk ↦ ?_
    intro h0
    subst h0
    exact hk hf0
  rw [hshift _ (by
    have h0 : 0 ∉ {k' : ℕ | T.birthDelay u 0 k' ω < ⊤ ∧ T.childType u 0 k' ω = (0 : Fin 2)} := by
      simp [T, treeBranchingProcess_childType, ex32Type]
    rw [Set.indicator_of_notMem h0]; rfl)]
  refine tsum_congr fun k ↦ ?_
  have hbd :
      T.birthDelay u 0 (k + 1) ω = blockConcatDelay (0 : Fin 2) ex32BlocksZero (ω.2 u) k := by
    rw [treeBranchingProcess_birthDelay]; rfl
  have hct : T.childType u 0 (k + 1) ω = (0 : Fin 2) := by
    rw [treeBranchingProcess_childType]; rfl
  by_cases hk : blockConcatDelay (0 : Fin 2) ex32BlocksZero (ω.2 u) k < ⊤
  · have hmem1 : k + 1 ∈ {k' : ℕ | T.birthDelay u 0 k' ω < ⊤ ∧ T.childType u 0 k' ω = 0} :=
      ⟨hbd ▸ hk, hct⟩
    have hmem2 : k ∈ {k' : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksZero (ω.2 u) k' < ⊤ ∧
        blockConcatType (0 : Fin 2) ex32BlocksZero (ω.2 u) k' = 0} :=
      ⟨hk, ex32BlocksZero_type_all (ω.2 u) k hk⟩
    rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, hbd]
  · have hnot1 : k + 1 ∉ {k' : ℕ | T.birthDelay u 0 k' ω < ⊤ ∧ T.childType u 0 k' ω = 0} :=
      fun h ↦ hk (hbd ▸ h.1)
    have hnot2 : k ∉ {k' : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksZero (ω.2 u) k' < ⊤ ∧
        blockConcatType (0 : Fin 2) ex32BlocksZero (ω.2 u) k' = 0} :=
      fun h ↦ hk h.1
    rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]

/-- Type `0` → `1` offspring point process in Example 3.2 is `Measure.dirac 0`. -/
theorem ex32_offspringPointProcess_zero_one (u : List ℕ) (ω : TreeOmega 2 Ex32Node) :
    ex32Process.offspringPointProcess u 0 1 ω = Measure.dirac (0 : ℝ) := by
  rw [ex32Process_eq, MultitypeBranchingProcess.offspringPointProcess_def]
  let T := treeBranchingProcess ex32Delay ex32Type ex32Delay_mono ex32Delay_meas ex32Type_meas
  ext s hs
  rw [Measure.sum_apply _ hs, tsum_eq_single 0]
  · have hmem : 0 ∈ {k' : ℕ | T.birthDelay u 0 k' ω < ⊤ ∧ T.childType u 0 k' ω = (1 : Fin 2)} := by
      simp [T, treeBranchingProcess_birthDelay, treeBranchingProcess_childType, ex32Delay, ex32Type]
    rw [Set.indicator_of_mem hmem, treeBranchingProcess_birthDelay]
    simp [ex32Delay]
  · intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨k', rfl⟩
    have hnot : k' + 1 ∉
        {k'' : ℕ | T.birthDelay u 0 k'' ω < ⊤ ∧ T.childType u 0 k'' ω = (1 : Fin 2)} := by
      simp [T, treeBranchingProcess_childType, ex32Type]
    rw [Set.indicator_of_notMem hnot]
    rfl

/-- Type `1` → `0` offspring point process in Example 3.2 is identically `0`. -/
theorem ex32_offspringPointProcess_one_zero (u : List ℕ) (ω : TreeOmega 2 Ex32Node) :
    ex32Process.offspringPointProcess u 1 0 ω = 0 := by
  rw [ex32Process_eq, MultitypeBranchingProcess.offspringPointProcess_def]
  let T := treeBranchingProcess ex32Delay ex32Type ex32Delay_mono ex32Delay_meas ex32Type_meas
  ext s hs
  rw [Measure.sum_apply _ hs, FunLike.coe_zero, Pi.zero_apply]
  have hfn0 : (fun k : ℕ ↦
      ({k' : ℕ | T.birthDelay u 1 k' ω < ⊤ ∧ T.childType u 1 k' ω = (0 : Fin 2)}.indicator
        (fun k' ↦ Measure.dirac (T.birthDelay u 1 k' ω).toReal) k) s) =
      fun _ ↦ (0 : ℝ≥0∞) := funext fun k ↦ by
    have hnot : k ∉ {k' : ℕ | T.birthDelay u 1 k' ω < ⊤ ∧ T.childType u 1 k' ω = (0 : Fin 2)} := by
      simp [T, treeBranchingProcess_childType, ex32Type]
    rw [Set.indicator_of_notMem hnot]
    rfl
  rw [hfn0, tsum_zero]

/-- Type `1` → `1` offspring point process in Example 3.2 equals `pppCountMeasure (ω.2 u).2`. -/
theorem ex32_offspringPointProcess_one_one (u : List ℕ) (ω : TreeOmega 2 Ex32Node) :
    ex32Process.offspringPointProcess u 1 1 ω = pppCountMeasure (ω.2 u).2 := by
  rw [ex32Process_eq, MultitypeBranchingProcess.offspringPointProcess_def]
  have hblocks : (Measure.sum fun k : ℕ ↦
      {k' : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksOne (ω.2 u) k' < ⊤ ∧
        blockConcatType (0 : Fin 2) ex32BlocksOne (ω.2 u) k' = (1 : Fin 2)}.indicator
        (fun k' ↦ Measure.dirac (blockConcatDelay (0 : Fin 2) ex32BlocksOne (ω.2 u) k').toReal)
        k) = pppCountMeasure (ω.2 u).2 := by
    have h1 := offspringPointProcess_blockConcat_eq (0 : Fin 2) ex32BlocksOne
      (fun x n p hp ↦ (Nat.cast_nonneg n).trans (ex32BlocksOne_bound x n p hp).1) (ω.2 u) 1
    rw [h1, pppCountMeasure_def]
    congr 1
    ext n
    have hperm := list_sum_map_measure_of_perm
      (perm_sortBlocksByFst ((pppBlockList n ((ω.2 u).2 n)).map fun s ↦ (s, (1 : Fin 2))))
      (fun p : ℝ × Fin 2 ↦ if p.2 = (1 : Fin 2) then Measure.dirac p.1 else 0)
    dsimp [ex32BlocksOne]
    rw [hperm, List.map_map]
    simp only [Function.comp_def, ↓reduceIte, ← pppBlockMeasure_eq_list_sum]
  rw [← hblocks]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  let T := treeBranchingProcess ex32Delay ex32Type ex32Delay_mono ex32Delay_meas ex32Type_meas
  refine tsum_congr fun k ↦ ?_
  have hbd : T.birthDelay u 1 k ω = blockConcatDelay (0 : Fin 2) ex32BlocksOne (ω.2 u) k := by
    rw [treeBranchingProcess_birthDelay]; rfl
  have hct : T.childType u 1 k ω = (1 : Fin 2) := by
    rw [treeBranchingProcess_childType]; rfl
  by_cases hk : blockConcatDelay (0 : Fin 2) ex32BlocksOne (ω.2 u) k < ⊤
  · have hmem1 : k ∈ {k' : ℕ | T.birthDelay u 1 k' ω < ⊤ ∧ T.childType u 1 k' ω = 1} :=
      ⟨hbd ▸ hk, hct⟩
    have hmem2 : k ∈ {k' : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksOne (ω.2 u) k' < ⊤ ∧
        blockConcatType (0 : Fin 2) ex32BlocksOne (ω.2 u) k' = 1} :=
      ⟨hk, ex32BlocksOne_type_all (ω.2 u) k hk⟩
    rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, hbd]
  · have hnot1 : k ∉ {k' : ℕ | T.birthDelay u 1 k' ω < ⊤ ∧ T.childType u 1 k' ω = 1} :=
      fun h ↦ hk (hbd ▸ h.1)
    have hnot2 : k ∉ {k' : ℕ | blockConcatDelay (0 : Fin 2) ex32BlocksOne (ω.2 u) k' < ⊤ ∧
        blockConcatType (0 : Fin 2) ex32BlocksOne (ω.2 u) k' = 1} :=
      fun h ↦ hk h.1
    rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]

/-- The first coordinate point process `pppCountMeasure (ω.2 u).1` at node `u` is a rate-`r`
Poisson random measure on `[0, ∞)` under `ex32Measure r μ_anc`. -/
theorem isPoissonRandomMeasure_fst_ex32 (r : ℝ≥0) (μ_anc : Measure (Fin 2))
    [IsProbabilityMeasure μ_anc] (u : List ℕ) :
    TauCeti.Probability.IsPoissonRandomMeasure (ex32Measure r μ_anc)
      (fun ω : TreeOmega 2 Ex32Node ↦ pppCountMeasure (ω.2 u).1)
      ((r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ))) := by
  let g : TreeOmega 2 Ex32Node → (ℕ → BlockSample) := fun ω ↦ (ω.2 u).1
  have hg_meas : Measurable g :=
    measurable_fst.comp ((measurable_pi_apply u).comp measurable_snd)
  have hmeas_N : Measurable (pppCountMeasure ∘ g) := measurable_pppCountMeasure.comp hg_meas
  have hmap : (ex32Measure r μ_anc).map g = pppMeasure r := by
    change (ex32Measure r μ_anc).map (Prod.fst ∘ fun ω : TreeOmega 2 Ex32Node ↦ ω.2 u) = _
    rw [← Measure.map_map measurable_fst ((measurable_pi_apply u).comp measurable_snd),
      ex32Measure_eq, map_eval_treeMeasure μ_anc (ex32NodeLaw r) u, ex32NodeLaw,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hid : IdentDistrib pppCountMeasure (pppCountMeasure ∘ g)
      (pppMeasure r) (ex32Measure r μ_anc) := by
    refine ⟨measurable_pppCountMeasure.aemeasurable, hmeas_N.aemeasurable, ?_⟩
    rw [← Measure.map_map measurable_pppCountMeasure hg_meas, hmap]
  exact (isPoissonRandomMeasure_pppCountMeasure r).of_identDistrib hmeas_N hid

/-- The second coordinate point process `pppCountMeasure (ω.2 u).2` at node `u` is a rate-`r`
Poisson random measure on `[0, ∞)` under `ex32Measure r μ_anc`. -/
theorem isPoissonRandomMeasure_snd_ex32 (r : ℝ≥0) (μ_anc : Measure (Fin 2))
    [IsProbabilityMeasure μ_anc] (u : List ℕ) :
    TauCeti.Probability.IsPoissonRandomMeasure (ex32Measure r μ_anc)
      (fun ω : TreeOmega 2 Ex32Node ↦ pppCountMeasure (ω.2 u).2)
      ((r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ))) := by
  let g : TreeOmega 2 Ex32Node → (ℕ → BlockSample) := fun ω ↦ (ω.2 u).2
  have hg_meas : Measurable g :=
    measurable_snd.comp ((measurable_pi_apply u).comp measurable_snd)
  have hmeas_N : Measurable (pppCountMeasure ∘ g) := measurable_pppCountMeasure.comp hg_meas
  have hmap : (ex32Measure r μ_anc).map g = pppMeasure r := by
    change (ex32Measure r μ_anc).map (Prod.snd ∘ fun ω : TreeOmega 2 Ex32Node ↦ ω.2 u) = _
    rw [← Measure.map_map measurable_snd ((measurable_pi_apply u).comp measurable_snd),
      ex32Measure_eq, map_eval_treeMeasure μ_anc (ex32NodeLaw r) u, ex32NodeLaw,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hid : IdentDistrib pppCountMeasure (pppCountMeasure ∘ g)
      (pppMeasure r) (ex32Measure r μ_anc) := by
    refine ⟨measurable_pppCountMeasure.aemeasurable, hmeas_N.aemeasurable, ?_⟩
    rw [← Measure.map_map measurable_pppCountMeasure hg_meas, hmap]
  exact (isPoissonRandomMeasure_pppCountMeasure r).of_identDistrib hmeas_N hid

/-- Intensity measures $\mu^{i, j} = \mathbf{E}[\xi^{i, j}]$ of Example 3.2. -/
theorem intensityMeasure_ex32 (r : ℝ≥0) (μ_anc : Measure (Fin 2))
    [IsProbabilityMeasure μ_anc] (i j : Fin 2) :
    ex32Process.intensityMeasure (ex32Measure r μ_anc) i j =
      if i = 0 then
        if j = 0 then (r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ)) else Measure.dirac (0 : ℝ)
      else
        if j = 0 then 0 else (r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ)) := by
  ext s hs
  rw [ex32Process.intensityMeasure_apply (ex32Measure r μ_anc) i j hs]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp_rw [ex32_offspringPointProcess_zero_zero]
      exact lintegral_pppCountMeasure_eq (isPoissonRandomMeasure_fst_ex32 r μ_anc []) hs
    · simp_rw [ex32_offspringPointProcess_zero_one]
      simp [lintegral_const, measure_univ]
  · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp_rw [ex32_offspringPointProcess_one_zero]
      simp
    · simp_rw [ex32_offspringPointProcess_one_one]
      exact lintegral_pppCountMeasure_eq (isPoissonRandomMeasure_snd_ex32 r μ_anc []) hs

/-- Laplace domain of Example 3.2 for `0 < r`: $\mathcal{D}(\mathcal{L}\boldsymbol{\mu}) =
\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem laplaceDomain_ex32 {r : ℝ≥0} (hr : 0 < r) (μ_anc : Measure (Fin 2))
    [IsProbabilityMeasure μ_anc] :
    ex32Process.laplaceDomain (ex32Measure r μ_anc) = {z : ℂ | 0 < z.re} := by
  ext z
  simp only [ex32Process.mem_laplaceDomain_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h00 := h 0 0
    rw [ex32Process.laplaceIntensityENNReal_def, intensityMeasure_ex32] at h00
    simp only [↓reduceIte, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      Measure.restrict_restrict measurableSet_Ici, Set.inter_self] at h00
    by_contra hle
    have hlt := lintegral_exp_neg_mul_Ici_eq_top (not_lt.mp hle)
    rw [hlt, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hr.ne')] at h00
    exact lt_irrefl ⊤ h00
  · intro hz i j
    rw [ex32Process.laplaceIntensityENNReal_def, intensityMeasure_ex32]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [↓reduceIte, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
          Measure.restrict_restrict measurableSet_Ici, Set.inter_self]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top
          (by simpa using lintegral_pow_mul_exp_lt_top 0 hz)
      · have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
        simp only [one_ne_zero, ↓reduceIte, setLIntegral_dirac, h0, mul_zero,
          Real.exp_zero, ENNReal.ofReal_one]
        exact ENNReal.one_lt_top
    · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simp
      · simp only [one_ne_zero, ↓reduceIte, Measure.restrict_smul, lintegral_smul_measure,
          smul_eq_mul, Measure.restrict_restrict measurableSet_Ici, Set.inter_self]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top
          (by simpa using lintegral_pow_mul_exp_lt_top 0 hz)

/-- Explicit Laplace transform matrix $\mathcal{L}\boldsymbol{\mu}(z) = \begin{pmatrix} r/z & 1 \\
0 & r/z \end{pmatrix}$ for $\mathrm{Re}(z) > 0$. -/
theorem laplaceMatrix_ex32 {r : ℝ≥0} (μ_anc : Measure (Fin 2)) [IsProbabilityMeasure μ_anc]
    {z : ℂ} (hz : 0 < z.re) :
    ex32Process.laplaceMatrix (ex32Measure r μ_anc) z =
      Matrix.of ![![(r : ℂ) / z, 1], ![0, (r : ℂ) / z]] := by
  ext i j
  rw [ex32Process.laplaceMatrix_apply, intensityMeasure_ex32]
  have hint := integral_cexp_neg_mul_Ici hz
  have hr_coe : (((r : ℝ≥0∞).toReal : ℝ) : ℂ) = (r : ℂ) := by simp
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero]
      rw [Measure.restrict_smul, integral_smul_measure, Complex.real_smul, hr_coe,
        Measure.restrict_restrict measurableSet_Ici, Set.inter_self]
      change (r : ℂ) * ∫ x in Set.Ici (0 : ℝ), Complex.exp (-z * (x : ℂ)) ∂volume = (r : ℂ) / z
      rw [hint, mul_one_div]
    · simp only [one_ne_zero, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [setIntegral_dirac (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) 0 (Set.Ici (0 : ℝ))]
      simp
  · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp
    · simp only [one_ne_zero, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [Measure.restrict_smul, integral_smul_measure, Complex.real_smul, hr_coe,
        Measure.restrict_restrict measurableSet_Ici, Set.inter_self]
      change (r : ℂ) * ∫ x in Set.Ici (0 : ℝ), Complex.exp (-z * (x : ℂ)) ∂volume = (r : ℂ) / z
      rw [hint, mul_one_div]

/-! ### 3. Standing Assumptions (A1)–(A3), Double Pole Matrices, and Coming-Generation Formula -/

/-- **Example 3.2 (`arXiv:2507.21887v1`, lines 882–941)**:
for any $\alpha > 0$ and ancestor distribution `μ_anc`, `ex32Process` satisfies **(A1)**, **(A2)**
with Malthusian parameter $\alpha$, has double pole order $\mathtt{k}_\alpha = 2$, has exact pole
matrices $A_{\alpha, 1} = \begin{pmatrix} \alpha & 2\alpha \\ 0 & \alpha \end{pmatrix}$ and
$A_{\alpha, 2} = \begin{pmatrix} 0 & \alpha^2 \\ 0 & 0 \end{pmatrix}$, satisfies **(A3)** for
every $1 < q \le 2$, admits $L^q$-convergence of $(W_t(\alpha))_{t \ge 0}$, and satisfies the
explicit coming-generation formula (`arxiv.tex`, lines 931–935) together with the proportionality
between its nonzero rows (`arxiv.tex`, lines 937–941). -/
theorem example_3_2_analysis {α : ℝ} (hα : 0 < α) (μ_anc : Measure (Fin 2))
    [IsProbabilityMeasure μ_anc] :
    let r : ℝ≥0 := ⟨α, hα.le⟩
    let B := ex32Process
    let P := ex32Measure r μ_anc
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(α : ℂ), 2 * (α : ℂ)], ![0, (α : ℂ)]]
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, (α : ℂ) ^ 2], ![0, 0]]
    let k := resolventPoleOrder (B.laplaceMatrix P) (α : ℂ)
    let A := resolventPoleMatrices (B.laplaceMatrix P) (α : ℂ)
    B.IsIIDBranchingLaw P ∧
      B.HasSubcriticalInstantOffspring P ∧
      B.IsMalthusianParameter P α ∧
      (α : ℂ) ∈ interior (B.laplaceDomain P) ∧
      (1 - B.laplaceMatrix P (α : ℂ)).det = 0 ∧
      k = 2 ∧
      (∀ hk : 0 < k, A ⟨0, hk⟩ = A₁) ∧
      (∀ hk : 1 < k, A ⟨1, hk⟩ = A₂) ∧
      (∀ q : ℝ, 1 < q → q ≤ 2 → B.HasFiniteLqOffspringMoment P k q α) ∧
      (∀ q : ℝ, 1 < q → q ≤ 2 →
        ∃ W_inf : TreeOmega 2 Ex32Node → Matrix (Fin k) (Fin 2) ℂ,
          MemLp W_inf (ENNReal.ofReal q) P ∧
          (∀ t : ℝ≥0,
            B.nermanMartingale (α : ℂ) A (t : ℝ) =ᵐ[P] P[W_inf | B.cmjFiltration t]) ∧
          (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ B.nermanMartingale (α : ℂ) A (n : ℝ) ω)
            atTop (𝓝 (W_inf ω))) ∧
          Tendsto (fun t : ℝ≥0 ↦
            ∫ ω, ‖B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω‖ ^ q ∂P) atTop (𝓝 0)) ∧
      (∀ t : ℝ≥0,
        B.nermanMartingale (α : ℂ) A (t : ℝ) =ᵐ[P] B.nermanComingSum (α : ℂ) A (t : ℝ)) ∧
      (∀ (hk0 : 0 < k) (hk1 : 1 < k) (ω : TreeOmega 2 Ex32Node) (w : List ℕ),
        let S : ℂ := ((B.birthTime w ω).toReal : ℂ)
        let E : ℂ := Complex.exp (-(α : ℂ) * S)
        let M : Matrix (Fin k) (Fin 2) ℂ :=
          kroneckerRow (expMatrix k (α : ℂ) (-(B.birthTime w ω).toReal)) (B.nodeType w ω) *
            stackPoleMatrices A
        M ⟨0, hk0⟩ 0 = (if B.nodeType w ω = 0 then E * (α : ℂ) else 0) ∧
        M ⟨0, hk0⟩ 1 =
          E * (if B.nodeType w ω = 0 then 2 * (α : ℂ) - (α : ℂ) ^ 2 * S else (α : ℂ)) ∧
        M ⟨1, hk1⟩ 0 = 0 ∧
        M ⟨1, hk1⟩ 1 = (if B.nodeType w ω = 0 then E * (α : ℂ) ^ 2 else 0)) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ (hk0 : 0 < k) (hk1 : 1 < k),
        B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ 0 =
          (∑' w : List ℕ,
            {ω' : TreeOmega 2 Ex32Node |
              w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0}.indicator
              (fun ω' ↦
                Complex.exp (-(α : ℂ) * ((B.birthTime w ω').toReal : ℂ)) * (α : ℂ)) ω) ∧
        B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ 1 =
          (∑' w : List ℕ,
            {ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'}.indicator
              (fun ω' ↦
                Complex.exp (-(α : ℂ) * ((B.birthTime w ω').toReal : ℂ)) *
                  (if B.nodeType w ω' = 0 then
                    2 * (α : ℂ) - (α : ℂ) ^ 2 * ((B.birthTime w ω').toReal : ℂ)
                  else (α : ℂ))) ω) ∧
        B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨1, hk1⟩ 0 = 0 ∧
        B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨1, hk1⟩ 1 =
          (α : ℂ) * B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ 0) := by
  let r : ℝ≥0 := ⟨α, hα.le⟩
  let B := ex32Process
  let P := ex32Measure r μ_anc
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(α : ℂ), 2 * (α : ℂ)], ![0, (α : ℂ)]]
  let A₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, (α : ℂ) ^ 2], ![0, 0]]
  have hr_pos : 0 < r := hα
  have hLaw : B.IsIIDBranchingLaw P := isIIDBranchingLaw_ex32 r μ_anc
  have hA1 : B.HasSubcriticalInstantOffspring P := by
    rw [B.hasSubcriticalInstantOffspring_def]
    have hzero : B.atomZeroMatrix P = Matrix.of ![![0, 1], ![0, 0]] := by
      ext i j
      rw [B.atomZeroMatrix_apply, intensityMeasure_ex32]
      fin_cases i <;> fin_cases j <;> simp
    rw [hzero, perronRoot_upperTriangular_two le_rfl zero_le_one le_rfl]
    norm_num
  have hL_real : ∀ θ : ℝ, 0 < θ →
      B.laplaceRealMatrix P θ = Matrix.of ![![α / θ, 1], ![0, α / θ]] := fun θ hθ ↦ by
    have hmem : (θ : ℂ) ∈ B.laplaceDomain P := by
      rw [laplaceDomain_ex32 hr_pos]; exact hθ
    have hmat_coe := B.laplaceMatrix_ofReal hmem
    have hmat := laplaceMatrix_ex32 (r := r) μ_anc (z := (θ : ℂ)) (by simpa using hθ)
    ext i j
    have hij : (B.laplaceRealMatrix P θ i j : ℂ) = B.laplaceMatrix P (θ : ℂ) i j := by
      rw [hmat_coe, Matrix.map_apply]
    rw [hmat] at hij
    have hr_real : ((r : ℂ)) = (α : ℂ) := rfl
    rw [hr_real] at hij
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] at hij ⊢ <;>
      exact Complex.ofReal_injective (by simpa using hij)
  have hperron : ∀ θ : ℝ, 0 < θ → (B.laplaceRealMatrix P θ).perronRoot = α / θ := fun θ hθ ↦ by
    rw [hL_real θ hθ,
      perronRoot_upperTriangular_two (by positivity) zero_le_one (by positivity)]
    exact max_self _
  have hA2 : B.IsMalthusianParameter P α := by
    rw [B.isMalthusianParameter_def]
    refine ⟨hα, ?_, ?_, fun θ hθ ↦ ?_⟩
    · rw [laplaceDomain_ex32 hr_pos]; exact hα
    · rw [hperron α hα, div_self hα.ne']
    · rw [hperron θ (hα.trans hθ)]
      exact (div_lt_one (hα.trans hθ)).mpr hθ
  have hdomα : (α : ℂ) ∈ interior (B.laplaceDomain P) := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    rw [laplaceDomain_ex32 hr_pos, hopen.interior_eq]
    simpa using hα
  have hα_c : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hdet0 : (1 - B.laplaceMatrix P (α : ℂ)).det = 0 := by
    rw [laplaceMatrix_ex32 μ_anc (by simpa using hα), upperTriTwo_det]
    have hr_c : (r : ℂ) = (α : ℂ) := rfl
    rw [hr_c, div_self hα_c, sub_self, mul_zero]
  have hdet_ne : ∀ᶠ z in 𝓝[≠] (α : ℂ), (1 - B.laplaceMatrix P z).det ≠ 0 :=
    B.eventually_det_one_sub_laplaceMatrix_ne_zero hA2 hdomα
  have hdom_ev : ∀ᶠ z : ℂ in 𝓝 (α : ℂ), 0 < z.re :=
    Complex.continuous_re.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa using hα))
  have hz0_ev : ∀ᶠ z : ℂ in 𝓝 (α : ℂ), z ≠ 0 :=
    continuousAt_id.eventually_ne hα_c
  have hinv_ev : ∀ᶠ z : ℂ in 𝓝[≠] (α : ℂ),
      (1 - B.laplaceMatrix P z)⁻¹ = Matrix.of
        ![![ (z - (α : ℂ)) ^ (-1 : ℤ) * z, (z - (α : ℂ)) ^ (-2 : ℤ) * (z ^ 2) ],
          ![ 0, (z - (α : ℂ)) ^ (-1 : ℤ) * z ]] := by
    filter_upwards [self_mem_nhdsWithin, hdom_ev.filter_mono nhdsWithin_le_nhds,
      hz0_ev.filter_mono nhdsWithin_le_nhds] with z hzne hre hzn0
    have hsub : z - (α : ℂ) ≠ 0 := sub_ne_zero.mpr hzne
    have hr_c : (r : ℂ) = (α : ℂ) := rfl
    have hu : (1 : ℂ) - (α : ℂ) / z ≠ 0 := by
      rw [one_sub_div hzn0]
      exact div_ne_zero hsub hzn0
    rw [laplaceMatrix_ex32 μ_anc hre, hr_c, upperTriTwo_inv hu hu]
    have hu1 : (1 : ℂ) - (α : ℂ) / z = (z - (α : ℂ)) / z := one_sub_div hzn0
    ext a b
    fin_cases a <;> fin_cases b <;> dsimp
    · rw [_root_.zpow_neg_one, hu1, inv_div, div_eq_inv_mul, mul_comm]
    · rw [hu1, show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast]
      field_simp [hzn0, hsub]
    · rw [_root_.zpow_neg_one, hu1, inv_div, div_eq_inv_mul, mul_comm]
  have hH_id2 : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2) (α : ℂ) := analyticAt_id.pow 2
  have hα2_ne : ((α : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hα_c
  have he00 : entryPoleOrder (B.laplaceMatrix P) (α : ℂ) 0 0 = 1 :=
    entryPoleOrder_eq_of_eventuallyEq one_pos analyticAt_id hα_c
      (hinv_ev.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have he01 : entryPoleOrder (B.laplaceMatrix P) (α : ℂ) 0 1 = 2 :=
    entryPoleOrder_eq_of_eventuallyEq two_pos hH_id2 hα2_ne
      (hinv_ev.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have he10 : entryPoleOrder (B.laplaceMatrix P) (α : ℂ) 1 0 = 0 :=
    entryPoleOrder_eq_zero_of_eventuallyEq (H := fun _ ↦ (0 : ℂ)) analyticAt_const
      (hinv_ev.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have he11 : entryPoleOrder (B.laplaceMatrix P) (α : ℂ) 1 1 = 1 :=
    entryPoleOrder_eq_of_eventuallyEq one_pos analyticAt_id hα_c
      (hinv_ev.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have hk2 : resolventPoleOrder (B.laplaceMatrix P) (α : ℂ) = 2 := by
    rw [resolventPoleOrder_def]
    apply le_antisymm
    · refine Finset.sup_le fun ⟨a, b⟩ _ ↦ ?_
      fin_cases a <;> fin_cases b <;> simp [he00, he01, he10, he11]
    · exact le_trans (le_of_eq he01.symm)
        (Finset.le_sup
          (f := fun ij : Fin 2 × Fin 2 ↦ entryPoleOrder (B.laplaceMatrix P) (α : ℂ) ij.1 ij.2)
          (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))))
  let k := resolventPoleOrder (B.laplaceMatrix P) (α : ℂ)
  let A := resolventPoleMatrices (B.laplaceMatrix P) (α : ℂ)
  have hreg_formula : ∀ (i j : Fin 2) (n : Fin k),
      let H : ℂ → ℂ := fun z ↦
        if i = 0 then (if j = 0 then (z - (α : ℂ)) * z else z ^ 2)
        else if j = 1 then (z - (α : ℂ)) * z else 0
      A n i j =
        ((k - 1 - (n : ℕ)).factorial : ℂ)⁻¹ * iteratedDeriv (k - 1 - (n : ℕ)) H (α : ℂ) := by
    intro i j n H
    have hH_an : AnalyticAt ℂ H (α : ℂ) := by
      fin_cases i <;> fin_cases j
      · exact (analyticAt_id.sub analyticAt_const).mul analyticAt_id
      · exact hH_id2
      · exact analyticAt_const
      · exact (analyticAt_id.sub analyticAt_const).mul analyticAt_id
    have hEq_ij : (fun z ↦ (z - (α : ℂ)) ^ k * (1 - B.laplaceMatrix P z)⁻¹ i j) =ᶠ[𝓝[≠] (α : ℂ)]
        H := by
      filter_upwards [self_mem_nhdsWithin, hinv_ev] with z hzne hz
      have hsub : z - (α : ℂ) ≠ 0 := sub_ne_zero.mpr hzne
      rw [show k = 2 from hk2, hz]
      fin_cases i <;> fin_cases j
      · dsimp [H]
        rw [_root_.zpow_neg_one]
        field_simp [hsub]
      · dsimp [H]
        rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast]
        field_simp [hsub]
      · simp [H]
      · dsimp [H]
        rw [_root_.zpow_neg_one]
        field_simp [hsub]
    exact resolventPoleMatrices_apply_eq_iteratedDeriv (B.analyticAt_laplaceMatrix hdomα)
      hdet0 hdet_ne hH_an hEq_ij n
  have hderiv_lin : deriv (fun z : ℂ ↦ (z - (α : ℂ)) * z) (α : ℂ) = (α : ℂ) := by
    have h1 : HasDerivAt (fun z : ℂ ↦ (z - (α : ℂ)) * z)
        (1 * (α : ℂ) + ((α : ℂ) - (α : ℂ)) * 1) (α : ℂ) :=
      ((hasDerivAt_id (α : ℂ)).sub_const (α : ℂ)).mul (hasDerivAt_id (α : ℂ))
    rw [h1.deriv]; simp
  have hderiv_sq : deriv (fun z : ℂ ↦ z ^ 2) (α : ℂ) = 2 * (α : ℂ) := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z ^ 2) ((2 : ℕ) * (α : ℂ) ^ 1) (α : ℂ) :=
      hasDerivAt_pow 2 (α : ℂ)
    rw [h1.deriv]; simp
  have hA1_eq : ∀ hk : 0 < k, A ⟨0, hk⟩ = A₁ := fun hk ↦ by
    ext i j
    rw [hreg_formula i j ⟨0, hk⟩]
    have h1 : k - 1 - 0 = 1 := by omega
    rw [h1, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    fin_cases i <;> fin_cases j
    · simp [A₁, hderiv_lin]
    · simp [A₁, hderiv_sq]
    · simp [A₁]
    · simp [A₁, hderiv_lin]
  have hA2_eq : ∀ hk : 1 < k, A ⟨1, hk⟩ = A₂ := fun hk ↦ by
    ext i j
    rw [hreg_formula i j ⟨1, hk⟩]
    have h0 : k - 1 - 1 = 0 := by omega
    rw [h0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    fin_cases i <;> fin_cases j <;> simp [A₂]
  have hA3 : ∀ q : ℝ, 1 < q → q ≤ 2 → B.HasFiniteLqOffspringMoment P k q α :=
    fun q hq₁ hq₂ ↦ by
      rw [B.hasFiniteLqOffspringMoment_def]
      refine ⟨hq₁, hq₂, fun i j ↦ ?_⟩
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · have hPRM : TauCeti.Probability.IsPoissonRandomMeasure P
              (fun ω ↦ B.offspringPointProcess [] 0 0 ω)
              ((r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ))) := by
            have hfn : (fun ω ↦ B.offspringPointProcess [] 0 0 ω) =
                fun ω ↦ pppCountMeasure (ω.2 []).1 :=
              funext (ex32_offspringPointProcess_zero_zero [])
            rw [hfn]
            exact isPoissonRandomMeasure_fst_ex32 r μ_anc []
          exact lintegral_offspringWeighted_rpow_lt_top_of_isPoisson B hPRM k hq₁ hq₂ hα
        · have hfn : (fun ω : TreeOmega 2 Ex32Node ↦
              (B.offspringWeightedENNReal k α [] 0 1 ω) ^ q) = fun _ ↦ (1 : ℝ≥0∞) :=
            funext fun ω ↦ by
              rw [B.offspringWeightedENNReal_def, ex32_offspringPointProcess_zero_one,
                setLIntegral_dirac]
              have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
              have hk2' : k - 1 = 1 := by dsimp [k]; rw [hk2]
              simp [h0, hk2']
          rw [hfn, lintegral_one, measure_univ]
          exact ENNReal.one_lt_top
      · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · have hfn0 : (fun ω : TreeOmega 2 Ex32Node ↦
              (B.offspringWeightedENNReal k α [] 1 0 ω) ^ q) = fun _ ↦ (0 : ℝ≥0∞) :=
            funext fun ω ↦ by
              rw [B.offspringWeightedENNReal_def, ex32_offspringPointProcess_one_zero,
                Measure.restrict_zero, lintegral_zero_measure,
                ENNReal.zero_rpow_of_pos (zero_lt_one.trans hq₁)]
          rw [hfn0, lintegral_zero]
          exact ENNReal.zero_lt_top
        · have hPRM : TauCeti.Probability.IsPoissonRandomMeasure P
              (fun ω ↦ B.offspringPointProcess [] 1 1 ω)
              ((r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ))) := by
            have hfn : (fun ω ↦ B.offspringPointProcess [] 1 1 ω) =
                fun ω ↦ pppCountMeasure (ω.2 []).2 :=
              funext (ex32_offspringPointProcess_one_one [])
            rw [hfn]
            exact isPoissonRandomMeasure_snd_ex32 r μ_anc []
          exact lintegral_offspringWeighted_rpow_lt_top_of_isPoisson B hPRM k hq₁ hq₂ hα
  have hconv : ∀ q : ℝ, 1 < q → q ≤ 2 →
      ∃ W_inf : TreeOmega 2 Ex32Node → Matrix (Fin k) (Fin 2) ℂ,
        MemLp W_inf (ENNReal.ofReal q) P ∧
        (∀ t : ℝ≥0, B.nermanMartingale (α : ℂ) A (t : ℝ) =ᵐ[P] P[W_inf | B.cmjFiltration t]) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ B.nermanMartingale (α : ℂ) A (n : ℝ) ω)
          atTop (𝓝 (W_inf ω))) ∧
        Tendsto (fun t : ℝ≥0 ↦
          ∫ ω, ‖B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω‖ ^ q ∂P) atTop (𝓝 0) :=
    fun q hq₁ hq₂ ↦ by
      have hθ : α / q < (α : ℂ).re := by
        simpa using (div_lt_self hα hq₁)
      obtain ⟨W_inf, hmem, _, hcl, has, _, hlq⟩ :=
        B.thm_martingale_convergence_Lq hLaw hA2 hdomα hdet0 (hA3 q hq₁ hq₂) hθ
      exact ⟨W_inf, hmem, hcl, has, hlq⟩
  have hcome : ∀ t : ℝ≥0, B.nermanMartingale (α : ℂ) A (t : ℝ) =ᵐ[P]
      B.nermanComingSum (α : ℂ) A (t : ℝ) :=
    fun t ↦ B.nermanMartingale_ae_eq_nermanComingSum hLaw hA2 hdomα A (t : ℝ)
  have hterm : ∀ (hk0 : 0 < k) (hk1 : 1 < k) (ω : TreeOmega 2 Ex32Node) (w : List ℕ),
      let S : ℂ := ((B.birthTime w ω).toReal : ℂ)
      let E : ℂ := Complex.exp (-(α : ℂ) * S)
      let M : Matrix (Fin k) (Fin 2) ℂ :=
        kroneckerRow (expMatrix k (α : ℂ) (-(B.birthTime w ω).toReal)) (B.nodeType w ω) *
          stackPoleMatrices A
      M ⟨0, hk0⟩ 0 = (if B.nodeType w ω = 0 then E * (α : ℂ) else 0) ∧
      M ⟨0, hk0⟩ 1 =
        E * (if B.nodeType w ω = 0 then 2 * (α : ℂ) - (α : ℂ) ^ 2 * S else (α : ℂ)) ∧
      M ⟨1, hk1⟩ 0 = 0 ∧
      M ⟨1, hk1⟩ 1 = (if B.nodeType w ω = 0 then E * (α : ℂ) ^ 2 else 0) := by
    intro hk0 hk1 ω w S E M
    have huniv : (Finset.univ : Finset (Fin k)) = {⟨0, hk0⟩, ⟨1, hk1⟩} := by
      ext m
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (show (m : ℕ) = 0 ∨ (m : ℕ) = 1 by have := m.2; omega) with hm | hm
      · exact Or.inl (Fin.ext hm)
      · exact Or.inr (Fin.ext hm)
    have h01_ne : (⟨0, hk0⟩ : Fin k) ≠ ⟨1, hk1⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    have hE00 : expMatrix k (α : ℂ) (-(B.birthTime w ω).toReal) ⟨0, hk0⟩ ⟨0, hk0⟩ = E := by
      rw [expMatrix_apply_of_le _ _ le_rfl]
      simp [E, S]
    have hE01 :
        expMatrix k (α : ℂ) (-(B.birthTime w ω).toReal) ⟨0, hk0⟩ ⟨1, hk1⟩ = -S * E := by
      rw [expMatrix_apply_of_le _ _ (by simp)]
      simp only [Nat.sub_zero, pow_one, Nat.factorial_one, Nat.cast_one, div_one, E, S]
      rw [Complex.ofReal_neg]
      ring
    have hE10 : expMatrix k (α : ℂ) (-(B.birthTime w ω).toReal) ⟨1, hk1⟩ ⟨0, hk0⟩ = 0 :=
      expMatrix_apply_of_gt _ _ (by simp)
    have hE11 : expMatrix k (α : ℂ) (-(B.birthTime w ω).toReal) ⟨1, hk1⟩ ⟨1, hk1⟩ = E := by
      rw [expMatrix_apply_of_le _ _ le_rfl]
      simp [E, S]
    have hM_apply (r₀ : Fin k) (j : Fin 2) : M r₀ j =
        expMatrix k (α : ℂ) (-(B.birthTime w ω).toReal) r₀ ⟨0, hk0⟩ *
            A ⟨0, hk0⟩ (B.nodeType w ω) j +
          expMatrix k (α : ℂ) (-(B.birthTime w ω).toReal) r₀ ⟨1, hk1⟩ *
            A ⟨1, hk1⟩ (B.nodeType w ω) j := by
      dsimp [M]
      rw [kroneckerRow_mul_apply, huniv, Finset.sum_pair h01_ne, stackPoleMatrices_apply,
        stackPoleMatrices_apply]
      rfl
    have hτ01 : B.nodeType w ω = 0 ∨ B.nodeType w ω = 1 := by
      generalize B.nodeType w ω = τ
      fin_cases τ <;> simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hM_apply ⟨0, hk0⟩ 0, hE00, hE01, hA1_eq hk0, hA2_eq hk1]
      rcases hτ01 with hτ | hτ <;> simp [A₁, A₂, hτ]
    · rw [hM_apply ⟨0, hk0⟩ 1, hE00, hE01, hA1_eq hk0, hA2_eq hk1]
      rcases hτ01 with hτ | hτ
      · simp only [hτ, ↓reduceIte, A₁, A₂, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      · simp [A₁, A₂, hτ]
    · rw [hM_apply ⟨1, hk1⟩ 0, hE10, hE11, hA2_eq hk1]
      rcases hτ01 with hτ | hτ <;> simp [A₂, hτ]
    · rw [hM_apply ⟨1, hk1⟩ 1, hE10, hE11, hA2_eq hk1]
      rcases hτ01 with hτ | hτ <;> simp [A₂, hτ]
  have hsum_come : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ (hk0 : 0 < k) (hk1 : 1 < k),
      B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ 0 =
        (∑' w : List ℕ,
          {ω' : TreeOmega 2 Ex32Node |
            w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0}.indicator
            (fun ω' ↦
              Complex.exp (-(α : ℂ) * ((B.birthTime w ω').toReal : ℂ)) * (α : ℂ)) ω) ∧
      B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ 1 =
        (∑' w : List ℕ,
          {ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'}.indicator
            (fun ω' ↦
              Complex.exp (-(α : ℂ) * ((B.birthTime w ω').toReal : ℂ)) *
                (if B.nodeType w ω' = 0 then
                  2 * (α : ℂ) - (α : ℂ) ^ 2 * ((B.birthTime w ω').toReal : ℂ)
                else (α : ℂ))) ω) ∧
      B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨1, hk1⟩ 0 = 0 ∧
      B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨1, hk1⟩ 1 =
        (α : ℂ) * B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ 0 := by
    intro t
    filter_upwards [hcome t, B.ae_lintegral_offspringPointProcess_lt_top hLaw k hdomα,
      B.ae_finite_birthTime_le hLaw hA2 (t : ℝ)] with ω hW_eq hlint hfin
    intro hk0 hk1
    have hs := B.hasSum_nermanComingSum_of_finite (α : ℂ) A (t : ℝ) t.coe_nonneg ω hlint hfin
    have hcoord (r₀ : Fin k) (j : Fin 2) :
        B.nermanMartingale (α : ℂ) A (t : ℝ) ω r₀ j = ∑' w : List ℕ,
          ({ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'}.indicator
            (fun ω' ↦ kroneckerRow (expMatrix k (α : ℂ) (-(B.birthTime w ω').toReal))
              (B.nodeType w ω') * stackPoleMatrices A) ω) r₀ j := by
      let φ : Matrix (Fin k) (Fin 2) ℂ →+ ℂ := ⟨⟨fun M ↦ M r₀ j, rfl⟩, fun _ _ ↦ rfl⟩
      have hc := hs.map φ
        (Continuous.matrix_elem (continuous_id : Continuous (fun M : Matrix (Fin k) (Fin 2) ℂ ↦ M))
          r₀ j)
      change φ (B.nermanMartingale (α : ℂ) A (t : ℝ) ω) = _
      rw [hW_eq, ← hc.tsum_eq]
      exact tsum_congr fun _ ↦ rfl
    have h00 : B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ 0 = ∑' w : List ℕ,
        {ω' : TreeOmega 2 Ex32Node |
          w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0}.indicator
          (fun ω' ↦
            Complex.exp (-(α : ℂ) * ((B.birthTime w ω').toReal : ℂ)) * (α : ℂ)) ω := by
      rw [hcoord ⟨0, hk0⟩ 0]
      refine tsum_congr fun w ↦ ?_
      have ht := (hterm hk0 hk1 ω w).1
      by_cases hc : w ∈ B.comingGeneration (t : ℝ) ω
      · have hmem : ω ∈ {ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'} := hc
        rw [Set.indicator_of_mem hmem, ht]
        by_cases hτ : B.nodeType w ω = 0
        · have hmem' : ω ∈ {ω' : TreeOmega 2 Ex32Node |
              w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0} := ⟨hc, hτ⟩
          rw [Set.indicator_of_mem hmem']
          simp only [hτ, ↓reduceIte]
        · have hnot' : ω ∉ {ω' : TreeOmega 2 Ex32Node |
              w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0} := fun h ↦ hτ h.2
          rw [Set.indicator_of_notMem hnot']
          simp only [hτ, ↓reduceIte]
      · have hnot : ω ∉ {ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'} := hc
        have hnot' : ω ∉ {ω' : TreeOmega 2 Ex32Node |
            w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0} := fun h ↦ hc h.1
        rw [Set.indicator_of_notMem hnot, Matrix.zero_apply, Set.indicator_of_notMem hnot']
    have h01 : B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ 1 = ∑' w : List ℕ,
        {ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'}.indicator
          (fun ω' ↦
            Complex.exp (-(α : ℂ) * ((B.birthTime w ω').toReal : ℂ)) *
              (if B.nodeType w ω' = 0 then
                2 * (α : ℂ) - (α : ℂ) ^ 2 * ((B.birthTime w ω').toReal : ℂ)
              else (α : ℂ))) ω := by
      rw [hcoord ⟨0, hk0⟩ 1]
      refine tsum_congr fun w ↦ ?_
      have ht := (hterm hk0 hk1 ω w).2.1
      by_cases hc : w ∈ B.comingGeneration (t : ℝ) ω
      · have hmem : ω ∈ {ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'} := hc
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, ht]
      · have hnot : ω ∉ {ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'} := hc
        rw [Set.indicator_of_notMem hnot, Matrix.zero_apply, Set.indicator_of_notMem hnot]
    have h10 : B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨1, hk1⟩ 0 = 0 := by
      rw [hcoord ⟨1, hk1⟩ 0]
      have hfn0 : (fun w : List ℕ ↦
          ({ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'}.indicator
            (fun ω' ↦ kroneckerRow (expMatrix k (α : ℂ) (-(B.birthTime w ω').toReal))
              (B.nodeType w ω') * stackPoleMatrices A) ω) ⟨1, hk1⟩ 0) = fun _ ↦ 0 :=
        funext fun w ↦ by
          by_cases hc : w ∈ B.comingGeneration (t : ℝ) ω
          · have hmem : ω ∈ {ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'} := hc
            rw [Set.indicator_of_mem hmem, (hterm hk0 hk1 ω w).2.2.1]
          · have hnot : ω ∉ {ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'} := hc
            rw [Set.indicator_of_notMem hnot, Matrix.zero_apply]
      rw [hfn0, tsum_zero]
    have h11 : B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨1, hk1⟩ 1 =
        (α : ℂ) * B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ 0 := by
      rw [hcoord ⟨1, hk1⟩ 1, h00, ← tsum_mul_left]
      refine tsum_congr fun w ↦ ?_
      have ht := (hterm hk0 hk1 ω w).2.2.2
      by_cases hc : w ∈ B.comingGeneration (t : ℝ) ω
      · have hmem : ω ∈ {ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'} := hc
        rw [Set.indicator_of_mem hmem, ht]
        by_cases hτ : B.nodeType w ω = 0
        · have hmem' : ω ∈ {ω' : TreeOmega 2 Ex32Node |
              w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0} := ⟨hc, hτ⟩
          rw [Set.indicator_of_mem hmem']
          simp only [hτ, ↓reduceIte]
          ring
        · have hnot' : ω ∉ {ω' : TreeOmega 2 Ex32Node |
              w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0} := fun h ↦ hτ h.2
          rw [Set.indicator_of_notMem hnot']
          simp only [hτ, ↓reduceIte, mul_zero]
      · have hnot : ω ∉ {ω' : TreeOmega 2 Ex32Node | w ∈ B.comingGeneration (t : ℝ) ω'} := hc
        have hnot' : ω ∉ {ω' : TreeOmega 2 Ex32Node |
            w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0} := fun h ↦ hc h.1
        rw [Set.indicator_of_notMem hnot, Matrix.zero_apply, Set.indicator_of_notMem hnot',
          mul_zero]
    exact ⟨h00, h01, h10, h11⟩
  exact ⟨hLaw, hA1, hA2, hdomα, hdet0, hk2, hA1_eq, hA2_eq, hA3, hconv, hcome, hterm, hsum_come⟩

end Papers.arxiv_2507_21887
