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

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2507_21887.ExamplesMatrix
public import Papers.arxiv_2507_21887.TreeRealization

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Example 3.1: Reducible Two-Type Process with Extinction from Type 2

This module formalizes Example 3.1 of Kolesko, Meiners, and Tomic (`arXiv:2507.21887v1`, Section 3,
lines 828–879) on canonical `Mathlib` / `TauCeti` / `PaperLib` carriers:

- Two types (`0` = paper type $1$, `1` = paper type $2$): type `0` produces type-`0` and type-`1`
  offspring according to independent rate-$1$ homogeneous Poisson point processes on $[0, \infty)$;
  type `1` produces no type-`0` offspring and produces one type-`1` child at an $\mathrm{Exp}(1)$
  delay $\zeta$ with probability $1/2$ (`Bernoulli(1/2)`), or no children with probability $1/2$.
- Intensity matrix Laplace transform:
  $\mathcal{L}\boldsymbol{\mu}(z) = \begin{pmatrix} 1/z & 1/z \\ 0 & 1/(2(1+z)) \end{pmatrix}$
  on $\mathcal{D}(\mathcal{L}\boldsymbol{\mu}) = \{\mathrm{Re}(z) > 0\}$.
- Standing Assumptions **(A1)**, **(A2)** ($\alpha = 1$), simple pole order $\mathtt{k}_1 = 1$,
  $(z - 1)(\mathbf{I}_2 - \mathcal{L}\boldsymbol{\mu}(z))^{-1} \to
  \begin{pmatrix} 1 & 4/3 \\ 0 & 0 \end{pmatrix}$ as $z \to 1$, Assumption **(A3)** for every
  $1 < q \le 2$, $L^q$-convergence of $(W_t(1))_{t \ge 0}$, explicit coming-generation
  representation, and eventual extinction + vanishing martingale $W_t(1) = 0$ under $\mathbf{P}^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Generic Complex Exponential and Poisson Intensity Integrals -/

private lemma measurable_append_getD {Ω₀ α : Type*} [MeasurableSpace Ω₀] [MeasurableSpace α]
    (d : α) (L₁ L₂ : Ω₀ → List α)
    (hlen₁ : Measurable fun ω₀ ↦ (L₁ ω₀).length)
    (hget₁ : ∀ k, Measurable fun ω₀ ↦ (L₁ ω₀).getD k d)
    (hget₂ : ∀ k, Measurable fun ω₀ ↦ (L₂ ω₀).getD k d) (k : ℕ) :
    Measurable fun ω₀ ↦ (L₁ ω₀ ++ L₂ ω₀).getD k d := by
  let foldTail : ℕ → Ω₀ → α :=
    Nat.rec (fun _ ↦ d) fun m acc ω₀ ↦
      if (L₁ ω₀).length = m then (L₂ ω₀).getD (k - m) d else acc ω₀
  have hfold_meas : ∀ M : ℕ, Measurable (foldTail M) := by
    intro M
    induction M with
    | zero => exact measurable_const
    | succ M ih =>
      refine Measurable.ite ?_ (hget₂ _) ih
      exact hlen₁ (measurableSet_singleton M)
  have hfold_eq : ∀ M : ℕ, ∀ ω₀ : Ω₀, (L₁ ω₀).length < M →
      foldTail M ω₀ = (L₂ ω₀).getD (k - (L₁ ω₀).length) d := by
    intro M
    induction M with
    | zero => intro ω₀ h; exact absurd h (Nat.not_lt_zero _)
    | succ M ih =>
      intro ω₀ hlt
      dsimp only [foldTail]
      by_cases heq : (L₁ ω₀).length = M
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        exact ih ω₀ (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) heq)
  have hfn : (fun ω₀ ↦ (L₁ ω₀ ++ L₂ ω₀).getD k d) =
      fun ω₀ ↦ if k < (L₁ ω₀).length then (L₁ ω₀).getD k d else foldTail (k + 1) ω₀ := by
    funext ω₀
    by_cases hk : k < (L₁ ω₀).length
    · simp only [hk, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hk]
    · simp only [hk, ↓reduceIte]
      have hle : (L₁ ω₀).length ≤ k := not_lt.mp hk
      rw [hfold_eq (k + 1) ω₀ (Nat.lt_succ_of_le hle),
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hle]
  rw [hfn]
  exact Measurable.ite (measurableSet_lt measurable_const hlen₁) (hget₁ k) (hfold_meas (k + 1))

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
      have hlen : k < ((List.range b.1).map fun m ↦ ((n : ℝ) + blockClip (b.2 m), a)).length := by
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

/-! ### 2. Realization of Example 3.1 on `TreeOmega 2 Ex31Node` -/

/-- Sample space for a single node's reproduction data in Example 3.1: two independent rate-$1$
homogeneous Poisson block sequences $(\xi^{1, 1}, \xi^{1, 2})$, a fair coin $B \in \{\mathrm{false},
\mathrm{true}\}$, and a unit-exponential delay $\zeta \sim \mathrm{Exp}(1)$. -/
abbrev Ex31Node : Type :=
  (ℕ → BlockSample) × (ℕ → BlockSample) × Bool × ℝ

/-- Fair Bernoulli($1/2$) law on `Bool` for type-`1` reproduction in Example 3.1. -/
def ex31BernoulliLaw : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

instance isProbabilityMeasure_ex31BernoulliLaw : IsProbabilityMeasure ex31BernoulliLaw := by
  refine ⟨?_⟩
  rw [ex31BernoulliLaw, bernoulliMeasure_apply _ MeasurableSet.univ]
  simp

/-- Unit exponential law $\mathrm{Exp}(1)$ on `ℝ` for type-`1` offspring delay $\zeta$. -/
def ex31ExpLaw : Measure ℝ :=
  ProbabilityTheory.expMeasure 1

instance isProbabilityMeasure_ex31ExpLaw : IsProbabilityMeasure ex31ExpLaw := by
  rw [ex31ExpLaw]
  exact ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos

/-- Single-node product probability measure $\mathbf{P}_0 = \mathrm{PPP}(1) \otimes
\mathrm{PPP}(1) \otimes \mathrm{Bernoulli}(1/2) \otimes \mathrm{Exp}(1)$ for Example 3.1. -/
def ex31NodeLaw : Measure Ex31Node :=
  (pppMeasure 1).prod ((pppMeasure 1).prod (ex31BernoulliLaw.prod ex31ExpLaw))

instance isProbabilityMeasure_ex31NodeLaw : IsProbabilityMeasure ex31NodeLaw := by
  dsimp [ex31NodeLaw]
  infer_instance

private def ex31Blocks (x : Ex31Node) (n : ℕ) : List (ℝ × Fin 2) :=
  sortBlocksByFst
    (((pppBlockList n (x.1 n)).map fun s ↦ (s, (0 : Fin 2))) ++
      ((pppBlockList n (x.2.1 n)).map fun s ↦ (s, (1 : Fin 2))))

private lemma ex31Blocks_sort (x : Ex31Node) (n : ℕ) :
    (ex31Blocks x n).Pairwise (fun a b : ℝ × Fin 2 ↦ a.1 ≤ b.1) :=
  pairwise_sortBlocksByFst _

private lemma ex31Blocks_bound (x : Ex31Node) (n : ℕ) :
    ∀ p ∈ ex31Blocks x n, (n : ℝ) ≤ p.1 ∧ p.1 < (n : ℝ) + 1 := by
  intro p hp
  have hp' := ((perm_sortBlocksByFst _).mem_iff).mp hp
  rcases List.mem_append.mp hp' with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨s, hs, rfl⟩
    exact mem_pppBlockList_Ico hs
  · rcases List.mem_map.mp h2 with ⟨s, hs, rfl⟩
    exact mem_pppBlockList_Ico hs

private lemma ex31Blocks_len_meas (n : ℕ) :
    Measurable fun x : Ex31Node ↦ (ex31Blocks x n).length := by
  have hfn : (fun x : Ex31Node ↦ (ex31Blocks x n).length) =
      fun x : Ex31Node ↦ (x.1 n).1 + (x.2.1 n).1 := by
    funext x
    dsimp [ex31Blocks]
    rw [(perm_sortBlocksByFst _).length_eq, List.length_append, List.length_map,
      List.length_map, length_pppBlockList, length_pppBlockList]
  rw [hfn]
  have hm1 : Measurable fun x : Ex31Node ↦ (x.1 n).1 :=
    measurable_fst.comp ((measurable_pi_apply n).comp measurable_fst)
  have hm2 : Measurable fun x : Ex31Node ↦ (x.2.1 n).1 :=
    measurable_fst.comp ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
  exact hm1.add hm2

private lemma ex31Blocks_getD_meas (n idx : ℕ) :
    Measurable fun x : Ex31Node ↦ (ex31Blocks x n).getD idx (0, (0 : Fin 2)) := by
  let L₁ : Ex31Node → List (ℝ × Fin 2) :=
    fun x ↦ (pppBlockList n (x.1 n)).map fun s ↦ (s, (0 : Fin 2))
  let L₂ : Ex31Node → List (ℝ × Fin 2) :=
    fun x ↦ (pppBlockList n (x.2.1 n)).map fun s ↦ (s, (1 : Fin 2))
  have hlen₁ : Measurable fun x : Ex31Node ↦ (L₁ x).length := by
    have hfn : (fun x : Ex31Node ↦ (L₁ x).length) = fun x ↦ (x.1 n).1 := by
      funext x; simp [L₁, length_pppBlockList]
    rw [hfn]
    exact measurable_fst.comp ((measurable_pi_apply n).comp measurable_fst)
  have hlen₂ : Measurable fun x : Ex31Node ↦ (L₂ x).length := by
    have hfn : (fun x : Ex31Node ↦ (L₂ x).length) = fun x ↦ (x.2.1 n).1 := by
      funext x; simp [L₂, length_pppBlockList]
    rw [hfn]
    exact measurable_fst.comp ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
  have hget₁ : ∀ k, Measurable fun x : Ex31Node ↦ (L₁ x).getD k (0, (0 : Fin 2)) := fun k ↦
    (measurable_pppBlockList_map n (0 : Fin 2) (0, (0 : Fin 2)) k).comp
      ((measurable_pi_apply n).comp measurable_fst)
  have hget₂ : ∀ k, Measurable fun x : Ex31Node ↦ (L₂ x).getD k (0, (0 : Fin 2)) := fun k ↦
    (measurable_pppBlockList_map n (1 : Fin 2) (0, (0 : Fin 2)) k).comp
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
  have hlen_app : Measurable fun x : Ex31Node ↦ (L₁ x ++ L₂ x).length := by
    simp_rw [List.length_append]
    exact hlen₁.add hlen₂
  exact measurable_sortBlocksByFst_getD (0, (0 : Fin 2)) (fun x ↦ L₁ x ++ L₂ x)
    hlen_app (measurable_append_getD (0, (0 : Fin 2)) L₁ L₂ hlen₁ hget₁ hget₂) idx

private def ex31Delay : Fin 2 → ℕ → Ex31Node → ℝ≥0∞
  | 0, k, x => blockConcatDelay (0 : Fin 2) ex31Blocks x k
  | 1, k, x => if k = 0 ∧ x.2.2.1 then ENNReal.ofReal (max x.2.2.2 0) else ⊤

private def ex31Type : Fin 2 → ℕ → Ex31Node → Fin 2
  | 0, k, x => blockConcatType (0 : Fin 2) ex31Blocks x k
  | 1, _, _ => (1 : Fin 2)

private lemma ex31Delay_mono (i : Fin 2) (x : Ex31Node) :
    Monotone (fun k ↦ ex31Delay i k x) := by
  fin_cases i
  · exact monotone_blockConcatDelay (0 : Fin 2) ex31Blocks ex31Blocks_sort ex31Blocks_bound x
  · intro a b hab
    dsimp [ex31Delay]
    by_cases ha : a = 0 ∧ x.2.2.1
    · by_cases hb : b = 0 ∧ x.2.2.1
      · simp [ha, hb]
      · have hb0 : b ≠ 0 := fun h ↦ hb ⟨h, ha.2⟩
        simp [ha.1, ha.2, hb0]
    · have hb : ¬ (b = 0 ∧ x.2.2.1) := fun h ↦ ha ⟨by omega, h.2⟩
      simp [ha, hb]

private lemma ex31Delay_meas (i : Fin 2) (k : ℕ) : Measurable (ex31Delay i k) := by
  fin_cases i
  · exact (measurable_blockConcat (0 : Fin 2) ex31Blocks ex31Blocks_len_meas
      ex31Blocks_getD_meas k).1
  · dsimp
    by_cases hk : k = 0
    · subst hk
      have hfn : ex31Delay 1 0 = fun x : Ex31Node ↦
          if x.2.2.1 = true then ENNReal.ofReal (max x.2.2.2 0) else ⊤ := by
        ext x; simp [ex31Delay]
      rw [hfn]
      have hcond : MeasurableSet {x : Ex31Node | x.2.2.1 = true} :=
        (measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton true)
      have hz : Measurable fun x : Ex31Node ↦ ENNReal.ofReal (max x.2.2.2 0) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_snd.comp (measurable_snd.comp measurable_snd)).max measurable_const)
      exact Measurable.ite hcond hz measurable_const
    · have hfn : ex31Delay 1 k = fun _ ↦ ⊤ := by
        ext x; simp [ex31Delay, hk]
      rw [hfn]
      exact measurable_const

private lemma ex31Type_meas (i : Fin 2) (k : ℕ) : Measurable (ex31Type i k) := by
  fin_cases i
  · exact (measurable_blockConcat (0 : Fin 2) ex31Blocks ex31Blocks_len_meas
      ex31Blocks_getD_meas k).2
  · exact measurable_const

/-- Constructive multi-type general branching process realization for Example 3.1
(`arXiv:2507.21887v1`, lines 828–879) on `TreeOmega 2 Ex31Node`. -/
def ex31Process : MultitypeBranchingProcess 2 (TreeOmega 2 Ex31Node) :=
  treeBranchingProcess ex31Delay ex31Type ex31Delay_mono ex31Delay_meas ex31Type_meas

private lemma ex31Process_eq :
    ex31Process =
      treeBranchingProcess ex31Delay ex31Type ex31Delay_mono ex31Delay_meas ex31Type_meas := rfl

private lemma ex31Process_ancestorType (ω : TreeOmega 2 Ex31Node) :
    ex31Process.ancestorType ω = ω.1 :=
  treeBranchingProcess_ancestorType _ _ _ _ _ ω

private lemma ex31Process_birthDelay (u : List ℕ) (i : Fin 2) (k : ℕ)
    (ω : TreeOmega 2 Ex31Node) :
    ex31Process.birthDelay u i k ω = ex31Delay i k (ω.2 u) :=
  treeBranchingProcess_birthDelay _ _ _ _ _ u i k ω

private lemma ex31Process_childType (u : List ℕ) (i : Fin 2) (k : ℕ)
    (ω : TreeOmega 2 Ex31Node) :
    ex31Process.childType u i k ω = ex31Type i k (ω.2 u) :=
  treeBranchingProcess_childType _ _ _ _ _ u i k ω

/-- Probability law for Example 3.1 starting with ancestor-type distribution `μ_anc`. -/
def ex31Measure (μ_anc : Measure (Fin 2)) : Measure (TreeOmega 2 Ex31Node) :=
  treeMeasure μ_anc ex31NodeLaw

private lemma ex31Measure_eq (μ_anc : Measure (Fin 2)) :
    ex31Measure μ_anc = treeMeasure μ_anc ex31NodeLaw := rfl

instance isProbabilityMeasure_ex31Measure (μ_anc : Measure (Fin 2))
    [IsProbabilityMeasure μ_anc] : IsProbabilityMeasure (ex31Measure μ_anc) := by
  rw [ex31Measure_eq]
  infer_instance

theorem isIIDBranchingLaw_ex31 (μ_anc : Measure (Fin 2)) [IsProbabilityMeasure μ_anc] :
    ex31Process.IsIIDBranchingLaw (ex31Measure μ_anc) :=
  isIIDBranchingLaw_treeBranchingProcess ex31Delay ex31Type ex31Delay_mono
    ex31Delay_meas ex31Type_meas

private lemma ex31_offspringPointProcess_zero (u : List ℕ) (j : Fin 2)
    (ω : TreeOmega 2 Ex31Node) :
    ex31Process.offspringPointProcess u 0 j ω =
      pppCountMeasure (if j = 0 then (ω.2 u).1 else (ω.2 u).2.1) := by
  rw [ex31Process_eq, MultitypeBranchingProcess.offspringPointProcess_def]
  have h1 : (Measure.sum fun k : ℕ ↦
      {k' : ℕ | (treeBranchingProcess ex31Delay ex31Type ex31Delay_mono ex31Delay_meas
          ex31Type_meas).birthDelay u 0 k' ω < ⊤ ∧
        (treeBranchingProcess ex31Delay ex31Type ex31Delay_mono ex31Delay_meas
          ex31Type_meas).childType u 0 k' ω = j}.indicator
        (fun k' ↦ Measure.dirac ((treeBranchingProcess ex31Delay ex31Type ex31Delay_mono
          ex31Delay_meas ex31Type_meas).birthDelay u 0 k' ω).toReal) k) =
      Measure.sum fun n : ℕ ↦
        ((ex31Blocks (ω.2 u) n).map fun p ↦ if p.2 = j then Measure.dirac p.1 else 0).sum := by
    simpa [treeBranchingProcess_birthDelay, treeBranchingProcess_childType, ex31Delay, ex31Type]
      using offspringPointProcess_blockConcat_eq (0 : Fin 2) ex31Blocks
        (fun x n p hp ↦ (Nat.cast_nonneg n).trans (ex31Blocks_bound x n p hp).1) (ω.2 u) j
  rw [h1, pppCountMeasure_def]
  congr 1
  ext n
  have hperm := list_sum_map_measure_of_perm (perm_sortBlocksByFst
    (((pppBlockList n ((ω.2 u).1 n)).map fun s ↦ (s, (0 : Fin 2))) ++
      ((pppBlockList n ((ω.2 u).2.1 n)).map fun s ↦ (s, (1 : Fin 2)))))
    (fun p : ℝ × Fin 2 ↦ if p.2 = j then Measure.dirac p.1 else 0)
  dsimp [ex31Blocks]
  rw [hperm, List.map_append, List.sum_append, List.map_map, List.map_map]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [Function.comp_def, ↓reduceIte, one_ne_zero]
    rw [List.map_const', List.sum_replicate, smul_zero, add_zero, ← pppBlockMeasure_eq_list_sum]
  · simp only [Function.comp_def, ↓reduceIte, zero_ne_one]
    rw [List.map_const', List.sum_replicate, smul_zero, zero_add, ← pppBlockMeasure_eq_list_sum]
    rfl

private lemma ex31_offspringPointProcess_one_zero (u : List ℕ) (ω : TreeOmega 2 Ex31Node) :
    ex31Process.offspringPointProcess u 1 0 ω = 0 := by
  rw [MultitypeBranchingProcess.offspringPointProcess_def]
  ext s hs
  rw [Measure.sum_apply _ hs, FunLike.coe_zero, Pi.zero_apply]
  have hfn0 : (fun k : ℕ ↦
      ({k' | ex31Process.birthDelay u 1 k' ω < ⊤ ∧
          ex31Process.childType u 1 k' ω = (0 : Fin 2)}.indicator
        (fun k' ↦ Measure.dirac (ex31Process.birthDelay u 1 k' ω).toReal) k) s) =
      fun _ ↦ (0 : ℝ≥0∞) := funext fun k ↦ by
    rw [Set.indicator_apply]
    by_cases hk : k ∈ {k' | ex31Process.birthDelay u 1 k' ω < ⊤ ∧
        ex31Process.childType u 1 k' ω = (0 : Fin 2)}
    · simp only [Set.mem_ofPred_eq, ex31Process_childType, ex31Type] at hk
      exact absurd hk.2 one_ne_zero
    · simp [hk]
  rw [hfn0, tsum_zero]

private lemma ex31_offspringPointProcess_one_one (u : List ℕ) (ω : TreeOmega 2 Ex31Node) :
    ex31Process.offspringPointProcess u 1 1 ω =
      if (ω.2 u).2.2.1 then Measure.dirac (max (ω.2 u).2.2.2 0) else 0 := by
  rw [MultitypeBranchingProcess.offspringPointProcess_def]
  ext s hs
  rw [Measure.sum_apply _ hs]
  have hterm0 : ({k' | ex31Process.birthDelay u 1 k' ω < ⊤ ∧
        ex31Process.childType u 1 k' ω = (1 : Fin 2)}.indicator
      (fun k' ↦ Measure.dirac (ex31Process.birthDelay u 1 k' ω).toReal) 0) s =
      (if (ω.2 u).2.2.1 then Measure.dirac (max (ω.2 u).2.2.2 0) else 0) s := by
    cases hb : (ω.2 u).2.2.1
    · have hnot : (0 : ℕ) ∉ {k' | ex31Process.birthDelay u 1 k' ω < ⊤ ∧
          ex31Process.childType u 1 k' ω = (1 : Fin 2)} := by
        simp [ex31Process_birthDelay, ex31Delay, hb]
      rw [Set.indicator_of_notMem hnot]
      simp
    · have hmem : (0 : ℕ) ∈ {k' | ex31Process.birthDelay u 1 k' ω < ⊤ ∧
          ex31Process.childType u 1 k' ω = (1 : Fin 2)} := by
        simp [ex31Process_birthDelay, ex31Process_childType, ex31Delay, ex31Type, hb,
          ENNReal.ofReal_lt_top]
      rw [Set.indicator_of_mem hmem, ex31Process_birthDelay, ex31Delay]
      simp only [hb, ↓reduceIte, true_and, ENNReal.toReal_ofReal (le_max_right _ _)]
  have hrest : ∀ k : ℕ, k ≠ 0 → ({k' | ex31Process.birthDelay u 1 k' ω < ⊤ ∧
        ex31Process.childType u 1 k' ω = (1 : Fin 2)}.indicator
      (fun k' ↦ Measure.dirac (ex31Process.birthDelay u 1 k' ω).toReal) k) s = 0 := by
    intro k hk
    have hnot : k ∉ {k' | ex31Process.birthDelay u 1 k' ω < ⊤ ∧
        ex31Process.childType u 1 k' ω = (1 : Fin 2)} := by
      simp [ex31Process_birthDelay, ex31Delay, hk]
    simp [hnot]
  rw [tsum_eq_single 0 hrest, hterm0]

private lemma isPoissonRandomMeasure_ex31 (μ_anc : Measure (Fin 2)) [IsProbabilityMeasure μ_anc]
    (j : Fin 2) :
    TauCeti.Probability.IsPoissonRandomMeasure (ex31Measure μ_anc)
      (fun ω ↦ ex31Process.offspringPointProcess [] 0 j ω)
      ((1 : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ))) := by
  have hmeas_N : Measurable (fun ω ↦ ex31Process.offspringPointProcess [] 0 j ω) :=
    measurable_offspringPointProcess ex31Process [] 0 j
  have hfn : (fun ω : TreeOmega 2 Ex31Node ↦ ex31Process.offspringPointProcess [] 0 j ω) =
      pppCountMeasure ∘ (fun ω ↦ if j = 0 then (ω.2 []).1 else (ω.2 []).2.1) := by
    funext ω; exact ex31_offspringPointProcess_zero [] j ω
  have hm_proj : Measurable (fun ω : TreeOmega 2 Ex31Node ↦
      if j = 0 then (ω.2 []).1 else (ω.2 []).2.1) := by
    fin_cases j
    · exact measurable_fst.comp ((measurable_pi_apply []).comp measurable_snd)
    · exact (measurable_fst.comp measurable_snd).comp ((measurable_pi_apply []).comp measurable_snd)
  have hmap_node : (ex31Measure μ_anc).map (fun ω ↦ ω.2 []) = ex31NodeLaw :=
    map_eval_treeMeasure μ_anc ex31NodeLaw []
  have hmap_proj : (ex31Measure μ_anc).map
      (fun ω : TreeOmega 2 Ex31Node ↦ if j = 0 then (ω.2 []).1 else (ω.2 []).2.1) =
      pppMeasure 1 := by
    fin_cases j
    · change (ex31Measure μ_anc).map (Prod.fst ∘ fun ω ↦ ω.2 []) = pppMeasure 1
      rw [← Measure.map_map measurable_fst ((measurable_pi_apply []).comp measurable_snd),
        hmap_node, ex31NodeLaw, Measure.map_fst_prod, measure_univ, one_smul]
    · change (ex31Measure μ_anc).map ((Prod.fst ∘ Prod.snd) ∘ fun ω ↦ ω.2 []) = pppMeasure 1
      rw [← Measure.map_map (measurable_fst.comp measurable_snd)
          ((measurable_pi_apply []).comp measurable_snd),
        hmap_node, ex31NodeLaw, ← Measure.map_map measurable_fst measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ,
        one_smul]
  have hid : IdentDistrib pppCountMeasure (fun ω ↦ ex31Process.offspringPointProcess [] 0 j ω)
      (pppMeasure 1) (ex31Measure μ_anc) := by
    refine ⟨measurable_pppCountMeasure.aemeasurable, hmeas_N.aemeasurable, ?_⟩
    rw [hfn, ← Measure.map_map measurable_pppCountMeasure hm_proj, hmap_proj]
  exact (isPoissonRandomMeasure_pppCountMeasure 1).of_identDistrib hmeas_N hid

/-- Intensity measures $\mu^{i, j} = \mathbf{E}[\xi^{i, j}]$ of Example 3.1. -/
theorem intensityMeasure_ex31 (μ_anc : Measure (Fin 2)) [IsProbabilityMeasure μ_anc]
    (i j : Fin 2) :
    ex31Process.intensityMeasure (ex31Measure μ_anc) i j =
      if i = 0 then volume.restrict (Set.Ici (0 : ℝ))
      else if j = 1 then (1 / 2 : ℝ≥0∞) • ex31ExpLaw
      else 0 := by
  ext s hs
  rw [ex31Process.intensityMeasure_apply (ex31Measure μ_anc) i j hs]
  fin_cases i
  · dsimp
    have hPRM := isPoissonRandomMeasure_ex31 μ_anc j
    rw [lintegral_pppCountMeasure_eq hPRM hs]
    simp
  · fin_cases j
    · dsimp
      simp_rw [ex31_offspringPointProcess_one_zero]
      simp
    · dsimp
      simp_rw [ex31_offspringPointProcess_one_one]
      let g : Ex31Node → ℝ≥0∞ :=
        fun x ↦ if x.2.2.1 then Measure.dirac (max x.2.2.2 0) s else 0
      have hg_meas : Measurable g := by
        have hcond : MeasurableSet {x : Ex31Node | x.2.2.1 = true} :=
          (measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton true)
        exact Measurable.ite hcond
          ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp
            ((measurable_snd.comp (measurable_snd.comp measurable_snd)).max measurable_const)))
          measurable_const
      have hcomp : (fun ω : TreeOmega 2 Ex31Node ↦
          (if (ω.2 []).2.2.1 then Measure.dirac (max (ω.2 []).2.2.2 0) else 0) s) =
          fun ω ↦ g (ω.2 []) := by
        funext ω
        dsimp [g]
        split_ifs <;> rfl
      rw [hcomp]
      change ∫⁻ ω, g (ω.2 []) ∂(ex31Measure μ_anc) = _
      rw [← lintegral_map hg_meas ((measurable_pi_apply []).comp measurable_snd),
        ex31Measure_eq, map_eval_treeMeasure]
      let h : Bool × ℝ → ℝ≥0∞ := fun q ↦ if q.1 then Measure.dirac (max q.2 0) s else 0
      have hh_meas : Measurable h := by
        have hcond : MeasurableSet {q : Bool × ℝ | q.1 = true} :=
          measurable_fst (measurableSet_singleton true)
        exact Measurable.ite hcond
          ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp
            (measurable_snd.max measurable_const)))
          measurable_const
      have hstep1 : ∫⁻ x : Ex31Node, g x ∂ex31NodeLaw =
          ∫⁻ y : (ℕ → BlockSample) × Bool × ℝ, h y.2
            ∂((pppMeasure 1).prod (ex31BernoulliLaw.prod ex31ExpLaw)) := by
        rw [ex31NodeLaw, lintegral_prod _ hg_meas.aemeasurable]
        have hcon1 : (fun (_ : ℕ → BlockSample) ↦
            ∫⁻ y : (ℕ → BlockSample) × Bool × ℝ, h y.2
              ∂((pppMeasure 1).prod (ex31BernoulliLaw.prod ex31ExpLaw))) =
            fun x ↦ ∫⁻ y : (ℕ → BlockSample) × Bool × ℝ, g (x, y)
              ∂((pppMeasure 1).prod (ex31BernoulliLaw.prod ex31ExpLaw)) := by
          ext x; rfl
        rw [← hcon1, lintegral_const, measure_univ, mul_one]
      have hstep2 : ∫⁻ y : (ℕ → BlockSample) × Bool × ℝ, h y.2
            ∂((pppMeasure 1).prod (ex31BernoulliLaw.prod ex31ExpLaw)) =
          ∫⁻ q : Bool × ℝ, h q ∂(ex31BernoulliLaw.prod ex31ExpLaw) := by
        rw [lintegral_prod (f := fun y : (ℕ → BlockSample) × Bool × ℝ ↦ h y.2)
          (hh_meas.comp measurable_snd).aemeasurable]
        simp [lintegral_const, measure_univ]
      rw [hstep1, hstep2, lintegral_prod _ hh_meas.aemeasurable]
      have hB : ∫⁻ a, ∫⁻ b,
          h (a, b) ∂ex31ExpLaw ∂ex31BernoulliLaw =
          ∫⁻ a, (if a then (ex31ExpLaw s : ℝ≥0∞) else 0) ∂ex31BernoulliLaw := by
        refine lintegral_congr fun a ↦ ?_
        cases a
        · simp [h]
        · simp only [h, ↓reduceIte]
          have hmax : (fun b : ℝ ↦ Measure.dirac (max b 0) s) =ᵐ[ex31ExpLaw]
              fun b ↦ Measure.dirac b s := by
            filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with b hb
            rw [max_eq_left hb.le]
          rw [lintegral_congr_ae hmax]
          have hdir : (fun b : ℝ ↦ Measure.dirac b s) = s.indicator (fun _ ↦ 1) := by
            ext b; rw [Measure.dirac_apply' _ hs]; rfl
          rw [hdir, lintegral_indicator hs, setLIntegral_one]
      have htrue : ex31BernoulliLaw {true} = (1 / 2 : ℝ≥0∞) := by
        rw [ex31BernoulliLaw, bernoulliMeasure_apply _ (measurableSet_singleton true)]
        simp only [Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte]
        rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
          ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [hB, lintegral_fintype, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, zero_mul, add_zero, htrue, one_div, smul_apply,
        smul_eq_mul]
      rw [mul_comm]

/-- Laplace domain of Example 3.1: $\mathcal{D}(\mathcal{L}\boldsymbol{\mu}) = \{z \in \mathbb{C}
: \mathrm{Re}(z) > 0\}$. -/
theorem laplaceDomain_ex31 (μ_anc : Measure (Fin 2)) [IsProbabilityMeasure μ_anc] :
    ex31Process.laplaceDomain (ex31Measure μ_anc) = {z : ℂ | 0 < z.re} := by
  ext z
  simp only [ex31Process.mem_laplaceDomain_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h00 := h 0 0
    rw [ex31Process.laplaceIntensityENNReal_def, intensityMeasure_ex31] at h00
    simp only [↓reduceIte, Measure.restrict_restrict measurableSet_Ici, Set.inter_self] at h00
    by_contra hle
    have hlt := lintegral_exp_neg_mul_Ici_eq_top (not_lt.mp hle)
    rw [hlt] at h00
    exact lt_irrefl ⊤ h00
  · intro hz i j
    rw [ex31Process.laplaceIntensityENNReal_def, intensityMeasure_ex31]
    fin_cases i
    · dsimp
      simp only [Measure.restrict_restrict measurableSet_Ici, Set.inter_self]
      simpa using lintegral_pow_mul_exp_lt_top 0 hz
    · fin_cases j
      · simp
      · simp only [one_ne_zero, ↓reduceIte, Fin.mk_one]
        rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
        have hle : ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-z.re * x)) ∂ex31ExpLaw ≤
            1 := by
          calc ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-z.re * x)) ∂ex31ExpLaw
              ≤ ∫⁻ _x in Set.Ici (0 : ℝ), (1 : ℝ≥0∞) ∂ex31ExpLaw := by
                refine setLIntegral_mono' measurableSet_Ici fun x hx ↦ ?_
                have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal
                  (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                    (neg_nonpos.mpr hz.le) hx0))
            _ ≤ 1 := by
                simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
                  Set.subset_univ, inf_of_le_right, one_mul]
                exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
        exact ENNReal.mul_lt_top (by norm_num) (hle.trans_lt ENNReal.one_lt_top)

/-- Explicit Laplace transform matrix $\mathcal{L}\boldsymbol{\mu}(z) = \begin{pmatrix} 1/z & 1/z \\
0 & \frac{1}{2(1+z)} \end{pmatrix}$ for $\mathrm{Re}(z) > 0$. -/
theorem laplaceMatrix_ex31 (μ_anc : Measure (Fin 2)) [IsProbabilityMeasure μ_anc]
    {z : ℂ} (hz : 0 < z.re) :
    ex31Process.laplaceMatrix (ex31Measure μ_anc) z =
      Matrix.of ![![1 / z, 1 / z], ![0, 1 / (2 * (1 + z))]] := by
  ext i j
  rw [ex31Process.laplaceMatrix_apply, intensityMeasure_ex31]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [↓reduceIte, Measure.restrict_restrict measurableSet_Ici, Set.inter_self]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · change ∫ x in Set.Ici (0 : ℝ), Complex.exp (-z * (x : ℂ)) ∂volume = 1 / z
      exact integral_cexp_neg_mul_Ici hz
    · change ∫ x in Set.Ici (0 : ℝ), Complex.exp (-z * (x : ℂ)) ∂volume = 1 / z
      exact integral_cexp_neg_mul_Ici hz
  · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp
    · simp only [one_ne_zero, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hrestr : ex31ExpLaw.restrict (Set.Ici (0 : ℝ)) = ex31ExpLaw := by
        refine Measure.restrict_eq_self_of_ae_mem ?_
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
        exact hx.le
      rw [Measure.restrict_smul, integral_smul_measure, hrestr, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      have hint : ∫ x : ℝ, Complex.exp (-z * (x : ℂ)) ∂ex31ExpLaw = 1 / (1 + z) := by
        rw [ex31ExpLaw, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
        have hvol : volume.restrict (Set.Ici (0 : ℝ)) = volume.restrict (Set.Ioi (0 : ℝ)) :=
          Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
        have hfun : (fun x : ℝ ↦ (1 * Real.exp (-(1 * x))) • Complex.exp (-z * (x : ℂ))) =
            fun x : ℝ ↦ Complex.exp (-(1 + z) * (x : ℂ)) := by
          ext x
          rw [one_mul, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hfun]
        change ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(1 + z) * (x : ℂ)) ∂volume = 1 / (1 + z)
        rw [← hvol]
        exact integral_cexp_neg_mul_Ici (by simpa using add_pos zero_lt_one hz)
      have h1z : 1 + z ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      rw [hint]
      field_simp [h1z]

/-! ### 3. Standing Assumptions (A1)–(A3), Pole Matrix, Coming-Generation Formula, and Extinction -/

private lemma ex31_one_add_z_ne_zero :
    ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), (1 + 2 * z) ≠ 0 :=
  ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne
    (by norm_num))

private lemma ex31_two_mul_one_add_z_ne_zero :
    ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), 2 * (1 + z) ≠ 0 :=
  ((continuous_const.mul (continuous_const.add continuous_id)).continuousAt.eventually_ne
    (by norm_num))

private lemma ex31_z_ne_zero :
    ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), z ≠ 0 :=
  continuousAt_id.eventually_ne one_ne_zero

private lemma ex31_one_sub_11_inv (z : ℂ) (_hz : 1 + 2 * z ≠ 0) (hz1 : 2 * (1 + z) ≠ 0) :
    (1 - (1 / (2 * (1 + z)) : ℂ))⁻¹ = 2 * (1 + z) / (1 + 2 * z) := by
  have h1 : (1 : ℂ) - 1 / (2 * (1 + z)) = (1 + 2 * z) / (2 * (1 + z)) := by
    rw [one_sub_div hz1]; ring
  rw [h1, inv_div]

/-- **Example 3.1 (`arXiv:2507.21887v1`, lines 828–877)**:
for any ancestor distribution `μ_anc`, `ex31Process` satisfies **(A1)**, **(A2)** with $\alpha = 1$,
has simple pole order $\mathtt{k}_1 = 1$, satisfies $(z - 1)(\mathbf{I}_2 -
\mathcal{L}\boldsymbol{\mu}(z))^{-1} \to \begin{pmatrix} 1 & 4/3 \\ 0 & 0 \end{pmatrix}$ and
$\mathbf{A}_{1, 1} = \begin{pmatrix} 1 & 4/3 \\ 0 & 0 \end{pmatrix}$, satisfies **(A3)** for
every $1 < q \le 2$, admits $L^q$-convergence of $(W_t(1))_{t \ge 0}$, and satisfies the explicit
coming-generation formula
$W_t(1) = \sum_{u \in \mathcal{C}_t,\, \tau(u) = 0} e^{-S(u)} \begin{pmatrix} 1 & 4/3 \end{pmatrix}$
`P`-a.s. for all $t \ge 0$. -/
theorem example_3_1_analysis (μ_anc : Measure (Fin 2)) [IsProbabilityMeasure μ_anc] :
    let B := ex31Process
    let P := ex31Measure μ_anc
    let α : ℝ := 1
    let A_res : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, (4 : ℂ) / 3], ![0, 0]]
    let k := resolventPoleOrder (B.laplaceMatrix P) (α : ℂ)
    let A := resolventPoleMatrices (B.laplaceMatrix P) (α : ℂ)
    B.IsIIDBranchingLaw P ∧
      B.HasSubcriticalInstantOffspring P ∧
      B.IsMalthusianParameter P α ∧
      (α : ℂ) ∈ interior (B.laplaceDomain P) ∧
      (1 - B.laplaceMatrix P (α : ℂ)).det = 0 ∧
      k = 1 ∧
      Tendsto (fun z : ℂ ↦ (z - 1) • (1 - B.laplaceMatrix P z)⁻¹) (𝓝[≠] 1) (𝓝 A_res) ∧
      (∀ hk : 0 < k, A ⟨0, hk⟩ = A_res) ∧
      (∀ q : ℝ, 1 < q → q ≤ 2 → B.HasFiniteLqOffspringMoment P k q α) ∧
      (∀ q : ℝ, 1 < q → q ≤ 2 →
        ∃ W_inf : TreeOmega 2 Ex31Node → Matrix (Fin k) (Fin 2) ℂ,
          MemLp W_inf (ENNReal.ofReal q) P ∧
          (∀ t : ℝ≥0, B.nermanMartingale (α : ℂ) A (t : ℝ) =ᵐ[P] P[W_inf | B.cmjFiltration t]) ∧
          (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ B.nermanMartingale (α : ℂ) A (n : ℝ) ω)
            atTop (𝓝 (W_inf ω))) ∧
          Tendsto (fun t : ℝ≥0 ↦
            ∫ ω, ‖B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω‖ ^ q ∂P) atTop (𝓝 0)) ∧
      (∀ t : ℝ≥0, B.nermanMartingale (α : ℂ) A (t : ℝ) =ᵐ[P] B.nermanComingSum (α : ℂ) A (t : ℝ)) ∧
      (∀ (hk : 0 < k) (ω : TreeOmega 2 Ex31Node) (w : List ℕ) (j : Fin 2),
        (kroneckerRow (expMatrix k (α : ℂ) (-(B.birthTime w ω).toReal)) (B.nodeType w ω) *
          stackPoleMatrices A) ⟨0, hk⟩ j =
          if B.nodeType w ω = 0 then
            Complex.exp (-(B.birthTime w ω).toReal) * (if j = 0 then 1 else (4 : ℂ) / 3)
          else 0) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ (hk : 0 < k) (j : Fin 2),
        B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk⟩ j =
          ∑' w : List ℕ,
            {ω' : TreeOmega 2 Ex31Node |
              w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0}.indicator
              (fun ω' ↦
                Complex.exp (-(B.birthTime w ω').toReal) * (if j = 0 then 1 else (4 : ℂ) / 3))
              ω) ∧
      (∀ t : ℝ≥0, P[B.nermanMartingale (α : ℂ) A (t : ℝ) | B.ancestorSigma] =ᵐ[P]
        fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
          stackPoleMatrices A) := by
  let B := ex31Process
  let P := ex31Measure μ_anc
  let α : ℝ := 1
  let A_res : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, (4 : ℂ) / 3], ![0, 0]]
  have hLaw : B.IsIIDBranchingLaw P := isIIDBranchingLaw_ex31 μ_anc
  have hA1 : B.HasSubcriticalInstantOffspring P := by
    rw [B.hasSubcriticalInstantOffspring_def]
    have hzero : B.atomZeroMatrix P = Matrix.of ![![0, 0], ![0, 0]] := by
      ext i j
      rw [B.atomZeroMatrix_apply, intensityMeasure_ex31]
      fin_cases i <;> fin_cases j <;>
        simp [ex31ExpLaw, TauCeti.Probability.nullSingletonClass_expMeasure 1 |>.measure_singleton]
    rw [hzero, perronRoot_upperTriangular_two le_rfl le_rfl le_rfl]
    norm_num
  have hL_real : ∀ θ : ℝ, 0 < θ →
      B.laplaceRealMatrix P θ = Matrix.of ![![θ⁻¹, θ⁻¹], ![0, (2 * (1 + θ))⁻¹]] := fun θ hθ ↦ by
    have hmem : (θ : ℂ) ∈ B.laplaceDomain P := by
      rw [laplaceDomain_ex31]; exact hθ
    have hmat_coe := B.laplaceMatrix_ofReal hmem
    have hmat := laplaceMatrix_ex31 μ_anc (z := (θ : ℂ)) (by simpa using hθ)
    ext i j
    have hij : (B.laplaceRealMatrix P θ i j : ℂ) = B.laplaceMatrix P (θ : ℂ) i j := by
      rw [hmat_coe, Matrix.map_apply]
    rw [hmat] at hij
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] at hij ⊢ <;>
      exact Complex.ofReal_injective (by simpa using hij)
  have hperron : ∀ θ : ℝ, 0 < θ → (B.laplaceRealMatrix P θ).perronRoot = θ⁻¹ := fun θ hθ ↦ by
    rw [hL_real θ hθ,
      perronRoot_upperTriangular_two (by positivity) (by positivity) (by positivity)]
    have hle : (2 * (1 + θ))⁻¹ ≤ θ⁻¹ :=
      inv_anti₀ hθ (by linarith)
    exact max_eq_left hle
  have hA2 : B.IsMalthusianParameter P α := by
    rw [B.isMalthusianParameter_def]
    refine ⟨by norm_num, ?_, ?_, fun θ hθ ↦ ?_⟩
    · rw [laplaceDomain_ex31]; norm_num
    · rw [hperron 1 one_pos, inv_one]
    · rw [hperron θ (one_pos.trans hθ)]
      exact inv_lt_one_of_one_lt₀ (by linarith)
  have hdom1 : (α : ℂ) ∈ interior (B.laplaceDomain P) := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    rw [laplaceDomain_ex31, hopen.interior_eq]
    norm_num [α]
  have hdet0 : (1 - B.laplaceMatrix P (α : ℂ)).det = 0 := by
    rw [laplaceMatrix_ex31 μ_anc (by norm_num), upperTriTwo_det]
    norm_num
  have hdet_ne : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (1 - B.laplaceMatrix P z).det ≠ 0 :=
    B.eventually_det_one_sub_laplaceMatrix_ne_zero hA2 hdom1
  have hdom_ev : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), 0 < z.re :=
    (Complex.continuous_re.continuousAt.eventually (isOpen_Ioi.mem_nhds (by norm_num)))
  have hinv_ev : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ),
      (1 - B.laplaceMatrix P z)⁻¹ = Matrix.of
        ![![ (z - 1) ^ (-1 : ℤ) * z,
             (z - 1) ^ (-1 : ℤ) * (2 * (1 + z) / (1 + 2 * z)) ],
          ![ 0, 2 * (1 + z) / (1 + 2 * z) ]] := by
    have hdom_w : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), 0 < z.re :=
      hdom_ev.filter_mono nhdsWithin_le_nhds
    have hz0 : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), z ≠ 0 :=
      ex31_z_ne_zero.filter_mono nhdsWithin_le_nhds
    have h12z : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), 1 + 2 * z ≠ 0 :=
      ex31_one_add_z_ne_zero.filter_mono nhdsWithin_le_nhds
    have h21z : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), 2 * (1 + z) ≠ 0 :=
      ex31_two_mul_one_add_z_ne_zero.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hdom_w, hz0, h12z, h21z] with
        z hzne hre hzn0 h12 h21
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hzne
    have hu : (1 : ℂ) - 1 / z ≠ 0 := by
      rw [show (1 : ℂ) - 1 / z = (z - 1) / z by field_simp [hzn0]]
      exact div_ne_zero hsub hzn0
    have hw : (1 : ℂ) - 1 / (2 * (1 + z)) ≠ 0 := by
      rw [show (1 : ℂ) - 1 / (2 * (1 + z)) = (1 + 2 * z) / (2 * (1 + z)) by
        rw [one_sub_div h21]; ring]
      exact div_ne_zero h12 h21
    rw [laplaceMatrix_ex31 μ_anc hre, upperTriTwo_inv hu hw]
    have h21' : 1 + z ≠ 0 := right_ne_zero_of_mul h21
    have hu1 : (1 : ℂ) - 1 / z = (z - 1) / z := by
      rw [one_sub_div hzn0]
    have hw1 : (1 : ℂ) - 1 / (2 * (1 + z)) = (1 + 2 * z) / (2 * (1 + z)) := by
      rw [one_sub_div h21]; ring
    ext a b
    fin_cases a <;> fin_cases b <;> dsimp
    · rw [_root_.zpow_neg_one]; field_simp [hzn0, hsub]
    · rw [_root_.zpow_neg_one, hu1, hw1]
      field_simp [hzn0, hsub, h12, h21']
    · exact ex31_one_sub_11_inv z h12 h21
  have hH01_an : AnalyticAt ℂ (fun z : ℂ ↦ 2 * (1 + z) / (1 + 2 * z)) 1 :=
    (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (by norm_num)
  have he00 : entryPoleOrder (B.laplaceMatrix P) 1 0 0 = 1 :=
    entryPoleOrder_eq_of_eventuallyEq one_pos analyticAt_id one_ne_zero
      (hinv_ev.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have he01 : entryPoleOrder (B.laplaceMatrix P) 1 0 1 = 1 :=
    entryPoleOrder_eq_of_eventuallyEq one_pos hH01_an (by norm_num)
      (hinv_ev.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have he10 : entryPoleOrder (B.laplaceMatrix P) 1 1 0 = 0 :=
    entryPoleOrder_eq_zero_of_eventuallyEq (H := fun _ ↦ (0 : ℂ)) analyticAt_const
      (hinv_ev.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have he11 : entryPoleOrder (B.laplaceMatrix P) 1 1 1 = 0 :=
    entryPoleOrder_eq_zero_of_eventuallyEq hH01_an
      (hinv_ev.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have hk1 : resolventPoleOrder (B.laplaceMatrix P) (α : ℂ) = 1 := by
    rw [show (α : ℂ) = 1 from rfl, resolventPoleOrder_def]
    apply le_antisymm
    · refine Finset.sup_le fun ⟨a, b⟩ _ ↦ ?_
      fin_cases a <;> fin_cases b <;> simp [he00, he01, he10, he11]
    · rw [← he00]
      exact Finset.le_sup
        (f := fun ij : Fin 2 × Fin 2 ↦ entryPoleOrder (B.laplaceMatrix P) 1 ij.1 ij.2)
        (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))
  let k := resolventPoleOrder (B.laplaceMatrix P) (α : ℂ)
  let A := resolventPoleMatrices (B.laplaceMatrix P) (α : ℂ)
  have htend_res :
      Tendsto (fun z : ℂ ↦ (z - 1) • (1 - B.laplaceMatrix P z)⁻¹) (𝓝[≠] 1) (𝓝 A_res) := by
    let G : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
      Matrix.of ![![ z, 2 * (1 + z) / (1 + 2 * z) ],
        ![ 0, (z - 1) * (2 * (1 + z) / (1 + 2 * z)) ]]
    have hG_tend : Tendsto G (𝓝 1) (𝓝 A_res) := by
      refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
      have hG1 : G 1 a b = A_res a b := by
        fin_cases a <;> fin_cases b <;> simp [G, A_res]; norm_num
      rw [← hG1]
      fin_cases a <;> fin_cases b
      · exact continuousAt_id.tendsto
      · exact hH01_an.continuousAt.tendsto
      · exact continuousAt_const.tendsto
      · exact ((continuousAt_id.sub continuousAt_const).mul hH01_an.continuousAt).tendsto
    have hEq_G : (fun z : ℂ ↦ (z - 1) • (1 - B.laplaceMatrix P z)⁻¹) =ᶠ[𝓝[≠] 1] G := by
      filter_upwards [self_mem_nhdsWithin, hinv_ev] with z hzne hz
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hzne
      rw [hz]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [G, hsub]
    exact (tendsto_nhdsWithin_of_tendsto_nhds hG_tend).congr' hEq_G.symm
  have hA_eq : ∀ hk : 0 < k, A ⟨0, hk⟩ = A_res := fun hk ↦ by
    ext i j
    let H : ℂ → ℂ := fun z ↦
      if i = 0 then (if j = 0 then z else 2 * (1 + z) / (1 + 2 * z))
      else if j = 1 then (z - 1) * (2 * (1 + z) / (1 + 2 * z))
      else 0
    have hH_an : AnalyticAt ℂ H 1 := by
      fin_cases i <;> fin_cases j
      · exact analyticAt_id
      · exact hH01_an
      · exact analyticAt_const
      · exact (analyticAt_id.sub analyticAt_const).mul hH01_an
    have hEq_ij :
        (fun z ↦ (z - (α : ℂ)) ^ k * (1 - B.laplaceMatrix P z)⁻¹ i j) =ᶠ[𝓝[≠] (α : ℂ)] H := by
      filter_upwards [self_mem_nhdsWithin, hinv_ev] with z hzne hz
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hzne
      rw [hz, show k = 1 from hk1, pow_one]
      fin_cases i <;> fin_cases j
      · simp [H, α, ← mul_assoc, mul_inv_cancel₀ hsub]
      · simp [H, α, ← mul_assoc, mul_inv_cancel₀ hsub]
      · simp [H, α]
      · simp [H, α]
    change resolventPoleMatrices (B.laplaceMatrix P) (α : ℂ) ⟨0, hk⟩ i j = A_res i j
    rw [resolventPoleMatrices_apply_eq_iteratedDeriv (B.analyticAt_laplaceMatrix hdom1)
      hdet0 hdet_ne hH_an hEq_ij ⟨0, hk⟩]
    have h0 : k - 1 - 0 = 0 := by omega
    rw [h0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    fin_cases i <;> fin_cases j <;> simp [H, A_res] <;> norm_num
  have hA3 : ∀ q : ℝ, 1 < q → q ≤ 2 → B.HasFiniteLqOffspringMoment P k q α :=
    fun q hq₁ hq₂ ↦ by
    rw [B.hasFiniteLqOffspringMoment_def]
    refine ⟨hq₁, hq₂, fun i j ↦ ?_⟩
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · exact lintegral_offspringWeighted_rpow_lt_top_of_isPoisson B
        (isPoissonRandomMeasure_ex31 μ_anc j) k hq₁ hq₂ one_pos
    · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · have h0 : ∀ ω : TreeOmega 2 Ex31Node, B.offspringWeightedENNReal k α [] 1 0 ω = 0 :=
          fun ω ↦ by
          rw [B.offspringWeightedENNReal_def]
          change ∫⁻ s in Set.Ici (0 : ℝ), _ ∂(ex31Process.offspringPointProcess [] 1 0 ω) = 0
          rw [ex31_offspringPointProcess_one_zero, Measure.restrict_zero, lintegral_zero_measure]
        have h0' : (fun ω : TreeOmega 2 Ex31Node ↦ (B.offspringWeightedENNReal k α [] 1 0 ω) ^ q) =
            fun _ ↦ 0 := funext fun ω ↦ by
          rw [h0 ω, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hq₁)]
        rw [h0', lintegral_zero]
        exact ENNReal.zero_lt_top
      · have hle : ∀ ω : TreeOmega 2 Ex31Node,
            B.offspringWeightedENNReal k α [] 1 1 ω ≤ 2 := fun ω ↦ by
          rw [B.offspringWeightedENNReal_def]
          change ∫⁻ s in Set.Ici (0 : ℝ),
              ENNReal.ofReal ((1 + s ^ (k - 1)) * Real.exp (-α * s))
              ∂(ex31Process.offspringPointProcess [] 1 1 ω) ≤ 2
          rw [ex31_offspringPointProcess_one_one]
          split_ifs with hb
          · have hnonneg : 0 ≤ max (ω.2 []).2.2.2 0 := le_max_right _ _
            have hmem : max (ω.2 []).2.2.2 0 ∈ Set.Ici (0 : ℝ) := hnonneg
            have hk1' : k - 1 = 0 := by omega
            rw [setLIntegral_dirac]
            simp only [hmem, ↓reduceIte, hk1', pow_zero]
            have hexp : Real.exp (-α * max (ω.2 []).2.2.2 0) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num [α]) hnonneg)
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          · simp
        have hpow : ∫⁻ ω, (B.offspringWeightedENNReal k α [] 1 1 ω) ^ q ∂P ≤ 2 ^ q := by
          calc ∫⁻ ω, (B.offspringWeightedENNReal k α [] 1 1 ω) ^ q ∂P
              ≤ ∫⁻ _ω, (2 : ℝ≥0∞) ^ q ∂P :=
                lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hle ω) (zero_lt_one.trans hq₁).le
            _ = 2 ^ q := by simp
        exact hpow.trans_lt (ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hq₁).le (by norm_num))
  have hconv : ∀ q : ℝ, 1 < q → q ≤ 2 →
      ∃ W_inf : TreeOmega 2 Ex31Node → Matrix (Fin k) (Fin 2) ℂ,
        MemLp W_inf (ENNReal.ofReal q) P ∧
        (∀ t : ℝ≥0, B.nermanMartingale (α : ℂ) A (t : ℝ) =ᵐ[P] P[W_inf | B.cmjFiltration t]) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ B.nermanMartingale (α : ℂ) A (n : ℝ) ω)
          atTop (𝓝 (W_inf ω))) ∧
        Tendsto (fun t : ℝ≥0 ↦
          ∫ ω, ‖B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω‖ ^ q ∂P) atTop (𝓝 0) := by
    intro q hq₁ hq₂
    have hθ_lt : α / q < (α : ℂ).re := by
      dsimp [α]
      exact (div_lt_one (zero_lt_one.trans hq₁)).mpr hq₁
    obtain ⟨W_inf, hmem, _, hclosed, hae, _, htend⟩ :=
      B.thm_martingale_convergence_Lq hLaw hA2 hdom1 hdet0 (hA3 q hq₁ hq₂) hθ_lt
    exact ⟨W_inf, hmem, hclosed, hae, htend⟩
  have hcome : ∀ t : ℝ≥0,
      B.nermanMartingale (α : ℂ) A (t : ℝ) =ᵐ[P] B.nermanComingSum (α : ℂ) A (t : ℝ) :=
    fun t ↦ B.nermanMartingale_ae_eq_nermanComingSum hLaw hA2 hdom1 A (t : ℝ)
  have hterm : ∀ (hk : 0 < k) (ω : TreeOmega 2 Ex31Node) (w : List ℕ) (j : Fin 2),
      (kroneckerRow (expMatrix k (α : ℂ) (-(B.birthTime w ω).toReal)) (B.nodeType w ω) *
        stackPoleMatrices A) ⟨0, hk⟩ j =
        if B.nodeType w ω = 0 then
          Complex.exp (-(B.birthTime w ω).toReal) * (if j = 0 then 1 else (4 : ℂ) / 3)
        else 0 := by
    intro hk ω w j
    rw [kroneckerRow_mul_apply, Finset.sum_eq_single ⟨0, hk⟩]
    · rw [expMatrix_apply_of_le _ _ (le_refl 0), Nat.sub_self, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one, stackPoleMatrices_apply, hA_eq hk]
      by_cases hτ : B.nodeType w ω = 0
      · dsimp [α]
        simp only [hτ, ↓reduceIte, A_res]
        fin_cases j <;> simp
      · have hτ1 : B.nodeType w ω = 1 := by omega
        simp only [hτ1, one_ne_zero, ↓reduceIte, A_res]
        fin_cases j <;> simp
    · intro m _ hm
      exfalso; apply hm; ext; have := m.2; omega
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hsum_come : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ (hk : 0 < k) (j : Fin 2),
      B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk⟩ j =
        ∑' w : List ℕ,
          {ω' : TreeOmega 2 Ex31Node |
            w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0}.indicator
            (fun ω' ↦
              Complex.exp (-(B.birthTime w ω').toReal) * (if j = 0 then 1 else (4 : ℂ) / 3))
            ω := by
    intro t
    filter_upwards [hcome t, B.ae_lintegral_offspringPointProcess_lt_top hLaw k hdom1,
      B.ae_finite_birthTime_le hLaw hA2 (t : ℝ)] with ω hW_eq hlint hfin
    intro hk j
    have hs := B.hasSum_nermanComingSum_of_finite (α : ℂ) A (t : ℝ) t.coe_nonneg ω hlint hfin
    let φ : Matrix (Fin k) (Fin 2) ℂ →+ ℂ := ⟨⟨fun M ↦ M ⟨0, hk⟩ j, rfl⟩, fun _ _ ↦ rfl⟩
    have hφ : ∀ M, φ M = M ⟨0, hk⟩ j := fun _ ↦ rfl
    have hcoord := hs.map φ
      (Continuous.matrix_elem (continuous_id : Continuous (fun M : Matrix (Fin k) (Fin 2) ℂ ↦ M))
        ⟨0, hk⟩ j)
    change φ (B.nermanMartingale (α : ℂ) A (t : ℝ) ω) = _
    rw [hW_eq, ← hcoord.tsum_eq]
    refine tsum_congr fun w ↦ ?_
    dsimp only [Function.comp_def]
    by_cases hc : w ∈ B.comingGeneration (t : ℝ) ω
    · have hmem : ω ∈ {ω' : TreeOmega 2 Ex31Node | w ∈ B.comingGeneration (t : ℝ) ω'} := hc
      rw [Set.indicator_of_mem hmem, hφ]
      by_cases hτ : B.nodeType w ω = 0
      · have hmem' : ω ∈ {ω' : TreeOmega 2 Ex31Node |
            w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0} := ⟨hc, hτ⟩
        rw [Set.indicator_of_mem hmem', hterm hk ω w j]
        simp only [hτ, ↓reduceIte]
      · have hnot' : ω ∉ {ω' : TreeOmega 2 Ex31Node |
            w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0} := fun h ↦ hτ h.2
        rw [Set.indicator_of_notMem hnot', hterm hk ω w j]
        simp only [hτ, ↓reduceIte]
    · have hnot : ω ∉ {ω' : TreeOmega 2 Ex31Node | w ∈ B.comingGeneration (t : ℝ) ω'} := hc
      have hnot' : ω ∉ {ω' : TreeOmega 2 Ex31Node |
            w ∈ B.comingGeneration (t : ℝ) ω' ∧ B.nodeType w ω' = 0} := fun h ↦ hc h.1
      rw [Set.indicator_of_notMem hnot, map_zero, Set.indicator_of_notMem hnot']
  have hcond : ∀ t : ℝ≥0, P[B.nermanMartingale (α : ℂ) A (t : ℝ) | B.ancestorSigma] =ᵐ[P]
      fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
        stackPoleMatrices A :=
    fun t ↦ B.condExp_nermanMartingale_ancestorSigma hLaw hA2 hdom1 hdet0 t
  exact ⟨hLaw, hA1, hA2, hdom1, hdet0, hk1, htend_res, hA_eq, hA3, hconv, hcome, hterm, hsum_come,
    hcond⟩

/-- **Example 3.1 (`arXiv:2507.21887v1`, lines 843–844 & 877–879)**:
When started from type `1` (`paper type 2`, `μ_anc = Measure.dirac (1 : Fin 2)`), every alive
generation-$n$ individual is `List.replicate n 0` of type `1`, the survival probability at
generation `n + 1` is at most `(1 / 2) ^ (n + 1)` so `P ex31Process.survivalSet = 0`, and
whenever $\tau(\varnothing) = 1$ (hence $P$-a.s.) we have $W_t(1) = 0$ identically for all
$t \in \mathbb{R}$ under `nermanMartingale`, `nermanComingSum`, and `nermanInnovationSum`. -/
theorem example_3_1_type2_extinction_and_trivial_martingale :
    let B := ex31Process
    let P := ex31Measure (Measure.dirac (1 : Fin 2))
    let A := resolventPoleMatrices (B.laplaceMatrix P) 1
    (∀ n : ℕ, P {ω : TreeOmega 2 Ex31Node | (B.genSet (n + 1) ω).Nonempty} ≤
      (1 / 2 : ℝ≥0∞) ^ (n + 1)) ∧
    P B.survivalSet = 0 ∧
    (∀ ω : TreeOmega 2 Ex31Node, ω.1 = 1 → ∀ t : ℝ,
      B.nermanMartingale 1 A t ω = 0 ∧
      B.nermanComingSum 1 A t ω = 0 ∧
      B.nermanInnovationSum 1 A t ω = 0) ∧
    (∀ t : ℝ,
      B.nermanMartingale 1 A t =ᵐ[P] 0 ∧
      B.nermanComingSum 1 A t =ᵐ[P] 0 ∧
      B.nermanInnovationSum 1 A t =ᵐ[P] 0) := by
  let B := ex31Process
  let P := ex31Measure (Measure.dirac (1 : Fin 2))
  let A := resolventPoleMatrices (B.laplaceMatrix P) 1
  let k := resolventPoleOrder (B.laplaceMatrix P) 1
  obtain ⟨_, _, _, _, _, hk1, _, hA_eq, _, _, _, _, _, _⟩ :=
    example_3_1_analysis (Measure.dirac (1 : Fin 2))
  have hk1' : k = 1 := by simpa [k] using hk1
  have hk_pos : 0 < k := by omega
  have hnode1 : ∀ ω : TreeOmega 2 Ex31Node, ω.1 = 1 → ∀ u : List ℕ, B.nodeType u ω = 1 := by
    intro ω hω1 u
    induction u using List.reverseRecOn with
    | nil =>
      rw [B.nodeType_nil, ex31Process_ancestorType]
      exact hω1
    | append_singleton v c ih =>
      rw [B.nodeType_snoc, ih, ex31Process_childType]
      rfl
  have hgen1 : ∀ (n : ℕ) (ω : TreeOmega 2 Ex31Node), ω.1 = 1 →
      ∀ u ∈ B.genSet n ω,
        u = List.replicate n 0 ∧ ∀ m < n, (ω.2 (List.replicate m 0)).2.2.1 = true := by
    intro n ω hω1
    induction n with
    | zero =>
      intro u hu
      rw [B.genSet_zero] at hu
      exact ⟨by simpa using hu, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
    | succ n ih =>
      intro u hu
      rw [B.genSet_succ] at hu
      rcases hu with ⟨v, hv, c, rfl, hdel⟩
      obtain ⟨rfl, hm⟩ := ih v hv
      rw [MultitypeBranchingProcess.actualDelay_def, hnode1 ω hω1 _, ex31Process_birthDelay] at hdel
      dsimp [ex31Delay] at hdel
      by_cases hcond : c = 0 ∧ (ω.2 (List.replicate n 0)).2.2.1 = true
      · have hrep : ∀ m : ℕ, List.replicate m 0 ++ [0] = List.replicate (m + 1) 0 := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ihm => rw [List.replicate_succ, List.cons_append, ihm, ← List.replicate_succ]
        refine ⟨by rw [hcond.1, hrep n], fun m hm' ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
        · exact hm m hlt
        · exact hcond.2
      · simp [hcond] at hdel
  have hP_ne1 : P {ω : TreeOmega 2 Ex31Node | ω.1 ≠ 1} = 0 := by
    have hset : {ω : TreeOmega 2 Ex31Node | ω.1 ≠ 1} = ({1}ᶜ : Set (Fin 2)) ×ˢ Set.univ := by
      ext ⟨a, b⟩; simp
    dsimp [P]
    rw [hset, ex31Measure_eq, treeMeasure_def, Measure.prod_prod]
    simp
  have hB_true : ex31BernoulliLaw {true} = (1 / 2 : ℝ≥0∞) := by
    rw [ex31BernoulliLaw, bernoulliMeasure_apply _ (measurableSet_singleton true)]
    simp only [Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hprob_gen : ∀ n : ℕ, P {ω : TreeOmega 2 Ex31Node | (B.genSet (n + 1) ω).Nonempty} ≤
      (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
    intro n
    let s : Finset (List ℕ) := (Finset.range (n + 1)).image fun m ↦ List.replicate m 0
    let C : Set Ex31Node := {x : Ex31Node | x.2.2.1 = true}
    have hs_card : s.card = n + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using congrArg List.length h),
        Finset.card_range]
    have hC_meas : MeasurableSet C :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton true)
    have hC_prob : ex31NodeLaw C = (1 / 2 : ℝ≥0∞) := by
      have hC_eq : C = Set.univ ×ˢ (Set.univ ×ˢ ({true} ×ˢ Set.univ)) := by
        ext x; simp [C]
      rw [hC_eq, ex31NodeLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
      simp [hB_true]
    have hP_cyl : P (Set.univ ×ˢ Set.pi (↑s) fun _ ↦ C) = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
      dsimp [P]
      rw [ex31Measure_eq, treeMeasure_def, Measure.prod_prod,
        Measure.infinitePi_pi (μ := fun _ : List ℕ ↦ ex31NodeLaw) fun _ _ ↦ hC_meas,
        Finset.prod_const, hs_card, hC_prob]
      simp
    have hsub : {ω : TreeOmega 2 Ex31Node | (B.genSet (n + 1) ω).Nonempty} ⊆
        (Set.univ ×ˢ Set.pi (↑s) fun _ ↦ C) ∪ {ω : TreeOmega 2 Ex31Node | ω.1 ≠ 1} := by
      intro ω hne
      by_cases hω1 : ω.1 = 1
      · refine Or.inl ⟨Set.mem_univ _, fun v hv ↦ ?_⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨m, hm, rfl⟩
        rcases hne with ⟨u, hu⟩
        exact (hgen1 (n + 1) ω hω1 u hu).2 m (Finset.mem_range.mp hm)
      · exact Or.inr hω1
    calc P {ω : TreeOmega 2 Ex31Node | (B.genSet (n + 1) ω).Nonempty}
        ≤ P ((Set.univ ×ˢ Set.pi (↑s) fun _ ↦ C) ∪ {ω : TreeOmega 2 Ex31Node | ω.1 ≠ 1}) :=
          measure_mono hsub
      _ ≤ P (Set.univ ×ˢ Set.pi (↑s) fun _ ↦ C) + P {ω : TreeOmega 2 Ex31Node | ω.1 ≠ 1} :=
          measure_union_le _ _
      _ = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by rw [hP_cyl, hP_ne1, add_zero]
  have hsurv : P B.survivalSet = 0 := by
    have hle : ∀ n : ℕ, P B.survivalSet ≤ (1 / 2 : ℝ≥0∞) ^ (n + 1) := fun n ↦ by
      rw [B.survivalSet_def]
      exact (measure_mono (Set.iInter_subset _ n)).trans (hprob_gen n)
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)) atTop (𝓝 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp (tendsto_add_atTop_nat 1)
    exact le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hle))
  have hA1_row : ∀ (m : Fin k) (b : Fin 2), A m 1 b = 0 := fun m b ↦ by
    have hm : m = ⟨0, hk_pos⟩ := by ext; have := m.2; omega
    have hA0 : A ⟨0, hk_pos⟩ = Matrix.of ![![1, (4 : ℂ) / 3], ![0, 0]] := by
      simpa [A] using hA_eq hk_pos
    rw [hm, hA0]
    fin_cases b <;> simp
  have hK_stack : ∀ (ω : TreeOmega 2 Ex31Node), ω.1 = 1 →
      ∀ (M : Matrix (Fin k) (Fin k) ℂ) (u : List ℕ),
        kroneckerRow M (B.nodeType u ω) * stackPoleMatrices A = 0 := fun ω hω1 M u ↦ by
    ext r b
    rw [kroneckerRow_mul_apply, hnode1 ω hω1 u, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [stackPoleMatrices_apply, hA1_row m b, mul_zero]
  have hK_node : ∀ (ω : TreeOmega 2 Ex31Node), ω.1 = 1 →
      ∀ (M : Matrix (Fin k) (Fin k) ℂ) (x : ℝ) (S : Set ℝ) (u : List ℕ),
        kroneckerRow M (B.nodeType u ω) *
          (B.nodeExpIntegral k 1 x S u ω * stackPoleMatrices A) = 0 := fun ω hω1 M x S u ↦ by
    ext r b
    rw [← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · have hrow : (kroneckerRow M (B.nodeType u ω) * B.nodeExpIntegral k 1 x S u ω) r (m, 0) =
          0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · rw [kroneckerRow_apply, hnode1 ω hω1 u]
          simp
        · dsimp [B]
          rw [MultitypeBranchingProcess.nodeExpIntegral_apply, ex31_offspringPointProcess_one_zero]
          simp
      rw [hrow, zero_mul]
    · rw [stackPoleMatrices_apply, hA1_row m b, mul_zero]
  have hpt : ∀ ω : TreeOmega 2 Ex31Node, ω.1 = 1 → ∀ t : ℝ,
      B.nermanMartingale 1 A t ω = 0 ∧
      B.nermanComingSum 1 A t ω = 0 ∧
      B.nermanInnovationSum 1 A t ω = 0 := fun ω hω1 t ↦ by
    refine ⟨?_, ?_, ?_⟩
    · rw [B.nermanMartingale_def]
      by_cases ht : 0 ≤ t
      · simp only [ht, ↓reduceIte]
        have hfn0 : (fun u : List ℕ ↦
            {ω' : TreeOmega 2 Ex31Node | u ∈ B.familyTree ω'}.indicator
              (fun ω' ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω') *
                B.characteristicPhi 1 A u (t - (B.birthTime u ω').toReal) ω') ω) = fun _ ↦ 0 :=
          funext fun u ↦ by
            by_cases hfam : u ∈ B.familyTree ω
            · have hmem : ω ∈ {ω' : TreeOmega 2 Ex31Node | u ∈ B.familyTree ω'} := hfam
              rw [Set.indicator_of_mem hmem, B.characteristicPhi_def]
              by_cases hsub : 0 ≤ t - (B.birthTime u ω).toReal
              · simp only [hsub, ↓reduceIte]
                exact hK_node ω hω1 1 _ _ u
              · simp only [hsub, ↓reduceIte, Matrix.mul_zero]
            · have hnot : ω ∉ {ω' : TreeOmega 2 Ex31Node | u ∈ B.familyTree ω'} := hfam
              rw [Set.indicator_of_notMem hnot]
        rw [hfn0, tsum_zero, Matrix.mul_zero]
      · simp [ht]
    · rw [B.nermanComingSum_def]
      by_cases ht : 0 ≤ t
      · simp only [ht, ↓reduceIte]
        have hfn0 : (fun u : List ℕ ↦
            {ω' : TreeOmega 2 Ex31Node | u ∈ B.comingGeneration t ω'}.indicator
              (fun ω' ↦ kroneckerRow (expMatrix k 1 (-(B.birthTime u ω').toReal))
                (B.nodeType u ω') * stackPoleMatrices A) ω) = fun _ ↦ 0 :=
          funext fun u ↦ by
            by_cases hcome : u ∈ B.comingGeneration t ω
            · have hmem : ω ∈ {ω' : TreeOmega 2 Ex31Node | u ∈ B.comingGeneration t ω'} := hcome
              rw [Set.indicator_of_mem hmem, hK_stack ω hω1 _ u]
            · have hnot : ω ∉ {ω' : TreeOmega 2 Ex31Node | u ∈ B.comingGeneration t ω'} := hcome
              rw [Set.indicator_of_notMem hnot]
        rw [hfn0, tsum_zero]
      · simp [ht]
    · rw [B.nermanInnovationSum_def]
      by_cases ht : 0 ≤ t
      · simp only [ht, ↓reduceIte]
        have hinit : kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
            stackPoleMatrices A = 0 := by
          rw [← B.nodeType_nil ω]
          exact hK_stack ω hω1 1 []
        have hfn0 : (fun u : List ℕ ↦
            {ω' : TreeOmega 2 Ex31Node |
              u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
              (fun ω' ↦ kroneckerRow (expMatrix k 1 (-(B.birthTime u ω').toReal))
                (B.nodeType u ω') * B.reprodY 1 A u ω') ω) = fun _ ↦ 0 :=
          funext fun u ↦ by
            by_cases hmem : ω ∈ {ω' : TreeOmega 2 Ex31Node |
                u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}
            · rw [Set.indicator_of_mem hmem, B.reprodY_def, Matrix.mul_sub, B.reprodZ_def,
                hK_node ω hω1 _ 0 (Set.Ici 0) u, hK_stack ω hω1 _ u, sub_zero]
            · rw [Set.indicator_of_notMem hmem]
        rw [hinit, hfn0, tsum_zero, zero_add]
      · simp [ht]
  have hae1 : ∀ᵐ ω ∂P, ω.1 = 1 := by
    rw [ae_iff]
    exact hP_ne1
  refine ⟨hprob_gen, hsurv, hpt, fun t ↦ ⟨?_, ?_, ?_⟩⟩
  · filter_upwards [hae1] with ω hω1; exact (hpt ω hω1 t).1
  · filter_upwards [hae1] with ω hω1; exact (hpt ω hω1 t).2.1
  · filter_upwards [hae1] with ω hω1; exact (hpt ω hω1 t).2.2

end Papers.arxiv_2507_21887
