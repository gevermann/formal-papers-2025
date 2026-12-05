module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2511_07650.DensityLaws
public import Papers.arxiv_2511_07650.FiniteBufferQueue
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.LeftRightLim
import Papers.arxiv_2511_07650.EmpiricalSurvival
import Papers.arxiv_2511_07650.FiniteBufferAdaptedness
import Papers.arxiv_2511_07650.FiniteBufferArrivalIntegrals
import Papers.arxiv_2511_07650.FiniteBufferArrivalMartingale
import Papers.arxiv_2511_07650.FiniteBufferDecomposition
import Papers.arxiv_2511_07650.FiniteBufferDepUniform
import Papers.arxiv_2511_07650.FiniteBufferMeasurability
import Papers.arxiv_2511_07650.FiniteBufferPrefix
import Papers.arxiv_2511_07650.FiniteBufferSubseqHelpers
import Papers.arxiv_2511_07650.PointProcessQueue
import Papers.arxiv_2511_07650.Volterra
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Finite-Buffer Loss Queue Subsequential Fluid Limits

Formalizes the Section 4 and Section 5.2.2 subsequential fluid limits for the finite-buffer FIFO
$M_t/G/\text{cap}_n/(\text{cap}_n + \text{buf}_n)$ loss queue (`arXiv:2511.07650v2`):

- General `(c, β)`-scaled subsequential fluid limit (`finiteBuffer_subseq_fluidLimit_of_cap_gen`).
- Assumption 4.2 `(c, β)`-scaled specialization (`finiteBuffer_subseq_fluidLimit_of_cap`) and
  Proposition 4.2 `\label{prop:weaklimitsinif}` (`finiteBuffer_subseq_fluidLimit`).
- Empty-start `(c, β)`-scaled specialization (`finiteBuffer_subseq_fluidLimit_of_cap_empty`) and
  Proposition 4.1 `\label{prop:weaklimits}` (`finiteBuffer_subseq_fluidLimit_empty`).

## Main declarations

- `Papers.arxiv_2511_07650.finiteBuffer_subseq_fluidLimit_of_cap_gen`
- `Papers.arxiv_2511_07650.finiteBuffer_subseq_fluidLimit_of_cap`
- `Papers.arxiv_2511_07650.finiteBuffer_subseq_fluidLimit`
- `Papers.arxiv_2511_07650.finiteBuffer_subseq_fluidLimit_of_cap_empty`
- `Papers.arxiv_2511_07650.finiteBuffer_subseq_fluidLimit_empty`

## Source correspondence

- `queue_loss_v2.tex` (`arXiv:2511.07650v2`):
  - Proposition 4.1 (`\label{prop:weaklimits}`): `finiteBuffer_subseq_fluidLimit_empty`
  - Proposition 4.2 (`\label{prop:weaklimitsinif}`): `finiteBuffer_subseq_fluidLimit`
  - Section 5.2.2: `finiteBuffer_subseq_fluidLimit_of_cap_empty`,
    `finiteBuffer_subseq_fluidLimit_of_cap`, `finiteBuffer_subseq_fluidLimit_of_cap_gen`

-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section Helpers

private lemma ae_pos_of_measure_Iic_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ} (hF0 : F (Iic 0) = 0) {X : Ω → ℝ} (hX_m : Measurable X)
    (hX : HasLaw X F P) : ∀ᵐ ω ∂P, 0 < X ω := by
  have h0 : P {ω | X ω ≤ 0} = 0 := by
    change P (X ⁻¹' Iic 0) = 0
    rw [← Measure.map_apply hX_m measurableSet_Iic, hX.map_eq]; exact hF0
  rw [ae_iff]; simpa [not_lt] using h0

private lemma ae_pos_of_hasDensityOnPos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {X : Ω → ℝ} (hX_m : Measurable X) (hX : HasLaw X G P) : ∀ᵐ ω ∂P, 0 < X ω := by
  have hr : G.real (Iic 0) = 0 := by rw [hG.measureReal_Iic_eq 0]; simp
  have hG0 : G (Iic 0) = 0 := by
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top G (Iic 0)] using hr
  exact ae_pos_of_measure_Iic_zero hG0 hX_m hX

private lemma ae_poisson_count_div_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : ∀ S ≥ 0, IntegrableOn lam (Ioc 0 S) volume) {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) / n)
      atTop (𝓝 (∫ u in Ioc 0 T, lam u)) := by
  let Λ : ℕ → Measure ℝ := fun n ↦ volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))
  let ΛT : ℝ := ∫ u in Ioc 0 T, lam u
  have hΛT_nn : 0 ≤ ΛT := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hlam_nn _
  have hΛ_fin (n : ℕ) : Λ n (Ioc 0 T) < ∞ := by
    rw [withDensity_apply _ measurableSet_Ioc]
    have heq : (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)) = fun u ↦ ‖(n : ℝ) * lam u‖ₑ := by
      ext u; rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hlam_nn u))]
    exact heq ▸ ((hlam_int T hT).const_mul (n : ℝ)).2
  have h0 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) / n - ΛT)
      atTop (𝓝 0) := by
    refine tendsto_zero_ae_of_integral_pow_four_le (C := 3 * ΛT ^ 2 + ΛT)
      (fun n ↦ (((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
        (Nat.measurable_floor.comp ((measurable_measure_real measurableSet_Ioc).comp
          (hA_prm n).measurable))).div_const (n : ℝ)).sub_const ΛT)
      fun n hn ↦ ?_
    let r_n : ℝ≥0 := (Λ n (Ioc 0 T)).toNNReal
    have hr_eq : (r_n : ℝ) = (n : ℝ) * ΛT := by
      change (Λ n).real (Ioc 0 T) = (n : ℝ) * ΛT
      rw [measureReal_def, withDensity_apply _ measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal ((hlam_int T hT).const_mul n)
          (ae_of_all _ fun u ↦ mul_nonneg (Nat.cast_nonneg n) (hlam_nn u)),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
          fun u _ ↦ mul_nonneg (Nat.cast_nonneg n) (hlam_nn u)), integral_const_mul]
    have hlaw_cast : HasLaw (fun ω ↦ (⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ)) Po(ℝ, r_n) P := by
      have hlaw0 : HasLaw (fun ω ↦ ⌊(A n ω).real (Ioc 0 T)⌋₊) (poissonMeasure r_n) P := by
        convert (hA_prm n).hasLaw_natFloor measurableSet_Ioc (hΛ_fin n) using 2 with ω
        rw [measureReal_def, floor_toReal_eq_floor_toNNReal]
      exact (hasLaw_map (P := poissonMeasure r_n)
        (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).comp hlaw0
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hfun_eq : (fun ω ↦ |(⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) / n - ΛT| ^ (4 : ℕ)) =
        (fun x : ℝ ↦ (x - r_n) ^ 4 / (n : ℝ) ^ 4) ∘
          fun ω ↦ (⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) := by
      ext ω; dsimp only [Function.comp_apply]
      have h1 : (⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) / n - ΛT =
          ((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n) / n := by rw [hr_eq]; field_simp
      have h4 : |((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n)| ^ (4 : ℕ) =
          ((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n) ^ 4 := by
        have hsq := sq_abs ((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n)
        calc |((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n)| ^ (4 : ℕ)
            = (|((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n)| ^ 2) ^ 2 := by ring
          _ = (((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n) ^ 2) ^ 2 := by rw [hsq]
          _ = ((⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) - r_n) ^ 4 := by ring
      rw [h1, abs_div, abs_of_pos hn_pos, div_pow, h4]
    have hpo_int : Integrable (fun x : ℝ ↦ (x - r_n) ^ 4 / (n : ℝ) ^ 4) Po(ℝ, r_n) := by
      have hk (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) Po(ℝ, r_n) := by
        have h_nat : Integrable (fun m : ℕ ↦ (m : ℝ) ^ k) (poissonMeasure r_n) := by
          simpa [Real.rpow_natCast] using
            TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r_n
              (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr h_nat
      have hex : (fun x : ℝ ↦ (x - r_n) ^ 4) = fun x ↦
          ((x ^ 4 - 4 * (r_n : ℝ) * x ^ 3) + 6 * (r_n : ℝ) ^ 2 * x ^ 2) -
            4 * (r_n : ℝ) ^ 3 * x ^ 1 + (r_n : ℝ) ^ 4 := by ext x; ring
      have hp4 : Integrable (fun x : ℝ ↦ (x - r_n) ^ 4) Po(ℝ, r_n) := by
        rw [hex]
        exact ((((hk 4).sub ((hk 3).const_mul _)).add ((hk 2).const_mul _)).sub
          ((hk 1).const_mul _)).add (integrable_const _)
      exact hp4.div_const _
    rw [hfun_eq]; refine ⟨hlaw_cast.integrable_comp hpo_int, ?_⟩
    have hcomp := hlaw_cast.integral_comp (f := fun x : ℝ ↦ (x - r_n) ^ 4 / (n : ℝ) ^ 4)
      (((measurable_id.sub_const _).pow_const 4).div_const _).aestronglyMeasurable
    rw [hcomp, integral_div, integral_sub_mean_pow_four_poissonMeasure, hr_eq]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hle_num : 3 * ((n : ℝ) * ΛT) ^ 2 + (n : ℝ) * ΛT ≤ (3 * ΛT ^ 2 + ΛT) * (n : ℝ) ^ 2 := by
      have : (n : ℝ) * ΛT ≤ (n : ℝ) ^ 2 * ΛT := mul_le_mul_of_nonneg_right (by nlinarith) hΛT_nn
      nlinarith
    calc (3 * ((n : ℝ) * ΛT) ^ 2 + (n : ℝ) * ΛT) / (n : ℝ) ^ 4
        ≤ ((3 * ΛT ^ 2 + ΛT) * (n : ℝ) ^ 2) / (n : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right hle_num (by positivity)
      _ = (3 * ΛT ^ 2 + ΛT) / (n : ℝ) ^ 2 := by field_simp
  exact h0.mono fun _ h ↦ by simpa using h.add_const ΛT

private lemma helly_subseq_Icc {T C : ℝ} {f : ℕ → ℝ → ℝ}
    (hmono : ∀ n, MonotoneOn (f n) (Icc 0 T)) (hmaps : ∀ n, MapsTo (f n) (Icc 0 T) (Icc 0 C)) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ MonotoneOn g (Icc 0 T) ∧
      MapsTo g (Icc 0 T) (Icc 0 C) ∧
      ∀ x ∈ Icc 0 T, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) :=
  MonotoneOn.exists_subseq_tendsto_Icc_of_mapsTo hmono hmaps

private lemma tendstoUniformlyOn_subseq {α β : Type*} [UniformSpace β] {F : ℕ → α → β}
    {L : α → β} {s : Set α} (h : TendstoUniformlyOn F L atTop s) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) : TendstoUniformlyOn (fun k ↦ F (r k)) L atTop s :=
  fun _ hu ↦ hr.eventually (h _ hu)

private lemma countP_range_cast_eq_sum (N : ℕ) (p : ℕ → Bool) :
    (((List.range N).countP p : ℕ) : ℝ) = ∑ r ∈ Finset.range N, if p r then (1 : ℝ) else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
      Finset.sum_range_succ, Nat.cast_add, ih]
    cases p N <;> simp

private lemma countP_compl_add (N : ℕ) (p q : ℕ → Bool) (h : ∀ r, p r = !q r) :
    (List.range N).countP p + (List.range N).countP q = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    have hN := h N; cases hqN : q N <;> simp [hN, hqN] <;> omega

private lemma iIndepFun_comp_measurePreserving {Ω₁ Ω₂ ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {mβ : ∀ i, MeasurableSpace (β i)}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {π : Ω₁ → Ω₂} (hπ : MeasurePreserving π P₁ P₂)
    {X : ∀ i, Ω₂ → β i} (hX_m : ∀ i, Measurable (X i)) (hX : iIndepFun X P₂) :
    iIndepFun (fun i ω ↦ X i (π ω)) P₁ := by
  classical
  rw [iIndepFun_iff] at hX ⊢
  intro s f hf
  choose g hg_m hg_eq using fun i (hi : i ∈ s) ↦ hf i hi
  let f₂ : ι → Set Ω₂ := fun i ↦ if hi : i ∈ s then X i ⁻¹' g i hi else univ
  have hf₂_eq {i} (hi : i ∈ s) : f₂ i = X i ⁻¹' g i hi := by
    dsimp only [f₂]; split_ifs; rfl
  have hf₂ : ∀ i ∈ s, MeasurableSet[(mβ i).comap (X i)] (f₂ i) := fun i hi ↦ by
    rw [hf₂_eq hi]; exact ⟨g i hi, hg_m i hi, rfl⟩
  have hpre : ∀ i ∈ s, f i = π ⁻¹' f₂ i := fun i hi ↦ by
    rw [hf₂_eq hi, ← hg_eq i hi]; rfl
  have hinter : (⋂ i ∈ s, f i) = π ⁻¹' (⋂ i ∈ s, f₂ i) := by
    ext ω; simp only [mem_iInter, mem_preimage]
    exact forall₂_congr fun i hi ↦ by rw [hpre i hi]; rfl
  have hm_inter : MeasurableSet (⋂ i ∈ s, f₂ i) :=
    MeasurableSet.biInter s.countable_toSet fun i hi ↦ by
      rw [hf₂_eq hi]; exact (hX_m i) (hg_m i hi)
  rw [hinter, hπ.measure_preimage hm_inter.nullMeasurableSet, hX s hf₂]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hpre i hi, hπ.measure_preimage ?_]
  rw [hf₂_eq hi]; exact ((hX_m i) (hg_m i hi)).nullMeasurableSet

private lemma indepFun_prod_snd_fst {Ω Γ α β δ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ] {P : Measure Ω} {Q : Measure Γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X₁ : Ω → α} {X₂ : Ω → β} {Y : Γ → δ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY : Measurable Y) (hInd : IndepFun X₁ X₂ P) :
    IndepFun (fun p : Ω × Γ ↦ (Y p.2, X₁ p.1)) (fun p ↦ X₂ p.1) (P.prod Q) := by
  rw [IndepFun_iff]
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  let A₁ : Set (Ω × Γ) := (fun p : Ω × Γ ↦ (Y p.2, X₁ p.1)) ⁻¹' s
  let A₂ : Set (Ω × Γ) := (fun p : Ω × Γ ↦ X₂ p.1) ⁻¹' t
  have hA₁_m : MeasurableSet A₁ := ((hY.comp measurable_snd).prodMk (hX₁.comp measurable_fst)) hs
  have hA₂_m : MeasurableSet A₂ := (hX₂.comp measurable_fst) ht
  change (P.prod Q) (A₁ ∩ A₂) = (P.prod Q) A₁ * (P.prod Q) A₂
  rw [Measure.prod_apply_symm (hA₁_m.inter hA₂_m), Measure.prod_apply_symm hA₁_m]
  have hsec (y : Γ) : P ((fun x ↦ (x, y)) ⁻¹' (A₁ ∩ A₂)) =
      P ((fun x ↦ (x, y)) ⁻¹' A₁) * P (X₂ ⁻¹' t) := by
    have h1 : MeasurableSet[MeasurableSpace.comap X₁ inferInstance] ((fun x ↦ (x, y)) ⁻¹' A₁) :=
      ⟨Prod.mk (Y y) ⁻¹' s, hs.preimage (measurable_const.prodMk measurable_id), rfl⟩
    have h2 : MeasurableSet[MeasurableSpace.comap X₂ inferInstance] (X₂ ⁻¹' t) := ⟨t, ht, rfl⟩
    exact hInd.meas_inter h1 h2
  have hA₂_eq : A₂ = (X₂ ⁻¹' t) ×ˢ univ := by ext ⟨_, _⟩; simp [A₂]
  have hA₂_meas : (P.prod Q) A₂ = P (X₂ ⁻¹' t) := by
    rw [hA₂_eq, Measure.prod_prod, measure_univ, mul_one]
  simp_rw [hsec, lintegral_mul_const' (P (X₂ ⁻¹' t)) _ (measure_ne_top P _), hA₂_meas]

private lemma fbRunSteps_zero_N0_eq (cap buf : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) (k : ℕ) :
    fbRunSteps cap buf 0 V0srv V0buf μ V strict bound k =
      fbRunSteps cap buf 0 V0srv (fun _ ↦ 0) μ V strict bound k ∧
    ∀ c ∈ (fbRunSteps cap buf 0 V0srv (fun _ ↦ 0) μ V strict bound k).waiting,
      ∃ i, c = .arr i := by
  induction k with
  | zero =>
    refine ⟨rfl, fun c hc ↦ ?_⟩
    simp [fbRunSteps_zero, fbInitState_def] at hc
  | succ k ih =>
    rcases ih with ⟨heq, hwait⟩
    rw [fbRunSteps_succ, fbRunSteps_succ, heq]
    set st := fbRunSteps cap buf 0 V0srv (fun _ ↦ 0) μ V strict bound k
    have hdep (d : ℝ) (kind : ActiveKind) (rest : List (ℝ × ActiveKind)) :
        fbDoDeparture V0buf V st d kind rest = fbDoDeparture (fun _ ↦ 0) V st d kind rest ∧
        ∀ c ∈ (fbDoDeparture (fun _ ↦ 0) V st d kind rest).waiting, ∃ i, c = .arr i := by
      cases hst : st.waiting with
      | nil =>
        rw [fbDoDeparture_nil _ _ _ _ _ _ hst, fbDoDeparture_nil _ _ _ _ _ _ hst]
        exact ⟨rfl, fun c hc ↦ by simp [hst] at hc⟩
      | cons c cs =>
        obtain ⟨i, rfl⟩ := hwait c (by simp [hst])
        rw [fbDoDeparture_cons _ _ _ _ _ _ _ _ hst, fbDoDeparture_cons _ _ _ _ _ _ _ _ hst]
        simp only [custSvc_arr, true_and]
        exact fun c' hc' ↦ hwait c' (by simp [hst, hc'])
    have harr (ta : ℝ) :
        ∀ c ∈ (fbDoArrival cap buf V st ta).waiting, ∃ i, c = .arr i := by
      intro c hc; simp only [fbDoArrival_def] at hc
      split_ifs at hc
      · exact hwait c hc
      · simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl; exacts [hwait c hc, ⟨st.nextArr, rfl⟩]
      · exact hwait c hc
    simp only [fbStepUntil_def]
    cases extractMinEntry st.active with
    | none =>
      cases countingJumpTime μ st.nextArr with
      | top => simp only [↓reduceIte]; exact ⟨trivial, hwait⟩
      | coe x =>
        simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal]
        split_ifs
        · exact ⟨trivial, harr _⟩
        · exact ⟨trivial, hwait⟩
    | some p =>
      rcases p with ⟨m, rest⟩
      cases countingJumpTime μ st.nextArr with
      | top =>
        simp only [↓reduceIte]
        split_ifs
        · exact hdep m.1 m.2 rest
        · exact ⟨rfl, hwait⟩
      | coe x =>
        simp only [ENNReal.coe_ne_top, ↓reduceIte, ENNReal.coe_toReal]
        split_ifs
        · exact hdep m.1 m.2 rest
        · exact ⟨rfl, hwait⟩
        · exact ⟨rfl, harr _⟩
        · exact ⟨rfl, hwait⟩

private lemma fbCounts_zero_N0_indep_V0buf (cap buf : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    fbSrvCount cap buf 0 V0srv V0buf μ V t = fbSrvCount cap buf 0 V0srv (fun _ ↦ 0) μ V t ∧
    fbBufCount cap buf 0 V0srv V0buf μ V t = fbBufCount cap buf 0 V0srv (fun _ ↦ 0) μ V t ∧
    fbDepCount cap buf 0 V0srv V0buf μ V t = fbDepCount cap buf 0 V0srv (fun _ ↦ 0) μ V t ∧
    fbPromCount cap buf 0 V0srv V0buf μ V t = fbPromCount cap buf 0 V0srv (fun _ ↦ 0) μ V t ∧
    fbSrvLeftCount cap buf 0 V0srv V0buf μ V t =
      fbSrvLeftCount cap buf 0 V0srv (fun _ ↦ 0) μ V t ∧
    fbBufLeftCount cap buf 0 V0srv V0buf μ V t =
      fbBufLeftCount cap buf 0 V0srv (fun _ ↦ 0) μ V t := by
  have hat : fbStateAt cap buf 0 V0srv V0buf μ V t =
      fbStateAt cap buf 0 V0srv (fun _ ↦ 0) μ V t :=
    (fbRunSteps_zero_N0_eq cap buf V0srv V0buf μ V false t (fbFuel 0 μ t)).1
  have hlt : fbStateLt cap buf 0 V0srv V0buf μ V t =
      fbStateLt cap buf 0 V0srv (fun _ ↦ 0) μ V t :=
    (fbRunSteps_zero_N0_eq cap buf V0srv V0buf μ V true t (fbFuel 0 μ t)).1
  simp only [fbSrvCount_def, fbBufCount_def, fbDepCount_def, fbPromCount_def,
    fbSrvLeftCount_def, fbBufLeftCount_def, hat, hlt, and_self]

private lemma fbPromCount_le_N0_add_arrival {cap buf N0 : ℕ} (hN0 : N0 ≤ cap + buf)
    (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ} (hint : (μ.restrict (Ioi 0)).IsIntegerValued)
    (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞) (V : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    fbPromCount cap buf N0 V0srv V0buf μ V T ≤ N0 + ⌊μ.real (Ioc 0 T)⌋₊ := by
  have hinv := fbRunSteps_inv (cap := cap) (buf := buf) hN0 V0srv V0buf μ V false T
    (fbFuel N0 μ T)
  have hp_le_d : fbPromCount cap buf N0 V0srv V0buf μ V T ≤
      fbDepCount cap buf N0 V0srv V0buf μ V T :=
    (fbState_capacity_inv hN0 V0srv V0buf μ V T).2.2.2.2.2.2
  have hd_le_a : fbDepCount cap buf N0 V0srv V0buf μ V T ≤
      N0 + (fbStateAt cap buf N0 V0srv V0buf μ V T).nextArr := by
    have h1 := hinv.init_bal
    have h2 := hinv.direct_bal
    have h3 := hinv.prom_bal
    have h4 := hinv.wait_bal
    have h5 := hinv.dep_bal
    have h6 := hinv.arr_bal
    rw [fbDepCount_def, fbStateAt_def]
    change (fbRunSteps cap buf N0 V0srv V0buf μ V false T (fbFuel N0 μ T)).depLog.length ≤
      N0 + (fbRunSteps cap buf N0 V0srv V0buf μ V false T (fbFuel N0 μ T)).nextArr
    omega
  have hshift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl hT
  have hq0 : ⌊μ.real (Ioc 0 0)⌋₊ = 0 := by simp
  simp only [hq0, zero_add] at hshift
  have hnext_le : (fbStateAt cap buf N0 V0srv V0buf μ V T).nextArr ≤ ⌊μ.real (Ioc 0 T)⌋₊ := by
    rw [fbStateAt_def]
    induction fbFuel N0 μ T with
    | zero => simp [fbRunSteps_zero, fbInitState_def]
    | succ k ih =>
      rcases fbStepUntil_cases (cap := cap) (buf := buf) (V0buf := V0buf) (μ := μ) (V := V)
          (strict := false) (bound := T)
          (st := fbRunSteps cap buf N0 V0srv V0buf μ V false T k) with
        ⟨_, heq⟩ | ⟨m, rest, _, _, _, heq⟩ | ⟨ta, hfi, hta, hc, _, heq⟩
      · rw [fbRunSteps_succ, heq]; exact ih
      · rw [fbRunSteps_succ, heq]
        set st := fbRunSteps cap buf N0 V0srv V0buf μ V false T k
        cases hw : st.waiting with
        | nil => rw [fbDoDeparture_nil _ _ _ _ _ _ hw]; exact ih
        | cons c cs => rw [fbDoDeparture_cons _ _ _ _ _ _ _ _ hw]; exact ih
      · rw [fbRunSteps_succ, heq, fbDoArrival_nextArr]
        have hpos : 0 < ta := hta ▸ ENNReal.toReal_pos (countingJumpTime_pos hfin _).ne' hfi
        have hle_T : ta ≤ T := by simpa [fbCmp_false] using hc
        have hlt_a := ((hshift.2 _).mp ⟨hfi, hta ▸ hpos, hta ▸ hle_T⟩).2
        omega
  exact hp_le_d.trans (hd_le_a.trans (Nat.add_le_add_left hnext_le _))

end Helpers

section GeneralSubsequentialFluidLimit

/-- General `(c, β)`-scaled subsequential fluid limit for the finite-buffer FIFO
$M_t/G/\text{cap}_n/(\text{cap}_n + \text{buf}_n)$ queue with general initial occupancy. -/
theorem finiteBuffer_subseq_fluidLimit_of_cap_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {c β : ℝ} (hc : 0 < c) {cap buf : ℕ → ℕ} (hbuf_pos : ∀ n, 0 < buf n)
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (hbuf_lim : Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    {N0 : ℕ → Ω → ℕ} (hN0_meas : ∀ n, Measurable (N0 n))
    (hN0_le : ∀ n ω, N0 n ω ≤ cap n + buf n)
    {V0srv V0buf : ℕ → ℕ → Ω → ℝ} (hV0srv_meas : ∀ n r, Measurable (V0srv n r))
    (hV0buf_meas : ∀ n r, Measurable (V0buf n r)) (hV0buf_indep : ∀ n, iIndepFun (V0buf n) P)
    (hV0buf_law : ∀ n r, HasLaw (V0buf n r) G P)
    (hV0srv_pos : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ r < min (N0 n ω) (cap n), 0 < V0srv n r ω)
    {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
    (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
    (hInit_V0buf : ∀ n,
      IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω)) (fun ω r ↦ V0buf n r ω) P)
    (hInitA : ∀ n,
      IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω)) (A n) P)
    (hInitA_V : ∀ n,
      IndepFun (fun ω ↦ ((N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω), A n ω))
        (fun ω i ↦ V n i ω) P)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Icc 0 (c + β)) {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim]
    {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f) {T : ℝ} (hT : 0 ≤ T)
    (hinitSrv_conv : ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ ((List.range (min (N0 n ω) (cap n))).countP
        (fun r ↦ decide (t < V0srv n r ω)) : ℝ) / n)
      (fun t ↦ min r₀ c * (1 - (cdf F_lim t : ℝ))) atTop (Icc 0 T))
    (hinitDep_conv : ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ ((List.range (min (N0 n ω) (cap n))).countP
        (fun r ↦ decide (V0srv n r ω ≤ t)) : ℝ) / n)
      (fun t ↦ min r₀ c * (cdf F_lim t : ℝ)) atTop (Icc 0 T))
    (hinitBuf_conv : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ((N0 n ω - cap n : ℕ) : ℝ) / n) atTop (𝓝 (max (r₀ - c) 0))) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ → ℕ), StrictMono m →
      ∃ (φ : ℕ → ℕ) (ρ η D d w₁ w₂ w₃ : ℝ → ℝ),
        StrictMono φ ∧ ContinuousOn ρ (Icc 0 T) ∧ ContinuousOn η (Icc 0 T) ∧
        ContinuousOn D (Icc 0 T) ∧ Measurable d ∧ (∀ t, 0 ≤ d t) ∧
        IntegrableOn d (Ioc 0 T) volume ∧ Measurable w₁ ∧ Measurable w₂ ∧ Measurable w₃ ∧
        (∀ t, w₁ t ∈ Icc 0 1) ∧ (∀ t, w₂ t ∈ Icc 0 1) ∧ (∀ t, w₃ t ∈ Icc 0 1) ∧
        TendstoUniformlyOn (fun k t ↦ (fbSrvCount (cap (m (φ k))) (buf (m (φ k)))
          (N0 (m (φ k)) ω) (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
          (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ))
          ρ atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ (fbBufCount (cap (m (φ k))) (buf (m (φ k)))
          (N0 (m (φ k)) ω) (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
          (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ))
          η atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ (fbDepCount (cap (m (φ k))) (buf (m (φ k)))
          (N0 (m (φ k)) ω) (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
          (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ))
          D atTop (Icc 0 T) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if fbSrvLeftCount (cap (m (φ k))) (buf (m (φ k))) (N0 (m (φ k)) ω)
                (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
                (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u < cap (m (φ k))
              then (1 : ℝ) else 0)) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₁ u))) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if fbBufLeftCount (cap (m (φ k))) (buf (m (φ k))) (N0 (m (φ k)) ω)
                (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
                (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u < buf (m (φ k))
              then (1 : ℝ) else 0)) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₃ u))) ∧
        TendstoUniformlyOn (fun k t ↦ (fbPromCount (cap (m (φ k))) (buf (m (φ k)))
          (N0 (m (φ k)) ω) (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
          (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ))
          (fun t ↦ ∫ u in Ioc 0 t, w₂ u * d u) atTop (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, d u) ∧
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          d t = min r₀ c * f t + (∫ u in Ioc 0 t, g (t - u) * w₁ u * lam u) +
            ∫ u in Ioc 0 t, g (t - u) * w₂ u * d u) ∧
        (∀ t ∈ Icc 0 T,
          ρ t = min r₀ c * (1 - (cdf F_lim t : ℝ)) +
            (∫ u in Ioc 0 t, w₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) +
            ∫ u in Ioc 0 t, w₂ u * (1 - (cdf G (t - u) : ℝ)) * d u) ∧
        (∀ t ∈ Icc 0 T,
          η t = max (r₀ - c) 0 + (∫ u in Ioc 0 t, (w₃ u - w₁ u) * lam u) -
            ∫ u in Ioc 0 t, w₂ u * d u) ∧
        (∀ t ∈ Icc 0 T,
          D t = min r₀ c * (cdf F_lim t : ℝ) +
            (∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) +
            ∫ u in Ioc 0 t, w₂ u * (cdf G (t - u) : ℝ) * d u) ∧
        (∀ᵐ u ∂(volume.restrict (Icc 0 T)),
          ((if ρ u < c then (1 : ℝ) else 0) ≤ w₁ u ∧ w₁ u ≤ 1) ∧
          ((if 0 < η u then (1 : ℝ) else 0) ≤ w₂ u ∧ w₂ u ≤ 1) ∧
          ((if η u < β then (1 : ℝ) else 0) ≤ w₃ u ∧ w₃ u ≤ 1)) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c ∧ 0 ≤ η t ∧ η t ≤ β ∧ η t * (c - ρ t) = 0) := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have : NullSingletonClass F_lim := hF_lim.nullSingletonClass
  let Λ : ℕ → Measure ℝ := fun n ↦ volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))
  have hΛ_null (n : ℕ) : NullSingletonClass (Λ n) := ⟨fun x ↦ by
    rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
      measure_singleton, zero_smul, lintegral_zero_measure]⟩
  have hΛ_fin (n : ℕ) (S : ℝ) (hS : 0 ≤ S) : Λ n (Ioc 0 S) < ∞ := by
    rw [withDensity_apply _ measurableSet_Ioc]
    have heq : (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)) = fun u ↦ ‖(n : ℝ) * lam u‖ₑ := by
      ext u; rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hlam_nn u))]
    exact heq ▸ ((hlam_int S hS).const_mul (n : ℝ)).2
  have hA_ord_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ((A n ω).restrict (Ioi 0)).IsIntegerValued ∧
      (∀ x > 0, A n ω {x} ≤ 1) ∧ (∀ S ≥ 0, A n ω (Ioc 0 S) < ∞) :=
    ae_all_iff.mpr fun n ↦ @isOrderlyCountingMeasure_of_isPoissonRandomMeasure Ω _ P (A n) (Λ n)
      (hA_prm n) (hΛ_null n) (hΛ_fin n)
  have hV0buf_pos_all : ∀ᵐ ω ∂P, ∀ n r : ℕ, 0 < V0buf n r ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun r ↦
      ae_pos_of_hasDensityOnPos hG (hV0buf_meas n r) (hV0buf_law n r)
  have hV_pos_all : ∀ᵐ ω ∂P, ∀ n i : ℕ, 0 < V n i ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
      ae_pos_of_hasDensityOnPos hG (hV_meas n i) (hV_law n i)
  have hAT_ae := ae_poisson_count_div_tendsto hlam_nn hlam_int hA_prm hT
  have hmartA := finiteBuffer_arrival_compensated_tendsto_zero_ae hlam_meas hlam_nn hlam_int hG
    hbuf_pos hN0_meas hN0_le hV0srv_meas hV0buf_meas hV0buf_law hA_prm hV_meas hV_indep hV_law
    hInitA hInitA_V hT
  have hmartD := finiteBuffer_prom_compensated_tendsto_zero_ae hlam_nn hlam_int hG hcap_lim
    hbuf_lim hN0_meas hN0_le hV0srv_meas hV0buf_meas hV0buf_indep hV0buf_law hV0srv_pos hA_prm
    hV_meas hV_indep hV_law hInit_V0buf hInitA hInitA_V hT
  have hcb_lim : Tendsto (fun n : ℕ ↦ ((cap n + buf n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (c + β)) := by
    simpa [Nat.cast_add, add_div] using hcap_lim.add hbuf_lim
  obtain ⟨N_cb, hN_cb⟩ := (Metric.tendsto_atTop.mp hcb_lim) 1 zero_lt_one
  let M_cb : ℝ := max (|c + β| + 1)
    (((Finset.range (N_cb + 1)).image (fun k ↦ ((cap k + buf k : ℕ) : ℝ))).max'
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ _))⟩)
  have hM_cb_nn : 0 ≤ M_cb := (by positivity : 0 ≤ |c + β| + 1).trans (le_max_left _ _)
  have hcb_div_le (n : ℕ) : ((cap n + buf n : ℕ) : ℝ) / n ≤ M_cb := by
    by_cases hn0 : n = 0
    · subst hn0; simpa using hM_cb_nn
    · by_cases hge : N_cb ≤ n
      · have hd := hN_cb n hge; rw [Real.dist_eq, abs_lt] at hd
        exact (by linarith [le_abs_self (c + β), hd.2] : ((cap n + buf n : ℕ) : ℝ) / n ≤
          |c + β| + 1).trans (le_max_left _ _)
      · have hle_max : ((cap n + buf n : ℕ) : ℝ) ≤ M_cb := (Finset.le_max' _ _
          (Finset.mem_image_of_mem (fun k ↦ ((cap k + buf k : ℕ) : ℝ))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_le.mp hge).le)))).trans (le_max_right _ _)
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        exact (div_le_self (Nat.cast_nonneg _) hn1).trans hle_max
  filter_upwards [hA_ord_all, hV0srv_pos, hV0buf_pos_all, hV_pos_all, hAT_ae, hmartA.2.1,
    hmartA.2.2.2.1, hmartA.2.2.2.2, hmartD.1, hmartD.2, hinitSrv_conv, hinitDep_conv,
    hinitBuf_conv] with ω hω_ord hω_V0s hω_V0b hω_V hω_AT hω_Badm hω_Ddep hω_Dact hω_Pdep
      hω_Pact hω_iSrv hω_iDep hω_iBuf m hm_mono
  let H₁ (n : ℕ) (u : ℝ) : ℝ := if fbSrvLeftCount (cap n) (buf n) (N0 n ω)
    (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u < cap n then 1 else 0
  let H₃ (n : ℕ) (u : ℝ) : ℝ := if fbBufLeftCount (cap n) (buf n) (N0 n ω)
    (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (A n ω) (fun i ↦ V n i ω) u < buf n then 1 else 0
  have hH₁_m (n : ℕ) : Measurable (H₁ n) := Measurable.ite (measurableSet_lt
    (measurable_fbLeftCount_time (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
      (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2 (fun i ↦ V n i ω)).1 measurable_const)
    measurable_const measurable_const
  have hH₃_m (n : ℕ) : Measurable (H₃ n) := Measurable.ite (measurableSet_lt
    (measurable_fbLeftCount_time (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω)
      (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2 (fun i ↦ V n i ω)).2.1 measurable_const)
    measurable_const measurable_const
  have hH₁_bd (n : ℕ) (u : ℝ) : 0 ≤ H₁ n u ∧ H₁ n u ≤ 1 := by
    dsimp only [H₁]; split_ifs <;> norm_num
  have hH₃_bd (n : ℕ) (u : ℝ) : 0 ≤ H₃ n u ∧ H₃ n u ≤ 1 := by
    dsimp only [H₃]; split_ifs <;> norm_num
  obtain ⟨φ₁, w₁, hφ₁_mono, hw₁_m, hw₁_mem, hw₁_lim⟩ := exists_subseq_weakStar_Icc
    (fun k ↦ (hH₁_m (m k)).aestronglyMeasurable) (fun k u _ ↦ hH₁_bd (m k) u)
  obtain ⟨φ₂, w₃, hφ₂_mono, hw₃_m, hw₃_mem, hw₃_lim⟩ := exists_subseq_weakStar_Icc
    (fun k ↦ (hH₃_m (m (φ₁ k))).aestronglyMeasurable) (fun k u _ ↦ hH₃_bd (m (φ₁ k)) u)
  obtain ⟨N_A, hN_A⟩ := (Metric.tendsto_atTop.mp hω_AT) 1 zero_lt_one
  let ΛT : ℝ := ∫ u in Ioc 0 T, lam u
  have hΛT_nn : 0 ≤ ΛT := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hlam_nn _
  let M_A : ℝ := max (ΛT + 1)
    (((Finset.range (N_A + 1)).image (fun k ↦ (⌊(A k ω).real (Ioc 0 T)⌋₊ : ℝ) / k)).max'
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ _))⟩)
  have hM_A_nn : 0 ≤ M_A := (by positivity : 0 ≤ ΛT + 1).trans (le_max_left _ _)
  let C_ω : ℝ := M_cb + M_A
  have hCω_nn : 0 ≤ C_ω := add_nonneg hM_cb_nn hM_A_nn
  have hprom_bd_all (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
      (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω)
        (A n ω) (fun i ↦ V n i ω) t : ℝ) / n ∈ Icc 0 C_ω := by
    refine ⟨by positivity, ?_⟩
    have hmono := (fbStateAt_monotone (cap := cap n) (buf := buf n) (N0 := N0 n ω)
      (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2
      (fun i ↦ V n i ω) (hω_V0b n) (hω_V n)).2.1 ht.1 hT ht.2
    have hle_T := fbPromCount_le_N0_add_arrival (hN0_le n ω) (fun r ↦ V0srv n r ω)
      (fun r ↦ V0buf n r ω) (hω_ord n).1 (hω_ord n).2.2 (fun i ↦ V n i ω) hT
    have hA_le : (⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) / n ≤ M_A := by
      by_cases hge : N_A ≤ n
      · have hd := hN_A n hge; rw [Real.dist_eq, abs_lt] at hd
        exact (by linarith [hd.2] : (⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) / n ≤ ΛT + 1).trans
          (le_max_left _ _)
      · exact (Finset.le_max' _ _ (Finset.mem_image_of_mem
          (fun k ↦ (⌊(A k ω).real (Ioc 0 T)⌋₊ : ℝ) / k)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_le.mp hge).le)))).trans
            (le_max_right _ _)
    have hN0_div : (N0 n ω : ℝ) / n ≤ M_cb := (div_le_div_of_nonneg_right
      (by exact_mod_cast hN0_le n ω : (N0 n ω : ℝ) ≤ (cap n + buf n : ℕ))
      (Nat.cast_nonneg n)).trans (hcb_div_le n)
    calc (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω)
          (A n ω) (fun i ↦ V n i ω) t : ℝ) / n
        ≤ (fbPromCount (cap n) (buf n) (N0 n ω) (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω)
            (A n ω) (fun i ↦ V n i ω) T : ℝ) / n :=
          div_le_div_of_nonneg_right hmono (Nat.cast_nonneg n)
      _ ≤ ((N0 n ω + ⌊(A n ω).real (Ioc 0 T)⌋₊ : ℕ) : ℝ) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle_T) (Nat.cast_nonneg n)
      _ = (N0 n ω : ℝ) / n + (⌊(A n ω).real (Ioc 0 T)⌋₊ : ℝ) / n := by push_cast; ring
      _ ≤ M_cb + M_A := add_le_add hN0_div hA_le
  let m₂ (k : ℕ) : ℕ := m (φ₁ (φ₂ k))
  have hBm2_mono (k : ℕ) : MonotoneOn (fun t ↦ (fbPromCount (cap (m₂ k)) (buf (m₂ k))
      (N0 (m₂ k) ω) (fun r ↦ V0srv (m₂ k) r ω) (fun r ↦ V0buf (m₂ k) r ω) (A (m₂ k) ω)
      (fun i ↦ V (m₂ k) i ω) t : ℝ) / (m₂ k : ℝ)) (Icc 0 T) := fun s hs t _ hst ↦
    div_le_div_of_nonneg_right ((fbStateAt_monotone (cap := cap (m₂ k)) (buf := buf (m₂ k))
      (N0 := N0 (m₂ k) ω) (fun r ↦ V0srv (m₂ k) r ω) (fun r ↦ V0buf (m₂ k) r ω)
      (hω_ord (m₂ k)).1 (hω_ord (m₂ k)).2.2 (fun i ↦ V (m₂ k) i ω) (hω_V0b (m₂ k))
      (hω_V (m₂ k))).2.1 hs.1 (hs.1.trans hst) hst) (Nat.cast_nonneg _)
  obtain ⟨φ₃, B_lim, hφ₃_mono, hBlim_mono, _, hBlim_pt⟩ :=
    helly_subseq_Icc hBm2_mono (fun k _ ht ↦ hprom_bd_all (m₂ k) ht)
  let φ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ k))
  have hφ_mono : StrictMono φ := hφ₁_mono.comp (hφ₂_mono.comp hφ₃_mono)
  let r (k : ℕ) : ℕ := m (φ k)
  have hr_mono : StrictMono r := hm_mono.comp hφ_mono
  have hr_tend : Tendsto r atTop atTop := hr_mono.tendsto_atTop
  have hr_pos : ∀ᶠ k in atTop, 0 < (r k : ℝ) :=
    eventually_atTop.mpr ⟨1, fun k hk ↦ by exact_mod_cast Nat.le_trans hk (hr_mono.id_le k)⟩
  have hw₁_sub : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
      Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u * H₁ (r k) u) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₁ u)) :=
    fun ψ hψ ↦ (hw₁_lim ψ hψ).comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop
  have hw₃_sub : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
      Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u * H₃ (r k) u) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₃ u)) :=
    fun ψ hψ ↦ (hw₃_lim ψ hψ).comp hφ₃_mono.tendsto_atTop
  obtain ⟨hSA_cont, hSA_unif, hDA_cont, hDA_unif, hQA_cont, hQA_unif⟩ :=
    arrival_conv_tendstoUniformlyOn hT hlam_meas hlam_nn (hlam_int T hT) hG
      (fun k ↦ hH₁_m (r k)) (fun k ↦ hH₁_bd (r k)) (fun k ↦ hH₃_m (r k)) (fun k ↦ hH₃_bd (r k))
      hw₁_m hw₁_mem hw₃_m hw₃_mem hw₁_sub hw₃_sub
  let B_k (k : ℕ) (t : ℝ) : ℝ :=
    (fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω)
      (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) t : ℝ) / (r k : ℝ)
  let Y_D (n : ℕ) (t : ℝ) : ℝ :=
    (((fbStateAt (cap n) (buf n) (N0 n ω) (fun q ↦ V0srv n q ω) (fun q ↦ V0buf n q ω)
        (A n ω) (fun i ↦ V n i ω) T).depLog.filter
        (fun e ↦ e.prom && fbCmp false e.time t)).map (fun e ↦ (cdf G (t - e.time) : ℝ))).sum / n
  have hY_eq_conv (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
      (∫ u in Ioc 0 t, g (t - u) * B_k k u) = Y_D (r k) t := by
    by_cases hr0 : r k = 0
    · simp [B_k, Y_D, hr0]
    · have hid := fbProm_cdf_sum_eq_integral (cap := cap (r k)) (buf := buf (r k))
        (N0 := N0 (r k) ω) (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (hω_V0s (r k))
        (hω_V0b (r k)) (hω_ord (r k)).1 (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) (hω_V (r k))
        hG ht.1 ht.2
      dsimp only [B_k, Y_D]
      have hint_eq : (∫ u in Ioc 0 t, g (t - u) * ((fbPromCount (cap (r k)) (buf (r k))
          (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
          (fun i ↦ V (r k) i ω) u : ℝ) / (r k : ℝ))) =
          (∫ u in Ioc 0 t, g (t - u) * (fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
          (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
          (fun i ↦ V (r k) i ω) u : ℝ)) / (r k : ℝ) := by
        rw [← integral_div]; exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by ring
      rw [hint_eq, hid]
  have hYD_mono (n : ℕ) : MonotoneOn (Y_D n) (Icc 0 T) := fun s hs t ht hst ↦
    div_le_div_of_nonneg_right ((fbProm_cdf_sum_monotone_and_oscillation (cap := cap n)
      (buf := buf n) (N0 := N0 n ω) (fun q ↦ V0srv n q ω) (fun q ↦ V0buf n q ω) (hω_ord n).1
      (hω_ord n).2.2 (fun i ↦ V n i ω) (hω_V0b n) (hω_V n) G (T := T)).1 hs ht hst)
      (Nat.cast_nonneg n)
  have hG_uc := uniformContinuous_cdf_of_nullSingleton G
  have hG0 : (cdf G 0 : ℝ) = 0 := by rw [hG.cdf_eq_integral le_rfl]; simp
  obtain ⟨hYD_cont, hYD_unif⟩ := prom_conv_tendstoUniformlyOn hT hG (B := B_k)
    (fun k ↦ (Measurable.of_discrete.comp (measurable_fbLeftCount_time (cap (r k)) (buf (r k))
      (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1
      (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω)).2.2).div_const _)
    (fun k _ ht ↦ hprom_bd_all (r k) ht) hBlim_pt
    (fun k s hs t ht hst ↦ by
      dsimp only; rw [hY_eq_conv k hs, hY_eq_conv k ht]; exact hYD_mono (r k) hs ht hst)
    fun ε hε ↦ by
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hG_uc
        (ε / (2 * (C_ω + 1))) (by positivity)
      refine ⟨δ, hδ, fun k s hs t ht hst hd ↦ ?_⟩
      rw [hY_eq_conv k hs, hY_eq_conv k ht]
      by_cases hr0 : r k = 0
      · simp [Y_D, hr0, hε.le]
      · have hr_pos' : (0 : ℝ) < r k := by exact_mod_cast Nat.pos_of_ne_zero hr0
        have hosc := (fbProm_cdf_sum_monotone_and_oscillation (cap := cap (r k)) (buf := buf (r k))
          (N0 := N0 (r k) ω) (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω)
          (hω_ord (r k)).1 (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) (hω_V0b (r k))
          (hω_V (r k)) G (T := T)).2 hs ht hst
        have hcdf_step : (cdf G (t - s) : ℝ) ≤ ε / (2 * (C_ω + 1)) := by
          have d0 := huc (a := t - s) (b := 0) (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hst)]; exact hd)
          rw [Real.dist_eq, hG0, sub_zero, abs_of_nonneg (cdf_nonneg G _)] at d0; exact d0.le
        have hsum_step : (((fbStateAt (cap (r k)) (buf (r k)) (N0 (r k) ω)
              (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
              (fun i ↦ V (r k) i ω) T).depLog.filter
              (fun e ↦ e.prom && fbCmp false e.time s)).map
            (fun e ↦ (cdf G (t - e.time) : ℝ) - (cdf G (s - e.time) : ℝ))).sum ≤
            (ε / (2 * (C_ω + 1))) * (fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
              (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
              (fun i ↦ V (r k) i ω) s : ℝ) := by
          have hp_s := (fbStateAt_prefix (cap := cap (r k)) (buf := buf (r k)) (N0 := N0 (r k) ω)
            (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1
            (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) (hω_V0b (r k)) (hω_V (r k)) hs.1 hs.2).1
          have hlen_eq : (fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
              (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
              (fun i ↦ V (r k) i ω) s : ℝ) = (((fbStateAt (cap (r k)) (buf (r k)) (N0 (r k) ω)
              (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
              (fun i ↦ V (r k) i ω) T).depLog.filter
              (fun e ↦ e.prom && fbCmp false e.time s)).length : ℝ) := by
            rw [fbPromCount_def, hp_s, List.countP_eq_length_filter, List.filter_filter]
          rw [hlen_eq]
          set lf := (fbStateAt (cap (r k)) (buf (r k)) (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω)
            (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) T).depLog.filter
            (fun e ↦ e.prom && fbCmp false e.time s)
          clear hlen_eq; induction lf with
          | nil => simp
          | cons e es ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
              mul_add, mul_one]
            have ht_e : (cdf G (t - e.time) : ℝ) - (cdf G (s - e.time) : ℝ) ≤
                ε / (2 * (C_ω + 1)) := by
              have d1 := huc (a := t - e.time) (b := s - e.time) (by
                rw [Real.dist_eq, show (t - e.time) - (s - e.time) = t - s by ring,
                  abs_of_nonneg (sub_nonneg.mpr hst)]; exact hd)
              rw [Real.dist_eq] at d1; exact (le_abs_self _).trans d1.le
            exact (add_le_add ht_e ih).trans_eq (by ring)
        have hmono_p := (fbStateAt_monotone (cap := cap (r k)) (buf := buf (r k)) (N0 := N0 (r k) ω)
          (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1
          (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) (hω_V0b (r k)) (hω_V (r k))).2.1
        have hp_le : B_k k T ≤ C_ω := (hprom_bd_all (r k) (right_mem_Icc.mpr hT)).2
        have hcomb : Y_D (r k) t - Y_D (r k) s ≤ (ε / (2 * (C_ω + 1))) * B_k k T := by
          dsimp only [Y_D, B_k]; rw [← sub_div, div_le_iff₀ hr_pos']
          have h1 := mul_le_mul_of_nonneg_right hcdf_step (sub_nonneg.mpr (hmono_p hs.1 ht.1 hst))
          have h2 := hmono_p ht.1 hT ht.2
          have h3 : (ε / (2 * (C_ω + 1))) * ((fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
              (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
              (fun i ↦ V (r k) i ω) T : ℝ) / r k) * r k =
              (ε / (2 * (C_ω + 1))) * (fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
                (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
                (fun i ↦ V (r k) i ω) T : ℝ) := by field_simp
          rw [h3]
          have hosc' : (((fbStateAt (cap (r k)) (buf (r k)) (N0 (r k) ω)
                (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
                (fun i ↦ V (r k) i ω) T).depLog.filter
                (fun e ↦ e.prom && fbCmp false e.time t)).map
                (fun e ↦ (cdf G (t - e.time) : ℝ))).sum -
              (((fbStateAt (cap (r k)) (buf (r k)) (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω)
                (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) T).depLog.filter
                (fun e ↦ e.prom && fbCmp false e.time s)).map
                (fun e ↦ (cdf G (s - e.time) : ℝ))).sum ≤
              (cdf G (t - s) : ℝ) * ((fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
                (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
                (fun i ↦ V (r k) i ω) t : ℝ) - (fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
                (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
                (fun i ↦ V (r k) i ω) s : ℝ)) +
              (((fbStateAt (cap (r k)) (buf (r k)) (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω)
                (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) T).depLog.filter
                (fun e ↦ e.prom && fbCmp false e.time s)).map
                (fun e ↦ (cdf G (t - e.time) : ℝ) - (cdf G (s - e.time) : ℝ))).sum := by
            simpa only [add_comm] using hosc
          calc
            (((fbStateAt (cap (r k)) (buf (r k)) (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω)
                  (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) T).depLog.filter
                  (fun e ↦ e.prom && fbCmp false e.time t)).map
                (fun e ↦ (cdf G (t - e.time) : ℝ))).sum -
              (((fbStateAt (cap (r k)) (buf (r k)) (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω)
                  (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) T).depLog.filter
                  (fun e ↦ e.prom && fbCmp false e.time s)).map
                (fun e ↦ (cdf G (s - e.time) : ℝ))).sum
                ≤ (cdf G (t - s) : ℝ) * ((fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
                    (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
                    (fun i ↦ V (r k) i ω) t : ℝ) - (fbPromCount (cap (r k)) (buf (r k))
                    (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
                    (fun i ↦ V (r k) i ω) s : ℝ)) +
                  (((fbStateAt (cap (r k)) (buf (r k)) (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω)
                    (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) T).depLog.filter
                    (fun e ↦ e.prom && fbCmp false e.time s)).map
                    (fun e ↦ (cdf G (t - e.time) : ℝ) - (cdf G (s - e.time) : ℝ))).sum := hosc'
            _ ≤ (ε / (2 * (C_ω + 1))) * ((fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
                    (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
                    (fun i ↦ V (r k) i ω) t : ℝ) - (fbPromCount (cap (r k)) (buf (r k))
                    (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
                    (fun i ↦ V (r k) i ω) s : ℝ)) +
                  (ε / (2 * (C_ω + 1))) * (fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
                    (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
                    (fun i ↦ V (r k) i ω) s : ℝ) := add_le_add h1 hsum_step
            _ = (ε / (2 * (C_ω + 1))) * (fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
                  (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
                  (fun i ↦ V (r k) i ω) t : ℝ) := by ring
            _ ≤ (ε / (2 * (C_ω + 1))) * (fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
                  (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
                  (fun i ↦ V (r k) i ω) T : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        have hfin_le : (ε / (2 * (C_ω + 1))) * C_ω ≤ ε := by
          have : (ε / (2 * (C_ω + 1))) * C_ω = (ε / 2) * (C_ω / (C_ω + 1)) := by field_simp
          rw [this]; exact (mul_le_of_le_one_right (by positivity)
            ((div_le_one (by linarith)).mpr (by linarith))).trans (by linarith)
        exact hcomb.trans ((mul_le_mul_of_nonneg_left hp_le (by positivity)).trans hfin_le)
  have hY_eq_unif : TendstoUniformlyOn (fun k t ↦ Y_D (r k) t)
      (fun t ↦ ∫ u in Ioc 0 t, g (t - u) * B_lim u) atTop (Icc 0 T) :=
    hYD_unif.congr (Eventually.of_forall fun k _ ht ↦ hY_eq_conv k ht)
  let D_k (k : ℕ) (t : ℝ) : ℝ := (fbDepCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
    (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) t : ℝ) /
    (r k : ℝ)
  let D (t : ℝ) : ℝ := min r₀ c * (cdf F_lim t : ℝ) +
    (∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) + ∫ v in Ioc 0 t, g (t - v) * B_lim v
  have hD_cont : ContinuousOn D (Icc 0 T) :=
    ((continuous_const.mul (Measure.continuous_cdf_of_noAtoms F_lim)).continuousOn.add
      hDA_cont).add hYD_cont
  have hD_unif : TendstoUniformlyOn D_k D atTop (Icc 0 T) := by
    have h1 := tendstoUniformlyOn_subseq hω_iDep hr_tend
    have h2 := (tendstoUniformlyOn_subseq hω_Ddep hr_tend).add hDA_unif
    have h3 := (tendstoUniformlyOn_subseq hω_Pdep hr_tend).add hY_eq_unif
    refine (((h1.add h2).add h3).congr_right fun t _ ↦ by
      dsimp only [Pi.add_apply, D]; ring).congr (Eventually.of_forall fun k t ht ↦ ?_)
    dsimp only [Pi.add_apply, D_k, Y_D]
    have hdec := (fbStateAt_decomp (hN0_le (r k) ω) (fun q ↦ V0srv (r k) q ω)
      (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1 (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) ht.1).2.1
    rw [hdec, Nat.cast_add, Nat.cast_add, add_div, add_div]
    simp_rw [← cdf_eq_measureReal_Iic G]; ring
  have hD_mono : MonotoneOn D (Icc 0 T) := fun s hs t ht hst ↦
    le_of_tendsto_of_tendsto (hD_unif.tendsto_at hs) (hD_unif.tendsto_at ht)
      (Eventually.of_forall fun k ↦ div_le_div_of_nonneg_right
        ((fbStateAt_monotone (cap := cap (r k)) (buf := buf (r k)) (N0 := N0 (r k) ω)
          (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1
          (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) (hω_V0b (r k)) (hω_V (r k))).1
          hs.1 ht.1 hst) (Nat.cast_nonneg _))
  have hF0 : (cdf F_lim 0 : ℝ) = 0 := by rw [hF_lim.cdf_eq_integral le_rfl]; simp
  have hD0 : D 0 = 0 := by simp [D, hF0]
  have hB0 : B_lim 0 = 0 := by
    have hBk0 (k : ℕ) : B_k k 0 = 0 := by
      dsimp only [B_k]; rw [fbPromCount_def, fbStateAt_zero _ _ (hω_V0s (r k))
        (hω_ord (r k)).2.2 _, fbInitState_def]; simp
    exact tendsto_nhds_unique (hBlim_pt 0 (left_mem_Icc.mpr hT))
      (tendsto_const_nhds.congr fun k ↦ (hBk0 k).symm)
  have hBk_mono (k : ℕ) : MonotoneOn (B_k k) (Icc 0 T) := fun s hs t _ hst ↦
    div_le_div_of_nonneg_right ((fbStateAt_monotone (cap := cap (r k)) (buf := buf (r k))
      (N0 := N0 (r k) ω) (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1
      (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) (hω_V0b (r k)) (hω_V (r k))).2.1
      hs.1 (hs.1.trans hst) hst) (Nat.cast_nonneg _)
  obtain ⟨hdom_lim, hBlim_cont, hBk_unif⟩ := dom_tendstoUniformlyOn_of_monotoneOn hT hBk_mono
    hBlim_mono hD_cont hBlim_pt (fun t ht ↦ hD_unif.tendsto_at ht) fun k s hs t _ hst ↦ by
      dsimp only [B_k, D_k]; rw [← sub_div, ← sub_div]
      exact div_le_div_of_nonneg_right ((fbStateAt_monotone (cap := cap (r k)) (buf := buf (r k))
        (N0 := N0 (r k) ω) (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1
        (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) (hω_V0b (r k)) (hω_V (r k))).2.2.2.2.2
        hs.1 hst) (Nat.cast_nonneg _)
  obtain ⟨d, w₂, hd_m, hd_nn, hd_int, hw₂_m, hw₂_mem, hw₂_zero, hB_int_eq, hD_int_eq, hR_inc,
      hd_ae, hD_volt, hYsD_eq⟩ := stieltjes_radonNikodym_volterra_rep hT
    (le_min hr₀.1 hc.le) hlam_meas hlam_nn (hlam_int T hT) hG hF_lim hw₁_m hw₁_mem
    hBlim_cont hBlim_mono hB0 hD_cont hD_mono hD0 hdom_lim fun _ _ ↦ rfl
  let S_k (k : ℕ) (t : ℝ) : ℝ := (fbSrvCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
    (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) t : ℝ) /
    (r k : ℝ)
  let ρ (t : ℝ) : ℝ := min r₀ c * (1 - (cdf F_lim t : ℝ)) +
    (∫ u in Ioc 0 t, w₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) +
    ∫ u in Ioc 0 t, w₂ u * (1 - (cdf G (t - u) : ℝ)) * d u
  have hYsD_cont : ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, w₂ u * (1 - (cdf G (t - u) : ℝ)) * d u)
      (Icc 0 T) :=
    (hBlim_cont.sub hYD_cont).congr fun t ht ↦ (hYsD_eq t ht).symm
  have hρ_cont : ContinuousOn ρ (Icc 0 T) :=
    ((continuous_const.mul (continuous_const.sub
      (Measure.continuous_cdf_of_noAtoms F_lim))).continuousOn.add hSA_cont).add hYsD_cont
  have hS_unif : TendstoUniformlyOn S_k ρ atTop (Icc 0 T) := by
    have h1 := tendstoUniformlyOn_subseq hω_iSrv hr_tend
    have h2 := (tendstoUniformlyOn_subseq hω_Dact hr_tend).add hSA_unif
    have h3 := (tendstoUniformlyOn_subseq hω_Pact hr_tend).add
      ((hBk_unif.sub hY_eq_unif).congr_right fun t ht ↦ hYsD_eq t ht)
    refine (((h1.add h2).add h3).congr_right fun t _ ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, ρ]; ring).congr (Eventually.of_forall fun k t ht ↦ ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply, S_k, B_k, Y_D]
    have hdec := (fbStateAt_decomp (hN0_le (r k) ω) (fun q ↦ V0srv (r k) q ω)
      (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1 (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) ht.1).1
    rw [hdec, Nat.cast_add, Nat.cast_add, add_div, add_div]
    simp_rw [← cdf_eq_measureReal_Iic G]; ring
  let Q_k (k : ℕ) (t : ℝ) : ℝ := (fbBufCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
    (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) t : ℝ) /
    (r k : ℝ)
  let η (t : ℝ) : ℝ := max (r₀ - c) 0 + (∫ u in Ioc 0 t, (w₃ u - w₁ u) * lam u) -
    ∫ u in Ioc 0 t, w₂ u * d u
  have hη_cont : ContinuousOn η (Icc 0 T) :=
    (continuousOn_const.add hQA_cont).sub (hBlim_cont.congr fun t ht ↦ (hB_int_eq t ht).symm)
  have hQ_unif : TendstoUniformlyOn Q_k η atTop (Icc 0 T) := by
    have h1 : TendstoUniformlyOn (fun k (_ : ℝ) ↦ ((N0 (r k) ω - cap (r k) : ℕ) : ℝ) / (r k : ℝ))
        (fun _ ↦ max (r₀ - c) 0) atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp (hω_iBuf.comp hr_tend)) ε hε)]
        with k hk _ _
      rw [dist_comm]; exact hk
    have h2 := (tendstoUniformlyOn_subseq hω_Badm hr_tend).add hQA_unif
    have h3 := hBk_unif.congr_right fun t ht ↦ hB_int_eq t ht
    refine (((h1.add h2).sub h3).congr_right fun t _ ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, η]; ring).congr (Eventually.of_forall fun k t ht ↦ ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply, Q_k, B_k]
    have hdec := (fbStateAt_decomp (hN0_le (r k) ω) (fun q ↦ V0srv (r k) q ω)
      (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1 (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) ht.1).2.2
    rw [hdec, sub_div, add_div]; ring
  have hstate (t : ℝ) (ht : t ∈ Icc 0 T) :
      0 ≤ ρ t ∧ ρ t ≤ c ∧ 0 ≤ η t ∧ η t ≤ β ∧ η t * (c - ρ t) = 0 := by
    have hS_pt := hS_unif.tendsto_at ht; have hQ_pt := hQ_unif.tendsto_at ht
    have hcap_sub := hcap_lim.comp hr_tend; have hbuf_sub := hbuf_lim.comp hr_tend
    have hinv (k : ℕ) := fbState_capacity_inv (hN0_le (r k) ω) (fun q ↦ V0srv (r k) q ω)
      (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) t
    refine ⟨ge_of_tendsto hS_pt (Eventually.of_forall fun k ↦ by dsimp [S_k]; positivity),
      le_of_tendsto_of_tendsto hS_pt hcap_sub (Eventually.of_forall fun k ↦
        div_le_div_of_nonneg_right (by exact_mod_cast (hinv k).1) (Nat.cast_nonneg _)),
      ge_of_tendsto hQ_pt (Eventually.of_forall fun k ↦ by dsimp [Q_k]; positivity),
      le_of_tendsto_of_tendsto hQ_pt hbuf_sub (Eventually.of_forall fun k ↦
        div_le_div_of_nonneg_right (by exact_mod_cast (hinv k).2.1) (Nat.cast_nonneg _)), ?_⟩
    have hzero : (fun k ↦ Q_k k t * (((fun n ↦ (cap n : ℝ) / n) ∘ r) k - S_k k t)) =ᶠ[atTop]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hr_pos] with k _
      have hmul : (fbBufCount (cap (r k)) (buf (r k)) (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω)
          (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) t : ℝ) *
          ((cap (r k) : ℝ) - (fbSrvCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
          (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
          (fun i ↦ V (r k) i ω) t : ℝ)) = 0 := by
        have hnat := congrArg (Nat.cast : ℕ → ℝ) (hinv k).2.2.1
        rw [Nat.cast_mul, Nat.cast_sub (hinv k).1, Nat.cast_zero] at hnat; exact hnat
      dsimp only [Q_k, S_k, Function.comp_apply]; rw [← sub_div, div_mul_div_comm, hmul, zero_div]
    exact tendsto_nhds_unique (hQ_pt.mul (hcap_sub.sub hS_pt))
      (tendsto_const_nhds.congr' hzero.symm)
  have hw₁_env : ∀ᵐ u ∂(volume.restrict (Icc 0 T)),
      (if ρ u < c then (1 : ℝ) else 0) ≤ w₁ u ∧ w₁ u ≤ 1 :=
    subseq_leftInd_weakStar_env hr_pos (hcap_lim.comp hr_tend) (fun k u hu ↦ by
      filter_upwards [fbStateAt_eventuallyEq_lt (cap := cap (r k)) (buf := buf (r k))
        (N0 := N0 (r k) ω) (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω)
        (hω_ord (r k)).1 (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) hu] with s hs
      dsimp only [S_k]; rw [fbSrvLeftCount_def, fbSrvCount_def, hs])
      (fun k ↦ (measurable_fbLeftCount_time (cap (r k)) (buf (r k)) (N0 (r k) ω)
        (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1
        (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω)).1) hρ_cont hS_unif hw₁_m hw₁_mem hw₁_sub
  have hw₃_env : ∀ᵐ u ∂(volume.restrict (Icc 0 T)),
      (if η u < β then (1 : ℝ) else 0) ≤ w₃ u ∧ w₃ u ≤ 1 :=
    subseq_leftInd_weakStar_env hr_pos (hbuf_lim.comp hr_tend) (fun k u hu ↦ by
      filter_upwards [fbStateAt_eventuallyEq_lt (cap := cap (r k)) (buf := buf (r k))
        (N0 := N0 (r k) ω) (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω)
        (hω_ord (r k)).1 (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) hu] with s hs
      dsimp only [Q_k]; rw [fbBufLeftCount_def, fbBufCount_def, hs])
      (fun k ↦ (measurable_fbLeftCount_time (cap (r k)) (buf (r k)) (N0 (r k) ω)
        (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1
        (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω)).2.1) hη_cont hQ_unif hw₃_m hw₃_mem hw₃_sub
  have hw₂_env : ∀ᵐ u ∂(volume.restrict (Icc 0 T)),
      (if 0 < η u then (1 : ℝ) else 0) ≤ w₂ u ∧ w₂ u ≤ 1 := by
    refine subseq_nonProm_w2_env hT (R_k := fun k t ↦ D_k k t - B_k k t) (Q_k := Q_k)
      (R_lim := fun t ↦ D t - B_lim t) (fun k s hs t _ hst ↦ ?_) (fun k a b ha hab hb hpos ↦ ?_)
      (fun t ht ↦ (hD_unif.tendsto_at ht).sub (hBk_unif.tendsto_at ht)) hη_cont
      (fun t ht ↦ (hstate t ht).2.2.1) hQ_unif hd_m hd_nn hd_int hw₂_m hw₂_mem hw₂_zero hR_inc
    · have h := (fbStateAt_monotone (cap := cap (r k)) (buf := buf (r k)) (N0 := N0 (r k) ω)
        (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1
        (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) (hω_V0b (r k)) (hω_V (r k))).2.2.2.2.2
        hs.1 hst
      dsimp only [D_k, B_k]; rw [← sub_div, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    · have hne0 : r k ≠ 0 := fun hz ↦ by simp [D_k, B_k, hz] at hpos
      have hr_pos' : (0 : ℝ) < r k := by exact_mod_cast Nat.pos_of_ne_zero hne0
      have hnum_pos : 0 < (fbDepCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
          (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
          (fun i ↦ V (r k) i ω) b : ℝ) - (fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω)
          (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
          (fun i ↦ V (r k) i ω) b : ℝ) -
          ((fbDepCount (cap (r k)) (buf (r k)) (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω)
          (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) a : ℝ) -
          (fbPromCount (cap (r k)) (buf (r k)) (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω)
          (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) a : ℝ)) := by
        dsimp only [D_k, B_k] at hpos; rw [← sub_div, ← sub_div, ← sub_div, div_pos_iff] at hpos
        rcases hpos with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact absurd hr_pos' h2.not_gt
      let lb := (fbStateAt (cap (r k)) (buf (r k)) (N0 (r k) ω) (fun q ↦ V0srv (r k) q ω)
        (fun q ↦ V0buf (r k) q ω) (A (r k) ω) (fun i ↦ V (r k) i ω) b).depLog
      have hpref := (fbStateAt_prefix (cap := cap (r k)) (buf := buf (r k)) (N0 := N0 (r k) ω)
        (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (hω_ord (r k)).1
        (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) (hω_V0b (r k)) (hω_V (r k)) ha hab).1
      have hcnt_sub (l : List FBDepRec) :
          (l.length : ℝ) - (l.countP (·.prom) : ℝ) = (l.countP (fun e ↦ !e.prom) : ℝ) := by
        induction l with
        | nil => simp
        | cons e es ih =>
          simp only [List.length_cons, List.countP_cons, Nat.cast_add, Nat.cast_one]
          cases e.prom <;> simp <;> linarith
      have hcnt_diff (l : List FBDepRec) :
          (l.countP (fun e ↦ !e.prom) : ℝ) -
            ((l.filter (fun e ↦ fbCmp false e.time a)).countP (fun e ↦ !e.prom) : ℝ) =
            (l.countP (fun e ↦ !fbCmp false e.time a && !e.prom) : ℝ) := by
        rw [List.countP_filter]; induction l with
        | nil => simp
        | cons e es ih =>
          simp only [List.countP_cons]; cases fbCmp false e.time a <;> cases e.prom <;>
            simp <;> linarith
      rw [fbDepCount_def, fbPromCount_def, fbDepCount_def, fbPromCount_def, hpref] at hnum_pos
      change (lb.length : ℝ) - (lb.countP (·.prom) : ℝ) -
        (((lb.filter (fun e ↦ fbCmp false e.time a)).length : ℝ) -
          ((lb.filter (fun e ↦ fbCmp false e.time a)).countP (·.prom) : ℝ)) > 0 at hnum_pos
      rw [hcnt_sub, hcnt_sub, hcnt_diff] at hnum_pos
      have hcnt_pos : 0 < lb.countP (fun e ↦ !fbCmp false e.time a && !e.prom) := by
        exact_mod_cast hnum_pos
      obtain ⟨e, he_mem, he_pred⟩ := List.countP_pos_iff.mp hcnt_pos
      simp only [Bool.and_eq_true, Bool.not_eq_true', fbCmp_false, decide_eq_false_iff_not,
        not_le] at he_pred
      have he_le_b : e.time ≤ b := by
        have hl := (fbRunSteps_log_cmp (cap := cap (r k)) (buf := buf (r k)) (N0 := N0 (r k) ω)
          (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (A (r k) ω)
          (fun i ↦ V (r k) i ω) false b (fbFuel (N0 (r k) ω) (A (r k) ω) b)).1 e he_mem
        rw [fbCmp_false, decide_eq_true_eq] at hl; exact hl
      have hq0 := fbBufCount_eq_zero_of_not_prom (cap := cap (r k)) (buf := buf (r k))
        (N0 := N0 (r k) ω) (fun q ↦ V0srv (r k) q ω) (fun q ↦ V0buf (r k) q ω) (hω_V0s (r k))
        (hω_V0b (r k)) (hω_ord (r k)).1 (hω_ord (r k)).2.2 (fun i ↦ V (r k) i ω) (hω_V (r k))
        he_mem he_pred.2
      exact ⟨e.time, ⟨he_pred.1, he_le_b⟩, by dsimp only [Q_k]; rw [hq0, Nat.cast_zero, zero_div]⟩
  exact ⟨φ, ρ, η, D, d, w₁, w₂, w₃, hφ_mono, hρ_cont, hη_cont, hD_cont, hd_m, hd_nn, hd_int,
    hw₁_m, hw₂_m, hw₃_m, hw₁_mem, hw₂_mem, hw₃_mem, hS_unif, hQ_unif, hD_unif, hw₁_sub, hw₃_sub,
    hBk_unif.congr_right fun t ht ↦ hB_int_eq t ht, hD_int_eq, hd_ae, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl, hD_volt,
    (hw₁_env.and (hw₂_env.and hw₃_env)).mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, hstate⟩

end GeneralSubsequentialFluidLimit

section Specializations

/-- `(c, β)`-scaled subsequential fluid limit for the finite-buffer $M_t/G/c_n/(c_n + b_n)$
queue with general initial conditions and empirical server survival convergence. -/
theorem finiteBuffer_subseq_fluidLimit_of_cap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {c β : ℝ} (hc : 0 < c) {cap buf : ℕ → ℕ} (hbuf_pos : ∀ n, 0 < buf n)
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (hbuf_lim : Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Icc 0 (c + β)) {N0 : ℕ → Ω → ℕ} (hN0_meas : ∀ n, Measurable (N0 n))
    (hN0_le : ∀ n ω, N0 n ω ≤ cap n + buf n)
    (hN0_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n ω : ℝ) / (n : ℝ)) atTop (𝓝 r₀))
    {V0srv V0buf : ℕ → ℕ → Ω → ℝ} (hV0srv_meas : ∀ n r, Measurable (V0srv n r))
    (hV0srv_indep : ∀ n, iIndepFun (V0srv n) P)
    (hN0_V0srv_indep : ∀ n, IndepFun (N0 n) (fun ω r ↦ V0srv n r ω) P)
    {F_meas : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (F_meas n)]
    (hF_pos : ∀ n, F_meas n (Iic 0) = 0)
    (hV0srv_law : ∀ n r, HasLaw (V0srv n r) (F_meas n) P)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
    (hF_unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |cdf (F_meas n) t - cdf F_lim t| ≤ ε)
    (hV0buf_meas : ∀ n r, Measurable (V0buf n r)) (hV0buf_indep : ∀ n, iIndepFun (V0buf n) P)
    (hV0buf_law : ∀ n r, HasLaw (V0buf n r) G P)
    {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
    (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
    (hInit_V0buf : ∀ n,
      IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω)) (fun ω r ↦ V0buf n r ω) P)
    (hInitA : ∀ n,
      IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω)) (A n) P)
    (hInitA_V : ∀ n,
      IndepFun (fun ω ↦ ((N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω), A n ω))
        (fun ω i ↦ V n i ω) P)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ → ℕ), StrictMono m →
      ∃ (φ : ℕ → ℕ) (ρ η D d w₁ w₂ w₃ : ℝ → ℝ),
        StrictMono φ ∧ ContinuousOn ρ (Icc 0 T) ∧ ContinuousOn η (Icc 0 T) ∧
        ContinuousOn D (Icc 0 T) ∧ Measurable d ∧ (∀ t, 0 ≤ d t) ∧
        IntegrableOn d (Ioc 0 T) volume ∧ Measurable w₁ ∧ Measurable w₂ ∧ Measurable w₃ ∧
        (∀ t, w₁ t ∈ Icc 0 1) ∧ (∀ t, w₂ t ∈ Icc 0 1) ∧ (∀ t, w₃ t ∈ Icc 0 1) ∧
        TendstoUniformlyOn (fun k t ↦ (fbSrvCount (cap (m (φ k))) (buf (m (φ k)))
          (N0 (m (φ k)) ω) (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
          (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ))
          ρ atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ (fbBufCount (cap (m (φ k))) (buf (m (φ k)))
          (N0 (m (φ k)) ω) (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
          (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ))
          η atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ (fbDepCount (cap (m (φ k))) (buf (m (φ k)))
          (N0 (m (φ k)) ω) (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
          (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ))
          D atTop (Icc 0 T) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if fbSrvLeftCount (cap (m (φ k))) (buf (m (φ k))) (N0 (m (φ k)) ω)
                (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
                (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u < cap (m (φ k))
              then (1 : ℝ) else 0)) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₁ u))) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if fbBufLeftCount (cap (m (φ k))) (buf (m (φ k))) (N0 (m (φ k)) ω)
                (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
                (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u < buf (m (φ k))
              then (1 : ℝ) else 0)) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₃ u))) ∧
        TendstoUniformlyOn (fun k t ↦ (fbPromCount (cap (m (φ k))) (buf (m (φ k)))
          (N0 (m (φ k)) ω) (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
          (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ))
          (fun t ↦ ∫ u in Ioc 0 t, w₂ u * d u) atTop (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, d u) ∧
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          d t = min r₀ c * f t + (∫ u in Ioc 0 t, g (t - u) * w₁ u * lam u) +
            ∫ u in Ioc 0 t, g (t - u) * w₂ u * d u) ∧
        (∀ t ∈ Icc 0 T,
          ρ t = min r₀ c * (1 - (cdf F_lim t : ℝ)) +
            (∫ u in Ioc 0 t, w₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) +
            ∫ u in Ioc 0 t, w₂ u * (1 - (cdf G (t - u) : ℝ)) * d u) ∧
        (∀ t ∈ Icc 0 T,
          η t = max (r₀ - c) 0 + (∫ u in Ioc 0 t, (w₃ u - w₁ u) * lam u) -
            ∫ u in Ioc 0 t, w₂ u * d u) ∧
        (∀ t ∈ Icc 0 T,
          D t = min r₀ c * (cdf F_lim t : ℝ) +
            (∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) +
            ∫ u in Ioc 0 t, w₂ u * (cdf G (t - u) : ℝ) * d u) ∧
        (∀ᵐ u ∂(volume.restrict (Icc 0 T)),
          ((if ρ u < c then (1 : ℝ) else 0) ≤ w₁ u ∧ w₁ u ≤ 1) ∧
          ((if 0 < η u then (1 : ℝ) else 0) ≤ w₂ u ∧ w₂ u ≤ 1) ∧
          ((if η u < β then (1 : ℝ) else 0) ≤ w₃ u ∧ w₃ u ≤ 1)) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c ∧ 0 ≤ η t ∧ η t ≤ β ∧ η t * (c - ρ t) = 0) := by
  have hV0srv_pos : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ r < min (N0 n ω) (cap n), 0 < V0srv n r ω :=
    (ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun r ↦
      ae_pos_of_measure_Iic_zero (hF_pos n) (hV0srv_meas n r) (hV0srv_law n r)).mono
      fun _ h n r _ ↦ h n r
  let K (n : ℕ) (ω : Ω) : ℕ := min (N0 n ω) (cap n)
  have hK_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (K n ω : ℝ) / n) atTop (𝓝 (min r₀ c)) :=
    hN0_lim.mono fun ω hω ↦ (hω.min hcap_lim).congr fun n ↦ by
      dsimp only [K]; rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]
  have hsurv := tendsto_sup_empiricalSurvival_ae (fun n ↦ (hN0_meas n).min measurable_const)
    hV0srv_meas hV0srv_indep (fun n ↦ (hN0_V0srv_indep n).comp
      (Measurable.of_discrete : Measurable fun k : ℕ ↦ min k (cap n)) measurable_id)
    hV0srv_law hF_unif (le_min hr₀.1 hc.le) hK_lim
  have hinitSrv_conv : ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ ((List.range (min (N0 n ω) (cap n))).countP
        (fun r ↦ decide (t < V0srv n r ω)) : ℝ) / n)
      (fun t ↦ min r₀ c * (1 - (cdf F_lim t : ℝ))) atTop (Icc 0 T) := by
    filter_upwards [hsurv] with ω hω
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [hω (ε / 2) (half_pos hε)] with n hn t _
    have hn_t := hn t
    rw [Real.dist_eq, abs_sub_comm, countP_range_cast_eq_sum]
    have hsum : (∑ r ∈ Finset.range (min (N0 n ω) (cap n)),
        if decide (t < V0srv n r ω) then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.range (min (N0 n ω) (cap n)), if t < V0srv n r ω then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp_all
    rw [hsum, div_eq_mul_inv, mul_comm _ ((n : ℝ)⁻¹), ← one_div]
    exact hn_t.trans_lt (half_lt_self hε)
  have hinitDep_conv : ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n t ↦ ((List.range (min (N0 n ω) (cap n))).countP
        (fun r ↦ decide (V0srv n r ω ≤ t)) : ℝ) / n)
      (fun t ↦ min r₀ c * (cdf F_lim t : ℝ)) atTop (Icc 0 T) := by
    have hK_unif : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n (_ : ℝ) ↦ (K n ω : ℝ) / n)
        (fun _ ↦ min r₀ c) atTop (Icc 0 T) := hK_lim.mono fun ω hω ↦ by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp hω) ε hε)] with n hn _ _
      rw [dist_comm]; exact hn
    filter_upwards [hK_unif, hinitSrv_conv] with ω hK_u hS_u
    refine ((hK_u.sub hS_u).congr_right fun t _ ↦ by
      dsimp only [Pi.sub_apply]; ring).congr (Eventually.of_forall fun n t _ ↦ ?_)
    dsimp only [Pi.sub_apply, K]
    have htot := congrArg (Nat.cast : ℕ → ℝ) (countP_compl_add (min (N0 n ω) (cap n))
      (fun r ↦ decide (V0srv n r ω ≤ t)) (fun r ↦ decide (t < V0srv n r ω)) fun r ↦ by
        by_cases h : V0srv n r ω ≤ t
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h])
    rw [Nat.cast_add] at htot
    rw [← sub_div]; congr 1; linarith
  have hinitBuf_conv : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ((N0 n ω - cap n : ℕ) : ℝ) / n) atTop (𝓝 (max (r₀ - c) 0)) :=
    hN0_lim.mono fun ω hω ↦ ((hω.sub hcap_lim).max tendsto_const_nhds).congr'
      (eventually_atTop.mpr ⟨1, fun n _ ↦ by
        dsimp only
        by_cases hle : cap n ≤ N0 n ω
        · rw [Nat.cast_sub hle, sub_div, max_eq_left (sub_nonneg.mpr
            (div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg n)))]
        · have hlt := Nat.lt_of_not_ge hle; rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero,
            zero_div, max_eq_right (sub_nonpos.mpr (div_le_div_of_nonneg_right
              (by exact_mod_cast hlt.le) (Nat.cast_nonneg n)))]⟩)
  exact finiteBuffer_subseq_fluidLimit_of_cap_gen hlam_meas hlam_nn hlam_int hG hc hbuf_pos
    hcap_lim hbuf_lim hN0_meas hN0_le hV0srv_meas hV0buf_meas hV0buf_indep hV0buf_law hV0srv_pos
    hA_prm hV_meas hV_indep hV_law hInit_V0buf hInitA hInitA_V hr₀ hF_lim hT hinitSrv_conv
    hinitDep_conv hinitBuf_conv

/-- Subsequential fluid limit for the unit-capacity finite-buffer $M_t/G/n/(n + b_n)$ queue
with general initial conditions and empirical server survival convergence. -/
theorem finiteBuffer_subseq_fluidLimit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {β : ℝ} {buf : ℕ → ℕ} (hbuf_pos : ∀ n, 0 < buf n)
    (hbuf_lim : Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Icc 0 (1 + β)) {N0 : ℕ → Ω → ℕ} (hN0_meas : ∀ n, Measurable (N0 n))
    (hN0_le : ∀ n ω, N0 n ω ≤ n + buf n)
    (hN0_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n ω : ℝ) / (n : ℝ)) atTop (𝓝 r₀))
    {V0srv V0buf : ℕ → ℕ → Ω → ℝ} (hV0srv_meas : ∀ n r, Measurable (V0srv n r))
    (hV0srv_indep : ∀ n, iIndepFun (V0srv n) P)
    (hN0_V0srv_indep : ∀ n, IndepFun (N0 n) (fun ω r ↦ V0srv n r ω) P)
    {F_meas : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (F_meas n)]
    (hF_pos : ∀ n, F_meas n (Iic 0) = 0)
    (hV0srv_law : ∀ n r, HasLaw (V0srv n r) (F_meas n) P)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
    (hF_unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |cdf (F_meas n) t - cdf F_lim t| ≤ ε)
    (hV0buf_meas : ∀ n r, Measurable (V0buf n r)) (hV0buf_indep : ∀ n, iIndepFun (V0buf n) P)
    (hV0buf_law : ∀ n r, HasLaw (V0buf n r) G P)
    {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
    (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
    (hInit_V0buf : ∀ n,
      IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω)) (fun ω r ↦ V0buf n r ω) P)
    (hInitA : ∀ n,
      IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω)) (A n) P)
    (hInitA_V : ∀ n,
      IndepFun (fun ω ↦ ((N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω), A n ω))
        (fun ω i ↦ V n i ω) P)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ → ℕ), StrictMono m →
      ∃ (φ : ℕ → ℕ) (ρ η D d w₁ w₂ w₃ : ℝ → ℝ),
        StrictMono φ ∧ ContinuousOn ρ (Icc 0 T) ∧ ContinuousOn η (Icc 0 T) ∧
        ContinuousOn D (Icc 0 T) ∧ Measurable d ∧ (∀ t, 0 ≤ d t) ∧
        IntegrableOn d (Ioc 0 T) volume ∧ Measurable w₁ ∧ Measurable w₂ ∧ Measurable w₃ ∧
        (∀ t, w₁ t ∈ Icc 0 1) ∧ (∀ t, w₂ t ∈ Icc 0 1) ∧ (∀ t, w₃ t ∈ Icc 0 1) ∧
        TendstoUniformlyOn (fun k t ↦ (fbSrvCount (m (φ k)) (buf (m (φ k))) (N0 (m (φ k)) ω)
          (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω) (A (m (φ k)) ω)
          (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ)) ρ atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ (fbBufCount (m (φ k)) (buf (m (φ k))) (N0 (m (φ k)) ω)
          (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω) (A (m (φ k)) ω)
          (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ)) η atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ (fbDepCount (m (φ k)) (buf (m (φ k))) (N0 (m (φ k)) ω)
          (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω) (A (m (φ k)) ω)
          (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ)) D atTop (Icc 0 T) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if fbSrvLeftCount (m (φ k)) (buf (m (φ k))) (N0 (m (φ k)) ω)
                (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
                (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u < m (φ k)
              then (1 : ℝ) else 0)) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₁ u))) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if fbBufLeftCount (m (φ k)) (buf (m (φ k))) (N0 (m (φ k)) ω)
                (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω)
                (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u < buf (m (φ k))
              then (1 : ℝ) else 0)) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₃ u))) ∧
        TendstoUniformlyOn (fun k t ↦ (fbPromCount (m (φ k)) (buf (m (φ k))) (N0 (m (φ k)) ω)
          (fun r ↦ V0srv (m (φ k)) r ω) (fun r ↦ V0buf (m (φ k)) r ω) (A (m (φ k)) ω)
          (fun i ↦ V (m (φ k)) i ω) t : ℝ) / (m (φ k) : ℝ))
          (fun t ↦ ∫ u in Ioc 0 t, w₂ u * d u) atTop (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, d u) ∧
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          d t = min r₀ 1 * f t + (∫ u in Ioc 0 t, g (t - u) * w₁ u * lam u) +
            ∫ u in Ioc 0 t, g (t - u) * w₂ u * d u) ∧
        (∀ t ∈ Icc 0 T,
          ρ t = min r₀ 1 * (1 - (cdf F_lim t : ℝ)) +
            (∫ u in Ioc 0 t, w₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) +
            ∫ u in Ioc 0 t, w₂ u * (1 - (cdf G (t - u) : ℝ)) * d u) ∧
        (∀ t ∈ Icc 0 T,
          η t = max (r₀ - 1) 0 + (∫ u in Ioc 0 t, (w₃ u - w₁ u) * lam u) -
            ∫ u in Ioc 0 t, w₂ u * d u) ∧
        (∀ t ∈ Icc 0 T,
          D t = min r₀ 1 * (cdf F_lim t : ℝ) +
            (∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) +
            ∫ u in Ioc 0 t, w₂ u * (cdf G (t - u) : ℝ) * d u) ∧
        (∀ᵐ u ∂(volume.restrict (Icc 0 T)),
          ((if ρ u < 1 then (1 : ℝ) else 0) ≤ w₁ u ∧ w₁ u ≤ 1) ∧
          ((if 0 < η u then (1 : ℝ) else 0) ≤ w₂ u ∧ w₂ u ≤ 1) ∧
          ((if η u < β then (1 : ℝ) else 0) ≤ w₃ u ∧ w₃ u ≤ 1)) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ 1 ∧ 0 ≤ η t ∧ η t ≤ β ∧ η t * (1 - ρ t) = 0) :=
  finiteBuffer_subseq_fluidLimit_of_cap hlam_meas hlam_nn hlam_int hG zero_lt_one hbuf_pos
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
      (div_self (by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0)).symm⟩))
    hbuf_lim hr₀ hN0_meas hN0_le hN0_lim hV0srv_meas hV0srv_indep hN0_V0srv_indep hF_pos
    hV0srv_law hF_lim hF_unif hV0buf_meas hV0buf_indep hV0buf_law hA_prm hV_meas hV_indep hV_law
    hInit_V0buf hInitA hInitA_V hT

/-- Empty-start `(c, β)`-scaled subsequential fluid limit for the finite-buffer
$M_t/G/c_n/(c_n + b_n)$ queue. -/
theorem finiteBuffer_subseq_fluidLimit_of_cap_empty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) {cap buf : ℕ → ℕ} (hbuf_pos : ∀ n, 0 < buf n)
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (hbuf_lim : Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
    (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
    (hAV_indep : ∀ n, IndepFun (A n) (fun ω i ↦ V n i ω) P)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ → ℕ), StrictMono m →
      ∃ (φ : ℕ → ℕ) (ρ η D d w₁ w₂ w₃ : ℝ → ℝ),
        StrictMono φ ∧ ContinuousOn ρ (Icc 0 T) ∧ ContinuousOn η (Icc 0 T) ∧
        ContinuousOn D (Icc 0 T) ∧ Measurable d ∧ (∀ t, 0 ≤ d t) ∧
        IntegrableOn d (Ioc 0 T) volume ∧ Measurable w₁ ∧ Measurable w₂ ∧ Measurable w₃ ∧
        (∀ t, w₁ t ∈ Icc 0 1) ∧ (∀ t, w₂ t ∈ Icc 0 1) ∧ (∀ t, w₃ t ∈ Icc 0 1) ∧
        TendstoUniformlyOn (fun k t ↦ (fbSrvCount (cap (m (φ k))) (buf (m (φ k))) 0
          (fun _ ↦ 0) (fun _ ↦ 0) (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) /
          (m (φ k) : ℝ)) ρ atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ (fbBufCount (cap (m (φ k))) (buf (m (φ k))) 0
          (fun _ ↦ 0) (fun _ ↦ 0) (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) /
          (m (φ k) : ℝ)) η atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ (fbDepCount (cap (m (φ k))) (buf (m (φ k))) 0
          (fun _ ↦ 0) (fun _ ↦ 0) (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) /
          (m (φ k) : ℝ)) D atTop (Icc 0 T) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if fbSrvLeftCount (cap (m (φ k))) (buf (m (φ k))) 0 (fun _ ↦ 0) (fun _ ↦ 0)
                (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u < cap (m (φ k))
              then (1 : ℝ) else 0)) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₁ u))) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if fbBufLeftCount (cap (m (φ k))) (buf (m (φ k))) 0 (fun _ ↦ 0) (fun _ ↦ 0)
                (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u < buf (m (φ k))
              then (1 : ℝ) else 0)) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₃ u))) ∧
        TendstoUniformlyOn (fun k t ↦ (fbPromCount (cap (m (φ k))) (buf (m (φ k))) 0
          (fun _ ↦ 0) (fun _ ↦ 0) (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) /
          (m (φ k) : ℝ)) (fun t ↦ ∫ u in Ioc 0 t, w₂ u * d u) atTop (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, d u) ∧
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          d t = (∫ u in Ioc 0 t, g (t - u) * w₁ u * lam u) +
            ∫ u in Ioc 0 t, g (t - u) * w₂ u * d u) ∧
        (∀ t ∈ Icc 0 T,
          ρ t = (∫ u in Ioc 0 t, w₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) +
            ∫ u in Ioc 0 t, w₂ u * (1 - (cdf G (t - u) : ℝ)) * d u) ∧
        (∀ t ∈ Icc 0 T,
          η t = (∫ u in Ioc 0 t, (w₃ u - w₁ u) * lam u) - ∫ u in Ioc 0 t, w₂ u * d u) ∧
        (∀ t ∈ Icc 0 T,
          D t = (∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) +
            ∫ u in Ioc 0 t, w₂ u * (cdf G (t - u) : ℝ) * d u) ∧
        (∀ᵐ u ∂(volume.restrict (Icc 0 T)),
          ((if ρ u < c then (1 : ℝ) else 0) ≤ w₁ u ∧ w₁ u ≤ 1) ∧
          ((if 0 < η u then (1 : ℝ) else 0) ≤ w₂ u ∧ w₂ u ≤ 1) ∧
          ((if η u < β then (1 : ℝ) else 0) ≤ w₃ u ∧ w₃ u ≤ 1)) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c ∧ 0 ≤ η t ∧ η t ≤ β ∧ η t * (c - ρ t) = 0) := by
  let P_row : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ G)
  let P_mat : Measure (ℕ → ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ P_row)
  let P' : Measure (Ω × (ℕ → ℕ → ℝ)) := P.prod P_mat
  let V0buf' (n r : ℕ) (p : Ω × (ℕ → ℕ → ℝ)) : ℝ := p.2 n r
  have hV0buf'_m (n r : ℕ) : Measurable (V0buf' n r) :=
    (measurable_pi_apply r).comp ((measurable_pi_apply n).comp measurable_snd)
  have hmp_row (n : ℕ) : MeasurePreserving (fun p : Ω × (ℕ → ℕ → ℝ) ↦ p.2 n) P' P_row :=
    (measurePreserving_eval_infinitePi n (μ := fun _ : ℕ ↦ P_row)).comp measurePreserving_snd
  have hV0buf'_ind (n : ℕ) : iIndepFun (V0buf' n) P' := by
    change iIndepFun (fun r p ↦ (fun r (f : ℕ → ℝ) ↦ f r) r (p.2 n)) P'
    exact iIndepFun_comp_measurePreserving (hmp_row n) (fun r ↦ measurable_pi_apply r)
      (iIndepFun_infinitePi fun _ ↦ measurable_id)
  have hV0buf'_law (n r : ℕ) : HasLaw (V0buf' n r) G P' :=
    ((measurePreserving_eval_infinitePi r (μ := fun _ : ℕ ↦ G)).comp (hmp_row n)).hasLaw
  have hA'_prm (n : ℕ) : TauCeti.Probability.IsPoissonRandomMeasure P' (fun p ↦ A n p.1)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))) :=
    (hA_prm n).of_identDistrib ((hA_prm n).measurable.comp measurable_fst)
      ((HasLaw.id.identDistrib measurePreserving_fst.hasLaw).comp (hA_prm n).measurable)
  have hV'_m (n i : ℕ) : Measurable (fun p : Ω × (ℕ → ℕ → ℝ) ↦ V n i p.1) :=
    (hV_meas n i).comp measurable_fst
  have hV'_ind (n : ℕ) : iIndepFun (fun i (p : Ω × (ℕ → ℕ → ℝ)) ↦ V n i p.1) P' :=
    iIndepFun_comp_measurePreserving measurePreserving_fst (hV_meas n) (hV_indep n)
  have hV'_law (n i : ℕ) : HasLaw (fun p : Ω × (ℕ → ℕ → ℝ) ↦ V n i p.1) G P' :=
    (hV_law n i).comp measurePreserving_fst.hasLaw
  have hInit_V0buf' (n : ℕ) : IndepFun (fun _ : Ω × (ℕ → ℕ → ℝ) ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ)))
      (fun p r ↦ V0buf' n r p) P' := indepFun_const_left _ _
  have hInitA' (n : ℕ) : IndepFun (fun p : Ω × (ℕ → ℕ → ℝ) ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ),
      fun r ↦ V0buf' n r p)) (fun p ↦ A n p.1) P' := by
    have hg : Measurable (fun q : ℕ → ℕ → ℝ ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ), fun r ↦ q n r)) :=
      measurable_const.prodMk (measurable_const.prodMk
        (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply r).comp (measurable_pi_apply n)))
    exact (indepFun_prod (hA_prm n).measurable hg).symm
  have hInitA_V' (n : ℕ) : IndepFun (fun p : Ω × (ℕ → ℕ → ℝ) ↦ (((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ),
      fun r ↦ V0buf' n r p), A n p.1)) (fun p i ↦ V n i p.1) P' := by
    let g_mat : (ℕ → ℕ → ℝ) → ℕ × (ℕ → ℝ) × (ℕ → ℝ) :=
      fun q ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ), fun r ↦ q n r)
    have hg : Measurable g_mat := measurable_const.prodMk (measurable_const.prodMk
      (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply r).comp (measurable_pi_apply n)))
    exact indepFun_prod_snd_fst (hA_prm n).measurable (measurable_pi_iff.mpr (hV_meas n))
      hg (hAV_indep n)
  have hgen := finiteBuffer_subseq_fluidLimit_of_cap_gen hlam_meas hlam_nn hlam_int hG hc
    hbuf_pos hcap_lim hbuf_lim (fun _ ↦ measurable_const) (fun n _ ↦ Nat.zero_le _)
    (fun _ _ ↦ measurable_const) hV0buf'_m hV0buf'_ind hV0buf'_law (ae_of_all _ fun _ _ _ h ↦
      by simp at h) hA'_prm hV'_m hV'_ind hV'_law hInit_V0buf' hInitA' hInitA_V' (r₀ := 0)
    ⟨le_rfl, (add_pos hc hβ).le⟩ hG hT (ae_of_all _ fun _ ↦ by
      simp only [Nat.min_eq_left (Nat.zero_le _), List.range_zero, List.countP_nil, Nat.cast_zero,
        zero_div, min_eq_left hc.le, zero_mul]
      exact (tendsto_const_nhds (x := (0 : ℝ))).tendstoUniformlyOn_const (Icc 0 T))
    (ae_of_all _ fun _ ↦ by
      simp only [Nat.min_eq_left (Nat.zero_le _), List.range_zero, List.countP_nil, Nat.cast_zero,
        zero_div, min_eq_left hc.le, zero_mul]
      exact (tendsto_const_nhds (x := (0 : ℝ))).tendstoUniformlyOn_const (Icc 0 T))
    (ae_of_all _ fun _ ↦ by simp [hc.le])
  have hae := Measure.ae_ae_of_ae_prod hgen
  refine hae.mono fun ω hω m hm_mono ↦ ?_
  obtain ⟨y, hy⟩ := hω.exists
  obtain ⟨φ, ρ, η, D, d, w₁, w₂, w₃, hφ, hρ, hη, hD, hd_m, hd_nn, hd_int, hw₁_m, hw₂_m, hw₃_m,
    hw₁_mem, hw₂_mem, hw₃_mem, hS, hQ, hDc, hw₁_l, hw₃_l, hP, hD_int, hd_eq, hρ_eq, hη_eq, hD_eq,
    h_env, h_st⟩ := hy m hm_mono
  have hc_ind (n : ℕ) (t : ℝ) := fbCounts_zero_N0_indep_V0buf (cap n) (buf n) (fun _ ↦ 0)
    (fun r ↦ V0buf' n r (ω, y)) (A n ω) (fun i ↦ V n i ω) t
  refine ⟨φ, ρ, η, D, d, w₁, w₂, w₃, hφ, hρ, hη, hD, hd_m, hd_nn, hd_int, hw₁_m, hw₂_m, hw₃_m,
    hw₁_mem, hw₂_mem, hw₃_mem, ?_, ?_, ?_, ?_, ?_, ?_, hD_int, ?_, ?_, ?_, ?_, h_env, h_st⟩
  · exact hS.congr (Eventually.of_forall fun k t _ ↦ by simp only [(hc_ind (m (φ k)) t).1])
  · exact hQ.congr (Eventually.of_forall fun k t _ ↦ by simp only [(hc_ind (m (φ k)) t).2.1])
  · exact hDc.congr (Eventually.of_forall fun k t _ ↦ by simp only [(hc_ind (m (φ k)) t).2.2.1])
  · intro ψ hψ
    refine (hw₁_l ψ hψ).congr fun k ↦ setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    dsimp only; rw [(hc_ind (m (φ k)) u).2.2.2.2.1]
  · intro ψ hψ
    refine (hw₃_l ψ hψ).congr fun k ↦ setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    dsimp only; rw [(hc_ind (m (φ k)) u).2.2.2.2.2]
  · exact hP.congr (Eventually.of_forall fun k t _ ↦ by simp only [(hc_ind (m (φ k)) t).2.2.2.1])
  · filter_upwards [hd_eq] with t ht
    simpa only [min_eq_left hc.le, zero_mul, zero_add] using ht
  · intro t ht; simpa only [min_eq_left hc.le, zero_mul, zero_add] using hρ_eq t ht
  · intro t ht
    simpa only [max_eq_right (sub_nonpos.mpr hc.le), zero_add] using hη_eq t ht
  · intro t ht; simpa only [min_eq_left hc.le, zero_mul, zero_add] using hD_eq t ht

/-- Empty-start subsequential fluid limit for the finite-buffer $M_t/G/n/(n + b_n)$ queue
(`\label{prop:weaklimits}`). -/
theorem finiteBuffer_subseq_fluidLimit_empty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : ∀ T ≥ 0, IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {β : ℝ} (hβ : 0 < β) {buf : ℕ → ℕ} (hbuf_pos : ∀ n, 0 < buf n)
    (hbuf_lim : Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 β))
    {A : ℕ → Ω → Measure ℝ}
    (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
    {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
    (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
    (hAV_indep : ∀ n, IndepFun (A n) (fun ω i ↦ V n i ω) P)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ → ℕ), StrictMono m →
      ∃ (φ : ℕ → ℕ) (ρ η D d w₁ w₂ w₃ : ℝ → ℝ),
        StrictMono φ ∧ ContinuousOn ρ (Icc 0 T) ∧ ContinuousOn η (Icc 0 T) ∧
        ContinuousOn D (Icc 0 T) ∧ Measurable d ∧ (∀ t, 0 ≤ d t) ∧
        IntegrableOn d (Ioc 0 T) volume ∧ Measurable w₁ ∧ Measurable w₂ ∧ Measurable w₃ ∧
        (∀ t, w₁ t ∈ Icc 0 1) ∧ (∀ t, w₂ t ∈ Icc 0 1) ∧ (∀ t, w₃ t ∈ Icc 0 1) ∧
        TendstoUniformlyOn (fun k t ↦ (fbSrvCount (m (φ k)) (buf (m (φ k))) 0
          (fun _ ↦ 0) (fun _ ↦ 0) (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) /
          (m (φ k) : ℝ)) ρ atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ (fbBufCount (m (φ k)) (buf (m (φ k))) 0
          (fun _ ↦ 0) (fun _ ↦ 0) (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) /
          (m (φ k) : ℝ)) η atTop (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ (fbDepCount (m (φ k)) (buf (m (φ k))) 0
          (fun _ ↦ 0) (fun _ ↦ 0) (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) /
          (m (φ k) : ℝ)) D atTop (Icc 0 T) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if fbSrvLeftCount (m (φ k)) (buf (m (φ k))) 0 (fun _ ↦ 0) (fun _ ↦ 0)
                (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u < m (φ k)
              then (1 : ℝ) else 0)) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₁ u))) ∧
        (∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
          Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u *
            (if fbBufLeftCount (m (φ k)) (buf (m (φ k))) 0 (fun _ ↦ 0) (fun _ ↦ 0)
                (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) u < buf (m (φ k))
              then (1 : ℝ) else 0)) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₃ u))) ∧
        TendstoUniformlyOn (fun k t ↦ (fbPromCount (m (φ k)) (buf (m (φ k))) 0
          (fun _ ↦ 0) (fun _ ↦ 0) (A (m (φ k)) ω) (fun i ↦ V (m (φ k)) i ω) t : ℝ) /
          (m (φ k) : ℝ)) (fun t ↦ ∫ u in Ioc 0 t, w₂ u * d u) atTop (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, d u) ∧
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          d t = (∫ u in Ioc 0 t, g (t - u) * w₁ u * lam u) +
            ∫ u in Ioc 0 t, g (t - u) * w₂ u * d u) ∧
        (∀ t ∈ Icc 0 T,
          ρ t = (∫ u in Ioc 0 t, w₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) +
            ∫ u in Ioc 0 t, w₂ u * (1 - (cdf G (t - u) : ℝ)) * d u) ∧
        (∀ t ∈ Icc 0 T,
          η t = (∫ u in Ioc 0 t, (w₃ u - w₁ u) * lam u) - ∫ u in Ioc 0 t, w₂ u * d u) ∧
        (∀ t ∈ Icc 0 T,
          D t = (∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) +
            ∫ u in Ioc 0 t, w₂ u * (cdf G (t - u) : ℝ) * d u) ∧
        (∀ᵐ u ∂(volume.restrict (Icc 0 T)),
          ((if ρ u < 1 then (1 : ℝ) else 0) ≤ w₁ u ∧ w₁ u ≤ 1) ∧
          ((if 0 < η u then (1 : ℝ) else 0) ≤ w₂ u ∧ w₂ u ≤ 1) ∧
          ((if η u < β then (1 : ℝ) else 0) ≤ w₃ u ∧ w₃ u ≤ 1)) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ 1 ∧ 0 ≤ η t ∧ η t ≤ β ∧ η t * (1 - ρ t) = 0) :=
  finiteBuffer_subseq_fluidLimit_of_cap_empty hlam_meas hlam_nn hlam_int hG zero_lt_one hβ hbuf_pos
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
      (div_self (by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0)).symm⟩))
    hbuf_lim hA_prm hV_meas hV_indep hV_law hAV_indep hT

end Specializations

end Papers.arxiv_2511_07650
