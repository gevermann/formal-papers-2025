module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.ConcreteModels
public import Papers.arxiv_2510_15473.MainResults
public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.SpectralModels

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2510_15473.CollisionEvents
import Papers.arxiv_2510_15473.ProcessProperties

/-!
# Section 2.3 & Section 7: Random Matching and Asynchronous Model Corollaries

Formalizes the random matching and asynchronous (single-edge) corollaries of Sections 2.3 and 7
(`arXiv:2510.15473v1`):
1. Random matching model (Corollary 3, Eq. (2.4), `Camera-Ready-arXiv-long.tex:766, 2309-2314`):
   `IsRandomMatchingModel.isGoodMatchingSeq`, `corRM_standard`, `corRM_hs`,
   `exists_corRM_standard`, `exists_corRM_hs`.
2. Asynchronous (single-edge) model (Section 2.3):
   `corAsync_standard`, `corAsync_hs`, `exists_corAsync_standard`, `exists_corAsync_hs`.

All proofs use standard Lean axioms only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section RandomMatchingCorollary

private lemma finite_subgraph_ra {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (Subgraph G) :=
  Finite.of_injective (fun H : Subgraph G ↦ (H.verts, H.Adj)) fun H₁ H₂ h ↦ by
    cases H₁; cases H₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private lemma measurableSingletonClass_pi_ra {ι α : Type*} [Finite ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] : MeasurableSingletonClass (ι → α) :=
  ⟨fun g ↦ (show ({g} : Set (ι → α)) = Set.pi Set.univ fun i ↦ {g i} by
    ext x; simp [funext_iff]) ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _⟩

private noncomputable def restrictedIntervalProdRA {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (a b : ℕ) (f : Finset.Icc a b → Subgraph G) : Matrix V V ℝ :=
  matrixProd (fun s ↦ if hs : s ∈ Finset.Icc a b then balancingMatrix (f ⟨s, hs⟩) else 1) a b

private lemma restrictedIntervalProdRA_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (a b : ℕ) :
    restrictedIntervalProdRA a b (fun i ↦ M i.1) =
      matrixProd (fun s ↦ balancingMatrix (M s)) a b := by
  by_cases hab : a ≤ b
  · simp only [restrictedIntervalProdRA, matrixProd_def, hab, ↓reduceIte]
    suffices ∀ len : ℕ, a + len ≤ b + 1 →
        matrixProdFrom (fun s ↦ if hs : s ∈ Finset.Icc a b then balancingMatrix (M s) else 1)
          a len = matrixProdFrom (fun s ↦ balancingMatrix (M s)) a len by
      exact this (b - a + 1) (by omega)
    intro len hlen
    induction len with
    | zero => simp
    | succ len ih =>
      rw [matrixProdFrom_succ, matrixProdFrom_succ, ih (by omega)]
      have hmem : a + len ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp [hmem]
  · simp [restrictedIntervalProdRA, matrixProd_of_lt, Nat.lt_of_not_ge hab]

private lemma measurable_rowDistSqUniform_ra {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} (hm : ∀ t, Measurable (M t))
    (a b : ℕ) (u : V) :
    Measurable (fun ω ↦
      rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) a b) u) := by
  have := finite_subgraph_ra G
  have := measurableSingletonClass_pi_ra (ι := Finset.Icc a b) (α := Subgraph G)
  have hf : Measurable (fun f : Finset.Icc a b → Subgraph G ↦
      rowDistSqUniform (restrictedIntervalProdRA a b f) u) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [show (fun ω ↦ rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) a b) u) =
      (fun f : Finset.Icc a b → Subgraph G ↦ rowDistSqUniform (restrictedIntervalProdRA a b f) u) ∘
        (fun ω i ↦ M i.1 ω) from funext fun ω ↦
    congrArg (rowDistSqUniform · u) (restrictedIntervalProdRA_eq (fun s ↦ M s ω) a b).symm]
  exact hf.comp (Measurable.of_eval fun i ↦ hm i.1)

private lemma inv_log11_add_inv_card_le_ra {V : Type*} [Fintype V]
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    (Real.log (Fintype.card V : ℝ) ^ 11)⁻¹ + (Fintype.card V : ℝ)⁻¹ ≤
      (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹ := by
  let x : ℝ := Real.log (Fintype.card V : ℝ)
  have hx14 : (10 ^ 14 : ℝ) ≤ x := hn
  have hx_pos : 0 < x := by linarith
  have hpoly := card_ge_poly14_of_le_log hn
  change (10 ^ 6 : ℝ) * x ^ 14 ≤ (Fintype.card V : ℝ) at hpoly
  have h1 : (x ^ 11)⁻¹ ≤ (1 / 2 : ℝ) * (x ^ 10)⁻¹ := by
    rw [show (1 / 2 : ℝ) * (x ^ 10)⁻¹ = (2 * x ^ 10)⁻¹ by ring]
    exact inv_anti₀ (by positivity) (by nlinarith [pow_pos hx_pos 10])
  have h2 : (Fintype.card V : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (x ^ 10)⁻¹ := by
    rw [show (1 / 2 : ℝ) * (x ^ 10)⁻¹ = (2 * x ^ 10)⁻¹ by ring]
    refine inv_anti₀ (by positivity) ?_
    have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ (by linarith)
    nlinarith [pow_pos hx_pos 10, show x ^ 14 = x ^ 10 * x ^ 4 by ring]
  linarith

private lemma large_n_thresholds_ra {δ n : ℝ} (hδ0 : 0 < δ)
    (hcard : Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33)) ≤ n) :
    10 ^ 14 ≤ Real.log n ∧ 20 ≤ δ * Real.log (Real.log n) ∧
      32 * Real.log (Real.log n) ≤ Real.log n ^ δ := by
  let B : ℝ := 20 / δ + 64 / δ ^ 2 + 33
  have hn_pos : 0 < n := lt_of_lt_of_le (Real.exp_pos _) hcard
  have hlog_ge : Real.exp B ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr hcard
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (Real.exp_pos _) hlog_ge
  have hy_ge : B ≤ Real.log (Real.log n) := (Real.le_log_iff_exp_le hlog_pos).mpr hlog_ge
  have hn14 : 10 ^ 14 ≤ Real.log n := by
    have h33 : (33 : ℝ) ≤ Real.log (Real.log n) := by
      have : 0 ≤ 20 / δ + 64 / δ ^ 2 := by positivity
      linarith [hy_ge]
    have hexp14 : (10 ^ 14 : ℝ) ≤ Real.exp 33 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (10 ^ 14 : ℝ) ≤ (2.7 : ℝ) ^ (33 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (33 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 33
        _ = Real.exp 33 := by rw [← Real.exp_nat_mul]; norm_num
    exact hexp14.trans ((Real.exp_le_exp.mpr h33).trans_eq (Real.exp_log hlog_pos))
  have hy_pos : 0 < Real.log (Real.log n) := by linarith [real_twenty_eight_lt_log hn14]
  have hδ_ll : 20 ≤ δ * Real.log (Real.log n) := by
    have h1 : 20 / δ ≤ Real.log (Real.log n) := by
      have : 0 ≤ 64 / δ ^ 2 + 33 := by positivity
      linarith [hy_ge]
    exact (div_le_iff₀ hδ0).mp h1 |>.trans_eq (mul_comm _ _)
  have hδ_dom : 32 * Real.log (Real.log n) ≤ Real.log n ^ δ := by
    rw [Real.rpow_def_of_pos hlog_pos, mul_comm (Real.log (Real.log n)) δ]
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ δ * Real.log (Real.log n) by positivity) 3
    have hterm : (δ * Real.log (Real.log n)) ^ 2 / (Nat.factorial 2 : ℝ) ≤
        Real.exp (δ * Real.log (Real.log n)) :=
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (pow_nonneg (by positivity) j)
        (Nat.cast_nonneg (Nat.factorial j))) (Finset.mem_range.mpr (by decide))).trans hsum
    have h64 : 64 / δ ^ 2 ≤ Real.log (Real.log n) := by
      have : 0 ≤ 20 / δ + 33 := by positivity
      linarith [hy_ge]
    have hmul : 64 ≤ δ ^ 2 * Real.log (Real.log n) :=
      (div_le_iff₀ (sq_pos_of_pos hδ0)).mp h64 |>.trans_eq (mul_comm _ _)
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac2] at hterm
    have h32 : 32 * Real.log (Real.log n) ≤ (δ * Real.log (Real.log n)) ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hmul hy_pos.le]
    exact h32.trans hterm
  exact ⟨hn14, hδ_ll, hδ_dom⟩

private lemma rm_alpha_le_one {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {pMin : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsRandomMatchingModel M pMin P)
    {Δ : ℕ} (hΔ : 0 < Δ) (hdeg : ∀ u : V, G.degree u ≤ Δ) (hn2 : 2 ≤ Fintype.card V) :
    pMin * (Δ : ℝ) * (1 - symSpectralParam (diffusionMatrix G Δ)) ≤ 1 := by
  classical
  obtain ⟨u₀, v₀, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  let z : V → ℝ := fun w ↦ (if w = u₀ then (1 : ℝ) else 0) - (if w = v₀ then 1 else 0)
  have hz_pos : 0 < ∑ w : V, (z w) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨u₀, Finset.mem_univ _, by simp [z, huv]⟩
  have hMr := (isRandomMatchingModel_iff M pMin P).mp hM
  have hexp := expected_rowDistSqUniform_step_le (hMr.1 0) (hMr.2.1 0) hΔ hdeg hMr.2.2.2.1.le
    (fun {a b} hab ↦ hMr.2.2.2.2 0 hab) (y := z) (by simp [z, Finset.sum_sub_distrib])
  have hint_nn : 0 ≤ ∫ ω, ∑ v : V, ((z ᵥ* balancingMatrix (M 0 ω)) v) ^ 2 ∂P :=
    MeasureTheory.integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1sub : 0 ≤ 1 - pMin * (Δ : ℝ) * (1 - symSpectralParam (diffusionMatrix G Δ)) :=
    nonneg_of_mul_nonneg_left (hint_nn.trans hexp) hz_pos
  linarith

/-- Any random matching model on a graph with maximum degree `≤ Δ` and `symSpectralParam P < 1`
is `(τg, τl)`-good for `τg = ⌈14 * log n / (pMin * Δ * (1 - lam))⌉` and
`τl = ⌈22 * log log n / (pMin * Δ * (1 - lam))⌉`. -/
theorem IsRandomMatchingModel.isGoodMatchingSeq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [DecidableRel G.Adj]
    [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    {M : ℕ → Ω → Subgraph G} {pMin : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : IsRandomMatchingModel M pMin P) {Δ : ℕ} (hΔ : 0 < Δ)
    (hdeg : ∀ u : V, G.degree u ≤ Δ) (hlam : symSpectralParam (diffusionMatrix G Δ) < 1)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    let lam := symSpectralParam (diffusionMatrix G Δ)
    let τg := Nat.ceil (14 * Real.log n / (pMin * (Δ : ℝ) * (1 - lam)))
    let τl := Nat.ceil (22 * Real.log (Real.log n) / (pMin * (Δ : ℝ) * (1 - lam)))
    IsGoodMatchingSeq M τg τl P := by
  intro n lam τg τl
  have hMr := (isRandomMatchingModel_iff M pMin P).mp hM
  have h3 := three_le_card_of_le_log hn
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : 0 < n := by dsimp only [n]; positivity
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hlog_pos : 0 < Real.log n := by linarith
  have hll : 28 < Real.log (Real.log n) := real_twenty_eight_lt_log hn
  have hll_pos : 0 < Real.log (Real.log n) := by linarith
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam
  have hα_pos : 0 < pMin * (Δ : ℝ) * (1 - lam) :=
    mul_pos (mul_pos hMr.2.2.2.1 (Nat.cast_pos.mpr hΔ)) h1lam
  have hτg_pos : 1 ≤ τg := Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) hlog_pos) hα_pos)
  have hτl_pos : 1 ≤ τl := Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) hll_pos) hα_pos)
  rw [isGoodMatchingSeq_iff]
  refine ⟨(isMarginallyGoodMatchingSeq_iff _ _ _ _).mpr ⟨fun t ↦ ?_, fun t u ↦ ?_⟩,
    hMr.2.2.1, hMr.1, hMr.2.1⟩
  · let M' : ℕ → Ω → Subgraph G := fun s ↦ M (t + s)
    have hM' : IsRandomMatchingModel M' pMin P := hM.shift t
    have hm' : ∀ s, Measurable (M' s) := fun s ↦ hMr.2.1 (t + s)
    have hceil_g : 14 * Real.log n / (pMin * (Δ : ℝ) * (1 - lam)) ≤ (τg : ℝ) := Nat.le_ceil _
    have hexp_g : Real.exp (-(pMin * (Δ : ℝ) / 2) * (1 - lam) * (τg : ℝ)) ≤ (n ^ 7)⁻¹ := by
      have hmul : 7 * Real.log n ≤ (pMin * (Δ : ℝ) / 2) * (1 - lam) * (τg : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hceil_g
          (mul_nonneg (div_nonneg (mul_nonneg hMr.2.2.2.1.le (Nat.cast_nonneg Δ)) zero_le_two)
            h1lam.le)
        have hΔ0 : (Δ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hΔ).ne'
        have hp0 : pMin ≠ 0 := hMr.2.2.2.1.ne'
        have h10 : 1 - lam ≠ 0 := h1lam.ne'
        have h2 : (pMin * (Δ : ℝ) / 2) * (1 - lam) *
            (14 * Real.log n / (pMin * (Δ : ℝ) * (1 - lam))) = 7 * Real.log n := by
          field_simp; ring
        linarith
      have hneg : -(pMin * (Δ : ℝ) / 2) * (1 - lam) * (τg : ℝ) ≤ -(7 * Real.log n) := by
        linarith
      refine (Real.exp_le_exp.mpr hneg).trans_eq ?_
      rw [show -(7 * Real.log n) = -(((7 : ℕ) : ℝ) * Real.log n) by norm_num, Real.exp_neg,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    let good : V → Set Ω := fun u ↦
      {ω | rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M' s ω)) 1 τg) u ≤ (n ^ 7)⁻¹}
    have hgood_meas : ∀ u, MeasurableSet (good u) := fun u ↦
      (measurable_rowDistSqUniform_ra hm' 1 τg u) measurableSet_Iic
    have hgood_c : ∀ u : V, P.real (good u)ᶜ ≤ (n ^ 7)⁻¹ := fun u ↦ by
      have hprob := prob_rowDistSqUniform_randomMatching_le hM' hΔ hdeg u hτg_pos
      have hsub : {ω | rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M' s ω)) 1 τg) u ≤
          Real.exp (-(pMin * (Δ : ℝ) / 2) * (1 - lam) * (τg : ℝ))} ⊆ good u :=
        fun ω hω ↦ hω.trans hexp_g
      have hgood_ge : 1 - (n ^ 7)⁻¹ ≤ P.real (good u) := by
        calc 1 - (n ^ 7)⁻¹
            ≤ 1 - Real.exp (-(pMin * (Δ : ℝ) / 2) * (1 - lam) * (τg : ℝ)) := by linarith
          _ ≤ P.real {ω | rowDistSqUniform
                (matrixProd (fun s ↦ balancingMatrix (M' s ω)) 1 τg) u ≤
                Real.exp (-(pMin * (Δ : ℝ) / 2) * (1 - lam) * (τg : ℝ))} := hprob
          _ ≤ P.real (good u) := measureReal_mono hsub
      have hcompl := measureReal_compl (hgood_meas u) (μ := P)
      rw [probReal_univ] at hcompl
      linarith
    let E : Set Ω := {ω | ∀ u : V,
      rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) (t + 1) (t + τg)) u ≤
        (n ^ 7)⁻¹}
    have hE_eq : E = (⋃ u ∈ (Finset.univ : Finset V), (good u)ᶜ)ᶜ := by
      ext ω
      simp only [E, good, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ, not_exists,
        not_not, Set.mem_ofPred_eq, true_implies]
      refine forall_congr' fun u ↦ ?_
      rw [show matrixProd (fun s ↦ balancingMatrix (M s ω)) (t + 1) (t + τg) =
          matrixProd (fun s ↦ balancingMatrix (M' s ω)) 1 τg from
        (matrixProd_shift (fun s ↦ balancingMatrix (M s ω)) t 1 τg).symm]
    have hEc_le : P.real (⋃ u ∈ (Finset.univ : Finset V), (good u)ᶜ) ≤ (n ^ 3)⁻¹ := by
      have hpow_le : n * (n ^ 7)⁻¹ ≤ (n ^ 3)⁻¹ := by
        have h6 : n ^ 3 ≤ n ^ 6 := pow_le_pow_right₀ hn1 (by decide)
        have hmul : n * (n ^ 7)⁻¹ = (n ^ 6)⁻¹ := by field_simp [hn_pos.ne']
        rw [hmul]
        exact inv_anti₀ (by positivity) h6
      calc P.real (⋃ u ∈ (Finset.univ : Finset V), (good u)ᶜ)
          ≤ ∑ u : V, P.real (good u)ᶜ := measureReal_biUnion_finset_le univ fun u ↦ (good u)ᶜ
        _ ≤ ∑ _ : V, (n ^ 7)⁻¹ := Finset.sum_le_sum fun u _ ↦ hgood_c u
        _ = n * (n ^ 7)⁻¹ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (n ^ 3)⁻¹ := hpow_le
    have hE_compl := measureReal_compl (Finset.measurableSet_biUnion (Finset.univ : Finset V)
      fun u _ ↦ (hgood_meas u).compl) (μ := P)
    rw [probReal_univ] at hE_compl
    change 1 - (n ^ 3)⁻¹ ≤ P.real E
    rw [hE_eq]
    linarith
  · let M' : ℕ → Ω → Subgraph G := fun s ↦ M (t + s)
    have hM' : IsRandomMatchingModel M' pMin P := hM.shift t
    have hceil_l : 22 * Real.log (Real.log n) / (pMin * (Δ : ℝ) * (1 - lam)) ≤ (τl : ℝ) :=
      Nat.le_ceil _
    have hexp_l : Real.exp (-(pMin * (Δ : ℝ) / 2) * (1 - lam) * (τl : ℝ)) ≤
        (Real.log n ^ 11)⁻¹ := by
      have hmul : 11 * Real.log (Real.log n) ≤ (pMin * (Δ : ℝ) / 2) * (1 - lam) * (τl : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hceil_l
          (mul_nonneg (div_nonneg (mul_nonneg hMr.2.2.2.1.le (Nat.cast_nonneg Δ)) zero_le_two)
            h1lam.le)
        have hΔ0 : (Δ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hΔ).ne'
        have hp0 : pMin ≠ 0 := hMr.2.2.2.1.ne'
        have h10 : 1 - lam ≠ 0 := h1lam.ne'
        have h2 : (pMin * (Δ : ℝ) / 2) * (1 - lam) *
            (22 * Real.log (Real.log n) / (pMin * (Δ : ℝ) * (1 - lam))) =
            11 * Real.log (Real.log n) := by
          field_simp; ring
        linarith
      have hneg : -(pMin * (Δ : ℝ) / 2) * (1 - lam) * (τl : ℝ) ≤ -(11 * Real.log (Real.log n)) := by
        linarith
      refine (Real.exp_le_exp.mpr hneg).trans_eq ?_
      rw [show -(11 * Real.log (Real.log n)) = -(((11 : ℕ) : ℝ) * Real.log (Real.log n)) by
          norm_num,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hlog_pos]
    have hprob := prob_rowDistSqUniform_randomMatching_le hM' hΔ hdeg u hτl_pos
    have hsub : {ω | rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M' s ω)) 1 τl) u ≤
          Real.exp (-(pMin * (Δ : ℝ) / 2) * (1 - lam) * (τl : ℝ))} ⊆
        {ω | rowNormSq (matrixProd (fun s ↦ balancingMatrix (M s ω)) (t + 1) (t + τl)) u ≤
          (Real.log n ^ 10)⁻¹} := fun ω hω ↦ by
      have hshift : matrixProd (fun s ↦ balancingMatrix (M s ω)) (t + 1) (t + τl) =
          matrixProd (fun s ↦ balancingMatrix (M' s ω)) 1 τl :=
        (matrixProd_shift (fun s ↦ balancingMatrix (M s ω)) t 1 τl).symm
      dsimp only [Set.mem_ofPred_eq]
      rw [hshift]
      have hds := matrixProd_mem_doublyStochastic
        (fun s ↦ balancingMatrix_mem_doublyStochastic (hMr.1 (t + s) ω)) 1 τl
      have hnorm := rowDistSqUniform_eq_rowNormSq_sub_inv hds u
      have hdist : rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M' s ω)) 1 τl) u ≤
          (Real.log n ^ 11)⁻¹ := hω.trans hexp_l
      have hcomb := inv_log11_add_inv_card_le_ra hn
      change rowDistSqUniform _ u = rowNormSq _ u - n⁻¹ at hnorm
      linarith
    calc 1 - (Real.log n ^ 11)⁻¹
        ≤ 1 - Real.exp (-(pMin * (Δ : ℝ) / 2) * (1 - lam) * (τl : ℝ)) := by linarith
      _ ≤ P.real {ω | rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M' s ω)) 1 τl) u ≤
            Real.exp (-(pMin * (Δ : ℝ) / 2) * (1 - lam) * (τl : ℝ))} := hprob
      _ ≤ P.real {ω | rowNormSq
            (matrixProd (fun s ↦ balancingMatrix (M s ω)) (t + 1) (t + τl)) u ≤
            (Real.log n ^ 10)⁻¹} := measureReal_mono hsub

private lemma rm_time_bound {n K α : ℝ} (hn_pos : 0 < n) (hK : 1 ≤ K) (hα_pos : 0 < α)
    (hα_le : α ≤ 1) (hn : 10 ^ 14 ≤ Real.log n) :
    let τg : ℕ := Nat.ceil (14 * Real.log n / α)
    let τl : ℕ := Nat.ceil (22 * Real.log (Real.log n) / α)
    Real.log (K * n) / Real.log n * (τg : ℝ) +
        Real.log n / Real.log (Real.log n) * (τl : ℝ) ≤
      38 * (Real.log (K * n) / α) := by
  intro τg τl
  have hlog_pos : 0 < Real.log n := by linarith
  have hll : 28 < Real.log (Real.log n) := real_twenty_eight_lt_log hn
  have hll_pos : 0 < Real.log (Real.log n) := by linarith
  have hn1 : 1 ≤ n := (Real.one_le_exp hlog_pos.le).trans_eq (Real.exp_log hn_pos)
  have hlog_kn_nn : 0 ≤ Real.log (K * n) := Real.log_nonneg (by nlinarith)
  have hlog_kn_le : Real.log n ≤ Real.log (K * n) :=
    Real.log_le_log hn_pos (le_mul_of_one_le_left hn_pos.le hK)
  have hinv_ge : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hα_le
  have h1_log : 1 ≤ Real.log n / α := by
    rw [div_eq_mul_inv, ← one_div]; nlinarith [hn, hinv_ge]
  have h1_ll : 1 ≤ Real.log (Real.log n) / α := by
    rw [div_eq_mul_inv, ← one_div]; nlinarith [hll, hinv_ge]
  have hτg_bd : (τg : ℝ) ≤ 15 * Real.log n / α := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 14 * Real.log n / α by positivity)
    have hsplit : 15 * Real.log n / α = 14 * Real.log n / α + Real.log n / α := by ring
    linarith
  have hτl_bd : (τl : ℝ) ≤ 23 * Real.log (Real.log n) / α := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 22 * Real.log (Real.log n) / α by positivity)
    have hsplit : 23 * Real.log (Real.log n) / α =
        22 * Real.log (Real.log n) / α + Real.log (Real.log n) / α := by ring
    linarith
  have hterm1 : Real.log (K * n) / Real.log n * (τg : ℝ) ≤ 15 * (Real.log (K * n) / α) := by
    calc Real.log (K * n) / Real.log n * (τg : ℝ)
        ≤ Real.log (K * n) / Real.log n * (15 * Real.log n / α) :=
          mul_le_mul_of_nonneg_left hτg_bd (div_nonneg hlog_kn_nn hlog_pos.le)
      _ = 15 * (Real.log (K * n) / α) := by field_simp [hlog_pos.ne', hα_pos.ne']
  have hterm2 : Real.log n / Real.log (Real.log n) * (τl : ℝ) ≤
      23 * (Real.log (K * n) / α) := by
    calc Real.log n / Real.log (Real.log n) * (τl : ℝ)
        ≤ Real.log n / Real.log (Real.log n) * (23 * Real.log (Real.log n) / α) :=
          mul_le_mul_of_nonneg_left hτl_bd (by positivity)
      _ = 23 * (Real.log n / α) := by field_simp [hll_pos.ne', hα_pos.ne']
      _ ≤ 23 * (Real.log (K * n) / α) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_kn_le hα_pos.le)
            (by norm_num)
  linarith

/-- Corollary 3 (Eq. (2.4), `Camera-Ready-arXiv-long.tex:766, 2309-2314`) for `standardRun` under
explicit large-`n` thresholds. -/
theorem corRM_standard {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (hconn : G.Connected)
    {M : ℕ → Ω → Subgraph G} {pMin : ℝ} {Δ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : IsRandomMatchingModel M pMin P) (hdeg : ∀ u : V, G.degree u ≤ Δ)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) {K : ℝ} (hK : 1 ≤ K) (hx₀ : natDiscr x₀ ≤ K)
    {c : ℝ} (hc0 : 0 < c) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hδ_ll : min (c / 4) (1 / 4) * Real.log (Real.log (Fintype.card V : ℝ)) ≥ 20)
    (hδ_dom : 32 * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      Real.log (Fintype.card V : ℝ) ^ min (c / 4) (1 / 4)) :
    let n := (Fintype.card V : ℝ)
    let lam := symSpectralParam (diffusionMatrix G Δ)
    let δ := min (c / 4) (1 / 4)
    let C := 38 * max (15 : ℝ) (12 + 5 / δ)
    ∃ τ : ℕ,
      (τ : ℝ) ≤ C * (Real.log (K * n) / (pMin * (Δ : ℝ) * (1 - lam))) ∧
      P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
          (fun s ↦ ((isRandomMatchingModel_iff M pMin P).mp hM).1 s ω)
          (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 4} ≥
        1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
      P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
          (fun s ↦ ((isRandomMatchingModel_iff M pMin P).mp hM).1 s ω)
          (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 3} ≥
        1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  classical
  intro n lam δ C
  have h3 := three_le_card_of_le_log hn
  have hn_pos : 0 < n := by dsimp only [n]; positivity
  obtain ⟨hΔ, hlam⟩ := symSpectralParam_diffusionMatrix_lt_one hconn (by omega) hdeg
  have hMr := (isRandomMatchingModel_iff M pMin P).mp hM
  have hα_pos : 0 < pMin * (Δ : ℝ) * (1 - lam) :=
    mul_pos (mul_pos hMr.2.2.2.1 (Nat.cast_pos.mpr hΔ)) (sub_pos.mpr hlam)
  have hα_le : pMin * (Δ : ℝ) * (1 - lam) ≤ 1 := rm_alpha_le_one hM hΔ hdeg (by omega)
  have hM_good := hM.isGoodMatchingSeq hΔ hdeg hlam hn
  obtain ⟨τ, hτ_bd, h4, h3_p⟩ :=
    mainResult_standard hM_good hs x₀ hK hx₀ hc0 hn hδ_ll hδ_dom
  have htime := rm_time_bound hn_pos hK hα_pos hα_le hn
  have hC₀ : (0 : ℝ) ≤ max (15 : ℝ) (12 + 5 / δ) := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨τ, ?_, h4, h3_p⟩
  calc (τ : ℝ)
      ≤ max (15 : ℝ) (12 + 5 / δ) * (Real.log (K * n) / Real.log n *
          (Nat.ceil (14 * Real.log n / (pMin * (Δ : ℝ) * (1 - lam))) : ℝ) +
          Real.log n / Real.log (Real.log n) *
            (Nat.ceil (22 * Real.log (Real.log n) / (pMin * (Δ : ℝ) * (1 - lam))) : ℝ)) := hτ_bd
    _ ≤ max (15 : ℝ) (12 + 5 / δ) * (38 * (Real.log (K * n) / (pMin * (Δ : ℝ) * (1 - lam)))) :=
        mul_le_mul_of_nonneg_left htime hC₀
    _ = C * (Real.log (K * n) / (pMin * (Δ : ℝ) * (1 - lam))) := by dsimp only [C]; ring

/-- Corollary 3 (Eq. (2.4), `Camera-Ready-arXiv-long.tex:766, 2309-2314`) for `hsRun` under explicit
large-`n` thresholds. -/
theorem corRM_hs {V T Ω : Type*} [Fintype V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (hconn : G.Connected)
    {M : ℕ → Ω → Subgraph G} {pMin : ℝ} {Δ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : IsRandomMatchingModel M pMin P) (hdeg : ∀ u : V, G.degree u ≤ Δ)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    {K : ℝ} (hK : 1 ≤ K) (hdiscr : natDiscr cfg₀.load ≤ K)
    {c : ℝ} (hc0 : 0 < c) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hδ_ll : min (c / 4) (1 / 4) * Real.log (Real.log (Fintype.card V : ℝ)) ≥ 20)
    (hδ_dom : 32 * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      Real.log (Fintype.card V : ℝ) ^ min (c / 4) (1 / 4)) :
    let n := (Fintype.card V : ℝ)
    let lam := symSpectralParam (diffusionMatrix G Δ)
    let δ := min (c / 4) (1 / 4)
    let C := 38 * max (15 : ℝ) (12 + 5 / δ)
    ∃ τ : ℕ,
      (τ : ℝ) ≤ C * (Real.log (K * n) / (pMin * (Δ : ℝ) * (1 - lam))) ∧
      P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
          (fun s ↦ ((isRandomMatchingModel_iff M pMin P).mp hM).1 s ω)
          (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 4} ≥
        1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
      P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
          (fun s ↦ ((isRandomMatchingModel_iff M pMin P).mp hM).1 s ω)
          (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 3} ≥
        1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  classical
  intro n lam δ C
  have h3 := three_le_card_of_le_log hn
  have hn_pos : 0 < n := by dsimp only [n]; positivity
  obtain ⟨hΔ, hlam⟩ := symSpectralParam_diffusionMatrix_lt_one hconn (by omega) hdeg
  have hMr := (isRandomMatchingModel_iff M pMin P).mp hM
  have hα_pos : 0 < pMin * (Δ : ℝ) * (1 - lam) :=
    mul_pos (mul_pos hMr.2.2.2.1 (Nat.cast_pos.mpr hΔ)) (sub_pos.mpr hlam)
  have hα_le : pMin * (Δ : ℝ) * (1 - lam) ≤ 1 := rm_alpha_le_one hM hΔ hdeg (by omega)
  have hM_good := hM.isGoodMatchingSeq hΔ hdeg hlam hn
  obtain ⟨τ, hτ_bd, h4, h3_p⟩ :=
    mainResult_hs hM_good hc hvalid hK hdiscr hc0 hn hδ_ll hδ_dom
  have htime := rm_time_bound hn_pos hK hα_pos hα_le hn
  have hC₀ : (0 : ℝ) ≤ max (15 : ℝ) (12 + 5 / δ) := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨τ, ?_, h4, h3_p⟩
  calc (τ : ℝ)
      ≤ max (15 : ℝ) (12 + 5 / δ) * (Real.log (K * n) / Real.log n *
          (Nat.ceil (14 * Real.log n / (pMin * (Δ : ℝ) * (1 - lam))) : ℝ) +
          Real.log n / Real.log (Real.log n) *
            (Nat.ceil (22 * Real.log (Real.log n) / (pMin * (Δ : ℝ) * (1 - lam))) : ℝ)) := hτ_bd
    _ ≤ max (15 : ℝ) (12 + 5 / δ) * (38 * (Real.log (K * n) / (pMin * (Δ : ℝ) * (1 - lam)))) :=
        mul_le_mul_of_nonneg_left htime hC₀
    _ = C * (Real.log (K * n) / (pMin * (Δ : ℝ) * (1 - lam))) := by dsimp only [C]; ring

private lemma exists_cor_ra_params {c : ℝ} (hc0 : 0 < c) :
    let δ := min (c / 4) (1 / 4)
    let C := 38 * max (15 : ℝ) (12 + 5 / δ)
    let n₀ := Nat.ceil (Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33))) + 16
    0 < C ∧ 16 ≤ n₀ ∧
      ∀ {n : ℕ}, n₀ ≤ n →
        10 ^ 14 ≤ Real.log (n : ℝ) ∧ δ * Real.log (Real.log (n : ℝ)) ≥ 20 ∧
          32 * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) ^ δ := by
  intro δ C n₀
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  refine ⟨by positivity, Nat.le_add_left _ _, fun {n} hn ↦ ?_⟩
  have hle : Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 16) hn)
  exact large_n_thresholds_ra hδ0 hle

/-- Asymptotic `O(...)` statement of Corollary 3 (`Camera-Ready-arXiv-long.tex:2309-2314`) for
`standardRun`. -/
theorem exists_corRM_standard {c : ℝ} (hc0 : 0 < c) :
    ∃ C > 0, ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
        {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
        [MeasurableSingletonClass (Subgraph G)], G.Connected →
        ∀ {M : ℕ → Ω → Subgraph G} {pMin : ℝ} {Δ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
        (hM : IsRandomMatchingModel M pMin P), (∀ u : V, G.degree u ≤ Δ) →
        ∀ {sCoins : ℕ → Sym2 V → Ω → Bool}, IsFairStandardCoinProcess M sCoins P →
        ∀ (x₀ : V → ℕ) {K : ℝ}, 1 ≤ K → natDiscr x₀ ≤ K → n₀ ≤ Fintype.card V →
        let n := (Fintype.card V : ℝ)
        let lam := symSpectralParam (diffusionMatrix G Δ)
        ∃ τ : ℕ,
          (τ : ℝ) ≤ C * (Real.log (K * n) / (pMin * (Δ : ℝ) * (1 - lam))) ∧
          P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
              (fun s ↦ ((isRandomMatchingModel_iff M pMin P).mp hM).1 s ω)
              (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 4} ≥
            1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
          P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
              (fun s ↦ ((isRandomMatchingModel_iff M pMin P).mp hM).1 s ω)
              (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 3} ≥
            1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  obtain ⟨hC0, hn₀, hthresh⟩ := exists_cor_ra_params hc0
  refine ⟨_, hC0, _, hn₀, ?_⟩
  intro V Ω _ _ G _ _ _ hconn M pMin Δ P _ hM hdeg sCoins hs x₀ K hK hx₀ hcard
  obtain ⟨hn14, hδ_ll, hδ_dom⟩ := hthresh hcard
  exact corRM_standard hconn hM hdeg hs x₀ hK hx₀ hc0 hn14 hδ_ll hδ_dom

/-- Asymptotic `O(...)` statement of Corollary 3 (`Camera-Ready-arXiv-long.tex:2309-2314`) for
`hsRun`. -/
theorem exists_corRM_hs {c : ℝ} (hc0 : 0 < c) :
    ∃ C > 0, ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ {V T Ω : Type*} [Fintype V] [Fintype T] [MeasurableSpace Ω]
        {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
        [MeasurableSingletonClass (Subgraph G)], G.Connected →
        ∀ {M : ℕ → Ω → Subgraph G} {pMin : ℝ} {Δ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
        (hM : IsRandomMatchingModel M pMin P), (∀ u : V, G.degree u ≤ Δ) →
        ∀ {coins : ℕ → Sym2 V → ℕ → Ω → Bool}, IsFairCoinProcess M coins P →
        ∀ {cfg₀ : TokenConfig V T}, IsValidConfig cfg₀ →
        ∀ {K : ℝ}, 1 ≤ K → natDiscr cfg₀.load ≤ K → n₀ ≤ Fintype.card V →
        let n := (Fintype.card V : ℝ)
        let lam := symSpectralParam (diffusionMatrix G Δ)
        ∃ τ : ℕ,
          (τ : ℝ) ≤ C * (Real.log (K * n) / (pMin * (Δ : ℝ) * (1 - lam))) ∧
          P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
              (fun s ↦ ((isRandomMatchingModel_iff M pMin P).mp hM).1 s ω)
              (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 4} ≥
            1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
          P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
              (fun s ↦ ((isRandomMatchingModel_iff M pMin P).mp hM).1 s ω)
              (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 3} ≥
            1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  obtain ⟨hC0, hn₀, hthresh⟩ := exists_cor_ra_params hc0
  refine ⟨_, hC0, _, hn₀, ?_⟩
  intro V T Ω _ _ _ G _ _ _ hconn M pMin Δ P _ hM hdeg coins hc cfg₀ hvalid K hK hdiscr hcard
  obtain ⟨hn14, hδ_ll, hδ_dom⟩ := hthresh hcard
  exact corRM_hs hconn hM hdeg hc hvalid hK hdiscr hc0 hn14 hδ_ll hδ_dom

end RandomMatchingCorollary

section AsynchronousModelCorollary

private lemma exists_edgeFinset_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    0 < G.edgeFinset.card := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨w⟩ := hconn.preconnected u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ b _ hab _ => exact Finset.card_pos.mpr ⟨s(u, b), (G.mem_edgeFinset).mpr hab⟩

/-- Asynchronous (single-edge) model corollary (Section 2.3) for `standardRun` under explicit
large-`n` thresholds: `τ ≤ C * ((|E| / Δ) * log (K * n) / (1 - λ(P)))`. -/
theorem corAsync_standard {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (hconn : G.Connected)
    {M : ℕ → Ω → Subgraph G} {Δ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : IsAsyncModel M P) (hdeg : ∀ u : V, G.degree u ≤ Δ)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) {K : ℝ} (hK : 1 ≤ K) (hx₀ : natDiscr x₀ ≤ K)
    {c : ℝ} (hc0 : 0 < c) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hδ_ll : min (c / 4) (1 / 4) * Real.log (Real.log (Fintype.card V : ℝ)) ≥ 20)
    (hδ_dom : 32 * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      Real.log (Fintype.card V : ℝ) ^ min (c / 4) (1 / 4)) :
    let n := (Fintype.card V : ℝ)
    let lam := symSpectralParam (diffusionMatrix G Δ)
    let δ := min (c / 4) (1 / 4)
    let C := 38 * max (15 : ℝ) (12 + 5 / δ)
    ∃ τ : ℕ,
      (τ : ℝ) ≤ C * (((G.edgeFinset.card : ℝ) / (Δ : ℝ)) * Real.log (K * n) / (1 - lam)) ∧
      P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
          (fun s ↦ ((isAsyncModel_iff M P).mp hM).1 s ω)
          (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 4} ≥
        1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
      P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
          (fun s ↦ ((isAsyncModel_iff M P).mp hM).1 s ω)
          (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 3} ≥
        1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  have h3 := three_le_card_of_le_log hn
  have hE := exists_edgeFinset_pos_of_connected hconn (by omega)
  have hRM := hM.isRandomMatchingModel hE
  obtain ⟨τ, hτ_bd, h4, h3_p⟩ :=
    corRM_standard hconn hRM hdeg hs x₀ hK hx₀ hc0 hn hδ_ll hδ_dom
  have hE_ne : (G.edgeFinset.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hE).ne'
  refine ⟨τ, ?_, h4, h3_p⟩
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, inv_inv] using hτ_bd.trans_eq (by
    field_simp [hE_ne])

/-- Asynchronous (single-edge) model corollary (Section 2.3) for `hsRun` under explicit
large-`n` thresholds. -/
theorem corAsync_hs {V T Ω : Type*} [Fintype V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (hconn : G.Connected)
    {M : ℕ → Ω → Subgraph G} {Δ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : IsAsyncModel M P) (hdeg : ∀ u : V, G.degree u ≤ Δ)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    {K : ℝ} (hK : 1 ≤ K) (hdiscr : natDiscr cfg₀.load ≤ K)
    {c : ℝ} (hc0 : 0 < c) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hδ_ll : min (c / 4) (1 / 4) * Real.log (Real.log (Fintype.card V : ℝ)) ≥ 20)
    (hδ_dom : 32 * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      Real.log (Fintype.card V : ℝ) ^ min (c / 4) (1 / 4)) :
    let n := (Fintype.card V : ℝ)
    let lam := symSpectralParam (diffusionMatrix G Δ)
    let δ := min (c / 4) (1 / 4)
    let C := 38 * max (15 : ℝ) (12 + 5 / δ)
    ∃ τ : ℕ,
      (τ : ℝ) ≤ C * (((G.edgeFinset.card : ℝ) / (Δ : ℝ)) * Real.log (K * n) / (1 - lam)) ∧
      P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
          (fun s ↦ ((isAsyncModel_iff M P).mp hM).1 s ω)
          (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 4} ≥
        1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
      P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
          (fun s ↦ ((isAsyncModel_iff M P).mp hM).1 s ω)
          (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 3} ≥
        1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  have h3 := three_le_card_of_le_log hn
  have hE := exists_edgeFinset_pos_of_connected hconn (by omega)
  have hRM := hM.isRandomMatchingModel hE
  obtain ⟨τ, hτ_bd, h4, h3_p⟩ :=
    corRM_hs hconn hRM hdeg hc hvalid hK hdiscr hc0 hn hδ_ll hδ_dom
  have hE_ne : (G.edgeFinset.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hE).ne'
  refine ⟨τ, ?_, h4, h3_p⟩
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, inv_inv] using hτ_bd.trans_eq (by
    field_simp [hE_ne])

/-- Asymptotic `O(...)` statement of the asynchronous (single-edge) model corollary for
`standardRun`. -/
theorem exists_corAsync_standard {c : ℝ} (hc0 : 0 < c) :
    ∃ C > 0, ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
        {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
        [MeasurableSingletonClass (Subgraph G)], G.Connected →
        ∀ {M : ℕ → Ω → Subgraph G} {Δ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
        (hM : IsAsyncModel M P), (∀ u : V, G.degree u ≤ Δ) →
        ∀ {sCoins : ℕ → Sym2 V → Ω → Bool}, IsFairStandardCoinProcess M sCoins P →
        ∀ (x₀ : V → ℕ) {K : ℝ}, 1 ≤ K → natDiscr x₀ ≤ K → n₀ ≤ Fintype.card V →
        let n := (Fintype.card V : ℝ)
        let lam := symSpectralParam (diffusionMatrix G Δ)
        ∃ τ : ℕ,
          (τ : ℝ) ≤ C * (((G.edgeFinset.card : ℝ) / (Δ : ℝ)) * Real.log (K * n) / (1 - lam)) ∧
          P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
              (fun s ↦ ((isAsyncModel_iff M P).mp hM).1 s ω)
              (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 4} ≥
            1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
          P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
              (fun s ↦ ((isAsyncModel_iff M P).mp hM).1 s ω)
              (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 3} ≥
            1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  obtain ⟨hC0, hn₀, hthresh⟩ := exists_cor_ra_params hc0
  refine ⟨_, hC0, _, hn₀, ?_⟩
  intro V Ω _ _ G _ _ _ hconn M Δ P _ hM hdeg sCoins hs x₀ K hK hx₀ hcard
  obtain ⟨hn14, hδ_ll, hδ_dom⟩ := hthresh hcard
  exact corAsync_standard hconn hM hdeg hs x₀ hK hx₀ hc0 hn14 hδ_ll hδ_dom

/-- Asymptotic `O(...)` statement of the asynchronous (single-edge) model corollary for `hsRun`. -/
theorem exists_corAsync_hs {c : ℝ} (hc0 : 0 < c) :
    ∃ C > 0, ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ {V T Ω : Type*} [Fintype V] [Fintype T] [MeasurableSpace Ω]
        {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
        [MeasurableSingletonClass (Subgraph G)], G.Connected →
        ∀ {M : ℕ → Ω → Subgraph G} {Δ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
        (hM : IsAsyncModel M P), (∀ u : V, G.degree u ≤ Δ) →
        ∀ {coins : ℕ → Sym2 V → ℕ → Ω → Bool}, IsFairCoinProcess M coins P →
        ∀ {cfg₀ : TokenConfig V T}, IsValidConfig cfg₀ →
        ∀ {K : ℝ}, 1 ≤ K → natDiscr cfg₀.load ≤ K → n₀ ≤ Fintype.card V →
        let n := (Fintype.card V : ℝ)
        let lam := symSpectralParam (diffusionMatrix G Δ)
        ∃ τ : ℕ,
          (τ : ℝ) ≤ C * (((G.edgeFinset.card : ℝ) / (Δ : ℝ)) * Real.log (K * n) / (1 - lam)) ∧
          P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
              (fun s ↦ ((isAsyncModel_iff M P).mp hM).1 s ω)
              (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 4} ≥
            1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
          P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
              (fun s ↦ ((isAsyncModel_iff M P).mp hM).1 s ω)
              (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 3} ≥
            1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  obtain ⟨hC0, hn₀, hthresh⟩ := exists_cor_ra_params hc0
  refine ⟨_, hC0, _, hn₀, ?_⟩
  intro V T Ω _ _ _ G _ _ _ hconn M Δ P _ hM hdeg coins hc cfg₀ hvalid K hK hdiscr hcard
  obtain ⟨hn14, hδ_ll, hδ_dom⟩ := hthresh hcard
  exact corAsync_hs hconn hM hdeg hc hvalid hK hdiscr hc0 hn14 hδ_ll hδ_dom

end AsynchronousModelCorollary

end Papers.arxiv_2510_15473
