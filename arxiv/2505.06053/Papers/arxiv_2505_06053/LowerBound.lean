module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.HuberConstruction
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Minimax Lower Bound for Unidirectional Compressed Zero-Respecting Algorithms

Formalization of Section 3.1 and Appendix E
(`\label{thm:lower_bound_deterministic}`, and
`\label{subsec:lower_bound_constrained}`) of `arXiv:2505.06053v1`, building on
`CausalSharedRandKProtocol` (`Defs.lean`), `traceProgBound` (`ZeroRespecting.lean`), and the
repaired convex Huber construction (`HuberConstruction.lean`):

1. **Product Rand-$K$ protocols & Lemma E.2 (`SharedRandKProtocols`)**: `randKProductMeasure`,
   `sharedRandKRoundCompressor`, `safeEFSharedRandKProtocol`,
   `CausalSharedRandKProtocol.traceProgBound_*`, the one-step MGF recursion
   (`integral_exp_traceProgBound_succ_le`), and the Markov tail bound
   (`lemma1_lower_bound_uni`, `lemma1_lower_bound_uni_le_exp_neg_one`).
2. **Unconstrained & constrained lower bounds (`LowerBounds`)**: `lower_bound_deterministic`,
   `lower_bound_unidirectional`, and `safeEF_unidirectional_lower_bound`.

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Formalization Notes
Works in the broadcast-coupled zero-respecting model `IsBroadcastZeroRespecting` on the repaired
Huber instance (`HuberConstruction.lean`); see `README.md#formalization-notes`.
-/

public section

open Finset BigOperators MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Product Rand-$K$ protocols and Lemma E.2 (`lem:lemma1_lower_bound_uni`) -/

section SharedRandKProtocols

/-- Product probability measure $P_T = (\mathrm{randKMeasure}\ d\ K)^{\otimes T}$ on
$\Omega_T = \mathrm{Fin}\ T \to \mathrm{Finset}\ (\mathrm{Fin}\ d)$. -/
noncomputable def randKProductMeasure (d K T : ℕ) : Measure (Fin T → Finset (Fin d)) :=
  Measure.pi fun _ : Fin T ↦ randKMeasure d K

/-- Definitional unfolding of `randKProductMeasure`. -/
theorem randKProductMeasure_def (d K T : ℕ) :
    randKProductMeasure d K T = Measure.pi fun _ : Fin T ↦ randKMeasure d K := by
  unfold randKProductMeasure; rfl

/-- When `K ≤ d`, `randKProductMeasure d K T` is a probability measure. -/
theorem isProbabilityMeasure_randKProductMeasure {d K T : ℕ} (hKd : K ≤ d) :
    IsProbabilityMeasure (randKProductMeasure d K T) := by
  have : IsProbabilityMeasure (randKMeasure d K) := isProbabilityMeasure_randKMeasure hKd
  rw [randKProductMeasure_def]; infer_instance

/-- When `δ ∈ (0, 1]` and `δ ≤ K / d` with `1 ≤ K ≤ d`, `coordMaskCompressor` under
`randKMeasure d K` is a randomized `δ`-contractive compressor. -/
theorem isRandContractiveCompressor_randK_of_ge {d K : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    (hK : 1 ≤ K) (hKd : K ≤ d) (hδ_le : δ ≤ (K : ℝ) / (d : ℝ)) :
    IsRandContractiveCompressor δ (fun S : Finset (Fin d) ↦ coordMaskCompressor S)
      (randKMeasure d K) := by
  obtain ⟨_, hbase⟩ := isRandContractiveCompressor_randK hK hKd
  refine ⟨hδ, fun x ↦ ⟨(hbase x).1, (hbase x).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖x‖)

/-- Each round coordinate `ω ↦ coordMaskCompressor (ω t)` under `randKProductMeasure d K T` is a
randomized `δ`-contractive compressor when `δ ≤ K / d` and `1 ≤ K ≤ d`. -/
theorem isRandContractiveCompressor_randKProductMeasure {d K T : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hK : 1 ≤ K) (hKd : K ≤ d) (hδ_le : δ ≤ (K : ℝ) / (d : ℝ))
    (t : Fin T) :
    IsRandContractiveCompressor δ (fun ω : Fin T → Finset (Fin d) ↦ coordMaskCompressor (ω t))
      (randKProductMeasure d K T) := by
  have : IsProbabilityMeasure (randKMeasure d K) := isProbabilityMeasure_randKMeasure hKd
  have : IsProbabilityMeasure (randKProductMeasure d K T) :=
    isProbabilityMeasure_randKProductMeasure hKd
  have hmp : MeasurePreserving (Function.eval t) (randKProductMeasure d K T) (randKMeasure d K) :=
    measurePreserving_eval (fun _ : Fin T ↦ randKMeasure d K) t
  obtain ⟨_, hbase⟩ := isRandContractiveCompressor_randK_of_ge hδ hK hKd hδ_le
  refine ⟨hδ, fun x ↦ ⟨MeasureTheory.Integrable.of_finite, ?_⟩⟩
  have hmap :
      (∫ ω : Fin T → Finset (Fin d), ‖coordMaskCompressor (ω t) x - x‖ ^ 2
        ∂(randKProductMeasure d K T)) =
        ∫ S : Finset (Fin d), ‖coordMaskCompressor S x - x‖ ^ 2 ∂(randKMeasure d K) := by
    rw [← hmp.map_eq, MeasureTheory.integral_map (measurable_pi_apply t).aemeasurable
      MeasureTheory.Integrable.of_finite.aestronglyMeasurable]
  rw [hmap]; exact (hbase x).2

/-- Shared round-by-round Rand-`K` compressor assignment `t ↦ _ ↦ coordMaskCompressor (ω t)`. -/
noncomputable def sharedRandKRoundCompressor {n d T : ℕ} (ω : Fin T → Finset (Fin d)) :
    ℕ → Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun t _ ↦ if h : t < T then coordMaskCompressor (ω ⟨t, h⟩) else id

/-- Definitional unfolding of `sharedRandKRoundCompressor`. -/
theorem sharedRandKRoundCompressor_def {n d T : ℕ} (ω : Fin T → Finset (Fin d)) :
    sharedRandKRoundCompressor (n := n) ω =
      fun t _ ↦ if h : t < T then coordMaskCompressor (ω ⟨t, h⟩) else id := by
  unfold sharedRandKRoundCompressor; rfl

private lemma safeEFRoundIter_sharedRandK_causal {n d T : ℕ} (γ c : ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ω₁ ω₂ : Fin T → Finset (Fin d)} {t : ℕ} (ht : t ≤ T)
    (heq : ∀ (s : ℕ) (hs : s < t), ω₁ ⟨s, lt_of_lt_of_le hs ht⟩ = ω₂ ⟨s, lt_of_lt_of_le hs ht⟩) :
    safeEFRoundIter n γ c (sharedRandKRoundCompressor ω₁) g f' g' 0 t =
      safeEFRoundIter n γ c (sharedRandKRoundCompressor ω₂) g f' g' 0 t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_lt : t < T := ht
    have hprev := ih ht_lt.le fun s hs ↦ heq s (hs.trans (Nat.lt_succ_self t))
    have hcomp :
        sharedRandKRoundCompressor (n := n) ω₁ t = sharedRandKRoundCompressor (n := n) ω₂ t := by
      funext i x
      simp [sharedRandKRoundCompressor_def, ht_lt, heq t (Nat.lt_succ_self t)]
    rw [safeEFRoundIter_succ, safeEFRoundIter_succ, hprev, hcomp]

/-- Every round-by-round unidirectional `Safe-EF` instance (`C0 = id`, `x0 = 0`) with shared
Rand-`K` mask compression `ω t` is a `CausalSharedRandKProtocol`. -/
noncomputable def safeEFSharedRandKProtocol (n d T : ℕ) (γ c : ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    CausalSharedRandKProtocol n d T where
  trace ω := safeEFTrace T γ c (sharedRandKRoundCompressor ω) g f' g'
  compressors_eq ω t ht i := by
    rw [safeEFTrace_compressors, sharedRandKRoundCompressor_def]; simp [ht]
  x_zero_causal ω₁ ω₂ i := by simp
  y_causal ω₁ ω₂ t ht heq i := by
    simp only [safeEFTrace_y]; rw [safeEFRoundIter_sharedRandK_causal γ c g f' g' ht.le heq]
  z_causal ω₁ ω₂ t ht heq i := by
    simp only [safeEFTrace_z]; rw [safeEFRoundIter_sharedRandK_causal γ c g f' g' ht.le heq]
  preMsgs_causal ω₁ ω₂ t ht heq i := by
    simp only [safeEFTrace_preMsgs]; rw [safeEFRoundIter_sharedRandK_causal γ c g f' g' ht.le heq]
  bcasts_causal ω₁ ω₂ t ht heq := by
    simp only [safeEFTrace_bcasts]
    rw [safeEFRoundIter_sharedRandK_causal γ c g f' g' ht fun s hs ↦ heq s (Nat.lt_succ_iff.mp hs)]
  x_succ_causal ω₁ ω₂ t ht heq i := by
    simp only [safeEFTrace_x]
    rw [safeEFRoundIter_sharedRandK_causal γ c g f' g' ht fun s hs ↦ heq s (Nat.lt_succ_iff.mp hs)]

/-- Execution trace of `safeEFSharedRandKProtocol` equals `safeEFTrace`. -/
theorem safeEFSharedRandKProtocol_trace {n d T : ℕ} (γ c : ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Fin T → Finset (Fin d)) :
    protocolTrace (safeEFSharedRandKProtocol n d T γ c g f' g') ω =
      safeEFTrace T γ c (sharedRandKRoundCompressor ω) g f' g' := by
  unfold safeEFSharedRandKProtocol; rw [protocolTrace_def]

/-- Unidirectional `Safe-EF` under shared Rand-`K` compression satisfies
`IsBroadcastZeroRespecting` for every realization `ω`. -/
theorem safeEFSharedRandKProtocol_isBroadcastZeroRespecting {n d T : ℕ} (γ c : ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Fin T → Finset (Fin d)) :
    IsBroadcastZeroRespecting f' g'
      (protocolTrace (safeEFSharedRandKProtocol n d T γ c g f' g') ω) := by
  rw [safeEFSharedRandKProtocol_trace]
  exact safeEFTrace_isBroadcastZeroRespecting γ c (sharedRandKRoundCompressor ω) g f' g'

/-- `traceProgBound (protocolTrace τ ω) t` depends only on `(ω 0, ..., ω (t - 1))`. -/
theorem CausalSharedRandKProtocol.traceProgBound_eq_of_eq_lt {n d T : ℕ}
    (τ : CausalSharedRandKProtocol n d T) {ω₁ ω₂ : Fin T → Finset (Fin d)}
    {t : ℕ} (ht : t ≤ T)
    (heq : ∀ (s : ℕ) (hs : s < t), ω₁ ⟨s, lt_of_lt_of_le hs ht⟩ = ω₂ ⟨s, lt_of_lt_of_le hs ht⟩) :
    traceProgBound (protocolTrace τ ω₁) t = traceProgBound (protocolTrace τ ω₂) t := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_lt : t < T := ht
    have hprev := ih ht_lt.le fun s hs ↦ heq s (hs.trans (Nat.lt_succ_self t))
    rw [traceProgBound_succ, traceProgBound_succ, hprev]
    congr 2; refine Finset.sup_congr rfl fun i _ ↦ ?_
    have hcomp :
        (protocolTrace τ ω₁).compMsgs i t = (protocolTrace τ ω₂).compMsgs i t := by
      simp only [protocolTrace_def, CompressedProtocolTrace.compMsgs_eq]
      rw [τ.preMsgs_causal ht_lt (fun s hs ↦ heq s (hs.trans (Nat.lt_succ_self t))) i,
        τ.compressors_eq ω₁ t ht_lt i, τ.compressors_eq ω₂ t ht_lt i,
        heq t (Nat.lt_succ_self t)]
    rw [hcomp]

/-- Refreshing round `idx = ⟨t, ht⟩` via `Function.update` preserves `traceProgBound ... t`. -/
theorem CausalSharedRandKProtocol.traceProgBound_update_eq {n d T : ℕ}
    (τ : CausalSharedRandKProtocol n d T) (ω : Fin T → Finset (Fin d)) {t : ℕ} (ht : t < T)
    (S : Finset (Fin d)) :
    traceProgBound (protocolTrace τ (Function.update ω ⟨t, ht⟩ S)) t =
      traceProgBound (protocolTrace τ ω) t := by
  refine τ.traceProgBound_eq_of_eq_lt ht.le fun s hs ↦ ?_
  have hne : (⟨s, lt_of_lt_of_le hs ht.le⟩ : Fin T) ≠ ⟨t, ht⟩ := fun h ↦
    absurd (Fin.val_eq_of_eq h) hs.ne
  rw [Function.update_of_ne hne]

/-- One-step exponential moment bound for `traceProgBound` under `randKProductMeasure d K T`:
$\mathbb{E}[\exp(B^{(t+1)})] \le (1 + (e - 1) K / d) \mathbb{E}[\exp(B^{(t)})]
  \le \exp((e - 1) K / d) \mathbb{E}[\exp(B^{(t)})]$. -/
theorem integral_exp_traceProgBound_succ_le {n d K T : ℕ} (hK : 1 ≤ K) (hKd : K ≤ d)
    {f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (τ : CausalSharedRandKProtocol n d T)
    (hzr : ∀ ω, IsBroadcastZeroRespecting f' g' (protocolTrace τ ω))
    (hf' : ∀ i x, coordSupportProg (f' i x) ≤ coordSupportProg x + 1)
    (hg' : ∀ i x, coordSupportProg (g' i x) ≤ coordSupportProg x + 1)
    {t : ℕ} (ht : t < T) :
    (∫ ω, Real.exp (traceProgBound (protocolTrace τ ω) (t + 1) : ℝ)
        ∂(randKProductMeasure d K T)) ≤
      Real.exp ((Real.exp 1 - 1) * ((K : ℝ) / (d : ℝ))) *
        ∫ ω, Real.exp (traceProgBound (protocolTrace τ ω) t : ℝ)
          ∂(randKProductMeasure d K T) := by
  classical
  have hd : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (hK.trans hKd)
  have : IsProbabilityMeasure (randKMeasure d K) := isProbabilityMeasure_randKMeasure hKd
  have : IsProbabilityMeasure (randKProductMeasure d K T) :=
    isProbabilityMeasure_randKProductMeasure hKd
  let idx : Fin T := ⟨t, ht⟩
  let P := randKProductMeasure d K T
  let μ := randKMeasure d K
  let M : (Fin T → Finset (Fin d)) → ℝ := fun ω ↦
    if ∃ hk : traceProgBound (protocolTrace τ ω) t - 1 < d,
      ⟨traceProgBound (protocolTrace τ ω) t - 1, hk⟩ ∈ ω idx then Real.exp 1 else 1
  have hpoint : ∀ ω,
      Real.exp (traceProgBound (protocolTrace τ ω) (t + 1) : ℝ) ≤
        Real.exp (traceProgBound (protocolTrace τ ω) t : ℝ) * M ω := by
    intro ω
    have hstep := (hzr ω).traceProgBound_succ_le_add_ite hf' hg' ht
      (fun i ↦ τ.compressors_eq ω t ht i)
    have hexp := Real.exp_le_exp.mpr (by exact_mod_cast hstep :
      (traceProgBound (protocolTrace τ ω) (t + 1) : ℝ) ≤
        ((traceProgBound (protocolTrace τ ω) t +
          if ∃ hk : traceProgBound (protocolTrace τ ω) t - 1 < d,
            ⟨traceProgBound (protocolTrace τ ω) t - 1, hk⟩ ∈ ω idx then 1 else 0 : ℕ) : ℝ))
    refine hexp.trans_eq ?_; dsimp [M]; split_ifs <;> simp [Real.exp_add]
  have hmono :
      (∫ ω, Real.exp (traceProgBound (protocolTrace τ ω) (t + 1) : ℝ) ∂P) ≤
        ∫ ω, Real.exp (traceProgBound (protocolTrace τ ω) t : ℝ) * M ω ∂P :=
    MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite hpoint
  have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin T ↦ μ) idx
  have hcond_split :
      (∫ ω, Real.exp (traceProgBound (protocolTrace τ ω) t : ℝ) * M ω ∂P) =
        ∫ ω, Real.exp (traceProgBound (protocolTrace τ ω) t : ℝ) *
          (∫ S : Finset (Fin d), M (Function.update ω idx S) ∂μ) ∂P := by
    have hmap :
        (∫ ω, Real.exp (traceProgBound (protocolTrace τ ω) t : ℝ) * M ω ∂P) =
          ∫ q : (Fin T → Finset (Fin d)) × Finset (Fin d),
            Real.exp (traceProgBound (protocolTrace τ (Function.update q.1 idx q.2)) t : ℝ) *
              M (Function.update q.1 idx q.2) ∂(P.prod μ) := by
      conv_lhs =>
        rw [show P = Measure.pi fun _ : Fin T ↦ μ from randKProductMeasure_def d K T,
          hmp.map_eq.symm]
      exact MeasureTheory.integral_map hmp.measurable.aemeasurable
        MeasureTheory.Integrable.of_finite.aestronglyMeasurable
    rw [hmap, MeasureTheory.integral_prod _ MeasureTheory.Integrable.of_finite]
    refine MeasureTheory.integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    have hconst : ∀ S : Finset (Fin d),
        Real.exp (traceProgBound (protocolTrace τ (Function.update ω idx S)) t : ℝ) *
          M (Function.update ω idx S) =
          Real.exp (traceProgBound (protocolTrace τ ω) t : ℝ) * M (Function.update ω idx S) :=
      fun S ↦ by rw [τ.traceProgBound_update_eq ω ht S]
    simp_rw [hconst, MeasureTheory.integral_const_mul]
  have hinner_le : ∀ ω,
      (∫ S : Finset (Fin d), M (Function.update ω idx S) ∂μ) ≤
        1 + (Real.exp 1 - 1) * ((K : ℝ) / (d : ℝ)) := by
    intro ω
    have hM_eq : ∀ S : Finset (Fin d), M (Function.update ω idx S) =
          if ∃ hk : traceProgBound (protocolTrace τ ω) t - 1 < d,
            ⟨traceProgBound (protocolTrace τ ω) t - 1, hk⟩ ∈ S then Real.exp 1 else 1 := by
      intro S; dsimp [M]; rw [τ.traceProgBound_update_eq ω ht S, Function.update_self]
    simp_rw [hM_eq]
    by_cases hlt : traceProgBound (protocolTrace τ ω) t - 1 < d
    · have hif : ∀ S : Finset (Fin d),
          (if ∃ hk : traceProgBound (protocolTrace τ ω) t - 1 < d,
              ⟨traceProgBound (protocolTrace τ ω) t - 1, hk⟩ ∈ S then Real.exp 1 else 1) =
            if ⟨traceProgBound (protocolTrace τ ω) t - 1, hlt⟩ ∈ S then Real.exp 1 else 1 :=
        fun S ↦ by
          by_cases hmem : ⟨traceProgBound (protocolTrace τ ω) t - 1, hlt⟩ ∈ S <;> simp [hlt, hmem]
      simp_rw [hif]
      rw [integral_ite_mem_randKMeasure hKd hd ⟨traceProgBound (protocolTrace τ ω) t - 1, hlt⟩
        (Real.exp 1) 1]
      linarith
    · have hif : ∀ S : Finset (Fin d),
          (if ∃ hk : traceProgBound (protocolTrace τ ω) t - 1 < d,
              ⟨traceProgBound (protocolTrace τ ω) t - 1, hk⟩ ∈ S then Real.exp 1 else 1) = 1 :=
        fun S ↦ ite_eq_right_iff.mpr fun h ↦ (hlt h.1).elim
      simp_rw [hif, MeasureTheory.integral_const, smul_eq_mul, mul_one,
        show μ.real Set.univ = 1 by simp [Measure.real_def]]
      have hexp1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hKd0 : 0 ≤ (K : ℝ) / (d : ℝ) := by positivity
      linarith [mul_nonneg (sub_nonneg.mpr hexp1) hKd0]
  have houter_le :
      (∫ ω, Real.exp (traceProgBound (protocolTrace τ ω) t : ℝ) *
          (∫ S : Finset (Fin d), M (Function.update ω idx S) ∂μ) ∂P) ≤
        (1 + (Real.exp 1 - 1) * ((K : ℝ) / (d : ℝ))) *
          ∫ ω, Real.exp (traceProgBound (protocolTrace τ ω) t : ℝ) ∂P := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite fun ω ↦ ?_
    rw [mul_comm (1 + (Real.exp 1 - 1) * ((K : ℝ) / (d : ℝ))) _]
    exact mul_le_mul_of_nonneg_left (hinner_le ω) (Real.exp_pos _).le
  have hexp_bound :
      1 + (Real.exp 1 - 1) * ((K : ℝ) / (d : ℝ)) ≤
        Real.exp ((Real.exp 1 - 1) * ((K : ℝ) / (d : ℝ))) := by
    linarith [Real.add_one_le_exp ((Real.exp 1 - 1) * ((K : ℝ) / (d : ℝ)))]
  have hint_nonneg : 0 ≤ ∫ ω, Real.exp (traceProgBound (protocolTrace τ ω) t : ℝ) ∂P :=
    MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le
  exact hmono.trans (hcond_split.symm ▸ houter_le.trans
    (mul_le_mul_of_nonneg_right hexp_bound hint_nonneg))

/-- Inductive exponential moment bound for `traceProgBound` across `0 ≤ t ≤ T`:
$\mathbb{E}[\exp(B^{(t)})] \le \exp((e - 1) t K / d + 1)$. -/
theorem integral_exp_traceProgBound_le {n d K T : ℕ} (hK : 1 ≤ K) (hKd : K ≤ d)
    {f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (τ : CausalSharedRandKProtocol n d T)
    (hzr : ∀ ω, IsBroadcastZeroRespecting f' g' (protocolTrace τ ω))
    (hf' : ∀ i x, coordSupportProg (f' i x) ≤ coordSupportProg x + 1)
    (hg' : ∀ i x, coordSupportProg (g' i x) ≤ coordSupportProg x + 1) :
    ∀ t ≤ T,
      (∫ ω, Real.exp (traceProgBound (protocolTrace τ ω) t : ℝ)
          ∂(randKProductMeasure d K T)) ≤
        Real.exp ((Real.exp 1 - 1) * (t : ℝ) * ((K : ℝ) / (d : ℝ)) + 1) := by
  have : IsProbabilityMeasure (randKProductMeasure d K T) :=
    isProbabilityMeasure_randKProductMeasure hKd
  intro t ht
  induction t with
  | zero => simp [traceProgBound_zero]
  | succ t ih =>
    have hstep := integral_exp_traceProgBound_succ_le hK hKd τ hzr hf' hg' ht
    have hmul := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht))
      (Real.exp_pos ((Real.exp 1 - 1) * ((K : ℝ) / (d : ℝ)))).le
    refine hstep.trans (hmul.trans_eq ?_)
    rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Lemma E.2** of `arXiv:2505.06053v1`:
tail probability bound via exponential Markov inequality on `traceProgBound`:
`P_T.real {ω | m ≤ traceProgBound (protocolTrace τ ω) T} ≤`
`exp ((e - 1) * T * (K / d) - m + 1)`. -/
theorem lemma1_lower_bound_uni {n d K T m : ℕ} (hK : 1 ≤ K) (hKd : K ≤ d)
    {f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (τ : CausalSharedRandKProtocol n d T)
    (hzr : ∀ ω, IsBroadcastZeroRespecting f' g' (protocolTrace τ ω))
    (hf' : ∀ i x, coordSupportProg (f' i x) ≤ coordSupportProg x + 1)
    (hg' : ∀ i x, coordSupportProg (g' i x) ≤ coordSupportProg x + 1) :
    (randKProductMeasure d K T).real {ω | m ≤ traceProgBound (protocolTrace τ ω) T} ≤
      Real.exp ((Real.exp 1 - 1) * (T : ℝ) * ((K : ℝ) / (d : ℝ)) - (m : ℝ) + 1) := by
  have : IsProbabilityMeasure (randKProductMeasure d K T) :=
    isProbabilityMeasure_randKProductMeasure hKd
  let E : Set (Fin T → Finset (Fin d)) := {ω | m ≤ traceProgBound (protocolTrace τ ω) T}
  let P := randKProductMeasure d K T
  have hpoint : ∀ ω, E.indicator (fun _ ↦ Real.exp (m : ℝ)) ω ≤
      Real.exp (traceProgBound (protocolTrace τ ω) T : ℝ) := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]; exact Real.exp_le_exp.mpr (by exact_mod_cast hω)
    · rw [Set.indicator_of_notMem hω]; exact (Real.exp_pos _).le
  have hint_ind :
      (∫ ω, E.indicator (fun _ ↦ Real.exp (m : ℝ)) ω ∂P) = Real.exp (m : ℝ) * P.real E := by
    rw [MeasureTheory.integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm]
  have hmarkov :
      Real.exp (m : ℝ) * P.real E ≤
        Real.exp ((Real.exp 1 - 1) * (T : ℝ) * ((K : ℝ) / (d : ℝ)) + 1) :=
    hint_ind ▸ (MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite hpoint).trans
      (integral_exp_traceProgBound_le hK hKd τ hzr hf' hg' T le_rfl)
  calc P.real E = Real.exp (-(m : ℝ)) * (Real.exp (m : ℝ) * P.real E) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(m : ℝ)) *
        Real.exp ((Real.exp 1 - 1) * (T : ℝ) * ((K : ℝ) / (d : ℝ)) + 1) :=
        mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le
    _ = Real.exp ((Real.exp 1 - 1) * (T : ℝ) * ((K : ℝ) / (d : ℝ)) - (m : ℝ) + 1) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Under `δ ∈ (0, 3 / 10]` and `δ⁻¹ ^ 2 ≤ T`, the failure probability at threshold
`m = ⌊3 δ T⌋`, `d = 10 T`, `K = ⌈d δ⌉` is bounded above by `exp (-1)`. -/
theorem lemma1_lower_bound_uni_le_exp_neg_one {n T : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10)) (hT : δ⁻¹ ^ 2 ≤ (T : ℝ))
    {f' g' : Fin n → EuclideanSpace ℝ (Fin (lowerBoundDim T)) →
      EuclideanSpace ℝ (Fin (lowerBoundDim T))}
    (τ : CausalSharedRandKProtocol n (lowerBoundDim T) T)
    (hzr : ∀ ω, IsBroadcastZeroRespecting f' g' (protocolTrace τ ω))
    (hf' : ∀ i x, coordSupportProg (f' i x) ≤ coordSupportProg x + 1)
    (hg' : ∀ i x, coordSupportProg (g' i x) ≤ coordSupportProg x + 1) :
    (randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T).real
        {ω | lowerBoundActiveCoords δ T ≤ traceProgBound (protocolTrace τ ω) T} ≤
      Real.exp (-1) := by
  have hδ0 : 0 ≤ δ := hδ.1.le
  have h12 : 12 ≤ T := twelve_le_of_mem_Ioc_inv_sq_le hδ hT
  have hT_pos : 0 < T := by omega
  have hT_real_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hbase := lemma1_lower_bound_uni (m := lowerBoundActiveCoords δ T)
    (one_le_lowerBoundK hδ hT) (lowerBoundK_le_lowerBoundDim hδ) τ hzr hf' hg'
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  have hK_div := lowerBoundK_div_lowerBoundDim_le hδ0 hT_pos
  have hTK : (T : ℝ) * ((lowerBoundK δ T : ℝ) / (lowerBoundDim T : ℝ)) ≤
      δ * (T : ℝ) + 1 / 10 :=
    (mul_le_mul_of_nonneg_left hK_div hT_real_pos.le).trans_eq (by field_simp [hT_real_pos.ne'])
  have hexp_lt : Real.exp 1 - 1 ≤ (172 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
  have hexp_nonneg : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hm_gt : 3 * δ * (T : ℝ) - 1 < (lowerBoundActiveCoords δ T : ℝ) := by
    rw [lowerBoundActiveCoords_def]; exact Nat.sub_one_lt_floor _
  have hmul_prod :
      (Real.exp 1 - 1) * (T : ℝ) * ((lowerBoundK δ T : ℝ) / (lowerBoundDim T : ℝ)) ≤
        (172 : ℝ) / 100 * (δ * (T : ℝ) + 1 / 10) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hTK hexp_nonneg).trans
      (mul_le_mul_of_nonneg_right hexp_lt (by positivity))
  have hδT := ten_thirds_le_mul_of_mem_Ioc_inv_sq_le hδ hT
  linarith

end SharedRandKProtocols

/-! ### 2. Minimax lower bounds (unconstrained and constrained) -/

section LowerBounds

/-- Explicit instance form of **Theorem E.1** on the
convex Huber objective `huberInstanceFun R M δ T`. -/
theorem lower_bound_deterministic_on_instance {n T : ℕ} (hn : 0 < n) {R M δ : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10)) (hT : δ⁻¹ ^ 2 ≤ (T : ℝ))
    (g' : Fin n → EuclideanSpace ℝ (Fin (lowerBoundDim T)) →
      EuclideanSpace ℝ (Fin (lowerBoundDim T)))
    (hg' : ∀ i x, coordSupportProg (g' i x) ≤ coordSupportProg x + 1)
    (τ : CausalSharedRandKProtocol n (lowerBoundDim T) T)
    (hzr : ∀ ω, IsBroadcastZeroRespecting
      (fun _ ↦ huberInstanceSubgrad R M δ T) g' (protocolTrace τ ω)) :
    ((1 - Real.exp (-1)) / (8 * Real.sqrt 3)) * (M * R / Real.sqrt (δ * (T : ℝ))) ≤
      ∫ ω, (distAverage n (fun _ ↦ huberInstanceFun R M δ T) (protocolTrace τ ω).output -
          distAverage n (fun _ ↦ huberInstanceFun R M δ T) (huberInstanceMin R δ T))
        ∂(randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T) := by
  have hδ0 : 0 ≤ δ := hδ.1.le
  have hm9 : 9 ≤ lowerBoundActiveCoords δ T := nine_le_lowerBoundActiveCoords hδ hT
  have hm_pos : 0 < lowerBoundActiveCoords δ T := lt_of_lt_of_le (by omega) hm9
  have hmd : lowerBoundActiveCoords δ T ≤ lowerBoundDim T :=
    (lowerBoundActiveCoords_lt_lowerBoundDim hδ hT).le
  have hm_le : (lowerBoundActiveCoords δ T : ℝ) ≤ 3 * δ * (T : ℝ) :=
    lowerBoundActiveCoords_le_real hδ0 T
  have hKd : lowerBoundK δ T ≤ lowerBoundDim T := lowerBoundK_le_lowerBoundDim hδ
  have : IsProbabilityMeasure (randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T) :=
    isProbabilityMeasure_randKProductMeasure hKd
  have h12 : 12 ≤ T := twelve_le_of_mem_Ioc_inv_sq_le hδ hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  let G : Set (Fin T → Finset (Fin (lowerBoundDim T))) :=
    {ω | traceProgBound (protocolTrace τ ω) T < lowerBoundActiveCoords δ T}
  let E : Set (Fin T → Finset (Fin (lowerBoundDim T))) :=
    {ω | lowerBoundActiveCoords δ T ≤ traceProgBound (protocolTrace τ ω) T}
  have hG_eq : G = Eᶜ := by ext ω; simp [G, E, not_le]
  let gap : ℝ := M * R / (8 * Real.sqrt (3 * δ * (T : ℝ)))
  have hf'_prog : ∀ (_i : Fin n) x, coordSupportProg (huberInstanceSubgrad R M δ T x) ≤
      coordSupportProg x + 1 := fun _ x ↦ by
    rw [huberInstanceSubgrad_def]; exact coordSupportProg_huberMaxSubgrad_le hm_pos hmd x
  have hpoint : ∀ ω, G.indicator (fun _ ↦ gap) ω ≤
      distAverage n (fun _ ↦ huberInstanceFun R M δ T) (protocolTrace τ ω).output -
        distAverage n (fun _ ↦ huberInstanceFun R M δ T) (huberInstanceMin R δ T) := by
    intro ω
    rw [distAverage_const hn (huberInstanceFun R M δ T) (fun _ ↦ rfl),
      distAverage_const hn (huberInstanceFun R M δ T) (fun _ ↦ rfl),
      huberInstanceFun_def, huberInstanceMin_def]
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]
      exact huberMax_sub_min_ge_of_prog_lt_of_le hm_pos hmd hR hM.le hm_le
        (lt_of_le_of_lt ((hzr ω).coordSupportProg_output_le hf'_prog hg') hω)
    · rw [Set.indicator_of_notMem hω, huberMaxFun_huberMinPoint hm_pos hmd hR]
      linarith [huberMax_ge_min hm_pos hmd hR hM.le (protocolTrace τ ω).output]
  have hint_ind :
      (∫ ω, G.indicator (fun _ ↦ gap) ω
          ∂(randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T)) =
        (randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T).real G * gap := by
    rw [MeasureTheory.integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm]
  have hprob_E := lemma1_lower_bound_uni_le_exp_neg_one hδ hT τ hzr hf'_prog hg'
  have hprob_G :
      1 - Real.exp (-1) ≤ (randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T).real G := by
    rw [hG_eq, measureReal_compl MeasurableSet.of_discrete, Measure.real_def, measure_univ,
      ENNReal.toReal_one]
    linarith
  have hint_mono :
      (randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T).real G * gap ≤
        ∫ ω, (distAverage n (fun _ ↦ huberInstanceFun R M δ T) (protocolTrace τ ω).output -
            distAverage n (fun _ ↦ huberInstanceFun R M δ T) (huberInstanceMin R δ T))
          ∂(randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T) :=
    hint_ind ▸ MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite hpoint
  have hsqrt_split : Real.sqrt (3 * δ * (T : ℝ)) = Real.sqrt 3 * Real.sqrt (δ * (T : ℝ)) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have hid :
      ((1 - Real.exp (-1)) / (8 * Real.sqrt 3)) * (M * R / Real.sqrt (δ * (T : ℝ))) =
        (1 - Real.exp (-1)) * gap := by
    dsimp [gap]; rw [hsqrt_split]; ring
  rw [hid]
  exact (mul_le_mul_of_nonneg_right hprob_G (by dsimp [gap]; positivity)).trans hint_mono

/-- **Theorem E.1** of `arXiv:2505.06053v1`:
for any $n > 0$, $R, M > 0$, $\delta \in (0, 3/10]$, and $T \ge \delta^{-2}$, there exist
dimension $d \ge T$, Rand-$K$ parameter $1 \le K \le d$, identical convex objectives
$\{f_i\}_{i=1}^n$ with $M$-bounded subgradient oracles $\{f'_i\}_{i=1}^n$, global minimizer
$x^*$ with $\|0 - x^*\| \le R$, and shared Rand-$K$ product probability measure $P_T$ whose
coordinate compressors belong to $\mathbb{C}(\delta)$ such that every causal broadcast
zero-respecting algorithm $\tau$ satisfies
$$\mathbb{E}[f(\hat{x}_{\tau, T}) - f(x^*)] \ge
  \frac{1 - e^{-1}}{8 \sqrt{3}} \frac{M R}{\sqrt{\delta T}}.$$ -/
theorem lower_bound_deterministic {n T : ℕ} (hn : 0 < n) {R M δ : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10)) (hT : δ⁻¹ ^ 2 ≤ (T : ℝ)) :
    ∃ (d K : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (f' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (xStar : EuclideanSpace ℝ (Fin d)) (P : Measure (Fin T → Finset (Fin d))),
      T ≤ d ∧ 1 ≤ K ∧ K ≤ d ∧ IsProbabilityMeasure P ∧
      (∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i)) ∧
      (∀ i : Fin n, HasBoundedSubgradOracle M (f' i)) ∧
      (∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)), f i xStar ≤ f i x) ∧
      ‖(0 : EuclideanSpace ℝ (Fin d)) - xStar‖ ≤ R ∧
      (∀ (t : ℕ) (ht : t < T),
        IsRandContractiveCompressor δ
          (fun ω : Fin T → Finset (Fin d) ↦ coordMaskCompressor (ω ⟨t, ht⟩)) P) ∧
      ∀ (τ : CausalSharedRandKProtocol n d T),
        (∀ ω, IsBroadcastZeroRespecting f' (fun _ _ ↦ 0) (protocolTrace τ ω)) →
        ((1 - Real.exp (-1)) / (8 * Real.sqrt 3)) * (M * R / Real.sqrt (δ * (T : ℝ))) ≤
          ∫ ω, (distAverage n f (protocolTrace τ ω).output - distAverage n f xStar) ∂P := by
  have h12 : 12 ≤ T := twelve_le_of_mem_Ioc_inv_sq_le hδ hT
  have hm9 : 9 ≤ lowerBoundActiveCoords δ T := nine_le_lowerBoundActiveCoords hδ hT
  have hm_pos : 0 < lowerBoundActiveCoords δ T := lt_of_lt_of_le (by omega) hm9
  have hmd : lowerBoundActiveCoords δ T ≤ lowerBoundDim T :=
    (lowerBoundActiveCoords_lt_lowerBoundDim hδ hT).le
  have hd_pos : 0 < lowerBoundDim T := lowerBoundDim_pos hδ hT
  have hK1 : 1 ≤ lowerBoundK δ T := one_le_lowerBoundK hδ hT
  have hKd : lowerBoundK δ T ≤ lowerBoundDim T := lowerBoundK_le_lowerBoundDim hδ
  have hδ_01 : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
  refine ⟨lowerBoundDim T, lowerBoundK δ T, fun _ ↦ huberInstanceFun R M δ T,
    fun _ ↦ huberInstanceSubgrad R M δ T, huberInstanceMin R δ T,
    randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T,
    le_lowerBoundDim T, hK1, hKd, isProbabilityMeasure_randKProductMeasure hKd,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; rw [huberInstanceFun_def, huberInstanceSubgrad_def]
    exact huberMax_isConvexSubgradOracle hm_pos hd_pos hR
      (by rw [lowerBoundC_def]; positivity) (by rw [lowerBoundMu_def]; positivity)
  · intro _; rw [huberInstanceSubgrad_def]
    exact huberMax_hasBoundedSubgradOracle hm9 hd_pos hR hM
  · intro _ x
    dsimp only
    rw [huberInstanceFun_def, huberInstanceMin_def, huberMaxFun_huberMinPoint hm_pos hmd hR]
    exact huberMax_ge_min hm_pos hmd hR hM.le x
  · rw [huberInstanceMin_def]; exact norm_zero_sub_huberMinPoint_le hm_pos hmd hR
  · exact fun t ht ↦ isRandContractiveCompressor_randKProductMeasure hδ_01 hK1 hKd
      (le_lowerBoundK_div_lowerBoundDim (by omega)) ⟨t, ht⟩
  · exact fun τ hzr ↦ lower_bound_deterministic_on_instance hn hR hM hδ hT (fun _ _ ↦ 0)
      (fun _ _ ↦ by simp) τ hzr

/-- Explicit instance form of **Theorem 3.1** on the constrained
Huber instance `huberInstanceFun`, `huberInstanceConstr`, `huberInstanceSubgrad`, and
`huberInstanceMin`. -/
theorem lower_bound_unidirectional_on_instance {n T : ℕ} (hn : 0 < n) {R M δ : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10)) (hT : δ⁻¹ ^ 2 ≤ (T : ℝ)) :
    InProblemClassRM n R M (fun _ ↦ huberInstanceFun R M δ T)
        (fun _ ↦ huberInstanceConstr R M δ T) (fun _ ↦ huberInstanceSubgrad R M δ T)
        (fun _ ↦ huberInstanceSubgrad R M δ T) 0 (huberInstanceMin R δ T) ∧
      (∀ x : EuclideanSpace ℝ (Fin (lowerBoundDim T)),
        huberInstanceConstr R M δ T x =
          huberInstanceFun R M δ T x - huberInstanceFun R M δ T (huberInstanceMin R δ T)) ∧
      (∀ x : EuclideanSpace ℝ (Fin (lowerBoundDim T)),
        Optimization.hilbertSubdiff (huberInstanceConstr R M δ T) x =
          Optimization.hilbertSubdiff (huberInstanceFun R M δ T) x) ∧
      ∀ (τ : CausalSharedRandKProtocol n (lowerBoundDim T) T),
        (∀ ω, IsBroadcastZeroRespecting (fun _ ↦ huberInstanceSubgrad R M δ T)
          (fun _ ↦ huberInstanceSubgrad R M δ T) (protocolTrace τ ω)) →
        ((1 - Real.exp (-1)) / (8 * Real.sqrt 3)) * (R * M / Real.sqrt (δ * (T : ℝ))) ≤
            ∫ ω, (distAverage n (fun _ ↦ huberInstanceFun R M δ T) (protocolTrace τ ω).output -
                distAverage n (fun _ ↦ huberInstanceFun R M δ T) (huberInstanceMin R δ T))
              ∂(randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T) ∧
          ((1 - Real.exp (-1)) / (8 * Real.sqrt 3)) * (R * M / Real.sqrt (δ * (T : ℝ))) ≤
            ∫ ω, distAverage n (fun _ ↦ huberInstanceConstr R M δ T) (protocolTrace τ ω).output
              ∂(randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T) := by
  have hm9 : 9 ≤ lowerBoundActiveCoords δ T := nine_le_lowerBoundActiveCoords hδ hT
  have hm_pos : 0 < lowerBoundActiveCoords δ T := lt_of_lt_of_le (by omega) hm9
  have hmd : lowerBoundActiveCoords δ T ≤ lowerBoundDim T :=
    (lowerBoundActiveCoords_lt_lowerBoundDim hδ hT).le
  have hd_pos : 0 < lowerBoundDim T := lowerBoundDim_pos hδ hT
  have hf_cvx : ∀ _i : Fin n,
      IsConvexSubgradOracle (huberInstanceFun R M δ T) (huberInstanceSubgrad R M δ T) := by
    intro _; rw [huberInstanceFun_def, huberInstanceSubgrad_def]
    exact huberMax_isConvexSubgradOracle hm_pos hd_pos hR
      (by rw [lowerBoundC_def]; positivity) (by rw [lowerBoundMu_def]; positivity)
  have hg_cvx : ∀ _i : Fin n,
      IsConvexSubgradOracle (huberInstanceConstr R M δ T) (huberInstanceSubgrad R M δ T) :=
    fun _ x y ↦ by
      rw [huberInstanceConstr_def, huberInstanceConstr_def]; linarith [hf_cvx ⟨0, hn⟩ x y]
  have hf'_bdd : ∀ _i : Fin n, HasBoundedSubgradOracle M (huberInstanceSubgrad R M δ T) := by
    intro _; rw [huberInstanceSubgrad_def]
    exact huberMax_hasBoundedSubgradOracle hm9 hd_pos hR hM
  have hxStar_feas : huberInstanceMin R δ T ∈
      feasibleSet n (fun _ ↦ huberInstanceConstr R M δ T) := by
    rw [mem_feasibleSet_iff, distAverage_const hn (huberInstanceConstr R M δ T) (fun _ ↦ rfl),
      huberInstanceConstr_def]
    simp
  have hxStar_min : ∀ x ∈ feasibleSet n (fun _ ↦ huberInstanceConstr R M δ T),
      distAverage n (fun _ ↦ huberInstanceFun R M δ T) (huberInstanceMin R δ T) ≤
        distAverage n (fun _ ↦ huberInstanceFun R M δ T) x := fun x _ ↦ by
    rw [distAverage_const hn (huberInstanceFun R M δ T) (fun _ ↦ rfl),
      distAverage_const hn (huberInstanceFun R M δ T) (fun _ ↦ rfl),
      huberInstanceFun_def, huberInstanceMin_def, huberMaxFun_huberMinPoint hm_pos hmd hR]
    exact huberMax_ge_min hm_pos hmd hR hM.le x
  have hprob : InProblemClassRM n R M (fun _ ↦ huberInstanceFun R M δ T)
      (fun _ ↦ huberInstanceConstr R M δ T) (fun _ ↦ huberInstanceSubgrad R M δ T)
      (fun _ ↦ huberInstanceSubgrad R M δ T) 0 (huberInstanceMin R δ T) :=
    ⟨hf_cvx, hg_cvx, hf'_bdd, hf'_bdd, hxStar_feas, hxStar_min,
      by rw [huberInstanceMin_def]; exact norm_zero_sub_huberMinPoint_le hm_pos hmd hR⟩
  have hsubdiff : ∀ x : EuclideanSpace ℝ (Fin (lowerBoundDim T)),
      Optimization.hilbertSubdiff (huberInstanceConstr R M δ T) x =
        Optimization.hilbertSubdiff (huberInstanceFun R M δ T) x := fun x ↦ by
    ext v; simp only [Optimization.mem_hilbertSubdiff_iff, huberInstanceConstr_def]
    constructor <;> intro h y <;> linarith [h y]
  refine ⟨hprob, fun x ↦ huberInstanceConstr_def R M δ T x, hsubdiff, fun τ hzr ↦ ?_⟩
  have hf_bound :
      ((1 - Real.exp (-1)) / (8 * Real.sqrt 3)) * (R * M / Real.sqrt (δ * (T : ℝ))) ≤
        ∫ ω, (distAverage n (fun _ ↦ huberInstanceFun R M δ T) (protocolTrace τ ω).output -
            distAverage n (fun _ ↦ huberInstanceFun R M δ T) (huberInstanceMin R δ T))
          ∂(randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T) := by
    simpa [mul_comm M R] using lower_bound_deterministic_on_instance hn hR hM hδ hT
      (fun _ ↦ huberInstanceSubgrad R M δ T)
      (fun _ x ↦ by
        rw [huberInstanceSubgrad_def]; exact coordSupportProg_huberMaxSubgrad_le hm_pos hmd x)
      τ hzr
  have hg_eq : ∀ y,
      distAverage n (fun _ ↦ huberInstanceConstr R M δ T) y =
        distAverage n (fun _ ↦ huberInstanceFun R M δ T) y -
          distAverage n (fun _ ↦ huberInstanceFun R M δ T) (huberInstanceMin R δ T) := fun y ↦ by
    rw [distAverage_const hn (huberInstanceConstr R M δ T) (fun _ ↦ rfl),
      distAverage_const hn (huberInstanceFun R M δ T) (fun _ ↦ rfl),
      distAverage_const hn (huberInstanceFun R M δ T) (fun _ ↦ rfl), huberInstanceConstr_def]
  simp_rw [hg_eq]; exact ⟨hf_bound, hf_bound⟩

/-- **Theorem 3.1** of `arXiv:2505.06053v1`:
for any $n > 0$, $R, M > 0$, $\delta \in (0, 3/10]$, and $T \ge \delta^{-2}$, there exist
dimension $d \ge T$, Rand-$K$ parameter $1 \le K \le d$, problem instance
$(f, g, f', g', 0, x^*) \in \mathcal{H}_{R, M}$ with $g_i(x) = f_i(x) - f_i(x^*)$ and
$\partial g_i(x) = \partial f_i(x)$, and shared Rand-$K$ probability measure $P_T$ whose
coordinate compressors belong to $\mathbb{C}(\delta)$ such that every causal broadcast
zero-respecting algorithm $\tau$ satisfies both
$$\mathbb{E}[f(\hat{x}_{\tau, T}) - f(x^*)] \ge
    \frac{1 - e^{-1}}{8 \sqrt{3}} \frac{R M}{\sqrt{\delta T}}
  \quad \text{and} \quad
  \mathbb{E}[g(\hat{x}_{\tau, T})] \ge
    \frac{1 - e^{-1}}{8 \sqrt{3}} \frac{R M}{\sqrt{\delta T}}.$$ -/
theorem lower_bound_unidirectional {n T : ℕ} (hn : 0 < n) {R M δ : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10)) (hT : δ⁻¹ ^ 2 ≤ (T : ℝ)) :
    ∃ (d K : ℕ) (f g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (xStar : EuclideanSpace ℝ (Fin d)) (P : Measure (Fin T → Finset (Fin d))),
      T ≤ d ∧ 1 ≤ K ∧ K ≤ d ∧ IsProbabilityMeasure P ∧
      InProblemClassRM n R M f g f' g' 0 xStar ∧
      (∀ i x, g i x = f i x - f i xStar) ∧
      (∀ i x, Optimization.hilbertSubdiff (g i) x = Optimization.hilbertSubdiff (f i) x) ∧
      (∀ (t : ℕ) (ht : t < T),
        IsRandContractiveCompressor δ
          (fun ω : Fin T → Finset (Fin d) ↦ coordMaskCompressor (ω ⟨t, ht⟩)) P) ∧
      ∀ (τ : CausalSharedRandKProtocol n d T),
        (∀ ω, IsBroadcastZeroRespecting f' g' (protocolTrace τ ω)) →
        ((1 - Real.exp (-1)) / (8 * Real.sqrt 3)) * (R * M / Real.sqrt (δ * (T : ℝ))) ≤
            ∫ ω, (distAverage n f (protocolTrace τ ω).output - distAverage n f xStar) ∂P ∧
          ((1 - Real.exp (-1)) / (8 * Real.sqrt 3)) * (R * M / Real.sqrt (δ * (T : ℝ))) ≤
            ∫ ω, distAverage n g (protocolTrace τ ω).output ∂P := by
  have h12 : 12 ≤ T := twelve_le_of_mem_Ioc_inv_sq_le hδ hT
  have hK1 : 1 ≤ lowerBoundK δ T := one_le_lowerBoundK hδ hT
  have hKd : lowerBoundK δ T ≤ lowerBoundDim T := lowerBoundK_le_lowerBoundDim hδ
  have hδ_01 : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
  obtain ⟨hprob, hg_eq, hsubdiff, hbound⟩ :=
    lower_bound_unidirectional_on_instance hn hR hM hδ hT
  refine ⟨lowerBoundDim T, lowerBoundK δ T, fun _ ↦ huberInstanceFun R M δ T,
    fun _ ↦ huberInstanceConstr R M δ T, fun _ ↦ huberInstanceSubgrad R M δ T,
    fun _ ↦ huberInstanceSubgrad R M δ T, huberInstanceMin R δ T,
    randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T,
    le_lowerBoundDim T, hK1, hKd, isProbabilityMeasure_randKProductMeasure hKd,
    hprob, fun _ ↦ hg_eq, fun _ ↦ hsubdiff, ?_, hbound⟩
  exact fun t ht ↦ isRandContractiveCompressor_randKProductMeasure hδ_01 hK1 hKd
    (le_lowerBoundK_div_lowerBoundDim (by omega)) ⟨t, ht⟩

/-- Direct instantiation of `lower_bound_unidirectional_on_instance` on unidirectional `Safe-EF`
with shared Rand-`K` compression (`safeEFSharedRandKProtocol`), confirming non-vacuity and
optimality of the `Ω(RM / √(δ T))` rate for `Safe-EF` across all stepsizes `γ` and thresholds
`c`. -/
theorem safeEF_unidirectional_lower_bound {n T : ℕ} (hn : 0 < n) {R M δ : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10)) (hT : δ⁻¹ ^ 2 ≤ (T : ℝ))
    (γ c : ℝ) :
    let τ := safeEFSharedRandKProtocol n (lowerBoundDim T) T γ c
      (fun _ ↦ huberInstanceConstr R M δ T) (fun _ ↦ huberInstanceSubgrad R M δ T)
      (fun _ ↦ huberInstanceSubgrad R M δ T)
    ((1 - Real.exp (-1)) / (8 * Real.sqrt 3)) * (R * M / Real.sqrt (δ * (T : ℝ))) ≤
        ∫ ω, (distAverage n (fun _ ↦ huberInstanceFun R M δ T) (protocolTrace τ ω).output -
            distAverage n (fun _ ↦ huberInstanceFun R M δ T) (huberInstanceMin R δ T))
          ∂(randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T) ∧
      ((1 - Real.exp (-1)) / (8 * Real.sqrt 3)) * (R * M / Real.sqrt (δ * (T : ℝ))) ≤
        ∫ ω, distAverage n (fun _ ↦ huberInstanceConstr R M δ T) (protocolTrace τ ω).output
          ∂(randKProductMeasure (lowerBoundDim T) (lowerBoundK δ T) T) := by
  intro τ
  exact (lower_bound_unidirectional_on_instance hn hR hM hδ hT).2.2.2 τ
    (safeEFSharedRandKProtocol_isBroadcastZeroRespecting γ c _ _ _)

end LowerBounds

end Papers.arxiv_2505_06053
