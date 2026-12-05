module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Song, Ziyuan Luo, Xiufeng Huang, Sheng
   Li, Renjie Wan, "Unified Steganography via Implicit Neural Representation", arXiv:2505.01749,
   https://arxiv.org/abs/2505.01749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2505_01749.ImplicitConsensus
public import Papers.arxiv_2505_01749.StegaEmbedding

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Smooth SIREN Instantiation, Magnitude-Pruning Robustness, and Search Space Bounds

This module connects the U-INR framework to concrete multi-layer SIREN implicit neural
representations, proves magnitude-pruning robustness and mask search-space lower bounds, and
provides non-degenerate joint witnesses:

- **SIREN smoothness & modality parameter counts** (Section 4.1 & Appendix 7.1,
  `main.tex:260-266, 613, 637`): joint `ContDiff ℝ k` regularity of `sirenForward` in
  `(weights, coordinates)` for arbitrary depth and widths (covering `k = ⊤` / `C^∞` and `C^ω`),
  and exact parameter counts for the paper's 2D-image, audio, and SDF SIREN configurations.
- **Magnitude-based pruning invariance** (Section 5.3, Table 4, Appendix 7.3,
  `main.tex:554-579, 627-638`): whenever active secret weight magnitudes strictly exceed all
  cover weight magnitudes and the pruning budget satisfies `q ≤ |M̄_e|`, bottom-`q` magnitude
  pruning preserves 100% of the secret weights, secret predictions, and secret MSE loss. Paired
  with a compiling sharpness counterexample showing secret erasure when separation fails.
- **Combinatorial mask search-space bounds** (Section 4.4, `main.tex:377`): exact count
  `Nat.choose n p` of cardinality-`p` binary masks, universal lower bound
  `(n / p)^p ≤ Nat.choose n p`, and exponential lower bound for balanced `S = 0.5` masks.
- **End-to-end non-degenerate SIREN witness**: simultaneous unconditional inhabitation of
  Algorithm 1 exact selection, exact secret extraction, and 33% magnitude-pruning invariance on
  a nontrivial 2D-to-1D multi-layer SIREN network with 9 parameters.
-/

public section

namespace Papers.arxiv_2505_01749

/-! ### Smoothness and Parameter Counts of Concrete SIREN Networks -/

/-- Joint `ContDiff ℝ k` regularity of an affine layer in `(weights, input)`. -/
theorem affineLayer_contDiff_joint (dIn dOut : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : (Fin (layerParamCount dIn dOut) → ℝ) × (Fin dIn → ℝ) ↦
      affineLayer dIn dOut p.1 p.2) := by
  rw [contDiff_pi]
  intro j
  have hfun : (fun p : (Fin (layerParamCount dIn dOut) → ℝ) × (Fin dIn → ℝ) ↦
      affineLayer dIn dOut p.1 p.2 j) =
      fun p ↦ (∑ i : Fin dIn, p.1 (layerWeightIndex j i) * p.2 i) +
        p.1 (layerBiasIndex dIn j) := by
    funext p
    exact affineLayer_eq_sum_add_bias dIn dOut p.1 p.2 j
  rw [hfun]
  refine ContDiff.add ?_ ((contDiff_apply ℝ _ (layerBiasIndex dIn j)).comp contDiff_fst)
  refine ContDiff.sum fun i _ ↦ ?_
  exact ((contDiff_apply ℝ _ (layerWeightIndex j i)).comp contDiff_fst).mul
    ((contDiff_apply ℝ _ i).comp contDiff_snd)

/-- Joint `ContDiff ℝ k` regularity of a sinusoidal SIREN layer in `(weights, input)`. -/
theorem sirenLayer_contDiff_joint (dIn dOut : ℕ) (ω : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : (Fin (layerParamCount dIn dOut) → ℝ) × (Fin dIn → ℝ) ↦
      sirenLayer dIn dOut ω p.1 p.2) := by
  rw [contDiff_pi]
  intro j
  have hfun : (fun p : (Fin (layerParamCount dIn dOut) → ℝ) × (Fin dIn → ℝ) ↦
      sirenLayer dIn dOut ω p.1 p.2 j) =
      fun p ↦ Real.sin (ω * affineLayer dIn dOut p.1 p.2 j) := by
    funext p
    exact sirenLayer_eq_sin dIn dOut ω p.1 p.2 j
  rw [hfun]
  exact ContDiff.sin (contDiff_const.mul
    ((contDiff_apply ℝ _ j).comp (affineLayer_contDiff_joint dIn dOut)))

/-- Joint `ContDiff ℝ k` regularity of a multi-layer SIREN network in `(weights, coordinates)`
for arbitrary input/output dimensions, frequencies, and hidden-layer widths
(`main.tex:260, 613`). -/
theorem sirenForward_contDiff_joint (dIn dOut : ℕ) (ω₀ ω : ℝ) (widths : List ℕ)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : (Fin (sirenParamCount dIn dOut widths) → ℝ) × (Fin dIn → ℝ) ↦
      sirenForward dIn dOut ω₀ ω widths p.1 p.2) := by
  induction widths generalizing dIn ω₀ with
  | nil =>
    have hfun : (fun p : (Fin (sirenParamCount dIn dOut []) → ℝ) × (Fin dIn → ℝ) ↦
        sirenForward dIn dOut ω₀ ω [] p.1 p.2) =
        fun p ↦ affineLayer dIn dOut p.1 p.2 := by
      funext p
      exact sirenForward_nil dIn dOut ω₀ ω p.1 p.2
    rw [hfun]
    exact affineLayer_contDiff_joint dIn dOut (k := k)
  | cons h hs ih =>
    have hfun :
        (fun p : (Fin (sirenParamCount dIn dOut (h :: hs)) → ℝ) × (Fin dIn → ℝ) ↦
          sirenForward dIn dOut ω₀ ω (h :: hs) p.1 p.2) =
        (fun q : (Fin (sirenParamCount h dOut hs) → ℝ) × (Fin h → ℝ) ↦
          sirenForward h dOut ω ω hs q.1 q.2) ∘
        (fun p : (Fin (sirenParamCount dIn dOut (h :: hs)) → ℝ) × (Fin dIn → ℝ) ↦
          (fun i ↦ p.1 (Fin.natAdd (layerParamCount dIn h) i),
            sirenLayer dIn h ω₀
              (fun i ↦ p.1 (Fin.castAdd (sirenParamCount h dOut hs) i)) p.2)) := by
      funext p
      exact sirenForward_cons dIn dOut h ω₀ ω hs p.1 p.2
    rw [hfun]
    refine (ih h ω).comp (ContDiff.prodMk ?_ ?_)
    · rw [contDiff_pi]
      intro i
      exact (contDiff_apply ℝ _ (Fin.natAdd (layerParamCount dIn h) i)).comp contDiff_fst
    · have hhead :
          ContDiff ℝ k (fun p : (Fin (sirenParamCount dIn dOut (h :: hs)) → ℝ) × (Fin dIn → ℝ) ↦
            ((fun i ↦ p.1 (Fin.castAdd (sirenParamCount h dOut hs) i)), p.2)) := by
        refine ContDiff.prodMk ?_ contDiff_snd
        rw [contDiff_pi]
        intro i
        exact (contDiff_apply ℝ _ (Fin.castAdd (sirenParamCount h dOut hs) i)).comp contDiff_fst
      exact (sirenLayer_contDiff_joint dIn h ω₀).comp hhead

/-- For any fixed weights `w`, SIREN inference `u ↦ sirenForward ... w u` is `ContDiff ℝ k`. -/
theorem sirenForward_contDiff_coord (dIn dOut : ℕ) (ω₀ ω : ℝ) (widths : List ℕ)
    (w : Fin (sirenParamCount dIn dOut widths) → ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun u : Fin dIn → ℝ ↦ sirenForward dIn dOut ω₀ ω widths w u) :=
  (sirenForward_contDiff_joint dIn dOut ω₀ ω widths).comp (contDiff_const.prodMk contDiff_id)

/-- For any fixed coordinate `u`, SIREN output `w ↦ sirenForward ... w u` is `ContDiff ℝ k`. -/
theorem sirenForward_contDiff_weights (dIn dOut : ℕ) (ω₀ ω : ℝ) (widths : List ℕ)
    (u : Fin dIn → ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun w : Fin (sirenParamCount dIn dOut widths) → ℝ ↦
      sirenForward dIn dOut ω₀ ω widths w u) :=
  (sirenForward_contDiff_joint dIn dOut ω₀ ω widths).comp (contDiff_id.prodMk contDiff_const)

/-- Exact parameter count of the 2D image SIREN architecture (`dIn = 2`, `dOut = 3`, four
256-unit hidden layers, `main.tex:613, 637`). -/
theorem siren_image_paramCount : sirenParamCount 2 3 [256, 256, 256, 256] = 198915 := by
  decide

/-- Exact parameter count of the 1D audio SIREN architecture (`dIn = 1`, `dOut = 1`, three
256-unit hidden layers, `main.tex:613`). -/
theorem siren_audio_paramCount : sirenParamCount 1 1 [256, 256, 256] = 132353 := by
  decide

/-- Exact parameter count of the 3D SDF SIREN architecture (`dIn = 3`, `dOut = 1`, three
256-unit hidden layers, `main.tex:613`). -/
theorem siren_sdf_paramCount : sirenParamCount 3 1 [256, 256, 256] = 132865 := by
  decide

/-! ### Magnitude-Based Pruning Robustness (Section 5.3, Table 4, Appendix 7.3) -/

/-- Ascending sorted weight magnitudes are monotone. -/
theorem sortedAscAbsWeights_monotone {n : ℕ} (w : Fin n → ℝ) :
    Monotone (sortedAscAbsWeights w) := by
  rw [sortedAscAbsWeights_eq_comp]
  exact Tuple.monotone_sort (absWeight w)

private theorem card_filter_abs_lt_eq_sortedAsc {n : ℕ} (w : Fin n → ℝ) (a : ℝ) :
    (Finset.univ.filter fun i : Fin n ↦ |w i| < a).card =
      (Finset.univ.filter fun j : Fin n ↦ sortedAscAbsWeights w j < a).card := by
  classical
  refine Finset.card_bij (fun i _ ↦ (Tuple.sort (absWeight w)).symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [sortedAscAbsWeights_eq_comp, Function.comp_apply, Equiv.apply_symm_apply, absWeight_eq_abs]
    exact hi
  · intro i₁ _ i₂ _ h
    exact (Tuple.sort (absWeight w)).symm.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨Tuple.sort (absWeight w) j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sortedAscAbsWeights_eq_comp, Function.comp_apply, absWeight_eq_abs] at hj
    exact hj

/-- Under strict magnitude separation between secret and cover weights, any pruning budget
`1 ≤ q ≤ |M̄_e|` yields a pruning threshold strictly below every active secret weight magnitude. -/
theorem pruningThreshold_lt_of_separation {n : ℕ} (w : Fin n → ℝ) (m : StegaMask n)
    {q : ℕ} (hq : 1 ≤ q) (hq_comp : q ≤ m.complement.support.card)
    (hsep : ∀ i ∈ m.support, ∀ j ∈ m.complement.support, |w j| < |w i|)
    {i : Fin n} (hi : i ∈ m.support) :
    have hqn : q ≤ n := le_trans hq_comp (by
      have := m.card_support_add_complement
      omega)
    pruningThreshold w q hq hqn < |w i| := by
  intro hqn
  have hsub : m.complement.support ⊆ Finset.univ.filter (fun j : Fin n ↦ |w j| < |w i|) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hsep i hi j hj
  have hcard : q ≤ (Finset.univ.filter fun j : Fin n ↦ sortedAscAbsWeights w j < |w i|).card := by
    rw [← card_filter_abs_lt_eq_sortedAsc]
    exact le_trans hq_comp (Finset.card_le_card hsub)
  have hlt : q - 1 < (Finset.univ.filter fun j : Fin n ↦ sortedAscAbsWeights w j < |w i|).card := by
    omega
  rw [pruningThreshold_eq_sorted]
  exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone
    (f := sortedAscAbsWeights w) (j := ⟨q - 1, by omega⟩) (a := |w i|)
    (sortedAscAbsWeights_monotone w)).mp hlt

/-- Exact secret-weight preservation under bottom-`q` magnitude pruning (Section 5.3, Table 4,
Fig. 7, `main.tex:559, 632-637`): if every secret weight strictly dominates every cover weight
in magnitude and `q ≤ |M̄_e|`, magnitude pruning leaves every secret weight untouched. -/
theorem magnitudePruneOfCount_preserves_secret_weights {n : ℕ} (wFix wCover : Fin n → ℝ)
    (m : StegaMask n) {q : ℕ} (hq_comp : q ≤ m.complement.support.card)
    (hsep : ∀ i ∈ m.support, ∀ j ∈ m.complement.support, |wCover j| < |wFix i|) :
    applyMask (magnitudePruneOfCount (composeWeights wFix wCover m) q) m =
      applyMask wFix m := by
  set wSt := composeWeights wFix wCover m
  by_cases hq : 1 ≤ q
  · have hqn : q ≤ n := le_trans hq_comp (by
      have := m.card_support_add_complement
      omega)
    have hsepSt : ∀ i ∈ m.support, ∀ j ∈ m.complement.support, |wSt j| < |wSt i| := by
      intro i hi j hj
      have hiBit : m.bit i = true := (StegaMask.mem_support_iff m i).mp hi
      have hjBit : m.bit j = false := by
        have hcomp := (StegaMask.mem_support_iff m.complement j).mp hj
        simpa [StegaMask.complement_bit] using hcomp
      dsimp only [wSt]
      rw [composeWeights_of_true wFix wCover hiBit, composeWeights_of_false wFix wCover hjBit]
      exact hsep i hi j hj
    funext i
    cases hiBit : m.bit i
    · rw [applyMask_of_false _ hiBit, applyMask_of_false _ hiBit]
    · have hi : i ∈ m.support := (StegaMask.mem_support_iff m i).mpr hiBit
      have hgt : pruningThreshold wSt q hq hqn < |wSt i| :=
        pruningThreshold_lt_of_separation wSt m hq hq_comp hsepSt hi
      rw [applyMask_of_true _ hiBit, applyMask_of_true _ hiBit,
        magnitudePruneOfCount_of_gt wSt hq hqn hgt]
      dsimp only [wSt]
      rw [composeWeights_of_true wFix wCover hiBit]
  · have hq0 : q = 0 := by omega
    subst hq0
    rw [magnitudePruneOfCount_zero, composeWeights_applyMask]

/-- Ratio-based magnitude pruning invariance for U-INR secret inference and secret MSE:
when active secret weights strictly dominate cover weights and `⌊ρ · n⌋ ≤ |M̄_e|`,
magnitude pruning preserves decrypted secret predictions for any INR architecture `net`. -/
theorem magnitudePrune_preserves_secret_eval {n : ℕ} {U Y : Type*}
    (net : ImplicitNeuralRep n U Y) (wFix wCover : Fin n → ℝ) (m : StegaMask n) {ρ : ℝ}
    (hρ : pruneCount ρ n ≤ m.complement.support.card)
    (hsep : ∀ i ∈ m.support, ∀ j ∈ m.complement.support, |wCover j| < |wFix i|) (u : U) :
    secretEval net (magnitudePrune (composeWeights wFix wCover m) ρ) m u =
      secretEval net wFix m u := by
  rw [secretEval_eq, secretEval_eq, magnitudePrune_eq_ofCount,
    magnitudePruneOfCount_preserves_secret_weights wFix wCover m hρ hsep]

/-- Ratio-based magnitude pruning preserves scalar secret MSE loss identically under weight-
magnitude separation. -/
theorem magnitudePrune_preserves_secret_mse {n m : ℕ} {U : Type*}
    (net : ImplicitNeuralRep n U ℝ) (samples : Fin m → U × ℝ)
    (wFix wCover : Fin n → ℝ) (mask : StegaMask n) {ρ : ℝ}
    (hρ : pruneCount ρ n ≤ mask.complement.support.card)
    (hsep : ∀ i ∈ mask.support, ∀ j ∈ mask.complement.support, |wCover j| < |wFix i|) :
    mseLoss net samples (applyMask (magnitudePrune (composeWeights wFix wCover mask) ρ) mask) =
      mseLoss net samples (applyMask wFix mask) := by
  rw [magnitudePrune_eq_ofCount,
    magnitudePruneOfCount_preserves_secret_weights wFix wCover mask hρ hsep]

/-- Sharpness counterexample for magnitude pruning: without weight-magnitude separation, pruning
even `q = 1 ≤ |M̄_e| = 2` (25%) of a 4-weight stega network erases a secret weight. -/
theorem magnitudePrune_erases_secret_counterexample :
    ∃ (wFix wCover : Fin 4 → ℝ) (m : StegaMask 4),
      m.support.card = 2 ∧
      m.complement.support.card = 2 ∧
      pruneCount (1 / 4 : ℝ) 4 = 1 ∧
      applyMask (magnitudePrune (composeWeights wFix wCover m) (1 / 4 : ℝ)) m ≠
        applyMask wFix m := by
  let wFix : Fin 4 → ℝ := ![1, 10, 0, 0]
  let wCover : Fin 4 → ℝ := ![0, 0, 5, 6]
  let m : StegaMask 4 := ⟨![true, true, false, false]⟩
  have hcard : m.support.card = 2 := by
    rw [StegaMask.support_eq_filter]
    decide
  have hcomp : m.complement.support.card = 2 := by
    have := m.card_support_add_complement
    omega
  have hprune : pruneCount (1 / 4 : ℝ) 4 = 1 := by
    rw [pruneCount_eq_floor]
    have h : (1 / 4 : ℝ) * (4 : ℕ) = (1 : ℕ) := by norm_num
    rw [h, Nat.floor_natCast]
  refine ⟨wFix, wCover, m, hcard, hcomp, hprune, ?_⟩
  set wSt := composeWeights wFix wCover m
  have hwSt : wSt = ![1, 10, 5, 6] := by
    funext i
    fin_cases i
    · exact composeWeights_of_true wFix wCover (by decide)
    · exact composeWeights_of_true wFix wCover (by decide)
    · exact composeWeights_of_false wFix wCover (by decide)
    · exact composeWeights_of_false wFix wCover (by decide)
  have hmin : pruningThreshold wSt 1 (by omega) (by omega) = 1 := by
    rw [pruningThreshold_eq_sorted, sortedAscAbsWeights_eq_comp]
    let σ : Equiv.Perm (Fin 4) :=
      { toFun := ![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩]
        invFun := ![⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    have hmono : Monotone (absWeight wSt ∘ σ) := by
      intro i j hij
      rw [Function.comp_apply, Function.comp_apply, absWeight_eq_abs, absWeight_eq_abs, hwSt]
      fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢ <;> norm_num
    have heq := Tuple.unique_monotone (Tuple.monotone_sort (absWeight wSt)) hmono
    have h0 := congrFun heq ⟨0, by omega⟩
    rw [h0, Function.comp_apply, absWeight_eq_abs, hwSt]
    simp [σ]
  intro hcontra
  have h0 := congrFun hcontra ⟨0, by omega⟩
  have hbit0 : m.bit ⟨0, by omega⟩ = true := by decide
  rw [magnitudePrune_eq_ofCount, hprune, applyMask_of_true _ hbit0, applyMask_of_true _ hbit0] at h0
  have hle : |wSt ⟨0, by omega⟩| ≤ pruningThreshold wSt 1 (by omega) (by omega) := by
    rw [hmin, hwSt]
    simp
  rw [magnitudePruneOfCount_of_le wSt (by omega) (by omega) hle] at h0
  simp [wFix] at h0

/-! ### Combinatorial Mask Search Space Lower Bounds (Section 4.4, `main.tex:377`) -/

/-- Exact number of cardinality-`p` binary stega masks in an `n`-parameter network is
`Nat.choose n p`. -/
theorem card_stegaMasks_with_card (n p : ℕ) :
    Fintype.card { m : StegaMask n // m.support.card = p } = Nat.choose n p := by
  classical
  have heq : { m : StegaMask n // m.support.card = p } ≃
      ((Finset.univ : Finset (Fin n)).powersetCard p) :=
    { toFun := fun ⟨m, hm⟩ ↦ ⟨m.support, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hm⟩⟩
      invFun := fun ⟨s, hs⟩ ↦
        ⟨(StegaMask.equivFinset n).symm s, by
          have hs_eq : ((StegaMask.equivFinset n).symm s).support = s := by
            rw [← StegaMask.equivFinset_apply, Equiv.apply_symm_apply]
          rw [hs_eq]
          exact (Finset.mem_powersetCard.mp hs).2⟩
      left_inv := fun ⟨m, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        rw [← StegaMask.equivFinset_apply, Equiv.symm_apply_apply]
      right_inv := fun ⟨s, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        rw [← StegaMask.equivFinset_apply, Equiv.apply_symm_apply] }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Elementary binomial lower bound: for `1 ≤ p ≤ n`, `(n / p)^p ≤ Nat.choose n p`. -/
theorem ratio_pow_le_choose {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    ((n : ℝ) / (p : ℝ)) ^ p ≤ (Nat.choose n p : ℝ) := by
  induction p generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := by omega
      have hrec : ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) =
          (Nat.choose (m + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m k
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      by_cases hk0 : k = 0
      · subst hk0
        simp
      · have hk1 : 1 ≤ k := by omega
        have hih := ih hk1 hkm
        have hfrac : ((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) / (k : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          rw [div_le_div_iff₀ hk1_pos hk_pos]
          have hkmR : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hkm
          push_cast
          nlinarith
        have hpow : (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k ≤ ((m : ℝ) / (k : ℝ)) ^ k :=
          pow_le_pow_left₀ (by positivity) hfrac k
        have hchoose_eq : (Nat.choose (m + 1) (k + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by
          field_simp [ne_of_gt hk1_pos]
          linarith
        rw [pow_succ', hchoose_eq]
        exact mul_le_mul_of_nonneg_left (le_trans hpow hih) (by positivity)

/-- Lower bound on the mask search space: for `1 ≤ p ≤ n`, at least `(n / p)^p` distinct
cardinality-`p` binary stega masks exist (`main.tex:377`). -/
theorem card_stegaMasks_ge_ratio_pow {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    ((n : ℝ) / (p : ℝ)) ^ p ≤ (Fintype.card { m : StegaMask n // m.support.card = p } : ℝ) := by
  rw [card_stegaMasks_with_card]
  exact ratio_pow_le_choose hp hpn

/-- Exponential search-space lower bound for balanced `S = 0.5` stega ratio (`main.tex:412, 431`):
for `n = 2m` with `m ≥ 4`, `4^m < m · |{M_e : |M_e| = m}|`. -/
theorem card_stegaMasks_half_exponential {m : ℕ} (hm : 4 ≤ m) :
    4 ^ m < m * Fintype.card { mask : StegaMask (2 * m) // mask.support.card = m } := by
  rw [card_stegaMasks_with_card]
  exact Nat.four_pow_lt_mul_centralBinom m hm

/-! ### End-to-End Non-Degenerate Multi-Layer SIREN Witness -/

private def sirenWitnessInit : Fin 9 → ℝ :=
  ![9, -8, 1, -2, 3, -4, 7, 5, -6]

private def sirenWitnessPerm : Equiv.Perm (Fin 9) where
  toFun := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩,
    ⟨7, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩]
  invFun := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩,
    ⟨6, by omega⟩, ⟨5, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem sirenWitnessInit_threshold4 :
    magnitudeThreshold sirenWitnessInit 4 (by omega) (by omega) = 6 := by
  rw [magnitudeThreshold_eq_sorted, sortedAbsWeights_eq_comp]
  have hanti : Antitone (absWeight sirenWitnessInit ∘ sirenWitnessPerm) := by
    intro i j hij
    rw [Function.comp_apply, Function.comp_apply, absWeight_eq_abs, absWeight_eq_abs]
    fin_cases i <;> fin_cases j <;> simp [sirenWitnessPerm, sirenWitnessInit] at hij ⊢ <;> norm_num
  have heq := Tuple.unique_antitone (Tuple.antitone_sortDesc (absWeight sirenWitnessInit)) hanti
  have h3 := congrFun heq ⟨3, by omega⟩
  rw [h3, Function.comp_apply, absWeight_eq_abs]
  simp [sirenWitnessPerm, sirenWitnessInit]

private theorem stegaCount_four_ninths_nine : stegaCount (4 / 9 : ℝ) 9 = 4 := by
  rw [stegaCount_eq_floor]
  have h : (4 / 9 : ℝ) * (9 : ℕ) = (4 : ℕ) := by norm_num
  rw [h, Nat.floor_natCast]

private theorem pruneCount_one_third_nine : pruneCount (1 / 3 : ℝ) 9 = 3 := by
  rw [pruneCount_eq_floor]
  have h : (1 / 3 : ℝ) * (9 : ℕ) = (3 : ℕ) := by norm_num
  rw [h, Nat.floor_natCast]

/-- Unconditional non-degenerate end-to-end witness on a 2D-to-1D multi-layer SIREN network
(`dIn = 2`, `dOut = 1`, hidden width `2`, `9` weights, `ω₀ = ω = 1`):
simultaneously verifies Algorithm 1 exact cardinality (`p = 4` at `S = 4/9`), exact secret
extraction from the composed stega SIREN weights, exact invariance under 33% magnitude-based
pruning (`ρ = 1/3`), and nontrivial (nonzero) secret inference output at `u = (1, 2)`. -/
theorem uInr_siren_end_to_end_witness :
    ∃ (wInit wFix wCover : Fin (sirenParamCount 2 1 [2]) → ℝ) (u : Fin 2 → ℝ),
      let net := sirenForward 2 1 1 1 [2]
      let m := consensusMask wInit (4 / 9 : ℝ)
      let wSt := composeWeights wFix wCover m
      sirenParamCount 2 1 [2] = 9 ∧
      m.support.card = 4 ∧
      secretEval net wSt m u = secretEval net wFix m u ∧
      secretEval net (magnitudePrune wSt (1 / 3 : ℝ)) m u = secretEval net wFix m u ∧
      secretEval net wFix m u ≠ 0 := by
  let wInit : Fin 9 → ℝ := sirenWitnessInit
  let wFix : Fin 9 → ℝ := ![10, 10, 0, 0, 0, 0, 10, 0, 20]
  let wCover : Fin 9 → ℝ := ![0, 0, 1, 1, 1, 1, 0, 1, 0]
  let u : Fin 2 → ℝ := ![1, 2]
  have hm_eq : consensusMask wInit (4 / 9 : ℝ) =
      ⟨![true, true, false, false, false, false, true, false, true]⟩ := by
    ext i
    rw [consensusMask_eq_ofCount, stegaCount_four_ninths_nine]
    apply Bool.eq_iff_iff.mpr
    rw [consensusMaskOfCount_bit_eq_true_iff wInit (by omega) (by omega) i,
      sirenWitnessInit_threshold4]
    fin_cases i <;> simp [wInit, sirenWitnessInit] <;> norm_num
  have hcard : (consensusMask wInit (4 / 9 : ℝ)).support.card = 4 := by
    rw [hm_eq, StegaMask.support_eq_filter]
    decide
  have hcomp : (consensusMask wInit (4 / 9 : ℝ)).complement.support.card = 5 := by
    have := (consensusMask wInit (4 / 9 : ℝ)).card_support_add_complement
    omega
  have hfix_ge : ∀ i ∈ (consensusMask wInit (4 / 9 : ℝ)).support, 10 ≤ |wFix i| := by
    intro i hi
    rw [hm_eq, StegaMask.mem_support_iff] at hi
    fin_cases i <;> simp [wFix] at hi ⊢; norm_num
  have hcov_le : ∀ j ∈ (consensusMask wInit (4 / 9 : ℝ)).complement.support, |wCover j| ≤ 1 := by
    intro j hj
    rw [hm_eq, StegaMask.mem_support_iff, StegaMask.complement_bit] at hj
    fin_cases j <;> simp [wCover] at hj ⊢
  have hsep : ∀ i ∈ (consensusMask wInit (4 / 9 : ℝ)).support,
      ∀ j ∈ (consensusMask wInit (4 / 9 : ℝ)).complement.support, |wCover j| < |wFix i| :=
    fun i hi j hj ↦ by linarith [hfix_ge i hi, hcov_le j hj]
  have hρ : pruneCount (1 / 3 : ℝ) 9 ≤
      (consensusMask wInit (4 / 9 : ℝ)).complement.support.card := by
    rw [pruneCount_one_third_nine, hcomp]
    omega
  let net9 : ImplicitNeuralRep 9 (Fin 2 → ℝ) (Fin 1 → ℝ) := sirenForward 2 1 1 1 [2]
  have hne : secretEval net9 wFix (consensusMask wInit (4 / 9 : ℝ)) u ≠ 0 := by
    intro hzero
    have hval := congrFun hzero ⟨0, by omega⟩
    rw [Pi.zero_apply, secretEval_eq] at hval
    have hstep : net9 (applyMask wFix (consensusMask wInit (4 / 9 : ℝ))) u =
        affineLayer 2 1
          (fun i ↦ applyMask wFix (consensusMask wInit (4 / 9 : ℝ))
            (Fin.natAdd (layerParamCount 2 2) i))
          (sirenLayer 2 2 1
            (fun i ↦ applyMask wFix (consensusMask wInit (4 / 9 : ℝ))
              (Fin.castAdd (sirenParamCount 2 1 []) i)) u) :=
      (sirenForward_cons 2 1 2 1 1 []
        (applyMask wFix (consensusMask wInit (4 / 9 : ℝ))) u).trans
        (sirenForward_nil 2 1 1 1 _ _)
    rw [hstep, affineLayer_eq_sum_add_bias, Fin.sum_univ_two] at hval
    have hf6 : (Fin.natAdd (layerParamCount 2 2)
        (layerWeightIndex (dIn := 2) (dOut := 1) ⟨0, by omega⟩ 0) : Fin 9) =
        (⟨6, by omega⟩ : Fin 9) :=
      Fin.ext (by rw [Fin.val_natAdd, layerWeightIndex_val]; decide)
    have hf7 : (Fin.natAdd (layerParamCount 2 2)
        (layerWeightIndex (dIn := 2) (dOut := 1) ⟨0, by omega⟩ 1) : Fin 9) =
        (⟨7, by omega⟩ : Fin 9) :=
      Fin.ext (by rw [Fin.val_natAdd, layerWeightIndex_val]; decide)
    have hf8 : (Fin.natAdd (layerParamCount 2 2)
        (layerBiasIndex 2 (dOut := 1) ⟨0, by omega⟩) : Fin 9) =
        (⟨8, by omega⟩ : Fin 9) :=
      Fin.ext (by rw [Fin.val_natAdd, layerBiasIndex_val]; decide)
    have hbit6 : (consensusMask wInit (4 / 9 : ℝ)).bit
        (Fin.natAdd (layerParamCount 2 2)
          (layerWeightIndex (dIn := 2) (dOut := 1) ⟨0, by omega⟩ 0)) = true := by
      have hb : (consensusMask wInit (4 / 9 : ℝ)).bit (⟨6, by omega⟩ : Fin 9) = true := by
        rw [hm_eq]; decide
      exact (congrArg (consensusMask wInit (4 / 9 : ℝ)).bit hf6).trans hb
    have hbit7 : (consensusMask wInit (4 / 9 : ℝ)).bit
        (Fin.natAdd (layerParamCount 2 2)
          (layerWeightIndex (dIn := 2) (dOut := 1) ⟨0, by omega⟩ 1)) = false := by
      have hb : (consensusMask wInit (4 / 9 : ℝ)).bit (⟨7, by omega⟩ : Fin 9) = false := by
        rw [hm_eq]; decide
      exact (congrArg (consensusMask wInit (4 / 9 : ℝ)).bit hf7).trans hb
    have hbit8 : (consensusMask wInit (4 / 9 : ℝ)).bit
        (Fin.natAdd (layerParamCount 2 2)
          (layerBiasIndex 2 (dOut := 1) ⟨0, by omega⟩)) = true := by
      have hb : (consensusMask wInit (4 / 9 : ℝ)).bit (⟨8, by omega⟩ : Fin 9) = true := by
        rw [hm_eq]; decide
      exact (congrArg (consensusMask wInit (4 / 9 : ℝ)).bit hf8).trans hb
    have hw6 :
        applyMask wFix (consensusMask wInit (4 / 9 : ℝ))
          (Fin.natAdd (layerParamCount 2 2)
            (layerWeightIndex (dIn := 2) (dOut := 1) ⟨0, by omega⟩ 0)) = 10 := by
      rw [applyMask_of_true wFix hbit6]
      exact (congrArg wFix hf6).trans (by simp [wFix])
    have hw7 :
        applyMask wFix (consensusMask wInit (4 / 9 : ℝ))
          (Fin.natAdd (layerParamCount 2 2)
            (layerWeightIndex (dIn := 2) (dOut := 1) ⟨0, by omega⟩ 1)) = 0 :=
      applyMask_of_false wFix hbit7
    have hw8 :
        applyMask wFix (consensusMask wInit (4 / 9 : ℝ))
          (Fin.natAdd (layerParamCount 2 2)
            (layerBiasIndex 2 (dOut := 1) ⟨0, by omega⟩)) = 20 := by
      rw [applyMask_of_true wFix hbit8]
      exact (congrArg wFix hf8).trans (by simp [wFix])
    rw [hw6, hw7, hw8, sirenLayer_eq_sin] at hval
    have hsin : -1 ≤ Real.sin (1 * affineLayer 2 2
        (fun i ↦ applyMask wFix (consensusMask wInit (4 / 9 : ℝ))
          (Fin.castAdd (sirenParamCount 2 1 []) i)) u 0) := Real.neg_one_le_sin _
    linarith
  have hrec :
      secretEval net9 (composeWeights wFix wCover (consensusMask wInit (4 / 9 : ℝ)))
          (consensusMask wInit (4 / 9 : ℝ)) u =
        secretEval net9 wFix (consensusMask wInit (4 / 9 : ℝ)) u := by
    rw [secretEval_eq, secretEval_eq, composeWeights_applyMask]
  have hpr :
      secretEval net9
          (magnitudePrune (composeWeights wFix wCover (consensusMask wInit (4 / 9 : ℝ)))
            (1 / 3 : ℝ))
          (consensusMask wInit (4 / 9 : ℝ)) u =
        secretEval net9 wFix (consensusMask wInit (4 / 9 : ℝ)) u :=
    magnitudePrune_preserves_secret_eval net9
      wFix wCover (consensusMask wInit (4 / 9 : ℝ)) hρ hsep u
  exact ⟨wInit, wFix, wCover, u, rfl, hcard, hrec, hpr, hne⟩

end Papers.arxiv_2505_01749
