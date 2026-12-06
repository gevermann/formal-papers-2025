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

public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.PhaseBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2510_15473.CollisionEvents
import Papers.arxiv_2510_15473.ConstantDiscrepancy
import Papers.arxiv_2510_15473.ExcessTokens
import Papers.arxiv_2510_15473.ProcessCoupling
import Papers.arxiv_2510_15473.ProcessProperties
import Papers.arxiv_2510_15473.ProcessShift

/-!
# Section 7: Smoothing Time Relation and Main Discrepancy Theorems

Formalizes the core theorems of Section 7 of `arXiv:2510.15473v1`:
1. Lemma 19 (`Camera-Ready-arXiv-long.tex:2188-2195`, `tauGlobalSmoothing_prob_ge_marginal` and
   `tauGlobalSmoothing_prob_ge`): a `(τg, τl)`-good (or marginally `(τg, τl)`-good) matching
   sequence is `(K, ε)`-smoothing within `⌊(3 * log (K / ε) / log n) * τg⌋` rounds with
   probability at least `1 - n⁻²`.
2. Theorem 2.1 (`Camera-Ready-arXiv-long.tex:723-740`, `mainResult_discr4_standard`,
   `mainResult_discr4_hs`, `mainResult_standard`, `mainResult_hs`,
   `exists_mainResult_standard`, `exists_mainResult_hs`): for arbitrary initial discrepancy
   `K ≥ 1`, achieves discrepancy `≤ 4` with probability `≥ 1 - exp(-(1/200) * log n / log log n)`
   and discrepancy `≤ 3` with probability `≥ 1 - exp(-(log n)^(1 - c))` in
   `O((log(Kn)/log n) * τg + (log n / log log n) * τl)` rounds.

All proofs use standard Lean axioms only.

## Formalization Notes

* `mainResult_discr4_*`, `mainResult_*`, and `exists_mainResult_*` use `IsGoodMatchingSeq`
  (which includes roundwise independence `iIndepFun M P`, as relied on in the paper's stage
  restarts at `Camera-Ready-arXiv-long.tex:1885, 2236-2263`), while Lemma 19
  (`tauGlobalSmoothing_prob_ge_marginal`) holds from `IsMarginallyGoodMatchingSeq` alone.
* `mainResult_standard` and `mainResult_hs` make explicit `1 ≤ K` (so `log(K * n) / log n ≥ 1`)
  and explicit large-`n` thresholds (`10^14 ≤ log n`, `min (c / 4) (1 / 4) * log (log n) ≥ 20`,
  `32 * log (log n) ≤ (log n) ^ min (c / 4) (1 / 4)`), which are discharged asymptotically for
  `n ≥ n₀(c)` in `exists_mainResult_standard` and `exists_mainResult_hs`.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section TauGlobalSmoothing

private lemma three_mul_ceil_div_le {n K ε : ℝ} (hn : 2 ≤ n)
    (hdiv : 2 * n ^ 2 ≤ K / ε) :
    let q := Real.log (K / ε) / Real.log (2 * n ^ 2)
    let x := 3 * Nat.ceil q
    1 ≤ q ∧ 3 ≤ x ∧ (x : ℝ) ≤ 3 * Real.log (K / ε) / Real.log n := by
  intro q x
  have hn_pos : 0 < n := by positivity
  have hlog_n : 0 < Real.log n := Real.log_pos (by linarith)
  have h2n2_gt1 : 1 < 2 * n ^ 2 := by nlinarith
  have hlog_2n2 : 0 < Real.log (2 * n ^ 2) := Real.log_pos h2n2_gt1
  have h2_le : 2 * Real.log n < Real.log (2 * n ^ 2) := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hn_pos.ne'), Real.log_pow]
    push_cast
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hlog_le : Real.log (2 * n ^ 2) ≤ Real.log (K / ε) :=
    Real.log_le_log (by positivity) hdiv
  have hq1 : 1 ≤ q := (le_div_iff₀ hlog_2n2).mpr (by linarith)
  have hceil1 : 1 ≤ Nat.ceil q := Nat.ceil_pos.mpr (by positivity)
  have hx3 : 3 ≤ x := by omega
  refine ⟨hq1, hx3, ?_⟩
  let k := Nat.ceil q
  have hqx : (k : ℝ) ≤ 2 * q := by
    by_cases hk1 : k = 1
    · rw [hk1, Nat.cast_one]; linarith
    · have hk2 : 2 ≤ k := by omega
      have hkm1 : ((k - 1 : ℕ) : ℝ) < q := by
        by_contra h
        push Not at h
        have := Nat.ceil_le.mpr h
        omega
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hkm1
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
  have hdiv_r : (x : ℝ) ≤ 6 * q := by
    dsimp only [x]
    push_cast
    change 3 * (k : ℝ) ≤ 6 * q
    linarith
  have hlog_K_nn : 0 ≤ Real.log (K / ε) := hlog_2n2.le.trans hlog_le
  have h2q : 2 * q ≤ Real.log (K / ε) / Real.log n := by
    dsimp only [q]
    rw [show 2 * (Real.log (K / ε) / Real.log (2 * n ^ 2)) =
      Real.log (K / ε) / (Real.log (2 * n ^ 2) / 2) by ring]
    exact div_le_div_of_nonneg_left hlog_K_nn hlog_n (by linarith)
  calc (x : ℝ) ≤ 3 * (2 * q) := by linarith
    _ ≤ 3 * (Real.log (K / ε) / Real.log n) := by linarith
    _ = 3 * Real.log (K / ε) / Real.log n := by ring

private lemma finite_subgraph_main {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (Subgraph G) :=
  Finite.of_injective (fun H : Subgraph G ↦ (H.verts, H.Adj)) fun H₁ H₂ h ↦ by
    cases H₁; cases H₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private lemma measurableSingletonClass_pi_main {ι α : Type*} [Finite ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] : MeasurableSingletonClass (ι → α) :=
  ⟨fun g ↦ (show ({g} : Set (ι → α)) = Set.pi Set.univ fun i ↦ {g i} by
    ext x; simp [funext_iff]) ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _⟩

private noncomputable def blockProdMat {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (a b : ℕ) (f : Finset.Icc a b → Subgraph G) : Matrix V V ℝ :=
  matrixProd (fun s ↦ if hs : s ∈ Finset.Icc a b then balancingMatrix (f ⟨s, hs⟩) else 1) a b

private lemma blockProdMat_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (a b : ℕ) :
    blockProdMat a b (fun i ↦ M i.1) = matrixProd (fun s ↦ balancingMatrix (M s)) a b := by
  by_cases hab : a ≤ b
  · simp only [blockProdMat, matrixProd_def, hab, ↓reduceIte]
    suffices ∀ len : ℕ, a + len ≤ b + 1 →
        matrixProdFrom (fun s ↦ if hs : s ∈ Finset.Icc a b then balancingMatrix (M s) else 1)
          a len =
        matrixProdFrom (fun s ↦ balancingMatrix (M s)) a len by
      exact this (b - a + 1) (by omega)
    intro len hlen
    induction len with
    | zero => simp
    | succ len ih =>
      rw [matrixProdFrom_succ, matrixProdFrom_succ, ih (by omega)]
      have hmem : a + len ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp [hmem]
  · simp [blockProdMat, matrixProd_of_lt, Nat.lt_of_not_ge hab]

private lemma measurable_rowDistSqUniform_interval {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} (hm : ∀ t, Measurable (M t))
    (a b : ℕ) (u : V) :
    Measurable (fun ω ↦
      rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) a b) u) := by
  have := finite_subgraph_main G
  have := measurableSingletonClass_pi_main (ι := Finset.Icc a b) (α := Subgraph G)
  have hf : Measurable (fun f : Finset.Icc a b → Subgraph G ↦
      rowDistSqUniform (blockProdMat a b f) u) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [show (fun ω ↦ rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) a b) u) =
      (fun f : Finset.Icc a b → Subgraph G ↦ rowDistSqUniform (blockProdMat a b f) u) ∘
        (fun ω i ↦ M i.1 ω) from funext fun ω ↦
    congrArg (rowDistSqUniform · u) (blockProdMat_eq (fun s ↦ M s ω) a b).symm]
  exact hf.comp (Measurable.of_eval fun i ↦ hm i.1)

private lemma isSmoothingSeq_of_blocks {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching) {τg : ℕ} (hτg : 1 ≤ τg)
    {c K : ℝ} (hc0 : 0 ≤ c) (hK : 0 < K) :
    ∀ (m : ℕ) (S : Finset ℕ), S ⊆ Finset.range m →
      (∀ i ∈ S, IsSmoothingSeq (fun s ↦ M (i * τg + s)) τg 1 c) →
      ∀ x₀ : V → ℝ, discr x₀ ≤ K →
        discr (x₀ ᵥ* matrixProd (fun s ↦ balancingMatrix (M s)) 1 (m * τg)) ≤ K * c ^ S.card
  | 0, S, hSsub, _, x₀, hx₀ => by
    have hS0 : S = ∅ := Finset.subset_empty.mp (Finset.range_zero ▸ hSsub)
    subst hS0
    simpa [matrixProd_of_lt] using hx₀
  | m + 1, S, hSsub, hSgood, x₀, hx₀ => by
    let A := matrixProd (fun s ↦ balancingMatrix (M s)) 1 (m * τg)
    let B := matrixProd (fun s ↦ balancingMatrix (M s)) (m * τg + 1) ((m + 1) * τg)
    have hmul : matrixProd (fun s ↦ balancingMatrix (M s)) 1 ((m + 1) * τg) = A * B := by
      by_cases hm0 : m = 0
      · subst hm0
        simp [A, B, matrixProd_of_lt]
      · rw [← matrixProd_mul_matrixProd _ (by omega : 1 ≤ m * τg + 1)
          (Nat.mul_le_mul_right τg (Nat.le_succ m))]
    have hB_shift : B = matrixProd (fun s ↦ balancingMatrix (M (m * τg + s))) 1 τg := by
      dsimp only [B]
      rw [Nat.succ_mul, ← matrixProd_shift (fun s ↦ balancingMatrix (M s)) (m * τg) 1 τg]
    have hB_ds : B ∈ doublyStochastic ℝ V :=
      matrixProd_mem_doublyStochastic (fun s ↦ balancingMatrix_mem_doublyStochastic (hM s)) _ _
    let y := x₀ ᵥ* A
    rw [hmul, ← Matrix.vecMul_vecMul]
    change discr (y ᵥ* B) ≤ _
    by_cases hmS : m ∈ S
    · have hsub_erase : S.erase m ⊆ Finset.range m := fun i hi ↦ by
        obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
        have hi_lt : i < m + 1 := Finset.mem_range.mp (hSsub hiS)
        exact Finset.mem_range.mpr (by omega)
      have ih := isSmoothingSeq_of_blocks M hM hτg hc0 hK m (S.erase m) hsub_erase
        (fun i hi ↦ hSgood i (Finset.mem_erase.mp hi).2) x₀ hx₀
      have hcard : (S.erase m).card + 1 = S.card := Finset.card_erase_add_one hmS
      rw [← hcard, pow_succ, ← mul_assoc]
      by_cases hdy : 0 < discr y
      · have hsm := (hSgood m hmS).smul hdy
        rw [isSmoothingSeq_iff] at hsm
        have h1 := hsm.2 y (by rw [mul_one])
        rw [← hB_shift] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right ih hc0)
      · have hdy0 : discr y ≤ 0 := not_lt.mp hdy
        exact (discr_vecMul_le_of_mem_doublyStochastic hB_ds y).trans (hdy0.trans (by positivity))
    · have hsub_m : S ⊆ Finset.range m := fun i hi ↦ by
        have hi_lt : i < m + 1 := Finset.mem_range.mp (hSsub hi)
        have hne : i ≠ m := fun h ↦ hmS (h ▸ hi)
        exact Finset.mem_range.mpr (by omega)
      have ih := isSmoothingSeq_of_blocks M hM hτg hc0 hK m S hsub_m hSgood x₀ hx₀
      exact (discr_vecMul_le_of_mem_doublyStochastic hB_ds y).trans ih

private lemma tauGlobalSmoothing_prob_ge_of_div {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hmarg₀ : IsMarginallyGoodMatchingSeq M τg τl P)
    (hM_match : ∀ t ω, (M t ω).IsMatching) (hM_meas : ∀ t, Measurable (M t))
    {K ε : ℝ} (hK : 0 < K) (hε0 : 0 < ε) (hdiv : 2 * (Fintype.card V : ℝ) ^ 2 ≤ K / ε)
    (hn : 16 ≤ Fintype.card V) :
    let n := (Fintype.card V : ℝ)
    let tStar := Nat.floor (3 * Real.log (K / ε) / Real.log n * (τg : ℝ))
    P.real {ω | IsSmoothingSeq (fun s ↦ M s ω) tStar K ε} ≥ 1 - 1 / n ^ 2 := by
  classical
  intro n tStar
  have hmarg := (isMarginallyGoodMatchingSeq_iff M τg τl P).mp hmarg₀
  have hn2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (by omega : 2 ≤ Fintype.card V)
  have hn16 : (16 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn_pos : 0 < n := by positivity
  have hτg_pos : 1 ≤ τg := tauGlobal_pos_of_isMarginallyGood hmarg₀ (by omega)
  let q := Real.log (K / ε) / Real.log (2 * n ^ 2)
  let x := 3 * Nat.ceil q
  obtain ⟨_, hx3, hx_le⟩ := three_mul_ceil_div_le hn2 hdiv
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 3) hx3
  have hxτ_le : x * τg ≤ tStar := by
    dsimp only [tStar]
    refine Nat.le_floor ?_
    push_cast
    exact mul_le_mul_of_nonneg_right hx_le (Nat.cast_nonneg τg)
  have htStar_pos : 1 ≤ tStar :=
    le_trans (Nat.le_mul_of_pos_right 1 hτg_pos |>.trans
      (Nat.mul_le_mul_right τg (Nat.le_trans (by decide : 1 ≤ 3) hx3))) hxτ_le
  let badBlock : ℕ → Set Ω := fun i ↦ {ω | ∃ u : V, ((Fintype.card V : ℝ) ^ 7)⁻¹ <
    rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) (i * τg + 1) (i * τg + τg)) u}
  have hbad_meas : ∀ i, MeasurableSet (badBlock i) := fun i ↦ by
    have heq : badBlock i = ⋃ u : V, (fun ω ↦
        rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω))
          (i * τg + 1) (i * τg + τg)) u) ⁻¹' Set.Ioi (((Fintype.card V : ℝ) ^ 7)⁻¹) := by
      ext ω; simp [badBlock]
    rw [heq]
    exact MeasurableSet.iUnion fun u ↦
      (measurable_rowDistSqUniform_interval hM_meas (i * τg + 1) (i * τg + τg) u)
        measurableSet_Ioi
  have hbad_prob : ∀ i, P.real (badBlock i) ≤ 1 / n ^ 3 := fun i ↦ by
    have hcomp_eq : (badBlock i)ᶜ = {ω | ∀ u : V,
        rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω))
          (i * τg + 1) (i * τg + τg)) u ≤ ((Fintype.card V : ℝ) ^ 7)⁻¹} := by
      ext ω; simp [badBlock]
    have hprob := hmarg.1 (i * τg)
    rw [← hcomp_eq, measureReal_compl (hbad_meas i) (μ := P), probReal_univ] at hprob
    change _ ≤ 1 - P.real (badBlock i) at hprob
    rw [one_div]
    linarith
  let Z : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range x, (badBlock i).indicator (fun _ ↦ (1 : ℝ)) ω
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦
    Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hZ_int : Integrable Z P :=
    integrable_finsetSum _ fun i _ ↦ (integrable_const _).indicator (hbad_meas i)
  have hZ_meas : Measurable Z :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hbad_meas i)
  have hEZ : ∫ ω, Z ω ∂P ≤ (x : ℝ) / n ^ 3 := by
    rw [integral_finsetSum _ fun i _ ↦ (integrable_const _).indicator (hbad_meas i)]
    calc ∑ i ∈ Finset.range x, ∫ ω, (badBlock i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P
        = ∑ i ∈ Finset.range x, P.real (badBlock i) := Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_indicator_const _ (hbad_meas i), smul_eq_mul, mul_one]
      _ ≤ ∑ _ ∈ Finset.range x, (1 / n ^ 3) := Finset.sum_le_sum fun i _ ↦ hbad_prob i
      _ = (x : ℝ) / n ^ 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hZ_nn) hZ_int
    ((x : ℝ) / 2)
  have hfail_le : P.real {ω | (x : ℝ) / 2 ≤ Z ω} ≤ 1 / n ^ 2 := by
    have h1 : P.real {ω | (x : ℝ) / 2 ≤ Z ω} ≤ 2 / n ^ 3 := by
      have hx2_pos : 0 < (x : ℝ) / 2 := by positivity
      refine le_of_mul_le_mul_left ?_ hx2_pos
      calc ((x : ℝ) / 2) * P.real {ω | (x : ℝ) / 2 ≤ Z ω}
          ≤ ∫ ω, Z ω ∂P := hmarkov
        _ ≤ (x : ℝ) / n ^ 3 := hEZ
        _ = ((x : ℝ) / 2) * (2 / n ^ 3) := by ring
    have h2 : 2 / n ^ 3 ≤ 1 / n ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h1.trans h2
  have hcompl_eq : {ω | (x : ℝ) / 2 ≤ Z ω}ᶜ = {ω | Z ω < (x : ℝ) / 2} := by ext ω; simp
  have hgood_ge : 1 - 1 / n ^ 2 ≤ P.real {ω | Z ω < (x : ℝ) / 2} := by
    rw [← hcompl_eq, show {ω | (x : ℝ) / 2 ≤ Z ω}ᶜ = (Z ⁻¹' Set.Ici ((x : ℝ) / 2))ᶜ from rfl,
      measureReal_compl (hZ_meas measurableSet_Ici) (μ := P), probReal_univ]
    change P.real (Z ⁻¹' Set.Ici ((x : ℝ) / 2)) ≤ 1 / n ^ 2 at hfail_le
    linarith
  refine hgood_ge.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let c : ℝ := 1 / (2 * n ^ 2)
  have hc0 : 0 ≤ c := by positivity
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]; rw [div_le_one (by positivity)]; nlinarith
  let goodPred : ℕ → Prop := fun i ↦ IsSmoothingSeq (fun s ↦ M (i * τg + s) ω) τg 1 c
  have hgood_of_not_bad : ∀ i ∈ Finset.range x, ω ∉ badBlock i → goodPred i := fun i _ hi ↦ by
    simp only [badBlock, Set.mem_ofPred_eq, not_exists, not_lt] at hi
    refine isSmoothingSeq_of_rowDistSqUniform_le (fun s ↦ M (i * τg + s) ω)
      (fun s ↦ hM_match (i * τg + s) ω) hτg_pos zero_lt_one hc0 fun u ↦ ?_
    rw [matrixProd_shift (fun s ↦ balancingMatrix (M s ω)) (i * τg) 1 τg]
    refine (hi u).trans ?_
    have heq : (c / (2 * 1 * n)) ^ 2 = (16 * n ^ 6)⁻¹ := by
      dsimp only [c]; field_simp [hn_pos.ne']; ring
    rw [show ((Fintype.card V : ℝ) ^ 7)⁻¹ = (n ^ 7)⁻¹ by rfl,
      show (c / (2 * 1 * (Fintype.card V : ℝ))) ^ 2 = (c / (2 * 1 * n)) ^ 2 by rfl, heq]
    refine inv_anti₀ (by positivity) ?_
    have hn6 : 0 ≤ n ^ 6 := by positivity
    calc 16 * n ^ 6 ≤ n * n ^ 6 := mul_le_mul_of_nonneg_right hn16 hn6
      _ = n ^ 7 := by ring
  let badFin := (Finset.range x).filter (fun i ↦ ω ∈ badBlock i)
  have hZ_eq : Z ω = (badFin.card : ℝ) := by
    dsimp only [Z, badFin]
    have hpt : ∀ i ∈ Finset.range x, (badBlock i).indicator (fun _ ↦ (1 : ℝ)) ω =
        if ω ∈ badBlock i then 1 else 0 := fun i _ ↦ by
      by_cases h : ω ∈ badBlock i <;> simp [h]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let goodFin := (Finset.range x).filter goodPred
  have hgood_ge_x : (x : ℝ) / 2 ≤ (goodFin.card : ℝ) := by
    have hsub : (Finset.range x \ badFin) ⊆ goodFin := fun i hi ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨hi.1, hgood_of_not_bad i hi.1 fun h ↦ hi.2 ⟨hi.1, h⟩⟩
    have hbad_le_x : badFin.card ≤ x :=
      (Finset.card_filter_le (Finset.range x) (fun i ↦ ω ∈ badBlock i)).trans (by simp)
    have hcard_sdiff : x - badFin.card ≤ goodFin.card := by
      have h1 := Finset.card_sdiff_of_subset
        (Finset.filter_subset (fun i ↦ ω ∈ badBlock i) (Finset.range x))
      rw [Finset.card_range] at h1
      exact h1 ▸ Finset.card_le_card hsub
    have hcard_r : (x : ℝ) - (badFin.card : ℝ) ≤ (goodFin.card : ℝ) := by
      rw [← Nat.cast_sub hbad_le_x]
      exact_mod_cast hcard_sdiff
    linarith
  have hsm_x := isSmoothingSeq_of_blocks (fun s ↦ M s ω) (fun s ↦ hM_match s ω)
    hτg_pos hc0 hK x goodFin (Finset.filter_subset _ _) fun i hi ↦ (Finset.mem_filter.mp hi).2
  rw [isSmoothingSeq_iff]
  refine ⟨htStar_pos, fun x₀ hx₀ ↦ ?_⟩
  have hanti := discr_vecMul_matrixProd_antitone (fun s ↦ M s ω) (fun s ↦ hM_match s ω) x₀
    hxτ_le
  refine hanti.trans ((hsm_x x₀ hx₀).trans ?_)
  change K * c ^ goodFin.card ≤ ε
  have hpow_le : c ^ goodFin.card ≤ c ^ q := by
    rw [← Real.rpow_natCast c goodFin.card]
    refine Real.rpow_le_rpow_of_exponent_ge hc_pos hc_le1 ?_
    have hx_eq : (x : ℝ) = 3 * (Nat.ceil q : ℝ) := by dsimp only [x]; push_cast; ring
    linarith [Nat.le_ceil q]
  have hcq : c ^ q = ε / K := by
    have hc_eq : c = (2 * n ^ 2)⁻¹ := by dsimp only [c]; ring
    rw [hc_eq, Real.rpow_def_of_pos (inv_pos.mpr (by positivity)), Real.log_inv]
    have hlog_2n2_ne : Real.log (2 * n ^ 2) ≠ 0 := (Real.log_pos (by nlinarith)).ne'
    have harg : -(Real.log (2 * n ^ 2)) * q = Real.log (ε / K) := by
      dsimp only [q]
      rw [Real.log_div hε0.ne' hK.ne', Real.log_div hK.ne' hε0.ne']
      field_simp [hlog_2n2_ne]
      ring
    rw [harg, Real.exp_log (div_pos hε0 hK)]
  calc K * c ^ goodFin.card ≤ K * c ^ q := mul_le_mul_of_nonneg_left hpow_le hK.le
    _ = ε := by rw [hcq]; field_simp [hK.ne']

/-- Lemma 19 (`Camera-Ready-arXiv-long.tex:2188-2195`): marginal `(τg, τl)`-goodness alone
(without `iIndepFun M P`) implies `(K, ε)`-smoothing in `⌊3 * log(K / ε) / log n * τg⌋` rounds
with probability at least `1 - n⁻²`. -/
theorem tauGlobalSmoothing_prob_ge_marginal {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hmarg : IsMarginallyGoodMatchingSeq M τg τl P)
    (hM_match : ∀ t ω, (M t ω).IsMatching) (hM_meas : ∀ t, Measurable (M t))
    {K ε : ℝ} (hK : 2 * (Fintype.card V : ℝ) ^ 2 ≤ K) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : 16 ≤ Fintype.card V) :
    let n := (Fintype.card V : ℝ)
    let tStar := Nat.floor (3 * Real.log (K / ε) / Real.log n * (τg : ℝ))
    P.real {ω | IsSmoothingSeq (fun s ↦ M s ω) tStar K ε} ≥ 1 - 1 / n ^ 2 := by
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hdiv : 2 * (Fintype.card V : ℝ) ^ 2 ≤ K / ε :=
    hK.trans ((le_div_iff₀ hε0).mpr (mul_le_of_le_one_right hK_pos.le hε1))
  exact tauGlobalSmoothing_prob_ge_of_div hmarg hM_match hM_meas hK_pos hε0 hdiv hn

/-- Lemma 19 (`Camera-Ready-arXiv-long.tex:2188-2195`): a `(τg, τl)`-good matching sequence is
`(K, ε)`-smoothing in `⌊3 * log(K / ε) / log n * τg⌋` rounds with probability at least `1 - n⁻²`. -/
theorem tauGlobalSmoothing_prob_ge {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {K ε : ℝ} (hK : 2 * (Fintype.card V : ℝ) ^ 2 ≤ K) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : 16 ≤ Fintype.card V) :
    let n := (Fintype.card V : ℝ)
    let tStar := Nat.floor (3 * Real.log (K / ε) / Real.log n * (τg : ℝ))
    P.real {ω | IsSmoothingSeq (fun s ↦ M s ω) tStar K ε} ≥ 1 - 1 / n ^ 2 :=
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  tauGlobalSmoothing_prob_ge_marginal hMr.1 hMr.2.2.1 hMr.2.2.2 hK hε0 hε1 hn

end TauGlobalSmoothing

section MainTheoremProof

private noncomputable def pastMatchLift {V : Type*} {G : SimpleGraph V} (t₀ : ℕ)
    (m : Fin (t₀ + 1) → Subgraph G) (s : ℕ) : Subgraph G := by
  classical
  exact if hs : s ≤ t₀ then
    let H := m ⟨s, Nat.lt_succ_of_le hs⟩
    if H.IsMatching then H else ⊥
  else ⊥

private lemma pastMatchLift_isMatching {V : Type*} {G : SimpleGraph V} (t₀ : ℕ)
    (m : Fin (t₀ + 1) → Subgraph G) (s : ℕ) : (pastMatchLift t₀ m s).IsMatching := by
  classical
  dsimp only [pastMatchLift]
  split_ifs with h1 h2
  · exact h2
  · intro _ hv; simp at hv
  · intro _ hv; simp at hv

private lemma pastMatchLift_eq_on {V Ω : Type*} {G : SimpleGraph V} (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (t₀ : ℕ) (ω : Ω) {s : ℕ} (hs : s ≤ t₀) :
    pastMatchLift t₀ (fun i : Fin (t₀ + 1) ↦ M i.1 ω) s = M s ω := by
  classical
  simp only [pastMatchLift, hs, ↓reduceDIte, hM s ω, ↓reduceIte]

private lemma measurableSet_excess_past {V : Type*} [Finite V] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    (t₀ : ℕ) (x₀ : V → ℕ) (B : (V → ℕ) → Prop) :
    MeasurableSet {p : (Fin (t₀ + 1) → Subgraph G) × (ℕ × Sym2 V → Bool) |
      B (standardRun (pastMatchLift t₀ p.1) (pastMatchLift_isMatching t₀ p.1)
        (fun s e ↦ p.2 (s, e)) x₀ t₀)} := by
  classical
  have := Fintype.ofFinite V
  have := finite_subgraph_main G
  let res : (Fin (t₀ + 1) → Subgraph G) × (ℕ × Sym2 V → Bool) →
      (Fin (t₀ + 1) → Subgraph G) × (Fin (t₀ + 1) × Sym2 V → Bool) :=
    fun p ↦ (p.1, fun i ↦ p.2 (i.1.1, i.2))
  have hres : Measurable res :=
    measurable_fst.prodMk
      ((measurable_pi_iff.2 fun i : Fin (t₀ + 1) × Sym2 V ↦
        measurable_pi_apply (i.1.1, i.2)).comp measurable_snd)
  have hfin : Finite ((Fin (t₀ + 1) → Subgraph G) × (Fin (t₀ + 1) × Sym2 V → Bool)) :=
    inferInstance
  have := measurableSingletonClass_pi_main (ι := Fin (t₀ + 1)) (α := Subgraph G)
  have := measurableSingletonClass_pi_main (ι := Fin (t₀ + 1) × Sym2 V) (α := Bool)
  let cExt (q : Fin (t₀ + 1) × Sym2 V → Bool) (s : ℕ) (e : Sym2 V) : Bool :=
    if hs : s ≤ t₀ then q (⟨s, Nat.lt_succ_of_le hs⟩, e) else false
  have heq : {p : (Fin (t₀ + 1) → Subgraph G) × (ℕ × Sym2 V → Bool) |
      B (standardRun (pastMatchLift t₀ p.1) (pastMatchLift_isMatching t₀ p.1)
        (fun s e ↦ p.2 (s, e)) x₀ t₀)} =
      res ⁻¹' {q : (Fin (t₀ + 1) → Subgraph G) × (Fin (t₀ + 1) × Sym2 V → Bool) |
        B (standardRun (pastMatchLift t₀ q.1) (pastMatchLift_isMatching t₀ q.1)
          (cExt q.2) x₀ t₀)} := by
    ext ⟨m, c⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    refine iff_of_eq (congrArg B (standardRun_congr_pos x₀ (fun _ _ _ ↦ rfl)
      (fun s _ hs2 ↦ funext fun e ↦ ?_)))
    simp only [cExt, hs2, ↓reduceDIte, res]
  rw [heq]
  exact ((Set.toFinite _).measurableSet).preimage hres

private lemma prob_excessTokens_after_smoothing_ge {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) {K : ℝ} (hx₀ : natDiscr x₀ ≤ K) (hK : (Fintype.card V : ℝ) ≤ K)
    (hn : 16 ≤ Fintype.card V) :
    let n := (Fintype.card V : ℝ)
    let t₀ := Nat.floor (3 * Real.log (2 * K * n) / Real.log n * (τg : ℝ))
    P.real {ω | ∑ w : V, max ((standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₀ w : ℝ) - avgLoad x₀) 0 ≤ 16 * n} ≥
      1 - 3 / n ^ 2 := by
  classical
  intro n t₀
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hsr := (isFairStandardCoinProcess_iff M sCoins P).mp hs
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : 0 < n := by dsimp only [n]; positivity
  have hK_pos : 0 < K := by linarith
  have hdiv : 2 * n ^ 2 ≤ K / (1 / (2 * n)) := by
    rw [show K / (1 / (2 * n)) = 2 * K * n by field_simp [hn_pos.ne']]
    nlinarith
  have hsm_prob := tauGlobalSmoothing_prob_ge_of_div hMr.1 hMr.2.2.1 hMr.2.2.2
    hK_pos (by positivity : 0 < 1 / (2 * n)) hdiv hn
  rw [show K / (1 / (2 * n)) = 2 * K * n by field_simp [hn_pos.ne']] at hsm_prob
  change 1 - 1 / n ^ 2 ≤ P.real {ω | IsSmoothingSeq (fun s ↦ M s ω) t₀ K (1 / (2 * n))} at hsm_prob
  have := finite_subgraph_main G
  have := measurableSingletonClass_pi_main (ι := Fin (t₀ + 1)) (α := Subgraph G)
  let Mpast : Ω → (Fin (t₀ + 1) → Subgraph G) := fun ω i ↦ M i.1 ω
  let CoinsAll : Ω → (ℕ × Sym2 V → Bool) := fun ω p ↦ sCoins p.1 p.2 ω
  have hMpast : Measurable Mpast := measurable_pi_iff.2 fun i ↦ hMr.2.2.2 i.1
  have hCoinsAll : Measurable CoinsAll := measurable_pi_iff.2 fun p ↦ hsr.1 p.1 p.2
  have hind : IndepFun Mpast CoinsAll P :=
    hsr.2.2.2.comp (φ := fun (f : ℕ → Subgraph G) (i : Fin (t₀ + 1)) ↦ f i.1)
      (ψ := fun (g : ℕ → Sym2 V → Bool) (p : ℕ × Sym2 V) ↦ g p.1 p.2)
      (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
      (measurable_pi_iff.2 fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  let A : Set (Fin (t₀ + 1) → Subgraph G) :=
    {m | (∀ i, (m i).IsMatching) ∧ IsSmoothingSeq (pastMatchLift t₀ m) t₀ K (1 / (2 * n))}
  let B : (Fin (t₀ + 1) → Subgraph G) → Set (ℕ × Sym2 V → Bool) := fun m ↦
    {c | ∑ w : V, max ((standardRun (pastMatchLift t₀ m) (pastMatchLift_isMatching t₀ m)
      (fun s e ↦ c (s, e)) x₀ t₀ w : ℝ) - avgLoad x₀) 0 ≤ 16 * n}
  have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hB_meas : MeasurableSet {p : (Fin (t₀ + 1) → Subgraph G) × (ℕ × Sym2 V → Bool) |
      p.2 ∈ B p.1} :=
    measurableSet_excess_past t₀ x₀
      fun y ↦ ∑ w : V, max ((y w : ℝ) - avgLoad x₀) 0 ≤ 16 * n
  have hq : ∀ m ∈ A, 1 - 2 / n ^ 2 ≤ P.real (CoinsAll ⁻¹' B m) := fun m hm ↦ by
    have hnt := toNToken_standard (pastMatchLift t₀ m) (pastMatchLift_isMatching t₀ m) sCoins
      hsr.1 hsr.2.1 hsr.2.2.1 x₀ t₀ K hx₀ hm.2
    exact hnt
  have hcomp := measureReal_inter_ge_of_indepFun hMpast hCoinsAll hind hA_meas hB_meas hq
  have hA_eq : Mpast ⁻¹' A = {ω | IsSmoothingSeq (fun s ↦ M s ω) t₀ K (1 / (2 * n))} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, Mpast]
    constructor
    · rintro ⟨_, hsm⟩
      rw [isSmoothingSeq_iff] at hsm ⊢
      refine ⟨hsm.1, fun y hy ↦ ?_⟩
      have hcon : matrixProd (fun s ↦ balancingMatrix (pastMatchLift t₀ (fun i ↦ M i.1 ω) s))
          1 t₀ = matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t₀ := by
        refine matrixProd_congr_Icc _ _ fun s _ hs2 ↦ ?_
        rw [pastMatchLift_eq_on M hMr.2.2.1 t₀ ω hs2]
      rw [← hcon]
      exact hsm.2 y hy
    · intro hsm
      refine ⟨fun i ↦ hMr.2.2.1 i.1 ω, ?_⟩
      rw [isSmoothingSeq_iff] at hsm ⊢
      refine ⟨hsm.1, fun y hy ↦ ?_⟩
      have hcon : matrixProd (fun s ↦ balancingMatrix (pastMatchLift t₀ (fun i ↦ M i.1 ω) s))
          1 t₀ = matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t₀ := by
        refine matrixProd_congr_Icc _ _ fun s _ hs2 ↦ ?_
        rw [pastMatchLift_eq_on M hMr.2.2.1 t₀ ω hs2]
      rw [hcon]
      exact hsm.2 y hy
  have hsub : {ω | Mpast ω ∈ A ∧ CoinsAll ω ∈ B (Mpast ω)} ⊆
      {ω | ∑ w : V, max ((standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₀ w : ℝ) - avgLoad x₀) 0 ≤ 16 * n} := by
    intro ω ⟨_, hωB⟩
    simp only [B, Set.mem_ofPred_eq, CoinsAll, Mpast] at hωB ⊢
    have hrun := standardRun_congr_pos x₀
      (M₁ := pastMatchLift t₀ (fun i ↦ M i.1 ω)) (M₂ := fun s ↦ M s ω)
      (hM₁ := pastMatchLift_isMatching t₀ (fun i ↦ M i.1 ω))
      (hM₂ := fun s ↦ hMr.2.2.1 s ω)
      (c₁ := fun s e ↦ sCoins s e ω) (c₂ := fun s e ↦ sCoins s e ω)
      (fun s _ hs2 ↦ pastMatchLift_eq_on M hMr.2.2.1 t₀ ω hs2) (fun _ _ _ ↦ rfl)
    rwa [← hrun]
  have hprod_ge : 1 - 3 / n ^ 2 ≤ (1 - 2 / n ^ 2) * (1 - 1 / n ^ 2) := by
    have : 0 ≤ 2 / n ^ 4 := by positivity
    linarith [show (1 - 2 / n ^ 2) * (1 - 1 / n ^ 2) = 1 - 3 / n ^ 2 + 2 / n ^ 4 by ring]
  have h12_nn : 0 ≤ 1 - 2 / n ^ 2 := by
    have hn16 : (16 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
    have : (2 : ℝ) ≤ n ^ 2 := by nlinarith
    have : 2 / n ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr this
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsm_prob h12_nn
  rw [← hA_eq] at hmul
  exact hprod_ge.trans (hmul.trans (hcomp.trans (measureReal_mono hsub (measure_ne_top P _))))

private lemma discr4_error_combine {n : ℝ} (hn_pos : 0 < n) (hn : 10 ^ 14 ≤ Real.log n) :
    let ℓ := Real.log n / Real.log (Real.log n)
    3 / n ^ 2 + Real.exp (-(1 / 80 : ℝ) * ℓ) + Real.exp (-(1 / 160 : ℝ) * ℓ) ≤
      Real.exp (-(1 / 200 : ℝ) * ℓ) := by
  intro ℓ
  have hll := real_twenty_eight_lt_log hn
  have hll_pos : 0 < Real.log (Real.log n) := by linarith
  have hsq := real_log_sq_le_of_le hn
  have hll_le : Real.log (Real.log n) ≤ (2 / 10 ^ 6 : ℝ) * ℓ := by
    calc Real.log (Real.log n)
        = Real.log (Real.log n) ^ 2 / Real.log (Real.log n) := by field_simp [hll_pos.ne']
      _ ≤ ((2 / 10 ^ 6 : ℝ) * Real.log n) / Real.log (Real.log n) :=
          div_le_div_of_nonneg_right hsq hll_pos.le
      _ = (2 / 10 ^ 6 : ℝ) * ℓ := by dsimp only [ℓ]; ring
  have hℓ_ge : (14 * 10 ^ 6 : ℝ) ≤ ℓ := by linarith
  have hℓ_le_log : ℓ ≤ Real.log n := div_le_self (by linarith [hn]) (by linarith)
  have ht1 : 3 / n ^ 2 ≤ Real.exp (-(1 / 160 : ℝ) * ℓ) := by
    have hneq : n = Real.exp (Real.log n) := (Real.exp_log hn_pos).symm
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      calc (3 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hdiv_eq : 3 / n ^ 2 = 3 * Real.exp (-2 * Real.log n) := by
      conv_lhs => rw [hneq]
      rw [← Real.exp_nat_mul, show -2 * Real.log n = -((2 : ℕ) * Real.log n) by norm_num,
        Real.exp_neg, div_eq_mul_inv]
    rw [hdiv_eq]
    calc 3 * Real.exp (-2 * Real.log n)
        ≤ Real.exp 2 * Real.exp (-2 * Real.log n) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (2 + -2 * Real.log n) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / 160 : ℝ) * ℓ) := Real.exp_le_exp.mpr (by linarith)
  have ht2 : Real.exp (-(1 / 80 : ℝ) * ℓ) ≤ Real.exp (-(1 / 160 : ℝ) * ℓ) :=
    Real.exp_le_exp.mpr (by linarith)
  have ht3 : 3 * Real.exp (-(1 / 160 : ℝ) * ℓ) ≤ Real.exp (-(1 / 200 : ℝ) * ℓ) := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      calc (3 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc 3 * Real.exp (-(1 / 160 : ℝ) * ℓ)
        ≤ Real.exp 2 * Real.exp (-(1 / 160 : ℝ) * ℓ) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (2 + -(1 / 160 : ℝ) * ℓ) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / 200 : ℝ) * ℓ) := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma discr3_error_combine {n c : ℝ} (hc0 : 0 < c)
    (hn : 10 ^ 14 ≤ Real.log n)
    (hδ_dom : c < 1 → 32 * Real.log (Real.log n) ≤ Real.log n ^ (c / 4)) :
    let δ := min (c / 4) (1 / 4)
    let x := Real.log n
    let ℓ := x / Real.log x
    Real.exp (-(1 / 200 : ℝ) * ℓ) + 2 * Real.exp (-x ^ (1 - 2 * δ)) ≤
      Real.exp (-x ^ (1 - c)) := by
  intro δ x ℓ
  have hx_pos : 0 < x := by dsimp only [x]; linarith [hn]
  have hx1 : 1 ≤ x := by dsimp only [x]; linarith [hn]
  have hll := real_twenty_eight_lt_log hn
  have hll_pos : 0 < Real.log x := by dsimp only [x]; linarith
  have hsq := real_log_sq_le_of_le hn
  have hll_le : Real.log x ≤ (2 / 10 ^ 6 : ℝ) * ℓ := by
    calc Real.log x = Real.log x ^ 2 / Real.log x := by field_simp [hll_pos.ne']
      _ ≤ ((2 / 10 ^ 6 : ℝ) * x) / Real.log x :=
          div_le_div_of_nonneg_right hsq hll_pos.le
      _ = (2 / 10 ^ 6 : ℝ) * ℓ := by dsimp only [ℓ, x]; ring
  have hℓ_ge : (14 * 10 ^ 6 : ℝ) ≤ ℓ := by linarith
  by_cases hc1 : 1 ≤ c
  · have hδ_eq : δ = 1 / 4 := min_eq_right (by linarith)
    have h12δ : 1 - 2 * δ = 1 / 2 := by rw [hδ_eq]; ring
    have hxc_le : x ^ (1 - c) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_zero x)
    have hxhalf : (3 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have hp : (3 : ℝ) ^ (2 : ℕ) ≤ (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx_pos.le,
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        dsimp only [x]; linarith
      exact (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg hx_pos.le _)
        (by decide : 2 ≠ 0)).mp hp
    have ht1 : Real.exp (-(1 / 200 : ℝ) * ℓ) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by linarith)
    have ht2 : Real.exp (-x ^ (1 - 2 * δ)) ≤ Real.exp (-3) := by
      rw [h12δ]; exact Real.exp_le_exp.mpr (by linarith)
    have h3e : 3 * Real.exp (-3) ≤ Real.exp (-1) := by
      have h3_le : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.exp_one_gt_d9
        calc (3 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      calc 3 * Real.exp (-3)
          ≤ Real.exp 2 * Real.exp (-3) := mul_le_mul_of_nonneg_right h3_le (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    exact (by linarith : Real.exp (-(1 / 200 : ℝ) * ℓ) + 2 * Real.exp (-x ^ (1 - 2 * δ)) ≤
      3 * Real.exp (-3)).trans (h3e.trans (Real.exp_le_exp.mpr (by linarith)))
  · have hclt : c < 1 := not_le.mp hc1
    have hdom := hδ_dom hclt
    change 32 * Real.log x ≤ x ^ (c / 4) at hdom
    have hδ_eq : δ = c / 4 := min_eq_left (by linarith)
    have hxc1_ge : 1 ≤ x ^ (1 - c) := Real.one_le_rpow hx1 (by linarith)
    have hq4 : (32 * Real.log x) ^ (2 : ℕ) ≤ x ^ (c / 2) := by
      calc (32 * Real.log x) ^ (2 : ℕ)
          ≤ (x ^ (c / 4)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hdom 2
        _ = x ^ (c / 2) := by
            rw [← Real.rpow_natCast (x ^ (c / 4)) 2, ← Real.rpow_mul hx_pos.le]
            congr 1; ring
    have hq4_ge : (4 : ℝ) ≤ x ^ (c / 2) := by
      have : (4 : ℝ) ≤ (32 * Real.log x) ^ 2 := by nlinarith
      linarith
    have h12δ_ge : x ^ (1 - c) + 2 ≤ x ^ (1 - 2 * δ) := by
      have hsplit : 1 - 2 * δ = (1 - c) + c / 2 := by rw [hδ_eq]; ring
      rw [hsplit, Real.rpow_add hx_pos]
      nlinarith
    have h2e : 2 * Real.exp (-x ^ (1 - 2 * δ)) ≤ (1 / 2 : ℝ) * Real.exp (-x ^ (1 - c)) := by
      have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.exp_one_gt_d9
        calc (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hneg2 : Real.exp (-2) ≤ (1 / 4 : ℝ) := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
        linarith
      calc 2 * Real.exp (-x ^ (1 - 2 * δ))
          ≤ 2 * Real.exp (-(x ^ (1 - c) + 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
        _ = 2 * Real.exp (-2) * Real.exp (-x ^ (1 - c)) := by
            rw [show -(x ^ (1 - c) + 2) = -2 + -x ^ (1 - c) by ring, Real.exp_add]; ring
        _ ≤ 2 * (1 / 4 : ℝ) * Real.exp (-x ^ (1 - c)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hneg2 zero_le_two)
              (Real.exp_pos _).le
        _ = (1 / 2 : ℝ) * Real.exp (-x ^ (1 - c)) := by ring
    have hxc_ge : 400 * Real.log x ≤ x ^ c := by
      have hp : (32 * Real.log x) ^ (4 : ℕ) ≤ x ^ c := by
        calc (32 * Real.log x) ^ (4 : ℕ)
            ≤ (x ^ (c / 4)) ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) hdom 4
          _ = x ^ c := by
              rw [← Real.rpow_natCast (x ^ (c / 4)) 4, ← Real.rpow_mul hx_pos.le]
              congr 1; ring
      have h400 : 400 * Real.log x ≤ (32 * Real.log x) ^ 4 := by
        have h1 : (28 : ℝ) ≤ Real.log x := hll.le
        have h2 : (400 : ℝ) ≤ 32 ^ 4 * 28 ^ 3 := by norm_num
        nlinarith [sq_nonneg (Real.log x - 28)]
      linarith
    have hℓ_split : x ^ (1 - c) + 1 ≤ (1 / 200 : ℝ) * ℓ := by
      have hx_eq : x = x ^ (1 - c) * x ^ c := by
        rw [← Real.rpow_add hx_pos, show (1 - c) + c = (1 : ℝ) by ring, Real.rpow_one]
      have hdiv_ge : 2 * Real.log x ≤ x ^ c / 200 := by linarith
      have h1 : 2 * x ^ (1 - c) ≤ (1 / 200 : ℝ) * ℓ := by
        dsimp only [ℓ]
        rw [mul_comm 2 (x ^ (1 - c)),
          show x / Real.log x = (x ^ (1 - c) * x ^ c) / Real.log x from
            congrArg (· / Real.log x) hx_eq,
          show (1 / 200 : ℝ) * (x ^ (1 - c) * x ^ c / Real.log x) =
            x ^ (1 - c) * ((x ^ c / 200) / Real.log x) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx_pos.le _)
        exact (le_div_iff₀ hll_pos).mpr (by linarith)
      linarith
    have h1e : Real.exp (-(1 / 200 : ℝ) * ℓ) ≤ (1 / 2 : ℝ) * Real.exp (-x ^ (1 - c)) := by
      have hneg1 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      calc Real.exp (-(1 / 200 : ℝ) * ℓ)
          ≤ Real.exp (-(x ^ (1 - c) + 1)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-1) * Real.exp (-x ^ (1 - c)) := by
            rw [show -(x ^ (1 - c) + 1) = -1 + -x ^ (1 - c) by ring, Real.exp_add]
        _ ≤ (1 / 2 : ℝ) * Real.exp (-x ^ (1 - c)) :=
            mul_le_mul_of_nonneg_right hneg1 (Real.exp_pos _).le
    linarith

private lemma tau_time_bound {n K c : ℝ} {τg τl : ℕ} (hK : 1 ≤ K)
    (hn : 10 ^ 14 ≤ Real.log n) (hn_ge2 : 2 ≤ n) (hc0 : 0 < c) :
    let δ := min (c / 4) (1 / 4)
    let K' := max K n
    let t₀ := Nat.floor (3 * Real.log (2 * K' * n) / Real.log n * (τg : ℝ))
    let dt12 := twoPhaseRound τg τl n
    let dt3 := 2 * τg + Nat.floor (5 / (δ * Real.log (Real.log n)) * Real.log n) * τl
    let C := max 15 (12 + 5 / δ)
    ((t₀ + 2 * dt12 + dt3 : ℕ) : ℝ) ≤
      C * (Real.log (K * n) / Real.log n * (τg : ℝ) +
        Real.log n / Real.log (Real.log n) * (τl : ℝ)) := by
  intro δ K' t₀ dt12 dt3 C
  have hn_pos : 0 < n := by positivity
  have hlog_n_pos : 0 < Real.log n := by linarith [hn]
  have hll_pos : 0 < Real.log (Real.log n) := by linarith [real_twenty_eight_lt_log hn]
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hratio_ge1 : 1 ≤ Real.log (K * n) / Real.log n := by
    rw [le_div_iff₀ hlog_n_pos, one_mul]
    exact Real.log_le_log hn_pos (le_mul_of_one_le_left hn_pos.le hK)
  have ht₀_le : (t₀ : ℝ) ≤ 9 * (Real.log (K * n) / Real.log n) * (τg : ℝ) := by
    have hK'_le : K' ≤ K * n := max_le (le_mul_of_one_le_right (by linarith) (by linarith))
      (le_mul_of_one_le_left hn_pos.le hK)
    have h2K'n_le : 2 * K' * n ≤ (K * n) ^ 3 := by
      have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK (by decide)
      calc 2 * K' * n ≤ 2 * (K * n) * n := by nlinarith
        _ ≤ n * (K * n) * n := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hn_ge2 (by positivity)) hn_pos.le
        _ = K * n ^ 3 := by ring
        _ ≤ K ^ 3 * n ^ 3 := mul_le_mul_of_nonneg_right hK3 (by positivity)
        _ = (K * n) ^ 3 := by ring
    have hlog_le : Real.log (2 * K' * n) ≤ 3 * Real.log (K * n) := by
      have h1 : Real.log (2 * K' * n) ≤ Real.log ((K * n) ^ 3) :=
        Real.log_le_log (by positivity) h2K'n_le
      rwa [Real.log_pow, show ((3 : ℕ) : ℝ) = 3 by norm_num] at h1
    have hfl : (t₀ : ℝ) ≤ 3 * Real.log (2 * K' * n) / Real.log n * (τg : ℝ) :=
      Nat.floor_le (by
        have h1 : 1 ≤ 2 * K' * n := by
          have : 1 ≤ K' := le_max_of_le_left hK
          nlinarith
        have := Real.log_nonneg h1
        positivity)
    calc (t₀ : ℝ) ≤ 3 * Real.log (2 * K' * n) / Real.log n * (τg : ℝ) := hfl
      _ ≤ 3 * (3 * Real.log (K * n)) / Real.log n * (τg : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg τg)
          exact div_le_div_of_nonneg_right (by linarith) hlog_n_pos.le
      _ = 9 * (Real.log (K * n) / Real.log n) * (τg : ℝ) := by ring
  have hdt12_le : (dt12 : ℝ) ≤ 2 * (τg : ℝ) +
      6 * (Real.log n / Real.log (Real.log n)) * (τl : ℝ) := by
    dsimp only [dt12]
    rw [twoPhaseRound_def]
    push_cast
    have hfl : (Nat.floor (6 * Real.log n / Real.log (Real.log n)) : ℝ) ≤
        6 * (Real.log n / Real.log (Real.log n)) := by
      rw [← mul_div_assoc]
      exact Nat.floor_le (by positivity)
    linarith [mul_le_mul_of_nonneg_right hfl (Nat.cast_nonneg τl)]
  have hdt3_le : (dt3 : ℝ) ≤ 2 * (τg : ℝ) +
      (5 / δ) * (Real.log n / Real.log (Real.log n)) * (τl : ℝ) := by
    dsimp only [dt3]
    push_cast
    have hfl : (Nat.floor (5 / (δ * Real.log (Real.log n)) * Real.log n) : ℝ) ≤
        (5 / δ) * (Real.log n / Real.log (Real.log n)) := by
      rw [show (5 / δ) * (Real.log n / Real.log (Real.log n)) =
        5 / (δ * Real.log (Real.log n)) * Real.log n by ring]
      exact Nat.floor_le (by positivity)
    linarith [mul_le_mul_of_nonneg_right hfl (Nat.cast_nonneg τl)]
  have hτg_part : 15 * (τg : ℝ) ≤ 15 * (Real.log (K * n) / Real.log n * (τg : ℝ)) := by
    have : 15 * (τg : ℝ) ≤ 15 * (Real.log (K * n) / Real.log n) * (τg : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg τg)
    linarith
  have hC_g : 15 ≤ C := le_max_left _ _
  have hC_l : 12 + 5 / δ ≤ C := le_max_right _ _
  have hterm_g : 15 * (Real.log (K * n) / Real.log n * (τg : ℝ)) ≤
      C * (Real.log (K * n) / Real.log n * (τg : ℝ)) :=
    mul_le_mul_of_nonneg_right hC_g (by positivity)
  have hterm_l : (12 + 5 / δ) * (Real.log n / Real.log (Real.log n) * (τl : ℝ)) ≤
      C * (Real.log n / Real.log (Real.log n) * (τl : ℝ)) :=
    mul_le_mul_of_nonneg_right hC_l (by positivity)
  push_cast
  linarith

/-- First part of Theorem 2.1 (`Camera-Ready-arXiv-long.tex:723-740`, `standardRun`): for any
initial load `x₀` with `natDiscr x₀ ≤ K`, within `t₂ = t₀ + 2 * twoPhaseRound τg τl n` rounds
`natDiscr ≤ 4` holds with probability at least `1 - exp(-(1/200) * log n / log log n)`. -/
theorem mainResult_discr4_standard {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) {K : ℝ} (hx₀ : natDiscr x₀ ≤ K)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    let K' := max K n
    let t₀ := Nat.floor (3 * Real.log (2 * K' * n) / Real.log n * (τg : ℝ))
    let t₂ := t₀ + 2 * twoPhaseRound τg τl n
    P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₂) ≤ 4} ≥
      1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) := by
  intro n K' t₀ t₂
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have h3 := three_le_card_of_le_log hn
  have h16 : 16 ≤ Fintype.card V := by
    have hpoly := card_ge_poly14_of_le_log hn
    have hx14 : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 14 :=
      one_le_pow₀ (by linarith [hn])
    have : (16 : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
    exact_mod_cast this
  have hn_pos : 0 < n := by dsimp only [n]; positivity
  let dt12 := twoPhaseRound τg τl n
  let t₁ := t₀ + dt12
  have ht₂_eq : t₂ = t₁ + dt12 := by dsimp only [t₂, t₁, dt12]; omega
  let G0 : (V → ℕ) → Prop :=
    fun y ↦ ∑ w : V, max ((y w : ℝ) - avgLoad x₀) 0 ≤ 16 * n
  let G0' : (V → ℕ) → Prop :=
    fun y ↦ ∑ w : V, max ((y w : ℝ) - avgLoad y) 0 ≤ 16 * n
  let G1 : (V → ℕ) → Prop := fun y ↦ natDiscr y ≤ 38
  let G2 : (V → ℕ) → Prop := fun y ↦ natDiscr y ≤ 4
  have hp0 := prob_excessTokens_after_smoothing_ge hM hs x₀
    (hx₀.trans (le_max_left K n)) (le_max_right K n) h16
  dsimp only at hp0
  have hp0' : P.real {ω | G0' (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) x₀ t₀)} ≥ 1 - 3 / n ^ 2 := by
    refine hp0.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
    simp only [Set.mem_ofPred_eq, G0'] at hω ⊢
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hsum_eq : avgLoad (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₀) = avgLoad x₀ := by
      rw [avgLoad_def, avgLoad_def]
      congr 1
      have hnat : ∑ v : V, standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
          (fun s e ↦ sCoins s e ω) x₀ t₀ v = ∑ v : V, x₀ v := by
        clear hω
        induction t₀ with
        | zero => simp [standardRun_zero]
        | succ k ih =>
          rw [standardRun_succ]
          classical
          let x := standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
            (fun s e ↦ sCoins s e ω) x₀ k
          let m := M (k + 1) ω
          have hm := hMr.2.2.1 (k + 1) ω
          let coin := fun e ↦ sCoins (k + 1) e ω
          have hstep_sum : ∑ u : V, standardStep m hm coin x u = ∑ u : V, x u := by
            let partner : V → V := fun u ↦
              if hu : u ∈ m.support then (matching_partner_exists_unique hm hu).choose else u
            have hadj : ∀ {u}, u ∈ m.support → m.Adj u (partner u) := fun hu ↦ by
              simp only [partner, hu, ↓reduceDIte]
              exact (matching_partner_exists_unique hm hu).choose_spec.1
            have heq_of : ∀ {u y : V}, (hu : u ∈ m.support) → m.Adj u y → y = partner u :=
              fun {u y} hu huy ↦
                ((matching_partner_exists_unique hm hu).choose_spec.2 y huy).trans
                  (show partner u = _ by simp [partner, hu]).symm
            have hinvol : ∀ u, partner (partner u) = u := fun u ↦ by
              by_cases hu : u ∈ m.support
              · exact (heq_of ((Subgraph.mem_support m).mpr ⟨u, (hadj hu).symm⟩)
                  (hadj hu).symm).symm
              · simp [partner, hu]
            have hbij : ∀ f : V → ℕ, ∑ u : V, f (partner u) = ∑ u : V, f u := fun f ↦
              Fintype.sum_bijective partner
                ⟨fun _ _ h ↦ by simpa [hinvol] using congrArg partner h,
                 fun b ↦ ⟨partner b, hinvol b⟩⟩ _ _ (fun _ ↦ rfl)
            have hpt : ∀ u : V, standardStep m hm coin x u +
                standardStep m hm coin x (partner u) = x u + x (partner u) := fun u ↦ by
              by_cases hu : u ∈ m.support
              · have huv := hadj hu
                rw [standardStep_of_adj hm coin x huv,
                  standardStep_of_adj hm coin x huv.symm, Sym2.eq_swap]
                rcases lt_trichotomy (x (partner u)) (x u) with hlt | heq | hgt
                · simp only [hlt.le, not_le.mpr hlt, ↓reduceIte]
                  cases coin s(partner u, u) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                    omega
                · simp only [heq, le_rfl, ↓reduceIte]
                  cases coin s(partner u, u) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                    omega
                · simp only [not_le.mpr hgt, hgt.le, ↓reduceIte]
                  cases coin s(partner u, u) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                    omega
              · have hp : partner u = u := by simp [partner, hu]
                rw [hp, standardStep_of_not_mem hm coin x hu]
            have h2 : 2 * ∑ u : V, standardStep m hm coin x u = 2 * ∑ u : V, x u := by
              calc 2 * ∑ u : V, standardStep m hm coin x u
                  = ∑ u : V, standardStep m hm coin x u +
                      ∑ u : V, standardStep m hm coin x (partner u) := by
                    rw [hbij]; ring
                _ = ∑ u : V, (standardStep m hm coin x u +
                      standardStep m hm coin x (partner u)) := by
                    rw [Finset.sum_add_distrib]
                _ = ∑ u : V, (x u + x (partner u)) := Finset.sum_congr rfl fun u _ ↦ hpt u
                _ = ∑ u : V, x u + ∑ u : V, x (partner u) := Finset.sum_add_distrib
                _ = 2 * ∑ u : V, x u := by rw [hbij]; ring
            omega
          exact hstep_sum.trans ih
      exact_mod_cast hnat
    rwa [hsum_eq]
  have hp1 := prob_standardRun_add_sub_ge_of_shift hM hs x₀ t₀ dt12 G0' G1
    (by linarith [Real.exp_pos (-(1 / 80 : ℝ) * (Real.log n / Real.log (Real.log n)))])
    (fun y hy M' sCoins' hM' hs' ↦ discrepancy38_standard hM' hs' y hy hn)
  have hp2 := prob_standardRun_add_sub_ge_of_shift hM hs x₀ t₁ dt12 G1 G2
    (by linarith [Real.exp_pos (-(1 / 160 : ℝ) * (Real.log n / Real.log (Real.log n)))])
    (fun y hy M' sCoins' hM' hs' ↦ disc54to4_standard hM' hs' y hy hn)
  rw [← ht₂_eq] at hp2
  have herr := discr4_error_combine hn_pos hn
  change _ ≥ _ at hp1 hp2
  linarith

/-- First part of Theorem 2.1 (`Camera-Ready-arXiv-long.tex:723-740`) for `hsRun`
(`natDiscr ≤ 4`). -/
theorem mainResult_discr4_hs {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀) {K : ℝ} (hdiscr : natDiscr cfg₀.load ≤ K)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    let K' := max K n
    let t₀ := Nat.floor (3 * Real.log (2 * K' * n) / Real.log n * (τg : ℝ))
    let t₂ := t₀ + 2 * twoPhaseRound τg τl n
    P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ t₂).load ≤ 4} ≥
      1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) := by
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hs := isFairStandardCoinProcess_coupled M hMr.2.2.1 hMr.2.2.2 coins cfg₀ hc
  have hstd := mainResult_discr4_standard hM hs cfg₀.load hdiscr hn
  refine hstd.trans_eq (congrArg P.real (Set.ext fun ω ↦ ?_))
  simp only [Set.mem_ofPred_eq, hsRun_load_eq_standardRun_coupled M hMr.2.2.1 coins hvalid ω]

/-- Full Theorem 2.1 (`Camera-Ready-arXiv-long.tex:723-740`, `standardRun`) under explicit
large-`n` thresholds: for any `c > 0`, within
`τ ≤ C * ((log (K * n) / log n) * τg + (log n / log log n) * τl)` rounds, both `natDiscr ≤ 4`
holds with probability `≥ 1 - exp(-(1/200) * log n / log log n)` and `natDiscr ≤ 3` holds with
probability `≥ 1 - exp(-(log n)^(1 - c))`. -/
theorem mainResult_standard {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) {K : ℝ} (hK : 1 ≤ K) (hx₀ : natDiscr x₀ ≤ K)
    {c : ℝ} (hc0 : 0 < c) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hδ_ll : min (c / 4) (1 / 4) * Real.log (Real.log (Fintype.card V : ℝ)) ≥ 20)
    (hδ_dom : 32 * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      Real.log (Fintype.card V : ℝ) ^ min (c / 4) (1 / 4)) :
    let n := (Fintype.card V : ℝ)
    let δ := min (c / 4) (1 / 4)
    let C := max 15 (12 + 5 / δ)
    ∃ τ : ℕ,
      (τ : ℝ) ≤ C * (Real.log (K * n) / Real.log n * (τg : ℝ) +
        Real.log n / Real.log (Real.log n) * (τl : ℝ)) ∧
      P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
          (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
          (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 4} ≥
        1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
      P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
          (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
          (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 3} ≥
        1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  intro n δ C
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have h3 := three_le_card_of_le_log hn
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (by omega : 2 ≤ Fintype.card V)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let K' := max K n
  let t₀ := Nat.floor (3 * Real.log (2 * K' * n) / Real.log n * (τg : ℝ))
  let dt12 := twoPhaseRound τg τl n
  let t₂ := t₀ + 2 * dt12
  let dt3 := 2 * τg + Nat.floor (5 / (δ * Real.log (Real.log n)) * Real.log n) * τl
  let τ := t₂ + dt3
  refine ⟨τ, tau_time_bound hK hn hn_ge2 hc0, ?_, ?_⟩
  · have hdis4 := mainResult_discr4_standard hM hs x₀ hx₀ hn
    dsimp only at hdis4
    refine hdis4.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
    exact (discr_standardRun_antitone (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) x₀ (Nat.le_add_right t₂ dt3)).trans hω
  · have hdis4 := mainResult_discr4_standard hM hs x₀ hx₀ hn
    dsimp only at hdis4
    have hcomp := prob_standardRun_add_sub_ge_of_shift hM hs x₀ t₂ dt3
      (fun y ↦ natDiscr y ≤ 4) (fun y ↦ natDiscr y ≤ 3)
      (by linarith [Real.exp_pos (-Real.log n ^ (1 - 2 * δ))])
      (fun y hy M' sCoins' hM' hs' ↦
        reductionToThree_standard hM' hs' y hy hδ0 hδ1 hn hδ_ll hδ_dom)
    have herr := discr3_error_combine hc0 hn fun hclt ↦ by
      have hmeq : min (c / 4) (1 / 4) = c / 4 := min_eq_left (by linarith)
      rwa [hmeq] at hδ_dom
    change _ ≥ _ at hdis4 hcomp
    linarith

/-- Full Theorem 2.1 (`Camera-Ready-arXiv-long.tex:723-740`) for `hsRun` under explicit large-`n`
thresholds. -/
theorem mainResult_hs {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    {K : ℝ} (hK : 1 ≤ K) (hdiscr : natDiscr cfg₀.load ≤ K)
    {c : ℝ} (hc0 : 0 < c) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hδ_ll : min (c / 4) (1 / 4) * Real.log (Real.log (Fintype.card V : ℝ)) ≥ 20)
    (hδ_dom : 32 * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      Real.log (Fintype.card V : ℝ) ^ min (c / 4) (1 / 4)) :
    let n := (Fintype.card V : ℝ)
    let δ := min (c / 4) (1 / 4)
    let C := max 15 (12 + 5 / δ)
    ∃ τ : ℕ,
      (τ : ℝ) ≤ C * (Real.log (K * n) / Real.log n * (τg : ℝ) +
        Real.log n / Real.log (Real.log n) * (τl : ℝ)) ∧
      P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
          (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
          (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 4} ≥
        1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
      P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
          (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
          (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 3} ≥
        1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hs := isFairStandardCoinProcess_coupled M hMr.2.2.1 hMr.2.2.2 coins cfg₀ hc
  obtain ⟨τ, hτ_bd, h4, h3⟩ := mainResult_standard hM hs cfg₀.load hK hdiscr hc0 hn hδ_ll hδ_dom
  refine ⟨τ, hτ_bd, ?_, ?_⟩
  · refine h4.trans_eq (congrArg P.real (Set.ext fun ω ↦ ?_))
    simp only [Set.mem_ofPred_eq, hsRun_load_eq_standardRun_coupled M hMr.2.2.1 coins hvalid ω]
  · refine h3.trans_eq (congrArg P.real (Set.ext fun ω ↦ ?_))
    simp only [Set.mem_ofPred_eq, hsRun_load_eq_standardRun_coupled M hMr.2.2.1 coins hvalid ω]

private lemma large_n_thresholds_of_le {δ n : ℝ} (hδ0 : 0 < δ)
    (hcard : Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33)) ≤ n) :
    10 ^ 14 ≤ Real.log n ∧ 20 ≤ δ * Real.log (Real.log n) ∧
      32 * Real.log (Real.log n) ≤ Real.log n ^ δ := by
  let B : ℝ := 20 / δ + 64 / δ ^ 2 + 33
  have hB_pos : 0 < B := by positivity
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

/-- Asymptotic `O(...)` statement of Theorem 2.1 (`Camera-Ready-arXiv-long.tex:723-740`,
`standardRun`): for every constant `c > 0`, there exist `C > 0` and `n₀ ≥ 16` depending only on `c`
such that on every graph with `|V| ≥ n₀`, initial discrepancy `natDiscr x₀ ≤ K` (`K ≥ 1`), and
`(τg, τl)`-good matching sequence `M`, within
`τ ≤ C * ((log(K*n)/log n) * τg + (log n / log log n) * τl)` rounds both `natDiscr ≤ 4` and
`natDiscr ≤ 3` hold with the stated high probabilities. -/
theorem exists_mainResult_standard {c : ℝ} (hc0 : 0 < c) :
    ∃ C > 0, ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
        {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
        [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
        {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
        {sCoins : ℕ → Sym2 V → Ω → Bool}, IsFairStandardCoinProcess M sCoins P →
        ∀ (x₀ : V → ℕ) {K : ℝ}, 1 ≤ K → natDiscr x₀ ≤ K →
        n₀ ≤ Fintype.card V →
        let n := (Fintype.card V : ℝ)
        ∃ τ : ℕ,
          (τ : ℝ) ≤ C * (Real.log (K * n) / Real.log n * (τg : ℝ) +
            Real.log n / Real.log (Real.log n) * (τl : ℝ)) ∧
          P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
              (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
              (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 4} ≥
            1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
          P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
              (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
              (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 3} ≥
            1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  let δ := min (c / 4) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  let C := max (15 : ℝ) (12 + 5 / δ)
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let n₀ := Nat.ceil (Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33))) + 16
  refine ⟨C, hC0, n₀, Nat.le_add_left _ _, ?_⟩
  intro V Ω _ _ _ G _ _ M τg τl P _ hM sCoins hs x₀ K hK hx₀ hcard
  have hle : Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33)) ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 16) hcard)
  obtain ⟨hn14, hδ_ll, hδ_dom⟩ := large_n_thresholds_of_le hδ0 hle
  exact mainResult_standard hM hs x₀ hK hx₀ hc0 hn14 hδ_ll hδ_dom

/-- Asymptotic `O(...)` statement of Theorem 2.1 (`Camera-Ready-arXiv-long.tex:723-740`) for
`hsRun`. -/
theorem exists_mainResult_hs {c : ℝ} (hc0 : 0 < c) :
    ∃ C > 0, ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T] [MeasurableSpace Ω]
        {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
        [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
        {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
        {coins : ℕ → Sym2 V → ℕ → Ω → Bool}, IsFairCoinProcess M coins P →
        ∀ {cfg₀ : TokenConfig V T}, IsValidConfig cfg₀ →
        ∀ {K : ℝ}, 1 ≤ K → natDiscr cfg₀.load ≤ K →
        n₀ ≤ Fintype.card V →
        let n := (Fintype.card V : ℝ)
        ∃ τ : ℕ,
          (τ : ℝ) ≤ C * (Real.log (K * n) / Real.log n * (τg : ℝ) +
            Real.log n / Real.log (Real.log n) * (τl : ℝ)) ∧
          P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
              (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
              (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 4} ≥
            1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
          P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
              (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
              (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 3} ≥
            1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  let δ := min (c / 4) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  let C := max (15 : ℝ) (12 + 5 / δ)
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let n₀ := Nat.ceil (Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33))) + 16
  refine ⟨C, hC0, n₀, Nat.le_add_left _ _, ?_⟩
  intro V T Ω _ _ _ _ G _ _ M τg τl P _ hM coins hc cfg₀ hvalid K hK hdiscr hcard
  have hle : Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33)) ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 16) hcard)
  obtain ⟨hn14, hδ_ll, hδ_dom⟩ := large_n_thresholds_of_le hδ0 hle
  exact mainResult_hs hM hc hvalid hK hdiscr hc0 hn14 hδ_ll hδ_dom

end MainTheoremProof

end Papers.arxiv_2510_15473
