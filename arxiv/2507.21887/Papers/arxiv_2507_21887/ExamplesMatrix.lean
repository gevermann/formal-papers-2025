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
public import Papers.arxiv_2507_21887.LqConvergence
public import Papers.arxiv_2507_21887.TreeRealization

import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# $2 \times 2$ Upper-Triangular Resolvent Helpers, Remark 2.4, and Errata Witness

This module provides reusable $2 \times 2$ matrix Perron-root and analytic-resolvent pole
computations together with two explicit multi-type branching counterexamples from
Kolesko, Meiners, and Tomic (`arXiv:2507.21887v1`):

1. **$2 \times 2$ upper-triangular Perron root and complex resolvent poles**:
   - `perronRoot_upperTriangular_two`: $\rho_{\begin{pmatrix} a & b \\ 0 & c \end{pmatrix}} =
     \max(a, c)$ for $a, b, c \ge 0$.
   - `upperTriTwo_det`, `upperTriTwo_inv`, `entryPoleOrder_eq_zero_of_eventuallyEq`,
     `entryPoleOrder_eq_of_eventuallyEq`, and `resolventPoleMatrices_apply_eq_iteratedDeriv`.
2. **Remark 2.4 (`remark_2_4_reducible_counterexample`)**:
   - A reducible $2$-type branching process satisfying **(A1)–(A3)** and $\det(\mathbf{I}_2 -
     \mathcal{L}\boldsymbol{\mu}(\lambda)) = 0$ with $\mathrm{Re}(\lambda) \le \alpha / q$
     where the non-primitive martingale $(W_t(\lambda))_{t \ge 0}$ nevertheless converges in
     $L^q$ (and $P$-a.s.) to a nontrivial limit.
3. **Joint non-vacuity and Errata witness (`exists_supercritical_twoType_errata_witness`)**:
   - A genuine supercritical $2$-type fair-coin branching process with strictly positive birth
     delays satisfying **(A1)–(A3)** (`α = log 2 > 0`), showing $\mathbf{E}[W_0(\alpha)_{0, 0}]
     = 1$ while $W_0(\alpha)(\omega) \ne (\mathbf{I}_1 \otimes \mathsf{e}_{\tau(\varnothing)})
     \vec{\mathbf{A}}_\alpha$ pointwise for every $\omega \in \Omega$.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Perron Root and Resolvent Formula for $2 \times 2$ Upper-Triangular Matrices -/

/-- Exact Perron root of a nonnegative $2 \times 2$ upper-triangular matrix:
$\rho_{\begin{pmatrix} a & b \\ 0 & c \end{pmatrix}} = \max(a, c)$. -/
theorem perronRoot_upperTriangular_two {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (Matrix.of ![![a, b], ![0, c]]).perronRoot = max a c := by
  have hnn : (Matrix.of ![![a, b], ![0, c]]).IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc]
  have htri : (Matrix.of ![![a, b], ![0, c]]).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [Matrix.perronRoot_of_isUpperTriangular hnn htri]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]

/-- Determinant of `1 - Matrix.of ![![u, v], ![0, w]]` over `ℂ`. -/
theorem upperTriTwo_det (u v w : ℂ) :
    (1 - Matrix.of ![![u, v], ![0, w]]).det = (1 - u) * (1 - w) := by
  rw [Matrix.det_fin_two]
  simp

/-- Explicit inverse of `1 - Matrix.of ![![u, v], ![0, w]]` over `ℂ`. -/
theorem upperTriTwo_inv {u v w : ℂ} (hu : 1 - u ≠ 0) (hw : 1 - w ≠ 0) :
    (1 - Matrix.of ![![u, v], ![0, w]])⁻¹ =
      Matrix.of ![![ (1 - u)⁻¹, v / ((1 - u) * (1 - w)) ], ![ 0, (1 - w)⁻¹ ]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> dsimp
  · simp [mul_inv_cancel₀ hu]
  · simp; field_simp [hu, hw]; ring
  · simp
  · simp [mul_inv_cancel₀ hw]

/-- An entry `(1 - L z)⁻¹ i j` analytic on a punctured neighborhood of `lam` has `entryPoleOrder`
zero. -/
theorem entryPoleOrder_eq_zero_of_eventuallyEq {p : ℕ}
    {L : ℂ → Matrix (Fin p) (Fin p) ℂ} {lam : ℂ} {i j : Fin p} {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H lam)
    (hEq : (fun z ↦ (1 - L z)⁻¹ i j) =ᶠ[𝓝[≠] lam] H) :
    entryPoleOrder L lam i j = 0 := by
  rw [entryPoleOrder_def, meromorphicOrderAt_congr hEq]
  have hnn : 0 ≤ meromorphicOrderAt H lam := hH.meromorphicOrderAt_nonneg
  simp [not_lt.mpr hnn]

/-- An entry matching `(z - lam) ^ (-m) * H z` on `𝓝[≠] lam` with `AnalyticAt ℂ H lam` and
`H lam ≠ 0` has `entryPoleOrder = m`. -/
theorem entryPoleOrder_eq_of_eventuallyEq {p : ℕ}
    {L : ℂ → Matrix (Fin p) (Fin p) ℂ} {lam : ℂ} {i j : Fin p}
    {m : ℕ} (hm : 0 < m) {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H lam) (hH0 : H lam ≠ 0)
    (hEq : (fun z ↦ (1 - L z)⁻¹ i j) =ᶠ[𝓝[≠] lam]
      fun z ↦ (z - lam) ^ (-(m : ℤ)) * H z) :
    entryPoleOrder L lam i j = m := by
  have hmer : MeromorphicAt (fun z ↦ (z - lam) ^ (-(m : ℤ)) * H z) lam :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow _).mul hH.meromorphicAt
  have hord : meromorphicOrderAt (fun z ↦ (z - lam) ^ (-(m : ℤ)) * H z) lam = (-(m : ℤ) : ℤ) :=
    (meromorphicOrderAt_eq_int_iff hmer).mpr ⟨H, hH, hH0, Eventually.of_forall fun _ ↦ rfl⟩
  rw [entryPoleOrder_def, meromorphicOrderAt_congr hEq, hord]
  have hneg : ((-(m : ℤ) : ℤ) : WithTop ℤ) < 0 := by
    rw [← WithTop.coe_zero, WithTop.coe_lt_coe]
    omega
  simp only [hneg, ↓reduceIte, WithTop.untop₀_coe]
  omega

/-- If `(z - lam) ^ k * (1 - L z)⁻¹ i j` agrees with an analytic function `H` on `𝓝[≠] lam`,
then `resolventRegularPart L lam · i j` agrees with `H` on `𝓝 lam` and its pole matrix entries
equal `iteratedDeriv (k - 1 - n) H lam / (k - 1 - n)!`. -/
theorem resolventPoleMatrices_apply_eq_iteratedDeriv {p : ℕ}
    {L : ℂ → Matrix (Fin p) (Fin p) ℂ} {lam : ℂ}
    (hL : ∀ a b : Fin p, AnalyticAt ℂ (fun z ↦ L z a b) lam)
    (hdet0 : (1 - L lam).det = 0)
    (hdet_ne : ∀ᶠ z in 𝓝[≠] lam, (1 - L z).det ≠ 0)
    {i j : Fin p} {H : ℂ → ℂ} (hH : AnalyticAt ℂ H lam)
    (hEq : (fun z ↦ (z - lam) ^ resolventPoleOrder L lam * (1 - L z)⁻¹ i j) =ᶠ[𝓝[≠] lam] H)
    (n : Fin (resolventPoleOrder L lam)) :
    resolventPoleMatrices L lam n i j =
      ((resolventPoleOrder L lam - 1 - (n : ℕ)).factorial : ℂ)⁻¹ *
        iteratedDeriv (resolventPoleOrder L lam - 1 - (n : ℕ)) H lam := by
  let k := resolventPoleOrder L lam
  have hspec := resolvent_pole_fixed_point_of_analytic hL hdet0 hdet_ne
  have hR_an : AnalyticAt ℂ (fun z ↦ resolventRegularPart L lam z i j) lam := hspec.2.2.1 i j
  have hmer_inv : MeromorphicAt (fun z ↦ (1 - L z)⁻¹ i j) lam := by
    have h1L : ∀ a b : Fin p, AnalyticAt ℂ (fun z ↦ (1 - L z) a b) lam := fun a b ↦ by
      have hfn : (fun z ↦ (1 - L z) a b) =
          fun z ↦ (1 : Matrix (Fin p) (Fin p) ℂ) a b - L z a b := by
        ext z; simp
      rw [hfn]
      exact analyticAt_const.sub (hL a b)
    have hadj : MeromorphicAt (fun z ↦ (1 - L z).adjugate i j) lam :=
      (analyticAt_matrix_adjugate h1L i j).meromorphicAt
    have hd : MeromorphicAt (fun z ↦ (1 - L z).det) lam := (analyticAt_matrix_det h1L).meromorphicAt
    refine (hadj.div hd).congr ?_
    filter_upwards [hdet_ne] with z _
    have hinv := congrFun (congrFun (inv_one_sub_eq_det_inv_smul_adjugate (L z)) i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Pi.div_apply] at hinv ⊢
    rw [hinv, div_eq_inv_mul]
  have hmerF : MeromorphicAt (fun w ↦ (w - lam) ^ k * (1 - L w)⁻¹ i j) lam :=
    ((analyticAt_id.sub analyticAt_const).pow k).meromorphicAt.mul hmer_inv
  have hNE : (fun z ↦ resolventRegularPart L lam z i j) =ᶠ[𝓝[≠] lam] H := by
    filter_upwards [hmerF.eq_nhdsNE_toMeromorphicNFAt, hEq] with z hz1 hz2
    rw [resolventRegularPart_apply]
    rw [← hz1]
    exact hz2
  have hval : resolventRegularPart L lam lam i j = H lam :=
    tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds hR_an.continuousAt.tendsto)
      ((tendsto_nhdsWithin_of_tendsto_nhds hH.continuousAt.tendsto).congr' hNE.symm)
  have hnhds : (fun z ↦ resolventRegularPart L lam z i j) =ᶠ[𝓝 lam] H := by
    rw [EventuallyEq, Filter.Eventually, mem_nhdsWithin] at hNE
    rcases hNE with ⟨U, hU_open, hU_mem, hU_eq⟩
    filter_upwards [hU_open.mem_nhds hU_mem] with z hzU
    by_cases hz : z = lam
    · subst hz; exact hval
    · exact hU_eq ⟨hzU, hz⟩
  rw [resolventPoleMatrices_apply, hnhds.iteratedDeriv_eq]

private lemma two_mul_exp_neg_log2 :
    (2 : ℂ) * Complex.exp (-(Real.log 2 : ℂ)) = 1 := by
  rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

private lemma inv_one_sub_two_exp_pole :
    let lam : ℂ := (Real.log 2 : ℂ)
    ∃ q_fn : ℂ → ℂ, AnalyticAt ℂ q_fn lam ∧ q_fn lam = 1 ∧
      (fun z ↦ (1 - (2 : ℂ) * Complex.exp (-z))⁻¹) =ᶠ[𝓝[≠] lam]
        fun z ↦ (z - lam) ^ (-1 : ℤ) * (q_fn z)⁻¹ := by
  intro lam
  let f : ℂ → ℂ := fun z ↦ 1 - (2 : ℂ) * Complex.exp (-z)
  have hf_an : AnalyticAt ℂ f lam :=
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.neg.cexp))
  have hf0 : f lam = 0 := by
    dsimp [f, lam]; rw [two_mul_exp_neg_log2, sub_self]
  have hord : (1 : ℕ∞) ≤ analyticOrderAt f lam := by
    rw [← Nat.cast_one, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf_an]
    intro r hr
    obtain rfl : r = 0 := by omega
    simpa using hf0
  obtain ⟨q_fn, hq_an, hq_eq⟩ := (natCast_le_analyticOrderAt hf_an).mp hord
  have hq_val : q_fn lam = 1 := by
    have hd1 : HasDerivAt (fun z ↦ (z - lam) ^ 1 * q_fn z) (q_fn lam) lam := by
      have h1 : HasDerivAt ((fun z : ℂ ↦ z - lam) * q_fn) (q_fn lam) lam := by
        convert ((hasDerivAt_id' lam).sub_const lam).mul hq_an.differentiableAt.hasDerivAt
          using 1
        simp
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [pow_one])
    have hd_f : HasDerivAt f 1 lam := by
      have h1 : HasDerivAt (fun z : ℂ ↦ 1 - (2 : ℂ) * Complex.exp (-z))
          (0 - (2 : ℂ) * (Complex.exp (-lam) * (-1))) lam :=
        (hasDerivAt_const lam (1 : ℂ)).sub
          ((((hasDerivAt_id lam).neg.cexp)).const_mul (2 : ℂ))
      have hval : 0 - (2 : ℂ) * (Complex.exp (-lam) * (-1)) = 1 := by
        calc 0 - (2 : ℂ) * (Complex.exp (-lam) * (-1))
            = (2 : ℂ) * Complex.exp (-lam) := by ring
          _ = 1 := two_mul_exp_neg_log2
      rwa [hval] at h1
    have hd_eq : deriv f lam = q_fn lam :=
      (hd1.congr_of_eventuallyEq (hq_eq.mono fun z hz ↦ by simpa [smul_eq_mul] using hz)).deriv
    rw [← hd_eq, hd_f.deriv]
  refine ⟨q_fn, hq_an, hq_val, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hq_eq] with z hqz
  have hfz : f z = (z - lam) * q_fn z := by simpa [smul_eq_mul, pow_one] using hqz
  dsimp [f] at hfz
  rw [hfz, _root_.zpow_neg_one, _root_.mul_inv_rev, mul_comm]

/-! ### 2. Remark 2.4: Non-Primitive Counterexample to Sharpness of
$\mathrm{Re}(\lambda) > \alpha / q$ -/

private def remark24Delay (i : Fin 2) (k : ℕ) (_ : Unit) : ℝ≥0∞ :=
  if k < (if i = 0 then 4 else 2) then 1 else ⊤

private def remark24Type (i : Fin 2) (_ : ℕ) (_ : Unit) : Fin 2 := i

private lemma remark24Delay_mono (i : Fin 2) (u : Unit) :
    Monotone (fun k ↦ remark24Delay i k u) := by
  intro a b hab
  dsimp [remark24Delay]
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> split_ifs with ha hb hb
  · exact le_rfl
  · exact le_top
  · exfalso; exact ha (lt_of_le_of_lt hab hb)
  · exact le_rfl
  · exact le_rfl
  · exact le_top
  · exfalso; exact ha (lt_of_le_of_lt hab hb)
  · exact le_rfl

private lemma remark24Delay_meas (i : Fin 2) (k : ℕ) : Measurable (remark24Delay i k) :=
  measurable_const

private lemma remark24Type_meas (i : Fin 2) (k : ℕ) : Measurable (remark24Type i k) :=
  measurable_const

/-- Branching process on `TreeOmega 2 Unit` for Remark 2.4: type 0 produces 4 type-0 children at
delay 1 and type 1 produces 2 type-1 children at delay 1. -/
def remark24Process : MultitypeBranchingProcess 2 (TreeOmega 2 Unit) :=
  treeBranchingProcess remark24Delay remark24Type remark24Delay_mono
    remark24Delay_meas remark24Type_meas

private lemma remark24Process_eq :
    remark24Process =
      treeBranchingProcess remark24Delay remark24Type remark24Delay_mono
        remark24Delay_meas remark24Type_meas := rfl

private lemma remark24Process_ancestorType (ω : TreeOmega 2 Unit) :
    remark24Process.ancestorType ω = ω.1 :=
  treeBranchingProcess_ancestorType _ _ _ _ _ ω

private lemma remark24Process_birthDelay (u : List ℕ) (i : Fin 2) (k : ℕ)
    (ω : TreeOmega 2 Unit) :
    remark24Process.birthDelay u i k ω = remark24Delay i k (ω.2 u) :=
  treeBranchingProcess_birthDelay _ _ _ _ _ u i k ω

private lemma remark24Process_childType (u : List ℕ) (i : Fin 2) (k : ℕ)
    (ω : TreeOmega 2 Unit) :
    remark24Process.childType u i k ω = remark24Type i k (ω.2 u) :=
  treeBranchingProcess_childType _ _ _ _ _ u i k ω

/-- Probability law for Remark 2.4 starting with an individual of type `1` (`paper type 2`). -/
def remark24Measure : Measure (TreeOmega 2 Unit) :=
  treeMeasure (Measure.dirac (1 : Fin 2)) (Measure.dirac ())

private lemma remark24Measure_eq :
    remark24Measure = treeMeasure (Measure.dirac (1 : Fin 2)) (Measure.dirac ()) := rfl

instance isProbabilityMeasure_remark24Measure : IsProbabilityMeasure remark24Measure := by
  rw [remark24Measure_eq]
  infer_instance

theorem isIIDBranchingLaw_remark24 :
    remark24Process.IsIIDBranchingLaw remark24Measure :=
  isIIDBranchingLaw_treeBranchingProcess remark24Delay remark24Type remark24Delay_mono
    remark24Delay_meas remark24Type_meas

private lemma intensityMeasure_remark24 (i j : Fin 2) :
    remark24Process.intensityMeasure remark24Measure i j =
      if i = j then ((if i = 0 then (4 : ℝ≥0∞) else 2) • Measure.dirac (1 : ℝ)) else 0 := by
  rw [remark24Process_eq, remark24Measure_eq, intensityMeasure_treeBranchingProcess]
  ext s hs
  rw [Measure.sum_apply _ hs]
  have hsingle (k : ℕ) :
      ((Measure.dirac ()).restrict {ω₀ : Unit | remark24Delay i k ω₀ < ⊤ ∧
          remark24Type i k ω₀ = j}).map (fun ω₀ ↦ (remark24Delay i k ω₀).toReal) s =
        if k < (if i = 0 then 4 else 2) ∧ i = j then
          Set.indicator s (fun _ ↦ 1) (1 : ℝ) else 0 := by
    rw [Measure.map_apply (measurable_of_finite _) hs,
      Measure.restrict_apply ((measurable_of_finite _) hs)]
    by_cases hcond : k < (if i = 0 then 4 else 2) ∧ i = j
    · rcases hcond with ⟨hk, rfl⟩
      have hE : {ω₀ : Unit | remark24Delay i k ω₀ < ⊤ ∧ remark24Type i k ω₀ = i} = Set.univ := by
        ext ⟨⟩; simp [remark24Delay, remark24Type, hk]
      rw [hE, Set.inter_univ]
      by_cases h1 : (1 : ℝ) ∈ s
      · have hpre : (fun ω₀ : Unit ↦ (remark24Delay i k ω₀).toReal) ⁻¹' s = Set.univ := by
          ext ⟨⟩; simp [remark24Delay, hk, h1]
        rw [hpre, measure_univ]
        simp [hk, h1]
      · have hpre : (fun ω₀ : Unit ↦ (remark24Delay i k ω₀).toReal) ⁻¹' s = ∅ := by
          ext ⟨⟩; simp [remark24Delay, hk, h1]
        rw [hpre, measure_empty]
        simp [hk, h1]
    · have hE : {ω₀ : Unit | remark24Delay i k ω₀ < ⊤ ∧ remark24Type i k ω₀ = j} = ∅ := by
        ext ⟨⟩
        simp only [remark24Delay, remark24Type, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]
        intro ⟨hk, hij⟩
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte] at hk
          split_ifs at hk with hlt
          · exact hcond ⟨by simpa [hi] using hlt, hij⟩
          · simp at hk
        · simp only [hi, ↓reduceIte] at hk
          split_ifs at hk with hlt
          · exact hcond ⟨by simpa [hi] using hlt, hij⟩
          · simp at hk
      rw [hE, Set.inter_empty, measure_empty]
      simp [hcond]
  simp_rw [hsingle]
  by_cases hij : i = j
  · subst hij
    let N : ℕ := if i = 0 then 4 else 2
    simp only [and_true, ↓reduceIte]
    rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
      have hnot : ¬ k < N := by simpa [Finset.mem_range] using hk
      simp only [N] at hnot
      simp [hnot]]
    have hsum : (∑ k ∈ Finset.range N, if k < N then s.indicator (fun _ ↦ (1 : ℝ≥0∞)) 1 else 0) =
        (N : ℝ≥0∞) * s.indicator 1 1 := by
      calc (∑ k ∈ Finset.range N, if k < N then s.indicator (fun _ ↦ (1 : ℝ≥0∞)) 1 else 0)
          = ∑ _k ∈ Finset.range N, s.indicator 1 (1 : ℝ) :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hlt : k < N := Finset.mem_range.mp hk
              simp only [hlt, ↓reduceIte]; rfl
        _ = (N : ℝ≥0∞) * s.indicator 1 1 := by simp
    change (∑ k ∈ Finset.range N, if k < N then s.indicator (fun _ ↦ (1 : ℝ≥0∞)) 1 else 0) = _
    rw [hsum, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    fin_cases i <;> simp [N]
  · simp only [hij, and_false, ↓reduceIte, tsum_zero, FunLike.coe_zero, Pi.zero_apply]

/-- **Remark 2.4 (`arXiv:2507.21887v1`, lines 816–820)**:
In the non-primitive (reducible) case, the condition $\mathrm{Re}(\lambda) > \alpha / q$ is NOT
necessary for $L^q$-convergence: here $\boldsymbol{\mu}(0) = 0$ **(A1)**, $\alpha = \log 4$
**(A2)**, $\lambda = \log 2$ satisfies $\det(\mathbf{I}_2 - \mathcal{L}\boldsymbol{\mu}(\lambda))
= 0$ with $\mathrm{Re}(\lambda) = \log 2 < \frac{\log 4}{3/2} = \frac{\alpha}{q}$, Assumption
**(A3)** holds for $q = 3/2$, $\mathcal{L}\boldsymbol{\mu}(\alpha)$ is not primitive, and yet
$(W_t(\lambda))_{t \ge 0}$ is constant $P$-a.s. and converges in $L^q$ to a nonzero limit
$W_\infty$. -/
theorem remark_2_4_reducible_counterexample :
    let B := remark24Process
    let P := remark24Measure
    let α : ℝ := Real.log 4
    let lam : ℂ := (Real.log 2 : ℂ)
    let q : ℝ := 3 / 2
    B.IsIIDBranchingLaw P ∧
      B.HasSubcriticalInstantOffspring P ∧
      B.IsMalthusianParameter P α ∧
      ¬ (B.laplaceRealMatrix P α).IsPrimitive ∧
      1 < q ∧ q ≤ 2 ∧
      lam ∈ interior (B.laplaceDomain P) ∧
      (1 - B.laplaceMatrix P lam).det = 0 ∧
      lam.re ≤ α / q ∧
      B.HasFiniteLqOffspringMoment P (resolventPoleOrder (B.laplaceMatrix P) lam) q lam.re ∧
      let A := resolventPoleMatrices (B.laplaceMatrix P) lam
      ∃ W_inf : TreeOmega 2 Unit → Matrix (Fin (resolventPoleOrder (B.laplaceMatrix P) lam))
          (Fin 2) ℂ,
        MemLp W_inf (ENNReal.ofReal q) P ∧
        (∀ t : ℝ≥0, B.nermanMartingale lam A (t : ℝ) =ᵐ[P] P[W_inf | B.cmjFiltration t]) ∧
        Tendsto (fun t : ℝ≥0 ↦ ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω - W_inf ω‖ ^ q ∂P)
          atTop (𝓝 0) ∧
        W_inf ≠ 0 := by
  let B := remark24Process
  let P := remark24Measure
  let α : ℝ := Real.log 4
  let lam : ℂ := (Real.log 2 : ℂ)
  let q : ℝ := 3 / 2
  have hLaw : B.IsIIDBranchingLaw P := isIIDBranchingLaw_remark24
  have hL_enn (i j : Fin 2) (θ : ℝ) :
      B.laplaceIntensityENNReal P i j θ =
        if i = j then ENNReal.ofReal ((if i = 0 then (4 : ℝ) else 2) * Real.exp (-θ)) else 0 := by
    rw [B.laplaceIntensityENNReal_def, intensityMeasure_remark24]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
        setLIntegral_dirac (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-θ * x))) (Set.Ici (0 : ℝ))]
      simp only [show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num, ↓reduceIte, mul_one]
      fin_cases i
      · change (4 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-θ)) = ENNReal.ofReal (4 * Real.exp (-θ))
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      · change (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-θ)) = ENNReal.ofReal (2 * Real.exp (-θ))
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    · simp only [hij, ↓reduceIte, Measure.restrict_zero, lintegral_zero_measure]
  have hdom_univ : B.laplaceDomain P = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true, B.mem_laplaceDomain_iff]
    intro i j
    rw [hL_enn]
    split_ifs <;> first | exact ENNReal.ofReal_lt_top | exact ENNReal.zero_lt_top
  have hL_real (θ : ℝ) :
      B.laplaceRealMatrix P θ =
        Matrix.of ![![4 * Real.exp (-θ), 0], ![0, 2 * Real.exp (-θ)]] := by
    ext i j
    rw [B.laplaceRealMatrix_apply, hL_enn]
    fin_cases i <;> fin_cases j <;> simp [(Real.exp_pos (-θ)).le]
  have hL_c (z : ℂ) :
      B.laplaceMatrix P z =
        Matrix.of ![![4 * Complex.exp (-z), 0], ![0, 2 * Complex.exp (-z)]] := by
    ext i j
    rw [B.laplaceMatrix_apply, intensityMeasure_remark24]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Measure.restrict_smul, integral_smul_measure, Complex.real_smul,
        setIntegral_dirac (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) 1 (Set.Ici (0 : ℝ))]
      fin_cases i <;> simp [show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num]
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hA1 : B.HasSubcriticalInstantOffspring P := by
    rw [B.hasSubcriticalInstantOffspring_def]
    have hzero : B.atomZeroMatrix P = Matrix.of ![![0, 0], ![0, 0]] := by
      ext i j
      rw [B.atomZeroMatrix_apply, intensityMeasure_remark24]
      fin_cases i <;> fin_cases j <;>
        simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
    rw [hzero, perronRoot_upperTriangular_two le_rfl le_rfl le_rfl]
    norm_num
  have hperron_real (θ : ℝ) : (B.laplaceRealMatrix P θ).perronRoot = 4 * Real.exp (-θ) := by
    rw [hL_real, perronRoot_upperTriangular_two (by positivity) le_rfl (by positivity)]
    exact max_eq_left (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
  have hA2 : B.IsMalthusianParameter P α := by
    rw [B.isMalthusianParameter_def]
    refine ⟨Real.log_pos (by norm_num), by simp [hdom_univ], ?_, fun θ hθ ↦ ?_⟩
    · rw [hperron_real, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    · rw [hperron_real]
      have hexp : Real.exp (-θ) < Real.exp (-α) := Real.exp_lt_exp.mpr (neg_lt_neg hθ)
      have hα_val : 4 * Real.exp (-α) = 1 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      linarith
  have hnot_prim : ¬ (B.laplaceRealMatrix P α).IsPrimitive := by
    intro hprim
    obtain ⟨k, _, hpos⟩ := hprim.exists_pos_pow
    have hM10 : B.laplaceRealMatrix P α 1 0 = 0 := by rw [hL_real]; simp
    have hpow_zero : ∀ n : ℕ, ((B.laplaceRealMatrix P α) ^ n) 1 0 = 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, hM10, zero_mul, mul_zero, add_zero]
    exact lt_irrefl 0 (hpow_zero k ▸ hpos 1 0)
  have hlam_dom : lam ∈ interior (B.laplaceDomain P) := by
    rw [hdom_univ, interior_univ]; exact Set.mem_univ _
  have hdet0 : (1 - B.laplaceMatrix P lam).det = 0 := by
    rw [hL_c, upperTriTwo_det, two_mul_exp_neg_log2, sub_self, mul_zero]
  have hre_le : lam.re ≤ α / q := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hα_eq : α = 2 * Real.log 2 := by
      dsimp [α]
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    change Real.log 2 ≤ α / (3 / 2)
    rw [hα_eq]
    linarith
  have hA3 :
      B.HasFiniteLqOffspringMoment P (resolventPoleOrder (B.laplaceMatrix P) lam) q lam.re := by
    rw [B.hasFiniteLqOffspringMoment_def]
    refine ⟨by norm_num, by norm_num, fun i j ↦ ?_⟩
    let k := resolventPoleOrder (B.laplaceMatrix P) lam
    have hle : ∀ ω : TreeOmega 2 Unit,
        B.offspringWeightedENNReal k lam.re [] i j ω ≤ 8 := fun ω ↦ by
      rw [B.offspringWeightedENNReal_def]
      have hrestr : (B.offspringPointProcess [] i j ω).restrict (Set.Ici (0 : ℝ)) =
          B.offspringPointProcess [] i j ω := by
        refine Measure.restrict_eq_self_of_ae_mem ?_
        simp only [ae_iff, Set.mem_Ici, not_le]
        exact B.offspringPointProcess_Iio_zero [] i j ω
      rw [hrestr, B.offspringPointProcess_def, lintegral_sum_measure]
      calc (∑' c : ℕ, ∫⁻ s, ENNReal.ofReal ((1 + s ^ (k - 1)) * Real.exp (-lam.re * s))
              ∂({k' | B.birthDelay [] i k' ω < ⊤ ∧ B.childType [] i k' ω = j}.indicator
                (fun k' ↦ Measure.dirac (B.birthDelay [] i k' ω).toReal) c))
          ≤ ∑' c : ℕ, (if c < 4 then (2 : ℝ≥0∞) else 0) := by
            refine tsum_le_tsum fun c ↦ ?_
            dsimp only
            rw [Set.indicator_apply]
            by_cases hc : c ∈ {k' | B.birthDelay [] i k' ω < ⊤ ∧ B.childType [] i k' ω = j}
            · simp only [hc, ↓reduceIte]
              simp only [Set.mem_ofPred_eq] at hc
              have hc_lt : c < 4 := by
                have hbd : remark24Delay i c (ω.2 []) < ⊤ := by
                  rw [← remark24Process_birthDelay [] i c ω]; exact hc.1
                dsimp [remark24Delay] at hbd
                fin_cases i
                · by_cases hlt : c < 4
                  · exact hlt
                  · simp [hlt] at hbd
                · by_cases hlt : c < 2
                  · omega
                  · simp [hlt] at hbd
              have h1_eq : (B.birthDelay [] i c ω).toReal = 1 := by
                have hbd : remark24Delay i c (ω.2 []) < ⊤ := by
                  rw [← remark24Process_birthDelay [] i c ω]; exact hc.1
                rw [remark24Process_birthDelay [] i c ω]
                dsimp [remark24Delay] at hbd ⊢
                by_cases hlt : c < (if i = 0 then 4 else 2)
                · simp [hlt]
                · simp [hlt] at hbd
              rw [lintegral_dirac' _ (by fun_prop), h1_eq]
              simp only [hc_lt, ↓reduceIte]
              rw [one_pow, show (1 + (1 : ℝ)) * Real.exp (-lam.re * 1) =
                  2 * Real.exp (-Real.log 2) by dsimp [lam]; simp; norm_num,
                Real.exp_neg, Real.exp_log (by norm_num)]
              norm_num
            · simp only [hc, ↓reduceIte, lintegral_zero_measure]
              exact bot_le
        _ = ∑ c ∈ Finset.range 4, (if c < 4 then (2 : ℝ≥0∞) else 0) :=
            tsum_eq_sum fun c hc ↦ by
              have hnot : ¬ c < 4 := by simpa [Finset.mem_range] using hc
              simp only [hnot, ↓reduceIte]
        _ = ∑ _c ∈ Finset.range 4, (2 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun c hc ↦ by simp only [Finset.mem_range.mp hc, ↓reduceIte]
        _ = 8 := by norm_num
    have hpow : ∫⁻ ω, (B.offspringWeightedENNReal k lam.re [] i j ω) ^ q ∂P ≤ 8 ^ q := by
      calc ∫⁻ ω, (B.offspringWeightedENNReal k lam.re [] i j ω) ^ q ∂P
          ≤ ∫⁻ _ω, (8 : ℝ≥0∞) ^ q ∂P :=
            lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hle ω) (by norm_num)
        _ = 8 ^ q := by simp
    exact hpow.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by norm_num))
  let A := resolventPoleMatrices (B.laplaceMatrix P) lam
  let k := resolventPoleOrder (B.laplaceMatrix P) lam
  have hdet_ne : ∀ᶠ z in 𝓝[≠] lam, (1 - B.laplaceMatrix P z).det ≠ 0 :=
    B.eventually_det_one_sub_laplaceMatrix_ne_zero hA2 hlam_dom
  have hk_pos : 0 < k :=
    (resolvent_pole_fixed_point_of_analytic (B.analyticAt_laplaceMatrix hlam_dom) hdet0 hdet_ne).1
  have h11_ne : ∀ᶠ z in 𝓝[≠] lam, 1 - (2 : ℂ) * Complex.exp (-z) ≠ 0 := by
    filter_upwards [hdet_ne] with z hdz
    intro h0
    apply hdz
    rw [hL_c, upperTriTwo_det, h0, mul_zero]
  have h00_val : 1 - (4 : ℂ) * Complex.exp (-lam) ≠ 0 := by
    have h2 : (4 : ℂ) * Complex.exp (-lam) = 2 * ((2 : ℂ) * Complex.exp (-lam)) := by ring
    rw [h2, two_mul_exp_neg_log2, mul_one]
    norm_num
  have h00_ne : ∀ᶠ z in 𝓝 lam, 1 - (4 : ℂ) * Complex.exp (-z) ≠ 0 :=
    ((continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp continuous_neg)))
      |>.continuousAt.eventually_ne h00_val)
  have h00_an : AnalyticAt ℂ (fun z ↦ (1 - (4 : ℂ) * Complex.exp (-z))⁻¹) lam :=
    (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.neg.cexp))).inv h00_val
  have hinv_eq : ∀ᶠ z in 𝓝[≠] lam,
      (1 - B.laplaceMatrix P z)⁻¹ =
        Matrix.of ![![ (1 - 4 * Complex.exp (-z))⁻¹, 0 ],
          ![ 0, (1 - 2 * Complex.exp (-z))⁻¹ ]] := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h00_ne, h11_ne] with z hz0 hz1
    rw [hL_c, upperTriTwo_inv hz0 hz1]
    simp
  obtain ⟨q_fn, hq_an, hq_val, hinv2_eq⟩ := inv_one_sub_two_exp_pole
  have hq0 : q_fn lam ≠ 0 := by rw [hq_val]; exact one_ne_zero
  have he00 : entryPoleOrder (B.laplaceMatrix P) lam 0 0 = 0 :=
    entryPoleOrder_eq_zero_of_eventuallyEq h00_an
      (hinv_eq.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have he01 : entryPoleOrder (B.laplaceMatrix P) lam 0 1 = 0 :=
    entryPoleOrder_eq_zero_of_eventuallyEq (H := fun _ ↦ (0 : ℂ)) analyticAt_const
      (hinv_eq.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have he10 : entryPoleOrder (B.laplaceMatrix P) lam 1 0 = 0 :=
    entryPoleOrder_eq_zero_of_eventuallyEq (H := fun _ ↦ (0 : ℂ)) analyticAt_const
      (hinv_eq.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have he11 : entryPoleOrder (B.laplaceMatrix P) lam 1 1 = 1 :=
    entryPoleOrder_eq_of_eventuallyEq one_pos (hq_an.inv hq0) (inv_ne_zero hq0)
      (Filter.EventuallyEq.trans
        (show (fun z ↦ (1 - B.laplaceMatrix P z)⁻¹ 1 1) =ᶠ[𝓝[≠] lam]
            fun z ↦ (1 - 2 * Complex.exp (-z))⁻¹ from
          hinv_eq.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
        hinv2_eq)
  have hk1 : k = 1 := by
    rw [show k = resolventPoleOrder (B.laplaceMatrix P) lam from rfl,
      resolventPoleOrder_def]
    apply le_antisymm
    · refine Finset.sup_le fun ⟨a, b⟩ _ ↦ ?_
      fin_cases a <;> fin_cases b <;> simp [he00, he01, he10, he11]
    · rw [← he11]
      exact Finset.le_sup
        (f := fun ij : Fin 2 × Fin 2 ↦ entryPoleOrder (B.laplaceMatrix P) lam ij.1 ij.2)
        (Finset.mem_univ ((1 : Fin 2), (1 : Fin 2)))
  have hreprodY_zero : ∀ u ω, B.reprodY lam A u ω = 0 := fun u ω ↦ by
    have hfix := (resolvent_pole_fixed_point_of_analytic (B.analyticAt_laplaceMatrix hlam_dom)
      hdet0 hdet_ne).2.2.2.2.2.2.2.1
    have hmeas_eq : ∀ i j : Fin 2, B.offspringPointProcess u i j ω = B.intensityMeasure P i j :=
      fun i j ↦ by
      rw [B.offspringPointProcess_def, intensityMeasure_remark24]
      by_cases hij : i = j
      · subst hij
        ext s hs
        rw [Measure.sum_apply _ hs]
        simp only [↓reduceIte, smul_apply, smul_eq_mul]
        have hterm (c : ℕ) :
            ({k' | B.birthDelay u i k' ω < ⊤ ∧ B.childType u i k' ω = i}.indicator
              (fun k' ↦ Measure.dirac (B.birthDelay u i k' ω).toReal) c) s =
            if c < (if i = 0 then 4 else 2) then Measure.dirac (1 : ℝ) s else 0 := by
          rw [Set.indicator_apply]
          by_cases hc : c ∈ {k' | B.birthDelay u i k' ω < ⊤ ∧ B.childType u i k' ω = i}
          · simp only [hc, ↓reduceIte]
            by_cases hlt : c < (if i = 0 then 4 else 2)
            · simp only [hlt, ↓reduceIte]
              dsimp only [B]
              rw [remark24Process_birthDelay]
              simp [remark24Delay, hlt]
            · exfalso
              simp only [Set.mem_ofPred_eq] at hc
              dsimp only [B] at hc
              rw [remark24Process_birthDelay] at hc
              have hbd := hc.1
              simp [remark24Delay, hlt] at hbd
          · simp only [hc, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply]
            by_cases hlt : c < (if i = 0 then 4 else 2)
            · exfalso
              apply hc
              simp only [Set.mem_ofPred_eq]
              dsimp only [B]
              rw [remark24Process_birthDelay, remark24Process_childType]
              simp [remark24Delay, remark24Type, hlt]
            · simp only [hlt, ↓reduceIte]
        simp_rw [hterm]
        let N : ℕ := if i = 0 then 4 else 2
        rw [tsum_eq_sum (s := Finset.range N) fun c hc ↦ by
          have hnot : ¬ c < N := by simpa [Finset.mem_range] using hc
          simp only [N] at hnot
          simp [hnot]]
        have hsum : (∑ c ∈ Finset.range N, if c < N then Measure.dirac (1 : ℝ) s else 0) =
            (N : ℝ≥0∞) * Measure.dirac (1 : ℝ) s := by
          calc (∑ c ∈ Finset.range N, if c < N then Measure.dirac (1 : ℝ) s else 0)
              = ∑ _c ∈ Finset.range N, Measure.dirac (1 : ℝ) s :=
                Finset.sum_congr rfl fun c hc ↦ by simp only [Finset.mem_range.mp hc, ↓reduceIte]
            _ = (N : ℝ≥0∞) * Measure.dirac (1 : ℝ) s := by simp
        change (∑ c ∈ Finset.range N, if c < N then Measure.dirac (1 : ℝ) s else 0) = _
        rw [hsum]
        fin_cases i <;> simp [N]
      · ext s hs
        rw [Measure.sum_apply _ hs]
        simp only [hij, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply]
        have hfn0 : (fun c : ℕ ↦
            ({k' | B.birthDelay u i k' ω < ⊤ ∧ B.childType u i k' ω = j}.indicator
              (fun k' ↦ Measure.dirac (B.birthDelay u i k' ω).toReal) c) s) =
            fun _ ↦ (0 : ℝ≥0∞) := funext fun c ↦ by
          rw [Set.indicator_apply]
          by_cases hc : c ∈ {k' | B.birthDelay u i k' ω < ⊤ ∧ B.childType u i k' ω = j}
          · simp only [Set.mem_ofPred_eq] at hc
            dsimp only [B] at hc
            rw [remark24Process_childType] at hc
            exact absurd hc.2 hij
          · simp [hc]
        rw [hfn0, tsum_zero]
    have hnode_eq : B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω =
        blockLaplaceMatrix k (fun r ↦ (r.factorial : ℂ)⁻¹ • Matrix.of fun a b ↦
          iteratedDeriv r (fun w ↦ B.laplaceMatrix P w a b) lam) := by
      ext ⟨l, i⟩ ⟨m, j⟩
      simp only [B.nodeExpIntegral_apply,
        B.blockLaplaceMatrix_laplaceMatrix_apply k hlam_dom l m i j, hmeas_eq i j, zero_sub]
    rw [B.reprodY_def, B.reprodZ_def, hnode_eq, hfix, sub_self]
  let W_inf : TreeOmega 2 Unit → Matrix (Fin k) (Fin 2) ℂ :=
    fun _ ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (1 : Fin 2) * stackPoleMatrices A
  have hanc1 : ∀ᵐ ω ∂P, B.ancestorType ω = 1 := by
    have h1 : P {ω : TreeOmega 2 Unit | ω.1 = 1} = 1 := by
      dsimp [P]
      rw [remark24Measure_eq, treeMeasure_def]
      have hset : {ω : TreeOmega 2 Unit | ω.1 = 1} = ({1} : Set (Fin 2)) ×ˢ Set.univ := by
        ext ⟨a, b⟩; simp
      rw [hset, Measure.prod_prod, Measure.dirac_apply_of_mem (Set.mem_singleton 1),
        measure_univ, mul_one]
    rw [ae_iff]
    have hcomp : {ω : TreeOmega 2 Unit | ¬ B.ancestorType ω = 1} =
        ({ω : TreeOmega 2 Unit | ω.1 = 1})ᶜ := by
      ext ω; simp [B, remark24Process_ancestorType]
    rw [hcomp, measure_compl (measurableSet_eq_fun measurable_fst measurable_const)
      (measure_ne_top P _), h1, measure_univ, tsub_self]
  have hW_ae : ∀ t : ℝ≥0, B.nermanMartingale lam A (t : ℝ) =ᵐ[P] W_inf := fun t ↦ by
    have heq : B.nermanMartingale lam A (t : ℝ) =ᵐ[P] B.nermanInnovationSum lam A (t : ℝ) :=
      B.nermanMartingale_ae_eq_nermanInnovationSum hLaw hA2 hlam_dom A (t : ℝ)
    filter_upwards [heq, hanc1] with ω hWω hancω
    rw [hWω, B.nermanInnovationSum_def]
    simp only [t.coe_nonneg, ↓reduceIte]
    have hsum0 : (∑' u : List ℕ,
        {ω' : TreeOmega 2 Unit | u ∈ B.familyTree ω' ∧
          B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)}.indicator
          (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal))
            (B.nodeType u ω') * B.reprodY lam A u ω') ω) = 0 := by
      have hfn0 : (fun u : List ℕ ↦
          {ω' : TreeOmega 2 Unit | u ∈ B.familyTree ω' ∧
            B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)}.indicator
            (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal))
              (B.nodeType u ω') * B.reprodY lam A u ω') ω) = fun _ ↦ 0 :=
        funext fun u ↦ by
          by_cases hmem : ω ∈ {ω' : TreeOmega 2 Unit | u ∈ B.familyTree ω' ∧
              B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)}
          · rw [Set.indicator_of_mem hmem, hreprodY_zero, Matrix.mul_zero]
          · rw [Set.indicator_of_notMem hmem]
      rw [hfn0, tsum_zero]
    rw [hsum0, add_zero, hancω]
  have hW_inf_mem : MemLp W_inf (ENNReal.ofReal q) P := memLp_const _
  have hclosed : ∀ t : ℝ≥0, B.nermanMartingale lam A (t : ℝ) =ᵐ[P] P[W_inf | B.cmjFiltration t] :=
    fun t ↦ (hW_ae t).trans
      (EventuallyEq.of_eq (condExp_const (B.cmjFiltration.le t) _)).symm
  have htend : Tendsto
      (fun t : ℝ≥0 ↦ ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω - W_inf ω‖ ^ q ∂P) atTop (𝓝 0) := by
    have h0 : ∀ t : ℝ≥0, ∫ ω, ‖B.nermanMartingale lam A (t : ℝ) ω - W_inf ω‖ ^ q ∂P = 0 :=
      fun t ↦ integral_eq_zero_of_ae (by
        filter_upwards [hW_ae t] with ω hω
        rw [hω, sub_self, norm_zero, Real.zero_rpow (by positivity)]
        simp only [Pi.zero_apply])
    simp_rw [h0]
    exact tendsto_const_nhds
  have hW_nz : W_inf ≠ 0 := by
    intro h0
    have hA_fix := (resolvent_pole_fixed_point_of_analytic (B.analyticAt_laplaceMatrix hlam_dom)
      hdet0 hdet_ne).2.2.2.2.2.2.1 hk_pos
    have hA11_nz : A ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩ ≠ 0 := hA_fix
    have hk_eq : (⟨0, hk_pos⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩ := by
      ext; omega
    have hA_mat : A ⟨0, hk_pos⟩ 1 1 ≠ 0 := by
      have hspec := (resolvent_pole_fixed_point_of_analytic (B.analyticAt_laplaceMatrix hlam_dom)
        hdet0 hdet_ne).2.2.2.2.1
      rcases hspec with ⟨i₁, j₁, hpole⟩
      have hnot00 : ¬ Complex.IsPoleOfOrderAt (fun z ↦ (1 - B.laplaceMatrix P z)⁻¹ 0 0) lam k := by
        intro hp
        have hm := Complex.isPoleOfOrderAt_iff.mp hp
        have h00_eq : (fun z ↦ (1 - B.laplaceMatrix P z)⁻¹ 0 0) =ᶠ[𝓝[≠] lam]
            fun z ↦ (1 - 4 * Complex.exp (-z))⁻¹ :=
          hinv_eq.mono fun z hz ↦ by dsimp only; rw [hz]; simp
        have hnn := (meromorphicOrderAt_congr h00_eq) ▸ h00_an.meromorphicOrderAt_nonneg
        rw [hm.2.2] at hnn
        have : (0 : ℤ) ≤ -(k : ℤ) := by exact_mod_cast hnn
        omega
      have h0_ij : (fun z ↦ (1 - B.laplaceMatrix P z)⁻¹ 0 1) =ᶠ[𝓝[≠] lam] 0 :=
        hinv_eq.mono fun z hz ↦ by dsimp only; rw [hz]; simp
      have h10_ij : (fun z ↦ (1 - B.laplaceMatrix P z)⁻¹ 1 0) =ᶠ[𝓝[≠] lam] 0 :=
        hinv_eq.mono fun z hz ↦ by dsimp only; rw [hz]; simp
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> tauto
      have hij : i₁ = 1 ∧ j₁ = 1 := by
        rcases hfin2 i₁ with rfl | rfl <;> rcases hfin2 j₁ with rfl | rfl
        · exact absurd hpole hnot00
        · exfalso
          have hord := (Complex.isPoleOfOrderAt_iff.mp hpole).2.2
          have h0_mer : meromorphicOrderAt (0 : ℂ → ℂ) lam = ⊤ := by simp
          rw [meromorphicOrderAt_congr h0_ij, h0_mer] at hord
          cases hord
        · exfalso
          have hord := (Complex.isPoleOfOrderAt_iff.mp hpole).2.2
          have h0_mer : meromorphicOrderAt (0 : ℂ → ℂ) lam = ⊤ := by simp
          rw [meromorphicOrderAt_congr h10_ij, h0_mer] at hord
          cases hord
        · exact ⟨rfl, rfl⟩
      rcases hij with ⟨rfl, rfl⟩
      have hA_other : ∀ i j : Fin 2, (i, j) ≠ (1, 1) → A ⟨0, hk_pos⟩ i j = 0 := fun i j hij ↦ by
        have hzero_fun : (fun z ↦ (z - lam) ^ k * (1 - B.laplaceMatrix P z)⁻¹ i j) =ᶠ[𝓝[≠] lam]
            fun z ↦ if i = 0 ∧ j = 0 then (z - lam) ^ k * (1 - 4 * Complex.exp (-z))⁻¹ else 0 :=
          hinv_eq.mono fun z hz ↦ by
            dsimp only
            rw [hz]
            fin_cases i <;> fin_cases j <;> simp at hij ⊢
        have hH_an : AnalyticAt ℂ
            (fun z ↦ if i = 0 ∧ j = 0 then (z - lam) ^ k * (1 - 4 * Complex.exp (-z))⁻¹ else 0)
            lam := by
          split_ifs
          · exact ((analyticAt_id.sub analyticAt_const).pow k).mul h00_an
          · exact analyticAt_const
        change resolventPoleMatrices (B.laplaceMatrix P) lam ⟨0, hk_pos⟩ i j = 0
        rw [resolventPoleMatrices_apply_eq_iteratedDeriv (B.analyticAt_laplaceMatrix hlam_dom)
          hdet0 hdet_ne hH_an hzero_fun ⟨0, hk_pos⟩]
        have hk0 : k - 1 - 0 = 0 := by omega
        rw [hk0, iteratedDeriv_zero]
        split_ifs <;> simp [hk1]
      intro h11
      apply hA11_nz
      rw [← hk_eq]
      ext a b
      fin_cases a <;> fin_cases b
      · exact hA_other 0 0 (by simp)
      · exact hA_other 0 1 (by simp)
      · exact hA_other 1 0 (by simp)
      · exact h11
    have hval' := congrFun (congrFun (congrFun h0 ((0 : Fin 2), fun _ ↦ ())) ⟨0, hk_pos⟩) 1
    simp only [W_inf, kroneckerRow_one_mul_apply, stackPoleMatrices_apply, Pi.zero_apply,
      Matrix.zero_apply] at hval'
    exact hA_mat hval'
  exact ⟨hLaw, hA1, hA2, hnot_prim, by norm_num, by norm_num, hlam_dom, hdet0, hre_le, hA3,
    W_inf, hW_inf_mem, hclosed, htend, hW_nz⟩

/-! ### 3. Joint Non-Vacuity and `README.md#formalization-notes` Counterexample Witness -/

private def errataDelay (_ : Fin 2) (k : ℕ) (b : Bool) : ℝ≥0∞ :=
  if b then (if k < 4 then 1 else ⊤) else ⊤

private def errataType (i : Fin 2) (_ : ℕ) (_ : Bool) : Fin 2 := i

private lemma errataDelay_mono (i : Fin 2) (b : Bool) :
    Monotone (fun k ↦ errataDelay i k b) := by
  intro x y hxy
  dsimp [errataDelay]
  cases b
  · simp
  · simp only [↓reduceIte]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact le_top
    · exfalso; exact hx (lt_of_le_of_lt hxy hy)
    · exact le_rfl

private lemma errataDelay_meas (i : Fin 2) (k : ℕ) : Measurable (errataDelay i k) :=
  measurable_of_finite _

private lemma errataType_meas (i : Fin 2) (k : ℕ) : Measurable (errataType i k) :=
  measurable_of_finite _

/-- Fair-coin node reproduction law on `Bool` for the Errata counterexample. -/
def errataNodeLaw : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

instance isProbabilityMeasure_errataNodeLaw : IsProbabilityMeasure errataNodeLaw := by
  refine ⟨?_⟩
  rw [errataNodeLaw, bernoulliMeasure_apply _ MeasurableSet.univ]
  simp

/-- Supercritical $2$-type fair-coin branching process with strictly positive birth delays $1$
used in `README.md#formalization-notes`. -/
def errataProcess : MultitypeBranchingProcess 2 (TreeOmega 2 Bool) :=
  treeBranchingProcess errataDelay errataType errataDelay_mono errataDelay_meas errataType_meas

private lemma errataProcess_eq :
    errataProcess =
      treeBranchingProcess errataDelay errataType errataDelay_mono
        errataDelay_meas errataType_meas := rfl

private lemma errataProcess_ancestorType (ω : TreeOmega 2 Bool) :
    errataProcess.ancestorType ω = ω.1 :=
  treeBranchingProcess_ancestorType _ _ _ _ _ ω

private lemma errataProcess_birthDelay (u : List ℕ) (i : Fin 2) (k : ℕ)
    (ω : TreeOmega 2 Bool) :
    errataProcess.birthDelay u i k ω = errataDelay i k (ω.2 u) :=
  treeBranchingProcess_birthDelay _ _ _ _ _ u i k ω

private lemma errataProcess_childType (u : List ℕ) (i : Fin 2) (k : ℕ)
    (ω : TreeOmega 2 Bool) :
    errataProcess.childType u i k ω = errataType i k (ω.2 u) :=
  treeBranchingProcess_childType _ _ _ _ _ u i k ω

/-- Product measure on `TreeOmega 2 Bool` starting with type `0` (`paper type 1`). -/
def errataMeasure : Measure (TreeOmega 2 Bool) :=
  treeMeasure (Measure.dirac (0 : Fin 2)) errataNodeLaw

private lemma errataMeasure_eq :
    errataMeasure = treeMeasure (Measure.dirac (0 : Fin 2)) errataNodeLaw := rfl

instance isProbabilityMeasure_errataMeasure : IsProbabilityMeasure errataMeasure := by
  rw [errataMeasure_eq]
  infer_instance

private lemma intensityMeasure_errata (i j : Fin 2) :
    errataProcess.intensityMeasure errataMeasure i j =
      if i = j then (2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) else 0 := by
  rw [errataProcess_eq, errataMeasure_eq, intensityMeasure_treeBranchingProcess]
  ext s hs
  rw [Measure.sum_apply _ hs]
  have hsingle (k : ℕ) :
      ((errataNodeLaw.restrict {b : Bool | errataDelay i k b < ⊤ ∧ errataType i k b = j}).map
        (fun b ↦ (errataDelay i k b).toReal)) s =
        if k < 4 ∧ i = j then (1 / 2 : ℝ≥0∞) * s.indicator (fun _ ↦ 1) (1 : ℝ) else 0 := by
    rw [Measure.map_apply (measurable_of_finite _) hs,
      Measure.restrict_apply ((measurable_of_finite _) hs)]
    by_cases hcond : k < 4 ∧ i = j
    · have hE : {b : Bool | errataDelay i k b < ⊤ ∧ errataType i k b = j} = {true} := by
        ext b
        cases b <;> simp [errataDelay, errataType, hcond.1, hcond.2]
      rw [hE]
      have htrue : errataNodeLaw {true} = (1 / 2 : ℝ≥0∞) := by
        rw [errataNodeLaw, bernoulliMeasure_apply _ (measurableSet_singleton true)]
        simp only [Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte]
        rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
          ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      by_cases h1 : (1 : ℝ) ∈ s
      · have hpre : (fun b : Bool ↦ (errataDelay i k b).toReal) ⁻¹' s ∩ {true} = {true} := by
          ext b; cases b <;> simp [errataDelay, hcond.1, h1]
        rw [hpre, htrue, Set.indicator_of_mem h1, mul_one]
        simp [hcond]
      · have hpre : (fun b : Bool ↦ (errataDelay i k b).toReal) ⁻¹' s ∩ {true} = ∅ := by
          ext b; cases b <;> simp [errataDelay, hcond.1, h1]
        rw [hpre, measure_empty, Set.indicator_of_notMem h1, mul_zero]
        simp [hcond]
    · have hE : {b : Bool | errataDelay i k b < ⊤ ∧ errataType i k b = j} = ∅ := by
        ext b
        cases b
        · simp [errataDelay]
        · simp only [errataDelay, errataType, Set.mem_ofPred_eq, ↓reduceIte,
            Set.mem_empty_iff_false, iff_false]
          intro ⟨hk, hij⟩
          split_ifs at hk with hk'
          · exact hcond ⟨hk', hij⟩
          · simp at hk
      rw [hE, Set.inter_empty, measure_empty]
      simp only [hcond, ↓reduceIte]
  simp_rw [hsingle]
  by_cases hij : i = j
  · subst hij
    simp only [and_true, ↓reduceIte]
    rw [tsum_eq_sum (s := Finset.range 4) fun k hk ↦ by
      have hnot : ¬ k < 4 := by simpa [Finset.mem_range] using hk
      simp [hnot]]
    have h42 : (4 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 2 := by
      rw [one_div, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
    have hsum : (∑ k ∈ Finset.range 4,
        if k < 4 then (1 / 2 : ℝ≥0∞) * s.indicator 1 (1 : ℝ) else 0) =
        (2 : ℝ≥0∞) * s.indicator 1 1 := by
      calc (∑ k ∈ Finset.range 4, if k < 4 then (1 / 2 : ℝ≥0∞) * s.indicator 1 (1 : ℝ) else 0)
          = ∑ _k ∈ Finset.range 4, (1 / 2 : ℝ≥0∞) * s.indicator 1 (1 : ℝ) :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hlt : k < 4 := Finset.mem_range.mp hk
              simp [hlt]
        _ = 4 * ((1 / 2 : ℝ≥0∞) * s.indicator 1 (1 : ℝ)) := by simp
        _ = (4 * (1 / 2 : ℝ≥0∞)) * s.indicator 1 1 := (mul_assoc _ _ _).symm
        _ = (2 : ℝ≥0∞) * s.indicator 1 1 := by rw [h42]
    change (∑ k ∈ Finset.range 4, if k < 4 then (1 / 2 : ℝ≥0∞) * s.indicator 1 (1 : ℝ) else 0) = _
    rw [hsum, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  · simp [hij]

/-- **Joint intended-domain non-vacuity and `README.md#formalization-notes` counterexample**:
there exists a genuine supercritical $2$-type branching process (`errataProcess`, `errataMeasure`)
with strictly positive birth delays (`X_{u, c}^i ≥ 1 > 0` for all $u, i, c, \omega$), satisfying
`IsIIDBranchingLaw`, **(A1)** ($\boldsymbol{\mu}(0) = 0$), **(A2)** ($\alpha = \log 2 > 0$), and
**(A3)** for every $1 < q \le 2$, with $\mathtt{k}_\alpha = 1$ and $A_{\alpha, 1} = \mathbf{I}_2$,
such that $\mathbf{E}[W_0(\alpha)_{0, 0}] = 1$ while $W_0(\alpha)(\omega) \ne
(\mathbf{I}_1 \otimes \mathsf{e}_{\tau(\varnothing)}) \vec{\mathbf{A}}_\alpha$ for every
$\omega \in \Omega$ (under both `nermanInnovationSum` and `nermanMartingale`). -/
theorem exists_supercritical_twoType_errata_witness :
    let B := errataProcess
    let P := errataMeasure
    let α : ℝ := Real.log 2
    B.IsIIDBranchingLaw P ∧
      (∀ (u : List ℕ) (ω : TreeOmega 2 Bool), u ≠ [] → 1 ≤ B.birthTime u ω) ∧
      B.HasSubcriticalInstantOffspring P ∧
      B.IsMalthusianParameter P α ∧
      (α : ℂ) ∈ interior (B.laplaceDomain P) ∧
      (1 - B.laplaceMatrix P (α : ℂ)).det = 0 ∧
      (∀ q : ℝ, 1 < q → q ≤ 2 →
        B.HasFiniteLqOffspringMoment P (resolventPoleOrder (B.laplaceMatrix P) (α : ℂ)) q α) ∧
      resolventPoleOrder (B.laplaceMatrix P) (α : ℂ) = 1 ∧
      let k := resolventPoleOrder (B.laplaceMatrix P) (α : ℂ)
      let A := resolventPoleMatrices (B.laplaceMatrix P) (α : ℂ)
      (∀ hk : 0 < k, ∫ ω, (B.nermanInnovationSum (α : ℂ) A 0 ω ⟨0, hk⟩ 0) ∂P = 1) ∧
      (∀ hk : 0 < k,
        ∫ ω, ((kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
          stackPoleMatrices A) ⟨0, hk⟩ 0) ∂P = 1) ∧
      (∀ ω : TreeOmega 2 Bool,
        B.nermanInnovationSum (α : ℂ) A 0 ω ≠
          kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
            stackPoleMatrices A) ∧
      (∀ ω : TreeOmega 2 Bool,
        B.nermanMartingale (α : ℂ) A 0 ω ≠
          kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
            stackPoleMatrices A) := by
  let B := errataProcess
  let P := errataMeasure
  let α : ℝ := Real.log 2
  have hLaw : B.IsIIDBranchingLaw P := isIIDBranchingLaw_treeBranchingProcess _ _ _ _ _
  have hpos_birth : ∀ (u : List ℕ) (ω : TreeOmega 2 Bool), u ≠ [] → 1 ≤ B.birthTime u ω := by
    intro u ω hu
    induction u using List.reverseRecOn with
    | nil => exact absurd rfl hu
    | append_singleton v c _ =>
      rw [B.birthTime_snoc]
      have hdel : 1 ≤ B.actualDelay v c ω := by
        rw [MultitypeBranchingProcess.actualDelay_def, errataProcess_birthDelay]
        dsimp [errataDelay]
        cases (ω.2 v)
        · exact le_top
        · simp only [↓reduceIte]
          split_ifs <;> [exact le_rfl; exact le_top]
      exact hdel.trans le_add_self
  have hL_enn (i j : Fin 2) (θ : ℝ) :
      B.laplaceIntensityENNReal P i j θ =
        if i = j then ENNReal.ofReal (2 * Real.exp (-θ)) else 0 := by
    rw [B.laplaceIntensityENNReal_def, intensityMeasure_errata]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
        setLIntegral_dirac (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-θ * x))) (Set.Ici (0 : ℝ))]
      simp only [show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num, ↓reduceIte, mul_one]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    · simp only [hij, ↓reduceIte, Measure.restrict_zero, lintegral_zero_measure]
  have hdom_univ : B.laplaceDomain P = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true, B.mem_laplaceDomain_iff]
    intro i j
    rw [hL_enn]
    split_ifs
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hL_c (z : ℂ) :
      B.laplaceMatrix P z =
        Matrix.of ![![2 * Complex.exp (-z), 0], ![0, 2 * Complex.exp (-z)]] := by
    ext i j
    rw [B.laplaceMatrix_apply, intensityMeasure_errata]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofNat, Complex.real_smul,
        Complex.ofReal_ofNat,
        setIntegral_dirac (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) 1 (Set.Ici (0 : ℝ))]
      fin_cases i <;> simp [show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num]
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hL_real (θ : ℝ) :
      B.laplaceRealMatrix P θ =
        Matrix.of ![![2 * Real.exp (-θ), 0], ![0, 2 * Real.exp (-θ)]] := by
    ext i j
    rw [B.laplaceRealMatrix_apply, hL_enn]
    fin_cases i <;> fin_cases j <;> simp [(Real.exp_pos (-θ)).le]
  have hA1 : B.HasSubcriticalInstantOffspring P := by
    rw [B.hasSubcriticalInstantOffspring_def]
    have hzero : B.atomZeroMatrix P = Matrix.of ![![0, 0], ![0, 0]] := by
      ext i j
      rw [B.atomZeroMatrix_apply, intensityMeasure_errata]
      fin_cases i <;> fin_cases j <;>
        simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
    rw [hzero, perronRoot_upperTriangular_two le_rfl le_rfl le_rfl]
    norm_num
  have hperron_real (θ : ℝ) : (B.laplaceRealMatrix P θ).perronRoot = 2 * Real.exp (-θ) := by
    rw [hL_real, perronRoot_upperTriangular_two (by positivity) le_rfl (by positivity)]
    exact max_self _
  have hA2 : B.IsMalthusianParameter P α := by
    rw [B.isMalthusianParameter_def]
    refine ⟨Real.log_pos (by norm_num), by simp [hdom_univ], ?_, fun θ hθ ↦ ?_⟩
    · rw [hperron_real, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    · rw [hperron_real]
      have hexp : Real.exp (-θ) < Real.exp (-α) := Real.exp_lt_exp.mpr (neg_lt_neg hθ)
      have hα_val : 2 * Real.exp (-α) = 1 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      linarith
  have hdom_α : (α : ℂ) ∈ interior (B.laplaceDomain P) := by
    rw [hdom_univ, interior_univ]; exact Set.mem_univ _
  have hdet0 : (1 - B.laplaceMatrix P (α : ℂ)).det = 0 := by
    rw [hL_c, upperTriTwo_det, two_mul_exp_neg_log2, sub_self, mul_zero]
  have hA3 : ∀ q : ℝ, 1 < q → q ≤ 2 →
      B.HasFiniteLqOffspringMoment P (resolventPoleOrder (B.laplaceMatrix P) (α : ℂ)) q α :=
    fun q hq₁ hq₂ ↦ by
      rw [B.hasFiniteLqOffspringMoment_def]
      refine ⟨hq₁, hq₂, fun i j ↦ ?_⟩
      let k := resolventPoleOrder (B.laplaceMatrix P) (α : ℂ)
      have hle : ∀ ω : TreeOmega 2 Bool,
          B.offspringWeightedENNReal k α [] i j ω ≤ 4 := fun ω ↦ by
        rw [B.offspringWeightedENNReal_def]
        have hrestr : (B.offspringPointProcess [] i j ω).restrict (Set.Ici (0 : ℝ)) =
            B.offspringPointProcess [] i j ω := by
          refine Measure.restrict_eq_self_of_ae_mem ?_
          simp only [ae_iff, Set.mem_Ici, not_le]
          exact B.offspringPointProcess_Iio_zero [] i j ω
        rw [hrestr, B.offspringPointProcess_def, lintegral_sum_measure]
        calc (∑' c : ℕ, ∫⁻ s, ENNReal.ofReal ((1 + s ^ (k - 1)) * Real.exp (-α * s))
                ∂({k' | B.birthDelay [] i k' ω < ⊤ ∧ B.childType [] i k' ω = j}.indicator
                  (fun k' ↦ Measure.dirac (B.birthDelay [] i k' ω).toReal) c))
            ≤ ∑' c : ℕ, (if c < 4 then (1 : ℝ≥0∞) else 0) := by
              refine tsum_le_tsum fun c ↦ ?_
              dsimp only
              rw [Set.indicator_apply]
              by_cases hc : c ∈ {k' | B.birthDelay [] i k' ω < ⊤ ∧ B.childType [] i k' ω = j}
              · simp only [hc, ↓reduceIte]
                simp only [Set.mem_ofPred_eq] at hc
                have hc4 : c < 4 := by
                  have hbd : errataDelay i c (ω.2 []) < ⊤ := by
                    rw [← errataProcess_birthDelay [] i c ω]; exact hc.1
                  dsimp [errataDelay] at hbd
                  cases hbool : ω.2 []
                  · simp [hbool] at hbd
                  · simp only [hbool, ↓reduceIte] at hbd
                    by_cases hlt : c < 4
                    · exact hlt
                    · simp [hlt] at hbd
                have h1_eq : (B.birthDelay [] i c ω).toReal = 1 := by
                  have hbd : errataDelay i c (ω.2 []) < ⊤ := by
                    rw [← errataProcess_birthDelay [] i c ω]; exact hc.1
                  rw [errataProcess_birthDelay [] i c ω]
                  dsimp [errataDelay] at hbd ⊢
                  cases hbool : ω.2 []
                  · simp [hbool] at hbd
                  · simp only [hbool, ↓reduceIte, hc4] at hbd ⊢; simp
                rw [lintegral_dirac' _ (by fun_prop), h1_eq]
                simp only [hc4, ↓reduceIte]
                rw [one_pow, show (1 + (1 : ℝ)) * Real.exp (-α * 1) =
                    2 * Real.exp (-Real.log 2) by simp [α]; norm_num,
                  Real.exp_neg, Real.exp_log (by norm_num)]
                norm_num
              · simp only [hc, ↓reduceIte, lintegral_zero_measure]
                exact bot_le
          _ = ∑ c ∈ Finset.range 4, (if c < 4 then (1 : ℝ≥0∞) else 0) :=
              tsum_eq_sum fun c hc ↦ by
                have hnot : ¬ c < 4 := by simpa [Finset.mem_range] using hc
                simp only [hnot, ↓reduceIte]
          _ = ∑ _c ∈ Finset.range 4, (1 : ℝ≥0∞) :=
              Finset.sum_congr rfl fun c hc ↦ by simp only [Finset.mem_range.mp hc, ↓reduceIte]
          _ = 4 := by norm_num
      have hpow : ∫⁻ ω, (B.offspringWeightedENNReal k α [] i j ω) ^ q ∂P ≤ 4 ^ q := by
        calc ∫⁻ ω, (B.offspringWeightedENNReal k α [] i j ω) ^ q ∂P
            ≤ ∫⁻ _ω, (4 : ℝ≥0∞) ^ q ∂P :=
              lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hle ω) (by positivity)
          _ = 4 ^ q := by simp
      exact hpow.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by norm_num))
  have hdet_ne : ∀ᶠ z in 𝓝[≠] (α : ℂ), (1 - B.laplaceMatrix P z).det ≠ 0 :=
    B.eventually_det_one_sub_laplaceMatrix_ne_zero hA2 hdom_α
  have hdiag_ne : ∀ᶠ z in 𝓝[≠] (α : ℂ), 1 - (2 : ℂ) * Complex.exp (-z) ≠ 0 := by
    filter_upwards [hdet_ne] with z hdz
    intro h0
    apply hdz
    rw [hL_c, upperTriTwo_det, h0, zero_mul]
  obtain ⟨q_fn, hq_an, hq_val, hinv_diag⟩ := inv_one_sub_two_exp_pole
  have hq0 : q_fn (α : ℂ) ≠ 0 := by rw [hq_val]; exact one_ne_zero
  have hinv_mat : ∀ᶠ z in 𝓝[≠] (α : ℂ),
      (1 - B.laplaceMatrix P z)⁻¹ =
        Matrix.of ![![ (1 - 2 * Complex.exp (-z))⁻¹, 0 ],
          ![ 0, (1 - 2 * Complex.exp (-z))⁻¹ ]] := by
    filter_upwards [hdiag_ne] with z hdz
    rw [hL_c, upperTriTwo_inv hdz hdz]
    simp
  have he00 : entryPoleOrder (B.laplaceMatrix P) (α : ℂ) 0 0 = 1 :=
    entryPoleOrder_eq_of_eventuallyEq one_pos (hq_an.inv hq0) (inv_ne_zero hq0)
      (Filter.EventuallyEq.trans
        (show (fun z ↦ (1 - B.laplaceMatrix P z)⁻¹ 0 0) =ᶠ[𝓝[≠] (α : ℂ)]
            fun z ↦ (1 - 2 * Complex.exp (-z))⁻¹ from
          hinv_mat.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
        hinv_diag)
  have he11 : entryPoleOrder (B.laplaceMatrix P) (α : ℂ) 1 1 = 1 :=
    entryPoleOrder_eq_of_eventuallyEq one_pos (hq_an.inv hq0) (inv_ne_zero hq0)
      (Filter.EventuallyEq.trans
        (show (fun z ↦ (1 - B.laplaceMatrix P z)⁻¹ 1 1) =ᶠ[𝓝[≠] (α : ℂ)]
            fun z ↦ (1 - 2 * Complex.exp (-z))⁻¹ from
          hinv_mat.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
        hinv_diag)
  have he01 : entryPoleOrder (B.laplaceMatrix P) (α : ℂ) 0 1 = 0 :=
    entryPoleOrder_eq_zero_of_eventuallyEq (H := fun _ ↦ (0 : ℂ)) analyticAt_const
      (hinv_mat.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have he10 : entryPoleOrder (B.laplaceMatrix P) (α : ℂ) 1 0 = 0 :=
    entryPoleOrder_eq_zero_of_eventuallyEq (H := fun _ ↦ (0 : ℂ)) analyticAt_const
      (hinv_mat.mono fun z hz ↦ by dsimp only; rw [hz]; simp)
  have hk1 : resolventPoleOrder (B.laplaceMatrix P) (α : ℂ) = 1 := by
    rw [resolventPoleOrder_def]
    apply le_antisymm
    · refine Finset.sup_le fun ⟨a, b⟩ _ ↦ ?_
      fin_cases a <;> fin_cases b <;> simp [he00, he01, he10, he11]
    · rw [← he00]
      exact Finset.le_sup
        (f := fun ij : Fin 2 × Fin 2 ↦ entryPoleOrder (B.laplaceMatrix P) (α : ℂ) ij.1 ij.2)
        (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))
  let k := resolventPoleOrder (B.laplaceMatrix P) (α : ℂ)
  let A := resolventPoleMatrices (B.laplaceMatrix P) (α : ℂ)
  have hk_pos : 0 < k := by omega
  have hA_eq : A ⟨0, hk_pos⟩ = 1 := by
    ext i j
    have heq_ij :
        (fun z ↦ (z - (α : ℂ)) ^ k * (1 - B.laplaceMatrix P z)⁻¹ i j) =ᶠ[𝓝[≠] (α : ℂ)]
          fun z ↦ if i = j then (q_fn z)⁻¹ else 0 := by
      filter_upwards [self_mem_nhdsWithin, hinv_mat, hinv_diag] with z hzne hzmat hzdiag
      have hsub : z - (α : ℂ) ≠ 0 := sub_ne_zero.mpr hzne
      rw [hzmat]
      rw [show k = 1 from hk1, pow_one]
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero]
        rw [hzdiag, _root_.zpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
      · simp
      · simp
      · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [hzdiag, _root_.zpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
    have hH_an : AnalyticAt ℂ (fun z ↦ if i = j then (q_fn z)⁻¹ else 0) (α : ℂ) := by
      split_ifs
      · exact hq_an.inv hq0
      · exact analyticAt_const
    change resolventPoleMatrices (B.laplaceMatrix P) (α : ℂ) ⟨0, hk_pos⟩ i j =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    rw [resolventPoleMatrices_apply_eq_iteratedDeriv (B.analyticAt_laplaceMatrix hdom_α)
      hdet0 hdet_ne hH_an heq_ij ⟨0, hk_pos⟩]
    have h0 : k - 1 - 0 = 0 := by omega
    rw [h0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      Matrix.one_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      dsimp [α]
      rw [hq_val, inv_one]
    · simp [hij]
  have hanc0 : ∀ᵐ ω ∂P, B.ancestorType ω = 0 := by
    have h1 : P {ω : TreeOmega 2 Bool | ω.1 = 0} = 1 := by
      dsimp [P]
      rw [errataMeasure_eq, treeMeasure_def]
      have hset : {ω : TreeOmega 2 Bool | ω.1 = 0} = ({0} : Set (Fin 2)) ×ˢ Set.univ := by
        ext ⟨a, b⟩; simp
      rw [hset, Measure.prod_prod, Measure.dirac_apply_of_mem (Set.mem_singleton 0),
        measure_univ, mul_one]
    rw [ae_iff]
    have hcomp : {ω : TreeOmega 2 Bool | ¬ B.ancestorType ω = 0} =
        ({ω : TreeOmega 2 Bool | ω.1 = 0})ᶜ := by
      ext ω; simp [B, errataProcess_ancestorType]
    rw [hcomp, measure_compl (measurableSet_eq_fun measurable_fst measurable_const)
      (measure_ne_top P _), h1, measure_univ, tsub_self]
  have hint_stack : ∀ hk : 0 < k,
      ∫ ω, ((kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
        stackPoleMatrices A) ⟨0, hk⟩ 0) ∂P = 1 := fun hk ↦ by
    have hae : (fun ω ↦ (kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
        stackPoleMatrices A) ⟨0, hk⟩ 0) =ᵐ[P] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hanc0] with ω hω
      rw [kroneckerRow_one_mul_apply, stackPoleMatrices_apply, hω,
        show (⟨0, hk⟩ : Fin k) = ⟨0, hk_pos⟩ from Fin.ext rfl, hA_eq, Matrix.one_apply_eq]
    rw [integral_congr_ae hae, integral_const]
    simp
  have hint_innov : ∀ hk : 0 < k,
      ∫ ω, (B.nermanInnovationSum (α : ℂ) A 0 ω ⟨0, hk⟩ 0) ∂P = 1 := fun hk ↦ by
    have heq := B.integral_nermanInnovationSum_eq hLaw hA2 hdom_α hdet0 0
    dsimp only [NNReal.coe_zero] at heq
    have hint_mat := B.integrable_nermanInnovationSum hLaw hA2 hdom_α A 0
    have hK_sm : StronglyMeasurable
        (fun ω : TreeOmega 2 Bool ↦
          kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω)) := by
      refine stronglyMeasurable_matrix_of_apply fun r ⟨l, i⟩ ↦ ?_
      exact ((Measurable.of_discrete (f := fun q : Fin 2 ↦
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) q r (l, i))).comp
        B.measurable_ancestorType).stronglyMeasurable
    have hint_st : Integrable (fun ω ↦
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * stackPoleMatrices A) P :=
      Integrable.of_bound
        (stronglyMeasurable_matrix_mul hK_sm stronglyMeasurable_const).aestronglyMeasurable
        (‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ * ‖stackPoleMatrices A‖)
        (Eventually.of_forall fun ω ↦ (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (norm_kroneckerRow_le _ _) (norm_nonneg _)))
    rw [← integral_matrix_apply hint_mat ⟨0, hk⟩ 0, heq,
      integral_matrix_apply hint_st ⟨0, hk⟩ 0]
    exact hint_stack hk
  have hreprodZ_val (ω : TreeOmega 2 Bool) (i : Fin 2) :
      (kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) i * B.reprodZ (α : ℂ) A [] ω)
        ⟨0, hk_pos⟩ i = if ω.2 [] then (2 : ℂ) else 0 := by
    rw [kroneckerRow_one_mul_apply, B.reprodZ_def, Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single ⟨0, hk_pos⟩]
    · rw [Finset.sum_eq_single i]
      · rw [B.nodeExpIntegral_apply, stackPoleMatrices_apply, hA_eq, Matrix.one_apply_eq, mul_one]
        have hrestr : (B.offspringPointProcess [] i i ω).restrict (Set.Ici (0 : ℝ)) =
            B.offspringPointProcess [] i i ω := by
          refine Measure.restrict_eq_self_of_ae_mem ?_
          simp only [ae_iff, Set.mem_Ici, not_le]
          exact B.offspringPointProcess_Iio_zero [] i i ω
        have heq_meas : B.offspringPointProcess [] i i ω =
            if ω.2 [] then (4 : ℝ≥0∞) • Measure.dirac (1 : ℝ) else 0 := by
          rw [B.offspringPointProcess_def]
          ext s hs
          rw [Measure.sum_apply _ hs]
          cases hbool : ω.2 []
          · simp only [Bool.false_eq_true, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply]
            have hfn0 : (fun c : ℕ ↦
                ({k' | B.birthDelay [] i k' ω < ⊤ ∧ B.childType [] i k' ω = i}.indicator
                  (fun k' ↦ Measure.dirac (B.birthDelay [] i k' ω).toReal) c) s) =
                fun _ ↦ (0 : ℝ≥0∞) := funext fun c ↦ by
              rw [Set.indicator_apply]
              by_cases hc : c ∈ {k' | B.birthDelay [] i k' ω < ⊤ ∧ B.childType [] i k' ω = i}
              · simp only [Set.mem_ofPred_eq] at hc
                exfalso
                have hbd := hc.1
                rw [errataProcess_birthDelay] at hbd
                simp [errataDelay, hbool] at hbd
              · simp [hc]
            rw [hfn0, tsum_zero]
          · simp only [↓reduceIte, smul_apply, smul_eq_mul]
            have hterm (c : ℕ) : ({k' | B.birthDelay [] i k' ω < ⊤ ∧
                B.childType [] i k' ω = i}.indicator
                (fun k' ↦ Measure.dirac (B.birthDelay [] i k' ω).toReal) c) s =
                if c < 4 then Measure.dirac (1 : ℝ) s else 0 := by
              rw [Set.indicator_apply]
              by_cases hc : c ∈ {k' | B.birthDelay [] i k' ω < ⊤ ∧ B.childType [] i k' ω = i}
              · simp only [hc, ↓reduceIte]
                by_cases hlt : c < 4
                · simp only [hlt, ↓reduceIte]
                  dsimp only [B]
                  rw [errataProcess_birthDelay]
                  simp [errataDelay, hbool, hlt]
                · exfalso
                  simp only [Set.mem_ofPred_eq] at hc
                  dsimp only [B] at hc
                  rw [errataProcess_birthDelay] at hc
                  have hbd := hc.1
                  simp [errataDelay, hbool, hlt] at hbd
              · simp only [hc, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply]
                by_cases hlt : c < 4
                · exfalso
                  apply hc
                  simp only [Set.mem_ofPred_eq]
                  dsimp only [B]
                  rw [errataProcess_birthDelay, errataProcess_childType]
                  simp [errataDelay, errataType, hbool, hlt]
                · simp [hlt]
            simp_rw [hterm]
            rw [tsum_eq_sum (s := Finset.range 4) fun c hc ↦ by
              have hnot : ¬ c < 4 := by simpa [Finset.mem_range] using hc
              simp only [hnot, ↓reduceIte]]
            calc (∑ c ∈ Finset.range 4, if c < 4 then Measure.dirac (1 : ℝ) s else 0)
                = ∑ _c ∈ Finset.range 4, Measure.dirac (1 : ℝ) s :=
                  Finset.sum_congr rfl fun c hc ↦ by simp only [Finset.mem_range.mp hc, ↓reduceIte]
              _ = (4 : ℝ≥0∞) * Measure.dirac (1 : ℝ) s := by simp
        rw [hrestr, heq_meas]
        cases hbool : ω.2 []
        · simp
        · simp only [↓reduceIte]
          rw [integral_smul_measure, ENNReal.toReal_ofNat, Complex.real_smul,
            Complex.ofReal_ofNat, integral_dirac _ 1]
          simp only [expMatrix_apply_of_le _ _ le_rfl, Nat.sub_self, pow_zero, Nat.factorial_zero,
            Nat.cast_one, div_one, mul_one]
          rw [show ((0 - (1 : ℝ) : ℝ) : ℂ) = (-1 : ℂ) by push_cast; ring,
            mul_neg_one, show (4 : ℂ) = 2 * 2 by norm_num, mul_assoc,
            show (α : ℂ) = (Real.log 2 : ℂ) from rfl, two_mul_exp_neg_log2, mul_one]
      · intro j' _ hj'
        rw [stackPoleMatrices_apply, hA_eq, Matrix.one_apply_ne hj', mul_zero]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    · intro l _ hl; exfalso; apply hl; ext; have := l.2; omega
    · intro hl; exact (hl (Finset.mem_univ _)).elim
  have hneq_innov : ∀ ω : TreeOmega 2 Bool,
      B.nermanInnovationSum (α : ℂ) A 0 ω ≠
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * stackPoleMatrices A := by
    intro ω hEq
    have h0 := B.nermanInnovationSum_zero_eq (α : ℂ) A ω (fun u hu ↦ by
      have := hpos_birth u ω hu; positivity)
    rw [h0, add_eq_left] at hEq
    have hent := congrFun (congrFun hEq ⟨0, hk_pos⟩) (B.ancestorType ω)
    rw [Matrix.zero_apply, B.reprodY_def, kroneckerRow_one_mul_apply,
      Matrix.sub_apply, stackPoleMatrices_apply, hA_eq, Matrix.one_apply_eq] at hent
    have hZ_eq : (B.reprodZ (α : ℂ) A [] ω) (⟨0, hk_pos⟩, B.ancestorType ω) (B.ancestorType ω) =
        (kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * B.reprodZ (α : ℂ) A [] ω)
          ⟨0, hk_pos⟩ (B.ancestorType ω) := by
      rw [kroneckerRow_one_mul_apply]
    rw [hZ_eq, hreprodZ_val] at hent
    cases hbool : ω.2 []
    · simp [hbool] at hent
    · simp [hbool] at hent; norm_num at hent
  have hneq_mart : ∀ ω : TreeOmega 2 Bool,
      B.nermanMartingale (α : ℂ) A 0 ω ≠
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * stackPoleMatrices A := by
    intro ω
    have hmart0 : B.nermanMartingale (α : ℂ) A 0 ω = B.nermanInnovationSum (α : ℂ) A 0 ω := by
      have hinnov := B.nermanInnovationSum_zero_eq (α : ℂ) A ω (fun u hu ↦ by
        have := hpos_birth u ω hu; positivity)
      rw [B.nermanMartingale_def]
      simp only [le_refl, ↓reduceIte, neg_zero, expMatrix_zero, Matrix.one_mul]
      rw [tsum_eq_single ([] : List ℕ)]
      · have hmem : ω ∈ {ω' | ([] : List ℕ) ∈ B.familyTree ω'} := by
          simp [B.mem_familyTree_iff, B.birthTime_nil, ENNReal.zero_lt_top]
        rw [Set.indicator_of_mem hmem, B.birthTime_nil, ENNReal.toReal_zero, sub_zero,
          B.nodeType_nil, B.characteristicPhi_def]
        simp only [le_refl, ↓reduceIte]
        have hIoi : (B.nodeExpIntegral k (α : ℂ) 0 (Set.Ioi 0) [] ω) =
            B.nodeExpIntegral k (α : ℂ) 0 (Set.Ici 0) [] ω := by
          ext ⟨l, a⟩ ⟨m, b⟩
          rw [B.nodeExpIntegral_apply, B.nodeExpIntegral_apply]
          have h0 : B.offspringPointProcess [] a b ω {0} = 0 := by
            rw [B.offspringPointProcess_def, Measure.sum_apply _ (measurableSet_singleton 0)]
            have hfn0 : (fun c : ℕ ↦
                ({k' | B.birthDelay [] a k' ω < ⊤ ∧ B.childType [] a k' ω = b}.indicator
                  (fun k' ↦ Measure.dirac (B.birthDelay [] a k' ω).toReal) c) {0}) =
                fun _ ↦ (0 : ℝ≥0∞) := funext fun c ↦ by
              rw [Set.indicator_apply]
              by_cases hc : c ∈ {k' | B.birthDelay [] a k' ω < ⊤ ∧ B.childType [] a k' ω = b}
              · simp only [hc, ↓reduceIte]
                simp only [Set.mem_ofPred_eq] at hc
                have h1 : (B.birthDelay [] a c ω).toReal = 1 := by
                  have hbd : errataDelay a c (ω.2 []) < ⊤ := by
                    rw [← errataProcess_birthDelay [] a c ω]; exact hc.1
                  rw [errataProcess_birthDelay [] a c ω]
                  dsimp [errataDelay] at hbd ⊢
                  cases hbool : ω.2 []
                  · simp [hbool] at hbd
                  · simp only [hbool, ↓reduceIte] at hbd ⊢
                    by_cases hlt : c < 4
                    · simp [hlt]
                    · simp [hlt] at hbd
                simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)), h1]
              · simp only [hc, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply]
            rw [hfn0, tsum_zero]
          have hI : (B.offspringPointProcess [] a b ω).restrict (Set.Ioi (0 : ℝ)) =
              (B.offspringPointProcess [] a b ω).restrict (Set.Ici (0 : ℝ)) := by
            refine Measure.restrict_congr_set ?_
            rw [ae_eq_set]
            have h1 : Set.Ioi (0 : ℝ) \ Set.Ici (0 : ℝ) = ∅ := by ext x; simp
            have h2 : Set.Ici (0 : ℝ) \ Set.Ioi (0 : ℝ) = {0} := by ext x; simp
            simp [h1, h2, h0]
          change ∫ s, _ ∂((B.offspringPointProcess [] a b ω).restrict (Set.Ioi 0)) =
            ∫ s, _ ∂((B.offspringPointProcess [] a b ω).restrict (Set.Ici 0))
          rw [hI]
        rw [hIoi, ← B.reprodZ_def, hinnov]
        ext r j
        simp [B.reprodY_def, Matrix.mul_sub]
      · intro u hu
        have h1 : 1 ≤ B.birthTime u ω := hpos_birth u ω hu
        by_cases hfam : u ∈ B.familyTree ω
        · have hmem : ω ∈ {ω' | u ∈ B.familyTree ω'} := hfam
          have hfin : B.birthTime u ω < ⊤ := B.mem_familyTree_iff.mp hfam
          have htoReal : 1 ≤ (B.birthTime u ω).toReal := by
            simpa using ENNReal.toReal_mono hfin.ne h1
          have hneg : ¬ (0 : ℝ) ≤ 0 - (B.birthTime u ω).toReal := by linarith
          rw [Set.indicator_of_mem hmem, B.characteristicPhi_def]
          simp only [hneg, ↓reduceIte, Matrix.mul_zero]
        · have hnot : ω ∉ {ω' | u ∈ B.familyTree ω'} := hfam
          rw [Set.indicator_of_notMem hnot]
    rw [hmart0]
    exact hneq_innov ω
  exact ⟨hLaw, hpos_birth, hA1, hA2, hdom_α, hdet0, hA3, hk1, hint_innov, hint_stack,
    hneq_innov, hneq_mart⟩

end Papers.arxiv_2507_21887
