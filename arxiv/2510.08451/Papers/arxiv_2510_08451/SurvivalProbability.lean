module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Nelson, Joel Rajakumar, Michael J.
   Gullans, "Non-Clifford Gates are Required for Long-Term Memory", arXiv:2510.08451,
   https://arxiv.org/abs/2510.08451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Event
public import Papers.arxiv_2510_08451.Circuit

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction to Pauli Path Survival Probability (Lemma 3.1) and Weight Decay (Fact 3.3)

This file formalizes Sections 3.1–3.2 of Nelson–Rajakumar–Gullans, *Non-Clifford Gates are Required
for Long-Term Memory* (`arXiv:2510.08451`).

## Main results

* `Papers.arxiv_2510_08451.survival_probability_reduction`: **Lemma 3.1**
  (`lemma:survival_probability`, `main.tex:400-423`):
  $$\|\Phi(\rho) - \Phi(\sigma)\|_1 \le 2 \Pr_b\bigl(\exists s \in \hat{\mathsf{P}}_n \setminus
  \{\mathbb{I}\} : \Phi_b^\dagger(s) \propto s' \in \hat{\mathsf{P}}_n \setminus \{\mathbb{I}\}
  \bigr).$$
* `Papers.arxiv_2510_08451.prob_sampledAdjoint_ne_zero`: exact survival probability formula
  $\Pr_b(\Phi_b^\dagger(s) \neq 0) = (1 - \gamma)^{\sum_{i=0}^{d-1} |s_i|}$ (or `0` if killed
  noiselessly).
* `Papers.arxiv_2510_08451.survival_prob_le_of_mem_weightSet` and
  `survival_prob_le_of_mem_weightGeSet`: **Fact 3.3** (`main.tex:436-439`):
  for all $s \in S_w(\Phi^\dagger, G)$ (or $S_{\ge w}$), $\Pr_b(\Phi_b^\dagger(s) \neq 0) \le
  (1 - \gamma)^{w d}$.
-/

public section

namespace Papers.arxiv_2510_08451

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF

/-! ### Lemma 3.1: Reduction to Pauli path survival probability -/

/-- If $\Phi_b(\rho) \neq \Phi_b(\sigma)$ for two density matrices $\rho, \sigma$, then some
non-identity phaseless Pauli $s \in \hat{\mathsf{P}}_n \setminus \{\mathbb{I}\}$ is mapped by
$\Phi_b^\dagger$ to a nonzero multiple of a non-identity phaseless Pauli (`main.tex:409-422`). -/
theorem exists_nonIdentity_of_sampledChannel_ne {n d : ℕ}
    (C : NoisyCliffordResetCircuit n d) (b : Fin d → Fin n → Bool)
    {ρ σ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hne : C.sampledChannel b ρ ≠ C.sampledChannel b σ) :
    ∃ s : PhaselessPauli n, s ≠ 1 ∧
      IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) := by
  have hex : ∃ s : PhaselessPauli n,
      (C.sampledChannel b ρ * s.toMatrix).trace ≠ (C.sampledChannel b σ * s.toMatrix).trace := by
    by_contra hall
    push Not at hall
    exact hne ((eq_iff_forall_trace_mul_pauli _ _).mpr hall)
  obtain ⟨s, hs⟩ := hex
  have hadj := C.isChannelAdjoint_sampledChannel b
  have htr_eq : ∀ τ : Matrix (QubitBasis n) (QubitBasis n) ℂ,
      (C.sampledChannel b τ * s.toMatrix).trace =
        ((C.sampledAdjoint b s.toMatrix)ᴴ * τ).trace := by
    intro τ
    conv_lhs => rw [trace_mul_comm, ← s.isHermitian_toMatrix.eq]
    exact hadj.trace_eq s.toMatrix τ
  rw [htr_eq ρ, htr_eq σ] at hs
  have hs1 : s ≠ 1 := by
    rintro rfl
    rw [PhaselessPauli.toMatrix_one, C.sampledAdjoint_one b, conjTranspose_one,
      Matrix.one_mul, Matrix.one_mul, hρ.trace_eq_one, hσ.trace_eq_one] at hs
    exact hs rfl
  refine ⟨s, hs1, ?_⟩
  rw [C.isNonIdentityPauliMultiple_sampledAdjoint_iff b s]
  rw [C.sampledAdjoint_pauliMatrix b s] at hs
  cases hp : C.sampledPauliAdjoint b s with
  | none =>
    rw [hp] at hs
    simp at hs
  | some s' =>
    rw [hp] at hs
    dsimp only at hs
    have hs'1 : s' ≠ 1 := by
      rintro rfl
      simp only [PhaselessPauli.toMatrix_one, conjTranspose_smul, conjTranspose_one,
        Matrix.smul_mul, Matrix.one_mul, trace_smul, hρ.trace_eq_one, hσ.trace_eq_one] at hs
      exact hs rfl
    exact ⟨s', hs'1, rfl⟩

/-- **Lemma 3.1** (`lemma:survival_probability`, `main.tex:400-423`):
for any $d$-layer noisy Clifford-reset circuit $\Phi$ on $n$ qubits with depolarizing noise rate
$\gamma \in [0, 1]$ and any two input density matrices $\rho, \sigma$,
$$\|\Phi(\rho) - \Phi(\sigma)\|_1 \le 2 \Pr_b\bigl(\exists s \in \hat{\mathsf{P}}_n \setminus
\{\mathbb{I}\} : \Phi_b^\dagger(s) \propto s' \in \hat{\mathsf{P}}_n \setminus \{\mathbb{I}\}
\bigr).$$ -/
theorem survival_probability_reduction {n d : ℕ}
    (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1)
    {ρ σ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (C.circuitChannel (γ : ℝ) ρ - C.circuitChannel (γ : ℝ) σ).traceNorm ≤
      2 * ((circuitNoisePMF n d γ).toOuterMeasure
        { b | ∃ s : PhaselessPauli n, s ≠ 1 ∧
          IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) }).toReal := by
  classical
  let E : Set (Fin d → Fin n → Bool) :=
    { b | ∃ s : PhaselessPauli n, s ≠ 1 ∧
      IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) }
  have htd : traceDistance (C.circuitChannel (γ : ℝ) ρ) (C.circuitChannel (γ : ℝ) σ) ≤
      ∑ b : Fin d → Fin n → Bool,
        (circuitNoisePMF n d γ b).toReal *
          traceDistance (C.sampledChannel b ρ) (C.sampledChannel b σ) := by
    rw [C.circuitChannel_eq_expect_sampledChannel γ ρ,
      C.circuitChannel_eq_expect_sampledChannel γ σ]
    exact traceDistance_sum_smul_le Finset.univ (fun b ↦ (circuitNoisePMF n d γ b).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (fun b ↦ C.sampledChannel b ρ)
      (fun b ↦ C.sampledChannel b σ)
  have htd_le : traceDistance (C.circuitChannel (γ : ℝ) ρ) (C.circuitChannel (γ : ℝ) σ) ≤
      ((circuitNoisePMF n d γ).toOuterMeasure E).toReal := by
    rw [toOuterMeasure_apply_toReal]
    refine htd.trans (Finset.sum_le_sum fun b _ ↦ ?_)
    by_cases heq : C.sampledChannel b ρ = C.sampledChannel b σ
    · rw [heq, traceDistance_self, mul_zero]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    · have hbE : b ∈ E := exists_nonIdentity_of_sampledChannel_ne C b hρ hσ heq
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbE)]
      have hle1 : traceDistance (C.sampledChannel b ρ) (C.sampledChannel b σ) ≤ 1 :=
        traceDistance_le_one (C.isDensityMatrix_sampledChannel b hρ)
          (C.isDensityMatrix_sampledChannel b hσ)
      calc (circuitNoisePMF n d γ b).toReal *
            traceDistance (C.sampledChannel b ρ) (C.sampledChannel b σ)
          ≤ (circuitNoisePMF n d γ b).toReal * 1 :=
            mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
        _ = (circuitNoisePMF n d γ b).toReal := mul_one _
  unfold traceDistance at htd_le
  linarith

/-! ### Exact single-Pauli survival probability and Fact 3.3 -/

/-- Exact survival probability of a single phaseless Pauli `s` under $\Phi_b^\dagger$:
equals `0` if `s` is killed noiselessly, and `(1 - γ) ^ C.totalAdjointWeight s` otherwise. -/
theorem prob_sampledAdjoint_ne_zero {n d : ℕ}
    (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1) (s : PhaselessPauli n) :
    ((circuitNoisePMF n d γ).toOuterMeasure
      { b | C.sampledAdjoint b s.toMatrix ≠ 0 }).toReal =
      if C.noiselessAdjointFinal s = none then 0
      else (1 - (γ : ℝ)) ^ C.totalAdjointWeight s := by
  classical
  have hev : { b : Fin d → Fin n → Bool | C.sampledAdjoint b s.toMatrix ≠ 0 } =
      { b : Fin d → Fin n → Bool | C.sampledPauliAdjoint b s ≠ none } := by
    ext b
    exact C.sampledAdjoint_pauliMatrix_ne_zero_iff b s
  rw [hev]
  cases hfin : C.noiselessAdjointFinal s with
  | none =>
    simp only [ite_true]
    have hempty : { b : Fin d → Fin n → Bool | C.sampledPauliAdjoint b s ≠ none } = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rw [C.sampledPauliAdjoint_eq_ite b s, hfin]
      split_ifs <;> rfl
    rw [hempty, toOuterMeasure_apply_toReal]
    simp
  | some y =>
    simp only [reduceCtorEq, ite_false]
    let supp : Fin d → Finset (Fin n) := fun k ↦
      (C.noiselessAdjointState (Fin.rev k) s).elim ∅ PhaselessPauli.support
    have hstate : ∀ k : Fin d, ∃ p : PhaselessPauli n,
        C.noiselessAdjointState (Fin.rev k) s = some p := fun k ↦
      C.exists_noiselessAdjointState_of_final_eq_some hfin (Fin.rev k)
    have hmem_iff : ∀ b : Fin d → Fin n → Bool,
        C.sampledPauliAdjoint b s ≠ none ↔ ∀ k : Fin d, ∀ q ∈ supp k, b k q = false := by
      intro b
      rw [C.sampledPauliAdjoint_eq_ite b s, hfin]
      constructor
      · intro hne k q hq
        have hcond : ∀ i : Fin d, ∀ p : PhaselessPauli n,
            C.noiselessAdjointState i s = some p → ∀ q ∈ p.support, b (Fin.rev i) q = false := by
          by_contra hc
          rw [ite_eq_right (fun h ↦ absurd h hc)] at hne
          exact hne rfl
        obtain ⟨p, hp⟩ := hstate k
        have hqp : q ∈ p.support := by simpa [supp, hp] using hq
        simpa [Fin.rev_rev] using hcond (Fin.rev k) p hp q hqp
      · intro hall
        have hcond : ∀ i : Fin d, ∀ p : PhaselessPauli n,
            C.noiselessAdjointState i s = some p → ∀ q ∈ p.support, b (Fin.rev i) q = false := by
          intro i p hp q hq
          have hqs : q ∈ supp (Fin.rev i) := by
            simp [supp, Fin.rev_rev, hp, hq]
          exact hall (Fin.rev i) q hqs
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        exact Option.some_ne_none y
    rw [toOuterMeasure_apply_toReal]
    trans (∑ b : Fin d → Fin n → Bool,
      ∏ k : Fin d,
        if ∀ q ∈ supp k, b k q = false then (layerNoisePMF n γ (b k)).toReal else 0)
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hall : ∀ k : Fin d, ∀ q ∈ supp k, b k q = false
      · have hmem : b ∈ { b | C.sampledPauliAdjoint b s ≠ none } := (hmem_iff b).mpr hall
        rw [ite_eq_left_of_eq_true _ _ (eq_true hmem), circuitNoisePMF_apply_toReal]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hall k))]
      · have hnot : b ∉ { b | C.sampledPauliAdjoint b s ≠ none } :=
          fun h ↦ hall ((hmem_iff b).mp h)
        rw [ite_eq_right (fun hc ↦ absurd hc hnot)]
        push Not at hall
        rcases hall with ⟨k₀, q₀, hq₀, hb₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
        rw [ite_eq_right]
        intro hk
        exact hb₀ (hk q₀ hq₀)
    rw [← Fintype.prod_sum (fun k e ↦
      if ∀ q ∈ supp k, e q = false then (layerNoisePMF n γ e).toReal else 0)]
    have hlayer : ∀ k : Fin d,
        (∑ e : Fin n → Bool,
            if ∀ q ∈ supp k, e q = false then (layerNoisePMF n γ e).toReal else 0) =
          (1 - (γ : ℝ)) ^ (supp k).card := by
      intro k
      have hterm : ∀ e : Fin n → Bool,
          (if ∀ q ∈ supp k, e q = false then (layerNoisePMF n γ e).toReal else 0) =
            ∏ q : Fin n,
              if q ∈ supp k ∧ e q = true then (0 : ℝ)
              else if e q = true then (γ : ℝ) else 1 - (γ : ℝ) := by
        intro e
        by_cases hall : ∀ q ∈ supp k, e q = false
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hall), layerNoisePMF_apply_toReal]
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          have hnot : ¬ (q ∈ supp k ∧ e q = true) := by
            rintro ⟨hq, het⟩
            rw [hall q hq] at het
            exact Bool.false_ne_true het
          rw [ite_eq_right (fun hc ↦ absurd hc hnot)]
        · rw [ite_eq_right (fun hc ↦ absurd hc hall)]
          push Not at hall
          rcases hall with ⟨q₀, hq₀, he₀⟩
          have het : e q₀ = true := by cases h : e q₀ <;> simp_all
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hq₀, het⟩)]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun q b ↦
        if q ∈ supp k ∧ b = true then (0 : ℝ)
        else if b = true then (γ : ℝ) else 1 - (γ : ℝ))]
      have hq_sum : ∀ q : Fin n,
          (∑ b : Bool,
              if q ∈ supp k ∧ b = true then (0 : ℝ)
              else if b = true then (γ : ℝ) else 1 - (γ : ℝ)) =
            if q ∈ supp k then 1 - (γ : ℝ) else 1 := by
        intro q
        rw [Fintype.sum_bool]
        by_cases hq : q ∈ supp k
        · simp [hq]
        · simp only [hq, false_and, Bool.false_eq_true, ite_false, ite_true]
          ring
      simp_rw [hq_sum, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilt : (Finset.univ.filter fun q : Fin n ↦ q ∈ supp k) = supp k := by
        ext q; simp
      rw [hfilt]
    simp_rw [hlayer, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [C.totalAdjointWeight_eq_sum s]
    refine Fintype.sum_equiv Fin.revPerm (fun k ↦ (supp k).card)
      (fun i ↦ C.adjointStepWeight i s) fun k ↦ ?_
    obtain ⟨p, hp⟩ := hstate k
    rw [Fin.revPerm_apply, C.adjointStepWeight_of_some k.rev hp]
    simp [supp, hp, PhaselessPauli.weight_eq_card_support]

/-- Upper bound on the symbolic Pauli survival probability in terms of `C.totalAdjointWeight s`. -/
theorem prob_sampledPauliAdjoint_ne_none_le {n d : ℕ}
    (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1) (s : PhaselessPauli n) :
    ((circuitNoisePMF n d γ).toOuterMeasure
      { b | C.sampledPauliAdjoint b s ≠ none }).toReal ≤
      (1 - (γ : ℝ)) ^ C.totalAdjointWeight s := by
  have hev : { b : Fin d → Fin n → Bool | C.sampledPauliAdjoint b s ≠ none } =
      { b : Fin d → Fin n → Bool | C.sampledAdjoint b s.toMatrix ≠ 0 } := by
    ext b
    exact (C.sampledAdjoint_pauliMatrix_ne_zero_iff b s).symm
  rw [hev, prob_sampledAdjoint_ne_zero C γ s]
  split_ifs
  · exact pow_nonneg (sub_nonneg.mpr γ.2.2) _
  · exact le_rfl

/-- **Fact 3.3** (generalized to $S_{\ge w}$, `main.tex:436-439`):
for every $s \in S_{\ge w}(\Phi^\dagger, G)$ of a depth-$d$ circuit,
$\Pr_b(\Phi_b^\dagger(s) \neq 0) \le (1 - \gamma)^{w d}$. -/
theorem survival_prob_le_of_mem_weightGeSet {n d w : ℕ}
    (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1)
    (G : Finset (PhaselessPauli n)) {s : PhaselessPauli n}
    (hs : s ∈ C.weightGeSet G w) :
    ((circuitNoisePMF n d γ).toOuterMeasure
      { b | C.sampledAdjoint b s.toMatrix ≠ 0 }).toReal ≤
      (1 - (γ : ℝ)) ^ (w * d) := by
  have hw : w ≤ C.minAdjointWeight s := ((C.mem_weightGeSet_iff G w s).mp hs).2
  have htot : w * d ≤ C.totalAdjointWeight s := C.mul_depth_le_totalAdjointWeight hw
  have h1 : ((circuitNoisePMF n d γ).toOuterMeasure
      { b | C.sampledAdjoint b s.toMatrix ≠ 0 }).toReal ≤
      (1 - (γ : ℝ)) ^ C.totalAdjointWeight s := by
    have hev : { b : Fin d → Fin n → Bool | C.sampledAdjoint b s.toMatrix ≠ 0 } =
        { b : Fin d → Fin n → Bool | C.sampledPauliAdjoint b s ≠ none } := by
      ext b; exact C.sampledAdjoint_pauliMatrix_ne_zero_iff b s
    rw [hev]
    exact prob_sampledPauliAdjoint_ne_none_le C γ s
  have hle : (1 - (γ : ℝ)) ^ C.totalAdjointWeight s ≤ (1 - (γ : ℝ)) ^ (w * d) :=
    pow_le_pow_of_le_one (sub_nonneg.mpr γ.2.2) (by linarith [γ.2.1]) htot
  exact h1.trans hle

/-- **Fact 3.3** (`main.tex:436-438`):
for every $s \in S_w(\Phi^\dagger, G)$ of a depth-$d$ circuit,
$\Pr_b(\Phi_b^\dagger(s) \neq 0) \le (1 - \gamma)^{w d}$. -/
theorem survival_prob_le_of_mem_weightSet {n d w : ℕ}
    (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1)
    (G : Finset (PhaselessPauli n)) {s : PhaselessPauli n}
    (hs : s ∈ C.weightSet G w) :
    ((circuitNoisePMF n d γ).toOuterMeasure
      { b | C.sampledAdjoint b s.toMatrix ≠ 0 }).toReal ≤
      (1 - (γ : ℝ)) ^ (w * d) :=
  survival_prob_le_of_mem_weightGeSet C γ G (C.weightSet_subset_weightGeSet G w hs)

end Papers.arxiv_2510_08451
