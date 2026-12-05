module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15025.BellDistinguisher

import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure

/-!
# Computationally Locked Entanglement (`arXiv:2504.15025`, §5.3)

This module formalizes Section 5.3 of `arXiv:2504.15025`:
* `fidelity_pureState_sub_le_traceDistance`: pure-state fidelity continuity via Holevo–Helstrom.
* Definition `def:CLE` (`ComputationallyLockedEntanglement`, `main.tex:763–775`).
* Repaired **Lemma 5.7** (`cle_distillable_without_key_le`,
  `cle_distillable_without_key_le_of_negligible`, `main.tex:781–787`) and repaired
  **Corollary 5.8** (`cle_separable_no_distillation_without_key`,
  `cle_separable_no_distillation_without_key_of_negligible`, `main.tex:789–792`).
* Case-1 counterexample (`cle_unrestricted_eps_counterexample`) showing that under unrestricted
  `ε : ℕ → [0, 1]` (specifically `ε = 1/2`), Lemma 5.7 and Corollary 5.8 fail literally on the
  separable state `|00⟩⟨00|`.
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum Cslib.Crypto Turing.MultiTapeTM Filter
open scoped MatrixOrder ComplexOrder Kronecker NNReal Topology

section ComputationallyLockedEntanglement

/-! ### Holevo–Helstrom fidelity continuity, Definition `def:CLE`, Lemma 5.7, and Corollary 5.8 -/

private theorem polynomiallyBounded_eval (q : Polynomial ℕ) :
    Cslib.PolynomiallyBounded (fun n => q.eval n) := by
  rw [Cslib.polynomiallyBounded_iff_le]
  refine ⟨∑ i ∈ q.support, q.coeff i, q.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  have hle : i ≤ q.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) hle)

/-- Pure-state fidelity continuity from Holevo–Helstrom: for any density matrices `ρ, σ` and pure
state `|ψ⟩⟨ψ|` (`‖ψ‖ = 1`), `F(ρ, |ψ⟩⟨ψ|) - F(σ, |ψ⟩⟨ψ|) ≤ Δ(ρ, σ)`. -/
theorem fidelity_pureState_sub_le_traceDistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    fidelity ρ (pureState ψ) - fidelity σ (pureState ψ) ≤ traceDistance ρ σ := by
  let P := pureState ψ
  have hP_psd : P.PosSemidef := posSemidef_pureState ψ
  have h1sub : (1 - P).PosSemidef := by
    have hP2 : P * P = P := pureState_mul_self_of_norm_eq_one ψ hψ
    have hHerm : (1 - P).IsHermitian := isHermitian_one.sub hP_psd.isHermitian
    have hsq : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [hHerm.eq, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
      abel
    rw [← hsq]
    exact posSemidef_conjTranspose_mul_self (1 - P)
  let M : POVM Bool ι :=
    { effect := fun b => if b then 1 - P else P
      posSemidef := fun b => by cases b <;> simpa using ‹_›
      sum_effect := by simp }
  have hhh := holevo_helstrom_upper M hρ hσ
  have hprob0 : M.densityProb ρ false = fidelity ρ P := by
    rw [fidelity_pureState_right hρ.posSemidef hψ]
    change (P * ρ).trace.re = (ρ * P).trace.re
    rw [Matrix.trace_mul_comm]
  have hprob1 : M.densityProb σ true = 1 - fidelity σ P := by
    rw [fidelity_pureState_right hσ.posSemidef hψ]
    change ((1 - P) * σ).trace.re = 1 - (σ * P).trace.re
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hσ.trace_eq_one,
      Complex.one_re, Matrix.trace_mul_comm P σ]
  rw [hprob0, hprob1] at hhh
  linarith

/-- **Computationally locked entanglement** (Definition `def:CLE`, `main.tex:763–775`):
a keyed efficiently generated family of `2 n(λ)`-qubit bipartite states `{ψ_{AB}^{k(λ)}}` with high
uniform computational distillable entanglement `Ê_D^ε({k, ψ^k}) ≥ d(λ)` that is computationally
indistinguishable (under any polynomial number of copies `m(λ)` and non-uniform QPT distinguishers
with quantum advice) from a family `{ϕ_{AB}^{k'(λ)}}` of low uniform computational entanglement cost
`Ê_C^ε({k', ϕ^{k'}}) ≤ c(λ)` where `c(λ) < d(λ)`. -/
structure ComputationallyLockedEntanglement where
  /-- Key length `κ(λ)` of the high-entangled ensemble `{ψ_{AB}^{k(λ)}}`. -/
  κ : ℕ → ℕ
  /-- Key length `κ'(λ)` of the low-entangled ensemble `{ϕ_{AB}^{k'(λ)}}`. -/
  κ' : ℕ → ℕ
  /-- Number of qubits per party `n(λ)` (total `2 n(λ)` qubits). -/
  n : ℕ → ℕ
  hpoly_n : ∃ p : Polynomial ℕ, ∀ lam, n lam ≤ p.eval lam
  /-- Fidelity error parameter `ε(λ) ∈ [0, 1]`. -/
  ε : ℕ → ℝ
  hε_nonneg : ∀ lam, 0 ≤ ε lam
  hε_le_one : ∀ lam, ε lam ≤ 1
  /-- Upper bound `c(λ)` on uniform computational entanglement cost of `{ϕ^{k'}}`. -/
  c : ℕ → ℕ
  /-- Lower bound `d(λ) > c(λ)` on uniform computational distillable entanglement of `{ψ^k}`. -/
  d : ℕ → ℕ
  hcd : ∀ lam, c lam < d lam
  /-- Uniform QPT generator preparing `{ψ_{AB}^{k(λ)}}`. -/
  gen : KeyedQPTStateGenerator κ
  hout : gen.outQubits = fun lam => n lam + n lam
  /-- Low-entanglement bipartite state ensemble `{ϕ_{AB}^{k'(λ)}}`. -/
  ϕ : ∀ lam : ℕ, (Fin (κ' lam) → Bool) →
    Matrix ((Fin (n lam) → Bool) × (Fin (n lam) → Bool))
      ((Fin (n lam) → Bool) × (Fin (n lam) → Bool)) ℂ
  ϕ_isDensity : ∀ lam k', IsDensityMatrix (ϕ lam k')
  cost_low : UniformCompOneShotEntanglementCostLe κ' n n ε ϕ c
  distill_high : UniformCompOneShotDistillableEntanglementGe κ n n ε
    (fun lam k => unflattenBipartite (n lam) (n lam)
      (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout lam)) (Equiv.refl Bool))
        (Equiv.arrowCongr (finCongr (congrFun hout lam)) (Equiv.refl Bool))
        (gen.outputState lam k))) d
  comp_ind : ∀ (m : Polynomial ℕ)
      (D : NonUniformQPTDistinguisher (fun lam => m.eval lam * (n lam + n lam))),
    Negligible fun lam =>
      Real.toNNReal |ensembleAcceptProb D lam (fun k =>
          flatKroneckerPower (Matrix.reindex
            (Equiv.arrowCongr (finCongr (congrFun hout lam)) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun hout lam)) (Equiv.refl Bool))
            (gen.outputState lam k)) (m.eval lam)) -
        ensembleAcceptProb D lam (fun k' =>
          flatKroneckerPower (flattenBipartite (n lam) (n lam) (ϕ lam k')) (m.eval lam))|

/-- The bipartite state `ψ_{AB}^{k(λ)}` generated by `L.gen`. -/
@[expose] noncomputable def ComputationallyLockedEntanglement.state
    (L : ComputationallyLockedEntanglement) (lam : ℕ) (k : Fin (L.κ lam) → Bool) :
    Matrix ((Fin (L.n lam) → Bool) × (Fin (L.n lam) → Bool))
      ((Fin (L.n lam) → Bool) × (Fin (L.n lam) → Bool)) ℂ :=
  unflattenBipartite (L.n lam) (L.n lam)
    (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
      (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
      (L.gen.outputState lam k))

theorem ComputationallyLockedEntanglement.isDensityMatrix_state
    (L : ComputationallyLockedEntanglement) (lam : ℕ) (k : Fin (L.κ lam) → Bool) :
    IsDensityMatrix (L.state lam k) :=
  isDensityMatrix_unflattenBipartite
    (isDensityMatrix_reindex _ (L.gen.isDensityMatrix_outputState lam k))

private theorem acceptProb_castInput_oneCopy {inQ : ℕ → ℕ}
    (D₀ : NonUniformQPTDistinguisher inQ) (lam : ℕ)
    (σ : Matrix (Fin (inQ lam) → Bool) (Fin (inQ lam) → Bool) ℂ) :
    have hdim : ∀ l, inQ l = (Polynomial.C 1).eval l * inQ l := fun l => by simp
    (D₀.castInput hdim).acceptProb lam (flatKroneckerPower σ ((Polynomial.C 1).eval lam)) =
      D₀.acceptProb lam σ := by
  intro hdim
  have hcast := D₀.acceptProb_castInput hdim lam σ
  rw [← hcast]
  congr 1
  ext x y
  rw [flatKroneckerPower_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.arrowCongr_symm, Equiv.refl_symm]
  have hi0 : ∀ i : Fin ((Polynomial.C 1).eval lam), i = ⟨0, by simp⟩ := fun i =>
    Fin.ext (by have := i.2; simp at this; omega)
  rw [Finset.prod_eq_single ⟨0, by simp⟩ (fun i _ hne => absurd (hi0 i) hne)
    (fun hm => absurd (Finset.mem_univ _) hm)]
  have harg : ∀ z : Fin ((Polynomial.C 1).eval lam * inQ lam) → Bool,
      (flatPowerEquiv ((Polynomial.C 1).eval lam) (inQ lam)).symm z ⟨0, by simp⟩ =
        z ∘ finCongr (hdim lam) := by
    intro z; funext i
    rw [flatPowerEquiv_symm_apply]
    simp only [Function.comp_apply, finCongr_apply, finProdFinEquiv, Equiv.coe_fn_mk]
    exact congrArg z (Fin.ext (by simp))
  rw [harg x, harg y]
  rfl

/-- **Repaired Lemma 5.7** (`main.tex:781–787`): for any computationally locked entanglement family
`L` with inverse-polynomial gap `1 / 2 - ε(λ) - √(ε(λ)) ≥ 1 / poly(λ)` eventually, no efficient
key-free LOCC family can distill `d'(λ) > c(λ)` EPR pairs from `{ψ^k}` with error `ε(λ)`. -/
theorem cle_distillable_without_key_le (L : ComputationallyLockedEntanglement)
    (d' : ℕ → ℕ) (hcd' : ∀ᶠ lam in Filter.atTop, L.c lam < d' lam)
    (hgap : ∃ q : Polynomial ℕ, (∀ lam, 0 < q.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, ((q.eval lam : ℕ) : ℝ)⁻¹ ≤ 1 / 2 - L.ε lam - Real.sqrt (L.ε lam)) :
    ¬ KeyFreeCompOneShotDistillableEntanglementGe L.κ L.n L.n L.ε L.state d' := by
  rintro ⟨Γ, hΓ⟩
  obtain ⟨Γc, hΓc⟩ := L.cost_low
  obtain ⟨q, hq_pos, hq_ev⟩ := hgap
  let D₀ : NonUniformQPTDistinguisher (fun lam => L.n lam + L.n lam) :=
    loccBellDistinguisher L.hpoly_n Γ
  have hdim : ∀ lam, L.n lam + L.n lam = (Polynomial.C 1).eval lam * (L.n lam + L.n lam) :=
    fun lam => by simp
  let D : NonUniformQPTDistinguisher (fun lam => (Polynomial.C 1).eval lam * (L.n lam + L.n lam)) :=
    D₀.castInput hdim
  have hneg := L.comp_ind (Polynomial.C 1) D
  have hD_one : ∀ lam (σ : Matrix (Fin (L.n lam + L.n lam) → Bool)
        (Fin (L.n lam + L.n lam) → Bool) ℂ),
      D.acceptProb lam (flatKroneckerPower σ ((Polynomial.C 1).eval lam)) =
        D₀.acceptProb lam σ := fun lam σ => acceptProb_castInput_oneCopy D₀ lam σ
  have hev_diff : ∀ᶠ lam in Filter.atTop,
      ((q.eval lam : ℕ) : ℝ)⁻¹ ≤
        |ensembleAcceptProb D lam (fun k =>
            flatKroneckerPower (Matrix.reindex
              (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
              (L.gen.outputState lam k)) ((Polynomial.C 1).eval lam)) -
          ensembleAcceptProb D lam (fun k' =>
            flatKroneckerPower (flattenBipartite (L.n lam) (L.n lam) (L.ϕ lam k'))
              ((Polynomial.C 1).eval lam))| := by
    filter_upwards [Filter.eventually_ge_atTop 1, hcd', hq_ev] with lam hlam hcd_lam hq_lam
    have hψ_acc : ∀ k : Fin (L.κ lam) → Bool,
        1 - L.ε lam ≤ D.acceptProb lam (flatKroneckerPower (Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
          (L.gen.outputState lam k)) ((Polynomial.C 1).eval lam)) := by
      intro k
      rw [hD_one]
      have hflat : Matrix.reindex
            (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
            (L.gen.outputState lam k) =
          flattenBipartite (L.n lam) (L.n lam) (L.state lam k) :=
        (flattenBipartite_unflattenBipartite _).symm
      rw [hflat, loccBellDistinguisher_acceptProb L.hpoly_n Γ lam (L.isDensityMatrix_state lam k)]
      linarith [hΓ lam hlam k]
    have hϕ_acc : ∀ k' : Fin (L.κ' lam) → Bool,
        D.acceptProb lam (flatKroneckerPower (flattenBipartite (L.n lam) (L.n lam) (L.ϕ lam k'))
          ((Polynomial.C 1).eval lam)) ≤ 1 / 2 + Real.sqrt (L.ε lam) := by
      intro k'
      rw [hD_one, loccBellDistinguisher_acceptProb L.hpoly_n Γ lam (L.ϕ_isDensity lam k')]
      let τ := (Γc.circuits lam).apply (keyedInputState k' (eprState (L.c lam)))
      have hτ_dens : IsDensityMatrix τ := by
        dsimp only [τ]
        rw [LOCCCircuit.apply_eq_toLOCCMap]
        exact (Γc.circuits lam).toLOCCMap.isDensityMatrix_apply
          (isDensityMatrix_keyedInputState k' (isDensityMatrix_eprState (L.c lam)))
      have hΓϕ_dens : IsDensityMatrix ((Γ.circuits lam).apply (L.ϕ lam k')) := by
        rw [LOCCCircuit.apply_eq_toLOCCMap]
        exact (Γ.circuits lam).toLOCCMap.isDensityMatrix_apply (L.ϕ_isDensity lam k')
      have hΓτ_dens : IsDensityMatrix ((Γ.circuits lam).apply τ) := by
        rw [LOCCCircuit.apply_eq_toLOCCMap]
        exact (Γ.circuits lam).toLOCCMap.isDensityMatrix_apply hτ_dens
      have hF_diff : fidelity ((Γ.circuits lam).apply (L.ϕ lam k')) (eprState (d' lam)) -
          fidelity ((Γ.circuits lam).apply τ) (eprState (d' lam)) ≤
          traceDistance ((Γ.circuits lam).apply (L.ϕ lam k')) ((Γ.circuits lam).apply τ) := by
        rw [eprState_eq]
        exact fidelity_pureState_sub_le_traceDistance hΓϕ_dens hΓτ_dens norm_maxEntangled
      have hdp : traceDistance ((Γ.circuits lam).apply (L.ϕ lam k')) ((Γ.circuits lam).apply τ) ≤
          traceDistance (L.ϕ lam k') τ := by
        rw [LOCCCircuit.apply_eq_toLOCCMap, LOCCCircuit.apply_eq_toLOCCMap]
        exact (Γ.circuits lam).toLOCCMap.traceDistance_apply_le (L.ϕ lam k') τ
      have hfvg : traceDistance (L.ϕ lam k') τ ≤ Real.sqrt (L.ε lam) := by
        refine (traceDistance_le_sqrt_one_sub_fidelity (L.ϕ_isDensity lam k') hτ_dens).trans ?_
        exact Real.sqrt_le_sqrt (hΓc lam hlam k')
      have hΓτ_half : fidelity ((Γ.circuits lam).apply τ) (eprState (d' lam)) ≤ 1 / 2 := by
        let M : LOCCMap (Fin (L.c lam) → Bool) (Fin (L.c lam) → Bool)
            (Fin (d' lam) → Bool) (Fin (d' lam) → Bool) :=
          (Γ.circuits lam).toLOCCMap.comp
            ((Γc.circuits lam).toLOCCMap.comp (loccMap_attachKey k'))
        have hMeq : M.apply (eprState (L.c lam)) = (Γ.circuits lam).apply τ := by
          simp only [M, τ, LOCCMap.comp_apply, loccMap_attachKey_apply,
            LOCCCircuit.apply_eq_toLOCCMap]
        rw [← hMeq, eprState_eq, eprState_eq]
        exact M.fidelity_epr_apply_le_half hcd_lam
      linarith
    have hens_ψ : 1 - L.ε lam ≤ ensembleAcceptProb D lam (fun k =>
        flatKroneckerPower (Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
          (L.gen.outputState lam k)) ((Polynomial.C 1).eval lam)) := by
      rw [ensembleAcceptProb_eq]
      have hsum : (2 : ℝ) ^ L.κ lam * (1 - L.ε lam) ≤
          ∑ k : Fin (L.κ lam) → Bool, D.acceptProb lam (flatKroneckerPower (Matrix.reindex
            (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
            (L.gen.outputState lam k)) ((Polynomial.C 1).eval lam)) := by
        calc
          (2 : ℝ) ^ L.κ lam * (1 - L.ε lam) = ∑ _k : Fin (L.κ lam) → Bool, (1 - L.ε lam) := by
            simp [Finset.sum_const]; ring
          _ ≤ _ := Finset.sum_le_sum fun k _ => hψ_acc k
      have hpos : (0 : ℝ) < (2 : ℝ) ^ L.κ lam := by positivity
      calc
        1 - L.ε lam = ((2 : ℝ) ^ L.κ lam)⁻¹ * ((2 : ℝ) ^ L.κ lam * (1 - L.ε lam)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    have hens_ϕ : ensembleAcceptProb D lam (fun k' =>
        flatKroneckerPower (flattenBipartite (L.n lam) (L.n lam) (L.ϕ lam k'))
          ((Polynomial.C 1).eval lam)) ≤ 1 / 2 + Real.sqrt (L.ε lam) := by
      rw [ensembleAcceptProb_eq]
      have hsum : ∑ k' : Fin (L.κ' lam) → Bool, D.acceptProb lam
            (flatKroneckerPower (flattenBipartite (L.n lam) (L.n lam) (L.ϕ lam k'))
              ((Polynomial.C 1).eval lam)) ≤
          (2 : ℝ) ^ L.κ' lam * (1 / 2 + Real.sqrt (L.ε lam)) := by
        calc
          _ ≤ ∑ _k' : Fin (L.κ' lam) → Bool, (1 / 2 + Real.sqrt (L.ε lam)) :=
            Finset.sum_le_sum fun k' _ => hϕ_acc k'
          _ = (2 : ℝ) ^ L.κ' lam * (1 / 2 + Real.sqrt (L.ε lam)) := by
            simp [Finset.sum_const]; ring
      have hpos : (0 : ℝ) < (2 : ℝ) ^ L.κ' lam := by positivity
      calc
        _ ≤ ((2 : ℝ) ^ L.κ' lam)⁻¹ * ((2 : ℝ) ^ L.κ' lam * (1 / 2 + Real.sqrt (L.ε lam))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 / 2 + Real.sqrt (L.ε lam) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    have hdiff : 1 / 2 - L.ε lam - Real.sqrt (L.ε lam) ≤
        ensembleAcceptProb D lam (fun k =>
          flatKroneckerPower (Matrix.reindex
            (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
            (L.gen.outputState lam k)) ((Polynomial.C 1).eval lam)) -
        ensembleAcceptProb D lam (fun k' =>
          flatKroneckerPower (flattenBipartite (L.n lam) (L.n lam) (L.ϕ lam k'))
            ((Polynomial.C 1).eval lam)) := by linarith
    exact hq_lam.trans (hdiff.trans (le_abs_self _))
  refine not_negligible_of_frequently_inv_le
    (PolynomiallyBoundedNNReal.natCast (polynomiallyBounded_eval q)) ?_ hneg
  refine hev_diff.frequently.mono fun lam hlam => ⟨Nat.cast_pos.mpr (hq_pos lam), ?_⟩
  rw [← NNReal.coe_le_coe]
  simp only [Real.coe_toNNReal _ (abs_nonneg _), NNReal.coe_inv, NNReal.coe_natCast]
  exact hlam

/-- Corollary of repaired Lemma 5.7 when `ε` is negligible (e.g., `ε(λ) = negl(λ)`): since
`ε(λ) + √(ε(λ)) → 0`, `1 / 2 - ε(λ) - √(ε(λ)) ≥ 1 / 4` eventually. -/
theorem cle_distillable_without_key_le_of_negligible (L : ComputationallyLockedEntanglement)
    (d' : ℕ → ℕ) (hcd' : ∀ᶠ lam in Filter.atTop, L.c lam < d' lam)
    (hε_neg : Negligible fun lam => Real.toNNReal (L.ε lam)) :
    ¬ KeyFreeCompOneShotDistillableEntanglementGe L.κ L.n L.n L.ε L.state d' := by
  refine cle_distillable_without_key_le L d' hcd' ⟨Polynomial.C 16, fun _ => by norm_num, ?_⟩
  have h16_ev : ∀ᶠ lam in Filter.atTop, L.ε lam < (1 / 16 : ℝ) := by
    have hlt := (hε_neg 0).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 16))
    refine hlt.mono fun lam hlam => ?_
    simp only [pow_zero, one_mul] at hlam
    have hcoe := NNReal.coe_lt_coe.mpr hlam
    rw [Real.coe_toNNReal _ (L.hε_nonneg lam)] at hcoe
    simpa using hcoe
  refine h16_ev.mono fun lam hlam => ?_
  have hsqrt : Real.sqrt (L.ε lam) < 1 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  simp only [Polynomial.eval_C, Nat.cast_ofNat]
  linarith

/-- **Repaired Corollary 5.8** (`main.tex:789–792`): when the low-entangled family `{ϕ^{k'}}` in a
computationally locked entanglement pair consists of separable states and `1 / 2 - ε(λ) ≥ 1 / poly`
eventually, no non-zero number of EPR pairs (`1 ≤ d'(λ)`) can be distilled without the key. -/
theorem cle_separable_no_distillation_without_key (L : ComputationallyLockedEntanglement)
    (hsep : ∀ lam k', IsSeparable (L.ϕ lam k'))
    (d' : ℕ → ℕ) (hd'_pos : ∀ᶠ lam in Filter.atTop, 1 ≤ d' lam)
    (hgap : ∃ q : Polynomial ℕ, (∀ lam, 0 < q.eval lam) ∧
      ∀ᶠ lam in Filter.atTop, ((q.eval lam : ℕ) : ℝ)⁻¹ ≤ 1 / 2 - L.ε lam) :
    ¬ KeyFreeCompOneShotDistillableEntanglementGe L.κ L.n L.n L.ε L.state d' := by
  rintro ⟨Γ, hΓ⟩
  obtain ⟨q, hq_pos, hq_ev⟩ := hgap
  let D₀ : NonUniformQPTDistinguisher (fun lam => L.n lam + L.n lam) :=
    loccBellDistinguisher L.hpoly_n Γ
  have hdim : ∀ lam, L.n lam + L.n lam = (Polynomial.C 1).eval lam * (L.n lam + L.n lam) :=
    fun lam => by simp
  let D : NonUniformQPTDistinguisher (fun lam => (Polynomial.C 1).eval lam * (L.n lam + L.n lam)) :=
    D₀.castInput hdim
  have hneg := L.comp_ind (Polynomial.C 1) D
  have hD_one : ∀ lam (σ : Matrix (Fin (L.n lam + L.n lam) → Bool)
        (Fin (L.n lam + L.n lam) → Bool) ℂ),
      D.acceptProb lam (flatKroneckerPower σ ((Polynomial.C 1).eval lam)) =
        D₀.acceptProb lam σ := fun lam σ => acceptProb_castInput_oneCopy D₀ lam σ
  have hev_diff : ∀ᶠ lam in Filter.atTop,
      ((q.eval lam : ℕ) : ℝ)⁻¹ ≤
        |ensembleAcceptProb D lam (fun k =>
            flatKroneckerPower (Matrix.reindex
              (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
              (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
              (L.gen.outputState lam k)) ((Polynomial.C 1).eval lam)) -
          ensembleAcceptProb D lam (fun k' =>
            flatKroneckerPower (flattenBipartite (L.n lam) (L.n lam) (L.ϕ lam k'))
              ((Polynomial.C 1).eval lam))| := by
    filter_upwards [Filter.eventually_ge_atTop 1, hd'_pos, hq_ev] with lam hlam hd_lam hq_lam
    have hψ_acc : ∀ k : Fin (L.κ lam) → Bool,
        1 - L.ε lam ≤ D.acceptProb lam (flatKroneckerPower (Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
          (L.gen.outputState lam k)) ((Polynomial.C 1).eval lam)) := by
      intro k
      rw [hD_one]
      have hflat : Matrix.reindex
            (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
            (L.gen.outputState lam k) =
          flattenBipartite (L.n lam) (L.n lam) (L.state lam k) :=
        (flattenBipartite_unflattenBipartite _).symm
      rw [hflat, loccBellDistinguisher_acceptProb L.hpoly_n Γ lam (L.isDensityMatrix_state lam k)]
      linarith [hΓ lam hlam k]
    have hϕ_acc : ∀ k' : Fin (L.κ' lam) → Bool,
        D.acceptProb lam (flatKroneckerPower (flattenBipartite (L.n lam) (L.n lam) (L.ϕ lam k'))
          ((Polynomial.C 1).eval lam)) ≤ 1 / 2 := by
      intro k'
      rw [hD_one, loccBellDistinguisher_acceptProb L.hpoly_n Γ lam (L.ϕ_isDensity lam k')]
      have hsep_out : IsSeparable ((Γ.circuits lam).apply (L.ϕ lam k')) := by
        rw [LOCCCircuit.apply_eq_toLOCCMap]
        exact (Γ.circuits lam).toLOCCMap.isSeparable_apply (hsep lam k')
      have hdens_out : IsDensityMatrix ((Γ.circuits lam).apply (L.ϕ lam k')) := by
        rw [LOCCCircuit.apply_eq_toLOCCMap]
        exact (Γ.circuits lam).toLOCCMap.isDensityMatrix_apply (L.ϕ_isDensity lam k')
      rw [eprState_eq, fidelity_pureState_right hdens_out.posSemidef norm_maxEntangled]
      refine (trace_mul_pureState_maxEntangled_le_of_isSeparable hsep_out).trans ?_
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat]
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ d' lam := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd_lam
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hpow
    have hens_ψ : 1 - L.ε lam ≤ ensembleAcceptProb D lam (fun k =>
        flatKroneckerPower (Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
          (L.gen.outputState lam k)) ((Polynomial.C 1).eval lam)) := by
      rw [ensembleAcceptProb_eq]
      have hsum : (2 : ℝ) ^ L.κ lam * (1 - L.ε lam) ≤
          ∑ k : Fin (L.κ lam) → Bool, D.acceptProb lam (flatKroneckerPower (Matrix.reindex
            (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
            (L.gen.outputState lam k)) ((Polynomial.C 1).eval lam)) := by
        calc
          (2 : ℝ) ^ L.κ lam * (1 - L.ε lam) = ∑ _k : Fin (L.κ lam) → Bool, (1 - L.ε lam) := by
            simp [Finset.sum_const]; ring
          _ ≤ _ := Finset.sum_le_sum fun k _ => hψ_acc k
      have hpos : (0 : ℝ) < (2 : ℝ) ^ L.κ lam := by positivity
      calc
        1 - L.ε lam = ((2 : ℝ) ^ L.κ lam)⁻¹ * ((2 : ℝ) ^ L.κ lam * (1 - L.ε lam)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    have hens_ϕ : ensembleAcceptProb D lam (fun k' =>
        flatKroneckerPower (flattenBipartite (L.n lam) (L.n lam) (L.ϕ lam k'))
          ((Polynomial.C 1).eval lam)) ≤ 1 / 2 := by
      rw [ensembleAcceptProb_eq]
      have hsum : ∑ k' : Fin (L.κ' lam) → Bool, D.acceptProb lam
            (flatKroneckerPower (flattenBipartite (L.n lam) (L.n lam) (L.ϕ lam k'))
              ((Polynomial.C 1).eval lam)) ≤
          (2 : ℝ) ^ L.κ' lam * (1 / 2) := by
        calc
          _ ≤ ∑ _k' : Fin (L.κ' lam) → Bool, (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun k' _ => hϕ_acc k'
          _ = (2 : ℝ) ^ L.κ' lam * (1 / 2) := by simp [Finset.sum_const]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ L.κ' lam := by positivity
      calc
        _ ≤ ((2 : ℝ) ^ L.κ' lam)⁻¹ * ((2 : ℝ) ^ L.κ' lam * (1 / 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    have hdiff : 1 / 2 - L.ε lam ≤
        ensembleAcceptProb D lam (fun k =>
          flatKroneckerPower (Matrix.reindex
            (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun L.hout lam)) (Equiv.refl Bool))
            (L.gen.outputState lam k)) ((Polynomial.C 1).eval lam)) -
        ensembleAcceptProb D lam (fun k' =>
          flatKroneckerPower (flattenBipartite (L.n lam) (L.n lam) (L.ϕ lam k'))
            ((Polynomial.C 1).eval lam)) := by linarith
    exact hq_lam.trans (hdiff.trans (le_abs_self _))
  refine not_negligible_of_frequently_inv_le
    (PolynomiallyBoundedNNReal.natCast (polynomiallyBounded_eval q)) ?_ hneg
  refine hev_diff.frequently.mono fun lam hlam => ⟨Nat.cast_pos.mpr (hq_pos lam), ?_⟩
  rw [← NNReal.coe_le_coe]
  simp only [Real.coe_toNNReal _ (abs_nonneg _), NNReal.coe_inv, NNReal.coe_natCast]
  exact hlam

/-- Corollary of repaired Corollary 5.8 when `ε` is negligible. -/
theorem cle_separable_no_distillation_without_key_of_negligible
    (L : ComputationallyLockedEntanglement)
    (hsep : ∀ lam k', IsSeparable (L.ϕ lam k'))
    (d' : ℕ → ℕ) (hd'_pos : ∀ᶠ lam in Filter.atTop, 1 ≤ d' lam)
    (hε_neg : Negligible fun lam => Real.toNNReal (L.ε lam)) :
    ¬ KeyFreeCompOneShotDistillableEntanglementGe L.κ L.n L.n L.ε L.state d' := by
  refine cle_separable_no_distillation_without_key L hsep d' hd'_pos
    ⟨Polynomial.C 4, fun _ => by norm_num, ?_⟩
  have hlt := (hε_neg 0).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 4))
  refine hlt.mono fun lam hlam => ?_
  simp only [pow_zero, one_mul] at hlam
  have hcoe : L.ε lam < (1 / 4 : ℝ) := by
    have hc := NNReal.coe_lt_coe.mpr hlam
    rw [Real.coe_toNNReal _ (L.hε_nonneg lam)] at hc
    simpa using hc
  simp only [Polynomial.eval_C, Nat.cast_ofNat]
  linarith

/-! ### Case-1 counterexamples to unrestricted `ε ∈ [0, 1]` in Lemma 5.7 and Corollary 5.8 -/

/-- The trivial 0-round LOCC circuit that leaves `m` input qubits per party untouched (using `0`
communication and `0` ancillas). -/
private def loccIdCircuit (m : ℕ) : LOCCCircuit m m m m where
  tA := 0
  tB := 0
  c := 0
  rounds := 0
  houtA := le_rfl
  houtB := le_rfl
  gatesA := fun i => i.elim0
  gatesB := fun i => i.elim0
  wfA := fun i => i.elim0
  wfB := fun i => i.elim0

private theorem loccIdCircuit_apply (m : ℕ)
    (ρ : Matrix ((Fin m → Bool) × (Fin m → Bool)) ((Fin m → Bool) × (Fin m → Bool)) ℂ) :
    (loccIdCircuit m).apply ρ = ρ := by
  have hpt := (loccIdCircuit m).deferred_partialTrace_eq_apply ρ
  rw [← hpt]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [Cslib.Quantum.partialTraceRight_apply]
  have hdef : (loccIdCircuit m).deferredGates = [] := rfl
  let tr₀ : (loccIdCircuit m).TrashState :=
    (fun i => absurd i.2 (by dsimp [loccIdCircuit]; omega),
     fun j => absurd j.2 (by dsimp [loccIdCircuit]; omega),
     fun c => c.elim0, fun r => r.elim0)
  have htriv : ∀ tr : (loccIdCircuit m).TrashState, tr = tr₀ := by
    rintro ⟨aT, bT, cT, rT⟩
    refine Prod.ext (funext fun i => absurd i.2 (by dsimp [loccIdCircuit]; omega))
      (Prod.ext (funext fun j => absurd j.2 (by dsimp [loccIdCircuit]; omega))
        (Prod.ext (funext fun c => c.elim0) (funext fun r => r.elim0)))
  rw [Finset.sum_eq_single tr₀ (fun x _ hne => absurd (htriv x) hne)
    (fun hm => absurd (Finset.mem_univ _) hm)]
  simp only [hdef, Circuit.ofCodes_nil, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, Matrix.reindex_apply, Matrix.submatrix_apply,
    LOCCCircuit.padInputState_apply]
  have hvac : ∀ (x : Fin (loccIdCircuit m).deferredWidth → Bool)
      (w : Fin (loccIdCircuit m).deferredWidth), m + m ≤ (w : ℕ) → x w = false := by
    intro x w hw
    have : (loccIdCircuit m).deferredWidth = m + m := by
      rw [LOCCCircuit.deferredWidth_eq]; dsimp [loccIdCircuit]
    omega
  rw [ite_eq_left ⟨hvac _, hvac _⟩]
  have hrt : ∀ (a b : Fin m → Bool),
      (fun i : Fin m => (loccIdCircuit m).deferredOutputEquiv.symm ((a, b), tr₀)
          ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; dsimp [loccIdCircuit]; omega⟩) = a ∧
      (fun j : Fin m => (loccIdCircuit m).deferredOutputEquiv.symm ((a, b), tr₀)
          ⟨m + j, by rw [LOCCCircuit.deferredWidth_eq]; dsimp [loccIdCircuit]; omega⟩) = b := by
    intro a b
    have h := (loccIdCircuit m).deferredOutputEquiv.apply_symm_apply ((a, b), tr₀)
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · have hi := congrFun (congrArg (fun q => q.1.1) h) i
      change (loccIdCircuit m).deferredOutputEquiv.symm ((a, b), tr₀)
        ⟨(loccIdCircuit m).aliceWireFn i, _⟩ = a i at hi
      have hidx : (⟨(loccIdCircuit m).aliceWireFn i,
          by rw [LOCCCircuit.aliceWireFn_eq, LOCCCircuit.deferredWidth_eq]; dsimp [loccIdCircuit];
             split_ifs <;> omega⟩ : Fin (loccIdCircuit m).deferredWidth) =
          ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; dsimp [loccIdCircuit]; omega⟩ := by
        apply Fin.ext; dsimp only; rw [LOCCCircuit.aliceWireFn_eq]; simp [i.2]
      rw [← hidx]; exact hi
    · have hj := congrFun (congrArg (fun q => q.1.2) h) j
      change (loccIdCircuit m).deferredOutputEquiv.symm ((a, b), tr₀)
        ⟨(loccIdCircuit m).bobWireFn j, _⟩ = b j at hj
      have hidx : (⟨(loccIdCircuit m).bobWireFn j,
          by rw [LOCCCircuit.bobWireFn_eq, LOCCCircuit.deferredWidth_eq]; dsimp [loccIdCircuit];
             split_ifs <;> omega⟩ : Fin (loccIdCircuit m).deferredWidth) =
          ⟨m + j, by rw [LOCCCircuit.deferredWidth_eq]; dsimp [loccIdCircuit]; omega⟩ := by
        apply Fin.ext; dsimp only; rw [LOCCCircuit.bobWireFn_eq]; simp [j.2]
      rw [← hidx]; exact hj
  rw [(hrt a₁ b₁).1, (hrt a₁ b₁).2, (hrt a₂ b₂).1, (hrt a₂ b₂).2]

/-- The 0-round LOCC circuit that discards `0` input qubits and outputs `|00⟩⟨00|` using 1 local
ancilla qubit per party. -/
private def loccPrepZeroCircuit : LOCCCircuit 0 0 1 1 where
  tA := 1
  tB := 1
  c := 0
  rounds := 0
  houtA := le_rfl
  houtB := le_rfl
  gatesA := fun i => i.elim0
  gatesB := fun i => i.elim0
  wfA := fun i => i.elim0
  wfB := fun i => i.elim0

private theorem loccPrepZeroCircuit_apply :
    loccPrepZeroCircuit.apply (keyedInputState (fun i : Fin 0 => i.elim0) (eprState 0)) =
      pureState (ket (fun _ : Fin 1 => false)) ⊗ₖ pureState (ket (fun _ : Fin 1 => false)) := by
  have hpt := loccPrepZeroCircuit.deferred_partialTrace_eq_apply
    (keyedInputState (fun i : Fin 0 => i.elim0) (eprState 0))
  rw [← hpt]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [Cslib.Quantum.partialTraceRight_apply]
  have hdef : loccPrepZeroCircuit.deferredGates = [] := rfl
  let tr₀ : loccPrepZeroCircuit.TrashState :=
    (fun i => i.elim0, fun j => j.elim0, fun c => c.elim0, fun r => r.elim0)
  have htriv : ∀ tr : loccPrepZeroCircuit.TrashState, tr = tr₀ := by
    rintro ⟨aT, bT, cT, rT⟩
    exact Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun j => j.elim0)
      (Prod.ext (funext fun c => c.elim0) (funext fun r => r.elim0)))
  rw [Finset.sum_eq_single tr₀ (fun x _ hne => absurd (htriv x) hne)
    (fun hm => absurd (Finset.mem_univ _) hm)]
  simp only [hdef, Circuit.ofCodes_nil, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, Matrix.reindex_apply, Matrix.submatrix_apply,
    LOCCCircuit.padInputState_apply, kroneckerMap_apply, pureState_apply, ket_apply]
  have hzero_iff : ∀ a b : Fin 1 → Bool,
      (∀ w : Fin loccPrepZeroCircuit.deferredWidth, 0 + 0 ≤ (w : ℕ) →
        loccPrepZeroCircuit.deferredOutputEquiv.symm ((a, b), tr₀) w = false) ↔
        a = (fun _ => false) ∧ b = (fun _ => false) := by
    intro a b
    have hrt := loccPrepZeroCircuit.deferredOutputEquiv.apply_symm_apply ((a, b), tr₀)
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun j => ?_⟩
      · have hi := congrFun (congrArg (fun q => q.1.1) hrt) i
        change loccPrepZeroCircuit.deferredOutputEquiv.symm ((a, b), tr₀) _ = a i at hi
        rw [← hi]; exact h _ (Nat.zero_le _)
      · have hj := congrFun (congrArg (fun q => q.1.2) hrt) j
        change loccPrepZeroCircuit.deferredOutputEquiv.symm ((a, b), tr₀) _ = b j at hj
        rw [← hj]; exact h _ (Nat.zero_le _)
    · rintro ⟨rfl, rfl⟩ w _
      have hw : (w : ℕ) < 2 := w.2
      fin_cases w <;> rfl
  have htriv0 : ∀ (u v : (Fin 0 → Bool) × (Fin 0 → Bool)), u = v := fun ⟨u1, u2⟩ ⟨v1, v2⟩ =>
    Prod.ext (funext fun i => i.elim0) (funext fun j => j.elim0)
  have h1_val : ∀ (u v : (Fin 0 → Bool) × (Fin 0 → Bool)),
      keyedInputState (fun i : Fin 0 => i.elim0) (eprState 0) u v = 1 := by
    intro u v
    have htr := (isDensityMatrix_keyedInputState (fun i : Fin 0 => i.elim0)
      (isDensityMatrix_eprState 0)).trace_eq_one
    rw [Matrix.trace, Finset.sum_eq_single u (fun x _ hne => absurd (htriv0 x u) hne)
      (fun hm => absurd (Finset.mem_univ _) hm)] at htr
    rw [htriv0 v u]
    exact htr
  by_cases h1 : a₁ = (fun _ => false) ∧ b₁ = (fun _ => false)
  · by_cases h2 : a₂ = (fun _ => false) ∧ b₂ = (fun _ => false)
    · rw [ite_eq_left ⟨(hzero_iff a₁ b₁).mpr h1, (hzero_iff a₂ b₂).mpr h2⟩, h1_val,
        ite_eq_left h1.1, ite_eq_left h2.1, ite_eq_left h1.2, ite_eq_left h2.2]
      simp
    · rw [ite_eq_right (fun h => h2 ((hzero_iff a₂ b₂).mp h.2))]
      by_cases ha2 : a₂ = fun _ => false
      · have hb2 : b₂ ≠ fun _ => false := fun hb => h2 ⟨ha2, hb⟩
        simp [hb2]
      · simp [ha2]
  · rw [ite_eq_right (fun h => h1 ((hzero_iff a₁ b₁).mp h.1))]
    by_cases ha1 : a₁ = fun _ => false
    · have hb1 : b₁ ≠ fun _ => false := fun hb => h1 ⟨ha1, hb⟩
      simp [hb1]
    · simp [ha1]

/-- **Case-1 counterexample to literal Lemma 5.7 & Corollary 5.8 (`main.tex:781–792`)**:
under unrestricted `ε : ℕ → [0, 1]` (specifically `ε = 1/2`), the separable product state
`|00⟩⟨00|` satisfies every condition of Definition `def:CLE` (with `c = 0 < d = 1`, `ϕ = ψ`
separable), yet key-free identity LOCC distills `d' = 1 > c` EPR pair with error
`1 - F(|00⟩⟨00|, Φ⁺) = 1/2 ≤ ε`. -/
theorem cle_unrestricted_eps_counterexample :
    ∃ (L : ComputationallyLockedEntanglement),
      (∀ lam k', IsSeparable (L.ϕ lam k')) ∧
      KeyFreeCompOneShotDistillableEntanglementGe L.κ L.n L.n L.ε L.state L.d := by
  let zeroPair : Matrix ((Fin 1 → Bool) × (Fin 1 → Bool))
      ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ :=
    pureState (ket (fun _ : Fin 1 => false)) ⊗ₖ pureState (ket (fun _ : Fin 1 => false))
  have hzero_dens : IsDensityMatrix zeroPair :=
    isDensityMatrix_kronecker (isDensityMatrix_pureState (by simp))
      (isDensityMatrix_pureState (by simp))
  have hzero_sep : IsSeparable zeroPair :=
    isSeparable_kronecker (isDensityMatrix_pureState (by simp))
      (isDensityMatrix_pureState (by simp))
  let gen0 : KeyedQPTStateGenerator (fun _ => 0) :=
    { outQubits := fun _ => 1 + 1
      ancQubits := fun _ => 0
      gates := fun _ _ => []
      computable_out := ComputableInPolyTime.const 2
      computable_anc := ComputableInPolyTime.const 0
      computable_gates := by
        have heq : (fun p : ℕ × List Bool =>
            if h : p.2.length = 0 then ([] : List GateCode) else []) = fun _ => [] := by
          funext p; split_ifs <;> rfl
        rw [heq]
        exact ComputableInPolyTime.const []
      wf := fun _ _ _ hg => by cases hg }
  have hgen0_out : ∀ lam (k : Fin 0 → Bool),
      unflattenBipartite 1 1 (Matrix.reindex
        (Equiv.arrowCongr (finCongr (rfl : gen0.outQubits lam = 1 + 1)) (Equiv.refl Bool))
        (Equiv.arrowCongr (finCongr (rfl : gen0.outQubits lam = 1 + 1)) (Equiv.refl Bool))
        (gen0.outputState lam k)) = zeroPair := by
    intro lam k
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [unflattenBipartite_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.arrowCongr_symm, Equiv.refl_symm,
      finCongr_refl, zeroPair, kroneckerMap_apply, pureState_apply, ket_apply]
    change gen0.outputState lam k (bitAppend a₁ b₁) (bitAppend a₂ b₂) = _
    rw [gen0.outputState_apply]
    let r₀ : Fin 0 → Bool := fun i => i.elim0
    rw [Finset.sum_eq_single r₀ (fun r _ hne => absurd (funext fun i => i.elim0) hne)
      (fun hm => absurd (Finset.mem_univ _) hm)]
    rw [gen0.pureVec_apply, gen0.pureVec_apply]
    have hg0 : gen0.gates lam k = [] := rfl
    simp only [hg0, Circuit.ofCodes_nil, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
    have hba_zero : ∀ a b : Fin 1 → Bool,
        bitAppend (bitAppend a b) r₀ = (fun _ => false) ↔
          a = (fun _ => false) ∧ b = (fun _ => false) := by
      intro a b
      constructor
      · intro h
        refine ⟨funext fun i => ?_, funext fun j => ?_⟩
        · have hi := congrFun h ⟨0, by omega⟩
          have hi0 : i = 0 := Subsingleton.elim i 0
          subst hi0; simpa [bitAppend_apply] using hi
        · have hj := congrFun h ⟨1, by omega⟩
          have hj0 : j = 0 := Subsingleton.elim j 0
          subst hj0; simpa [bitAppend_apply] using hj
      · rintro ⟨rfl, rfl⟩
        funext i
        have hi : (i : ℕ) < 1 + 1 := i.2
        simp only [bitAppend_apply, hi, ↓reduceDIte]
        split_ifs <;> rfl
    by_cases h1 : a₁ = (fun _ => false) ∧ b₁ = (fun _ => false)
    · by_cases h2 : a₂ = (fun _ => false) ∧ b₂ = (fun _ => false)
      · rw [ite_eq_left ((hba_zero a₁ b₁).mpr h1), ite_eq_left ((hba_zero a₂ b₂).mpr h2),
          ite_eq_left h1.1, ite_eq_left h2.1, ite_eq_left h1.2, ite_eq_left h2.2]; simp
      · rw [ite_eq_right (mt (hba_zero a₂ b₂).mp h2), star_zero, mul_zero]
        by_cases ha2 : a₂ = fun _ => false
        · have hb2 : b₂ ≠ fun _ => false := fun hb => h2 ⟨ha2, hb⟩; simp [hb2]
        · simp [ha2]
    · rw [ite_eq_right (mt (hba_zero a₁ b₁).mp h1), zero_mul]
      by_cases ha1 : a₁ = fun _ => false
      · have hb1 : b₁ ≠ fun _ => false := fun hb => h1 ⟨ha1, hb⟩; simp [hb1]
      · simp [ha1]
  have hfid_half : fidelity zeroPair (eprState 1) = 1 / 2 := by
    rw [eprState_eq, fidelity_pureState_right hzero_dens.posSemidef norm_maxEntangled, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, zeroPair, kroneckerMap_apply, pureState_apply,
      ket_apply, maxEntangled_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
    · rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
      · rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
        · rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
          · simp only [↓reduceIte, mul_one, star_one, one_mul, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, pow_one, Nat.cast_ofNat, Complex.star_def, Complex.conj_ofReal,
              ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_inv]
            rw [Real.mul_self_sqrt (by norm_num)]
            norm_num
          · intro b₂ _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a₂ _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b₁ _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a₁ _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let L : ComputationallyLockedEntanglement :=
    { κ := fun _ => 0
      κ' := fun _ => 0
      n := fun _ => 1
      hpoly_n := ⟨Polynomial.C 1, fun _ => by simp⟩
      ε := fun _ => 1 / 2
      hε_nonneg := fun _ => by norm_num
      hε_le_one := fun _ => by norm_num
      c := fun _ => 0
      d := fun _ => 1
      hcd := fun _ => by omega
      gen := gen0
      hout := rfl
      ϕ := fun _ _ => zeroPair
      ϕ_isDensity := fun _ _ => hzero_dens
      cost_low := by
        refine ⟨⟨fun _ => loccPrepZeroCircuit, ⟨Polynomial.C 2, fun _ => by
          rw [LOCCCircuit.gateCount_eq]; simp [loccPrepZeroCircuit]⟩⟩, fun lam _ k' => ?_⟩
        have hk : k' = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
        subst hk
        rw [loccPrepZeroCircuit_apply, fidelity_self hzero_dens]
        norm_num
      distill_high := by
        refine ⟨⟨fun _ => loccIdCircuit 1, ⟨Polynomial.C 0, fun _ => by
          rw [LOCCCircuit.gateCount_eq]; simp [loccIdCircuit]⟩⟩, fun lam _ k => ?_⟩
        dsimp only
        rw [hgen0_out lam k]
        have hkey : keyedInputState k zeroPair = zeroPair := by
          rw [keyedInputState_zero_key]
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          simp [Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [hkey, loccIdCircuit_apply, hfid_half]
        norm_num
      comp_ind := fun m D => by
        have hzero_fun : (fun lam => Real.toNNReal |ensembleAcceptProb (κ := fun _ => 0) D lam
              (fun k => flatKroneckerPower (Matrix.reindex
                (Equiv.arrowCongr (finCongr (rfl : gen0.outQubits lam = 1 + 1)) (Equiv.refl Bool))
                (Equiv.arrowCongr (finCongr (rfl : gen0.outQubits lam = 1 + 1)) (Equiv.refl Bool))
                (gen0.outputState lam k)) (m.eval lam)) -
            ensembleAcceptProb (κ := fun _ => 0) D lam (fun _k' =>
              flatKroneckerPower (flattenBipartite 1 1 zeroPair) (m.eval lam))|) =
            fun _ => 0 := by
          funext lam
          have heq_st : ∀ k : Fin 0 → Bool,
              Matrix.reindex
                (Equiv.arrowCongr (finCongr (rfl : gen0.outQubits lam = 1 + 1)) (Equiv.refl Bool))
                (Equiv.arrowCongr (finCongr (rfl : gen0.outQubits lam = 1 + 1)) (Equiv.refl Bool))
                (gen0.outputState lam k) = flattenBipartite 1 1 zeroPair := fun k => by
            rw [← hgen0_out lam k, flattenBipartite_unflattenBipartite]
          simp only [heq_st, sub_self, abs_zero, Real.toNNReal_zero]
        rw [hzero_fun]
        exact negligible_zero }
  refine ⟨L, fun _ _ => hzero_sep, ?_⟩
  refine ⟨⟨fun _ => loccIdCircuit 1, ⟨Polynomial.C 0, fun _ => by
    rw [LOCCCircuit.gateCount_eq]; simp [loccIdCircuit]⟩⟩, fun lam _ k => ?_⟩
  dsimp only [L, ComputationallyLockedEntanglement.state]
  rw [hgen0_out lam k, loccIdCircuit_apply, hfid_half]
  norm_num

end ComputationallyLockedEntanglement

end Papers.arxiv_2504_15025
