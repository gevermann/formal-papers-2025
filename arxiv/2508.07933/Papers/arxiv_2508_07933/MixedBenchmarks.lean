module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaditya Rudra, Maria Anastasia Jivulescu,
   "Calculating the Projective Norm of higher-order tensors using a gradient descent algorithm",
   arXiv:2508.07933, https://arxiv.org/abs/2508.07933. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2508_07933.NuclearRank
public import Papers.arxiv_2508_07933.PureBenchmarks
public import Papers.arxiv_2508_07933.QuantumSeparability

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Analytical Mixed-State Benchmarks (Section 4.2) and Non-Vacuity Witnesses

This module proves the analytical mixed-state benchmarks in Section 4.2 (`main.tex:653-738`) of
Aaditya Rudra and Maria Anastasia Jivulescu, *"Calculating the Projective Norm of higher-order
tensors using a gradient descent algorithm"* (`arXiv:2508.07933`), together with non-degenerate
joint witnesses for the main definitions and theorems across the package:

* Pure W-state density matrix `|W⟩⟨W|` (`fig:rho-W-state`): `‖|W⟩⟨W|‖_{(S_1)^{⊗_π}} = 9/4`.
* Separable 3-qubit pure-state density matrix (`fig:rho-separable-pure-state`):
  `‖|ψ⟩⟨ψ|‖_{(S_1)^{⊗_π}} = 1`.
* `3 ⊗ 3` Horodecki–DPS04 family `ρ_α` (`main.tex:680-683`, `fig:mixed-state-alpha-norm-eg-1`):
  valid density matrix for `0 ≤ α ≤ 5`, separable iff `2 ≤ α ≤ 3`, and
  `‖ρ_α‖_{(S_1)^{⊗_π}} = 1 ↔ 2 ≤ α ≤ 3` (strictly `> 1` for `α ∈ [0, 2) ∪ (3, 5]`).
* `4 ⊗ 4` DPS04 family `ρ_α` (`main.tex:695-705`, `fig:mixed-state-alpha-norm-eg-2`):
  valid density matrix, entangled, and `‖ρ_α‖_{(S_1)^{⊗_π}} > 1` for all `α ≥ 0`.
* `3 ⊗ 3` ZZZG08 noisy bound-entangled family `ρ(a, p)` (`main.tex:717-736`,
  `fig:mixed-state-rho-a-p`): valid density matrix for `0 < a < 1`, `0 ≤ p ≤ 1`, and separable
  with projective norm `1` at `p = 0`.
-/

public section

open scoped TensorProduct InnerProductSpace Matrix ComplexOrder
open Set

namespace Papers.arxiv_2508_07933

section PureDensityBenchmarks

/-- **Pure W-state density matrix projective norm (`fig:rho-W-state`, `main.tex:657, 662`)**:
`‖|W⟩⟨W|‖_{(S_1)^{⊗_π}} = 9/4`. -/
theorem schattenOneProjectiveNorm_pureW :
    schattenOneProjectiveNorm
      (Cslib.Quantum.pureState (hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (wTensor ℂ))) =
        9 / 4 := by
  rw [schattenOneProjectiveNorm_pureState, projectiveNorm_wTensor_complex]
  norm_num

/-- A concrete separable 3-qubit pure state
(`fig:rho-separable-pure-state`, `main.tex:657, 670`). -/
noncomputable def separableThreeQubit : ⨂[ℂ] _ : Fin 3, EuclideanSpace ℂ (Fin 2) :=
  basisTprod ![0, 1, 0]

/-- The density matrix of a separable 3-qubit pure state has Schatten-1 projective norm `1`. -/
theorem schattenOneProjectiveNorm_separableThreeQubit :
    schattenOneProjectiveNorm
      (Cslib.Quantum.pureState (hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) separableThreeQubit)) =
        1 := by
  rw [schattenOneProjectiveNorm_pureState, separableThreeQubit, projectiveNorm_basisTprod, one_pow]

end PureDensityBenchmarks

section BipartiteWitnessTools

/-- Finite sum of positive semidefinite complex matrices is positive semidefinite. -/
private theorem psd_finset_sum {α β : Type*} {s : Finset β} {f : β → Matrix α α ℂ}
    (hf : ∀ b ∈ s, (f b).PosSemidef) : (∑ b ∈ s, f b).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Computational basis vector `|i, j⟩` in `EuclideanSpace ℂ (Fin 2 → Fin d)`. -/
noncomputable def bipKet {d : ℕ} (a b : Fin d) : EuclideanSpace ℂ (Fin 2 → Fin d) :=
  EuclideanSpace.single ![a, b] (1 : ℂ)

@[simp]
theorem bipKet_apply {d : ℕ} (a b : Fin d) (p : Fin 2 → Fin d) :
    (bipKet a b).ofLp p = if p = ![a, b] then 1 else 0 := by
  simp [bipKet, EuclideanSpace.single, PiLp.single_apply]

@[simp]
theorem norm_bipKet {d : ℕ} (a b : Fin d) : ‖bipKet a b‖ = 1 := by
  simp [bipKet, PiLp.norm_single]

/-- Product-ket decomposition of any bipartite separable mixed state. -/
private theorem IsSeparableMixed.exists_bipartite_pure_decomp {d : ℕ}
    {ρ : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ} (hρ : IsSeparableMixed ρ) :
    ∃ (r : ℕ) (μ : Fin r → ℝ) (u v : Fin r → EuclideanSpace ℂ (Fin d)),
      (∀ k, 0 ≤ μ k) ∧
      ρ = ∑ k : Fin r, (μ k : ℂ) •
        Cslib.Quantum.pureState
          (hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin d) (⨂ₜ[ℂ] i : Fin 2, ![u k, v k] i)) := by
  classical
  obtain ⟨m, p, σ, hp0, _, hσ, rfl⟩ := hρ
  have hfactor : ∀ (k : Fin m) (i : Fin 2), ∃ (c : Fin d → ℝ) (e : Fin d →
    EuclideanSpace ℂ (Fin d)),
      (∀ j, 0 ≤ c j) ∧ σ k i = ∑ j, (c j : ℂ) • Cslib.Quantum.pureState (e j) := by
    intro k i
    have hH := (hσ k i).posSemidef.isHermitian
    refine ⟨hH.eigenvalues, fun j ↦ hH.eigenvectorBasis j,
      fun j ↦ (hσ k i).posSemidef.eigenvalues_nonneg j, ?_⟩
    ext a b
    conv_lhs => rw [hH.spectral_theorem]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Cslib.Quantum.pureState_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, mul_comm, mul_assoc]
  choose c e hc hσ_eq using hfactor
  let Idx := Fin m × (Fin d × Fin d)
  let eqv := Fintype.equivFin Idx
  refine ⟨Fintype.card Idx,
    fun t ↦ p (eqv.symm t).1 * (c (eqv.symm t).1 0 (eqv.symm t).2.1 *
      c (eqv.symm t).1 1 (eqv.symm t).2.2),
    fun t ↦ e (eqv.symm t).1 0 (eqv.symm t).2.1,
    fun t ↦ e (eqv.symm t).1 1 (eqv.symm t).2.2,
    fun t ↦ mul_nonneg (hp0 _) (mul_nonneg (hc _ _ _) (hc _ _ _)), ?_⟩
  symm
  refine (Fintype.sum_equiv eqv.symm _
    (fun t : Idx ↦ ((p t.1 * (c t.1 0 t.2.1 * c t.1 1 t.2.2) : ℝ) : ℂ) •
      Cslib.Quantum.pureState (hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin d)
        (⨂ₜ[ℂ] i : Fin 2, ![e t.1 0 t.2.1, e t.1 1 t.2.2] i)))
    fun _ ↦ rfl).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext a b
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Cslib.Quantum.pureState_apply, hilbertTensorEquiv_tprod_apply, matrixTensorEquiv_tprod_apply,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.ofReal_mul]
  have h0 : σ k 0 (a 0) (b 0) =
      ∑ j : Fin d, (c k 0 j : ℂ) * ((e k 0 j).ofLp (a 0) * star ((e k 0 j).ofLp (b 0))) := by
    rw [hσ_eq k 0]; simp [Matrix.sum_apply, Cslib.Quantum.pureState_apply]
  have h1 : σ k 1 (a 1) (b 1) =
      ∑ j : Fin d, (c k 1 j : ℂ) * ((e k 1 j).ofLp (a 1) * star ((e k 1 j).ofLp (b 1))) := by
    rw [hσ_eq k 1]; simp [Matrix.sum_apply, Cslib.Quantum.pureState_apply]
  rw [h0, h1, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  simp only [star_mul']
  ring

/-- Trace-inner-product identity `Tr(W · |ψ⟩⟨ψ|) = ⟨ψ, W ψ⟩`. -/
private theorem trace_mul_pureState {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix α α ℂ) (ψ : EuclideanSpace ℂ α) :
    (W * Cslib.Quantum.pureState ψ).trace = ⟪ψ, W.toEuclideanLin ψ⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
    PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Complex.star_def]
  ring

/-- **Entanglement witness criterion**: if `W` is nonnegative on all product vectors `u ⊗ v` and
`Re Tr(W ρ) < 0`, then `ρ` is entangled (`¬ IsSeparableMixed ρ`). -/
private theorem not_isSeparableMixed_of_witness {d : ℕ}
    {ρ W : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ}
    (hW_prod : ∀ u v : EuclideanSpace ℂ (Fin d),
      0 ≤ (⟪hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin d) (⨂ₜ[ℂ] i : Fin 2, ![u, v] i),
            W.toEuclideanLin
              (hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin d) (⨂ₜ[ℂ] i : Fin 2, ![u, v] i))⟫_ℂ).re)
    (hneg : (W * ρ).trace.re < 0) :
    ¬ IsSeparableMixed ρ := by
  intro hsep
  obtain ⟨r, μ, u, v, hμ0, rfl⟩ := hsep.exists_bipartite_pure_decomp
  have hge : 0 ≤ (W * ∑ k : Fin r, (μ k : ℂ) •
      Cslib.Quantum.pureState (hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin d)
        (⨂ₜ[ℂ] i : Fin 2, ![u k, v k] i))).trace.re := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, trace_mul_pureState]
    exact mul_nonneg (hμ0 k) (hW_prod (u k) (v k))
  linarith

end BipartiteWitnessTools

section Horodecki3x3

/-- Maximally entangled `3 ⊗ 3` pure state `|ψ₊⟩ = (|00⟩ + |11⟩ + |22⟩)/√3` (`main.tex:683`). -/
noncomputable def psiPlus3 : EuclideanSpace ℂ (Fin 2 → Fin 3) :=
  (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (bipKet 0 0 + bipKet 1 1 + bipKet 2 2)

/-- Product-state mixture `σ₊ = (|01⟩⟨01| + |12⟩⟨12| + |20⟩⟨20|)/3` (`main.tex:683`). -/
noncomputable def sigmaPlus3 : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  ((3⁻¹ : ℝ) : ℂ) • (Cslib.Quantum.pureState (bipKet 0 1) +
    Cslib.Quantum.pureState (bipKet 1 2) + Cslib.Quantum.pureState (bipKet 2 0))

/-- Swap operator `V` exchanging the two qutrit subsystems (`main.tex:683`). -/
def swap3Matrix : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  fun p q ↦ if p 0 = q 1 ∧ p 1 = q 0 then 1 else 0

/-- Swapped mixture `V σ₊ V = (|10⟩⟨10| + |21⟩⟨21| + |02⟩⟨02|)/3`. -/
noncomputable def sigmaMinus3 : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  ((3⁻¹ : ℝ) : ℂ) • (Cslib.Quantum.pureState (bipKet 1 0) +
    Cslib.Quantum.pureState (bipKet 2 1) + Cslib.Quantum.pureState (bipKet 0 2))

theorem swap3_mul_sigmaPlus3_mul_swap3 :
    swap3Matrix * sigmaPlus3 * swap3Matrix = sigmaMinus3 := by
  ext p q
  have hswap : ∀ M : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ,
      (swap3Matrix * M * swap3Matrix) p q = M ![p 1, p 0] ![q 1, q 0] := by
    intro M
    simp only [Matrix.mul_apply, swap3Matrix]
    rw [Finset.sum_eq_single ![q 1, q 0]]
    · rw [Finset.sum_eq_single ![p 1, p 0]]
      · simp
      · intro r _ hr
        have hne : ¬ (p 0 = r 1 ∧ p 1 = r 0) := by
          rintro ⟨h0, h1⟩; apply hr; ext i; fin_cases i <;> simp [h0, h1]
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hr
      have hne : ¬ (r 0 = q 1 ∧ r 1 = q 0) := by
        rintro ⟨h0, h1⟩; apply hr; ext i; fin_cases i <;> simp [h0, h1]
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hswap]
  simp only [sigmaPlus3, sigmaMinus3, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Cslib.Quantum.pureState_apply, bipKet_apply]
  have hiff : ∀ a b : Fin 3, (![p 1, p 0] = ![a, b]) ↔ (p = ![b, a]) := fun a b ↦ by
    constructor
    · intro h; funext i; fin_cases i
      · exact congrFun h 1
      · exact congrFun h 0
    · intro h; funext i; fin_cases i
      · exact congrFun h 1
      · exact congrFun h 0
  have hiffq : ∀ a b : Fin 3, (![q 1, q 0] = ![a, b]) ↔ (q = ![b, a]) := fun a b ↦ by
    constructor
    · intro h; funext i; fin_cases i
      · exact congrFun h 1
      · exact congrFun h 0
    · intro h; funext i; fin_cases i
      · exact congrFun h 1
      · exact congrFun h 0
  simp only [hiff, hiffq]

/-- **The `3 ⊗ 3` Horodecki–DPS04 one-parameter family** (`main.tex:680`):
`ρ_α = (2/7)|ψ₊⟩⟨ψ₊| + (α/7)σ₊ + ((5 - α)/7) V σ₊ V`. -/
noncomputable def horodecki3x3 (α : ℝ) : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  ((2 / 7 : ℝ) : ℂ) • Cslib.Quantum.pureState psiPlus3 +
    ((α / 7 : ℝ) : ℂ) • sigmaPlus3 +
    (((5 - α) / 7 : ℝ) : ℂ) • (swap3Matrix * sigmaPlus3 * swap3Matrix)

private theorem norm_psiPlus3 : ‖psiPlus3‖ = 1 := by
  have hsq : ‖psiPlus3‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsupp : ∀ p : Fin 2 → Fin 3,
        psiPlus3.ofLp p =
          if p = ![0, 0] ∨ p = ![1, 1] ∨ p = ![2, 2] then (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) else 0 := by
      intro p
      simp only [psiPlus3, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, bipKet_apply]
      have h01 : (![0, 0] : Fin 2 → Fin 3) ≠ ![1, 1] := by decide
      have h02 : (![0, 0] : Fin 2 → Fin 3) ≠ ![2, 2] := by decide
      have h12 : (![1, 1] : Fin 2 → Fin 3) ≠ ![2, 2] := by decide
      by_cases hp0 : p = ![0, 0]
      · subst hp0; simp [h01, h02]
      · by_cases hp1 : p = ![1, 1]
        · subst hp1; simp [hp0, h12]
        · by_cases hp2 : p = ![2, 2]
          · subst hp2; simp [hp0, hp1]
          · simp [hp0, hp1, hp2]
    simp_rw [hsupp]
    let S : Finset (Fin 2 → Fin 3) := {![0, 0], ![1, 1], ![2, 2]}
    have hsum : ∑ p : Fin 2 → Fin 3,
        ‖if p = ![0, 0] ∨ p = ![1, 1] ∨ p = ![2, 2] then (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 =
          ∑ p ∈ S, ‖(((Real.sqrt 3)⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        simp [hp]
      · intro p _ hp
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [hp.1, hp.2.1, hp.2.2]
    rw [hsum, Finset.sum_const]
    have hcard : S.card = 3 := by decide
    rw [hcard, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `horodecki3x3 α` is a valid density matrix for `0 ≤ α ≤ 5` (`main.tex:680-683`). -/
theorem isDensityMatrix_horodecki3x3 {α : ℝ} (h0 : 0 ≤ α) (h5 : α ≤ 5) :
    Cslib.Quantum.IsDensityMatrix (horodecki3x3 α) := by
  have hsp : Cslib.Quantum.IsDensityMatrix sigmaPlus3 := by
    refine ⟨?_, ?_⟩
    · have hc : (0 : ℂ) ≤ ((3⁻¹ : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
      exact (((Cslib.Quantum.posSemidef_pureState _).add
        (Cslib.Quantum.posSemidef_pureState _)).add
        (Cslib.Quantum.posSemidef_pureState _)).smul hc
    · simp only [sigmaPlus3, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
        Cslib.Quantum.trace_pureState, norm_bipKet]
      norm_num
  have hsm : Cslib.Quantum.IsDensityMatrix sigmaMinus3 := by
    refine ⟨?_, ?_⟩
    · have hc : (0 : ℂ) ≤ ((3⁻¹ : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
      exact (((Cslib.Quantum.posSemidef_pureState _).add
        (Cslib.Quantum.posSemidef_pureState _)).add
        (Cslib.Quantum.posSemidef_pureState _)).smul hc
    · simp only [sigmaMinus3, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
        Cslib.Quantum.trace_pureState, norm_bipKet]
      norm_num
  rw [horodecki3x3, swap3_mul_sigmaPlus3_mul_swap3]
  refine ⟨?_, ?_⟩
  · have hc1 : (0 : ℂ) ≤ ((2 / 7 : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
    have hc2 : (0 : ℂ) ≤ ((α / 7 : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith, rfl⟩
    have hc3 : (0 : ℂ) ≤ (((5 - α) / 7 : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith, rfl⟩
    have h1 := (Cslib.Quantum.posSemidef_pureState psiPlus3).smul hc1
    have h2 := hsp.posSemidef.smul hc2
    have h3 := hsm.posSemidef.smul hc3
    exact (h1.add h2).add h3
  · simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Cslib.Quantum.trace_pureState,
      norm_psiPlus3, hsp.trace_eq_one, hsm.trace_eq_one]
    push_cast
    ring

/-- Cube-root-of-unity sum identity for the explicit separable decomposition of `horodecki3x3 α`. -/
private theorem sum_omega3_pow {ω : ℂ} (hω3 : ω ^ 3 = 1) (hωsum : 1 + ω + ω ^ 2 = 0) (k : ℕ) :
    ∑ a : Fin 3, ω ^ (a.1 * k) = if k % 3 = 0 then 3 else 0 := by
  have hpow : ∀ n : ℕ, ω ^ n = ω ^ (n % 3) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hω3, one_pow, one_mul]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, pow_zero]
  rcases hmod with hk | hk | hk
  · rw [hpow k, hpow (2 * k), show (2 * k) % 3 = 0 by omega, hk]
    simp; norm_num
  · rw [hpow k, hpow (2 * k), show (2 * k) % 3 = 2 by omega, hk]
    simp only [Nat.one_ne_zero, ↓reduceIte, pow_one]
    exact hωsum
  · rw [hpow k, hpow (2 * k), show (2 * k) % 3 = 1 by omega, hk]
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, pow_one]
    linear_combination hωsum

/-- Separability of `horodecki3x3 α` for `2 ≤ α ≤ 3` (`main.tex:683`). -/
theorem isSeparableMixed_horodecki3x3_of_mem_Icc {α : ℝ} (h2 : 2 ≤ α) (h3 : α ≤ 3) :
    IsSeparableMixed (horodecki3x3 α) := by
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have hω_norm : ‖ω‖ = 1 := by
    have hsq : ‖ω‖ ^ 2 = 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      have h3s : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hω3 : ω ^ 3 = 1 := by
    apply Complex.ext
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, ω, Complex.one_re]
      have h3s : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, ω, Complex.one_im]
      have h3s : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linear_combination -(Real.sqrt 3 / 8) * h3s
  have hωsum : 1 + ω + ω ^ 2 = 0 := by
    apply Complex.ext
    · simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re, ω]
      have h3s : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    · simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im, ω]
      ring
  have hωstar : star ω = ω ^ 2 := by
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re, pow_two, Complex.mul_re, ω]
      have h3s : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    · simp only [Complex.star_def, Complex.conj_im, pow_two, Complex.mul_im, ω]
      ring
  have hωstar_pow : ∀ n : ℕ, star (ω ^ n) = ω ^ (2 * n) := fun n ↦ by
    rw [star_pow, hωstar, ← pow_mul]
  let c : ℂ := ((Real.sqrt 3)⁻¹ : ℝ)
  have hc2 : c * c = (3⁻¹ : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  let exp3 : Fin 3 → Fin 3 → Fin 3 → ℕ := fun a b x ↦
    if x = 0 then 0 else if x = 1 then a.1 else b.1
  let uVec : Fin 3 → Fin 3 → EuclideanSpace ℂ (Fin 3) :=
    fun a b ↦ WithLp.toLp 2 fun x ↦ c * ω ^ (exp3 a b x)
  let uBar : Fin 3 → Fin 3 → EuclideanSpace ℂ (Fin 3) :=
    fun a b ↦ WithLp.toLp 2 fun x ↦ c * star (ω ^ (exp3 a b x))
  have hu_norm : ∀ a b, ‖uVec a b‖ = 1 := fun a b ↦ by
    have hsq : ‖uVec a b‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [uVec, c, norm_mul, norm_pow, hω_norm, one_pow, mul_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have huBar_norm : ∀ a b, ‖uBar a b‖ = 1 := fun a b ↦ by
    have hsq : ‖uBar a b‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [uBar, c, norm_mul, norm_star, norm_pow, hω_norm, one_pow, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let e3 : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun k ↦ EuclideanSpace.single k (1 : ℂ)
  have he3_norm : ∀ k : Fin 3, ‖e3 k‖ = 1 := fun k ↦ by simp [e3, PiLp.norm_single]
  have hM_eq : (∑ a : Fin 3, ∑ b : Fin 3,
      ((9⁻¹ : ℝ) : ℂ) • matrixTensorEquiv (fun _ : Fin 2 ↦ Fin 3)
        (⨂ₜ[ℂ] i : Fin 2, ![Cslib.Quantum.pureState (uVec a b),
          Cslib.Quantum.pureState (uBar a b)] i)) =
      ((3⁻¹ : ℝ) : ℂ) • Cslib.Quantum.pureState psiPlus3 +
        ((3⁻¹ : ℝ) : ℂ) • sigmaPlus3 + ((3⁻¹ : ℝ) : ℂ) • sigmaMinus3 := by
    ext p q
    let d1 : Fin 3 → ℕ := fun x ↦ if x = 1 then 1 else 0
    let d2 : Fin 3 → ℕ := fun x ↦ if x = 2 then 1 else 0
    let E1 : ℕ := d1 (p 0) + 2 * d1 (q 0) + 2 * d1 (p 1) + d1 (q 1)
    let E2 : ℕ := d2 (p 0) + 2 * d2 (q 0) + 2 * d2 (p 1) + d2 (q 1)
    have hterm : ∀ a b : Fin 3,
        (matrixTensorEquiv (fun _ : Fin 2 ↦ Fin 3)
          (⨂ₜ[ℂ] i : Fin 2, ![Cslib.Quantum.pureState (uVec a b),
            Cslib.Quantum.pureState (uBar a b)] i)) p q =
          (9⁻¹ : ℂ) * (ω ^ (a.1 * E1) * ω ^ (b.1 * E2)) := fun a b ↦ by
      have hω4 : ∀ n : ℕ, ω ^ (2 * (2 * n)) = ω ^ n := fun n ↦ by
        rw [show 2 * (2 * n) = 3 * n + n by ring, pow_add, pow_mul, hω3, one_pow, one_mul]
      simp only [matrixTensorEquiv_tprod_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Cslib.Quantum.pureState_apply, uVec, uBar,
        star_mul', hωstar_pow, hω4]
      have hcstar : star c = c := by simp [c, Complex.conj_ofReal]
      rw [hcstar]
      have hc4 : c * c * (c * c) = (9⁻¹ : ℂ) := by rw [hc2]; norm_num
      have hexp_split : ∀ x : Fin 3, exp3 a b x = a.1 * d1 x + b.1 * d2 x := fun x ↦ by
        fin_cases x <;> simp [exp3, d1, d2]
      have hprod_ω : ω ^ exp3 a b (p 0) * ω ^ (2 * exp3 a b (q 0)) *
          (ω ^ (2 * exp3 a b (p 1)) * ω ^ exp3 a b (q 1)) =
          ω ^ (a.1 * E1) * ω ^ (b.1 * E2) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        simp only [hexp_split, E1, E2]
        ring
      calc (c * ω ^ exp3 a b (p 0) * (c * ω ^ (2 * exp3 a b (q 0)))) *
            (c * ω ^ (2 * exp3 a b (p 1)) * (c * ω ^ exp3 a b (q 1)))
          = (c * c * (c * c)) *
              (ω ^ exp3 a b (p 0) * ω ^ (2 * exp3 a b (q 0)) *
                (ω ^ (2 * exp3 a b (p 1)) * ω ^ exp3 a b (q 1))) := by ring
        _ = (9⁻¹ : ℂ) * (ω ^ (a.1 * E1) * ω ^ (b.1 * E2)) := by rw [hc4, hprod_ω]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hterm]
    have hlhs : ∑ a : Fin 3, ∑ b : Fin 3,
          ((9⁻¹ : ℝ) : ℂ) * ((9⁻¹ : ℂ) * (ω ^ (a.1 * E1) * ω ^ (b.1 * E2))) =
        if E1 % 3 = 0 ∧ E2 % 3 = 0 then (9⁻¹ : ℂ) else 0 := by
      have hfact : ∑ a : Fin 3, ∑ b : Fin 3,
            ((9⁻¹ : ℝ) : ℂ) * ((9⁻¹ : ℂ) * (ω ^ (a.1 * E1) * ω ^ (b.1 * E2))) =
          (81⁻¹ : ℂ) * ((∑ a : Fin 3, ω ^ (a.1 * E1)) * (∑ b : Fin 3, ω ^ (b.1 * E2))) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        norm_num; ring
      rw [hfact, sum_omega3_pow hω3 hωsum E1, sum_omega3_pow hω3 hωsum E2]
      by_cases h1 : E1 % 3 = 0 <;> by_cases h2 : E2 % 3 = 0 <;> simp [h1, h2]
      norm_num
    rw [hlhs]
    have hcond : (E1 % 3 = 0 ∧ E2 % 3 = 0) ↔
        ((p 0 = p 1 ∧ q 0 = q 1) ∨ (p 0 = q 0 ∧ p 1 = q 1)) := by
      dsimp only [E1, E2, d1, d2]
      generalize p 0 = p0, p 1 = p1, q 0 = q0, q 1 = q1
      decide +revert
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.pureState_apply,
      psiPlus3, sigmaPlus3, sigmaMinus3, PiLp.smul_apply, PiLp.add_apply, bipKet_apply]
    simp_rw [hcond]
    have h1 : ∀ a b : Fin 3, (p = ![a, b]) ↔ (p 0 = a ∧ p 1 = b) := fun a b ↦
      ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
       fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩
    have h2 : ∀ a b : Fin 3, (q = ![a, b]) ↔ (q 0 = a ∧ q 1 = b) := fun a b ↦
      ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
       fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩
    simp only [h1, h2]
    have hcs : ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = (3⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv]; exact hc2
    have h00 : p 0 = 0 ∨ p 0 = 1 ∨ p 0 = 2 := by omega
    have h01 : p 1 = 0 ∨ p 1 = 1 ∨ p 1 = 2 := by omega
    have h10 : q 0 = 0 ∨ q 0 = 1 ∨ q 0 = 2 := by omega
    have h11 : q 1 = 0 ∨ q 1 = 1 ∨ q 1 = 2 := by omega
    rcases h00 with hp0 | hp0 | hp0 <;> rcases h01 with hp1 | hp1 | hp1 <;>
      rcases h10 with hq0 | hq0 | hq0 <;> rcases h11 with hq1 | hq1 | hq1 <;>
      simp [hp0, hp1, hq0, hq1, hcs] <;>
      norm_num
  -- Combine 9 terms of M + 3 terms of σ₊ + 3 terms of σ₋ = 15 product density matrices
  let Idx := (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)
  let eqv := Fintype.equivFin Idx
  let wt : Idx → ℝ := fun
    | Sum.inl _ => 2 / 21
    | Sum.inr (Sum.inl _) => (α - 2) / 21
    | Sum.inr (Sum.inr _) => (3 - α) / 21
  let fac : Idx → Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := fun
    | Sum.inl (a, b) => ![Cslib.Quantum.pureState (uVec a b), Cslib.Quantum.pureState (uBar a b)]
    | Sum.inr (Sum.inl k) =>
      ![Cslib.Quantum.pureState (e3 k), Cslib.Quantum.pureState (e3 (k + 1))]
    | Sum.inr (Sum.inr k) =>
      ![Cslib.Quantum.pureState (e3 (k + 1)), Cslib.Quantum.pureState (e3 k)]
  refine ⟨Fintype.card Idx, fun k ↦ wt (eqv.symm k), fun k i ↦ fac (eqv.symm k) i, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    generalize eqv.symm k = t
    rcases t with ⟨a, b⟩ | (j | j) <;> dsimp only [wt] <;> linarith
  · refine (Fintype.sum_equiv eqv.symm _ wt fun _ ↦ rfl).trans ?_
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [wt, Fin.sum_univ_three]
    ring
  · intro k i
    dsimp only
    generalize eqv.symm k = t
    rcases t with ⟨a, b⟩ | (j | j) <;> dsimp only [fac]
    · fin_cases i
      · exact Cslib.Quantum.isDensityMatrix_pureState (hu_norm a b)
      · exact Cslib.Quantum.isDensityMatrix_pureState (huBar_norm a b)
    · fin_cases i
      · exact Cslib.Quantum.isDensityMatrix_pureState (he3_norm j)
      · exact Cslib.Quantum.isDensityMatrix_pureState (he3_norm (j + 1))
    · fin_cases i
      · exact Cslib.Quantum.isDensityMatrix_pureState (he3_norm (j + 1))
      · exact Cslib.Quantum.isDensityMatrix_pureState (he3_norm j)
  · symm
    refine (Fintype.sum_equiv eqv.symm _
      (fun t : Idx ↦ (wt t : ℂ) • matrixTensorEquiv (fun _ : Fin 2 ↦ Fin 3) (⨂ₜ[ℂ] i, fac t i))
      fun _ ↦ rfl).trans ?_
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
    have h1 : ∑ a : Fin 3, ∑ b : Fin 3,
          ((2 / 21 : ℝ) : ℂ) • matrixTensorEquiv (fun _ : Fin 2 ↦ Fin 3)
            (⨂ₜ[ℂ] i : Fin 2, ![Cslib.Quantum.pureState (uVec a b),
              Cslib.Quantum.pureState (uBar a b)] i) =
        ((6 / 7 : ℝ) : ℂ) • (((3⁻¹ : ℝ) : ℂ) • Cslib.Quantum.pureState psiPlus3 +
          ((3⁻¹ : ℝ) : ℂ) • sigmaPlus3 + ((3⁻¹ : ℝ) : ℂ) • sigmaMinus3) := by
      rw [← hM_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_smul]; congr 1; norm_num
    have hprod_ket : ∀ a b : Fin 3,
        matrixTensorEquiv (fun _ : Fin 2 ↦ Fin 3)
          (⨂ₜ[ℂ] i : Fin 2, ![Cslib.Quantum.pureState (e3 a), Cslib.Quantum.pureState (e3 b)] i) =
          Cslib.Quantum.pureState (bipKet a b) := fun a b ↦ by
      ext p q
      simp only [matrixTensorEquiv_tprod_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Cslib.Quantum.pureState_apply, bipKet_apply,
        e3, EuclideanSpace.single, PiLp.single_apply]
      have hp : (p = ![a, b]) ↔ (p 0 = a ∧ p 1 = b) :=
        ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
         fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩
      have hq : (q = ![a, b]) ↔ (q 0 = a ∧ q 1 = b) :=
        ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
         fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩
      simp_rw [hp, hq]
      by_cases h0 : p 0 = a <;> by_cases h1 : p 1 = b <;>
        by_cases h2 : q 0 = a <;> by_cases h3 : q 1 = b <;> simp [h0, h1, h2, h3]
    have h2' : ∑ j : Fin 3, (((α - 2) / 21 : ℝ) : ℂ) •
          matrixTensorEquiv (fun _ : Fin 2 ↦ Fin 3)
            (⨂ₜ[ℂ] i : Fin 2, ![Cslib.Quantum.pureState (e3 j),
              Cslib.Quantum.pureState (e3 (j + 1))] i) =
        (((α - 2) / 7 : ℝ) : ℂ) • sigmaPlus3 := by
      simp_rw [hprod_ket, Fin.sum_univ_three, sigmaPlus3, smul_add, smul_smul]
      have hc : (((α - 2) / 7 : ℝ) : ℂ) * ((3⁻¹ : ℝ) : ℂ) = (((α - 2) / 21 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc]
      rfl
    have h3' : ∑ j : Fin 3, (((3 - α) / 21 : ℝ) : ℂ) •
          matrixTensorEquiv (fun _ : Fin 2 ↦ Fin 3)
            (⨂ₜ[ℂ] i : Fin 2, ![Cslib.Quantum.pureState (e3 (j + 1)),
              Cslib.Quantum.pureState (e3 j)] i) =
        (((3 - α) / 7 : ℝ) : ℂ) • sigmaMinus3 := by
      simp_rw [hprod_ket, Fin.sum_univ_three, sigmaMinus3, smul_add, smul_smul]
      have hc : (((3 - α) / 7 : ℝ) : ℂ) * ((3⁻¹ : ℝ) : ℂ) = (((3 - α) / 21 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc]
      rfl
    change (∑ a : Fin 3, ∑ b : Fin 3, _) + ((∑ j : Fin 3, _) + ∑ j : Fin 3, _) = horodecki3x3 α
    rw [h1, h2', h3', horodecki3x3, swap3_mul_sigmaPlus3_mul_swap3]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- Schur + AM-GM inequality underlying positivity of the Choi witness on product vectors:
if `a b c = u v w` with all six nonnegative, then `u² + v² + w² + a² + b² + c² ≥
  2(uv + vw + wu)`. -/
private theorem choi_schur_ineq {u v w a b c : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hprod : a * b * c = u * v * w) :
    2 * (u * v + v * w + w * u) ≤ u ^ 2 + v ^ 2 + w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 := by
  let p : ℝ := u ^ (1 / 3 : ℝ)
  let q : ℝ := v ^ (1 / 3 : ℝ)
  let r : ℝ := w ^ (1 / 3 : ℝ)
  let A : ℝ := a ^ (2 / 3 : ℝ)
  let B : ℝ := b ^ (2 / 3 : ℝ)
  let C : ℝ := c ^ (2 / 3 : ℝ)
  have hp : 0 ≤ p := Real.rpow_nonneg hu _
  have hq : 0 ≤ q := Real.rpow_nonneg hv _
  have hr : 0 ≤ r := Real.rpow_nonneg hw _
  have hA : 0 ≤ A := Real.rpow_nonneg ha _
  have hB : 0 ≤ B := Real.rpow_nonneg hb _
  have hC : 0 ≤ C := Real.rpow_nonneg hc _
  have hp3 : p ^ 3 = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
  have hq3 : q ^ 3 = v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]; norm_num
  have hr3 : r ^ 3 = w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw]; norm_num
  have hA3 : A ^ 3 = a ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hB3 : B ^ 3 = b ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  have hC3 : C ^ 3 = c ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
  have hABC : A * B * C = p ^ 2 * q ^ 2 * r ^ 2 := by
    have hsq : (A * B * C) ^ 3 = (p ^ 2 * q ^ 2 * r ^ 2) ^ 3 := by
      calc (A * B * C) ^ 3 = A ^ 3 * B ^ 3 * C ^ 3 := by ring
        _ = (a * b * c) ^ 2 := by rw [hA3, hB3, hC3]; ring
        _ = (u * v * w) ^ 2 := by rw [hprod]
        _ = (p ^ 3 * q ^ 3 * r ^ 3) ^ 2 := by rw [hp3, hq3, hr3]
        _ = (p ^ 2 * q ^ 2 * r ^ 2) ^ 3 := by ring
    exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp hsq
  have hamgm : 3 * (p ^ 2 * q ^ 2 * r ^ 2) ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [← hA3, ← hB3, ← hC3, ← hABC]
    nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]
  have hschur : ∀ X Y Z : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ Z →
      X ^ 2 * Y + X * Y ^ 2 + Y ^ 2 * Z + Y * Z ^ 2 + Z ^ 2 * X + Z * X ^ 2 ≤
        X ^ 3 + Y ^ 3 + Z ^ 3 + 3 * X * Y * Z := by
    have hord : ∀ X Y Z : ℝ, 0 ≤ Z → Z ≤ Y → Y ≤ X →
        X ^ 2 * Y + X * Y ^ 2 + Y ^ 2 * Z + Y * Z ^ 2 + Z ^ 2 * X + Z * X ^ 2 ≤
          X ^ 3 + Y ^ 3 + Z ^ 3 + 3 * X * Y * Z := by
      intro X Y Z hZ hZY hYX
      nlinarith [sq_nonneg (X - Y), mul_nonneg (sub_nonneg.mpr hYX) (sub_nonneg.mpr hZY),
        mul_nonneg hZ (mul_nonneg (sub_nonneg.mpr (hZY.trans hYX)) (sub_nonneg.mpr hZY))]
    intro X Y Z hX hY hZ
    rcases le_total Y X with hYX | hXY <;> rcases le_total Z Y with hZY | hYZ <;>
      rcases le_total Z X with hZX | hXZ
    · exact hord X Y Z hZ hZY hYX
    · exact hord X Y Z hZ hZY hYX
    · have := hord X Z Y hY hYZ hZX; linarith
    · have := hord Z X Y hY hYX hXZ; linarith
    · have := hord Y X Z hZ hZX hXY; linarith
    · have := hord Y Z X hX hXZ hZY; linarith
    · have := hord Z Y X hX hXY hYZ; linarith
    · have := hord Z Y X hX hXY hYZ; linarith
  have hsc := hschur (p ^ 2) (q ^ 2) (r ^ 2) (sq_nonneg p) (sq_nonneg q) (sq_nonneg r)
  have h1 : 2 * (p ^ 3 * q ^ 3) ≤ p ^ 4 * q ^ 2 + p ^ 2 * q ^ 4 := by
    nlinarith [sq_nonneg (p * q * (p - q))]
  have h2 : 2 * (q ^ 3 * r ^ 3) ≤ q ^ 4 * r ^ 2 + q ^ 2 * r ^ 4 := by
    nlinarith [sq_nonneg (q * r * (q - r))]
  have h3 : 2 * (r ^ 3 * p ^ 3) ≤ r ^ 4 * p ^ 2 + r ^ 2 * p ^ 4 := by
    nlinarith [sq_nonneg (r * p * (r - p))]
  rw [← hp3, ← hq3, ← hr3]
  linarith

/-- Choi entanglement witness `W = 2 ∑ |ii⟩⟨ii| + ∑ |i, i+1⟩⟨i, i+1| - 3 |ψ₊⟩⟨ψ₊|`. -/
private noncomputable def choiWitness : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  (2 : ℂ) • (Cslib.Quantum.pureState (bipKet 0 0) + Cslib.Quantum.pureState (bipKet 1 1) +
      Cslib.Quantum.pureState (bipKet 2 2)) +
    (Cslib.Quantum.pureState (bipKet 0 1) + Cslib.Quantum.pureState (bipKet 1 2) +
      Cslib.Quantum.pureState (bipKet 2 0)) -
    (3 : ℂ) • Cslib.Quantum.pureState psiPlus3

private theorem choiWitness_nonneg_on_prod (x y : EuclideanSpace ℂ (Fin 3)) :
    0 ≤ (⟪hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 3) (⨂ₜ[ℂ] i : Fin 2, ![x, y] i),
          choiWitness.toEuclideanLin
            (hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 3) (⨂ₜ[ℂ] i : Fin 2, ![x, y] i))⟫_ℂ).re := by
  let v := hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 3) (⨂ₜ[ℂ] i : Fin 2, ![x, y] i)
  have hpure : ∀ ψ : EuclideanSpace ℂ (Fin 2 → Fin 3),
      ⟪v, (Cslib.Quantum.pureState ψ).toEuclideanLin v⟫_ℂ =
        ((‖⟪ψ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun ψ ↦ by
    have hps : Cslib.Quantum.pureState ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
      ext p q; simp [Cslib.Quantum.pureState_apply, Matrix.vecMulVec_apply]
    rw [hps, toEuclideanLin_vecMulVec, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      inner_smul_right, ← inner_conj_symm v ψ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hket : ∀ a b : Fin 3, ⟪bipKet a b, v⟫_ℂ = x.ofLp a * y.ofLp b := fun a b ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single ![a, b]]
    · simp [v, hilbertTensorEquiv_tprod_apply, Fin.prod_univ_two]
    · intro p _ hp; simp [hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hpsi : ⟪psiPlus3, v⟫_ℂ =
      (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 +
        x.ofLp 2 * y.ofLp 2) := by
    simp only [psiPlus3, inner_smul_left, inner_add_left, Complex.conj_ofReal, hket]
  have heval : (⟪v, choiWitness.toEuclideanLin v⟫_ℂ).re =
      2 * (‖x.ofLp 0 * y.ofLp 0‖ ^ 2 + ‖x.ofLp 1 * y.ofLp 1‖ ^ 2 + ‖x.ofLp 2 * y.ofLp 2‖ ^ 2) +
        (‖x.ofLp 0 * y.ofLp 1‖ ^ 2 + ‖x.ofLp 1 * y.ofLp 2‖ ^ 2 + ‖x.ofLp 2 * y.ofLp 0‖ ^ 2) -
        ‖x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2‖ ^ 2 := by
    simp only [choiWitness, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, inner_sub_right, inner_add_right, inner_smul_right, hpure, hket, hpsi]
    have hnorm3 : ‖(((Real.sqrt 3)⁻¹ : ℝ) : ℂ) *
        (x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2)‖ ^ 2 =
        3⁻¹ * ‖x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hnorm3]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [heval]
  let u := ‖x.ofLp 0 * y.ofLp 0‖
  let v' := ‖x.ofLp 1 * y.ofLp 1‖
  let w := ‖x.ofLp 2 * y.ofLp 2‖
  let a := ‖x.ofLp 0 * y.ofLp 1‖
  let b := ‖x.ofLp 1 * y.ofLp 2‖
  let c := ‖x.ofLp 2 * y.ofLp 0‖
  have htri : ‖x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2‖ ^ 2 ≤
      (u + v' + w) ^ 2 := by
    have h1 : ‖x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2‖ ≤ u + v' + w :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
  have hprod : a * b * c = u * v' * w := by
    simp only [a, b, c, u, v', w, norm_mul]; ring
  have hschur := choi_schur_ineq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hprod
  nlinarith

/-- **Complete separability characterization of the `3 ⊗ 3` Horodecki–DPS04 family**
(`main.tex:680-683`, `fig:mixed-state-alpha-norm-eg-1`): `ρ_α` is separable iff `2 ≤ α ≤ 3`. -/
theorem isSeparableMixed_horodecki3x3_iff (α : ℝ) :
    IsSeparableMixed (horodecki3x3 α) ↔ 2 ≤ α ∧ α ≤ 3 := by
  refine ⟨fun hsep ↦ ?_, fun ⟨h2, h3⟩ ↦ isSeparableMixed_horodecki3x3_of_mem_Icc h2 h3⟩
  have htr_eq : ∀ β : ℝ, (choiWitness * horodecki3x3 β).trace.re = (β - 2) / 7 := by
    intro β
    have hket_orth : ∀ a b c d : Fin 3,
        (Cslib.Quantum.pureState (bipKet a b) * Cslib.Quantum.pureState (bipKet c d)).trace =
          if a = c ∧ b = d then 1 else 0 := fun a b c d ↦ by
      rw [trace_mul_pureState]
      have hps : Cslib.Quantum.pureState (bipKet a b) =
          Matrix.vecMulVec (bipKet a b).ofLp (star (bipKet a b).ofLp) := by
        ext p q; simp [Cslib.Quantum.pureState_apply, Matrix.vecMulVec_apply]
      rw [hps, toEuclideanLin_vecMulVec, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, inner_smul_right]
      have hinner : ⟪bipKet a b, bipKet c d⟫_ℂ = if a = c ∧ b = d then 1 else 0 := by
        rw [PiLp.inner_apply, Finset.sum_eq_single ![c, d]]
        · simp only [bipKet_apply, ↓reduceIte,
            show (![c, d] = ![a, b]) ↔ (a = c ∧ b = d) from
              ⟨fun h ↦ ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩,
               fun ⟨h1, h2⟩ ↦ by ext i; fin_cases i <;> simp [h1, h2]⟩]
          split_ifs <;> simp
        · intro p _ hp; simp [hp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hinner, ← inner_conj_symm, hinner]
      split_ifs <;> simp
    have hket_psi : ∀ a b : Fin 3,
        (Cslib.Quantum.pureState (bipKet a b) * Cslib.Quantum.pureState psiPlus3).trace =
          if a = b then (3⁻¹ : ℂ) else 0 := fun a b ↦ by
      rw [trace_mul_pureState]
      have hps : Cslib.Quantum.pureState (bipKet a b) =
          Matrix.vecMulVec (bipKet a b).ofLp (star (bipKet a b).ofLp) := by
        ext p q; simp [Cslib.Quantum.pureState_apply, Matrix.vecMulVec_apply]
      rw [hps, toEuclideanLin_vecMulVec, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm psiPlus3 (bipKet a b)]
      have hinner : ⟪bipKet a b, psiPlus3⟫_ℂ =
          if a = b then (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) else 0 := by
        rw [PiLp.inner_apply, Finset.sum_eq_single ![a, b]]
        · simp only [bipKet_apply, ↓reduceIte, psiPlus3, PiLp.smul_apply, PiLp.add_apply,
            smul_eq_mul]
          fin_cases a <;> fin_cases b <;> simp
        · intro p _ hp; simp [hp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hinner]
      split_ifs
      · rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      · simp
    have hpsi_ket : ∀ a b : Fin 3,
        (Cslib.Quantum.pureState psiPlus3 * Cslib.Quantum.pureState (bipKet a b)).trace =
          if a = b then (3⁻¹ : ℂ) else 0 := fun a b ↦ by
      rw [Matrix.trace_mul_comm]; exact hket_psi a b
    have hpsi_psi :
        (Cslib.Quantum.pureState psiPlus3 * Cslib.Quantum.pureState psiPlus3).trace = 1 := by
      rw [trace_mul_pureState]
      have hps : Cslib.Quantum.pureState psiPlus3 =
          Matrix.vecMulVec psiPlus3.ofLp (star psiPlus3.ofLp) := by
        ext p q; simp [Cslib.Quantum.pureState_apply, Matrix.vecMulVec_apply]
      rw [hps, toEuclideanLin_vecMulVec, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
        norm_psiPlus3]
      simp
    have htrC : (choiWitness * horodecki3x3 β).trace = (((β - 2) / 7 : ℝ) : ℂ) := by
      rw [horodecki3x3, swap3_mul_sigmaPlus3_mul_swap3, choiWitness, sigmaPlus3, sigmaMinus3]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        hket_orth, hket_psi, hpsi_ket, hpsi_psi]
      norm_num
      ring
    rw [htrC, Complex.ofReal_re]
  have h2 : 2 ≤ α := by
    by_contra hlt
    push Not at hlt
    have hneg : (choiWitness * horodecki3x3 α).trace.re < 0 := by
      rw [htr_eq α]; linarith
    exact not_isSeparableMixed_of_witness choiWitness_nonneg_on_prod hneg hsep
  have h3 : α ≤ 3 := by
    by_contra hgt
    push Not at hgt
    -- Swap the two subsystems: `horodecki3x3 (5 - α)` is also separable!
    have hsep_swap : IsSeparableMixed (horodecki3x3 (5 - α)) := by
      obtain ⟨r, p, σ, hp0, hp1, hσ, hdecomp⟩ := hsep
      refine ⟨r, p, fun k i ↦ σ k (1 - i), hp0, hp1, fun k i ↦ hσ k (1 - i), ?_⟩
      have hswap_rho : swap3Matrix * horodecki3x3 α * swap3Matrix = horodecki3x3 (5 - α) := by
        have hV2 : swap3Matrix * swap3Matrix = 1 := by
          ext p q
          simp only [Matrix.mul_apply, swap3Matrix, Matrix.one_apply]
          rw [Finset.sum_eq_single ![p 1, p 0]]
          · by_cases hpq : p = q
            · subst hpq; simp
            · have hne : ¬ (p 1 = q 1 ∧ p 0 = q 0) := by
                rintro ⟨h1, h0⟩; apply hpq; ext i; fin_cases i <;> simp [h0, h1]
              simp [hpq, hne]
          · intro r _ hr
            have hne : ¬ (p 0 = r 1 ∧ p 1 = r 0) := by
              rintro ⟨h0, h1⟩; apply hr; ext i; fin_cases i <;> simp [h0, h1]
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hVpsi : swap3Matrix * Cslib.Quantum.pureState psiPlus3 * swap3Matrix =
            Cslib.Quantum.pureState psiPlus3 := by
          ext p q
          have hsw : (swap3Matrix * Cslib.Quantum.pureState psiPlus3 * swap3Matrix) p q =
              Cslib.Quantum.pureState psiPlus3 ![p 1, p 0] ![q 1, q 0] := by
            simp only [Matrix.mul_apply, swap3Matrix]
            rw [Finset.sum_eq_single ![q 1, q 0]]
            · rw [Finset.sum_eq_single ![p 1, p 0]]
              · simp
              · intro r _ hr
                have hne : ¬ (p 0 = r 1 ∧ p 1 = r 0) := by
                  rintro ⟨h0, h1⟩; apply hr; ext i; fin_cases i <;> simp [h0, h1]
                simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro r _ hr
              have hne : ¬ (r 0 = q 1 ∧ r 1 = q 0) := by
                rintro ⟨h0, h1⟩; apply hr; ext i; fin_cases i <;> simp [h0, h1]
              simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsw]
          simp only [Cslib.Quantum.pureState_apply, psiPlus3, PiLp.smul_apply, PiLp.add_apply,
            smul_eq_mul, bipKet_apply]
          have hdiag : ∀ a : Fin 3, (![p 1, p 0] = ![a, a]) ↔ (p = ![a, a]) := fun a ↦ by
            constructor
            · intro h; funext i; fin_cases i
              · exact congrFun h 1
              · exact congrFun h 0
            · intro h; funext i; fin_cases i
              · exact congrFun h 1
              · exact congrFun h 0
          have hdiagq : ∀ a : Fin 3, (![q 1, q 0] = ![a, a]) ↔ (q = ![a, a]) := fun a ↦ by
            constructor
            · intro h; funext i; fin_cases i
              · exact congrFun h 1
              · exact congrFun h 0
            · intro h; funext i; fin_cases i
              · exact congrFun h 1
              · exact congrFun h 0
          simp only [hdiag, hdiagq]
        rw [horodecki3x3, horodecki3x3]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hVpsi]
        have hV4 : swap3Matrix * (swap3Matrix * sigmaPlus3 * swap3Matrix) * swap3Matrix =
            sigmaPlus3 := by
          calc swap3Matrix * (swap3Matrix * sigmaPlus3 * swap3Matrix) * swap3Matrix
              = (swap3Matrix * swap3Matrix) * sigmaPlus3 * (swap3Matrix * swap3Matrix) := by
                simp [Matrix.mul_assoc]
            _ = sigmaPlus3 := by rw [hV2, Matrix.one_mul, Matrix.mul_one]
        rw [hV4, show 5 - (5 - α) = α by ring]
        abel
      rw [← hswap_rho, hdecomp]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      ext p q
      have hsw : (swap3Matrix * matrixTensorEquiv (fun _ : Fin 2 ↦ Fin 3) (⨂ₜ[ℂ] i, σ k i) *
            swap3Matrix) p q =
          matrixTensorEquiv (fun _ : Fin 2 ↦ Fin 3) (⨂ₜ[ℂ] i, σ k i) ![p 1, p 0] ![q 1, q 0] := by
        simp only [Matrix.mul_apply, swap3Matrix]
        rw [Finset.sum_eq_single ![q 1, q 0]]
        · rw [Finset.sum_eq_single ![p 1, p 0]]
          · simp
          · intro r _ hr
            have hne : ¬ (p 0 = r 1 ∧ p 1 = r 0) := by
              rintro ⟨h0, h1⟩; apply hr; ext i; fin_cases i <;> simp [h0, h1]
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro r _ hr
          have hne : ¬ (r 0 = q 1 ∧ r 1 = q 0) := by
            rintro ⟨h0, h1⟩; apply hr; ext i; fin_cases i <;> simp [h0, h1]
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsw]
      simp [matrixTensorEquiv_tprod_apply, Fin.prod_univ_two, mul_comm]
    have hneg : (choiWitness * horodecki3x3 (5 - α)).trace.re < 0 := by
      rw [htr_eq (5 - α)]; linarith
    exact not_isSeparableMixed_of_witness choiWitness_nonneg_on_prod hneg hsep_swap
  exact ⟨h2, h3⟩

/-- Projective norm characterization of `horodecki3x3 α` (`fig:mixed-state-alpha-norm-eg-1`). -/
theorem schattenOneProjectiveNorm_horodecki3x3_eq_one_iff {α : ℝ} (h0 : 0 ≤ α) (h5 : α ≤ 5) :
    schattenOneProjectiveNorm (horodecki3x3 α) = 1 ↔ 2 ≤ α ∧ α ≤ 3 := by
  have htfae := separableMixed_tfae (isDensityMatrix_horodecki3x3 h0 h5)
  rw [← isSeparableMixed_horodecki3x3_iff α]
  exact (htfae.out 1 3).symm

theorem one_lt_schattenOneProjectiveNorm_horodecki3x3 {α : ℝ} (h0 : 0 ≤ α) (h5 : α ≤ 5)
    (hent : α < 2 ∨ 3 < α) :
    1 < schattenOneProjectiveNorm (horodecki3x3 α) := by
  have hge := one_le_schattenOneProjectiveNorm (isDensityMatrix_horodecki3x3 h0 h5)
  have hne : schattenOneProjectiveNorm (horodecki3x3 α) ≠ 1 := by
    intro h1
    rw [schattenOneProjectiveNorm_horodecki3x3_eq_one_iff h0 h5] at h1
    rcases hent with h | h <;> linarith
  exact lt_of_le_of_ne hge hne.symm

end Horodecki3x3

section DPS4x4

/-- State `|ψ₁⟩ = (|00⟩ + |11⟩ + √2|22⟩)/2` in the `4 ⊗ 4` DPS04 family (`main.tex:700`). -/
noncomputable def dpsPsi1 : EuclideanSpace ℂ (Fin 2 → Fin 4) :=
  ((2⁻¹ : ℝ) : ℂ) • (bipKet 0 0 + bipKet 1 1 + ((Real.sqrt 2 : ℝ) : ℂ) • bipKet 2 2)

/-- State `|ψ₂⟩ = (|01⟩ + |10⟩ + √2|33⟩)/2` in the `4 ⊗ 4` DPS04 family (`main.tex:701`). -/
noncomputable def dpsPsi2 : EuclideanSpace ℂ (Fin 2 → Fin 4) :=
  ((2⁻¹ : ℝ) : ℂ) • (bipKet 0 1 + bipKet 1 0 + ((Real.sqrt 2 : ℝ) : ℂ) • bipKet 3 3)

/-- Diagonal product-state mixture `σ` in the `4 ⊗ 4` DPS04 family (`main.tex:702-703`). -/
noncomputable def dpsSigma : Matrix (Fin 2 → Fin 4) (Fin 2 → Fin 4) ℂ :=
  ((8⁻¹ : ℝ) : ℂ) •
    (Cslib.Quantum.pureState (bipKet 0 2) + Cslib.Quantum.pureState (bipKet 0 3) +
     Cslib.Quantum.pureState (bipKet 1 2) + Cslib.Quantum.pureState (bipKet 1 3) +
     Cslib.Quantum.pureState (bipKet 2 0) + Cslib.Quantum.pureState (bipKet 2 1) +
     Cslib.Quantum.pureState (bipKet 3 0) + Cslib.Quantum.pureState (bipKet 3 1))

/-- **The `4 ⊗ 4` DPS04 one-parameter family** (`main.tex:695`):
`ρ_α = (1/(2 + α))(|ψ₁⟩⟨ψ₁| + |ψ₂⟩⟨ψ₂| + α σ)` for `α ≥ 0`. -/
noncomputable def dps4x4 (α : ℝ) : Matrix (Fin 2 → Fin 4) (Fin 2 → Fin 4) ℂ :=
  (((2 + α)⁻¹ : ℝ) : ℂ) •
    (Cslib.Quantum.pureState dpsPsi1 + Cslib.Quantum.pureState dpsPsi2 + (α : ℂ) • dpsSigma)

private theorem norm_dpsPsi1 : ‖dpsPsi1‖ = 1 := by
  have hsq : ‖dpsPsi1‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    let S : Finset (Fin 2 → Fin 4) := {![0, 0], ![1, 1], ![2, 2]}
    have hsum : ∑ p : Fin 2 → Fin 4, ‖dpsPsi1.ofLp p‖ ^ 2 =
        ∑ p ∈ S, ‖dpsPsi1.ofLp p‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro p _ hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [dpsPsi1, hp.1, hp.2.1, hp.2.2]
    rw [hsum]
    have h01 : (![0, 0] : Fin 2 → Fin 4) ∉ ({![1, 1], ![2, 2]} : Finset _) := by decide
    have h12 : (![1, 1] : Fin 2 → Fin 4) ∉ ({![2, 2]} : Finset _) := by decide
    simp only [S, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
    simp only [dpsPsi1, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, bipKet_apply, ↓reduceIte,
      show (![0, 0] : Fin 2 → Fin 4) ≠ ![1, 1] from by decide,
      show (![0, 0] : Fin 2 → Fin 4) ≠ ![2, 2] from by decide,
      show (![1, 1] : Fin 2 → Fin 4) ≠ ![0, 0] from by decide,
      show (![1, 1] : Fin 2 → Fin 4) ≠ ![2, 2] from by decide,
      show (![2, 2] : Fin 2 → Fin 4) ≠ ![0, 0] from by decide,
      show (![2, 2] : Fin 2 → Fin 4) ≠ ![1, 1] from by decide,
      mul_zero, add_zero, zero_add, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private theorem norm_dpsPsi2 : ‖dpsPsi2‖ = 1 := by
  have hsq : ‖dpsPsi2‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    let S : Finset (Fin 2 → Fin 4) := {![0, 1], ![1, 0], ![3, 3]}
    have hsum : ∑ p : Fin 2 → Fin 4, ‖dpsPsi2.ofLp p‖ ^ 2 =
        ∑ p ∈ S, ‖dpsPsi2.ofLp p‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro p _ hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [dpsPsi2, hp.1, hp.2.1, hp.2.2]
    rw [hsum]
    have h01 : (![0, 1] : Fin 2 → Fin 4) ∉ ({![1, 0], ![3, 3]} : Finset _) := by decide
    have h12 : (![1, 0] : Fin 2 → Fin 4) ∉ ({![3, 3]} : Finset _) := by decide
    simp only [S, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
    simp only [dpsPsi2, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, bipKet_apply, ↓reduceIte,
      show (![0, 1] : Fin 2 → Fin 4) ≠ ![1, 0] from by decide,
      show (![0, 1] : Fin 2 → Fin 4) ≠ ![3, 3] from by decide,
      show (![1, 0] : Fin 2 → Fin 4) ≠ ![0, 1] from by decide,
      show (![1, 0] : Fin 2 → Fin 4) ≠ ![3, 3] from by decide,
      show (![3, 3] : Fin 2 → Fin 4) ≠ ![0, 1] from by decide,
      show (![3, 3] : Fin 2 → Fin 4) ≠ ![1, 0] from by decide,
      mul_zero, add_zero, zero_add, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `dps4x4 α` is a valid density matrix for every `α ≥ 0` (`main.tex:695`). -/
theorem isDensityMatrix_dps4x4 {α : ℝ} (hα : 0 ≤ α) :
    Cslib.Quantum.IsDensityMatrix (dps4x4 α) := by
  have hsig : Cslib.Quantum.IsDensityMatrix dpsSigma := by
    refine ⟨?_, ?_⟩
    · have hc : (0 : ℂ) ≤ ((8⁻¹ : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
      exact (((((((Cslib.Quantum.posSemidef_pureState _).add
        (Cslib.Quantum.posSemidef_pureState _)).add
        (Cslib.Quantum.posSemidef_pureState _)).add
        (Cslib.Quantum.posSemidef_pureState _)).add
        (Cslib.Quantum.posSemidef_pureState _)).add
        (Cslib.Quantum.posSemidef_pureState _)).add
        (Cslib.Quantum.posSemidef_pureState _)).add
        (Cslib.Quantum.posSemidef_pureState _) |>.smul hc
    · simp only [dpsSigma, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
        Cslib.Quantum.trace_pureState, norm_bipKet]
      norm_num
  refine ⟨?_, ?_⟩
  · have hpos1 : (0 : ℂ) ≤ (((2 + α)⁻¹ : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (by linarith), rfl⟩
    have hpos2 : (0 : ℂ) ≤ (α : ℂ) := Complex.nonneg_iff.mpr ⟨hα, rfl⟩
    exact (((Cslib.Quantum.posSemidef_pureState dpsPsi1).add
      (Cslib.Quantum.posSemidef_pureState dpsPsi2)).add
      (hsig.posSemidef.smul hpos2)).smul hpos1
  · simp only [dps4x4, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
      Cslib.Quantum.trace_pureState, norm_dpsPsi1, norm_dpsPsi2, hsig.trace_eq_one]
    have hne : (2 + (α : ℂ)) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    push_cast
    field_simp [hne]
    ring

/-- **Entanglement of the `4 ⊗ 4` DPS04 family for all `α ≥ 0`** (`main.tex:705`,
`fig:mixed-state-alpha-norm-eg-2`): proved via the range criterion using 6 kernel vectors. -/
theorem not_isSeparableMixed_dps4x4 {α : ℝ} (hα : 0 ≤ α) :
    ¬ IsSeparableMixed (dps4x4 α) := by
  intro hsep
  obtain ⟨r, μ, u, v, hμ0, hdecomp⟩ := hsep.exists_bipartite_pure_decomp
  have hquad_pure : ∀ (w ψ : EuclideanSpace ℂ (Fin 2 → Fin 4)),
      ⟪w, (Cslib.Quantum.pureState ψ).toEuclideanLin w⟫_ℂ = ((‖⟪ψ, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
    fun w ψ ↦ by
      have hps : Cslib.Quantum.pureState ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
        ext p q; simp [Cslib.Quantum.pureState_apply, Matrix.vecMulVec_apply]
      rw [hps, toEuclideanLin_vecMulVec, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm w ψ,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hker_vanish : ∀ w : EuclideanSpace ℂ (Fin 2 → Fin 4),
      ⟪w, (dps4x4 α).toEuclideanLin w⟫_ℂ = 0 →
        ∀ k : Fin r, μ k ≠ 0 →
          ⟪hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 4) (⨂ₜ[ℂ] i : Fin 2, ![u k, v k] i), w⟫_ℂ =
            0 := by
    intro w hw0 k hμk
    have hre := congrArg Complex.re hw0
    rw [hdecomp, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum] at hre
    have hsum0 : ∑ j : Fin r, μ j *
        ‖⟪hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 4) (⨂ₜ[ℂ] i : Fin 2, ![u j, v j] i), w⟫_ℂ‖ ^ 2 =
        0 := by
      simpa only [map_smul, LinearMap.smul_apply, inner_smul_right, hquad_pure,
        Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] using hre
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hμ0 j) (sq_nonneg _)).mp hsum0 k (Finset.mem_univ k)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hμk))
  have heval_ket : ∀ (ψ : EuclideanSpace ℂ (Fin 2 → Fin 4)) (a b : Fin 4),
      ⟪ψ, bipKet a b⟫_ℂ = star (ψ.ofLp ![a, b]) := fun ψ a b ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single ![a, b]]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Check that 6 kernel vectors annihilate `dps4x4 α`
  have hann : ∀ w : EuclideanSpace ℂ (Fin 2 → Fin 4),
      ⟪dpsPsi1, w⟫_ℂ = 0 → ⟪dpsPsi2, w⟫_ℂ = 0 →
      w.ofLp ![0, 2] = 0 → w.ofLp ![0, 3] = 0 → w.ofLp ![1, 2] = 0 → w.ofLp ![1, 3] = 0 →
      w.ofLp ![2, 0] = 0 → w.ofLp ![2, 1] = 0 → w.ofLp ![3, 0] = 0 → w.ofLp ![3, 1] = 0 →
      ⟪w, (dps4x4 α).toEuclideanLin w⟫_ℂ = 0 := by
    intro w h1 h2 h02 h03 h12 h13 h20 h21 h30 h31
    have hket0 : ∀ a b : Fin 4, w.ofLp ![a, b] = 0 → ⟪bipKet a b, w⟫_ℂ = 0 := fun a b hab ↦ by
      rw [PiLp.inner_apply, Finset.sum_eq_single ![a, b]]
      · simp [hab]
      · intro p _ hp; simp [hp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [dps4x4, dpsSigma, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      inner_smul_right, inner_add_right, hquad_pure, h1, h2,
      hket0 0 2 h02, hket0 0 3 h03, hket0 1 2 h12, hket0 1 3 h13,
      hket0 2 0 h20, hket0 2 1 h21, hket0 3 0 h30, hket0 3 1 h31]
    simp
  have hprod_ket : ∀ (k : Fin r) (a b : Fin 4),
      ⟪hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 4) (⨂ₜ[ℂ] i : Fin 2, ![u k, v k] i),
        bipKet a b⟫_ℂ = star ((u k).ofLp a) * star ((v k).ofLp b) := fun k a b ↦ by
    rw [heval_ket]
    simp [hilbertTensorEquiv_tprod_apply, Fin.prod_univ_two, star_mul']
  have hinner_psi1_zero : ∀ k : Fin r, μ k ≠ 0 →
      ⟪hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 4) (⨂ₜ[ℂ] i : Fin 2, ![u k, v k] i), dpsPsi1⟫_ℂ =
        0 := by
    intro k hμk
    have h23 : star ((u k).ofLp 2) * star ((v k).ofLp 3) = 0 := by
      have hw := hker_vanish (bipKet 2 3) (hann _
        (by rw [heval_ket]; simp [dpsPsi1])
        (by rw [heval_ket]; simp [dpsPsi2])
        (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)) k hμk
      simpa [hprod_ket] using hw
    have h32 : star ((u k).ofLp 3) * star ((v k).ofLp 2) = 0 := by
      have hw := hker_vanish (bipKet 3 2) (hann _
        (by rw [heval_ket]; simp [dpsPsi1])
        (by rw [heval_ket]; simp [dpsPsi2])
        (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)) k hμk
      simpa [hprod_ket] using hw
    have h00_11 : star ((u k).ofLp 0) * star ((v k).ofLp 0) =
        star ((u k).ofLp 1) * star ((v k).ofLp 1) := by
      let w : EuclideanSpace ℂ (Fin 2 → Fin 4) := bipKet 0 0 - bipKet 1 1
      have hw0 : ⟪w, (dps4x4 α).toEuclideanLin w⟫_ℂ = 0 := hann w
        (by simp only [w, inner_sub_right, heval_ket]; simp [dpsPsi1])
        (by simp only [w, inner_sub_right, heval_ket]; simp [dpsPsi2])
        (by simp [w]) (by simp [w]) (by simp [w]) (by simp [w])
        (by simp [w]) (by simp [w]) (by simp [w]) (by simp [w])
      have hw := hker_vanish w hw0 k hμk
      simp only [w, inner_sub_right, hprod_ket] at hw
      exact sub_eq_zero.mp hw
    have h01_10 : star ((u k).ofLp 0) * star ((v k).ofLp 1) =
        star ((u k).ofLp 1) * star ((v k).ofLp 0) := by
      let w : EuclideanSpace ℂ (Fin 2 → Fin 4) := bipKet 0 1 - bipKet 1 0
      have hw0 : ⟪w, (dps4x4 α).toEuclideanLin w⟫_ℂ = 0 := hann w
        (by simp only [w, inner_sub_right, heval_ket]; simp [dpsPsi1])
        (by simp only [w, inner_sub_right, heval_ket]; simp [dpsPsi2])
        (by simp [w]) (by simp [w]) (by simp [w]) (by simp [w])
        (by simp [w]) (by simp [w]) (by simp [w]) (by simp [w])
      have hw := hker_vanish w hw0 k hμk
      simp only [w, inner_sub_right, hprod_ket] at hw
      exact sub_eq_zero.mp hw
    have h00_22 : ((Real.sqrt 2 : ℝ) : ℂ) * (star ((u k).ofLp 0) * star ((v k).ofLp 0)) =
        star ((u k).ofLp 2) * star ((v k).ofLp 2) := by
      let w : EuclideanSpace ℂ (Fin 2 → Fin 4) :=
        ((Real.sqrt 2 : ℝ) : ℂ) • bipKet 0 0 - bipKet 2 2
      have hw0 : ⟪w, (dps4x4 α).toEuclideanLin w⟫_ℂ = 0 := hann w
        (by simp only [w, inner_sub_right, inner_smul_right, heval_ket]
            simp [dpsPsi1, Complex.conj_ofReal]; ring)
        (by simp only [w, inner_sub_right, inner_smul_right, heval_ket]; simp [dpsPsi2])
        (by simp [w]) (by simp [w]) (by simp [w]) (by simp [w])
        (by simp [w]) (by simp [w]) (by simp [w]) (by simp [w])
      have hw := hker_vanish w hw0 k hμk
      simp only [w, inner_sub_right, inner_smul_right, hprod_ket] at hw
      exact sub_eq_zero.mp hw
    have h01_33 : ((Real.sqrt 2 : ℝ) : ℂ) * (star ((u k).ofLp 0) * star ((v k).ofLp 1)) =
        star ((u k).ofLp 3) * star ((v k).ofLp 3) := by
      let w : EuclideanSpace ℂ (Fin 2 → Fin 4) :=
        ((Real.sqrt 2 : ℝ) : ℂ) • bipKet 0 1 - bipKet 3 3
      have hw0 : ⟪w, (dps4x4 α).toEuclideanLin w⟫_ℂ = 0 := hann w
        (by simp only [w, inner_sub_right, inner_smul_right, heval_ket]; simp [dpsPsi1])
        (by simp only [w, inner_sub_right, inner_smul_right, heval_ket]
            simp [dpsPsi2, Complex.conj_ofReal]; ring)
        (by simp [w]) (by simp [w]) (by simp [w]) (by simp [w])
        (by simp [w]) (by simp [w]) (by simp [w]) (by simp [w])
      have hw := hker_vanish w hw0 k hμk
      simp only [w, inner_sub_right, inner_smul_right, hprod_ket] at hw
      exact sub_eq_zero.mp hw
    have h00_zero : star ((u k).ofLp 0) * star ((v k).ofLp 0) = 0 := by
      by_contra hne
      have hu0 : star ((u k).ofLp 0) ≠ 0 := left_ne_zero_of_mul hne
      have hmul0 : (2 : ℂ) * ((star ((u k).ofLp 0) * star ((v k).ofLp 0)) *
          (star ((u k).ofLp 0) * star ((v k).ofLp 1))) = 0 := by
        have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
          norm_cast; exact Real.mul_self_sqrt (by norm_num)
        calc (2 : ℂ) * ((star ((u k).ofLp 0) * star ((v k).ofLp 0)) *
              (star ((u k).ofLp 0) * star ((v k).ofLp 1)))
            = (((Real.sqrt 2 : ℝ) : ℂ) * (star ((u k).ofLp 0) * star ((v k).ofLp 0))) *
                (((Real.sqrt 2 : ℝ) : ℂ) * (star ((u k).ofLp 0) * star ((v k).ofLp 1))) := by
              rw [← hsq2]; ring
          _ = (star ((u k).ofLp 2) * star ((v k).ofLp 2)) *
                (star ((u k).ofLp 3) * star ((v k).ofLp 3)) := by rw [h00_22, h01_33]
          _ = (star ((u k).ofLp 2) * star ((v k).ofLp 3)) *
                (star ((u k).ofLp 3) * star ((v k).ofLp 2)) := by ring
          _ = 0 := by rw [h23, h32, mul_zero]
      have h01_0 : star ((u k).ofLp 0) * star ((v k).ofLp 1) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (by norm_num))).resolve_left hne
      have hv1 : star ((v k).ofLp 1) = 0 := (mul_eq_zero.mp h01_0).resolve_left hu0
      rw [hv1, mul_zero] at h00_11
      exact hne h00_11
    have h11_zero : star ((u k).ofLp 1) * star ((v k).ofLp 1) = 0 := h00_11.symm.trans h00_zero
    have h22_zero : star ((u k).ofLp 2) * star ((v k).ofLp 2) = 0 := by
      rw [← h00_22, h00_zero, mul_zero]
    simp only [dpsPsi1, inner_smul_right, inner_add_right, hprod_ket, h00_zero, h11_zero, h22_zero,
      mul_zero, add_zero]
  have hlhs_zero : (⟪dpsPsi1, (dps4x4 α).toEuclideanLin dpsPsi1⟫_ℂ).re = 0 := by
    rw [hdecomp, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, hquad_pure, Complex.re_ofReal_mul,
      Complex.ofReal_re]
    by_cases hμk : μ k = 0
    · simp [hμk]
    · simp [hinner_psi1_zero k hμk]
  have hlhs_pos : 0 < (⟪dpsPsi1, (dps4x4 α).toEuclideanLin dpsPsi1⟫_ℂ).re := by
    have horth12 : ⟪dpsPsi2, dpsPsi1⟫_ℂ = 0 := by
      have heval : ∀ a b : Fin 4, ⟪bipKet a b, dpsPsi1⟫_ℂ = dpsPsi1.ofLp ![a, b] := fun a b ↦ by
        rw [PiLp.inner_apply, Finset.sum_eq_single ![a, b]]
        · simp
        · intro p _ hp; simp [hp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [dpsPsi2, inner_smul_left, inner_add_left, heval]
      simp [dpsPsi1]
    have horth_sig : ∀ a b : Fin 4, dpsPsi1.ofLp ![a, b] = 0 → ⟪bipKet a b, dpsPsi1⟫_ℂ = 0 :=
      fun a b hab ↦ by
        rw [PiLp.inner_apply, Finset.sum_eq_single ![a, b]]
        · simp [hab]
        · intro p _ hp; simp [hp]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have h11 : ⟪dpsPsi1, dpsPsi1⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_dpsPsi1]; norm_num
    simp only [dps4x4, dpsSigma, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      inner_smul_right, inner_add_right, hquad_pure, h11, horth12,
      horth_sig 0 2 (by simp [dpsPsi1]), horth_sig 0 3 (by simp [dpsPsi1]),
      horth_sig 1 2 (by simp [dpsPsi1]), horth_sig 1 3 (by simp [dpsPsi1]),
      horth_sig 2 0 (by simp [dpsPsi1]), horth_sig 2 1 (by simp [dpsPsi1]),
      horth_sig 3 0 (by simp [dpsPsi1]), horth_sig 3 1 (by simp [dpsPsi1])]
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero, add_zero, mul_zero,
      norm_one, one_pow, Complex.ofReal_one, mul_one, Complex.ofReal_re]
    exact inv_pos.mpr (by linarith)
  linarith

/-- For every `α ≥ 0`, `‖dps4x4 α‖_{(S_1)^{⊗_π}} > 1` (`fig:mixed-state-alpha-norm-eg-2`). -/
theorem one_lt_schattenOneProjectiveNorm_dps4x4 {α : ℝ} (hα : 0 ≤ α) :
    1 < schattenOneProjectiveNorm (dps4x4 α) := by
  have hdm := isDensityMatrix_dps4x4 hα
  have hge := one_le_schattenOneProjectiveNorm hdm
  have hne : schattenOneProjectiveNorm (dps4x4 α) ≠ 1 := by
    intro h1
    exact not_isSeparableMixed_dps4x4 hα (((separableMixed_tfae hdm).out 3 1).mp h1)
  exact lt_of_le_of_ne hge hne.symm

end DPS4x4

section ZZZG3x3

/-- **The `3 ⊗ 3` ZZZG08 (Horodecki 1997) state `ρ(a)`** (`main.tex:717-729`), written via its
explicit positive rank-one spectral decomposition for `0 < a < 1`. -/
noncomputable def zzzg3x3 (a : ℝ) : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  let phiA : EuclideanSpace ℂ (Fin 2 → Fin 3) :=
    ((Real.sqrt ((1 + a) / 2) : ℝ) : ℂ) • bipKet 2 0 +
      ((Real.sqrt ((1 - a) / 2) : ℝ) : ℂ) • bipKet 2 2
  (((8 * a + 1)⁻¹ : ℝ) : ℂ) •
    (((3 * a : ℝ) : ℂ) • Cslib.Quantum.pureState psiPlus3 +
      (a : ℂ) • (Cslib.Quantum.pureState (bipKet 0 1) + Cslib.Quantum.pureState (bipKet 0 2) +
        Cslib.Quantum.pureState (bipKet 1 0) + Cslib.Quantum.pureState (bipKet 1 2) +
        Cslib.Quantum.pureState (bipKet 2 1)) +
      Cslib.Quantum.pureState phiA)

/-- **White-noise mixture `ρ(a, p) = p ρ(a) + (1 - p) I/9`** (`main.tex:734`,
`fig:mixed-state-rho-a-p`). -/
noncomputable def zzzg3x3Noisy (a p : ℝ) : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  (p : ℂ) • zzzg3x3 a + (((1 - p) / 9 : ℝ) : ℂ) • (1 : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ)

/-- Entrywise verification that `zzzg3x3 a` matches the explicit `9 × 9` matrix in
`main.tex:717-729`. -/
theorem zzzg3x3_apply_20_22 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    zzzg3x3 a ![2, 0] ![2, 2] =
      (((8 * a + 1)⁻¹ * (Real.sqrt (1 - a ^ 2) / 2) : ℝ) : ℂ) := by
  simp only [zzzg3x3, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Cslib.Quantum.pureState_apply, psiPlus3, PiLp.smul_apply, PiLp.add_apply, bipKet_apply]
  have hne : ∀ (x y : Fin 3), (![2, 0] : Fin 2 → Fin 3) = ![x, y] ↔ x = 2 ∧ y = 0 := fun x y ↦
    ⟨fun h ↦ ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩,
     fun ⟨h1, h2⟩ ↦ by ext i; fin_cases i <;> simp [h1, h2]⟩
  have hne2 : ∀ (x y : Fin 3), (![2, 2] : Fin 2 → Fin 3) = ![x, y] ↔ x = 2 ∧ y = 2 := fun x y ↦
    ⟨fun h ↦ ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩,
     fun ⟨h1, h2⟩ ↦ by ext i; fin_cases i <;> simp [h1, h2]⟩
  simp only [hne, hne2]
  norm_num
  left
  rw [← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    div_mul_div_comm, ← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 + a),
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    show (1 + a) * (1 - a) = 1 - a ^ 2 by ring, Complex.ofReal_div, Complex.ofReal_ofNat]

/-- `zzzg3x3 a` is a valid density matrix for every `0 < a < 1` (`main.tex:717-731`). -/
theorem isDensityMatrix_zzzg3x3 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Cslib.Quantum.IsDensityMatrix (zzzg3x3 a) := by
  have hphiA_norm : ‖((Real.sqrt ((1 + a) / 2) : ℝ) : ℂ) • bipKet (d := 3) 2 0 +
      ((Real.sqrt ((1 - a) / 2) : ℝ) : ℂ) • bipKet (d := 3) 2 2‖ = 1 := by
    let phiA : EuclideanSpace ℂ (Fin 2 → Fin 3) :=
      ((Real.sqrt ((1 + a) / 2) : ℝ) : ℂ) • bipKet 2 0 +
        ((Real.sqrt ((1 - a) / 2) : ℝ) : ℂ) • bipKet 2 2
    change ‖phiA‖ = 1
    have hsq : ‖phiA‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      let S : Finset (Fin 2 → Fin 3) := {![2, 0], ![2, 2]}
      have hsum : ∑ p : Fin 2 → Fin 3, ‖phiA.ofLp p‖ ^ 2 = ∑ p ∈ S, ‖phiA.ofLp p‖ ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro p _ hp
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [phiA, hp.1, hp.2]
      rw [hsum, Finset.sum_pair (by decide : (![2, 0] : Fin 2 → Fin 3) ≠ ![2, 2])]
      simp only [phiA, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bipKet_apply, ↓reduceIte,
        show (![2, 0] : Fin 2 → Fin 3) ≠ ![2, 2] from by decide,
        show (![2, 2] : Fin 2 → Fin 3) ≠ ![2, 0] from by decide,
        mul_one, mul_zero, add_zero, zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (1 + a) / 2),
        Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (1 - a) / 2)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  refine ⟨?_, ?_⟩
  · have hc0 : (0 : ℂ) ≤ (((8 * a + 1)⁻¹ : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact inv_nonneg.mpr (by linarith), rfl⟩
    have hc1 : (0 : ℂ) ≤ ((3 * a : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith, rfl⟩
    have hc2 : (0 : ℂ) ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨ha0.le, rfl⟩
    exact (((Cslib.Quantum.posSemidef_pureState psiPlus3).smul hc1).add
      (((((Cslib.Quantum.posSemidef_pureState _).add
        (Cslib.Quantum.posSemidef_pureState _)).add
        (Cslib.Quantum.posSemidef_pureState _)).add
        (Cslib.Quantum.posSemidef_pureState _)).add
        (Cslib.Quantum.posSemidef_pureState _) |>.smul hc2)).add
      (Cslib.Quantum.posSemidef_pureState _) |>.smul hc0
  · simp only [zzzg3x3, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
      Cslib.Quantum.trace_pureState, norm_psiPlus3, norm_bipKet, hphiA_norm]
    have hne : (8 * (a : ℂ) + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    push_cast
    field_simp [hne]
    ring

/-- The noisy family `zzzg3x3Noisy a p` is a valid density matrix for `0 < a < 1`, `0 ≤ p ≤ 1`. -/
theorem isDensityMatrix_zzzg3x3Noisy {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Cslib.Quantum.IsDensityMatrix (zzzg3x3Noisy a p) := by
  have h1 : Cslib.Quantum.IsDensityMatrix (zzzg3x3 a) := isDensityMatrix_zzzg3x3 ha0 ha1
  refine ⟨?_, ?_⟩
  · have hpC : (0 : ℂ) ≤ (p : ℂ) := Complex.nonneg_iff.mpr ⟨hp0, rfl⟩
    have hqC : (0 : ℂ) ≤ (((1 - p) / 9 : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith, rfl⟩
    exact (h1.posSemidef.smul hpC).add (Matrix.PosSemidef.one.smul hqC)
  · simp only [zzzg3x3Noisy, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, h1.trace_eq_one,
      Matrix.trace_one, Fintype.card_pi, Fin.prod_univ_two, Fintype.card_fin]
    push_cast
    ring

/-- At `p = 0`, `zzzg3x3Noisy a 0 = I/9` is maximally mixed, separable, and has projective norm
`1`. -/
theorem isSeparableMixed_zzzg3x3Noisy_zero (a : ℝ) :
    IsSeparableMixed (zzzg3x3Noisy a 0) := by
  have hI3 : Cslib.Quantum.IsDensityMatrix (((3⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    refine ⟨Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩), ?_⟩
    simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  refine ⟨1, fun _ ↦ 1, fun _ _ ↦ ((3⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ),
    fun _ ↦ zero_le_one, by simp, fun _ _ ↦ hI3, ?_⟩
  ext p q
  simp only [zzzg3x3Noisy, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Fin.sum_univ_one, matrixTensorEquiv_tprod_apply, Fin.prod_univ_two, Complex.ofReal_zero,
    zero_mul, zero_add, Complex.ofReal_one, one_mul, sub_zero]
  by_cases hpq : p = q
  · subst hpq; simp; norm_num
  · have hne : ¬ (p 0 = q 0 ∧ p 1 = q 1) := by
      rintro ⟨h0, h1⟩; apply hpq; ext i; fin_cases i <;> simp [h0, h1]
    by_cases h0 : p 0 = q 0
    · have h1 : p 1 ≠ q 1 := fun h ↦ hne ⟨h0, h⟩
      simp [hpq, h0, h1]
    · simp [hpq, h0]

theorem schattenOneProjectiveNorm_zzzg3x3Noisy_zero (a : ℝ) :
    schattenOneProjectiveNorm (zzzg3x3Noisy a 0) = 1 :=
  ((separableMixed_tfae (isSeparableMixed_zzzg3x3Noisy_zero a).isDensityMatrix).out 1 3).mp
    (isSeparableMixed_zzzg3x3Noisy_zero a)

end ZZZG3x3

section JointNonVacuityWitnesses

/-- Joint non-vacuity witness for `IsReasonableCrossnorm`, `IsSeparablePure`,
`isSeparablePure_iff_injectiveNorm_and_projectiveNorm`, and `geometricMeasureOfEntanglement`
on non-degenerate 2-qubit Hilbert spaces. -/
theorem witness_pure_separability_and_crossnorm :
    IsReasonableCrossnorm (hilbertTensorSeminorm (𝕜 := ℂ) (fun _ : Fin 2 ↦ Fin 2)) ∧
    ‖hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 2) separableTwoQubit‖ = 1 ∧
    IsSeparablePure separableTwoQubit ∧
    ‖hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 2) bellTensor‖ = 1 ∧
    ¬ IsSeparablePure bellTensor :=
  ⟨isReasonableCrossnorm_hilbertTensorSeminorm _,
   le_antisymm
     ((hilbertNorm_le_projectiveNorm _ _).trans_eq projectiveNorm_separableTwoQubit)
     (injectiveNorm_separableTwoQubit.symm.trans_le (injectiveNorm_le_hilbertNorm _ _)),
   isSeparablePure_separableTwoQubit,
   norm_bellTensor,
   not_isSeparablePure_bellTensor⟩

/-- Joint non-vacuity witness for `IsSymmetricTensor` and `exists_symmetric_decomp_complex`
on a non-degenerate entangled symmetric 3-qubit tensor (`wTensor ℂ`). -/
theorem witness_symmetric_tensor :
    IsSymmetricTensor (hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (wTensor ℂ)) ∧
    hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (wTensor ℂ) ≠ 0 := by
  refine ⟨fun σ idx ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hilbertTensorEquiv_wTensor_apply, hilbertTensorEquiv_wTensor_apply]
    have hcard : ∀ f : Fin 3 → Fin 2,
        (Finset.univ.filter fun i : Fin 3 ↦ f i = 1).card = 1 ↔
          (f = ![0, 0, 1] ∨ f = ![0, 1, 0] ∨ f = ![1, 0, 0]) := fun f ↦ by
      have hf : f = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
      rw [hf]
      generalize f 0 = a, f 1 = b, f 2 = c
      decide +revert
    have hsum : ∀ f : Fin 3 → Fin 2,
        ((if f = ![0, 0, 1] then (1 : ℂ) else 0) + (if f = ![0, 1, 0] then 1 else 0) +
          (if f = ![1, 0, 0] then 1 else 0)) =
          if (Finset.univ.filter fun i : Fin 3 ↦ f i = 1).card = 1 then 1 else 0 := fun f ↦ by
      simp_rw [hcard]
      have h01 : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] := by decide
      have h02 : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] := by decide
      have h12 : (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![1, 0, 0] := by decide
      by_cases hf1 : f = ![0, 0, 1]
      · subst hf1; simp [h01, h02]
      · by_cases hf2 : f = ![0, 1, 0]
        · subst hf2; simp [hf1, h12]
        · by_cases hf3 : f = ![1, 0, 0]
          · subst hf3; simp [hf1, hf2]
          · simp [hf1, hf2, hf3]
    rw [hsum (idx ∘ σ), hsum idx]
    have hcard_eq : (Finset.univ.filter fun i : Fin 3 ↦ (idx ∘ σ) i = 1).card =
        (Finset.univ.filter fun i : Fin 3 ↦ idx i = 1).card := by
      refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact σ.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨σ.symm j, by simp [hj], by simp⟩
    rw [hcard_eq]
  · have hval := congrArg (fun x : EuclideanSpace ℂ (Fin 3 → Fin 2) ↦ x.ofLp ![0, 0, 1]) h0
    rw [hilbertTensorEquiv_wTensor_apply] at hval
    simp only [PiLp.zero_apply, ↓reduceIte,
      show (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
      show (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide, add_zero, mul_one] at hval
    have hre := congrArg Complex.re hval
    simp at hre

/-- Joint non-vacuity witness for **Theorem 4**, **Proposition 5**, and **Corollary 6** on
non-degenerate finite-dimensional spaces (`horodecki3x3 2` separable, `horodecki3x3 1` entangled,
and `realProjectiveNorm` on `ℝ^{2 × 2}`). -/
theorem witness_mixed_and_nuclearRank :
    IsSeparableMixed (horodecki3x3 2) ∧
    Cslib.Quantum.IsDensityMatrix (horodecki3x3 1) ∧
    ¬ IsSeparableMixed (horodecki3x3 1) ∧
    IsCompact (normExtremePoints (realProjectiveNorm (fun _ : Fin 2 ↦ 2))) :=
  ⟨(isSeparableMixed_horodecki3x3_iff 2).mpr ⟨le_rfl, by norm_num⟩,
   isDensityMatrix_horodecki3x3 (by norm_num) (by norm_num),
   mt (isSeparableMixed_horodecki3x3_iff 1).mp (by norm_num),
   isCompact_extremePoints_realProjectiveUnitBall _⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2508_07933
