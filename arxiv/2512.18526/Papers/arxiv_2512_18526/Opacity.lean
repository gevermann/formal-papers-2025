module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Read-Only Opacity and
   Restricted-Access Inference on Quantum Memories via U-QRAM", arXiv:2512.18526,
   https://arxiv.org/abs/2512.18526. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18526.Helstrom
public import Papers.arxiv_2512_18526.Uqram
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Matrix.PosDef

/-!
# Read-Only Opacity, Entanglement-Breaking, and Quantitative Bounds

This module formalizes Section 4 and Appendix A of Leonardo Bohac, *"Read-Only Opacity and
Restricted-Access Inference on Quantum Memories via U-QRAM"* (`arXiv:2512.18526`):

* Lemma 4.1 (`lem:commute`): commutation of `Id_S ⊗ D` with conjugation by `Ũ` and with every
  local CPTP channel `E ⊗ Id_M`.
* Theorem 4.2 (`thm:opacity`, `eq:mixture`): read-only opacity / dephasing reduction
  `σ(ρ_M) = σ(D(ρ_M)) = ∑ m, p(m) σ_m` and indistinguishability of memory states sharing the
  same truth-table diagonal.
* Corollary 4.3 (`cor:eb`): measure-and-prepare form and entanglement-breaking property of the
  induced memory-to-accessible channel `Φ`.
* Remark 4.4: extension of dephasing reduction to joint memory-reference states `ρ_{MQ}`.
* Remark 4.5: universal total-variation upper bound `½ ‖σ^(0) - σ^(1)‖₁ ≤ TV(p₀, p₁)`.
* Proposition 4.6 (`prop:quant`, proved in Appendix A): tightness of the TV bound via the
  positive/negative difference mixtures `τ₊, τ₋`, and the output-dimension obstruction
  `P_succ⋆ ≤ d / K` for `K`-hypothesis identification.
-/

public section

namespace Papers.arxiv_2512_18526

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker Cslib.Probability.PMF

/-! ### Lemma 4.1: Commutation with dephasing -/

/-- Entrywise action of `Id_S ⊗ D`: it retains blocks diagonal in `M` and zeros off-diagonal
blocks in `M`. -/
lemma idTensor_dephase_apply {S M : Type*} [Fintype S] [Fintype M] [DecidableEq M]
    (X : Matrix (S × M) (S × M) ℂ) (s₁ s₂ : S) (m₁ m₂ : M) :
    (CPTPMap.idTensor S (dephase M)) X (s₁, m₁) (s₂, m₂) =
      if m₁ = m₂ then X (s₁, m₁) (s₂, m₂) else 0 := by
  rw [CPTPMap.idTensor_eq, idTensor_apply]
  exact dephase_apply (X.submatrix (s₁, ·) (s₂, ·)) m₁ m₂

/-- Projector-sum representation of `Id_S ⊗ D`:
`(Id_S ⊗ D)(X) = ∑ m, (Id_S ⊗ |m⟩⟨m|) X (Id_S ⊗ |m⟩⟨m|)` (`main.tex`, proof of Lemma 4.1). -/
lemma idTensor_dephase_eq_sum_proj {S M : Type*} [Fintype S] [Fintype M]
    [DecidableEq S] [DecidableEq M] (X : Matrix (S × M) (S × M) ℂ) :
    (CPTPMap.idTensor S (dephase M)) X =
      ∑ m : M,
        ((1 : Matrix S S ℂ) ⊗ₖ pureState (ket m)) * X *
          ((1 : Matrix S S ℂ) ⊗ₖ pureState (ket m)) := by
  ext ⟨s₁, m₁⟩ ⟨s₂, m₂⟩
  rw [idTensor_dephase_apply, Matrix.sum_apply]
  have hterm : ∀ m : M,
      (((1 : Matrix S S ℂ) ⊗ₖ pureState (ket m)) * X *
          ((1 : Matrix S S ℂ) ⊗ₖ pureState (ket m))) (s₁, m₁) (s₂, m₂) =
        if m₁ = m ∧ m₂ = m then X (s₁, m) (s₂, m) else 0 := fun m ↦ by
    have hL : ∀ p : S × M,
        (((1 : Matrix S S ℂ) ⊗ₖ pureState (ket m)) * X) (s₁, m₁) p =
          if m₁ = m then X (s₁, m) p else 0 := fun p ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s₁]
      · rw [Finset.sum_eq_single m]
        · simp [kroneckerMap_apply, pureState_ket_eq_single, Matrix.single]
          by_cases h : m₁ = m
          · subst h; simp
          · simp [h, Ne.symm h]
        · intro k _ hk
          simp [kroneckerMap_apply, pureState_ket_eq_single, Matrix.single, Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ m)).elim
      · intro s _ hs
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [kroneckerMap_apply, Ne.symm hs]
      · intro h; exact (h (Finset.mem_univ s₁)).elim
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hL]
    rw [Finset.sum_eq_single s₂]
    · rw [Finset.sum_eq_single m]
      · simp only [kroneckerMap_apply, Matrix.one_apply_eq, pureState_ket_eq_single,
          Matrix.single, Matrix.of_apply, true_and, one_mul]
        by_cases h₁ : m₁ = m
        · subst h₁
          by_cases h₂ : m₂ = m₁
          · subst h₂; simp
          · simp [h₂, Ne.symm h₂]
        · by_cases h₂ : m₂ = m
          · subst h₂; simp [h₁]
          · simp [h₁]
      · intro k _ hk
        simp [kroneckerMap_apply, pureState_ket_eq_single, Matrix.single, Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ m)).elim
    · intro s _ hs
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [kroneckerMap_apply, hs]
    · intro h; exact (h (Finset.mem_univ s₂)).elim
  simp_rw [hterm]
  by_cases h : m₁ = m₂
  · subst h
    rw [Finset.sum_eq_single m₁]
    · simp
    · intro m _ hm; simp [Ne.symm hm]
    · intro h'; exact (h' (Finset.mem_univ m₁)).elim
  · simp only [h, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have : ¬(m₁ = m ∧ m₂ = m) := fun ⟨h₁, h₂⟩ ↦ h (h₁.trans h₂.symm)
    simp [this]

/-- **Lemma 4.1 (`lem:commute`, part 1)**: Conjugation by the extended read unitary `Ũ` commutes
with `Id_S ⊗ D` on all operators on `S ⊗ M`. -/
theorem commute_dephase_extendedUqram (n : ℕ) (R : Type*) [Fintype R] [DecidableEq R]
    (X : Matrix (Accessible n R × TruthTable n) (Accessible n R × TruthTable n) ℂ) :
    (CPTPMap.idTensor (Accessible n R) (dephase (TruthTable n)))
        (extendedUqramUnitary n R * X * (extendedUqramUnitary n R)ᴴ) =
      extendedUqramUnitary n R *
        ((CPTPMap.idTensor (Accessible n R) (dephase (TruthTable n))) X) *
        (extendedUqramUnitary n R)ᴴ := by
  rw [idTensor_dephase_eq_sum_proj, idTensor_dephase_eq_sum_proj, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcomm := extendedUqramUnitary_commute_proj n R m
  have hcommH :
      ((1 : Matrix (Accessible n R) (Accessible n R) ℂ) ⊗ₖ pureState (ket m)) *
          (extendedUqramUnitary n R)ᴴ =
        (extendedUqramUnitary n R)ᴴ *
          ((1 : Matrix (Accessible n R) (Accessible n R) ℂ) ⊗ₖ pureState (ket m)) := by
    rw [extendedUqramUnitary_isHermitian]
    exact hcomm
  calc ((1 ⊗ₖ pureState (ket m)) *
          (extendedUqramUnitary n R * X * (extendedUqramUnitary n R)ᴴ) *
          (1 ⊗ₖ pureState (ket m)))
      = ((1 ⊗ₖ pureState (ket m)) * extendedUqramUnitary n R) * X *
          ((extendedUqramUnitary n R)ᴴ * (1 ⊗ₖ pureState (ket m))) := by
        simp only [Matrix.mul_assoc]
    _ = (extendedUqramUnitary n R * (1 ⊗ₖ pureState (ket m))) * X *
          ((1 ⊗ₖ pureState (ket m)) * (extendedUqramUnitary n R)ᴴ) := by
        rw [hcomm, ← hcommH]
    _ = extendedUqramUnitary n R *
          ((1 ⊗ₖ pureState (ket m)) * X * (1 ⊗ₖ pureState (ket m))) *
          (extendedUqramUnitary n R)ᴴ := by
        simp only [Matrix.mul_assoc]

/-- **Lemma 4.1 (`lem:commute`, part 2)**: Any CPTP map `E` acting only on `S` commutes with
`Id_S ⊗ D`. -/
theorem commute_dephase_localChannel {S M : Type*} [Fintype S] [Fintype M] [DecidableEq M]
    (E : CPTPMap S S) (X : Matrix (S × M) (S × M) ℂ) :
    (CPTPMap.idTensor S (dephase M)) ((E.tensorId M) X) =
      (E.tensorId M) ((CPTPMap.idTensor S (dephase M)) X) := by
  simp only [CPTPMap.idTensor_eq, CPTPMap.tensorId_eq]
  exact idTensor_tensorId_comm E.toLinearMap (dephase M).toLinearMap X

/-! ### Theorem 4.2: Read-only opacity / dephasing reduction -/

/-- Each prefix `k`-query evolution commutes with `Id_S ⊗ D`. -/
private lemma commute_dephase_jointChannelPrefix {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t : ℕ} (P : ReadOnlyProtocol n R t) :
    ∀ (k : ℕ) (hk : k ≤ t)
      (X : Matrix (Accessible n R × TruthTable n) (Accessible n R × TruthTable n) ℂ),
      (CPTPMap.idTensor (Accessible n R) (dephase (TruthTable n))) (P.jointChannelPrefix k hk X) =
        P.jointChannelPrefix k hk
          ((CPTPMap.idTensor (Accessible n R) (dephase (TruthTable n))) X)
  | 0, hk, X => by
    rw [ReadOnlyProtocol.jointChannelPrefix_zero, CPTPMap.id_apply, CPTPMap.id_apply]
  | k + 1, hk, X => by
    rw [ReadOnlyProtocol.jointChannelPrefix_succ, CPTPMap.comp_apply, CPTPMap.comp_apply,
      CPTPMap.comp_apply, CPTPMap.comp_apply, CPTPMap.ofUnitary_apply, CPTPMap.ofUnitary_apply]
    rw [commute_dephase_localChannel, commute_dephase_extendedUqram,
      commute_dephase_jointChannelPrefix P k (Nat.le_of_succ_le hk)]

/-- The overall joint CPTP evolution `W` of any read-only `t`-query protocol commutes with
`Id_S ⊗ D` (`main.tex`, proof of Theorem 4.2). -/
theorem commute_dephase_jointChannel {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t)
    (X : Matrix (Accessible n R × TruthTable n) (Accessible n R × TruthTable n) ℂ) :
    (CPTPMap.idTensor (Accessible n R) (dephase (TruthTable n))) (P.jointChannel X) =
      P.jointChannel ((CPTPMap.idTensor (Accessible n R) (dephase (TruthTable n))) X) := by
  rw [ReadOnlyProtocol.jointChannel_eq_prefix]
  exact commute_dephase_jointChannelPrefix P t le_rfl X

/-- Tracing out `M` is invariant under dephasing on `M`:
`Tr_M ∘ (Id_S ⊗ D) = Tr_M` (`main.tex`, proof of Theorem 4.2). -/
theorem partialTraceRight_idTensor_dephase {S M : Type*} [Fintype S] [Fintype M] [DecidableEq M]
    (X : Matrix (S × M) (S × M) ℂ) :
    Cslib.Quantum.partialTraceRight ((CPTPMap.idTensor S (dephase M)) X) =
      Cslib.Quantum.partialTraceRight X := by
  ext s₁ s₂
  simp only [Cslib.Quantum.partialTraceRight_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [idTensor_dephase_apply]

/-- **Theorem 4.2 (`thm:opacity`, dephasing reduction)**: For any read-only `t`-query protocol,
the induced accessible state depends on `ρ_M` only through its dephased diagonal `D(ρ_M)`:
`σ(ρ_M) = σ(D(ρ_M))`. -/
theorem readOnly_opacity_dephasing {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t) (ρM : Matrix (TruthTable n) (TruthTable n) ℂ) :
    P.inducedState ρM = P.inducedState (dephase (TruthTable n) ρM) := by
  rw [P.inducedState_eq, P.inducedState_eq,
    ← partialTraceRight_idTensor_dephase (P.jointChannel (P.initState ⊗ₖ ρM)),
    commute_dephase_jointChannel]
  have hkr : (CPTPMap.idTensor (Accessible n R) (dephase (TruthTable n)))
      (P.initState ⊗ₖ ρM) = P.initState ⊗ₖ dephase (TruthTable n) ρM := by
    rw [CPTPMap.idTensor_eq, idTensor_kronecker, CPTPMap.coe_toLinearMap]
  rw [hkr]

/-- **Theorem 4.2 (`thm:opacity`, eq. `eq:mixture`)**: Linear mixture decomposition
`σ(ρ_M) = ∑ m, (ρ_M m m) • σ_m`, where `σ_m = σ(|m⟩⟨m|)` is determined solely by the protocol. -/
theorem readOnly_opacity_mixture_complex {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t) (ρM : Matrix (TruthTable n) (TruthTable n) ℂ) :
    P.inducedState ρM = ∑ m : TruthTable n, ρM m m • P.basisInducedState m := by
  rw [readOnly_opacity_dephasing P ρM, dephase_eq_sum_diag_pureState,
    ReadOnlyProtocol.inducedState_eq_inducedChannel, P.inducedChannel.map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [P.inducedChannel.map_smul, ← ReadOnlyProtocol.inducedState_eq_inducedChannel,
    ← ReadOnlyProtocol.basisInducedState_eq]

/-- **Theorem 4.2 (`thm:opacity`, eq. `eq:mixture` for density matrices)**: For any memory density
operator `ρ_M`, `σ(ρ_M) = ∑ m, p(m) σ_m` with `p(m) = ⟨m|ρ_M|m⟩` and `σ_m` a density operator
independent of `ρ_M`. -/
theorem readOnly_opacity_mixture {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t) {ρM : Matrix (TruthTable n) (TruthTable n) ℂ}
    (hρM : IsDensityMatrix ρM) :
    P.inducedState ρM =
      ∑ m : TruthTable n, (truthTableProb ρM m : ℂ) • P.basisInducedState m := by
  rw [readOnly_opacity_mixture_complex]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [diag_eq_ofReal_truthTableProb hρM.posSemidef m]

/-- **Theorem 4.2 (`thm:opacity`, indistinguishability corollary)**: No read-only protocol can
distinguish two memory states that share the same diagonal in the truth-table basis. -/
theorem readOnly_opacity_indistinguishable_of_same_diagonal {n : ℕ} {R : Type*} [Fintype R]
    [DecidableEq R] {t : ℕ} (P : ReadOnlyProtocol n R t)
    {ρ₀ ρ₁ : Matrix (TruthTable n) (TruthTable n) ℂ}
    (hdiag : ∀ m : TruthTable n, ρ₀ m m = ρ₁ m m) :
    P.inducedState ρ₀ = P.inducedState ρ₁ := by
  rw [readOnly_opacity_mixture_complex P ρ₀, readOnly_opacity_mixture_complex P ρ₁]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hdiag m]

/-! ### Corollary 4.3: Measure-and-prepare form and entanglement-breaking -/

/-- **Corollary 4.3 (`cor:eb`, measure-and-prepare form)**: The induced memory-to-accessible
channel has the classical-to-quantum form `Φ(ρ_M) = ∑ m, Tr(|m⟩⟨m| ρ_M) • σ_m`. -/
theorem inducedChannel_measure_and_prepare {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t : ℕ} (P : ReadOnlyProtocol n R t) (ρM : Matrix (TruthTable n) (TruthTable n) ℂ) :
    P.inducedChannel ρM =
      ∑ m : TruthTable n, (pureState (ket m) * ρM).trace • P.basisInducedState m := by
  rw [← ReadOnlyProtocol.inducedState_eq_inducedChannel, readOnly_opacity_mixture_complex]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [trace_pureState_ket_mul]

/-- **Corollary 4.3 (`cor:eb`, entanglement-breaking)**: For any fixed read-only protocol, the
induced channel `Φ : ρ_M ↦ σ(ρ_M)` is entanglement-breaking: for any joint state `ρ_{MQ}` of `M`
with an arbitrary finite reference system `Q`, `(Φ ⊗ Id_Q)(ρ_{MQ})` is separable across `S : Q`. -/
theorem inducedChannel_entanglementBreaking {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t : ℕ} (P : ReadOnlyProtocol n R t) :
    IsEntanglementBreaking P.inducedChannel := by
  intro Q _ ρMQ hρMQ
  classical
  have hQ_nonempty : Nonempty Q := by
    by_contra hEmpty
    have : IsEmpty Q := not_nonempty_iff.mp hEmpty
    have htr : ρMQ.trace = 0 := by simp [Matrix.trace]
    have h1 := hρMQ.trace_eq_one
    rw [htr] at h1
    exact zero_ne_one h1
  obtain ⟨q₀⟩ := hQ_nonempty
  let τ : TruthTable n → Matrix Q Q ℂ := fun m ↦ ρMQ.submatrix (m, ·) (m, ·)
  have hτ_psd : ∀ m, (τ m).PosSemidef := fun m ↦ hρMQ.posSemidef.submatrix (m, ·)
  have hτ_tr_nn : ∀ m, 0 ≤ (τ m).trace.re := fun m ↦ by
    have hnn := (hτ_psd m).trace_nonneg
    exact (Complex.le_def.mp hnn).1
  have hτ_tr_im : ∀ m, (τ m).trace.im = 0 := fun m ↦ by
    have hnn := (hτ_psd m).trace_nonneg
    exact (Complex.le_def.mp hnn).2.symm
  have hτ_tr_eq : ∀ m, (τ m).trace = ((τ m).trace.re : ℂ) := fun m ↦
    Complex.ext rfl (by simp [hτ_tr_im m])
  let p : TruthTable n → ℝ := fun m ↦ (τ m).trace.re
  have hp_sum : ∑ m : TruthTable n, p m = 1 := by
    have htr : ∑ m : TruthTable n, (τ m).trace = 1 := by
      rw [← hρMQ.trace_eq_one]
      simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, τ]
    have hre := congr_arg Complex.re htr
    simpa [p, Complex.re_sum] using hre
  let ω : TruthTable n → Matrix Q Q ℂ := fun m ↦
    if 0 < p m then ((p m)⁻¹ : ℂ) • τ m else pureState (ket q₀)
  have hω_dens : ∀ m, IsDensityMatrix (ω m) := fun m ↦ by
    by_cases hp : 0 < p m
    · simp only [ω, hp, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · have hinv : (0 : ℂ) ≤ ((p m)⁻¹ : ℂ) := by
          rw [← Complex.ofReal_inv]
          exact Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hp))
        exact (hτ_psd m).smul hinv
      · rw [Matrix.trace_smul, smul_eq_mul, hτ_tr_eq m]
        have hne : (p m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
        exact inv_mul_cancel₀ hne
    · simp only [ω, hp, ↓reduceIte]
      exact isDensityMatrix_pureState (norm_ket q₀)
  have hτ_factor : ∀ m, (p m : ℂ) • ω m = τ m := fun m ↦ by
    by_cases hp : 0 < p m
    · simp only [ω, hp, ↓reduceIte, smul_smul]
      have hne : (p m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
      rw [mul_inv_cancel₀ hne, one_smul]
    · have hp0 : p m = 0 := le_antisymm (not_lt.mp hp) (hτ_tr_nn m)
      have htr0 : (τ m).trace = 0 := by
        rw [hτ_tr_eq m]
        change (p m : ℂ) = 0
        rw [hp0]
        simp
      have hτ0 : τ m = 0 := (hτ_psd m).trace_eq_zero_iff.mp htr0
      simp [hp0, hτ0]
  have htensor : (P.inducedChannel.tensorId Q) ρMQ =
      ∑ m : TruthTable n, (p m : ℂ) • (P.basisInducedState m ⊗ₖ ω m) := by
    ext ⟨s₁, q₁⟩ ⟨s₂, q₂⟩
    rw [CPTPMap.tensorId_eq, tensorId_apply, CPTPMap.coe_toLinearMap,
      ← ReadOnlyProtocol.inducedState_eq_inducedChannel, readOnly_opacity_mixture_complex,
      Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, Matrix.submatrix_apply]
    have hentry : (p m : ℂ) * ω m q₁ q₂ = ρMQ (m, q₁) (m, q₂) := by
      have h := congr_fun (congr_fun (hτ_factor m) q₁) q₂
      simpa [τ] using h
    calc ρMQ (m, q₁) (m, q₂) * P.basisInducedState m s₁ s₂
        = ((p m : ℂ) * ω m q₁ q₂) * P.basisInducedState m s₁ s₂ := by rw [← hentry]
      _ = (p m : ℂ) * (P.basisInducedState m s₁ s₂ * ω m q₁ q₂) := by ring
  let e : Fin (Fintype.card (TruthTable n)) ≃ TruthTable n := (Fintype.equivFin (TruthTable n)).symm
  refine ⟨Fintype.card (TruthTable n), p ∘ e, fun i ↦ P.basisInducedState (e i), ω ∘ e,
    fun i ↦ hτ_tr_nn (e i), ?_, fun i ↦ P.isDensityMatrix_basisInducedState (e i),
    fun i ↦ hω_dens (e i), ?_⟩
  · simpa [Function.comp] using (Equiv.sum_comp e p).trans hp_sum
  · rw [htensor]
    exact (Equiv.sum_comp e (fun m ↦ (p m : ℂ) • (P.basisInducedState m ⊗ₖ ω m))).symm

/-! ### Remark 4.4: Extension to memories entangled with a reference system -/

/-- **Remark 4.4**: The dephasing reduction holds jointly with an arbitrary inaccessible reference
system `Q`: `(Φ ⊗ Id_Q)(ρ_{MQ}) = (Φ ⊗ Id_Q)((D ⊗ Id_Q)(ρ_{MQ}))`. -/
theorem inducedChannel_tensorId_dephase {n : ℕ} {R Q : Type*} [Fintype R] [DecidableEq R]
    [Fintype Q] {t : ℕ} (P : ReadOnlyProtocol n R t)
    (ρMQ : Matrix (TruthTable n × Q) (TruthTable n × Q) ℂ) :
    (P.inducedChannel.tensorId Q) ρMQ =
      (P.inducedChannel.tensorId Q) (((dephase (TruthTable n)).tensorId Q) ρMQ) := by
  ext ⟨s₁, q₁⟩ ⟨s₂, q₂⟩
  rw [CPTPMap.tensorId_eq, CPTPMap.tensorId_eq, CPTPMap.tensorId_eq,
    tensorId_apply, tensorId_apply, CPTPMap.coe_toLinearMap,
    ← ReadOnlyProtocol.inducedState_eq_inducedChannel,
    ← ReadOnlyProtocol.inducedState_eq_inducedChannel]
  have hsub : (tensorId (dephase (TruthTable n)).toLinearMap ρMQ).submatrix (·, q₁) (·, q₂) =
      dephase (TruthTable n) (ρMQ.submatrix (·, q₁) (·, q₂)) := by
    ext m₁ m₂
    rw [Matrix.submatrix_apply, tensorId_apply, CPTPMap.coe_toLinearMap]
  rw [hsub, ← readOnly_opacity_dephasing]

/-! ### Remark 4.5: Universal total-variation distance upper bound -/

/-- Trace norm of any density matrix is `1`. -/
lemma traceNorm_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) : σ.traceNorm = 1 := by
  rw [hσ.posSemidef.isHermitian.traceNorm_eq_sum_abs_eigenvalues]
  have hsum : ∑ i : ι, |hσ.posSemidef.isHermitian.eigenvalues i| =
      ∑ i : ι, hσ.posSemidef.isHermitian.eigenvalues i :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hσ.posSemidef.eigenvalues_nonneg i)
  rw [hsum]
  have htr := congr_arg Complex.re hσ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
  rw [hσ.trace_eq_one, Complex.one_re, Complex.re_sum] at htr
  simpa using htr.symm

/-- Triangle inequality for `Matrix.traceNorm` on finite sums. -/
private lemma traceNorm_sum_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    (∑ a ∈ s, f a).traceNorm ≤ ∑ a ∈ s, (f a).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le (f a) (∑ x ∈ s, f x)).trans (add_le_add le_rfl ih)

/-- **Remark 4.5**: For any read-only protocol and any two memory states `ρ₀, ρ₁`, the trace
distance between the induced accessible states is bounded above by the total-variation distance
between their truth-table diagonals: `½ ‖σ^(0) - σ^(1)‖₁ ≤ TV(p₀, p₁)`. -/
theorem traceDistance_inducedState_le_tv {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t) {ρ₀ ρ₁ : Matrix (TruthTable n) (TruthTable n) ℂ}
    (hρ₀ : IsDensityMatrix ρ₀) (hρ₁ : IsDensityMatrix ρ₁) :
    traceDistance (P.inducedState ρ₀) (P.inducedState ρ₁) ≤
      totalVariation (truthTablePMF ρ₀ hρ₀) (truthTablePMF ρ₁ hρ₁) := by
  rw [readOnly_opacity_mixture P hρ₀, readOnly_opacity_mixture P hρ₁, traceDistance,
    totalVariation_eq_dist, Cslib.Probability.PMF.dist_eq]
  have hdiff :
      (∑ m : TruthTable n, (truthTableProb ρ₀ m : ℂ) • P.basisInducedState m) -
        (∑ m : TruthTable n, (truthTableProb ρ₁ m : ℂ) • P.basisInducedState m) =
      ∑ m : TruthTable n,
        (((truthTablePMF ρ₀ hρ₀ m).toReal - (truthTablePMF ρ₁ hρ₁ m).toReal : ℝ) : ℂ) •
          P.basisInducedState m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [truthTablePMF_toReal, truthTablePMF_toReal, Complex.ofReal_sub, sub_smul]
  rw [hdiff]
  have htri := traceNorm_sum_le Finset.univ (fun m : TruthTable n ↦
    (((truthTablePMF ρ₀ hρ₀ m).toReal - (truthTablePMF ρ₁ hρ₁ m).toReal : ℝ) : ℂ) •
      P.basisInducedState m)
  have hterm : ∑ m : TruthTable n,
      ((((truthTablePMF ρ₀ hρ₀ m).toReal - (truthTablePMF ρ₁ hρ₁ m).toReal : ℝ) : ℂ) •
        P.basisInducedState m).traceNorm =
      ∑ m : TruthTable n,
        |(truthTablePMF ρ₀ hρ₀ m).toReal - (truthTablePMF ρ₁ hρ₁ m).toReal| := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      traceNorm_of_isDensityMatrix (P.isDensityMatrix_basisInducedState m), mul_one]
  rw [hterm] at htri
  linarith

/-- **Remark 4.5 (equal-prior Helstrom bound)**: For equal priors, the success probability of any
read-only protocol and any measurement on `S` satisfies `P_succ ≤ ½ (1 + TV(p₀, p₁))`. -/
theorem helstrom_equalPrior_inducedState_le_tv {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t : ℕ} (P : ReadOnlyProtocol n R t) {ρ₀ ρ₁ : Matrix (TruthTable n) (TruthTable n) ℂ}
    (hρ₀ : IsDensityMatrix ρ₀) (hρ₁ : IsDensityMatrix ρ₁) (M : POVM Bool (Accessible n R)) :
    binarySuccessProb (1 / 2) (1 / 2) (P.inducedState ρ₀) (P.inducedState ρ₁) M ≤
      (1 / 2 : ℝ) * (1 + totalVariation (truthTablePMF ρ₀ hρ₀) (truthTablePMF ρ₁ hρ₁)) := by
  have h1 := helstrom_success_le_general (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    (P.isDensityMatrix_inducedState hρ₀) (P.isDensityMatrix_inducedState hρ₁) M
  rw [helstrom_equal_prior_formula] at h1
  have h2 := traceDistance_inducedState_le_tv P hρ₀ hρ₁
  rw [traceDistance] at h2
  linarith

/-! ### Proposition 4.6(1): Tightness of the TV bound -/

/-- The accessible output state `σ(p) = ∑ m, p(m) σ_m` induced by a classical truth-table
distribution `p` under a fixed read-only protocol `P` (`main.tex`, Proposition 4.6). -/
noncomputable def diagonalMixture {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t) (p : PMF (TruthTable n)) :
    Matrix (Accessible n R) (Accessible n R) ℂ :=
  ∑ m : TruthTable n, ((p m).toReal : ℂ) • P.basisInducedState m

/-- For any memory density matrix `ρM`, `diagonalMixture P (truthTablePMF ρM hρM)` equals
`P.inducedState ρM`. -/
lemma diagonalMixture_truthTablePMF {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t) {ρM : Matrix (TruthTable n) (TruthTable n) ℂ}
    (hρM : IsDensityMatrix ρM) :
    diagonalMixture P (truthTablePMF ρM hρM) = P.inducedState ρM := by
  rw [readOnly_opacity_mixture P hρM, diagonalMixture]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [truthTablePMF_toReal]

/-- Normalized positive-difference weights `q₊(m) = max(p₀(m) - p₁(m), 0) / TV(p₀, p₁)`
(`main.tex`, Proposition 4.6(1)). -/
@[expose] noncomputable def posDiffWeight {M : Type*} [Fintype M] (p₀ p₁ : PMF M) (m : M) : ℝ :=
  max ((p₀ m).toReal - (p₁ m).toReal) 0 / totalVariation p₀ p₁

/-- Normalized negative-difference weights `q₋(m) = max(p₁(m) - p₀(m), 0) / TV(p₀, p₁)`
(`main.tex`, Proposition 4.6(1)). -/
@[expose] noncomputable def negDiffWeight {M : Type*} [Fintype M] (p₀ p₁ : PMF M) (m : M) : ℝ :=
  max ((p₁ m).toReal - (p₀ m).toReal) 0 / totalVariation p₀ p₁

/-- The positive-difference mixture state `τ₊ = ∑ m, q₊(m) σ_m` (`main.tex`, Prop. 4.6(1)). -/
noncomputable def posDiffMixture {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t) (p₀ p₁ : PMF (TruthTable n)) :
    Matrix (Accessible n R) (Accessible n R) ℂ :=
  ∑ m : TruthTable n, (posDiffWeight p₀ p₁ m : ℂ) • P.basisInducedState m

/-- The negative-difference mixture state `τ₋ = ∑ m, q₋(m) σ_m` (`main.tex`, Prop. 4.6(1)). -/
noncomputable def negDiffMixture {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t) (p₀ p₁ : PMF (TruthTable n)) :
    Matrix (Accessible n R) (Accessible n R) ℂ :=
  ∑ m : TruthTable n, (negDiffWeight p₀ p₁ m : ℂ) • P.basisInducedState m

/-- `TV(p₀, p₁) = ∑_{p₀(m) > p₁(m)} (p₀(m) - p₁(m))` (`main.tex`, Proposition 4.6(1)). -/
theorem totalVariation_eq_sum_pos_diff {M : Type*} [Fintype M] (p₀ p₁ : PMF M) :
    totalVariation p₀ p₁ =
      ∑ m ∈ Finset.univ.filter (fun m ↦ 0 < (p₀ m).toReal - (p₁ m).toReal),
        ((p₀ m).toReal - (p₁ m).toReal) := by
  rw [totalVariation_eq_dist, Cslib.Probability.PMF.dist_eq_sum_filter_lt]
  congr 1
  ext m
  simp [sub_pos]

/-- Sum of `max (p₀ m - p₁ m) 0` equals `totalVariation p₀ p₁`. -/
private lemma sum_max_sub_zero_eq_totalVariation {M : Type*} [Fintype M] (p₀ p₁ : PMF M) :
    ∑ m : M, max ((p₀ m).toReal - (p₁ m).toReal) 0 = totalVariation p₀ p₁ := by
  rw [totalVariation_eq_sum_pos_diff, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun m : M ↦ 0 < (p₀ m).toReal - (p₁ m).toReal)]
  have hpos :
      ∑ m ∈ Finset.univ.filter (fun m : M ↦ 0 < (p₀ m).toReal - (p₁ m).toReal),
        max ((p₀ m).toReal - (p₁ m).toReal) 0 =
      ∑ m ∈ Finset.univ.filter (fun m : M ↦ 0 < (p₀ m).toReal - (p₁ m).toReal),
        ((p₀ m).toReal - (p₁ m).toReal) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hlt : 0 < (p₀ m).toReal - (p₁ m).toReal := (Finset.mem_filter.mp hm).2
    exact max_eq_left (le_of_lt hlt)
  have hneg :
      ∑ m ∈ Finset.univ.filter (fun m : M ↦ ¬ 0 < (p₀ m).toReal - (p₁ m).toReal),
        max ((p₀ m).toReal - (p₁ m).toReal) 0 = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hle : (p₀ m).toReal - (p₁ m).toReal ≤ 0 := not_lt.mp (Finset.mem_filter.mp hm).2
    exact max_eq_right hle
  rw [hpos, hneg, add_zero]

/-- Convex combinations of density matrices with real weights summing to `1` are density
matrices. -/
private lemma isDensityMatrix_sum_real_smul {ι α : Type*} [Fintype ι] [Fintype α]
    (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1)
    (σ : α → Matrix ι ι ℂ) (hσ : ∀ a, IsDensityMatrix (σ a)) :
    IsDensityMatrix (∑ a, (w a : ℂ) • σ a) where
  posSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix ι ι ℂ ↦ M.PosSemidef)
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun a _ ↦ ?_
    exact (hσ a).posSemidef.smul (Complex.zero_le_real.mpr (hw_nn a))
  trace_eq_one := by
    rw [Matrix.trace_sum]
    have hterm : ∀ a : α, ((w a : ℂ) • σ a).trace = (w a : ℂ) := fun a ↦ by
      rw [Matrix.trace_smul, smul_eq_mul, (hσ a).trace_eq_one, mul_one]
    rw [Finset.sum_congr rfl (fun a _ ↦ hterm a), ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one]

/-- When `TV(p₀, p₁) > 0`, `τ₊` is a valid density matrix. -/
theorem isDensityMatrix_posDiffMixture {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t) {p₀ p₁ : PMF (TruthTable n)}
    (hα : 0 < totalVariation p₀ p₁) :
    IsDensityMatrix (posDiffMixture P p₀ p₁) := by
  refine isDensityMatrix_sum_real_smul (posDiffWeight p₀ p₁)
    (fun m ↦ div_nonneg (le_max_right _ _) (le_of_lt hα)) ?_
    P.basisInducedState P.isDensityMatrix_basisInducedState
  simp only [posDiffWeight, ← Finset.sum_div, sum_max_sub_zero_eq_totalVariation]
  exact div_self (ne_of_gt hα)

/-- When `TV(p₀, p₁) > 0`, `τ₋` is a valid density matrix. -/
theorem isDensityMatrix_negDiffMixture {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t) {p₀ p₁ : PMF (TruthTable n)}
    (hα : 0 < totalVariation p₀ p₁) :
    IsDensityMatrix (negDiffMixture P p₀ p₁) := by
  have hsymm : totalVariation p₁ p₀ = totalVariation p₀ p₁ := by
    rw [totalVariation_eq_dist, totalVariation_eq_dist, dist_comm]
  refine isDensityMatrix_sum_real_smul (negDiffWeight p₀ p₁)
    (fun m ↦ div_nonneg (le_max_right _ _) (le_of_lt hα)) ?_
    P.basisInducedState P.isDensityMatrix_basisInducedState
  simp only [negDiffWeight, ← Finset.sum_div, sum_max_sub_zero_eq_totalVariation, hsymm]
  exact div_self (ne_of_gt hα)

/-- **Proposition 4.6 (`prop:quant`, part 1)**: Tightness of the TV bound. For any read-only
protocol and classical memory-diagonal hypotheses `p₀, p₁` with `α := TV(p₀, p₁) > 0`,
`½ ‖σ^(0) - σ^(1)‖₁ = α · ½ ‖τ₊ - τ₋‖₁ ≤ α`, and equality holds if and only if `τ₊` and `τ₋` are
perfectly distinguishable, equivalently their supports are orthogonal. -/
theorem prop_quant_tv_tightness {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t) {p₀ p₁ : PMF (TruthTable n)}
    (hα : 0 < totalVariation p₀ p₁) :
    let α := totalVariation p₀ p₁
    let σ₀ := diagonalMixture P p₀
    let σ₁ := diagonalMixture P p₁
    let tauPos := posDiffMixture P p₀ p₁
    let tauNeg := negDiffMixture P p₀ p₁
    traceDistance σ₀ σ₁ = α * traceDistance tauPos tauNeg ∧
    traceDistance σ₀ σ₁ ≤ α ∧
    (traceDistance σ₀ σ₁ = α ↔ ArePerfectlyDistinguishable tauPos tauNeg) ∧
    (traceDistance σ₀ σ₁ = α ↔ HaveOrthogonalSupports tauPos tauNeg) := by
  intro α σ₀ σ₁ tauPos tauNeg
  have hτPos : IsDensityMatrix tauPos := isDensityMatrix_posDiffMixture P hα
  have hτNeg : IsDensityMatrix tauNeg := isDensityMatrix_negDiffMixture P hα
  have hdiff : σ₀ - σ₁ = (α : ℂ) • (tauPos - tauNeg) := by
    simp only [σ₀, σ₁, tauPos, tauNeg, diagonalMixture, posDiffMixture, negDiffMixture]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sub_smul, ← sub_smul, smul_smul]
    congr 1
    have hreal : (p₀ m).toReal - (p₁ m).toReal =
        α * (posDiffWeight p₀ p₁ m - negDiffWeight p₀ p₁ m) := by
      simp only [posDiffWeight, negDiffWeight, α]
      rw [← sub_div, mul_div_cancel₀ _ (ne_of_gt hα)]
      by_cases hle : 0 ≤ (p₀ m).toReal - (p₁ m).toReal
      · rw [max_eq_left hle, max_eq_right (by linarith : (p₁ m).toReal - (p₀ m).toReal ≤ 0),
          sub_zero]
      · have hlt : (p₀ m).toReal - (p₁ m).toReal ≤ 0 := le_of_lt (not_le.mp hle)
        rw [max_eq_right hlt, max_eq_left (by linarith : 0 ≤ (p₁ m).toReal - (p₀ m).toReal)]
        ring
    have hcomplex := congr_arg (fun r : ℝ ↦ (r : ℂ)) hreal
    simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hcomplex
  have hfac : traceDistance σ₀ σ₁ = α * traceDistance tauPos tauNeg := by
    rw [traceDistance, traceDistance, hdiff, Matrix.traceNorm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hα]
    ring
  have hle : traceDistance σ₀ σ₁ ≤ α := by
    rw [hfac]
    have h1 := traceDistance_le_one hτPos hτNeg
    calc α * traceDistance tauPos tauNeg ≤ α * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hα)
      _ = α := mul_one α
  have heq_iff : traceDistance σ₀ σ₁ = α ↔ traceDistance tauPos tauNeg = 1 := by
    rw [hfac]
    constructor
    · intro h
      have h' : α * traceDistance tauPos tauNeg = α * 1 := by simpa using h
      exact mul_left_cancel₀ (ne_of_gt hα) h'
    · intro h
      rw [h, mul_one]
  exact ⟨hfac, hle,
    heq_iff.trans (traceDistance_eq_one_iff_perfectlyDistinguishable hτPos hτNeg),
    heq_iff.trans (traceDistance_eq_one_iff_orthogonalSupports hτPos hτNeg)⟩

/-! ### Proposition 4.6(2): Output-dimension obstruction for multi-hypothesis identification -/

/-- Equal-prior multi-hypothesis identification success probability
`(1 / K) ∑_{i=1}^K Tr(E_i σ_i)` for a `K`-outcome POVM `M : POVM (Fin K) ι`
(`main.tex`, Proposition 4.6(2) and Appendix A). -/
@[expose] noncomputable def multiHypSuccessProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (σ : Fin K → Matrix ι ι ℂ) (M : POVM (Fin K) ι) : ℝ :=
  (1 / (K : ℝ)) * ∑ i : Fin K, M.densityProb (σ i) i

/-- **Proposition 4.6 (`prop:quant`, part 2, per-POVM bound)**: For any `K > 0` deterministic
truth tables with equal prior, any read-only protocol, and any POVM on `S`,
`P_succ ≤ dim(S) / K`. -/
theorem prop_quant_output_dimension_bound {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t K : ℕ} (hK : 0 < K) (P : ReadOnlyProtocol n R t) (m : Fin K → TruthTable n)
    (M : POVM (Fin K) (Accessible n R)) :
    multiHypSuccessProb K (fun i ↦ P.basisInducedState (m i)) M ≤
      (Fintype.card (Accessible n R) : ℝ) / (K : ℝ) := by
  have hterm : ∀ i : Fin K,
      M.densityProb (P.basisInducedState (m i)) i ≤ (M.effect i).trace.re := fun i ↦ by
    have hle1 : (1 - P.basisInducedState (m i)).PosSemidef :=
      isDensityMatrix_one_sub_posSemidef (P.isDensityMatrix_basisInducedState (m i))
    have hnn : (0 : ℂ) ≤ (M.effect i * (1 - P.basisInducedState (m i))).trace :=
      Matrix.PosSemidef.trace_mul_nonneg (M.posSemidef i) hle1
    have hre : 0 ≤ (M.effect i * (1 - P.basisInducedState (m i))).trace.re :=
      (Complex.le_def.mp hnn).1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at hre
    rw [POVM.densityProb]
    linarith
  have hsum : ∑ i : Fin K, M.densityProb (P.basisInducedState (m i)) i ≤
      (Fintype.card (Accessible n R) : ℝ) := by
    calc ∑ i : Fin K, M.densityProb (P.basisInducedState (m i)) i
        ≤ ∑ i : Fin K, (M.effect i).trace.re := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin K, M.effect i).trace.re := by
          rw [Matrix.trace_sum, Complex.re_sum]
      _ = (1 : Matrix (Accessible n R) (Accessible n R) ℂ).trace.re := by rw [M.sum_effect]
      _ = (Fintype.card (Accessible n R) : ℝ) := by
          rw [Matrix.trace_one, Complex.natCast_re]
  rw [multiHypSuccessProb, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum (by positivity)

/-- **Proposition 4.6 (`prop:quant`, part 2, supremum bound)**: Maximizing over all POVMs on `S`,
`P_succ⋆ = ⨆ M, P_succ(M) ≤ dim(S) / K`. -/
theorem prop_quant_output_dimension_sup_bound {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t K : ℕ} (hK : 0 < K) (P : ReadOnlyProtocol n R t) (m : Fin K → TruthTable n) :
    (⨆ M : POVM (Fin K) (Accessible n R),
        multiHypSuccessProb K (fun i ↦ P.basisInducedState (m i)) M) ≤
      (Fintype.card (Accessible n R) : ℝ) / (K : ℝ) := by
  have : Nonempty (POVM (Fin K) (Accessible n R)) := ⟨POVM.const ⟨0, hK⟩⟩
  exact ciSup_le (prop_quant_output_dimension_bound hK P m)

/-- **Proposition 4.6 (`prop:quant`, part 2, perfect identification)**: Perfect identification
(`P_succ = 1`) of `K` truth tables requires `dim(S) ≥ K`. -/
theorem prop_quant_perfect_identification_dim_ge {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t K : ℕ} (hK : 0 < K) (P : ReadOnlyProtocol n R t) (m : Fin K → TruthTable n)
    (hperf : ∃ M : POVM (Fin K) (Accessible n R),
      multiHypSuccessProb K (fun i ↦ P.basisInducedState (m i)) M = 1) :
    K ≤ Fintype.card (Accessible n R) := by
  rcases hperf with ⟨M, hM⟩
  have hle := prop_quant_output_dimension_bound hK P m M
  rw [hM] at hle
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hreal : (K : ℝ) ≤ (Fintype.card (Accessible n R) : ℝ) := by
    rwa [one_le_div hKpos] at hle
  exact Nat.cast_le.mp hreal

end Papers.arxiv_2512_18526
