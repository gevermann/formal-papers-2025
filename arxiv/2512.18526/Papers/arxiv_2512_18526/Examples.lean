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

public import Papers.arxiv_2512_18526.Opacity
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure

/-!
# Worked Examples (Section 5) and Non-Vacuity Witnesses

This module formalizes all three worked examples in Section 5 of Leonardo Bohac, *"Read-Only
Opacity and Restricted-Access Inference on Quantum Memories via U-QRAM"* (`arXiv:2512.18526`),
in the smallest nontrivial random-access setting `n = 1` (`N = 2` addresses, 2-qubit memory):

* Example I (`ex:phasekick`): one-query phase-kickback discrimination of deterministic truth
  tables `m = 00` vs. `m = 01`, achieving perfect distinguishability (`P_succ = 1`).
* Example II (`ex:helstrom34`): overlapping memory-diagonal ensembles `H₀ : {00, 11}` vs.
  `H₁ : {00, 01}` with equal priors, proving `‖σ^(0) - σ^(1)‖₁ = 1`, `P_succ⋆ = 3/4`, and
  optimality of the `X`-basis measurement on `A`.
* Example III (`ex:phaseblind`): entangled truth-table superpositions `|Φ⁺⟩_M` vs. `|Φ⁻⟩_M`,
  proving they are distinct orthogonal pure states yet induce identical accessible outputs and
  `P_succ⋆ = 1/2` under every read-only `t`-query protocol with any finite ancilla `R`.
* Concrete non-vacuity witnesses confirming joint satisfiability of all hypotheses on
  non-degenerate intended-domain objects.
-/

public section

namespace Papers.arxiv_2512_18526

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Two-address truth tables and single-qubit address states (`n = 1`) -/

/-- Truth table `m = 00` (`m(0) = 0, m(1) = 0`) for `n = 1`. -/
def table00 : TruthTable 1 := fun _ ↦ false

/-- Truth table `m = 01` (`m(0) = 0, m(1) = 1`) for `n = 1`. -/
def table01 : TruthTable 1 := fun a ↦ decide (a.val = 1)

/-- Truth table `m = 11` (`m(0) = 1, m(1) = 1`) for `n = 1`. -/
def table11 : TruthTable 1 := fun _ ↦ true

lemma table00_ne_table01 : table00 ≠ table01 := by
  intro h
  have := congr_fun h ⟨1, by decide⟩
  simp [table00, table01] at this

lemma table00_ne_table11 : table00 ≠ table11 := by
  intro h
  have := congr_fun h ⟨0, by decide⟩
  simp [table00, table11] at this

lemma table01_ne_table11 : table01 ≠ table11 := by
  intro h
  have := congr_fun h ⟨0, by decide⟩
  simp [table01, table11] at this

/-- Address register `|+⟩_A = (|0⟩ + |1⟩) / √2` for `n = 1`. -/
noncomputable def ketPlusAddr : EuclideanSpace ℂ (Addr 1) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (⟨0, by decide⟩ : Addr 1) + ket (⟨1, by decide⟩ : Addr 1))

/-- Address register `|-⟩_A = (|0⟩ - |1⟩) / √2` for `n = 1`. -/
noncomputable def ketMinusAddr : EuclideanSpace ℂ (Addr 1) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (⟨0, by decide⟩ : Addr 1) - ket (⟨1, by decide⟩ : Addr 1))

private lemma ketPlusAddr_apply (a : Addr 1) :
    ketPlusAddr.ofLp a = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  fin_cases a <;> simp [ketPlusAddr, ket_apply]

private lemma ketMinusAddr_apply (a : Addr 1) :
    ketMinusAddr.ofLp a =
      if a.val = 1 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  fin_cases a <;> simp [ketMinusAddr, ket_apply]

private lemma sum_addr_one {α : Type*} [AddCommMonoid α] (f : Addr 1 → α) :
    ∑ a : Addr 1, f a = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  Fin.sum_univ_two (f := f)

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt_two_mul_star_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv]
  exact inv_sqrt_two_mul_self

/-- `|+⟩_A` has unit norm. -/
lemma norm_ketPlusAddr : ‖ketPlusAddr‖ = 1 := by
  rw [EuclideanSpace.norm_eq, sum_addr_one]
  simp only [ketPlusAddr_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  norm_num

/-- `|-⟩_A` has unit norm. -/
lemma norm_ketMinusAddr : ‖ketMinusAddr‖ = 1 := by
  rw [EuclideanSpace.norm_eq, sum_addr_one]
  simp only [ketMinusAddr_apply, ↓reduceIte, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  norm_num

/-- Pure state of a product vector factors as the Kronecker product of pure states. -/
lemma pureState_prodState {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    pureState (prodState ψ φ) = pureState ψ ⊗ₖ pureState φ := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul']
  ring

/-- `|+⟩⟨+|_A + |-⟩⟨-|_A = 1_A` on the 1-qubit address register. -/
lemma pureState_ketPlusAddr_add_ketMinusAddr :
    pureState ketPlusAddr + pureState ketMinusAddr = 1 := by
  ext a b
  rw [Matrix.add_apply, pureState_apply, pureState_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;>
    simp [ketPlusAddr_apply, ketMinusAddr_apply, inv_sqrt_two_mul_self] <;>
    norm_num

/-- `|+⟩⟨+|_A * |-⟩⟨-|_A = 0`. -/
lemma pureState_ketPlusAddr_mul_ketMinusAddr :
    pureState ketPlusAddr * pureState ketMinusAddr = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply, sum_addr_one]
  simp only [pureState_apply, ketPlusAddr_apply, ketMinusAddr_apply, ↓reduceIte]
  fin_cases a <;> fin_cases b <;> simp

/-- The one-query phase-kickback protocol on `n = 1` with trivial ancilla `R = Unit`:
prepare `|+⟩_A |-⟩_D`, apply `U_UQRAM` once, and perform no further local processing
(`main.tex`, Examples 5.1 and 5.2). -/
noncomputable def exampleOneQueryProtocol : ReadOnlyProtocol 1 Unit 1 where
  initState := pureState (prodState (prodState ketPlusAddr ketMinus) (ket ()))
  initState_isDensity := by
    apply isDensityMatrix_pureState
    rw [norm_prodState, norm_prodState, norm_ketPlusAddr, norm_ketMinus, norm_ket]
    norm_num
  stepChannel := fun _ ↦ CPTPMap.id (Accessible 1 Unit)

/-- The `X`-basis measurement on the address register `A` (`false` = `|+⟩`, `true` = `|-⟩`),
acting trivially on `D` and `R = Unit` (`main.tex`, Examples 5.1 and 5.2). -/
noncomputable def xBasisPOVM : POVM Bool (Accessible 1 Unit) where
  effect b :=
    ((bif b then pureState ketMinusAddr else pureState ketPlusAddr) ⊗ₖ
      (1 : Matrix Bool Bool ℂ)) ⊗ₖ (1 : Matrix Unit Unit ℂ)
  posSemidef b := by
    cases b
    · exact ((posSemidef_pureState ketPlusAddr).kronecker Matrix.PosSemidef.one).kronecker
        Matrix.PosSemidef.one
    · exact ((posSemidef_pureState ketMinusAddr).kronecker Matrix.PosSemidef.one).kronecker
        Matrix.PosSemidef.one
  sum_effect := by
    rw [Fintype.sum_bool]
    ext ⟨⟨a₁, y₁⟩, r₁⟩ ⟨⟨a₂, y₂⟩, r₂⟩
    have hsum := congr_fun (congr_fun pureState_ketPlusAddr_add_ketMinusAddr a₁) a₂
    simp only [Matrix.add_apply, Matrix.one_apply] at hsum
    simp only [Matrix.add_apply, Bool.cond_true, Bool.cond_false, kroneckerMap_apply,
      Matrix.one_apply]
    have hr : r₁ = r₂ := Subsingleton.elim r₁ r₂
    subst hr
    by_cases hy : y₁ = y₂
    · subst hy
      by_cases ha : a₁ = a₂
      · subst ha
        simp only [↓reduceIte, mul_one]
        simpa [add_comm] using hsum
      · simp only [ha, ↓reduceIte] at hsum
        simp only [ha, ↓reduceIte, mul_one, Prod.mk.injEq, and_true]
        simpa [add_comm] using hsum
    · simp [hy]

/-- Action of the one-query protocol on any computational-basis truth table `m`:
`σ_m = (O_m |+⟩⟨+| O_m†) ⊗ |-⟩⟨-| ⊗ 1_Unit`. -/
lemma exampleOneQueryProtocol_basisInducedState (m : TruthTable 1) :
    exampleOneQueryProtocol.basisInducedState m =
      (pureState ((phaseOracle 1 m).toEuclideanLin ketPlusAddr) ⊗ₖ pureState ketMinus) ⊗ₖ
        (1 : Matrix Unit Unit ℂ) := by
  have h1 : exampleOneQueryProtocol.jointChannel
      (exampleOneQueryProtocol.initState ⊗ₖ pureState (ket m)) =
      extendedUqramUnitary 1 Unit *
        (exampleOneQueryProtocol.initState ⊗ₖ pureState (ket m)) *
        (extendedUqramUnitary 1 Unit)ᴴ := by
    rw [ReadOnlyProtocol.jointChannel_eq_prefix, ReadOnlyProtocol.jointChannelPrefix_succ,
      ReadOnlyProtocol.jointChannelPrefix_zero, CPTPMap.comp_apply, CPTPMap.comp_apply,
      CPTPMap.id_apply, CPTPMap.ofUnitary_apply, CPTPMap.tensorId_eq]
    change tensorId (CPTPMap.id (Accessible 1 Unit)).toLinearMap _ = _
    have hid : tensorId (γ := TruthTable 1) (CPTPMap.id (Accessible 1 Unit)).toLinearMap =
        LinearMap.id := by
      ext X ⟨s₁, m₁⟩ ⟨s₂, m₂⟩
      rw [tensorId_apply, CPTPMap.coe_toLinearMap, CPTPMap.id_apply]
      rfl
    rw [hid, LinearMap.id_apply]
  have hU_vec :
      (extendedUqramUnitary 1 Unit).toEuclideanLin
          (prodState (prodState (prodState ketPlusAddr ketMinus) (ket ())) (ket m)) =
        prodState (prodState (prodState ((phaseOracle 1 m).toEuclideanLin ketPlusAddr) ketMinus)
          (ket ())) (ket m) := by
    have hkick := controlledReadUnitary_phase_kickback 1 m ketPlusAddr
    ext ⟨⟨⟨a, y⟩, r⟩, m'⟩
    have hr : r = () := Subsingleton.elim r ()
    subst hr
    change ((extendedUqramUnitary 1 Unit) *ᵥ
      (prodState (prodState (prodState ketPlusAddr ketMinus) (ket ())) (ket m)).ofLp)
      (((a, y), ()), m') = _
    rw [extendedUqramUnitary_eq_sum_controlled, Matrix.sum_mulVec, Finset.sum_apply]
    have hterm : ∀ m'' : TruthTable 1,
        (((controlledReadUnitary 1 m'' ⊗ₖ (1 : Matrix Unit Unit ℂ)) ⊗ₖ pureState (ket m'')) *ᵥ
          (prodState (prodState (prodState ketPlusAddr ketMinus) (ket ())) (ket m)).ofLp)
          (((a, y), ()), m') =
        if m'' = m then
          (((controlledReadUnitary 1 m).toEuclideanLin (prodState ketPlusAddr ketMinus)).ofLp (a,
            y)) *
            (ket m).ofLp m'
        else 0 := fun m'' ↦ by
      rw [kronecker_mulVec_prodState, kronecker_mulVec_prodState]
      have hproj : (pureState (ket m'') *ᵥ (ket m).ofLp) m' =
          if m'' = m then (ket m).ofLp m' else 0 := by
        rw [Matrix.mulVec, dotProduct, pureState_ket_eq_single, Finset.sum_eq_single m]
        · by_cases hm : m'' = m
          · subst hm; simp [Matrix.single, ket_apply, eq_comm]
          · simp [Matrix.single, ket_apply, hm]
        · intro k _ hk; simp [ket_apply, hk]
        · intro h; exact (h (Finset.mem_univ m)).elim
      dsimp only
      rw [hproj]
      by_cases hm : m'' = m
      · subst hm
        simp only [↓reduceIte, Matrix.one_mulVec, ket_apply, mul_one]
        rfl
      · simp [hm]
    simp_rw [hterm]
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, hkick, prodState_apply, ket_apply, mul_one]
    · intro m'' _ hm''; simp [hm'']
    · intro h; exact (h (Finset.mem_univ m)).elim
  rw [ReadOnlyProtocol.basisInducedState_eq, ReadOnlyProtocol.inducedState_eq, h1]
  have hinit : exampleOneQueryProtocol.initState ⊗ₖ pureState (ket m) =
      pureState (prodState (prodState (prodState ketPlusAddr ketMinus) (ket ())) (ket m)) := by
    rw [pureState_prodState]
    rfl
  rw [hinit]
  have hconj : extendedUqramUnitary 1 Unit *
      pureState (prodState (prodState (prodState ketPlusAddr ketMinus) (ket ())) (ket m)) *
      (extendedUqramUnitary 1 Unit)ᴴ =
      pureState ((extendedUqramUnitary 1 Unit).toEuclideanLin
        (prodState (prodState (prodState ketPlusAddr ketMinus) (ket ())) (ket m))) := by
    rw [← densityConj_apply, densityConj_pureState]
  rw [hconj, hU_vec, pureState_prodState, partialTraceRight_kronecker, trace_pureState,
    norm_ket, one_pow, Complex.ofReal_one, one_smul, pureState_prodState, pureState_prodState]
  congr 1
  ext r₁ r₂
  have h1' : r₁ = () := Subsingleton.elim r₁ ()
  have h2' : r₂ = () := Subsingleton.elim r₂ ()
  subst h1'; subst h2'
  simp [pureState_apply, ket_apply]

/-! ### Example I: Phase-kickback and one-query identification (`ex:phasekick`) -/

/-- **Example I (`ex:phasekick`, phase-oracle action)**: `O_{00} |+⟩ = |+⟩` and
`O_{01} |+⟩ = |-⟩`. -/
theorem example1_phaseOracle_action :
    (phaseOracle 1 table00).toEuclideanLin ketPlusAddr = ketPlusAddr ∧
    (phaseOracle 1 table01).toEuclideanLin ketPlusAddr = ketMinusAddr := by
  constructor
  · ext a
    change ((phaseOracle 1 table00) *ᵥ ketPlusAddr.ofLp) a = ketPlusAddr.ofLp a
    rw [Matrix.mulVec, dotProduct, sum_addr_one]
    fin_cases a <;> simp [phaseOracle_apply, table00, ketPlusAddr_apply]
  · ext a
    change ((phaseOracle 1 table01) *ᵥ ketPlusAddr.ofLp) a = ketMinusAddr.ofLp a
    rw [Matrix.mulVec, dotProduct, sum_addr_one]
    fin_cases a <;> simp [phaseOracle_apply, table01, ketPlusAddr_apply, ketMinusAddr_apply]

/-- Helper computing `xBasisPOVM.densityProb` on product states `ρ_A ⊗ |-⟩⟨-| ⊗ 1_Unit`. -/
private lemma xBasisPOVM_densityProb_prod (ρA : Matrix (Addr 1) (Addr 1) ℂ) (b : Bool) :
    xBasisPOVM.densityProb ((ρA ⊗ₖ pureState ketMinus) ⊗ₖ (1 : Matrix Unit Unit ℂ)) b =
      ((bif b then pureState ketMinusAddr else pureState ketPlusAddr) * ρA).trace.re := by
  rw [POVM.densityProb]
  simp only [xBasisPOVM, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker,
    trace_pureState, norm_ketMinus, one_pow, Complex.ofReal_one, mul_one]
  have htr1 : (1 : Matrix Unit Unit ℂ).trace = 1 := by simp [Matrix.trace]
  rw [htr1, mul_one]

/-- **Example I (`ex:phasekick`)**: The two deterministic truth tables `m = 00` and `m = 01` are
perfectly distinguishable in one query via phase kickback and `X`-basis measurement on `A`. -/
theorem example1_phasekick_distinguishable :
    xBasisPOVM.densityProb (exampleOneQueryProtocol.basisInducedState table00) false = 1 ∧
    xBasisPOVM.densityProb (exampleOneQueryProtocol.basisInducedState table01) true = 1 ∧
    ArePerfectlyDistinguishable
      (exampleOneQueryProtocol.basisInducedState table00)
      (exampleOneQueryProtocol.basisInducedState table01) := by
  have hact := example1_phaseOracle_action
  have h00 : exampleOneQueryProtocol.basisInducedState table00 =
      (pureState ketPlusAddr ⊗ₖ pureState ketMinus) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [exampleOneQueryProtocol_basisInducedState, hact.1]
  have h01 : exampleOneQueryProtocol.basisInducedState table01 =
      (pureState ketMinusAddr ⊗ₖ pureState ketMinus) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [exampleOneQueryProtocol_basisInducedState, hact.2]
  have hp0 : xBasisPOVM.densityProb (exampleOneQueryProtocol.basisInducedState table00) false =
    1 := by
    rw [h00, xBasisPOVM_densityProb_prod, Bool.cond_false,
      pureState_mul_self_of_norm_eq_one ketPlusAddr norm_ketPlusAddr, trace_pureState,
      norm_ketPlusAddr]
    norm_num
  have hp1 : xBasisPOVM.densityProb (exampleOneQueryProtocol.basisInducedState table01) true =
    1 := by
    rw [h01, xBasisPOVM_densityProb_prod, Bool.cond_true,
      pureState_mul_self_of_norm_eq_one ketMinusAddr norm_ketMinusAddr, trace_pureState,
      norm_ketMinusAddr]
    norm_num
  exact ⟨hp0, hp1, ⟨xBasisPOVM, hp0, hp1⟩⟩

/-! ### Example II: Minimal Helstrom instance with `P_succ⋆ = 3/4` (`ex:helstrom34`) -/

/-- `O_{11} |+⟩ = -|+⟩`, differing from `O_{00} |+⟩ = |+⟩` only by a global phase `-1`. -/
lemma phaseOracle_table11_ketPlusAddr :
    (phaseOracle 1 table11).toEuclideanLin ketPlusAddr = -ketPlusAddr := by
  ext a
  change ((phaseOracle 1 table11) *ᵥ ketPlusAddr.ofLp) a = (-ketPlusAddr).ofLp a
  rw [Matrix.mulVec, dotProduct, sum_addr_one]
  fin_cases a <;> simp [phaseOracle_apply, table11, ketPlusAddr_apply]

/-- Memory-diagonal hypothesis `H₀`: uniform mixture of `m = 00` and `m = 11`
(`main.tex`, Example 5.2). -/
noncomputable def example2Rho0 : Matrix (TruthTable 1) (TruthTable 1) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • pureState (ket table00) + ((1 / 2 : ℝ) : ℂ) • pureState (ket table11)

/-- Memory-diagonal hypothesis `H₁`: uniform mixture of `m = 00` and `m = 01`
(`main.tex`, Example 5.2). -/
noncomputable def example2Rho1 : Matrix (TruthTable 1) (TruthTable 1) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • pureState (ket table00) + ((1 / 2 : ℝ) : ℂ) • pureState (ket table01)

/-- `example2Rho0` is a valid density matrix. -/
lemma isDensityMatrix_example2Rho0 : IsDensityMatrix example2Rho0 where
  posSemidef :=
    ((posSemidef_pureState (ket table00)).smul
        (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))).add
      ((posSemidef_pureState (ket table11)).smul
        (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)))
  trace_eq_one := by
    rw [example2Rho0, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      trace_pureState, trace_pureState, norm_ket, norm_ket]
    norm_num

/-- `example2Rho1` is a valid density matrix. -/
lemma isDensityMatrix_example2Rho1 : IsDensityMatrix example2Rho1 where
  posSemidef :=
    ((posSemidef_pureState (ket table00)).smul
        (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))).add
      ((posSemidef_pureState (ket table01)).smul
        (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)))
  trace_eq_one := by
    rw [example2Rho1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      trace_pureState, trace_pureState, norm_ket, norm_ket]
    norm_num

/-- **Example II (`ex:helstrom34`, induced states)**: under the one-query phase-kickback protocol,
`σ^(0) = |+⟩⟨+|_A ⊗ |-⟩⟨-|_D ⊗ 1` and `σ^(1) = (Id_A / 2) ⊗ |-⟩⟨-|_D ⊗ 1`. -/
theorem example2_induced_states :
    exampleOneQueryProtocol.inducedState example2Rho0 =
      (pureState ketPlusAddr ⊗ₖ pureState ketMinus) ⊗ₖ (1 : Matrix Unit Unit ℂ) ∧
    exampleOneQueryProtocol.inducedState example2Rho1 =
      (((2⁻¹ : ℂ) • (1 : Matrix (Addr 1) (Addr 1) ℂ)) ⊗ₖ pureState ketMinus) ⊗ₖ
        (1 : Matrix Unit Unit ℂ) := by
  have hact := example1_phaseOracle_action
  have h00 : exampleOneQueryProtocol.basisInducedState table00 =
      (pureState ketPlusAddr ⊗ₖ pureState ketMinus) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [exampleOneQueryProtocol_basisInducedState, hact.1]
  have h01 : exampleOneQueryProtocol.basisInducedState table01 =
      (pureState ketMinusAddr ⊗ₖ pureState ketMinus) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [exampleOneQueryProtocol_basisInducedState, hact.2]
  have h11 : exampleOneQueryProtocol.basisInducedState table11 =
      (pureState ketPlusAddr ⊗ₖ pureState ketMinus) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [exampleOneQueryProtocol_basisInducedState, phaseOracle_table11_ketPlusAddr, pureState_neg]
  constructor
  · rw [ReadOnlyProtocol.inducedState_eq_inducedChannel, example2Rho0,
      exampleOneQueryProtocol.inducedChannel.map_add,
      exampleOneQueryProtocol.inducedChannel.map_smul,
      exampleOneQueryProtocol.inducedChannel.map_smul,
      ← ReadOnlyProtocol.inducedState_eq_inducedChannel,
      ← ReadOnlyProtocol.inducedState_eq_inducedChannel,
      ← ReadOnlyProtocol.basisInducedState_eq, ← ReadOnlyProtocol.basisInducedState_eq]
    rw [h00, h11, ← add_smul]
    norm_num
  · rw [ReadOnlyProtocol.inducedState_eq_inducedChannel, example2Rho1,
      exampleOneQueryProtocol.inducedChannel.map_add,
      exampleOneQueryProtocol.inducedChannel.map_smul,
      exampleOneQueryProtocol.inducedChannel.map_smul,
      ← ReadOnlyProtocol.inducedState_eq_inducedChannel,
      ← ReadOnlyProtocol.inducedState_eq_inducedChannel,
      ← ReadOnlyProtocol.basisInducedState_eq, ← ReadOnlyProtocol.basisInducedState_eq]
    rw [h00, h01]
    ext ⟨⟨a₁, y₁⟩, r₁⟩ ⟨⟨a₂, y₂⟩, r₂⟩
    have hsum := congr_fun (congr_fun pureState_ketPlusAddr_add_ketMinusAddr a₁) a₂
    simp only [Matrix.add_apply] at hsum
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [← hsum]
    ring

/-- **Example II (`ex:helstrom34`, trace norm and Helstrom optimum)**:
`‖σ^(0) - σ^(1)‖₁ = 1`, the Helstrom optimal success probability is `3/4`, and `xBasisPOVM`
achieves `3/4`. -/
theorem example2_helstrom_opt_three_fourths :
    let σ₀ := exampleOneQueryProtocol.inducedState example2Rho0
    let σ₁ := exampleOneQueryProtocol.inducedState example2Rho1
    (σ₀ - σ₁).traceNorm = 1 ∧
    (∀ M : POVM Bool (Accessible 1 Unit),
      binarySuccessProb (1 / 2) (1 / 2) σ₀ σ₁ M ≤ 3 / 4) ∧
    binarySuccessProb (1 / 2) (1 / 2) σ₀ σ₁ xBasisPOVM = 3 / 4 := by
  intro σ₀ σ₁
  have hind := example2_induced_states
  let PPos : Matrix (Accessible 1 Unit) (Accessible 1 Unit) ℂ :=
    (pureState ketPlusAddr ⊗ₖ pureState ketMinus) ⊗ₖ (1 : Matrix Unit Unit ℂ)
  let PNeg : Matrix (Accessible 1 Unit) (Accessible 1 Unit) ℂ :=
    (pureState ketMinusAddr ⊗ₖ pureState ketMinus) ⊗ₖ (1 : Matrix Unit Unit ℂ)
  have hPPos_dens : IsDensityMatrix PPos := by
    have h00 : PPos = exampleOneQueryProtocol.basisInducedState table00 := by
      rw [exampleOneQueryProtocol_basisInducedState, example1_phaseOracle_action.1]
    rw [h00]
    exact exampleOneQueryProtocol.isDensityMatrix_basisInducedState table00
  have hPNeg_dens : IsDensityMatrix PNeg := by
    have h01 : PNeg = exampleOneQueryProtocol.basisInducedState table01 := by
      rw [exampleOneQueryProtocol_basisInducedState, example1_phaseOracle_action.2]
    rw [h01]
    exact exampleOneQueryProtocol.isDensityMatrix_basisInducedState table01
  have hP_orth : PPos * PNeg = 0 := by
    simp only [PPos, PNeg, ← Matrix.mul_kronecker_mul, pureState_ketPlusAddr_mul_ketMinusAddr,
      Matrix.zero_kronecker]
  have htd_P : traceDistance PPos PNeg = 1 :=
    traceDistance_eq_one_of_mul_eq_zero hPPos_dens hPNeg_dens hP_orth
  have hdiff : σ₀ - σ₁ = ((1 / 2 : ℝ) : ℂ) • (PPos - PNeg) := by
    change exampleOneQueryProtocol.inducedState example2Rho0 -
      exampleOneQueryProtocol.inducedState example2Rho1 = _
    rw [hind.1, hind.2]
    ext ⟨⟨a₁, y₁⟩, r₁⟩ ⟨⟨a₂, y₂⟩, r₂⟩
    have hsum := congr_fun (congr_fun pureState_ketPlusAddr_add_ketMinusAddr a₁) a₂
    simp only [Matrix.add_apply] at hsum
    simp only [PPos, PNeg, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [← hsum]
    ring
  have hnorm : (σ₀ - σ₁).traceNorm = 1 := by
    rw [hdiff, Matrix.traceNorm_smul]
    have hPnorm : (PPos - PNeg).traceNorm = 2 := by
      rw [traceDistance] at htd_P
      linarith
    rw [hPnorm]
    norm_num
  have hle : ∀ M : POVM Bool (Accessible 1 Unit),
      binarySuccessProb (1 / 2) (1 / 2) σ₀ σ₁ M ≤ 3 / 4 := fun M ↦ by
    have h := helstrom_success_le_general (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      (exampleOneQueryProtocol.isDensityMatrix_inducedState isDensityMatrix_example2Rho0)
      (exampleOneQueryProtocol.isDensityMatrix_inducedState isDensityMatrix_example2Rho1) M
    rw [helstrom_equal_prior_formula, hnorm] at h
    linarith
  have hach : binarySuccessProb (1 / 2) (1 / 2) σ₀ σ₁ xBasisPOVM = 3 / 4 := by
    rw [binarySuccessProb_eq]
    have h0 : xBasisPOVM.densityProb σ₀ false = 1 := by
      change xBasisPOVM.densityProb (exampleOneQueryProtocol.inducedState example2Rho0) false = 1
      rw [hind.1, xBasisPOVM_densityProb_prod, Bool.cond_false,
        pureState_mul_self_of_norm_eq_one ketPlusAddr norm_ketPlusAddr, trace_pureState,
        norm_ketPlusAddr]
      norm_num
    have h1 : xBasisPOVM.densityProb σ₁ true = 1 / 2 := by
      change xBasisPOVM.densityProb (exampleOneQueryProtocol.inducedState example2Rho1) true = 1 / 2
      rw [hind.2, xBasisPOVM_densityProb_prod, Bool.cond_true, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, trace_pureState, norm_ketMinusAddr]
      norm_num
    rw [h0, h1]
    norm_num
  exact ⟨hnorm, hle, hach⟩

/-! ### Example III: Relative phases in entangled memories (`ex:phaseblind`) -/

/-- Entangled two-qubit memory state `|Φ⁺⟩_M = (|00⟩ + |11⟩) / √2` (`main.tex`, Example 5.3). -/
noncomputable def ketPhiPlus : EuclideanSpace ℂ (TruthTable 1) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket table00 + ket table11)

/-- Entangled two-qubit memory state `|Φ⁻⟩_M = (|00⟩ - |11⟩) / √2` (`main.tex`, Example 5.3). -/
noncomputable def ketPhiMinus : EuclideanSpace ℂ (TruthTable 1) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket table00 - ket table11)

/-- `|Φ⁺⟩_M` has unit norm. -/
lemma norm_ketPhiPlus : ‖ketPhiPlus‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ m : TruthTable 1, ‖ketPhiPlus.ofLp m‖ ^ 2 =
      ‖ketPhiPlus.ofLp table00‖ ^ 2 + ‖ketPhiPlus.ofLp table11‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({table00, table11} : Finset (TruthTable 1)))]
    · rw [Finset.sum_pair table00_ne_table11]
    · intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [ketPhiPlus, ket_apply, hm.1, hm.2]
  rw [hsum]
  have h00 : ketPhiPlus.ofLp table00 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [ketPhiPlus, ket_apply, table00_ne_table11]
  have h11 : ketPhiPlus.ofLp table11 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [ketPhiPlus, ket_apply, table00_ne_table11.symm]
  rw [h00, h11]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  norm_num

/-- `|Φ⁻⟩_M` has unit norm. -/
lemma norm_ketPhiMinus : ‖ketPhiMinus‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ m : TruthTable 1, ‖ketPhiMinus.ofLp m‖ ^ 2 =
      ‖ketPhiMinus.ofLp table00‖ ^ 2 + ‖ketPhiMinus.ofLp table11‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({table00, table11} : Finset (TruthTable 1)))]
    · rw [Finset.sum_pair table00_ne_table11]
    · intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [ketPhiMinus, ket_apply, hm.1, hm.2]
  rw [hsum]
  have h00 : ketPhiMinus.ofLp table00 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [ketPhiMinus, ket_apply, table00_ne_table11]
  have h11 : ketPhiMinus.ofLp table11 = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [ketPhiMinus, ket_apply, table00_ne_table11.symm]
  rw [h00, h11]
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  norm_num

/-- `|Φ⁺⟩⟨Φ⁺|_M` and `|Φ⁻⟩⟨Φ⁻|_M` are distinct (indeed orthogonal) pure states. -/
theorem example3_states_distinct : pureState ketPhiPlus ≠ pureState ketPhiMinus := by
  intro h
  have hentry := congr_fun (congr_fun h table00) table11
  have hp00 : ketPhiPlus.ofLp table00 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [ketPhiPlus, ket_apply, table00_ne_table11]
  have hp11 : ketPhiPlus.ofLp table11 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [ketPhiPlus, ket_apply, table00_ne_table11.symm]
  have hm00 : ketPhiMinus.ofLp table00 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [ketPhiMinus, ket_apply, table00_ne_table11]
  have hm11 : ketPhiMinus.ofLp table11 = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [ketPhiMinus, ket_apply, table00_ne_table11.symm]
  rw [pureState_apply, pureState_apply, hp00, hp11, hm00, hm11, star_neg, mul_neg,
    inv_sqrt_two_mul_star_self] at hentry
  norm_num at hentry

/-- `|Φ⁺⟩⟨Φ⁺|_M` and `|Φ⁻⟩⟨Φ⁻|_M` have identical truth-table diagonals (probability `1/2` on `00`
and `11`, and `0` elsewhere) (`main.tex`, Example 5.3). -/
theorem example3_same_diagonal (m : TruthTable 1) :
    pureState ketPhiPlus m m = pureState ketPhiMinus m m ∧
    pureState ketPhiPlus m m = if m = table00 ∨ m = table11 then (2⁻¹ : ℂ) else 0 := by
  by_cases h0 : m = table00
  · subst h0
    simp [pureState_apply, ketPhiPlus, ketPhiMinus, ket_apply, table00_ne_table11,
      inv_sqrt_two_mul_self]
  · by_cases h1 : m = table11
    · subst h1
      simp [pureState_apply, ketPhiPlus, ketPhiMinus, ket_apply, table00_ne_table11.symm,
        inv_sqrt_two_mul_self]
    · simp [pureState_apply, ketPhiPlus, ketPhiMinus, ket_apply, h0, h1]

/-- **Example III (`ex:phaseblind`)**: For every finite ancilla `R`, every query count `t`, and
every read-only protocol `P`, `|Φ⁺⟩_M` and `|Φ⁻⟩_M` induce identical accessible states
`σ^(0) = σ^(1)`, and every two-outcome POVM achieves equal-prior success probability `1/2`. -/
theorem example3_indistinguishable {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol 1 R t) :
    P.inducedState (pureState ketPhiPlus) = P.inducedState (pureState ketPhiMinus) ∧
    (∀ M : POVM Bool (Accessible 1 R),
      binarySuccessProb (1 / 2) (1 / 2)
        (P.inducedState (pureState ketPhiPlus))
        (P.inducedState (pureState ketPhiMinus)) M = 1 / 2) := by
  have heq : P.inducedState (pureState ketPhiPlus) = P.inducedState (pureState ketPhiMinus) :=
    readOnly_opacity_indistinguishable_of_same_diagonal P (fun m ↦ (example3_same_diagonal m).1)
  refine ⟨heq, fun M ↦ ?_⟩
  rw [heq, binarySuccessProb_eq]
  have hdens : IsDensityMatrix (P.inducedState (pureState ketPhiMinus)) :=
    P.isDensityMatrix_inducedState (isDensityMatrix_pureState norm_ketPhiMinus)
  have hsum := M.sum_densityProb (P.inducedState (pureState ketPhiMinus))
  rw [Fintype.sum_bool, hdens.trace_eq_one, Complex.one_re] at hsum
  linarith

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Joint non-vacuity witness on non-degenerate intended-domain objects: a nontrivial `t = 2`
protocol with nontrivial 1-qubit ancilla `R = Bool` (`dim S = 8`), an entangled joint
memory-reference state on `TruthTable 1 × Bool` whose image is separable, and a concrete pair of
overlapping truth-table distributions with `0 < TV(p₀, p₁) < 1` saturating Proposition 4.6(1). -/
theorem witness_nontrivial_protocol_and_bounds :
    (∃ (P : ReadOnlyProtocol 1 Bool 2),
      Fintype.card (Accessible 1 Bool) = 8 ∧
      IsEntanglementBreaking P.inducedChannel ∧
      P.inducedState (pureState ketPhiPlus) = P.inducedState (pureState ketPhiMinus)) ∧
    (∃ (p₀ p₁ : PMF (TruthTable 1)),
      0 < totalVariation p₀ p₁ ∧ totalVariation p₀ p₁ < 1 ∧
      traceDistance (diagonalMixture exampleOneQueryProtocol p₀)
        (diagonalMixture exampleOneQueryProtocol p₁) = totalVariation p₀ p₁ ∧
      HaveOrthogonalSupports (posDiffMixture exampleOneQueryProtocol p₀ p₁)
        (negDiffMixture exampleOneQueryProtocol p₀ p₁)) := by
  constructor
  · let P : ReadOnlyProtocol 1 Bool 2 :=
      { initState := pureState (prodState (prodState ketPlusAddr ketMinus) ketPlus)
        initState_isDensity := by
          apply isDensityMatrix_pureState
          rw [norm_prodState, norm_prodState, norm_ketPlusAddr, norm_ketMinus, norm_ketPlus]
          norm_num
        stepChannel := fun _ ↦ CPTPMap.id (Accessible 1 Bool) }
    refine ⟨P, by decide, inducedChannel_entanglementBreaking P,
      (example3_indistinguishable P).1⟩
  · let p₀ := truthTablePMF example2Rho0 isDensityMatrix_example2Rho0
    let p₁ := truthTablePMF example2Rho1 isDensityMatrix_example2Rho1
    have htv : totalVariation p₀ p₁ = 1 / 2 := by
      have hp0_toReal : ∀ m, (p₀ m).toReal =
          if m = table00 ∨ m = table11 then 1 / 2 else 0 := fun m ↦ by
        rw [truthTablePMF_toReal, truthTableProb_eq, example2Rho0, Matrix.add_apply,
          Matrix.smul_apply, Matrix.smul_apply, pureState_apply, pureState_apply]
        by_cases h0 : m = table00
        · subst h0; simp [ket_apply, table00_ne_table11]
        · by_cases h1 : m = table11
          · subst h1; simp [ket_apply, table00_ne_table11.symm]
          · simp [ket_apply, h0, h1]
      have hp1_toReal : ∀ m, (p₁ m).toReal =
          if m = table00 ∨ m = table01 then 1 / 2 else 0 := fun m ↦ by
        rw [truthTablePMF_toReal, truthTableProb_eq, example2Rho1, Matrix.add_apply,
          Matrix.smul_apply, Matrix.smul_apply, pureState_apply, pureState_apply]
        by_cases h0 : m = table00
        · subst h0; simp [ket_apply, table00_ne_table01]
        · by_cases h1 : m = table01
          · subst h1; simp [ket_apply, table00_ne_table01.symm]
          · simp [ket_apply, h0, h1]
      rw [totalVariation_eq_half_sum]
      have hsum : ∑ m : TruthTable 1, |(p₀ m).toReal - (p₁ m).toReal| =
          |(p₀ table11).toReal - (p₁ table11).toReal| +
          |(p₀ table01).toReal - (p₁ table01).toReal| := by
        rw [← Finset.sum_subset (Finset.subset_univ ({table11, table01} : Finset (TruthTable 1)))]
        · rw [Finset.sum_pair table01_ne_table11.symm]
        · intro m _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          rw [hp0_toReal m, hp1_toReal m]
          by_cases h0 : m = table00
          · subst h0; simp
          · simp [h0, hm.1, hm.2]
      rw [hsum, hp0_toReal, hp1_toReal, hp0_toReal, hp1_toReal]
      simp [table00_ne_table11.symm, table00_ne_table01.symm, table01_ne_table11,
        table01_ne_table11.symm]
      norm_num
    have hdiag0 : diagonalMixture exampleOneQueryProtocol p₀ =
        exampleOneQueryProtocol.inducedState example2Rho0 :=
      diagonalMixture_truthTablePMF exampleOneQueryProtocol isDensityMatrix_example2Rho0
    have hdiag1 : diagonalMixture exampleOneQueryProtocol p₁ =
        exampleOneQueryProtocol.inducedState example2Rho1 :=
      diagonalMixture_truthTablePMF exampleOneQueryProtocol isDensityMatrix_example2Rho1
    have htd : traceDistance (diagonalMixture exampleOneQueryProtocol p₀)
        (diagonalMixture exampleOneQueryProtocol p₁) = 1 / 2 := by
      rw [hdiag0, hdiag1, traceDistance, example2_helstrom_opt_three_fourths.1]
    have hα : 0 < totalVariation p₀ p₁ := by linarith
    have htight := prop_quant_tv_tightness exampleOneQueryProtocol hα
    refine ⟨p₀, p₁, hα, by linarith, by rw [htd, htv], ?_⟩
    exact htight.2.2.2.mp (by rw [htd, htv])

end Papers.arxiv_2512_18526
