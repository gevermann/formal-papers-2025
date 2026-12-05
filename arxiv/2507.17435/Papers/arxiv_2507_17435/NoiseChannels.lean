module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye-Chao Liu, Jannis Halbey, Sebastian
   Pokutta, Sébastien Designolle, "Unified Toolbox for Multipartite Entanglement Certification",
   arXiv:2507.17435 (v3), https://arxiv.org/abs/2507.17435, DOI:
   https://doi.org/10.1103/tfsh-lwdj. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannel
public import Papers.arxiv_2507_17435.RobustWitnessAndSeparableBall

import Papers.arxiv_2507_17435.HorodeckiState

/-!
# Quantum Noise Channels and Bell-State Robustness Thresholds

Local quantum channel actions, Bell states and Bell fidelity, the depolarizing and balanced local
depolarizing channels, the `d × d` maximally entangled white-noise threshold analysis, and the
bit-flip, phase-flip, amplitude-damping, and phase-damping robustness thresholds for the two-qubit
Bell state (`arXiv:2507.17435v3`), proved under standard Lean axioms.

## Main declarations

- **Local channel action and Bell fidelity**: `finTwoArrowEquivProd`, `applyFirstChannel`,
  `applySecondChannel`, `applySecondQubitChannel`, `isQuantumChannel_applySecondQubitChannel`,
  `isDensityMatrix_applySecondQubitChannel`, `bellFidelity`, `twoQubitPsiPlus`, `twoQubitPhiMinus`,
  `re_trace_twoQubitPsiPlus_mul_le_half`, and `re_trace_twoQubitPhiMinus_mul_le_half`.
- **Depolarizing and balanced local depolarizing channels**: `depolarizingChannel`,
  `isQuantumChannel_depolarizingChannel`, `balancedLocalDepolarizing`,
  `isQuantumChannel_balancedLocalDepolarizing`,
  `balancedLocalDepolarizing_eq_whiteNoiseState_of_maximallyMixed_marginals`,
  `isLeast_balancedLocalDepolarizing_twoQubitPhiPlus`, `maxEntangledState`,
  `re_trace_maxEntangledState_mul_le_inv`,
  `isKEntangled_whiteNoiseState_maxEntangledState_inv_succ`, and
  `d_div_add_one_le_whiteNoiseThreshold_maxEntangledState`.
- **Qubit noise channels and exact thresholds**: `bitFlipChannel`, `phaseFlipChannel`,
  `ampDampingChannel`, `phaseDampingChannel`, `IsQuantumChannel` proofs, outputs on
  `twoQubitPhiPlus`, `bellFidelity` formulas, separable boundary states, entangled ranges, and
  `IsLeast` separability thresholds (`1 / 2`, `1 / 2`, `1`, `1`).

## Source correspondence

Read against `LHPD25_v3.tex` (`arXiv:2507.17435v3`):
- Main text lines 384-413 (`\cref{fig:channel}`), Appendix F2 (`\label{app:noise}`, lines
  1679-1757), and Table II: `depolarizingChannel`,
  `balancedLocalDepolarizing`, `bitFlipChannel`, `phaseFlipChannel`, `ampDampingChannel`,
  `phaseDampingChannel`, and their Bell-state thresholds and fidelities.

## Formalization notes

- Appendix F2 (line 1696) states the white-noise robustness threshold of the `d × d` maximally
  entangled state as `p = 1 / (d + 1)` instead of `p = d / (d + 1)` (`1 / (d + 1)` is the
  visibility `1 - p`). For every `d ≥ 2`, `whiteNoiseState _ (maxEntangledState d) (1 / (d + 1))`
  has Bell overlap `(d ^ 3 + 1) / (d ^ 2 * (d + 1)) > 1 / d` and is `2`-entangled
  (`isKEntangled_whiteNoiseState_maxEntangledState_inv_succ`); more generally,
  `d / (d + 1) ≤ whiteNoiseThreshold _ 2 (maxEntangledState d)`.
- Appendix F2 (line 1702) writes `∑ E_i E_i† ≤ 1` in its Kraus completeness summary, whereas
  standard CPTP channel completeness is `∑ i, (K i)ᴴ * K i = 1` (used in
  `isQuantumChannel_krausChannel`; amplitude damping at `γ > 0` violates `∑ E_i E_i† ≤ 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_17435

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma finTwo_eq (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma finTwoArrow_eq (x : Fin 2 → Fin 2) :
    x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![1, 0] ∨ x = ![1, 1] := by
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rcases finTwo_eq (x 0) with h0 | h0 <;> rcases finTwo_eq (x 1) with h1 | h1 <;>
    rw [hx, h0, h1] <;> simp

private lemma inv_sqrt2_sq :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt2_mul_star :
    (Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, inv_sqrt2_sq]

/-! ### 1. Local channel action, Bell states, and Bell fidelity -/

section LocalChannelAndBell

/-- Canonical equivalence `(Fin 2 → m) ≃ m × m` sending `x ↦ (x 0, x 1)`. -/
def finTwoArrowEquivProd (m : Type*) : (Fin 2 → m) ≃ m × m where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- Definitional equation for `finTwoArrowEquivProd`. -/
theorem finTwoArrowEquivProd_def (m : Type*) :
    finTwoArrowEquivProd m =
      { toFun := fun x ↦ (x 0, x 1), invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun x ↦ by ext i; fin_cases i <;> rfl, right_inv := fun _ ↦ rfl } := by rfl

/-- Forward evaluation of `finTwoArrowEquivProd`. -/
@[simp] theorem finTwoArrowEquivProd_apply (m : Type*) (x : Fin 2 → m) :
    finTwoArrowEquivProd m x = (x 0, x 1) := by rfl

/-- Inverse evaluation of `finTwoArrowEquivProd`. -/
@[simp] theorem finTwoArrowEquivProd_symm_apply (m : Type*) (p : m × m) :
    (finTwoArrowEquivProd m).symm p = ![p.1, p.2] := by rfl

private def reindexChannel {α β : Type*} (e : α ≃ β) : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun X := X.submatrix e.symm e.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def idTensorMap (k : Type*) {m n : Type*} (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (k × m) (k × m) ℂ →ₗ[ℂ] Matrix (k × n) (k × n) ℂ where
  toFun X := Matrix.of fun p q ↦ Φ (Matrix.of fun i j ↦ X (p.1, i) (q.1, j)) p.2 q.2
  map_add' X Y := by ext p q; exact congr_fun₂ (map_add Φ _ _) p.2 q.2
  map_smul' c X := by ext p q; exact congr_fun₂ (map_smul Φ c _) p.2 q.2

private lemma isQuantumChannel_reindexChannel {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) : QuantumInformation.IsQuantumChannel (reindexChannel e) := by
  refine QuantumInformation.isQuantumChannel_iff.mpr
    ⟨QuantumInformation.isCPMap_iff.mpr fun k M hM ↦ ?_, fun X ↦ ?_⟩
  · let eProd : Fin k × β ≃ Fin k × α := (Equiv.refl (Fin k)).prodCongr e.symm
    have hsub : QuantumInformation.blockLift (Fin k) (reindexChannel e) M =
        M.submatrix eProd eProd := by ext p q; rw [QuantumInformation.blockLift_apply]; rfl
    rw [hsub]; exact hM.submatrix eProd
  · simp only [Matrix.trace, Matrix.diag_apply]; exact Equiv.sum_comp e.symm fun a ↦ X a a

private lemma isQuantumChannel_idTensorMap {k m n : Type*} [Fintype k] [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : QuantumInformation.IsQuantumChannel Φ) :
    QuantumInformation.IsQuantumChannel (idTensorMap k Φ) := by
  refine QuantumInformation.isQuantumChannel_iff.mpr
    ⟨QuantumInformation.isCPMap_iff.mpr fun r M hM ↦ ?_, fun X ↦ ?_⟩
  · let s := Fintype.card (Fin r × k)
    let eFin : Fin r × k ≃ Fin s := Fintype.equivFin (Fin r × k)
    let eM : Fin s × m ≃ Fin r × k × m :=
      (eFin.symm.prodCongr (Equiv.refl m)).trans (Equiv.prodAssoc (Fin r) k m)
    let eN : Fin s × n ≃ Fin r × k × n :=
      (eFin.symm.prodCongr (Equiv.refl n)).trans (Equiv.prodAssoc (Fin r) k n)
    have hsub : (QuantumInformation.blockLift (Fin r) (idTensorMap k Φ) M).submatrix eN eN =
        QuantumInformation.blockLift (Fin s) Φ (M.submatrix eM eM) := by
      ext ⟨i, c⟩ ⟨j, c'⟩
      simp only [Matrix.submatrix_apply, QuantumInformation.blockLift_apply]
      rfl
    rw [← Matrix.posSemidef_submatrix_equiv eN, hsub]
    exact (QuantumInformation.isCPMap_iff.mp hΦ.isCPMap) s (M.submatrix eM eM)
      ((Matrix.posSemidef_submatrix_equiv eM).mpr hM)
  · simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ ↦ hΦ.trace_eq (Matrix.of fun i j ↦ X (a, i) (a, j))

private lemma isQuantumChannel_convex {m n : Type*} [Fintype m] [Fintype n]
    {Φ Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : QuantumInformation.IsQuantumChannel Φ) (hΨ : QuantumInformation.IsQuantumChannel Ψ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    QuantumInformation.IsQuantumChannel (((1 - p : ℝ) : ℂ) • Φ + (p : ℂ) • Ψ) := by
  refine QuantumInformation.isQuantumChannel_iff.mpr ⟨?_, fun X ↦ ?_⟩
  · exact (hΦ.isCPMap.smul (sub_nonneg.mpr hp.2)).add (hΨ.isCPMap.smul hp.1)
  · simp [Matrix.trace_add, Matrix.trace_smul, hΦ.trace_eq X, hΨ.trace_eq X]; ring

/-- Action `Φ ⊗ I` of `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ` on the first subsystem of
`Fin 2 → m`. -/
def applyFirstChannel (m : Type*) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) :
    Matrix (Fin 2 → m) (Fin 2 → m) ℂ →ₗ[ℂ] Matrix (Fin 2 → m) (Fin 2 → m) ℂ where
  toFun X :=
    (idTensorMap m Φ
      (X.submatrix ((finTwoArrowEquivProd m).trans (Equiv.prodComm m m)).symm
        ((finTwoArrowEquivProd m).trans (Equiv.prodComm m m)).symm)).submatrix
      ((finTwoArrowEquivProd m).trans (Equiv.prodComm m m))
      ((finTwoArrowEquivProd m).trans (Equiv.prodComm m m))
  map_add' X Y := by ext x y; exact congr_fun₂ (map_add Φ _ _) (x 0) (y 0)
  map_smul' c X := by ext x y; exact congr_fun₂ (map_smul Φ c _) (x 0) (y 0)

/-- Entrywise evaluation formula for `applyFirstChannel`. -/
@[simp] theorem applyFirstChannel_apply (m : Type*) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ)
    (X : Matrix (Fin 2 → m) (Fin 2 → m) ℂ) (x y : Fin 2 → m) :
    applyFirstChannel m Φ X x y =
      Φ (X.submatrix (fun a ↦ ![a, x 1]) (fun b ↦ ![b, y 1])) (x 0) (y 0) := by rfl

/-- If `Φ` is a quantum channel, then `applyFirstChannel m Φ` is a quantum channel. -/
theorem isQuantumChannel_applyFirstChannel (m : Type*) [Fintype m]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : QuantumInformation.IsQuantumChannel Φ) :
    QuantumInformation.IsQuantumChannel (applyFirstChannel m Φ) := by
  let e : (Fin 2 → m) ≃ m × m := (finTwoArrowEquivProd m).trans (Equiv.prodComm m m)
  have hcomp : applyFirstChannel m Φ =
      (reindexChannel e.symm).comp ((idTensorMap m Φ).comp (reindexChannel e)) := by
    apply LinearMap.ext; intro X; ext x y; rfl
  rw [hcomp]
  exact (isQuantumChannel_reindexChannel e.symm).comp
    ((isQuantumChannel_idTensorMap hΦ).comp (isQuantumChannel_reindexChannel e))

/-- Action `I ⊗ Φ` of `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ` on the second subsystem of
`Fin 2 → m`. -/
def applySecondChannel (m : Type*) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) :
    Matrix (Fin 2 → m) (Fin 2 → m) ℂ →ₗ[ℂ] Matrix (Fin 2 → m) (Fin 2 → m) ℂ where
  toFun X :=
    (idTensorMap m Φ
      (X.submatrix (finTwoArrowEquivProd m).symm (finTwoArrowEquivProd m).symm)).submatrix
      (finTwoArrowEquivProd m) (finTwoArrowEquivProd m)
  map_add' X Y := by ext x y; exact congr_fun₂ (map_add Φ _ _) (x 1) (y 1)
  map_smul' c X := by ext x y; exact congr_fun₂ (map_smul Φ c _) (x 1) (y 1)

/-- Entrywise evaluation formula for `applySecondChannel`. -/
@[simp] theorem applySecondChannel_apply (m : Type*) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ)
    (X : Matrix (Fin 2 → m) (Fin 2 → m) ℂ) (x y : Fin 2 → m) :
    applySecondChannel m Φ X x y =
      Φ (X.submatrix (fun a ↦ ![x 0, a]) (fun b ↦ ![y 0, b])) (x 1) (y 1) := by rfl

/-- If `Φ` is a quantum channel, then `applySecondChannel m Φ` is a quantum channel. -/
theorem isQuantumChannel_applySecondChannel (m : Type*) [Fintype m]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : QuantumInformation.IsQuantumChannel Φ) :
    QuantumInformation.IsQuantumChannel (applySecondChannel m Φ) := by
  have hcomp : applySecondChannel m Φ =
      (reindexChannel (finTwoArrowEquivProd m).symm).comp
        ((idTensorMap m Φ).comp (reindexChannel (finTwoArrowEquivProd m))) := by
    apply LinearMap.ext; intro X; ext x y; rfl
  rw [hcomp]
  exact (isQuantumChannel_reindexChannel (finTwoArrowEquivProd m).symm).comp
    ((isQuantumChannel_idTensorMap hΦ).comp (isQuantumChannel_reindexChannel _))

/-- Action `I ⊗ Φ` of a single-qubit map `Φ` on the second qubit of a two-qubit operator. -/
def applySecondQubitChannel (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  applySecondChannel (Fin 2) Φ

/-- Definitional equation for `applySecondQubitChannel`. -/
theorem applySecondQubitChannel_def
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    applySecondQubitChannel Φ = applySecondChannel (Fin 2) Φ := by rfl

/-- Entrywise evaluation formula for `applySecondQubitChannel`. -/
@[simp] theorem applySecondQubitChannel_apply
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (x y : Fin 2 → Fin 2) :
    applySecondQubitChannel Φ ρ x y =
      Φ (ρ.submatrix (fun a ↦ ![x 0, a]) (fun b ↦ ![y 0, b])) (x 1) (y 1) := by rfl

/-- If `Φ` is a quantum channel, then `applySecondQubitChannel Φ` is a quantum channel. -/
theorem isQuantumChannel_applySecondQubitChannel
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : QuantumInformation.IsQuantumChannel Φ) :
    QuantumInformation.IsQuantumChannel (applySecondQubitChannel Φ) :=
  isQuantumChannel_applySecondChannel (Fin 2) hΦ

/-- If `Φ` is a quantum channel and `ρ` is a density matrix, then `applySecondQubitChannel Φ ρ` is
a density matrix. -/
theorem isDensityMatrix_applySecondQubitChannel
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : QuantumInformation.IsQuantumChannel Φ)
    {ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) :
    (applySecondQubitChannel Φ ρ).IsDensityMatrix :=
  (isQuantumChannel_applySecondQubitChannel hΦ).isDensityMatrix hρ

/-- Kraus operator-sum map `X ↦ ∑ i, K i * X * (K i)ᴴ`. -/
def krausChannel {ι m : Type*} [Fintype ι] [Fintype m] (K : ι → Matrix m m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
  ∑ i, QuantumInformation.krausConjLinearMap (K i)

/-- Definitional equation for `krausChannel`. -/
theorem krausChannel_def {ι m : Type*} [Fintype ι] [Fintype m] (K : ι → Matrix m m ℂ) :
    krausChannel K = ∑ i, QuantumInformation.krausConjLinearMap (K i) := by rfl

/-- Evaluation of `krausChannel`. -/
@[simp] theorem krausChannel_apply {ι m : Type*} [Fintype ι] [Fintype m]
    (K : ι → Matrix m m ℂ) (X : Matrix m m ℂ) :
    krausChannel K X = ∑ i, K i * X * (K i)ᴴ := by
  simp only [krausChannel_def, LinearMap.sum_apply, QuantumInformation.krausConjLinearMap_apply]

/-- A Kraus map satisfying `∑ i, (K i)ᴴ * K i = 1` is a quantum channel. -/
theorem isQuantumChannel_krausChannel {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    {K : ι → Matrix m m ℂ} (hK : ∑ i, (K i)ᴴ * K i = 1) :
    QuantumInformation.IsQuantumChannel (krausChannel K) := by
  refine QuantumInformation.isQuantumChannel_iff.mpr ⟨?_, fun X ↦ ?_⟩
  · exact QuantumInformation.isCPMap_sum Finset.univ _ fun i _ ↦
      QuantumInformation.isCPMap_conj (K i)
  · simp only [krausChannel_apply, Matrix.trace_sum]
    have hcyc (i : ι) : (K i * X * (K i)ᴴ).trace = ((K i)ᴴ * K i * X).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

private lemma applySecondChannel_krausChannel_pureProjector {ι m : Type*} [Fintype ι] [Fintype m]
    (K : ι → Matrix m m ℂ) (ψ : (Fin 2 → m) → ℂ) :
    applySecondChannel m (krausChannel K) (pureProjector ψ) =
      ∑ r : ι, pureProjector (fun x : Fin 2 → m ↦ ∑ a : m, K r (x 1) a * ψ ![x 0, a]) := by
  ext x y
  simp only [applySecondChannel_apply, krausChannel_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, pureProjector_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma applySecondChannel_piKronecker {m : Type*} (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ)
    (A B : Matrix m m ℂ) :
    applySecondChannel m Φ (Matrix.piKronecker ![A, B]) = Matrix.piKronecker ![A, Φ B] := by
  ext x y
  have hsub : (Matrix.piKronecker ![A, B]).submatrix (fun a ↦ ![x 0, a]) (fun b ↦ ![y 0, b]) =
      A (x 0) (y 0) • B := by
    ext a b; simp [Matrix.piKronecker_apply, Fin.prod_univ_two]
  rw [applySecondChannel_apply, hsub, map_smul, Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.piKronecker_apply, Fin.prod_univ_two]

/-- Fidelity `Re Tr(|Φ⁺⟩⟨Φ⁺| ρ)` of `ρ` with the ideal Bell state `twoQubitPhiPlus`. -/
def bellFidelity (ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) : ℝ :=
  ((twoQubitPhiPlus * ρ).trace).re

/-- Definitional equation for `bellFidelity`. -/
theorem bellFidelity_def :
    bellFidelity = fun ρ ↦ ((twoQubitPhiPlus * ρ).trace).re := by rfl

/-- Evaluation of `bellFidelity`. -/
@[simp] theorem bellFidelity_apply (ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    bellFidelity ρ = ((twoQubitPhiPlus * ρ).trace).re := by rfl

/-- `bellFidelity` is additive. -/
theorem bellFidelity_add (ρ σ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    bellFidelity (ρ + σ) = bellFidelity ρ + bellFidelity σ := by
  simp only [bellFidelity_apply, mul_add, Matrix.trace_add, Complex.add_re]

/-- `bellFidelity` commutes with real scalar multiplication. -/
theorem bellFidelity_smul (r : ℝ) (ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    bellFidelity (r • ρ) = r * bellFidelity ρ := by
  simp only [bellFidelity_apply, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul]

/-- The Bell fidelity of `twoQubitPhiPlus` itself is `1`. -/
theorem bellFidelity_twoQubitPhiPlus : bellFidelity twoQubitPhiPlus = 1 :=
  re_trace_twoQubitPhiPlus_self

/-- Every two-qubit separable state `τ ∈ 𝒮_2` has `bellFidelity τ ≤ 1 / 2`. -/
theorem bellFidelity_le_half_of_mem_kSeparableStates
    {τ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hτ : τ ∈ kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2) :
    bellFidelity τ ≤ 1 / 2 :=
  re_trace_twoQubitPhiPlus_mul_le_half hτ

/-- Two-qubit Bell projector `|Ψ⁺⟩⟨Ψ⁺|` for `|Ψ⁺⟩ = (|01⟩ + |10⟩) / √2`. -/
def twoQubitPsiPlus : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  pureProjector (fun x ↦ if x 0 ≠ x 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)

/-- Definitional equation for `twoQubitPsiPlus`. -/
theorem twoQubitPsiPlus_def :
    twoQubitPsiPlus =
      pureProjector (fun x ↦ if x 0 ≠ x 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) := by rfl

/-- Matrix entry `(x, y)` of `twoQubitPsiPlus`. -/
@[simp] theorem twoQubitPsiPlus_apply (x y : Fin 2 → Fin 2) :
    twoQubitPsiPlus x y = if x 0 ≠ x 1 ∧ y 0 ≠ y 1 then (2 : ℂ)⁻¹ else 0 := by
  rw [twoQubitPsiPlus_def, pureProjector_apply]
  by_cases hx : x 0 ≠ x 1 <;> by_cases hy : y 0 ≠ y 1 <;> simp [hx, hy, inv_sqrt2_sq]

/-- Two-qubit Bell projector `|Φ⁻⟩⟨Φ⁻|` for `|Φ⁻⟩ = (|00⟩ - |11⟩) / √2`. -/
def twoQubitPhiMinus : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  pureProjector (fun x ↦ if x 0 = x 1 then
    (if x 0 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else -((1 / Real.sqrt 2 : ℝ) : ℂ)) else 0)

/-- Definitional equation for `twoQubitPhiMinus`. -/
theorem twoQubitPhiMinus_def :
    twoQubitPhiMinus = pureProjector (fun x ↦ if x 0 = x 1 then
      (if x 0 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else -((1 / Real.sqrt 2 : ℝ) : ℂ)) else 0) := by
  rfl

/-- Matrix entry `(x, y)` of `twoQubitPhiMinus`. -/
@[simp] theorem twoQubitPhiMinus_apply (x y : Fin 2 → Fin 2) :
    twoQubitPhiMinus x y =
      if x 0 = x 1 ∧ y 0 = y 1 then (if x 0 = y 0 then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) else 0 := by
  rw [twoQubitPhiMinus_def, pureProjector_apply]
  rcases finTwoArrow_eq x with rfl | rfl | rfl | rfl <;>
    rcases finTwoArrow_eq y with rfl | rfl | rfl | rfl <;>
    simp [inv_sqrt2_sq]

private lemma sum_finTwoArrow {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin 2) → α) :
    ∑ x : Fin 2 → Fin 2, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← Equiv.sum_comp (finTwoArrowEquivProd (Fin 2)).symm, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, finTwoArrowEquivProd_symm_apply]; abel

/-- Self-overlap `Re Tr(|Ψ⁺⟩⟨Ψ⁺| |Ψ⁺⟩⟨Ψ⁺|) = 1`. -/
theorem re_trace_twoQubitPsiPlus_self : ((twoQubitPsiPlus * twoQubitPsiPlus).trace).re = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, twoQubitPsiPlus_apply,
    sum_finTwoArrow]
  norm_num

/-- Self-overlap `Re Tr(|Φ⁻⟩⟨Φ⁻| |Φ⁻⟩⟨Φ⁻|) = 1`. -/
theorem re_trace_twoQubitPhiMinus_self : ((twoQubitPhiMinus * twoQubitPhiMinus).trace).re = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, twoQubitPhiMinus_apply,
    sum_finTwoArrow]
  norm_num

/-- `bellFidelity twoQubitPsiPlus = 0`. -/
theorem bellFidelity_twoQubitPsiPlus : bellFidelity twoQubitPsiPlus = 0 := by
  simp only [bellFidelity_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    twoQubitPhiPlus_apply, twoQubitPsiPlus_apply, sum_finTwoArrow]
  norm_num

/-- `bellFidelity twoQubitPhiMinus = 0`. -/
theorem bellFidelity_twoQubitPhiMinus : bellFidelity twoQubitPhiMinus = 0 := by
  simp only [bellFidelity_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    twoQubitPhiPlus_apply, twoQubitPhiMinus_apply, sum_finTwoArrow]
  norm_num

private lemma re_trace_pureProjector_mul_pureProjector {m : Type*} [Fintype m] (u v : m → ℂ) :
    ((pureProjector u * pureProjector v).trace).re = ‖star u ⬝ᵥ v‖ ^ 2 := by
  have htr : (pureProjector u * pureProjector v).trace =
      (star u ⬝ᵥ v) * star (star u ⬝ᵥ v) := by
    calc
      (pureProjector u * pureProjector v).trace
          = ∑ i : m, ∑ j : m, u i * star (u j) * (v j * star (v i)) := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureProjector_apply]
      _ = (∑ j : m, star (u j) * v j) * ∑ i : m, u i * star (v i) := by
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (star u ⬝ᵥ v) * star (star u ⬝ᵥ v) := by
            congr 1; simp [dotProduct, star_sum, mul_comm]
  rw [htr, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma re_trace_bell_mul_le_inv {d : ℕ} (σ : Equiv.Perm (Fin d))
    (s : Fin d → ℂ) (hs : ∀ a, ‖s a‖ = 1 / Real.sqrt d)
    {τ : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ}
    (hτ : τ ∈ kSeparableStates (fun _ : Fin 2 ↦ Fin d) 2) :
    ((pureProjector (fun x : Fin 2 → Fin d ↦ if x 1 = σ (x 0) then s (x 0) else 0) *
        τ).trace).re ≤ 1 / (d : ℝ) := by
  let ψ : (Fin 2 → Fin d) → ℂ := fun x ↦ if x 1 = σ (x 0) then s (x 0) else 0
  have hconv : Convex ℝ {M : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ |
      ((pureProjector ψ * M).trace).re ≤ 1 / (d : ℝ)} := fun u hu v hv a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    calc
      a * ((pureProjector ψ * u).trace).re + b * ((pureProjector ψ * v).trace).re
          ≤ a * (1 / (d : ℝ)) + b * (1 / (d : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = 1 / (d : ℝ) := by rw [← add_mul, hab, one_mul]
  rw [mem_kSeparableStates_iff] at hτ
  refine convexHull_min (fun ρ hρ ↦ ?_) hconv hτ
  rw [mem_kSeparablePureStates_iff] at hρ
  have hcard : IsKSeparablePure (fun _ : Fin 2 ↦ Fin d) (Fintype.card (Fin 2)) ρ := by
    simpa [Fintype.card_fin] using hρ
  obtain ⟨φ, hφ, rfl⟩ := (isKSeparablePure_card_iff (fun _ : Fin 2 ↦ Fin d) ρ).mp hcard
  change ((pureProjector ψ * Matrix.piKronecker fun i ↦ pureProjector (φ i)).trace).re ≤
    1 / (d : ℝ)
  rw [← pureProjector_prod_eq_piKronecker, re_trace_pureProjector_mul_pureProjector]
  have hdot : star ψ ⬝ᵥ (fun x : Fin 2 → Fin d ↦ ∏ i : Fin 2, φ i (x i)) =
      ∑ a : Fin d, star (s a) * (φ 0 a * φ 1 (σ a)) := by
    rw [dotProduct, ← Equiv.sum_comp (finTwoArrowEquivProd (Fin d)).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (σ a)]
    · simp [ψ, Fin.prod_univ_two]
    · intro b _ hb; simp [ψ, hb]
    · simp
  have hle : ‖star ψ ⬝ᵥ (fun x : Fin 2 → Fin d ↦ ∏ i : Fin 2, φ i (x i))‖ ≤
      (1 / Real.sqrt d) * ∑ a : Fin d, ‖φ 0 a‖ * ‖φ 1 (σ a)‖ := by
    rw [hdot, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [norm_mul, norm_star, hs a, norm_mul]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : Fin d ↦ ‖φ 0 a‖) (fun a : Fin d ↦ ‖φ 1 (σ a)‖)
  have h0 : ∑ a : Fin d, ‖φ 0 a‖ ^ 2 = 1 := hφ 0
  have h1 : ∑ a : Fin d, ‖φ 1 (σ a)‖ ^ 2 = 1 := (Equiv.sum_comp σ fun b ↦ ‖φ 1 b‖ ^ 2).trans (hφ 1)
  rw [h0, h1, mul_one] at hcs
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq
  exact hsq.trans (mul_le_of_le_one_right (by positivity) hcs)

/-- Upper bound `Re Tr(|Ψ⁺⟩⟨Ψ⁺| τ) ≤ 1 / 2` for every two-qubit separable state `τ ∈ 𝒮_2`. -/
theorem re_trace_twoQubitPsiPlus_mul_le_half
    {τ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hτ : τ ∈ kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2) :
    ((twoQubitPsiPlus * τ).trace).re ≤ 1 / 2 := by
  have heq : twoQubitPsiPlus =
      pureProjector (fun x : Fin 2 → Fin 2 ↦
        if x 1 = Equiv.swap (0 : Fin 2) 1 (x 0) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) := by
    rw [twoQubitPsiPlus_def]
    congr 1; funext x
    rcases finTwoArrow_eq x with rfl | rfl | rfl | rfl <;> simp
  rw [heq]
  simpa using re_trace_bell_mul_le_inv (Equiv.swap (0 : Fin 2) 1)
    (fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ))
    (fun _ ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; simp) hτ

/-- Upper bound `Re Tr(|Φ⁻⟩⟨Φ⁻| τ) ≤ 1 / 2` for every two-qubit separable state `τ ∈ 𝒮_2`. -/
theorem re_trace_twoQubitPhiMinus_mul_le_half
    {τ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hτ : τ ∈ kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2) :
    ((twoQubitPhiMinus * τ).trace).re ≤ 1 / 2 := by
  let s : Fin 2 → ℂ := fun a ↦
    if a = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else -((1 / Real.sqrt 2 : ℝ) : ℂ)
  have heq : twoQubitPhiMinus =
      pureProjector (fun x : Fin 2 → Fin 2 ↦
        if x 1 = Equiv.refl (Fin 2) (x 0) then s (x 0) else 0) := by
    rw [twoQubitPhiMinus_def]
    congr 1; funext x
    rcases finTwoArrow_eq x with rfl | rfl | rfl | rfl <;> simp [s]
  rw [heq]
  simpa using re_trace_bell_mul_le_inv (Equiv.refl (Fin 2)) s (fun a ↦ by
    rcases finTwo_eq a with rfl | rfl <;>
      simp [s, Complex.norm_real]) hτ

end LocalChannelAndBell

/-! ### 2. Depolarizing, balanced local depolarizing, and maximally entangled threshold -/

section DepolarizingAndThreshold

/-- Single-subsystem depolarizing map `D_p(X) = (1 - p) X + (p / |m|) Tr(X) I`. -/
def depolarizingChannel (m : Type*) [Fintype m] [DecidableEq m] (p : ℝ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := (1 - p) • X + (p * (Fintype.card m : ℝ)⁻¹) • (X.trace • (1 : Matrix m m ℂ))
  map_add' X Y := by rw [smul_add, Matrix.trace_add, add_smul, smul_add]; abel
  map_smul' c X := by
    rw [Matrix.trace_smul, smul_assoc, smul_add, smul_comm (1 - p) c X,
      smul_comm (p * (Fintype.card m : ℝ)⁻¹) c (X.trace • (1 : Matrix m m ℂ)), RingHom.id_apply]

/-- Definitional equation for `depolarizingChannel`. -/
theorem depolarizingChannel_def (m : Type*) [Fintype m] [DecidableEq m] (p : ℝ) :
    depolarizingChannel m p =
      { toFun := fun X ↦
          (1 - p) • X + (p * (Fintype.card m : ℝ)⁻¹) • (X.trace • (1 : Matrix m m ℂ))
        map_add' := fun X Y ↦ by rw [smul_add, Matrix.trace_add, add_smul, smul_add]; abel
        map_smul' := fun c X ↦ by
          rw [Matrix.trace_smul, smul_assoc, smul_add, smul_comm (1 - p) c X,
            smul_comm (p * (Fintype.card m : ℝ)⁻¹) c (X.trace • (1 : Matrix m m ℂ)),
            RingHom.id_apply] } := by rfl

/-- Evaluation of `depolarizingChannel`. -/
@[simp] theorem depolarizingChannel_apply (m : Type*) [Fintype m] [DecidableEq m] (p : ℝ)
    (X : Matrix m m ℂ) :
    depolarizingChannel m p X =
      (1 - p) • X + (p * (Fintype.card m : ℝ)⁻¹) • (X.trace • (1 : Matrix m m ℂ)) := by rfl

/-- For `p ∈ [0, 1]`, `depolarizingChannel m p` is a quantum channel. -/
theorem isQuantumChannel_depolarizingChannel (m : Type*) [Fintype m] [DecidableEq m]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    QuantumInformation.IsQuantumChannel (depolarizingChannel m p) := by
  by_cases hne : Nonempty m
  · let K : m × m → Matrix m m ℂ := fun ij ↦
      Real.sqrt (Fintype.card m : ℝ)⁻¹ • Matrix.single ij.1 ij.2 (1 : ℂ)
    have hcard : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hK_sum : ∑ ij : m × m, (K ij)ᴴ * K ij = 1 := by
      have hterm (i j : m) : (K (i, j))ᴴ * K (i, j) =
          (Fintype.card m : ℝ)⁻¹ • Matrix.single j j (1 : ℂ) := by
        simp only [K, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_single,
          star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.single_mul_single_same, mul_one,
          smul_smul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]
      rw [Fintype.sum_prod_type]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hcard, one_smul]
      exact Matrix.sum_single_one
    have hcomp : depolarizingChannel m p =
        ((1 - p : ℝ) : ℂ) • LinearMap.id + (p : ℂ) • krausChannel K := by
      apply LinearMap.ext; intro X
      have hsum : krausChannel K X =
          (Fintype.card m : ℝ)⁻¹ • (X.trace • (1 : Matrix m m ℂ)) := by
        have hsingle (i j : m) : Matrix.single i j (1 : ℂ) * X * Matrix.single j i (1 : ℂ) =
            X j j • Matrix.single i i (1 : ℂ) := by
          ext a b
          by_cases ha : a = i <;> by_cases hb : b = i
          · subst ha hb
            simp [Matrix.mul_apply, Matrix.single_apply]
          · simp [Matrix.mul_apply, Matrix.single_apply, ha, Ne.symm hb]
          · simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm ha, hb]
          · simp [Matrix.mul_apply, Ne.symm ha, Ne.symm hb]
        rw [krausChannel_apply, Fintype.sum_prod_type]
        have hterm (i j : m) : K (i, j) * X * (K (i, j))ᴴ =
            (Fintype.card m : ℝ)⁻¹ • (X j j • Matrix.single i i (1 : ℂ)) := by
          simp only [K, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_single,
            star_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _)), hsingle]
        have hinner (i : m) :
            ∑ j : m, (Fintype.card m : ℝ)⁻¹ • (X j j • Matrix.single i i (1 : ℂ)) =
              (Fintype.card m : ℝ)⁻¹ • (X.trace • Matrix.single i i (1 : ℂ)) := by
          rw [← Finset.smul_sum, ← Finset.sum_smul]; rfl
        simp_rw [hterm, hinner]
        rw [← Finset.smul_sum, ← Finset.smul_sum, Matrix.sum_single_one]
      ext a b
      simp only [depolarizingChannel_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hsum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.real_smul]
      push_cast; ring
    rw [hcomp]
    exact isQuantumChannel_convex QuantumInformation.isQuantumChannel_id
      (isQuantumChannel_krausChannel hK_sum) hp
  · have : IsEmpty m := not_nonempty_iff.mp hne
    have : Subsingleton (Matrix m m ℂ) := ⟨fun A B ↦ by ext i; exact (IsEmpty.false i).elim⟩
    have hid : depolarizingChannel m p = LinearMap.id := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [hid]; exact QuantumInformation.isQuantumChannel_id

/-- Balanced local depolarizing channel `C_GD(p) = (I ⊗ D_p) ∘ (D_p ⊗ I)` on `Fin 2 → m`. -/
def balancedLocalDepolarizing (m : Type*) [Fintype m] [DecidableEq m] (p : ℝ) :
    Matrix (Fin 2 → m) (Fin 2 → m) ℂ →ₗ[ℂ] Matrix (Fin 2 → m) (Fin 2 → m) ℂ :=
  (applySecondChannel m (depolarizingChannel m p)).comp
    (applyFirstChannel m (depolarizingChannel m p))

/-- Definitional equation for `balancedLocalDepolarizing`. -/
theorem balancedLocalDepolarizing_def (m : Type*) [Fintype m] [DecidableEq m] (p : ℝ) :
    balancedLocalDepolarizing m p =
      (applySecondChannel m (depolarizingChannel m p)).comp
        (applyFirstChannel m (depolarizingChannel m p)) := by rfl

/-- Evaluation of `balancedLocalDepolarizing`. -/
@[simp] theorem balancedLocalDepolarizing_apply (m : Type*) [Fintype m] [DecidableEq m] (p : ℝ)
    (ρ : Matrix (Fin 2 → m) (Fin 2 → m) ℂ) :
    balancedLocalDepolarizing m p ρ =
      applySecondChannel m (depolarizingChannel m p)
        (applyFirstChannel m (depolarizingChannel m p) ρ) := by rfl

/-- For `p ∈ [0, 1]`, `balancedLocalDepolarizing m p` is a quantum channel. -/
theorem isQuantumChannel_balancedLocalDepolarizing (m : Type*) [Fintype m] [DecidableEq m]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    QuantumInformation.IsQuantumChannel (balancedLocalDepolarizing m p) :=
  (isQuantumChannel_applySecondChannel m (isQuantumChannel_depolarizingChannel m hp)).comp
    (isQuantumChannel_applyFirstChannel m (isQuantumChannel_depolarizingChannel m hp))

private lemma marginal_zero_entry {m : Type*} [Fintype m]
    (ρ : Matrix (Fin 2 → m) (Fin 2 → m) ℂ) (a b : m) :
    Matrix.marginal 0 ρ a b = ∑ k : m, ρ ![a, k] ![b, k] := by
  let e : m ≃ ∀ j : {j : Fin 2 // j ≠ 0}, m :=
    ⟨fun k _ ↦ k, fun τ ↦ τ ⟨1, by decide⟩, fun _ ↦ rfl, fun τ ↦ funext fun ⟨j, hj⟩ ↦ by
      fin_cases j
      · exact absurd rfl hj
      · rfl⟩
  rw [Matrix.marginal_apply, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 (c : m) : (Matrix.piSplitRight 0 (fun _ : Fin 2 ↦ m)).symm (e k, c) = ![c, k] := by
    ext i; fin_cases i <;> simp [e]
  rw [h1 a, h1 b]

private lemma marginal_one_entry {m : Type*} [Fintype m]
    (ρ : Matrix (Fin 2 → m) (Fin 2 → m) ℂ) (a b : m) :
    Matrix.marginal 1 ρ a b = ∑ k : m, ρ ![k, a] ![k, b] := by
  let e : m ≃ ∀ j : {j : Fin 2 // j ≠ 1}, m :=
    ⟨fun k _ ↦ k, fun τ ↦ τ ⟨0, by decide⟩, fun _ ↦ rfl, fun τ ↦ funext fun ⟨j, hj⟩ ↦ by
      fin_cases j
      · rfl
      · exact absurd rfl hj⟩
  rw [Matrix.marginal_apply, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 (c : m) : (Matrix.piSplitRight 1 (fun _ : Fin 2 ↦ m)).symm (e k, c) = ![k, c] := by
    ext i; fin_cases i <;> simp [e]
  rw [h1 a, h1 b]

private lemma piKronecker_inv_card_eq_maximallyMixed {m : Type*} [Fintype m] [DecidableEq m] :
    Matrix.piKronecker
        ![(Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ),
          (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)] =
      maximallyMixedState (fun _ : Fin 2 ↦ m) := by
  ext x y
  simp only [Matrix.piKronecker_apply, Fin.prod_univ_two, Complex.real_smul,
    Matrix.one_apply, maximallyMixedState_apply, Fintype.card_fun, Fintype.card_fin]
  by_cases hxy : x = y
  · subst hxy; simp [pow_two]
  · have hneq : ¬(x 0 = y 0 ∧ x 1 = y 1) :=
      fun ⟨h0, h1⟩ ↦ hxy (by ext i; fin_cases i <;> simp [h0, h1])
    by_cases h0 : x 0 = y 0
    · have h1 : x 1 ≠ y 1 := fun h1 ↦ hneq ⟨h0, h1⟩
      simp [hxy, h1]
    · simp [hxy, h0]

/-- Explicit expansion of `balancedLocalDepolarizing m p ρ` matching Eq. (`C_{GD}`). -/
theorem balancedLocalDepolarizing_eq_expansion {m : Type*} [Fintype m] [DecidableEq m]
    (p : ℝ) (ρ : Matrix (Fin 2 → m) (Fin 2 → m) ℂ) :
    balancedLocalDepolarizing m p ρ =
      (1 - p) ^ 2 • ρ +
        (p * (1 - p)) •
          Matrix.piKronecker ![Matrix.marginal 0 ρ, (Fintype.card m : ℝ)⁻¹ • 1] +
        (p * (1 - p)) •
          Matrix.piKronecker ![(Fintype.card m : ℝ)⁻¹ • 1, Matrix.marginal 1 ρ] +
        p ^ 2 • (ρ.trace • maximallyMixedState (fun _ : Fin 2 ↦ m)) := by
  have hx0 (z : Fin 2 → m) : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
  have h1 : applyFirstChannel m (depolarizingChannel m p) ρ =
      (1 - p) • ρ +
        p • Matrix.piKronecker ![(Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ),
          Matrix.marginal 1 ρ] := by
    ext x y
    simp only [applyFirstChannel_apply, depolarizingChannel_apply, Matrix.add_apply,
      Matrix.smul_apply, Complex.real_smul, Matrix.submatrix_apply, hx0 x, hx0 y,
      Matrix.trace, Matrix.diag_apply, Matrix.piKronecker_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← marginal_one_entry]; push_cast; ring
  have h2 : applySecondChannel m (depolarizingChannel m p) ρ =
      (1 - p) • ρ +
        p • Matrix.piKronecker ![Matrix.marginal 0 ρ,
          (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)] := by
    ext x y
    simp only [applySecondChannel_apply, depolarizingChannel_apply, Matrix.add_apply,
      Matrix.smul_apply, Complex.real_smul, Matrix.submatrix_apply, hx0 x, hx0 y,
      Matrix.trace, Matrix.diag_apply, Matrix.piKronecker_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← marginal_zero_entry]; push_cast; ring
  have hrsmul (r : ℝ) (M : Matrix (Fin 2 → m) (Fin 2 → m) ℂ) : r • M = (r : ℂ) • M := by
    ext x y; simp [Complex.real_smul]
  rw [balancedLocalDepolarizing_apply, h1, map_add, hrsmul, hrsmul, map_smul, map_smul, h2,
    applySecondChannel_piKronecker, depolarizingChannel_apply, Matrix.trace_marginal,
    ← piKronecker_inv_card_eq_maximallyMixed]
  ext x y
  simp only [Matrix.piKronecker_apply, Fin.prod_univ_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul, smul_eq_mul]
  push_cast; ring

/-- When both marginals of `ρ` are `(Fintype.card m : ℝ)⁻¹ • 1`, `balancedLocalDepolarizing m p ρ`
agrees with `whiteNoiseState _ ρ (2 * p - p ^ 2)`. -/
theorem balancedLocalDepolarizing_eq_whiteNoiseState_of_maximallyMixed_marginals
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {ρ : Matrix (Fin 2 → m) (Fin 2 → m) ℂ}
    (h0 : Matrix.marginal 0 ρ = (Fintype.card m : ℝ)⁻¹ • 1)
    (h1 : Matrix.marginal 1 ρ = (Fintype.card m : ℝ)⁻¹ • 1) (p : ℝ) :
    balancedLocalDepolarizing m p ρ = whiteNoiseState (fun _ : Fin 2 ↦ m) ρ (2 * p - p ^ 2) := by
  have htr : ρ.trace = 1 := by
    rw [← Matrix.trace_marginal 0 ρ, h0, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Complex.ofReal_one]
  rw [balancedLocalDepolarizing_eq_expansion, h0, h1, htr, one_smul,
    piKronecker_inv_card_eq_maximallyMixed, whiteNoiseState_def]
  ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]; push_cast; ring

/-- Both single-qubit marginals of `twoQubitPhiPlus` equal `(2 : ℝ)⁻¹ • 1`. -/
theorem marginal_twoQubitPhiPlus (i : Fin 2) :
    Matrix.marginal i twoQubitPhiPlus = (2 : ℝ)⁻¹ • 1 := by
  ext a b
  rcases finTwo_eq i with rfl | rfl
  · rw [marginal_zero_entry, Fin.sum_univ_two]
    rcases finTwo_eq a with rfl | rfl <;> rcases finTwo_eq b with rfl | rfl <;>
      simp [Complex.real_smul]
  · rw [marginal_one_entry, Fin.sum_univ_two]
    rcases finTwo_eq a with rfl | rfl <;> rcases finTwo_eq b with rfl | rfl <;>
      simp [Complex.real_smul]

/-- Balanced local depolarizing on `twoQubitPhiPlus` equals white noise at `2 * p - p ^ 2`. -/
theorem balancedLocalDepolarizing_twoQubitPhiPlus (p : ℝ) :
    balancedLocalDepolarizing (Fin 2) p twoQubitPhiPlus =
      whiteNoiseState (fun _ : Fin 2 ↦ Fin 2) twoQubitPhiPlus (2 * p - p ^ 2) :=
  balancedLocalDepolarizing_eq_whiteNoiseState_of_maximallyMixed_marginals
    (by simpa [Fintype.card_fin] using marginal_twoQubitPhiPlus 0)
    (by simpa [Fintype.card_fin] using marginal_twoQubitPhiPlus 1) p

/-- Bell fidelity of `whiteNoiseState _ twoQubitPhiPlus p` is `1 - (3 / 4) * p`. -/
theorem bellFidelity_whiteNoiseState_twoQubitPhiPlus (p : ℝ) :
    bellFidelity (whiteNoiseState (fun _ : Fin 2 ↦ Fin 2) twoQubitPhiPlus p) =
      1 - (3 / 4 : ℝ) * p := by
  have hmix : ((twoQubitPhiPlus * maximallyMixedState (fun _ : Fin 2 ↦ Fin 2)).trace).re =
      1 / 4 := by
    rw [Matrix.trace_mul_comm, maximallyMixedState_def, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, isDensityMatrix_twoQubitPhiPlus.trace, Complex.real_smul, mul_one,
      Complex.ofReal_re, Fintype.card_fun, Fintype.card_fin]
    norm_num
  rw [whiteNoiseState_def, bellFidelity_add, bellFidelity_smul, bellFidelity_smul,
    bellFidelity_twoQubitPhiPlus, bellFidelity_apply, hmix]
  ring

/-- Global white-noise Bell fidelity threshold at `p = 2 / 3` equals `1 / 2`. -/
theorem bellFidelity_whiteNoiseState_twoQubitPhiPlus_two_thirds :
    bellFidelity (whiteNoiseState (fun _ : Fin 2 ↦ Fin 2) twoQubitPhiPlus (2 / 3)) = 1 / 2 := by
  rw [bellFidelity_whiteNoiseState_twoQubitPhiPlus]; norm_num

/-- Bell fidelity of `balancedLocalDepolarizing (Fin 2) p twoQubitPhiPlus` is
`1 - (3 / 4) * (2 * p - p ^ 2)`. -/
theorem bellFidelity_balancedLocalDepolarizing_twoQubitPhiPlus (p : ℝ) :
    bellFidelity (balancedLocalDepolarizing (Fin 2) p twoQubitPhiPlus) =
      1 - (3 / 4 : ℝ) * (2 * p - p ^ 2) := by
  rw [balancedLocalDepolarizing_twoQubitPhiPlus, bellFidelity_whiteNoiseState_twoQubitPhiPlus]

private lemma balancedLocalDepolarizing_threshold_quad :
    2 * (1 - 1 / Real.sqrt 3) - (1 - 1 / Real.sqrt 3) ^ 2 = 2 / 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]; linarith

/-- Bell fidelity at the balanced local depolarizing threshold `p = 1 - 1 / √3` equals `1 / 2`. -/
theorem bellFidelity_balancedLocalDepolarizing_twoQubitPhiPlus_threshold :
    bellFidelity (balancedLocalDepolarizing (Fin 2) (1 - 1 / Real.sqrt 3) twoQubitPhiPlus) =
      1 / 2 := by
  rw [bellFidelity_balancedLocalDepolarizing_twoQubitPhiPlus,
    balancedLocalDepolarizing_threshold_quad]
  norm_num

/-- For `1 - 1 / √3 ≤ p ≤ 1`, `balancedLocalDepolarizing (Fin 2) p twoQubitPhiPlus` is
`2`-separable. -/
theorem balancedLocalDepolarizing_twoQubitPhiPlus_mem_kSeparableStates {p : ℝ}
    (hp0 : 1 - 1 / Real.sqrt 3 ≤ p) (hp1 : p ≤ 1) :
    balancedLocalDepolarizing (Fin 2) p twoQubitPhiPlus ∈
      kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2 := by
  rw [balancedLocalDepolarizing_twoQubitPhiPlus]
  refine whiteNoiseState_mem_kSeparableStates_of_ge_threshold (by simp : 2 ≤ Fintype.card (Fin 2))
    twoQubitPhiPlus ?_ (by nlinarith [sq_nonneg (1 - p)])
  rw [whiteNoiseThreshold_twoQubitPhiPlus_eq, ← balancedLocalDepolarizing_threshold_quad]
  have hpos : 0 ≤ (p - (1 - 1 / Real.sqrt 3)) * ((1 - p) + 1 / Real.sqrt 3) :=
    mul_nonneg (sub_nonneg.mpr hp0) (by positivity)
  linarith

/-- For `0 ≤ p < 1 - 1 / √3`, `balancedLocalDepolarizing (Fin 2) p twoQubitPhiPlus` is
`2`-entangled. -/
theorem isKEntangled_balancedLocalDepolarizing_twoQubitPhiPlus {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1 - 1 / Real.sqrt 3) :
    IsKEntangled (fun _ : Fin 2 ↦ Fin 2) 2
      (balancedLocalDepolarizing (Fin 2) p twoQubitPhiPlus) := by
  have hp_icc : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hp0, hp1.le.trans (by linarith [show (0 : ℝ) ≤ 1 / Real.sqrt 3 by positivity])⟩
  have hdm := (isQuantumChannel_balancedLocalDepolarizing (Fin 2) hp_icc).isDensityMatrix
    isDensityMatrix_twoQubitPhiPlus
  refine isKEntangled_iff.mpr ⟨hdm, fun hmem ↦ ?_⟩
  have hle := bellFidelity_le_half_of_mem_kSeparableStates hmem
  rw [bellFidelity_balancedLocalDepolarizing_twoQubitPhiPlus] at hle
  have hpos : 0 < (1 - 1 / Real.sqrt 3 - p) * (1 - p + 1 / Real.sqrt 3) :=
    mul_pos (sub_pos.mpr hp1) (by linarith [hp_icc.2, show (0 : ℝ) < 1 / Real.sqrt 3 by positivity])
  linarith [balancedLocalDepolarizing_threshold_quad]

/-- Exact balanced local depolarizing threshold `1 - 1 / √3` for `twoQubitPhiPlus`. -/
theorem isLeast_balancedLocalDepolarizing_twoQubitPhiPlus :
    IsLeast {p ∈ Set.Icc (0 : ℝ) 1 |
      balancedLocalDepolarizing (Fin 2) p twoQubitPhiPlus ∈
        kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2}
      (1 - 1 / Real.sqrt 3) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hpos : 0 ≤ 1 - 1 / Real.sqrt 3 := by linarith [div_le_one_of_le₀ h1 (by positivity)]
  have hle1 : 1 - 1 / Real.sqrt 3 ≤ 1 := by
    linarith [show (0 : ℝ) ≤ 1 / Real.sqrt 3 by positivity]
  refine ⟨⟨⟨hpos, hle1⟩,
    balancedLocalDepolarizing_twoQubitPhiPlus_mem_kSeparableStates le_rfl hle1⟩, fun p hp ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact (isKEntangled_balancedLocalDepolarizing_twoQubitPhiPlus hp.1.1 hlt).not_mem_kSeparableStates
    hp.2

/-- Maximally entangled bipartite projector `|Φ_d⁺⟩⟨Φ_d⁺|`. -/
def maxEntangledState (d : ℕ) : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  pureProjector (fun x ↦ if x 0 = x 1 then ((1 / Real.sqrt d : ℝ) : ℂ) else 0)

/-- Definitional equation for `maxEntangledState`. -/
theorem maxEntangledState_def (d : ℕ) :
    maxEntangledState d =
      pureProjector (fun x ↦ if x 0 = x 1 then ((1 / Real.sqrt d : ℝ) : ℂ) else 0) := by rfl

/-- Matrix entry `(x, y)` of `maxEntangledState d`. -/
@[simp] theorem maxEntangledState_apply (d : ℕ) (x y : Fin 2 → Fin d) :
    maxEntangledState d x y = if x 0 = x 1 ∧ y 0 = y 1 then (d : ℂ)⁻¹ else 0 := by
  rw [maxEntangledState_def, pureProjector_apply]
  have hsq : (Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
      Complex.ofReal_natCast]
  by_cases hx : x 0 = x 1 <;> by_cases hy : y 0 = y 1 <;> simp [hx, hy, hsq]

/-- `maxEntangledState d` is a density matrix. -/
theorem isDensityMatrix_maxEntangledState (d : ℕ) [NeZero d] :
    (maxEntangledState d).IsDensityMatrix := by
  rw [maxEntangledState_def, isDensityMatrix_pureProjector_iff,
    ← Equiv.sum_comp (finTwoArrowEquivProd (Fin d)).symm, Fintype.sum_prod_type]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hrow (a : Fin d) :
      ∑ b : Fin d, ‖(if (![a, b] : Fin 2 → Fin d) 0 = ![a, b] 1 then
        ((1 / Real.sqrt d : ℝ) : ℂ) else 0)‖ ^ 2 = (d : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single a]
    · simp [Complex.norm_real]
    · intro b _ hb; simp [hb.symm]
    · simp
  simp_rw [finTwoArrowEquivProd_symm_apply, hrow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd]

/-- Both marginals of `maxEntangledState d` equal `(d : ℝ)⁻¹ • 1`. -/
theorem marginal_maxEntangledState (d : ℕ) (i : Fin 2) :
    Matrix.marginal i (maxEntangledState d) = (d : ℝ)⁻¹ • 1 := by
  ext a b
  rcases finTwo_eq i with rfl | rfl
  · rw [marginal_zero_entry]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp [Complex.real_smul]
      · intro k _ hka; simp [hka.symm]
      · simp
    · simp only [Matrix.smul_apply, Complex.real_smul, Matrix.one_apply, hab, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hak : a = k
        · simp [show b ≠ k from fun h ↦ hab (hak.trans h.symm)]
        · simp [hak]
  · rw [marginal_one_entry]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp [Complex.real_smul]
      · intro k _ hka; simp [hka]
      · simp
    · simp only [Matrix.smul_apply, Complex.real_smul, Matrix.one_apply, hab, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hka : k = a
        · simp [show k ≠ b from fun h ↦ hab (hka.symm.trans h)]
        · simp [hka]

/-- Balanced local depolarizing on `maxEntangledState d` agrees with global white noise at
strength `2 * p - p ^ 2`. -/
theorem balancedLocalDepolarizing_maxEntangledState (d : ℕ) [NeZero d] (p : ℝ) :
    balancedLocalDepolarizing (Fin d) p (maxEntangledState d) =
      whiteNoiseState (fun _ : Fin 2 ↦ Fin d) (maxEntangledState d) (2 * p - p ^ 2) :=
  balancedLocalDepolarizing_eq_whiteNoiseState_of_maximallyMixed_marginals
    (by simpa [Fintype.card_fin] using marginal_maxEntangledState d 0)
    (by simpa [Fintype.card_fin] using marginal_maxEntangledState d 1) p

/-- Every separable state `τ ∈ 𝒮_2` on `Fin d × Fin d` satisfies
`Re Tr(maxEntangledState d * τ) ≤ 1 / d`. -/
theorem re_trace_maxEntangledState_mul_le_inv (d : ℕ)
    {τ : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ}
    (hτ : τ ∈ kSeparableStates (fun _ : Fin 2 ↦ Fin d) 2) :
    ((maxEntangledState d * τ).trace).re ≤ 1 / (d : ℝ) := by
  have heq : maxEntangledState d =
      pureProjector (fun x : Fin 2 → Fin d ↦
        if x 1 = Equiv.refl (Fin d) (x 0) then ((1 / Real.sqrt d : ℝ) : ℂ) else 0) := by
    rw [maxEntangledState_def]; congr 1; funext x; by_cases hx : x 0 = x 1 <;> simp [hx, eq_comm]
  rw [heq]
  exact re_trace_bell_mul_le_inv (Equiv.refl (Fin d)) (fun _ ↦ ((1 / Real.sqrt d : ℝ) : ℂ))
    (fun _ ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]) hτ

/-- Bell overlap of `whiteNoiseState _ (maxEntangledState d) p` with `maxEntangledState d`. -/
theorem re_trace_maxEntangledState_mul_whiteNoiseState (d : ℕ) [NeZero d] (p : ℝ) :
    ((maxEntangledState d *
        whiteNoiseState (fun _ : Fin 2 ↦ Fin d) (maxEntangledState d) p).trace).re =
      (1 - p) + p / (d : ℝ) ^ 2 := by
  have hself : ((maxEntangledState d * maxEntangledState d).trace).re = 1 := by
    rw [maxEntangledState_def, re_trace_pureProjector_mul_pureProjector]
    have hdot :
        star (fun x : Fin 2 → Fin d ↦ if x 0 = x 1 then ((1 / Real.sqrt d : ℝ) : ℂ) else 0) ⬝ᵥ
          (fun x ↦ if x 0 = x 1 then ((1 / Real.sqrt d : ℝ) : ℂ) else 0) =
          (maxEntangledState d).trace := by
      simp only [dotProduct, maxEntangledState_def, Matrix.trace, Matrix.diag_apply,
        pureProjector_apply]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hdot, (isDensityMatrix_maxEntangledState d).trace, norm_one, one_pow]
  have hmix : ((maxEntangledState d *
      maximallyMixedState (fun _ : Fin 2 ↦ Fin d)).trace).re = 1 / (d : ℝ) ^ 2 := by
    rw [Matrix.trace_mul_comm, maximallyMixedState_def, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, (isDensityMatrix_maxEntangledState d).trace, Complex.real_smul, mul_one,
      Complex.ofReal_re, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      one_div]
  rw [whiteNoiseState_def, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, hself, hmix]
  ring

/-- Threshold calculation at `p = 1 / (d + 1)`: Bell overlap equals
`(d ^ 3 + 1) / (d ^ 2 * (d + 1))`. -/
theorem re_trace_maxEntangledState_mul_whiteNoiseState_inv_succ (d : ℕ) [NeZero d] :
    ((maxEntangledState d *
        whiteNoiseState (fun _ : Fin 2 ↦ Fin d) (maxEntangledState d)
          (1 / ((d : ℝ) + 1))).trace).re =
      ((d : ℝ) ^ 3 + 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1)) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [re_trace_maxEntangledState_mul_whiteNoiseState]; field_simp [hd, hd1]; ring

/-- Counterexample (Appendix F2, line 1696): for every `2 ≤ d`,
`whiteNoiseState _ (maxEntangledState d) (1 / (d + 1))` is `2`-entangled. -/
theorem isKEntangled_whiteNoiseState_maxEntangledState_inv_succ {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    IsKEntangled (fun _ : Fin 2 ↦ Fin d) 2
      (whiteNoiseState (fun _ : Fin 2 ↦ Fin d) (maxEntangledState d) (1 / ((d : ℝ) + 1))) := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp_mem : (1 / ((d : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hdm := isDensityMatrix_whiteNoiseState (fun _ : Fin 2 ↦ Fin d)
    (isDensityMatrix_maxEntangledState d) hp_mem
  refine isKEntangled_iff.mpr ⟨hdm, fun hmem ↦ ?_⟩
  have hle := re_trace_maxEntangledState_mul_le_inv d hmem
  rw [re_trace_maxEntangledState_mul_whiteNoiseState_inv_succ] at hle
  have hne : (d : ℝ) ≠ 0 := by linarith
  have hne1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have hgap : ((d : ℝ) ^ 3 + 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1)) - 1 / (d : ℝ) =
      ((d : ℝ) - 1) ^ 2 / (d : ℝ) ^ 2 := by field_simp [hne, hne1]; ring
  have hpos : 0 < ((d : ℝ) - 1) ^ 2 / (d : ℝ) ^ 2 :=
    div_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))
  linarith

/-- For `2 ≤ d` and `0 ≤ p < d / (d + 1)`, `whiteNoiseState _ (maxEntangledState d) p` is
`2`-entangled. -/
theorem isKEntangled_whiteNoiseState_maxEntangledState_of_lt {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < (d : ℝ) / ((d : ℝ) + 1)) :
    IsKEntangled (fun _ : Fin 2 ↦ Fin d) 2
      (whiteNoiseState (fun _ : Fin 2 ↦ Fin d) (maxEntangledState d) p) := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm := isDensityMatrix_whiteNoiseState (fun _ : Fin 2 ↦ Fin d)
    (isDensityMatrix_maxEntangledState d)
    ⟨hp0, hp.le.trans (div_le_one_of_le₀ (by linarith) (by positivity))⟩
  refine isKEntangled_iff.mpr ⟨hdm, fun hmem ↦ ?_⟩
  have hle := re_trace_maxEntangledState_mul_le_inv d hmem
  rw [re_trace_maxEntangledState_mul_whiteNoiseState] at hle
  have hc : (0 : ℝ) < 1 - 1 / (d : ℝ) ^ 2 := by
    have : 1 / (d : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    linarith
  have hne : (d : ℝ) ≠ 0 := by linarith
  have hne1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have hval : 1 - ((d : ℝ) / ((d : ℝ) + 1)) * (1 - 1 / (d : ℝ) ^ 2) = 1 / (d : ℝ) := by
    field_simp [hne, hne1]; ring
  have hrew : (1 - p) + p / (d : ℝ) ^ 2 = 1 - p * (1 - 1 / (d : ℝ) ^ 2) := by ring
  rw [hrew] at hle
  nlinarith [mul_lt_mul_of_pos_right hp hc]

/-- For `2 ≤ d`, the white-noise threshold of `maxEntangledState d` is at least `d / (d + 1)`. -/
theorem d_div_add_one_le_whiteNoiseThreshold_maxEntangledState {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (d : ℝ) / ((d : ℝ) + 1) ≤
      whiteNoiseThreshold (fun _ : Fin 2 ↦ Fin d) 2 (maxEntangledState d) := by
  by_contra hlt; push Not at hlt
  have hleast := isLeast_whiteNoiseThreshold (fun _ : Fin 2 ↦ Fin d)
    (by simp : 2 ≤ Fintype.card (Fin 2)) (maxEntangledState d)
  exact (isKEntangled_whiteNoiseState_maxEntangledState_of_lt hd hleast.1.1.1
    hlt).not_mem_kSeparableStates hleast.1.2

end DepolarizingAndThreshold

/-! ### 3. Bit-flip, phase-flip, amplitude-damping, and phase-damping channels -/

section FourChannels

private lemma ofReal_sqrt_sq {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private lemma piKronecker_pureProjector_self_mem (u : Fin 2 → ℂ)
    (hu : ∑ a : Fin 2, ‖u a‖ ^ 2 = 1) :
    Matrix.piKronecker ![pureProjector u, pureProjector u] ∈
      kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2 := by
  refine kSeparablePureStates_subset_kSeparableStates _ 2 (mem_kSeparablePureStates_iff.mpr ?_)
  have hc : IsKSeparablePure (fun _ : Fin 2 ↦ Fin 2) (Fintype.card (Fin 2))
      (Matrix.piKronecker ![pureProjector u, pureProjector u]) :=
    (isKSeparablePure_card_iff (fun _ : Fin 2 ↦ Fin 2) _).mpr
      ⟨![u, u], fun i ↦ by rcases finTwo_eq i with rfl | rfl <;> exact hu, by
        congr 1; funext i; rcases finTwo_eq i with rfl | rfl <;> rfl⟩
  simpa [Fintype.card_fin] using hc

/-- Single-qubit bit-flip channel `C_BF(p)` with Kraus operators `√(1 - p) I` and `√p X`. -/
def bitFlipChannel (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  krausChannel
    ![Real.sqrt (1 - p) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
      Real.sqrt p • !![(0 : ℂ), 1; 1, 0]]

/-- Definitional equation for `bitFlipChannel`. -/
theorem bitFlipChannel_def (p : ℝ) :
    bitFlipChannel p = krausChannel
      ![Real.sqrt (1 - p) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
        Real.sqrt p • !![(0 : ℂ), 1; 1, 0]] := by rfl

/-- Evaluation of `bitFlipChannel`. -/
@[simp] theorem bitFlipChannel_apply (p : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    bitFlipChannel p X = krausChannel
      ![Real.sqrt (1 - p) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
        Real.sqrt p • !![(0 : ℂ), 1; 1, 0]] X := by rfl

/-- For `p ∈ [0, 1]`, `bitFlipChannel p` is a quantum channel. -/
theorem isQuantumChannel_bitFlipChannel {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    QuantumInformation.IsQuantumChannel (bitFlipChannel p) := by
  rw [bitFlipChannel_def]
  refine isQuantumChannel_krausChannel ?_
  rw [Fin.sum_univ_two]; ext i j
  have hs1 := ofReal_sqrt_sq (sub_nonneg.mpr hp.2)
  have hs2 := ofReal_sqrt_sq hp.1
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul, Complex.conj_ofReal] <;>
    ring_nf <;> simp [hs1, hs2]

/-- Action of `I ⊗ bitFlipChannel p` on `twoQubitPhiPlus` for `p ∈ [0, 1]`. -/
theorem applySecondQubitChannel_bitFlipChannel_twoQubitPhiPlus {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    applySecondQubitChannel (bitFlipChannel p) twoQubitPhiPlus =
      (1 - p) • twoQubitPhiPlus + p • twoQubitPsiPlus := by
  rw [applySecondQubitChannel_def, bitFlipChannel_def, twoQubitPhiPlus_def,
    applySecondChannel_krausChannel_pureProjector, Fin.sum_univ_two]
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, inv_sqrt2_sq]
  have hs1 := ofReal_sqrt_sq (sub_nonneg.mpr hp.2)
  have hs2 := ofReal_sqrt_sq hp.1
  ext x y
  rcases finTwoArrow_eq x with rfl | rfl | rfl | rfl <;>
    rcases finTwoArrow_eq y with rfl | rfl | rfl | rfl <;>
    simp [Complex.real_smul, Complex.conj_ofReal, Matrix.one_apply] <;>
    ring_nf <;> simp [h2, hs1, hs2] <;> ring

/-- Bell fidelity of `I ⊗ bitFlipChannel p` on `twoQubitPhiPlus` is `1 - p`. -/
theorem bellFidelity_bitFlipChannel_twoQubitPhiPlus {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bellFidelity (applySecondQubitChannel (bitFlipChannel p) twoQubitPhiPlus) = 1 - p := by
  rw [applySecondQubitChannel_bitFlipChannel_twoQubitPhiPlus hp, bellFidelity_add,
    bellFidelity_smul, bellFidelity_smul, bellFidelity_twoQubitPhiPlus,
    bellFidelity_twoQubitPsiPlus]; ring

/-- At `p = 1 / 2`, the bit-flip Bell fidelity equals `1 / 2`. -/
theorem bellFidelity_bitFlipChannel_twoQubitPhiPlus_half :
    bellFidelity (applySecondQubitChannel (bitFlipChannel (1 / 2)) twoQubitPhiPlus) = 1 / 2 := by
  rw [bellFidelity_bitFlipChannel_twoQubitPhiPlus ⟨by norm_num, by norm_num⟩]; norm_num

/-- At `p = 1 / 2`, `(I ⊗ bitFlipChannel (1/2)) twoQubitPhiPlus = (|++⟩⟨++| + |--⟩⟨--|)/2` is
`2`-separable. -/
theorem bitFlipChannel_twoQubitPhiPlus_half_mem_kSeparableStates :
    applySecondQubitChannel (bitFlipChannel (1 / 2)) twoQubitPhiPlus ∈
      kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2 := by
  let kP : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  let kM : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
  have hP : ∑ a : Fin 2, ‖kP a‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]; simp [kP, Complex.norm_real]; norm_num
  have hM : ∑ a : Fin 2, ‖kM a‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]; simp [kM, Complex.norm_real]; norm_num
  have heq : applySecondQubitChannel (bitFlipChannel (1 / 2)) twoQubitPhiPlus =
      (1 / 2 : ℝ) • Matrix.piKronecker ![pureProjector kP, pureProjector kP] +
        (1 / 2 : ℝ) • Matrix.piKronecker ![pureProjector kM, pureProjector kM] := by
    rw [applySecondQubitChannel_bitFlipChannel_twoQubitPhiPlus ⟨by norm_num, by norm_num⟩]
    ext x y
    rcases finTwoArrow_eq x with rfl | rfl | rfl | rfl <;>
      rcases finTwoArrow_eq y with rfl | rfl | rfl | rfl <;>
      simp [kP, kM, Matrix.piKronecker_apply, Fin.prod_univ_two, Complex.real_smul,
        inv_sqrt2_sq] <;> norm_num
  rw [heq]
  exact (convex_kSeparableStates _ 2)
    (piKronecker_pureProjector_self_mem kP hP) (piKronecker_pureProjector_self_mem kM hM)
    (by norm_num) (by norm_num) (by norm_num)

/-- For `p ∈ [0, 1]` with `p ≠ 1 / 2`, `applySecondQubitChannel (bitFlipChannel p) twoQubitPhiPlus`
is `2`-entangled. -/
theorem isKEntangled_bitFlipChannel_twoQubitPhiPlus {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hpne : p ≠ 1 / 2) :
    IsKEntangled (fun _ : Fin 2 ↦ Fin 2) 2
      (applySecondQubitChannel (bitFlipChannel p) twoQubitPhiPlus) := by
  have hdm := isDensityMatrix_applySecondQubitChannel (isQuantumChannel_bitFlipChannel hp)
    isDensityMatrix_twoQubitPhiPlus
  refine isKEntangled_iff.mpr ⟨hdm, fun hmem ↦ ?_⟩
  rcases lt_or_gt_of_ne hpne with hlt | hgt
  · have hle := bellFidelity_le_half_of_mem_kSeparableStates hmem
    rw [bellFidelity_bitFlipChannel_twoQubitPhiPlus hp] at hle; linarith
  · have hle := re_trace_twoQubitPsiPlus_mul_le_half hmem
    have horth : ((twoQubitPsiPlus * twoQubitPhiPlus).trace).re = 0 := by
      rw [Matrix.trace_mul_comm]; exact bellFidelity_twoQubitPsiPlus
    rw [applySecondQubitChannel_bitFlipChannel_twoQubitPhiPlus hp, mul_add, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re,
      Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      horth, re_trace_twoQubitPsiPlus_self] at hle
    linarith

/-- Exact bit-flip separability threshold `1 / 2` for `twoQubitPhiPlus`. -/
theorem isLeast_bitFlipChannel_twoQubitPhiPlus :
    IsLeast {p ∈ Set.Icc (0 : ℝ) 1 |
      applySecondQubitChannel (bitFlipChannel p) twoQubitPhiPlus ∈
        kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2} (1 / 2) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, bitFlipChannel_twoQubitPhiPlus_half_mem_kSeparableStates⟩,
    fun p hp ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact (isKEntangled_bitFlipChannel_twoQubitPhiPlus hp.1 hlt.ne).not_mem_kSeparableStates hp.2

/-- Single-qubit phase-flip channel `C_PF(p)` with Kraus operators `√(1 - p) I` and `√p Z`. -/
def phaseFlipChannel (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  krausChannel
    ![Real.sqrt (1 - p) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
      Real.sqrt p • Matrix.diagonal ![(1 : ℂ), -1]]

/-- Definitional equation for `phaseFlipChannel`. -/
theorem phaseFlipChannel_def (p : ℝ) :
    phaseFlipChannel p = krausChannel
      ![Real.sqrt (1 - p) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
        Real.sqrt p • Matrix.diagonal ![(1 : ℂ), -1]] := by rfl

/-- Evaluation of `phaseFlipChannel`. -/
@[simp] theorem phaseFlipChannel_apply (p : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseFlipChannel p X = krausChannel
      ![Real.sqrt (1 - p) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
        Real.sqrt p • Matrix.diagonal ![(1 : ℂ), -1]] X := by rfl

/-- For `p ∈ [0, 1]`, `phaseFlipChannel p` is a quantum channel. -/
theorem isQuantumChannel_phaseFlipChannel {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    QuantumInformation.IsQuantumChannel (phaseFlipChannel p) := by
  rw [phaseFlipChannel_def]
  refine isQuantumChannel_krausChannel ?_
  rw [Fin.sum_univ_two]; ext i j
  have hs1 := ofReal_sqrt_sq (sub_nonneg.mpr hp.2)
  have hs2 := ofReal_sqrt_sq hp.1
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
    simp [Complex.real_smul] <;> ring_nf <;> simp [hs1, hs2]

/-- Action of `I ⊗ phaseFlipChannel p` on `twoQubitPhiPlus` for `p ∈ [0, 1]`. -/
theorem applySecondQubitChannel_phaseFlipChannel_twoQubitPhiPlus {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    applySecondQubitChannel (phaseFlipChannel p) twoQubitPhiPlus =
      (1 - p) • twoQubitPhiPlus + p • twoQubitPhiMinus := by
  rw [applySecondQubitChannel_def, phaseFlipChannel_def, twoQubitPhiPlus_def,
    applySecondChannel_krausChannel_pureProjector, Fin.sum_univ_two]
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, inv_sqrt2_sq]
  have hs1 := ofReal_sqrt_sq (sub_nonneg.mpr hp.2)
  have hs2 := ofReal_sqrt_sq hp.1
  ext x y
  rcases finTwoArrow_eq x with rfl | rfl | rfl | rfl <;>
    rcases finTwoArrow_eq y with rfl | rfl | rfl | rfl <;>
    simp [Complex.real_smul, Complex.conj_ofReal, Matrix.one_apply] <;>
    ring_nf <;> simp [h2, hs1, hs2] <;> ring

/-- Bell fidelity of `I ⊗ phaseFlipChannel p` on `twoQubitPhiPlus` is `1 - p`. -/
theorem bellFidelity_phaseFlipChannel_twoQubitPhiPlus {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bellFidelity (applySecondQubitChannel (phaseFlipChannel p) twoQubitPhiPlus) = 1 - p := by
  rw [applySecondQubitChannel_phaseFlipChannel_twoQubitPhiPlus hp, bellFidelity_add,
    bellFidelity_smul, bellFidelity_smul, bellFidelity_twoQubitPhiPlus,
    bellFidelity_twoQubitPhiMinus]; ring

/-- At `p = 1 / 2`, the phase-flip Bell fidelity equals `1 / 2`. -/
theorem bellFidelity_phaseFlipChannel_twoQubitPhiPlus_half :
    bellFidelity (applySecondQubitChannel (phaseFlipChannel (1 / 2)) twoQubitPhiPlus) = 1 / 2 := by
  rw [bellFidelity_phaseFlipChannel_twoQubitPhiPlus ⟨by norm_num, by norm_num⟩]; norm_num

private lemma half_phiPlus_add_half_phiMinus_mem :
    (1 / 2 : ℝ) • twoQubitPhiPlus + (1 / 2 : ℝ) • twoQubitPhiMinus ∈
      kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2 := by
  have heq : (1 / 2 : ℝ) • twoQubitPhiPlus + (1 / 2 : ℝ) • twoQubitPhiMinus =
      (1 / 2 : ℝ) • pureProjector (Pi.single (![0, 0] : Fin 2 → Fin 2) (1 : ℂ)) +
        (1 / 2 : ℝ) • pureProjector (Pi.single (![1, 1] : Fin 2 → Fin 2) (1 : ℂ)) := by
    ext x y
    rcases finTwoArrow_eq x with rfl | rfl | rfl | rfl <;>
      rcases finTwoArrow_eq y with rfl | rfl | rfl | rfl <;>
      simp [Complex.real_smul] <;> norm_num
  rw [heq]
  exact (convex_kSeparableStates _ 2)
    (pureProjector_piSingle_mem_kSeparableStates (fun _ : Fin 2 ↦ Fin 2) (by simp) ![0, 0])
    (pureProjector_piSingle_mem_kSeparableStates (fun _ : Fin 2 ↦ Fin 2) (by simp) ![1, 1])
    (by norm_num) (by norm_num) (by norm_num)

/-- At `p = 1 / 2`, `(I ⊗ phaseFlipChannel (1/2)) twoQubitPhiPlus = (|00⟩⟨00| + |11⟩⟨11|)/2` is
`2`-separable. -/
theorem phaseFlipChannel_twoQubitPhiPlus_half_mem_kSeparableStates :
    applySecondQubitChannel (phaseFlipChannel (1 / 2)) twoQubitPhiPlus ∈
      kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2 := by
  rw [applySecondQubitChannel_phaseFlipChannel_twoQubitPhiPlus ⟨by norm_num, by norm_num⟩,
    show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
  exact half_phiPlus_add_half_phiMinus_mem

/-- For `p ∈ [0, 1]` with `p ≠ 1 / 2`,
`applySecondQubitChannel (phaseFlipChannel p) twoQubitPhiPlus` is `2`-entangled. -/
theorem isKEntangled_phaseFlipChannel_twoQubitPhiPlus {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hpne : p ≠ 1 / 2) :
    IsKEntangled (fun _ : Fin 2 ↦ Fin 2) 2
      (applySecondQubitChannel (phaseFlipChannel p) twoQubitPhiPlus) := by
  have hdm := isDensityMatrix_applySecondQubitChannel (isQuantumChannel_phaseFlipChannel hp)
    isDensityMatrix_twoQubitPhiPlus
  refine isKEntangled_iff.mpr ⟨hdm, fun hmem ↦ ?_⟩
  rcases lt_or_gt_of_ne hpne with hlt | hgt
  · have hle := bellFidelity_le_half_of_mem_kSeparableStates hmem
    rw [bellFidelity_phaseFlipChannel_twoQubitPhiPlus hp] at hle; linarith
  · have hle := re_trace_twoQubitPhiMinus_mul_le_half hmem
    have horth : ((twoQubitPhiMinus * twoQubitPhiPlus).trace).re = 0 := by
      rw [Matrix.trace_mul_comm]; exact bellFidelity_twoQubitPhiMinus
    rw [applySecondQubitChannel_phaseFlipChannel_twoQubitPhiPlus hp, mul_add, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re,
      Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      horth, re_trace_twoQubitPhiMinus_self] at hle
    linarith

/-- Exact phase-flip separability threshold `1 / 2` for `twoQubitPhiPlus`. -/
theorem isLeast_phaseFlipChannel_twoQubitPhiPlus :
    IsLeast {p ∈ Set.Icc (0 : ℝ) 1 |
      applySecondQubitChannel (phaseFlipChannel p) twoQubitPhiPlus ∈
        kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2} (1 / 2) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, phaseFlipChannel_twoQubitPhiPlus_half_mem_kSeparableStates⟩,
    fun p hp ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact (isKEntangled_phaseFlipChannel_twoQubitPhiPlus hp.1 hlt.ne).not_mem_kSeparableStates hp.2

/-- Single-qubit amplitude-damping channel `C_AD(γ)` with Kraus operators
`E₀ = |0⟩⟨0| + √(1 - γ) |1⟩⟨1|` and `E₁ = √γ |0⟩⟨1|`. -/
def ampDampingChannel (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  krausChannel
    ![Matrix.diagonal ![(1 : ℂ), (Real.sqrt (1 - γ) : ℂ)], Matrix.single 0 1 (Real.sqrt γ : ℂ)]

/-- Definitional equation for `ampDampingChannel`. -/
theorem ampDampingChannel_def (γ : ℝ) :
    ampDampingChannel γ = krausChannel
      ![Matrix.diagonal ![(1 : ℂ), (Real.sqrt (1 - γ) : ℂ)],
        Matrix.single 0 1 (Real.sqrt γ : ℂ)] := by rfl

/-- Evaluation of `ampDampingChannel`. -/
@[simp] theorem ampDampingChannel_apply (γ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ampDampingChannel γ X = krausChannel
      ![Matrix.diagonal ![(1 : ℂ), (Real.sqrt (1 - γ) : ℂ)],
        Matrix.single 0 1 (Real.sqrt γ : ℂ)] X := by rfl

/-- For `γ ∈ [0, 1]`, `ampDampingChannel γ` is a quantum channel. -/
theorem isQuantumChannel_ampDampingChannel {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    QuantumInformation.IsQuantumChannel (ampDampingChannel γ) := by
  rw [ampDampingChannel_def]
  refine isQuantumChannel_krausChannel ?_
  rw [Fin.sum_univ_two]; ext i j
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hγ.2), Real.mul_self_sqrt hγ.1]

/-- Action of `I ⊗ ampDampingChannel γ` on `twoQubitPhiPlus` for `γ ∈ [0, 1]`. -/
theorem applySecondQubitChannel_ampDampingChannel_twoQubitPhiPlus {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    applySecondQubitChannel (ampDampingChannel γ) twoQubitPhiPlus =
      (1 / 2 : ℝ) • pureProjector (Pi.single (![0, 0] : Fin 2 → Fin 2) (1 : ℂ) +
          (Real.sqrt (1 - γ) : ℂ) • Pi.single (![1, 1] : Fin 2 → Fin 2) (1 : ℂ)) +
        (γ / 2 : ℝ) • pureProjector (Pi.single (![1, 0] : Fin 2 → Fin 2) (1 : ℂ)) := by
  rw [applySecondQubitChannel_def, ampDampingChannel_def, twoQubitPhiPlus_def,
    applySecondChannel_krausChannel_pureProjector, Fin.sum_univ_two]
  have hs1 : (Real.sqrt (1 - γ) : ℂ) * (Real.sqrt (1 - γ) : ℂ) = ((1 - γ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hγ.2)]
  have hs2 : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ.1]
  ext x y
  rcases finTwoArrow_eq x with rfl | rfl | rfl | rfl <;>
    rcases finTwoArrow_eq y with rfl | rfl | rfl | rfl <;>
    simp [Complex.real_smul, pureProjector_apply, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr hγ.2), inv_sqrt2_sq] <;>
    ring_nf <;>
    simp [inv_sqrt2_sq, sq, hs1, hs2] <;>
    ring

/-- Bell fidelity of `I ⊗ ampDampingChannel γ` on `twoQubitPhiPlus` is
`(1 + √(1 - γ)) ^ 2 / 4`. -/
theorem bellFidelity_ampDampingChannel_twoQubitPhiPlus {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    bellFidelity (applySecondQubitChannel (ampDampingChannel γ) twoQubitPhiPlus) =
      (1 + Real.sqrt (1 - γ)) ^ 2 / 4 := by
  rw [applySecondQubitChannel_ampDampingChannel_twoQubitPhiPlus hγ, bellFidelity_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_finTwoArrow, Matrix.add_apply,
    Matrix.smul_apply, Complex.real_smul, twoQubitPhiPlus_apply, pureProjector_apply,
    Pi.single_apply]
  norm_num
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr hγ.2)]

/-- At `γ = 1`, the amplitude-damping Bell fidelity equals `1 / 4`. -/
theorem bellFidelity_ampDampingChannel_twoQubitPhiPlus_one :
    bellFidelity (applySecondQubitChannel (ampDampingChannel 1) twoQubitPhiPlus) = 1 / 4 := by
  rw [bellFidelity_ampDampingChannel_twoQubitPhiPlus ⟨zero_le_one, le_rfl⟩]; norm_num

/-- At `γ = 1`, `(I ⊗ ampDampingChannel 1) twoQubitPhiPlus = (|00⟩⟨00| + |10⟩⟨10|)/2` is
`2`-separable. -/
theorem ampDampingChannel_twoQubitPhiPlus_one_mem_kSeparableStates :
    applySecondQubitChannel (ampDampingChannel 1) twoQubitPhiPlus ∈
      kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2 := by
  rw [applySecondQubitChannel_ampDampingChannel_twoQubitPhiPlus ⟨zero_le_one, le_rfl⟩,
    show Pi.single (![0, 0] : Fin 2 → Fin 2) (1 : ℂ) +
      (Real.sqrt (1 - 1) : ℂ) • Pi.single (![1, 1] : Fin 2 → Fin 2) (1 : ℂ) =
      Pi.single (![0, 0] : Fin 2 → Fin 2) (1 : ℂ) by simp]
  exact (convex_kSeparableStates _ 2)
    (pureProjector_piSingle_mem_kSeparableStates (fun _ : Fin 2 ↦ Fin 2) (by simp) ![0, 0])
    (pureProjector_piSingle_mem_kSeparableStates (fun _ : Fin 2 ↦ Fin 2) (by simp) ![1, 0])
    (by norm_num) (by norm_num) (by norm_num)

/-- For `γ ∈ [0, 1)`, `applySecondQubitChannel (ampDampingChannel γ) twoQubitPhiPlus` violates PPT
and is `2`-entangled. -/
theorem isKEntangled_ampDampingChannel_twoQubitPhiPlus {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    IsKEntangled (fun _ : Fin 2 ↦ Fin 2) 2
      (applySecondQubitChannel (ampDampingChannel γ) twoQubitPhiPlus) := by
  have hγ_icc : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ.1, hγ.2.le⟩
  have hdm := isDensityMatrix_applySecondQubitChannel (isQuantumChannel_ampDampingChannel hγ_icc)
    isDensityMatrix_twoQubitPhiPlus
  refine isKEntangled_of_isDensityMatrix_not_isPPT hdm fun hppt ↦ ?_
  let v : (Fin 2 → Fin 2) → ℂ :=
    fun x ↦ if x = ![0, 1] then 1 else if x = ![1, 0] then -(Real.sqrt (1 - γ) : ℂ) else 0
  have hquad : 0 ≤ (star v ⬝ᵥ partialTransposeB (fun _ : Fin 2 ↦ Fin 2)
      (applySecondQubitChannel (ampDampingChannel γ) twoQubitPhiPlus) *ᵥ v).re :=
    (RCLike.nonneg_iff.mp ((isPPT_iff.mp hppt).2.dotProduct_mulVec_nonneg v)).1
  have hval : (star v ⬝ᵥ partialTransposeB (fun _ : Fin 2 ↦ Fin 2)
      (applySecondQubitChannel (ampDampingChannel γ) twoQubitPhiPlus) *ᵥ v).re =
      (1 - γ) * (γ - 2) / 2 := by
    rw [applySecondQubitChannel_ampDampingChannel_twoQubitPhiPlus hγ_icc]
    have hpt1 : Function.update (![0, 1] : Fin 2 → Fin 2) 1 ((![1, 0] : Fin 2 → Fin 2) 1) =
        ![0, 0] := by decide
    have hpt2 : Function.update (![1, 0] : Fin 2 → Fin 2) 1 ((![0, 1] : Fin 2 → Fin 2) 1) =
        ![1, 1] := by decide
    have hpt3 : Function.update (![0, 1] : Fin 2 → Fin 2) 1 ((![0, 1] : Fin 2 → Fin 2) 1) =
        ![0, 1] := by decide
    have hpt4 : Function.update (![1, 0] : Fin 2 → Fin 2) 1 ((![1, 0] : Fin 2 → Fin 2) 1) =
        ![1, 0] := by decide
    simp only [dotProduct, Matrix.mulVec, sum_finTwoArrow, partialTransposeB_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, pureProjector_apply, Pi.single_apply,
      v, hpt1, hpt2, hpt3, hpt4]
    norm_num
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hγ.2.le)]
  have hneg : (1 - γ) * (γ - 2) / 2 < 0 := by nlinarith [hγ.1, hγ.2]
  linarith

/-- Exact amplitude-damping separability threshold `1` for `twoQubitPhiPlus`. -/
theorem isLeast_ampDampingChannel_twoQubitPhiPlus :
    IsLeast {γ ∈ Set.Icc (0 : ℝ) 1 |
      applySecondQubitChannel (ampDampingChannel γ) twoQubitPhiPlus ∈
        kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2} 1 := by
  refine ⟨⟨⟨zero_le_one, le_rfl⟩, ampDampingChannel_twoQubitPhiPlus_one_mem_kSeparableStates⟩,
    fun γ hγ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact (isKEntangled_ampDampingChannel_twoQubitPhiPlus ⟨hγ.1.1, hlt⟩).not_mem_kSeparableStates hγ.2

/-- Single-qubit phase-damping channel `C_PD(γ)` with Kraus operators
`E₀ = |0⟩⟨0| + √(1 - γ) |1⟩⟨1|` and `E₁ = √γ |1⟩⟨1|`. -/
def phaseDampingChannel (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  krausChannel
    ![Matrix.diagonal ![(1 : ℂ), (Real.sqrt (1 - γ) : ℂ)],
      Matrix.diagonal ![(0 : ℂ), (Real.sqrt γ : ℂ)]]

/-- Definitional equation for `phaseDampingChannel`. -/
theorem phaseDampingChannel_def (γ : ℝ) :
    phaseDampingChannel γ = krausChannel
      ![Matrix.diagonal ![(1 : ℂ), (Real.sqrt (1 - γ) : ℂ)],
        Matrix.diagonal ![(0 : ℂ), (Real.sqrt γ : ℂ)]] := by rfl

/-- Evaluation of `phaseDampingChannel`. -/
@[simp] theorem phaseDampingChannel_apply (γ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseDampingChannel γ X = krausChannel
      ![Matrix.diagonal ![(1 : ℂ), (Real.sqrt (1 - γ) : ℂ)],
        Matrix.diagonal ![(0 : ℂ), (Real.sqrt γ : ℂ)]] X := by rfl

/-- For `γ ∈ [0, 1]`, `phaseDampingChannel γ` is a quantum channel. -/
theorem isQuantumChannel_phaseDampingChannel {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    QuantumInformation.IsQuantumChannel (phaseDampingChannel γ) := by
  rw [phaseDampingChannel_def]
  refine isQuantumChannel_krausChannel ?_
  rw [Fin.sum_univ_two]; ext i j
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hγ.2), Real.mul_self_sqrt hγ.1]

/-- Action of `I ⊗ phaseDampingChannel γ` on `twoQubitPhiPlus` for `γ ∈ [0, 1]`. -/
theorem applySecondQubitChannel_phaseDampingChannel_twoQubitPhiPlus {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    applySecondQubitChannel (phaseDampingChannel γ) twoQubitPhiPlus =
      ((1 + Real.sqrt (1 - γ)) / 2 : ℝ) • twoQubitPhiPlus +
        ((1 - Real.sqrt (1 - γ)) / 2 : ℝ) • twoQubitPhiMinus := by
  rw [applySecondQubitChannel_def, phaseDampingChannel_def, twoQubitPhiPlus_def,
    applySecondChannel_krausChannel_pureProjector, Fin.sum_univ_two]
  have hs1 : (Real.sqrt (1 - γ) : ℂ) * (Real.sqrt (1 - γ) : ℂ) = ((1 - γ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hγ.2)]
  have hs2 : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ.1]
  ext x y
  rcases finTwoArrow_eq x with rfl | rfl | rfl | rfl <;>
    rcases finTwoArrow_eq y with rfl | rfl | rfl | rfl <;>
    simp [Complex.real_smul, inv_sqrt2_sq] <;>
    ring_nf <;>
    simp [inv_sqrt2_sq, sq, hs1, hs2] <;>
    ring

/-- Bell fidelity of `I ⊗ phaseDampingChannel γ` on `twoQubitPhiPlus` is
`(1 + √(1 - γ)) / 2`. -/
theorem bellFidelity_phaseDampingChannel_twoQubitPhiPlus {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    bellFidelity (applySecondQubitChannel (phaseDampingChannel γ) twoQubitPhiPlus) =
      (1 + Real.sqrt (1 - γ)) / 2 := by
  rw [applySecondQubitChannel_phaseDampingChannel_twoQubitPhiPlus hγ, bellFidelity_add,
    bellFidelity_smul, bellFidelity_smul, bellFidelity_twoQubitPhiPlus,
    bellFidelity_twoQubitPhiMinus]; ring

/-- At `γ = 1`, the phase-damping Bell fidelity equals `1 / 2`. -/
theorem bellFidelity_phaseDampingChannel_twoQubitPhiPlus_one :
    bellFidelity (applySecondQubitChannel (phaseDampingChannel 1) twoQubitPhiPlus) = 1 / 2 := by
  rw [bellFidelity_phaseDampingChannel_twoQubitPhiPlus ⟨zero_le_one, le_rfl⟩]; norm_num

/-- At `γ = 1`, `(I ⊗ phaseDampingChannel 1) twoQubitPhiPlus = (|00⟩⟨00| + |11⟩⟨11|)/2` is
`2`-separable. -/
theorem phaseDampingChannel_twoQubitPhiPlus_one_mem_kSeparableStates :
    applySecondQubitChannel (phaseDampingChannel 1) twoQubitPhiPlus ∈
      kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2 := by
  rw [applySecondQubitChannel_phaseDampingChannel_twoQubitPhiPlus ⟨zero_le_one, le_rfl⟩,
    show ((1 + Real.sqrt (1 - 1)) / 2 : ℝ) = 1 / 2 by norm_num,
    show ((1 - Real.sqrt (1 - 1)) / 2 : ℝ) = 1 / 2 by norm_num]
  exact half_phiPlus_add_half_phiMinus_mem

/-- For `γ ∈ [0, 1)`, `applySecondQubitChannel (phaseDampingChannel γ) twoQubitPhiPlus` is
`2`-entangled. -/
theorem isKEntangled_phaseDampingChannel_twoQubitPhiPlus {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    IsKEntangled (fun _ : Fin 2 ↦ Fin 2) 2
      (applySecondQubitChannel (phaseDampingChannel γ) twoQubitPhiPlus) := by
  have hγ_icc : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ.1, hγ.2.le⟩
  have hdm := isDensityMatrix_applySecondQubitChannel (isQuantumChannel_phaseDampingChannel hγ_icc)
    isDensityMatrix_twoQubitPhiPlus
  refine isKEntangled_iff.mpr ⟨hdm, fun hmem ↦ ?_⟩
  have hle := bellFidelity_le_half_of_mem_kSeparableStates hmem
  rw [bellFidelity_phaseDampingChannel_twoQubitPhiPlus hγ_icc] at hle
  have hsqrt : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr (sub_pos.mpr hγ.2)
  linarith

/-- Exact phase-damping separability threshold `1` for `twoQubitPhiPlus`. -/
theorem isLeast_phaseDampingChannel_twoQubitPhiPlus :
    IsLeast {γ ∈ Set.Icc (0 : ℝ) 1 |
      applySecondQubitChannel (phaseDampingChannel γ) twoQubitPhiPlus ∈
        kSeparableStates (fun _ : Fin 2 ↦ Fin 2) 2} 1 := by
  refine ⟨⟨⟨zero_le_one, le_rfl⟩, phaseDampingChannel_twoQubitPhiPlus_one_mem_kSeparableStates⟩,
    fun γ hγ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact (isKEntangled_phaseDampingChannel_twoQubitPhiPlus ⟨hγ.1.1, hlt⟩).not_mem_kSeparableStates
    hγ.2

end FourChannels

end Papers.arxiv_2507_17435
