module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_20350/README.md.
-/

public import Papers.arxiv_2509_20350.Hypercontractivity
import CslibFrontier.Foundations.Quantum.Bell
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli Analysis, Correlation Matrices, and Observable Scaling (`arXiv:2509.20350`, Section 2)

This module formalizes Sections 2.1–2.3 and Lemma `general-obs-scaling` of Fu, Qin, Xu, and Yao
(`arXiv:2509.20350`):

* Partial trace and maximally entangled vectorization identities (`fact_partialtrace`,
  `fact_vec_epr`, `fact_approx_epr`, `trace_kronecker_pureState_maxEntangled`,
  `eprState_pauli_expansion`, `twoEprState_pauli_expansion`).
* Completeness of standard orthonormal bases (`StandardONB.pauli_expansion`), Parseval's identity
  (`fact_parseval`), and degree-1 truncation decomposition
  (`StandardONB.degOneTrunc_eq_sum_embedAt`).
* Correlation matrix tensorization (`fact_corr_tensor`, `qylemma7.2`), singular-value
  diagonalization (`fact_corr_diag`, `qylemma7.3`), noisy-observable trace transfer
  (`bipartiteTensorPower_trace_eq_sum`, `pre-noise-to-obs` / `pre-noise-to-obs-mgs`), depolarized
  EPR / two-EPR correlation matrices, and observable scaling (`lemma_general_obs_scaling`,
  `general-obs-scaling`).
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Partial trace and EPR vectorization facts (`fact:partialtrace`, `vec-epr`, `approx-epr`) -/

section PartialTraceAndEPR

variable {ι κ : Type*}

/-- **Partial trace pairing on the first register** (`fact:partialtrace`):
`Tr((P ⊗ I) φ) = Tr(P φ_A)`. -/
theorem fact_partialtrace [Fintype ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℂ) (φ : Matrix (ι × κ) (ι × κ) ℂ) :
    ((P ⊗ₖ (1 : Matrix κ κ ℂ)) * φ).trace = (P * partialTraceRight φ).trace :=
  trace_kronecker_one_mul P φ

/-- Partial trace pairing on the second register: `Tr((I ⊗ Q) φ) = Tr(Q φ_B)`. -/
theorem fact_partialtrace_left [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Q : Matrix κ κ ℂ) (φ : Matrix (ι × κ) (ι × κ) ℂ) :
    (((1 : Matrix ι ι ℂ) ⊗ₖ Q) * φ).trace = (Q * partialTraceLeft φ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, partialTraceLeft_apply, Finset.mul_sum]
  have hinner (i : ι) (j : κ) :
      (∑ a : ι, ∑ b : κ, (if i = a then (1 : ℂ) else 0) * Q j b * φ (a, b) (i, j)) =
      ∑ b : κ, Q j b * φ (i, b) (i, j) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- **EPR transpose trick** (`vec-epr`): `(P ⊗ I) |Φ_ι⟩ = (I ⊗ Pᵀ) |Φ_ι⟩`. -/
theorem fact_vec_epr [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) :
    (P ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp =
      ((1 : Matrix ι ι ℂ) ⊗ₖ Pᵀ) *ᵥ (maxEntangled ι).ofLp := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    transpose_apply, maxEntangled_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j (fun a _ ha => by simp [Ne.symm ha]) (by simp),
    Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  have hr : (∑ a : ι, ∑ b : ι,
      if a = b then (if i = a then P b j * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0)
      else 0) = P i j * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha])
      (by simp),
      Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  simpa only [ite_true] using hr.symm

/-- Exact vector-norm identity for `((M ⊗ I) |Φ_ι⟩)`: its Euclidean norm equals `normFrob M`. -/
theorem norm_kronecker_one_mulVec_maxEntangled [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    ‖(WithLp.toLp 2 ((M ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp) :
        EuclideanSpace ℂ (ι × ι))‖ = normFrob M := by
  have hentry (i j : ι) :
      ((M ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp) (i, j) =
        M i j * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      maxEntangled_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j (fun a _ ha => by simp [Ne.symm ha]) (by simp),
      Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  rw [← sq_eq_sq₀ (norm_nonneg _) (normFrob_nonneg _), EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, normFrob_sq_eq_sum_norm_sq]
  have hpt (i j : ι) :
      ‖((WithLp.toLp 2 ((M ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp) :
          EuclideanSpace ℂ (ι × ι)).ofLp (i, j))‖ ^ 2 =
        ‖M i j‖ ^ 2 * (Fintype.card ι : ℝ)⁻¹ := by
    rw [WithLp.ofLp_toLp, hentry, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [hpt, ← Finset.sum_mul, mul_comm]

/-- **Equivalence of normalized Frobenius and EPR-action approximations** (`approx-epr`):
`‖(P ⊗ I)|Φ_ι⟩ - (Q ⊗ I)|Φ_ι⟩‖ = ‖P - Q‖_2`. -/
theorem fact_approx_epr [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι ℂ) :
    ‖(WithLp.toLp 2 ((P ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp) :
        EuclideanSpace ℂ (ι × ι)) -
      (WithLp.toLp 2 ((Q ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp) :
        EuclideanSpace ℂ (ι × ι))‖ = normFrob (P - Q) := by
  have hsub :
      (WithLp.toLp 2 ((P ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp) :
        EuclideanSpace ℂ (ι × ι)) -
      (WithLp.toLp 2 ((Q ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp) :
        EuclideanSpace ℂ (ι × ι)) =
      WithLp.toLp 2 (((P - Q) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ (maxEntangled ι).ofLp) := by
    ext ⟨i, j⟩
    simp only [PiLp.sub_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  exact norm_kronecker_one_mulVec_maxEntangled (P - Q)

/-- Trace pairing against a pure state equals the bra–ket expectation. -/
theorem trace_mul_pureState [Fintype ι] (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (M * pureState ψ).trace = star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
    dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Trace pairing of `A ⊗ B` against `|Φ_ι⟩⟨Φ_ι|` equals `normTrace (Aᵀ * B)`. -/
theorem trace_kronecker_pureState_maxEntangled [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    ((A ⊗ₖ B) * pureState (maxEntangled ι)).trace = normTrace (Aᵀ * B) := by
  rw [trace_mul_pureState, star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace,
    normTrace_eq, div_eq_inv_mul]

/-- Pauli expansion of the EPR pair:
`Φ = (1/4)(I ⊗ I + X ⊗ X + Y ⊗ Ȳ + Z ⊗ Z)`. -/
theorem eprState_pauli_expansion :
    eprState = ((4 : ℂ)⁻¹) • ∑ i : Fin 4, pauliBasis.elem i ⊗ₖ pauliConjBasis.elem i := by
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [eprState_eq, pureState_apply, maxEntangled_apply, Fintype.card_fin, Nat.cast_ofNat,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, pauliBasis_elem, pauliConjBasis_elem,
    pauliMat_zero, pauliMat_one, pauliMat_two, pauliMat_three, TauCeti.pauli_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [hsq2] <;> norm_num

/-- Pauli expansion of two EPR pairs:
`Φ^{⊗ 2} = (1/16) ∑_{i : Fin 16} (𝒜^{⊗ 2})_i ⊗ (ℬ^{⊗ 2})_i`. -/
theorem twoEprState_pauli_expansion :
    twoEprState =
      ((16 : ℂ)⁻¹) • ∑ i : Fin 16, twoQubitPauliBasis.elem i ⊗ₖ twoQubitPauliConjBasis.elem i := by
  have hepr := eprState_pauli_expansion
  have hentry (a b c d : Fin 2) :
      ∑ i : Fin 4, pauliMat i a c * star (pauliMat i b d) = 4 * eprState (a, b) (c, d) := by
    have h := congrFun (congrFun hepr (a, b)) (c, d)
    simp only [Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply, pauliBasis_elem,
      pauliConjBasis_elem, Matrix.map_apply, smul_eq_mul] at h
    rw [h, ← mul_assoc]
    norm_num
  have htwo_eq (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Fin 2) :
      twoEprState ((a₁, a₂), (b₁, b₂)) ((c₁, c₂), (d₁, d₂)) =
        eprState (a₁, b₁) (c₁, d₁) * eprState (a₂, b₂) (c₂, d₂) := by
    have hsq (k : ℕ) :
        ((Real.sqrt (k : ℝ) : ℂ)⁻¹) * ((Real.sqrt (k : ℝ) : ℂ)⁻¹) = (k : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
    have h4eq : ((Real.sqrt 4 : ℂ)⁻¹) * ((Real.sqrt 4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by
      simpa using hsq 4
    have h2eq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      simpa using hsq 2
    simp only [twoEprState_eq, eprState_eq, pureState_apply, maxEntangled_apply,
      Fintype.card_prod, Fintype.card_fin]
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;>
      by_cases h3 : c₁ = d₁ <;> by_cases h4 : c₂ = d₂ <;>
      simp [h1, h2, h3, h4, h4eq, h2eq]
    norm_num
  let e : Fin 4 × Fin 4 ≃ Fin 16 :=
    ⟨fun p => ⟨p.1.val * 4 + p.2.val, by omega⟩,
     fun i => (⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩),
     fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by ext <;> dsimp <;> omega,
     fun ⟨i, hi⟩ => by ext; dsimp; omega⟩
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
  rw [htwo_eq]
  simp only [Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply, smul_eq_mul]
  rw [← Fintype.sum_equiv e (fun p =>
      (twoQubitPauliBasis.elem (e p) (a₁, a₂) (c₁, c₂)) *
        (twoQubitPauliConjBasis.elem (e p) (b₁, b₂) (d₁, d₂)))
    (fun i => (twoQubitPauliBasis.elem i (a₁, a₂) (c₁, c₂)) *
      (twoQubitPauliConjBasis.elem i (b₁, b₂) (d₁, d₂))) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hterm (p q : Fin 4) :
      twoQubitPauliBasis.elem (e (p, q)) (a₁, a₂) (c₁, c₂) *
        twoQubitPauliConjBasis.elem (e (p, q)) (b₁, b₂) (d₁, d₂) =
      (pauliMat p a₁ c₁ * star (pauliMat p b₁ d₁)) *
        (pauliMat q a₂ c₂ * star (pauliMat q b₂ d₂)) := by
    have h1 : twoQubitPauliBasis.elem (e (p, q)) = pauliMat p ⊗ₖ pauliMat q := by
      rw [twoQubitPauliBasis_eq, StandardONB.kronecker_elem pauliBasis pauliBasis p q (e (p, q))
        (by simp [e, Fintype.card_fin])]
      simp [pauliBasis_elem]
    have h2 : twoQubitPauliConjBasis.elem (e (p, q)) =
        (pauliMat p).map star ⊗ₖ (pauliMat q).map star := by
      rw [twoQubitPauliConjBasis_eq, StandardONB.kronecker_elem pauliConjBasis pauliConjBasis p q
        (e (p, q)) (by simp [e, Fintype.card_fin])]
      simp [pauliConjBasis_elem]
    rw [h1, h2]
    simp only [kroneckerMap_apply, Matrix.map_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hentry]
  ring

end PartialTraceAndEPR

/-! ### Standard ONB completeness, Pauli expansion, and Parseval's identity -/

section PauliExpansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Completeness of the multi-register tensor basis `B.tensorElem`: every complex matrix `M`
expands as `∑ x, ⟨B_x, M⟩ B_x`. -/
theorem StandardONB.complex_expansion {n : ℕ} (B : StandardONB ι)
    (M : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    M = ∑ x : Fin n → Fin (Fintype.card ι ^ 2),
      hsInner (B.tensorElem x) M • B.tensorElem x := by
  set d : ℕ := Fintype.card ι ^ n
  have hd_pos : 0 < d := pow_pos Fintype.card_pos n
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  set c : ℂ := (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)
  have hc_sq : star c * c = (d : ℂ)⁻¹ := by
    rw [show c = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) from rfl, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
  let toVec (A : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
      EuclideanSpace ℂ ((Fin n → ι) × (Fin n → ι)) :=
    WithLp.toLp 2 fun p => c * A p.1 p.2
  have hinner (A C : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
      inner ℂ (toVec A) (toVec C) = hsInner A C := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, hsInner_eq,
      normTrace_eq, Fintype.card_fun, Fintype.card_fin]
    simp only [toVec, Pi.star_apply, star_mul', Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, conjTranspose_apply]
    have hsum : (∑ u : Fin n → ι, ∑ v : Fin n → ι, c * C u v * (star c * star (A u v))) =
        (star c * c) * ∑ v : Fin n → ι, ∑ u : Fin n → ι, star (A u v) * C u v := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsum, hc_sq]
  have horth : Orthonormal ℂ (fun x => toVec (B.tensorElem x)) := by
    rw [orthonormal_iff_ite]
    intro x y
    rw [hinner, hsInner_eq, (B.tensorElem_isHermitian x).eq, B.tensorElem_orthonormal]
  have hcard : Fintype.card (Fin n → Fin (Fintype.card ι ^ 2)) =
      Module.finrank ℂ (EuclideanSpace ℂ ((Fin n → ι) × (Fin n → ι))) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin]
    ring
  let b : OrthonormalBasis (Fin n → Fin (Fintype.card ι ^ 2)) ℂ
      (EuclideanSpace ℂ ((Fin n → ι) × (Fin n → ι))) :=
    (basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent hcard).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using horth)
  have hb_apply (x) : b x = toVec (B.tensorElem x) := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hrepr := b.sum_repr' (toVec M)
  have htoVec_eq : toVec M = toVec (∑ x, hsInner (B.tensorElem x) M • B.tensorElem x) := by
    rw [← hrepr]
    ext p
    simp only [toVec, hb_apply, hinner, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, star_zero, zero_mul] at hc_sq
    exact inv_ne_zero hd_ne hc_sq.symm
  ext u v
  have hp := congrFun (congrArg WithLp.ofLp htoVec_eq) (u, v)
  simp only [toVec] at hp
  exact mul_left_cancel₀ hc_ne hp

/-- Realness of `normTrace (B_x * P)` for Hermitian `P`. -/
theorem StandardONB.ofReal_pauliCoeff {n : ℕ} (B : StandardONB ι)
    {P : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hP : P.IsHermitian)
    (x : Fin n → Fin (Fintype.card ι ^ 2)) :
    ((B.pauliCoeff P x : ℝ) : ℂ) = hsInner (B.tensorElem x) P := by
  rw [StandardONB.pauliCoeff_eq, hsInner_eq, (B.tensorElem_isHermitian x).eq]
  have him : (normTrace (B.tensorElem x * P)).im = 0 := by
    have h := normTrace_conjTranspose (B.tensorElem x * P)
    rw [conjTranspose_mul, hP.eq, (B.tensorElem_isHermitian x).eq, normTrace_mul_comm] at h
    have hi := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at hi
    linarith
  exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])

/-- **Pauli expansion** of a Hermitian matrix in a multi-register standard orthonormal basis. -/
theorem StandardONB.pauli_expansion {n : ℕ} (B : StandardONB ι)
    {P : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hP : P.IsHermitian) :
    P = ∑ x : Fin n → Fin (Fintype.card ι ^ 2),
      ((B.pauliCoeff P x : ℝ) : ℂ) • B.tensorElem x := by
  conv_lhs => rw [B.complex_expansion P]
  refine Finset.sum_congr rfl fun x _ => by rw [B.ofReal_pauliCoeff hP x]

/-- Single-register expansion of any complex matrix in `B : StandardONB ι`. -/
theorem StandardONB.single_expansion (B : StandardONB ι) (M : Matrix ι ι ℂ) :
    M = ∑ i : Fin (Fintype.card ι ^ 2), normTrace (B.elem i * M) • B.elem i := by
  let e : (Fin 1 → ι) ≃ ι := Equiv.funUnique (Fin 1) ι
  let M1 : Matrix (Fin 1 → ι) (Fin 1 → ι) ℂ := fun u v => M (u 0) (v 0)
  have hexp := B.complex_expansion (n := 1) M1
  ext a b
  have h1 : M a b = ∑ x : Fin 1 → Fin (Fintype.card ι ^ 2),
      hsInner (B.tensorElem x) M1 * B.tensorElem x (fun _ => a) (fun _ => b) := by
    have h := congrFun (congrFun hexp (fun _ => a)) (fun _ => b)
    simpa only [M1, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  let eidx : (Fin 1 → Fin (Fintype.card ι ^ 2)) ≃ Fin (Fintype.card ι ^ 2) :=
    Equiv.funUnique (Fin 1) _
  have hsum : (∑ x : Fin 1 → Fin (Fintype.card ι ^ 2),
      hsInner (B.tensorElem x) M1 * B.tensorElem x (fun _ => a) (fun _ => b)) =
      ∑ i : Fin (Fintype.card ι ^ 2), normTrace (B.elem i * M) * B.elem i a b := by
    refine Fintype.sum_equiv eidx _ _ fun x => ?_
    have hte : B.tensorElem x = fun u v => B.elem (x 0) (u 0) (v 0) := by
      ext u v; simp [StandardONB.tensorElem_eq]
    have hhs : hsInner (B.tensorElem x) M1 = normTrace (B.elem (x 0) * M) := by
      rw [hsInner_eq, (B.tensorElem_isHermitian x).eq, normTrace_eq, normTrace_eq,
        Fintype.card_fun, Fintype.card_fin, pow_one]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hte, M1]
      rw [Fintype.sum_equiv e _ _ (fun u => ?_)]
      exact Fintype.sum_equiv e _ _ (fun v => rfl)
    rw [hhs, hte]
    rfl
  rw [h1, hsum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Inner product in terms of Pauli coefficients for Hermitian matrices. -/
theorem StandardONB.normTrace_mul_eq_sum_pauliCoeff {n : ℕ} (B : StandardONB ι)
    {P Q : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (normTrace (P * Q)).re =
      ∑ x : Fin n → Fin (Fintype.card ι ^ 2), B.pauliCoeff P x * B.pauliCoeff Q x := by
  conv_lhs => rw [B.pauli_expansion hP, B.pauli_expansion hQ]
  rw [Finset.sum_mul, normTrace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mul, normTrace_smul, Complex.re_ofReal_mul, Finset.mul_sum, normTrace_sum,
    Complex.re_sum]
  rw [Finset.sum_eq_single x]
  · rw [Matrix.mul_smul, normTrace_smul, B.tensorElem_orthonormal]
    simp only [ite_true, mul_one, Complex.ofReal_re]
  · intro y _ hyx
    rw [Matrix.mul_smul, normTrace_smul, B.tensorElem_orthonormal]
    simp [Ne.symm hyx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- **Parseval's identity** (`Parseval's identity`, Section 2.2):
`Tr̄(P²) = ∑_x P̂(x)²` for every Hermitian matrix `P`. -/
theorem fact_parseval {n : ℕ} (B : StandardONB ι)
    {P : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hP : P.IsHermitian) :
    (normTrace (P * P)).re =
      ∑ x : Fin n → Fin (Fintype.card ι ^ 2), B.pauliCoeff P x ^ 2 := by
  simpa only [sq] using B.normTrace_mul_eq_sum_pauliCoeff hP hP

theorem StandardONB.normFrob_sq_eq_sum_pauliCoeff {n : ℕ} (B : StandardONB ι)
    {P : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hP : P.IsHermitian) :
    normFrob P ^ 2 = ∑ x : Fin n → Fin (Fintype.card ι ^ 2), B.pauliCoeff P x ^ 2 := by
  rw [normFrob_sq, hsInner_eq, hP.eq, fact_parseval B hP]

theorem StandardONB.pauliCoeff_zero {n : ℕ} (B : StandardONB ι)
    (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    B.pauliCoeff P (fun _ => StandardONB.zeroIdx) = (normTrace P).re := by
  rw [StandardONB.pauliCoeff_eq, B.tensorElem_zero, Matrix.one_mul]

theorem StandardONB.pauliCoeff_add {n : ℕ} (B : StandardONB ι)
    (P Q : Matrix (Fin n → ι) (Fin n → ι) ℂ) (x : Fin n → Fin (Fintype.card ι ^ 2)) :
    B.pauliCoeff (P + Q) x = B.pauliCoeff P x + B.pauliCoeff Q x := by
  simp only [StandardONB.pauliCoeff_eq, mul_add, normTrace_add, Complex.add_re]

theorem StandardONB.pauliCoeff_sub {n : ℕ} (B : StandardONB ι)
    (P Q : Matrix (Fin n → ι) (Fin n → ι) ℂ) (x : Fin n → Fin (Fintype.card ι ^ 2)) :
    B.pauliCoeff (P - Q) x = B.pauliCoeff P x - B.pauliCoeff Q x := by
  simp only [StandardONB.pauliCoeff_eq, mul_sub, normTrace_sub, Complex.sub_re]

theorem StandardONB.pauliCoeff_real_smul {n : ℕ} (B : StandardONB ι)
    (r : ℝ) (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) (x : Fin n → Fin (Fintype.card ι ^ 2)) :
    B.pauliCoeff ((r : ℂ) • P) x = r * B.pauliCoeff P x := by
  simp only [StandardONB.pauliCoeff_eq, Matrix.mul_smul, normTrace_smul, Complex.re_ofReal_mul]

theorem StandardONB.pauliCoeff_tensorElem {n : ℕ} (B : StandardONB ι)
    (x y : Fin n → Fin (Fintype.card ι ^ 2)) :
    B.pauliCoeff (B.tensorElem y) x = if x = y then 1 else 0 := by
  rw [StandardONB.pauliCoeff_eq, B.tensorElem_orthonormal]
  split_ifs <;> simp

theorem StandardONB.noisyObs_isHermitian {n : ℕ} (B : StandardONB ι)
    (c : Fin (Fintype.card ι ^ 2) → ℝ) (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (B.noisyObs c P).IsHermitian := by
  rw [StandardONB.noisyObs_eq]
  refine isHermitian_finset_sum Finset.univ _ fun x _ => ?_
  change ((((∏ j, c j ^ StandardONB.coordCount x j) * B.pauliCoeff P x : ℝ) : ℂ) •
    B.tensorElem x)ᴴ = _
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (B.tensorElem_isHermitian x).eq]

theorem StandardONB.pauliCoeff_noisyObs {n : ℕ} (B : StandardONB ι)
    (c : Fin (Fintype.card ι ^ 2) → ℝ) (P : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (x : Fin n → Fin (Fintype.card ι ^ 2)) :
    B.pauliCoeff (B.noisyObs c P) x =
      (∏ j, c j ^ StandardONB.coordCount x j) * B.pauliCoeff P x := by
  rw [StandardONB.noisyObs_eq, StandardONB.pauliCoeff_eq, Finset.mul_sum, normTrace_sum,
    Complex.re_sum]
  rw [Finset.sum_eq_single x]
  · rw [Matrix.mul_smul, normTrace_smul, B.tensorElem_orthonormal]
    simp only [ite_true, mul_one, Complex.ofReal_re]
  · intro y _ hyx
    rw [Matrix.mul_smul, normTrace_smul, B.tensorElem_orthonormal]
    simp [Ne.symm hyx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

theorem StandardONB.degOneTrunc_isHermitian {n : ℕ} (B : StandardONB ι)
    (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (B.degOneTrunc P).IsHermitian := by
  rw [StandardONB.degOneTrunc_eq]
  refine isHermitian_finset_sum _ _ fun x _ => ?_
  change (((B.pauliCoeff P x : ℝ) : ℂ) • B.tensorElem x)ᴴ = _
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (B.tensorElem_isHermitian x).eq]

theorem StandardONB.pauliCoeff_degOneTrunc {n : ℕ} (B : StandardONB ι)
    (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) (x : Fin n → Fin (Fintype.card ι ^ 2)) :
    B.pauliCoeff (B.degOneTrunc P) x =
      if StandardONB.pauliDeg x = 1 then B.pauliCoeff P x else 0 := by
  rw [StandardONB.degOneTrunc_eq, StandardONB.pauliCoeff_eq, Finset.mul_sum, normTrace_sum,
    Complex.re_sum]
  simp only [Matrix.mul_smul, normTrace_smul, B.tensorElem_orthonormal, mul_ite, mul_one, mul_zero]
  by_cases h1 : StandardONB.pauliDeg x = 1
  · simp only [h1, ite_true]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [Ne.symm hyx]
    · intro hx; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩) hx
  · simp only [h1, ite_false]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hy1 : StandardONB.pauliDeg y = 1 := (Finset.mem_filter.mp hy).2
    have hne : x ≠ y := fun hxy => h1 (hxy ▸ hy1)
    simp [hne]

theorem StandardONB.normFrob_degOneTrunc_le {n : ℕ} (B : StandardONB ι)
    {P : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hP : P.IsHermitian) :
    normFrob (B.degOneTrunc P) ≤ normFrob P := by
  rw [← sq_le_sq₀ (normFrob_nonneg _) (normFrob_nonneg _),
    B.normFrob_sq_eq_sum_pauliCoeff (B.degOneTrunc_isHermitian P),
    B.normFrob_sq_eq_sum_pauliCoeff hP]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [B.pauliCoeff_degOneTrunc]
  split_ifs
  · exact le_rfl
  · simp only [zero_pow two_ne_zero]; exact sq_nonneg (B.pauliCoeff P x)

/-- Degree-1 truncation as a sum of single-register traceless Hermitian matrices. -/
theorem StandardONB.degOneTrunc_eq_sum_embedAt {n : ℕ} (B : StandardONB ι)
    (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    ∃ M : Fin n → Matrix ι ι ℂ,
      (∀ k, (M k).IsHermitian ∧ (M k).trace = 0) ∧
      B.degOneTrunc P = ∑ k : Fin n, embedAt k (M k) := by
  let zeroVec : Fin n → Fin (Fintype.card ι ^ 2) := fun _ => StandardONB.zeroIdx
  let M : Fin n → Matrix ι ι ℂ := fun k =>
    ∑ j ∈ Finset.univ.erase (StandardONB.zeroIdx (ι := ι)),
      ((B.pauliCoeff P (Function.update zeroVec k j) : ℝ) : ℂ) • B.elem j
  refine ⟨M, fun k => ⟨?_, ?_⟩, ?_⟩
  · refine isHermitian_finset_sum _ _ fun j _ => ?_
    change (((B.pauliCoeff P (Function.update zeroVec k j) : ℝ) : ℂ) • B.elem j)ᴴ = _
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (B.isHermitian j).eq]
  · simp only [M, trace_sum, trace_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [B.trace_elem_of_ne_zero (Finset.mem_erase.mp hj).1, mul_zero]
  · have hembed_sum (k : Fin n) :
        embedAt k (M k) = ∑ j ∈ Finset.univ.erase (StandardONB.zeroIdx (ι := ι)),
          ((B.pauliCoeff P (Function.update zeroVec k j) : ℝ) : ℂ) •
            B.tensorElem (Function.update zeroVec k j) := by
      have hlin : ∀ (s : Finset (Fin (Fintype.card ι ^ 2)))
          (f : Fin (Fintype.card ι ^ 2) → Matrix ι ι ℂ),
          embedAt k (∑ j ∈ s, f j) = ∑ j ∈ s, embedAt k (f j) := by
        intro s f
        induction s using Finset.induction_on with
        | empty =>
          ext u v
          simp only [Finset.sum_empty, embedAt_eq, tensorProd_apply, Matrix.zero_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, embedAt_add, ih, Finset.sum_insert ha]
      rw [hlin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [embedAt_smul]
      congr 1
      rw [embedAt_eq, StandardONB.tensorElem_eq]
      congr 1; funext t
      by_cases htk : t = k
      · subst htk; simp
      · simp [htk, zeroVec, B.elem_zeroIdx]
    simp_rw [hembed_sum]
    rw [StandardONB.degOneTrunc_eq]
    have hsig : (∑ k : Fin n, ∑ j ∈ Finset.univ.erase (StandardONB.zeroIdx (ι := ι)),
        ((B.pauliCoeff P (Function.update zeroVec k j) : ℝ) : ℂ) •
          B.tensorElem (Function.update zeroVec k j)) =
        ∑ p ∈ (Finset.univ : Finset (Fin n)).sigma
          (fun _ => Finset.univ.erase (StandardONB.zeroIdx (ι := ι))),
          ((B.pauliCoeff P (Function.update zeroVec p.1 p.2) : ℝ) : ℂ) •
            B.tensorElem (Function.update zeroVec p.1 p.2) :=
      Finset.sum_sigma' _ _ _
    rw [hsig]
    symm
    refine Finset.sum_bij (fun p _ => Function.update zeroVec p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨k, j⟩ hp
      have hj : j ≠ StandardONB.zeroIdx := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
      have hjv : j.val ≠ 0 := fun h0 => hj (Fin.ext (by rw [h0, StandardONB.zeroIdx_val]))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [StandardONB.pauliDeg_eq]
      have hfilt : (Finset.univ.filter fun t : Fin n =>
          (Function.update zeroVec k j t).val ≠ 0) = {k} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases htk : t = k
        · subst htk; simp [hjv]
        · simp [htk, zeroVec, StandardONB.zeroIdx_val]
      rw [hfilt, Finset.card_singleton]
    · intro ⟨k₁, j₁⟩ hp₁ ⟨k₂, j₂⟩ hp₂ heq
      have hj₁ : j₁ ≠ StandardONB.zeroIdx := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp₁).2).1
      have hk : k₁ = k₂ := by
        by_contra hne
        have h1 := congrFun heq k₁
        simp only [Function.update_self, Function.update_of_ne hne, zeroVec] at h1
        exact hj₁ h1
      subst hk
      have h2 := congrFun heq k₁
      simp only [Function.update_self] at h2
      subst h2; rfl
    · intro x hx
      have hdeg : (Finset.univ.filter fun t : Fin n => (x t).val ≠ 0).card = 1 := by
        simpa [StandardONB.pauliDeg_eq] using (Finset.mem_filter.mp hx).2
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hdeg
      have hxk : (x k).val ≠ 0 := by
        have : k ∈ Finset.univ.filter fun t : Fin n => (x t).val ≠ 0 := by
          rw [hk]; exact Finset.mem_singleton_self k
        exact (Finset.mem_filter.mp this).2
      refine ⟨⟨k, x k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ k,
        Finset.mem_erase.mpr ⟨fun h0 => hxk (by dsimp only at h0; rw [h0, StandardONB.zeroIdx_val]),
          Finset.mem_univ _⟩⟩, ?_⟩
      funext t
      by_cases htk : t = k
      · subst htk; simp
      · simp only [Function.update_of_ne htk, zeroVec]
        by_contra hne
        have htv : (x t).val ≠ 0 := fun h0 =>
          hne (Fin.ext (by rw [StandardONB.zeroIdx_val, h0])).symm
        have : t ∈ ({k} : Finset (Fin n)) := hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ t, htv⟩
        exact htk (Finset.mem_singleton.mp this)

end PauliExpansion

end Papers.arxiv_2509_20350
