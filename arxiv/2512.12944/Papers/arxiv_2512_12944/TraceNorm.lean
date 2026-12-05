module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Yoshida, "Intrinsic Geometry of
   Operational Contexts: A Riemannian-Style Framework for Quantum Channels", arXiv:2512.12944
   (v1), https://arxiv.org/abs/2512.12944. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12944.ContextSpace
public import PaperLib.InformationTheory.QuantumEntropy.DiamondNorm
public import PaperLib.LinearAlgebra.TraceNorm.DaySo

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Trace Norm Contractivity and Quantum Channels (`arXiv:2512.12944v1`, §3)

Builds trace-norm contractivity, Cartan-charge spectral bounds, and quantum channel combinators on
top of the canonical carriers `Matrix.traceNorm` (`PaperLib.LinearAlgebra.TraceNorm.DaySo`),
`Matrix.inducedTraceNorm` (`PaperLib.InformationTheory.QuantumEntropy.DiamondNorm`), and
`Matrix.IsQuantumChannel` (`PaperLib.InformationTheory.QuantumEntropy.QuantumChannels`) for
Section 3 of Kazuyuki Yoshida, *Intrinsic Geometry of Operational Contexts: A Riemannian-Style
Framework for Quantum Channels* (`arXiv:2512.12944v1`).

## Main declarations

- `posPart`, `negPart`, `posPart_sub_negPart`: Jordan spectral decomposition `X = X₊ - X₋`.
- `traceNorm_map_le_of_pos_tracePreserving`, `traceNorm_map_le_of_isQuantumChannel`: Russo–Dye /
  trace-norm contractivity `‖Ψ(X)‖₁ ≤ ‖X‖₁` for every positive trace-preserving map (in particular
  every `Matrix.IsQuantumChannel`).
- `isQuantumChannel_convex_combo`, `replaceChannel`, `isQuantumChannel_replaceChannel`: convex
  combinations and state-replacement maps are completely positive and trace-preserving.
- `abs_cartanCharge_le_l2OpNorm_mul_traceNorm`, `norm_cartanChargeVec_le`: exact trace-norm
  Lipschitz bounds on Cartan charges used in Section 4.4.
-/

public section

open scoped Matrix MatrixOrder ComplexOrder

namespace Papers.arxiv_2512_12944

section TraceNormContractivity

variable {n : Type*} [Fintype n]

/-- Real scalar homogeneity of `Matrix.traceNorm`: `(c • X).traceNorm = |c| * X.traceNorm`. -/
theorem traceNorm_real_smul (c : ℝ) (X : Matrix n n ℂ) :
    (c • X).traceNorm = |c| * X.traceNorm := by
  have hrc : c • X = (c : ℂ) • X := by
    ext i j
    simp [Complex.real_smul]
  rw [hrc, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Triangle inequality for difference in `Matrix.traceNorm`. -/
theorem traceNorm_sub_le (X Y : Matrix n n ℂ) :
    (X - Y).traceNorm ≤ X.traceNorm + Y.traceNorm := by
  rw [sub_eq_add_neg, ← Matrix.traceNorm_neg Y]
  exact Matrix.traceNorm_add_le X (-Y)

/-- Positive spectral part `X₊ = cfc (max · 0) X` of a Hermitian matrix `X`. -/
noncomputable def posPart [DecidableEq n] (X : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ ↦ max x 0) X

/-- Negative spectral part `X₋ = cfc (max (-·) 0) X` of a Hermitian matrix `X`. -/
noncomputable def negPart [DecidableEq n] (X : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ ↦ max (-x) 0) X

theorem posSemidef_posPart [DecidableEq n] (X : Matrix n n ℂ) :
    (posPart X).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg (a := X) fun x _ ↦ le_max_right x 0)

theorem posSemidef_negPart [DecidableEq n] (X : Matrix n n ℂ) :
    (negPart X).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg (a := X) fun x _ ↦ le_max_right (-x) 0)

theorem posPart_sub_negPart [DecidableEq n] {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    posPart X - negPart X = X := by
  have hcont1 : ContinuousOn (fun x : ℝ ↦ max x 0) (spectrum ℝ X) :=
    X.finite_real_spectrum.continuousOn _
  have hcont2 : ContinuousOn (fun x : ℝ ↦ max (-x) 0) (spectrum ℝ X) :=
    X.finite_real_spectrum.continuousOn _
  rw [posPart, negPart, ← cfc_sub _ _ X hcont1 hcont2]
  have hfun : cfc (fun x : ℝ ↦ max x 0 - max (-x) 0) X = cfc (fun x : ℝ ↦ x) X :=
    cfc_congr fun x _ ↦ by
      rcases le_total 0 x with hx | hx
      · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  rw [hfun, cfc_id' ℝ X hX.isSelfAdjoint]

theorem re_trace_posPart_add_negPart [DecidableEq n] {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    RCLike.re (posPart X).trace + RCLike.re (negPart X).trace = X.traceNorm := by
  rw [posPart, negPart, hX.traceNorm_eq_sum_abs_eigenvalues,
    hX.trace_cfc (fun x : ℝ ↦ max x 0), hX.trace_cfc (fun x : ℝ ↦ max (-x) 0)]
  simp only [map_sum, RCLike.ofReal_re, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (hX.eigenvalues i) with hx | hx
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]

/-- Difference of two positive semidefinite matrices `A, B` satisfies
`‖A - B‖₁ ≤ Re Tr A + Re Tr B`. -/
theorem traceNorm_sub_le_of_posSemidef {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A - B).traceNorm ≤ RCLike.re A.trace + RCLike.re B.trace := by
  calc
    (A - B).traceNorm ≤ A.traceNorm + B.traceNorm := traceNorm_sub_le A B
    _ = RCLike.re A.trace + RCLike.re B.trace := by
        rw [hA.traceNorm_eq_re_trace, hB.traceNorm_eq_re_trace]

/-- **Russo–Dye / trace-norm contractivity**: every positive trace-preserving map `Ψ` is
non-expansive in `Matrix.traceNorm` on Hermitian matrices. -/
theorem traceNorm_map_le_of_pos_tracePreserving
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hpos : Matrix.IsPositiveMap Ψ) (htp : Matrix.IsTracePreservingMap Ψ)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (Ψ X).traceNorm ≤ X.traceNorm := by
  classical
  have hdecomp : Ψ X = Ψ (posPart X) - Ψ (negPart X) := by
    calc
      Ψ X = Ψ (posPart X - negPart X) := by rw [posPart_sub_negPart hX]
      _ = Ψ (posPart X) - Ψ (negPart X) := map_sub Ψ _ _
  rw [hdecomp]
  have hle := traceNorm_sub_le_of_posSemidef
    (hpos (posSemidef_posPart X)) (hpos (posSemidef_negPart X))
  rw [htp (posPart X), htp (negPart X), re_trace_posPart_add_negPart hX] at hle
  exact hle

/-- Every quantum channel (`Matrix.IsQuantumChannel`) is trace-norm contractive on Hermitian
matrices. -/
theorem traceNorm_map_le_of_isQuantumChannel
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΨ : Matrix.IsQuantumChannel Ψ)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (Ψ X).traceNorm ≤ X.traceNorm :=
  traceNorm_map_le_of_pos_tracePreserving hΨ.isPositiveMap hΨ.isTracePreservingMap hX

end TraceNormContractivity

/-! ### Quantum Channel Combinators -/

section ChannelCombinators

variable {n : Type*} [Fintype n]

/-- Convex combinations of quantum channels are quantum channels. -/
theorem isQuantumChannel_convex_combo
    {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (hΨ : Matrix.IsQuantumChannel Ψ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    Matrix.IsQuantumChannel ((p : ℂ) • Φ + (q : ℂ) • Ψ) := by
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · have hlin :
        Matrix.idTensorMap (Fin k) ((p : ℂ) • Φ + (q : ℂ) • Ψ) X =
          p • Matrix.idTensorMap (Fin k) Φ X + q • Matrix.idTensorMap (Fin k) Ψ X := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp [Matrix.idTensorMap_apply, Complex.real_smul]
    rw [hlin]
    exact ((hΦ.1 k hX).smul hp).add ((hΨ.1 k hX).smul hq)
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.trace_add, Matrix.trace_smul,
      hΦ.2 A, hΨ.2 A, smul_eq_mul]
    have hc : (p : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hpq
    calc
      (p : ℂ) * A.trace + (q : ℂ) * A.trace = ((p : ℂ) + (q : ℂ)) * A.trace := by ring
      _ = A.trace := by rw [hc, one_mul]

/-- The state-replacement map `A ↦ (Tr A) • ρ₀` for a density matrix `ρ₀`. -/
def replaceChannel (ρ₀ : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := A.trace • ρ₀
  map_add' A B := by simp [Matrix.trace_add, add_smul]
  map_smul' c A := by simp [Matrix.trace_smul, smul_smul]

@[simp]
theorem replaceChannel_apply (ρ₀ A : Matrix n n ℂ) :
    replaceChannel ρ₀ A = A.trace • ρ₀ := by rfl

/-- The state-replacement channel `A ↦ (Tr A) • ρ₀` is CPTP (`Matrix.IsQuantumChannel`) for any
density matrix `ρ₀`. -/
theorem isQuantumChannel_replaceChannel {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.IsDensityMatrix) :
    Matrix.IsQuantumChannel (replaceChannel ρ₀) := by
  classical
  have hH : ρ₀.IsHermitian := hρ₀.isHermitian
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let K : n × n → Matrix n n ℂ := fun p ↦
    Matrix.of fun a b ↦
      if b = p.2 then ((Real.sqrt (hH.eigenvalues p.1) : ℝ) : ℂ) * U a p.1 else 0
  have hK_eq : replaceChannel ρ₀ = Matrix.krausChannel K := by
    ext A a b
    simp only [replaceChannel_apply, Matrix.krausChannel_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    have hterm : ∀ i j : n,
        ∑ x : n, (∑ y : n, K (i, j) a y * A y x) * star (K (i, j) b x) =
          (hH.eigenvalues i : ℂ) * U a i * star (U b i) * A j j := by
      intro i j
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single j]
        · dsimp [K]
          simp only [↓reduceIte, map_mul, Complex.conj_ofReal]
          have hsq :
              ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ) *
                ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ) = (hH.eigenvalues i : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ₀.posSemidef.eigenvalues_nonneg i)]
          calc
            ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ) * U a i * A j j *
                (((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ) * starRingEnd ℂ (U b i))
              = (((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ) *
                  ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)) *
                  U a i * starRingEnd ℂ (U b i) * A j j := by ring
            _ = (hH.eigenvalues i : ℂ) * U a i * star (U b i) * A j j := by
                rw [hsq]; rfl
        · intro y _ hyj; simp [K, hyj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro x _ hxj; simp [K, hxj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hterm]
    have hspec : ρ₀ a b = ∑ i : n, (hH.eigenvalues i : ℂ) * U a i * star (U b i) := by
      have hs := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      have hab := congr_fun (congr_fun hs a) b
      simpa [U, Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_mul, mul_assoc,
        mul_comm, mul_left_comm] using hab
    rw [hspec, Matrix.trace, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply]
    ring
  rw [hK_eq]
  refine Matrix.isQuantumChannel_krausChannel ?_
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  have hinner : ∀ i j : n,
      ∑ x : n, star (K (i, j) x a) * K (i, j) x b =
        if a = j ∧ b = j then (hH.eigenvalues i : ℂ) else 0 := by
    intro i j
    by_cases haj : a = j
    · by_cases hbj : b = j
      · subst haj; subst hbj
        simp only [and_self, ↓reduceIte]
        have hsq :
            ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ) *
              ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ) = (hH.eigenvalues i : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ₀.posSemidef.eigenvalues_nonneg i)]
        have hcol : ∑ x : n, starRingEnd ℂ (U x i) * U x i = 1 := by
          have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
          have hii := congr_fun (congr_fun hUU i) i
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hii
        have htermx : ∀ x : n,
            star (K (i, b) x b) * K (i, b) x b =
              (((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ) *
                ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)) *
                (starRingEnd ℂ (U x i) * U x i) := by
          intro x
          dsimp [K]
          simp only [↓reduceIte, map_mul, Complex.conj_ofReal]
          ring
        simp_rw [htermx, ← Finset.mul_sum, hsq, hcol, mul_one]
      · simp [K, haj, hbj]
    · simp [K, haj]
  simp_rw [hinner]
  have htr_eig : ∑ i : n, (hH.eigenvalues i : ℂ) = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ₀.trace] at htr
    exact htr.symm
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_comm, Finset.sum_eq_single a]
    · simpa using htr_eig
    · intro j _ hja
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Ne.symm hja]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) hab
    · rfl

end ChannelCombinators

/-! ### Cartan-Charge Trace-Norm Lipschitz Bounds -/

section CartanTraceNormBounds

variable {n : Type*} [Fintype n]

/-- Trace-norm Lipschitz bound for a single Cartan charge on a Hermitian matrix `X`:
`|q_a(X)| ≤ ‖H_a‖_{op} * ‖X‖₁`. -/
theorem abs_cartanCharge_le_l2OpNorm_mul_traceNorm [DecidableEq n] {r : ℕ}
    (H : Fin r → Matrix n n ℂ) {X : Matrix n n ℂ} (hX : X.IsHermitian) (a : Fin r) :
    open scoped Matrix.Norms.L2Operator in
    |cartanCharge H X a| ≤ ‖H a‖ * X.traceNorm := by
  open scoped Matrix.Norms.L2Operator in
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ)
  have hspec : X = U * Matrix.diagonal (fun i : n ↦ (hX.eigenvalues i : ℂ)) * Uᴴ := by
    have hs := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have htr : (X * H a).trace =
      ∑ i : n, (hX.eigenvalues i : ℂ) * (Uᴴ * H a * U) i i := by
    have h1 : (X * H a).trace =
        (U * Matrix.diagonal (fun i : n ↦ (hX.eigenvalues i : ℂ)) * Uᴴ * H a).trace := by
      conv_lhs => rw [hspec]
    rw [h1]
    calc
      (U * Matrix.diagonal (fun i : n ↦ (hX.eigenvalues i : ℂ)) * Uᴴ * H a).trace
        = (U * (Matrix.diagonal (fun i : n ↦ (hX.eigenvalues i : ℂ)) * (Uᴴ * H a))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i : n ↦ (hX.eigenvalues i : ℂ)) * (Uᴴ * H a) * U).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i : n ↦ (hX.eigenvalues i : ℂ)) * (Uᴴ * H a * U)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ∑ i : n, (hX.eigenvalues i : ℂ) * (Uᴴ * H a * U) i i := by
          simp [Matrix.trace, Matrix.diagonal_mul]
  have hnorm_UHU : ∀ i : n, ‖(Uᴴ * H a * U) i i‖ ≤ ‖H a‖ := by
    intro i
    let v : EuclideanSpace ℂ n := Matrix.toEuclideanLin U (EuclideanSpace.single i 1)
    have hv_norm : ‖v‖ = 1 := by
      have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
      have hinner_v : inner ℂ v v = 1 := by
        simp only [v, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
          Matrix.star_mulVec]
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU,
          Matrix.vecMul_one]
        simp [dotProduct, Pi.single_apply]
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [inner_self_eq_norm_sq_to_K] at hinner_v
        exact Complex.ofReal_injective (by simpa using hinner_v)
      nlinarith [norm_nonneg v]
    have hdiag_eq : (Uᴴ * H a * U) i i = inner ℂ v (Matrix.toEuclideanLin (H a) v) := by
      simp only [v, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
        Matrix.star_mulVec]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [hdiag_eq]
    calc
      ‖inner ℂ v (Matrix.toEuclideanLin (H a) v)‖
        ≤ ‖v‖ * ‖Matrix.toEuclideanLin (H a) v‖ := norm_inner_le_norm _ _
      _ = ‖Matrix.toEuclideanLin (H a) v‖ := by rw [hv_norm, one_mul]
      _ ≤ ‖H a‖ * ‖v‖ := by
          simpa [Matrix.l2_opNorm_def] using
            (Matrix.toEuclideanLin (H a)).toContinuousLinearMap.le_opNorm v
      _ = ‖H a‖ := by rw [hv_norm, mul_one]
  have h1 : |cartanCharge H X a| ≤ ‖(X * H a).trace‖ := by
    rw [cartanCharge_def]
    exact Complex.abs_re_le_norm _
  rw [htr] at h1
  have h2 : ‖∑ i : n, (hX.eigenvalues i : ℂ) * (Uᴴ * H a * U) i i‖ ≤
      ∑ i : n, |hX.eigenvalues i| * ‖H a‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hnorm_UHU i) (abs_nonneg _)
  rw [← Finset.sum_mul, mul_comm, ← hX.traceNorm_eq_sum_abs_eigenvalues] at h2
  exact h1.trans h2

/-- Trace-norm Lipschitz bound for the full Cartan charge vector `q(X) ∈ EuclideanSpace ℝ (Fin r)`:
`‖q(X)‖ ≤ √(∑ a, ‖H_a‖_{op}²) * ‖X‖₁`. -/
theorem norm_cartanChargeVec_le [DecidableEq n] {r : ℕ} (H : Fin r → Matrix n n ℂ)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    open scoped Matrix.Norms.L2Operator in
    ‖cartanChargeVec H X‖ ≤ Real.sqrt (∑ a : Fin r, ‖H a‖ ^ 2) * X.traceNorm := by
  open scoped Matrix.Norms.L2Operator in
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ a : Fin r, ‖cartanChargeVec H X a‖ ^ 2 ≤
      (∑ a : Fin r, ‖H a‖ ^ 2) * X.traceNorm ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    simp only [cartanChargeVec_apply, Real.norm_eq_abs, sq_abs]
    have hle := abs_cartanCharge_le_l2OpNorm_mul_traceNorm H hX a
    have hnonneg : 0 ≤ ‖H a‖ * X.traceNorm := mul_nonneg (norm_nonneg _) X.traceNorm_nonneg
    have hsq1 : (cartanCharge H X a) ^ 2 ≤ (‖H a‖ * X.traceNorm) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hnonneg]; exact hle)
    simpa [mul_pow] using hsq1
  calc
    Real.sqrt (∑ a : Fin r, ‖cartanChargeVec H X a‖ ^ 2)
      ≤ Real.sqrt ((∑ a : Fin r, ‖H a‖ ^ 2) * X.traceNorm ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ a : Fin r, ‖H a‖ ^ 2) * X.traceNorm := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun a _ ↦ sq_nonneg _),
          Real.sqrt_sq X.traceNorm_nonneg]

end CartanTraceNormBounds

end Papers.arxiv_2512_12944
