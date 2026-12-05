module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04101.PauliBellSampling
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Haar-Random Pauli Sixth-Moment Bound on `n`-Qubit States

This module constructs the Haar probability measure `haarQubits n` on the `n`-qubit unit sphere
`Metric.sphere (0 : Qubits n) 1` via `TauCeti.Probability.uniformSphereMeasure`, proves its
unitary invariance, shows that all non-identity Pauli expectations have identical 6th moments
under `haarQubits n`, and proves the upper bound
`∫ ψ, pauliBias ψ.1 ∂haarQubits n ≤ (729 * 12 ^ 6 + 1) / 2 ^ n` via the radial-angular
factorization of `ProbabilityTheory.stdGaussian`.

## Main definitions

- `complexToRealQubits`: the `ℝ`-linear isometry from `Qubits n` to
  `EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool))`.
- `haarQubits`: the Haar probability measure on `Metric.sphere (0 : Qubits n) 1`.
- `pauliZ0`: the canonical first-qubit Pauli `Z₀ = Z ⊗ I ⊗ ⋯ ⊗ I`.

## Main results

- `isProbabilityMeasure_haarQubits`: `IsProbabilityMeasure (haarQubits n)`.
- `haarQubits_unitary_invariant`: invariance of `haarQubits n` under every `n`-qubit unitary.
- `integral_pauliExp_pow_six_eq_Z0`: unitary symmetry of non-identity Pauli 6th moments.
- `integral_pauliExp_Z0_pow_six_le`: Gaussian radial-angular bound on the `Z₀` 6th moment.
- `integral_pauliBias_haarQubits_le`: `𝔼[pauliBias ψ] ≤ (729 * 12 ^ 6 + 1) / 2 ^ n`.
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

/-! ### Haar Measure on the `n`-Qubit Unit Sphere -/

/-- Canonical `ℝ`-linear isometry identifying `Qubits n = EuclideanSpace ℂ (Fin n → Bool)` with
`EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool))`. -/
noncomputable def complexToRealQubits (n : ℕ) :
    Qubits n ≃ₗᵢ[ℝ] EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool)) :=
  { (WithLp.linearEquiv 2 ℝ ((Fin n → Bool) → ℂ)).trans
      (TauCeti.complexToRealEuclidean (Fin n → Bool)).toLinearEquiv with
    norm_map' := fun ψ ↦ by
      have hsq :
          ‖TauCeti.complexToRealEuclidean (Fin n → Bool) ψ.ofLp‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean,
          EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

theorem complexToRealQubits_apply {n : ℕ} (ψ : Qubits n)
    (k : (Fin n → Bool) ⊕ (Fin n → Bool)) :
    complexToRealQubits n ψ k =
      Sum.elim (fun i ↦ (ψ.ofLp i).re) (fun i ↦ (ψ.ofLp i).im) k :=
  TauCeti.complexToRealEuclidean_apply (Fin n → Bool) ψ.ofLp k

theorem complexToRealQubits_symm_apply {n : ℕ}
    (x : EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool))) (i : Fin n → Bool) :
    ((complexToRealQubits n).symm x).ofLp i =
      (x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I :=
  TauCeti.complexToRealEuclidean_symm_apply (Fin n → Bool) x i

private theorem nontrivial_realQubitsSpace (n : ℕ) :
    Nontrivial (EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool))) := by
  refine ⟨⟨0, EuclideanSpace.single (Sum.inl (fun _ ↦ false)) (1 : ℝ), ?_⟩⟩
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool)) ↦
    v (Sum.inl (fun _ ↦ false))) h
  simp at h0

private noncomputable def realSphereToQubitsSphere (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool))) 1 →
      Metric.sphere (0 : Qubits n) 1 :=
  Subtype.map (complexToRealQubits n).symm fun _ hx ↦ by simpa using hx

private theorem measurable_realSphereToQubitsSphere (n : ℕ) :
    Measurable (realSphereToQubitsSphere n) :=
  ((complexToRealQubits n).symm.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable

/-- Uniform (Haar) probability measure on `Metric.sphere (0 : Qubits n) 1`, obtained by pushing
forward `TauCeti.Probability.uniformSphereMeasure` along `(complexToRealQubits n).symm`. -/
noncomputable def haarQubits (n : ℕ) : Measure (Metric.sphere (0 : Qubits n) 1) :=
  (uniformSphereMeasure (EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool)))).map
    (realSphereToQubitsSphere n)

theorem isProbabilityMeasure_haarQubits (n : ℕ) : IsProbabilityMeasure (haarQubits n) := by
  have : Nontrivial (EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool))) :=
    nontrivial_realQubitsSpace n
  refine ⟨?_⟩
  rw [haarQubits, Measure.map_apply (measurable_realSphereToQubitsSphere n) .univ,
    Set.preimage_univ, measure_univ]

/-- Unitary invariance of the Haar measure `haarQubits n`. -/
theorem haarQubits_unitary_invariant {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (haarQubits n).map (Subtype.map (unitaryEquiv U) fun _ hx ↦ by simpa using hx) =
      haarQubits n := by
  let c := complexToRealQubits n
  let uR : Qubits n ≃ₗᵢ[ℝ] Qubits n :=
    { (unitaryEquiv U).toLinearEquiv.restrictScalars ℝ with
      norm_map' := (unitaryEquiv U).norm_map }
  let f : EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool)) :=
    c.symm.trans (uR.trans c)
  have hf_map := LinearIsometryEquiv.map_uniformSphereMeasure f
  let uMap : Metric.sphere (0 : Qubits n) 1 → Metric.sphere (0 : Qubits n) 1 :=
    Subtype.map (unitaryEquiv U) fun _ hx ↦ by simpa using hx
  let fMap : Metric.sphere (0 : EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool))) 1 :=
    Subtype.map f fun _ hx ↦ by simpa using hx
  have hmc : Measurable (realSphereToQubitsSphere n) := measurable_realSphereToQubitsSphere n
  have hmu : Measurable uMap :=
    ((unitaryEquiv U).continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  have hmf : Measurable fMap :=
    (f.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  have hcomp : uMap ∘ realSphereToQubitsSphere n = realSphereToQubitsSphere n ∘ fMap := by
    funext x
    apply Subtype.ext
    change unitaryEquiv U (c.symm x.1) = c.symm (c (unitaryEquiv U (c.symm x.1)))
    rw [c.symm_apply_apply]
  dsimp only [haarQubits]
  change ((uniformSphereMeasure _).map (realSphereToQubitsSphere n)).map uMap = _
  rw [Measure.map_map hmu hmc, hcomp, ← Measure.map_map hmc hmf, hf_map]

/-! ### Unitary Conjugation of Non-Identity Paulis to `Z₀` -/

/-- The canonical first-qubit Pauli `Z₀ = Z ⊗ I ⊗ ⋯ ⊗ I` for `1 ≤ n`. -/
def pauliZ0 {n : ℕ} (hn : 1 ≤ n) : (Fin n → Bool) × (Fin n → Bool) :=
  (fun i ↦ decide (i = ⟨0, hn⟩), fun _ ↦ false)

private theorem exists_perm_maskSign_eq_Z0 {n : ℕ} (hn : 1 ≤ n)
    {a : (Fin n → Bool) × (Fin n → Bool)}
    (ha : a ≠ (fun _ ↦ false, fun _ ↦ false)) :
    ∃ σ : Equiv.Perm (Fin n → Bool),
      ∀ y : Fin n → Bool, maskSign a.1 a.2 (σ y) = if y ⟨0, hn⟩ then -1 else 1 := by
  have hex : ∃ i₀ : Fin n, (a.1 i₀ || a.2 i₀) = true := by
    by_contra h
    push Not at h
    apply ha
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · have hi := h i; cases ha1 : a.1 i <;> simp [ha1] at hi ⊢
    · have hi := h i; cases ha2 : a.2 i <;> simp [ha2] at hi ⊢
  rcases hex with ⟨i₀, hi₀⟩
  let z0 : Fin n := ⟨0, hn⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap z0 i₀
  let m : Fin n → Bool := fun i ↦ a.1 (sw i) || a.2 (sw i)
  have hm0 : m z0 = true := by simp [m, sw, hi₀]
  -- Define Boolean parity of `{j ≠ z0 | m j && y j}` via Finset card mod 2.
  let par (y : Fin n → Bool) : Bool :=
    decide (Odd (Finset.univ.filter fun j : Fin n ↦ j ≠ z0 ∧ m j && y j).card)
  have hpar_upd (y : Fin n → Bool) (b : Bool) : par (Function.update y z0 b) = par y := by
    dsimp only [par]
    congr 1; congr 1; congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j = z0
    · simp [hj]
    · simp [hj]
  let τ : (Fin n → Bool) → (Fin n → Bool) :=
    fun y ↦ Function.update y z0 (y z0 ^^ par y)
  have hτ_inv : Function.Involutive τ := fun y ↦ by
    funext j
    dsimp only [τ]
    rw [hpar_upd]
    by_cases hj : j = z0
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  let eτ : Equiv.Perm (Fin n → Bool) := Function.Involutive.toPerm τ hτ_inv
  let esw : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun y i ↦ y (sw i)
      invFun := fun y i ↦ y (sw i)
      left_inv := fun y ↦ funext fun i ↦ by simp [sw]
      right_inv := fun y ↦ funext fun i ↦ by simp [sw] }
  refine ⟨eτ.trans esw, fun y ↦ ?_⟩
  change maskSign a.1 a.2 (fun i ↦ τ y (sw i)) = if y z0 then -1 else 1
  rw [maskSign_eq]
  rw [← Fintype.prod_equiv sw _ _ fun _ ↦ rfl]
  have hprod_eq :
      ∏ i : Fin n, (if (a.1 (sw i) || a.2 (sw i)) && τ y (sw (sw i)) then (-1 : ℝ) else 1) =
        ∏ i : Fin n, (if m i && τ y i then (-1 : ℝ) else 1) :=
    Finset.prod_congr rfl fun i _ ↦ by simp [m, sw]
  rw [hprod_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ z0)]
  have h0 : (if m z0 && τ y z0 then (-1 : ℝ) else 1) =
      if y z0 ^^ par y then -1 else 1 := by
    simp [hm0, τ]
  have hrest :
      (∏ i ∈ Finset.univ.erase z0, if m i && τ y i then (-1 : ℝ) else 1) =
        if par y then -1 else 1 := by
    have hfilt :
        ∏ i ∈ Finset.univ.erase z0, (if m i && τ y i then (-1 : ℝ) else 1) =
          (-1 : ℝ) ^ (Finset.univ.filter fun j : Fin n ↦ j ≠ z0 ∧ m j && y j).card := by
      have hcard :
          (Finset.univ.filter fun j : Fin n ↦ j ≠ z0 ∧ m j && y j) =
            (Finset.univ.erase z0).filter (fun j : Fin n ↦ (m j && τ y j) = true) := by
        ext j
        by_cases hj : j = z0
        · simp [hj]
        · simp [hj, τ]
      rw [hcard, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [hfilt]
    dsimp only [par]
    set c : ℕ := (Finset.univ.filter fun j : Fin n ↦ j ≠ z0 ∧ m j && y j).card
    simp only [decide_eq_true_eq]
    by_cases hodd : Odd c
    · rw [ite_eq_left hodd, Odd.neg_one_pow hodd]
    · rw [ite_eq_right hodd, Even.neg_one_pow (Nat.not_odd_iff_even.mp hodd)]
  rw [h0, hrest]
  cases y z0 <;> cases par y <;> norm_num

private theorem pauliExp_eq_re {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) (ψ : Qubits n) :
    pauliExp a ψ = (inner ℂ ψ (unitaryEquiv (pauliOp a) ψ)).re := by
  have h := congrArg Complex.re (inner_pauliOp_eq_ofReal a ψ)
  simpa using h.symm

private theorem continuous_pauliExp {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) :
    Continuous (fun ψ : Qubits n ↦ pauliExp a ψ) := by
  have hfun : (fun ψ : Qubits n ↦ pauliExp a ψ) =
      fun ψ ↦ (inner ℂ ψ (unitaryEquiv (pauliOp a) ψ)).re :=
    funext (pauliExp_eq_re a)
  rw [hfun]
  exact Complex.continuous_re.comp
    (continuous_id.inner (unitaryEquiv (pauliOp a)).continuous)

/-- Every non-identity Pauli expectation `pauliExp a` has the exact same 6th moment under
`haarQubits n` as `pauliExp (pauliZ0 hn)`. -/
theorem integral_pauliExp_pow_six_eq_Z0 {n : ℕ} (hn : 1 ≤ n)
    {a : (Fin n → Bool) × (Fin n → Bool)}
    (ha : a ≠ (fun _ ↦ false, fun _ ↦ false)) :
    (∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp a ψ.1 ^ 6 ∂haarQubits n) =
      ∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp (pauliZ0 hn) ψ.1 ^ 6 ∂haarQubits n := by
  obtain ⟨σ, hσ⟩ := exists_perm_maskSign_eq_Z0 hn ha
  -- Build tensor product diagonalizer `D_a` of `pauliDiagSingle (a.1 i) (a.2 i)`.
  let Dmat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    fun u y ↦ ∏ i : Fin n,
      (pauliDiagSingle (a.1 i) (a.2 i) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ u i) (fun _ ↦ y i)
  have hD_unitary : Dmat ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hfac :
        ∑ y : Fin n → Bool, Dmat u y * (star Dmat) y v =
          ∏ i : Fin n,
            ∑ b : Bool,
              (pauliDiagSingle (a.1 i) (a.2 i) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                (fun _ ↦ u i) (fun _ ↦ b) *
                (star (pauliDiagSingle (a.1 i) (a.2 i) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
                  (fun _ ↦ b) (fun _ ↦ v i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      change (∏ i : Fin n, _) * star (∏ i : Fin n, _) = _
      rw [star_prod, ← Finset.prod_mul_distrib]
      rfl
    rw [hfac]
    have h1q (i : Fin n) :
        (∑ b : Bool,
          (pauliDiagSingle (a.1 i) (a.2 i) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ u i) (fun _ ↦ b) *
            (star (pauliDiagSingle (a.1 i) (a.2 i) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
              (fun _ ↦ b) (fun _ ↦ v i)) = if u i = v i then 1 else 0 := by
      have hU := Matrix.mem_unitaryGroup_iff.mp (pauliDiagSingle (a.1 i) (a.2 i)).2
      have hE := congrFun (congrFun hU (fun _ ↦ u i)) (fun _ ↦ v i)
      rw [Matrix.mul_apply, Matrix.one_apply] at hE
      let e1 : Bool ≃ (Fin 1 → Bool) :=
        ⟨fun b _ ↦ b, fun x ↦ x 0, fun _ ↦ rfl, fun x ↦ funext fun k ↦ by rw [Fin.eq_zero k]⟩
      rw [← e1.sum_comp] at hE
      have hiff : ((fun _ : Fin 1 ↦ u i) = fun _ ↦ v i) ↔ u i = v i :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
      simpa [e1, hiff] using hE
    simp_rw [h1q]
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_eq_right huv]
      have hex : ∃ i, u i ≠ v i := by by_contra h; push Not at h; exact huv (funext h)
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  let D : Matrix.unitaryGroup (Fin n → Bool) ℂ := ⟨Dmat, hD_unitary⟩
  let P : Matrix.unitaryGroup (Fin n → Bool) ℂ := Gate.ofPerm σ
  let U : Matrix.unitaryGroup (Fin n → Bool) ℂ := D⁻¹ * P
  -- Show `pauliExp a (unitaryEquiv U ψ) = pauliExp (pauliZ0 hn) ψ` for every `ψ : Qubits n`.
  have hpoint (ψ : Qubits n) : pauliExp a (unitaryEquiv U ψ) = pauliExp (pauliZ0 hn) ψ := by
    have hD_diag : pauliExp a (unitaryEquiv U ψ) =
        ∑ y : Fin n → Bool, maskSign a.1 a.2 y * ‖(unitaryEquiv P ψ).ofLp y‖ ^ 2 := by
      have h1 : diagAmp (unitaryEquiv U ψ) a = (unitaryEquiv P ψ).ofLp := by
        funext y
        have hDP : D * U = P := by
          dsimp only [U]
          rw [← mul_assoc, mul_inv_cancel, one_mul]
        have hmul : unitaryEquiv D (unitaryEquiv U ψ) = unitaryEquiv P ψ := by
          rw [← unitaryEquiv_mul, hDP]
        have hy := congrArg (fun q : Qubits n ↦ q.ofLp y) hmul
        rw [unitaryEquiv_apply, mulVec, dotProduct] at hy
        rw [diagAmp_eq]
        exact hy
      rw [← diagAmp_expect_eq_pauliExp (unitaryEquiv U ψ) a, h1]
    rw [hD_diag]
    have hP_apply (y : Fin n → Bool) : (unitaryEquiv P ψ).ofLp (σ y) = ψ.ofLp y := by
      rw [unitaryEquiv_apply, mulVec, dotProduct]
      rw [Finset.sum_eq_single y]
      · simp [P, Gate.ofPerm_apply]
      · intro x _ hxy
        have hne : σ y ≠ σ x := fun h ↦ hxy (σ.injective h).symm
        simp [P, Gate.ofPerm_apply, hne]
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [← Fintype.sum_equiv σ _ _ fun _ ↦ rfl]
    have hZ0_exp : pauliExp (pauliZ0 hn) ψ =
        ∑ y : Fin n → Bool, (if y ⟨0, hn⟩ then -1 else 1) * ‖ψ.ofLp y‖ ^ 2 := by
      suffices hC :
          (pauliExp (pauliZ0 hn) ψ : ℂ) =
            ((∑ y : Fin n → Bool, (if y ⟨0, hn⟩ then (-1 : ℝ) else 1) * ‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ) by
        have hre := congrArg Complex.re hC
        simpa [Complex.ofReal_re] using hre
      rw [← inner_pauliOp_eq_ofReal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [unitaryEquiv_pauliOp_apply, Pi.star_apply, Complex.ofReal_mul]
      have hphase :
          (∏ i : Fin n, pauliBitPhase ((pauliZ0 hn).1 i) ((pauliZ0 hn).2 i)
              (y i ^^ (pauliZ0 hn).2 i)) =
            ((if y ⟨0, hn⟩ then (-1 : ℝ) else 1 : ℝ) : ℂ) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
        have hrest :
            ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
              pauliBitPhase ((pauliZ0 hn).1 i) ((pauliZ0 hn).2 i) (y i ^^ (pauliZ0 hn).2 i) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            have hne : i ≠ ⟨0, hn⟩ := Finset.ne_of_mem_erase hi
            simp [pauliZ0, hne, pauliBitPhase_eq]
        rw [hrest, mul_one]
        simp only [pauliZ0, decide_true, Bool.xor_false, pauliBitPhase_eq]
        cases y ⟨0, hn⟩ <;> simp
      have hnorm : ((‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ) = ψ.ofLp y * star (ψ.ofLp y) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
      rw [hphase, hnorm]
      simp only [pauliZ0, Bool.xor_false, mul_assoc]
    rw [hZ0_exp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hσ y, hP_apply y]
  have hcont : Continuous (fun ψ : Metric.sphere (0 : Qubits n) 1 ↦ pauliExp a ψ.1 ^ 6) :=
    ((continuous_pauliExp a).comp continuous_subtype_val).pow 6
  let uMap : Metric.sphere (0 : Qubits n) 1 → Metric.sphere (0 : Qubits n) 1 :=
    Subtype.map (unitaryEquiv U) fun _ hx ↦ by simpa using hx
  have hmu : Measurable uMap :=
    ((unitaryEquiv U).continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  calc (∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp a ψ.1 ^ 6 ∂haarQubits n)
      = ∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp a ψ.1 ^ 6
          ∂((haarQubits n).map uMap) := by
        rw [haarQubits_unitary_invariant U]
    _ = ∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp a (unitaryEquiv U ψ.1) ^ 6
          ∂haarQubits n := by
        rw [MeasureTheory.integral_map hmu.aemeasurable hcont.aestronglyMeasurable]
        rfl
    _ = ∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp (pauliZ0 hn) ψ.1 ^ 6
          ∂haarQubits n := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦ ?_)
        dsimp only
        rw [hpoint ψ.1]

/-! ### Gaussian Sixth-Moment Bound for `pauliExp (pauliZ0 hn)` and `pauliBias` -/

/-- The quadratic form `Q_0(g) = ∑_{y : y_0 = 0} (g_{Re,y}^2 + g_{Im,y}^2) - ∑_{y : y_0 = 1} ...`
representing `pauliExp (pauliZ0 hn)` on `EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool))`. -/
private def pauliZ0Quad {n : ℕ} (hn : 1 ≤ n)
    (g : EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool))) : ℝ :=
  ∑ y : Fin n → Bool,
    (if y ⟨0, hn⟩ then (-1 : ℝ) else 1) * (g (Sum.inl y) ^ 2 + g (Sum.inr y) ^ 2)

private theorem pauliExp_Z0_eq_quad {n : ℕ} (hn : 1 ≤ n) (ψ : Qubits n) :
    pauliExp (pauliZ0 hn) ψ = pauliZ0Quad hn (complexToRealQubits n ψ) := by
  suffices hC :
      (pauliExp (pauliZ0 hn) ψ : ℂ) = ((pauliZ0Quad hn (complexToRealQubits n ψ) : ℝ) : ℂ) by
    have hre := congrArg Complex.re hC
    simpa [Complex.ofReal_re] using hre
  rw [← inner_pauliOp_eq_ofReal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  dsimp only [pauliZ0Quad]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [unitaryEquiv_pauliOp_apply, Pi.star_apply, Complex.ofReal_mul]
  have hphase :
      (∏ i : Fin n, pauliBitPhase ((pauliZ0 hn).1 i) ((pauliZ0 hn).2 i)
          (y i ^^ (pauliZ0 hn).2 i)) =
        ((if y ⟨0, hn⟩ then (-1 : ℝ) else 1 : ℝ) : ℂ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    have hrest :
        ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          pauliBitPhase ((pauliZ0 hn).1 i) ((pauliZ0 hn).2 i) (y i ^^ (pauliZ0 hn).2 i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hne : i ≠ ⟨0, hn⟩ := Finset.ne_of_mem_erase hi
        simp [pauliZ0, hne, pauliBitPhase_eq]
    rw [hrest, mul_one]
    simp only [pauliZ0, decide_true, Bool.xor_false, pauliBitPhase_eq]
    cases y ⟨0, hn⟩ <;> simp
  have hcoord :
      (((complexToRealQubits n ψ (Sum.inl y) ^ 2 +
          complexToRealQubits n ψ (Sum.inr y) ^ 2 : ℝ) : ℂ)) =
        ψ.ofLp y * star (ψ.ofLp y) := by
    rw [complexToRealQubits_apply, complexToRealQubits_apply]
    simp only [Sum.elim_inl, Sum.elim_inr, Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
    push_cast; ring
  rw [hphase, hcoord]
  simp only [pauliZ0, Bool.xor_false, mul_assoc]

private theorem pauliZ0Quad_smul {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (g : EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool))) :
    pauliZ0Quad hn (r • g) = r ^ 2 * pauliZ0Quad hn g := by
  dsimp only [pauliZ0Quad]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private theorem doubleFactorial_two_mul_sub_one_le {c : ℕ} (hc : c ≤ 6) :
    (Nat.doubleFactorial (2 * c - 1) : ℝ) ≤ (12 : ℝ) ^ c := by
  interval_cases c <;> norm_num [Nat.doubleFactorial]

private theorem integrable_fin6_prod_sq {ι : Type*} [Fintype ι] (f : Fin 6 → ι) :
    Integrable (fun x : ι → ℝ ↦ ∏ r : Fin 6, x (f r) ^ 2)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  have hrew : ∀ x : ι → ℝ,
      (∏ r : Fin 6, x (f r) ^ 2) =
        ∏ j : ι, x j ^ (2 * (Finset.univ.filter fun r : Fin 6 ↦ f r = j).card) := fun x ↦ by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    calc ∏ r ∈ Finset.univ.filter (fun r ↦ f r = j), x (f r) ^ 2
        = ∏ _r ∈ Finset.univ.filter (fun r ↦ f r = j), x j ^ 2 :=
          Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      _ = (x j ^ 2) ^ (Finset.univ.filter fun r ↦ f r = j).card := Finset.prod_const _
      _ = x j ^ (2 * (Finset.univ.filter fun r ↦ f r = j).card) := by rw [← pow_mul]
  simp_rw [hrew]
  exact Integrable.fintype_prod fun j ↦ TauCeti.integrable_pow_gaussianReal 0 1 _

private theorem integral_fin6_prod_sq_bounds {ι : Type*} [Fintype ι] (f : Fin 6 → ι) :
    (1 : ℝ) ≤ (∫ x : ι → ℝ, (∏ r : Fin 6, x (f r) ^ 2)
        ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1)) ∧
      (∫ x : ι → ℝ, (∏ r : Fin 6, x (f r) ^ 2)
        ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1)) ≤ (12 : ℝ) ^ 6 := by
  classical
  let cnt (j : ι) : ℕ := (Finset.univ.filter fun r : Fin 6 ↦ f r = j).card
  have hrew : ∀ x : ι → ℝ,
      (∏ r : Fin 6, x (f r) ^ 2) = ∏ j : ι, x j ^ (2 * cnt j) := fun x ↦ by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    calc ∏ r ∈ Finset.univ.filter (fun r ↦ f r = j), x (f r) ^ 2
        = ∏ _r ∈ Finset.univ.filter (fun r ↦ f r = j), x j ^ 2 :=
          Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      _ = (x j ^ 2) ^ cnt j := Finset.prod_const _
      _ = x j ^ (2 * cnt j) := by rw [← pow_mul]
  have hint_eq :
      (∫ x : ι → ℝ, (∏ r : Fin 6, x (f r) ^ 2) ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1)) =
        ∏ j : ι, (Nat.doubleFactorial (2 * cnt j - 1) : ℝ) := by
    simp_rw [hrew]
    rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun j (r : ℝ) ↦ r ^ (2 * cnt j))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hm := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 (cnt j)
    simpa using hm
  rw [hint_eq]
  have hsum_cnt : ∑ j : ι, cnt j = 6 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin 6))) (t := Finset.univ) (f := f)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [cnt] using h.symm
  constructor
  · have hnat : 1 ≤ ∏ j : ι, Nat.doubleFactorial (2 * cnt j - 1) :=
      Finset.one_le_prod fun j _ ↦ Nat.doubleFactorial_pos (2 * cnt j - 1)
    exact_mod_cast hnat
  · calc ∏ j : ι, (Nat.doubleFactorial (2 * cnt j - 1) : ℝ)
        ≤ ∏ j : ι, (12 : ℝ) ^ cnt j := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
          have hj : cnt j ≤ 6 := by
            have := Finset.card_le_univ (Finset.univ.filter fun r : Fin 6 ↦ f r = j)
            simpa [cnt] using this
          exact doubleFactorial_two_mul_sub_one_le hj
      _ = (12 : ℝ) ^ (∑ j : ι, cnt j) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = (12 : ℝ) ^ 6 := by rw [hsum_cnt]

private theorem card_fin6_image_le_three {κ : Type*} [Fintype κ] [DecidableEq κ] :
    (Finset.univ.filter fun f : Fin 6 → κ ↦ (Finset.univ.image f).card ≤ 3).card ≤
      729 * Fintype.card κ ^ 3 := by
  have hsub :
      (Finset.univ.filter fun f : Fin 6 → κ ↦ (Finset.univ.image f).card ≤ 3) ⊆
        Finset.univ.image (fun (p : (Fin 3 → κ) × (Fin 6 → Fin 3)) r ↦ p.1 (p.2 r)) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    let S : Finset κ := Finset.univ.image f
    let L : List κ := S.toList
    have hL_len : L.length ≤ 3 := by simpa [L, S] using hf
    let v : Fin 3 → κ := fun i ↦ L.getD i.1 (f 0)
    have hv_mem (x : κ) (hx : x ∈ S) : ∃ i : Fin 3, v i = x := by
      have hxL : x ∈ L := Finset.mem_toList.mpr hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxL
      refine ⟨⟨k, lt_of_lt_of_le hk hL_len⟩, ?_⟩
      simp [v, List.getD_eq_getElem?_getD, hk]
    choose g hg using fun r : Fin 6 ↦
      hv_mem (f r) (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    exact ⟨(v, g), funext hg⟩
  calc (Finset.univ.filter fun f : Fin 6 → κ ↦ (Finset.univ.image f).card ≤ 3).card
      ≤ (Finset.univ.image
          (fun (p : (Fin 3 → κ) × (Fin 6 → Fin 3)) r ↦ p.1 (p.2 r))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((Fin 3 → κ) × (Fin 6 → Fin 3))).card := Finset.card_image_le
    _ = 729 * Fintype.card κ ^ 3 := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        ring

/-- Sixth-moment bound for `pauliExp (pauliZ0 hn)` under `haarQubits n` via the radial-angular
factorization of `stdGaussian` (`TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm`). -/
theorem integral_pauliExp_Z0_pow_six_le {n : ℕ} (hn : 1 ≤ n) :
    (∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp (pauliZ0 hn) ψ.1 ^ 6 ∂haarQubits n) ≤
      (729 * (12 : ℝ) ^ 6) / (2 : ℝ) ^ (3 * n) := by
  let ι := (Fin n → Bool) ⊕ (Fin n → Bool)
  let E := EuclideanSpace ℝ ι
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hE_nontriv : Nontrivial E := nontrivial_realQubitsSpace n
  let e₀ : Metric.sphere (0 : E) 1 :=
    ⟨EuclideanSpace.single (Sum.inl (fun _ ↦ false)) 1, by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp⟩
  -- Step 1: Radial-angular factorization `∫ Q_0(g)^6 = (∫_Haar c_{Z0}^6) * (∫ ‖g‖^12)`.
  have hQ_hom (g : E) :
      pauliZ0Quad hn g ^ 6 = pauliZ0Quad hn (sphereDirection e₀ g : E) ^ 6 * ‖g‖ ^ 12 := by
    have h1 := congrArg (pauliZ0Quad hn) (TauCeti.norm_smul_sphereDirection (e := e₀) g)
    rw [pauliZ0Quad_smul] at h1
    rw [← h1, mul_pow, ← pow_mul]
    ring
  have hQ_cont : Continuous (fun g : E ↦ pauliZ0Quad hn g ^ 6) := by
    refine (continuous_finsetSum _ fun y _ ↦ ?_).pow 6
    exact continuous_const.mul
      (((EuclideanSpace.proj (Sum.inl y)).continuous.pow 2).add
        ((EuclideanSpace.proj (Sum.inr y)).continuous.pow 2))
  have hQ_sphere_cont : Continuous (fun u : Metric.sphere (0 : E) 1 ↦ pauliZ0Quad hn u.1 ^ 6) :=
    hQ_cont.comp continuous_subtype_val
  have hnorm12_cont : Continuous (fun r : ℝ ↦ r ^ 12) := continuous_pow 12
  have hprod_cont : Continuous (fun p : Metric.sphere (0 : E) 1 × ℝ ↦
      pauliZ0Quad hn p.1.1 ^ 6 * p.2 ^ 12) :=
    (hQ_sphere_cont.comp continuous_fst).mul (hnorm12_cont.comp continuous_snd)
  have hmap_sn := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm (E := E) e₀
  have hm_sn : Measurable (fun g : E ↦ (sphereDirection e₀ g, ‖g‖)) :=
    (TauCeti.measurable_sphereDirection e₀).prodMk continuous_norm.measurable
  have hfac_int :
      (∫ g : E, pauliZ0Quad hn g ^ 6 ∂stdGaussian E) =
        (∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp (pauliZ0 hn) ψ.1 ^ 6 ∂haarQubits n) *
          (∫ g : E, ‖g‖ ^ 12 ∂stdGaussian E) := by
    have h1 : (∫ g : E, pauliZ0Quad hn g ^ 6 ∂stdGaussian E) =
        ∫ p : Metric.sphere (0 : E) 1 × ℝ, pauliZ0Quad hn p.1.1 ^ 6 * p.2 ^ 12
          ∂((uniformSphereMeasure E).prod (chiMeasure (Module.finrank ℝ E) 1)) := by
      rw [← hmap_sn, MeasureTheory.integral_map hm_sn.aemeasurable hprod_cont.aestronglyMeasurable]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ hQ_hom g)
    have : IsProbabilityMeasure (chiMeasure (Module.finrank ℝ E) 1) := by
      rw [← TauCeti.Probability.stdGaussian_map_norm (E := E)]
      exact ⟨by rw [Measure.map_apply continuous_norm.measurable .univ, Set.preimage_univ,
        measure_univ]⟩
    have h2 :
        (∫ p : Metric.sphere (0 : E) 1 × ℝ, pauliZ0Quad hn p.1.1 ^ 6 * p.2 ^ 12
            ∂((uniformSphereMeasure E).prod (chiMeasure (Module.finrank ℝ E) 1))) =
          (∫ u : Metric.sphere (0 : E) 1, pauliZ0Quad hn u.1 ^ 6 ∂uniformSphereMeasure E) *
            (∫ r : ℝ, r ^ 12 ∂chiMeasure (Module.finrank ℝ E) 1) :=
      MeasureTheory.integral_prod_mul (L := ℝ)
        (fun u : Metric.sphere (0 : E) 1 ↦ pauliZ0Quad hn u.1 ^ 6) (fun r : ℝ ↦ r ^ 12)
    have h3 : (∫ r : ℝ, r ^ 12 ∂chiMeasure (Module.finrank ℝ E) 1) =
        ∫ g : E, ‖g‖ ^ 12 ∂stdGaussian E := by
      rw [← TauCeti.Probability.stdGaussian_map_norm (E := E),
        MeasureTheory.integral_map continuous_norm.measurable.aemeasurable
          hnorm12_cont.aestronglyMeasurable]
    have h4 : (∫ u : Metric.sphere (0 : E) 1, pauliZ0Quad hn u.1 ^ 6 ∂uniformSphereMeasure E) =
        ∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp (pauliZ0 hn) ψ.1 ^ 6 ∂haarQubits n := by
      have hmc : Measurable (realSphereToQubitsSphere n) := measurable_realSphereToQubitsSphere n
      have hcont_exp :
          Continuous (fun ψ : Metric.sphere (0 : Qubits n) 1 ↦ pauliExp (pauliZ0 hn) ψ.1 ^ 6) :=
        ((continuous_pauliExp (pauliZ0 hn)).comp continuous_subtype_val).pow 6
      dsimp only [haarQubits]
      rw [MeasureTheory.integral_map hmc.aemeasurable hcont_exp.aestronglyMeasurable]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      change pauliZ0Quad hn u.1 ^ 6 = pauliExp (pauliZ0 hn) ((complexToRealQubits n).symm u.1) ^ 6
      rw [pauliExp_Z0_eq_quad hn, (complexToRealQubits n).apply_symm_apply]
    rw [h1, h2, h3, h4]
  -- Step 2: Denominator lower bound `∫ ‖g‖^12 ∂stdGaussian E ≥ 64 * (2^n)^6`.
  have hdenom : (64 : ℝ) * ((2 : ℝ) ^ n) ^ 6 ≤ ∫ g : E, ‖g‖ ^ 12 ∂stdGaussian E := by
    have htoLp_meas : Measurable (WithLp.toLp 2 : (ι → ℝ) → E) :=
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
    have hnorm_cont : Continuous (fun g : E ↦ ‖g‖ ^ 12) := continuous_norm.pow 12
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian (ι := ι),
      MeasureTheory.integral_map htoLp_meas.aemeasurable hnorm_cont.aestronglyMeasurable]
    have hrew (x : ι → ℝ) : ‖(WithLp.toLp 2 x : E)‖ ^ 12 =
        ∑ f : Fin 6 → ι, ∏ r : Fin 6, x (f r) ^ 2 := by
      have h1 : ‖(WithLp.toLp 2 x : E)‖ ^ 2 = ∑ j : ι, x j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      have h12 : (12 : ℕ) = 2 * 6 := rfl
      rw [h12, pow_mul, h1, Fintype.sum_pow]
    simp_rw [hrew]
    rw [MeasureTheory.integral_finsetSum _ fun f _ ↦ integrable_fin6_prod_sq f]
    calc (64 : ℝ) * ((2 : ℝ) ^ n) ^ 6
        = ∑ _f : Fin 6 → ι, (1 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_sum,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, ι]
          push_cast
          ring
      _ ≤ ∑ f : Fin 6 → ι, ∫ x : ι → ℝ, (∏ r : Fin 6, x (f r) ^ 2) ∂μ :=
          Finset.sum_le_sum fun f _ ↦ (integral_fin6_prod_sq_bounds f).1
  -- Step 3: Numerator upper bound `∫ Q_0(g)^6 ∂stdGaussian E ≤ 729 * 64 * 12^6 * (2^n)^3`.
  have hnum : (∫ g : E, pauliZ0Quad hn g ^ 6 ∂stdGaussian E) ≤
      729 * 64 * (12 : ℝ) ^ 6 * ((2 : ℝ) ^ n) ^ 3 := by
    have htoLp_meas : Measurable (WithLp.toLp 2 : (ι → ℝ) → E) :=
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian (ι := ι),
      MeasureTheory.integral_map htoLp_meas.aemeasurable hQ_cont.aestronglyMeasurable]
    -- Pair each `y` with `y ⟨0, hn⟩ = false` against `Function.update y ⟨0, hn⟩ true`.
    let z0 : Fin n := ⟨0, hn⟩
    let H := { y : Fin n → Bool // y z0 = false }
    let κ := H ⊕ H
    let ePair : κ × Bool ≃ ι :=
      { toFun := fun p ↦ match p.1, p.2 with
          | Sum.inl y, false => Sum.inl y.1
          | Sum.inl y, true => Sum.inl (Function.update y.1 z0 true)
          | Sum.inr y, false => Sum.inr y.1
          | Sum.inr y, true => Sum.inr (Function.update y.1 z0 true)
        invFun := fun i ↦ match i with
          | Sum.inl y => (Sum.inl ⟨Function.update y z0 false, by simp⟩, y z0)
          | Sum.inr y => (Sum.inr ⟨Function.update y z0 false, by simp⟩, y z0)
        left_inv := fun ⟨k, b⟩ ↦ by
          rcases k with ⟨y, hy⟩ | ⟨y, hy⟩
          · cases b
            · refine Prod.ext (congrArg Sum.inl (Subtype.ext (funext fun j ↦ ?_))) (by simp [hy])
              by_cases hj : j = z0
              · subst hj; simp [hy]
              · simp [Function.update_of_ne hj]
            · refine Prod.ext (congrArg Sum.inl (Subtype.ext (funext fun j ↦ ?_))) (by simp)
              by_cases hj : j = z0
              · subst hj; simp [hy]
              · simp [Function.update_of_ne hj]
          · cases b
            · refine Prod.ext (congrArg Sum.inr (Subtype.ext (funext fun j ↦ ?_))) (by simp [hy])
              by_cases hj : j = z0
              · subst hj; simp [hy]
              · simp [Function.update_of_ne hj]
            · refine Prod.ext (congrArg Sum.inr (Subtype.ext (funext fun j ↦ ?_))) (by simp)
              by_cases hj : j = z0
              · subst hj; simp [hy]
              · simp [Function.update_of_ne hj]
        right_inv := fun i ↦ by
          rcases i with y | y <;> cases hy : y z0 <;>
            (dsimp only; rw [hy]; dsimp only
             apply congrArg; funext j; by_cases hj : j = z0
             · subst hj; simp [hy]
             · simp [Function.update_of_ne hj]) }
    have hcard_κ : Fintype.card κ = 2 ^ n := by
      have h2 : 2 * Fintype.card κ = 2 * 2 ^ n := by
        have hc := Fintype.card_congr ePair
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_fun,
          Fintype.card_fin, ι] at hc
        omega
      omega
    have hQ_pair (x : ι → ℝ) :
        pauliZ0Quad hn (WithLp.toLp 2 x) =
          ∑ k : κ, (x (ePair (k, false)) ^ 2 - x (ePair (k, true)) ^ 2) := by
      dsimp only [pauliZ0Quad]
      have hsum_sum :
          (∑ y : Fin n → Bool,
              (if y z0 then (-1 : ℝ) else 1) * (x (Sum.inl y) ^ 2 + x (Sum.inr y) ^ 2)) =
            ∑ i : ι,
              (match i with
               | Sum.inl y => if y z0 then (-1 : ℝ) else 1
               | Sum.inr y => if y z0 then (-1 : ℝ) else 1) * x i ^ 2 := by
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hsum_sum, ← ePair.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.sum_bool, add_comm]
      rcases k with ⟨y, hy⟩ | ⟨y, hy⟩ <;>
        simp [ePair, hy] <;> ring
    have hQ6_exp (x : ι → ℝ) :
        pauliZ0Quad hn (WithLp.toLp 2 x) ^ 6 =
          ∑ f : Fin 6 → κ,
            ∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2) := by
      rw [hQ_pair, Fintype.sum_pow]
    have hterm_int (f : Fin 6 → κ) :
        Integrable
          (fun x : ι → ℝ ↦ ∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2))
          μ := by
      have hdom : ∀ x : ι → ℝ,
          ‖∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)‖ ≤
            ∑ b : Fin 6 → Bool, ∏ r : Fin 6, x (ePair (f r, b r)) ^ 2 := fun x ↦ by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        calc ∏ r : Fin 6, |x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2|
            ≤ ∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 + x (ePair (f r, true)) ^ 2) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_
              rw [abs_le]
              constructor <;> nlinarith [sq_nonneg (x (ePair (f r, false))),
                sq_nonneg (x (ePair (f r, true)))]
          _ = ∏ r : Fin 6, ∑ b : Bool, x (ePair (f r, b)) ^ 2 := by
              refine Finset.prod_congr rfl fun r _ ↦ by rw [Fintype.sum_bool, add_comm]
          _ = ∑ b : Fin 6 → Bool, ∏ r : Fin 6, x (ePair (f r, b r)) ^ 2 := Fintype.prod_sum _
      have hint_dom : Integrable
          (fun x : ι → ℝ ↦ ∑ b : Fin 6 → Bool, ∏ r : Fin 6, x (ePair (f r, b r)) ^ 2) μ :=
        MeasureTheory.integrable_finsetSum _ fun b _ ↦
          integrable_fin6_prod_sq (fun r ↦ ePair (f r, b r))
      have hcont_t : Continuous (fun x : ι → ℝ ↦
          ∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) :=
        continuous_finsetProd _ fun r _ ↦
          ((continuous_apply _).pow 2).sub ((continuous_apply _).pow 2)
      exact hint_dom.mono' hcont_t.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
    have hodd_zero (f : Fin 6 → κ) (k₀ : κ)
        (hodd : Odd (Finset.univ.filter fun r : Fin 6 ↦ f r = k₀).card) :
        (∫ x : ι → ℝ,
            (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) ∂μ) = 0 := by
      let i0 : ι := ePair (k₀, false)
      let i1 : ι := ePair (k₀, true)
      have hi01 : i0 ≠ i1 := fun h ↦ by
        have := congrArg Prod.snd (ePair.injective h); simp at this
      let sw : Equiv.Perm ι := Equiv.swap i0 i1
      let Φ : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) sw
      have hmp : MeasurePreserving Φ μ μ :=
        MeasureTheory.measurePreserving_piCongrLeft (μ := fun _ : ι ↦ gaussianReal 0 1) sw
      have hΦ_eval (x : ι → ℝ) (i : ι) : Φ x i = x (sw i) := by
        dsimp only [Φ]
        have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι ↦ ℝ) sw x (sw i)
        simpa [sw] using h
      have hneg (x : ι → ℝ) :
          (∏ r : Fin 6, ((Φ x) (ePair (f r, false)) ^ 2 - (Φ x) (ePair (f r, true)) ^ 2)) =
            -(∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) := by
        have hfac (r : Fin 6) :
            ((Φ x) (ePair (f r, false)) ^ 2 - (Φ x) (ePair (f r, true)) ^ 2) =
              (if f r = k₀ then (-1 : ℝ) else 1) *
                (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2) := by
          rw [hΦ_eval, hΦ_eval]
          by_cases hr : f r = k₀
          · subst hr
            simp only [↓reduceIte, sw, i0, i1, Equiv.swap_apply_left, Equiv.swap_apply_right]
            ring
          · have hnf : ePair (f r, false) ≠ i0 ∧ ePair (f r, false) ≠ i1 :=
              ⟨fun h ↦ hr (congrArg Prod.fst (ePair.injective h)),
               fun h ↦ hr (congrArg Prod.fst (ePair.injective h))⟩
            have hnt : ePair (f r, true) ≠ i0 ∧ ePair (f r, true) ≠ i1 :=
              ⟨fun h ↦ hr (congrArg Prod.fst (ePair.injective h)),
               fun h ↦ hr (congrArg Prod.fst (ePair.injective h))⟩
            simp only [ite_eq_right hr, one_mul, sw, Equiv.swap_apply_of_ne_of_ne hnf.1 hnf.2,
              Equiv.swap_apply_of_ne_of_ne hnt.1 hnt.2]
        simp_rw [hfac, Finset.prod_mul_distrib]
        have hsgn : (∏ r : Fin 6, if f r = k₀ then (-1 : ℝ) else 1) = -1 := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
            Odd.neg_one_pow hodd]
        rw [hsgn, neg_one_mul]
      have heq :
          (∫ x : ι → ℝ,
              (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) ∂μ) =
            -(∫ x : ι → ℝ,
              (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) ∂μ) := by
        calc (∫ x, (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) ∂μ)
            = ∫ x, (∏ r : Fin 6, ((Φ x) (ePair (f r, false)) ^ 2 -
                (Φ x) (ePair (f r, true)) ^ 2)) ∂μ := (hmp.integral_comp' _).symm
          _ = ∫ x, -(∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) ∂μ :=
              MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hneg)
          _ = -(∫ x, (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 -
                x (ePair (f r, true)) ^ 2)) ∂μ) := MeasureTheory.integral_neg _
      linarith
    have heven_le (f : Fin 6 → κ) :
        (∫ x : ι → ℝ,
            (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) ∂μ) ≤
          64 * (12 : ℝ) ^ 6 := by
      have hpt : ∀ x : ι → ℝ,
          (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) ≤
            ∑ b : Fin 6 → Bool, ∏ r : Fin 6, x (ePair (f r, b r)) ^ 2 := fun x ↦ by
        calc (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2))
            ≤ |∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)| :=
              le_abs_self _
          _ = ∏ r : Fin 6, |x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2| :=
              Finset.abs_prod _ _
          _ ≤ ∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 + x (ePair (f r, true)) ^ 2) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_
              rw [abs_le]
              constructor <;> nlinarith [sq_nonneg (x (ePair (f r, false))),
                sq_nonneg (x (ePair (f r, true)))]
          _ = ∏ r : Fin 6, ∑ b : Bool, x (ePair (f r, b)) ^ 2 :=
              Finset.prod_congr rfl fun r _ ↦ by rw [Fintype.sum_bool, add_comm]
          _ = ∑ b : Fin 6 → Bool, ∏ r : Fin 6, x (ePair (f r, b r)) ^ 2 := Fintype.prod_sum _
      have hint_dom : Integrable
          (fun x : ι → ℝ ↦ ∑ b : Fin 6 → Bool, ∏ r : Fin 6, x (ePair (f r, b r)) ^ 2) μ :=
        MeasureTheory.integrable_finsetSum _ fun b _ ↦
          integrable_fin6_prod_sq (fun r ↦ ePair (f r, b r))
      calc (∫ x, (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) ∂μ)
          ≤ ∫ x, (∑ b : Fin 6 → Bool, ∏ r : Fin 6, x (ePair (f r, b r)) ^ 2) ∂μ :=
            MeasureTheory.integral_mono (hterm_int f) hint_dom hpt
        _ = ∑ b : Fin 6 → Bool, ∫ x, (∏ r : Fin 6, x (ePair (f r, b r)) ^ 2) ∂μ :=
            MeasureTheory.integral_finsetSum _ fun b _ ↦
              integrable_fin6_prod_sq (fun r ↦ ePair (f r, b r))
        _ ≤ ∑ _b : Fin 6 → Bool, (12 : ℝ) ^ 6 :=
            Finset.sum_le_sum fun b _ ↦ (integral_fin6_prod_sq_bounds _).2
        _ = 64 * (12 : ℝ) ^ 6 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul]
            norm_num
    simp_rw [hQ6_exp]
    rw [MeasureTheory.integral_finsetSum _ fun f _ ↦ hterm_int f]
    have hsplit_le :
        (∑ f : Fin 6 → κ, ∫ x,
            (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) ∂μ) ≤
          ∑ f ∈ Finset.univ.filter (fun f : Fin 6 → κ ↦ (Finset.univ.image f).card ≤ 3),
            (64 * (12 : ℝ) ^ 6) := by
      have hterm_le (f : Fin 6 → κ) :
          (∫ x, (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) ∂μ) ≤
            if (Finset.univ.image f).card ≤ 3 then 64 * (12 : ℝ) ^ 6 else 0 := by
        by_cases himg : (Finset.univ.image f).card ≤ 3
        · rw [ite_eq_left himg]; exact heven_le f
        · rw [ite_eq_right himg]
          have hodd_ex : ∃ k₀ : κ, Odd (Finset.univ.filter fun r : Fin 6 ↦ f r = k₀).card := by
            by_contra hall
            push Not at hall
            have heven_all : ∀ k ∈ Finset.univ.image f,
                2 ≤ (Finset.univ.filter fun r : Fin 6 ↦ f r = k).card := by
              intro k hk
              have hne : (Finset.univ.filter fun r : Fin 6 ↦ f r = k).Nonempty := by
                rcases Finset.mem_image.mp hk with ⟨r, _, rfl⟩
                exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
              have hpos : 0 < (Finset.univ.filter fun r : Fin 6 ↦ f r = k).card :=
                Finset.card_pos.mpr hne
              have hev : Even (Finset.univ.filter fun r : Fin 6 ↦ f r = k).card := hall k
              rcases hev with ⟨m, hm⟩
              omega
            have hsum_card :
                ∑ k ∈ Finset.univ.image f,
                  (Finset.univ.filter fun r : Fin 6 ↦ f r = k).card = 6 := by
              have h := Finset.card_eq_sum_card_fiberwise
                (s := (Finset.univ : Finset (Fin 6))) (t := Finset.univ.image f) (f := f)
                (fun r hr ↦ Finset.mem_image_of_mem f hr)
              simpa using h.symm
            have h2c : 2 * (Finset.univ.image f).card ≤ 6 := by
              calc 2 * (Finset.univ.image f).card
                  = ∑ _k ∈ Finset.univ.image f, 2 := by simp [mul_comm]
                _ ≤ ∑ k ∈ Finset.univ.image f,
                      (Finset.univ.filter fun r : Fin 6 ↦ f r = k).card :=
                    Finset.sum_le_sum heven_all
                _ = 6 := hsum_card
            omega
          rcases hodd_ex with ⟨k₀, hk₀⟩
          rw [hodd_zero f k₀ hk₀]
      calc (∑ f : Fin 6 → κ, ∫ x,
              (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) ∂μ)
          ≤ ∑ f : Fin 6 → κ, if (Finset.univ.image f).card ≤ 3 then 64 * (12 : ℝ) ^ 6 else 0 :=
            Finset.sum_le_sum fun f _ ↦ hterm_le f
        _ = ∑ f ∈ Finset.univ.filter (fun f : Fin 6 → κ ↦ (Finset.univ.image f).card ≤ 3),
              (64 * (12 : ℝ) ^ 6) := by
            rw [Finset.sum_filter]
    calc (∑ f : Fin 6 → κ, ∫ x,
            (∏ r : Fin 6, (x (ePair (f r, false)) ^ 2 - x (ePair (f r, true)) ^ 2)) ∂μ)
        ≤ ∑ _f ∈ Finset.univ.filter (fun f : Fin 6 → κ ↦ (Finset.univ.image f).card ≤ 3),
            (64 * (12 : ℝ) ^ 6) := hsplit_le
      _ = ((Finset.univ.filter (fun f : Fin 6 → κ ↦ (Finset.univ.image f).card ≤ 3)).card : ℝ) *
            (64 * (12 : ℝ) ^ 6) := by simp
      _ ≤ (729 * (Fintype.card κ : ℝ) ^ 3) * (64 * (12 : ℝ) ^ 6) := by
            have hc : ((Finset.univ.filter fun f : Fin 6 → κ ↦
                (Finset.univ.image f).card ≤ 3).card : ℝ) ≤ 729 * (Fintype.card κ : ℝ) ^ 3 := by
              exact_mod_cast card_fin6_image_le_three (κ := κ)
            exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 729 * 64 * (12 : ℝ) ^ 6 * ((2 : ℝ) ^ n) ^ 3 := by
            rw [hcard_κ]; push_cast; ring
  -- Step 4: Divide numerator by denominator.
  have hdenom_pos : (0 : ℝ) < ∫ g : E, ‖g‖ ^ 12 ∂stdGaussian E :=
    lt_of_lt_of_le (by positivity) hdenom
  have hZ0_nn :
      0 ≤ ∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp (pauliZ0 hn) ψ.1 ^ 6 ∂haarQubits n :=
    MeasureTheory.integral_nonneg fun ψ ↦ by positivity
  have hmul_le :
      (∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp (pauliZ0 hn) ψ.1 ^ 6 ∂haarQubits n) *
        (64 * ((2 : ℝ) ^ n) ^ 6) ≤ 729 * 64 * (12 : ℝ) ^ 6 * ((2 : ℝ) ^ n) ^ 3 := by
    calc (∫ ψ, pauliExp (pauliZ0 hn) ψ.1 ^ 6 ∂haarQubits n) * (64 * ((2 : ℝ) ^ n) ^ 6)
        ≤ (∫ ψ, pauliExp (pauliZ0 hn) ψ.1 ^ 6 ∂haarQubits n) *
            (∫ g : E, ‖g‖ ^ 12 ∂stdGaussian E) :=
          mul_le_mul_of_nonneg_left hdenom hZ0_nn
      _ = ∫ g : E, pauliZ0Quad hn g ^ 6 ∂stdGaussian E := hfac_int.symm
      _ ≤ 729 * 64 * (12 : ℝ) ^ 6 * ((2 : ℝ) ^ n) ^ 3 := hnum
  have hden2_pos : (0 : ℝ) < 64 * ((2 : ℝ) ^ n) ^ 6 := by positivity
  have hdiv :
      (∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp (pauliZ0 hn) ψ.1 ^ 6 ∂haarQubits n) ≤
        (729 * 64 * (12 : ℝ) ^ 6 * ((2 : ℝ) ^ n) ^ 3) / (64 * ((2 : ℝ) ^ n) ^ 6) :=
    (le_div_iff₀ hden2_pos).mpr hmul_le
  refine hdiv.trans_eq ?_
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [mul_comm 3 n, pow_mul]
  field_simp [h2n]

/-- Haar-random expectation upper bound on the sixth-moment Pauli bias:
`𝔼_{ψ ~ haarQubits n}[pauliBias ψ] ≤ (729 * 12^6 + 1) / 2^n` for every `n ≥ 1`. -/
theorem integral_pauliBias_haarQubits_le {n : ℕ} (hn : 1 ≤ n) :
    (∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliBias ψ.1 ∂haarQubits n) ≤
      (729 * (12 : ℝ) ^ 6 + 1) / (2 : ℝ) ^ n := by
  have : IsProbabilityMeasure (haarQubits n) := isProbabilityMeasure_haarQubits n
  have hint_a (a : (Fin n → Bool) × (Fin n → Bool)) :
      Integrable (fun ψ : Metric.sphere (0 : Qubits n) 1 ↦ pauliExp a ψ.1 ^ 6) (haarQubits n) := by
    have hcont : Continuous (fun ψ : Metric.sphere (0 : Qubits n) 1 ↦ pauliExp a ψ.1 ^ 6) :=
      ((continuous_pauliExp a).comp continuous_subtype_val).pow 6
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbias_int :
      (∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliBias ψ.1 ∂haarQubits n) =
        ((2 : ℝ) ^ n)⁻¹ *
          ∑ a : (Fin n → Bool) × (Fin n → Bool),
            ∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp a ψ.1 ^ 6 ∂haarQubits n := by
    simp_rw [pauliBias_eq]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun a _ ↦ hint_a a]
  rw [hbias_int]
  let a0 : (Fin n → Bool) × (Fin n → Bool) := (fun _ ↦ false, fun _ ↦ false)
  have ha0 : (∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp a0 ψ.1 ^ 6 ∂haarQubits n) = 1 := by
    have hpt (ψ : Metric.sphere (0 : Qubits n) 1) : pauliExp a0 ψ.1 = 1 := by
      have hI : pauliOp a0 = 1 := by
        apply Subtype.ext
        ext u y
        change (pauliOp a0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) u y =
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) u y
        rw [pauliOp_coe, pauliMat_apply, Matrix.one_apply]
        simp only [a0, Bool.xor_false, pauliBitPhase_eq, Finset.prod_const_one]
      have hψ1 : ‖ψ.1‖ = 1 := by simp
      have hC : (pauliExp a0 ψ.1 : ℂ) = 1 := by
        rw [← inner_pauliOp_eq_ofReal, hI, unitaryEquiv_one, inner_self_eq_norm_sq_to_K, hψ1]
        simp
      have hre := congrArg Complex.re hC
      simpa using hre
    simp_rw [hpt, one_pow]
    simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), ha0]
  have hrest :
      (∑ a ∈ Finset.univ.erase a0,
          ∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp a ψ.1 ^ 6 ∂haarQubits n) ≤
        (4 : ℝ) ^ n * ((729 * (12 : ℝ) ^ 6) / (2 : ℝ) ^ (3 * n)) := by
    have hterm (a : (Fin n → Bool) × (Fin n → Bool)) (ha : a ∈ Finset.univ.erase a0) :
        (∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp a ψ.1 ^ 6 ∂haarQubits n) ≤
          (729 * (12 : ℝ) ^ 6) / (2 : ℝ) ^ (3 * n) := by
      rw [integral_pauliExp_pow_six_eq_Z0 hn (Finset.ne_of_mem_erase ha)]
      exact integral_pauliExp_Z0_pow_six_le hn
    calc ∑ a ∈ Finset.univ.erase a0,
            ∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp a ψ.1 ^ 6 ∂haarQubits n
        ≤ ∑ _a ∈ Finset.univ.erase a0, (729 * (12 : ℝ) ^ 6) / (2 : ℝ) ^ (3 * n) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ _a : (Fin n → Bool) × (Fin n → Bool), (729 * (12 : ℝ) ^ 6) / (2 : ℝ) ^ (3 * n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ ↦ by positivity)
      _ = (4 : ℝ) ^ n * ((729 * (12 : ℝ) ^ 6) / (2 : ℝ) ^ (3 * n)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          have h4 : (4 : ℝ) = 2 * 2 := by norm_num
          rw [h4, mul_pow]
          push_cast; ring
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h4n_le : (4 : ℝ) ^ n * ((729 * (12 : ℝ) ^ 6) / (2 : ℝ) ^ (3 * n)) ≤ 729 * (12 : ℝ) ^ 6 := by
    have h1 : (4 : ℝ) ^ n / (2 : ℝ) ^ (3 * n) = ((2 : ℝ) ^ n)⁻¹ := by
      have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
        rw [pow_mul]; norm_num
      rw [h4, show 3 * n = 2 * n + n by omega, pow_add]
      field_simp [h2n]
    have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    calc (4 : ℝ) ^ n * ((729 * (12 : ℝ) ^ 6) / (2 : ℝ) ^ (3 * n))
        = (729 * (12 : ℝ) ^ 6) * ((4 : ℝ) ^ n / (2 : ℝ) ^ (3 * n)) := by ring
      _ = (729 * (12 : ℝ) ^ 6) * ((2 : ℝ) ^ n)⁻¹ := by rw [h1]
      _ ≤ (729 * (12 : ℝ) ^ 6) * 1 := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 729 * (12 : ℝ) ^ 6 := mul_one _
  calc ((2 : ℝ) ^ n)⁻¹ *
          (1 + ∑ a ∈ Finset.univ.erase a0,
            ∫ ψ : Metric.sphere (0 : Qubits n) 1, pauliExp a ψ.1 ^ 6 ∂haarQubits n)
      ≤ ((2 : ℝ) ^ n)⁻¹ * (1 + 729 * (12 : ℝ) ^ 6) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (729 * (12 : ℝ) ^ 6 + 1) / (2 : ℝ) ^ n := by ring


end Papers.arxiv_2503_04101

end
