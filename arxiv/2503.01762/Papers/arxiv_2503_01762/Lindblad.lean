module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Nzongani, Andrea Simonetto, Giuseppe Di
   Molfetta, "Non-unitary enhanced transfer efficiency in quantum walk search on complex
   networks", arXiv:2503.01762, https://arxiv.org/abs/2503.01762. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01762.Walks

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# GKSL / Lindblad Semigroups and Diagonal Rate Equations (arXiv:2503.01762)

This module proves the open-system master equation foundations from Section II.A.3
(`main.tex:108-120`, Eq. 4) and Section III.A.1 (`main.tex:148-161`, Eqs. 8–9) of
`arXiv:2503.01762`:

1. **GKSL algebra**: trace annihilation, Hermiticity preservation, GKSL reduction of the
   weighted QSW generator $(1 - \omega)\mathcal{U}_H + \omega\mathcal{D}_L$ for $\omega \ge 0$,
   and exact $\omega = 0$ (CTQW) and $\omega = 1$ (CTRW) endpoints.
2. **GKSL semigroup theory**: semigroup composition, entrywise ODE satisfaction and uniqueness,
   trace and Hermiticity preservation, unitary conjugation for $\mathcal{U}_H$, positivity
   preservation for all $t \ge 0$ via the Lie–Trotter product formula, and density-matrix
   preservation (`Cslib.Quantum.IsDensityMatrix`).
3. **Diagonal rate equations**: closed classical master equation on diagonal populations for
   single-transition jump operators $c_{ij}|i\rangle\langle j|$, recovering the exact graph
   Laplacian CTRW (`main.tex:119`) and proving identical diagonal cancellation of the $(m, m)$
   discrepancy in the SQWS jump operators $\mathcal{L}_{ij} = -\hat{L}_{ij}|i\rangle\langle j|$
   (`main.tex:161`).
-/

public section

namespace Papers.arxiv_2503_01762

open Matrix Finset Filter Topology
open scoped ComplexOrder

/-! ### 1. GKSL / Lindblad Algebraic Identities -/

section GKSLAlgebra

variable {ι α : Type*} [Fintype ι]

/-- The unitary superoperator $\mathcal{U}_H[\rho] = -i[H, \rho]$ is traceless. -/
theorem trace_unitarySuperop (H ρ : Matrix ι ι ℂ) :
    (unitarySuperop H ρ).trace = 0 := by
  rw [unitarySuperop_apply, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H ρ,
    sub_self, smul_zero]

/-- Each Lindblad dissipator term is traceless. -/
theorem trace_lindbladTerm (L ρ : Matrix ι ι ℂ) :
    (lindbladTerm L ρ).trace = 0 := by
  rw [lindbladTerm_apply, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_mul_cycle L ρ Lᴴ, Matrix.trace_mul_comm ρ (Lᴴ * L), smul_eq_mul]
  ring

/-- The summed dissipator $\mathcal{D}_{\mathcal{L}}$ is traceless. -/
theorem trace_dissipatorSuperop [Fintype α] (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (dissipatorSuperop L ρ).trace = 0 := by
  rw [dissipatorSuperop_apply, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun a _ ↦ trace_lindbladTerm (L a) ρ

/-- Every GKSL generator is traceless. -/
theorem trace_gkslGenerator [Fintype α] (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) :
    (gkslGenerator H L ρ).trace = 0 := by
  rw [gkslGenerator_apply, Matrix.trace_add, trace_unitarySuperop, trace_dissipatorSuperop,
    add_zero]

/-- For Hermitian $H$, $\mathcal{U}_H$ commutes with conjugate transpose. -/
theorem conjTranspose_unitarySuperop {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ρ : Matrix ι ι ℂ) :
    (unitarySuperop H ρ)ᴴ = unitarySuperop H ρᴴ := by
  rw [unitarySuperop_apply, unitarySuperop_apply, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq]
  ext i j
  simp
  ring

/-- Each Lindblad term commutes with conjugate transpose. -/
theorem conjTranspose_lindbladTerm (L ρ : Matrix ι ι ℂ) :
    (lindbladTerm L ρ)ᴴ = lindbladTerm L ρᴴ := by
  have hLL : (Lᴴ * L)ᴴ = Lᴴ * L := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  rw [lindbladTerm_apply, lindbladTerm_apply, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_add, h2, Matrix.mul_assoc L ρᴴ Lᴴ]
  rw [Matrix.conjTranspose_mul (Lᴴ * L) ρ, Matrix.conjTranspose_mul ρ (Lᴴ * L), hLL,
    add_comm (ρᴴ * (Lᴴ * L))]

/-- Every GKSL generator with Hermitian $H$ commutes with conjugate transpose. -/
theorem conjTranspose_gkslGenerator [Fintype α] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (gkslGenerator H L ρ)ᴴ = gkslGenerator H L ρᴴ := by
  rw [gkslGenerator_apply, gkslGenerator_apply, Matrix.conjTranspose_add,
    conjTranspose_unitarySuperop hH, dissipatorSuperop_apply, dissipatorSuperop_apply,
    Matrix.conjTranspose_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ conjTranspose_lindbladTerm (L a) ρ

/-- For $\omega \ge 0$, the weighted QSW generator $(1 - \omega)\mathcal{U}_H + \omega\mathcal{D}_L$
equals the standard GKSL generator with Hamiltonian $(1-\omega)H$ and jump operators
$\sqrt{\omega} L_a$ (`main.tex:114-115`, Eq. 4). -/
theorem qswGenerator_eq_gkslGenerator [Fintype α] (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ)
    {ω : ℝ} (hω : 0 ≤ ω) :
    qswGenerator H L ω =
      gkslGenerator (((1 - ω : ℝ) : ℂ) • H) (fun a ↦ ((Real.sqrt ω : ℝ) : ℂ) • L a) := by
  ext ρ i j
  rw [qswGenerator_apply, gkslGenerator_apply, unitarySuperop_apply, unitarySuperop_apply,
    dissipatorSuperop_apply, dissipatorSuperop_apply]
  have hU : ((1 - ω : ℝ) : ℂ) • (-Complex.I) • (H * ρ - ρ * H) =
      (-Complex.I) • (((1 - ω : ℝ) : ℂ) • H * ρ - ρ * (((1 - ω : ℝ) : ℂ) • H)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    rw [smul_comm]
  have hD : (ω : ℂ) • ∑ a : α, lindbladTerm (L a) ρ =
      ∑ a : α, lindbladTerm (((Real.sqrt ω : ℝ) : ℂ) • L a) ρ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsq : ((Real.sqrt ω : ℝ) : ℂ) * ((Real.sqrt ω : ℝ) : ℂ) = (ω : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hω]
    simp only [lindbladTerm_apply, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, smul_add, smul_sub]
    rw [mul_comm (ω : ℂ) ((2 : ℂ)⁻¹)]
  rw [hU, hD]

/-- At $\omega = 0$, the QSW generator reduces to purely coherent CTQW evolution
(`main.tex:119`). -/
theorem qswGenerator_zero [Fintype α] (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    qswGenerator H L 0 = unitarySuperop H := by
  ext ρ i j
  simp [qswGenerator_apply]

/-- At $\omega = 1$, the QSW generator reduces to purely incoherent Lindblad dissipation
(`main.tex:119`). -/
theorem qswGenerator_one [Fintype α] (H : Matrix ι ι ℂ) (L : α → Matrix ι ι ℂ) :
    qswGenerator H L 1 = dissipatorSuperop L := by
  ext ρ i j
  simp [qswGenerator_apply]

end GKSLAlgebra

/-! ### 2. GKSL Semigroup Theory and Positivity Preservation -/

section GKSLSemigroup

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- At $t = 0$, the Lindblad semigroup is the identity map. -/
@[simp]
theorem lindbladSemigroup_zero (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    lindbladSemigroup K 0 ρ = ρ := by
  apply (liouvilleEquiv ι).injective
  simp [liouvilleEquiv_lindbladSemigroup, NormedSpace.exp_zero]

/-- Semigroup composition law $e^{(s+t)K}(\rho) = e^{s K}(e^{t K}(\rho))$. -/
theorem lindbladSemigroup_add (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (s t : ℝ) (ρ : Matrix ι ι ℂ) :
    lindbladSemigroup K (s + t) ρ = lindbladSemigroup K s (lindbladSemigroup K t ρ) := by
  apply (liouvilleEquiv ι).injective
  simp only [liouvilleEquiv_lindbladSemigroup, Complex.ofReal_add]
  rw [exp_add_smul_matrix, Matrix.mulVec_mulVec]

/-- The semigroup $t \mapsto e^{t K}(\rho)$ satisfies the master equation
$\frac{d}{dt} \rho(t) = K(\rho(t))$ entrywise. -/
theorem hasDerivAt_lindbladSemigroup_apply (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s : ℝ ↦ lindbladSemigroup K s ρ i j)
      (K (lindbladSemigroup K t ρ) i j) t := by
  have hfun : (fun s : ℝ ↦ lindbladSemigroup K s ρ i j) =
      fun s : ℝ ↦ ∑ q : ι × ι,
        NormedSpace.exp ((s : ℂ) • superopMatrix K) (i, j) q * liouvilleEquiv ι ρ q := by
    ext s
    have h := congrFun (liouvilleEquiv_lindbladSemigroup K s ρ) (i, j)
    simpa [mulVec, dotProduct] using h
  rw [hfun]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun q _ ↦
    (hasDerivAt_exp_ofReal_smul_matrix' (superopMatrix K) t (i, j) q).mul_const
      (liouvilleEquiv ι ρ q)
  have h1 := congrFun (superopMatrix_mulVec K (lindbladSemigroup K t ρ)) (i, j)
  rw [liouvilleEquiv_lindbladSemigroup, Matrix.mulVec_mulVec] at h1
  have hrhs : ∑ q : ι × ι,
      (superopMatrix K * NormedSpace.exp ((t : ℂ) • superopMatrix K)) (i, j) q *
        liouvilleEquiv ι ρ q = K (lindbladSemigroup K t ρ) i j := by
    simpa [mulVec, dotProduct] using h1
  rwa [hrhs] at hsum

/-- Continuity of the trajectory $t \mapsto e^{t K}(\rho)$. -/
theorem continuous_lindbladSemigroup (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    Continuous (fun t : ℝ ↦ lindbladSemigroup K t ρ) :=
  continuous_matrix fun i j ↦
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_lindbladSemigroup_apply K ρ t i j).continuousAt

/-- Uniqueness of solutions to the linear master equation $\dot{\sigma}(t) = K(\sigma(t))$. -/
theorem lindbladSemigroup_eq_of_hasDerivAt (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (σ : ℝ → Matrix ι ι ℂ)
    (hderiv : ∀ t i j, HasDerivAt (fun s ↦ σ s i j) (K (σ t) i j) t) (t : ℝ) :
    σ t = lindbladSemigroup K t (σ 0) := by
  have hvec := vec_ode_unique_C (superopMatrix K) (fun s ↦ liouvilleEquiv ι (σ s))
    (fun s ⟨i, j⟩ ↦ by
      have hm := congrFun (superopMatrix_mulVec K (σ s)) (i, j)
      simpa only [hm, liouvilleEquiv_apply] using hderiv s i j) t
  apply (liouvilleEquiv ι).injective
  simpa [liouvilleEquiv_lindbladSemigroup] using hvec

/-- Any state in $\ker K$ is stationary under $e^{t K}$ for all $t \in \mathbb{R}$. -/
theorem lindbladSemigroup_eq_of_map_eq_zero {K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    {ρ : Matrix ι ι ℂ} (hK : K ρ = 0) (t : ℝ) :
    lindbladSemigroup K t ρ = ρ := by
  symm
  exact lindbladSemigroup_eq_of_hasDerivAt K (fun _ ↦ ρ)
    (fun s i j ↦ by simpa [hK] using hasDerivAt_const s (ρ i j)) t

/-- Any traceless superoperator $K$ generates a trace-preserving semigroup. -/
theorem trace_lindbladSemigroup_of_trace_zero {K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (htr : ∀ X, (K X).trace = 0) (t : ℝ) (ρ : Matrix ι ι ℂ) :
    (lindbladSemigroup K t ρ).trace = ρ.trace := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ (lindbladSemigroup K u ρ).trace) 0 s := by
    intro s
    have hfun : (fun u : ℝ ↦ (lindbladSemigroup K u ρ).trace) =
        fun u : ℝ ↦ ∑ i : ι, lindbladSemigroup K u ρ i i := by
      ext u; rfl
    rw [hfun]
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      hasDerivAt_lindbladSemigroup_apply K ρ s i i
    have htr' : ∑ i : ι, K (lindbladSemigroup K s ρ) i i = 0 := htr (lindbladSemigroup K s ρ)
    rwa [htr'] at hs
  have hc := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  simpa [lindbladSemigroup_zero] using hc

/-- Any Hermiticity-preserving generator $K$ generates a Hermiticity-preserving semigroup. -/
theorem isHermitian_lindbladSemigroup_of_conjTranspose {K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hK : ∀ X, (K X)ᴴ = K Xᴴ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (t : ℝ) :
    (lindbladSemigroup K t ρ).IsHermitian := by
  have hσ : ∀ s i j,
      HasDerivAt (fun u : ℝ ↦ (lindbladSemigroup K u ρ)ᴴ i j)
        (K (lindbladSemigroup K s ρ)ᴴ i j) s := by
    intro s i j
    have hconj := hasDerivAt_star_C (hasDerivAt_lindbladSemigroup_apply K ρ s j i)
    have hstar_eq : star (K (lindbladSemigroup K s ρ) j i) =
        K (lindbladSemigroup K s ρ)ᴴ i j := by
      have := congrFun (congrFun (hK (lindbladSemigroup K s ρ)) i) j
      simpa [conjTranspose_apply] using this
    simpa [conjTranspose_apply, hstar_eq] using hconj
  have heq := lindbladSemigroup_eq_of_hasDerivAt K (fun s ↦ (lindbladSemigroup K s ρ)ᴴ) hσ t
  rw [Matrix.IsHermitian]
  simpa [lindbladSemigroup_zero, hρ.eq] using heq

private def driftSuperop (B : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := B * X + X * Bᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by simp [smul_add]

/-- For any matrix $B$, the semigroup of $\rho \mapsto B \rho + \rho B^\dagger$ is given explicitly
by $\rho \mapsto e^{t B} \rho (e^{t B})^\dagger$. -/
theorem lindbladSemigroup_drift_eq (B : Matrix ι ι ℂ) (t : ℝ) (ρ : Matrix ι ι ℂ) :
    lindbladSemigroup
      { toFun := fun X ↦ B * X + X * Bᴴ
        map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
        map_smul' := fun c X ↦ by simp [smul_add] } t ρ =
      NormedSpace.exp ((t : ℂ) • B) * ρ * (NormedSpace.exp ((t : ℂ) • B))ᴴ := by
  let A : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := driftSuperop B
  let σ : ℝ → Matrix ι ι ℂ := fun s ↦
    NormedSpace.exp ((s : ℂ) • B) * ρ * (NormedSpace.exp ((s : ℂ) • B))ᴴ
  have hderiv : ∀ s i j, HasDerivAt (fun u ↦ σ u i j) (A (σ s) i j) s := by
    intro s i j
    have hfun : (fun u : ℝ ↦ σ u i j) =
        fun u : ℝ ↦ ∑ a : ι, ∑ b : ι,
          NormedSpace.exp ((u : ℂ) • B) i a * ρ a b *
            star (NormedSpace.exp ((u : ℂ) • B) j b) := by
      ext u
      simp only [σ, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfun]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦
        ((hasDerivAt_exp_ofReal_smul_matrix' B s i a).mul_const (ρ a b)).mul
          (hasDerivAt_star_C (hasDerivAt_exp_ofReal_smul_matrix' B s j b))
    have h1 : (B * σ s) i j =
        ∑ a : ι, ∑ b : ι,
          (B * NormedSpace.exp ((s : ℂ) • B)) i a * ρ a b *
            star (NormedSpace.exp ((s : ℂ) • B) j b) := by
      have hassoc : B * σ s =
          (B * NormedSpace.exp ((s : ℂ) • B)) * ρ * (NormedSpace.exp ((s : ℂ) • B))ᴴ := by
        simp only [σ, Matrix.mul_assoc]
      rw [hassoc]
      simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have h2 : (σ s * Bᴴ) i j =
        ∑ a : ι, ∑ b : ι,
          NormedSpace.exp ((s : ℂ) • B) i a * ρ a b *
            star ((B * NormedSpace.exp ((s : ℂ) • B)) j b) := by
      have hmul : σ s * Bᴴ =
          NormedSpace.exp ((s : ℂ) • B) * ρ * (B * NormedSpace.exp ((s : ℂ) • B))ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [σ, Matrix.mul_assoc]
      rw [hmul]
      simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hrhs : ∑ a : ι, ∑ b : ι,
        ((B * NormedSpace.exp ((s : ℂ) • B)) i a * ρ a b *
            star (NormedSpace.exp ((s : ℂ) • B) j b) +
          NormedSpace.exp ((s : ℂ) • B) i a * ρ a b *
            star ((B * NormedSpace.exp ((s : ℂ) • B)) j b)) =
        A (σ s) i j := by
      change _ = (B * σ s + σ s * Bᴴ) i j
      rw [Matrix.add_apply, h1, h2]
      simp_rw [← Finset.sum_add_distrib]
    rwa [hrhs] at hsum
  have heq := lindbladSemigroup_eq_of_hasDerivAt A σ hderiv t
  simpa [A, driftSuperop, σ, NormedSpace.exp_zero] using heq.symm

/-- For Hermitian $H$, the semigroup generated by $\mathcal{U}_H[\rho] = -i[H, \rho]$ is unitary
conjugation $U(t) \rho U(t)^\dagger$ with $U(t) = e^{-itH}$ (`main.tex:119`). -/
theorem lindbladSemigroup_unitarySuperop_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (t : ℝ) (ρ : Matrix ι ι ℂ) :
    lindbladSemigroup (unitarySuperop H) t ρ =
      ctqwOperator H t * ρ * (ctqwOperator H t)ᴴ := by
  have hB : unitarySuperop H =
      { toFun := fun X ↦ ((-Complex.I) • H) * X + X * ((-Complex.I) • H)ᴴ
        map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
        map_smul' := fun c X ↦ by
          simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add] } := by
    ext X i j
    rw [unitarySuperop_apply]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_smul, hH.eq,
      Complex.star_def, map_neg, Complex.conj_I, neg_neg, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hB, lindbladSemigroup_drift_eq]
  have hsmul : (t : ℂ) • ((-Complex.I) • H) = (-(Complex.I * (t : ℂ))) • H := by
    rw [smul_smul]; ring_nf
  rw [ctqwOperator_eq, hsmul]

private lemma posSemidef_lindbladSemigroup_of_pos_preserving
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hΦ : ∀ X, X.PosSemidef → (Φ X).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (lindbladSemigroup Φ t ρ).PosSemidef := by
  have hiter : ∀ k : ℕ, ((Φ ^ k) ρ).PosSemidef := by
    intro k
    induction k with
    | zero => simpa using hρ
    | succ k ih =>
      rw [pow_succ']
      exact hΦ _ ih
  have hpow_mat : ∀ k : ℕ,
      (superopMatrix Φ ^ k) *ᵥ liouvilleEquiv ι ρ = liouvilleEquiv ι ((Φ ^ k) ρ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, superopMatrix_mulVec, pow_succ',
        mul_apply_eq_comp]
  have hlim_entry : ∀ i j : ι,
      Tendsto
        (fun N : ℕ ↦ (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ * t ^ k) • ((Φ ^ k) ρ)) i j)
        atTop (𝓝 (lindbladSemigroup Φ t ρ i j)) := by
    intro i j
    have hsum_q : ∀ q : ι × ι,
        HasSum
          (fun k : ℕ ↦
            (k.factorial⁻¹ : ℚ) • (((t : ℂ) • superopMatrix Φ) ^ k) (i, j) q *
              liouvilleEquiv ι ρ q)
          (NormedSpace.exp ((t : ℂ) • superopMatrix Φ) (i, j) q * liouvilleEquiv ι ρ q) :=
      fun q ↦ (Matrix.exp_series_hasSum_exp_apply ((t : ℂ) • superopMatrix Φ) (i, j) q).mul_right
        (liouvilleEquiv ι ρ q)
    have hsum_all := hasSum_sum (s := Finset.univ) fun q _ ↦ hsum_q q
    have hlim_raw := hsum_all.tendsto_sum_nat
    have heq : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ∑ q : ι × ι,
          (k.factorial⁻¹ : ℚ) • (((t : ℂ) • superopMatrix Φ) ^ k) (i, j) q *
            liouvilleEquiv ι ρ q =
          (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ * t ^ k) • ((Φ ^ k) ρ)) i j := by
      intro N
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : ∑ q : ι × ι,
          (k.factorial⁻¹ : ℚ) • (((t : ℂ) • superopMatrix Φ) ^ k) (i, j) q *
            liouvilleEquiv ι ρ q =
          (((k.factorial : ℝ)⁻¹ * t ^ k : ℝ) : ℂ) *
            ((superopMatrix Φ ^ k *ᵥ liouvilleEquiv ι ρ) (i, j)) := by
        rw [smul_pow, mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Matrix.smul_apply, smul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast,
          Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow]
        ring
      rw [hterm, hpow_mat k, liouvilleEquiv_apply, Matrix.smul_apply, Complex.real_smul]
    have htgt : ∑ q : ι × ι,
        NormedSpace.exp ((t : ℂ) • superopMatrix Φ) (i, j) q * liouvilleEquiv ι ρ q =
        lindbladSemigroup Φ t ρ i j := by
      have h := congrFun (liouvilleEquiv_lindbladSemigroup Φ t ρ) (i, j)
      simpa [mulVec, dotProduct] using h.symm
    simpa only [heq, htgt] using hlim_raw
  have hlim : Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ * t ^ k) • ((Φ ^ k) ρ))
      atTop (𝓝 (lindbladSemigroup Φ t ρ)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hlim_entry i j
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  refine Matrix.posSemidef_sum (Finset.range N) fun k _ ↦ ?_
  have hnonneg : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ * t ^ k := by positivity
  have hsmul : ((k.factorial : ℝ)⁻¹ * t ^ k) • ((Φ ^ k) ρ) =
      ((((k.factorial : ℝ)⁻¹ * t ^ k : ℝ) : ℂ) • ((Φ ^ k) ρ)) := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact (hiter k).smul (by exact_mod_cast hnonneg)

/-- **GKSL Positivity Preservation**: Every GKSL generator with Hermitian $H$ preserves positive
semidefiniteness for all $t \ge 0$ (`main.tex:111-118`, Eq. 4). -/
theorem posSemidef_lindbladSemigroup_gksl [Fintype α] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : α → Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (lindbladSemigroup (gkslGenerator H L) t ρ).PosSemidef := by
  let B : Matrix ι ι ℂ := (-Complex.I) • H - ((2 : ℂ)⁻¹) • ∑ a : α, (L a)ᴴ * L a
  let A : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := driftSuperop B
  let Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun X ↦ ∑ a : α, L a * X * (L a)ᴴ
      map_add' := fun X Y ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply] }
  have hsplit : gkslGenerator H L = A + Φ := by
    ext X i j
    have hBstar : Bᴴ = Complex.I • H - ((2 : ℂ)⁻¹) • ∑ a : α, (L a)ᴴ * L a := by
      simp only [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hH.eq,
        Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Complex.star_def, map_neg, Complex.conj_I, neg_neg, map_inv₀, map_ofNat]
    have hlin : (A + Φ) X = B * X + X * Bᴴ + ∑ a : α, L a * X * (L a)ᴴ := rfl
    rw [hlin, gkslGenerator_apply, unitarySuperop_apply, dissipatorSuperop_apply]
    simp only [lindbladTerm_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hfull : (-Complex.I) • (H * X - X * H) +
        (∑ a : α, L a * X * (L a)ᴴ -
          (2 : ℂ)⁻¹ • ((∑ a : α, (L a)ᴴ * L a) * X + X * ∑ a : α, (L a)ᴴ * L a)) =
        B * X + X * Bᴴ + ∑ a : α, L a * X * (L a)ᴴ := by
      rw [hBstar]
      simp only [B, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, smul_sub, neg_smul]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    rw [hfull]
  have hA_psd : ∀ s : ℝ, ∀ X : Matrix ι ι ℂ, X.PosSemidef →
      (lindbladSemigroup A s X).PosSemidef := by
    intro s X hX
    have heq := lindbladSemigroup_drift_eq B s X
    change lindbladSemigroup A s X =
      NormedSpace.exp ((s : ℂ) • B) * X * (NormedSpace.exp ((s : ℂ) • B))ᴴ at heq
    rw [heq]
    exact hX.mul_mul_conjTranspose_same (NormedSpace.exp ((s : ℂ) • B))
  have hΦ_psd : ∀ s : ℝ, 0 ≤ s → ∀ X : Matrix ι ι ℂ, X.PosSemidef →
      (lindbladSemigroup Φ s X).PosSemidef := by
    intro s hs X hX
    refine posSemidef_lindbladSemigroup_of_pos_preserving ?_ hs hX
    intro Y hY
    exact Matrix.posSemidef_sum Finset.univ fun a _ ↦ hY.mul_mul_conjTranspose_same (L a)
  have htrot := tendsto_lieTrotter_matrix ((t : ℂ) • superopMatrix A) ((t : ℂ) • superopMatrix Φ)
  have hsum_eq : (t : ℂ) • superopMatrix A + (t : ℂ) • superopMatrix Φ =
      (t : ℂ) • superopMatrix (gkslGenerator H L) := by
    rw [hsplit, superopMatrix_add, smul_add]
  rw [hsum_eq] at htrot
  have hcont : Continuous fun M : Matrix (ι × ι) (ι × ι) ℂ ↦
      (liouvilleEquiv ι).symm (M *ᵥ liouvilleEquiv ι ρ) :=
    continuous_matrix fun i j ↦ by
      have hfun : (fun M : Matrix (ι × ι) (ι × ι) ℂ ↦
          (liouvilleEquiv ι).symm (M *ᵥ liouvilleEquiv ι ρ) i j) =
          fun M ↦ ∑ q : ι × ι, M (i, j) q * liouvilleEquiv ι ρ q := by
        ext M; simp [mulVec, dotProduct]
      rw [hfun]
      fun_prop
  have hlim : Tendsto
      (fun n : ℕ ↦ (liouvilleEquiv ι).symm
        (((NormedSpace.exp (((n : ℂ)⁻¹) • ((t : ℂ) • superopMatrix A)) *
          NormedSpace.exp (((n : ℂ)⁻¹) • ((t : ℂ) • superopMatrix Φ))) ^ n) *ᵥ
          liouvilleEquiv ι ρ))
      atTop (𝓝 (lindbladSemigroup (gkslGenerator H L) t ρ)) := by
    have h1 := (hcont.tendsto _).comp htrot
    have htgt : (liouvilleEquiv ι).symm
        (NormedSpace.exp ((t : ℂ) • superopMatrix (gkslGenerator H L)) *ᵥ liouvilleEquiv ι ρ) =
        lindbladSemigroup (gkslGenerator H L) t ρ := by
      apply (liouvilleEquiv ι).injective
      simp [liouvilleEquiv_lindbladSemigroup]
    simpa only [Function.comp_def, htgt] using h1
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _hn
  have htn : 0 ≤ t / (n : ℝ) := div_nonneg ht (Nat.cast_nonneg n)
  have hstep : ∀ X : Matrix ι ι ℂ, X.PosSemidef →
      ((liouvilleEquiv ι).symm
        ((NormedSpace.exp (((n : ℂ)⁻¹) • ((t : ℂ) • superopMatrix A)) *
          NormedSpace.exp (((n : ℂ)⁻¹) • ((t : ℂ) • superopMatrix Φ))) *ᵥ
          liouvilleEquiv ι X)).PosSemidef := by
    intro X hX
    have hsm : ∀ M : Matrix (ι × ι) (ι × ι) ℂ,
        ((n : ℂ)⁻¹) • ((t : ℂ) • M) = ((t / (n : ℝ) : ℝ) : ℂ) • M := fun M ↦ by
      rw [smul_smul]; push_cast; ring_nf
    rw [hsm, hsm, ← Matrix.mulVec_mulVec]
    have h1 := hΦ_psd (t / (n : ℝ)) htn X hX
    have h2 := hA_psd (t / (n : ℝ)) _ h1
    have h3 : (liouvilleEquiv ι).symm
        (NormedSpace.exp (((t / (n : ℝ) : ℝ) : ℂ) • superopMatrix A) *ᵥ
          (NormedSpace.exp (((t / (n : ℝ) : ℝ) : ℂ) • superopMatrix Φ) *ᵥ liouvilleEquiv ι X)) =
        lindbladSemigroup A (t / (n : ℝ)) (lindbladSemigroup Φ (t / (n : ℝ)) X) := by
      apply (liouvilleEquiv ι).injective
      simp [liouvilleEquiv_lindbladSemigroup]
    rwa [h3]
  have hpow : ∀ k : ℕ,
      ((liouvilleEquiv ι).symm
        (((NormedSpace.exp (((n : ℂ)⁻¹) • ((t : ℂ) • superopMatrix A)) *
          NormedSpace.exp (((n : ℂ)⁻¹) • ((t : ℂ) • superopMatrix Φ))) ^ k) *ᵥ
          liouvilleEquiv ι ρ)).PosSemidef := by
    intro k
    induction k with
    | zero =>
      have h0 : (liouvilleEquiv ι).symm ((1 : Matrix (ι × ι) (ι × ι) ℂ) *ᵥ liouvilleEquiv ι ρ) =
          ρ := by
        apply (liouvilleEquiv ι).injective; simp
      simpa [h0] using hρ
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hre : (NormedSpace.exp (((n : ℂ)⁻¹) • ((t : ℂ) • superopMatrix A)) *
          NormedSpace.exp (((n : ℂ)⁻¹) • ((t : ℂ) • superopMatrix Φ))) ^ k *ᵥ liouvilleEquiv ι ρ =
          liouvilleEquiv ι ((liouvilleEquiv ι).symm
            (((NormedSpace.exp (((n : ℂ)⁻¹) • ((t : ℂ) • superopMatrix A)) *
              NormedSpace.exp (((n : ℂ)⁻¹) • ((t : ℂ) • superopMatrix Φ))) ^ k) *ᵥ
              liouvilleEquiv ι ρ)) := by simp
      rw [hre]
      exact hstep _ ih
  exact hpow n

/-- **GKSL Density-Matrix Preservation**: Every GKSL generator with Hermitian $H$ maps density
matrices to density matrices (`Cslib.Quantum.IsDensityMatrix`) for all $t \ge 0$. -/
theorem isDensityMatrix_lindbladSemigroup_gksl [Fintype α] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : α → Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (lindbladSemigroup (gkslGenerator H L) t ρ) :=
  ⟨posSemidef_lindbladSemigroup_gksl hH L ht hρ.posSemidef, by
    rw [trace_lindbladSemigroup_of_trace_zero (trace_gkslGenerator H L), hρ.trace_eq_one]⟩

/-- The QSW master equation (`main.tex:114`, Eq. 4) preserves density matrices for all
$\omega \ge 0$ and $t \ge 0$. -/
theorem isDensityMatrix_lindbladSemigroup_qsw [Fintype α] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : α → Matrix ι ι ℂ) {ω t : ℝ} (hω : 0 ≤ ω) (ht : 0 ≤ t) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (lindbladSemigroup (qswGenerator H L ω) t ρ) := by
  rw [qswGenerator_eq_gkslGenerator H L hω]
  have hH' : (((1 - ω : ℝ) : ℂ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq, Complex.star_def, Complex.conj_ofReal]
  exact isDensityMatrix_lindbladSemigroup_gksl hH' _ ht hρ

end GKSLSemigroup

/-! ### 3. Diagonal Rate Equations for Single-Transition Jump Operators (`main.tex:119`, `161`) -/

section DiagonalRateEquations

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma lindbladTerm_single_diag {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : ℂ) (i j k : κ) (ρ : Matrix κ κ ℂ) :
    lindbladTerm (c • Matrix.single i j 1) ρ k k =
      (if i = k then ((‖c‖ ^ 2 : ℝ) : ℂ) * ρ j j else 0) -
        (if j = k then ((‖c‖ ^ 2 : ℝ) : ℂ) * ρ k k else 0) := by
  have hnorm : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm' : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, hnorm]
  rw [lindbladTerm_apply]
  have h1 : ((c • Matrix.single i j (1 : ℂ)) * ρ * (c • Matrix.single i j (1 : ℂ))ᴴ) k k =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * (if i = k then ρ j j else 0) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, hnorm', Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    by_cases hik : i = k
    · subst hik
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj.symm]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · intro x _ hx; simp [hx.symm]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · simp [hik]
  have hLHL : (c • Matrix.single i j (1 : ℂ))ᴴ * (c • Matrix.single i j (1 : ℂ)) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • Matrix.single j j (1 : ℂ) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hnorm']
    congr 1
    ext a b
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    by_cases hja : j = a
    · subst hja
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · simp [hja]
  have h3 : (Matrix.single j j (1 : ℂ) * ρ) k k = if j = k then ρ k k else 0 := by
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · simp [hjk]
  have h4 : (ρ * Matrix.single j j (1 : ℂ)) k k = if j = k then ρ k k else 0 := by
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · simp [hjk]
  rw [Matrix.sub_apply, h1, hLHL, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    h3, h4]
  split_ifs <;> ring

/-- Exact diagonal action of a Lindblad dissipator with single-transition jump operators
$L_{ij} = c_{ij} |i\rangle\langle j|$: diagonal entries satisfy the closed classical master
equation with transition rates $|c_{ij}|^2$, and diagonal jump terms $i = j$ cancel identically. -/
theorem dissipator_singleJumpOps_diag (c : V × V → ℂ) (ρ : Matrix V V ℂ) (k : V) :
    dissipatorSuperop (fun p : V × V ↦ c p • Matrix.single p.1 p.2 1) ρ k k =
      ∑ j : V, ((‖c (k, j)‖ ^ 2 : ℝ) : ℂ) * ρ j j -
        (∑ i : V, ((‖c (i, k)‖ ^ 2 : ℝ) : ℂ)) * ρ k k := by
  rw [dissipatorSuperop_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  simp_rw [lindbladTerm_single_diag, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro h; exact (h (Finset.mem_univ k)).elim
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro h; exact (h (Finset.mem_univ k)).elim

/-- With graph-adjacency jump operators $L_{ij} = A_{ij}|i\rangle\langle j|$, the $\omega = 1$
dissipator reproduces the exact CTRW Laplacian rate equation
$\dot{\rho}_{kk} = -(L\mathrm{diag}(\rho))_k$ on the diagonal (`main.tex:119`). -/
theorem ctrw_dissipator_diag_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Matrix V V ℂ) (k : V) :
    dissipatorSuperop (fun p : V × V ↦ G.adjMatrix ℂ p.1 p.2 • Matrix.single p.1 p.2 1) ρ k k =
      -(G.lapMatrix ℂ *ᵥ ρ.diag) k := by
  rw [dissipator_singleJumpOps_diag]
  have hnorm_adj : ∀ i j : V, ((‖G.adjMatrix ℂ i j‖ ^ 2 : ℝ) : ℂ) = G.adjMatrix ℂ i j := by
    intro i j
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  simp_rw [hnorm_adj]
  have hdeg : ∑ i : V, G.adjMatrix ℂ i k = (G.degree k : ℂ) := by
    have hsym : ∀ i : V, G.adjMatrix ℂ i k = if G.Adj k i then 1 else 0 := fun i ↦ by
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
    simp_rw [hsym]
    exact (G.degree_eq_sum_if_adj (R := ℂ) k).symm
  rw [hdeg]
  have hrhs : (G.lapMatrix ℂ *ᵥ ρ.diag) k =
      (G.degree k : ℂ) * ρ k k - ∑ j : V, G.adjMatrix ℂ k j * ρ j j := by
    rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, SimpleGraph.degMatrix,
      Matrix.mulVec_diagonal]
    simp [mulVec, dotProduct]
  rw [hrhs, neg_sub]

/-- **Diagonal Cancellation in the SQWS Dissipator (`main.tex:161`)**: Although the literal
absorbing Laplacian $D - \hat{A}$ has non-vanishing marked-column sum $\deg(m) - 1$, in the SQWS
Lindblad dissipator with jump operators
$\mathcal{L}_{ij} = -(\mathrm{rate} \cdot (D - \hat{A})_{ij}) |i\rangle\langle j|$,
the diagonal term $i = j = m$ cancels identically on diagonal populations, yielding the exact
absorbing CTRW rate equation with generator $-\mathrm{rate}^2 L_{\mathrm{abs}}$. -/
theorem sqws_dissipator_diag_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate : ℝ) (ρ : Matrix (Option V) (Option V) ℂ) (k : V) :
    dissipatorSuperop (sqwsJumpOp G m rate) ρ (some k) (some k) =
      -((((rate ^ 2 : ℝ) : ℂ) • (absorbingLaplacian G m).map Complex.ofReal) *ᵥ
        (fun v ↦ ρ (some v) (some v))) k := by
  rw [dissipatorSuperop_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have hterm : ∀ i j : V,
      lindbladTerm (sqwsJumpOp G m rate (i, j)) ρ (some k) (some k) =
        (if i = k then
            (((rate * literalAbsorbingLaplacianUnnorm G m i j) ^ 2 : ℝ) : ℂ) *
              ρ (some j) (some j)
          else 0) -
        (if j = k then
            (((rate * literalAbsorbingLaplacianUnnorm G m i j) ^ 2 : ℝ) : ℂ) *
              ρ (some k) (some k)
          else 0) := by
    intro i j
    rw [sqwsJumpOp_eq, lindbladTerm_single_diag]
    have hnorm : ‖((-(rate * literalAbsorbingLaplacianUnnorm G m i j) : ℝ) : ℂ)‖ ^ 2 =
        (rate * literalAbsorbingLaplacianUnnorm G m i j) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
    rw [hnorm]
    simp only [Option.some.injEq]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum1 : ∑ i : V, ∑ j : V,
      (if i = k then
        (((rate * literalAbsorbingLaplacianUnnorm G m i j) ^ 2 : ℝ) : ℂ) * ρ (some j) (some j)
      else 0) =
      ∑ j : V, (((rate * literalAbsorbingLaplacianUnnorm G m k j) ^ 2 : ℝ) : ℂ) *
        ρ (some j) (some j) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hsum2 : ∑ i : V, ∑ j : V,
      (if j = k then
        (((rate * literalAbsorbingLaplacianUnnorm G m i j) ^ 2 : ℝ) : ℂ) * ρ (some k) (some k)
      else 0) =
      (∑ i : V, (((rate * literalAbsorbingLaplacianUnnorm G m i k) ^ 2 : ℝ) : ℂ)) *
        ρ (some k) (some k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  rw [hsum1, hsum2]
  have hoff : ∀ i j : V, i ≠ j →
      (literalAbsorbingLaplacianUnnorm G m i j) ^ 2 =
        if j = m then 0 else if G.Adj i j then 1 else 0 := by
    intro i j hij
    simp only [literalAbsorbingLaplacianUnnorm_eq, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, hij, ↓reduceIte, literalAbsorbingAdj_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases hjm : j = m
    · subst hjm; simp [hij]
    · simp only [hjm, ↓reduceIte, zero_sub, neg_sq]
      split_ifs <;> norm_num
  have hsplit1 : ∑ j : V,
      (((rate * literalAbsorbingLaplacianUnnorm G m k j) ^ 2 : ℝ) : ℂ) * ρ (some j) (some j) =
      (((rate * literalAbsorbingLaplacianUnnorm G m k k) ^ 2 : ℝ) : ℂ) * ρ (some k) (some k) +
      ∑ j ∈ Finset.univ.erase k,
        (((rate * literalAbsorbingLaplacianUnnorm G m k j) ^ 2 : ℝ) : ℂ) * ρ (some j) (some j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hsplit2 : ∑ i : V, (((rate * literalAbsorbingLaplacianUnnorm G m i k) ^ 2 : ℝ) : ℂ) =
      (((rate * literalAbsorbingLaplacianUnnorm G m k k) ^ 2 : ℝ) : ℂ) +
      ∑ i ∈ Finset.univ.erase k,
        (((rate * literalAbsorbingLaplacianUnnorm G m i k) ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [hsplit1, hsplit2, add_mul, add_sub_add_left_eq_sub]
  have hterm_off1 : ∑ j ∈ Finset.univ.erase k,
      (((rate * literalAbsorbingLaplacianUnnorm G m k j) ^ 2 : ℝ) : ℂ) * ρ (some j) (some j) =
      ∑ j ∈ Finset.univ.erase k,
        -(((rate ^ 2 : ℝ) : ℂ) * (absorbingLaplacian G m k j : ℂ) * ρ (some j) (some j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : k ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [mul_pow, hoff k j hkj]
    simp only [absorbingLaplacian_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      Matrix.sub_apply, Matrix.diagonal_apply, hkj, ↓reduceIte, SimpleGraph.adjMatrix_apply]
    by_cases hjm : j = m
    · simp [hjm]
    · simp only [hjm, ↓reduceIte, zero_sub, Complex.ofReal_neg]
      split_ifs <;> simp
  have hterm_off2 : ∑ i ∈ Finset.univ.erase k,
      (((rate * literalAbsorbingLaplacianUnnorm G m i k) ^ 2 : ℝ) : ℂ) =
      ((rate ^ 2 : ℝ) : ℂ) * (absorbingLaplacian G m k k : ℂ) := by
    have h1 : ∑ i ∈ Finset.univ.erase k,
        (((rate * literalAbsorbingLaplacianUnnorm G m i k) ^ 2 : ℝ) : ℂ) =
        ((rate ^ 2 : ℝ) : ℂ) *
          ∑ i ∈ Finset.univ.erase k,
            (if k = m then (0 : ℂ) else if G.Adj i k then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      rw [mul_pow, hoff i k hik]
      by_cases hkm : k = m
      · simp [hkm]
      · simp only [hkm, ↓reduceIte]
        split_ifs <;> simp
    rw [h1]
    congr 1
    by_cases hkm : k = m
    · simp [hkm, absorbingLaplacian_apply]
    · simp only [hkm, ↓reduceIte, absorbingLaplacian_apply, SimpleGraph.lapMatrix,
        SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
        G.loopless.irrefl, sub_zero, Complex.ofReal_natCast]
      have hdeg := G.degree_eq_sum_if_adj (R := ℂ) k
      rw [hdeg, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [G.loopless.irrefl, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [SimpleGraph.adj_comm]
  rw [hterm_off1, hterm_off2]
  have hrhs : -((((rate ^ 2 : ℝ) : ℂ) • (absorbingLaplacian G m).map Complex.ofReal) *ᵥ
      (fun v ↦ ρ (some v) (some v))) k =
      -(((rate ^ 2 : ℝ) : ℂ) * (absorbingLaplacian G m k k : ℂ) * ρ (some k) (some k) +
        ∑ j ∈ Finset.univ.erase k,
          ((rate ^ 2 : ℝ) : ℂ) * (absorbingLaplacian G m k j : ℂ) * ρ (some j) (some j)) := by
    rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [hrhs, Finset.sum_neg_distrib]
  ring

end DiagonalRateEquations

end Papers.arxiv_2503_01762
