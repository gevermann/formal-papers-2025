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

public import Papers.arxiv_2503_01762.Lindblad

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Quantum Walk Search (SQWS): Dynamics, Transfer Efficiency, and Symmetries

This module proves the core structural properties of the Stochastic Quantum Walk Search (SQWS)
model introduced in Section II.D and Appendix A of Nzongani, Simonetto, and Di Molfetta
(`arXiv:2503.01762`):

## Main results

- `isDensityMatrix_sqwsInitialState`, `sqwsGenerator_eq_gkslGenerator`,
  `isDensityMatrix_lindbladSemigroup_sqws`, `isDensityMatrix_sqwsState`:
  the SQWS master equation (`main.tex:157-161`, Eq. 9) is in GKSL form and maps valid density
  matrices to valid density matrices for all `ω ≥ 0`, `Γ ≥ 0`, and `t ≥ 0`.
- `isDensityMatrix_sinkProjector`, `sqwsGenerator_sinkProjector_eq_zero`,
  `lindbladSemigroup_sqwsGenerator_sinkProjector`:
  the pure sink state $|\phi\rangle\langle\phi|$ is a stationary fixed point of the SQWS semigroup.
- `hasDerivAt_sinkPop_sqws`, `monotoneOn_sinkPop_sqws`, `sinkPop_mem_Icc`:
  exact sink-influx rate $\frac{d}{dt} p_\phi(t) = \Gamma\,\rho_{mm}(t) \ge 0$, proving monotone
  non-decreasing sink population in $[0, 1]$ (`main.tex:152-165`).
- `transferEfficiency_nonneg`, `transferEfficiency_le_sinkPop`, `transferEfficiency_le_one`,
  `transferEfficiency_lt_one`, `transferEfficiency_eq_zero_iff`, `transferEfficiency_gamma_zero`:
  exact bounds on transfer efficiency $E(\omega, \gamma, t)$ (`main.tex:165-168`, Eq. 10),
  including Footnote 2's strict inequality $E(\omega, \gamma, t) < 1$ for every finite $t > 0$.
- `noSinkSuccessProb_omega_zero_eq_ctqwSearchProb`,
  `hasDerivAt_noSinkSuccessProb_eq_literal_eq13`, `literal_eq13_ne_noSinkSuccessProb_at_zero`:
  at $\omega = \Gamma = 0$, the SQWS reduces to the Childs–Goldstone CTQW search; and the literal
  right-hand side $\mathrm{Tr}(\mathcal{E}[\rho(t)]|m\rangle\langle m|)$ of Eq. (13)
  (`main.tex:367`) equals the time derivative $\frac{d}{dt} P(\omega, \gamma, t)$, not the
  probability $P(\omega, \gamma, t)$ itself.
- `literalAbsorbingLaplacianNorm_iso`, `transferEfficiency_iso`,
  `IsVertexTransitive.transferEfficiency_eq`:
  invariance of SQWS dynamics and transfer efficiency under graph isomorphisms, and marked-vertex
  independence on vertex-transitive graphs (`main.tex:238`).
-/

open scoped Matrix ComplexOrder
open Matrix Filter Topology Finset

namespace Papers.arxiv_2503_01762

public section

section DensityAndGKSL

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The embedded SQWS initial state $\rho(0) = |\psi(0)\rangle\langle\psi(0)|$ is a density matrix
on any nonempty finite vertex set (`main.tex:161`). -/
theorem isDensityMatrix_sqwsInitialState [Nonempty V] :
    Cslib.Quantum.IsDensityMatrix (sqwsInitialState V) := by
  rw [sqwsInitialState_eq_pureState]
  exact Cslib.Quantum.isDensityMatrix_pureState norm_sqwsInitialVec

/-- The embedded search Hamiltonian is Hermitian. -/
theorem isHermitian_embedVertexOp_searchHamiltonian (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (γ : ℝ) :
    (embedVertexOp (searchHamiltonian G m γ)).IsHermitian := by
  rw [Matrix.IsHermitian, embedVertexOp_conjTranspose, (searchHamiltonian_isHermitian G m γ).eq]

/-- For `ω ≥ 0` and `Γ ≥ 0`, the SQWS generator `sqwsGenerator G m rate ω γ Γ` equals a single
GKSL generator with Hermitian Hamiltonian $(1 - \omega)\,\mathrm{embed}(H_{m,\gamma})$ and jump
operators indexed by `(V × V) ⊕ Unit` (`main.tex:157-161`, Eq. 9). -/
theorem sqwsGenerator_eq_gkslGenerator (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ : ℝ) (hω : 0 ≤ ω) (hΓ : 0 ≤ Γ) :
    sqwsGenerator G m rate ω γ Γ =
      gkslGenerator
        (((1 - ω : ℝ) : ℂ) • embedVertexOp (searchHamiltonian G m γ))
        (Sum.elim
          (fun p : V × V ↦ ((Real.sqrt ω : ℝ) : ℂ) • sqwsJumpOp G m rate p)
          (fun _ : Unit ↦ ((Real.sqrt Γ : ℝ) : ℂ) • sinkJumpOp V m)) := by
  ext ρ i j
  rw [sqwsGenerator_eq, LinearMap.add_apply, LinearMap.smul_apply,
    qswGenerator_eq_gkslGenerator _ _ hω, gkslGenerator_apply, gkslGenerator_apply,
    dissipatorSuperop_apply, dissipatorSuperop_apply, Fintype.sum_sum_type]
  have hunit : (∑ u : Unit,
      lindbladTerm
        (Sum.elim
          (fun p : V × V ↦ ((Real.sqrt ω : ℝ) : ℂ) • sqwsJumpOp G m rate p)
          (fun _ : Unit ↦ ((Real.sqrt Γ : ℝ) : ℂ) • sinkJumpOp V m) (Sum.inr u)) ρ) =
      lindbladTerm (((Real.sqrt Γ : ℝ) : ℂ) • sinkJumpOp V m) ρ := by
    simp
  rw [hunit]
  have hsink_scale :
      lindbladTerm (((Real.sqrt Γ : ℝ) : ℂ) • sinkJumpOp V m) ρ =
        (Γ : ℂ) • sinkSuperop V m ρ := by
    rw [sinkSuperop_eq, lindbladTerm_apply, lindbladTerm_apply]
    have hsqrt : star ((Real.sqrt Γ : ℝ) : ℂ) * ((Real.sqrt Γ : ℝ) : ℂ) = (Γ : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hΓ]
    have hsqrt' : ((Real.sqrt Γ : ℝ) : ℂ) * star ((Real.sqrt Γ : ℝ) : ℂ) = (Γ : ℂ) := by
      rw [mul_comm, hsqrt]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt,
      hsqrt', smul_add, smul_sub]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [Sum.elim_inl, hsink_scale, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The SQWS semigroup maps every density matrix on `Option V` to a density matrix for all
`ω ≥ 0`, `Γ ≥ 0`, and `t ≥ 0` (`main.tex:157-161`, Eq. 9). -/
theorem isDensityMatrix_lindbladSemigroup_sqws (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (γ : ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix (Option V) (Option V) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix
      (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) t ρ) := by
  rw [sqwsGenerator_eq_gkslGenerator G m rate ω γ Γ hω hΓ]
  refine isDensityMatrix_lindbladSemigroup_gksl ?_ _ ht hρ
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (isHermitian_embedVertexOp_searchHamiltonian G m γ).eq]

/-- For any nonempty finite graph and `ω ≥ 0`, `Γ ≥ 0`, `t ≥ 0`, the evolved SQWS state $\rho(t)$
is a density matrix (`main.tex:157-161`). -/
theorem isDensityMatrix_sqwsState [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (γ : ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {t : ℝ} (ht : 0 ≤ t) :
    Cslib.Quantum.IsDensityMatrix (sqwsState G m rate ω γ Γ t) := by
  rw [sqwsState_eq]
  exact isDensityMatrix_lindbladSemigroup_sqws G m rate hω γ hΓ ht isDensityMatrix_sqwsInitialState

omit [Fintype V] in
/-- The sink projector $|\phi\rangle\langle\phi|$ is the pure state of the sink basis vector. -/
theorem sinkProjector_eq_pureState :
    sinkProjector V =
      Cslib.Quantum.pureState
        ((EuclideanSpace.equiv (Option V) ℂ).symm
          (Pi.single (M := fun _ : Option V ↦ ℂ) none 1)) := by
  ext x y
  rw [sinkProjector_eq, Cslib.Quantum.pureState_apply]
  change (if none = x ∧ none = y then (1 : ℂ) else 0) =
    Pi.single (M := fun _ : Option V ↦ ℂ) none 1 x *
      star (Pi.single (M := fun _ : Option V ↦ ℂ) none 1 y)
  cases x <;> cases y <;> simp

/-- The sink state $|\phi\rangle\langle\phi|$ is a valid density matrix. -/
theorem isDensityMatrix_sinkProjector :
    Cslib.Quantum.IsDensityMatrix (sinkProjector V) := by
  rw [sinkProjector_eq_pureState]
  refine Cslib.Quantum.isDensityMatrix_pureState ?_
  let f : Option V → ℂ := Pi.single (M := fun _ : Option V ↦ ℂ) none 1
  have hsq : ‖(EuclideanSpace.equiv (Option V) ℂ).symm f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    change ‖f none‖ ^ 2 + ∑ v : V, ‖f (some v)‖ ^ 2 = 1
    simp [f]
  nlinarith [norm_nonneg ((EuclideanSpace.equiv (Option V) ℂ).symm f)]

private lemma embedVertexOp_mul_sinkProjector (A : Matrix V V ℂ) :
    embedVertexOp A * sinkProjector V = 0 := by
  ext x y
  simp only [Matrix.mul_apply, sinkProjector_eq, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  cases z <;> simp

private lemma sinkProjector_mul_embedVertexOp (A : Matrix V V ℂ) :
    sinkProjector V * embedVertexOp A = 0 := by
  ext x y
  simp only [Matrix.mul_apply, sinkProjector_eq, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  cases z <;> simp

private lemma single_some_mul_sinkProjector (a b : V) :
    Matrix.single (some a) (some b) (1 : ℂ) * sinkProjector V = 0 := by
  ext x y
  simp only [Matrix.mul_apply, sinkProjector_eq, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  cases z <;> simp

private lemma sinkProjector_mul_single_some (a b : V) :
    sinkProjector V * Matrix.single (some a) (some b) (1 : ℂ) = 0 := by
  ext x y
  simp only [Matrix.mul_apply, sinkProjector_eq, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  cases z <;> simp

/-- The sink projector $|\phi\rangle\langle\phi|$ lies in the kernel of the SQWS generator:
$\mathcal{E}[|\phi\rangle\langle\phi|] = 0$. -/
theorem sqwsGenerator_sinkProjector_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ : ℝ) :
    sqwsGenerator G m rate ω γ Γ (sinkProjector V) = 0 := by
  rw [sqwsGenerator_eq, LinearMap.add_apply, LinearMap.smul_apply, qswGenerator_apply]
  have hU : unitarySuperop (embedVertexOp (searchHamiltonian G m γ)) (sinkProjector V) = 0 := by
    rw [unitarySuperop_apply, embedVertexOp_mul_sinkProjector, sinkProjector_mul_embedVertexOp,
      sub_self, smul_zero]
  have hD : dissipatorSuperop (sqwsJumpOp G m rate) (sinkProjector V) = 0 := by
    rw [dissipatorSuperop_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [sqwsJumpOp_eq, lindbladTerm_apply]
    have hmul : Matrix.single (some p.1) (some p.2) (1 : ℂ) * sinkProjector V = 0 :=
      single_some_mul_sinkProjector p.1 p.2
    have hmul' : sinkProjector V * Matrix.single (some p.1) (some p.2) (1 : ℂ) = 0 :=
      sinkProjector_mul_single_some p.1 p.2
    have hmulH : (Matrix.single (some p.1) (some p.2) (1 : ℂ))ᴴ *
        Matrix.single (some p.1) (some p.2) (1 : ℂ) * sinkProjector V = 0 := by
      rw [Matrix.mul_assoc, hmul, Matrix.mul_zero]
    have hmulH' : sinkProjector V * ((Matrix.single (some p.1) (some p.2) (1 : ℂ))ᴴ *
        Matrix.single (some p.1) (some p.2) (1 : ℂ)) = 0 := by
      rw [Matrix.conjTranspose_single, star_one, ← Matrix.mul_assoc,
        sinkProjector_mul_single_some, Matrix.zero_mul]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hmul, hmulH, hmulH',
      Matrix.zero_mul, smul_zero, add_zero, sub_self]
  have hS : sinkSuperop V m (sinkProjector V) = 0 := by
    rw [sinkSuperop_eq, lindbladTerm_apply, sinkJumpOp_eq]
    have h1 : Matrix.single (none : Option V) (some m) (1 : ℂ) * sinkProjector V = 0 := by
      ext x y
      simp only [Matrix.mul_apply, sinkProjector_eq, Matrix.single, Matrix.of_apply,
        Matrix.zero_apply]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      cases z <;> simp
    have h2 : sinkProjector V * (Matrix.single (none : Option V) (some m) (1 : ℂ))ᴴ = 0 := by
      rw [Matrix.conjTranspose_single, star_one]
      ext x y
      simp only [Matrix.mul_apply, sinkProjector_eq, Matrix.single, Matrix.of_apply,
        Matrix.zero_apply]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      cases z <;> simp
    rw [h1, Matrix.zero_mul, Matrix.mul_assoc, h1, Matrix.mul_zero, ← Matrix.mul_assoc, h2,
      Matrix.zero_mul, add_zero, smul_zero, sub_self]
  rw [hU, hD, hS, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- The pure sink state $|\phi\rangle\langle\phi|$ is invariant under the SQWS semigroup for all
times $t \in \mathbb{R}$. -/
theorem lindbladSemigroup_sqwsGenerator_sinkProjector (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ t : ℝ) :
    lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) t (sinkProjector V) = sinkProjector V :=
  lindbladSemigroup_eq_of_map_eq_zero (sqwsGenerator_sinkProjector_eq_zero G m rate ω γ Γ) t

end DensityAndGKSL

section SinkPopulationAndEfficiency

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every diagonal entry of a positive semidefinite complex matrix has nonnegative real part and
zero imaginary part. -/
theorem diag_re_nonneg_of_posSemidef {ι : Type*} {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (x : ι) :
    0 ≤ (ρ x x).re :=
  (Complex.le_def.mp (hρ.diag_nonneg (i := x))).1

/-- Every diagonal entry of a positive semidefinite complex matrix has zero imaginary part. -/
theorem diag_im_eq_zero_of_posSemidef {ι : Type*} {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (x : ι) :
    (ρ x x).im = 0 :=
  (Complex.le_def.mp (hρ.diag_nonneg (i := x))).2.symm

/-- Conservation of total population between the sink and graph vertices for any unit-trace
matrix on `Option V`. -/
theorem sinkPop_add_sum_vertex_diag {ρ : Matrix (Option V) (Option V) ℂ}
    (htr : ρ.trace = 1) :
    sinkPop ρ + ∑ v : V, (ρ (some v) (some v)).re = 1 := by
  have hre : (ρ.trace).re = 1 := by rw [htr]; simp
  rw [Matrix.trace, Complex.re_sum, Fintype.sum_option] at hre
  simpa [sinkPop_eq_re_entry, Matrix.diag_apply] using hre

/-- The sink population of any density matrix lies in `[0, 1]`. -/
theorem sinkPop_mem_Icc_of_isDensityMatrix {ρ : Matrix (Option V) (Option V) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    sinkPop ρ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [sinkPop_eq_re_entry]
    exact diag_re_nonneg_of_posSemidef hρ.1 none
  · have hsum := sinkPop_add_sum_vertex_diag hρ.2
    have hv : 0 ≤ ∑ v : V, (ρ (some v) (some v)).re :=
      Finset.sum_nonneg fun v _ ↦ diag_re_nonneg_of_posSemidef hρ.1 (some v)
    linarith

/-- The marked-vertex population of any density matrix lies in `[0, 1]`. -/
theorem markedPop_mem_Icc_of_isDensityMatrix (m : V) {ρ : Matrix (Option V) (Option V) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    markedPop m ρ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [markedPop_eq_re_entry]
    exact diag_re_nonneg_of_posSemidef hρ.1 (some m)
  · have hsum := sinkPop_add_sum_vertex_diag hρ.2
    have hsink : 0 ≤ sinkPop ρ := by
      rw [sinkPop_eq_re_entry]
      exact diag_re_nonneg_of_posSemidef hρ.1 none
    have hle : (ρ (some m) (some m)).re ≤ ∑ v : V, (ρ (some v) (some v)).re :=
      Finset.single_le_sum (fun v _ ↦ diag_re_nonneg_of_posSemidef hρ.1 (some v))
        (Finset.mem_univ m)
    rw [markedPop_eq_re_entry]
    linarith

/-- Exact `(none, none)` entry of the SQWS generator: only the sink Lindblad term contributes,
giving $\mathcal{E}[\rho]_{\phi\phi} = \Gamma\,\rho_{mm}$ (`main.tex:152-158`, Eqs. 8–9). -/
theorem sqwsGenerator_apply_none_none (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ : ℝ) (ρ : Matrix (Option V) (Option V) ℂ) :
    sqwsGenerator G m rate ω γ Γ ρ none none = (Γ : ℂ) * ρ (some m) (some m) := by
  rw [sqwsGenerator_eq, LinearMap.add_apply, LinearMap.smul_apply, qswGenerator_apply]
  have hU : unitarySuperop (embedVertexOp (searchHamiltonian G m γ)) ρ none none = 0 := by
    rw [unitarySuperop_apply]
    simp [Matrix.mul_apply]
  have hD : dissipatorSuperop (sqwsJumpOp G m rate) ρ none none = 0 := by
    rw [dissipatorSuperop_apply, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [sqwsJumpOp_eq, lindbladTerm_apply]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.single,
      Matrix.of_apply]
    simp
  have hS : sinkSuperop V m ρ none none = ρ (some m) (some m) := by
    rw [sinkSuperop_eq, lindbladTerm_apply, sinkJumpOp_eq]
    have h1 : (Matrix.single (none : Option V) (some m) (1 : ℂ) * ρ *
        (Matrix.single (none : Option V) (some m) (1 : ℂ))ᴴ) none none =
        ρ (some m) (some m) := by
      rw [Matrix.conjTranspose_single, star_one]
      simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single (some m)]
      · rw [Finset.sum_eq_single (some m)]
        · simp
        · intro b _ hbm; simp [hbm.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hxm; simp [hxm.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hLHL : (Matrix.single (none : Option V) (some m) (1 : ℂ))ᴴ *
        Matrix.single (none : Option V) (some m) (1 : ℂ) =
        Matrix.single (some m) (some m) (1 : ℂ) := by
      rw [Matrix.conjTranspose_single, star_one]
      ext x y
      simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
      by_cases hxm : some m = x
      · subst hxm
        rw [Finset.sum_eq_single (none : Option V)]
        · simp
        · intro z _ hz; simp [hz.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hxm]
    rw [Matrix.sub_apply, h1, hLHL]
    simp [Matrix.mul_apply, Matrix.single]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU, hD, hS, mul_zero, zero_add]

/-- Exact derivative of the sink population along any SQWS trajectory:
$\frac{d}{dt} p_\phi(t) = \Gamma\,\rho_{mm}(t)$ (`main.tex:152-165`). -/
theorem hasDerivAt_sinkPop_sqws (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ : ℝ) (ρ : Matrix (Option V) (Option V) ℂ) (t : ℝ) :
    HasDerivAt
      (fun τ ↦ sinkPop (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) τ ρ))
      (Γ * markedPop m (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) t ρ)) t := by
  have hfun : (fun τ ↦ sinkPop (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) τ ρ)) =
      fun τ ↦ Complex.reCLM
        (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) τ ρ none none) := by
    ext τ; exact sinkPop_eq_re_entry _
  rw [hfun]
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_lindbladSemigroup_apply (sqwsGenerator G m rate ω γ Γ) ρ t none none)
  have hval : Complex.reCLM
      (sqwsGenerator G m rate ω γ Γ
        (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) t ρ) none none) =
      Γ * markedPop m (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) t ρ) := by
    rw [sqwsGenerator_apply_none_none, markedPop_eq_re_entry]
    simp [Complex.reCLM_apply]
  rwa [hval] at hd

/-- Continuity of the sink population $t \mapsto p_\phi(t)$. -/
theorem continuous_sinkPop_sqws (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ : ℝ) (ρ : Matrix (Option V) (Option V) ℂ) :
    Continuous (fun τ ↦ sinkPop (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) τ ρ)) := by
  have hfun : (fun τ ↦ sinkPop (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) τ ρ)) =
      fun τ ↦ (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) τ ρ none none).re := by
    ext τ; exact sinkPop_eq_re_entry _
  rw [hfun]
  exact Complex.continuous_re.comp
    ((continuous_apply none).comp
      ((continuous_apply none).comp (continuous_lindbladSemigroup _ ρ)))

/-- Monotonicity of sink population for `t ≥ 0`: whenever `ω ≥ 0`, `Γ ≥ 0`, and $\rho_0$ is a
density matrix, $t \mapsto p_\phi(t)$ is monotonically non-decreasing on $[0, \infty)$
(`main.tex:152-165`). -/
theorem monotoneOn_sinkPop_sqws (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (γ : ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {ρ : Matrix (Option V) (Option V) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    MonotoneOn
      (fun τ ↦ sinkPop (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) τ ρ))
      (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_sinkPop_sqws G m rate ω γ Γ ρ).continuousOn ?_ ?_
  · intro t _
    exact (hasDerivAt_sinkPop_sqws G m rate ω γ Γ ρ t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_sinkPop_sqws G m rate ω γ Γ ρ t).deriv]
    have hdm := isDensityMatrix_lindbladSemigroup_sqws G m rate hω γ hΓ ht.le hρ
    exact mul_nonneg hΓ (markedPop_mem_Icc_of_isDensityMatrix m hdm).1

/-- At `t = 0`, the SQWS initial state has zero sink population: $p_\phi(0) = 0$. -/
theorem sinkPop_sqwsState_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ : ℝ) :
    sinkPop (sqwsState G m rate ω γ Γ 0) = 0 := by
  rw [sqwsState_eq, lindbladSemigroup_zero, sinkPop_eq_re_entry, sqwsInitialState_eq_pureState,
    Cslib.Quantum.pureState_apply, sqwsInitialVec_ofLp_none]
  simp

/-- For `t ≥ 0`, the SQWS sink population lies in `[0, 1]`. -/
theorem sinkPop_sqwsState_mem_Icc [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (γ : ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {t : ℝ} (ht : 0 ≤ t) :
    sinkPop (sqwsState G m rate ω γ Γ t) ∈ Set.Icc (0 : ℝ) 1 :=
  sinkPop_mem_Icc_of_isDensityMatrix (isDensityMatrix_sqwsState G m rate hω γ hΓ ht)

/-- Continuity of the SQWS sink population $t \mapsto p_\phi(\rho(t))$. -/
theorem continuous_sinkPop_sqwsState (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ : ℝ) :
    Continuous (fun τ ↦ sinkPop (sqwsState G m rate ω γ Γ τ)) := by
  simp_rw [sqwsState_eq]
  exact continuous_sinkPop_sqws G m rate ω γ Γ (sqwsInitialState V)

/-- When $\Gamma = 0$ (no sink coupling), the sink population stays identically zero for all
times $t \in \mathbb{R}$. -/
theorem sinkPop_sqwsState_gamma_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ t : ℝ) :
    sinkPop (sqwsState G m rate ω γ 0 t) = 0 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ sinkPop (sqwsState G m rate ω γ 0 τ)) 0 s := by
    intro s
    simp_rw [sqwsState_eq]
    simpa using hasDerivAt_sinkPop_sqws G m rate ω γ 0 (sqwsInitialState V) s
  have heq := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  rw [heq, sinkPop_sqwsState_zero]

/-- When $\Gamma = 0$, the transfer efficiency vanishes identically for all $t \in \mathbb{R}$. -/
theorem transferEfficiency_gamma_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ t : ℝ) :
    transferEfficiency G m rate ω γ 0 t = 0 := by
  rw [transferEfficiency_eq]
  simp [sinkPop_sqwsState_gamma_zero]

/-- Transfer efficiency is nonnegative for all `t ≥ 0` (`main.tex:165-168`, Eq. 10). -/
theorem transferEfficiency_nonneg [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (γ : ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ transferEfficiency G m rate ω γ Γ t := by
  rw [transferEfficiency_eq]
  refine mul_nonneg (inv_nonneg.mpr ht) ?_
  refine intervalIntegral.integral_nonneg ht fun τ hτ ↦ ?_
  exact (sinkPop_sqwsState_mem_Icc G m rate hω γ hΓ hτ.1).1

/-- Transfer efficiency at time $t > 0$ never exceeds the instantaneous sink population $p_\phi(t)$
(`main.tex:165-168`). -/
theorem transferEfficiency_le_sinkPop [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (γ : ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {t : ℝ} (ht : 0 < t) :
    transferEfficiency G m rate ω γ Γ t ≤ sinkPop (sqwsState G m rate ω γ Γ t) := by
  rw [transferEfficiency_eq]
  have hmono := monotoneOn_sinkPop_sqws G m rate hω γ hΓ (isDensityMatrix_sqwsInitialState (V := V))
  have hint_le :
      ∫ τ in (0 : ℝ)..t, sinkPop (sqwsState G m rate ω γ Γ τ) ≤
        ∫ _ in (0 : ℝ)..t, sinkPop (sqwsState G m rate ω γ Γ t) := by
    refine intervalIntegral.integral_mono_on ht.le
      ((continuous_sinkPop_sqwsState G m rate ω γ Γ).intervalIntegrable 0 t)
      intervalIntegrable_const fun τ hτ ↦ ?_
    simp_rw [sqwsState_eq]
    exact hmono hτ.1 ht.le hτ.2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ht.le)
  rwa [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hmul

/-- **Strict Upper Bound on Finite-Time Transfer Efficiency (`main.tex:165`, Footnote 2)**:
Because $p_\phi(0) = 0 < 1$, $p_\phi(\tau) \le 1$, and $p_\phi$ is continuous, the time-averaged
transfer efficiency satisfies $E(\omega, \gamma, t) < 1$ strictly for every finite $t > 0$. -/
theorem transferEfficiency_lt_one [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (γ : ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {t : ℝ} (ht : 0 < t) :
    transferEfficiency G m rate ω γ Γ t < 1 := by
  rw [transferEfficiency_eq]
  have hcont : ContinuousOn (fun τ ↦ 1 - sinkPop (sqwsState G m rate ω γ Γ τ)) (Set.Icc 0 t) :=
    continuousOn_const.sub (continuous_sinkPop_sqwsState G m rate ω γ Γ).continuousOn
  have hpos : 0 < ∫ τ in (0 : ℝ)..t, (1 - sinkPop (sqwsState G m rate ω γ Γ τ)) := by
    refine intervalIntegral.integral_pos ht hcont ?_ ?_
    · intro τ hτ
      have hle := (sinkPop_sqwsState_mem_Icc G m rate hω γ hΓ hτ.1.le).2
      linarith
    · exact ⟨0, ⟨le_rfl, ht.le⟩, by rw [sinkPop_sqwsState_zero]; norm_num⟩
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_sinkPop_sqwsState G m rate ω γ Γ).intervalIntegrable 0 t),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hpos
  have hint_lt : ∫ τ in (0 : ℝ)..t, sinkPop (sqwsState G m rate ω γ Γ τ) < t := by linarith
  calc
    t⁻¹ * ∫ τ in (0 : ℝ)..t, sinkPop (sqwsState G m rate ω γ Γ τ)
        < t⁻¹ * t := mul_lt_mul_of_pos_left hint_lt (inv_pos.mpr ht)
    _ = 1 := inv_mul_cancel₀ ht.ne'

/-- Transfer efficiency is bounded above by $1$ for all $t > 0$ (`main.tex:165-168`). -/
theorem transferEfficiency_le_one [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (γ : ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {t : ℝ} (ht : 0 < t) :
    transferEfficiency G m rate ω γ Γ t ≤ 1 :=
  (transferEfficiency_lt_one G m rate hω γ hΓ ht).le

/-- Transfer efficiency vanishes at $t > 0$ if and only if the sink population vanishes
throughout $[0, t]$ (`main.tex:168`). -/
theorem transferEfficiency_eq_zero_iff [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (γ : ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {t : ℝ} (ht : 0 < t) :
    transferEfficiency G m rate ω γ Γ t = 0 ↔
      ∀ τ ∈ Set.Icc (0 : ℝ) t, sinkPop (sqwsState G m rate ω γ Γ τ) = 0 := by
  constructor
  · intro hE τ hτ
    by_contra hne
    have hnonneg : 0 ≤ sinkPop (sqwsState G m rate ω γ Γ τ) :=
      (sinkPop_sqwsState_mem_Icc G m rate hω γ hΓ hτ.1).1
    have hgt : 0 < sinkPop (sqwsState G m rate ω γ Γ τ) := lt_of_le_of_ne hnonneg (Ne.symm hne)
    have hpos : 0 < ∫ s in (0 : ℝ)..t, sinkPop (sqwsState G m rate ω γ Γ s) := by
      refine intervalIntegral.integral_pos ht
        (continuous_sinkPop_sqwsState G m rate ω γ Γ).continuousOn ?_ ⟨τ, hτ, hgt⟩
      intro s hs
      exact (sinkPop_sqwsState_mem_Icc G m rate hω γ hΓ hs.1.le).1
    have hEpos : 0 < transferEfficiency G m rate ω γ Γ t := by
      rw [transferEfficiency_eq]
      exact mul_pos (inv_pos.mpr ht) hpos
    linarith
  · intro hzero
    rw [transferEfficiency_eq]
    have hint : ∫ τ in (0 : ℝ)..t, sinkPop (sqwsState G m rate ω γ Γ τ) = 0 := by
      have hcongr : ∫ τ in (0 : ℝ)..t, sinkPop (sqwsState G m rate ω γ Γ τ) =
          ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le ht.le] at hτ
        exact hzero τ hτ
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hint, mul_zero]

end SinkPopulationAndEfficiency

section NoSinkAndAppendixA

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Entrywise restriction of the embedded unitary operator $e^{-it\,\mathrm{embed}(H)}$ to the
vertex subspace agrees with $e^{-itH}$. -/
private lemma ctqwOperator_embedVertexOp_some_some (H : Matrix V V ℂ) (t : ℝ) (i j : V) :
    ctqwOperator (embedVertexOp H) t (some i) (some j) = ctqwOperator H t i j := by
  let f : ℝ → Matrix (Option V) (Option V) ℂ := fun s ↦
    embedVertexOp (ctqwOperator H s) + sinkProjector V
  have hderiv : ∀ s : ℝ, ∀ x y : Option V,
      HasDerivAt (fun u ↦ f u x y)
        (((-(Complex.I) • embedVertexOp H) * f s) x y) s := by
    intro s x y
    cases x with
    | none =>
      have hconst : (fun u : ℝ ↦ f u none y) = fun _ ↦ sinkProjector V none y := by
        ext u; simp [f]
      rw [hconst]
      have hmul : ((-(Complex.I) • embedVertexOp H) * f s) none y = 0 := by
        simp [Matrix.mul_apply]
      rw [hmul]
      exact hasDerivAt_const s _
    | some a =>
      cases y with
      | none =>
        have hconst : (fun u : ℝ ↦ f u (some a) none) = fun _ ↦ 0 := by
          ext u; simp [f, sinkProjector_eq, Matrix.single]
        rw [hconst]
        have hmul : ((-(Complex.I) • embedVertexOp H) * f s) (some a) none = 0 := by
          simp only [f, Matrix.mul_add, Matrix.smul_mul, embedVertexOp_mul_sinkProjector,
            Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_zero, add_zero]
          rw [← embedVertexOp_mul]
          simp
        rw [hmul]
        exact hasDerivAt_const s _
      | some b =>
        have hfun : (fun u : ℝ ↦ f u (some a) (some b)) = fun u ↦ ctqwOperator H u a b := by
          ext u; simp [f, sinkProjector_eq, Matrix.single]
        rw [hfun]
        have hctqw : (fun u : ℝ ↦ ctqwOperator H u a b) =
            fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • ((-Complex.I) • H)) a b := by
          ext u
          have hs : (u : ℂ) • ((-Complex.I) • H) = (-(Complex.I * (u : ℂ))) • H := by
            rw [smul_smul]; ring_nf
          rw [ctqwOperator_eq, hs]
        rw [hctqw]
        have hd := hasDerivAt_exp_ofReal_smul_matrix' ((-Complex.I) • H) s a b
        have hrhs : (((-Complex.I) • H) * NormedSpace.exp ((s : ℂ) • ((-Complex.I) • H))) a b =
            (((-(Complex.I) • embedVertexOp H) * f s) (some a) (some b)) := by
          have hs : (s : ℂ) • ((-Complex.I) • H) = (-(Complex.I * (s : ℂ))) • H := by
            rw [smul_smul]; ring_nf
          rw [hs, ← ctqwOperator_eq]
          simp only [f, Matrix.mul_add, Matrix.smul_mul, embedVertexOp_mul_sinkProjector,
            smul_zero, add_zero, ← embedVertexOp_mul, Matrix.smul_apply, embedVertexOp_some_some]
        rwa [hrhs] at hd
  have hmat_eq : ctqwOperator (embedVertexOp H) t = f t := by
    let g : ℝ → Matrix (Option V) (Option V) ℂ := fun s ↦ ctqwOperator (embedVertexOp H) s
    let A : Matrix (Option V) (Option V) ℂ →ₗ[ℂ] Matrix (Option V) (Option V) ℂ :=
      { toFun := fun X ↦ ((-Complex.I) • embedVertexOp H) * X
        map_add' := fun X Y ↦ Matrix.mul_add _ X Y
        map_smul' := fun c X ↦ by simp }
    have hg : ∀ s x y, HasDerivAt (fun u ↦ g u x y) (A (g s) x y) s := by
      intro s x y
      have hfun : (fun u : ℝ ↦ g u x y) =
          fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • ((-Complex.I) • embedVertexOp H)) x y := by
        ext u
        have hs : (u : ℂ) • ((-Complex.I) • embedVertexOp H) =
            (-(Complex.I * (u : ℂ))) • embedVertexOp H := by
          rw [smul_smul]; ring_nf
        rw [show g u = ctqwOperator (embedVertexOp H) u from rfl, ctqwOperator_eq, hs]
      rw [hfun]
      have hd := hasDerivAt_exp_ofReal_smul_matrix' ((-Complex.I) • embedVertexOp H) s x y
      have hrhs : (((-Complex.I) • embedVertexOp H) *
          NormedSpace.exp ((s : ℂ) • ((-Complex.I) • embedVertexOp H))) x y = A (g s) x y := by
        have hs : (s : ℂ) • ((-Complex.I) • embedVertexOp H) =
            (-(Complex.I * (s : ℂ))) • embedVertexOp H := by
          rw [smul_smul]; ring_nf
        rw [hs, ← ctqwOperator_eq]; rfl
      rwa [hrhs] at hd
    have hf0 : f 0 = 1 := by
      ext x y
      cases x <;> cases y <;>
        simp [f, ctqwOperator_eq, NormedSpace.exp_zero, sinkProjector_eq, Matrix.single,
          Matrix.one_apply]
    have hg0 : g 0 = 1 := by
      simp [g, ctqwOperator_eq, NormedSpace.exp_zero]
    have hf_eq := lindbladSemigroup_eq_of_hasDerivAt A f hderiv t
    have hg_eq := lindbladSemigroup_eq_of_hasDerivAt A g hg t
    change g t = f t
    rw [hg_eq, hf_eq, hf0, hg0]
  rw [hmat_eq]
  simp [f, sinkProjector_eq, Matrix.single]

/-- In the pure-quantum no-sink limit ($\omega = 0, \Gamma = 0$), the SQWS marked-vertex
probability coincides with the Childs–Goldstone CTQW search probability
$|\langle m | e^{-it H_{m,\gamma}} | \psi(0) \rangle|^2$ (`main.tex:142, 365-369`). -/
theorem noSinkSuccessProb_omega_zero_eq_ctqwSearchProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate γ t : ℝ) :
    noSinkSuccessProb G m rate 0 γ t = ctqwSearchProb G m γ t := by
  rw [noSinkSuccessProb_eq, markedPop_eq_re_entry, sqwsState_eq, sqwsGenerator_eq,
    qswGenerator_zero, Complex.ofReal_zero, zero_smul, add_zero,
    lindbladSemigroup_unitarySuperop_eq (isHermitian_embedVertexOp_searchHamiltonian G m γ)]
  let U := ctqwOperator (embedVertexOp (searchHamiltonian G m γ)) t
  have hentry :
      (U * sqwsInitialState V * Uᴴ) (some m) (some m) =
        ((‖(ctqwState (searchHamiltonian G m γ) t (uniformSuperposition V)).ofLp m‖ ^ 2 : ℝ) :
          ℂ) := by
    have hmul : (U * sqwsInitialState V * Uᴴ) (some m) (some m) =
        (∑ a : V, U (some m) (some a) * (uniformSuperposition V).ofLp a) *
          star (∑ b : V, U (some m) (some b) * (uniformSuperposition V).ofLp b) := by
      rw [sqwsInitialState_eq_pureState]
      simp only [Matrix.mul_apply, conjTranspose_apply, Cslib.Quantum.pureState_apply,
        Fintype.sum_option, sqwsInitialVec_ofLp_none, sqwsInitialVec_ofLp_some,
        mul_zero, zero_mul, star_zero, zero_add, Finset.sum_const_zero]
      rw [Complex.star_def, map_sum, Finset.sum_mul_sum]
      calc
        ∑ b : V, (∑ a : V, U (some m) (some a) *
              (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ *
                star (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹))) *
            (starRingEnd ℂ) (U (some m) (some b))
            = ∑ b : V, ∑ a : V, U (some m) (some a) *
                (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ *
                  star (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹)) *
                (starRingEnd ℂ) (U (some m) (some b)) := by
              refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_mul _ _ _
        _ = ∑ a : V, ∑ b : V, U (some m) (some a) *
              (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ *
                star (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹)) *
              (starRingEnd ℂ) (U (some m) (some b)) := Finset.sum_comm
        _ = ∑ a : V, ∑ b : V,
              (U (some m) (some a) * (uniformSuperposition V).ofLp a) *
                (starRingEnd ℂ) (U (some m) (some b) * (uniformSuperposition V).ofLp b) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              simp only [uniformSuperposition_ofLp, map_mul, ← Complex.star_def]
              ring
    rw [hmul]
    have hsum_eq :
        ∑ a : V, U (some m) (some a) * (uniformSuperposition V).ofLp a =
          (ctqwState (searchHamiltonian G m γ) t (uniformSuperposition V)).ofLp m := by
      simp only [ctqwState_ofLp, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [U]
      rw [ctqwOperator_embedVertexOp_some_some]
    rw [hsum_eq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hentry, Complex.ofReal_re, ctqwSearchProb_eq]

private lemma trace_mul_markedProjector_re (m : V) (X : Matrix (Option V) (Option V) ℂ) :
    (X * markedProjector V m).trace.re = (X (some m) (some m)).re := by
  rw [markedProjector_eq, Matrix.trace, Fintype.sum_eq_single (some m)]
  · simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
  · intro x hx
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    exact Finset.sum_eq_zero fun y _ ↦ by
      have hne : some m ≠ x := hx.symm
      simp [hne]

/-- **Clarification of Appendix A Eq. (13) (`main.tex:367`)**: In the no-sink regime $\Gamma = 0$,
the literal right-hand side $\mathrm{Re}\,\mathrm{Tr}(\mathcal{E}[\rho(t)]|m\rangle\langle m|)$
equals the time derivative $\frac{d}{dt} P(\omega, \gamma, t)$ of the marked-vertex probability
rather than $P(\omega, \gamma, t)$ itself. -/
theorem hasDerivAt_noSinkSuccessProb_eq_literal_eq13 (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ t : ℝ) :
    HasDerivAt (fun τ ↦ noSinkSuccessProb G m rate ω γ τ)
      ((sqwsGenerator G m rate ω γ 0 (sqwsState G m rate ω γ 0 t) *
        markedProjector V m).trace.re) t := by
  have hfun : (fun τ ↦ noSinkSuccessProb G m rate ω γ τ) =
      fun τ ↦ Complex.reCLM
        (lindbladSemigroup (sqwsGenerator G m rate ω γ 0) τ (sqwsInitialState V)
          (some m) (some m)) := by
    ext τ
    rw [noSinkSuccessProb_eq, markedPop_eq_re_entry, sqwsState_eq]
    rfl
  rw [hfun]
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_lindbladSemigroup_apply (sqwsGenerator G m rate ω γ 0)
      (sqwsInitialState V) t (some m) (some m))
  have hval : Complex.reCLM
      (sqwsGenerator G m rate ω γ 0
        (lindbladSemigroup (sqwsGenerator G m rate ω γ 0) t (sqwsInitialState V))
        (some m) (some m)) =
      (sqwsGenerator G m rate ω γ 0 (sqwsState G m rate ω γ 0 t) *
        markedProjector V m).trace.re := by
    rw [← sqwsState_eq, Complex.reCLM_apply, trace_mul_markedProjector_re]
  rwa [hval] at hd

/-- **Discrepancy Witness for Literal Eq. (13) (`main.tex:367`)**: For every nonempty finite graph
at $\omega = 0, \Gamma = 0, t = 0$, the intended marked-vertex probability is $P(0, \gamma, 0) =
1/|V| > 0$, whereas the literal expression $\mathrm{Re}\,\mathrm{Tr}(\mathcal{E}[\rho(0)]
|m\rangle\langle m|)$ evaluates to $0$. -/
theorem literal_eq13_ne_noSinkSuccessProb_at_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : V) (rate γ : ℝ) :
    noSinkSuccessProb G m rate 0 γ 0 = (Fintype.card V : ℝ)⁻¹ ∧
      (sqwsGenerator G m rate 0 γ 0 (sqwsState G m rate 0 γ 0 0) *
        markedProjector V m).trace.re = 0 ∧
      (sqwsGenerator G m rate 0 γ 0 (sqwsState G m rate 0 γ 0 0) *
        markedProjector V m).trace.re ≠ noSinkSuccessProb G m rate 0 γ 0 := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hprob : noSinkSuccessProb G m rate 0 γ 0 = (Fintype.card V : ℝ)⁻¹ := by
    rw [noSinkSuccessProb_eq, markedPop_eq_re_entry, sqwsState_eq, lindbladSemigroup_zero,
      sqwsInitialState_eq_pureState, Cslib.Quantum.pureState_apply, sqwsInitialVec_ofLp_some]
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_inv, Real.mul_self_sqrt hcard.le]
  have hlit :
      (sqwsGenerator G m rate 0 γ 0 (sqwsState G m rate 0 γ 0 0) *
        markedProjector V m).trace.re = 0 := by
    rw [trace_mul_markedProjector_re, sqwsState_eq, lindbladSemigroup_zero,
      sqwsGenerator_eq, qswGenerator_zero, Complex.ofReal_zero, zero_smul, add_zero,
      unitarySuperop_apply]
    have hcomm_zero :
        (embedVertexOp (searchHamiltonian G m γ) * sqwsInitialState V -
          sqwsInitialState V * embedVertexOp (searchHamiltonian G m γ)) (some m) (some m) = 0 := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_option, embedVertexOp_none_left,
        embedVertexOp_none_right, embedVertexOp_some_some, zero_mul, mul_zero, zero_add,
        sqwsInitialState_eq_pureState, Cslib.Quantum.pureState_apply, sqwsInitialVec_ofLp_some]
      have hsym : ∀ v : V, searchHamiltonian G m γ m v = searchHamiltonian G m γ v m := by
        intro v
        rw [searchHamiltonian_eq]
        have hlap : G.lapMatrix ℂ m v = G.lapMatrix ℂ v m := by
          have h := congrFun (congrFun (G.isSymm_lapMatrix (R := ℂ)).eq v) m
          simpa [Matrix.transpose_apply] using h
        simp [hlap, Matrix.single]
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hsym v]
      ring
    rw [Matrix.smul_apply, hcomm_zero, smul_zero, Complex.zero_re]
  refine ⟨hprob, hlit, ?_⟩
  rw [hlit, hprob]
  exact (inv_pos.mpr hcard).ne

end NoSinkAndAppendixA

section IsomorphismAndVertexTransitivity

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
private lemma degree_iso_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H) (v : V) :
    H.degree (φ v) = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ φ.symm w) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    have h : G.Adj (φ.symm (φ v)) (φ.symm w) := φ.symm.map_rel_iff.mpr hw
    simpa using h
  · intro w₁ _ w₂ _ h
    exact φ.symm.injective h
  · intro u hu
    refine ⟨φ u, ?_, φ.symm_apply_apply u⟩
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact φ.map_rel_iff.mpr hu

private lemma reindex_lapMatrix_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H) :
    Matrix.reindex φ.toEquiv φ.toEquiv (G.lapMatrix ℂ) = H.lapMatrix ℂ := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.lapMatrix,
    Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  have heq : (φ.toEquiv.symm i = φ.toEquiv.symm j) ↔ (i = j) := φ.toEquiv.symm.injective.eq_iff
  have hadj : G.Adj (φ.toEquiv.symm i) (φ.toEquiv.symm j) ↔ H.Adj i j :=
    φ.symm.map_rel_iff (a := i) (b := j)
  have hdeg : G.degree (φ.toEquiv.symm i) = H.degree i := by
    have h := (degree_iso_eq φ (φ.toEquiv.symm i)).symm
    rwa [show φ (φ.toEquiv.symm i) = i from φ.toEquiv.apply_symm_apply i] at h
  simp only [heq, hadj, hdeg]

private lemma reindex_literalAbsorbingLaplacianUnnorm_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H) (m : V) :
    Matrix.reindex φ.toEquiv φ.toEquiv (literalAbsorbingLaplacianUnnorm G m) =
      literalAbsorbingLaplacianUnnorm H (φ m) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, literalAbsorbingLaplacianUnnorm_eq,
    Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, literalAbsorbingAdj_apply,
    SimpleGraph.adjMatrix_apply]
  have heq : (φ.toEquiv.symm i = φ.toEquiv.symm j) ↔ (i = j) := φ.toEquiv.symm.injective.eq_iff
  have hjm : (φ.toEquiv.symm j = m) ↔ (j = φ m) := Equiv.symm_apply_eq φ.toEquiv
  have him : (φ.toEquiv.symm i = m) ↔ (i = φ m) := Equiv.symm_apply_eq φ.toEquiv
  have hadj : G.Adj (φ.toEquiv.symm i) (φ.toEquiv.symm j) ↔ H.Adj i j :=
    φ.symm.map_rel_iff (a := i) (b := j)
  have hdeg : G.degree (φ.toEquiv.symm i) = H.degree i := by
    have h := (degree_iso_eq φ (φ.toEquiv.symm i)).symm
    rwa [show φ (φ.toEquiv.symm i) = i from φ.toEquiv.apply_symm_apply i] at h
  simp only [heq, hjm, him, hadj, hdeg]

/-- The spectral norm $\|D - \hat{A}\|_2$ is invariant under graph isomorphisms. -/
theorem literalAbsorbingLaplacianNorm_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H) (m : V) :
    literalAbsorbingLaplacianNorm H (φ m) = literalAbsorbingLaplacianNorm G m := by
  rw [literalAbsorbingLaplacianNorm_eq, literalAbsorbingLaplacianNorm_eq]
  let U : EuclideanSpace ℝ V ≃ₗᵢ[ℝ] EuclideanSpace ℝ W :=
    { toFun := fun x ↦ (EuclideanSpace.equiv W ℝ).symm (fun w ↦ x.ofLp (φ.symm w))
      invFun := fun y ↦ (EuclideanSpace.equiv V ℝ).symm (fun v ↦ y.ofLp (φ v))
      left_inv := fun x ↦ by ext v; change x.ofLp (φ.symm (φ v)) = x.ofLp v; simp
      right_inv := fun y ↦ by ext w; change y.ofLp (φ (φ.symm w)) = y.ofLp w; simp
      map_add' := fun x₁ x₂ ↦ by ext w; rfl
      map_smul' := fun c x ↦ by ext w; rfl
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        change ∑ w : W, ‖x.ofLp (φ.symm w)‖ ^ 2 = ∑ v : V, ‖x.ofLp v‖ ^ 2
        exact Equiv.sum_comp φ.symm.toEquiv (fun v ↦ ‖x.ofLp v‖ ^ 2) }
  let TG := Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (literalAbsorbingLaplacianUnnorm G m)
  let TH := Matrix.toEuclideanCLM (n := W) (𝕜 := ℝ) (literalAbsorbingLaplacianUnnorm H (φ m))
  have hconj : ∀ y : EuclideanSpace ℝ W, TH y = U (TG (U.symm y)) := by
    intro y
    ext w
    have hmat := reindex_literalAbsorbingLaplacianUnnorm_iso φ m
    have hentry : ∀ w' : W,
        literalAbsorbingLaplacianUnnorm H (φ m) w w' =
          literalAbsorbingLaplacianUnnorm G m (φ.symm w) (φ.symm w') := fun w' ↦ by
      rw [← hmat]; rfl
    change (Matrix.toEuclideanCLM (n := W) (𝕜 := ℝ)
        (literalAbsorbingLaplacianUnnorm H (φ m)) y).ofLp w =
      (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ)
        (literalAbsorbingLaplacianUnnorm G m) (U.symm y)).ofLp (φ.symm w)
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
    change ∑ w' : W, literalAbsorbingLaplacianUnnorm H (φ m) w w' * y.ofLp w' =
      ∑ v : V, literalAbsorbingLaplacianUnnorm G m (φ.symm w) v * y.ofLp (φ v)
    simp_rw [hentry]
    simpa using Equiv.sum_comp φ.symm.toEquiv
      (fun v ↦ literalAbsorbingLaplacianUnnorm G m (φ.symm w) v * y.ofLp (φ v))
  have hle1 : ‖TH‖ ≤ ‖TG‖ := by
    refine ContinuousLinearMap.opNorm_le_bound TH (norm_nonneg TG) fun y ↦ ?_
    rw [hconj y, U.norm_map]
    calc
      ‖TG (U.symm y)‖ ≤ ‖TG‖ * ‖U.symm y‖ := TG.le_opNorm _
      _ = ‖TG‖ * ‖y‖ := by rw [U.symm.norm_map]
  have hle2 : ‖TG‖ ≤ ‖TH‖ := by
    refine ContinuousLinearMap.opNorm_le_bound TG (norm_nonneg TH) fun x ↦ ?_
    have hinv : TG x = U.symm (TH (U x)) := by
      have h := hconj (U x)
      simp only [U.symm_apply_apply] at h
      exact ((U.symm_apply_eq).mpr h).symm
    rw [hinv, U.symm.norm_map]
    calc
      ‖TH (U x)‖ ≤ ‖TH‖ * ‖U x‖ := TH.le_opNorm _
      _ = ‖TH‖ * ‖x‖ := by rw [U.norm_map]
  exact le_antisymm hle1 hle2

/-- The literal SQWS normalization rate `sqwsLiteralRate G m` is invariant under graph
isomorphisms. -/
theorem sqwsLiteralRate_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H) (m : V) :
    sqwsLiteralRate H (φ m) = sqwsLiteralRate G m := by
  rw [sqwsLiteralRate_eq, sqwsLiteralRate_eq, literalAbsorbingLaplacianNorm_iso φ m]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private lemma optionCongr_symm_none (e : V ≃ W) : e.optionCongr.symm none = none := rfl

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private lemma optionCongr_symm_some (e : V ≃ W) (w : W) :
    e.optionCongr.symm (some w) = some (e.symm w) := rfl

/-- Graph isomorphisms intertwine the SQWS semigroup via vertex reindexing on `Option`. -/
theorem reindex_sqwsState_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H)
    (m : V) (rate ω γ Γ t : ℝ) :
    Matrix.reindex φ.toEquiv.optionCongr φ.toEquiv.optionCongr
      (sqwsState G m rate ω γ Γ t) =
        sqwsState H (φ m) rate ω γ Γ t := by
  let e := φ.toEquiv.optionCongr
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  have hR_apply : ∀ X : Matrix (Option V) (Option V) ℂ, R X = Matrix.reindex e e X := fun X ↦
    congrFun (Matrix.coe_reindexAlgEquiv ℂ ℂ e) X
  have hR_conj : ∀ X : Matrix (Option V) (Option V) ℂ, (R X)ᴴ = R Xᴴ := by
    intro X; ext x y
    simp [hR_apply, conjTranspose_apply]
  have hR_single : ∀ a b : Option V, R (Matrix.single a b (1 : ℂ)) =
      Matrix.single (e a) (e b) 1 := by
    intro a b; ext x y
    simp only [hR_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.single,
      Matrix.of_apply]
    have ha : (a = e.symm x) ↔ (e a = x) := Equiv.eq_symm_apply e
    have hb : (b = e.symm y) ↔ (e b = y) := Equiv.eq_symm_apply e
    simp only [ha, hb]
  have hR_lind : ∀ L X : Matrix (Option V) (Option V) ℂ,
      R (lindbladTerm L X) = lindbladTerm (R L) (R X) := by
    intro L X
    rw [lindbladTerm_apply, lindbladTerm_apply, map_sub, map_mul, map_mul, map_smul, map_add,
      map_mul, map_mul, map_mul, map_mul, hR_conj]
  have hR_H : R (embedVertexOp (searchHamiltonian G m γ)) =
      embedVertexOp (searchHamiltonian H (φ m) γ) := by
    ext x y
    rw [hR_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases x with
    | none =>
      rw [optionCongr_symm_none]
      simp
    | some a =>
      cases y with
      | none =>
        rw [optionCongr_symm_none]
        simp
      | some b =>
        rw [optionCongr_symm_some, optionCongr_symm_some]
        have hlap := congrFun (congrFun (reindex_lapMatrix_iso φ) a) b
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hlap
        simp only [embedVertexOp_some_some, searchHamiltonian_eq, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
        have ha : (m = φ.toEquiv.symm a) ↔ (φ m = a) := Equiv.eq_symm_apply φ.toEquiv
        have hb : (m = φ.toEquiv.symm b) ↔ (φ m = b) := Equiv.eq_symm_apply φ.toEquiv
        simp only [hlap, ha, hb]
  have hR_gen : ∀ X : Matrix (Option V) (Option V) ℂ,
      R (sqwsGenerator G m rate ω γ Γ X) =
        sqwsGenerator H (φ m) rate ω γ Γ (R X) := by
    intro X
    rw [sqwsGenerator_eq, sqwsGenerator_eq, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, qswGenerator_apply, qswGenerator_apply,
      map_add, map_add, map_smul, map_smul, map_smul]
    congr 1
    · congr 1
      · congr 1
        rw [unitarySuperop_apply, unitarySuperop_apply, map_smul, map_sub, map_mul, map_mul, hR_H]
      · congr 1
        rw [dissipatorSuperop_apply, dissipatorSuperop_apply, map_sum]
        refine Fintype.sum_equiv (Equiv.prodCongr φ.toEquiv φ.toEquiv) _ _ fun p ↦ ?_
        rw [hR_lind]
        have hJ : R (sqwsJumpOp G m rate p) =
            sqwsJumpOp H (φ m) rate (Equiv.prodCongr φ.toEquiv φ.toEquiv p) := by
          rw [sqwsJumpOp_eq, sqwsJumpOp_eq, map_smul, hR_single]
          have hL := congrFun (congrFun (reindex_literalAbsorbingLaplacianUnnorm_iso φ m)
            (φ p.1)) (φ p.2)
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hL
          have hL' : literalAbsorbingLaplacianUnnorm G m p.1 p.2 =
              literalAbsorbingLaplacianUnnorm H (φ m) (φ p.1) (φ p.2) := by
            have h1 : φ.toEquiv.symm (φ p.1) = p.1 := φ.symm_apply_apply p.1
            have h2 : φ.toEquiv.symm (φ p.2) = p.2 := φ.symm_apply_apply p.2
            rw [h1, h2] at hL
            exact hL
          rw [hL']
          rfl
        rw [hJ]
    · congr 1
      rw [sinkSuperop_eq, sinkSuperop_eq, hR_lind, sinkJumpOp_eq, sinkJumpOp_eq, hR_single]
      rfl
  have hR_init : R (sqwsInitialState V) = sqwsInitialState W := by
    have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
    ext x y
    rw [hR_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases x with
    | none =>
      rw [optionCongr_symm_none]
      simp [sqwsInitialState_eq_pureState, Cslib.Quantum.pureState_apply]
    | some a =>
      cases y with
      | none =>
        rw [optionCongr_symm_none]
        simp [sqwsInitialState_eq_pureState, Cslib.Quantum.pureState_apply]
      | some b =>
        rw [optionCongr_symm_some, optionCongr_symm_some]
        simp [sqwsInitialState_eq_pureState, Cslib.Quantum.pureState_apply, hcard]
  let σ : ℝ → Matrix (Option W) (Option W) ℂ :=
    fun s ↦ R (sqwsState G m rate ω γ Γ s)
  have hderiv : ∀ s x y, HasDerivAt (fun u ↦ σ u x y)
      (sqwsGenerator H (φ m) rate ω γ Γ (σ s) x y) s := by
    intro s x y
    have hfun : (fun u ↦ σ u x y) =
        fun u ↦ lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) u (sqwsInitialState V)
          (e.symm x) (e.symm y) := by
      ext u
      change R (sqwsState G m rate ω γ Γ u) x y = _
      rw [hR_apply, sqwsState_eq]
      rfl
    rw [hfun]
    have hd := hasDerivAt_lindbladSemigroup_apply (sqwsGenerator G m rate ω γ Γ)
      (sqwsInitialState V) s (e.symm x) (e.symm y)
    have hrhs : sqwsGenerator G m rate ω γ Γ
        (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) s (sqwsInitialState V))
        (e.symm x) (e.symm y) =
        sqwsGenerator H (φ m) rate ω γ Γ (σ s) x y := by
      have h := congrFun (congrFun (hR_gen (sqwsState G m rate ω γ Γ s)) x) y
      rw [hR_apply, Matrix.reindex_apply, Matrix.submatrix_apply] at h
      simpa [σ, sqwsState_eq] using h
    rwa [hrhs] at hd
  have heq := lindbladSemigroup_eq_of_hasDerivAt (sqwsGenerator H (φ m) rate ω γ Γ) σ hderiv t
  have hσ0 : σ 0 = sqwsInitialState W := by
    simp only [σ, sqwsState_eq, lindbladSemigroup_zero, hR_init]
  rw [hσ0, ← sqwsState_eq] at heq
  simpa [σ, hR_apply] using heq

/-- Sink population is invariant under graph isomorphisms. -/
theorem sinkPop_sqwsState_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H)
    (m : V) (rate ω γ Γ t : ℝ) :
    sinkPop (sqwsState H (φ m) rate ω γ Γ t) = sinkPop (sqwsState G m rate ω γ Γ t) := by
  rw [sinkPop_eq_re_entry, sinkPop_eq_re_entry, ← reindex_sqwsState_iso φ, Matrix.reindex_apply,
    Matrix.submatrix_apply, optionCongr_symm_none]

/-- Transfer efficiency is invariant under graph isomorphisms (`main.tex:238`). -/
theorem transferEfficiency_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H)
    (m : V) (rate ω γ Γ t : ℝ) :
    transferEfficiency H (φ m) rate ω γ Γ t = transferEfficiency G m rate ω γ Γ t := by
  rw [transferEfficiency_eq, transferEfficiency_eq]
  simp_rw [sinkPop_sqwsState_iso φ]

/-- On any vertex-transitive graph, the SQWS transfer efficiency (with fixed `rate`) is
independent of the choice of marked vertex $m$ (`main.tex:238`). -/
theorem IsVertexTransitive.transferEfficiency_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hvt : IsVertexTransitive G) (m₁ m₂ : V) (rate ω γ Γ t : ℝ) :
    transferEfficiency G m₁ rate ω γ Γ t = transferEfficiency G m₂ rate ω γ Γ t := by
  rw [isVertexTransitive_iff] at hvt
  obtain ⟨φ, hφ⟩ := hvt m₁ m₂
  rw [← hφ, transferEfficiency_iso φ]

/-- On any vertex-transitive graph, the SQWS transfer efficiency with the paper's literal
normalization rate `sqwsLiteralRate G m` is independent of the choice of marked vertex $m$
(`main.tex:238`). -/
theorem IsVertexTransitive.transferEfficiency_literalRate_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] (hvt : IsVertexTransitive G) (m₁ m₂ : V) (ω γ Γ t : ℝ) :
    transferEfficiency G m₁ (sqwsLiteralRate G m₁) ω γ Γ t =
      transferEfficiency G m₂ (sqwsLiteralRate G m₂) ω γ Γ t := by
  rw [isVertexTransitive_iff] at hvt
  obtain ⟨φ, hφ⟩ := hvt m₁ m₂
  rw [← hφ, sqwsLiteralRate_iso φ, transferEfficiency_iso φ]

end IsomorphismAndVertexTransitivity

section DarkStateSharpness

/-- **Sharpness Witness at $\omega = 0$ (Dark-State Trapping on $K_3$)**:
On the complete graph $K_3$ with marked vertex $0$ and $\omega = 0$, the antisymmetric pure state
$|\psi_{\mathrm{dark}}\rangle = \frac{1}{\sqrt{2}}(|1\rangle - |2\rangle)$ defines a valid
density matrix $\rho_{\mathrm{dark}}$ that is stationary under the SQWS generator and maintains
$p_\phi(t) = 0$ for all $t \in \mathbb{R}$. Consequently, asymptotic convergence to the sink
from arbitrary initial density matrices genuinely requires $\omega > 0$ (whereas at $\omega = 0$
it depends on starting from the uniform superposition). -/
theorem exists_darkState_omega_zero_K3 (rate γ Γ : ℝ) :
    ∃ ρ : Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ,
      Cslib.Quantum.IsDensityMatrix ρ ∧
      ∀ t : ℝ,
        lindbladSemigroup (sqwsGenerator (⊤ : SimpleGraph (Fin 3)) 0 rate 0 γ Γ) t ρ = ρ ∧
        sinkPop (lindbladSemigroup (sqwsGenerator (⊤ : SimpleGraph (Fin 3)) 0 rate 0 γ Γ) t ρ) =
          0 := by
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let ψ : EuclideanSpace ℂ (Option (Fin 3)) :=
    (EuclideanSpace.equiv (Option (Fin 3)) ℂ).symm fun x ↦
      match x with
      | none => 0
      | some (0 : Fin 3) => 0
      | some (1 : Fin 3) => c
      | some (2 : Fin 3) => -c
  let ρ : Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ := Cslib.Quantum.pureState ψ
  have hnorm_c : ‖c‖ ^ 2 = (2 : ℝ)⁻¹ := by
    simp only [c, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hnorm_ψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option, Fin.sum_univ_three]
      change ‖(0 : ℂ)‖ ^ 2 + (‖(0 : ℂ)‖ ^ 2 + ‖c‖ ^ 2 + ‖-c‖ ^ 2) = 1
      rw [norm_zero, norm_neg, hnorm_c]
      norm_num
    nlinarith [norm_nonneg ψ]
  have hdm : Cslib.Quantum.IsDensityMatrix ρ := Cslib.Quantum.isDensityMatrix_pureState hnorm_ψ
  have hgen0 : sqwsGenerator (⊤ : SimpleGraph (Fin 3)) 0 rate 0 γ Γ ρ = 0 := by
    rw [sqwsGenerator_eq, LinearMap.add_apply, LinearMap.smul_apply, qswGenerator_zero]
    have hHψ : ∀ i : Fin 3,
        ∑ j : Fin 3, searchHamiltonian (⊤ : SimpleGraph (Fin 3)) 0 γ i j * ψ.ofLp (some j) =
          (3 : ℂ) * ψ.ofLp (some i) := by
      intro i
      rw [Fin.sum_univ_three]
      fin_cases i <;>
        simp [searchHamiltonian_eq, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          Matrix.single, ψ] <;>
        ring
    have hU : unitarySuperop
        (embedVertexOp (searchHamiltonian (⊤ : SimpleGraph (Fin 3)) 0 γ)) ρ = 0 := by
      rw [unitarySuperop_apply]
      have hcomm :
          embedVertexOp (searchHamiltonian (⊤ : SimpleGraph (Fin 3)) 0 γ) * ρ =
            ρ * embedVertexOp (searchHamiltonian (⊤ : SimpleGraph (Fin 3)) 0 γ) := by
        ext x y
        have hLHS :
            (embedVertexOp (searchHamiltonian (⊤ : SimpleGraph (Fin 3)) 0 γ) * ρ) x y =
              (3 : ℂ) * ρ x y := by
          cases x with
          | none =>
            simp [Matrix.mul_apply, ρ, Cslib.Quantum.pureState_apply, ψ]
          | some i =>
            simp only [Matrix.mul_apply, Fintype.sum_option, embedVertexOp_none_right,
              embedVertexOp_some_some, zero_mul, zero_add, ρ, Cslib.Quantum.pureState_apply]
            calc
              ∑ j : Fin 3, searchHamiltonian (⊤ : SimpleGraph (Fin 3)) 0 γ i j *
                    (ψ.ofLp (some j) * star (ψ.ofLp y))
                  = (∑ j : Fin 3, searchHamiltonian (⊤ : SimpleGraph (Fin 3)) 0 γ i j *
                      ψ.ofLp (some j)) * star (ψ.ofLp y) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
              _ = (3 : ℂ) * (ψ.ofLp (some i) * star (ψ.ofLp y)) := by rw [hHψ i]; ring
        have hRHS :
            (ρ * embedVertexOp (searchHamiltonian (⊤ : SimpleGraph (Fin 3)) 0 γ)) x y =
              (3 : ℂ) * ρ x y := by
          cases y with
          | none =>
            simp [Matrix.mul_apply, ρ, Cslib.Quantum.pureState_apply, ψ]
          | some j =>
            simp only [Matrix.mul_apply, Fintype.sum_option, embedVertexOp_none_left,
              embedVertexOp_some_some, mul_zero, zero_add, ρ, Cslib.Quantum.pureState_apply]
            have hstar_sum :
                ∑ i : Fin 3, star (ψ.ofLp (some i)) *
                    searchHamiltonian (⊤ : SimpleGraph (Fin 3)) 0 γ i j =
                  (3 : ℂ) * star (ψ.ofLp (some j)) := by
              have h := congrArg star (hHψ j)
              simp only [Complex.star_def, map_sum, map_mul, map_ofNat] at h
              refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
              have hH_sym := congrFun (congrFun
                (searchHamiltonian_isHermitian (⊤ : SimpleGraph (Fin 3)) 0 γ).eq i) j
              simp only [conjTranspose_apply, Complex.star_def] at hH_sym
              rw [Complex.star_def, ← hH_sym]
              ring
            calc
              ∑ i : Fin 3, (ψ.ofLp x * star (ψ.ofLp (some i))) *
                    searchHamiltonian (⊤ : SimpleGraph (Fin 3)) 0 γ i j
                  = ψ.ofLp x * ∑ i : Fin 3, star (ψ.ofLp (some i)) *
                      searchHamiltonian (⊤ : SimpleGraph (Fin 3)) 0 γ i j := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
              _ = (3 : ℂ) * (ψ.ofLp x * star (ψ.ofLp (some j))) := by rw [hstar_sum]; ring
        rw [hLHS, hRHS]
      rw [hcomm, sub_self, smul_zero]
    have hS : sinkSuperop (Fin 3) 0 ρ = 0 := by
      rw [sinkSuperop_eq, lindbladTerm_apply, sinkJumpOp_eq]
      have hψ0 : ψ.ofLp (some (0 : Fin 3)) = 0 := rfl
      have h1 : Matrix.single (none : Option (Fin 3)) (some 0) (1 : ℂ) * ρ = 0 := by
        ext x y
        simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hz : z = some (0 : Fin 3)
        · subst hz; simp [ρ, Cslib.Quantum.pureState_apply, hψ0]
        · simp [Ne.symm hz]
      have h2 : ρ * (Matrix.single (none : Option (Fin 3)) (some 0) (1 : ℂ))ᴴ = 0 := by
        rw [Matrix.conjTranspose_single, star_one]
        ext x y
        simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hz : z = some (0 : Fin 3)
        · subst hz; simp [ρ, Cslib.Quantum.pureState_apply, hψ0]
        · simp [Ne.symm hz]
      rw [h1, Matrix.zero_mul, Matrix.mul_assoc, h1, Matrix.mul_zero, ← Matrix.mul_assoc, h2,
        Matrix.zero_mul, add_zero, smul_zero, sub_self]
    rw [hU, hS, smul_zero, add_zero]
  refine ⟨ρ, hdm, fun t ↦ ?_⟩
  have hfix := lindbladSemigroup_eq_of_map_eq_zero hgen0 t
  refine ⟨hfix, ?_⟩
  rw [hfix, sinkPop_eq_re_entry]
  simp [ρ, Cslib.Quantum.pureState_apply, ψ]

end DarkStateSharpness

end

end Papers.arxiv_2503_01762
