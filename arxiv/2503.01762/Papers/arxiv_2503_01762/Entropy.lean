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

public import Papers.arxiv_2503_01762.Convergence
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Von Neumann Entropy and $\ell_1$-Norm Coherence in SQWS

This module formalizes the entropy and coherence analysis of Section III.A.1
(`main.tex:298-304, 332`, Eqs. 11–12) of Nzongani, Simonetto, and Di Molfetta (`arXiv:2503.01762`),
reusing `Matrix.vonNeumannEntropy` ($S(\rho) = -\mathrm{Tr}(\rho \ln \rho)$) from
`TauCeti.Analysis.Matrix.Entropy`.

## Main results

- `vonNeumannEntropy_pureState_eq_zero`, `vonNeumannEntropy_eq_zero_iff_isPure`:
  a density matrix has zero Von Neumann entropy if and only if it is a pure state (`main.tex:300`).
- `vonNeumannEntropy_sinkProjector`, `vonNeumannEntropy_sqwsInitialState`,
  `exists_zeroEntropy_ne_sink`:
  both the initial uniform superposition $\rho(0)$ and the sink state $|\phi\rangle\langle\phi|$
  have zero Von Neumann entropy, confirming why entropy alone does not distinguish the sink from
  other pure states (`main.tex:300`).
- `l1Coherence_nonneg`, `l1Coherence_eq_zero_iff_isDiag`, `l1Coherence_sqwsInitialState`,
  `l1Coherence_sinkProjector`, `isPure_and_zeroCoherence_iff_basisProjector`:
  exact $\ell_1$-norm coherence properties (`main.tex:302-304`, Eq. 12), including the exact
  initial value $C_{\ell_1}(\rho(0)) = |V| - 1$ (`main.tex:304`) and the characterization of
  simultaneously pure and zero-coherence density matrices as computational basis projectors.
- `tendsto_l1Coherence_sqwsState_zero`, `tendsto_vonNeumannEntropy_sqwsState_zero`,
  `continuousOn_vonNeumannEntropy_sqwsState`, `exists_max_vonNeumannEntropy_sqwsState`:
  asymptotic vanishing of both coherence and Von Neumann entropy as $t \to \infty$, and existence
  of a finite maximum-entropy time $t_S \ge 0$ (`main.tex:300, 332`).
-/

open scoped Matrix ComplexOrder
open Matrix Filter Topology Finset

namespace Papers.arxiv_2503_01762

public section

section EntropyCharacterization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every pure quantum state $|\psi\rangle\langle\psi|$ (`‖ψ‖ = 1`) has zero Von Neumann entropy
(`main.tex:298-300`, Eq. 11). -/
theorem vonNeumannEntropy_pureState_eq_zero {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    (Cslib.Quantum.pureState ψ).vonNeumannEntropy = 0 := by
  let ρ := Cslib.Quantum.pureState ψ
  have hdm : Cslib.Quantum.IsDensityMatrix ρ := Cslib.Quantum.isDensityMatrix_pureState hψ
  have hH : ρ.IsHermitian := hdm.1.1
  have hidem : ρ * ρ = ρ := by
    have hnorm_sq : ∑ z : ι, star (ψ.ofLp z) * ψ.ofLp z = (1 : ℂ) := by
      have h1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      calc
        ∑ z : ι, star (ψ.ofLp z) * ψ.ofLp z
            = ∑ z : ι, ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ((∑ z : ι, ‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = 1 := by rw [h1]; simp
    ext i j
    simp only [Matrix.mul_apply, ρ, Cslib.Quantum.pureState_apply]
    calc
      ∑ z : ι, ψ.ofLp i * star (ψ.ofLp z) * (ψ.ofLp z * star (ψ.ofLp j))
          = ψ.ofLp i * (∑ z : ι, star (ψ.ofLp z) * ψ.ofLp z) * star (ψ.ofLp j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ ↦ by ring
      _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hnorm_sq, mul_one]
  rw [hH.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have heig : hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := by
    let v : ι → ℂ := ⇑(hH.eigenvectorBasis k)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hnorm1 : ‖hH.eigenvectorBasis k‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
      have h0 : hH.eigenvectorBasis k = 0 := by
        ext i; exact congrFun hv0 i
      rw [h0, norm_zero] at hnorm1
      norm_num at hnorm1
    have hmv : ρ *ᵥ v = (hH.eigenvalues k : ℂ) • v := by
      simpa [v] using hH.mulVec_eigenvectorBasis k
    have hsq_mv : ((hH.eigenvalues k : ℂ) ^ 2) • v = (hH.eigenvalues k : ℂ) • v := by
      calc
        ((hH.eigenvalues k : ℂ) ^ 2) • v
            = (hH.eigenvalues k : ℂ) • ((hH.eigenvalues k : ℂ) • v) := by
              rw [smul_smul, sq]
        _ = (hH.eigenvalues k : ℂ) • (ρ *ᵥ v) := by rw [← hmv]
        _ = ρ *ᵥ ((hH.eigenvalues k : ℂ) • v) := by rw [Matrix.mulVec_smul]
        _ = ρ *ᵥ (ρ *ᵥ v) := by rw [← hmv]
        _ = (ρ * ρ) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = (hH.eigenvalues k : ℂ) • v := by rw [hidem, hmv]
    have hex : ∃ i : ι, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    obtain ⟨i, hi⟩ := hex
    have hval := congrFun hsq_mv i
    simp only [Pi.smul_apply, smul_eq_mul] at hval
    have hsub : ((hH.eigenvalues k : ℂ) ^ 2 - (hH.eigenvalues k : ℂ)) * v i = 0 := by
      linear_combination hval
    have hpoly_c : (hH.eigenvalues k : ℂ) ^ 2 - (hH.eigenvalues k : ℂ) = 0 :=
      (mul_eq_zero.mp hsub).resolve_right hi
    have hpoly : hH.eigenvalues k * (hH.eigenvalues k - 1) = 0 := by
      have hre := congrArg Complex.re hpoly_c
      simp only [Complex.sub_re, Complex.zero_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      linarith
    rcases mul_eq_zero.mp hpoly with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases heig with h0 | h1
  · rw [h0, Real.negMulLog_zero]
  · rw [h1, Real.negMulLog_one]

/-- A density matrix has zero Von Neumann entropy if and only if it is a pure state
(`main.tex:298-300`). -/
theorem vonNeumannEntropy_eq_zero_iff_isPure {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ρ.vonNeumannEntropy = 0 ↔
      ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ ρ = Cslib.Quantum.pureState ψ := by
  constructor
  · intro hS0
    have hH : ρ.IsHermitian := hρ.1.1
    have hnonneg : ∀ k : ι, 0 ≤ hH.eigenvalues k := hρ.1.eigenvalues_nonneg
    have hsum_ev : ∑ k : ι, hH.eigenvalues k = 1 := by
      have htr := hH.trace_eq_sum_eigenvalues
      rw [hρ.2] at htr
      have hre := congrArg Complex.re htr
      simpa [Complex.re_sum] using hre.symm
    have hle1 : ∀ k : ι, hH.eigenvalues k ≤ 1 := fun k ↦ by
      have h := Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ k)
      linarith
    rw [hH.vonNeumannEntropy_eq_sum_negMulLog] at hS0
    have hev_zero_or_one : ∀ k : ι, hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := by
      intro k
      have hk0 : Real.negMulLog (hH.eigenvalues k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          Real.negMulLog_nonneg (hnonneg j) (hle1 j)).mp hS0 k (Finset.mem_univ k)
      rw [Real.negMulLog_def] at hk0
      simp only [neg_mul, neg_eq_zero, mul_eq_zero] at hk0
      rcases hk0 with h0 | hlog
      · exact Or.inl h0
      · rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1
        · exact Or.inl h0
        · exact Or.inr h1
        · linarith [hnonneg k]
    let T : Finset ι := Finset.univ.filter fun k ↦ hH.eigenvalues k = 1
    have hcard_T : (T.card : ℝ) = 1 := by
      have hsum_T : ∑ k : ι, hH.eigenvalues k =
          ∑ k : ι, if hH.eigenvalues k = 1 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases hev_zero_or_one k with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hsum_ev] at hsum_T
      have hcard_eq : ∑ k : ι, (if hH.eigenvalues k = 1 then (1 : ℝ) else 0) = (T.card : ℝ) := by
        simp [T]
      linarith
    have hcard_nat : T.card = 1 := by exact_mod_cast hcard_T
    obtain ⟨k₀, hk₀_eq⟩ := Finset.card_eq_one.mp hcard_nat
    have hk₀_val : hH.eigenvalues k₀ = 1 := by
      have hmem : k₀ ∈ T := by rw [hk₀_eq]; exact Finset.mem_singleton_self k₀
      exact (Finset.mem_filter.mp hmem).2
    have hother : ∀ k : ι, k ≠ k₀ → hH.eigenvalues k = 0 := by
      intro k hk
      rcases hev_zero_or_one k with h0 | h1
      · exact h0
      · have hmem : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩
        rw [hk₀_eq, Finset.mem_singleton] at hmem
        exact (hk hmem).elim
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    let ψ : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm fun i ↦ U i k₀
    have hnorm_ψ : ‖ψ‖ = 1 := by
      have hU_mem := hH.eigenvectorUnitary.2.1
      have hentry : (Uᴴ * U) k₀ k₀ = 1 := by
        change (star U * U) k₀ k₀ = 1
        rw [hU_mem, Matrix.one_apply_eq]
      have hsq : ‖ψ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hre := congrArg Complex.re hentry
        simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ‖U i k₀‖ ^ 2 = (star (U i k₀) * U i k₀).re
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      nlinarith [norm_nonneg ψ]
    refine ⟨ψ, hnorm_ψ, ?_⟩
    ext i j
    rw [hH.apply_eq_sum_eigenvalues i j, Finset.sum_eq_single k₀]
    · simp only [hk₀_val, RCLike.ofReal_one, one_mul, Cslib.Quantum.pureState_apply]
      rfl
    · intro k _ hk
      simp [hother k hk]
    · intro h; exact (h (Finset.mem_univ k₀)).elim
  · rintro ⟨ψ, hψ, rfl⟩
    exact vonNeumannEntropy_pureState_eq_zero hψ

end EntropyCharacterization

section CoherenceAndSQWSEntropy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The pure sink state $|\phi\rangle\langle\phi|$ has zero Von Neumann entropy (`main.tex:300`). -/
theorem vonNeumannEntropy_sinkProjector :
    (sinkProjector V).vonNeumannEntropy = 0 := by
  rw [sinkProjector_eq_pureState]
  refine vonNeumannEntropy_pureState_eq_zero ?_
  let f : Option V → ℂ := Pi.single (M := fun _ : Option V ↦ ℂ) none 1
  have hsq : ‖(EuclideanSpace.equiv (Option V) ℂ).symm f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    change ‖f none‖ ^ 2 + ∑ v : V, ‖f (some v)‖ ^ 2 = 1
    simp [f]
  nlinarith [norm_nonneg ((EuclideanSpace.equiv (Option V) ℂ).symm f)]

/-- The initial SQWS uniform superposition $\rho(0)$ has zero Von Neumann entropy
(`main.tex:300`). -/
theorem vonNeumannEntropy_sqwsInitialState [Nonempty V] :
    (sqwsInitialState V).vonNeumannEntropy = 0 := by
  rw [sqwsInitialState_eq_pureState]
  exact vonNeumannEntropy_pureState_eq_zero norm_sqwsInitialVec

/-- **Non-Injectivity Witness for Von Neumann Entropy (`main.tex:300`)**: On any nonempty finite
graph, the initial state $\rho(0)$ is a valid density matrix with zero Von Neumann entropy that is
distinct from the sink state $|\phi\rangle\langle\phi|$. -/
theorem exists_zeroEntropy_ne_sink [Nonempty V] :
    ∃ ρ : Matrix (Option V) (Option V) ℂ,
      Cslib.Quantum.IsDensityMatrix ρ ∧
      ρ.vonNeumannEntropy = 0 ∧
      ρ ≠ sinkProjector V := by
  refine ⟨sqwsInitialState V, isDensityMatrix_sqwsInitialState,
    vonNeumannEntropy_sqwsInitialState, ?_⟩
  intro heq
  have h0 := congrFun (congrFun heq none) none
  simp [sqwsInitialState_eq_pureState, Cslib.Quantum.pureState_apply, sinkProjector_eq] at h0

/-- $\ell_1$-norm coherence is always nonnegative (`main.tex:302`, Eq. 12). -/
theorem l1Coherence_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    0 ≤ l1Coherence ρ := by
  rw [l1Coherence_eq]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs <;> positivity

/-- $\ell_1$-norm coherence vanishes if and only if $\rho$ is diagonal in the computational basis
(`main.tex:302`). -/
theorem l1Coherence_eq_zero_iff_isDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) :
    l1Coherence ρ = 0 ↔ ∀ i j : ι, i ≠ j → ρ i j = 0 := by
  rw [l1Coherence_eq]
  constructor
  · intro h0 i j hij
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp h0 i (Finset.mem_univ i)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
      split_ifs <;> positivity).mp hi0 j (Finset.mem_univ j)
    rw [ite_eq_left hij] at hj0
    exact norm_eq_zero.mp hj0
  · intro hdiag
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · rw [hdiag i j hij, norm_zero]
    · rfl

/-- **Exact Initial Coherence (`main.tex:304`)**: The $\ell_1$-norm coherence of the initial
uniform superposition $\rho(0) = |\psi(0)\rangle\langle\psi(0)|$ equals $|V| - 1$. -/
theorem l1Coherence_sqwsInitialState [Nonempty V] :
    l1Coherence (sqwsInitialState V) = (Fintype.card V : ℝ) - 1 := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hentry : ∀ u v : V,
      ‖sqwsInitialState V (some u) (some v)‖ = (Fintype.card V : ℝ)⁻¹ := by
    intro u v
    rw [sqwsInitialState_eq_pureState, Cslib.Quantum.pureState_apply]
    simp only [sqwsInitialVec_ofLp_some, norm_mul, norm_star, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← mul_inv, Real.mul_self_sqrt hcard.le]
  rw [l1Coherence_eq, Fintype.sum_option]
  have hnone_row : ∑ y : Option V,
      (if (none : Option V) ≠ y then ‖sqwsInitialState V none y‖ else 0) = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs
    · simp [sqwsInitialState_eq_pureState, Cslib.Quantum.pureState_apply]
    · rfl
  rw [hnone_row, zero_add]
  have hrow : ∀ u : V,
      ∑ y : Option V, (if some u ≠ y then ‖sqwsInitialState V (some u) y‖ else 0) =
        ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ)⁻¹ := by
    intro u
    rw [Fintype.sum_option]
    have hnone : (if some u ≠ (none : Option V) then ‖sqwsInitialState V (some u) none‖ else 0) =
        0 := by
      simp [sqwsInitialState_eq_pureState, Cslib.Quantum.pureState_apply]
    rw [hnone, zero_add]
    have hinner : ∑ v : V, (if some u ≠ some v then ‖sqwsInitialState V (some u) (some v)‖ else 0) =
        ∑ v : V, if v ≠ u then (Fintype.card V : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hentry u v]
      by_cases huv : u = v
      · subst huv; simp
      · have hvu : v ≠ u := Ne.symm huv
        simp [huv, hvu]
    rw [hinner]
    have hcnt : ∑ v : V, (if v ≠ u then (Fintype.card V : ℝ)⁻¹ else 0) =
        ((Finset.univ.erase u).card : ℝ) * (Fintype.card V : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun v : V ↦ v ≠ u) = Finset.univ.erase u := by
        ext v; simp [Finset.mem_erase]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [hcnt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos), Nat.cast_one]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard.ne']

/-- The pure sink state $|\phi\rangle\langle\phi|$ has zero $\ell_1$-norm coherence
(`main.tex:302-304`). -/
theorem l1Coherence_sinkProjector :
    l1Coherence (sinkProjector V) = 0 := by
  rw [l1Coherence_eq_zero_iff_isDiag]
  intro x y hxy
  rw [sinkProjector_eq, Matrix.single, Matrix.of_apply]
  split_ifs with h
  · exact (hxy (h.1.symm.trans h.2)).elim
  · rfl

/-- A density matrix has both zero Von Neumann entropy and zero $\ell_1$-norm coherence if and only
if it is a computational-basis projector $|x\rangle\langle x|$ (`main.tex:300-304`). -/
theorem isPure_and_zeroCoherence_iff_basisProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ρ.vonNeumannEntropy = 0 ∧ l1Coherence ρ = 0 ↔
      ∃ x : ι, ρ = Matrix.single x x 1 := by
  constructor
  · rintro ⟨hS, hC⟩
    rw [vonNeumannEntropy_eq_zero_iff_isPure hρ] at hS
    rw [l1Coherence_eq_zero_iff_isDiag] at hC
    obtain ⟨ψ, hψ, rfl⟩ := hS
    have hex : ∃ x : ι, ψ.ofLp x ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ψ = 0 := by ext i; exact h i
      rw [h0, norm_zero] at hψ
      norm_num at hψ
    obtain ⟨x, hx⟩ := hex
    have hother : ∀ y : ι, y ≠ x → ψ.ofLp y = 0 := by
      intro y hy
      have h0 := hC y x hy
      rw [Cslib.Quantum.pureState_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_right (star_ne_zero.mpr hx)
    have hnormx : ‖ψ.ofLp x‖ ^ 2 = 1 := by
      have h1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single x] at h1
      · exact h1
      · intro y _ hy; simp [hother y hy]
      · intro h; exact (h (Finset.mem_univ x)).elim
    refine ⟨x, ?_⟩
    ext i j
    rw [Cslib.Quantum.pureState_apply, Matrix.single, Matrix.of_apply]
    by_cases hi : x = i
    · subst hi
      by_cases hj : x = j
      · subst hj
        simp only [and_self, ↓reduceIte]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnormx,
          Complex.ofReal_one]
      · simp [hj, hother j (Ne.symm hj)]
    · simp [hi, hother i (Ne.symm hi)]
  · rintro ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · let f : ι → ℂ := Pi.single (M := fun _ : ι ↦ ℂ) x 1
      let ψ : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm f
      have hnorm : ‖ψ‖ = 1 := by
        have hsq : ‖ψ‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single x]
          · change ‖f x‖ ^ 2 = 1; simp [f]
          · intro y _ hy; change ‖f y‖ ^ 2 = 0; simp [f, hy]
          · intro h; exact (h (Finset.mem_univ x)).elim
        nlinarith [norm_nonneg ψ]
      have hpure : Matrix.single x x (1 : ℂ) = Cslib.Quantum.pureState ψ := by
        ext i j
        rw [Matrix.single, Matrix.of_apply, Cslib.Quantum.pureState_apply]
        change (if x = i ∧ x = j then (1 : ℂ) else 0) = f i * star (f j)
        by_cases hi : i = x
        · subst hi
          by_cases hj : j = i
          · subst hj; simp [f]
          · simp [f, hj, Ne.symm hj]
        · simp [f, hi, Ne.symm hi]
      rw [hpure]
      exact vonNeumannEntropy_pureState_eq_zero hnorm
    · rw [l1Coherence_eq_zero_iff_isDiag]
      intro i j hij
      rw [Matrix.single, Matrix.of_apply]
      split_ifs with h
      · exact (hij (h.1.symm.trans h.2)).elim
      · rfl

private lemma continuous_l1Coherence {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (l1Coherence : Matrix ι ι ℂ → ℝ) := by
  have hsum : ∀ s : Finset ι, ∀ f : ι → Matrix ι ι ℂ → ℝ,
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun ρ ↦ ∑ i ∈ s, f i ρ) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
  have hfun : (l1Coherence : Matrix ι ι ℂ → ℝ) =
      fun ρ ↦ ∑ i : ι, ∑ j : ι, if i ≠ j then ‖ρ i j‖ else 0 := by
    ext ρ; exact l1Coherence_eq ρ
  rw [hfun]
  refine hsum Finset.univ _ fun i _ ↦ hsum Finset.univ _ fun j _ ↦ ?_
  by_cases hij : i ≠ j
  · simp_rw [ite_eq_left hij]
    exact continuous_norm.comp ((continuous_apply j).comp (continuous_apply i))
  · simp_rw [ite_eq_right hij]
    exact continuous_const

/-- Continuity of the SQWS $\ell_1$-norm coherence $t \mapsto C_{\ell_1}(\rho(t))$. -/
theorem continuous_l1Coherence_sqwsState (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ : ℝ) :
    Continuous (fun t ↦ l1Coherence (sqwsState G m rate ω γ Γ t)) := by
  simp_rw [sqwsState_eq]
  exact continuous_l1Coherence.comp (continuous_lindbladSemigroup _ _)

/-- **Asymptotic Coherence Decay (`main.tex:300-304`)**: On any finite connected graph with
`rate ≠ 0`, `ω ≥ 0`, and `Γ > 0`, the SQWS $\ell_1$-norm coherence converges to $0$ as
$t \to \infty$. -/
theorem tendsto_l1Coherence_sqwsState_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (m : V) {rate : ℝ} (hrate : rate ≠ 0) {ω : ℝ} (hω : 0 ≤ ω)
    (γ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun t ↦ l1Coherence (sqwsState G m rate ω γ Γ t)) atTop (𝓝 0) := by
  rw [← l1Coherence_sinkProjector (V := V)]
  exact (continuous_l1Coherence.tendsto _).comp
    (tendsto_sqwsState_sinkProjector hG m hrate hω γ hΓ)

/-- Continuity of the SQWS Von Neumann entropy $t \mapsto S(\rho(t))$ on $[0, \infty)$. -/
theorem continuousOn_vonNeumannEntropy_sqwsState [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : V) (rate : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (γ : ℝ)
    {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    ContinuousOn (fun t ↦ (sqwsState G m rate ω γ Γ t).vonNeumannEntropy) (Set.Ici 0) := by
  have hmaps : Set.MapsTo (fun t ↦ sqwsState G m rate ω γ Γ t) (Set.Ici 0)
      {A : Matrix (Option V) (Option V) ℂ | A.IsHermitian} := fun t ht ↦
    (isDensityMatrix_sqwsState G m rate hω γ hΓ ht).1.1
  have hcont_s : Continuous (fun t ↦ sqwsState G m rate ω γ Γ t) := by
    simp_rw [sqwsState_eq]
    exact continuous_lindbladSemigroup _ _
  exact (Matrix.continuousOn_vonNeumannEntropy (n := Option V) (𝕜 := ℂ)).comp
    hcont_s.continuousOn hmaps

/-- **Asymptotic Entropy Decay (`main.tex:300`)**: On any finite connected graph with `rate ≠ 0`,
`ω ≥ 0`, and `Γ > 0`, the SQWS Von Neumann entropy $S(\rho(t))$ converges to $0$ as
$t \to \infty$. -/
theorem tendsto_vonNeumannEntropy_sqwsState_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (m : V) {rate : ℝ} (hrate : rate ≠ 0) {ω : ℝ} (hω : 0 ≤ ω)
    (γ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun t ↦ (sqwsState G m rate ω γ Γ t).vonNeumannEntropy) atTop (𝓝 0) := by
  have : Nonempty V := hG.nonempty
  have hlim := tendsto_sqwsState_sinkProjector hG m hrate hω γ hΓ
  have hcont_at : ContinuousWithinAt
      (Matrix.vonNeumannEntropy : Matrix (Option V) (Option V) ℂ → ℝ)
      {A | A.IsHermitian} (sinkProjector V) :=
    Matrix.continuousOn_vonNeumannEntropy (sinkProjector V)
      (isDensityMatrix_sinkProjector (V := V)).1.1
  have hlim_within : Tendsto (fun t ↦ sqwsState G m rate ω γ Γ t) atTop
      (𝓝[{A | A.IsHermitian}] (sinkProjector V)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hlim, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (isDensityMatrix_sqwsState G m rate hω γ hΓ.le ht).1.1
  rw [← vonNeumannEntropy_sinkProjector (V := V)]
  exact hcont_at.tendsto.comp hlim_within

/-- **Existence of Maximum-Entropy Time $t_S$ (`main.tex:300, 332`)**: Because $S(\rho(t)) \ge 0$
is continuous on $[0, \infty)$ and $S(\rho(t)) \to 0$ as $t \to \infty$, the SQWS Von Neumann
entropy attains a global maximum over $[0, \infty)$ at some finite time $t_S \ge 0$. -/
theorem exists_max_vonNeumannEntropy_sqwsState {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (m : V) {rate : ℝ} (hrate : rate ≠ 0) {ω : ℝ} (hω : 0 ≤ ω)
    (γ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) :
    ∃ tS : ℝ, 0 ≤ tS ∧ ∀ t : ℝ, 0 ≤ t →
      (sqwsState G m rate ω γ Γ t).vonNeumannEntropy ≤
        (sqwsState G m rate ω γ Γ tS).vonNeumannEntropy := by
  have : Nonempty V := hG.nonempty
  let f : ℝ → ℝ := fun t ↦ (sqwsState G m rate ω γ Γ t).vonNeumannEntropy
  have hf_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := fun t ht ↦ by
    have hdm := isDensityMatrix_sqwsState G m rate hω γ hΓ.le ht
    refine hdm.1.vonNeumannEntropy_nonneg ?_
    rw [hdm.2]; simp
  by_cases hall : ∀ t : ℝ, 0 ≤ t → f t = 0
  · exact ⟨0, le_rfl, fun t ht ↦ by change f t ≤ f 0; rw [hall t ht, hall 0 le_rfl]⟩
  · push Not at hall
    obtain ⟨t₀, ht₀, hne⟩ := hall
    have hpos : 0 < f t₀ := lt_of_le_of_ne (hf_nonneg t₀ ht₀) (Ne.symm hne)
    have hlim := tendsto_vonNeumannEntropy_sqwsState_zero hG m hrate hω γ hΓ
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M₀, hM₀⟩ := hlim (f t₀) hpos
    let M : ℝ := max t₀ M₀
    have hM_nonneg : 0 ≤ M := le_trans ht₀ (le_max_left _ _)
    have hcont : ContinuousOn f (Set.Icc 0 M) :=
      (continuousOn_vonNeumannEntropy_sqwsState G m rate hω γ hΓ.le).mono Set.Icc_subset_Ici_self
    obtain ⟨tS, htS_mem, htS_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hM_nonneg⟩ hcont
    refine ⟨tS, htS_mem.1, fun t ht ↦ ?_⟩
    by_cases htM : t ≤ M
    · exact htS_max ⟨ht, htM⟩
    · push Not at htM
      have hdist := hM₀ t (le_trans (le_max_right _ _) htM.le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg t ht)] at hdist
      have ht₀_le : f t₀ ≤ f tS := htS_max ⟨ht₀, le_max_left _ _⟩
      linarith

end CoherenceAndSQWSEntropy

end

end Papers.arxiv_2503_01762
