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

public import Papers.arxiv_2503_01762.SQWS

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Asymptotic Convergence of Stochastic Quantum Walk Search to the Sink State

This module proves the asymptotic sink-absorption theorem stated in Section III.A.1
(`main.tex:300`) of Nzongani, Simonetto, and Di Molfetta (`arXiv:2503.01762`): for every finite
connected graph $G$, marked vertex $m$, nonzero classical rate, positive sink coupling $\Gamma > 0$,
and interpolation parameter $\omega \in [0, 1]$, the SQWS trajectory $\rho(t)$ starting from the
uniform superposition converges to the pure sink state $|\phi\rangle\langle\phi|$ as
$t \to \infty$, so $p_\phi(t) \to 1$ and $E(\omega, \gamma, t) \to 1$.

## Main results

- `norm_sq_le_diag_mul_diag_of_posSemidef`, `entry_eq_zero_of_diag_left_eq_zero`,
  `eq_sinkProjector_of_sinkPop_eq_one`:
  Cauchy–Schwarz off-diagonal bound for positive semidefinite complex matrices and uniqueness of
  the sink state among unit-sink-population density matrices.
- `tendsto_sqws_sinkProjector_of_omega_pos`:
  for **any** initial density matrix $\rho_0$, connected $G$, $\omega > 0$, $\mathrm{rate} \neq 0$,
  and $\Gamma > 0$, the SQWS trajectory converges to $|\phi\rangle\langle\phi|$ as $t \to \infty$
  (LaSalle compactness plus graph-connectivity propagation of zero vertex populations).
- `tendsto_sqwsState_sinkProjector_of_omega_zero`:
  at $\omega = 0$, for connected $G$, $\Gamma > 0$, and the uniform initial state
  `sqwsInitialState V`, $\rho(t) \to |\phi\rangle\langle\phi|$ as $t \to \infty$ (effective
  non-Hermitian Schrödinger reduction, orthogonality to the Laplacian dark subspace, and linear
  independence of distinct complex exponentials).
- `tendsto_sqwsState_sinkProjector`, `tendsto_sinkPop_sqwsState_one`,
  `tendsto_transferEfficiency_one`:
  unified convergence $\rho(t) \to |\phi\rangle\langle\phi|$, $p_\phi(t) \to 1$, and Cesàro
  transfer efficiency $E(\omega, \gamma, t) \to 1$ for all $\omega \in [0, 1]$ (`main.tex:300`).
-/

open scoped Matrix ComplexOrder
open Matrix Filter Topology Finset

namespace Papers.arxiv_2503_01762

public section

section PosSemidefBounds

private lemma continuous_sum_finset {α β M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset β) (f : β → α → M)
    (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma tendsto_sum_finset {α β M : Type*} {l : Filter α} [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset β) (f : β → α → M) (g : β → M)
    (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 (g b))) :
    Tendsto (fun a ↦ ∑ b ∈ s, f b a) l (𝓝 (∑ b ∈ s, g b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Off-diagonal Cauchy–Schwarz bound for positive semidefinite complex matrices:
$|\rho_{ij}|^2 \le \mathrm{Re}(\rho_{ii})\,\mathrm{Re}(\rho_{jj})$. -/
theorem norm_sq_le_diag_mul_diag_of_posSemidef {ι : Type*} [Finite ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (i j : ι) :
    ‖ρ i j‖ ^ 2 ≤ (ρ i i).re * (ρ j j).re := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hi : 0 ≤ (ρ i i).re := diag_re_nonneg_of_posSemidef hρ i
  have hj : 0 ≤ (ρ j j).re := diag_re_nonneg_of_posSemidef hρ j
  by_cases hij : i = j
  · subst hij
    have him : (ρ i i).im = 0 := diag_im_eq_zero_of_posSemidef hρ i
    have hval : ρ i i = ((ρ i i).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
    simp
  · by_cases hzero : ρ i j = 0
    · rw [hzero, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hi hj
    · have hnorm_pos : 0 < ‖ρ i j‖ := norm_pos_iff.mpr hzero
      let u : ℂ := -((star (ρ i j)) / ((‖ρ i j‖ : ℝ) : ℂ))
      have hρji : ρ j i = star (ρ i j) := by
        have h := congrFun (congrFun hρ.1.eq j) i
        simpa [conjTranspose_apply] using h.symm
      have hu_norm : star u * u = 1 := by
        simp only [u, star_neg, star_div₀, star_star, neg_mul_neg, div_mul_div_comm]
        rw [Complex.star_def, Complex.conj_ofReal, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          ← Complex.ofReal_mul, ← sq]
        exact div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hnorm_pos.ne'))
      have hcross1 : ρ i j * u = -((‖ρ i j‖ : ℝ) : ℂ) := by
        simp only [u, mul_neg, mul_div_assoc']
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
      have hcross2 : star u * ρ j i = -((‖ρ i j‖ : ℝ) : ℂ) := by
        rw [hρji]
        have h := congrArg star hcross1
        simp only [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal] at h
        simpa [mul_comm, Complex.star_def] using h
      have hquad : ∀ t : ℝ, 0 ≤ (ρ i i).re * t ^ 2 - 2 * ‖ρ i j‖ * t + (ρ j j).re := by
        intro t
        let v : ι → ℂ := fun x ↦ (if x = i then (t : ℂ) else 0) + (if x = j then u else 0)
        have hpsd := (Complex.le_def.mp (hρ.dotProduct_mulVec_nonneg v)).1
        have hvi : v i = (t : ℂ) := by simp [v, hij]
        have hvj : v j = u := by simp [v, Ne.symm hij]
        have hmv : ∀ a : ι, (ρ *ᵥ v) a = ρ a i * (t : ℂ) + ρ a j * u := by
          intro a
          rw [mulVec, dotProduct]
          have hfin : ∑ b : ι, ρ a b * v b =
              ∑ b ∈ ({i, j} : Finset ι), ρ a b * v b := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
            simp [v, hb.1, hb.2]
          rw [hfin, Finset.sum_pair hij, hvi, hvj]
        have hdot : star v ⬝ᵥ ρ *ᵥ v =
            ((t ^ 2 : ℝ) : ℂ) * ρ i i + (t : ℂ) * (ρ i j * u + star u * ρ j i) +
              (star u * u) * ρ j j := by
          rw [dotProduct]
          simp only [Pi.star_apply]
          have hfin : ∑ a : ι, star (v a) * (ρ *ᵥ v) a =
              ∑ a ∈ ({i, j} : Finset ι), star (v a) * (ρ *ᵥ v) a := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
            simp [v, ha.1, ha.2]
          rw [hfin, Finset.sum_pair hij, hvi, hvj, hmv i, hmv j]
          simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
          ring
        rw [hdot, hu_norm, one_mul, hcross1, hcross2] at hpsd
        simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re] at hpsd
        linarith
      by_cases hi0 : (ρ i i).re = 0
      · have hbad := hquad (((ρ j j).re + 1) / (2 * ‖ρ i j‖))
        rw [hi0, zero_mul, zero_sub] at hbad
        have hcancel : 2 * ‖ρ i j‖ * (((ρ j j).re + 1) / (2 * ‖ρ i j‖)) = (ρ j j).re + 1 :=
          mul_div_cancel₀ _ (by positivity)
        linarith
      · have hipos : 0 < (ρ i i).re := lt_of_le_of_ne hi (Ne.symm hi0)
        have hmin := hquad (‖ρ i j‖ / (ρ i i).re)
        have hmul := mul_nonneg hipos.le hmin
        have hsimp : (ρ i i).re *
            ((ρ i i).re * (‖ρ i j‖ / (ρ i i).re) ^ 2 -
              2 * ‖ρ i j‖ * (‖ρ i j‖ / (ρ i i).re) + (ρ j j).re) =
            (ρ i i).re * (ρ j j).re - ‖ρ i j‖ ^ 2 := by
          field_simp [hipos.ne']
          ring
        linarith

/-- If a diagonal entry of a PSD matrix vanishes, its entire row vanishes. -/
theorem entry_eq_zero_of_diag_left_eq_zero {ι : Type*} [Finite ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) {i : ι} (hi : (ρ i i).re = 0) (j : ι) :
    ρ i j = 0 := by
  have hsq := norm_sq_le_diag_mul_diag_of_posSemidef hρ i j
  rw [hi, zero_mul] at hsq
  have hle : ‖ρ i j‖ ^ 2 ≤ 0 := hsq
  have hge : 0 ≤ ‖ρ i j‖ ^ 2 := sq_nonneg _
  have heq : ‖ρ i j‖ ^ 2 = 0 := le_antisymm hle hge
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp heq)

/-- If a diagonal entry of a PSD matrix vanishes, its entire column vanishes. -/
theorem entry_eq_zero_of_diag_right_eq_zero {ι : Type*} [Finite ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) {j : ι} (hj : (ρ j j).re = 0) (i : ι) :
    ρ i j = 0 := by
  have hrow := entry_eq_zero_of_diag_left_eq_zero hρ hj i
  have h := congrFun (congrFun hρ.1.eq i) j
  simp only [conjTranspose_apply] at h
  rw [← h, hrow, star_zero]

/-- Every entry of a density matrix on `Option V` has complex modulus at most `1`. -/
theorem norm_entry_le_one_of_isDensityMatrix {V : Type*} [Fintype V]
    {ρ : Matrix (Option V) (Option V) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (x y : Option V) :
    ‖ρ x y‖ ≤ 1 := by
  have hdiag_le : ∀ z : Option V, (ρ z z).re ≤ 1 := by
    intro z
    have htr : (ρ.trace).re = 1 := by rw [hρ.2]; simp
    rw [Matrix.trace, Complex.re_sum] at htr
    have hsingle := Finset.single_le_sum (f := fun w : Option V ↦ (ρ w w).re)
      (fun w _ ↦ diag_re_nonneg_of_posSemidef hρ.1 w) (Finset.mem_univ z)
    exact hsingle.trans_eq (by simpa only [Matrix.diag_apply] using htr)
  have hsq : ‖ρ x y‖ ^ 2 ≤ 1 := by
    calc
      ‖ρ x y‖ ^ 2 ≤ (ρ x x).re * (ρ y y).re :=
        norm_sq_le_diag_mul_diag_of_posSemidef hρ.1 x y
      _ ≤ 1 * 1 := mul_le_mul (hdiag_le x) (hdiag_le y)
        (diag_re_nonneg_of_posSemidef hρ.1 y) zero_le_one
      _ = 1 := one_mul 1
  nlinarith [norm_nonneg (ρ x y)]

/-- A density matrix on `Option V` with sink population `1` equals the pure sink projector
$|\phi\rangle\langle\phi|$. -/
theorem eq_sinkProjector_of_sinkPop_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : Matrix (Option V) (Option V) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hsink : sinkPop ρ = 1) :
    ρ = sinkProjector V := by
  have hsum := sinkPop_add_sum_vertex_diag hρ.2
  rw [hsink] at hsum
  have hv_sum : ∑ v : V, (ρ (some v) (some v)).re = 0 := by linarith
  have hv_zero : ∀ v : V, (ρ (some v) (some v)).re = 0 := by
    intro v
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ ↦ diag_re_nonneg_of_posSemidef hρ.1 (some w))).mp hv_sum v (Finset.mem_univ v)
    exact hmem
  ext x y
  rw [sinkProjector_eq]
  cases x with
  | none =>
    cases y with
    | none =>
      have hre : (ρ none none).re = 1 := by rwa [sinkPop_eq_re_entry] at hsink
      have him : (ρ none none).im = 0 := diag_im_eq_zero_of_posSemidef hρ.1 none
      exact Complex.ext (by simp [hre]) (by simp [him])
    | some v =>
      simp [entry_eq_zero_of_diag_right_eq_zero hρ.1 (hv_zero v) none]
  | some u =>
    simp [entry_eq_zero_of_diag_left_eq_zero hρ.1 (hv_zero u) y]

end PosSemidefBounds

section LaSalleInfrastructure

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma continuous_lindbladSemigroup_apply_mat
    (K : Matrix (Option V) (Option V) ℂ →ₗ[ℂ] Matrix (Option V) (Option V) ℂ) (s : ℝ) :
    Continuous (fun X : Matrix (Option V) (Option V) ℂ ↦ lindbladSemigroup K s X) := by
  refine continuous_pi fun x ↦ continuous_pi fun y ↦ ?_
  have hentry : ∀ X : Matrix (Option V) (Option V) ℂ,
      lindbladSemigroup K s X x y =
        ∑ p : Option V × Option V,
          NormedSpace.exp ((s : ℂ) • superopMatrix K) (x, y) p * X p.1 p.2 := by
    intro X
    have h := congrFun (liouvilleEquiv_lindbladSemigroup K s X) (x, y)
    simpa [mulVec, dotProduct, liouvilleEquiv_apply] using h
  simp_rw [hentry]
  refine continuous_sum_finset Finset.univ _ fun p _ ↦ continuous_const.mul ?_
  exact (continuous_apply p.2).comp (continuous_apply p.1)

omit [Fintype V] [DecidableEq V] in
private lemma isCompact_densityBox :
    IsCompact {ρ : Matrix (Option V) (Option V) ℂ | ∀ x y, ‖ρ x y‖ ≤ 1} := by
  have heq : {ρ : Matrix (Option V) (Option V) ℂ | ∀ x y, ‖ρ x y‖ ≤ 1} =
      Set.pi Set.univ fun _ : Option V ↦
        Set.pi Set.univ fun _ : Option V ↦ Metric.closedBall (0 : ℂ) 1 := by
    ext ρ
    constructor
    · intro h x _ y _; simpa [Metric.mem_closedBall, dist_zero_right] using h x y
    · intro h x y; simpa [Metric.mem_closedBall, dist_zero_right] using h x trivial y trivial
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1

omit [DecidableEq V] in
private lemma isDensityMatrix_of_tendsto
    {ρs : ℕ → Matrix (Option V) (Option V) ℂ} {ρ : Matrix (Option V) (Option V) ℂ}
    (hlim : Tendsto ρs atTop (𝓝 ρ))
    (hdm : ∀ n, Cslib.Quantum.IsDensityMatrix (ρs n)) :
    Cslib.Quantum.IsDensityMatrix ρ := by
  refine ⟨?_, ?_⟩
  · exact isClosed_setOfPred_posSemidef.mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ (hdm n).1)
  · have htr_cont : Continuous (fun X : Matrix (Option V) (Option V) ℂ ↦ X.trace) := by
      refine continuous_sum_finset Finset.univ _ fun x _ ↦ ?_
      exact (continuous_apply x).comp (continuous_apply x)
    have htr_lim : Tendsto (fun n ↦ (ρs n).trace) atTop (𝓝 ρ.trace) :=
      (htr_cont.tendsto ρ).comp hlim
    have htr_const : (fun n ↦ (ρs n).trace) = fun _ ↦ (1 : ℂ) := by
      ext n; exact (hdm n).2
    rw [htr_const] at htr_lim
    exact tendsto_nhds_unique htr_lim tendsto_const_nhds

omit [DecidableEq V] in
private lemma tendsto_of_density_unique_limit
    {f : ℝ → Matrix (Option V) (Option V) ℂ} {L : Matrix (Option V) (Option V) ℂ}
    (hdm : ∀ t : ℝ, 0 ≤ t → Cslib.Quantum.IsDensityMatrix (f t))
    (huniq : ∀ (t : ℕ → ℝ) (ρ : Matrix (Option V) (Option V) ℂ),
      (∀ n, 0 ≤ t n) → Tendsto t atTop atTop → Tendsto (fun n ↦ f (t n)) atTop (𝓝 ρ) → ρ = L) :
    Tendsto f atTop (𝓝 L) := by
  by_contra hnot
  rw [Filter.tendsto_iff_forall_eventually_mem] at hnot
  push Not at hnot
  obtain ⟨U, hU, hfreq⟩ := hnot
  have hex : ∀ n : ℕ, ∃ r : ℝ, (n : ℝ) ≤ r ∧ f r ∉ U := by
    intro n
    rw [Filter.frequently_atTop] at hfreq
    exact hfreq (n : ℝ)
  choose t ht_ge ht_notU using hex
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n ↦ le_trans (Nat.cast_nonneg n) (ht_ge n)
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop
  have hin : ∀ n, f (t n) ∈ {ρ : Matrix (Option V) (Option V) ℂ | ∀ x y, ‖ρ x y‖ ≤ 1} :=
    fun n x y ↦ norm_entry_le_one_of_isDensityMatrix (hdm (t n) (ht_nonneg n)) x y
  have : FirstCountableTopology (Matrix (Option V) (Option V) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Option V → Option V → ℂ))
  obtain ⟨ρInf, _, φ, hφ_mono, hφ_lim⟩ := isCompact_densityBox.tendsto_subseq hin
  have hρ_eq : ρInf = L :=
    huniq (t ∘ φ) ρInf (fun k ↦ ht_nonneg (φ k)) (ht_top.comp hφ_mono.tendsto_atTop) hφ_lim
  rw [hρ_eq] at hφ_lim
  have hev : ∀ᶠ k in atTop, f (t (φ k)) ∈ U := hφ_lim.eventually hU
  obtain ⟨k, hk⟩ := hev.exists
  exact ht_notU (φ k) hk

/-- Common LaSalle invariance lemma: for any SQWS trajectory starting from a density matrix with
$\omega \ge 0$ and $\Gamma > 0$, every $\omega$-limit density matrix $\rho_\infty$ evolves under
the SQWS semigroup with identically vanishing marked-vertex population for all $s \ge 0$. -/
private lemma markedPop_omegaLimit_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (γ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    {ρ₀ : Matrix (Option V) (Option V) ℂ} (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀)
    {t : ℕ → ℝ} {ρInf : Matrix (Option V) (Option V) ℂ}
    (ht_top : Tendsto t atTop atTop)
    (hlim : Tendsto (fun n ↦ lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) (t n) ρ₀)
      atTop (𝓝 ρInf)) :
    ∀ s : ℝ, 0 ≤ s →
      markedPop m (lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) s ρInf) = 0 := by
  let E := sqwsGenerator G m rate ω γ Γ
  let p : ℝ → ℝ := fun τ ↦ sinkPop (lindbladSemigroup E τ ρ₀)
  have hmono : MonotoneOn p (Set.Ici 0) :=
    monotoneOn_sinkPop_sqws G m rate hω γ hΓ.le hρ₀
  have hbdd : BddAbove (p '' Set.Ici 0) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact (sinkPop_mem_Icc_of_isDensityMatrix
      (isDensityMatrix_lindbladSemigroup_sqws G m rate hω γ hΓ.le hτ hρ₀)).2
  have hp_lim : Tendsto p atTop (𝓝 (⨆ τ : Set.Ici (0 : ℝ), p τ)) :=
    TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici hmono hbdd
  set c : ℝ := ⨆ τ : Set.Ici (0 : ℝ), p τ
  have hsink_const : ∀ s : ℝ, 0 ≤ s → sinkPop (lindbladSemigroup E s ρInf) = c := by
    intro s hs
    have hshift : Tendsto (fun n ↦ lindbladSemigroup E (t n + s) ρ₀) atTop
        (𝓝 (lindbladSemigroup E s ρInf)) := by
      have heq : (fun n ↦ lindbladSemigroup E (t n + s) ρ₀) =
          fun n ↦ lindbladSemigroup E s (lindbladSemigroup E (t n) ρ₀) := by
        ext n
        rw [add_comm, lindbladSemigroup_add]
      rw [heq]
      exact ((continuous_lindbladSemigroup_apply_mat E s).tendsto ρInf).comp hlim
    have hsink_cont : Continuous (fun X : Matrix (Option V) (Option V) ℂ ↦ sinkPop X) := by
      have hfun : (fun X : Matrix (Option V) (Option V) ℂ ↦ sinkPop X) =
          fun X ↦ (X none none).re := by
        ext X; exact sinkPop_eq_re_entry X
      rw [hfun]
      exact Complex.continuous_re.comp ((continuous_apply none).comp (continuous_apply none))
    have hlim1 : Tendsto (fun n ↦ p (t n + s)) atTop (𝓝 (sinkPop (lindbladSemigroup E s ρInf))) :=
      (hsink_cont.tendsto _).comp hshift
    have htop_s : Tendsto (fun n ↦ t n + s) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop s ht_top
    have hlim2 : Tendsto (fun n ↦ p (t n + s)) atTop (𝓝 c) := hp_lim.comp htop_s
    exact tendsto_nhds_unique hlim1 hlim2
  have hzero_pos : ∀ s : ℝ, 0 < s → markedPop m (lindbladSemigroup E s ρInf) = 0 := by
    intro s hs
    have hd := hasDerivAt_sinkPop_sqws G m rate ω γ Γ ρInf s
    have hconst_nhds : (fun τ ↦ sinkPop (lindbladSemigroup E τ ρInf)) =ᶠ[𝓝 s] fun _ ↦ c := by
      filter_upwards [Ioi_mem_nhds hs] with τ hτ
      exact hsink_const τ (le_of_lt hτ)
    have hd0 : HasDerivAt (fun τ ↦ sinkPop (lindbladSemigroup E τ ρInf)) 0 s :=
      (hasDerivAt_const s c).congr_of_eventuallyEq hconst_nhds
    have heq : Γ * markedPop m (lindbladSemigroup E s ρInf) = 0 := hd.unique hd0
    exact (mul_eq_zero.mp heq).resolve_left hΓ.ne'
  intro s hs
  rcases eq_or_lt_of_le hs with rfl | hpos
  · have hcont : Continuous (fun τ ↦ markedPop m (lindbladSemigroup E τ ρInf)) := by
      have hfun : (fun τ ↦ markedPop m (lindbladSemigroup E τ ρInf)) =
          fun τ ↦ (lindbladSemigroup E τ ρInf (some m) (some m)).re := by
        ext τ; exact markedPop_eq_re_entry m _
      rw [hfun]
      exact Complex.continuous_re.comp
        ((continuous_apply (some m)).comp
          ((continuous_apply (some m)).comp (continuous_lindbladSemigroup E ρInf)))
    have hlim_seq : Tendsto
        (fun n : ℕ ↦ markedPop m (lindbladSemigroup E (1 / ((n : ℝ) + 1)) ρInf))
        atTop (𝓝 (markedPop m (lindbladSemigroup E 0 ρInf))) :=
      (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq_zero :
        (fun n : ℕ ↦ markedPop m (lindbladSemigroup E (1 / ((n : ℝ) + 1)) ρInf)) =
        fun _ ↦ (0 : ℝ) := by
      ext n
      exact hzero_pos (1 / ((n : ℝ) + 1)) (by positivity)
    rw [hseq_zero] at hlim_seq
    exact tendsto_nhds_unique hlim_seq tendsto_const_nhds
  · exact hzero_pos s hpos

end LaSalleInfrastructure

section PositiveOmegaConvergence

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sqwsGenerator_diag_of_zero_row_col (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ : ℝ) {ρ : Matrix (Option V) (Option V) ℂ}
    (hρ : ρ.PosSemidef) {u : V} (hu : (ρ (some u) (some u)).re = 0)
    (hm : (ρ (some m) (some m)).re = 0) :
    (sqwsGenerator G m rate ω γ Γ ρ (some u) (some u)).re =
      ω * rate ^ 2 * ∑ j : V, if G.Adj u j then (ρ (some j) (some j)).re else 0 := by
  have hrow : ∀ x : Option V, ρ (some u) x = 0 :=
    entry_eq_zero_of_diag_left_eq_zero hρ hu
  have hcol : ∀ x : Option V, ρ x (some u) = 0 :=
    entry_eq_zero_of_diag_right_eq_zero hρ hu
  have hU : unitarySuperop (embedVertexOp (searchHamiltonian G m γ)) ρ (some u) (some u) = 0 := by
    rw [unitarySuperop_apply, Matrix.smul_apply, Matrix.sub_apply]
    have h1 : (embedVertexOp (searchHamiltonian G m γ) * ρ) (some u) (some u) = 0 := by
      simp [Matrix.mul_apply, hcol]
    have h2 : (ρ * embedVertexOp (searchHamiltonian G m γ)) (some u) (some u) = 0 := by
      simp [Matrix.mul_apply, hrow]
    rw [h1, h2, sub_self, smul_zero]
  have hS : sinkSuperop V m ρ (some u) (some u) = 0 := by
    rw [sinkSuperop_eq, lindbladTerm_apply, sinkJumpOp_eq, Matrix.sub_apply]
    have h1 : (Matrix.single (none : Option V) (some m) (1 : ℂ) * ρ *
        (Matrix.single (none : Option V) (some m) (1 : ℂ))ᴴ) (some u) (some u) = 0 := by
      simp [Matrix.mul_apply, Matrix.single]
    have h2 : ((Matrix.single (none : Option V) (some m) (1 : ℂ))ᴴ *
        Matrix.single (none : Option V) (some m) (1 : ℂ) * ρ) (some u) (some u) = 0 := by
      simp [Matrix.mul_apply, hcol]
    have h3 : (ρ * ((Matrix.single (none : Option V) (some m) (1 : ℂ))ᴴ *
        Matrix.single (none : Option V) (some m) (1 : ℂ))) (some u) (some u) = 0 := by
      simp [Matrix.mul_apply, hrow]
    rw [h1, Matrix.smul_apply, Matrix.add_apply, h2, h3, add_zero, smul_zero, sub_self]
  rw [sqwsGenerator_eq, LinearMap.add_apply, LinearMap.smul_apply, qswGenerator_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU, hS, mul_zero, zero_add, add_zero]
  rw [sqws_dissipator_diag_eq G m rate ρ u]
  have hvec :
      -((((rate ^ 2 : ℝ) : ℂ) • (absorbingLaplacian G m).map Complex.ofReal) *ᵥ
        (fun v ↦ ρ (some v) (some v))) u =
      ((rate ^ 2 : ℝ) : ℂ) *
        ∑ j : V, (if G.Adj u j then ρ (some j) (some j) else 0) := by
    simp only [mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      ← Finset.mul_sum, mul_assoc]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [absorbingLaplacian_apply]
    by_cases hjm : j = m
    · subst hjm
      have hρm : ρ (some j) (some j) = 0 := entry_eq_zero_of_diag_left_eq_zero hρ hm (some j)
      simp [hρm]
    · simp only [hjm, ↓reduceIte, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
      by_cases huj : u = j
      · subst huj
        have hρu : ρ (some u) (some u) = 0 := hrow (some u)
        simp [hρu]
      · simp only [huj, ↓reduceIte, zero_sub, Complex.ofReal_neg, neg_mul, neg_neg]
        split_ifs <;> simp
  rw [hvec, ← mul_assoc, ← Complex.ofReal_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- **Asymptotic Convergence for $\omega > 0$ (`main.tex:300`)**: On any finite connected graph $G$,
for any $\omega > 0$, $\mathrm{rate} \neq 0$, $\gamma \in \mathbb{R}$, $\Gamma > 0$, and **any**
initial density matrix $\rho_0$, the SQWS trajectory converges to the pure sink state
$|\phi\rangle\langle\phi|$ as $t \to \infty$. -/
theorem tendsto_sqws_sinkProjector_of_omega_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (m : V) {rate : ℝ} (hrate : rate ≠ 0) {ω : ℝ} (hω : 0 < ω)
    (γ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) {ρ₀ : Matrix (Option V) (Option V) ℂ}
    (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀) :
    Tendsto (fun t ↦ lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) t ρ₀)
      atTop (𝓝 (sinkProjector V)) := by
  let E := sqwsGenerator G m rate ω γ Γ
  refine tendsto_of_density_unique_limit
    (fun t ht ↦ isDensityMatrix_lindbladSemigroup_sqws G m rate hω.le γ hΓ.le ht hρ₀) ?_
  intro t ρInf ht_nonneg ht_top hlim
  have hdm_inf : Cslib.Quantum.IsDensityMatrix ρInf :=
    isDensityMatrix_of_tendsto hlim fun n ↦
      isDensityMatrix_lindbladSemigroup_sqws G m rate hω.le γ hΓ.le (ht_nonneg n) hρ₀
  have hm_zero : ∀ s : ℝ, 0 ≤ s → (lindbladSemigroup E s ρInf (some m) (some m)).re = 0 := by
    intro s hs
    have h := markedPop_omegaLimit_eq_zero G m rate hω.le γ hΓ hρ₀ ht_top hlim s hs
    rwa [markedPop_eq_re_entry] at h
  have hstep : ∀ u v : V, G.Adj u v →
      (∀ s : ℝ, 0 ≤ s → (lindbladSemigroup E s ρInf (some u) (some u)).re = 0) →
      (∀ s : ℝ, 0 ≤ s → (lindbladSemigroup E s ρInf (some v) (some v)).re = 0) := by
    intro u v huv hu
    have hv_pos : ∀ s : ℝ, 0 < s → (lindbladSemigroup E s ρInf (some v) (some v)).re = 0 := by
      intro s hs
      have hdm_s := isDensityMatrix_lindbladSemigroup_sqws G m rate hω.le γ hΓ.le hs.le hdm_inf
      have hd_raw := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_lindbladSemigroup_apply E ρInf s (some u) (some u))
      have hconst_nhds :
          (fun τ ↦ Complex.reCLM (lindbladSemigroup E τ ρInf (some u) (some u))) =ᶠ[𝓝 s]
            fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs] with τ hτ
        exact hu τ hτ.le
      have hd0 : HasDerivAt
          (fun τ ↦ Complex.reCLM (lindbladSemigroup E τ ρInf (some u) (some u))) 0 s :=
        (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hconst_nhds
      have hgen_zero : (E (lindbladSemigroup E s ρInf) (some u) (some u)).re = 0 :=
        hd_raw.unique hd0
      have hformula := sqwsGenerator_diag_of_zero_row_col G m rate ω γ Γ hdm_s.1
        (hu s hs.le) (hm_zero s hs.le)
      have hsum_zero : ∑ j : V,
          (if G.Adj u j then (lindbladSemigroup E s ρInf (some j) (some j)).re else 0) = 0 := by
        have hpos_coeff : 0 < ω * rate ^ 2 := by positivity
        have hmul : ω * rate ^ 2 * ∑ j : V,
            (if G.Adj u j then (lindbladSemigroup E s ρInf (some j) (some j)).re else 0) = 0 := by
          rw [← hformula]; exact hgen_zero
        exact (mul_eq_zero.mp hmul).resolve_left hpos_coeff.ne'
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
        split_ifs
        · exact diag_re_nonneg_of_posSemidef hdm_s.1 (some j)
        · exact le_rfl).mp hsum_zero v (Finset.mem_univ v)
      simpa [huv] using hterm
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hpos
    · have hcont : Continuous (fun τ ↦ (lindbladSemigroup E τ ρInf (some v) (some v)).re) :=
        Complex.continuous_re.comp
          ((continuous_apply (some v)).comp
            ((continuous_apply (some v)).comp (continuous_lindbladSemigroup E ρInf)))
      have hlim_seq : Tendsto
          (fun n : ℕ ↦ (lindbladSemigroup E (1 / ((n : ℝ) + 1)) ρInf (some v) (some v)).re)
          atTop (𝓝 ((lindbladSemigroup E 0 ρInf (some v) (some v)).re)) :=
        (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have hseq_zero :
          (fun n : ℕ ↦ (lindbladSemigroup E (1 / ((n : ℝ) + 1)) ρInf (some v) (some v)).re) =
            fun _ ↦ (0 : ℝ) := by
        ext n; exact hv_pos (1 / ((n : ℝ) + 1)) (by positivity)
      rw [hseq_zero] at hlim_seq
      exact tendsto_nhds_unique hlim_seq tendsto_const_nhds
    · exact hv_pos s hpos
  have hwalk : ∀ {u v : V}, G.Walk u v →
      (∀ s : ℝ, 0 ≤ s → (lindbladSemigroup E s ρInf (some u) (some u)).re = 0) →
      ∀ s : ℝ, 0 ≤ s → (lindbladSemigroup E s ρInf (some v) (some v)).re = 0 := by
    intro u v p
    induction p with
    | nil => exact fun hu ↦ hu
    | cons hadj _ ih => exact fun hu ↦ ih (hstep _ _ hadj hu)
  have hall_v : ∀ v : V, (ρInf (some v) (some v)).re = 0 := by
    intro v
    obtain ⟨p⟩ := hG.preconnected m v
    have hv := hwalk p hm_zero 0 le_rfl
    simpa [lindbladSemigroup_zero] using hv
  have hsink1 : sinkPop ρInf = 1 := by
    have hsum := sinkPop_add_sum_vertex_diag hdm_inf.2
    simp only [hall_v, Finset.sum_const_zero, add_zero] at hsum
    exact hsum
  exact eq_sinkProjector_of_sinkPop_eq_one hdm_inf hsink1

end PositiveOmegaConvergence

section ZeroOmegaConvergence

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma linear_indep_exp_neg_I_mul :
    ∀ (S : Finset ℝ) (c : ℝ → ℂ),
      (∀ s : ℝ, 0 ≤ s → ∑ r ∈ S, c r * Complex.exp (-Complex.I * (r : ℂ) * (s : ℂ)) = 0) →
      ∀ r ∈ S, c r = 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _ _ hr; exact (Finset.notMem_empty _ hr).elim
  | @insert a S ha ih =>
    intro c hsum
    have hshift : ∀ s : ℝ, 0 ≤ s →
        c a + ∑ r ∈ S, c r * Complex.exp (Complex.I * ((a - r : ℝ) : ℂ) * (s : ℂ)) = 0 := by
      intro s hs
      have hs0 := hsum s hs
      rw [Finset.sum_insert ha] at hs0
      have hmul := congrArg (fun z ↦ Complex.exp (Complex.I * (a : ℂ) * (s : ℂ)) * z) hs0
      simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
      have hterm_a : Complex.exp (Complex.I * (a : ℂ) * (s : ℂ)) *
          (c a * Complex.exp (-Complex.I * (a : ℂ) * (s : ℂ))) = c a := by
        rw [mul_left_comm, ← Complex.exp_add]
        have hzero : Complex.I * (a : ℂ) * (s : ℂ) + -Complex.I * (a : ℂ) * (s : ℂ) = 0 := by
          ring
        rw [hzero, Complex.exp_zero, mul_one]
      have hterm_r : ∀ r ∈ S, Complex.exp (Complex.I * (a : ℂ) * (s : ℂ)) *
          (c r * Complex.exp (-Complex.I * (r : ℂ) * (s : ℂ))) =
          c r * Complex.exp (Complex.I * ((a - r : ℝ) : ℂ) * (s : ℂ)) := by
        intro r _
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hterm_a] at hmul
      rw [Finset.sum_congr rfl hterm_r] at hmul
      exact hmul
    have hderiv_pos : ∀ s : ℝ, 0 < s →
        ∑ r ∈ S, (Complex.I * ((a - r : ℝ) : ℂ) * c r) *
          Complex.exp (Complex.I * ((a - r : ℝ) : ℂ) * (s : ℂ)) = 0 := by
      intro s hs
      have hd_sum : HasDerivAt
          (fun u : ℝ ↦ c a + ∑ r ∈ S,
            c r * Complex.exp (Complex.I * ((a - r : ℝ) : ℂ) * (u : ℂ)))
          (0 + ∑ r ∈ S, (Complex.I * ((a - r : ℝ) : ℂ) * c r) *
            Complex.exp (Complex.I * ((a - r : ℝ) : ℂ) * (s : ℂ))) s := by
        refine (hasDerivAt_const s (c a)).add ?_
        refine HasDerivAt.fun_sum fun r _ ↦ ?_
        have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * ((a - r : ℝ) : ℂ) * (u : ℂ))
            (Complex.I * ((a - r : ℝ) : ℂ)) s := by
          have h := (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul
            (Complex.I * ((a - r : ℝ) : ℂ))
          simpa using h
        have hexp := hlin.cexp
        have hmul := hexp.const_mul (c r)
        have heq : c r * (Complex.exp (Complex.I * ((a - r : ℝ) : ℂ) * (s : ℂ)) *
            (Complex.I * ((a - r : ℝ) : ℂ))) =
            (Complex.I * ((a - r : ℝ) : ℂ) * c r) *
              Complex.exp (Complex.I * ((a - r : ℝ) : ℂ) * (s : ℂ)) := by ring
        rwa [heq] at hmul
      have hconst_nhds :
          (fun u : ℝ ↦ c a + ∑ r ∈ S,
            c r * Complex.exp (Complex.I * ((a - r : ℝ) : ℂ) * (u : ℂ))) =ᶠ[𝓝 s]
            fun _ ↦ (0 : ℂ) := by
        filter_upwards [Ioi_mem_nhds hs] with u hu
        exact hshift u hu.le
      have hd0 : HasDerivAt
          (fun u : ℝ ↦ c a + ∑ r ∈ S,
            c r * Complex.exp (Complex.I * ((a - r : ℝ) : ℂ) * (u : ℂ))) 0 s :=
        (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hconst_nhds
      simpa using hd_sum.unique hd0
    have hderiv_all : ∀ s : ℝ, 0 ≤ s →
        ∑ r ∈ S, (Complex.I * ((a - r : ℝ) : ℂ) * c r) *
          Complex.exp (-Complex.I * (r : ℂ) * (s : ℂ)) = 0 := by
      intro s hs
      have hpos_val : ∀ u : ℝ, 0 < u →
          ∑ r ∈ S, (Complex.I * ((a - r : ℝ) : ℂ) * c r) *
            Complex.exp (-Complex.I * (r : ℂ) * (u : ℂ)) = 0 := by
        intro u hu
        have h := congrArg (fun z ↦ Complex.exp (-Complex.I * (a : ℂ) * (u : ℂ)) * z)
          (hderiv_pos u hu)
        simp only [mul_zero, Finset.mul_sum] at h
        refine (Finset.sum_congr rfl fun r _ ↦ ?_).symm.trans h
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rcases eq_or_lt_of_le hs with rfl | hpos
      · have hcont : Continuous (fun u : ℝ ↦ ∑ r ∈ S,
            (Complex.I * ((a - r : ℝ) : ℂ) * c r) *
              Complex.exp (-Complex.I * (r : ℂ) * (u : ℂ))) := by
          refine continuous_sum_finset S _ fun r _ ↦ continuous_const.mul ?_
          exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
        have hlim := (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        have hzero : ((fun u : ℝ ↦ ∑ r ∈ S, (Complex.I * ((a - r : ℝ) : ℂ) * c r) *
            Complex.exp (-Complex.I * (r : ℂ) * (u : ℂ))) ∘ fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) =
            fun _ ↦ 0 := by
          ext n; exact hpos_val (1 / ((n : ℝ) + 1)) (by positivity)
        rw [hzero] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      · exact hpos_val s hpos
    have hcS : ∀ r ∈ S, c r = 0 := by
      intro r hr
      have h0 := ih (fun r ↦ Complex.I * ((a - r : ℝ) : ℂ) * c r) hderiv_all r hr
      have hne : a - r ≠ 0 := sub_ne_zero.mpr (fun heq ↦ ha (heq ▸ hr))
      have hcoeff : Complex.I * ((a - r : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hne)
      exact (mul_eq_zero.mp h0).resolve_left hcoeff
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrS
    · have h0 := hshift 0 le_rfl
      have hsum0 : ∑ x ∈ S, c x * Complex.exp (Complex.I * ((r - x : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) =
          0 := Finset.sum_eq_zero fun x hx ↦ by rw [hcS x hx, zero_mul]
      rw [hsum0, add_zero] at h0
      exact h0
    · exact hcS r hrS

private lemma lapMatrix_ker_const_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {v : V → ℂ} (hv : G.lapMatrix ℂ *ᵥ v = 0) :
    ∀ u w : V, v u = v w := by
  have hquad : (star v ⬝ᵥ (G.lapMatrix ℂ *ᵥ v)).re =
      (2 : ℝ)⁻¹ * ∑ i : V, ∑ j : V, if G.Adj i j then ‖v i - v j‖ ^ 2 else 0 := by
    have hstep1 : star v ⬝ᵥ (G.lapMatrix ℂ *ᵥ v) =
        ∑ i : V, ∑ j : V, if G.Adj i j then star (v i) * (v i - v j) else 0 := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmv : (G.lapMatrix ℂ *ᵥ v) i =
          ∑ j : V, if G.Adj i j then v i - v j else 0 := by
        rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, SimpleGraph.degMatrix,
          Matrix.mulVec_diagonal, mulVec, dotProduct]
        have hdeg : (G.degree i : ℂ) * v i = ∑ j : V, if G.Adj i j then v i else 0 := by
          rw [G.degree_eq_sum_if_adj (R := ℂ) i, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        rw [hdeg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [SimpleGraph.adjMatrix_apply]
        split_ifs <;> simp
      rw [hmv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    have hstep2 : 2 * (star v ⬝ᵥ (G.lapMatrix ℂ *ᵥ v)).re =
        ∑ i : V, ∑ j : V, if G.Adj i j then ‖v i - v j‖ ^ 2 else 0 := by
      rw [hstep1, Complex.re_sum]
      simp_rw [Complex.re_sum]
      have hcomm : ∑ i : V, ∑ j : V,
            (if G.Adj i j then star (v i) * (v i - v j) else (0 : ℂ)).re =
          ∑ i : V, ∑ j : V,
            (if G.Adj i j then star (v j) * (v j - v i) else (0 : ℂ)).re := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [SimpleGraph.adj_comm]
      have htwo : 2 * (∑ i : V, ∑ j : V,
            (if G.Adj i j then star (v i) * (v i - v j) else (0 : ℂ)).re) =
          (∑ i : V, ∑ j : V,
            (if G.Adj i j then star (v i) * (v i - v j) else (0 : ℂ)).re) +
          (∑ i : V, ∑ j : V,
            (if G.Adj i j then star (v j) * (v j - v i) else (0 : ℂ)).re) := by
        rw [← hcomm]; ring
      rw [htwo, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · have hnorm : (star (v i) * (v i - v j) + star (v j) * (v j - v i)) =
            ((‖v i - v j‖ ^ 2 : ℝ) : ℂ) := by
          have hsq : star (v i - v j) * (v i - v j) = ((‖v i - v j‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [← hsq, star_sub]
          ring
        have hre := congrArg Complex.re hnorm
        rw [Complex.add_re, Complex.ofReal_re] at hre
        exact hre
      · simp
    linarith
  rw [hv, dotProduct_zero, Complex.zero_re] at hquad
  have hsum_zero : ∑ i : V, ∑ j : V, (if G.Adj i j then ‖v i - v j‖ ^ 2 else (0 : ℝ)) = 0 := by
    linarith
  have hadj_eq : ∀ i j : V, G.Adj i j → v i = v j := by
    intro i j hij
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp hsum_zero i (Finset.mem_univ i)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
      split_ifs <;> positivity).mp hi0 j (Finset.mem_univ j)
    simp only [hij, ↓reduceIte] at hj0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hj0))
  intro u w
  obtain ⟨p⟩ := hG.preconnected u w
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih

private lemma isHermitian_lapMatrix_C (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℂ).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, SimpleGraph.adj_comm]
    split_ifs <;> simp

private lemma lapMatrix_mulVec_const_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℂ *ᵥ (fun _ : V ↦ (1 : ℂ)) = 0 := by
  ext i
  rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, SimpleGraph.degMatrix,
    Matrix.mulVec_diagonal, mulVec, dotProduct, Pi.zero_apply, mul_one]
  have hadj : ∑ j : V, G.adjMatrix ℂ i j * 1 = (G.degree i : ℂ) := by
    simp only [mul_one, SimpleGraph.adjMatrix_apply]
    exact (G.degree_eq_sum_if_adj (R := ℂ) i).symm
  rw [hadj, sub_self]

/-- **Asymptotic Convergence at $\omega = 0$ (`main.tex:300`)**: On any finite connected graph $G$
with positive sink coupling $\Gamma > 0$, starting from the uniform superposition
`sqwsInitialState V`, the pure-quantum-with-sink ($\omega = 0$) SQWS trajectory converges to
$|\phi\rangle\langle\phi|$ as $t \to \infty$. -/
theorem tendsto_sqwsState_sinkProjector_of_omega_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (m : V) (rate γ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun t ↦ sqwsState G m rate 0 γ Γ t) atTop (𝓝 (sinkProjector V)) := by
  have : Nonempty V := hG.nonempty
  let E := sqwsGenerator G m rate 0 γ Γ
  let B : Matrix V V ℂ :=
    (-Complex.I) • searchHamiltonian G m γ - ((Γ / 2 : ℝ) : ℂ) • Matrix.single m m 1
  have hBstar : Bᴴ =
      Complex.I • searchHamiltonian G m γ - ((Γ / 2 : ℝ) : ℂ) • Matrix.single m m 1 := by
    simp only [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      (searchHamiltonian_isHermitian G m γ).eq, Matrix.conjTranspose_single, star_one,
      Complex.star_def, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  -- Step 1: Decoupled vertex block equals `e^{t B} |ψ(0)⟩⟨ψ(0)| (e^{t B})ᴴ`.
  let u : ℝ → V → ℂ := fun t ↦ NormedSpace.exp ((t : ℂ) • B) *ᵥ (uniformSuperposition V).ofLp
  have hvertex_block : ∀ (t : ℝ) (i j : V),
      sqwsState G m rate 0 γ Γ t (some i) (some j) = u t i * star (u t j) := by
    let A : Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ :=
      { toFun := fun X ↦ B * X + X * Bᴴ
        map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
        map_smul' := fun c X ↦ by simp [smul_add] }
    let σ : ℝ → Matrix V V ℂ := fun t i j ↦ sqwsState G m rate 0 γ Γ t (some i) (some j)
    have hderiv_σ : ∀ s i j, HasDerivAt (fun τ ↦ σ τ i j) (A (σ s) i j) s := by
      intro s i j
      have hd := hasDerivAt_lindbladSemigroup_apply E (sqwsInitialState V) s (some i) (some j)
      have hblock : E (sqwsState G m rate 0 γ Γ s) (some i) (some j) = A (σ s) i j := by
        rw [show E = sqwsGenerator G m rate 0 γ Γ from rfl, sqwsGenerator_eq, LinearMap.add_apply,
          LinearMap.smul_apply, qswGenerator_zero, unitarySuperop_apply, sinkSuperop_eq,
          lindbladTerm_apply, sinkJumpOp_eq]
        have h1 : (embedVertexOp (searchHamiltonian G m γ) * sqwsState G m rate 0 γ Γ s)
            (some i) (some j) = (searchHamiltonian G m γ * σ s) i j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp [Fintype.sum_option, σ]
        have h2 : (sqwsState G m rate 0 γ Γ s * embedVertexOp (searchHamiltonian G m γ))
            (some i) (some j) = (σ s * searchHamiltonian G m γ) i j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp [Fintype.sum_option, σ]
        have h3 : (Matrix.single (none : Option V) (some m) (1 : ℂ) *
            sqwsState G m rate 0 γ Γ s *
            (Matrix.single (none : Option V) (some m) (1 : ℂ))ᴴ) (some i) (some j) = 0 := by
          simp [Matrix.mul_apply, Matrix.single]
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
        have h4 : (Matrix.single (some m) (some m) (1 : ℂ) * sqwsState G m rate 0 γ Γ s)
            (some i) (some j) = (Matrix.single m m (1 : ℂ) * σ s) i j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp [Fintype.sum_option, Matrix.single, σ]
        have h5 : (sqwsState G m rate 0 γ Γ s * Matrix.single (some m) (some m) (1 : ℂ))
            (some i) (some j) = (σ s * Matrix.single m m (1 : ℂ)) i j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp [Fintype.sum_option, Matrix.single, σ]
        change ((-Complex.I) • (embedVertexOp (searchHamiltonian G m γ) *
              sqwsState G m rate 0 γ Γ s -
            sqwsState G m rate 0 γ Γ s * embedVertexOp (searchHamiltonian G m γ)) +
          (Γ : ℂ) • (Matrix.single (none : Option V) (some m) (1 : ℂ) *
              sqwsState G m rate 0 γ Γ s *
              (Matrix.single (none : Option V) (some m) (1 : ℂ))ᴴ -
            (2 : ℂ)⁻¹ • ((Matrix.single (none : Option V) (some m) (1 : ℂ))ᴴ *
                Matrix.single (none : Option V) (some m) (1 : ℂ) * sqwsState G m rate 0 γ Γ s +
              sqwsState G m rate 0 γ Γ s *
                ((Matrix.single (none : Option V) (some m) (1 : ℂ))ᴴ *
                  Matrix.single (none : Option V) (some m) (1 : ℂ))))) (some i) (some j) =
          (B * σ s + σ s * Bᴴ) i j
        rw [hLHL, hBstar]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          h1, h2, h3, h4, h5, B, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
          Matrix.mul_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
        ring
      have hfun : (fun τ ↦ σ τ i j) =
          fun τ ↦ lindbladSemigroup E τ (sqwsInitialState V) (some i) (some j) := by
        ext τ; simp [σ, sqwsState_eq, E]
      rw [hfun]
      rwa [← sqwsState_eq, hblock] at hd
    intro t i j
    have heq := lindbladSemigroup_eq_of_hasDerivAt A σ hderiv_σ t
    have hdrift := lindbladSemigroup_drift_eq B t (Cslib.Quantum.pureState (uniformSuperposition V))
    have hσ0 : σ 0 = Cslib.Quantum.pureState (uniformSuperposition V) := by
      ext a b
      simp [σ, sqwsState_eq, lindbladSemigroup_zero, sqwsInitialState_eq_pureState,
        Cslib.Quantum.pureState_apply]
    have hmat : σ t = NormedSpace.exp ((t : ℂ) • B) *
        Cslib.Quantum.pureState (uniformSuperposition V) *
        (NormedSpace.exp ((t : ℂ) • B))ᴴ := by
      rw [heq, hσ0]
      exact hdrift
    have hij := congrFun (congrFun hmat i) j
    change σ t i j = u t i * star (u t j)
    rw [hij]
    simp only [Matrix.mul_apply, conjTranspose_apply, Cslib.Quantum.pureState_apply, u, mulVec,
      dotProduct]
    rw [Complex.star_def, map_sum, Finset.sum_mul_sum]
    calc
      ∑ b : V, (∑ a : V, NormedSpace.exp ((t : ℂ) • B) i a *
            ((uniformSuperposition V).ofLp a * star ((uniformSuperposition V).ofLp b))) *
          (starRingEnd ℂ) (NormedSpace.exp ((t : ℂ) • B) j b)
          = ∑ b : V, ∑ a : V, NormedSpace.exp ((t : ℂ) • B) i a *
              ((uniformSuperposition V).ofLp a * star ((uniformSuperposition V).ofLp b)) *
              (starRingEnd ℂ) (NormedSpace.exp ((t : ℂ) • B) j b) := by
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_mul _ _ _
      _ = ∑ a : V, ∑ b : V, NormedSpace.exp ((t : ℂ) • B) i a *
            ((uniformSuperposition V).ofLp a * star ((uniformSuperposition V).ofLp b)) *
            (starRingEnd ℂ) (NormedSpace.exp ((t : ℂ) • B) j b) := Finset.sum_comm
      _ = ∑ a : V, ∑ b : V,
            NormedSpace.exp ((t : ℂ) • B) i a * (uniformSuperposition V).ofLp a *
              (starRingEnd ℂ) (NormedSpace.exp ((t : ℂ) • B) j b *
                (uniformSuperposition V).ofLp b) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [map_mul, ← Complex.star_def]
            ring
  -- Step 2: Every dark Laplacian eigenvector `v` (`v m = 0`) is orthogonal to `u t` for all `t`.
  have hdark_orth : ∀ (μ : ℝ) (v : V → ℂ),
      G.lapMatrix ℂ *ᵥ v = (μ : ℂ) • v → v m = 0 → ∀ t : ℝ, star v ⬝ᵥ u t = 0 := by
    intro μ v hv hvm t
    have hsingle_v : Matrix.single m m (1 : ℂ) *ᵥ v = 0 := by
      ext x
      simp only [mulVec, dotProduct, Matrix.single, Matrix.of_apply, Pi.zero_apply]
      by_cases hmx : m = x
      · subst hmx
        rw [Finset.sum_eq_single m]
        · simp [hvm]
        · intro b _ hbm; simp [hbm.symm]
        · intro h; exact (h (Finset.mem_univ m)).elim
      · simp [hmx]
    have hBv : Bᴴ *ᵥ v = (Complex.I * (μ : ℂ)) • v := by
      rw [hBstar, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        searchHamiltonian_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, hv, hsingle_v]
      simp only [smul_zero, sub_zero]
      rw [smul_smul]
    have hf_deriv : ∀ s : ℝ,
        HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (μ : ℂ) * (τ : ℂ)) * (star v ⬝ᵥ u τ))
          0 s := by
      intro s
      have hu_deriv : ∀ x : V, HasDerivAt (fun τ ↦ u τ x) ((B *ᵥ u s) x) s := by
        intro x
        have hfun : (fun τ : ℝ ↦ u τ x) =
            fun τ : ℝ ↦ ∑ y : V, NormedSpace.exp ((τ : ℂ) • B) x y *
              (uniformSuperposition V).ofLp y := by
          ext τ; simp [u, mulVec, dotProduct]
        rw [hfun]
        have hs := HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦
          (hasDerivAt_exp_ofReal_smul_matrix' B s x y).mul_const ((uniformSuperposition V).ofLp y)
        have hrhs : ∑ y : V, (B * NormedSpace.exp ((s : ℂ) • B)) x y *
              (uniformSuperposition V).ofLp y = (B *ᵥ u s) x := by
          dsimp only [u]
          rw [Matrix.mulVec_mulVec]; rfl
        rwa [hrhs] at hs
      have hdot_deriv : HasDerivAt (fun τ ↦ star v ⬝ᵥ u τ) (star v ⬝ᵥ (B *ᵥ u s)) s := by
        have hfun : (fun τ : ℝ ↦ star v ⬝ᵥ u τ) = fun τ ↦ ∑ x : V, star (v x) * u τ x := rfl
        rw [hfun]
        exact HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ (hu_deriv x).const_mul (star (v x))
      have hdot_val : star v ⬝ᵥ (B *ᵥ u s) = (-Complex.I * (μ : ℂ)) * (star v ⬝ᵥ u s) := by
        calc
          star v ⬝ᵥ (B *ᵥ u s) = star (Bᴴ *ᵥ v) ⬝ᵥ u s := by
            simp only [dotProduct, mulVec, conjTranspose_apply, Pi.star_apply, Finset.mul_sum,
              Finset.sum_mul, Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
              RingHom.id_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            ring
          _ = star ((Complex.I * (μ : ℂ)) • v) ⬝ᵥ u s := by rw [hBv]
          _ = (-Complex.I * (μ : ℂ)) * (star v ⬝ᵥ u s) := by
            simp only [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, map_mul,
              Complex.conj_I, Complex.conj_ofReal]
      have hexp_deriv : HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (μ : ℂ) * (τ : ℂ)))
          (Complex.exp (Complex.I * (μ : ℂ) * (s : ℂ)) * (Complex.I * (μ : ℂ))) s := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ Complex.I * (μ : ℂ) * (τ : ℂ))
            (Complex.I * (μ : ℂ)) s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (μ : ℂ))
        exact hlin.cexp
      have hprod := hexp_deriv.mul (hdot_val ▸ hdot_deriv)
      have hzero : Complex.exp (Complex.I * (μ : ℂ) * (s : ℂ)) * (Complex.I * (μ : ℂ)) *
            (star v ⬝ᵥ u s) +
          Complex.exp (Complex.I * (μ : ℂ) * (s : ℂ)) *
            ((-Complex.I * (μ : ℂ)) * (star v ⬝ᵥ u s)) = 0 := by ring
      rwa [hzero] at hprod
    have hinit : star v ⬝ᵥ u 0 = 0 := by
      have hu0 : u 0 = (uniformSuperposition V).ofLp := by simp [u, NormedSpace.exp_zero]
      rw [hu0]
      by_cases hμ0 : μ = 0
      · rw [hμ0, Complex.ofReal_zero, zero_smul] at hv
        have hconst := lapMatrix_ker_const_of_connected hG hv
        have hv0 : v = 0 := by ext x; rw [hconst x m, hvm]; rfl
        simp [hv0]
      · have horth : ((μ : ℂ)) * (star v ⬝ᵥ fun _ : V ↦ (1 : ℂ)) = 0 := by
          have h1 : star (G.lapMatrix ℂ *ᵥ v) ⬝ᵥ (fun _ : V ↦ (1 : ℂ)) =
              star v ⬝ᵥ (G.lapMatrix ℂ *ᵥ fun _ : V ↦ (1 : ℂ)) := by
            have hsym := (isHermitian_lapMatrix_C G).eq
            simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
              Complex.star_def, map_sum, map_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            have hab : (starRingEnd ℂ) (G.lapMatrix ℂ b a) = G.lapMatrix ℂ a b := by
              have h := congrFun (congrFun hsym a) b
              simpa [conjTranspose_apply, Complex.star_def] using h
            rw [hab]; ring
          rw [hv, lapMatrix_mulVec_const_one G, dotProduct_zero, star_smul, smul_dotProduct,
            smul_eq_mul, Complex.star_def, Complex.conj_ofReal] at h1
          exact h1
        have hsum1 : star v ⬝ᵥ (fun _ : V ↦ (1 : ℂ)) = 0 :=
          (mul_eq_zero.mp horth).resolve_left (Complex.ofReal_ne_zero.mpr hμ0)
        calc
          star v ⬝ᵥ (uniformSuperposition V).ofLp
              = ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * (star v ⬝ᵥ fun _ : V ↦ (1 : ℂ)) := by
                simp only [dotProduct, uniformSuperposition_ofLp, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ ↦ by ring
          _ = 0 := by rw [hsum1, mul_zero]
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
      (fun s ↦ (hf_deriv s).deriv) t 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hinit] at hconst
    exact (mul_eq_zero.mp hconst).resolve_left (Complex.exp_ne_zero _)
  -- Step 3: Compactness + spectral decomposition on any ω-limit point.
  refine tendsto_of_density_unique_limit
    (fun t ht ↦ isDensityMatrix_sqwsState G m rate le_rfl γ hΓ.le ht) ?_
  intro t ρInf ht_nonneg ht_top hlim
  have hdm_inf : Cslib.Quantum.IsDensityMatrix ρInf :=
    isDensityMatrix_of_tendsto hlim fun n ↦
      isDensityMatrix_sqwsState G m rate le_rfl γ hΓ.le (ht_nonneg n)
  have hu_box : ∀ n, u (t n) ∈ Set.pi Set.univ fun _ : V ↦ Metric.closedBall (0 : ℂ) 1 := by
    intro n v _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdiag := hvertex_block (t n) v v
    have hre := congrArg Complex.re hdiag
    have hnorm_sq : ‖u (t n) v‖ ^ 2 = (sqwsState G m rate 0 γ Γ (t n) (some v) (some v)).re := by
      rw [hre, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hle1 : (sqwsState G m rate 0 γ Γ (t n) (some v) (some v)).re ≤ 1 := by
      have hdm_n := isDensityMatrix_sqwsState G m rate le_rfl γ hΓ.le (ht_nonneg n)
      have hsum := sinkPop_add_sum_vertex_diag hdm_n.2
      have hsink0 := (sinkPop_mem_Icc_of_isDensityMatrix hdm_n).1
      have hsingle := Finset.single_le_sum (f := fun x : V ↦
          (sqwsState G m rate 0 γ Γ (t n) (some x) (some x)).re)
        (fun x _ ↦ diag_re_nonneg_of_posSemidef hdm_n.1 (some x)) (Finset.mem_univ v)
      linarith
    nlinarith [norm_nonneg (u (t n) v)]
  have hbox_cpt : IsCompact (Set.pi Set.univ fun _ : V ↦ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  obtain ⟨w, _, φ, hφ_mono, hw_lim⟩ := hbox_cpt.tendsto_subseq hu_box
  have hlim_φ : Tendsto (fun k ↦ lindbladSemigroup E (t (φ k)) (sqwsInitialState V)) atTop
      (𝓝 ρInf) := by
    have hcomp : Tendsto (fun k ↦ sqwsState G m rate 0 γ Γ (t (φ k))) atTop (𝓝 ρInf) :=
      hlim.comp hφ_mono.tendsto_atTop
    simpa only [sqwsState_eq, E] using hcomp
  have hm_zero := markedPop_omegaLimit_eq_zero G m rate le_rfl γ hΓ
    (isDensityMatrix_sqwsInitialState (V := V))
    (ht_top.comp hφ_mono.tendsto_atTop) hlim_φ
  let y : ℝ → V → ℂ := fun s ↦ NormedSpace.exp ((s : ℂ) • B) *ᵥ w
  have hy_lim : ∀ s : ℝ, Tendsto (fun k ↦ u (t (φ k) + s)) atTop (𝓝 (y s)) := by
    intro s
    have heq : (fun k ↦ u (t (φ k) + s)) =
        fun k ↦ NormedSpace.exp ((s : ℂ) • B) *ᵥ u (t (φ k)) := by
      ext k
      simp only [u, Matrix.mulVec_mulVec]
      congr 1
      have hadd : ((t (φ k) + s : ℝ) : ℂ) • B = ((s : ℂ) + (t (φ k) : ℂ)) • B := by
        rw [Complex.ofReal_add, add_comm]
      rw [hadd, exp_add_smul_matrix B (s : ℂ) (t (φ k) : ℂ)]
    rw [heq]
    refine tendsto_pi_nhds.mpr fun v ↦ ?_
    simp only [mulVec, dotProduct]
    exact tendsto_sum_finset Finset.univ _ _ fun x _ ↦
      tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hw_lim) x)
  have hym : ∀ s : ℝ, 0 ≤ s → y s m = 0 := by
    intro s hs
    have hshift : Tendsto (fun k ↦ sqwsState G m rate 0 γ Γ (t (φ k) + s)) atTop
        (𝓝 (lindbladSemigroup E s ρInf)) := by
      have heq : (fun k ↦ sqwsState G m rate 0 γ Γ (t (φ k) + s)) =
          fun k ↦ lindbladSemigroup E s (lindbladSemigroup E (t (φ k)) (sqwsInitialState V)) := by
        ext k
        rw [sqwsState_eq, add_comm, lindbladSemigroup_add]
      rw [heq]
      exact ((continuous_lindbladSemigroup_apply_mat E s).tendsto ρInf).comp hlim_φ
    have hdiag1 : Tendsto (fun k ↦ sqwsState G m rate 0 γ Γ (t (φ k) + s) (some m) (some m))
        atTop (𝓝 (lindbladSemigroup E s ρInf (some m) (some m))) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hshift) (some m))) (some m)
    have hdiag2 : Tendsto (fun k ↦ sqwsState G m rate 0 γ Γ (t (φ k) + s) (some m) (some m))
        atTop (𝓝 (y s m * star (y s m))) := by
      simp_rw [hvertex_block]
      exact ((tendsto_pi_nhds.mp (hy_lim s)) m).mul
        (Complex.continuous_conj.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp (hy_lim s)) m))
    have heq_m := tendsto_nhds_unique hdiag2 hdiag1
    have hre := congrArg Complex.re heq_m
    have hzero_m : (lindbladSemigroup E s ρInf (some m) (some m)).re = 0 := by
      have h := hm_zero s hs
      rwa [markedPop_eq_re_entry] at h
    rw [hzero_m, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re] at hre
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre)
  -- Since `y s m = 0` for all `s ≥ 0`, `y` solves `y'(s) = (-i L) y(s)` on `[0, ∞)`.
  have hy_eq_lap : ∀ s : ℝ, 0 ≤ s →
      y s = NormedSpace.exp ((s : ℂ) • ((-Complex.I) • G.lapMatrix ℂ)) *ᵥ w := by
    let hL := isHermitian_lapMatrix_C G
    intro s hs
    let z : ℝ → V → ℂ := fun τ ↦
      NormedSpace.exp (((-τ : ℝ) : ℂ) • ((-Complex.I) • G.lapMatrix ℂ)) *ᵥ y τ
    have hz_deriv : ∀ τ : ℝ, 0 < τ → ∀ x : V, HasDerivAt (fun r ↦ z r x) 0 τ := by
      intro τ hτ x
      have hy_d : ∀ a : V,
          HasDerivAt (fun r ↦ y r a) (((-Complex.I) • G.lapMatrix ℂ *ᵥ y τ) a) τ := by
        intro a
        have hfun : (fun r : ℝ ↦ y r a) =
            fun r : ℝ ↦ ∑ b : V, NormedSpace.exp ((r : ℂ) • B) a b * w b := by
          ext r; simp [y, mulVec, dotProduct]
        rw [hfun]
        have hd := HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦
          (hasDerivAt_exp_ofReal_smul_matrix' B τ a b).mul_const (w b)
        have hBy : (B *ᵥ y τ) a = ((-Complex.I) • G.lapMatrix ℂ *ᵥ y τ) a := by
          have hsingle_y : Matrix.single m m (1 : ℂ) *ᵥ y τ = 0 := by
            ext k
            simp only [mulVec, dotProduct, Matrix.single, Matrix.of_apply, Pi.zero_apply]
            by_cases hmk : m = k
            · subst hmk
              rw [Finset.sum_eq_single m]
              · simp [hym τ hτ.le]
              · intro b _ hbm; simp [hbm.symm]
              · intro h; exact (h (Finset.mem_univ m)).elim
            · simp [hmk]
          simp only [B, searchHamiltonian_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, hsingle_y,
            smul_zero, sub_zero]
        have hrhs : ∑ b : V, (B * NormedSpace.exp ((τ : ℂ) • B)) a b * w b =
            ((-Complex.I) • G.lapMatrix ℂ *ᵥ y τ) a := by
          rw [← hBy]
          dsimp only [y]
          rw [Matrix.mulVec_mulVec]; rfl
        rwa [hrhs] at hd
      have hfun : (fun r : ℝ ↦ z r x) =
          fun r : ℝ ↦ ∑ a : V,
            NormedSpace.exp ((r : ℂ) • (Complex.I • G.lapMatrix ℂ)) x a * y r a := by
        ext r
        simp only [z, mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hsm : ((-r : ℝ) : ℂ) • ((-Complex.I) • G.lapMatrix ℂ) =
            (r : ℂ) • (Complex.I • G.lapMatrix ℂ) := by
          rw [Complex.ofReal_neg, neg_smul, neg_smul, smul_neg, neg_neg]
        rw [hsm]
      rw [hfun]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
        (hasDerivAt_exp_ofReal_smul_matrix (Complex.I • G.lapMatrix ℂ) τ x a).mul (hy_d a)
      have hcancel :
          ∑ a : V, ((NormedSpace.exp ((τ : ℂ) • (Complex.I • G.lapMatrix ℂ)) *
              (Complex.I • G.lapMatrix ℂ)) x a * y τ a +
            NormedSpace.exp ((τ : ℂ) • (Complex.I • G.lapMatrix ℂ)) x a *
              ((-Complex.I) • G.lapMatrix ℂ *ᵥ y τ) a) = 0 := by
        rw [Finset.sum_add_distrib]
        have h1 : ∑ a : V, (NormedSpace.exp ((τ : ℂ) • (Complex.I • G.lapMatrix ℂ)) *
              (Complex.I • G.lapMatrix ℂ)) x a * y τ a =
            (NormedSpace.exp ((τ : ℂ) • (Complex.I • G.lapMatrix ℂ)) *ᵥ
              ((Complex.I • G.lapMatrix ℂ) *ᵥ y τ)) x := by
          rw [Matrix.mulVec_mulVec]; rfl
        have h2 : ∑ a : V, NormedSpace.exp ((τ : ℂ) • (Complex.I • G.lapMatrix ℂ)) x a *
              ((-Complex.I) • G.lapMatrix ℂ *ᵥ y τ) a =
            -(NormedSpace.exp ((τ : ℂ) • (Complex.I • G.lapMatrix ℂ)) *ᵥ
              ((Complex.I • G.lapMatrix ℂ) *ᵥ y τ)) x := by
          have hneg : (-Complex.I) • G.lapMatrix ℂ *ᵥ y τ =
              -((Complex.I • G.lapMatrix ℂ) *ᵥ y τ) := by
            rw [neg_smul, Matrix.smul_mulVec]
          rw [hneg]
          simp [mulVec, dotProduct, Finset.sum_neg_distrib]
        rw [h1, h2, add_neg_cancel]
      rwa [hcancel] at hd
    have hz_eq0 : z s = z 0 := by
      ext x
      rcases eq_or_lt_of_le hs with rfl | hpos
      · rfl
      · have hcont_all : Continuous (fun r : ℝ ↦ z r x) := by
          simp only [z, mulVec, dotProduct]
          refine continuous_sum_finset Finset.univ _ fun a _ ↦ ?_
          have h1 : Continuous (fun r : ℝ ↦
              NormedSpace.exp (((-r : ℝ) : ℂ) • ((-Complex.I) • G.lapMatrix ℂ)) x a) := by
            exact continuous_iff_continuousAt.mpr fun r ↦ by
              have hsm : (fun u : ℝ ↦
                  NormedSpace.exp (((-u : ℝ) : ℂ) • ((-Complex.I) • G.lapMatrix ℂ)) x a) =
                  fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • (Complex.I • G.lapMatrix ℂ)) x a := by
                ext u
                rw [Complex.ofReal_neg, neg_smul, neg_smul, smul_neg, neg_neg]
              rw [hsm]
              exact (hasDerivAt_exp_ofReal_smul_matrix
                (Complex.I • G.lapMatrix ℂ) r x a).continuousAt
          have h2 : Continuous (fun r : ℝ ↦ y r a) := by
            simp only [y, mulVec, dotProduct]
            refine continuous_sum_finset Finset.univ _ fun b _ ↦ ?_
            exact (continuous_iff_continuousAt.mpr fun r ↦
              (hasDerivAt_exp_ofReal_smul_matrix B r a b).continuousAt).mul continuous_const
          exact h1.mul h2
        have hdiff : DifferentiableOn ℝ (fun r ↦ z r x) (Set.Ioi 0) := fun r hr ↦
          (hz_deriv r hr x).differentiableAt.differentiableWithinAt
        have hder0 : (Set.Ioi (0 : ℝ)).EqOn (deriv (fun u ↦ z u x)) 0 := fun r hr ↦
          (hz_deriv r hr x).deriv
        have hconst_pos : ∀ r : ℝ, 0 < r → z r x = z s x := fun r hr ↦
          isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected hdiff hder0
            hr hpos
        have hlim := (hcont_all.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        have hseq : ((fun r : ℝ ↦ z r x) ∘ fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) = fun _ ↦ z s x := by
          ext n; exact hconst_pos (1 / ((n : ℝ) + 1)) (by positivity)
        rw [hseq] at hlim
        exact tendsto_nhds_unique tendsto_const_nhds hlim
    have hz0 : z 0 = w := by simp [z, y, NormedSpace.exp_zero]
    rw [hz0] at hz_eq0
    have hmul := congrArg (NormedSpace.exp ((s : ℂ) • ((-Complex.I) • G.lapMatrix ℂ)) *ᵥ ·) hz_eq0
    dsimp only [z] at hmul
    rw [Matrix.mulVec_mulVec] at hmul
    have hinv : NormedSpace.exp ((s : ℂ) • ((-Complex.I) • G.lapMatrix ℂ)) *
        NormedSpace.exp (((-s : ℝ) : ℂ) • ((-Complex.I) • G.lapMatrix ℂ)) = 1 := by
      rw [Complex.ofReal_neg, ← exp_add_smul_matrix, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero]
    rw [hinv, Matrix.one_mulVec] at hmul
    exact hmul
  -- Step 4: Expand `w` in the orthonormal eigenbasis of `G.lapMatrix ℂ` and apply exponential
  -- linear independence.
  let hL := isHermitian_lapMatrix_C G
  let b := hL.eigenvectorBasis
  let evs : Finset ℝ := Finset.univ.image hL.eigenvalues
  let wSpec : ℝ → V → ℂ := fun lam ↦
    ∑ j ∈ Finset.univ.filter (fun j ↦ hL.eigenvalues j = lam),
      (inner ℂ (b j) ((EuclideanSpace.equiv V ℂ).symm w)) • (b j).ofLp
  have hw_decomp : w = ∑ lam ∈ evs, wSpec lam := by
    have hrepr := b.sum_repr' ((EuclideanSpace.equiv V ℂ).symm w)
    have hpt : w = ∑ j : V, (inner ℂ (b j) ((EuclideanSpace.equiv V ℂ).symm w)) • (b j).ofLp := by
      ext x
      have hx := congrArg (fun v : EuclideanSpace ℂ V ↦ v.ofLp x) hrepr
      simpa [Finset.sum_apply, Pi.smul_apply] using hx.symm
    rw [hpt]
    simpa [evs, wSpec] using
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := evs) (g := hL.eigenvalues)
        (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (f := fun j ↦ (inner ℂ (b j) ((EuclideanSpace.equiv V ℂ).symm w)) • (b j).ofLp)).symm
  have hwSpec_eig : ∀ lam : ℝ, G.lapMatrix ℂ *ᵥ wSpec lam = (lam : ℂ) • wSpec lam := by
    intro lam
    simp only [wSpec, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlam : hL.eigenvalues j = lam := (Finset.mem_filter.mp hj).2
    have hmul := hL.mulVec_eigenvectorBasis j
    change _ • (G.lapMatrix ℂ *ᵥ (b j).ofLp) = _
    rw [show (b j).ofLp = ⇑(hL.eigenvectorBasis j) from rfl, hmul, hlam]
    rw [smul_comm]
    rfl
  have hexp_eig : ∀ (lam : ℝ) (s : ℝ),
      NormedSpace.exp ((s : ℂ) • ((-Complex.I) • G.lapMatrix ℂ)) *ᵥ wSpec lam =
        Complex.exp (-Complex.I * (lam : ℂ) * (s : ℂ)) • wSpec lam := by
    intro lam s
    have hd : ∀ τ : ℝ, ∀ x : V,
        HasDerivAt (fun r : ℝ ↦ (Complex.exp (-Complex.I * (lam : ℂ) * (r : ℂ)) • wSpec lam) x)
          ((((-Complex.I) • G.lapMatrix ℂ) *ᵥ
            (Complex.exp (-Complex.I * (lam : ℂ) * (τ : ℂ)) • wSpec lam)) x) τ := by
      intro τ x
      have hlin : HasDerivAt (fun r : ℝ ↦ -Complex.I * (lam : ℂ) * (r : ℂ))
          (-Complex.I * (lam : ℂ)) τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (-Complex.I * (lam : ℂ))
      have hmul := (hlin.cexp).mul_const (wSpec lam x)
      have hrhs : Complex.exp (-Complex.I * (lam : ℂ) * (τ : ℂ)) * (-Complex.I * (lam : ℂ)) *
            wSpec lam x =
          (((-Complex.I) • G.lapMatrix ℂ) *ᵥ
            (Complex.exp (-Complex.I * (lam : ℂ) * (τ : ℂ)) • wSpec lam)) x := by
        rw [Matrix.mulVec_smul, Matrix.smul_mulVec, hwSpec_eig lam]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hfun : (fun r : ℝ ↦ (Complex.exp (-Complex.I * (lam : ℂ) * (r : ℂ)) • wSpec lam) x) =
          fun r : ℝ ↦ Complex.exp (-Complex.I * (lam : ℂ) * (r : ℂ)) * wSpec lam x := rfl
      rw [hfun]
      rwa [hrhs] at hmul
    have heq := vec_ode_unique_C ((-Complex.I) • G.lapMatrix ℂ)
      (fun r ↦ Complex.exp (-Complex.I * (lam : ℂ) * (r : ℂ)) • wSpec lam) hd s
    simpa [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] using heq.symm
  have hsum_m : ∀ s : ℝ, 0 ≤ s →
      ∑ lam ∈ evs, wSpec lam m * Complex.exp (-Complex.I * (lam : ℂ) * (s : ℂ)) = 0 := by
    intro s hs
    have hy := congrFun (hy_eq_lap s hs) m
    rw [hym s hs] at hy
    rw [hw_decomp, Matrix.mulVec_sum] at hy
    simp_rw [hexp_eig] at hy
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hy
    have hcomm : ∑ lam ∈ evs, wSpec lam m * Complex.exp (-Complex.I * (lam : ℂ) * (s : ℂ)) =
        ∑ lam ∈ evs, Complex.exp (-Complex.I * (lam : ℂ) * (s : ℂ)) * wSpec lam m :=
      Finset.sum_congr rfl fun lam _ ↦ mul_comm _ _
    rw [hcomm, ← hy]
  have hwSpec_m_zero : ∀ lam ∈ evs, wSpec lam m = 0 :=
    linear_indep_exp_neg_I_mul evs (fun lam ↦ wSpec lam m) hsum_m
  -- Step 5: Orthogonality to `u (t (φ k))` passes to the limit `w`, forcing `w = 0`.
  have hw_orth : ∀ lam ∈ evs, star (wSpec lam) ⬝ᵥ w = 0 := by
    intro lam hlam
    have hdot_lim : Tendsto (fun k ↦ star (wSpec lam) ⬝ᵥ u (t (φ k))) atTop
        (𝓝 (star (wSpec lam) ⬝ᵥ w)) := by
      simp only [dotProduct]
      exact tendsto_sum_finset Finset.univ _ _ fun x _ ↦
        tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hw_lim) x)
    have hzero : (fun k ↦ star (wSpec lam) ⬝ᵥ u (t (φ k))) = fun _ ↦ (0 : ℂ) := by
      ext k
      exact hdark_orth lam (wSpec lam) (hwSpec_eig lam) (hwSpec_m_zero lam hlam) (t (φ k))
    rw [hzero] at hdot_lim
    exact tendsto_nhds_unique hdot_lim tendsto_const_nhds
  have hw_dot_zero : star w ⬝ᵥ w = 0 := by
    calc
      star w ⬝ᵥ w = (∑ lam ∈ evs, star (wSpec lam)) ⬝ᵥ w := by
        rw [hw_decomp]
        congr 1
        ext x
        simp [Pi.star_apply, Finset.sum_apply]
      _ = ∑ lam ∈ evs, star (wSpec lam) ⬝ᵥ w := by
        simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = 0 := Finset.sum_eq_zero fun lam hlam ↦ hw_orth lam hlam
  have hw_zero : ∀ v : V, w v = 0 := by
    have hre := congrArg Complex.re hw_dot_zero
    simp only [dotProduct, Complex.re_sum, Complex.zero_re] at hre
    have hsq_sum : ∑ v : V, ‖w v‖ ^ 2 = 0 := by
      refine (Finset.sum_congr rfl fun v _ ↦ ?_).symm.trans hre
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    intro v
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg _).mp hsq_sum v
      (Finset.mem_univ v)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv0)
  -- Step 6: Since `ρInf (some v) (some v) = w v * star (w v) = 0`, `sinkPop ρInf = 1`.
  have hdiag_inf : ∀ v : V, (ρInf (some v) (some v)).re = 0 := by
    intro v
    have h1 : Tendsto (fun k ↦ sqwsState G m rate 0 γ Γ (t (φ k)) (some v) (some v)) atTop
        (𝓝 (ρInf (some v) (some v))) :=
      (tendsto_pi_nhds.mp
        ((tendsto_pi_nhds.mp (hlim.comp hφ_mono.tendsto_atTop)) (some v))) (some v)
    have h2 : Tendsto (fun k ↦ sqwsState G m rate 0 γ Γ (t (φ k)) (some v) (some v)) atTop
        (𝓝 (w v * star (w v))) := by
      simp_rw [hvertex_block]
      exact ((tendsto_pi_nhds.mp hw_lim) v).mul
        (Complex.continuous_conj.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hw_lim) v))
    have heq := tendsto_nhds_unique h1 h2
    rw [heq, hw_zero v, zero_mul, Complex.zero_re]
  have hsink1 : sinkPop ρInf = 1 := by
    have hsum := sinkPop_add_sum_vertex_diag hdm_inf.2
    simp only [hdiag_inf, Finset.sum_const_zero, add_zero] at hsum
    exact hsum
  exact eq_sinkProjector_of_sinkPop_eq_one hdm_inf hsink1

end ZeroOmegaConvergence

section UnifiedConvergenceAndSharpness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Unified Asymptotic Sink Convergence (`main.tex:300`)**: For every finite connected graph $G$,
marked vertex $m$, nonzero classical rate, $\gamma \in \mathbb{R}$, $\Gamma > 0$, and **every**
$\omega \in [0, 1]$ (in fact every $\omega \ge 0$), the SQWS trajectory $\rho(t)$ starting from
the uniform superposition converges to the pure sink state $|\phi\rangle\langle\phi|$ as
$t \to \infty$. -/
theorem tendsto_sqwsState_sinkProjector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (m : V) {rate : ℝ} (hrate : rate ≠ 0) {ω : ℝ} (hω : 0 ≤ ω)
    (γ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun t ↦ sqwsState G m rate ω γ Γ t) atTop (𝓝 (sinkProjector V)) := by
  have : Nonempty V := hG.nonempty
  rcases eq_or_lt_of_le hω with rfl | hpos
  · exact tendsto_sqwsState_sinkProjector_of_omega_zero hG m rate γ hΓ
  · simp_rw [sqwsState_eq]
    exact tendsto_sqws_sinkProjector_of_omega_pos hG m hrate hpos γ hΓ
      isDensityMatrix_sqwsInitialState

/-- Asymptotic sink population convergence: $p_\phi(t) \to 1$ as $t \to \infty$ (`main.tex:300`). -/
theorem tendsto_sinkPop_sqwsState_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (m : V) {rate : ℝ} (hrate : rate ≠ 0) {ω : ℝ} (hω : 0 ≤ ω)
    (γ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun t ↦ sinkPop (sqwsState G m rate ω γ Γ t)) atTop (𝓝 1) := by
  have hlim := tendsto_sqwsState_sinkProjector hG m hrate hω γ hΓ
  have hsink_cont : Continuous (fun X : Matrix (Option V) (Option V) ℂ ↦ sinkPop X) := by
    have hfun : (fun X : Matrix (Option V) (Option V) ℂ ↦ sinkPop X) =
        fun X ↦ (X none none).re := by
      ext X; exact sinkPop_eq_re_entry X
    rw [hfun]
    exact Complex.continuous_re.comp ((continuous_apply none).comp (continuous_apply none))
  have hsink1 : sinkPop (sinkProjector V) = 1 := by
    rw [sinkPop_eq_re_entry, sinkProjector_eq]; simp
  rw [← hsink1]
  exact (hsink_cont.tendsto _).comp hlim

/-- **Asymptotic Transfer Efficiency Convergence (`main.tex:165, 300`)**: Under the same hypotheses,
the Cesàro-averaged transfer efficiency $E(\omega, \gamma, t) = \frac{1}{t}\int_0^t p_\phi(\tau)
\,d\tau$ converges to $1$ as $t \to \infty$. -/
theorem tendsto_transferEfficiency_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (m : V) {rate : ℝ} (hrate : rate ≠ 0) {ω : ℝ} (hω : 0 ≤ ω)
    (γ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun t ↦ transferEfficiency G m rate ω γ Γ t) atTop (𝓝 1) := by
  have : Nonempty V := hG.nonempty
  have hp_lim := tendsto_sinkPop_sqwsState_one hG m hrate hω γ hΓ
  rw [Metric.tendsto_atTop] at hp_lim ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hp_lim (ε / 2) (half_pos hε)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let T : ℝ := max M (2 * M / ε + 1)
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht_M : M ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le hM_pos ht_M
  have ht_eps : 2 * M / ε < t := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) ht)
  have hupper : transferEfficiency G m rate ω γ Γ t ≤ 1 :=
    transferEfficiency_le_one G m rate hω γ hΓ.le ht_pos
  have hcont := continuous_sinkPop_sqwsState G m rate ω γ Γ
  have hsplit : ∫ τ in (0 : ℝ)..t, sinkPop (sqwsState G m rate ω γ Γ τ) =
      (∫ τ in (0 : ℝ)..M, sinkPop (sqwsState G m rate ω γ Γ τ)) +
      (∫ τ in M..t, sinkPop (sqwsState G m rate ω γ Γ τ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 M) (hcont.intervalIntegrable M t)).symm
  have hpart1 : 0 ≤ ∫ τ in (0 : ℝ)..M, sinkPop (sqwsState G m rate ω γ Γ τ) :=
    intervalIntegral.integral_nonneg hM_pos.le fun τ hτ ↦
      (sinkPop_sqwsState_mem_Icc G m rate hω γ hΓ.le hτ.1).1
  have hpart2 : (t - M) * (1 - ε / 2) ≤
      ∫ τ in M..t, sinkPop (sqwsState G m rate ω γ Γ τ) := by
    have hconst : ∫ _ in M..t, (1 - ε / 2 : ℝ) = (t - M) * (1 - ε / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on ht_M intervalIntegrable_const
      (hcont.intervalIntegrable M t) fun τ hτ ↦ ?_
    have hdist := hM₀ τ (le_trans (le_max_left _ _) hτ.1)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hE_ge : (t - M) / t * (1 - ε / 2) ≤ transferEfficiency G m rate ω γ Γ t := by
    rw [transferEfficiency_eq, hsplit]
    have htot : (t - M) * (1 - ε / 2) ≤
        (∫ τ in (0 : ℝ)..M, sinkPop (sqwsState G m rate ω γ Γ τ)) +
        (∫ τ in M..t, sinkPop (sqwsState G m rate ω γ Γ τ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr ht_pos.le)
    calc
      (t - M) / t * (1 - ε / 2) = t⁻¹ * ((t - M) * (1 - ε / 2)) := by
        rw [div_eq_mul_inv]; ring
      _ ≤ t⁻¹ * ((∫ τ in (0 : ℝ)..M, sinkPop (sqwsState G m rate ω γ Γ τ)) +
          (∫ τ in M..t, sinkPop (sqwsState G m rate ω γ Γ τ))) := hmul
  have hMt : M / t < ε / 2 := by
    rw [div_lt_iff₀ ht_pos]
    have h1 := (div_lt_iff₀ hε).mp ht_eps
    linarith
  have hlower : 1 - ε < transferEfficiency G m rate ω γ Γ t := by
    have h1 : (t - M) / t = 1 - M / t := by
      rw [sub_div, div_self ht_pos.ne']
    rw [h1] at hE_ge
    have hprod : 1 - ε < (1 - M / t) * (1 - ε / 2) := by
      have hpos_m : 0 < M / t := div_pos hM_pos ht_pos
      nlinarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end UnifiedConvergenceAndSharpness

end

end Papers.arxiv_2503_01762
