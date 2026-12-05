module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ouattara Kouma, Gossrin Jean-Marc
   Bomisso, Bérenger Akon Kpata, Kidjégbo Augustin Touré, "Analysis of the weak formulation
   of a coupled nonlinear parabolic system modeling a heat exchanger", arXiv:2505.06623,
   https://arxiv.org/abs/2505.06623. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06623.GalerkinBasis
public import TauCeti.Analysis.PDE.Parabolic.Existence
public import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Uniform a priori estimates, existence, and uniqueness of weak solutions (Section 4)

This file formalizes Theorems 4.3, 4.4, and 4.5 (`\label{theoreme2}`, `\label{theoreme3}`,
`\label{theoreme4}`) of Kouma et al., *Analysis of the weak formulation of a coupled nonlinear
parabolic system modeling a heat exchanger* (`arXiv:2505.06623`):

1. **Uniform a priori estimates (Theorem 4.3, `\label{theoreme2}`)**: for any $T > 0$ and any
   $m$-mode Galerkin approximation $\hat{\mathbf{U}}^m$, the norms
   $\sup_{0 \le t \le T} \|\iota \hat{\mathbf{U}}^m(t)\|_{\mathbb{H}_2}^2$,
   $\int_0^T \|\hat{\mathbf{U}}^m(t)\|_{\mathcal{V}}^2\,dt$, and
   $\int_0^T \|\partial_t \hat{\mathbf{U}}^m(t)\|_{\mathcal{V}'}^2\,dt$ are bounded by
   $C_0 \bigl(\|\hat{\mathbf{U}}_0\|_{\mathbb{H}_2}^2 +
   \int_0^T \|\mathbb{S}(s)\|_{\mathbb{H}_2}^2\,ds\bigr)$ with a constant $C_0 > 0$ independent
   of $m$.
2. **Existence of a weak solution (Theorem 4.4, `\label{theoreme3}`)**: for any $T > 0$,
   $\hat{\mathbf{U}}_0 \in \mathbb{H}_2$, and $\mathbb{S} \in L^2(0,T;\mathbb{H}_2)$, there
   exists a weak solution $\hat{\mathbf{U}}$ in the sense of Definition 3.1 (`IsWeakSolution`).
3. **Uniqueness of the weak solution (Theorem 4.5, `\label{theoreme4}`)**: any two weak
   solutions with the same initial data $\hat{\mathbf{U}}_0$ and source $\mathbb{S}$ coincide.

## Main declarations

* `Papers.«arxiv-2505.06623».galerkinApprox_apriori_est`: Theorem 4.3 (`\label{theoreme2}`).
* `Papers.«arxiv-2505.06623».exists_weakSolution`: Theorem 4.4 (`\label{theoreme3}`).
* `Papers.«arxiv-2505.06623».unique_weakSolution`: Theorem 4.5 (`\label{theoreme4}`).
* `Papers.«arxiv-2505.06623».existsUnique_weakSolution`: combined existence and uniqueness.

## Source correspondence

* Section 4.1.2 (`kouma_projet2.tex`, lines 503–582): Theorem 4.3 (`\label{theoreme2}`) and
  estimates `(4.9)`–`(4.12)` (`\label{e18}`–`\label{e23}`).
* Section 4.1.3 (`kouma_projet2.tex`, lines 584–643): Theorem 4.4 (`\label{theoreme3}`).
* Section 4.2 (`kouma_projet2.tex`, lines 645–676): Theorem 4.5 (`\label{theoreme4}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter intervalIntegral
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2505_06623

/-! ### Bessel bound at $t = 0$ and $\mathcal{V}$-orthogonal Galerkin projection -/

private theorem galerkin_init_norm_sq_le {C : HeatExchangerCoeff} (B : JointGalerkinBasis C)
    (m : ℕ) (U₀ : H2Space) (c0 : Region × Fin m → ℝ)
    (hc0 : ∀ (α : Region) (j : Fin m),
      c0 (α, j) = opL U₀ (embedV C (singleV C α (B.eigvec α j.1))) α) :
    ‖embedV C (galerkinTrialMap B m c0)‖ ^ 2 ≤ ‖U₀‖ ^ 2 := by
  have heq : ‖embedV C (galerkinTrialMap B m c0)‖ ^ 2 = ∑ p : Region × Fin m, c0 p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, embedV_galerkinTrialMap_inner]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hcoeff : ∀ p : Region × Fin m, c0 p = B.h2Basis.repr U₀ (p.1, p.2.1) := by
    intro ⟨α, j⟩
    rw [hc0 α j, HilbertBasis.repr_apply_apply, ← B.embed_single_eq]
    rw [PiLp.inner_apply, Finset.sum_eq_single α]
    · simp [opL_apply, real_inner_comm]
    · intro β _ hβα
      simp [singleV_apply_ne C hβα]
    · intro hmem
      exact (hmem (Finset.mem_univ α)).elim
  rw [heq]
  simp_rw [hcoeff]
  let emb : (Region × Fin m) ↪ (Region × ℕ) :=
    ⟨fun p => (p.1, p.2.1), fun p q h => by
      have h1 : p.1 = q.1 ∧ (p.2 : ℕ) = (q.2 : ℕ) := Prod.mk.inj h
      exact Prod.ext h1.1 (Fin.ext h1.2)⟩
  have hsum_map : ∑ p : Region × Fin m, (B.h2Basis.repr U₀ (p.1, p.2.1)) ^ 2 =
      ∑ q ∈ Finset.univ.map emb, (B.h2Basis.repr U₀ q) ^ 2 := by
    rw [Finset.sum_map]
    rfl
  rw [hsum_map]
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hle := lp.sum_rpow_le_norm_rpow hp2 (B.h2Basis.repr U₀) (Finset.univ.map emb)
  simpa [Real.norm_eq_abs, sq_abs] using hle

private theorem galerkin_proj_norm_le {C : HeatExchangerCoeff} (B : JointGalerkinBasis C)
    (m : ℕ) (φ : RegionProd C) :
    ‖galerkinTrialMap B m (fun p => ⟪embedV C φ, B.h2Basis (p.1, p.2.1)⟫_ℝ)‖ ≤ ‖φ‖ := by
  let φ₁ := galerkinTrialMap B m (fun p => ⟪embedV C φ, B.h2Basis (p.1, p.2.1)⟫_ℝ)
  let φ₂ := φ - φ₁
  have horth_H2 : ∀ p : Region × Fin m,
      ⟪B.h2Basis (p.1, p.2.1), embedV C φ₂⟫_ℝ = 0 := by
    intro p
    have hemb : embedV C φ₁ =
        ∑ q : Region × Fin m, ⟪embedV C φ, B.h2Basis (q.1, q.2.1)⟫_ℝ • B.h2Basis (q.1, q.2.1) := by
      change embedV C (∑ q : Region × Fin m,
        ⟪embedV C φ, B.h2Basis (q.1, q.2.1)⟫_ℝ • singleV C q.1 (B.eigvec q.1 q.2.1)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, B.embed_single_eq]
    have hip1 : ⟪B.h2Basis (p.1, p.2.1), embedV C φ₁⟫_ℝ =
        ⟪embedV C φ, B.h2Basis (p.1, p.2.1)⟫_ℝ := by
      rw [hemb, inner_sum, Finset.sum_eq_single p]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq,
          B.h2Basis.orthonormal.1 (p.1, p.2.1)]
        ring
      · intro q _ hqp
        rw [inner_smul_right]
        have hne : (p.1, p.2.1) ≠ (q.1, q.2.1) := by
          intro h
          apply hqp
          have h1 : p.1 = q.1 ∧ (p.2 : ℕ) = (q.2 : ℕ) := Prod.mk.inj h
          exact Prod.ext h1.1.symm (Fin.ext h1.2.symm)
        rw [B.h2Basis.orthonormal.2 hne, mul_zero]
      · intro hmem
        exact (hmem (Finset.mem_univ p)).elim
    have hsub : embedV C φ₂ = embedV C φ - embedV C φ₁ := map_sub (embedV C) φ φ₁
    rw [hsub, inner_sub_right, hip1, real_inner_comm (embedV C φ), sub_self]
  have horth_V : ⟪φ₁, φ₂⟫_ℝ = 0 := by
    change ⟪∑ p : Region × Fin m,
      ⟪embedV C φ, B.h2Basis (p.1, p.2.1)⟫_ℝ • singleV C p.1 (B.eigvec p.1 p.2.1), φ₂⟫_ℝ = 0
    rw [sum_inner]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    have hipV : ⟪singleV C p.1 (B.eigvec p.1 p.2.1), φ₂⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single p.1]
      · simp only [singleV_apply_same]
        rw [B.inner_eigvec_eq]
        have heq_emb : RegionSpace.toL2 (B.eigvec p.1 p.2.1) =
            (B.h2Basis (p.1, p.2.1)).ofLp p.1 := by
          have h := congrFun (congrArg WithLp.ofLp (B.embed_single_eq p.1 p.2.1)) p.1
          simpa [embedV_apply, singleV_apply_same] using h
        have hip2 : ⟪B.h2Basis (p.1, p.2.1), embedV C φ₂⟫_ℝ =
            ⟪(B.h2Basis (p.1, p.2.1)).ofLp p.1, ((embedV C) φ₂).ofLp p.1⟫_ℝ := by
          rw [PiLp.inner_apply, Finset.sum_eq_single p.1]
          · intro β _ hβp
            have hb0 : (B.h2Basis (p.1, p.2.1)).ofLp β = 0 := by
              have := congrFun (congrArg WithLp.ofLp (B.embed_single_eq p.1 p.2.1)) β
              simp only [embedV_apply, singleV_apply_ne C hβp, map_zero] at this
              exact this.symm
            rw [hb0, inner_zero_left]
          · intro hmem
            exact (hmem (Finset.mem_univ p.1)).elim
        rw [heq_emb, ← embedV_apply, ← hip2, horth_H2 p, mul_zero]
      · intro β _ hβp
        simp only [singleV_apply_ne C hβp, inner_zero_left]
      · intro hmem
        exact (hmem (Finset.mem_univ p.1)).elim
    rw [hipV, mul_zero]
  have hpyth : ‖φ‖ ^ 2 = ‖φ₁‖ ^ 2 + ‖φ₂‖ ^ 2 := by
    have hsum : φ₁ + φ₂ = φ := add_sub_cancel φ₁ φ
    rw [← hsum, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm φ₁ φ₂, horth_V, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hsq : ‖φ₁‖ ^ 2 ≤ ‖φ‖ ^ 2 := by linarith [sq_nonneg ‖φ₂‖]
  nlinarith [norm_nonneg φ₁, norm_nonneg φ]

theorem memLp_deriv_of_galerkinODE (C : HeatExchangerCoeff) (B : JointGalerkinBasis C)
    {T : ℝ} (hT : 0 < T) (m : ℕ) {S : ℝ → H2Space}
    (hS : MemLp S 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (c : C(Icc (0 : ℝ) T, Region × Fin m → ℝ))
    (hode : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      deriv (IccExtend hT.le c) t +
        Matrix.mulVec (galerkinMatrix C B m) (IccExtend hT.le c t) =
        galerkinSource B m S t) :
    MemLp (deriv (IccExtend hT.le c)) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let cExt := IccExtend hT.le c
  let matTerm : ℝ → Region × Fin m → ℝ := fun t => -galerkinMatrixCLM C B m (cExt t)
  have hmat_cont : Continuous matTerm :=
    (-galerkinMatrixCLM C B m).continuous.comp c.continuous.Icc_extend'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hmat_cont.continuousOn
  have hmat_memLp : MemLp matTerm 2 μ := by
    refine MemLp.of_bound hmat_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hM t (Ioo_subset_Icc_self ht)
  have hrhs : MemLp (fun t => matTerm t + galerkinSource B m S t) 2 μ :=
    hmat_memLp.add (memLp_galerkinSource C B m hS)
  refine hrhs.ae_eq ?_
  filter_upwards [hode] with t ht
  ext p
  have hp := congrFun ht p
  simp only [Pi.add_apply, matTerm, galerkinMatrixCLM_apply, Pi.neg_apply] at hp ⊢
  linarith

/-! ### Theorem 4.3 (`\label{theoreme2}`): uniform a priori estimates -/

/-- **Theorem 4.3 (`\label{theoreme2}`, A priori estimates)**:
Let $T > 0$ be fixed. There exists a uniform constant $C_0 > 0$ (independent of the Galerkin
truncation level $m$, $\hat{\mathbf{U}}_0$, and $\mathbb{S}$) such that for every
$\mathbb{S} \in L^2(0,T;\mathbb{H}_2)$, $\hat{\mathbf{U}}_0 \in \mathbb{H}_2$, and $m$-mode
Carathéodory Galerkin approximation $\hat{\mathbf{U}}^m(t) = e_m(\boldsymbol{\alpha}^m(t))$
solving `(4.5)`–`(4.6)` on $[0,T]$:
`‖ι U^m(t)‖_{H_2}^2 ≤ C_0 (‖U_0‖_{H_2}^2 + ∫_0^T ‖S(s)‖_{H_2}^2 ds)` for all $t \in [0, T]$,
`∫_0^T ‖U^m(t)‖_V^2 dt ≤ C_0 (‖U_0‖_{H_2}^2 + ∫_0^T ‖S(s)‖_{H_2}^2 ds)`, and
`∫_0^T ‖∂_t U^m(t)‖_{V'}^2 dt ≤ C_0 (‖U_0‖_{H_2}^2 + ∫_0^T ‖S(s)‖_{H_2}^2 ds)`. -/
theorem galerkinApprox_apriori_est (C : HeatExchangerCoeff) (B : JointGalerkinBasis C)
    {T : ℝ} (hT : 0 < T) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {S : ℝ → H2Space}
      (_ : MemLp S 2 (volume.restrict (Ioo (0 : ℝ) T))) (U₀ : H2Space)
      (m : ℕ) (c : C(Icc (0 : ℝ) T, Region × Fin m → ℝ)),
      let cExt : ℝ → Region × Fin m → ℝ := IccExtend hT.le c
      AbsolutelyContinuousOnInterval cExt 0 T →
      (∀ (α : Region) (j : Fin m),
        c ⟨0, left_mem_Icc.2 hT.le⟩ (α, j) =
          opL U₀ (embedV C (singleV C α (B.eigvec α j.1))) α) →
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        deriv cExt t + Matrix.mulVec (galerkinMatrix C B m) (cExt t) =
          galerkinSource B m S t) →
      let Um : ℝ → RegionProd C := fun t => galerkinTrialMap B m (cExt t)
      let dUmDual : ℝ → DualRegionProd C :=
        fun t => (embedV C).gelfandDual (embedV C (galerkinTrialMap B m (deriv cExt t)))
      (∀ t ∈ Icc (0 : ℝ) T,
        ‖embedV C (Um t)‖ ^ 2 ≤
          C₀ * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) ∧
      (∫ t in (0 : ℝ)..T, ‖Um t‖ ^ 2 ≤
        C₀ * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) ∧
      (∫ t in (0 : ℝ)..T, ‖dUmDual t‖ ^ 2 ≤
        C₀ * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) := by
  obtain ⟨α₀, β₀, hα₀, hβ₀, hgarding⟩ := garding_coupledOp C
  let Kι := ‖embedV C‖
  let KA := ‖coupledOp C‖
  let C1 := Real.exp (2 * β₀ * T) * max 1 (Kι ^ 2 / α₀)
  let C2 := C1 / α₀
  let C3 := 2 * Kι ^ 2 + 2 * KA ^ 2 * C2
  refine ⟨max (max C1 C2) C3, lt_of_lt_of_le (by positivity) (le_max_of_le_left (le_max_left _ _)),
    fun {S} hS U₀ m c hc_ac hc0 hode => ?_⟩
  dsimp only
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let cExt : ℝ → Region × Fin m → ℝ := IccExtend hT.le c
  let Lw : (Region × Fin m → ℝ) →L[ℝ] H2Space := (embedV C).comp (galerkinTrialMap B m)
  let Um : ℝ → RegionProd C := fun t => galerkinTrialMap B m (cExt t)
  let dUm : ℝ → RegionProd C := fun t => galerkinTrialMap B m (deriv cExt t)
  let dUmDual : ℝ → DualRegionProd C := fun t => (embedV C).gelfandDual (embedV C (dUm t))
  let w : ℝ → H2Space := fun t => embedV C (Um t)
  let dw : ℝ → H2Space := fun t => embedV C (dUm t)
  have hcExt_cont : Continuous cExt := c.continuous.Icc_extend'
  have hUm_cont : Continuous Um := (galerkinTrialMap B m).continuous.comp hcExt_cont
  have hw_cont : Continuous w := Lw.continuous.comp hcExt_cont
  have hderiv_memLp : MemLp (deriv cExt) 2 μ := memLp_deriv_of_galerkinODE C B hT m hS c hode
  have hdw_memLp : MemLp dw 2 μ := Lw.comp_memLp' hderiv_memLp
  have hdUmDual_memLp : MemLp dUmDual 2 μ := (embedV C).gelfandDual.comp_memLp' hdw_memLp
  have hS_sq_int : IntegrableOn (fun s => ‖S s‖ ^ 2) (Ioo (0 : ℝ) T) volume :=
    hS.norm.integrable_sq
  have hS_sq_ii : ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => ‖S s‖ ^ 2) volume 0 t := fun t ht =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      (hS_sq_int.mono_set (Ioo_subset_Ioo_right ht.2))
  have hgal_eq_of_pt : ∀ {t : ℝ},
      deriv cExt t + Matrix.mulVec (galerkinMatrix C B m) (cExt t) = galerkinSource B m S t →
      ∀ v : Region × Fin m → ℝ,
        ⟪dw t, embedV C (galerkinTrialMap B m v)⟫_ℝ +
          coupledOp C (Um t) (galerkinTrialMap B m v) =
        ⟪S t, embedV C (galerkinTrialMap B m v)⟫_ℝ := by
    intro t ht_ode v
    have hlin : ∀ q : Region × Fin m,
        ⟪dw t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ +
          coupledOp C (Um t) (galerkinTrialMap B m (Pi.single q 1)) =
        ⟪S t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ := by
      intro ⟨α, i⟩
      have hi := congrFun ht_ode (α, i)
      simp only [Pi.add_apply] at hi
      have hm : ⟪dw t, embedV C (galerkinTrialMap B m (Pi.single (α, i) 1))⟫_ℝ =
          deriv cExt t (α, i) := by
        rw [embedV_galerkinTrialMap_inner, Finset.sum_eq_single (α, i)]
        · simp
        · intro q _ hq; simp [hq]
        · intro hmem; exact (hmem (Finset.mem_univ (α, i))).elim
      have hmat : coupledOp C (Um t) (galerkinTrialMap B m (Pi.single (α, i) 1)) =
          Matrix.mulVec (galerkinMatrix C B m) (cExt t) (α, i) := by
        rw [galerkinTrialMap_single]
        exact coupledOp_galerkinTrialMap_single C B m (cExt t) α i
      have hrhs : ⟪S t, embedV C (galerkinTrialMap B m (Pi.single (α, i) 1))⟫_ℝ =
          galerkinSource B m S t (α, i) := by
        rw [galerkinTrialMap_single, PiLp.inner_apply, Finset.sum_eq_single α]
        · simp [galerkinSource_apply, opL_apply]
        · intro β _ hβα; simp [singleV_apply_ne C hβα]
        · intro hmem; exact (hmem (Finset.mem_univ α)).elim
      rw [hm, hmat, hrhs]
      exact hi
    have hv_decomp : v = ∑ q : Region × Fin m, v q • Pi.single q 1 := by
      ext q
      rw [Finset.sum_apply, Finset.sum_eq_single q]
      · simp
      · intro r _ hrq; simp [hrq]
      · intro hmem; exact (hmem (Finset.mem_univ q)).elim
    rw [hv_decomp]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := hlin q
    calc v q * ⟪dw t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ +
        v q * coupledOp C (Um t) (galerkinTrialMap B m (Pi.single q 1))
        = v q * (⟪dw t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ +
            coupledOp C (Um t) (galerkinTrialMap B m (Pi.single q 1))) := by ring
      _ = v q * ⟪S t, embedV C (galerkinTrialMap B m (Pi.single q 1))⟫_ℝ := by rw [hq]
  have hpt_ineq_ae : ∀ᵐ t ∂μ,
      2 * ⟪dw t, w t⟫_ℝ + α₀ * ‖Um t‖ ^ 2 ≤
        2 * β₀ * ‖w t‖ ^ 2 + (Kι ^ 2 / α₀) * ‖S t‖ ^ 2 := by
    filter_upwards [hode] with t ht_ode
    have hid := hgal_eq_of_pt ht_ode (cExt t)
    have hg := hgarding (Um t)
    have hcs : 2 * ⟪S t, w t⟫_ℝ ≤ α₀ * ‖Um t‖ ^ 2 + (Kι ^ 2 / α₀) * ‖S t‖ ^ 2 := by
      have h1 : ⟪S t, w t⟫_ℝ ≤ Kι * ‖S t‖ * ‖Um t‖ := by
        calc ⟪S t, w t⟫_ℝ ≤ ‖S t‖ * ‖w t‖ := real_inner_le_norm _ _
          _ ≤ ‖S t‖ * (Kι * ‖Um t‖) :=
              mul_le_mul_of_nonneg_left ((embedV C).le_opNorm _) (norm_nonneg _)
          _ = Kι * ‖S t‖ * ‖Um t‖ := by ring
      have hsq : 0 ≤ (Real.sqrt α₀ * ‖Um t‖ - (Kι / Real.sqrt α₀) * ‖S t‖) ^ 2 := sq_nonneg _
      have hsqrt : Real.sqrt α₀ ^ 2 = α₀ := Real.sq_sqrt hα₀.le
      have hsqrt_ne : Real.sqrt α₀ ≠ 0 := (Real.sqrt_pos.2 hα₀).ne'
      have hcancel : Real.sqrt α₀ * (Kι / Real.sqrt α₀) = Kι :=
        mul_div_cancel₀ Kι hsqrt_ne
      have hexp : (Real.sqrt α₀ * ‖Um t‖ - (Kι / Real.sqrt α₀) * ‖S t‖) ^ 2 =
          α₀ * ‖Um t‖ ^ 2 + (Kι ^ 2 / α₀) * ‖S t‖ ^ 2 - 2 * (Kι * ‖S t‖ * ‖Um t‖) := by
        calc (Real.sqrt α₀ * ‖Um t‖ - (Kι / Real.sqrt α₀) * ‖S t‖) ^ 2
            = Real.sqrt α₀ ^ 2 * ‖Um t‖ ^ 2 + (Kι ^ 2 / Real.sqrt α₀ ^ 2) * ‖S t‖ ^ 2 -
                2 * (Real.sqrt α₀ * (Kι / Real.sqrt α₀)) * (‖S t‖ * ‖Um t‖) := by ring
          _ = α₀ * ‖Um t‖ ^ 2 + (Kι ^ 2 / α₀) * ‖S t‖ ^ 2 - 2 * (Kι * ‖S t‖ * ‖Um t‖) := by
              rw [hsqrt, hcancel]
              ring
      rw [hexp] at hsq
      linarith
    dsimp only [w] at hid hg hcs ⊢
    linarith
  let g : ℝ → ℝ := fun t => Real.exp (-2 * β₀ * t) * ‖w t‖ ^ 2
  let g' : ℝ → ℝ := fun t =>
    Real.exp (-2 * β₀ * t) * (2 * ⟪dw t, w t⟫_ℝ - 2 * β₀ * ‖w t‖ ^ 2)
  have hgron : ∀ t ∈ Icc (0 : ℝ) T,
      Real.exp (-2 * β₀ * t) * ‖w t‖ ^ 2 +
        α₀ * ∫ s in (0 : ℝ)..t, Real.exp (-2 * β₀ * s) * ‖Um s‖ ^ 2 ≤
      ‖U₀‖ ^ 2 + (Kι ^ 2 / α₀) * ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 := by
    intro t ht
    have hsub_uIcc : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right ht.2
    let fExp : ℝ → ℝ := fun s => Real.exp (-2 * β₀ * s)
    let fExp' : ℝ → ℝ := fun s => Real.exp (-2 * β₀ * s) * (-2 * β₀)
    let qNorm : ℝ → ℝ := fun s => ‖w s‖ ^ 2
    let qNorm' : ℝ → ℝ := fun s => 2 * ⟪dw s, w s⟫_ℝ
    have hφ_exp : ContDiff ℝ 1 (fun s : ℝ => Real.exp (-2 * β₀ * s)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hid_ac : AbsolutelyContinuousOnInterval id 0 t :=
      (LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := t)
    have hf_ac : AbsolutelyContinuousOnInterval fExp 0 t :=
      AbsolutelyContinuousOnInterval.comp_of_contDiffAt
        (φ := fun s : ℝ => Real.exp (-2 * β₀ * s)) hid_ac
        fun _ _ => hφ_exp.contDiffAt
    have hff' : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt fExp (fExp' s) s :=
      ae_of_all _ fun s _ => by
        simpa [fExp, fExp'] using ((hasDerivAt_id s).const_mul (-2 * β₀)).exp
    have hq_cd : ContDiff ℝ 1 (fun x : Region × Fin m → ℝ => ‖Lw x‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp Lw.contDiff
    have hq_ac : AbsolutelyContinuousOnInterval qNorm 0 t :=
      AbsolutelyContinuousOnInterval.comp_of_contDiffAt
        (φ := fun x : Region × Fin m → ℝ => ‖Lw x‖ ^ 2) (hc_ac.mono hsub_uIcc)
        fun _ _ => hq_cd.contDiffAt
    have hqq' : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt qNorm (qNorm' s) s := by
      filter_upwards [(hc_ac.mono hsub_uIcc).boundedVariationOn.ae_differentiableAt_of_mem_uIcc]
        with s hs hmem
      have hc_d : HasDerivAt cExt (deriv cExt s) s := (hs (uIoc_subset_uIcc hmem)).hasDerivAt
      have hw_d : HasDerivAt w (dw s) s := Lw.hasFDerivAt.comp_hasDerivAt s hc_d
      simpa [qNorm, qNorm', real_inner_self_eq_norm_sq, real_inner_comm (w s), two_mul] using
        hw_d.inner ℝ hw_d
    have hibp := hf_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hq_ac hff' hqq'
    have hi_fq' : IntervalIntegrable (fun s => fExp s * qNorm' s) volume 0 t :=
      (hq_ac.intervalIntegrable_of_ae_hasDerivAt hqq').continuousOn_mul hf_ac.continuousOn
    have hi_f'q : IntervalIntegrable (fun s => fExp' s * qNorm s) volume 0 t :=
      (hf_ac.intervalIntegrable_of_ae_hasDerivAt hff').mul_continuousOn hq_ac.continuousOn
    have hg'_eq : g' = fun s => fExp s * qNorm' s + fExp' s * qNorm s := by
      funext s; dsimp [g', fExp, fExp', qNorm, qNorm']; ring
    have hg'_ii : IntervalIntegrable g' volume 0 t := by
      rw [hg'_eq]; exact hi_fq'.add hi_f'q
    have hftc : ∫ s in (0 : ℝ)..t, g' s = g t - g 0 := by
      rw [hg'_eq, intervalIntegral.integral_add hi_fq' hi_f'q, hibp]
      dsimp [g, fExp, qNorm]; ring
    have h1_ii : IntervalIntegrable
        (fun s => Real.exp (-2 * β₀ * s) * ((Kι ^ 2 / α₀) * ‖S s‖ ^ 2)) volume 0 t := by
      have heq : (fun s => Real.exp (-2 * β₀ * s) * ((Kι ^ 2 / α₀) * ‖S s‖ ^ 2)) =
          fun s => ((Kι ^ 2 / α₀) * Real.exp (-2 * β₀ * s)) * ‖S s‖ ^ 2 := by funext s; ring
      rw [heq]
      exact (hS_sq_ii t ht).continuousOn_mul (by fun_prop : Continuous _).continuousOn
    have h2_ii : IntervalIntegrable
        (fun s => Real.exp (-2 * β₀ * s) * (α₀ * ‖Um s‖ ^ 2)) volume 0 t :=
      (by fun_prop : Continuous _).intervalIntegrable 0 t
    have hsub_fun : (fun s =>
        Real.exp (-2 * β₀ * s) * ((Kι ^ 2 / α₀) * ‖S s‖ ^ 2 - α₀ * ‖Um s‖ ^ 2)) =
        (fun s => Real.exp (-2 * β₀ * s) * ((Kι ^ 2 / α₀) * ‖S s‖ ^ 2) -
          Real.exp (-2 * β₀ * s) * (α₀ * ‖Um s‖ ^ 2)) := by
      funext s; ring
    have hRHS_ii : IntervalIntegrable (fun s =>
        Real.exp (-2 * β₀ * s) * ((Kι ^ 2 / α₀) * ‖S s‖ ^ 2 - α₀ * ‖Um s‖ ^ 2)) volume 0 t := by
      rw [hsub_fun]; exact h1_ii.sub h2_ii
    have hmono : ∫ s in (0 : ℝ)..t, g' s ≤
        ∫ s in (0 : ℝ)..t,
          Real.exp (-2 * β₀ * s) * ((Kι ^ 2 / α₀) * ‖S s‖ ^ 2 - α₀ * ‖Um s‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).1 hg'_ii)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).1 hRHS_ii) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
        hpt_ineq_ae] with s hs
      dsimp only [g']
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have hsplit : ∫ s in (0 : ℝ)..t,
        Real.exp (-2 * β₀ * s) * ((Kι ^ 2 / α₀) * ‖S s‖ ^ 2 - α₀ * ‖Um s‖ ^ 2) =
        (Kι ^ 2 / α₀) * (∫ s in (0 : ℝ)..t, Real.exp (-2 * β₀ * s) * ‖S s‖ ^ 2) -
          α₀ * ∫ s in (0 : ℝ)..t, Real.exp (-2 * β₀ * s) * ‖Um s‖ ^ 2 := by
      rw [hsub_fun, intervalIntegral.integral_sub h1_ii h2_ii]
      have hc1 : (fun s => Real.exp (-2 * β₀ * s) * ((Kι ^ 2 / α₀) * ‖S s‖ ^ 2)) =
          (fun s => (Kι ^ 2 / α₀) * (Real.exp (-2 * β₀ * s) * ‖S s‖ ^ 2)) := by
        funext s; ring
      have hc2 : (fun s => Real.exp (-2 * β₀ * s) * (α₀ * ‖Um s‖ ^ 2)) =
          (fun s => α₀ * (Real.exp (-2 * β₀ * s) * ‖Um s‖ ^ 2)) := by
        funext s; ring
      rw [hc1, hc2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hS_le : ∫ s in (0 : ℝ)..t, Real.exp (-2 * β₀ * s) * ‖S s‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 := by
      have hexpS_ii : IntervalIntegrable
          (fun s => Real.exp (-2 * β₀ * s) * ‖S s‖ ^ 2) volume 0 t :=
        (hS_sq_ii t ht).continuousOn_mul (by fun_prop : Continuous _).continuousOn
      have h1 : ∫ s in (0 : ℝ)..t, Real.exp (-2 * β₀ * s) * ‖S s‖ ^ 2 ≤
          ∫ s in (0 : ℝ)..t, ‖S s‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on ht.1 hexpS_ii (hS_sq_ii t ht) fun s hs => ?_
        have hexp1 : Real.exp (-2 * β₀ * s) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [hs.1]
        simpa using mul_le_mul_of_nonneg_right hexp1 (sq_nonneg ‖S s‖)
      have h2 : ∫ s in (0 : ℝ)..t, ‖S s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ fun _ => sq_nonneg _) (hS_sq_ii T (right_mem_Icc.2 hT.le))
      exact h1.trans h2
    have hcExt0 : cExt 0 = c ⟨0, left_mem_Icc.2 hT.le⟩ :=
      IccExtend_of_mem hT.le c (left_mem_Icc.2 hT.le)
    have hg0 : g 0 ≤ ‖U₀‖ ^ 2 := by
      simpa [g, w, Um, hcExt0] using
        galerkin_init_norm_sq_le B m U₀ (c ⟨0, left_mem_Icc.2 hT.le⟩) hc0
    have hcoeff_nn : 0 ≤ Kι ^ 2 / α₀ := by positivity
    have hS_mul := mul_le_mul_of_nonneg_left hS_le hcoeff_nn
    dsimp only [g] at hftc hg0
    linarith
  have hbase_nn : 0 ≤ ‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 := by
    have : 0 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
    positivity
  have h1 : ∀ t ∈ Icc (0 : ℝ) T,
      ‖w t‖ ^ 2 ≤ C1 * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by
    intro t ht
    have hg := hgron t ht
    have hint_nn : 0 ≤ α₀ * ∫ s in (0 : ℝ)..t, Real.exp (-2 * β₀ * s) * ‖Um s‖ ^ 2 :=
      mul_nonneg hα₀.le (intervalIntegral.integral_nonneg ht.1 fun _ _ => by positivity)
    have hexp_le : ‖w t‖ ^ 2 ≤
        Real.exp (2 * β₀ * T) * (Real.exp (-2 * β₀ * t) * ‖w t‖ ^ 2) := by
      have hmul : 1 ≤ Real.exp (2 * β₀ * T) * Real.exp (-2 * β₀ * t) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith [ht.2]
      calc ‖w t‖ ^ 2 = 1 * ‖w t‖ ^ 2 := (one_mul _).symm
        _ ≤ (Real.exp (2 * β₀ * T) * Real.exp (-2 * β₀ * t)) * ‖w t‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
        _ = Real.exp (2 * β₀ * T) * (Real.exp (-2 * β₀ * t) * ‖w t‖ ^ 2) := by ring
    have hrhs_le : ‖U₀‖ ^ 2 + (Kι ^ 2 / α₀) * ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 ≤
        max 1 (Kι ^ 2 / α₀) * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by
      have hS_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
        intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
      nlinarith [le_max_left (1 : ℝ) (Kι ^ 2 / α₀), le_max_right (1 : ℝ) (Kι ^ 2 / α₀),
        sq_nonneg ‖U₀‖]
    calc ‖w t‖ ^ 2
        ≤ Real.exp (2 * β₀ * T) * (Real.exp (-2 * β₀ * t) * ‖w t‖ ^ 2) := hexp_le
      _ ≤ Real.exp (2 * β₀ * T) * (‖U₀‖ ^ 2 + (Kι ^ 2 / α₀) * ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ Real.exp (2 * β₀ * T) *
            (max 1 (Kι ^ 2 / α₀) * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hrhs_le (Real.exp_pos _).le
      _ = C1 * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by dsimp only [C1]; ring
  have h2 : ∫ t in (0 : ℝ)..T, ‖Um t‖ ^ 2 ≤
      C2 * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by
    have hgT := hgron T (right_mem_Icc.2 hT.le)
    have hwT_nn : 0 ≤ Real.exp (-2 * β₀ * T) * ‖w T‖ ^ 2 := by positivity
    have hint_le : ∫ s in (0 : ℝ)..T, ‖Um s‖ ^ 2 ≤
        Real.exp (2 * β₀ * T) * ∫ s in (0 : ℝ)..T, Real.exp (-2 * β₀ * s) * ‖Um s‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT.le
        ((by fun_prop : Continuous _).intervalIntegrable 0 T)
        ((by fun_prop : Continuous _).intervalIntegrable 0 T) fun s hs => ?_
      have hmul : 1 ≤ Real.exp (2 * β₀ * T) * Real.exp (-2 * β₀ * s) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith [hs.2]
      calc ‖Um s‖ ^ 2 = 1 * ‖Um s‖ ^ 2 := (one_mul _).symm
        _ ≤ (Real.exp (2 * β₀ * T) * Real.exp (-2 * β₀ * s)) * ‖Um s‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
        _ = Real.exp (2 * β₀ * T) * (Real.exp (-2 * β₀ * s) * ‖Um s‖ ^ 2) := by ring
    have hrhs_le : ‖U₀‖ ^ 2 + (Kι ^ 2 / α₀) * ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 ≤
        max 1 (Kι ^ 2 / α₀) * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by
      have hS_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
        intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
      nlinarith [le_max_left (1 : ℝ) (Kι ^ 2 / α₀), le_max_right (1 : ℝ) (Kι ^ 2 / α₀),
        sq_nonneg ‖U₀‖]
    have hmul_α : α₀ * ∫ s in (0 : ℝ)..T, ‖Um s‖ ^ 2 ≤
        C1 * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by
      calc α₀ * ∫ s in (0 : ℝ)..T, ‖Um s‖ ^ 2
          ≤ α₀ * (Real.exp (2 * β₀ * T) *
              ∫ s in (0 : ℝ)..T, Real.exp (-2 * β₀ * s) * ‖Um s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hint_le hα₀.le
        _ = Real.exp (2 * β₀ * T) *
              (α₀ * ∫ s in (0 : ℝ)..T, Real.exp (-2 * β₀ * s) * ‖Um s‖ ^ 2) := by ring
        _ ≤ Real.exp (2 * β₀ * T) *
              (‖U₀‖ ^ 2 + (Kι ^ 2 / α₀) * ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ ≤ Real.exp (2 * β₀ * T) *
              (max 1 (Kι ^ 2 / α₀) * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hrhs_le (Real.exp_pos _).le
        _ = C1 * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by dsimp only [C1]; ring
    dsimp only [C2]
    rw [div_mul_eq_mul_div, le_div_iff₀ hα₀]
    simpa [mul_comm] using hmul_α
  have h3 : ∫ t in (0 : ℝ)..T, ‖dUmDual t‖ ^ 2 ≤
      C3 * (‖U₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2) := by
    have hdual_ae : ∀ᵐ t ∂μ,
        ‖dUmDual t‖ ^ 2 ≤ 2 * Kι ^ 2 * ‖S t‖ ^ 2 + 2 * KA ^ 2 * ‖Um t‖ ^ 2 := by
      filter_upwards [hode] with t ht_ode
      have hnorm_le : ‖dUmDual t‖ ≤ Kι * ‖S t‖ + KA * ‖Um t‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_
        let vφ : Region × Fin m → ℝ := fun p => ⟪embedV C φ, B.h2Basis (p.1, p.2.1)⟫_ℝ
        let φ₁ := galerkinTrialMap B m vφ
        have horth_dw : ⟪dw t, embedV C φ⟫_ℝ = ⟪dw t, embedV C φ₁⟫_ℝ := by
          have hemb_dw : dw t =
              ∑ p : Region × Fin m, deriv cExt t p • B.h2Basis (p.1, p.2.1) := by
            change embedV C (∑ p : Region × Fin m,
              deriv cExt t p • singleV C p.1 (B.eigvec p.1 p.2.1)) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [map_smul, B.embed_single_eq]
          have hemb_φ1 : embedV C φ₁ =
              ∑ p : Region × Fin m, vφ p • B.h2Basis (p.1, p.2.1) := by
            change embedV C (∑ p : Region × Fin m,
              vφ p • singleV C p.1 (B.eigvec p.1 p.2.1)) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [map_smul, B.embed_single_eq]
          rw [hemb_dw, sum_inner, sum_inner]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real]
          congr 1
          rw [hemb_φ1, inner_sum, Finset.sum_eq_single p]
          · rw [inner_smul_right, real_inner_self_eq_norm_sq,
              B.h2Basis.orthonormal.1 (p.1, p.2.1), one_pow, mul_one, real_inner_comm]
          · intro q _ hqp
            rw [inner_smul_right]
            have hne : (p.1, p.2.1) ≠ (q.1, q.2.1) := by
              intro h
              apply hqp
              have h1' : p.1 = q.1 ∧ (p.2 : ℕ) = (q.2 : ℕ) := Prod.mk.inj h
              exact Prod.ext h1'.1.symm (Fin.ext h1'.2.symm)
            rw [B.h2Basis.orthonormal.2 hne, mul_zero]
          · intro hmem
            exact (hmem (Finset.mem_univ p)).elim
        have heq_φ1 : ⟪dw t, embedV C φ₁⟫_ℝ =
            ⟪S t, embedV C φ₁⟫_ℝ - coupledOp C (Um t) φ₁ :=
          eq_sub_of_add_eq (hgal_eq_of_pt ht_ode vφ)
        have hφ1_le : ‖φ₁‖ ≤ ‖φ‖ := galerkin_proj_norm_le B m φ
        calc |dUmDual t φ|
            = |⟪dw t, embedV C φ⟫_ℝ| := by
              simp only [dUmDual, ContinuousLinearMap.gelfandDual_apply]; rfl
          _ = |⟪S t, embedV C φ₁⟫_ℝ - coupledOp C (Um t) φ₁| := by
              rw [horth_dw, heq_φ1]
          _ ≤ |⟪S t, embedV C φ₁⟫_ℝ| + |coupledOp C (Um t) φ₁| := abs_sub _ _
          _ ≤ ‖S t‖ * ‖embedV C φ₁‖ + KA * ‖Um t‖ * ‖φ₁‖ :=
              add_le_add (abs_real_inner_le_norm _ _) ((coupledOp C).le_opNorm₂ (Um t) φ₁)
          _ ≤ ‖S t‖ * (Kι * ‖φ₁‖) + KA * ‖Um t‖ * ‖φ₁‖ := by gcongr; exact (embedV C).le_opNorm _
          _ = (Kι * ‖S t‖ + KA * ‖Um t‖) * ‖φ₁‖ := by ring
          _ ≤ (Kι * ‖S t‖ + KA * ‖Um t‖) * ‖φ‖ :=
              mul_le_mul_of_nonneg_left hφ1_le (by positivity)
      have hsq_nn : 0 ≤ (Kι * ‖S t‖ - KA * ‖Um t‖) ^ 2 := sq_nonneg _
      have hsq_bound : ‖dUmDual t‖ ^ 2 ≤ (Kι * ‖S t‖ + KA * ‖Um t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      linarith
    have hi_S_T : IntervalIntegrable (fun t => 2 * Kι ^ 2 * ‖S t‖ ^ 2) volume 0 T :=
      (hS_sq_ii T (right_mem_Icc.2 hT.le)).const_mul _
    have hi_Um_T : IntervalIntegrable (fun t => 2 * KA ^ 2 * ‖Um t‖ ^ 2) volume 0 T :=
      (by fun_prop : Continuous _).intervalIntegrable 0 T
    have hint_le : ∫ t in (0 : ℝ)..T, ‖dUmDual t‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T, (2 * Kι ^ 2 * ‖S t‖ ^ 2 + 2 * KA ^ 2 * ‖Um t‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_mono_ae hdUmDual_memLp.norm.integrable_sq
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1 (hi_S_T.add hi_Um_T)) hdual_ae
    rw [intervalIntegral.integral_add hi_S_T hi_Um_T,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    have hS_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖S s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
    dsimp only [C3]
    nlinarith [sq_nonneg Kι, sq_nonneg KA, sq_nonneg ‖U₀‖]
  refine ⟨fun t ht => (h1 t ht).trans (mul_le_mul_of_nonneg_right
      ((le_max_left C1 C2).trans (le_max_left _ _)) hbase_nn),
    h2.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C1 C2).trans (le_max_left _ _)) hbase_nn),
    h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hbase_nn)⟩

/-! ### Theorems 4.4 (`\label{theoreme3}`) and 4.5 (`\label{theoreme4}`): existence & uniqueness -/

/-- **Theorem 4.4 (`\label{theoreme3}`, Existence of a weak solution)**:
Let $T > 0$ be fixed. Given $\hat{\mathbf{U}}_0 \in \mathbb{H}_2$ and
$\mathbb{S} \in L^2(0,T;\mathbb{H}_2)$, there exists a weak solution
$\hat{\mathbf{U}} \in L^2(0,T;\mathcal{V})$ with $\partial_t \hat{\mathbf{U}} \in
L^2(0,T;\mathcal{V}')$ satisfying Definition 3.1 (`IsWeakSolution C T hT S U₀`). -/
theorem exists_weakSolution (C : HeatExchangerCoeff) {T : ℝ} (hT : 0 < T)
    {S : ℝ → H2Space} (hS : MemLp S 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (U₀ : H2Space) :
    ∃ U : TauCeti.EvolutionSpace (embedV C) 0 T,
      IsWeakSolution C T hT S U₀ U := by
  obtain ⟨α₀, β₀, hα₀, _, hgarding⟩ := garding_coupledOp C
  let f : ℝ → DualRegionProd C := fun t => (embedV C).gelfandDual (S t)
  have hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    hS.of_le_mul ((embedV C).gelfandDual.continuous.comp_aestronglyMeasurable
      hS.aestronglyMeasurable) (ae_of_all _ fun t =>
        (embedV C).gelfandDual.le_opNorm (S t))
  obtain ⟨u, w, hu, hu', hd, hw, hae, hw0⟩ :=
    TauCeti.exists_hasWeakLineDerivOn_gelfandDual (ι := embedV C)
      (A := fun _ => coupledOp C) (embedV_denseRange C) hT.le
      (fun _ _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => le_rfl) hα₀
      (ae_of_all _ fun _ => hgarding) hf U₀
  let uLp : Lp (RegionProd C) 2 (volume.restrict (Ioo (0 : ℝ) T)) := hu.toLp u
  let dLp : Lp (DualRegionProd C) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    hu'.toLp (fun t => f t - coupledOp C (u t))
  have hd_lp : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t => (embedV C).gelfandDual (embedV C (uLp t))) dLp 1 := by
    have h1 := hd.congr_ae (hu.coeFn_toLp.symm.mono fun t ht =>
      congrArg (fun x => (embedV C).gelfandDual (embedV C x)) ht)
    exact h1.congr_ae_deriv hu'.coeFn_toLp.symm
  let U : TauCeti.EvolutionSpace (embedV C) 0 T := TauCeti.EvolutionSpace.mk uLp dLp hd_lp
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [hu.coeFn_toLp, hu'.coeFn_toLp] with t hut hdt
    rw [forall_region_eq_iff_dual_eq]
    have hval : TauCeti.EvolutionSpace.value U t = u t := by
      dsimp only [U]
      rw [TauCeti.EvolutionSpace.value_mk]
      exact hut
    have hder : TauCeti.EvolutionSpace.timeDeriv U t = f t - coupledOp C (u t) := by
      dsimp only [U]
      rw [TauCeti.EvolutionSpace.timeDeriv_mk]
      exact hdt
    rw [hval, hder, sub_add_cancel]
  · let wMap : C(Icc (0 : ℝ) T, H2Space) := ⟨fun t => w t, hw.domRestrict⟩
    have hmap : TauCeti.EvolutionSpace.toContinuousMap hT U = wMap := by
      rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
      filter_upwards [hu.coeFn_toLp, hae, ae_restrict_mem measurableSet_Ioo] with t hut haet hmem
      have hval : TauCeti.EvolutionSpace.value U t = u t := by
        dsimp only [U]
        rw [TauCeti.EvolutionSpace.value_mk]
        exact hut
      rw [hval, haet, projIcc_of_mem hT.le (Ioo_subset_Icc_self hmem)]
      rfl
    rw [hmap]
    exact hw0

private theorem gelfandDual_unique {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : V →L[ℝ] H) (B : V →L[ℝ] StrongDual ℝ V) {T : ℝ} (hT : 0 < T)
    (f : ℝ → StrongDual ℝ V) (U₀ : H)
    {U₁ U₂ : TauCeti.EvolutionSpace ι 0 T}
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      TauCeti.EvolutionSpace.timeDeriv U₁ t +
        B (TauCeti.EvolutionSpace.value U₁ t) = f t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      TauCeti.EvolutionSpace.timeDeriv U₂ t +
        B (TauCeti.EvolutionSpace.value U₂ t) = f t)
    (h₀₁ : TauCeti.EvolutionSpace.toContinuousMap hT U₁ ⟨0, left_mem_Icc.2 hT.le⟩ = U₀)
    (h₀₂ : TauCeti.EvolutionSpace.toContinuousMap hT U₂ ⟨0, left_mem_Icc.2 hT.le⟩ = U₀)
    (hgarding : ∃ α₀ β₀ : ℝ, 0 < α₀ ∧ 0 ≤ β₀ ∧ ∀ v : V, α₀ * ‖v‖ ^ 2 - β₀ * ‖ι v‖ ^ 2 ≤ B v v) :
    U₁ = U₂ := by
  obtain ⟨α₀, β₀, hα₀, hβ₀, hB⟩ := hgarding
  let c₁ : C(Icc 0 T, H) := TauCeti.EvolutionSpace.toContinuousMap hT U₁
  let c₂ : C(Icc 0 T, H) := TauCeti.EvolutionSpace.toContinuousMap hT U₂
  let w₁ : ℝ → H := fun t => c₁ (projIcc 0 T hT.le t)
  let w₂ : ℝ → H := fun t => c₂ (projIcc 0 T hT.le t)
  have hw₁ : ContinuousOn w₁ (Icc (0 : ℝ) T) :=
    (c₁.continuous.comp continuous_projIcc).continuousOn
  have hw₂ : ContinuousOn w₂ (Icc (0 : ℝ) T) :=
    (c₂.continuous.comp continuous_projIcc).continuousOn
  have hw0 : w₁ 0 = w₂ 0 := by
    dsimp only [w₁, w₂, c₁, c₂]
    rw [projIcc_of_mem hT.le (left_mem_Icc.2 hT.le), h₀₁, h₀₂]
  have hae_val : (TauCeti.EvolutionSpace.value U₁ : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)]
      TauCeti.EvolutionSpace.value U₂ :=
    TauCeti.HasWeakLineDerivOn.ae_eq_of_gelfandDual (ι := ι) (A := fun _ => B) (f := f)
      (TauCeti.EvolutionSpace.hasWeakLineDerivOn U₁)
      (TauCeti.EvolutionSpace.hasWeakLineDerivOn U₂)
      (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
      hα₀ hβ₀ (ae_of_all _ fun _ => hB)
      heq₁ heq₂ hw₁ (TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT U₁)
      hw₂ (TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT U₂) hw0
  apply TauCeti.EvolutionSpace.ext
  exact Lp.ext hae_val

/-- **Theorem 4.5 (`\label{theoreme4}`, Uniqueness of the weak solution)**:
Let $T > 0$ be fixed. A weak solution of `(3.3)`–`(3.4)` is unique: any two weak solutions
`U₁ U₂ : TauCeti.EvolutionSpace (embedV C) 0 T` with the same initial data $\hat{\mathbf{U}}_0$
and source $\mathbb{S}$ are equal. -/
theorem unique_weakSolution (C : HeatExchangerCoeff) {T : ℝ} (hT : 0 < T)
    (S : ℝ → H2Space) (U₀ : H2Space)
    {U₁ U₂ : TauCeti.EvolutionSpace (embedV C) 0 T}
    (h₁ : IsWeakSolution C T hT S U₀ U₁) (h₂ : IsWeakSolution C T hT S U₀ U₂) :
    U₁ = U₂ :=
  gelfandDual_unique (embedV C) (coupledOp C) hT
    (fun t => (embedV C).gelfandDual (S t)) U₀
    (h₁.1.mono fun _ ht => (forall_region_eq_iff_dual_eq C _ _ _).1 ht)
    (h₂.1.mono fun _ ht => (forall_region_eq_iff_dual_eq C _ _ _).1 ht)
    h₁.2 h₂.2 (garding_coupledOp C)

/-- Combined well-posedness (Theorems 4.4 and 4.5): existence and uniqueness of the weak
solution $\hat{\mathbf{U}} \in L^2(0,T;\mathcal{V}) \cap H^1(0,T;\mathcal{V}')$. -/
theorem existsUnique_weakSolution (C : HeatExchangerCoeff) {T : ℝ} (hT : 0 < T)
    {S : ℝ → H2Space} (hS : MemLp S 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (U₀ : H2Space) :
    ∃! U : TauCeti.EvolutionSpace (embedV C) 0 T,
      IsWeakSolution C T hT S U₀ U := by
  obtain ⟨U, hU⟩ := exists_weakSolution C hT hS U₀
  exact ⟨U, hU, fun V hV => unique_weakSolution C hT S U₀ hV hU⟩

end Papers.arxiv_2505_06623
