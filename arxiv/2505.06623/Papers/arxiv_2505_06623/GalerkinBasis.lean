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

public import Papers.arxiv_2505_06623.WeakSolution
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.Analysis.Spectral.CompactCoercive
public import TauCeti.Analysis.ODE.Caratheodory
public import TauCeti.Analysis.PDE.Parabolic.Galerkin
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-!
# Joint Galerkin basis and finite-dimensional ODE approximations (Section 4.1.1)

This file formalizes Lemma 4.1 (`\label{lemme1}`) and Theorem 4.2 (`\label{theoreme1}`) of
Kouma et al., *Analysis of the weak formulation of a coupled nonlinear parabolic system modeling
a heat exchanger* (`arXiv:2505.06623`):

1. Construction of the sequence $\{\boldsymbol{\Psi}_i^{(\alpha)}\}_{i \in \mathbb{N}} \subset
   \mathcal{V}_\alpha$ for each $\alpha \in \mathcal{I}$ via the compact coercive spectral
   theorem applied to the inner product on $\mathcal{V}_\alpha$ and the compact embedding
   $\iota_\alpha : \mathcal{V}_\alpha \to_L L^2(0,1)$, yielding simultaneously an orthogonal
   basis $\{e_\alpha(\boldsymbol{\Psi}_i^{(\alpha)})\}$ of $\mathcal{V}$ and an orthonormal
   basis $\{\iota(e_\alpha(\boldsymbol{\Psi}_i^{(\alpha)}))\}$ of $\mathbb{H}_2$ (Lemma 4.1).
2. Construction and uniqueness of the $m$-mode Faedo-Galerkin approximation $\hat{\mathbf{U}}^m$
   (`(4.3)`–`(4.5)`) via reduction to the $4m \times 4m$ linear ODE system `(4.6)`
   (`\label{e11}`) (Theorem 4.2).

## Main declarations

* `Papers.«arxiv-2505.06623».JointGalerkinBasis`: structure bundling the family
  $\boldsymbol{\Psi}_i^{(\alpha)} \in \mathcal{V}_\alpha$, the orthogonal basis properties in
  $\mathcal{V}$, and the `HilbertBasis (Region × ℕ) ℝ H2Space` in $\mathbb{H}_2$.
* `Papers.«arxiv-2505.06623».exists_joint_galerkin_basis`: Lemma 4.1 (`\label{lemme1}`).
* `Papers.«arxiv-2505.06623».galerkinTrialMap`, `Papers.«arxiv-2505.06623».galerkinMatrix`,
  and `Papers.«arxiv-2505.06623».galerkinSource`: the $m$-mode Galerkin trial operator and the
  $4m \times 4m$ block ODE matrix $A$ and forcing $S(t)$ from `(4.6)` (`\label{e11}`).
* `Papers.«arxiv-2505.06623».existsUnique_galerkinApprox`: Theorem 4.2 (`\label{theoreme1}`).

## Source correspondence

* Section 4.1.1 (`kouma_projet2.tex`, lines 375–502): Lemma 4.1 (`\label{lemme1}`), equations
  `(4.3)`–`(4.6)` (`\label{e8}`–`\label{e11}`), and Theorem 4.2 (`\label{theoreme1}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2505_06623

/-! ### Compactness of $\iota_\alpha$ and infinite dimensionality of $L^2(0,1)$ -/

private theorem isCompactOperator_toL2 (C : HeatExchangerCoeff) (α : Region) :
    IsCompactOperator (RegionSpace.toL2 (C := C) (α := α)) := by
  have hcomp : IsCompactOperator
      (TauCeti.W1p.valueL (mu := volume) (Omega := omega01) (p := 2)) :=
    TauCeti.W1p.isCompactOperator_valueL_interval (p := 2) (by norm_num) zero_lt_one
  let c := C.vNormMin
  have hc : 0 < c := C.vNormMin_pos
  let M := Real.sqrt c⁻¹
  apply (isCompactOperator_iff_isCompact_closure_image_ball
    (RegionSpace.toL2 (C := C) (α := α)).toLinearMap zero_lt_one).2
  refine (hcomp.isCompact_closure_image_closedBall M).of_isClosed_subset isClosed_closure
    (closure_mono ?_)
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : ‖u‖ ≤ 1 := (mem_ball_zero_iff.1 hu).le
  have hlow := RegionSpace.lower_norm_sq u
  have hval_sq : ‖u.val.1‖ ^ 2 ≤ M ^ 2 := by
    have h1 : ‖u.val‖ ^ 2 ≤ c⁻¹ * ‖u‖ ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hc]
      simpa [mul_comm] using hlow
    have h2 : c⁻¹ * ‖u‖ ^ 2 ≤ c⁻¹ * 1 ^ 2 := by gcongr
    have hM2 : M ^ 2 = c⁻¹ := Real.sq_sqrt (inv_nonneg.2 hc.le)
    simpa [hM2] using h1.trans h2
  have hval_le : ‖u.val.1‖ ≤ M := by
    nlinarith [norm_nonneg u.val.1, Real.sqrt_nonneg c⁻¹]
  refine ⟨u.val.1, mem_closedBall_zero_iff.2 hval_le, ?_⟩
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, TauCeti.W1p.valueL_apply,
    RegionSpace.toL2_apply]

private theorem memLp_monomial (n : ℕ) : MemLp (fun x : ℝ => x ^ n) 2 mu01 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ n) (Icc 0 1) :=
    (continuous_pow n).continuousOn
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ n) mu01 :=
    (hcont.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have : IsFiniteMeasure mu01 := ⟨by simp⟩
  refine MemLp.of_bound hmeas (max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (hM x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)

private def monomialL2 (n : ℕ) : L2Space :=
  (memLp_monomial n).toLp (fun x : ℝ => x ^ n)

private theorem linearIndependent_monomialL2 : LinearIndependent ℝ monomialL2 := by
  have hsum_ae : ∀ (g : ℕ → ℝ) (s : Finset ℕ),
      (⇑(∑ n ∈ s, g n • monomialL2 n) : ℝ → ℝ) =ᵐ[mu01]
        fun x : ℝ => ∑ n ∈ s, g n * x ^ n := by
    intro g s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ 2 mu01] with x hx
      rw [hx, Pi.zero_apply]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (g a • monomialL2 a) (∑ n ∈ s, g n • monomialL2 n),
        Lp.coeFn_smul (g a) (monomialL2 a), (memLp_monomial a).coeFn_toLp, ih] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
      change g a * (memLp_monomial a).toLp (fun y : ℝ => y ^ a) x +
        (⇑(∑ n ∈ s, g n • monomialL2 n) : ℝ → ℝ) x = _
      rw [h3, h4, Finset.sum_insert ha]
  have hcont_poly : ∀ (g : ℕ → ℝ) (s : Finset ℕ),
      Continuous (fun x : ℝ => ∑ n ∈ s, g n * x ^ n) := by
    intro g s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_pow a)).add ih
  rw [linearIndependent_iff']
  intro s g hg
  have hae : (fun x : ℝ => ∑ n ∈ s, g n * x ^ n) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (0 : ℝ → ℝ) := by
    have hzero : (⇑(∑ n ∈ s, g n • monomialL2 n) : ℝ → ℝ) =ᵐ[mu01] (0 : ℝ → ℝ) := by
      rw [hg]
      exact Lp.coeFn_zero ℝ 2 mu01
    exact (hsum_ae g s).symm.trans hzero
  have heqOn : EqOn (fun x : ℝ => ∑ n ∈ s, g n * x ^ n) 0 (Ioo (0 : ℝ) 1) :=
    Measure.eqOn_Ioo_of_ae_eq volume hae
      (hcont_poly g s).continuousOn continuousOn_const
  let P : Polynomial ℝ := ∑ n ∈ s, Polynomial.monomial n (g n)
  have hP_eval : ∀ x : ℝ, P.eval x = ∑ n ∈ s, g n * x ^ n := by
    intro x
    have hind : ∀ t : Finset ℕ,
        (∑ n ∈ t, Polynomial.monomial n (g n)).eval x = ∑ n ∈ t, g n * x ^ n := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add,
          Polynomial.eval_monomial, ih]
    exact hind s
  have hP_zero : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ?_
    have hsub : Ioo (0 : ℝ) 1 ⊆ {x : ℝ | P.IsRoot x} := by
      intro x hx
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hP_eval]
      exact heqOn hx
    exact (Set.Ioo_infinite zero_lt_one).mono hsub
  intro n hn
  have hcoeff_sum : ∀ t : Finset ℕ,
      (∑ m ∈ t, Polynomial.monomial m (g m)).coeff n =
        ∑ m ∈ t, (Polynomial.monomial m (g m)).coeff n := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have hcoeff := congrArg (fun Q : Polynomial ℝ => Q.coeff n) hP_zero
  dsimp only [P] at hcoeff
  rw [hcoeff_sum, Polynomial.coeff_zero, Finset.sum_eq_single n] at hcoeff
  · simpa [Polynomial.coeff_monomial] using hcoeff
  · intro m _ hmn
    simp [Polynomial.coeff_monomial, hmn]
  · intro hmem
    exact (hmem hn).elim

private theorem not_finiteDimensional_L2Space : ¬ FiniteDimensional ℝ L2Space := by
  intro hfin
  let d := Module.finrank ℝ L2Space
  have hli : LinearIndependent ℝ (fun i : Fin (d + 1) => monomialL2 i.1) :=
    linearIndependent_monomialL2.comp Fin.val Fin.val_injective
  have hcard := hli.fintype_card_le_finrank
  simp [d] at hcard

/-! ### Lemma 4.1 (`\label{lemme1}`): joint orthogonal basis of $\mathcal{V}$ and orthonormal basis
of $\mathbb{H}_2$ -/

/-- Joint Galerkin basis $\{\boldsymbol{\Psi}_i^{(\alpha)}\}_{i \in \mathbb{N}} \subset
\mathcal{V}_\alpha$ from Lemma 4.1 (`\label{lemme1}`):
* $\{e_\alpha(\boldsymbol{\Psi}_i^{(\alpha)}) : \alpha \in \mathcal{I}, i \in \mathbb{N}\}$ is an
  orthogonal family with dense linear span in $\mathcal{V}$, and
* $\{\iota(e_\alpha(\boldsymbol{\Psi}_i^{(\alpha)})) : \alpha \in \mathcal{I}, i \in \mathbb{N}\}$
  is an orthonormal Hilbert basis of $\mathbb{H}_2$. -/
structure JointGalerkinBasis (C : HeatExchangerCoeff) where
  /-- The $\alpha$-th regional basis sequence
  $\{\boldsymbol{\Psi}_i^{(\alpha)}\}_{i \in \mathbb{N}}$. -/
  eigvec : ∀ α : Region, ℕ → RegionSpace C α
  /-- Positive variational eigenvalues $\lambda_i^{(\alpha)} > 0$. -/
  eigval : Region → ℕ → ℝ
  eigval_pos : ∀ α n, 0 < eigval α n
  /-- Orthonormal Hilbert basis of $\mathbb{H}_2$ indexed by $\mathcal{I} \times \mathbb{N}$. -/
  h2Basis : HilbertBasis (Region × ℕ) ℝ H2Space
  /-- Image of $e_\alpha(\boldsymbol{\Psi}_i^{(\alpha)})$ in $\mathbb{H}_2$ equals
  `h2Basis (α, i)`. -/
  embed_single_eq : ∀ α n, embedV C (singleV C α (eigvec α n)) = h2Basis (α, n)
  /-- Variational eigenvalue relation in $\mathcal{V}_\alpha$. -/
  inner_eigvec_eq : ∀ (α : Region) (n : ℕ) (v : RegionSpace C α),
    ⟪eigvec α n, v⟫_ℝ = eigval α n * ⟪RegionSpace.toL2 (eigvec α n), RegionSpace.toL2 v⟫_ℝ
  /-- Orthogonality of $\{e_\alpha(\boldsymbol{\Psi}_i^{(\alpha)})\}$ in $\mathcal{V}$. -/
  orthogonal_V : Pairwise fun p q : Region × ℕ =>
    ⟪singleV C p.1 (eigvec p.1 p.2), singleV C q.1 (eigvec q.1 q.2)⟫_ℝ = 0
  /-- Non-degeneracy of every basis element in $\mathcal{V}$. -/
  ne_zero_V : ∀ p : Region × ℕ, singleV C p.1 (eigvec p.1 p.2) ≠ 0
  /-- Completeness (dense linear span) of $\{e_\alpha(\boldsymbol{\Psi}_i^{(\alpha)})\}$ in
  $\mathcal{V}$. -/
  dense_span_V : Dense (Submodule.span ℝ
    (Set.range fun p : Region × ℕ => singleV C p.1 (eigvec p.1 p.2)) : Set (RegionProd C))

/-- **Lemma 4.1 (`\label{lemme1}`)**: existence of $\{\boldsymbol{\Psi}_i^{(\alpha)}\}_{i \in
\mathbb{N}} \subset \mathcal{V}_\alpha$ forming simultaneously an orthogonal basis of $\mathcal{V}$
and an orthonormal basis of $\mathbb{H}_2$. -/
theorem exists_joint_galerkin_basis (C : HeatExchangerCoeff) :
    Nonempty (JointGalerkinBasis C) := by
  have hspec : ∀ α : Region,
      ∃ (basis : HilbertBasis ℕ ℝ L2Space) (eigval : ℕ → ℝ) (eigvec : ℕ → RegionSpace C α),
        (∀ n, 0 < eigval n) ∧
        (∀ n, RegionSpace.toL2 (eigvec n) = basis n) ∧
        (∀ (n : ℕ) (v : RegionSpace C α),
          ⟪eigvec n, v⟫_ℝ = eigval n * ⟪RegionSpace.toL2 (eigvec n), RegionSpace.toL2 v⟫_ℝ) := by
    intro α
    have hB : IsCoercive (innerSL ℝ : RegionSpace C α →L[ℝ] RegionSpace C α →L[ℝ] ℝ) :=
      ⟨1, zero_lt_one, fun u => by
        rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq, sq]⟩
    obtain ⟨b, lam, u, hpos, _, _, hJu, heq, _⟩ :=
      hB.exists_hilbertBasis_nat_forall_apply_eq_smul_inner
        (isCompactOperator_toL2 C α) RegionSpace.toL2_denseRange
        (fun u v => real_inner_comm v u) not_finiteDimensional_L2Space
    exact ⟨b, lam, u, hpos, hJu, fun n v => heq n v⟩
  choose bα lamα uα hposα hJuα heqα using hspec
  let fH2 : Region × ℕ → H2Space := fun p => embedV C (singleV C p.1 (uα p.1 p.2))
  have hfH2_eq : ∀ α n, fH2 (α, n) = WithLp.toLp 2 (Pi.single α (bα α n)) := by
    intro α n
    ext β
    by_cases hβα : β = α
    · subst hβα
      simp [fH2, hJuα]
    · simp [fH2, hβα]
  have horthoH2 : Orthonormal ℝ fH2 := by
    rw [orthonormal_iff_ite]
    intro ⟨α₁, n₁⟩ ⟨α₂, n₂⟩
    rw [hfH2_eq, hfH2_eq, PiLp.inner_apply]
    by_cases hα : α₁ = α₂
    · subst hα
      rw [Finset.sum_eq_single α₁]
      · simp only [Pi.single_eq_same, Prod.mk.injEq, true_and]
        exact (orthonormal_iff_ite.1 (bα α₁).orthonormal) n₁ n₂
      · intro β _ hβα
        simp [hβα]
      · intro hmem
        exact (hmem (Finset.mem_univ α₁)).elim
    · have hne : (α₁, n₁) ≠ (α₂, n₂) := fun h => hα (congrArg Prod.fst h)
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]
      refine Finset.sum_eq_zero fun β _ => ?_
      by_cases hβα : β = α₁
      · subst hβα
        simp [Ne.symm hα]
      · simp [hβα]
  have htopH2 : ⊤ ≤ (Submodule.span ℝ (Set.range fH2)).topologicalClosure := by
    intro f _
    let K := (Submodule.span ℝ (Set.range fH2)).topologicalClosure
    have hsingle : ∀ α : Region, (WithLp.toLp 2 (Pi.single α (f α)) : H2Space) ∈ K := by
      intro α
      let embα : L2Space →L[ℝ] H2Space :=
        LinearMap.mkContinuous
          { toFun := fun g => WithLp.toLp 2 (Pi.single α g)
            map_add' := fun g₁ g₂ => by
              ext β
              by_cases hβα : β = α <;> simp [hβα]
            map_smul' := fun r g => by
              ext β
              by_cases hβα : β = α <;> simp [hβα] }
          1
          (fun g => by
            rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
            rw [Finset.sum_eq_single α]
            · simp
            · intro β _ hβα; simp [hβα]
            · intro hmem; exact (hmem (Finset.mem_univ α)).elim)
      have hmem_span : f α ∈ closure (Submodule.span ℝ (Set.range (bα α)) : Set L2Space) := by
        have hd : (Submodule.span ℝ (Set.range (bα α))).topologicalClosure = ⊤ := (bα α).dense_span
        have hmem : f α ∈ (Submodule.span ℝ (Set.range (bα α))).topologicalClosure := by
          rw [hd]
          trivial
        exact hmem
      have himg : embα (f α) ∈
          closure (embα '' (Submodule.span ℝ (Set.range (bα α)) : Set L2Space)) :=
        image_closure_subset_closure_image embα.continuous ⟨f α, hmem_span, rfl⟩
      have hsub_K : (Submodule.span ℝ (embα '' Set.range (bα α))).topologicalClosure ≤ K := by
        refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
        rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨(α, n), ?_⟩
        rw [hfH2_eq]
        rfl
      have hspan_img :
          closure (embα '' (Submodule.span ℝ (Set.range (bα α)) : Set L2Space)) ⊆
            (Submodule.span ℝ (embα '' Set.range (bα α))).topologicalClosure := by
        refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)
        rintro _ ⟨g, hg, rfl⟩
        refine Submodule.le_topologicalClosure _ ?_
        have hmap : embα g ∈ Submodule.map embα.toLinearMap (Submodule.span ℝ (Set.range (bα α))) :=
          Submodule.mem_map_of_mem hg
        rwa [Submodule.map_span] at hmap
      exact hsub_K (hspan_img himg)
    have hsum : ∑ α : Region, (WithLp.toLp 2 (Pi.single α (f α)) : H2Space) = f := by
      ext β
      have hcomp : (∑ α : Region, (WithLp.toLp 2 (Pi.single α (f α)) : H2Space)) β =
          ∑ α : Region, (WithLp.toLp 2 (Pi.single α (f α)) : H2Space) β := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
      rw [hcomp, Finset.sum_eq_single β]
      · simp
      · intro α _ hαβ; simp [hαβ]
      · intro hmem; exact (hmem (Finset.mem_univ β)).elim
    rw [← hsum]
    exact sum_mem fun α _ => hsingle α
  let h2B : HilbertBasis (Region × ℕ) ℝ H2Space := HilbertBasis.mk horthoH2 htopH2
  have horthoV : Pairwise fun p q : Region × ℕ =>
      ⟪singleV C p.1 (uα p.1 p.2), singleV C q.1 (uα q.1 q.2)⟫_ℝ = 0 := by
    intro ⟨α₁, n₁⟩ ⟨α₂, n₂⟩ hpq
    rw [PiLp.inner_apply]
    by_cases hα : α₁ = α₂
    · subst hα
      have hn : n₁ ≠ n₂ := fun h => hpq (congrArg (α₁, ·) h)
      rw [Finset.sum_eq_single α₁]
      · simp only [singleV_apply_same]
        rw [heqα α₁ n₁ (uα α₁ n₂), hJuα, hJuα]
        have ho : ⟪bα α₁ n₁, bα α₁ n₂⟫_ℝ = 0 := (bα α₁).orthonormal.2 hn
        rw [ho, mul_zero]
      · intro β _ hβα
        simp only [singleV_apply_ne C hβα, inner_zero_left]
      · intro hmem
        exact (hmem (Finset.mem_univ α₁)).elim
    · refine Finset.sum_eq_zero fun β _ => ?_
      by_cases hβα : β = α₁
      · subst hβα
        rw [singleV_apply_ne C hα, inner_zero_right]
      · simp only [singleV_apply_ne C hβα, inner_zero_left]
  have hneV : ∀ p : Region × ℕ, singleV C p.1 (uα p.1 p.2) ≠ 0 := by
    intro ⟨α, n⟩ hzero
    have h1 := congrArg (embedV C) hzero
    change fH2 (α, n) = embedV C 0 at h1
    rw [map_zero, hfH2_eq] at h1
    have h2 : bα α n = 0 := by
      have := congrFun (congrArg WithLp.ofLp h1) α
      simpa using this
    have hnorm := (bα α).orthonormal.1 n
    rw [h2, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hdenseV : Dense (Submodule.span ℝ
      (Set.range fun p : Region × ℕ => singleV C p.1 (uα p.1 p.2)) : Set (RegionProd C)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
      eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    refine congrArg (WithLp.toLp 2) (funext fun α => ?_)
    have horth_α : ∀ n : ℕ, ⟪bα α n, RegionSpace.toL2 (v α)⟫_ℝ = 0 := by
      intro n
      have hmem : singleV C α (uα α n) ∈
          (Submodule.span ℝ
            (Set.range fun p : Region × ℕ => singleV C p.1 (uα p.1 p.2))).topologicalClosure :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(α, n), rfl⟩)
      have hip : ⟪singleV C α (uα α n), v⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hmem hv
      rw [PiLp.inner_apply, Finset.sum_eq_single α] at hip
      · simp only [singleV_apply_same] at hip
        rw [heqα α n (v α), hJuα] at hip
        exact (mul_eq_zero.mp hip).resolve_left (hposα α n).ne'
      · intro β _ hβα
        simp only [singleV_apply_ne C hβα, inner_zero_left]
      · intro hmem'
        exact (hmem' (Finset.mem_univ α)).elim
    have hL2_zero : RegionSpace.toL2 (v α) = 0 := by
      rw [← (bα α).repr.injective.eq_iff, map_zero]
      ext n
      rw [HilbertBasis.repr_apply_apply]
      simpa [real_inner_comm] using horth_α n
    apply RegionSpace.toL2_injective
    simpa using hL2_zero
  exact ⟨{ eigvec := uα
           eigval := lamα
           eigval_pos := hposα
           h2Basis := h2B
           embed_single_eq := fun α n => by
             change fH2 (α, n) = (HilbertBasis.mk horthoH2 htopH2) (α, n)
             rw [HilbertBasis.coe_mk]
           inner_eigvec_eq := heqα
           orthogonal_V := horthoV
           ne_zero_V := hneV
           dense_span_V := hdenseV }⟩

/-! ### Finite-dimensional Galerkin subspace, ODE system `(4.6)`, and Theorem 4.2 -/

/-- The $m$-mode Galerkin trial map $e_m : (\mathcal{I} \times \mathrm{Fin}\,m \to \mathbb{R})
\to_L \mathcal{V}$ sending a coefficient vector $\boldsymbol{\alpha} = (\alpha_j^{(\eta)})$ to
$\sum_{\eta \in \mathcal{I}} \sum_{j=0}^{m-1} \alpha_j^{(\eta)}
e_\eta(\boldsymbol{\Psi}_j^{(\eta)})$. -/
def galerkinTrialMap {C : HeatExchangerCoeff} (B : JointGalerkinBasis C) (m : ℕ) :
    (Region × Fin m → ℝ) →L[ℝ] RegionProd C :=
  LinearMap.mkContinuous
    { toFun := fun c => ∑ p : Region × Fin m, c p • singleV C p.1 (B.eigvec p.1 p.2.1)
      map_add' := fun c₁ c₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp [mul_smul, Finset.smul_sum] }
    (∑ p : Region × Fin m, ‖singleV C p.1 (B.eigvec p.1 p.2.1)‖)
    (fun c => by
      calc ‖∑ p : Region × Fin m, c p • singleV C p.1 (B.eigvec p.1 p.2.1)‖
          ≤ ∑ p : Region × Fin m, ‖c p • singleV C p.1 (B.eigvec p.1 p.2.1)‖ :=
            norm_sum_le _ _
        _ = ∑ p : Region × Fin m, |c p| * ‖singleV C p.1 (B.eigvec p.1 p.2.1)‖ := by
            refine Finset.sum_congr rfl fun p _ => by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ p : Region × Fin m, ‖c‖ * ‖singleV C p.1 (B.eigvec p.1 p.2.1)‖ := by
            refine Finset.sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_right (norm_le_pi_norm c p) (norm_nonneg _)
        _ = (∑ p : Region × Fin m, ‖singleV C p.1 (B.eigvec p.1 p.2.1)‖) * ‖c‖ := by
            rw [← Finset.mul_sum, mul_comm])

theorem galerkinTrialMap_apply {C : HeatExchangerCoeff} (B : JointGalerkinBasis C) (m : ℕ)
    (c : Region × Fin m → ℝ) (α : Region) :
    galerkinTrialMap B m c α = ∑ j : Fin m, c (α, j) • B.eigvec α j.1 := by
  change (∑ p : Region × Fin m, c p • singleV C p.1 (B.eigvec p.1 p.2.1)) α = _
  have hcomp : (∑ p : Region × Fin m, c p • singleV C p.1 (B.eigvec p.1 p.2.1)) α =
      ∑ p : Region × Fin m, (c p • singleV C p.1 (B.eigvec p.1 p.2.1)) α := by
    change (WithLp.ofLp (∑ p : Region × Fin m, c p • singleV C p.1 (B.eigvec p.1 p.2.1))) α = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hcomp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single α]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [singleV_apply_same]
  · intro β _ hβα
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [singleV_apply_ne C (Ne.symm hβα)]
  · intro hmem
    exact (hmem (Finset.mem_univ α)).elim

theorem galerkinTrialMap_single {C : HeatExchangerCoeff} (B : JointGalerkinBasis C) (m : ℕ)
    (α : Region) (i : Fin m) :
    galerkinTrialMap B m (Pi.single (α, i) 1) = singleV C α (B.eigvec α i.1) := by
  refine congrArg (WithLp.toLp 2) (funext fun β => ?_)
  change galerkinTrialMap B m (Pi.single (α, i) 1) β = singleV C α (B.eigvec α i.1) β
  rw [galerkinTrialMap_apply]
  by_cases hβα : β = α
  · subst hβα
    rw [singleV_apply_same, Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, one_smul]
    · intro j _ hji
      have hne : (β, j) ≠ (β, i) := fun h => hji (congrArg Prod.snd h)
      simp only [Pi.single_eq_of_ne hne, zero_smul]
    · intro hmem
      exact (hmem (Finset.mem_univ i)).elim
  · rw [singleV_apply_ne C hβα]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : (β, j) ≠ (α, i) := fun h => hβα (congrArg Prod.fst h)
    simp only [Pi.single_eq_of_ne hne, zero_smul]

theorem embedV_galerkinTrialMap_inner {C : HeatExchangerCoeff} (B : JointGalerkinBasis C) (m : ℕ)
    (d v : Region × Fin m → ℝ) :
    ⟪embedV C (galerkinTrialMap B m d), embedV C (galerkinTrialMap B m v)⟫_ℝ =
      ∑ p : Region × Fin m, d p * v p := by
  have hemb : ∀ c : Region × Fin m → ℝ,
      embedV C (galerkinTrialMap B m c) =
        ∑ p : Region × Fin m, c p • B.h2Basis (p.1, p.2.1) := by
    intro c
    change embedV C (∑ p : Region × Fin m, c p • singleV C p.1 (B.eigvec p.1 p.2.1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, B.embed_single_eq]
  rw [hemb d, hemb v, sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_sum, Finset.sum_eq_single p]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, B.h2Basis.orthonormal.1 (p.1, p.2.1)]
    ring
  · intro q _ hqp
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hne : (p.1, p.2.1) ≠ (q.1, q.2.1) := by
      intro h
      have h1 : p.1 = q.1 ∧ p.2.1 = q.2.1 := Prod.mk.inj h
      apply hqp
      exact Prod.ext h1.1.symm (Fin.ext h1.2.symm)
    rw [B.h2Basis.orthonormal.2 hne, mul_zero, mul_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ p)).elim

theorem galerkinTrialMap_injective {C : HeatExchangerCoeff} (B : JointGalerkinBasis C) (m : ℕ) :
    Function.Injective ((embedV C).comp (galerkinTrialMap B m)) := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  have hip : ⟪embedV C (galerkinTrialMap B m d), embedV C (galerkinTrialMap B m d)⟫_ℝ = 0 := by
    simp only [ContinuousLinearMap.comp_apply] at hd
    rw [hd, inner_zero_left]
  rw [embedV_galerkinTrialMap_inner] at hip
  have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => mul_self_nonneg (d p)).mp hip
  funext p
  exact mul_self_eq_zero.mp (hsum0 p (Finset.mem_univ p))

/-- The $4m \times 4m$ block Galerkin stiffness-coupling matrix $A$ in `(4.6)` (`\label{e11}`),
with entries $A_{(\alpha,i),(\beta,j)} = \langle (\mathcal{A}-\mathcal{K})
e_\beta(\boldsymbol{\Psi}_j^{(\beta)}), e_\alpha(\boldsymbol{\Psi}_i^{(\alpha)}) \rangle$. -/
def galerkinMatrix (C : HeatExchangerCoeff) (B : JointGalerkinBasis C) (m : ℕ) :
    Matrix (Region × Fin m) (Region × Fin m) ℝ :=
  fun p q => coupledOp C (singleV C q.1 (B.eigvec q.1 q.2.1)) (singleV C p.1 (B.eigvec p.1 p.2.1))

theorem galerkinMatrix_apply (C : HeatExchangerCoeff) (B : JointGalerkinBasis C) (m : ℕ)
    (p q : Region × Fin m) :
    galerkinMatrix C B m p q =
      coupledOp C (singleV C q.1 (B.eigvec q.1 q.2.1))
        (singleV C p.1 (B.eigvec p.1 p.2.1)) := rfl

/-- The $4m$-component Galerkin source vector $S(t)$ in `(4.6)` (`\label{e11}`). -/
def galerkinSource {C : HeatExchangerCoeff} (B : JointGalerkinBasis C) (m : ℕ)
    (S : ℝ → H2Space) (t : ℝ) (p : Region × Fin m) : ℝ :=
  opL (S t) (embedV C (singleV C p.1 (B.eigvec p.1 p.2.1))) p.1

theorem galerkinSource_apply {C : HeatExchangerCoeff} (B : JointGalerkinBasis C) (m : ℕ)
    (S : ℝ → H2Space) (t : ℝ) (p : Region × Fin m) :
    galerkinSource B m S t p =
      opL (S t) (embedV C (singleV C p.1 (B.eigvec p.1 p.2.1))) p.1 := rfl

/-- Continuous linear map implementing multiplication by `galerkinMatrix C B m` on
`Region × Fin m → ℝ`. -/
def galerkinMatrixCLM (C : HeatExchangerCoeff) (B : JointGalerkinBasis C) (m : ℕ) :
    (Region × Fin m → ℝ) →L[ℝ] (Region × Fin m → ℝ) :=
  ContinuousLinearMap.pi fun p =>
    ∑ q : Region × Fin m,
      galerkinMatrix C B m p q • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) q

@[simp]
theorem galerkinMatrixCLM_apply (C : HeatExchangerCoeff) (B : JointGalerkinBasis C) (m : ℕ)
    (d : Region × Fin m → ℝ) :
    galerkinMatrixCLM C B m d = Matrix.mulVec (galerkinMatrix C B m) d := by
  ext p
  simp [galerkinMatrixCLM, Matrix.mulVec, dotProduct]

theorem coupledOp_galerkinTrialMap_single (C : HeatExchangerCoeff) (B : JointGalerkinBasis C)
    (m : ℕ) (d : Region × Fin m → ℝ) (α : Region) (i : Fin m) :
    coupledOp C (galerkinTrialMap B m d) (singleV C α (B.eigvec α i.1)) =
      Matrix.mulVec (galerkinMatrix C B m) d (α, i) := by
  change coupledOp C (∑ q : Region × Fin m,
    d q • singleV C q.1 (B.eigvec q.1 q.2.1))
    (singleV C α (B.eigvec α i.1)) = _
  rw [map_sum]
  simp only [sum_apply, map_smul, smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    galerkinMatrix_apply]
  refine Finset.sum_congr rfl fun q _ => mul_comm _ _

theorem gelfandDual_single_eq_galerkinSource (C : HeatExchangerCoeff) (B : JointGalerkinBasis C)
    (m : ℕ) (S : ℝ → H2Space) (t : ℝ) (α : Region) (i : Fin m) :
    (embedV C).gelfandDual (S t) (singleV C α (B.eigvec α i.1)) =
      galerkinSource B m S t (α, i) := by
  rw [ContinuousLinearMap.gelfandDual_apply, PiLp.inner_apply, Finset.sum_eq_single α]
  · simp [galerkinSource_apply, opL_apply]
  · intro β _ hβα
    simp [singleV_apply_ne C hβα]
  · intro hmem
    exact (hmem (Finset.mem_univ α)).elim

/-- Continuous linear projection sending $y \in \mathbb{H}_2$ to the $4m$-component Galerkin
forcing vector. -/
def galerkinSourceCLM (C : HeatExchangerCoeff) (B : JointGalerkinBasis C) (m : ℕ) :
    H2Space →L[ℝ] (Region × Fin m → ℝ) :=
  ContinuousLinearMap.pi fun p =>
    (ContinuousLinearMap.apply ℝ ℝ (singleV C p.1 (B.eigvec p.1 p.2.1))).comp
      (embedV C).gelfandDual

theorem memLp_galerkinSource (C : HeatExchangerCoeff) (B : JointGalerkinBasis C) (m : ℕ)
    {T : ℝ} {S : ℝ → H2Space} (hS : MemLp S 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    MemLp (galerkinSource B m S) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have heq : galerkinSource B m S = fun t => galerkinSourceCLM C B m (S t) := by
    funext t p
    symm
    exact gelfandDual_single_eq_galerkinSource C B m S t p.1 p.2
  rw [heq]
  exact (galerkinSourceCLM C B m).comp_memLp' hS

theorem galerkin_variational_of_ode (C : HeatExchangerCoeff) (B : JointGalerkinBasis C)
    (m : ℕ) (S : ℝ → H2Space) (t : ℝ) (ct dct : Region × Fin m → ℝ)
    (hode : dct + Matrix.mulVec (galerkinMatrix C B m) ct = galerkinSource B m S t)
    (i : Fin m) :
    let Um : RegionProd C := galerkinTrialMap B m ct
    let dUm : RegionProd C := galerkinTrialMap B m dct
    let testV : RegionProd C := WithLp.toLp 2 fun α => B.eigvec α i.1
    opL (embedV C dUm) (embedV C testV) + opA C Um testV - opK C Um testV =
      opL (S t) (embedV C testV) := by
  dsimp only
  let testV : RegionProd C := WithLp.toLp 2 fun α => B.eigvec α i.1
  funext α
  have h1 := congrFun hode (α, i)
  simp only [Pi.add_apply] at h1
  rw [← coupledOp_galerkinTrialMap_single C B m ct α i,
    ← gelfandDual_single_eq_galerkinSource C B m S t α i] at h1
  have hmass : opL (embedV C (galerkinTrialMap B m dct)) (embedV C testV) α =
      dct (α, i) := by
    have hm := embedV_galerkinTrialMap_inner B m dct (Pi.single (α, i) 1)
    rw [galerkinTrialMap_single, Finset.sum_eq_single (α, i)] at hm
    · simp only [Pi.single_eq_same, mul_one] at hm
      rw [PiLp.inner_apply, Finset.sum_eq_single α] at hm
      · simpa [opL_apply, testV] using hm
      · intro β _ hβα
        simp [singleV_apply_ne C hβα]
      · intro hmem
        exact (hmem (Finset.mem_univ α)).elim
    · intro q _ hq
      simp [hq]
    · intro hmem
      exact (hmem (Finset.mem_univ (α, i))).elim
  have hAK : coupledOp C (galerkinTrialMap B m ct) (singleV C α (B.eigvec α i.1)) =
      opA C (galerkinTrialMap B m ct) testV α -
        opK C (galerkinTrialMap B m ct) testV α := by
    rw [coupledOp_apply, Finset.sum_eq_single α]
    · have hAα : opA C (galerkinTrialMap B m ct) (singleV C α (B.eigvec α i.1)) α =
          opA C (galerkinTrialMap B m ct) testV α := by
        simp [opA_apply, testV]
      have hKα : opK C (galerkinTrialMap B m ct) (singleV C α (B.eigvec α i.1)) α =
          opK C (galerkinTrialMap B m ct) testV α := by
        cases α <;> simp [opK_apply, opKH2_f, opKH2_s, opKH2_g, opKH2_p, testV]
      rw [hAα, hKα]
    · intro β _ hβα
      have hAβ : opA C (galerkinTrialMap B m ct) (singleV C α (B.eigvec α i.1)) β = 0 := by
        simp only [opA_apply, singleV_apply_ne C hβα]
        rw [formAlpha_def, inner_zero_right]
        have hz0 : ((0 : RegionSpace C β).val : TauCeti.W1p volume omega01 2) = 0 := rfl
        have hv0 :
            (⇑(TauCeti.W1p.value (0 : TauCeti.W1p volume omega01 2)) : ℝ → ℝ) =ᵐ[mu01] 0 := by
          rw [← TauCeti.W1p.valueL_apply, map_zero]
          exact Lp.coeFn_zero ℝ 2 mu01
        rw [hz0, integral_congr_ae (hv0.mono fun x hx => by rw [hx, Pi.zero_apply, mul_zero]),
          integral_zero, mul_zero, add_zero]
      have hKβ : opK C (galerkinTrialMap B m ct) (singleV C α (B.eigvec α i.1)) β = 0 := by
        have hz : (0 : L2Space) =ᵐ[mu01] 0 := Lp.coeFn_zero ℝ 2 mu01
        cases β <;>
          · simp only [opK_apply, opKH2_f, opKH2_s, opKH2_g, opKH2_p, embedV_apply,
              singleV_apply_ne C hβα, map_zero]
            rw [integral_congr_ae (hz.mono fun x hx => by rw [hx, Pi.zero_apply, mul_zero])]
            exact integral_zero _ _
      rw [hAβ, hKβ, sub_self]
    · intro hmem
      exact (hmem (Finset.mem_univ α)).elim
  have hrhs : (embedV C).gelfandDual (S t) (singleV C α (B.eigvec α i.1)) =
      opL (S t) (embedV C testV) α := by
    rw [gelfandDual_single_eq_galerkinSource]
    simp [galerkinSource_apply, opL_apply, testV]
  simp only [Pi.add_apply, Pi.sub_apply]
  dsimp only [testV] at hmass hAK hrhs
  rw [← hmass, hAK, hrhs] at h1
  linarith

/-- **Theorem 4.2 (`\label{theoreme1}`, Construction of approximate solutions)**:
For every $T > 0$, $m \in \mathbb{N}$ (covering all $m \in \mathbb{N}^*$ when $m \ge 1$),
$\mathbb{S} \in L^2(0,T;\mathbb{H}_2)$, and $\hat{\mathbf{U}}_0 \in \mathbb{H}_2$, there exists a
unique continuous coordinate trajectory $\boldsymbol{\alpha}^m \in C([0,T]; \mathbb{R}^{\mathcal{I}
\times \mathrm{Fin}\,m})$ whose extension to $\mathbb{R}$ is absolutely continuous on $[0,T]$ and
solves the $4m \times 4m$ Carathéodory ODE system `(4.6)` (`\label{e11}`) almost everywhere on
$(0,T)$ with initial data `(4.5)` (`\label{e10}`), such that the Galerkin approximation
$\hat{\mathbf{U}}^m(t) = \bigl(\sum_{j=0}^{m-1} \alpha_j^{(\alpha)}(t)\,
\boldsymbol{\Psi}_j^{(\alpha)}\bigr)_{\alpha \in \mathcal{I}}$ satisfies the variational
Galerkin system `(4.4)` (`\label{e9}`) for almost every $t \in (0,T)$ and every $i < m$. -/
theorem existsUnique_galerkinApprox (C : HeatExchangerCoeff) (B : JointGalerkinBasis C)
    {T : ℝ} (hT : 0 < T) (m : ℕ) {S : ℝ → H2Space}
    (hS : MemLp S 2 (volume.restrict (Ioo (0 : ℝ) T))) (U₀ : H2Space) :
    ∃! c : C(Icc (0 : ℝ) T, Region × Fin m → ℝ),
      let cExt : ℝ → Region × Fin m → ℝ := IccExtend hT.le c
      AbsolutelyContinuousOnInterval cExt 0 T ∧
      (∀ (α : Region) (j : Fin m),
        c ⟨0, left_mem_Icc.2 hT.le⟩ (α, j) =
          opL U₀ (embedV C (singleV C α (B.eigvec α j.1))) α) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        deriv cExt t + Matrix.mulVec (galerkinMatrix C B m) (cExt t) =
          galerkinSource B m S t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i : Fin m,
        let Um : RegionProd C := galerkinTrialMap B m (cExt t)
        let dUm : RegionProd C := galerkinTrialMap B m (deriv cExt t)
        let testV : RegionProd C := WithLp.toLp 2 fun α => B.eigvec α i.1
        opL (embedV C dUm) (embedV C testV) +
          opA C Um testV - opK C Um testV =
          opL (S t) (embedV C testV)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let x₀ : Region × Fin m → ℝ :=
    fun p => opL U₀ (embedV C (singleV C p.1 (B.eigvec p.1 p.2.1))) p.1
  let M_clm : (Region × Fin m → ℝ) →L[ℝ] (Region × Fin m → ℝ) := -galerkinMatrixCLM C B m
  let M : ℝ → (Region × Fin m → ℝ) →L[ℝ] (Region × Fin m → ℝ) := fun _ => M_clm
  have hM : AEStronglyMeasurable M (volume.restrict (Ioo (0 : ℝ) T)) := aestronglyMeasurable_const
  have hK : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ‖M t‖ ≤ ‖M_clm‖ := ae_of_all _ fun _ => le_rfl
  have hF : IntegrableOn (galerkinSource B m S) (Ioo (0 : ℝ) T) volume :=
    (memLp_galerkinSource C B m hS).integrable one_le_two
  obtain ⟨x, hx_cont, hx0, hx_pic⟩ :=
    TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard (a := 0) (b := T) hM hK hF x₀
  let c : C(Icc (0 : ℝ) T, Region × Fin m → ℝ) :=
    ⟨(Icc (0 : ℝ) T).domRestrict x, hx_cont.domRestrict⟩
  let cExt : ℝ → Region × Fin m → ℝ := IccExtend hT.le c
  have hcExt_eq : ∀ t ∈ Icc (0 : ℝ) T, cExt t = x t :=
    fun t ht => by simp [cExt, c, IccExtend_of_mem hT.le _ ht]
  have hcExt_cont : ContinuousOn cExt (Icc (0 : ℝ) T) := c.continuous.Icc_extend'.continuousOn
  have hc_pic : ∀ t ∈ Icc (0 : ℝ) T,
      cExt t = ODE.picard (fun s y => M s y + galerkinSource B m S s) 0 x₀ cExt t := by
    intro t ht
    rw [hcExt_eq t ht, hx_pic t ht, ODE.picard_apply, ODE.picard_apply]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) T := uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht hs
    rw [hcExt_eq s hs']
  let rhs : ℝ → Region × Fin m → ℝ := fun s => M s (cExt s) + galerkinSource B m S s
  have hrhs_int : IntegrableOn rhs (Ioo (0 : ℝ) T) volume :=
    TauCeti.integrableOn_clm_apply_add hM hK hF hcExt_cont
  have hw_prim : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t => x₀ + ∫ s in (0 : ℝ)..t, rhs s) rhs 1 :=
    ((TauCeti.hasWeakLineDerivOn_const x₀).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hrhs_int)).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add rhs))
  have hae_prim : (fun t => x₀ + ∫ s in (0 : ℝ)..t, rhs s) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      cExt := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hc_pic t (Ioo_subset_Icc_self ht)).symm
  have hw_cExt : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ cExt rhs 1 :=
    hw_prim.congr_ae hae_prim
  have hc_ac : AbsolutelyContinuousOnInterval cExt 0 T :=
    hw_cExt.absolutelyContinuousOnInterval hrhs_int hcExt_cont EventuallyEq.rfl hT.le
  have hae_deriv :=
    hw_cExt.ae_hasDerivAt (hcExt_cont.mono Ioo_subset_Icc_self) EventuallyEq.rfl hT.le
  have hc_ode : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      deriv cExt t + Matrix.mulVec (galerkinMatrix C B m) (cExt t) =
        galerkinSource B m S t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_deriv] with t ht htIoo
    have ht_uIoc : t ∈ uIoc 0 T := by
      rw [uIoc_of_le hT.le]
      exact Ioo_subset_Ioc_self htIoo
    have hdt : deriv cExt t = rhs t := (ht ht_uIoc).deriv
    rw [hdt]
    ext p
    simp [rhs, M, M_clm]
  have hc0 : ∀ (α : Region) (j : Fin m),
      c ⟨0, left_mem_Icc.2 hT.le⟩ (α, j) =
        opL U₀ (embedV C (singleV C α (B.eigvec α j.1))) α := by
    intro α j
    have h0 := congrFun hx0 (α, j)
    simpa [c, x₀] using h0
  refine ⟨c, ⟨hc_ac, hc0, hc_ode, hc_ode.mono fun t ht i =>
      galerkin_variational_of_ode C B m S t (cExt t) (deriv cExt t) ht i⟩, ?_⟩
  rintro d ⟨hd_ac, hd0, hd_ode, _⟩
  let dExt : ℝ → Region × Fin m → ℝ := IccExtend hT.le d
  have hd0_eq : dExt 0 = x₀ := by
    ext ⟨α, j⟩
    simpa [dExt, IccExtend_of_mem hT.le _ (left_mem_Icc.2 hT.le), x₀] using hd0 α j
  have hd_rhs_ae : deriv dExt =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun s => M s (dExt s) + galerkinSource B m S s := by
    filter_upwards [hd_ode] with s hs
    ext p
    have hp := congrFun hs p
    simp only [Pi.add_apply] at hp
    simp only [M, M_clm, neg_apply, galerkinMatrixCLM_apply, Pi.add_apply,
      Pi.neg_apply]
    linarith
  have hd_pic : ∀ t ∈ Icc (0 : ℝ) T,
      dExt t = ODE.picard (fun s y => M s y + galerkinSource B m S s) 0 x₀ dExt t := by
    intro t ht
    have hsub_uIcc : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right ht.2
    have hftc : ∫ s in (0 : ℝ)..t, deriv dExt s = dExt t - dExt 0 :=
      (hd_ac.mono hsub_uIcc).integral_deriv_eq_sub_of_finiteDimensional
    have hint_eq : ∫ s in (0 : ℝ)..t, deriv dExt s =
        ∫ s in (0 : ℝ)..t, (M s (dExt s) + galerkinSource B m S s) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hd_rhs_ae)
    rw [ODE.picard_apply, ← hint_eq, hftc, hd0_eq, add_sub_cancel]
  have heqOn := TauCeti.eqOn_of_forall_mem_Icc_eq_picard hM hK hF
    d.continuous.Icc_extend'.continuousOn hcExt_cont hd_pic hc_pic
  refine ContinuousMap.ext fun ⟨t, ht⟩ => ?_
  simpa [dExt, cExt, IccExtend_of_mem hT.le _ ht] using heqOn ht

/-- Classical $C^1$ global Galerkin solution when $\mathbb{S} \in C(\mathbb{R}; \mathbb{H}_2)$, used
for smooth mollified forcing in Section 5. -/
theorem exists_contDiff_galerkinApprox (C : HeatExchangerCoeff) (B : JointGalerkinBasis C)
    (m : ℕ) {S : ℝ → H2Space} (hS : Continuous S) (U₀ : H2Space) :
    ∃ c : ℝ → Region × Fin m → ℝ,
      ContDiff ℝ 1 c ∧
      (∀ (α : Region) (j : Fin m),
        c 0 (α, j) = opL U₀ (embedV C (singleV C α (B.eigvec α j.1))) α) ∧
      (∀ t : ℝ, deriv c t + Matrix.mulVec (galerkinMatrix C B m) (c t) =
        galerkinSource B m S t) := by
  let x₀ : Region × Fin m → ℝ :=
    fun p => opL U₀ (embedV C (singleV C p.1 (B.eigvec p.1 p.2.1))) p.1
  let fDual : ℝ → DualRegionProd C := fun t => (embedV C).gelfandDual (S t)
  have hfDual : Continuous fDual := (embedV C).gelfandDual.continuous.comp hS
  obtain ⟨c, ⟨hc0, hc1, hc_eq⟩, _⟩ :=
    TauCeti.PDE.existsUnique_galerkinSolution (embedV C) (coupledOp C)
      (galerkinTrialMap B m) (galerkinTrialMap_injective B m) hfDual x₀ 0
  refine ⟨c, hc1, fun α j => congrFun hc0 (α, j), fun t => ?_⟩
  ext ⟨α, i⟩
  have hi := hc_eq t (Pi.single (α, i) 1)
  rw [embedV_galerkinTrialMap_inner, Finset.sum_eq_single (α, i)] at hi
  · simp only [Pi.single_eq_same, mul_one] at hi
    rw [galerkinTrialMap_single, coupledOp_galerkinTrialMap_single,
      gelfandDual_single_eq_galerkinSource] at hi
    simpa [Pi.add_apply] using hi
  · intro q _ hq
    simp [hq]
  · intro hmem
    exact (hmem (Finset.mem_univ (α, i))).elim

end Papers.arxiv_2505_06623
