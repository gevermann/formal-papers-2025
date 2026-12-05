module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Liverani, Enrique Zuazua, "HYCO:
   Hybrid-Cooperative Learning for Data-Driven PDE Modeling", arXiv:2509.14123,
   https://arxiv.org/abs/2509.14123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.C11Sobolev
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2509_14123.Preliminaries

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Basic
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Wkp.Embedding

/-!
# Homogeneous Dirichlet Poisson Solution Operators, Morrey Compactness, and Weak Source Balls

This module formalizes the elliptic PDE analytical backbone for the game-theoretic Hybrid-
Cooperative Learning (HYCO) framework on bounded $C^{1,1}$ domains $\Omega \subset \mathbb{R}^d$
($1 \le d \le 3$) in Liverani and Zuazua, *HYCO: Hybrid-Cooperative Learning for Data-Driven PDE
Modeling* (`arXiv:2509.14123`):

1. **Strong $H^2(\Omega) \cap H^1_0(\Omega)$ Poisson Dirichlet solution operator**: using global
   boundary Calderón–Zygmund $W^{2,2}$ solvability
   (`TauCeti.PDE.calderonZygmund_dirichlet_w2p_poisson`), we construct the bounded linear inverse
   Laplacian `poissonDirichletH2Op : L^2(\Omega) →L[ℝ] W^{2,2}(\Omega)` solving $-\Delta u = f$
   with homogeneous Dirichlet trace, and establish its uniqueness characterization and weak
   variational Dirichlet form identity.
2. **Compact Sobolev–Morrey embedding $H^2(\Omega) \Subset C^0(\overline{\Omega})$**
   ($1 \le d \le 3$): combining $H^1(\Omega) \hookrightarrow L^6(\Omega)$
   (`IsC11Domain.exists_eLpNorm_six_le_w1p`), higher-order Sobolev lifting
   $W^{2,2}(\Omega) \hookrightarrow W^{1,6}(\Omega)$, and Morrey–Hölder
   compactness (`W1p.exists_isCompactOperator_holder_of_isLipschitzDomainWith` at $p = 6 > d$), we
   obtain the compact continuous-representative operator `sobolevH2ToContinuousOp`, prove pointwise
   vanishing on $\partial \Omega$ under `HasZeroDirichletTrace`, construct the compact operators
   `poissonDirichletContOp` and `poissonDirichletL2Op`, prove $L^2$ self-adjointness and
   positive-semidefiniteness, and evaluate the exact quadratic solution $1 - \|x\|^2$ on the unit
   ball for constant source $f \equiv 2 d$.
3. **Admissible source ball $\mathcal{B}_C$, weak compactness/metrizability, weak-to-norm
   continuity, and physical loss**: we define `poissonSourceBall` and its weak-topology image
   `weakPoissonSourceBall`, prove nonemptiness, convexity, weak compactness, and weak metrizability,
   show that compact operators turn weak convergence on closed balls into norm convergence, deduce
   weak-to-norm continuity of `poissonDirichletContOp` and `poissonDirichletL2Op` on
   `weakPoissonSourceBall`, and establish nonnegativity, convexity, and weak continuity of the
   pointwise-observation physical loss `poissonPhysicalLoss`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_14123.poissonDirichletH2Op`: bounded linear strong solution operator
  `L^2(\Omega) →L[ℝ] H^2(\Omega)` for $-\Delta u = f$ with homogeneous Dirichlet boundary trace,
  together with `hasZeroDirichletTrace_poissonDirichletH2Op`,
  `neg_wkpWeakLaplacian_poissonDirichletH2Op`, `wkpWeakLaplacian_poissonDirichletH2Op`,
  `poissonDirichletH2Op_eq_iff`, and `integral_inner_gradient_poissonDirichletH2Op`.
* `Papers.arxiv_2509_14123.sobolevH2ToContinuousOp`: compact Sobolev–Morrey operator
  `H^2(\Omega) →L[ℝ] C(\overline{\Omega}, ℝ)` for $1 \le d \le 3$, with
  `isCompactOperator_sobolevH2ToContinuousOp`, `sobolevH2ToContinuousOp_ae_eq_value`,
  `sobolevH2ToContinuousOp_eq_of_continuousOn_closure`, and
  `sobolevH2ToContinuousOp_eq_zero_of_mem_frontier`.
* `Papers.arxiv_2509_14123.poissonDirichletContOp` and
  `Papers.arxiv_2509_14123.poissonDirichletL2Op`: continuous-state and $L^2$-state Poisson
  solution operators, compactness, frontier vanishing, $L^2$ symmetry
  `inner_poissonDirichletL2Op_comm`, nonnegativity `inner_poissonDirichletL2Op_self_nonneg`, and the
  unit-ball benchmark `poissonDirichletContOp_unitBall_const_two_mul_dim`.
* `Papers.arxiv_2509_14123.poissonSourceBall`,
  `Papers.arxiv_2509_14123.weakPoissonSourceBall`, and
  `Papers.arxiv_2509_14123.poissonPhysicalLoss`: strategy ball $\mathcal{B}_C$, weak compactness
  and metrizability, weak-to-norm continuity `continuousOn_poissonDirichletContOp_weak` and
  `continuousOn_poissonDirichletL2Op_weak`, and physical loss convexity
  `convexOn_poissonPhysicalLoss` and weak continuity `continuousOn_poissonPhysicalLoss_weak`.

## Source correspondence

* Section 8 (Poisson ansatz, state regularity $H^2(\Omega) \Subset C^0(\overline{\Omega})$
  for $d \le 3$, compact operator $(-\Delta)^{-1} : L^2(\Omega) \to L^2(\Omega)$, admissible ball
  $\mathcal{B}_C = \{f \in L^2(\Omega) : \|f\|_{L^2} \le C\}$, weak compactness and metrizability of
  $\mathcal{B}_C$, weak-to-uniform / weak-to-$L^2$ continuity of $(-\Delta)^{-1}$, and physical
  loss $\mathcal{L}_{\mathrm{phy}}(f)$ in the proof of the relaxed HYCO Nash equilibrium theorem):
  `poissonDirichletH2Op`, `sobolevH2ToContinuousOp`, `poissonDirichletContOp`,
  `poissonDirichletL2Op`, `poissonSourceBall`, `weakPoissonSourceBall`, `poissonPhysicalLoss`, and
  associated compactness, trace, symmetry, convexity, and weak-continuity theorems.
-/

public section

namespace Papers.arxiv_2509_14123

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

noncomputable section

/-! ### Strong $H^2(\Omega) \cap H^1_0(\Omega)$ Poisson Dirichlet solution operator -/

section PoissonDirichletH2

/-- Equivalence between the non-divergence strong operator equation
`strongNonDivergenceOp (fun _ ↦ 1) 0 0 u =ᵐ -f` and the weak-Laplacian identity
`-wkpWeakLaplacian u = f` in `L^2(\Omega)`. -/
private lemma strongNonDivergenceOp_ae_eq_neg_iff_neg_wkpWeakLaplacian_eq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : TauCeti.Wkp volume Ω 2 2)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.PDE.strongNonDivergenceOp (fun _ ↦ 1) 0 0 u =ᵐ[volume.restrict (Ω : Set _)]
        ((-f : Lp ℝ 2 (volume.restrict (Ω : Set _))) : EuclideanSpace ℝ (Fin d) → ℝ) ↔
      -TauCeti.PDE.wkpWeakLaplacian u = f := by
  have hop := TauCeti.PDE.wkpWeakLaplacian_ae_eq_strongNonDivergenceOp u
  constructor
  · intro hae
    have hlp : TauCeti.PDE.wkpWeakLaplacian u = -f := Lp.ext (hop.trans hae)
    rw [hlp, neg_neg]
  · intro heq
    have hlp : TauCeti.PDE.wkpWeakLaplacian u = -f := by rw [← heq, neg_neg]
    exact hop.symm.trans (Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℝ 2 _ ↦ (g : _ → ℝ)) hlp))

/-- Unique strong $H^2(\Omega) \cap H^1_0(\Omega)$ solvability and coercive $H^2$ bound for the
homogeneous Dirichlet Poisson problem $-\Delta u = f$ on a bounded $C^{1,1}$ domain. -/
private theorem existsUnique_poissonDirichlet_h2 {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧
      (∀ f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        ∃! u : TauCeti.Wkp volume Ω 2 2,
          TauCeti.PDE.HasZeroDirichletTrace u ∧ -TauCeti.PDE.wkpWeakLaplacian u = f) ∧
      ∀ (u : TauCeti.Wkp volume Ω 2 2)
        (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        TauCeti.PDE.HasZeroDirichletTrace u →
        -TauCeti.PDE.wkpWeakLaplacian u = f →
        ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hsol, hest⟩ :=
    TauCeti.PDE.calderonZygmund_dirichlet_w2p_poisson hd (mu := volume) (p := 2)
      (by norm_num) (by norm_num) hΩ
  refine ⟨C, hC, fun f ↦ ?_, fun u f hu0 heq ↦ ?_⟩
  · obtain ⟨u, ⟨hu0, hueq⟩, huniq⟩ := hsol (-f)
    refine ⟨u, ⟨hu0, (strongNonDivergenceOp_ae_eq_neg_iff_neg_wkpWeakLaplacian_eq u f).1 hueq⟩,
      fun v ⟨hv0, hveq⟩ ↦ huniq v ⟨hv0,
        (strongNonDivergenceOp_ae_eq_neg_iff_neg_wkpWeakLaplacian_eq v f).2 hveq⟩⟩
  · have hbound := hest u (-f) hu0
      ((strongNonDivergenceOp_ae_eq_neg_iff_neg_wkpWeakLaplacian_eq u f).2 heq)
    simpa only [norm_neg] using hbound

/-- Strong homogeneous-Dirichlet Poisson solution operator
$(-\Delta)^{-1} : L^2(\Omega) \to H^2(\Omega)$ on a bounded $C^{1,1}$ domain $\Omega \subset
\mathbb{R}^d$ ($d \ge 1$), sending each source $f \in L^2(\Omega)$ to the unique strong solution
$u \in W^{2,2}(\Omega)$ with `HasZeroDirichletTrace u` and $-\Delta_w u = f$. -/
def poissonDirichletH2Op {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      TauCeti.Wkp volume Ω 2 2 := by
  let hex := existsUnique_poissonDirichlet_h2 hΩ
  let C : ℝ := hex.choose
  have hC : 0 < C := hex.choose_spec.1
  have hsol := hex.choose_spec.2.1
  have hest := hex.choose_spec.2.2
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ (hsol f).exists.choose
      map_add' := fun f g ↦ by
        let uf := (hsol f).exists.choose
        let ug := (hsol g).exists.choose
        obtain ⟨huf0, huf⟩ := (hsol f).exists.choose_spec
        obtain ⟨hug0, hug⟩ := (hsol g).exists.choose_spec
        have hsum : TauCeti.PDE.HasZeroDirichletTrace (uf + ug) ∧
            -TauCeti.PDE.wkpWeakLaplacian (uf + ug) = f + g := by
          refine ⟨huf0.add hug0, ?_⟩
          rw [TauCeti.PDE.wkpWeakLaplacian_add, neg_add, huf, hug]
        exact ((hsol (f + g)).unique (hsol (f + g)).exists.choose_spec hsum)
      map_smul' := fun c f ↦ by
        let uf := (hsol f).exists.choose
        obtain ⟨huf0, huf⟩ := (hsol f).exists.choose_spec
        have hsmul : TauCeti.PDE.HasZeroDirichletTrace (c • uf) ∧
            -TauCeti.PDE.wkpWeakLaplacian (c • uf) = c • f := by
          refine ⟨huf0.smul c, ?_⟩
          rw [TauCeti.PDE.wkpWeakLaplacian_smul, ← smul_neg, huf]
        simpa only [RingHom.id_apply] using
          (hsol (c • f)).unique (hsol (c • f)).exists.choose_spec hsmul }
    C fun f ↦ by
      obtain ⟨hu0, hueq⟩ := (hsol f).exists.choose_spec
      exact hest _ f hu0 hueq

private lemma poissonDirichletH2Op_spec {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (TauCeti.PDE.HasZeroDirichletTrace (poissonDirichletH2Op hΩ f) ∧
      -TauCeti.PDE.wkpWeakLaplacian (poissonDirichletH2Op hΩ f) = f) ∧
    ∀ u : TauCeti.Wkp volume Ω 2 2,
      TauCeti.PDE.HasZeroDirichletTrace u ∧ -TauCeti.PDE.wkpWeakLaplacian u = f →
        u = poissonDirichletH2Op hΩ f := by
  let hex := existsUnique_poissonDirichlet_h2 hΩ
  have hsol := hex.choose_spec.2.1
  have happly : poissonDirichletH2Op hΩ f = (hsol f).exists.choose := rfl
  rw [happly]
  exact ⟨(hsol f).exists.choose_spec,
    fun u hu ↦ (hsol f).unique hu (hsol f).exists.choose_spec⟩

/-- Every image of `poissonDirichletH2Op` has homogeneous Dirichlet trace
(`Wkp.firstOrder 1 u ∈ w1p0Submodule`). -/
theorem hasZeroDirichletTrace_poissonDirichletH2Op {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.PDE.HasZeroDirichletTrace (poissonDirichletH2Op hΩ f) :=
  (poissonDirichletH2Op_spec hΩ f).1.1

/-- Applying $-\Delta_w$ to `poissonDirichletH2Op hΩ f` recovers the source $f$ in $L^2(\Omega)$. -/
@[grind =]
theorem neg_wkpWeakLaplacian_poissonDirichletH2Op {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    -TauCeti.PDE.wkpWeakLaplacian (poissonDirichletH2Op hΩ f) = f :=
  (poissonDirichletH2Op_spec hΩ f).1.2

/-- The weak Laplacian of `poissonDirichletH2Op hΩ f` equals $-f$ in $L^2(\Omega)$. -/
theorem wkpWeakLaplacian_poissonDirichletH2Op {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.PDE.wkpWeakLaplacian (poissonDirichletH2Op hΩ f) = -f :=
  neg_eq_iff_eq_neg.1 (neg_wkpWeakLaplacian_poissonDirichletH2Op hΩ f)

/-- Uniqueness characterization of `poissonDirichletH2Op hΩ f`: an $H^2(\Omega)$ function equals
`poissonDirichletH2Op hΩ f` if and only if it has homogeneous Dirichlet trace and satisfies
$-\Delta_w u = f$. -/
theorem poissonDirichletH2Op_eq_iff {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.Wkp volume Ω 2 2) :
    poissonDirichletH2Op hΩ f = u ↔
      TauCeti.PDE.HasZeroDirichletTrace u ∧ -TauCeti.PDE.wkpWeakLaplacian u = f := by
  refine ⟨?_, fun hu ↦ ((poissonDirichletH2Op_spec hΩ f).2 u hu).symm⟩
  rintro rfl
  exact ⟨hasZeroDirichletTrace_poissonDirichletH2Op hΩ f,
    neg_wkpWeakLaplacian_poissonDirichletH2Op hΩ f⟩

/-- Weak variational identity for `poissonDirichletH2Op`: for every test function
$\varphi \in H^1_0(\Omega)$, $\int_\Omega \langle \nabla u, \nabla \varphi \rangle \, dx =
\int_\Omega f \varphi \, dx$ where $u = (-\Delta)^{-1} f$. -/
theorem integral_inner_gradient_poissonDirichletH2Op {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {φ : TauCeti.W1p volume Ω 2} (hφ : φ ∈ TauCeti.w1p0Submodule volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (poissonDirichletH2Op hΩ f)) x,
          TauCeti.W1p.gradient φ x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * TauCeti.W1p.value φ x := by
  have hstrong : (0 : ℝ) • TauCeti.Wkp.value 2 (poissonDirichletH2Op hΩ f) -
      (1 : ℝ) • TauCeti.PDE.wkpWeakLaplacian (poissonDirichletH2Op hΩ f) = f := by
    simp [neg_wkpWeakLaplacian_poissonDirichletH2Op hΩ f]
  have hweak :=
    (TauCeti.PDE.shiftedLaplacian_eq_iff_forall_mem_w1p0 0 1 (poissonDirichletH2Op hΩ f) f).1
      hstrong φ hφ
  simpa using hweak

end PoissonDirichletH2

/-! ### Compact Sobolev–Morrey embedding $H^2(\Omega) \Subset C^0(\overline{\Omega})$ ($d \le 3$)
and continuous / $L^2$ Poisson solution operators -/

section SobolevMorreyAndPoissonOps

private def splitEuclideanSucc (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
  { toLinearEquiv := LinearEquiv.ofLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin m ↦ x i.succ)
        map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
        map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp }
      { toFun := fun z ↦ WithLp.toLp 2 (Fin.cons z.fst fun i ↦ z.snd i)
        map_add' := fun _ _ ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp
        map_smul' := fun _ _ ↦ by ext j; refine Fin.cases ?_ ?_ j <;> simp }
      (by ext z; rfl) (by ext x j; refine Fin.cases ?_ ?_ j <;> simp)
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [Real.norm_eq_abs, sq_abs] }

private def splitEuclideanEquiv {d : ℕ} (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
  match d, hd with
  | m + 1, _ => splitEuclideanSucc m

private abbrev splitC11Opens {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  ⟨(splitEuclideanEquiv hd).toAffineIsometryEquiv '' (Ω : Set _),
    (splitEuclideanEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private lemma splitC11Opens_eq_preimage_symm {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (splitC11Opens hd Ω : Set _) =
      (splitEuclideanEquiv hd).toAffineIsometryEquiv.symm ⁻¹' (Ω : Set _) := by
  let g := (splitEuclideanEquiv hd).toAffineIsometryEquiv
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [mem_preimage, ← hxy, g.symm_apply_apply]; exact hx,
    fun hy ↦ ⟨g.symm y, hy, g.apply_symm_apply y⟩⟩

private theorem exists_sobolevH2ToContinuousOp {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ T : TauCeti.Wkp volume Ω 2 2 →L[ℝ]
        C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ),
      IsCompactOperator T ∧
      ∀ u : TauCeti.Wkp volume Ω 2 2, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        T u ⟨x, subset_closure hx⟩ = TauCeti.Wkp.value 2 u x := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ((6 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C, hC, hbound6⟩ := hΩ.exists_eLpNorm_six_le_w1p hd hd3
  have hbound6' : ∃ C₀ : ℝ≥0, ∀ u : TauCeti.W1p volume Ω 2,
      eLpNorm (TauCeti.W1p.value u) ((6 : ℝ≥0) : ℝ≥0∞)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ C₀ * ‖u‖ₑ := by
    refine ⟨⟨C, hC.le⟩, fun u ↦ ?_⟩
    have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
    rw [h6]
    refine (hbound6 u).2.trans ?_
    rw [ENNReal.ofReal_mul hC.le, ofReal_norm, ENNReal.ofReal_eq_coe_nnreal hC.le]
    exact le_rfl
  obtain ⟨S, hS⟩ :=
    TauCeti.W1p.exists_lpEmbeddingL_of_eLpNorm_value_le (r := ((6 : ℝ≥0) : ℝ≥0∞))
      (Subset.rfl : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
      hbound6'
  obtain ⟨E₂, hE₂⟩ := TauCeti.Wkp.exists_sobolevEmbeddingL_of_ae_eq (le_rfl : Ω ≤ Ω) S hS 1
  let E₁ : TauCeti.Wkp volume Ω 2 2 →L[ℝ] TauCeti.W1p volume Ω ((6 : ℝ≥0) : ℝ≥0∞) :=
    (TauCeti.Wkp.firstOrderL 0).comp E₂
  have hE₁_ae : ∀ u : TauCeti.Wkp volume Ω 2 2,
      TauCeti.W1p.value (E₁ u) =ᵐ[volume.restrict (Ω : Set _)] TauCeti.Wkp.value 2 u := fun u ↦ by
    rw [ContinuousLinearMap.comp_apply, TauCeti.Wkp.firstOrderL_apply,
      TauCeti.Wkp.value_firstOrder]
    exact hE₂ u
  let e := splitEuclideanEquiv hd
  let g := e.toAffineIsometryEquiv
  let Ω' := splitC11Opens hd Ω
  have hΩ'Ω := splitC11Opens_eq_preimage_symm hd Ω
  obtain ⟨L, hLip⟩ := hΩ.exists_isLipschitzDomainWith g
  have hb' : IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
    g.lipschitzWith.isBounded_image hΩ.isBounded
  let T_iso : TauCeti.W1p volume Ω ((6 : ℝ≥0) : ℝ≥0∞) →L[ℝ]
      TauCeti.W1p volume Ω' ((6 : ℝ≥0) : ℝ≥0∞) :=
    TauCeti.W1p.compAffineIsometryEquivL g.symm hΩ'Ω
  have hfinrank :
      Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) = d := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hp6 :
      (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0) < (6 : ℝ≥0) := by
    rw [hfinrank]; exact_mod_cast (by omega : d < 6)
  have hβ0 : (0 : ℝ≥0) <
      1 - (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0) / (6 : ℝ≥0) := by
    rw [tsub_pos_iff_lt, div_lt_one (by norm_num)]
    exact hp6
  obtain ⟨M, hM_cpt, hM_ae⟩ :=
    TauCeti.W1p.exists_isCompactOperator_holder_of_isLipschitzDomainWith
      (p := (6 : ℝ≥0)) (β := (0 : ℝ≥0)) hp6 hLip hb' hβ0
  have hcl_img : ∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      g x.1 ∈ closure (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := fun x ↦ by
    change g x.1 ∈ closure (g '' (Ω : Set _))
    rw [← g.coe_toHomeomorph, ← g.toHomeomorph.image_closure (Ω : Set _)]
    exact ⟨x.1, x.2, rfl⟩
  let gCl : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      closure (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
    fun x ↦ ⟨g x.1, hcl_img x⟩
  have hgCl_lip : LipschitzWith 1 gCl := by
    refine LipschitzWith.mk_one fun x y ↦ ?_
    change dist (g x.1) (g y.1) ≤ dist x.1 y.1
    rw [g.dist_map]
  have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isCompact_iff_compactSpace.1 hΩ.isCompact_closure
  let toContL :
      TauCeti.HolderSpace 0
        (closure (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) ℝ →L[ℝ]
      C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ) :=
    ((ContinuousMap.linearIsometryBoundedOfCompact
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ℝ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      TauCeti.HolderSpace.toBoundedContinuousFunctionCLM).comp
      (TauCeti.HolderSpace.compLipschitzL gCl hgCl_lip)
  let T := (toContL.comp M).comp (T_iso.comp E₁)
  have hT_cpt : IsCompactOperator T := (hM_cpt.clm_comp toContL).comp_clm (T_iso.comp E₁)
  refine ⟨T, hT_cpt, fun u ↦ ?_⟩
  have h1 := (ae_restrict_iff' Ω.isOpen.measurableSet).1 (hE₁_ae u)
  have h2_raw := (ae_restrict_iff' Ω'.isOpen.measurableSet).1
    (TauCeti.W1p.value_compAffineIsometryEquivL_ae g.symm hΩ'Ω (E₁ u))
  have h2 := e.measurePreserving.quasiMeasurePreserving.ae h2_raw
  have h3 := e.measurePreserving.quasiMeasurePreserving.ae (hM_ae (T_iso (E₁ u)))
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 hxΩ
  have hxgΩ' : e x ∈ Ω' := ⟨x, hxΩ, rfl⟩
  have heval : T u ⟨x, subset_closure hxΩ⟩ = M (T_iso (E₁ u)) ⟨e x, subset_closure hxgΩ'⟩ := by
    dsimp only [T, toContL]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousMap.linearIsometryBoundedOfCompact_symm_apply,
      TauCeti.HolderSpace.toBoundedContinuousFunctionCLM_apply]
    refine (congrFun (BoundedContinuousFunction.coe_toContinuousMap _) _).trans ?_
    refine (TauCeti.HolderSpace.toBoundedContinuousFunction_apply _ _).trans ?_
    exact TauCeti.HolderSpace.compLipschitzL_apply hgCl_lip (M (T_iso (E₁ u)))
      ⟨x, subset_closure hxΩ⟩
  rw [heval, hx3 hxgΩ', hx2 hxgΩ']
  change TauCeti.W1p.value (E₁ u) (g.symm (e x)) = TauCeti.Wkp.value 2 u x
  have hgs : g.symm (e x) = x := g.symm_apply_apply x
  rw [hgs, hx1 hxΩ]

/-- Compact Sobolev–Morrey continuous-representative operator
$H^2(\Omega) \to C^0(\overline{\Omega})$ on a bounded $C^{1,1}$ domain $\Omega \subset \mathbb{R}^d$
in physical dimensions $1 \le d \le 3$. -/
def sobolevH2ToContinuousOp {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    TauCeti.Wkp volume Ω 2 2 →L[ℝ] C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ) :=
  (exists_sobolevH2ToContinuousOp hd hd3 hΩ).choose

/-- The Sobolev–Morrey embedding `sobolevH2ToContinuousOp` ($1 \le d \le 3$) is a compact operator
from $H^2(\Omega)$ into $C^0(\overline{\Omega})$. -/
theorem isCompactOperator_sobolevH2ToContinuousOp {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (sobolevH2ToContinuousOp hd hd3 hΩ) :=
  (exists_sobolevH2ToContinuousOp hd hd3 hΩ).choose_spec.1

/-- For every $u \in H^2(\Omega)$, `sobolevH2ToContinuousOp hd hd3 hΩ u` agrees almost everywhere
on $\Omega$ with `Wkp.value 2 u`. -/
theorem sobolevH2ToContinuousOp_ae_apply {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.Wkp volume Ω 2 2) :
    ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      sobolevH2ToContinuousOp hd hd3 hΩ u ⟨x, subset_closure hx⟩ = TauCeti.Wkp.value 2 u x :=
  (exists_sobolevH2ToContinuousOp hd hd3 hΩ).choose_spec.2 u

/-- Extending `sobolevH2ToContinuousOp hd hd3 hΩ u` by zero outside $\overline{\Omega}$ yields a
function equal `volume.restrict Ω`-almost everywhere to `Wkp.value 2 u`. -/
theorem sobolevH2ToContinuousOp_ae_eq_value {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.Wkp volume Ω 2 2) :
    Function.extend Subtype.val (sobolevH2ToContinuousOp hd hd3 hΩ u) 0
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] TauCeti.Wkp.value 2 u := by
  refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
  filter_upwards [sobolevH2ToContinuousOp_ae_apply hd hd3 hΩ u] with x hx hxΩ
  simpa only [Subtype.val_injective.extend_apply _ _ ⟨x, subset_closure hxΩ⟩] using hx hxΩ

/-- Uniqueness of the continuous representative on $\overline{\Omega}$: if $u \in H^2(\Omega)$
agrees almost everywhere on $\Omega$ with a function $w$ continuous on $\overline{\Omega}$, then
`sobolevH2ToContinuousOp hd hd3 hΩ u` equals $w$ at every point of $\overline{\Omega}$. -/
theorem sobolevH2ToContinuousOp_eq_of_continuousOn_closure {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : TauCeti.Wkp volume Ω 2 2} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (huw : (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w)
    (x : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    sobolevH2ToContinuousOp hd hd3 hΩ u x = w x := by
  by_contra hne
  let diff : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) → ℝ :=
    fun y ↦ sobolevH2ToContinuousOp hd hd3 hΩ u y - w y.1
  have hdiff_cont : Continuous diff :=
    (sobolevH2ToContinuousOp hd hd3 hΩ u).continuous.sub
      (continuousOn_iff_continuous_domRestrict.1 hw)
  have hopen_sub : IsOpen (diff ⁻¹' {(0 : ℝ)}ᶜ) :=
    isOpen_compl_singleton.preimage hdiff_cont
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.1 hopen_sub
  have hxU : x.1 ∈ U := by
    have hxmem : x ∈ Subtype.val ⁻¹' U := by
      rw [hU_eq]; exact mem_preimage.2 (sub_ne_zero.2 hne)
    exact hxmem
  obtain ⟨z, hzU, hzΩ⟩ := mem_closure_iff.1 x.2 U hU_open hxU
  have hV_open : IsOpen (U ∩ (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hU_open.inter Ω.isOpen
  have hV_pos : 0 < volume (U ∩ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hV_open.measure_pos volume ⟨z, hzU, hzΩ⟩
  have hae_eq : ∀ᵐ y ∂volume, ∀ hyΩ : y ∈ Ω,
      sobolevH2ToContinuousOp hd hd3 hΩ u ⟨y, subset_closure hyΩ⟩ = w y := by
    have huw' := (ae_restrict_iff' Ω.isOpen.measurableSet).1 huw
    filter_upwards [sobolevH2ToContinuousOp_ae_apply hd hd3 hΩ u, huw'] with y hy1 hy2 hyΩ
    exact (hy1 hyΩ).trans (hy2 hyΩ)
  have hV_zero : volume (U ∩ (Ω : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
    refine measure_mono_null (fun y ⟨hyU, hyΩ⟩ ↦ ?_) (ae_iff.1 hae_eq)
    push Not
    refine ⟨hyΩ, ?_⟩
    have hymem : (⟨y, subset_closure hyΩ⟩ : closure (Ω : Set _)) ∈ Subtype.val ⁻¹' U := hyU
    rw [hU_eq] at hymem
    exact sub_ne_zero.1 hymem
  exact hV_pos.ne' hV_zero

/-- Pointwise homogeneous Dirichlet boundary condition: if $u \in H^2(\Omega)$ satisfies
`HasZeroDirichletTrace u` ($1 \le d \le 3$), then its continuous representative
`sobolevH2ToContinuousOp hd hd3 hΩ u` vanishes at every point of $\partial \Omega$. -/
theorem sobolevH2ToContinuousOp_eq_zero_of_mem_frontier {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : TauCeti.Wkp volume Ω 2 2} (hu : TauCeti.PDE.HasZeroDirichletTrace u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    sobolevH2ToContinuousOp hd hd3 hΩ u ⟨x, frontier_subset_closure hx⟩ = 0 := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let e := splitEuclideanEquiv hd
  let g := e.toAffineIsometryEquiv
  let Ω' := splitC11Opens hd Ω
  have hΩ'Ω := splitC11Opens_eq_preimage_symm hd Ω
  obtain ⟨L, hLip⟩ := hΩ.exists_isLipschitzDomainWith g
  let v : TauCeti.W1p volume Ω' 2 :=
    TauCeti.W1p.compAffineIsometryEquivL g.symm hΩ'Ω (TauCeti.Wkp.firstOrder 1 u)
  have hv0 : v ∈ TauCeti.w1p0Submodule volume Ω' 2 :=
    TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule g.symm hΩ'Ω
      (TauCeti.PDE.hasZeroDirichletTrace_iff.1 hu)
  classical
  let f' : WithLp 2 (ℝ × E) → ℝ := fun z ↦
    if hz : g.symm z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))
    then sobolevH2ToContinuousOp hd hd3 hΩ u ⟨g.symm z, hz⟩ else 0
  have hcl_iff : ∀ z : WithLp 2 (ℝ × E),
      z ∈ closure (Ω' : Set (WithLp 2 (ℝ × E))) ↔
        g.symm z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun z ↦ by
    change z ∈ closure (g '' (Ω : Set _)) ↔ _
    rw [← g.coe_toHomeomorph, ← g.toHomeomorph.image_closure (Ω : Set _)]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ by rw [g.coe_toHomeomorph] at hwz; rwa [← hwz, g.symm_apply_apply],
      fun hz ↦ ⟨g.symm z, hz, by rw [g.coe_toHomeomorph]; exact g.apply_symm_apply z⟩⟩
  have hf'_cont : ContinuousOn f' (closure (Ω' : Set (WithLp 2 (ℝ × E)))) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (closure (Ω' : Set (WithLp 2 (ℝ × E)))).domRestrict f' =
        fun z ↦ sobolevH2ToContinuousOp hd hd3 hΩ u ⟨g.symm z.1, (hcl_iff z.1).1 z.2⟩ := by
      ext z
      exact dite_eq_left ((hcl_iff z.1).1 z.2)
    rw [heq]
    exact (sobolevH2ToContinuousOp hd hd3 hΩ u).continuous.comp
      ((g.symm.continuous.comp continuous_subtype_val).subtype_mk _)
  have hv_ae : TauCeti.W1p.value v =ᵐ[volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))] f' := by
    have h1 := (ae_restrict_iff' Ω'.isOpen.measurableSet).1
      (TauCeti.W1p.value_compAffineIsometryEquivL_ae g.symm hΩ'Ω (TauCeti.Wkp.firstOrder 1 u))
    have h2 := e.symm.measurePreserving.quasiMeasurePreserving.ae
      (sobolevH2ToContinuousOp_ae_apply hd hd3 hΩ u)
    refine (ae_restrict_iff' Ω'.isOpen.measurableSet).2 ?_
    filter_upwards [h1, h2] with z hz1 hz2 hzΩ'
    have hgzΩ : g.symm z ∈ Ω := by
      have hz_set : z ∈ (Ω' : Set (WithLp 2 (ℝ × E))) := hzΩ'
      rwa [hΩ'Ω, mem_preimage] at hz_set
    have hval : TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u) = TauCeti.Wkp.value 2 u :=
      TauCeti.Wkp.value_firstOrder 1 u
    rw [hz1 hzΩ', hval]
    dsimp only [f']
    rw [dite_eq_left (subset_closure hgzΩ)]
    exact (hz2 hgzΩ).symm
  let z₀ : WithLp 2 (ℝ × E) := g x
  have hz₀_front : z₀ ∈ frontier (g '' (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [← g.coe_toHomeomorph, ← g.toHomeomorph.image_frontier (Ω : Set _)]
    exact ⟨x, hx, rfl⟩
  obtain ⟨e_ch, φ, a, b, hez₀, hchart⟩ :=
    (Set.isLipschitzDomainAtWith_iff _ _ _).1
      (((Set.isLipschitzDomainWith_iff _ _).1 hLip).2 z₀ hz₀_front)
  have hz₀_cyl : z₀ ∈ e_ch ⁻¹' TauCeti.normalCylinder a b :=
    mem_of_mem_nhds (hchart.preimage_normalCylinder_mem_nhds hez₀)
  obtain ⟨ψ, M, hψ, -, hψ_one, -, hs, hM, hψM, hgM⟩ :=
    (isCompact_singleton (x := z₀)).exists_contDiff_cutoff_with_bounds
      ((TauCeti.isOpen_normalCylinder a b).preimage e_ch.continuous)
      (singleton_subset_iff.2 hz₀_cyl)
  have hψ_z₀ : ψ z₀ = 1 := interior_subset (hψ_one (mem_singleton z₀))
  have htr_zero := TauCeti.W1p.lipschitzChartTrace_eq_zero_of_mem_w1p0Submodule
    ENNReal.ofNat_ne_top hchart hψ hM (fun z _ ↦ hψM z) (fun z _ ↦ hgM z) hs hv0
  have htr_ae := TauCeti.W1p.lipschitzChartTrace_apply_ae_of_continuousOn
    ENNReal.ofNat_ne_top hchart hψ hM (fun z _ ↦ hψM z) (fun z _ ↦ hgM z) hs hf'_cont hv_ae
  let H : E → ℝ := fun y ↦
    ψ (e_ch.symm (TauCeti.normalGraphEmbedding φ y)) *
      f' (e_ch.symm (TauCeti.normalGraphEmbedding φ y))
  have hH_ae : ∀ᵐ y ∂(volume : Measure E), H y = 0 := by
    filter_upwards [htr_ae,
      htr_zero ▸ Lp.coeFn_zero ℝ 2 (volume : Measure E)] with y hy1 hy0
    exact hy1.symm.trans hy0
  have hgraph0 : TauCeti.normalGraphEmbedding φ 0 = 0 :=
    (WithLp.ext_iff 2).2 (Prod.ext (by simp [hchart.apply_zero]) (by simp))
  have hsymm0 : e_ch.symm 0 = z₀ := by
    rw [← hez₀, AffineIsometryEquiv.symm_apply_apply]
  have h0_cyl : (0 : WithLp 2 (ℝ × E)) ∈ TauCeti.normalCylinder a b :=
    TauCeti.zero_mem_normalCylinder hchart.toIsLipschitzChart.height_pos
      hchart.toIsLipschitzChart.radius_pos
  have hnhds_cyl : TauCeti.normalGraphEmbedding φ ⁻¹' TauCeti.normalCylinder a b ∈ 𝓝 (0 : E) := by
    refine ((TauCeti.isOpen_normalCylinder a b).preimage
      hchart.lipschitzWith.normalGraphEmbedding.continuous).mem_nhds ?_
    simpa [hgraph0] using h0_cyl
  have hcl_graph : ∀ y : E, TauCeti.normalGraphEmbedding φ y ∈ TauCeti.normalCylinder a b →
      e_ch.symm (TauCeti.normalGraphEmbedding φ y) ∈ closure (Ω' : Set (WithLp 2 (ℝ × E))) := by
    intro y hy
    obtain ⟨w, hw, hw_eq⟩ := (hchart.toIsLipschitzChart.image_closure_inter_normalCylinder.superset
      ⟨by simp, hy⟩).1
    rwa [← hw_eq, AffineIsometryEquiv.symm_apply_apply]
  have hH_cont0 : ContinuousAt H 0 := by
    have hmap_cont : Continuous (fun y : E ↦ e_ch.symm (TauCeti.normalGraphEmbedding φ y)) :=
      e_ch.symm.continuous.comp hchart.lipschitzWith.normalGraphEmbedding.continuous
    have hf'_at0 : ContinuousAt (fun y : E ↦ f' (e_ch.symm (TauCeti.normalGraphEmbedding φ y))) 0 :=
      (hf'_cont _ (hcl_graph 0 (by simpa [hgraph0] using h0_cyl))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmap_cont.continuousAt.tendsto
          (Filter.mem_of_superset hnhds_cyl fun y hy ↦ hcl_graph y hy))
    exact (hψ.continuous.comp hmap_cont).continuousAt.mul hf'_at0
  have hH0 : H 0 = 0 := by
    by_contra hne0
    have hopen_pos : {y : E | H y ≠ 0} ∈ 𝓝 (0 : E) :=
      hH_cont0.preimage_mem_nhds (isOpen_ne.mem_nhds hne0)
    obtain ⟨W, hW_sub, hW_open, h0W⟩ := _root_.mem_nhds_iff.1 hopen_pos
    have hW_pos : 0 < (volume : Measure E) W := hW_open.measure_pos volume ⟨0, h0W⟩
    have hW_null : (volume : Measure E) W = 0 :=
      measure_mono_null hW_sub (ae_iff.1 hH_ae)
    exact hW_pos.ne' hW_null
  have hf'z₀ : f' z₀ = 0 := by
    simpa [H, hgraph0, hsymm0, hψ_z₀] using hH0
  have hgs_z₀ : g.symm z₀ = x := g.symm_apply_apply x
  simpa [f', hgs_z₀, dite_eq_left (frontier_subset_closure hx)] using hf'z₀

/-- Continuous-state homogeneous-Dirichlet Poisson solution operator
$(-\Delta)^{-1} : L^2(\Omega) \to C^0(\overline{\Omega})$ on a bounded $C^{1,1}$ domain in
dimensions $1 \le d \le 3$, defined by composing `poissonDirichletH2Op` with
`sobolevH2ToContinuousOp`. -/
def poissonDirichletContOp {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      C(closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ℝ) :=
  (sobolevH2ToContinuousOp hd hd3 hΩ).comp (poissonDirichletH2Op hΩ)

/-- Operator-level unfolding of `poissonDirichletContOp` as the composition of
`sobolevH2ToContinuousOp` with `poissonDirichletH2Op`. -/
theorem poissonDirichletContOp_def {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    poissonDirichletContOp hd hd3 hΩ =
      (sobolevH2ToContinuousOp hd hd3 hΩ).comp (poissonDirichletH2Op hΩ) := by
  rfl

/-- Evaluation of `poissonDirichletContOp` on a source $f \in L^2(\Omega)$. -/
theorem poissonDirichletContOp_apply {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    poissonDirichletContOp hd hd3 hΩ f =
      sobolevH2ToContinuousOp hd hd3 hΩ (poissonDirichletH2Op hΩ f) := by
  rfl

/-- In dimensions $1 \le d \le 3$, the continuous-state Poisson solution operator
`poissonDirichletContOp` is compact from $L^2(\Omega)$ to $C^0(\overline{\Omega})$. -/
theorem isCompactOperator_poissonDirichletContOp {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (poissonDirichletContOp hd hd3 hΩ) :=
  (isCompactOperator_sobolevH2ToContinuousOp hd hd3 hΩ).comp_clm (poissonDirichletH2Op hΩ)

/-- Every state produced by `poissonDirichletContOp` vanishes pointwise everywhere on the boundary
$\partial \Omega$. -/
theorem poissonDirichletContOp_eq_zero_of_mem_frontier {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    poissonDirichletContOp hd hd3 hΩ f ⟨x, frontier_subset_closure hx⟩ = 0 :=
  sobolevH2ToContinuousOp_eq_zero_of_mem_frontier hd hd3 hΩ
    (hasZeroDirichletTrace_poissonDirichletH2Op hΩ f) hx

/-- $L^2$-state homogeneous-Dirichlet Poisson solution operator
$(-\Delta)^{-1} : L^2(\Omega) \to L^2(\Omega)$ on a bounded $C^{1,1}$ domain $\Omega \subset
\mathbb{R}^d$ ($d \ge 1$). -/
def poissonDirichletL2Op {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (TauCeti.Wkp.valueL 2).comp (poissonDirichletH2Op hΩ)

/-- Operator-level unfolding of `poissonDirichletL2Op` as `Wkp.valueL 2` composed with
`poissonDirichletH2Op`. -/
theorem poissonDirichletL2Op_def {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    poissonDirichletL2Op hΩ = (TauCeti.Wkp.valueL 2).comp (poissonDirichletH2Op hΩ) := by
  rfl

/-- Evaluation of `poissonDirichletL2Op` on a source $f \in L^2(\Omega)$. -/
theorem poissonDirichletL2Op_apply {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    poissonDirichletL2Op hΩ f = TauCeti.Wkp.value 2 (poissonDirichletH2Op hΩ f) := by
  rw [poissonDirichletL2Op_def, ContinuousLinearMap.comp_apply, TauCeti.Wkp.valueL_apply]

/-- The $L^2$ Poisson solution operator $(-\Delta)^{-1} : L^2(\Omega) \to L^2(\Omega)$ on any
bounded $C^{1,1}$ domain ($d \ge 1$) is a compact operator. -/
theorem isCompactOperator_poissonDirichletL2Op {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (poissonDirichletL2Op hΩ) := by
  have hval_eq : (TauCeti.Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2) =
      (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
        (TauCeti.Wkp.firstOrderL 1) := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, TauCeti.Wkp.valueL_apply, TauCeti.W1p.valueL_apply,
      TauCeti.Wkp.firstOrderL_apply]
    exact (TauCeti.Wkp.value_firstOrder 1 u).symm
  rw [poissonDirichletL2Op_def, hval_eq, ContinuousLinearMap.comp_assoc]
  exact hΩ.isCompactOperator_valueL.comp_clm _

/-- In dimensions $1 \le d \le 3$, `poissonDirichletL2Op hΩ f` agrees almost everywhere on
$\Omega$ with `poissonDirichletContOp hd hd3 hΩ f`. -/
theorem poissonDirichletL2Op_ae_eq_contOp {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (poissonDirichletL2Op hΩ f : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      Function.extend Subtype.val (poissonDirichletContOp hd hd3 hΩ f) 0 := by
  rw [poissonDirichletL2Op_apply, poissonDirichletContOp_apply]
  exact (sobolevH2ToContinuousOp_ae_eq_value hd hd3 hΩ (poissonDirichletH2Op hΩ f)).symm

/-- Symmetry (self-adjointness) of `poissonDirichletL2Op` with respect to the $L^2(\Omega)$ inner
product: $\langle (-\Delta)^{-1} f, g \rangle_{L^2} = \langle f, (-\Delta)^{-1} g \rangle_{L^2}$. -/
theorem inner_poissonDirichletL2Op_comm {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪poissonDirichletL2Op hΩ f, g⟫_ℝ = ⟪f, poissonDirichletL2Op hΩ g⟫_ℝ := by
  let uf := TauCeti.Wkp.firstOrder 1 (poissonDirichletH2Op hΩ f)
  let ug := TauCeti.Wkp.firstOrder 1 (poissonDirichletH2Op hΩ g)
  have huf : uf ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    TauCeti.PDE.hasZeroDirichletTrace_iff.1 (hasZeroDirichletTrace_poissonDirichletH2Op hΩ f)
  have hug : ug ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    TauCeti.PDE.hasZeroDirichletTrace_iff.1 (hasZeroDirichletTrace_poissonDirichletH2Op hΩ g)
  have hL : ⟪poissonDirichletL2Op hΩ f, g⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * TauCeti.W1p.value uf x := by
    rw [L2.inner_def, poissonDirichletL2Op_apply, ← TauCeti.Wkp.value_firstOrder 1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [uf, RCLike.inner_apply]
  have hR : ⟪f, poissonDirichletL2Op hΩ g⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * TauCeti.W1p.value ug x := by
    rw [L2.inner_def, poissonDirichletL2Op_apply, ← TauCeti.Wkp.value_firstOrder 1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [ug, RCLike.inner_apply, mul_comm]
  rw [hL, ← integral_inner_gradient_poissonDirichletH2Op hΩ g huf, hR,
    ← integral_inner_gradient_poissonDirichletH2Op hΩ f hug]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)

/-- Positive-semidefiniteness of `poissonDirichletL2Op`: for every $f \in L^2(\Omega)$,
$0 \le \langle (-\Delta)^{-1} f, f \rangle_{L^2}$. -/
theorem inner_poissonDirichletL2Op_self_nonneg {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ ⟪poissonDirichletL2Op hΩ f, f⟫_ℝ := by
  let uf := TauCeti.Wkp.firstOrder 1 (poissonDirichletH2Op hΩ f)
  have huf : uf ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    TauCeti.PDE.hasZeroDirichletTrace_iff.1 (hasZeroDirichletTrace_poissonDirichletH2Op hΩ f)
  have hL : ⟪poissonDirichletL2Op hΩ f, f⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * TauCeti.W1p.value uf x := by
    rw [L2.inner_def, poissonDirichletL2Op_apply, ← TauCeti.Wkp.value_firstOrder 1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [uf, RCLike.inner_apply]
  rw [hL, ← integral_inner_gradient_poissonDirichletH2Op hΩ f huf]
  exact integral_nonneg fun x ↦ real_inner_self_nonneg

/-- **Explicit unit-ball benchmark ($1 \le d \le 3$)**: on the open unit ball
$B_1(0) \subset \mathbb{R}^d$, if the source $f \in L^2(B_1(0))$ equals the constant $2 d$ almost
everywhere, then `poissonDirichletContOp` evaluates at every $x \in \overline{B_1(0)}$ to the exact
quadratic profile $1 - \|x\|^2$. -/
theorem poissonDirichletContOp_unitBall_const_two_mul_dim {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    (hΩ : TauCeti.PDE.IsC11Domain hd
      ((⟨ball (0 : EuclideanSpace ℝ (Fin d)) 1, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))
    {f : Lp ℝ 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))}
    (hf : (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (ball 0 1)]
      fun _ ↦ 2 * (d : ℝ))
    (x : closure (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    poissonDirichletContOp hd hd3 hΩ f x = 1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 1, isOpen_ball⟩
  obtain ⟨-, u, hu_val, hu0, hu_op, -⟩ :=
    TauCeti.PDE.calderonZygmund_ball_quadratic_strong_witness hd zero_lt_one (p := 2) (by norm_num)
  have hu_lap : -TauCeti.PDE.wkpWeakLaplacian u = f := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_neg (TauCeti.PDE.wkpWeakLaplacian u),
      TauCeti.PDE.wkpWeakLaplacian_ae_eq_strongNonDivergenceOp u, hu_op, hf] with y hneg h1 h2 hyf
    rw [hneg, Pi.neg_apply, h1, h2, hyf, neg_neg]
  have hp_eq : poissonDirichletH2Op hΩ f = u :=
    (poissonDirichletH2Op_eq_iff hΩ f u).2 ⟨hu0, hu_lap⟩
  rw [poissonDirichletContOp_apply, hp_eq]
  have hq_cont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖y‖ ^ 2)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (continuous_const.sub (continuous_norm.pow 2)).continuousOn
  have hu_val' : (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun y ↦ 1 - ‖y‖ ^ 2 := by
    simpa only [one_pow] using hu_val
  exact sobolevH2ToContinuousOp_eq_of_continuousOn_closure hd hd3 hΩ hq_cont hu_val' x

end SobolevMorreyAndPoissonOps

/-! ### Strategy ball $\mathcal{B}_C$, weak compactness/metrizability, weak-to-norm continuity,
and physical loss -/

section StrategyBallAndPhysicalLoss

/-- Admissible physical source ball $\mathcal{B}_C := \{f \in L^2(\Omega) : \|f\|_{L^2(\Omega)}
\le C\}$. -/
def poissonSourceBall {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  closedBall 0 C

/-- Definitional unfolding of `poissonSourceBall` as `Metric.closedBall 0 C` in $L^2(\Omega)$. -/
theorem poissonSourceBall_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    poissonSourceBall Ω C =
      closedBall (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) C := by
  rfl

/-- Membership in `poissonSourceBall Ω C` is equivalent to the norm bound $\|f\|_{L^2(\Omega)} \le
C$. -/
@[simp, grind =]
theorem mem_poissonSourceBall_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    f ∈ poissonSourceBall Ω C ↔ ‖f‖ ≤ C := by
  rw [poissonSourceBall_def, mem_closedBall_zero_iff]

/-- For $C \ge 0$, the admissible source ball $\mathcal{B}_C$ is nonempty. -/
theorem nonempty_poissonSourceBall {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {C : ℝ} (hC : 0 ≤ C) : (poissonSourceBall Ω C).Nonempty :=
  ⟨0, by simp [hC]⟩

/-- The admissible source ball $\mathcal{B}_C$ is convex in $L^2(\Omega)$. -/
theorem convex_poissonSourceBall {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    Convex ℝ (poissonSourceBall Ω C) := by
  rw [poissonSourceBall_def]
  exact convex_closedBall 0 C

/-- Weak-topology image of the admissible source ball $\mathcal{B}_C$ inside
`WeakSpace ℝ (Lp ℝ 2 (volume.restrict Ω))`. -/
def weakPoissonSourceBall {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    Set (WeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
  toWeakSpace ℝ _ '' poissonSourceBall Ω C

/-- Definitional unfolding of `weakPoissonSourceBall` as the `toWeakSpace` image of
`poissonSourceBall`. -/
theorem weakPoissonSourceBall_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    weakPoissonSourceBall Ω C =
      toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ''
        poissonSourceBall Ω C := by
  rfl

/-- Membership in `weakPoissonSourceBall Ω C` is equivalent to the $L^2(\Omega)$ norm bound on
`(toWeakSpace ℝ _).symm w`. -/
@[simp, grind =]
theorem mem_weakPoissonSourceBall_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {C : ℝ}
    {w : WeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))} :
    w ∈ weakPoissonSourceBall Ω C ↔
      ‖(toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).symm w‖ ≤
        C := by
  rw [weakPoissonSourceBall_def]
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa using hf
  · intro hw
    exact ⟨(toWeakSpace ℝ _).symm w, mem_poissonSourceBall_iff.2 hw,
      (toWeakSpace ℝ _).apply_symm_apply w⟩

/-- For $C \ge 0$, `weakPoissonSourceBall Ω C` is nonempty. -/
theorem nonempty_weakPoissonSourceBall {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {C : ℝ} (hC : 0 ≤ C) : (weakPoissonSourceBall Ω C).Nonempty := by
  rw [weakPoissonSourceBall_def]
  exact (nonempty_poissonSourceBall Ω hC).image _

/-- `weakPoissonSourceBall Ω C` is convex in `WeakSpace ℝ (Lp ℝ 2 (volume.restrict Ω))`. -/
theorem convex_weakPoissonSourceBall {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    Convex ℝ (weakPoissonSourceBall Ω C) := by
  rw [weakPoissonSourceBall_def]
  exact (convex_poissonSourceBall Ω C).linear_image (toWeakSpace ℝ _).toLinearMap

private theorem isCompact_toWeakSpace_closedBall {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (C : ℝ) :
    IsCompact (toWeakSpace ℝ H '' closedBall (0 : H) C) := by
  let Φ : WeakDual ℝ H → WeakSpace ℝ H :=
    fun φ ↦ toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm φ.toStrongDual)
  have hΦ_cont : Continuous Φ := by
    refine WeakBilin.continuous_of_continuous_eval _ fun ℓ ↦ ?_
    let v : H := (InnerProductSpace.toDual ℝ H).symm ℓ
    have heval : (fun φ : WeakDual ℝ H ↦ (topDualPairing ℝ H).flip (Φ φ) ℓ) =
        fun φ : WeakDual ℝ H ↦ φ v := by
      ext φ
      change ℓ ((InnerProductSpace.toDual ℝ H).symm φ.toStrongDual) = φ v
      have h1 : ℓ = InnerProductSpace.toDual ℝ H v :=
        ((InnerProductSpace.toDual ℝ H).apply_symm_apply ℓ).symm
      rw [h1, InnerProductSpace.toDual_apply_apply, real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [heval]
    exact WeakDual.eval_continuous v
  have himg : toWeakSpace ℝ H '' closedBall (0 : H) C =
      Φ '' (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) C) := by
    ext w
    simp only [mem_image, mem_preimage, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H f), ?_, ?_⟩
      · change ‖InnerProductSpace.toDual ℝ H f‖ ≤ C
        rwa [LinearIsometryEquiv.norm_map]
      · simp [Φ]
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨(InnerProductSpace.toDual ℝ H).symm φ.toStrongDual,
        by rwa [LinearIsometryEquiv.norm_map], rfl⟩
  rw [himg]
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C).image hΦ_cont

/-- `weakPoissonSourceBall Ω C` is compact in the weak topology of $L^2(\Omega)$ (Banach–Alaoglu
transferred via the Riesz representation isomorphism `InnerProductSpace.toDual`). -/
theorem isCompact_weakPoissonSourceBall {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    IsCompact (weakPoissonSourceBall Ω C) := by
  rw [weakPoissonSourceBall_def, poissonSourceBall_def]
  exact isCompact_toWeakSpace_closedBall C

/-- `weakPoissonSourceBall Ω C` is metrizable in the weak topology because $L^2(\Omega)$ is
separable and $\mathcal{B}_C$ is weakly compact. -/
theorem metrizableSpace_weakPoissonSourceBall {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (C : ℝ) : MetrizableSpace (weakPoissonSourceBall Ω C) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hsep : IsSeparable (poissonSourceBall Ω C) := IsSeparable.of_separableSpace _
  rw [weakPoissonSourceBall_def]
  exact TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact hsep
    (weakPoissonSourceBall_def Ω C ▸ isCompact_weakPoissonSourceBall Ω C)

/-- A compact linear operator $T : E \to F$ between real normed spaces converts weak convergence of
any norm-bounded sequence in a closed ball into norm convergence in $F$. -/
private theorem tendsto_compactOperator_of_tendsto_toWeakSpace {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} (hT : IsCompactOperator T) {C : ℝ} {u : ℕ → E} {u₀ : E}
    (hu : ∀ n, u n ∈ closedBall (0 : E) C)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀))) :
    Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T u₀)) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨y, ψ, hψ, hTy⟩ := hT.exists_subseq_tendsto (u := fun k ↦ u (ns k))
    (fun k ↦ mem_closedBall_zero_iff.1 (hu (ns k)))
  have hw_sub : Tendsto (fun k ↦ toWeakSpace ℝ E (u (ns (ψ k)))) atTop (𝓝 (toWeakSpace ℝ E u₀)) :=
    hw.comp (hns.comp hψ.tendsto_atTop)
  have hy : y = T u₀ := by
    by_contra hne
    obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector'' ℝ (y - T u₀)
    have h1 := (ℓ.continuous.tendsto y).comp hTy
    let L : StrongDual ℝ E := ℓ.comp T
    have h2 : Tendsto (fun k ↦ ℓ (T (u (ns (ψ k))))) atTop (𝓝 (ℓ (T u₀))) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ E).flip L).tendsto
        (toWeakSpace ℝ E u₀)).comp hw_sub
    have hzero : ℓ (y - T u₀) = 0 := by
      rw [map_sub, tendsto_nhds_unique h1 h2, sub_self]
    rw [hℓ] at hzero
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp hzero))
  exact ⟨ψ, hy ▸ hTy⟩

private theorem continuousOn_compactOperator_weak {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : H →L[ℝ] F} (hT : IsCompactOperator T)
    (C : ℝ) :
    ContinuousOn (fun w ↦ T ((toWeakSpace ℝ H).symm w))
      (toWeakSpace ℝ H '' closedBall (0 : H) C) := by
  let S : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' closedBall (0 : H) C
  have hsep : IsSeparable (closedBall (0 : H) C) := IsSeparable.of_separableSpace _
  have : MetrizableSpace S :=
    TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact hsep
      (isCompact_toWeakSpace_closedBall C)
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun ws w₀ hws ↦ ?_
  have hu : ∀ n, (toWeakSpace ℝ H).symm (ws n).1 ∈ closedBall (0 : H) C := by
    intro n
    obtain ⟨f, hf, hfw⟩ := (ws n).2
    simpa [← hfw] using hf
  have hw : Tendsto (fun n ↦ toWeakSpace ℝ H ((toWeakSpace ℝ H).symm (ws n).1)) atTop
      (𝓝 (toWeakSpace ℝ H ((toWeakSpace ℝ H).symm w₀.1))) := by
    simpa only [Function.comp_def, LinearEquiv.apply_symm_apply] using
      (continuous_subtype_val.tendsto w₀).comp hws
  exact tendsto_compactOperator_of_tendsto_toWeakSpace hT hu hw

/-- Weak-to-uniform continuity of the continuous-state Poisson operator on the weakly compact
strategy ball `weakPoissonSourceBall Ω C` in dimensions $1 \le d \le 3$. -/
theorem continuousOn_poissonDirichletContOp_weak {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ℝ) :
    ContinuousOn
      (fun w ↦ poissonDirichletContOp hd hd3 hΩ
        ((toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).symm w))
      (weakPoissonSourceBall Ω C) := by
  have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isCompact_iff_compactSpace.1 hΩ.isCompact_closure
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  rw [weakPoissonSourceBall_def, poissonSourceBall_def]
  exact continuousOn_compactOperator_weak (isCompactOperator_poissonDirichletContOp hd hd3 hΩ) C

/-- Weak-to-norm continuity of the $L^2$ Poisson operator on `weakPoissonSourceBall Ω C` for any
bounded $C^{1,1}$ domain ($d \ge 1$). -/
theorem continuousOn_poissonDirichletL2Op_weak {d : ℕ} {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ℝ) :
    ContinuousOn
      (fun w ↦ poissonDirichletL2Op hΩ
        ((toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).symm w))
      (weakPoissonSourceBall Ω C) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  rw [weakPoissonSourceBall_def, poissonSourceBall_def]
  exact continuousOn_compactOperator_weak (isCompactOperator_poissonDirichletL2Op hΩ) C

/-- Pointwise-observation physical loss functional
$\mathcal{L}_{\mathrm{phy}}(f) := \frac{1}{M} \sum_{i=1}^M
\|((-\Delta)^{-1} f)(x_i) - u^\star_i\|^2$ for the homogeneous-Dirichlet Poisson ansatz in
dimensions $1 \le d \le 3$. -/
def poissonPhysicalLoss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, ‖poissonDirichletContOp hd hd3 hΩ f (xObs i) - uStar i‖ ^ 2

/-- Function-level unfolding of `poissonPhysicalLoss`. -/
theorem poissonPhysicalLoss_def {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) :
    poissonPhysicalLoss hd hd3 hΩ xObs uStar = fun f ↦
      (M : ℝ)⁻¹ * ∑ i : Fin M, ‖poissonDirichletContOp hd hd3 hΩ f (xObs i) - uStar i‖ ^ 2 := by
  rfl

/-- Evaluation of `poissonPhysicalLoss` on a source $f \in L^2(\Omega)$. -/
@[simp, grind =]
theorem poissonPhysicalLoss_apply {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    poissonPhysicalLoss hd hd3 hΩ xObs uStar f =
      (M : ℝ)⁻¹ * ∑ i : Fin M, ‖poissonDirichletContOp hd hd3 hΩ f (xObs i) - uStar i‖ ^ 2 := by
  rfl

/-- The Poisson physical loss takes nonnegative values everywhere on $L^2(\Omega)$. -/
theorem poissonPhysicalLoss_nonneg {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ poissonPhysicalLoss hd hd3 hΩ xObs uStar f := by
  rw [poissonPhysicalLoss_apply]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `poissonPhysicalLoss` equals `dataDiscrepancyError` indexed over `Fin M`. -/
theorem poissonPhysicalLoss_eq_dataDiscrepancyError {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    poissonPhysicalLoss hd hd3 hΩ xObs uStar f =
      dataDiscrepancyError id (fun i ↦ poissonDirichletContOp hd hd3 hΩ f (xObs i)) uStar := by
  rfl

/-- When observations arise from a target field $u^\star : \overline{\Omega} \to \mathbb{R}$,
`poissonPhysicalLoss` coincides with `dataDiscrepancyError xObs` of the continuous Poisson state. -/
theorem poissonPhysicalLoss_eq_dataDiscrepancyError_comp {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (uStar : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    poissonPhysicalLoss hd hd3 hΩ xObs (uStar ∘ xObs) f =
      dataDiscrepancyError xObs (poissonDirichletContOp hd hd3 hΩ f) uStar := by
  rfl

/-- Convexity of `poissonPhysicalLoss` over $L^2(\Omega)$: each term is the squared norm of an
affine functional of $f$. -/
theorem convexOn_poissonPhysicalLoss {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) :
    ConvexOn ℝ univ (poissonPhysicalLoss hd hd3 hΩ xObs uStar) := by
  refine ⟨convex_univ, fun f₁ _ f₂ _ a b ha hb hab ↦ ?_⟩
  simp only [poissonPhysicalLoss_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hrhs : a * ((M : ℝ)⁻¹ * ∑ i : Fin M,
        (poissonDirichletContOp hd hd3 hΩ f₁ (xObs i) - uStar i) ^ 2) +
      b * ((M : ℝ)⁻¹ * ∑ i : Fin M,
        (poissonDirichletContOp hd hd3 hΩ f₂ (xObs i) - uStar i) ^ 2) =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        (a * (poissonDirichletContOp hd hd3 hΩ f₁ (xObs i) - uStar i) ^ 2 +
          b * (poissonDirichletContOp hd hd3 hΩ f₂ (xObs i) - uStar i) ^ 2) := by
    rw [← mul_left_comm (M : ℝ)⁻¹ a, ← mul_left_comm (M : ℝ)⁻¹ b, ← mul_add,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.2 (Nat.cast_nonneg M))
  rw [map_add, map_smul, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
  let r₁ : ℝ := poissonDirichletContOp hd hd3 hΩ f₁ (xObs i) - uStar i
  let r₂ : ℝ := poissonDirichletContOp hd hd3 hΩ f₂ (xObs i) - uStar i
  have hlin : a * poissonDirichletContOp hd hd3 hΩ f₁ (xObs i) +
      b * poissonDirichletContOp hd hd3 hΩ f₂ (xObs i) - uStar i = a * r₁ + b * r₂ := by
    have hu : uStar i = (a + b) * uStar i := by rw [hab, one_mul]
    conv_lhs => rw [hu]
    dsimp [r₁, r₂]; ring
  rw [hlin]
  have hb_eq : b = 1 - a := by linarith
  have hdiff : a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2 = a * b * (r₁ - r₂) ^ 2 := by
    rw [hb_eq]; ring
  have hnonneg : 0 ≤ a * b * (r₁ - r₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- Weak continuity of `poissonPhysicalLoss` on the bounded source ball
`weakPoissonSourceBall Ω C` in dimensions $1 \le d \le 3$. -/
theorem continuousOn_poissonPhysicalLoss_weak {d M : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsC11Domain hd (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (xObs : Fin M → closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (uStar : Fin M → ℝ) (C : ℝ) :
    ContinuousOn
      (fun w ↦ poissonPhysicalLoss hd hd3 hΩ xObs uStar
        ((toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).symm w))
      (weakPoissonSourceBall Ω C) := by
  have hcont_op := continuousOn_poissonDirichletContOp_weak hd hd3 hΩ C
  have hsum : ∀ s : Finset (Fin M), ContinuousOn
      (fun w ↦ ∑ i ∈ s, ‖poissonDirichletContOp hd hd3 hΩ
        ((toWeakSpace ℝ _).symm w) (xObs i) - uStar i‖ ^ 2)
      (weakPoissonSourceBall Ω C) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert j s hj ih =>
      have hj_cont : ContinuousOn
          (fun w ↦ ‖poissonDirichletContOp hd hd3 hΩ
            ((toWeakSpace ℝ _).symm w) (xObs j) - uStar j‖ ^ 2)
          (weakPoissonSourceBall Ω C) :=
        ((((continuous_eval_const (xObs j)).comp_continuousOn hcont_op).sub
          continuousOn_const).norm).pow 2
      have hadd := continuous_add.comp_continuousOn (hj_cont.prodMk ih)
      exact hadd.congr fun w _ ↦ Finset.sum_insert hj
  have hmul :=
    ((continuous_const (y := (M : ℝ)⁻¹)).mul continuous_id).comp_continuousOn (hsum Finset.univ)
  exact hmul.congr fun w _ ↦ poissonPhysicalLoss_apply hd hd3 hΩ xObs uStar _

end StrategyBallAndPhysicalLoss

end

end Papers.arxiv_2509_14123
