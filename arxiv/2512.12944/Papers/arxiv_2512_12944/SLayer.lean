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

public import Papers.arxiv_2512_12944.QLayer

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# S-Layer: Self-Preservation, Intrinsic Metric, and Response Bounds (`arXiv:2512.12944v1`, §4)

Formalizes Sections 4.1, 4.2, and 4.4 of Kazuyuki Yoshida, *Intrinsic Geometry of Operational
Contexts: A Riemannian-Style Framework for Quantum Channels* (`arXiv:2512.12944v1`) (Section 4.3's
quantum relative-entropy Hessian and Kubo–Mori–Bogoliubov / SLD Fisher metrics live in
`QuantumFisher.lean`):

- **Self-preservation functionals and self-consistent charges** (`IsSelfConsistentCharges`,
  `isSelfConsistentCharges_fderiv_eq_zero`, `quadraticSelfPreservation`): local variational
  optimality `q⋆(C) ∈ argmin_{q(C)} F_C(q(C), {q⋆(C')}_{C' ~ C})`, first-order stationarity, and
  the quadratic model `\label{eq:quadratic-F}`.
- **Intrinsic NQS-metric** (`intrinsicMetric`, `intrinsicMetric_quadraticSelfPreservation`,
  `intrinsicMetric_quadraticSelfPreservation_isolated`): the Hessian matrix
  `g_{ab}(C) = ∂² F_C / ∂q_a ∂q_b |_{q = q⋆}` (`\label{eq:NQS-metric}`), which equals
  `(K_C)_{ab} + δ_{ab} ∑_{C' ≠ C} w_{CC'}` in general and reduces to Section 4.2's
  `g_{ab}(C) = (K_C)_{ab}` in the isolated case `w_{CC'} = 0` (see `README.md`
  `## Formalization Notes` #4 and `ErrataGeometry.lean`).
- **Basic response inequality** (`response_cost_bound_cartan`, `response_cost_bound`): combining
  the Q-layer Poisson sensitivity bound (`gap_sensitivity_bound`) with Cartan-charge spectral
  Lipschitz constants (`norm_cartanChargeVec_le`) and operator norms of the intrinsic metric `g(C)`
  to bound second-order self-preservation cost increases without free scalar hypotheses.

## Source correspondence

`Yoshida_geometry_2025-12-15.tex` (`arXiv:2512.12944v1`, Section 4):
- Definitions 4.1–4.3 (`\label{eq:quadratic-F}`): `IsSelfConsistentCharges`,
  `isSelfConsistentCharges_fderiv_eq_zero`, `quadraticSelfPreservation`.
- Definition 4.4 (`\label{eq:NQS-metric}`): `intrinsicMetric`,
  `intrinsicMetric_quadraticSelfPreservation`, `intrinsicMetric_quadraticSelfPreservation_isolated`.
- Section 4.4 (eq. (4.5)): `response_cost_bound_cartan`, `response_cost_bound`.
-/

public section

open scoped Matrix MatrixOrder ComplexOrder

namespace Papers.arxiv_2512_12944

/-! ### Definitions 4.2–4.4: Self-Consistency, Quadratic Functional, and Intrinsic Metric -/

section IntrinsicMetric

variable {C : Type*} [Fintype C] [DecidableEq C] {r : ℕ}

/-- A charge configuration `qStar : C → EuclideanSpace ℝ (Fin r)` is *self-consistent* for the
family of self-preservation functionals `F` (Definition 4.3) if each `qStar c` minimizes
`v ↦ F c (Function.update qStar c v)` at fixed neighbour charges. -/
def IsSelfConsistentCharges
    (F : C → (C → EuclideanSpace ℝ (Fin r)) → ℝ)
    (qStar : C → EuclideanSpace ℝ (Fin r)) : Prop :=
  ∀ c : C, ∀ v : EuclideanSpace ℝ (Fin r), F c qStar ≤ F c (Function.update qStar c v)

omit [Fintype C] in
theorem isSelfConsistentCharges_def
    (F : C → (C → EuclideanSpace ℝ (Fin r)) → ℝ)
    (qStar : C → EuclideanSpace ℝ (Fin r)) :
    IsSelfConsistentCharges F qStar =
      (∀ c : C, ∀ v : EuclideanSpace ℝ (Fin r), F c qStar ≤ F c (Function.update qStar c v)) := by
  rfl

omit [Fintype C] in
@[simp]
theorem isSelfConsistentCharges_iff
    {F : C → (C → EuclideanSpace ℝ (Fin r)) → ℝ}
    {qStar : C → EuclideanSpace ℝ (Fin r)} :
    IsSelfConsistentCharges F qStar ↔
      ∀ c : C, ∀ v : EuclideanSpace ℝ (Fin r), F c qStar ≤ F c (Function.update qStar c v) := by
  exact Iff.rfl

omit [Fintype C] in
/-- At a self-consistent configuration `qStar`, the local Fréchet derivative of
`v ↦ F c (Function.update qStar c v)` vanishes. -/
theorem isSelfConsistentCharges_fderiv_eq_zero
    {F : C → (C → EuclideanSpace ℝ (Fin r)) → ℝ}
    {qStar : C → EuclideanSpace ℝ (Fin r)}
    (hsc : IsSelfConsistentCharges F qStar) (c : C) :
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin r) ↦
      F c (Function.update qStar c v)) (qStar c) = 0 := by
  have hmin : IsLocalMin
      (fun v : EuclideanSpace ℝ (Fin r) ↦ F c (Function.update qStar c v)) (qStar c) := by
    refine Filter.Eventually.of_forall fun v ↦ ?_
    simpa [Function.update_eq_self] using hsc c v
  exact hmin.fderiv_eq_zero

/-- Quadratic self-preservation functional (`\label{eq:quadratic-F}`):
`F_C(q) = (1/2) (q(C) - q̄(C))ᵀ K_C (q(C) - q̄(C)) + (1/2) ∑_{C'} w_{CC'} ‖q(C) - q(C')‖²`. -/
noncomputable def quadraticSelfPreservation
    (G : ContextGraph C)
    (K : C → Matrix (Fin r) (Fin r) ℝ)
    (qBar : C → EuclideanSpace ℝ (Fin r))
    (c : C) (q : C → EuclideanSpace ℝ (Fin r)) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (q c - qBar c) (Matrix.toEuclideanLin (K c) (q c - qBar c)) +
    (1 / 2 : ℝ) * ∑ c' : C, G.weight c c' * ‖q c - q c'‖ ^ 2

omit [DecidableEq C] in
theorem quadraticSelfPreservation_def
    (G : ContextGraph C)
    (K : C → Matrix (Fin r) (Fin r) ℝ)
    (qBar : C → EuclideanSpace ℝ (Fin r))
    (c : C) (q : C → EuclideanSpace ℝ (Fin r)) :
    quadraticSelfPreservation G K qBar c q =
      (1 / 2 : ℝ) * inner ℝ (q c - qBar c) (Matrix.toEuclideanLin (K c) (q c - qBar c)) +
        (1 / 2 : ℝ) * ∑ c' : C, G.weight c c' * ‖q c - q c'‖ ^ 2 := by rfl

omit [Fintype C] in
/-- Non-vacuity witness: a non-zero uniform charge configuration `qStar c = (1, 0)` on a
2-context coupled graph is self-consistent for the quadratic self-preservation functional with
preferred charges `qBar = qStar` and identity stiffness `K_c = I₂`. -/
theorem isSelfConsistentCharges_witness :
    let G : ContextGraph (Fin 2) :=
      { graph := ⊤
        weight := fun u v ↦ if u ≠ v then 1 else 0
        weight_symm := fun u v ↦ by by_cases h : u = v <;> simp [h, eq_comm]
        weight_nonneg := fun u v ↦ by split_ifs <;> norm_num
        weight_eq_zero_of_not_adj := fun u v h ↦ by
          simp only [SimpleGraph.top_adj, not_not] at h
          simp [h] }
    let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let qStar : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    IsSelfConsistentCharges (quadraticSelfPreservation G K qStar) qStar ∧ qStar 0 ≠ 0 := by
  intro G K qStar
  refine ⟨fun c v ↦ ?_, ?_⟩
  · have hzero : quadraticSelfPreservation G K qStar c qStar = 0 := by
      dsimp only [qStar]
      simp [quadraticSelfPreservation_def]
    rw [hzero, quadraticSelfPreservation_def]
    have h1 : 0 ≤ (1 / 2 : ℝ) *
        inner ℝ (Function.update qStar c v c - qStar c)
          (Matrix.toEuclideanLin (K c) (Function.update qStar c v c - qStar c)) := by
      have hlin : Matrix.toEuclideanLin (K c) (Function.update qStar c v c - qStar c) =
          Function.update qStar c v c - qStar c := by
        ext i
        simp [K]
      rw [hlin]
      exact mul_nonneg (by norm_num) real_inner_self_nonneg
    have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ c' : Fin 2,
        G.weight c c' * ‖Function.update qStar c v c - Function.update qStar c v c'‖ ^ 2 := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun c' _ ↦ ?_)
      exact mul_nonneg (G.weight_nonneg c c') (sq_nonneg _)
    exact add_nonneg h1 h2
  · intro h0
    have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 :=
      congr_fun (congr_arg WithLp.ofLp h0) 0
    simp at h1

/-- Intrinsic NQS-metric (`\label{eq:NQS-metric}`, Definition 4.4): the symmetric Hessian matrix
`g_{ab}(C) = ∂² f / ∂q_a ∂q_b |_{q = q₀}` computed via iterated Fréchet derivatives along the
canonical basis of `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def intrinsicMetric
    (f : EuclideanSpace ℝ (Fin r) → ℝ) (q₀ : EuclideanSpace ℝ (Fin r)) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun a b ↦ fderiv ℝ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single b 1)) q₀
    (EuclideanSpace.single a 1)

theorem intrinsicMetric_apply
    (f : EuclideanSpace ℝ (Fin r) → ℝ) (q₀ : EuclideanSpace ℝ (Fin r)) (a b : Fin r) :
    intrinsicMetric f q₀ a b =
      fderiv ℝ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single b 1)) q₀
        (EuclideanSpace.single a 1) := by rfl

/-- First Fréchet derivative of the local quadratic self-preservation functional
`v ↦ F_c(Function.update qStar c v)` when `K c` is symmetric. -/
theorem hasFDerivAt_quadraticSelfPreservation_local
    (G : ContextGraph C)
    {K : C → Matrix (Fin r) (Fin r) ℝ} (hK : ∀ c : C, (K c).IsSymm)
    (qBar qStar : C → EuclideanSpace ℝ (Fin r)) (c : C) (v : EuclideanSpace ℝ (Fin r)) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin r) ↦
        quadraticSelfPreservation G K qBar c (Function.update qStar c x))
      ((innerSL ℝ (Matrix.toEuclideanLin (K c) (v - qBar c))) +
        ∑ c' ∈ Finset.univ.erase c, G.weight c c' • innerSL ℝ (v - qStar c'))
      v := by
  let A : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (Matrix.toEuclideanLin (K c)).toContinuousLinearMap
  have hAsymm : ∀ x y : EuclideanSpace ℝ (Fin r), inner ℝ x (A y) = inner ℝ (A x) y := by
    intro x y
    simp only [A, LinearMap.coe_toContinuousLinearMap', EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec]
    calc
      ∑ i : Fin r, (∑ j : Fin r, K c i j * y j) * x i
        = ∑ i : Fin r, ∑ j : Fin r, K c i j * (x i * y j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin r, ∑ i : Fin r, K c j i * (x i * y j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            have hij : K c i j = K c j i := congr_fun (congr_fun (hK c).eq j) i
            rw [hij]
      _ = ∑ j : Fin r, y j * ∑ i : Fin r, K c j i * x i := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hshift : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin r) ↦ x - qBar c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))) v :=
    (hasFDerivAt_id v).sub_const (qBar c)
  have hAshift : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin r) ↦ A (x - qBar c)) A v := by
    have hcomp := A.hasFDerivAt.comp v hshift
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have hquad_int : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin r) ↦
        (1 / 2 : ℝ) * inner ℝ (x - qBar c) (Matrix.toEuclideanLin (K c) (x - qBar c)))
      (innerSL ℝ (Matrix.toEuclideanLin (K c) (v - qBar c))) v := by
    have hinner := hshift.inner ℝ hAshift
    have hscaled := hinner.const_mul (1 / 2 : ℝ)
    suffices heq : innerSL ℝ (Matrix.toEuclideanLin (K c) (v - qBar c)) =
        (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (v - qBar c, A (v - qBar c))).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))).prod A)) by
      rwa [heq]
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, A, LinearMap.coe_toContinuousLinearMap']
    have hsym := hAsymm (v - qBar c) h
    simp only [A, LinearMap.coe_toContinuousLinearMap'] at hsym
    rw [hsym, real_inner_comm ((Matrix.toEuclideanLin (K c)) (v - qBar c)) h]
    ring
  have hneigh_eq :
      (fun x : EuclideanSpace ℝ (Fin r) ↦
        (1 / 2 : ℝ) * ∑ c' : C,
          G.weight c c' *
            ‖Function.update qStar c x c - Function.update qStar c x c'‖ ^ 2) =
      (fun x : EuclideanSpace ℝ (Fin r) ↦
        ∑ c' ∈ Finset.univ.erase c,
          (1 / 2 : ℝ) * G.weight c c' * ‖x - qStar c'‖ ^ 2) := by
    ext x
    rw [Finset.mul_sum]
    have hzero : G.weight c c *
        ‖Function.update qStar c x c - Function.update qStar c x c‖ ^ 2 = 0 := by simp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c), hzero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun c' hc' ↦ ?_
    have hne : c' ≠ c := (Finset.mem_erase.mp hc').1
    simp only [Function.update_self, Function.update_of_ne hne]
    ring
  have hquad_neigh : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin r) ↦
        (1 / 2 : ℝ) * ∑ c' : C,
          G.weight c c' *
            ‖Function.update qStar c x c - Function.update qStar c x c'‖ ^ 2)
      (∑ c' ∈ Finset.univ.erase c, G.weight c c' • innerSL ℝ (v - qStar c')) v := by
    rw [hneigh_eq]
    have hterm : ∀ c' ∈ Finset.univ.erase c,
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin r) ↦
          (1 / 2 : ℝ) * G.weight c c' * ‖x - qStar c'‖ ^ 2)
          (G.weight c c' • innerSL ℝ (v - qStar c')) v := by
      intro c' _
      have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin r) ↦ x - qStar c')
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))) v :=
        (hasFDerivAt_id v).sub_const (qStar c')
      have hnorm2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin r) ↦ ‖x - qStar c'‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ (v - qStar c')) v := by
        have h1 := hs.inner ℝ hs
        simp_rw [real_inner_self_eq_norm_sq] at h1
        convert h1 using 1
        ext h
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.id_apply,
          innerSL_apply_apply, smul_eq_mul, real_inner_comm]
        ring
      have hmul := hnorm2.const_mul ((1 / 2 : ℝ) * G.weight c c')
      convert hmul using 1
      ext h
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    convert HasFDerivAt.sum hterm using 1
    ext x
    simp
  have hfun_eq :
      (fun x : EuclideanSpace ℝ (Fin r) ↦
        quadraticSelfPreservation G K qBar c (Function.update qStar c x)) =
      (fun x : EuclideanSpace ℝ (Fin r) ↦
        (1 / 2 : ℝ) * inner ℝ (x - qBar c) (Matrix.toEuclideanLin (K c) (x - qBar c)) +
          (1 / 2 : ℝ) * ∑ c' : C,
            G.weight c c' *
              ‖Function.update qStar c x c - Function.update qStar c x c'‖ ^ 2) := by
    ext x
    simp [quadraticSelfPreservation_def, Function.update_self]
  rw [hfun_eq]
  exact hquad_int.add hquad_neigh

/-- **Intrinsic metric of the quadratic self-preservation functional**:
`g_{ab}(C) = (K_C)_{ab} + δ_{ab} ∑_{C' ≠ C} w_{CC'}`. Section 4.2's formula
`g_{ab}(C) = (K_C)_{ab}` holds in the isolated case `w_{CC'} = 0`
(`intrinsicMetric_quadraticSelfPreservation_isolated`), whereas nonzero neighbour couplings add
the isotropic diagonal shift `δ_{ab} ∑_{C' ≠ C} w_{CC'}` (see `README.md`
`## Formalization Notes` #4 and `ErrataGeometry.lean`). -/
theorem intrinsicMetric_quadraticSelfPreservation
    (G : ContextGraph C)
    {K : C → Matrix (Fin r) (Fin r) ℝ} (hK : ∀ c : C, (K c).IsSymm)
    (qBar qStar : C → EuclideanSpace ℝ (Fin r)) (c : C)
    (q₀ : EuclideanSpace ℝ (Fin r)) (a b : Fin r) :
    intrinsicMetric
      (fun x : EuclideanSpace ℝ (Fin r) ↦
        quadraticSelfPreservation G K qBar c (Function.update qStar c x))
      q₀ a b =
      K c a b + if a = b then ∑ c' ∈ Finset.univ.erase c, G.weight c c' else 0 := by
  have hfderiv1 :
      (fun x : EuclideanSpace ℝ (Fin r) ↦
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin r) ↦
          quadraticSelfPreservation G K qBar c (Function.update qStar c y)) x
          (EuclideanSpace.single b 1)) =
      (fun x : EuclideanSpace ℝ (Fin r) ↦
        inner ℝ (Matrix.toEuclideanLin (K c) (x - qBar c)) (EuclideanSpace.single b 1) +
          ∑ c' ∈ Finset.univ.erase c,
            G.weight c c' * inner ℝ (x - qStar c') (EuclideanSpace.single b 1)) := by
    ext x
    rw [(hasFDerivAt_quadraticSelfPreservation_local G hK qBar qStar c x).fderiv]
    simp only [add_apply, sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_sub_left, mul_sub, Finset.sum_sub_distrib]
  let L : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.single b 1)).comp
      (Matrix.toEuclideanLin (K c)).toContinuousLinearMap +
    ∑ c' ∈ Finset.univ.erase c, G.weight c c' • innerSL ℝ (EuclideanSpace.single b 1)
  have hderiv2 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin r) ↦
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin r) ↦
          quadraticSelfPreservation G K qBar c (Function.update qStar c y)) x
          (EuclideanSpace.single b 1))
      L q₀ := by
    rw [hfderiv1]
    have h1 : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin r) ↦
          inner ℝ (Matrix.toEuclideanLin (K c) (x - qBar c)) (EuclideanSpace.single b 1))
        ((innerSL ℝ (EuclideanSpace.single b 1)).comp
          (Matrix.toEuclideanLin (K c)).toContinuousLinearMap) q₀ := by
      have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin r) ↦ x - qBar c)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))) q₀ :=
        (hasFDerivAt_id q₀).sub_const (qBar c)
      have hA : HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin r) ↦ Matrix.toEuclideanLin (K c) (x - qBar c))
          (Matrix.toEuclideanLin (K c)).toContinuousLinearMap q₀ := by
        have hcomp := (Matrix.toEuclideanLin (K c)).toContinuousLinearMap.hasFDerivAt.comp q₀ hs
        rw [ContinuousLinearMap.comp_id] at hcomp
        exact hcomp
      have hi := (innerSL ℝ (EuclideanSpace.single b 1)).hasFDerivAt.comp q₀ hA
      convert hi using 1
      ext h
      simp [real_inner_comm]
    have h2 : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin r) ↦
          ∑ c' ∈ Finset.univ.erase c,
            G.weight c c' * inner ℝ (x - qStar c') (EuclideanSpace.single b 1))
        (∑ c' ∈ Finset.univ.erase c,
          G.weight c c' • innerSL ℝ (EuclideanSpace.single b 1)) q₀ := by
      have hterm : ∀ c' ∈ Finset.univ.erase c,
          HasFDerivAt (fun x : EuclideanSpace ℝ (Fin r) ↦
            G.weight c c' * inner ℝ (x - qStar c') (EuclideanSpace.single b 1))
            (G.weight c c' • innerSL ℝ (EuclideanSpace.single b 1)) q₀ := by
        intro c' _
        have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin r) ↦ x - qStar c')
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))) q₀ :=
          (hasFDerivAt_id q₀).sub_const (qStar c')
        have hi : HasFDerivAt (fun x ↦ inner ℝ (EuclideanSpace.single b 1) (x - qStar c'))
            (innerSL ℝ (EuclideanSpace.single b 1)) q₀ := by
          have hcomp := (innerSL ℝ (EuclideanSpace.single b 1)).hasFDerivAt.comp q₀ hs
          rw [ContinuousLinearMap.comp_id] at hcomp
          exact hcomp
        have hmul := hi.const_mul (G.weight c c')
        convert hmul using 1
        ext h
        simp [real_inner_comm]
      convert HasFDerivAt.sum hterm using 1
      ext x
      simp
    exact h1.add h2
  rw [intrinsicMetric_apply, hderiv2.fderiv]
  simp only [L, add_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply, smul_eq_mul]
  have hterm1 :
      inner ℝ (EuclideanSpace.single b (1 : ℝ))
          (Matrix.toEuclideanLin (K c) (EuclideanSpace.single a (1 : ℝ))) =
        K c a b := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.toLpLin_apply, Matrix.mulVec, PiLp.single_apply]
    rw [Finset.sum_eq_single b]
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (congr_fun (congr_fun (hK c).eq b) a).symm
    · intro i _ hib; simp [hib]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hterm2 :
      inner ℝ (EuclideanSpace.single b (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ)) =
        if a = b then (1 : ℝ) else 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      PiLp.single_apply, eq_comm]
    rw [Finset.sum_eq_single b]
    · simp
    · intro i _ hib; simp [hib.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hterm1, hterm2, ← Finset.sum_mul]
  split_ifs <;> ring

/-- Isolated-context specialization (`w_{CC'} = 0`, §4.2): `g_{ab}(C) = (K_C)_{ab}`. -/
theorem intrinsicMetric_quadraticSelfPreservation_isolated
    (G : ContextGraph C) (hiso : ∀ c c' : C, G.weight c c' = 0)
    {K : C → Matrix (Fin r) (Fin r) ℝ} (hK : ∀ c : C, (K c).IsSymm)
    (qBar qStar : C → EuclideanSpace ℝ (Fin r)) (c : C)
    (q₀ : EuclideanSpace ℝ (Fin r)) :
    intrinsicMetric
      (fun x : EuclideanSpace ℝ (Fin r) ↦
        quadraticSelfPreservation G K qBar c (Function.update qStar c x))
      q₀ = K c := by
  ext a b
  rw [intrinsicMetric_quadraticSelfPreservation G hK qBar qStar c q₀ a b]
  simp [hiso]

end IntrinsicMetric

/-! ### Section 4.4: Basic Response Inequality -/

section ResponseInequality

variable {n : Type*} [Fintype n] {r : ℕ}

/-- **Basic response inequality for Cartan charges** (Section 4.4, eq. (4.5)):
combining the Q-layer Poisson sensitivity bound (`gap_sensitivity_bound`) with the exact
spectral Lipschitz bound `‖q(δρ)‖ ≤ √(∑_a ‖H_a‖_{op}²) ‖δρ‖₁` (`norm_cartanChargeVec_le`) and
operator norm of the intrinsic metric `g(C)` yields a second-order self-preservation cost bound
with all constants computed directly from the Cartan generators `H` and metric `gC`. -/
theorem response_cost_bound_cartan [DecidableEq n] (S : NQSChannelSemigroup n)
    {g M : ℝ} (hg : 0 < g) (hM : 0 ≤ M)
    (hgap : ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → ∀ t ≥ (0 : ℝ),
      (S.channel t ρ - S.stationaryState).traceNorm ≤
        M * Real.exp (-g * t) * (ρ - S.stationaryState).traceNorm)
    {δL : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δρ : Matrix n n ℂ}
    (hpoisson : IsPoissonPair S.generator S.stationaryState δL δρ)
    (H : Fin r → Matrix n n ℂ)
    (gC : Matrix (Fin r) (Fin r) ℝ) :
    open scoped Matrix.Norms.L2Operator in
    let δq : EuclideanSpace ℝ (Fin r) := cartanChargeVec H δρ
    let L_H : ℝ := Real.sqrt (∑ a : Fin r, ‖H a‖ ^ 2)
    let Λ_g : ℝ := ‖(Matrix.toEuclideanLin gC).toContinuousLinearMap‖
    (1 / 2 : ℝ) * |inner ℝ δq (Matrix.toEuclideanLin gC δq)| ≤
      (Λ_g * L_H ^ 2 / (2 * g ^ 2)) * (M * (δL S.stationaryState).traceNorm) ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  intro δq L_H Λ_g
  have hsens := gap_sensitivity_bound S hg hM hgap hpoisson
  have hq_lip : ‖δq‖ ≤ L_H * δρ.traceNorm :=
    norm_cartanChargeVec_le H (isPoissonPair_iff.mp hpoisson).2.2
  have hL_nonneg : 0 ≤ L_H := Real.sqrt_nonneg _
  have hΛ_nonneg : 0 ≤ Λ_g := norm_nonneg _
  have hq_le : ‖δq‖ ≤ L_H * ((M / g) * (δL S.stationaryState).traceNorm) :=
    hq_lip.trans (mul_le_mul_of_nonneg_left hsens hL_nonneg)
  have hq_sq : ‖δq‖ ^ 2 ≤ (L_H * ((M / g) * (δL S.stationaryState).traceNorm)) ^ 2 := by
    have hnonneg_rhs : 0 ≤ L_H * ((M / g) * (δL S.stationaryState).traceNorm) :=
      mul_nonneg hL_nonneg (mul_nonneg (div_nonneg hM hg.le) (Matrix.traceNorm_nonneg _))
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg_rhs]
      exact hq_le)
  have hgC_bound : |inner ℝ δq (Matrix.toEuclideanLin gC δq)| ≤ Λ_g * ‖δq‖ ^ 2 := by
    calc
      |inner ℝ δq (Matrix.toEuclideanLin gC δq)|
        = ‖inner ℝ δq (Matrix.toEuclideanLin gC δq)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖δq‖ * ‖(Matrix.toEuclideanLin gC).toContinuousLinearMap δq‖ := norm_inner_le_norm _ _
      _ ≤ ‖δq‖ * (Λ_g * ‖δq‖) :=
          mul_le_mul_of_nonneg_left
            ((Matrix.toEuclideanLin gC).toContinuousLinearMap.le_opNorm δq) (norm_nonneg _)
      _ = Λ_g * ‖δq‖ ^ 2 := by ring
  have hquad : |inner ℝ δq (Matrix.toEuclideanLin gC δq)| ≤
      Λ_g * (L_H * ((M / g) * (δL S.stationaryState).traceNorm)) ^ 2 :=
    hgC_bound.trans (mul_le_mul_of_nonneg_left hq_sq hΛ_nonneg)
  calc
    (1 / 2 : ℝ) * |inner ℝ δq (Matrix.toEuclideanLin gC δq)|
      ≤ (1 / 2 : ℝ) * (Λ_g * (L_H * ((M / g) * (δL S.stationaryState).traceNorm)) ^ 2) :=
        mul_le_mul_of_nonneg_left hquad (by norm_num)
    _ = (Λ_g * L_H ^ 2 / (2 * g ^ 2)) * (M * (δL S.stationaryState).traceNorm) ^ 2 := by
        field_simp [hg.ne']

/-- **General Lipschitz response inequality** (Section 4.4, eq. (4.5)): for any charge map
`q : Matrix n n ℂ → EuclideanSpace ℝ (Fin r)` Lipschitz with respect to `Matrix.traceNorm`
(`∀ A B, ‖q A - q B‖ ≤ K * (A - B).traceNorm`) and intrinsic metric `gC`, the second-order
self-preservation cost of a Poisson perturbation satisfies
`(1/2) |⟨δq, g(C) δq⟩| ≤ (‖g(C)‖ K² / (2 g²)) (M ‖δL(ρ₀)‖₁)²`. -/
theorem response_cost_bound (S : NQSChannelSemigroup n)
    {g M : ℝ} (hg : 0 < g) (hM : 0 ≤ M)
    (hgap : ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → ∀ t ≥ (0 : ℝ),
      (S.channel t ρ - S.stationaryState).traceNorm ≤
        M * Real.exp (-g * t) * (ρ - S.stationaryState).traceNorm)
    {δL : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δρ : Matrix n n ℂ}
    (hpoisson : IsPoissonPair S.generator S.stationaryState δL δρ)
    (q : Matrix n n ℂ → EuclideanSpace ℝ (Fin r)) (K : NNReal)
    (hq_lip : ∀ A B : Matrix n n ℂ, ‖q A - q B‖ ≤ (K : ℝ) * (A - B).traceNorm)
    (gC : Matrix (Fin r) (Fin r) ℝ) :
    let δq : EuclideanSpace ℝ (Fin r) := q (S.stationaryState + δρ) - q S.stationaryState
    let Λ_g : ℝ := ‖(Matrix.toEuclideanLin gC).toContinuousLinearMap‖
    (1 / 2 : ℝ) * |inner ℝ δq (Matrix.toEuclideanLin gC δq)| ≤
      (Λ_g * (K : ℝ) ^ 2 / (2 * g ^ 2)) * (M * (δL S.stationaryState).traceNorm) ^ 2 := by
  intro δq Λ_g
  have hsens := gap_sensitivity_bound S hg hM hgap hpoisson
  have hq_delta : ‖δq‖ ≤ (K : ℝ) * δρ.traceNorm := by
    have h := hq_lip (S.stationaryState + δρ) S.stationaryState
    simpa [δq] using h
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have hΛ_nonneg : 0 ≤ Λ_g := norm_nonneg _
  have hq_le : ‖δq‖ ≤ (K : ℝ) * ((M / g) * (δL S.stationaryState).traceNorm) :=
    hq_delta.trans (mul_le_mul_of_nonneg_left hsens hK_nonneg)
  have hq_sq : ‖δq‖ ^ 2 ≤ ((K : ℝ) * ((M / g) * (δL S.stationaryState).traceNorm)) ^ 2 := by
    have hnonneg_rhs : 0 ≤ (K : ℝ) * ((M / g) * (δL S.stationaryState).traceNorm) :=
      mul_nonneg hK_nonneg (mul_nonneg (div_nonneg hM hg.le) (Matrix.traceNorm_nonneg _))
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg_rhs]
      exact hq_le)
  have hgC_bound : |inner ℝ δq (Matrix.toEuclideanLin gC δq)| ≤ Λ_g * ‖δq‖ ^ 2 := by
    calc
      |inner ℝ δq (Matrix.toEuclideanLin gC δq)|
        = ‖inner ℝ δq (Matrix.toEuclideanLin gC δq)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖δq‖ * ‖(Matrix.toEuclideanLin gC).toContinuousLinearMap δq‖ := norm_inner_le_norm _ _
      _ ≤ ‖δq‖ * (Λ_g * ‖δq‖) :=
          mul_le_mul_of_nonneg_left
            ((Matrix.toEuclideanLin gC).toContinuousLinearMap.le_opNorm δq) (norm_nonneg _)
      _ = Λ_g * ‖δq‖ ^ 2 := by ring
  have hquad : |inner ℝ δq (Matrix.toEuclideanLin gC δq)| ≤
      Λ_g * ((K : ℝ) * ((M / g) * (δL S.stationaryState).traceNorm)) ^ 2 :=
    hgC_bound.trans (mul_le_mul_of_nonneg_left hq_sq hΛ_nonneg)
  calc
    (1 / 2 : ℝ) * |inner ℝ δq (Matrix.toEuclideanLin gC δq)|
      ≤ (1 / 2 : ℝ) * (Λ_g * ((K : ℝ) * ((M / g) * (δL S.stationaryState).traceNorm)) ^ 2) :=
        mul_le_mul_of_nonneg_left hquad (by norm_num)
    _ = (Λ_g * (K : ℝ) ^ 2 / (2 * g ^ 2)) * (M * (δL S.stationaryState).traceNorm) ^ 2 := by
        field_simp [hg.ne']

end ResponseInequality

end Papers.arxiv_2512_12944
