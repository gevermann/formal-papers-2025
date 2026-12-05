module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Adaptive
   quantum phase estimation can be better than non-adaptive", arXiv:2511.05372,
   https://arxiv.org/abs/2511.05372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05372.AngleBounds
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2

/-!
# Principle of Deferred Measurement and Adaptive Protocol Lower Bounds

This module formalizes the Principle of Deferred Measurement (Section 1.1) and deduces the
adaptive query lower bound for general `AdaptiveProtocol`s allowing intermediate Kraus
measurements and classical branching:

- `AdaptiveProtocol.exists_equivalent_circuit`: every `AdaptiveProtocol F W N` started from a
  normalized state `ψ₀` is simulated with identical outcome probabilities for every `φ : ℝ` by
  a coherent `AdaptiveCircuit F N W'` using the same number `N` of controlled-`U_φ` queries.
- `adaptive_protocol_lower_bound`: every `AdaptiveProtocol F W N` achieving worst-case error
  `κ ∈ [0, 1/2]` satisfies `1/2 - (2/π) arcsin √κ ≤ N · circDist φ₁ φ₂`.
- `adaptive_generalPhase_lower_bound`: specialized to `F_ℓ = generalPhaseSet ℓ k`, yielding
  `(1/2 - (2/π) arcsin √κ) · 2^k ≤ N`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_05372

open scoped Matrix ComplexOrder Kronecker BigOperators
open Cslib.Quantum

universe u

private def assocAncEquiv (W : Type u) (Anc : Type u) :
    ((Bool × Bool) × W) × Anc ≃ (Bool × Bool) × (W × Anc) :=
  Equiv.prodAssoc (Bool × Bool) W Anc

private noncomputable def unitaryOfOrthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (b j).ofLp i

private theorem unitaryOfOrthonormalBasis_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    unitaryOfOrthonormalBasis b ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unitaryOfOrthonormalBasis,
    Matrix.of_apply, Matrix.one_apply]
  have hinner : ∑ i : ι, star ((b j₁).ofLp i) * (b j₂).ofLp i = inner ℂ (b j₁) (b j₂) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner, orthonormal_iff_ite.mp b.orthonormal j₁ j₂]

private theorem applyMatrix_unitaryOfOrthonormalBasis_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (j : ι) :
    applyMatrix (unitaryOfOrthonormalBasis b) (ket j) = b j := by
  ext i
  simp only [applyMatrix_apply, Matrix.mulVec, dotProduct, unitaryOfOrthonormalBasis,
    Matrix.of_apply, ket_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Coherent simulation with ancilla type `Anc` as an explicit parameter (avoiding instance
diamonds). -/
private structure CoherentSimulation (F : Finset ℝ) (W : Type u) [Fintype W] [DecidableEq W]
    (N : ℕ) (Anc : Type u) [Fintype Anc] [DecidableEq Anc] where
  a₀ : Anc
  initUnitary : Matrix ((Bool × Bool) × (W × Anc)) ((Bool × Bool) × (W × Anc)) ℂ
  initUnitary_mem : initUnitary ∈ Matrix.unitaryGroup ((Bool × Bool) × (W × Anc)) ℂ
  stepUnitary : Fin N → Matrix ((Bool × Bool) × (W × Anc)) ((Bool × Bool) × (W × Anc)) ℂ
  stepUnitary_mem : ∀ t, stepUnitary t ∈ Matrix.unitaryGroup ((Bool × Bool) × (W × Anc)) ℂ
  measurement : POVM F ((Bool × Bool) × (W × Anc))

private noncomputable def embedWithAnc {W Anc : Type u} [DecidableEq Anc]
    (ψ : EuclideanSpace ℂ ((Bool × Bool) × W)) (a : Anc) :
    EuclideanSpace ℂ ((Bool × Bool) × (W × Anc)) :=
  WithLp.toLp 2 fun p ↦ if p.2.2 = a then ψ.ofLp (p.1, p.2.1) else 0

private theorem norm_embedWithAnc {W Anc : Type u} [Fintype W] [Fintype Anc] [DecidableEq Anc]
    (ψ : EuclideanSpace ℂ ((Bool × Bool) × W)) (a : Anc) :
    ‖embedWithAnc ψ a‖ = ‖ψ‖ := by
  have hsq : ‖embedWithAnc ψ a‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    conv_lhs =>
      rw [Fintype.sum_prod_type]
      arg 2; ext ab
      rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [embedWithAnc]
    · intro b _ hb; simp [embedWithAnc, hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  nlinarith [norm_nonneg (embedWithAnc ψ a), norm_nonneg ψ]

private noncomputable def CoherentSimulation.runState {F : Finset ℝ} {W Anc : Type u}
    [Fintype W] [DecidableEq W] [Fintype Anc] [DecidableEq Anc] {N : ℕ}
    (S : CoherentSimulation F W N Anc) (φ : ℝ)
    (ψ : EuclideanSpace ℂ ((Bool × Bool) × W)) :
    (t : ℕ) → t ≤ N → EuclideanSpace ℂ ((Bool × Bool) × (W × Anc))
  | 0, _ => applyMatrix S.initUnitary (embedWithAnc ψ S.a₀)
  | t + 1, ht =>
      applyMatrix (S.stepUnitary ⟨t, ht⟩)
        (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix (W × Anc) (W × Anc) ℂ))
          (S.runState φ ψ t (Nat.le_of_succ_le ht)))

private theorem CoherentSimulation.runState_of_init {F : Finset ℝ} {W Anc : Type u}
    [Fintype W] [DecidableEq W] [Fintype Anc] [DecidableEq Anc] {N : ℕ}
    (S : CoherentSimulation F W N Anc) (φ : ℝ)
    (ψ : EuclideanSpace ℂ ((Bool × Bool) × W)) (hψ : ‖ψ‖ = 1) :
    let C : AdaptiveCircuit F N (W × Anc) :=
      { initState := applyMatrix S.initUnitary (embedWithAnc ψ S.a₀)
        norm_initState := by
          rw [norm_applyMatrix_of_mem_unitaryGroup S.initUnitary_mem, norm_embedWithAnc, hψ]
        stepUnitary := S.stepUnitary
        stepUnitary_mem := S.stepUnitary_mem
        measurement := S.measurement }
    ∀ (t : ℕ) (ht : t ≤ N), C.stateAt φ t ht = S.runState φ ψ t ht := by
  intro C t
  induction t with
  | zero => intro _; rw [AdaptiveCircuit.stateAt_zero]; rfl
  | succ t ih =>
    intro ht
    rw [AdaptiveCircuit.stateAt_succ]
    simp only [CoherentSimulation.runState]
    rw [ih (Nat.le_of_succ_le ht)]

private def reindexMatrix {ι κ : Type*} (e : ι ≃ κ) (M : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  M.submatrix e.symm e.symm

private theorem reindexMatrix_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    reindexMatrix e U ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
  ext x y
  simp only [reindexMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.one_apply]
  rw [← Equiv.sum_comp e]
  have h := congr_fun (congr_fun hU (e.symm x)) (e.symm y)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  convert h using 1
  · refine Finset.sum_congr rfl fun i _ ↦ by simp
  · by_cases hxy : x = y
    · subst hxy; simp
    · have : e.symm x ≠ e.symm y := fun h' ↦ hxy (e.symm.injective h')
      simp [hxy, this]

private theorem applyMatrix_reindexMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    applyMatrix (reindexMatrix e M) (WithLp.toLp 2 (ψ.ofLp ∘ e.symm)) =
      WithLp.toLp 2 ((applyMatrix M ψ).ofLp ∘ e.symm) := by
  ext k
  simp only [applyMatrix_apply, Function.comp_apply, Matrix.mulVec, dotProduct, reindexMatrix,
    Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ by simp

private def swapQueryAncPerm (W Anc : Type u) :
    Equiv.Perm ((Bool × Bool) × (W × (Anc × (Bool × Bool)))) where
  toFun p := (p.2.2.2, (p.2.1, (p.2.2.1, p.1)))
  invFun p := (p.2.2.2, (p.2.1, (p.2.2.1, p.1)))
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def swapQueryAncGate (W Anc : Type u) [DecidableEq W] [DecidableEq Anc] :
    Matrix ((Bool × Bool) × (W × (Anc × (Bool × Bool))))
      ((Bool × Bool) × (W × (Anc × (Bool × Bool)))) ℂ :=
  Matrix.of fun p q ↦ if swapQueryAncPerm W Anc p = q then 1 else 0

private theorem swapQueryAncGate_mem {W Anc : Type u} [Fintype W] [DecidableEq W]
    [Fintype Anc] [DecidableEq Anc] :
    swapQueryAncGate W Anc ∈
      Matrix.unitaryGroup ((Bool × Bool) × (W × (Anc × (Bool × Bool)))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q
  simp only [swapQueryAncGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ((swapQueryAncPerm W Anc).symm p)]
  · simp
  · intro r _ hr
    have hne : swapQueryAncPerm W Anc r ≠ p := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def blockDiagMatrix {W A : Type u} [DecidableEq A]
    (B : A → Type u)
    (M : ∀ a : A, Matrix ((Bool × Bool) × (W × B a)) ((Bool × Bool) × (W × B a)) ℂ) :
    Matrix ((Bool × Bool) × (W × Σ a : A, B a)) ((Bool × Bool) × (W × Σ a : A, B a)) ℂ :=
  Matrix.of fun p q ↦
    if h : p.2.2.1 = q.2.2.1 then
      M p.2.2.1 (p.1, (p.2.1, p.2.2.2)) (q.1, (q.2.1, h ▸ q.2.2.2))
    else 0

private theorem blockDiagMatrix_mem_unitaryGroup {W A : Type u} [Fintype W] [DecidableEq W]
    [Fintype A] [DecidableEq A] (B : A → Type u)
    [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    (U : ∀ a : A, Matrix ((Bool × Bool) × (W × B a)) ((Bool × Bool) × (W × B a)) ℂ)
    (hU : ∀ a, U a ∈ Matrix.unitaryGroup ((Bool × Bool) × (W × B a)) ℂ) :
    blockDiagMatrix B U ∈ Matrix.unitaryGroup ((Bool × Bool) × (W × Σ a : A, B a)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨ab₁, ⟨w₁, ⟨a₁, b₁⟩⟩⟩ ⟨ab₂, ⟨w₂, ⟨a₂, b₂⟩⟩⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockDiagMatrix, Matrix.of_apply,
    Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    have h1 : ∀ r : (Bool × Bool) × (W × Σ a : A, B a),
        star (if h : r.2.2.1 = a₁ then
            U r.2.2.1 (r.1, (r.2.1, r.2.2.2)) (ab₁, (w₁, h ▸ b₁)) else 0) *
          (if h : r.2.2.1 = a₁ then
            U r.2.2.1 (r.1, (r.2.1, r.2.2.2)) (ab₂, (w₂, h ▸ b₂)) else 0) =
        if h : r.2.2.1 = a₁ then
          star (U a₁ (r.1, (r.2.1, h ▸ r.2.2.2)) (ab₁, (w₁, b₁))) *
            U a₁ (r.1, (r.2.1, h ▸ r.2.2.2)) (ab₂, (w₂, b₂))
        else 0 := by
      rintro ⟨abr, ⟨wr, ⟨ar, br⟩⟩⟩
      by_cases har : ar = a₁
      · subst har; simp
      · simp [har]
    simp_rw [h1]
    rw [Fintype.sum_prod_type]
    conv_lhs => arg 2; ext abr; rw [Fintype.sum_prod_type]
    conv_lhs => arg 2; ext abr; arg 2; ext wr; rw [Fintype.sum_sigma]
    have hcollapse : ∀ abr wr,
        (∑ a : A, ∑ br : B a,
          if h : a = a₁ then
            star (U a₁ (abr, (wr, h ▸ br)) (ab₁, (w₁, b₁))) *
              U a₁ (abr, (wr, h ▸ br)) (ab₂, (w₂, b₂))
          else 0) =
        ∑ br : B a₁, star (U a₁ (abr, (wr, br)) (ab₁, (w₁, b₁))) *
          U a₁ (abr, (wr, br)) (ab₂, (w₂, b₂)) := by
      intro abr wr
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    simp_rw [hcollapse]
    have hUa := Matrix.mem_unitaryGroup_iff'.mp (hU a₁)
    rw [Matrix.star_eq_conjTranspose] at hUa
    have hentry := congr_fun (congr_fun hUa (ab₁, (w₁, b₁))) (ab₂, (w₂, b₂))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hentry
    rw [Fintype.sum_prod_type] at hentry
    conv_lhs at hentry => arg 2; ext abr; rw [Fintype.sum_prod_type]
    rw [hentry]
    by_cases h : (ab₁, (w₁, b₁)) = (ab₂, (w₂, b₂))
    · rcases Prod.mk.inj h with ⟨rfl, hw⟩
      rcases Prod.mk.inj hw with ⟨rfl, rfl⟩
      simp
    · have h' : (ab₁, (w₁, (⟨a₁, b₁⟩ : Σ a : A, B a))) ≠ (ab₂, (w₂, ⟨a₁, b₂⟩)) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨rfl, hw⟩
        rcases Prod.mk.inj hw with ⟨rfl, hsig⟩
        exact h (by rw [Sigma.mk.inj_iff] at hsig; cases eq_of_heq hsig.2; rfl)
      simp [h, h']
  · have hne : (ab₁, (w₁, (⟨a₁, b₁⟩ : Σ a : A, B a))) ≠ (ab₂, (w₂, ⟨a₂, b₂⟩)) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨_, hw⟩
      rcases Prod.mk.inj hw with ⟨_, hsig⟩
      exact ha (congr_arg Sigma.fst hsig)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr1 : r.2.2.1 = a₁
    · simp [hr1, ha]
    · simp [hr1]

private noncomputable def blockDiagPOVM {F : Finset ℝ} {W A : Type u} [Fintype W] [DecidableEq W]
    [Fintype A] [DecidableEq A] (B : A → Type u)
    [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    (M : ∀ a : A, POVM F ((Bool × Bool) × (W × B a))) :
    POVM F ((Bool × Bool) × (W × Σ a : A, B a)) where
  effect f := blockDiagMatrix B (fun a ↦ (M a).effect f)
  posSemidef f := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext ⟨ab₁, ⟨w₁, ⟨a₁, b₁⟩⟩⟩ ⟨ab₂, ⟨w₂, ⟨a₂, b₂⟩⟩⟩
      simp only [Matrix.conjTranspose_apply, blockDiagMatrix, Matrix.of_apply]
      by_cases ha : a₁ = a₂
      · subst ha
        simp only [↓reduceDIte]
        have hH := ((M a₁).posSemidef f).isHermitian
        have hentry := congr_fun (congr_fun hH.eq (ab₁, (w₁, b₁))) (ab₂, (w₂, b₂))
        simpa [Matrix.conjTranspose_apply] using hentry
      · have ha' : a₂ ≠ a₁ := Ne.symm ha
        simp [ha, ha']
    · intro x
      have hsplit : star x ⬝ᵥ (blockDiagMatrix B (fun a ↦ (M a).effect f) *ᵥ x) =
          ∑ a : A, star (fun p : (Bool × Bool) × (W × B a) ↦ x (p.1, (p.2.1, ⟨a, p.2.2⟩))) ⬝ᵥ
            ((M a).effect f *ᵥ
              (fun p : (Bool × Bool) × (W × B a) ↦ x (p.1, (p.2.1, ⟨a, p.2.2⟩)))) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, blockDiagMatrix, Matrix.of_apply]
        conv_lhs =>
          rw [Fintype.sum_prod_type]
          arg 2; ext ab; rw [Fintype.sum_prod_type]
          arg 2; ext w; rw [Fintype.sum_sigma]
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext w; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        conv_rhs =>
          rw [Fintype.sum_prod_type]
          arg 2; ext ab; rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        conv_lhs =>
          rw [Fintype.sum_prod_type]
          arg 2; ext ab'; rw [Fintype.sum_prod_type]
          arg 2; ext w'; rw [Fintype.sum_sigma]
        conv_rhs =>
          rw [Fintype.sum_prod_type]
          arg 2; ext ab'; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ab' _ ↦ ?_
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hsplit]
      exact Finset.sum_nonneg fun a _ ↦ ((M a).posSemidef f).dotProduct_mulVec_nonneg _
  sum_effect := by
    ext ⟨ab₁, ⟨w₁, ⟨a₁, b₁⟩⟩⟩ ⟨ab₂, ⟨w₂, ⟨a₂, b₂⟩⟩⟩
    simp only [Matrix.sum_apply, blockDiagMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceDIte]
      have hsum := congr_fun (congr_fun (M a₁).sum_effect (ab₁, (w₁, b₁))) (ab₂, (w₂, b₂))
      simp only [Matrix.sum_apply, Matrix.one_apply] at hsum
      rw [hsum]
      by_cases h : (ab₁, (w₁, b₁)) = (ab₂, (w₂, b₂))
      · rcases Prod.mk.inj h with ⟨rfl, hw⟩
        rcases Prod.mk.inj hw with ⟨rfl, rfl⟩
        simp
      · have h' : (ab₁, (w₁, (⟨a₁, b₁⟩ : Σ a : A, B a))) ≠ (ab₂, (w₂, ⟨a₁, b₂⟩)) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨rfl, hw⟩
          rcases Prod.mk.inj hw with ⟨rfl, hsig⟩
          exact h (by rw [Sigma.mk.inj_iff] at hsig; cases eq_of_heq hsig.2; rfl)
        simp [h, h']
    · have hne : (ab₁, (w₁, (⟨a₁, b₁⟩ : Σ a : A, B a))) ≠ (ab₂, (w₂, ⟨a₂, b₂⟩)) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨_, hw⟩
        rcases Prod.mk.inj hw with ⟨_, hsig⟩
        exact ha (congr_arg Sigma.fst hsig)
      simp [ha, hne]

/-- Core structural induction for the Principle of Deferred Measurement. -/
private theorem AdaptiveProtocol.exists_coherentSimulation {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] [Nonempty W] :
    ∀ {N : ℕ} (P : AdaptiveProtocol F W N),
      ∃ (Anc : Type u) (_ : Fintype Anc) (_ : DecidableEq Anc)
        (S : CoherentSimulation F W N Anc),
        ∀ (φ : ℝ) (ψ : EuclideanSpace ℂ ((Bool × Bool) × W)) (f : F),
          S.measurement.prob (S.runState φ ψ N le_rfl) f = P.outcomeProb φ ψ f := by
  intro N P
  induction P with
  | halt M =>
    let e : ((Bool × Bool) × W) ≃ ((Bool × Bool) × (W × PUnit.{u + 1})) :=
      { toFun := fun p ↦ (p.1, (p.2, PUnit.unit))
        invFun := fun p ↦ (p.1, p.2.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_, PUnit.unit⟩⟩ ↦ rfl }
    refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, {
      a₀ := PUnit.unit
      initUnitary := 1
      initUnitary_mem := one_mem _
      stepUnitary := Fin.elim0
      stepUnitary_mem := fun t ↦ Fin.elim0 t
      measurement := M.reindex e }, ?_⟩
    intro φ ψ f
    rw [AdaptiveProtocol.outcomeProb_halt]
    simp only [CoherentSimulation.runState, applyMatrix_one, POVM.prob, POVM.reindex]
    have hvec : (embedWithAnc ψ PUnit.unit).ofLp = ψ.ofLp ∘ e.symm := by
      funext ⟨ab, ⟨w, PUnit.unit⟩⟩
      simp [embedWithAnc, e]
    rw [hvec, star_dotProduct_submatrix_mulVec e (M.effect f) ψ.ofLp]
  | @applyUnitary N V hV next ih =>
    rcases ih with ⟨Anc, instFA, instDA, S, hS⟩
    let e := assocAncEquiv W Anc
    let Vlift := reindexMatrix e (V ⊗ₖ (1 : Matrix Anc Anc ℂ))
    have hVlift : Vlift ∈ Matrix.unitaryGroup ((Bool × Bool) × (W × Anc)) ℂ :=
      reindexMatrix_mem_unitaryGroup e (kronecker_mem_unitaryGroup hV (one_mem _))
    let S' : CoherentSimulation F W N Anc :=
      { a₀ := S.a₀
        initUnitary := S.initUnitary * Vlift
        initUnitary_mem := mul_mem S.initUnitary_mem hVlift
        stepUnitary := S.stepUnitary
        stepUnitary_mem := S.stepUnitary_mem
        measurement := S.measurement }
    refine ⟨Anc, instFA, instDA, S', ?_⟩
    intro φ ψ f
    have hinit : applyMatrix (S.initUnitary * Vlift) (embedWithAnc ψ S.a₀) =
        applyMatrix S.initUnitary (embedWithAnc (applyMatrix V ψ) S.a₀) := by
      rw [applyMatrix_mul]
      congr 1
      have h1 : embedWithAnc ψ S.a₀ =
          WithLp.toLp 2 ((prodState ψ (ket S.a₀)).ofLp ∘ e.symm) := by
        ext ⟨ab, ⟨w, a⟩⟩
        simp [embedWithAnc, prodState_apply, ket_apply, e, assocAncEquiv]
      have h2 : embedWithAnc (applyMatrix V ψ) S.a₀ =
          WithLp.toLp 2 ((prodState (applyMatrix V ψ) (ket S.a₀)).ofLp ∘ e.symm) := by
        ext ⟨ab, ⟨w, a⟩⟩
        simp [embedWithAnc, prodState_apply, ket_apply, e, assocAncEquiv]
      rw [h1, h2, applyMatrix_reindexMatrix, applyMatrix_kronecker_prodState, applyMatrix_one]
    have hrun : ∀ (t : ℕ) (ht : t ≤ N),
        S'.runState φ ψ t ht = S.runState φ (applyMatrix V ψ) t ht := by
      intro t
      induction t with
      | zero => intro _; exact hinit
      | succ t iht =>
        intro ht
        simp only [S', CoherentSimulation.runState]
        rw [iht (Nat.le_of_succ_le ht)]
    rw [hrun N le_rfl, hS φ (applyMatrix V ψ) f, AdaptiveProtocol.outcomeProb_applyUnitary]
  | @query N next ih =>
    rcases ih with ⟨Anc, instFA, instDA, S, hS⟩
    let steps' : Fin (N + 1) →
        Matrix ((Bool × Bool) × (W × Anc)) ((Bool × Bool) × (W × Anc)) ℂ :=
      Fin.cases S.initUnitary S.stepUnitary
    have hsteps' : ∀ t, steps' t ∈ Matrix.unitaryGroup ((Bool × Bool) × (W × Anc)) ℂ :=
      Fin.cases S.initUnitary_mem S.stepUnitary_mem
    let S' : CoherentSimulation F W (N + 1) Anc :=
      { a₀ := S.a₀
        initUnitary := 1
        initUnitary_mem := one_mem _
        stepUnitary := steps'
        stepUnitary_mem := hsteps'
        measurement := S.measurement }
    refine ⟨Anc, instFA, instDA, S', ?_⟩
    intro φ ψ f
    have hq0 : applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix (W × Anc) (W × Anc) ℂ))
        (embedWithAnc ψ S.a₀) =
        embedWithAnc (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ)) ψ) S.a₀ := by
      ext ⟨ab, ⟨w, a⟩⟩
      rw [ctrlPhaseGate_kronecker_one φ (W × Anc), ctrlPhaseGate_kronecker_one φ W,
        applyMatrix_diagonal]
      simp only [embedWithAnc, WithLp.ofLp_toLp, applyMatrix_diagonal]
      split_ifs <;> simp
    have hrun : ∀ (t : ℕ) (ht : t ≤ N),
        S'.runState φ ψ (t + 1) (Nat.succ_le_succ ht) =
          S.runState φ (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ)) ψ) t ht := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [S', CoherentSimulation.runState, applyMatrix_one, steps']
        change applyMatrix (Fin.cases S.initUnitary S.stepUnitary (0 : Fin (N + 1)))
          (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix (W × Anc) (W × Anc) ℂ))
            (embedWithAnc ψ S.a₀)) = _
        rw [Fin.cases_zero, hq0]
      | succ t iht =>
        intro ht
        simp only [S', CoherentSimulation.runState, steps']
        change applyMatrix (Fin.cases S.initUnitary S.stepUnitary (⟨t + 1, _⟩ : Fin (N + 1)))
          (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix (W × Anc) (W × Anc) ℂ))
            (S'.runState φ ψ (t + 1) (Nat.succ_le_succ (Nat.le_of_succ_le ht)))) = _
        rw [show (⟨t + 1, Nat.succ_le_succ ht⟩ : Fin (N + 1)) = Fin.succ ⟨t, ht⟩ from rfl,
          Fin.cases_succ, iht (Nat.le_of_succ_le ht)]
    rw [hrun N le_rfl, hS φ _ f, AdaptiveProtocol.outcomeProb_query]
  | @pad N next ih =>
    rcases ih with ⟨Anc, instFA, instDA, S, hS⟩
    let Anc' : Type u := Anc × (Bool × Bool)
    let eLift : ((Bool × Bool) × (W × Anc)) × (Bool × Bool) ≃
        ((Bool × Bool) × (W × Anc')) :=
      { toFun := fun p ↦ (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))
        invFun := fun p ↦ ((p.1, (p.2.1, p.2.2.1)), p.2.2.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let liftU : Matrix ((Bool × Bool) × (W × Anc)) ((Bool × Bool) × (W × Anc)) ℂ →
        Matrix ((Bool × Bool) × (W × Anc')) ((Bool × Bool) × (W × Anc')) ℂ :=
      fun U ↦ reindexMatrix eLift (U ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ))
    have hliftU : ∀ {U}, U ∈ Matrix.unitaryGroup _ ℂ → liftU U ∈ Matrix.unitaryGroup _ ℂ :=
      fun hU ↦ reindexMatrix_mem_unitaryGroup eLift (kronecker_mem_unitaryGroup hU (one_mem _))
    let swapG := swapQueryAncGate W Anc
    have hswapG : swapG ∈ Matrix.unitaryGroup ((Bool × Bool) × (W × Anc')) ℂ :=
      swapQueryAncGate_mem
    let initU' : Matrix ((Bool × Bool) × (W × Anc')) ((Bool × Bool) × (W × Anc')) ℂ :=
      if N = 0 then swapG * liftU S.initUnitary else liftU S.initUnitary
    have hinitU' : initU' ∈ Matrix.unitaryGroup _ ℂ := by
      dsimp only [initU']
      split_ifs
      · exact mul_mem hswapG (hliftU S.initUnitary_mem)
      · exact hliftU S.initUnitary_mem
    let steps' : Fin (N + 1) →
        Matrix ((Bool × Bool) × (W × Anc')) ((Bool × Bool) × (W × Anc')) ℂ :=
      fun t ↦
        if ht : t.1 < N then
          if t.1 + 1 = N then swapG * liftU (S.stepUnitary ⟨t.1, ht⟩)
          else liftU (S.stepUnitary ⟨t.1, ht⟩)
        else swapG
    have hsteps' : ∀ t, steps' t ∈ Matrix.unitaryGroup _ ℂ := by
      intro t
      dsimp only [steps']
      split_ifs with ht _
      · exact mul_mem hswapG (hliftU (S.stepUnitary_mem ⟨t.1, ht⟩))
      · exact hliftU (S.stepUnitary_mem ⟨t.1, ht⟩)
      · exact hswapG
    let M'' : POVM F ((Bool × Bool) × (W × Anc')) :=
      { effect := fun f ↦ reindexMatrix eLift
          ((S.measurement.effect f) ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ))
        posSemidef := fun f ↦ by
          have h1 : ((S.measurement.effect f) ⊗ₖ
              (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)).PosSemidef :=
            (S.measurement.posSemidef f).kronecker Matrix.PosSemidef.one
          exact h1.submatrix eLift.symm
        sum_effect := by
          ext p q
          simp only [Matrix.sum_apply, reindexMatrix, Matrix.submatrix_apply,
            Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [← Finset.sum_mul]
          have hsum := congr_fun (congr_fun S.measurement.sum_effect (eLift.symm p).1)
            (eLift.symm q).1
          simp only [Matrix.sum_apply, Matrix.one_apply] at hsum
          rw [hsum]
          by_cases hpq : p = q
          · subst hpq; simp
          · have hne : eLift.symm p ≠ eLift.symm q := fun h ↦ hpq (eLift.symm.injective h)
            have : ¬ ((eLift.symm p).1 = (eLift.symm q).1 ∧ (eLift.symm p).2 = (eLift.symm q).2) :=
              fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
            by_cases h1 : (eLift.symm p).1 = (eLift.symm q).1
            · have h2 : (eLift.symm p).2 ≠ (eLift.symm q).2 := fun h2 ↦ this ⟨h1, h2⟩
              simp [hpq, h1, h2]
            · simp [hpq, h1] }
    let S' : CoherentSimulation F W (N + 1) Anc' :=
      { a₀ := (S.a₀, (false, false))
        initUnitary := initU'
        initUnitary_mem := hinitU'
        stepUnitary := steps'
        stepUnitary_mem := hsteps'
        measurement := M'' }
    refine ⟨Anc', inferInstance, inferInstance, S', ?_⟩
    intro φ ψ f
    let liftState : EuclideanSpace ℂ ((Bool × Bool) × (W × Anc)) →
        EuclideanSpace ℂ ((Bool × Bool) × (W × Anc')) :=
      fun v ↦ WithLp.toLp 2 ((prodState v (ket (false, false))).ofLp ∘ eLift.symm)
    have hlift_apply : ∀ U v,
        applyMatrix (liftU U) (liftState v) = liftState (applyMatrix U v) := by
      intro U v
      simp only [liftU, liftState]
      rw [applyMatrix_reindexMatrix, applyMatrix_kronecker_prodState, applyMatrix_one]
    have hlift_query : ∀ v,
        applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix (W × Anc') (W × Anc') ℂ)) (liftState v) =
          liftState (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix (W × Anc) (W × Anc) ℂ)) v) := by
      intro v
      ext ⟨ab, ⟨w, ⟨a, bb⟩⟩⟩
      rw [ctrlPhaseGate_kronecker_one φ (W × Anc'), ctrlPhaseGate_kronecker_one φ (W × Anc),
        applyMatrix_diagonal]
      simp only [liftState, Function.comp_apply, prodState_apply, ket_apply, eLift,
        Equiv.coe_fn_symm_mk, applyMatrix_diagonal]
      ring
    have hswap_noop : ∀ v,
        applyMatrix swapG
          (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix (W × Anc') (W × Anc') ℂ))
            (applyMatrix swapG (liftState v))) = liftState v := by
      intro v
      have hswap_apply : ∀ (u : EuclideanSpace ℂ ((Bool × Bool) × (W × Anc'))) p,
          (applyMatrix swapG u).ofLp p = u.ofLp (swapQueryAncPerm W Anc p) := by
        intro u p
        simp only [applyMatrix_apply, swapG, swapQueryAncGate, Matrix.mulVec, dotProduct,
          Matrix.of_apply]
        rw [Finset.sum_eq_single (swapQueryAncPerm W Anc p)]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      ext ⟨ab, ⟨w, ⟨a, bb⟩⟩⟩
      rw [hswap_apply, ctrlPhaseGate_kronecker_one φ (W × Anc'), applyMatrix_diagonal, hswap_apply]
      simp only [swapQueryAncPerm, Equiv.coe_fn_mk, liftState, Function.comp_apply,
        prodState_apply, ket_apply, eLift, Equiv.coe_fn_symm_mk]
      by_cases hbb : bb = (false, false)
      · subst hbb; simp
      · simp [hbb]
    have hembed : embedWithAnc ψ (S.a₀, (false, false)) = liftState (embedWithAnc ψ S.a₀) := by
      ext ⟨ab, ⟨w, ⟨a, bb⟩⟩⟩
      simp only [embedWithAnc, liftState, WithLp.ofLp_toLp, Function.comp_apply, prodState_apply,
        ket_apply, eLift, Equiv.coe_fn_symm_mk]
      by_cases ha : a = S.a₀ <;> by_cases hbb : bb = (false, false) <;> simp [ha, hbb]
    have hrun_before : ∀ (t : ℕ) (ht : t ≤ N),
        S'.runState φ ψ t (Nat.le_trans ht (Nat.le_succ N)) =
          if t = N then applyMatrix swapG (liftState (S.runState φ ψ t ht))
          else liftState (S.runState φ ψ t ht) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [S', CoherentSimulation.runState, hembed, initU']
        by_cases h0 : N = 0
        · simp only [h0, ↓reduceIte, applyMatrix_mul, hlift_apply]
        · have h0' : (0 : ℕ) ≠ N := Ne.symm h0
          simp only [h0, h0', ↓reduceIte, hlift_apply]
      | succ t iht =>
        intro ht
        have htlt : t < N := ht
        have htne : t ≠ N := Nat.ne_of_lt htlt
        simp only [S', CoherentSimulation.runState]
        rw [iht (Nat.le_of_succ_le ht)]
        simp only [htne, ↓reduceIte, hlift_query, steps', htlt, ↓reduceDIte]
        by_cases hlast : t + 1 = N
        · simp only [hlast, ↓reduceIte, applyMatrix_mul, hlift_apply]
        · simp only [hlast, ↓reduceIte, hlift_apply]
    have hfinal : S'.runState φ ψ (N + 1) le_rfl = liftState (S.runState φ ψ N le_rfl) := by
      simp only [S', CoherentSimulation.runState]
      rw [hrun_before N le_rfl]
      have hnotlt : ¬ (N < N) := Nat.lt_irrefl N
      simp only [↓reduceIte, steps', hnotlt, ↓reduceDIte]
      exact hswap_noop _
    rw [hfinal]
    have hprob : M''.prob (liftState (S.runState φ ψ N le_rfl)) f =
        S.measurement.prob (S.runState φ ψ N le_rfl) f := by
      simp only [POVM.prob, M'', liftState, reindexMatrix]
      rw [star_dotProduct_submatrix_mulVec eLift _ (prodState (S.runState φ ψ N le_rfl)
        (ket (false, false))).ofLp]
      rw [kronecker_mulVec_prodState, Matrix.one_mulVec]
      congr 1
      simp only [dotProduct, Pi.star_apply, prodState_apply, ket_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single (false, false)]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprob, hS φ ψ f, AdaptiveProtocol.outcomeProb_pad]
  | @measure N A instFA instDA K hK branch ih =>
    have hneA : Nonempty A := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [Finset.univ_eq_empty] at hK
    choose Anc instFAnc instDAnc S hS using ih
    let Anc' : Type u := Σ a : A, Anc a
    let aStar : A := Classical.arbitrary A
    let idx₀ : Anc' := ⟨aStar, (S aStar).a₀⟩
    let T : EuclideanSpace ℂ ((Bool × Bool) × W) →
        EuclideanSpace ℂ ((Bool × Bool) × (W × Anc')) :=
      fun ψ ↦ WithLp.toLp 2 fun p ↦
        if p.2.2.2 = (S p.2.2.1).a₀ then (applyMatrix (K p.2.2.1) ψ).ofLp (p.1, p.2.1) else 0
    have hT_inner : ∀ ψ₁ ψ₂, inner ℂ (T ψ₁) (T ψ₂) = inner ℂ ψ₁ ψ₂ := by
      intro ψ₁ ψ₂
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      conv_lhs => arg 2; ext ab; rw [Fintype.sum_prod_type]
      conv_lhs => arg 2; ext ab; arg 2; ext w; rw [Fintype.sum_sigma]
      have hcollapse : ∀ ab w,
          (∑ a : A, ∑ b : Anc a,
            inner ℂ ((T ψ₁).ofLp (ab, (w, ⟨a, b⟩))) ((T ψ₂).ofLp (ab, (w, ⟨a, b⟩)))) =
          ∑ a : A, inner ℂ ((applyMatrix (K a) ψ₁).ofLp (ab, w))
            ((applyMatrix (K a) ψ₂).ofLp (ab, w)) := by
        intro ab w
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single (S a).a₀]
        · simp [T]
        · intro b _ hb; simp [T, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcollapse]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      have hsumA : ∑ a : A, ∑ w : W, ∑ ab : Bool × Bool,
          inner ℂ ((applyMatrix (K a) ψ₁).ofLp (ab, w)) ((applyMatrix (K a) ψ₂).ofLp (ab, w)) =
          ∑ a : A, star ψ₁.ofLp ⬝ᵥ (((K a)ᴴ * K a) *ᵥ ψ₂.ofLp) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm, ← Fintype.sum_prod_type
          (fun p : (Bool × Bool) × W ↦
            inner ℂ ((applyMatrix (K a) ψ₁).ofLp p) ((applyMatrix (K a) ψ₂).ofLp p))]
        have h1 : ∀ u v : ((Bool × Bool) × W) → ℂ,
            ∑ p, inner ℂ (u p) (v p) = star u ⬝ᵥ v := by
          intro u v; simp [dotProduct, RCLike.inner_apply, mul_comm]
        simp_rw [applyMatrix_apply]
        rw [h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.dotProduct_mulVec]
      rw [hsumA, ← dotProduct_sum, ← Matrix.sum_mulVec, hK, Matrix.one_mulVec, PiLp.inner_apply]
      simp [dotProduct, RCLike.inner_apply, mul_comm]
    let s : Set ((Bool × Bool) × (W × Anc')) := { p | p.2.2 = idx₀ }
    let v : ((Bool × Bool) × (W × Anc')) → EuclideanSpace ℂ ((Bool × Bool) × (W × Anc')) :=
      fun p ↦ T (ket (p.1, p.2.1))
    have hv_ortho : Orthonormal ℂ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]
      rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      change inner ℂ (T (ket (p₁.1, p₁.2.1))) (T (ket (p₂.1, p₂.2.1))) = _
      rw [hT_inner]
      have hket : inner ℂ (ket (p₁.1, p₁.2.1)) (ket (p₂.1, p₂.2.1)) =
          if (p₁.1, p₁.2.1) = (p₂.1, p₂.2.1) then (1 : ℂ) else 0 := by
        rw [PiLp.inner_apply]
        rw [Finset.sum_eq_single (p₁.1, p₁.2.1)]
        · by_cases h : (p₁.1, p₁.2.1) = (p₂.1, p₂.2.1)
          · simp [h]
          · simp [h]
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hket]
      have heq_iff : (p₁.1, p₁.2.1) = (p₂.1, p₂.2.1) ↔ (⟨p₁, hp₁⟩ : s) = ⟨p₂, hp₂⟩ := by
        constructor
        · intro h
          apply Subtype.ext
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          have h3 : p₁.2.2 = p₂.2.2 := by
            rw [Set.mem_ofPred_eq] at hp₁ hp₂
            exact hp₁.trans hp₂.symm
          exact Prod.ext h1 (Prod.ext h2 h3)
        · intro h
          have h' : p₁ = p₂ := congr_arg Subtype.val h
          rw [h']
      by_cases h : (p₁.1, p₁.2.1) = (p₂.1, p₂.2.1)
      · have h' := heq_iff.mp h
        simp only [h, h', ↓reduceIte]
      · have h' : (⟨p₁, hp₁⟩ : s) ≠ ⟨p₂, hp₂⟩ := fun h'' ↦ h (heq_iff.mpr h'')
        simp only [h, h', ↓reduceIte]
    have hcard : Module.finrank ℂ (EuclideanSpace ℂ ((Bool × Bool) × (W × Anc'))) =
        Fintype.card ((Bool × Bool) × (W × Anc')) := finrank_euclideanSpace
    obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
    let U_S := unitaryOfOrthonormalBasis b
    have hU_S : U_S ∈ Matrix.unitaryGroup ((Bool × Bool) × (W × Anc')) ℂ :=
      unitaryOfOrthonormalBasis_mem b
    have hU_S_embed : ∀ ψ, applyMatrix U_S (embedWithAnc ψ idx₀) = T ψ := by
      intro ψ
      have hexp : embedWithAnc ψ idx₀ =
          ∑ p : (Bool × Bool) × W, ψ.ofLp p • ket (p.1, (p.2, idx₀)) := by
        ext ⟨ab, ⟨w, idx⟩⟩
        simp only [embedWithAnc, WithLp.ofLp_toLp]
        rw [WithLp.ofLp_sum]
        simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
        by_cases hidx : idx = idx₀
        · subst hidx
          rw [Finset.sum_eq_single (ab, w)]
          · simp
          · intro p _ hp
            have hne : (ab, (w, idx₀)) ≠ (p.1, (p.2, idx₀)) := fun h ↦
              hp (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj (Prod.mk.inj h).2).1.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hidx, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hne : (ab, (w, idx)) ≠ (p.1, (p.2, idx₀)) := fun h ↦
            hidx (Prod.mk.inj (Prod.mk.inj h).2).2
          simp [hne]
      have hT_lin : T ψ = ∑ p : (Bool × Bool) × W, ψ.ofLp p • T (ket p) := by
        ext ⟨ab, ⟨w, ⟨a, b'⟩⟩⟩
        rw [WithLp.ofLp_sum]
        simp only [T, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hb' : b' = (S a).a₀
        · subst hb'
          simp only [↓reduceIte, applyMatrix_apply, Matrix.mulVec, dotProduct, ket_apply]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_eq_single p]
          · simp [mul_comm]
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hb']
      rw [hexp, hT_lin]
      have happly_sum : ∀ (u : ((Bool × Bool) × W) →
          EuclideanSpace ℂ ((Bool × Bool) × (W × Anc'))),
          applyMatrix U_S (∑ p, u p) = ∑ p, applyMatrix U_S (u p) := by
        intro u
        ext q
        simp only [applyMatrix_apply, WithLp.ofLp_sum, Matrix.mulVec, dotProduct, Finset.sum_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
      rw [happly_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [applyMatrix_smul, applyMatrix_unitaryOfOrthonormalBasis_ket b (p.1, (p.2, idx₀)),
        hb (p.1, (p.2, idx₀)) rfl]
    let U0 := blockDiagMatrix Anc (fun a ↦ (S a).initUnitary)
    have hU0 : U0 ∈ Matrix.unitaryGroup _ ℂ :=
      blockDiagMatrix_mem_unitaryGroup Anc _ (fun a ↦ (S a).initUnitary_mem)
    let Ustep : Fin N → Matrix ((Bool × Bool) × (W × Anc')) ((Bool × Bool) × (W × Anc')) ℂ :=
      fun t ↦ blockDiagMatrix Anc (fun a ↦ (S a).stepUnitary t)
    have hUstep : ∀ t, Ustep t ∈ Matrix.unitaryGroup _ ℂ :=
      fun t ↦ blockDiagMatrix_mem_unitaryGroup Anc _ (fun a ↦ (S a).stepUnitary_mem t)
    let Mbig := blockDiagPOVM Anc (fun a ↦ (S a).measurement)
    let Sbig : CoherentSimulation F W N Anc' :=
      { a₀ := idx₀
        initUnitary := U0 * U_S
        initUnitary_mem := mul_mem hU0 hU_S
        stepUnitary := Ustep
        stepUnitary_mem := hUstep
        measurement := Mbig }
    refine ⟨Anc', inferInstance, inferInstance, Sbig, ?_⟩
    intro φ ψ f
    have hblock_apply : ∀ (M : ∀ a : A, Matrix ((Bool × Bool) × (W × Anc a))
        ((Bool × Bool) × (W × Anc a)) ℂ)
        (v : EuclideanSpace ℂ ((Bool × Bool) × (W × Anc'))) (a : A) (ab : Bool × Bool)
        (w : W) (b' : Anc a),
        (applyMatrix (blockDiagMatrix Anc M) v).ofLp (ab, (w, ⟨a, b'⟩)) =
        (applyMatrix (M a) (WithLp.toLp 2 fun q ↦ v.ofLp (q.1, (q.2.1, ⟨a, q.2.2⟩)))).ofLp
          (ab, (w, b')) := by
      intro M v a ab w b'
      simp only [applyMatrix_apply, Matrix.mulVec, dotProduct, blockDiagMatrix, Matrix.of_apply]
      conv_lhs =>
        rw [Fintype.sum_prod_type]
        arg 2; ext ab'; rw [Fintype.sum_prod_type]
        arg 2; ext w'; rw [Fintype.sum_sigma]
      conv_rhs =>
        rw [Fintype.sum_prod_type]
        arg 2; ext ab'; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ab' _ ↦ ?_
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hrun_block : ∀ (t : ℕ) (ht : t ≤ N) (a : A) (ab : Bool × Bool) (w : W) (b' : Anc a),
        (Sbig.runState φ ψ t ht).ofLp (ab, (w, ⟨a, b'⟩)) =
          ((S a).runState φ (applyMatrix (K a) ψ) t ht).ofLp (ab, (w, b')) := by
      intro t
      induction t with
      | zero =>
        intro _ a ab w b'
        simp only [Sbig, CoherentSimulation.runState, applyMatrix_mul, hU_S_embed]
        rw [hblock_apply (fun a ↦ (S a).initUnitary) (T ψ) a ab w b']
        have hslice : (WithLp.toLp 2 fun q : (Bool × Bool) × (W × Anc a) ↦
            (T ψ).ofLp (q.1, (q.2.1, ⟨a, q.2.2⟩))) =
            embedWithAnc (applyMatrix (K a) ψ) (S a).a₀ := by
          ext ⟨ab', ⟨w', b''⟩⟩
          simp [T, embedWithAnc]
        rw [hslice]
      | succ t iht =>
        intro ht a ab w b'
        simp only [Sbig, CoherentSimulation.runState]
        rw [hblock_apply (fun a ↦ (S a).stepUnitary ⟨t, ht⟩) _ a ab w b']
        have harg : (WithLp.toLp 2 fun q : (Bool × Bool) × (W × Anc a) ↦
            (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix (W × Anc') (W × Anc') ℂ))
              (Sbig.runState φ ψ t (Nat.le_of_succ_le ht))).ofLp (q.1, (q.2.1, ⟨a, q.2.2⟩))) =
            applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix (W × Anc a) (W × Anc a) ℂ))
              ((S a).runState φ (applyMatrix (K a) ψ) t (Nat.le_of_succ_le ht)) := by
          ext ⟨ab', ⟨w', b''⟩⟩
          rw [ctrlPhaseGate_kronecker_one φ (W × Anc'),
            ctrlPhaseGate_kronecker_one φ (W × Anc a), applyMatrix_diagonal, applyMatrix_diagonal]
          dsimp only
          rw [iht (Nat.le_of_succ_le ht) a ab' w' b'']
        rw [harg]
    have hprob : Mbig.prob (Sbig.runState φ ψ N le_rfl) f =
        ∑ a : A, (S a).measurement.prob ((S a).runState φ (applyMatrix (K a) ψ) N le_rfl) f := by
      simp only [POVM.prob, Mbig, blockDiagPOVM, dotProduct, Matrix.mulVec, Pi.star_apply,
        blockDiagMatrix, Matrix.of_apply]
      rw [← Complex.re_sum]
      congr 1
      conv_lhs =>
        rw [Fintype.sum_prod_type]
        arg 2; ext ab; rw [Fintype.sum_prod_type]
        arg 2; ext w; rw [Fintype.sum_sigma]
      conv_lhs =>
        rw [Finset.sum_comm]
        arg 2; ext w; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_rhs =>
        rw [Fintype.sum_prod_type]
        arg 2; ext ab; rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [hrun_block N le_rfl a ab w b']
      congr 1
      conv_lhs =>
        rw [Fintype.sum_prod_type]
        arg 2; ext ab'; rw [Fintype.sum_prod_type]
        arg 2; ext w'; rw [Fintype.sum_sigma]
      conv_rhs =>
        rw [Fintype.sum_prod_type]
        arg 2; ext ab'; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ab' _ ↦ ?_
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun b'' _ ↦ ?_
        simp only [↓reduceDIte]
        rw [hrun_block N le_rfl a ab' w' b'']
      · intro a' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hprob, AdaptiveProtocol.outcomeProb_measure]
    refine Finset.sum_congr rfl fun a _ ↦ hS a φ (applyMatrix (K a) ψ) f

/-- **Principle of Deferred Measurement** (Section 1.1): every adaptive protocol `P` with
intermediate measurements, classical branching, and query budget `N`, starting from a normalized
state `ψ₀`, can be simulated coherently by an `AdaptiveCircuit` with the same query count `N`
and identical output probabilities for all phases `φ`. -/
theorem AdaptiveProtocol.exists_equivalent_circuit {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] {N : ℕ} (P : AdaptiveProtocol F W N)
    {ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × W)} (hψ₀ : ‖ψ₀‖ = 1) :
    ∃ (W' : Type u) (_ : Fintype W') (_ : DecidableEq W') (C : AdaptiveCircuit F N W'),
      ∀ (φ : ℝ) (f : F), C.outcomeProb φ f = P.outcomeProb φ ψ₀ f := by
  have hneW : Nonempty W := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ‖ψ₀‖ = 0 := by
      have hsq : ‖ψ₀‖ ^ 2 = 0 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_eq_zero fun p _ ↦ False.elim (IsEmpty.false p.2)
      nlinarith [norm_nonneg ψ₀]
    linarith
  obtain ⟨Anc, instFA, instDA, S, hS⟩ := P.exists_coherentSimulation
  let C : AdaptiveCircuit F N (W × Anc) :=
    { initState := applyMatrix S.initUnitary (embedWithAnc ψ₀ S.a₀)
      norm_initState := by
        rw [norm_applyMatrix_of_mem_unitaryGroup S.initUnitary_mem, norm_embedWithAnc, hψ₀]
      stepUnitary := S.stepUnitary
      stepUnitary_mem := S.stepUnitary_mem
      measurement := S.measurement }
  refine ⟨W × Anc, inferInstance, inferInstance, C, fun φ f ↦ ?_⟩
  rw [AdaptiveCircuit.outcomeProb_eq, AdaptiveCircuit.finalState_eq_stateAt]
  have hrun := S.runState_of_init φ ψ₀ hψ₀ N le_rfl
  rw [hrun, hS φ ψ₀ f]

/-- **Adaptive lower bound for general protocols with intermediate measurements** (Section 1.1,
Section 1.3 & Section 4): via the Principle of Deferred Measurement, every `AdaptiveProtocol`
identifying `F` with worst-case error `κ ∈ [0, 1/2]` satisfies
`1/2 - (2/π) arcsin √κ ≤ N · circDist φ₁ φ₂`. -/
theorem adaptive_protocol_lower_bound {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (P : AdaptiveProtocol F W N)
    {ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × W)} (hψ₀ : ‖ψ₀‖ = 1) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (herr : P.HasErrorAtMost ψ₀ κ)
    {φ₁ φ₂ : F} (hne : φ₁ ≠ φ₂) :
    1 / 2 - 2 / Real.pi * Real.arcsin (Real.sqrt κ) ≤ (N : ℝ) * circDist φ₁.1 φ₂.1 := by
  obtain ⟨W', instF, instD, C, hC⟩ := P.exists_equivalent_circuit hψ₀
  have hCerr : C.HasErrorAtMost κ := by
    rw [AdaptiveCircuit.hasErrorAtMost_iff]
    intro φ
    rw [AdaptiveCircuit.errorProb_eq, hC φ.1 φ, ← AdaptiveProtocol.errorProb_eq]
    exact AdaptiveProtocol.hasErrorAtMost_iff.mp herr φ
  exact adaptive_circuit_lower_bound C hκ0 hκhalf hCerr hne

/-- Adaptive lower bound specialized to `F_ℓ = generalPhaseSet ℓ k` (Section 1.3 & Section 3.1):
any adaptive protocol distinguishing `F_ℓ` with error `κ ∈ [0, 1/2]` requires at least
`(1/2 - (2/π) arcsin √κ) · 2^k` applications of controlled-`U_φ`. -/
theorem adaptive_generalPhase_lower_bound {ℓ k N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (hℓ : 1 ≤ ℓ) (hk : 2 * ℓ + 1 ≤ k)
    (P : AdaptiveProtocol (generalPhaseSet ℓ k) W N)
    {ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × W)} (hψ₀ : ‖ψ₀‖ = 1) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (herr : P.HasErrorAtMost ψ₀ κ) :
    (1 / 2 - 2 / Real.pi * Real.arcsin (Real.sqrt κ)) * (2 : ℝ) ^ k ≤ N := by
  have h0mem : (0 : ℝ) ∈ generalPhaseSet ℓ k := by
    simpa using mem_generalPhaseSet_left (ℓ := ℓ) (k := k) (r := 0) (by positivity)
  have h1mem : 1 / (2 : ℝ) ^ k ∈ generalPhaseSet ℓ k := by
    simpa using mem_generalPhaseSet_right (ℓ := ℓ) (k := k) (r := 0) (by positivity)
  have hne : (⟨0, h0mem⟩ : generalPhaseSet ℓ k) ≠ ⟨1 / (2 : ℝ) ^ k, h1mem⟩ := by
    intro h
    have hval : (0 : ℝ) = 1 / (2 : ℝ) ^ k := congr_arg Subtype.val h
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
    linarith
  have hlb := adaptive_protocol_lower_bound P hψ₀ hκ0 hκhalf herr hne
  have hcd : circDist (0 : ℝ) (1 / (2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ k := by
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    have hle : |(0 : ℝ) - 1 / (2 : ℝ) ^ k| ≤ 1 / 2 := by
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num) h2le
    rw [circDist_eq_of_abs_le_half hle, zero_sub, abs_neg, abs_of_pos (by positivity)]
  rw [hcd] at hlb
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_right hlb h2pos.le
  have hR : (N : ℝ) * (1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = (N : ℝ) := by field_simp
  linarith

end Papers.arxiv_2511_05372
