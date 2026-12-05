module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2507_04015.BadProtocols

/-!
# Reduction 1: 1-out-of-2 OT to Rabin OT (Section 1.3)

Formalizes Reduction 1 (`reduction:RabinOTFromOT`, `main.tex:345-356`) from Andersson, Bansal,
Peat, Sikora, and Wu, *"Quantum protocols for Rabin oblivious transfer"* (`arXiv:2507.04015`):

* `rotFromOT12`: classical reduction transforming any `OT12Protocol` into an `ROTProtocol`.
* `rotFromOT12_complete`: completeness preservation (`IsOT12Complete Q → IsROTComplete _`).
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

section Reduction1

/-- Reassociates Alice+message ancilla qubits in Reduction 1. -/
@[expose] def eAM (A M : Type) : ((A × M) × (Bool × Bool)) ≃ ((A × Bool) × (M × Bool)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv := by rintro ⟨⟨a, m⟩, ⟨b₁, b₂⟩⟩; rfl
  right_inv := by rintro ⟨⟨a, b₁⟩, ⟨m, b₂⟩⟩; rfl

/-- Reassociates message+Bob ancilla qubits in Reduction 1. -/
@[expose] def eMB (M B : Type) : ((M × B) × (Bool × Bool)) ≃ ((M × Bool) × (B × Bool)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv := by rintro ⟨⟨m, b⟩, ⟨b₁, b₂⟩⟩; rfl
  right_inv := by rintro ⟨⟨m, b₁⟩, ⟨b, b₂⟩⟩; rfl

/-- Swaps Alice's ancilla bit with the message ancilla bit in Reduction 1. -/
@[expose] def swapA2M2 (A M : Type) : ((A × Bool) × (M × Bool)) ≃ ((A × Bool) × (M × Bool)) where
  toFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  invFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  left_inv := by rintro ⟨⟨a, b₁⟩, ⟨m, b₂⟩⟩; rfl
  right_inv := by rintro ⟨⟨a, b₁⟩, ⟨m, b₂⟩⟩; rfl

/-- CNOT from Bob's permutation bit `p` into the message ancilla bit in Reduction 1. -/
@[expose] def cnotB2M2 (M B : Type) : ((M × Bool) × (B × Bool)) ≃ ((M × Bool) × (B × Bool)) where
  toFun p := ((p.1.1, xor p.1.2 p.2.2), p.2)
  invFun p := ((p.1.1, xor p.1.2 p.2.2), p.2)
  left_inv := by rintro ⟨⟨m, b₁⟩, ⟨b, p⟩⟩; cases b₁ <;> cases p <;> rfl
  right_inv := by rintro ⟨⟨m, b₁⟩, ⟨b, p⟩⟩; cases b₁ <;> cases p <;> rfl

private lemma reindex_one_c {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) :
    (1 : Matrix ι ι ℂ).reindex e e = 1 := by
  ext i j
  simp [Matrix.one_apply]

private lemma reindex_mul_c {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (U V : Matrix ι ι ℂ) :
    (U * V).reindex e e = U.reindex e e * V.reindex e e := by
  ext i j
  simp only [reindex_apply, submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm

private lemma liftUnit_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (e : (ι × (Bool × Bool)) ≃ κ) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) :
    (U ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)).reindex e e ∈ unitaryGroup κ ℂ := by
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_reindex, conjTranspose_kronecker,
    conjTranspose_one, ← reindex_mul_c, ← mul_kronecker_mul, hUU, Matrix.one_mul,
    one_kronecker_one, reindex_one_c]

/-- Reduction 1 (`reduction:RabinOTFromOT`, `main.tex:345-356`): constructs a Rabin OT protocol
from any 1-out-of-2 OT protocol `Q`. Alice and Bob run `Q` so Alice learns `(a, x_a)` and Bob
holds `(x₀, x₁)`; Bob chooses a uniform permutation bit `p`, defines his ROT bit `y = x_p`, and
sends `p` to Alice, who outputs `some x_a` if `a = p` and `none` (`NULL`) otherwise. -/
noncomputable abbrev rotFromOT12 (Q : OT12Protocol) : ROTProtocol where
  rounds := Q.rounds + 2
  A := Q.A × Bool
  M := Q.M × Bool
  B := Q.B × Bool
  initA := prodState Q.initA (basisKet false)
  initA_norm := by rw [norm_prodState, Q.initA_norm, norm_basisKet, mul_one]
  initM := prodState Q.initM (basisKet false)
  initM_norm := by rw [norm_prodState, Q.initM_norm, norm_basisKet, mul_one]
  initB := prodState Q.initB plusKet
  initB_norm := by rw [norm_prodState, Q.initB_norm, norm_plusKet, mul_one]
  unitaryA r :=
    if hr : r.val < Q.rounds then
      (Q.unitaryA ⟨r.val, hr⟩ ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)).reindex
        (eAM Q.A Q.M) (eAM Q.A Q.M)
    else if r.val = Q.rounds then
      1
    else
      permUnitary (swapA2M2 Q.A Q.M)
  unitaryA_mem r := by
    split_ifs with hr hEq
    · exact liftUnit_mem (eAM Q.A Q.M) (Q.unitaryA_mem ⟨r.val, hr⟩)
    · exact one_mem _
    · exact permUnitary_mem_unitaryGroup _
  unitaryB r :=
    if hr : r.val < Q.rounds then
      (Q.unitaryB ⟨r.val, hr⟩ ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)).reindex
        (eMB Q.M Q.B) (eMB Q.M Q.B)
    else if r.val = Q.rounds then
      permUnitary (cnotB2M2 Q.M Q.B)
    else
      1
  unitaryB_mem r := by
    split_ifs with hr hEq
    · exact liftUnit_mem (eMB Q.M Q.B) (Q.unitaryB_mem ⟨r.val, hr⟩)
    · exact permUnitary_mem_unitaryGroup _
    · exact one_mem _
  measA := (Q.measA.kronecker (POVM.basis (ι := Bool))).map
    (fun ((a, z), p) => if a = p then some z else none)
  measB := (Q.measB.kronecker (POVM.basis (ι := Bool))).map
    (fun ((x₀, x₁), p) => if p then x₁ else x₀)

private lemma rotFromOT12_rounds_prefix (Q : OT12Protocol) :
    ∀ (k : ℕ) (hk : k ≤ Q.rounds)
      (a : Q.A) (bA : Bool) (m : Q.M) (bM : Bool) (b : Q.B) (p : Bool),
      (runRounds k
        (fun i : Fin k => (rotFromOT12 Q).unitaryA ⟨i.val, show i.val < Q.rounds + 2 by omega⟩)
        (fun i : Fin k => (rotFromOT12 Q).unitaryB ⟨i.val, show i.val < Q.rounds + 2 by omega⟩)
        (rotFromOT12 Q).initState).ofLp ((a, bA), (m, bM), (b, p)) =
      (runRounds k
        (fun i : Fin k => Q.unitaryA ⟨i.val, by omega⟩)
        (fun i : Fin k => Q.unitaryB ⟨i.val, by omega⟩)
        Q.initState).ofLp (a, m, b) *
        ((basisKet false).ofLp bA * ((basisKet false).ofLp bM * plusKet.ofLp p))
  | 0, _, a, bA, m, bM, b, p => by
    rw [runRounds_zero, runRounds_zero, TwoPartyProtocol.initState_eq,
      TwoPartyProtocol.initState_eq]
    simp only [rotFromOT12, prodState_apply]
    ring
  | k + 1, hk, a, bA, m, bM, b, p => by
    rw [runRounds_succ, runRounds_succ]
    have hlt : k < Q.rounds := by omega
    have hprev := rotFromOT12_rounds_prefix Q k (by omega)
    set ψQ := runRounds k (fun i : Fin k => Q.unitaryA ⟨i.val, by omega⟩)
      (fun i : Fin k => Q.unitaryB ⟨i.val, by omega⟩) Q.initState
    set ψR := runRounds k
      (fun i : Fin k => (rotFromOT12 Q).unitaryA ⟨i.val, show i.val < Q.rounds + 2 by omega⟩)
      (fun i : Fin k => (rotFromOT12 Q).unitaryB ⟨i.val, show i.val < Q.rounds + 2 by omega⟩)
      (rotFromOT12 Q).initState
    have hstepA : ∀ (a₁ : Q.A) (bA₁ : Bool) (m₁ : Q.M) (bM₁ : Bool) (b₁ : Q.B) (p₁ : Bool),
        (applyMat (liftA ((rotFromOT12 Q).unitaryA ⟨k, show k < Q.rounds + 2 by omega⟩)) ψR).ofLp
          ((a₁, bA₁), (m₁, bM₁), (b₁, p₁)) =
        (applyMat (liftA (Q.unitaryA ⟨k, hlt⟩)) ψQ).ofLp (a₁, m₁, b₁) *
          ((basisKet false).ofLp bA₁ * ((basisKet false).ofLp bM₁ * plusKet.ofLp p₁)) := by
      intro a₁ bA₁ m₁ bM₁ b₁ p₁
      simp only [applyMat_apply, mulVec, dotProduct, liftA_apply, rotFromOT12, hlt, ↓reduceDIte,
        reindex_apply, submatrix_apply, eAM, Equiv.coe_fn_symm_mk, kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
      simp_rw [hprev]
      have hcoll : ∀ (a₂ : Q.A) (m₂ : Q.M),
          ∑ bA₂ : Bool, ∑ bM₂ : Bool, ∑ b₂ : Q.B, ∑ p₂ : Bool,
            (if (b₁, p₁) = (b₂, p₂) then
              Q.unitaryA ⟨k, hlt⟩ (a₁, m₁) (a₂, m₂) *
                (if (bA₁, bM₁) = (bA₂, bM₂) then (1 : ℂ) else 0)
              else 0) *
            (ψQ.ofLp (a₂, m₂, b₂) *
              ((basisKet false).ofLp bA₂ * ((basisKet false).ofLp bM₂ * plusKet.ofLp p₂))) =
          (Q.unitaryA ⟨k, hlt⟩ (a₁, m₁) (a₂, m₂) * ψQ.ofLp (a₂, m₂, b₁)) *
            ((basisKet false).ofLp bA₁ * ((basisKet false).ofLp bM₁ * plusKet.ofLp p₁)) := by
        intro a₂ m₂
        have hb : ∀ (bA₂ bM₂ : Bool),
            ∑ b₂ : Q.B, ∑ p₂ : Bool,
              (if (b₁, p₁) = (b₂, p₂) then
                Q.unitaryA ⟨k, hlt⟩ (a₁, m₁) (a₂, m₂) *
                  (if (bA₁, bM₁) = (bA₂, bM₂) then (1 : ℂ) else 0)
                else 0) *
              (ψQ.ofLp (a₂, m₂, b₂) *
                ((basisKet false).ofLp bA₂ * ((basisKet false).ofLp bM₂ * plusKet.ofLp p₂))) =
            (if (bA₁, bM₁) = (bA₂, bM₂) then
              (Q.unitaryA ⟨k, hlt⟩ (a₁, m₁) (a₂, m₂) * ψQ.ofLp (a₂, m₂, b₁)) *
                ((basisKet false).ofLp bA₂ * ((basisKet false).ofLp bM₂ * plusKet.ofLp p₁))
              else 0) := by
          intro bA₂ bM₂
          have hpair : ∑ q : Q.B × Bool,
              (if (b₁, p₁) = q then
                Q.unitaryA ⟨k, hlt⟩ (a₁, m₁) (a₂, m₂) *
                  (if (bA₁, bM₁) = (bA₂, bM₂) then (1 : ℂ) else 0)
                else 0) *
              (ψQ.ofLp (a₂, m₂, q.1) *
                ((basisKet false).ofLp bA₂ * ((basisKet false).ofLp bM₂ * plusKet.ofLp q.2))) =
              (if (bA₁, bM₁) = (bA₂, bM₂) then
                (Q.unitaryA ⟨k, hlt⟩ (a₁, m₁) (a₂, m₂) * ψQ.ofLp (a₂, m₂, b₁)) *
                  ((basisKet false).ofLp bA₂ * ((basisKet false).ofLp bM₂ * plusKet.ofLp p₁))
                else 0) := by
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
            split_ifs <;> ring
          rwa [Fintype.sum_prod_type] at hpair
        simp_rw [hb]
        have hpair2 : ∑ q : Bool × Bool,
            (if (bA₁, bM₁) = q then
              (Q.unitaryA ⟨k, hlt⟩ (a₁, m₁) (a₂, m₂) * ψQ.ofLp (a₂, m₂, b₁)) *
                ((basisKet false).ofLp q.1 * ((basisKet false).ofLp q.2 * plusKet.ofLp p₁))
              else 0) =
            (Q.unitaryA ⟨k, hlt⟩ (a₁, m₁) (a₂, m₂) * ψQ.ofLp (a₂, m₂, b₁)) *
              ((basisKet false).ofLp bA₁ * ((basisKet false).ofLp bM₁ * plusKet.ofLp p₁)) := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rwa [Fintype.sum_prod_type] at hpair2
      have hcomm : ∀ f : Q.A → Bool → Q.M → Bool → Q.B → Bool → ℂ,
          (∑ a₂, ∑ bA₂, ∑ m₂, ∑ bM₂, ∑ b₂, ∑ p₂, f a₂ bA₂ m₂ bM₂ b₂ p₂) =
          ∑ a₂, ∑ m₂, ∑ bA₂, ∑ bM₂, ∑ b₂, ∑ p₂, f a₂ bA₂ m₂ bM₂ b₂ p₂ := by
        intro f
        refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
      rw [hcomm]
      simp_rw [hcoll, ← Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hstepB :
        (applyMat (liftB ((rotFromOT12 Q).unitaryB ⟨k, show k < Q.rounds + 2 by omega⟩))
          (applyMat (liftA ((rotFromOT12 Q).unitaryA ⟨k, show k < Q.rounds + 2 by omega⟩)) ψR)).ofLp
          ((a, bA), (m, bM), (b, p)) =
        (applyMat (liftB (Q.unitaryB ⟨k, hlt⟩))
          (applyMat (liftA (Q.unitaryA ⟨k, hlt⟩)) ψQ)).ofLp (a, m, b) *
          ((basisKet false).ofLp bA * ((basisKet false).ofLp bM * plusKet.ofLp p)) := by
      set ϕQ := applyMat (liftA (Q.unitaryA ⟨k, hlt⟩)) ψQ
      set ϕR := applyMat (liftA ((rotFromOT12 Q).unitaryA ⟨k, show k < Q.rounds + 2 by omega⟩)) ψR
      simp only [applyMat_apply, mulVec, dotProduct, liftB_apply, rotFromOT12, hlt, ↓reduceDIte,
        reindex_apply, submatrix_apply, eMB, Equiv.coe_fn_symm_mk, kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
      simp_rw [show ∀ a₁ bA₁ m₁ bM₁ b₁ p₁, ϕR.ofLp ((a₁, bA₁), (m₁, bM₁), (b₁, p₁)) =
        ϕQ.ofLp (a₁, m₁, b₁) *
          ((basisKet false).ofLp bA₁ * ((basisKet false).ofLp bM₁ * plusKet.ofLp p₁)) from hstepA]
      have hcoll : ∀ (m₂ : Q.M) (b₂ : Q.B),
          ∑ a₂ : Q.A, ∑ bA₂ : Bool, ∑ bM₂ : Bool, ∑ p₂ : Bool,
            (if (a, bA) = (a₂, bA₂) then
              Q.unitaryB ⟨k, hlt⟩ (m, b) (m₂, b₂) *
                (if (bM, p) = (bM₂, p₂) then (1 : ℂ) else 0)
              else 0) *
            (ϕQ.ofLp (a₂, m₂, b₂) *
              ((basisKet false).ofLp bA₂ * ((basisKet false).ofLp bM₂ * plusKet.ofLp p₂))) =
          (Q.unitaryB ⟨k, hlt⟩ (m, b) (m₂, b₂) * ϕQ.ofLp (a, m₂, b₂)) *
            ((basisKet false).ofLp bA * ((basisKet false).ofLp bM * plusKet.ofLp p)) := by
        intro m₂ b₂
        have ha : ∀ (a₂ : Q.A) (bA₂ : Bool),
            ∑ bM₂ : Bool, ∑ p₂ : Bool,
              (if (a, bA) = (a₂, bA₂) then
                Q.unitaryB ⟨k, hlt⟩ (m, b) (m₂, b₂) *
                  (if (bM, p) = (bM₂, p₂) then (1 : ℂ) else 0)
                else 0) *
              (ϕQ.ofLp (a₂, m₂, b₂) *
                ((basisKet false).ofLp bA₂ * ((basisKet false).ofLp bM₂ * plusKet.ofLp p₂))) =
            if (a, bA) = (a₂, bA₂) then
              (Q.unitaryB ⟨k, hlt⟩ (m, b) (m₂, b₂) * ϕQ.ofLp (a₂, m₂, b₂)) *
                ((basisKet false).ofLp bA₂ * ((basisKet false).ofLp bM * plusKet.ofLp p))
            else 0 := by
          intro a₂ bA₂
          have hpair : ∑ q : Bool × Bool,
              (if (a, bA) = (a₂, bA₂) then
                Q.unitaryB ⟨k, hlt⟩ (m, b) (m₂, b₂) *
                  (if (bM, p) = q then (1 : ℂ) else 0)
                else 0) *
              (ϕQ.ofLp (a₂, m₂, b₂) *
                ((basisKet false).ofLp bA₂ * ((basisKet false).ofLp q.1 * plusKet.ofLp q.2))) =
              if (a, bA) = (a₂, bA₂) then
                (Q.unitaryB ⟨k, hlt⟩ (m, b) (m₂, b₂) * ϕQ.ofLp (a₂, m₂, b₂)) *
                  ((basisKet false).ofLp bA₂ * ((basisKet false).ofLp bM * plusKet.ofLp p))
              else 0 := by
            by_cases h : (a, bA) = (a₂, bA₂)
            · simp only [h, ite_true, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
                Finset.sum_ite_eq, Finset.mem_univ]
              ring
            · simp [h]
          rwa [Fintype.sum_prod_type] at hpair
        simp_rw [ha]
        have hpair2 : ∑ q : Q.A × Bool,
            (if (a, bA) = q then
              (Q.unitaryB ⟨k, hlt⟩ (m, b) (m₂, b₂) * ϕQ.ofLp (q.1, m₂, b₂)) *
                ((basisKet false).ofLp q.2 * ((basisKet false).ofLp bM * plusKet.ofLp p))
              else 0) =
            (Q.unitaryB ⟨k, hlt⟩ (m, b) (m₂, b₂) * ϕQ.ofLp (a, m₂, b₂)) *
              ((basisKet false).ofLp bA * ((basisKet false).ofLp bM * plusKet.ofLp p)) := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rwa [Fintype.sum_prod_type] at hpair2
      have hcomm : ∀ f : Q.A → Bool → Q.M → Bool → Q.B → Bool → ℂ,
          (∑ a₂, ∑ bA₂, ∑ m₂, ∑ bM₂, ∑ b₂, ∑ p₂, f a₂ bA₂ m₂ bM₂ b₂ p₂) =
          ∑ m₂, ∑ b₂, ∑ a₂, ∑ bA₂, ∑ bM₂, ∑ p₂, f a₂ bA₂ m₂ bM₂ b₂ p₂ := by
        intro f
        trans (∑ a₂, ∑ m₂, ∑ bA₂, ∑ bM₂, ∑ b₂, ∑ p₂, f a₂ bA₂ m₂ bM₂ b₂ p₂)
        · exact Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
        trans (∑ m₂, ∑ a₂, ∑ bA₂, ∑ bM₂, ∑ b₂, ∑ p₂, f a₂ bA₂ m₂ bM₂ b₂ p₂)
        · exact Finset.sum_comm
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        trans (∑ a₂, ∑ bA₂, ∑ b₂, ∑ bM₂, ∑ p₂, f a₂ bA₂ m₂ bM₂ b₂ p₂)
        · exact Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun bA₂ _ => Finset.sum_comm
        trans (∑ a₂, ∑ b₂, ∑ bA₂, ∑ bM₂, ∑ p₂, f a₂ bA₂ m₂ bM₂ b₂ p₂)
        · exact Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
        exact Finset.sum_comm
      rw [hcomm]
      simp_rw [hcoll, ← Finset.sum_mul]
      congr 1
      have hrhs : (∑ a₂ : Q.A, ∑ m₂ : Q.M, ∑ b₂ : Q.B,
          (if a = a₂ then Q.unitaryB ⟨k, hlt⟩ (m, b) (m₂, b₂) else 0) * ϕQ.ofLp (a₂, m₂, b₂)) =
          ∑ m₂ : Q.M, ∑ b₂ : Q.B, Q.unitaryB ⟨k, hlt⟩ (m, b) (m₂, b₂) * ϕQ.ofLp (a, m₂, b₂) := by
        have h1 : ∀ a₂ : Q.A,
            (∑ m₂ : Q.M, ∑ b₂ : Q.B,
              (if a = a₂ then Q.unitaryB ⟨k, hlt⟩ (m, b) (m₂, b₂) else 0) * ϕQ.ofLp (a₂, m₂, b₂)) =
            if a = a₂ then
              ∑ m₂ : Q.M, ∑ b₂ : Q.B, Q.unitaryB ⟨k, hlt⟩ (m, b) (m₂, b₂) * ϕQ.ofLp (a₂, m₂, b₂)
            else 0 := by
          intro a₂
          by_cases h : a = a₂ <;> simp [h]
        simp_rw [h1]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact hrhs.symm
    exact hstepB

private lemma rotFromOT12_finalState_apply (Q : OT12Protocol) (a : Q.A) (bA : Bool) (m : Q.M)
    (bM : Bool) (b : Q.B) (p : Bool) :
    (rotFromOT12 Q).finalState.ofLp ((a, bA), (m, bM), (b, p)) =
      if bA = p ∧ bM = false then
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Q.finalState.ofLp (a, m, b)
      else 0 := by
  rw [TwoPartyProtocol.finalState_eq]
  change (runRounds (Q.rounds + 2) (rotFromOT12 Q).unitaryA (rotFromOT12 Q).unitaryB
    (rotFromOT12 Q).initState).ofLp ((a, bA), (m, bM), (b, p)) = _
  rw [runRounds_succ, runRounds_succ]
  have hnot1 : ¬ (Q.rounds + 1 < Q.rounds) := by omega
  have hne1 : Q.rounds + 1 ≠ Q.rounds := by omega
  have hnot0 : ¬ (Q.rounds < Q.rounds) := by omega
  have hB1 : (rotFromOT12 Q).unitaryB (Fin.last (Q.rounds + 1)) = 1 := by
    simp only [rotFromOT12, Fin.val_last, hnot1, hne1, ↓reduceDIte, ↓reduceIte]
  have hA1 : (rotFromOT12 Q).unitaryA (Fin.last (Q.rounds + 1)) =
      permUnitary (swapA2M2 Q.A Q.M) := by
    simp only [rotFromOT12, Fin.val_last, hnot1, hne1, ↓reduceDIte, ↓reduceIte]
  have hB0 : (rotFromOT12 Q).unitaryB (Fin.last Q.rounds).castSucc =
      permUnitary (cnotB2M2 Q.M Q.B) := by
    simp only [rotFromOT12, Fin.val_castSucc, Fin.val_last, hnot0, ↓reduceDIte, ↓reduceIte]
  have hA0 : (rotFromOT12 Q).unitaryA (Fin.last Q.rounds).castSucc = 1 := by
    simp only [rotFromOT12, Fin.val_castSucc, Fin.val_last, hnot0, ↓reduceDIte, ↓reduceIte]
  rw [hB1, liftB_one, applyMat_one, hA1, applyMat_liftA_permUnitary_apply,
    hB0, applyMat_liftB_permUnitary_apply, hA0, liftA_one, applyMat_one]
  simp only [swapA2M2, cnotB2M2, Equiv.coe_fn_symm_mk]
  have hpre := rotFromOT12_rounds_prefix Q Q.rounds (le_refl _) a bM m (xor bA p) b p
  change (runRounds Q.rounds
    (fun i : Fin Q.rounds => (rotFromOT12 Q).unitaryA ⟨i.val, show i.val < Q.rounds + 2 by omega⟩)
    (fun i : Fin Q.rounds => (rotFromOT12 Q).unitaryB ⟨i.val, show i.val < Q.rounds + 2 by omega⟩)
    (rotFromOT12 Q).initState).ofLp ((a, bM), (m, xor bA p), (b, p)) = _
  rw [hpre]
  have hQ : runRounds Q.rounds (fun i : Fin Q.rounds => Q.unitaryA ⟨i.val, by omega⟩)
      (fun i : Fin Q.rounds => Q.unitaryB ⟨i.val, by omega⟩) Q.initState = Q.finalState := by
    rw [TwoPartyProtocol.finalState_eq]
  rw [hQ]
  simp only [basisKet_apply, plusKet_apply]
  cases bA <;> cases bM <;> cases p <;> simp [mul_comm]

private lemma rotFromOT12_honestProb_eq (Q : OT12Protocol) (oA : Option Bool) (y : Bool) :
    (rotFromOT12 Q).honestProb oA y =
      (1 / 2) * ∑ p : Bool, ∑ az : Bool × Bool, ∑ x : Bool × Bool,
        if (if az.1 = p then some az.2 else none) = oA ∧ (if p then x.2 else x.1) = y then
          Q.honestProb az x
        else 0 := by
  rw [TwoPartyProtocol.honestProb_eq, jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
  have hA : (rotFromOT12 Q).measA.effect oA =
      ∑ azp : (Bool × Bool) × Bool with
          (if azp.1.1 = azp.2 then some azp.1.2 else none) = oA,
        Q.measA.effect azp.1 ⊗ₖ (POVM.basis (ι := Bool)).effect azp.2 := by
    change (((Q.measA.kronecker (POVM.basis (ι := Bool))).map
      (fun ((a, z), p) => if a = p then some z else none)).effect oA) = _
    rw [POVM.map_effect]
    rfl
  have hB : (rotFromOT12 Q).measB.effect y =
      ∑ xp : (Bool × Bool) × Bool with (if xp.2 then xp.1.2 else xp.1.1) = y,
        Q.measB.effect xp.1 ⊗ₖ (POVM.basis (ι := Bool)).effect xp.2 := by
    change (((Q.measB.kronecker (POVM.basis (ι := Bool))).map
      (fun ((x₀, x₁), p) => if p then x₁ else x₀)).effect y) = _
    rw [POVM.map_effect]
    rfl
  rw [hA, hB]
  have hterm : ∀ (az : Bool × Bool) (pA : Bool) (x : Bool × Bool) (pB : Bool),
      (((Q.measA.effect az ⊗ₖ (POVM.basis (ι := Bool)).effect pA) ⊗ₖ
        ((1 : Matrix (Q.M × Bool) (Q.M × Bool) ℂ) ⊗ₖ
          (Q.measB.effect x ⊗ₖ (POVM.basis (ι := Bool)).effect pB))) *
        pureState (rotFromOT12 Q).finalState).trace.re =
      if pA = pB then (1 / 2) * Q.honestProb az x else 0 := by
    intro az pA x pB
    rw [TwoPartyProtocol.honestProb_eq, jointProb_eq_densityProb, POVM.densityProb,
      jointPOVM_effect]
    have hhalf : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      norm_num
    have htr : (((Q.measA.effect az ⊗ₖ (POVM.basis (ι := Bool)).effect pA) ⊗ₖ
          ((1 : Matrix (Q.M × Bool) (Q.M × Bool) ℂ) ⊗ₖ
            (Q.measB.effect x ⊗ₖ (POVM.basis (ι := Bool)).effect pB))) *
          pureState (rotFromOT12 Q).finalState).trace =
        if pA = pB then
          (2⁻¹ : ℂ) * ((Q.measA.effect az ⊗ₖ ((1 : Matrix Q.M Q.M ℂ) ⊗ₖ Q.measB.effect x)) *
            pureState Q.finalState).trace
        else 0 := by
      have hflatL1 : ∀ g : ((Q.A × Bool) × ((Q.M × Bool) × (Q.B × Bool))) → ℂ,
          (∑ i, g i) =
          ∑ a₁ : Q.A, ∑ bA₁ : Bool, ∑ m₁ : Q.M, ∑ bM₁ : Bool, ∑ b₁ : Q.B, ∑ p₁ : Bool,
            g ((a₁, bA₁), ((m₁, bM₁), (b₁, p₁))) := fun g => by
        simp only [Fintype.sum_prod_type]
      have hflatR1 : ∀ g : (Q.A × (Q.M × Q.B)) → ℂ,
          (∑ i, g i) = ∑ a₁ : Q.A, ∑ m₁ : Q.M, ∑ b₁ : Q.B, g (a₁, (m₁, b₁)) := fun g => by
        simp only [Fintype.sum_prod_type]
      have hdiag : ∀ (a₁ : Q.A) (bA₁ : Bool) (m₁ : Q.M) (bM₁ : Bool) (b₁ : Q.B) (p₁ : Bool),
          (((Q.measA.effect az ⊗ₖ (POVM.basis (ι := Bool)).effect pA) ⊗ₖ
            ((1 : Matrix (Q.M × Bool) (Q.M × Bool) ℂ) ⊗ₖ
              (Q.measB.effect x ⊗ₖ (POVM.basis (ι := Bool)).effect pB))) *
            pureState (rotFromOT12 Q).finalState).diag ((a₁, bA₁), ((m₁, bM₁), (b₁, p₁))) =
          if bA₁ = pA ∧ p₁ = pB ∧ pA = pB ∧ bM₁ = false then
            (2⁻¹ : ℂ) * ((Q.measA.effect az ⊗ₖ ((1 : Matrix Q.M Q.M ℂ) ⊗ₖ Q.measB.effect x)) *
              pureState Q.finalState).diag (a₁, (m₁, b₁))
          else 0 := by
        intro a₁ bA₁ m₁ bM₁ b₁ p₁
        simp only [Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
          Matrix.one_apply, POVM.basis_effect, Matrix.single_apply, pureState_apply]
        rw [hflatL1, hflatR1]
        by_cases hcond : bA₁ = pA ∧ p₁ = pB ∧ pA = pB ∧ bM₁ = false
        · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
          simp only [and_self, ite_true, true_and]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          have hbA2 : ∀ bA₂ : Bool,
              (∑ m₂ : Q.M, ∑ bM₂ : Bool, ∑ b₂ : Q.B, ∑ p₂ : Bool,
                ((Q.measA.effect az a₁ a₂ * (if bA₁ = bA₂ then (1 : ℂ) else 0)) *
                  ((if (m₁, false) = (m₂, bM₂) then 1 else 0) *
                    (Q.measB.effect x b₁ b₂ * (if bA₁ = p₂ then 1 else 0)))) *
                ((rotFromOT12 Q).finalState.ofLp ((a₂, bA₂), (m₂, bM₂), b₂, p₂) *
                  star ((rotFromOT12 Q).finalState.ofLp ((a₁, bA₁), (m₁, false), b₁, bA₁)))) =
              if bA₂ = bA₁ then
                (2⁻¹ : ℂ) * ∑ m₂ : Q.M, ∑ b₂ : Q.B,
                  (Q.measA.effect az a₁ a₂ * ((if m₁ = m₂ then (1 : ℂ) else 0) *
                    Q.measB.effect x b₁ b₂)) *
                  (Q.finalState.ofLp (a₂, m₂, b₂) * star (Q.finalState.ofLp (a₁, m₁, b₁)))
              else 0 := by
            intro bA₂
            by_cases h1 : bA₂ = bA₁
            · subst h1
              simp only [ite_true, mul_one]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m₂ _ => ?_
              have hbM2 : ∀ bM₂ : Bool,
                  (∑ b₂ : Q.B, ∑ p₂ : Bool,
                    (Q.measA.effect az a₁ a₂ *
                      ((if (m₁, false) = (m₂, bM₂) then (1 : ℂ) else 0) *
                        (Q.measB.effect x b₁ b₂ * (if bA₂ = p₂ then 1 else 0)))) *
                    ((rotFromOT12 Q).finalState.ofLp ((a₂, bA₂), (m₂, bM₂), b₂, p₂) *
                      star ((rotFromOT12 Q).finalState.ofLp ((a₁, bA₂), (m₁, false), b₁, bA₂)))) =
                  if bM₂ = false then
                    (2⁻¹ : ℂ) * ∑ b₂ : Q.B,
                      (Q.measA.effect az a₁ a₂ * ((if m₁ = m₂ then (1 : ℂ) else 0) *
                        Q.measB.effect x b₁ b₂)) *
                      (Q.finalState.ofLp (a₂, m₂, b₂) * star (Q.finalState.ofLp (a₁, m₁, b₁)))
                  else 0 := by
                intro bM₂
                by_cases h2 : bM₂ = false
                · subst h2
                  simp only [ite_true]
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b₂ _ => ?_
                  have hp2 : ∀ p₂ : Bool,
                      ((Q.measA.effect az a₁ a₂ *
                        ((if (m₁, false) = (m₂, false) then (1 : ℂ) else 0) *
                          (Q.measB.effect x b₁ b₂ * (if bA₂ = p₂ then 1 else 0)))) *
                      ((rotFromOT12 Q).finalState.ofLp ((a₂, bA₂), (m₂, false), b₂, p₂) *
                        star ((rotFromOT12 Q).finalState.ofLp ((a₁, bA₂), (m₁, false), b₁, bA₂)))) =
                      if p₂ = bA₂ then
                        (2⁻¹ : ℂ) * ((Q.measA.effect az a₁ a₂ *
                          ((if m₁ = m₂ then (1 : ℂ) else 0) * Q.measB.effect x b₁ b₂)) *
                          (Q.finalState.ofLp (a₂, m₂, b₂) *
                            star (Q.finalState.ofLp (a₁, m₁, b₁))))
                      else 0 := by
                    intro p₂
                    by_cases h3 : p₂ = bA₂
                    · subst h3
                      rw [rotFromOT12_finalState_apply, rotFromOT12_finalState_apply]
                      simp only [ite_true, and_self, mul_one, Prod.mk.injEq, and_true, star_mul]
                      calc (Q.measA.effect az a₁ a₂ *
                              ((if m₁ = m₂ then (1 : ℂ) else 0) * Q.measB.effect x b₁ b₂)) *
                            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Q.finalState.ofLp (a₂, m₂, b₂) *
                              (star (Q.finalState.ofLp (a₁, m₁, b₁)) *
                                star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
                          = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                              ((Q.measA.effect az a₁ a₂ *
                                ((if m₁ = m₂ then (1 : ℂ) else 0) * Q.measB.effect x b₁ b₂)) *
                              (Q.finalState.ofLp (a₂, m₂, b₂) *
                                star (Q.finalState.ofLp (a₁, m₁, b₁)))) := by ring
                        _ = _ := by rw [hhalf]
                    · have h3' : bA₂ ≠ p₂ := Ne.symm h3
                      simp [h3, h3']
                  rw [Finset.sum_congr rfl fun p₂ _ => hp2 p₂]
                  simp [Finset.sum_ite_eq']
                · simp [h2]
              rw [Finset.sum_congr rfl fun bM₂ _ => hbM2 bM₂]
              simp
            · have h1' : bA₁ ≠ bA₂ := Ne.symm h1
              simp [h1, h1']
          rw [Finset.sum_congr rfl fun bA₂ _ => hbA2 bA₂]
          simp [Finset.sum_ite_eq']
        · simp only [hcond, ite_false]
          refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun bA₂ _ =>
            Finset.sum_eq_zero fun m₂ _ => Finset.sum_eq_zero fun bM₂ _ =>
            Finset.sum_eq_zero fun b₂ _ => Finset.sum_eq_zero fun p₂ _ => ?_
          rw [rotFromOT12_finalState_apply, rotFromOT12_finalState_apply]
          by_cases h1 : pA = bA₁
          · by_cases h2 : pB = p₁
            · by_cases h3 : bA₁ = p₁
              · have h4 : bM₁ ≠ false := fun hb =>
                  hcond ⟨h1.symm, h2.symm, h1.trans (h3.trans h2.symm), hb⟩
                simp [h4]
              · simp [h3]
            · simp [h2]
          · simp [h1]
      rw [Matrix.trace, hflatL1]
      simp_rw [hdiag]
      by_cases hp : pA = pB
      · subst hp
        simp only [ite_true, true_and]
        rw [Matrix.trace, hflatR1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        have h1 : ∀ bA₁ : Bool,
            (∑ m₁ : Q.M, ∑ bM₁ : Bool, ∑ b₁ : Q.B, ∑ p₁ : Bool,
              if bA₁ = pA ∧ p₁ = pA ∧ bM₁ = false then
                (2⁻¹ : ℂ) * ((Q.measA.effect az ⊗ₖ ((1 : Matrix Q.M Q.M ℂ) ⊗ₖ Q.measB.effect x)) *
                  pureState Q.finalState).diag (a₁, (m₁, b₁))
              else 0) =
            if bA₁ = pA then
              (2⁻¹ : ℂ) * ∑ m₁ : Q.M, ∑ b₁ : Q.B,
                ((Q.measA.effect az ⊗ₖ ((1 : Matrix Q.M Q.M ℂ) ⊗ₖ Q.measB.effect x)) *
                  pureState Q.finalState).diag (a₁, (m₁, b₁))
            else 0 := by
          intro bA₁
          by_cases hbA : bA₁ = pA
          · subst hbA
            simp only [ite_true, true_and]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            have h2 : ∀ bM₁ : Bool,
                (∑ b₁ : Q.B, ∑ p₁ : Bool,
                  if p₁ = bA₁ ∧ bM₁ = false then
                    (2⁻¹ : ℂ) * ((Q.measA.effect az ⊗ₖ
                      ((1 : Matrix Q.M Q.M ℂ) ⊗ₖ Q.measB.effect x)) *
                      pureState Q.finalState).diag (a₁, (m₁, b₁))
                  else 0) =
                if bM₁ = false then
                  (2⁻¹ : ℂ) * ∑ b₁ : Q.B,
                    ((Q.measA.effect az ⊗ₖ ((1 : Matrix Q.M Q.M ℂ) ⊗ₖ Q.measB.effect x)) *
                      pureState Q.finalState).diag (a₁, (m₁, b₁))
                else 0 := by
              intro bM₁
              by_cases hbM : bM₁ = false
              · subst hbM
                simp only [ite_true, and_true, Finset.sum_ite_eq', Finset.mem_univ, Finset.mul_sum]
              · simp [hbM]
            simp_rw [h2]
            simp
          · simp [hbA]
        rw [Finset.sum_congr rfl fun bA₁ _ => h1 bA₁]
        simp [Finset.sum_ite_eq']
      · simp only [hp, ite_false]
        refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun bA₁ _ =>
          Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun bM₁ _ =>
          Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun p₁ _ => ?_
        simp
    rw [htr]
    split_ifs
    · simp only [Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_ofNat, Complex.inv_im]
      ring
    · simp
  have hdist :
      (((∑ azp : (Bool × Bool) × Bool with
          (if azp.1.1 = azp.2 then some azp.1.2 else none) = oA,
            Q.measA.effect azp.1 ⊗ₖ (POVM.basis (ι := Bool)).effect azp.2) ⊗ₖ
        ((1 : Matrix (Q.M × Bool) (Q.M × Bool) ℂ) ⊗ₖ
          (∑ xp : (Bool × Bool) × Bool with (if xp.2 then xp.1.2 else xp.1.1) = y,
            Q.measB.effect xp.1 ⊗ₖ (POVM.basis (ι := Bool)).effect xp.2))) *
        pureState (rotFromOT12 Q).finalState).trace.re =
      ∑ azp : (Bool × Bool) × Bool with
          (if azp.1.1 = azp.2 then some azp.1.2 else none) = oA,
        ∑ xp : (Bool × Bool) × Bool with (if xp.2 then xp.1.2 else xp.1.1) = y,
          (((Q.measA.effect azp.1 ⊗ₖ (POVM.basis (ι := Bool)).effect azp.2) ⊗ₖ
            ((1 : Matrix (Q.M × Bool) (Q.M × Bool) ℂ) ⊗ₖ
              (Q.measB.effect xp.1 ⊗ₖ (POVM.basis (ι := Bool)).effect xp.2))) *
            pureState (rotFromOT12 Q).finalState).trace.re := by
    have hk1 : ∀ (s : Finset ((Bool × Bool) × Bool)) (f : (Bool × Bool) × Bool →
          Matrix (Q.B × Bool) (Q.B × Bool) ℂ),
        (1 : Matrix (Q.M × Bool) (Q.M × Bool) ℂ) ⊗ₖ (∑ i ∈ s, f i) =
        ∑ i ∈ s, (1 : Matrix (Q.M × Bool) (Q.M × Bool) ℂ) ⊗ₖ f i := by
      intro s f
      ext ⟨m₁, b₁⟩ ⟨m₂, b₂⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
    have hk2 : ∀ (s₁ : Finset ((Bool × Bool) × Bool)) (s₂ : Finset ((Bool × Bool) × Bool))
        (f : (Bool × Bool) × Bool → Matrix (Q.A × Bool) (Q.A × Bool) ℂ)
        (g : (Bool × Bool) × Bool →
          Matrix ((Q.M × Bool) × (Q.B × Bool)) ((Q.M × Bool) × (Q.B × Bool)) ℂ),
        (∑ i ∈ s₁, f i) ⊗ₖ (∑ j ∈ s₂, g j) = ∑ i ∈ s₁, ∑ j ∈ s₂, f i ⊗ₖ g j := by
      intro s₁ s₂ f g
      ext ⟨a₁, mb₁⟩ ⟨a₂, mb₂⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul_sum]
    rw [hk1, hk2, Finset.sum_mul, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun azp _ => ?_
    rw [Finset.sum_mul, trace_sum, Complex.re_sum]
  rw [hdist]
  simp_rw [hterm]
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  have hreord :
      (∑ az : Bool × Bool, ∑ pA : Bool,
        if (if az.1 = pA then some az.2 else none) = oA then
          ∑ x : Bool × Bool, ∑ pB : Bool,
            if (if pB then x.2 else x.1) = y then
              if pA = pB then (1 / 2) * Q.honestProb az x else 0
            else 0
        else 0) =
      ∑ p : Bool, (1 / 2) * ∑ az : Bool × Bool, ∑ x : Bool × Bool,
        if (if az.1 = p then some az.2 else none) = oA ∧ (if p then x.2 else x.1) = y then
          Q.honestProb az x
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun az _ => ?_
    rw [Finset.mul_sum]
    by_cases hA : (if az.1 = p then some az.2 else none) = oA
    · simp only [hA, ite_true, true_and]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner : (∑ pB : Bool,
          if (if pB then x.2 else x.1) = y then
            if p = pB then (1 / 2) * Q.honestProb az x else 0
          else 0) =
          if (if p then x.2 else x.1) = y then (1 / 2) * Q.honestProb az x else 0 := by
        cases p <;> simp
      rw [hinner]
      split_ifs <;> ring
    · simp [hA]
  simpa only [Fintype.sum_prod_type] using hreord

/-- Completeness of Reduction 1 (`main.tex:359`): if `Q` is a complete 1-out-of-2 OT protocol,
then `rotFromOT12 Q` is a complete Rabin OT protocol. -/
theorem rotFromOT12_complete {Q : OT12Protocol} (hQ : IsOT12Complete Q) :
    IsROTComplete (rotFromOT12 Q) := by
  have hwrong : ∀ a z x₀ x₁ : Bool, z ≠ (if a then x₁ else x₀) →
      Q.honestProb (a, z) (x₀, x₁) = 0 := by
    have hsum := Q.sum_honestProb
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
    have h000 := hQ false false false
    have h001 := hQ false false true
    have h010 := hQ false true false
    have h011 := hQ false true true
    have h100 := hQ true false false
    have h101 := hQ true false true
    have h110 := hQ true true false
    have h111 := hQ true true true
    simp only [Bool.false_eq_true, ↓reduceIte] at h000 h001 h010 h011 h100 h101 h110 h111
    have hnn : ∀ a z x₀ x₁ : Bool, 0 ≤ Q.honestProb (a, z) (x₀, x₁) :=
      fun a z x₀ x₁ => Q.honestProb_nonneg (a, z) (x₀, x₁)
    intro a z x₀ x₁ hne
    cases a <;> cases z <;> cases x₀ <;> cases x₁ <;>
      first
      | exact absurd rfl hne
      | linarith [hnn false false false false, hnn false false false true,
          hnn false false true false, hnn false false true true,
          hnn false true false false, hnn false true false true,
          hnn false true true false, hnn false true true true,
          hnn true false false false, hnn true false false true,
          hnn true false true false, hnn true false true true,
          hnn true true false false, hnn true true false true,
          hnn true true true false, hnn true true true true]
  constructor
  · intro y
    rw [rotFromOT12_honestProb_eq]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have h000 := hQ false false false; have h001 := hQ false false true
    have h010 := hQ false true false; have h011 := hQ false true true
    have h100 := hQ true false false; have h101 := hQ true false true
    have h110 := hQ true true false; have h111 := hQ true true true
    simp only [Bool.false_eq_true, ↓reduceIte] at h000 h001 h010 h011 h100 h101 h110 h111
    cases y <;> simp [h000, h001, h010, h011, h100, h101, h110, h111] <;> norm_num
  · intro y
    rw [rotFromOT12_honestProb_eq]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have h000 := hQ false false false; have h001 := hQ false false true
    have h010 := hQ false true false; have h011 := hQ false true true
    have h100 := hQ true false false; have h101 := hQ true false true
    have h110 := hQ true true false; have h111 := hQ true true true
    simp only [Bool.false_eq_true, ↓reduceIte] at h000 h001 h010 h011 h100 h101 h110 h111
    have w1 := hwrong false true false false (by decide)
    have w2 := hwrong false true false true (by decide)
    have w3 := hwrong false false true false (by decide)
    have w4 := hwrong false false true true (by decide)
    have w5 := hwrong true true false false (by decide)
    have w6 := hwrong true false false true (by decide)
    have w7 := hwrong true true true false (by decide)
    have w8 := hwrong true false true true (by decide)
    cases y <;> simp [h000, h001, h010, h011, h100, h101, h110, h111,
      w1, w2, w3, w4, w5, w6, w7, w8] <;> norm_num

end Reduction1

end Papers.arxiv_2507_04015
