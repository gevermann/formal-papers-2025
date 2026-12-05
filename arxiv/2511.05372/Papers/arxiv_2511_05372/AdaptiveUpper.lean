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

public import Papers.arxiv_2511_05372.Defs
import Papers.arxiv_2511_05372.NonAdaptiveReduction
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Adaptive Phase Estimation Upper Bounds

This module formalizes the two-stage adaptive quantum phase-estimation algorithms of Sections 2.1
and 3.1 of Noah Linden and Ronald de Wolf, *Adaptive quantum phase estimation can be better than
non-adaptive* (`arXiv:2511.05372`):

- `adaptive_generalPhase_upper_bound`: explicit `AdaptiveProtocol` with an intermediate projective
  measurement learning the leading `ℓ` bits `r : Fin (2^ℓ)` in `2^ℓ - 1` queries, followed by
  classical branching on `r` executing `2^{k - 1 - v_2(r + 1)} ≤ 2^{k - 1}` queries to distinguish
  `r · 2^{-ℓ}` from `r · 2^{-ℓ} + (r + 1) · 2^{-k}`, achieving worst-case error at most
  `4π² · 2^{4ℓ} / 4^k` in `(2^ℓ - 1) + 2^{k - 1}` total queries.
- `adaptive_fourPhase_upper_bound`: specialized to `fourPhaseSet k` (`3 ≤ k`) using
  `1 + 2^{k - 1}` queries with error at most `64 π² / 4^k`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_05372

open scoped Matrix ComplexOrder Kronecker BigOperators
open Cslib.Quantum

section AdaptiveUpperBounds

/-- Swap `(false, false)` with `(true, true)` on basis index `w : Fin M` whenever `t < w.1`. -/
private def stage1SwapPerm (M t : ℕ) : Equiv.Perm ((Bool × Bool) × Fin M) where
  toFun p :=
    if t < p.2.1 then
      match p.1 with
      | (false, false) => ((true, true), p.2)
      | (true, true) => ((false, false), p.2)
      | ab => (ab, p.2)
    else p
  invFun p :=
    if t < p.2.1 then
      match p.1 with
      | (false, false) => ((true, true), p.2)
      | (true, true) => ((false, false), p.2)
      | ab => (ab, p.2)
    else p
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, w⟩
    by_cases h : t < w.1
    · cases a <;> cases b <;> simp [h]
    · simp [h]
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, w⟩
    by_cases h : t < w.1
    · cases a <;> cases b <;> simp [h]
    · simp [h]

private noncomputable def stage1SwapUnitary (M t : ℕ) :
    Matrix ((Bool × Bool) × Fin M) ((Bool × Bool) × Fin M) ℂ :=
  Matrix.of fun p q ↦ if stage1SwapPerm M t q = p then 1 else 0

private theorem stage1SwapUnitary_mem (M t : ℕ) :
    stage1SwapUnitary M t ∈ Matrix.unitaryGroup ((Bool × Bool) × Fin M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stage1SwapUnitary, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (stage1SwapPerm M t p)]
  · by_cases hpq : p = q
    · subst hpq; simp
    · have hne : stage1SwapPerm M t q ≠ stage1SwapPerm M t p :=
        fun h ↦ hpq ((stage1SwapPerm M t).injective h.symm)
      simp [hpq, hne]
  · intro r _ hr; simp [Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem applyMatrix_stage1Swap_query_swap (M t : ℕ) (φ : ℝ)
    (ψ : EuclideanSpace ℂ ((Bool × Bool) × Fin M))
    (hsupp : ∀ p : (Bool × Bool) × Fin M, p.1 ≠ (false, false) → ψ.ofLp p = 0) :
    applyMatrix (stage1SwapUnitary M t)
      (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ))
        (applyMatrix (stage1SwapUnitary M t) ψ)) =
      WithLp.toLp 2 fun p : (Bool × Bool) × Fin M ↦
        if p.1 = (false, false) then
          (if t < p.2.1 then phaseExp φ else 1) * ψ.ofLp p
        else 0 := by
  have hperm : ∀ v : EuclideanSpace ℂ ((Bool × Bool) × Fin M), ∀ p,
      (applyMatrix (stage1SwapUnitary M t) v).ofLp p = v.ofLp ((stage1SwapPerm M t).symm p) := by
    intro v p
    rw [applyMatrix_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ((stage1SwapPerm M t).symm p)]
    · simp [stage1SwapUnitary]
    · intro q _ hq
      have hne : stage1SwapPerm M t q ≠ p := fun h ↦ hq (by rw [← h, Equiv.symm_apply_apply])
      simp [stage1SwapUnitary, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext ⟨⟨a, b⟩, w⟩
  rw [hperm, ctrlPhaseGate_kronecker_one, applyMatrix_diagonal, hperm]
  have hinv : ∀ p, (stage1SwapPerm M t).symm ((stage1SwapPerm M t).symm p) = p := fun p ↦ by
    change (stage1SwapPerm M t) ((stage1SwapPerm M t).symm p) = p
    exact Equiv.apply_symm_apply _ _
  rw [hinv]
  cases a <;> cases b
  · by_cases hw : t < w.1 <;> simp [stage1SwapPerm, hw]
  · have h2 : ((false, true) : Bool × Bool) ≠ (false, false) := by decide
    rw [hsupp ((false, true), w) h2, mul_zero]; rfl
  · have h2 : ((true, false) : Bool × Bool) ≠ (false, false) := by decide
    rw [hsupp ((true, false), w) h2, mul_zero]; rfl
  · have h2 : ((true, true) : Bool × Bool) ≠ (false, false) := by decide
    rw [hsupp ((true, true), w) h2, mul_zero]; rfl

/-- Stage-1 prefix of `AdaptiveProtocol`: applies `m` queries indexed by `t = 0, …, m - 1`,
multiplying coordinate `((false, false), w)` by `e^{2π i min(w, m) φ}`. -/
private noncomputable def stage1Prefix {F : Finset ℝ} (M : ℕ) :
    (m : ℕ) → {N : ℕ} → AdaptiveProtocol F (Fin M) N → AdaptiveProtocol F (Fin M) (N + m)
  | 0, _, next => next
  | m + 1, _, next =>
      AdaptiveProtocol.applyUnitary (stage1SwapUnitary M m) (stage1SwapUnitary_mem M m)
        (AdaptiveProtocol.query
          (AdaptiveProtocol.applyUnitary (stage1SwapUnitary M m) (stage1SwapUnitary_mem M m)
            (stage1Prefix M m next)))

private theorem outcomeProb_stage1Prefix {F : Finset ℝ} (M : ℕ) :
    ∀ (m : ℕ) {N : ℕ} (next : AdaptiveProtocol F (Fin M) N) (φ : ℝ)
      (ψ : EuclideanSpace ℂ ((Bool × Bool) × Fin M)) (f : F),
      (∀ p : (Bool × Bool) × Fin M, p.1 ≠ (false, false) → ψ.ofLp p = 0) →
      (stage1Prefix M m next).outcomeProb φ ψ f =
        next.outcomeProb φ (WithLp.toLp 2 fun p : (Bool × Bool) × Fin M ↦
          if p.1 = (false, false) then phaseExp (((min p.2.1 m : ℕ) : ℝ) * φ) * ψ.ofLp p
          else 0) f := by
  intro m
  induction m with
  | zero =>
    intro N next φ ψ f hsupp
    have hEq : (WithLp.toLp 2 fun p : (Bool × Bool) × Fin M ↦
          if p.1 = (false, false) then phaseExp (((min p.2.1 0 : ℕ) : ℝ) * φ) * ψ.ofLp p
          else 0) = ψ := by
      ext p
      by_cases hp : p.1 = (false, false)
      · simp [hp]
      · simp [hp, hsupp p hp]
    rw [hEq]
    rfl
  | succ m ih =>
    intro N next φ ψ f hsupp
    conv_lhs => unfold stage1Prefix
    rw [AdaptiveProtocol.outcomeProb_applyUnitary, AdaptiveProtocol.outcomeProb_query,
      AdaptiveProtocol.outcomeProb_applyUnitary, applyMatrix_stage1Swap_query_swap M m φ ψ hsupp]
    let ψ' : EuclideanSpace ℂ ((Bool × Bool) × Fin M) :=
      WithLp.toLp 2 fun p : (Bool × Bool) × Fin M ↦
        if p.1 = (false, false) then (if m < p.2.1 then phaseExp φ else 1) * ψ.ofLp p else 0
    have hsupp' : ∀ p : (Bool × Bool) × Fin M, p.1 ≠ (false, false) → ψ'.ofLp p = 0 := by
      intro p hp; simp [ψ', hp]
    rw [ih next φ ψ' f hsupp']
    congr 1
    ext p
    by_cases hp : p.1 = (false, false)
    · simp only [ψ', hp, ↓reduceIte]
      by_cases hm : m < p.2.1
      · have h1 : min p.2.1 m = m := Nat.min_eq_right (le_of_lt hm)
        have h2 : min p.2.1 (m + 1) = m + 1 := Nat.min_eq_right hm
        simp only [hm, ↓reduceIte]
        rw [h1, h2, ← mul_assoc, ← phaseExp_add]
        congr 2
        push_cast; ring
      · have h1 : min p.2.1 m = p.2.1 := Nat.min_eq_left (by omega)
        have h2 : min p.2.1 (m + 1) = p.2.1 := Nat.min_eq_left (by omega)
        simp only [hm, ↓reduceIte, one_mul]
        rw [h1, h2]
    · simp [hp]

/-- Self-adjoint unitary on `Bool × Bool` acting as a Hadamard gate on the span of
`{(false, false), (true, true)}` and as the identity on `{(false, true), (true, false)}`. -/
private noncomputable def hadamardDiagGate : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun a b ↦
    match a, b with
    | (false, false), (false, false) => ((Real.sqrt 2 : ℂ)⁻¹)
    | (false, false), (true, true) => ((Real.sqrt 2 : ℂ)⁻¹)
    | (true, true), (false, false) => ((Real.sqrt 2 : ℂ)⁻¹)
    | (true, true), (true, true) => -((Real.sqrt 2 : ℂ)⁻¹)
    | (false, true), (false, true) => 1
    | (true, false), (true, false) => 1
    | _, _ => 0

private theorem hadamardDiagGate_mem :
    hadamardDiagGate ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp [hadamardDiagGate] <;> linear_combination 2 * h2

/-- **Section 3.1 (general adaptive upper bound on `F_ℓ`)**: for every `1 ≤ ℓ` and `2ℓ + 1 ≤ k`,
there exists a genuine two-stage `AdaptiveProtocol` (using an intermediate projective measurement
and classical branching on the `ℓ`-bit outcome `r : Fin (2^ℓ)`) using `(2^ℓ - 1) + 2^{k - 1}`
controlled-`U_φ` queries and achieving worst-case error probability at most
`4π² · 2^{4ℓ} / 4^k`. -/
theorem adaptive_generalPhase_upper_bound {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 2 * ℓ + 1 ≤ k) :
    ∃ (ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × Fin (2 ^ ℓ)))
      (_ : ‖ψ₀‖ = 1)
      (P : AdaptiveProtocol (generalPhaseSet ℓ k) (Fin (2 ^ ℓ)) ((2 ^ ℓ - 1) + 2 ^ (k - 1))),
      P.HasErrorAtMost ψ₀ (4 * Real.pi ^ 2 * (2 : ℝ) ^ (4 * ℓ) / (4 : ℝ) ^ k) := by
  let M : ℕ := 2 ^ ℓ
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  -- Initial normalized state `|(false, false)⟩ ⊗ 2^{-ℓ/2} ∑_j |j⟩`
  let ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × Fin M) :=
    WithLp.toLp 2 fun p ↦ if p.1 = (false, false) then ((Real.sqrt (M : ℝ) : ℂ)⁻¹) else 0
  have hψ₀ : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ((false, false) : Bool × Bool)]
      · simp only [ψ₀, ↓reduceIte, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hMpos.le,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ hMpos.ne'
      · intro ab _ hab; simp [ψ₀, hab]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg ψ₀]
  -- Stage 1 inverse QFT unitary `I ⊗ Q_ℓᴴ`
  let Vqft : Matrix ((Bool × Bool) × Fin M) ((Bool × Bool) × Fin M) ℂ :=
    (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ (qftMatrix ℓ)ᴴ
  have hVqft : Vqft ∈ Matrix.unitaryGroup ((Bool × Bool) × Fin M) ℂ := by
    have hQ := Matrix.mem_unitaryGroup_iff'.mp (qftMatrix_mem_unitaryGroup ℓ)
    rw [Matrix.star_eq_conjTranspose] at hQ
    have hQh : (qftMatrix ℓ)ᴴ ∈ Matrix.unitaryGroup (Fin M) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact hQ
    exact kronecker_mem_unitaryGroup (one_mem _) hQh
  -- Intermediate projective Kraus operators measuring register `Fin M`
  let K : Fin M → Matrix ((Bool × Bool) × Fin M) ((Bool × Bool) × Fin M) ℂ := fun r ↦
    Matrix.diagonal fun p ↦ if p.2 = r then (1 : ℂ) else 0
  have hK_herm : ∀ r : Fin M, (K r)ᴴ = K r := by
    intro r
    ext p q
    simp only [K, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; split_ifs <;> simp
    · have hqp : q ≠ p := Ne.symm hpq
      simp [hpq, hqp]
  have hK : ∑ r : Fin M, (K r)ᴴ * K r = 1 := by
    ext p q
    simp_rw [hK_herm]
    simp only [Matrix.sum_apply, K, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hpq]
  -- Stage 2 Hadamard on `(Bool × Bool)` tensor identity on `Fin M`
  let Vhad : Matrix ((Bool × Bool) × Fin M) ((Bool × Bool) × Fin M) ℂ :=
    hadamardDiagGate ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)
  have hVhad : Vhad ∈ Matrix.unitaryGroup ((Bool × Bool) × Fin M) ℂ :=
    kronecker_mem_unitaryGroup hadamardDiagGate_mem (one_mem _)
  -- Branch-dependent query count `m(r) = 2^{k - 1 - v_2(r + 1)} ≤ 2^{k - 1}`
  let aOf : Fin M → ℕ := fun r ↦ (r.1 + 1).factorization 2
  have haOf_le : ∀ r : Fin M, aOf r ≤ ℓ := by
    intro r
    have hpow_dvd : 2 ^ aOf r ∣ r.1 + 1 := Nat.ordProj_dvd (r.1 + 1) 2
    have hle : 2 ^ aOf r ≤ r.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpow_dvd
    have hle2 : 2 ^ aOf r ≤ 2 ^ ℓ := le_trans hle r.2
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle2
  let mOf : Fin M → ℕ := fun r ↦ 2 ^ (k - 1 - aOf r)
  have hmOf_le : ∀ r : Fin M, mOf r ≤ 2 ^ (k - 1) := fun r ↦
    Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  -- Final computational-basis POVM on branch `r` decoding `(false, false)` vs `(true, true)`
  let finalPOVM : Fin M → POVM (generalPhaseSet ℓ k) ((Bool × Bool) × Fin M) := fun r ↦
    let fL : generalPhaseSet ℓ k := ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left r.2⟩
    let fR : generalPhaseSet ℓ k :=
      ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ + ((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k, mem_generalPhaseSet_right r.2⟩
    let P0 : Matrix ((Bool × Bool) × Fin M) ((Bool × Bool) × Fin M) ℂ :=
      Matrix.diagonal fun p ↦ if p.1 = (false, false) then 1 else 0
    let P1 : Matrix ((Bool × Bool) × Fin M) ((Bool × Bool) × Fin M) ℂ :=
      Matrix.diagonal fun p ↦ if p.1 = (false, false) then 0 else 1
    let decodeB : Bool → generalPhaseSet ℓ k := fun b ↦ if b then fR else fL
    let Mbool : POVM Bool ((Bool × Bool) × Fin M) :=
      { effect := fun b ↦ if b then P1 else P0
        posSemidef := fun b ↦ by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, P0]
            rw [Matrix.posSemidef_diagonal_iff]
            intro p; split_ifs <;> simp
          · simp only [↓reduceIte, P1]
            rw [Matrix.posSemidef_diagonal_iff]
            intro p; split_ifs <;> simp
        sum_effect := by
          rw [Fintype.sum_bool]
          ext p q
          simp only [Matrix.add_apply, P0, P1, Matrix.diagonal_apply, Matrix.one_apply,
            ↓reduceIte, Bool.false_eq_true]
          by_cases hpq : p = q
          · subst hpq; by_cases hp : p.1 = (false, false) <;> simp [hp]
          · simp [hpq] }
    Mbool.map decodeB
  -- Branch `r` sub-protocol of exact budget `2^(k - 1)`
  let branchProt : Fin M → AdaptiveProtocol (generalPhaseSet ℓ k) (Fin M) (2 ^ (k - 1)) := fun r ↦
    have hbudget : 0 + mOf r + (2 ^ (k - 1) - mOf r) = 2 ^ (k - 1) := by
      have := hmOf_le r; omega
    hbudget ▸
      AdaptiveProtocol.applyUnitary Vhad hVhad
        (AdaptiveProtocol.padMany (2 ^ (k - 1) - mOf r)
          (AdaptiveProtocol.queryPow (mOf r)
            (AdaptiveProtocol.applyUnitary Vhad hVhad
              (AdaptiveProtocol.halt (finalPOVM r)))))
  -- Full protocol: Stage 1 (`2^ℓ - 1` queries) → inverse QFT → intermediate measurement → Stage 2
  have htotal : 2 ^ (k - 1) + (2 ^ ℓ - 1) = (2 ^ ℓ - 1) + 2 ^ (k - 1) := Nat.add_comm _ _
  let P : AdaptiveProtocol (generalPhaseSet ℓ k) (Fin M) ((2 ^ ℓ - 1) + 2 ^ (k - 1)) :=
    htotal ▸ stage1Prefix M (2 ^ ℓ - 1)
      (AdaptiveProtocol.applyUnitary Vqft hVqft
        (AdaptiveProtocol.measure (Fin M) K hK branchProt))
  refine ⟨ψ₀, hψ₀, P, ?_⟩
  rw [AdaptiveProtocol.hasErrorAtMost_iff]
  have hcast_prob : ∀ {a b : ℕ} (h : a = b) (Q : AdaptiveProtocol (generalPhaseSet ℓ k) (Fin M) a)
      (φ : ℝ) (ψ : EuclideanSpace ℂ ((Bool × Bool) × Fin M)) (f : generalPhaseSet ℓ k),
      (h ▸ Q).outcomeProb φ ψ f = Q.outcomeProb φ ψ f := by
    rintro a _ rfl Q φ ψ f; rfl
  -- Stage-2 outcome probability on a single-branch post-measurement state `c • |00, r⟩`
  have hstage2_prob : ∀ (r : Fin M) (φ : ℝ) (c : ℂ) (f : generalPhaseSet ℓ k),
      let ψr : EuclideanSpace ℂ ((Bool × Bool) × Fin M) :=
        WithLp.toLp 2 fun p ↦ if p = ((false, false), r) then c else 0
      (branchProt r).outcomeProb φ ψr f =
        ‖c‖ ^ 2 *
          ((if f = ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left r.2⟩ then
              ‖(1 + phaseExp ((mOf r : ℝ) * φ)) / 2‖ ^ 2 else 0) +
           (if f = ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ + ((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k,
                mem_generalPhaseSet_right r.2⟩ then
              ‖(1 - phaseExp ((mOf r : ℝ) * φ)) / 2‖ ^ 2 else 0)) := by
    intro r φ c f ψr
    dsimp only [branchProt]
    rw [hcast_prob, AdaptiveProtocol.outcomeProb_applyUnitary, AdaptiveProtocol.outcomeProb_padMany,
      AdaptiveProtocol.outcomeProb_queryPow, AdaptiveProtocol.outcomeProb_applyUnitary,
      AdaptiveProtocol.outcomeProb_halt]
    have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)
    let ψ1 := applyMatrix Vhad ψr
    let ψ2 := applyMatrix (ctrlPhaseGate ((mOf r : ℝ) * φ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) ψ1
    let ψ3 := applyMatrix Vhad ψ2
    have hψ1 : ∀ ab w, ψ1.ofLp (ab, w) =
        if w = r then
          match ab with
          | (false, false) => ((Real.sqrt 2 : ℂ)⁻¹) * c
          | (true, true) => ((Real.sqrt 2 : ℂ)⁻¹) * c
          | _ => 0
        else 0 := by
      intro ab w
      dsimp only [ψ1]
      rw [applyMatrix_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (((false, false) : Bool × Bool), r)]
      · simp only [ψr, ↓reduceIte, Vhad, Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases hwr : w = r
        · subst hwr
          rcases ab with ⟨a, b⟩
          cases a <;> cases b <;> simp [hadamardDiagGate]
        · simp [hwr]
      · intro q _ hq; simp [ψr, hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hψ2 : ∀ ab w, ψ2.ofLp (ab, w) =
        if w = r then
          match ab with
          | (false, false) => ((Real.sqrt 2 : ℂ)⁻¹) * c
          | (true, true) => phaseExp ((mOf r : ℝ) * φ) * (((Real.sqrt 2 : ℂ)⁻¹) * c)
          | _ => 0
        else 0 := by
      intro ab w
      dsimp only [ψ2]
      rw [ctrlPhaseGate_kronecker_one, applyMatrix_diagonal, hψ1]
      by_cases hwr : w = r
      · subst hwr; rcases ab with ⟨a, b⟩; cases a <;> cases b <;> simp
      · simp [hwr]
    have hψ3 : ∀ ab w, ψ3.ofLp (ab, w) =
        if w = r then
          match ab with
          | (false, false) => c * ((1 + phaseExp ((mOf r : ℝ) * φ)) / 2)
          | (true, true) => c * ((1 - phaseExp ((mOf r : ℝ) * φ)) / 2)
          | _ => 0
        else 0 := by
      intro ab w
      dsimp only [ψ3]
      rw [applyMatrix_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      have hsum_w : ∀ ab' : Bool × Bool, ∑ w' : Fin M,
          Vhad (ab, w) (ab', w') * ψ2.ofLp (ab', w') =
          hadamardDiagGate ab ab' * ψ2.ofLp (ab', w) := by
        intro ab'
        rw [Finset.sum_eq_single w]
        · simp [Vhad]
        · intro w' _ hw'; simp [Vhad, Ne.symm hw']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hsum_w, hψ2]
      by_cases hwr : w = r
      · subst hwr
        simp only [↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool]
        rcases ab with ⟨a, b⟩
        cases a <;> cases b <;>
          simp only [hadamardDiagGate, Matrix.of_apply, zero_mul, mul_zero, add_zero, zero_add]
        · linear_combination c * (1 + phaseExp ((mOf w : ℝ) * φ)) * h2
        · linear_combination c * (1 - phaseExp ((mOf w : ℝ) * φ)) * h2
      · simp [hwr]
    have hdiag0 : (∑ p : (Bool × Bool) × Fin M,
        star (ψ3.ofLp p) * ((if p.1 = (false, false) then (1 : ℂ) else 0) * ψ3.ofLp p)).re =
        ‖c‖ ^ 2 * ‖(1 + phaseExp ((mOf r : ℝ) * φ)) / 2‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ((false, false) : Bool × Bool)]
      · rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte, one_mul, hψ3, Complex.star_def, Complex.conj_mul', norm_mul]
          rw [← Complex.ofReal_pow, Complex.ofReal_re, mul_pow]
        · intro w _ hw; simp [hψ3, hw]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ab _ hab; simp [hab]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdiag1 : (∑ p : (Bool × Bool) × Fin M,
        star (ψ3.ofLp p) * ((if p.1 = (false, false) then (0 : ℂ) else 1) * ψ3.ofLp p)).re =
        ‖c‖ ^ 2 * ‖(1 - phaseExp ((mOf r : ℝ) * φ)) / 2‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ((true, true) : Bool × Bool)]
      · rw [Finset.sum_eq_single r]
        · simp only [Bool.true_eq_false, Prod.mk.injEq, and_self, ↓reduceIte, one_mul, hψ3,
            Complex.star_def, Complex.conj_mul', norm_mul]
          rw [← Complex.ofReal_pow, Complex.ofReal_re, mul_pow]
        · intro w _ hw; simp [hψ3, hw]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ab _ hab
        rcases ab with ⟨a, b⟩
        cases a <;> cases b
        · simp
        · simp [hψ3]
        · simp [hψ3]
        · exact absurd rfl hab
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [finalPOVM]
    simp only [POVM.prob, POVM.map_effect, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    have hsum_b : ∀ g : Bool → ℝ,
        (∑ b ∈ Finset.univ.filter (fun b : Bool ↦
          (if b then
            (⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ + ((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k,
              mem_generalPhaseSet_right r.2⟩ : generalPhaseSet ℓ k)
          else ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left r.2⟩) = f), g b) =
        (if f = ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left r.2⟩ then g false else 0) +
        (if f = ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ + ((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k,
            mem_generalPhaseSet_right r.2⟩ then g true else 0) := by
      intro g
      rw [Finset.sum_filter, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, eq_comm (b := f)]
      ring
    rw [hsum_b]
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply]
    rw [hdiag0, hdiag1]
    split_ifs <;> ring
  -- Evaluate Stage 1 + inverse QFT + Kraus measurement `K r` on `ψ₀`
  have hstage1_full : ∀ (φ : ℝ) (f : generalPhaseSet ℓ k),
      P.outcomeProb φ ψ₀ f =
        ∑ r : Fin M,
          ‖(((M : ℂ)⁻¹) * ∑ j : Fin M,
            phaseExp ((j.1 : ℝ) * (φ - (r.1 : ℝ) / (2 : ℝ) ^ ℓ)))‖ ^ 2 *
          ((if f = ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left r.2⟩ then
              ‖(1 + phaseExp ((mOf r : ℝ) * φ)) / 2‖ ^ 2 else 0) +
           (if f = ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ + ((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k,
                mem_generalPhaseSet_right r.2⟩ then
              ‖(1 - phaseExp ((mOf r : ℝ) * φ)) / 2‖ ^ 2 else 0)) := by
    intro φ f
    dsimp only [P]
    rw [hcast_prob]
    have hsupp0 : ∀ p : (Bool × Bool) × Fin M, p.1 ≠ (false, false) → ψ₀.ofLp p = 0 := by
      intro p hp; simp [ψ₀, hp]
    rw [outcomeProb_stage1Prefix M (2 ^ ℓ - 1) _ φ ψ₀ f hsupp0,
      AdaptiveProtocol.outcomeProb_applyUnitary, AdaptiveProtocol.outcomeProb_measure]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsq_inv : ((Real.sqrt (M : ℝ) : ℂ)⁻¹) * ((Real.sqrt (M : ℝ) : ℂ)⁻¹) =
        ((M : ℂ)⁻¹) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hMpos.le]
      push_cast; rfl
    let c : ℂ := ((M : ℂ)⁻¹) * ∑ j : Fin M, phaseExp ((j.1 : ℝ) * (φ - (r.1 : ℝ) / (2 : ℝ) ^ ℓ))
    have hpost : applyMatrix (K r)
        (applyMatrix Vqft
          (WithLp.toLp 2 fun p : (Bool × Bool) × Fin M ↦
            if p.1 = (false, false) then
              phaseExp (((min p.2.1 (2 ^ ℓ - 1) : ℕ) : ℝ) * φ) * ψ₀.ofLp p
            else 0)) =
        WithLp.toLp 2 fun p : (Bool × Bool) × Fin M ↦ if p = ((false, false), r) then c else 0 := by
      ext ⟨ab, w⟩
      simp only [K, applyMatrix_diagonal]
      by_cases hwr : w = r
      · subst hwr
        simp only [↓reduceIte, one_mul, Prod.mk.injEq, and_true]
        rw [applyMatrix_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ab]
        · by_cases hab : ab = (false, false)
          · subst hab
            simp only [ψ₀, ↓reduceIte, Vqft, Matrix.kroneckerMap_apply,
              Matrix.one_apply, one_mul, Matrix.conjTranspose_apply, qftMatrix_apply,
              Nat.cast_mul]
            have hterm : ∀ j : Fin M,
                star (((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹) *
                  phaseExp ((j.1 : ℝ) * (w.1 : ℝ) / (2 : ℝ) ^ ℓ)) *
                  (phaseExp (((min j.1 (2 ^ ℓ - 1) : ℕ) : ℝ) * φ) * ((Real.sqrt (M : ℝ) : ℂ)⁻¹)) =
                ((M : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * (φ - (w.1 : ℝ) / (2 : ℝ) ^ ℓ)) := by
              intro j
              have hmin : min j.1 (2 ^ ℓ - 1) = j.1 := Nat.min_eq_left (by omega)
              rw [hmin, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
                ← Complex.star_def, star_phaseExp]
              calc
                ((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹) *
                    phaseExp (-((j.1 : ℝ) * (w.1 : ℝ) / (2 : ℝ) ^ ℓ)) *
                    (phaseExp ((j.1 : ℝ) * φ) * ((Real.sqrt (M : ℝ) : ℂ)⁻¹))
                  = (((Real.sqrt (M : ℝ) : ℂ)⁻¹) * ((Real.sqrt (M : ℝ) : ℂ)⁻¹)) *
                      (phaseExp (-((j.1 : ℝ) * (w.1 : ℝ) / (2 : ℝ) ^ ℓ)) *
                        phaseExp ((j.1 : ℝ) * φ)) := by
                      dsimp [M]; push_cast; ring
                _ = ((M : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * (φ - (w.1 : ℝ) / (2 : ℝ) ^ ℓ)) := by
                      rw [hsq_inv, ← phaseExp_add]
                      congr 2; ring
            simp_rw [hterm, ← Finset.mul_sum]
            rfl
          · simp only [hab, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        · intro ab' _ hab'; simp [Vqft, Ne.symm hab']
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hwr]
    rw [hpost]
    exact hstage2_prob r φ c f
  -- Phase evaluations: `mOf r * (r / 2^ℓ)` is an integer; `mOf r * ((r + 1) / 2^k)` is half-integer
  have hmOf_int : ∀ r : Fin M, phaseExp ((mOf r : ℝ) * ((r.1 : ℝ) / (2 : ℝ) ^ ℓ)) = 1 := by
    intro r
    have ha := haOf_le r
    have hle : ℓ ≤ k - 1 - aOf r := by omega
    have hdvd : 2 ^ ℓ ∣ mOf r := Nat.pow_dvd_pow 2 hle
    rcases hdvd with ⟨q, hq⟩
    have hval : (mOf r : ℝ) * ((r.1 : ℝ) / (2 : ℝ) ^ ℓ) = ((q * r.1 : ℕ) : ℤ) := by
      rw [hq]
      push_cast
      have hne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
      field_simp
    rw [hval, phaseExp_int]
  have hmOf_half : ∀ r : Fin M,
      phaseExp ((mOf r : ℝ) * (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) = -1 := by
    intro r
    have ha := haOf_le r
    have hpow_dvd : 2 ^ aOf r ∣ r.1 + 1 := Nat.ordProj_dvd (r.1 + 1) 2
    let u : ℕ := (r.1 + 1) / 2 ^ aOf r
    have hu_eq : r.1 + 1 = 2 ^ aOf r * u := (Nat.mul_div_cancel' hpow_dvd).symm
    have hu_odd : Odd u := by
      have hndvd : ¬ (2 ∣ u) := by
        intro h2u
        have hdvd_succ : 2 ^ (aOf r + 1) ∣ r.1 + 1 := by
          rcases h2u with ⟨v, hv⟩
          refine ⟨v, ?_⟩
          rw [hu_eq, hv, pow_succ]; ring
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
          (Nat.succ_ne_zero r.1)).mp hdvd_succ
        dsimp [aOf] at hle; omega
      rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) hndvd
      · exact ⟨u / 2, by omega⟩
    rcases hu_odd with ⟨q, hq⟩
    have hval : (mOf r : ℝ) * (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) = (q : ℤ) + 1 / 2 := by
      have hpow_k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1 - aOf r) * (2 : ℝ) ^ aOf r * 2 := by
        have hk_eq : k = (k - 1 - aOf r) + aOf r + 1 := by omega
        conv_lhs => rw [hk_eq, pow_succ, pow_add]
      dsimp [mOf]
      rw [hu_eq, hq, hpow_k]
      push_cast
      have h1 : (2 : ℝ) ^ (k - 1 - aOf r) ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ aOf r ≠ 0 := by positivity
      field_simp
    rw [hval, phaseExp_add, phaseExp_int, one_mul, phaseExp_half]
  -- Verify worst-case error on every `φ ∈ generalPhaseSet ℓ k`
  rintro ⟨φ, hφ⟩
  rw [AdaptiveProtocol.errorProb_eq, hstage1_full]
  rcases (mem_generalPhaseSet_iff ℓ k φ).mp hφ with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · -- Case 1: `φ = r / 2^ℓ` — exact recovery (`error = 0`)
    let rF : Fin M := ⟨r, hr⟩
    have hge := Finset.single_le_sum (f := fun q : Fin M ↦
        ‖(((M : ℂ)⁻¹) * ∑ j : Fin M,
          phaseExp ((j.1 : ℝ) * ((r : ℝ) / (2 : ℝ) ^ ℓ - (q.1 : ℝ) / (2 : ℝ) ^ ℓ)))‖ ^ 2 *
        ((if (⟨(r : ℝ) / (2 : ℝ) ^ ℓ, hφ⟩ : generalPhaseSet ℓ k) =
            ⟨(q.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left q.2⟩ then
            ‖(1 + phaseExp ((mOf q : ℝ) * ((r : ℝ) / (2 : ℝ) ^ ℓ))) / 2‖ ^ 2 else 0) +
         (if (⟨(r : ℝ) / (2 : ℝ) ^ ℓ, hφ⟩ : generalPhaseSet ℓ k) =
            ⟨(q.1 : ℝ) / (2 : ℝ) ^ ℓ + ((q.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k,
              mem_generalPhaseSet_right q.2⟩ then
            ‖(1 - phaseExp ((mOf q : ℝ) * ((r : ℝ) / (2 : ℝ) ^ ℓ))) / 2‖ ^ 2 else 0)))
      (fun q _ ↦ by positivity) (Finset.mem_univ rF)
    have hterm1 : ‖(((M : ℂ)⁻¹) * ∑ j : Fin M,
        phaseExp ((j.1 : ℝ) * ((r : ℝ) / (2 : ℝ) ^ ℓ - (rF.1 : ℝ) / (2 : ℝ) ^ ℓ)))‖ ^ 2 = 1 := by
      simp only [rF, sub_self, mul_zero, phaseExp_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hne : (M : ℂ) ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hne, norm_one, one_pow]
    have hterm2 : (1 + phaseExp ((mOf rF : ℝ) * ((r : ℝ) / (2 : ℝ) ^ ℓ))) / 2 = 1 := by
      have h := hmOf_int rF
      dsimp only [rF] at h
      rw [h]; norm_num
    have heq_f : (⟨(r : ℝ) / (2 : ℝ) ^ ℓ, hφ⟩ : generalPhaseSet ℓ k) =
        ⟨(rF.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left rF.2⟩ := Subtype.ext rfl
    rw [hterm1, heq_f, hterm2, norm_one, one_pow, one_mul] at hge
    simp only [↓reduceIte] at hge
    have hnn : 0 ≤ (if (⟨(rF.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left rF.2⟩ :
          generalPhaseSet ℓ k) =
        ⟨(rF.1 : ℝ) / (2 : ℝ) ^ ℓ + ((rF.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k,
          mem_generalPhaseSet_right rF.2⟩ then
        ‖(1 - phaseExp ((mOf rF : ℝ) * ((r : ℝ) / (2 : ℝ) ^ ℓ))) / 2‖ ^ 2 else 0) := by
      split_ifs <;> positivity
    linarith [show (0 : ℝ) ≤ 4 * Real.pi ^ 2 * (2 : ℝ) ^ (4 * ℓ) / (4 : ℝ) ^ k by positivity]
  · -- Case 2: `φ = r / 2^ℓ + (r + 1) / 2^k` — error `≤ 4π² · 2^{4ℓ} / 4^k`
    let rF : Fin M := ⟨r, hr⟩
    let δ : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k
    have hge := Finset.single_le_sum (f := fun q : Fin M ↦
        ‖(((M : ℂ)⁻¹) * ∑ j : Fin M,
          phaseExp ((j.1 : ℝ) * (((r : ℝ) / (2 : ℝ) ^ ℓ + δ) - (q.1 : ℝ) / (2 : ℝ) ^ ℓ)))‖ ^ 2 *
        ((if (⟨(r : ℝ) / (2 : ℝ) ^ ℓ + δ, hφ⟩ : generalPhaseSet ℓ k) =
            ⟨(q.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left q.2⟩ then
            ‖(1 + phaseExp ((mOf q : ℝ) * ((r : ℝ) / (2 : ℝ) ^ ℓ + δ))) / 2‖ ^ 2 else 0) +
         (if (⟨(r : ℝ) / (2 : ℝ) ^ ℓ + δ, hφ⟩ : generalPhaseSet ℓ k) =
            ⟨(q.1 : ℝ) / (2 : ℝ) ^ ℓ + ((q.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k,
              mem_generalPhaseSet_right q.2⟩ then
            ‖(1 - phaseExp ((mOf q : ℝ) * ((r : ℝ) / (2 : ℝ) ^ ℓ + δ))) / 2‖ ^ 2 else 0)))
      (fun q _ ↦ by positivity) (Finset.mem_univ rF)
    have hphase_m : phaseExp ((mOf rF : ℝ) * ((r : ℝ) / (2 : ℝ) ^ ℓ + δ)) = -1 := by
      rw [mul_add, phaseExp_add]
      have h1 := hmOf_int rF
      have h2 := hmOf_half rF
      dsimp only [rF, δ] at h1 h2 ⊢
      rw [h1, h2, one_mul]
    have heq_f : (⟨(r : ℝ) / (2 : ℝ) ^ ℓ + δ, hφ⟩ : generalPhaseSet ℓ k) =
        ⟨(rF.1 : ℝ) / (2 : ℝ) ^ ℓ + ((rF.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k,
          mem_generalPhaseSet_right rF.2⟩ := Subtype.ext rfl
    have hsub_eq : (r : ℝ) / (2 : ℝ) ^ ℓ + δ - (rF.1 : ℝ) / (2 : ℝ) ^ ℓ = δ := by
      dsimp only [rF]; ring
    rw [hsub_eq, heq_f, hphase_m] at hge
    simp only [↓reduceIte] at hge
    have h2div : ‖(1 - (-1 : ℂ)) / 2‖ ^ 2 = 1 := by
      have : (1 - (-1 : ℂ)) / 2 = 1 := by norm_num
      rw [this, norm_one, one_pow]
    rw [h2div] at hge
    have hnn : 0 ≤ (if (⟨(rF.1 : ℝ) / (2 : ℝ) ^ ℓ + ((rF.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k,
          mem_generalPhaseSet_right rF.2⟩ : generalPhaseSet ℓ k) =
        ⟨(rF.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left rF.2⟩ then
        ‖(1 + (-1 : ℂ)) / 2‖ ^ 2 else 0) := by
      split_ifs <;> positivity
    have havg := avg_phaseExp_norm_sq_ge (M := M) (by positivity) δ
    have hsq_le : (2 * Real.pi * (M : ℝ) * δ) ^ 2 ≤
        4 * Real.pi ^ 2 * (2 : ℝ) ^ (4 * ℓ) / (4 : ℝ) ^ k := by
      have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hr
      have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hnum : 2 * Real.pi * (M : ℝ) * δ ≤
          2 * Real.pi * (2 : ℝ) ^ (2 * ℓ) / (2 : ℝ) ^ k := by
        have hpow : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (2 * ℓ) := by
          rw [← pow_add, two_mul]
        calc
          2 * Real.pi * (M : ℝ) * δ
            = (2 * Real.pi * (2 : ℝ) ^ ℓ / (2 : ℝ) ^ k) * ((r + 1 : ℕ) : ℝ) := by
                dsimp [M, δ]; push_cast; ring
          _ ≤ (2 * Real.pi * (2 : ℝ) ^ ℓ / (2 : ℝ) ^ k) * (2 : ℝ) ^ ℓ := by gcongr
          _ = 2 * Real.pi * (2 : ℝ) ^ (2 * ℓ) / (2 : ℝ) ^ k := by rw [← hpow]; ring
      have hnn0 : 0 ≤ 2 * Real.pi * (M : ℝ) * δ := by positivity
      calc
        (2 * Real.pi * (M : ℝ) * δ) ^ 2
          ≤ (2 * Real.pi * (2 : ℝ) ^ (2 * ℓ) / (2 : ℝ) ^ k) ^ 2 := by gcongr
        _ = 4 * Real.pi ^ 2 * (2 : ℝ) ^ (4 * ℓ) / (4 : ℝ) ^ k := by
            rw [div_pow, h4k, mul_pow, mul_pow, ← pow_mul]; ring_nf
    have hprob_lb : 1 - 4 * Real.pi ^ 2 * (2 : ℝ) ^ (4 * ℓ) / (4 : ℝ) ^ k ≤
        ‖(((M : ℂ)⁻¹) * ∑ j : Fin M, phaseExp ((j.1 : ℝ) * δ))‖ ^ 2 := by linarith
    have hmul_le : ‖(((M : ℂ)⁻¹) * ∑ j : Fin M, phaseExp ((j.1 : ℝ) * δ))‖ ^ 2 * 1 ≤
        ‖(((M : ℂ)⁻¹) * ∑ j : Fin M, phaseExp ((j.1 : ℝ) * δ))‖ ^ 2 *
          ((if (⟨(rF.1 : ℝ) / (2 : ℝ) ^ ℓ + ((rF.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k,
              mem_generalPhaseSet_right rF.2⟩ : generalPhaseSet ℓ k) =
            ⟨(rF.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left rF.2⟩ then
            ‖(1 + (-1 : ℂ)) / 2‖ ^ 2 else 0) + 1) := by
      nlinarith [sq_nonneg ‖(((M : ℂ)⁻¹) * ∑ j : Fin M, phaseExp ((j.1 : ℝ) * δ))‖]
    linarith

/-- **Section 2.1 (4-phase adaptive upper bound)**: for every `3 ≤ k`, there exists an
`AdaptiveProtocol` for `fourPhaseSet k` using `1 + 2^{k - 1}` controlled-`U_φ` queries with
worst-case error probability at most `64 π² / 4^k` (`O(4^{-k})`). -/
theorem adaptive_fourPhase_upper_bound {k : ℕ} (hk : 3 ≤ k) :
    ∃ (ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × Fin 2))
      (_ : ‖ψ₀‖ = 1)
      (P : AdaptiveProtocol (fourPhaseSet k) (Fin 2) (1 + 2 ^ (k - 1))),
      P.HasErrorAtMost ψ₀ (64 * Real.pi ^ 2 / (4 : ℝ) ^ k) := by
  have htr : ∀ {F₁ F₂ : Finset ℝ} {a b : ℕ} {κ : ℝ}, F₁ = F₂ → a = b →
      (∃ (ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × Fin (2 ^ 1))) (_ : ‖ψ₀‖ = 1)
        (P : AdaptiveProtocol F₁ (Fin (2 ^ 1)) a), P.HasErrorAtMost ψ₀ κ) →
      ∃ (ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × Fin 2)) (_ : ‖ψ₀‖ = 1)
        (P : AdaptiveProtocol F₂ (Fin 2) b), P.HasErrorAtMost ψ₀ κ := by
    rintro _ _ _ _ _ rfl rfl h; exact h
  have hconst : 4 * Real.pi ^ 2 * (2 : ℝ) ^ (4 * 1) / (4 : ℝ) ^ k =
      64 * Real.pi ^ 2 / (4 : ℝ) ^ k := by norm_num; ring
  have hex := adaptive_generalPhase_upper_bound (ℓ := 1) (k := k) le_rfl hk
  rw [hconst] at hex
  exact htr (generalPhaseSet_one_eq_fourPhaseSet k) (by omega) hex

end AdaptiveUpperBounds

end Papers.arxiv_2511_05372
