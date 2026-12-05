module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Wu, Guangxu Yang, Penghui Yao, "A
   Lifting Theorem for Hybrid Classical-Quantum Communication Complexity", arXiv:2511.17227,
   https://arxiv.org/abs/2511.17227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17227.QuantumComm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Discrepancy Bound for Entanglement-Assisted Quantum Communication

Unconditional proof under standard Lean axioms of **Theorem 2.6 (`thm:discrepancy_bound`,
[She11, Theorem 2.8])** from `contents/prelim.tex` of arXiv:2511.17227:
for any finite `U, V`, `{±1}`-valued `F : U → V → ℝ`, real matrix `Ψ : Matrix U V ℝ`, and
`ε ≥ 0`, every `t`-round entanglement-assisted quantum communication protocol computing `F` with
error `ε` satisfies
`⟨F, Ψ⟩ - 2 ε ‖Ψ‖₁ ≤ 3 · 2^t · ‖Ψ‖ · √(|U| · |V|)`,
and hence
`Q^*_ε(F) ≥ log₂ ((⟨F, Ψ⟩ - 2 ε ‖Ψ‖₁) / (3 ‖Ψ‖ √(|U| · |V|)))`.
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace QuantumProtocol

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

section GeneralizedDiscrepancy

variable {t : ℕ} (P : QuantumProtocol U V t)

/-- Number of Alice turns (even indices `0, 2, ...`) among the first `r` rounds. -/
private def aliceTurns (r : ℕ) : ℕ := (r + 1) / 2

/-- Number of Bob turns (odd indices `1, 3, ...`) among the first `r` rounds. -/
private def bobTurns (r : ℕ) : ℕ := r / 2

private theorem aliceTurns_add_bobTurns (r : ℕ) : aliceTurns r + bobTurns r = r := by
  unfold aliceTurns bobTurns; omega

/-- The channel bit after `r` rounds for a history `h : BitString r` (`false` when `r = 0`). -/
private def lastBit : (r : ℕ) → BitString r → Bool
  | 0, _ => false
  | r + 1, h => h (Fin.last r)

/-- Alice's operator `A_h(u) : ℂ^{Fin dim} → ℂ^{U × Fin dim}` along channel history `h`. -/
private def aliceOp : (r : ℕ) → r ≤ t → BitString r → U →
    Matrix (U × Fin P.dim) (Fin P.dim) ℂ
  | 0, _, _, u => Matrix.of fun a w => if a = (u, w) then 1 else 0
  | r + 1, hr, h, u =>
    let prev := aliceOp r (Nat.le_of_succ_le hr) (Fin.init h) u
    if r % 2 = 0 then
      let cPrev := lastBit r (Fin.init h)
      let cNew := h (Fin.last r)
      (Matrix.of fun a a' => P.aliceU ⟨r, hr⟩ (a, cNew) (a', cPrev)) * prev
    else prev

/-- Bob's operator `B_h(v) : ℂ^{Fin dim} → ℂ^{V × Fin dim}` along channel history `h`. -/
private def bobOp : (r : ℕ) → r ≤ t → BitString r → V →
    Matrix (V × Fin P.dim) (Fin P.dim) ℂ
  | 0, _, _, v => Matrix.of fun b w => if b = (v, w) then 1 else 0
  | r + 1, hr, h, v =>
    let prev := bobOp r (Nat.le_of_succ_le hr) (Fin.init h) v
    if r % 2 = 0 then prev
    else
      let cPrev := lastBit r (Fin.init h)
      let cNew := h (Fin.last r)
      (Matrix.of fun b b' => P.bobU ⟨r, hr⟩ (cNew, b) (cPrev, b')) * prev

/-- Helper equivalence splitting `BitString (r + 1)` into `BitString r × Bool`. -/
private def snocEquiv (r : ℕ) : BitString (r + 1) ≃ BitString r × Bool where
  toFun h := (Fin.init h, h (Fin.last r))
  invFun p := Fin.snoc p.1 p.2
  left_inv h := Fin.snoc_init_self h
  right_inv p := Prod.ext (by simp) (by simp)

private theorem snocEquiv_symm_apply (r : ℕ) (p : BitString r × Bool) :
    (snocEquiv r).symm p = Fin.snoc p.1 p.2 := rfl

private theorem sum_filter_lastBit_succ {β : Type*} [AddCommMonoid β] (r : ℕ) (c : Bool)
    (g : BitString (r + 1) → β) :
    (∑ h : BitString (r + 1) with lastBit (r + 1) h = c, g h) =
      ∑ h' : BitString r, g (Fin.snoc h' c) := by
  rw [Finset.sum_filter, ← Fintype.sum_equiv (snocEquiv r).symm _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.sum_eq_single c]
  · simp [snocEquiv, lastBit]
  · intro c' _ hc'; simp [snocEquiv, lastBit, hc']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Yao–Kremer state decomposition** (`r ≤ t`): the state after `r` rounds splits as a sum over
channel histories `h ∈ {0, 1}^r` ending in `c` of Alice-local times Bob-local operators acting on
the entangled state. -/
private theorem stateAfter_eq_sum_ops (u : U) (v : V) :
    ∀ (r : ℕ) (hr : r ≤ t) (a : U × Fin P.dim) (c : Bool) (b : V × Fin P.dim),
      P.stateAfter u v r hr (a, c, b) =
        ∑ h : BitString r with lastBit r h = c,
          ∑ w : Fin P.dim, P.ent w * aliceOp P r hr h u a w * bobOp P r hr h v b w := by
  intro r
  induction r with
  | zero =>
    intro hr a c b
    simp only [stateAfter_zero, initState_apply, lastBit, aliceOp, bobOp, Matrix.of_apply]
    by_cases hc : c = false
    · subst hc
      simp only [Finset.filter_true, Finset.univ_unique, Finset.sum_singleton]
      rcases a with ⟨u', wA⟩; rcases b with ⟨v', wB⟩
      by_cases hcond : u' = u ∧ v' = v ∧ wA = wB
      · rcases hcond with ⟨rfl, rfl, rfl⟩
        simp only [true_and, ↓reduceIte]
        rw [Finset.sum_eq_single wA]
        · simp
        · intro w _ hw; simp [Ne.symm hw]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [and_true, hcond, ↓reduceIte]
        symm
        exact Finset.sum_eq_zero fun w _ => by
          by_cases h1 : (u', wA) = (u, w)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
            have h2 : (v', wB) ≠ (v, wA) := fun h =>
              hcond ⟨rfl, (Prod.mk.inj h).1, (Prod.mk.inj h).2.symm⟩
            simp [h2]
          · simp [h1]
    · simp [hc]
  | succ r ih =>
    intro hr a c b
    have hr' : r ≤ t := Nat.le_of_succ_le hr
    rw [sum_filter_lastBit_succ, stateAfter_succ]
    split_ifs with hpar
    · simp only [applyAlice_apply, ih hr', aliceOp, bobOp, hpar, ↓reduceIte, Fin.init_snoc,
        Fin.snoc_last, Matrix.mul_apply, Matrix.of_apply]
      calc ∑ a' : U × Fin P.dim, ∑ c' : Bool, P.aliceU ⟨r, hr⟩ (a, c) (a', c') *
            ∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim, P.ent w * aliceOp P r hr' h' u a' w * bobOp P r hr' h' v b w
          = ∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim,
                P.ent w * (∑ a' : U × Fin P.dim, P.aliceU ⟨r, hr⟩ (a, c) (a', c') *
                  aliceOp P r hr' h' u a' w) * bobOp P r hr' h' v b w := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c' _ => ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            simp only [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a' _ => by ring
        _ = ∑ h' : BitString r, ∑ w : Fin P.dim,
              P.ent w * (∑ a' : U × Fin P.dim,
                P.aliceU ⟨r, hr⟩ (a, c) (a', lastBit r h') * aliceOp P r hr' h' u a' w) *
                bobOp P r hr' h' v b w := by
            calc ∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
                  ∑ w : Fin P.dim,
                    P.ent w * (∑ a' : U × Fin P.dim, P.aliceU ⟨r, hr⟩ (a, c) (a', c') *
                      aliceOp P r hr' h' u a' w) * bobOp P r hr' h' v b w
                = ∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
                    ∑ w : Fin P.dim,
                      P.ent w * (∑ a' : U × Fin P.dim,
                        P.aliceU ⟨r, hr⟩ (a, c) (a', lastBit r h') * aliceOp P r hr' h' u a' w) *
                        bobOp P r hr' h' v b w :=
                  Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun h' hh' => by
                    rw [(Finset.mem_filter.mp hh').2]
              _ = _ := Finset.sum_fiberwise (Finset.univ : Finset (BitString r)) (lastBit r) _
    · simp only [applyBob_apply, ih hr', aliceOp, bobOp, hpar, ↓reduceIte, Fin.init_snoc,
        Fin.snoc_last, Matrix.mul_apply, Matrix.of_apply]
      calc ∑ c' : Bool, ∑ b' : V × Fin P.dim, P.bobU ⟨r, hr⟩ (c, b) (c', b') *
            ∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim, P.ent w * aliceOp P r hr' h' u a w * bobOp P r hr' h' v b' w
          = ∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim,
                P.ent w * aliceOp P r hr' h' u a w *
                  (∑ b' : V × Fin P.dim, P.bobU ⟨r, hr⟩ (c, b) (c', b') *
                    bobOp P r hr' h' v b' w) := by
            refine Finset.sum_congr rfl fun c' _ => ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            refine Finset.sum_congr rfl fun b' _ => by ring
        _ = ∑ h' : BitString r, ∑ w : Fin P.dim,
              P.ent w * aliceOp P r hr' h' u a w *
                (∑ b' : V × Fin P.dim,
                  P.bobU ⟨r, hr⟩ (c, b) (lastBit r h', b') * bobOp P r hr' h' v b' w) := by
            calc ∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
                  ∑ w : Fin P.dim,
                    P.ent w * aliceOp P r hr' h' u a w *
                      (∑ b' : V × Fin P.dim, P.bobU ⟨r, hr⟩ (c, b) (c', b') *
                        bobOp P r hr' h' v b' w)
                = ∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
                    ∑ w : Fin P.dim,
                      P.ent w * aliceOp P r hr' h' u a w *
                        (∑ b' : V × Fin P.dim,
                          P.bobU ⟨r, hr⟩ (c, b) (lastBit r h', b') * bobOp P r hr' h' v b' w) :=
                  Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun h' hh' => by
                    rw [(Finset.mem_filter.mp hh').2]
              _ = _ := Finset.sum_fiberwise (Finset.univ : Finset (BitString r)) (lastBit r) _

/-- Any complex matrix `M` satisfying `Mᴴ * M = 1` preserves the Euclidean norm squared. -/
private theorem sum_norm_sq_mulVec_of_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) (v : ι → ℂ) :
    ∑ p : ι, ‖(M *ᵥ v) p‖ ^ 2 = ∑ p : ι, ‖v p‖ ^ 2 := by
  have hnorm_C :
      (∑ p : ι, starRingEnd ℂ ((M *ᵥ v) p) * (M *ᵥ v) p) =
      ∑ p : ι, starRingEnd ℂ (v p) * v p := by
    calc ∑ p, starRingEnd ℂ ((M *ᵥ v) p) * (M *ᵥ v) p
        = ∑ p, (∑ x, starRingEnd ℂ (v x) * Mᴴ x p) * (∑ y, M p y * v y) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply,
            Complex.star_def, mul_comm]
      _ = ∑ x, ∑ y, starRingEnd ℂ (v x) * (∑ p, Mᴴ x p * M p y) * v y := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ x, starRingEnd ℂ (v x) * v x := by
          simp only [← Matrix.mul_apply, hM, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hre := congrArg Complex.re hnorm_C
  have hterm (x : ℂ) : (starRingEnd ℂ x * x).re = ‖x‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [Complex.re_sum, hterm] using hre

/-- Gram upper bound for Alice's operators:
`∑_{h : lastBit h = c} ‖A_hᴴ z‖² ≤ 2^{bobTurns r} ‖z‖²`. -/
private theorem sum_norm_sq_aliceOp_conjTranspose (u : U) :
    ∀ (r : ℕ) (hr : r ≤ t) (c : Bool) (z : U × Fin P.dim → ℂ),
      ∑ h : BitString r with lastBit r h = c, ∑ w : Fin P.dim,
          ‖((aliceOp P r hr h u)ᴴ *ᵥ z) w‖ ^ 2 ≤
        (2 : ℝ) ^ (bobTurns r) * ∑ a : U × Fin P.dim, ‖z a‖ ^ 2 := by
  intro r
  induction r with
  | zero =>
    intro hr c z
    simp only [bobTurns, Nat.zero_div, pow_zero, one_mul, aliceOp]
    by_cases hc : c = false
    · subst hc
      have htrue : ∀ h : BitString 0, lastBit 0 h = false := fun _ => rfl
      rw [Finset.filter_true_of_mem fun h _ => htrue h, Finset.univ_unique, Finset.sum_singleton]
      have hmv (w : Fin P.dim) :
          ((Matrix.of fun (a : U × Fin P.dim) (w' : Fin P.dim) =>
              if a = (u, w') then (1 : ℂ) else 0)ᴴ *ᵥ z) w =
            z (u, w) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def,
          Matrix.of_apply, apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single (u, w)]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hmv]
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun u' => ∑ w : Fin P.dim, ‖z (u', w)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ u)
    · have hemp : (Finset.univ.filter fun h : BitString 0 => lastBit 0 h = c) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ => Ne.symm hc
      rw [hemp, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  | succ r ih =>
    intro hr c z
    have hr' : r ≤ t := Nat.le_of_succ_le hr
    rw [sum_filter_lastBit_succ]
    by_cases hpar : r % 2 = 0
    · have hbt : bobTurns (r + 1) = bobTurns r := by unfold bobTurns; omega
      rw [hbt]
      let z' (c' : Bool) : U × Fin P.dim → ℂ :=
        (Matrix.of fun a a' => P.aliceU ⟨r, hr⟩ (a, c) (a', c'))ᴴ *ᵥ z
      have hstep (h' : BitString r) :
          (aliceOp P (r + 1) hr (Fin.snoc h' c) u)ᴴ *ᵥ z =
            (aliceOp P r hr' h' u)ᴴ *ᵥ z' (lastBit r h') := by
        simp only [aliceOp, hpar, ↓reduceIte, Fin.init_snoc, Fin.snoc_last,
          Matrix.conjTranspose_mul, Matrix.mulVec_mulVec, z']
      simp_rw [hstep]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (BitString r)) (lastBit r)]
      have hfib : (∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
            ∑ w : Fin P.dim, ‖((aliceOp P r hr' h' u)ᴴ *ᵥ z' (lastBit r h')) w‖ ^ 2) ≤
          (2 : ℝ) ^ (bobTurns r) * ∑ c' : Bool, ∑ a : U × Fin P.dim, ‖z' c' a‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c' _ => ?_
        have hcongr : (∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim, ‖((aliceOp P r hr' h' u)ᴴ *ᵥ z' (lastBit r h')) w‖ ^ 2) =
            ∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim, ‖((aliceOp P r hr' h' u)ᴴ *ᵥ z' c') w‖ ^ 2 :=
          Finset.sum_congr rfl fun h' hh' => by rw [(Finset.mem_filter.mp hh').2]
        rw [hcongr]
        exact ih hr' c' (z' c')
      have hunit_z : (∑ c' : Bool, ∑ a' : U × Fin P.dim, ‖z' c' a'‖ ^ 2) =
          ∑ a : U × Fin P.dim, ‖z a‖ ^ 2 := by
        let wvec : (U × Fin P.dim) × Bool → ℂ := fun (a, c₂) => if c₂ = c then z a else 0
        have hrel (a' : U × Fin P.dim) (c' : Bool) :
            z' c' a' = ((P.aliceU ⟨r, hr⟩)ᴴ *ᵥ wvec) (a', c') := by
          simp only [z', Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply,
            wvec]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single c]
          · simp
          · intro c₂ _ hc₂; simp [hc₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hre := sum_norm_sq_mulVec_of_conjTranspose_mul (P.aliceU ⟨r, hr⟩)ᴴ
          (by rw [Matrix.conjTranspose_conjTranspose]; exact P.aliceU_unitary ⟨r, hr⟩) wvec
        conv at hre => lhs; rw [Fintype.sum_prod_type]
        conv at hre => rhs; rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        simp_rw [hrel]
        rw [hre]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single c]
        · simp [wvec]
        · intro c₂ _ hc₂; simp [wvec, hc₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      rwa [hunit_z] at hfib
    · have hbt : bobTurns (r + 1) = bobTurns r + 1 := by unfold bobTurns; omega
      rw [hbt, pow_succ', mul_assoc]
      simp only [aliceOp, hpar, ↓reduceIte, Fin.init_snoc]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (BitString r)) (lastBit r), Fintype.sum_bool]
      have h0 := ih hr' false z
      have h1 := ih hr' true z
      linarith

/-- Symmetric Gram upper bound for Bob's operators:
`∑_{h : lastBit h = c} ‖B_hᴴ z‖² ≤ 2^{aliceTurns r} ‖z‖²`. -/
private theorem sum_norm_sq_bobOp_conjTranspose (v : V) :
    ∀ (r : ℕ) (hr : r ≤ t) (c : Bool) (z : V × Fin P.dim → ℂ),
      ∑ h : BitString r with lastBit r h = c, ∑ w : Fin P.dim,
          ‖((bobOp P r hr h v)ᴴ *ᵥ z) w‖ ^ 2 ≤
        (2 : ℝ) ^ (aliceTurns r) * ∑ b : V × Fin P.dim, ‖z b‖ ^ 2 := by
  intro r
  induction r with
  | zero =>
    intro hr c z
    rw [show aliceTurns 0 = 0 by rfl]
    simp only [pow_zero, one_mul, bobOp]
    by_cases hc : c = false
    · subst hc
      have htrue : ∀ h : BitString 0, lastBit 0 h = false := fun _ => rfl
      rw [Finset.filter_true_of_mem fun h _ => htrue h, Finset.univ_unique, Finset.sum_singleton]
      have hmv (w : Fin P.dim) :
          ((Matrix.of fun (b : V × Fin P.dim) (w' : Fin P.dim) =>
              if b = (v, w') then (1 : ℂ) else 0)ᴴ *ᵥ z) w =
            z (v, w) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def,
          Matrix.of_apply, apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single (v, w)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hmv]
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun v' => ∑ w : Fin P.dim, ‖z (v', w)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ v)
    · have hemp : (Finset.univ.filter fun h : BitString 0 => lastBit 0 h = c) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ => Ne.symm hc
      rw [hemp, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  | succ r ih =>
    intro hr c z
    have hr' : r ≤ t := Nat.le_of_succ_le hr
    rw [sum_filter_lastBit_succ]
    by_cases hpar : r % 2 = 0
    · have hat : aliceTurns (r + 1) = aliceTurns r + 1 := by unfold aliceTurns; omega
      rw [hat, pow_succ', mul_assoc]
      simp only [bobOp, hpar, ↓reduceIte, Fin.init_snoc]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (BitString r)) (lastBit r), Fintype.sum_bool]
      have h0 := ih hr' false z
      have h1 := ih hr' true z
      linarith
    · have hat : aliceTurns (r + 1) = aliceTurns r := by unfold aliceTurns; omega
      rw [hat]
      let z' (c' : Bool) : V × Fin P.dim → ℂ :=
        (Matrix.of fun b b' => P.bobU ⟨r, hr⟩ (c, b) (c', b'))ᴴ *ᵥ z
      have hstep (h' : BitString r) :
          (bobOp P (r + 1) hr (Fin.snoc h' c) v)ᴴ *ᵥ z =
            (bobOp P r hr' h' v)ᴴ *ᵥ z' (lastBit r h') := by
        simp only [bobOp, hpar, ↓reduceIte, Fin.init_snoc, Fin.snoc_last, Matrix.conjTranspose_mul,
          Matrix.mulVec_mulVec, z']
      simp_rw [hstep]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (BitString r)) (lastBit r)]
      have hfib : (∑ c' : Bool, ∑ h' : BitString r with lastBit r h' = c',
            ∑ w : Fin P.dim, ‖((bobOp P r hr' h' v)ᴴ *ᵥ z' (lastBit r h')) w‖ ^ 2) ≤
          (2 : ℝ) ^ (aliceTurns r) * ∑ c' : Bool, ∑ b : V × Fin P.dim, ‖z' c' b‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c' _ => ?_
        have hcongr : (∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim, ‖((bobOp P r hr' h' v)ᴴ *ᵥ z' (lastBit r h')) w‖ ^ 2) =
            ∑ h' : BitString r with lastBit r h' = c',
              ∑ w : Fin P.dim, ‖((bobOp P r hr' h' v)ᴴ *ᵥ z' c') w‖ ^ 2 :=
          Finset.sum_congr rfl fun h' hh' => by rw [(Finset.mem_filter.mp hh').2]
        rw [hcongr]
        exact ih hr' c' (z' c')
      have hunit_z : (∑ c' : Bool, ∑ b' : V × Fin P.dim, ‖z' c' b'‖ ^ 2) =
          ∑ b : V × Fin P.dim, ‖z b‖ ^ 2 := by
        let wvec : Bool × (V × Fin P.dim) → ℂ := fun (c₂, b) => if c₂ = c then z b else 0
        have hrel (c' : Bool) (b' : V × Fin P.dim) :
            z' c' b' = ((P.bobU ⟨r, hr⟩)ᴴ *ᵥ wvec) (c', b') := by
          simp only [z', Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply,
            wvec]
          conv_rhs => rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single c]
          · simp
          · intro c₂ _ hc₂; exact Finset.sum_eq_zero fun _ _ => by simp [hc₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hre := sum_norm_sq_mulVec_of_conjTranspose_mul (P.bobU ⟨r, hr⟩)ᴴ
          (by rw [Matrix.conjTranspose_conjTranspose]; exact P.bobU_unitary ⟨r, hr⟩) wvec
        conv at hre => lhs; rw [Fintype.sum_prod_type]
        conv at hre => rhs; rw [Fintype.sum_prod_type]
        simp_rw [hrel]
        rw [hre, Finset.sum_eq_single c]
        · simp [wvec]
        · intro c₂ _ hc₂; exact Finset.sum_eq_zero fun _ _ => by simp [wvec, hc₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      rwa [hunit_z] at hfib

/-- Column-norm identity for Alice's operators: `∑_h ‖A_h e_w‖² = 2^{bobTurns r}`. -/
private theorem sum_norm_sq_aliceOp_col (u : U) (w : Fin P.dim) :
    ∀ (r : ℕ) (hr : r ≤ t),
      ∑ h : BitString r, ∑ a : U × Fin P.dim, ‖aliceOp P r hr h u a w‖ ^ 2 =
        (2 : ℝ) ^ (bobTurns r) := by
  intro r
  induction r with
  | zero =>
    intro hr
    simp only [bobTurns, Nat.zero_div, pow_zero, aliceOp, Matrix.of_apply, Finset.univ_unique,
      Finset.sum_singleton]
    rw [Finset.sum_eq_single (u, w)]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ r ih =>
    intro hr
    have hr' : r ≤ t := Nat.le_of_succ_le hr
    rw [← Fintype.sum_equiv (snocEquiv r).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    by_cases hpar : r % 2 = 0
    · have hbt : bobTurns (r + 1) = bobTurns r := by unfold bobTurns; omega
      rw [hbt, ← ih hr']
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [snocEquiv_symm_apply, aliceOp, hpar, ↓reduceIte, Fin.init_snoc, Fin.snoc_last]
      let cPrev := lastBit r h'
      let vvec : (U × Fin P.dim) × Bool → ℂ :=
        fun (a', c') => if c' = cPrev then aliceOp P r hr' h' u a' w else 0
      have hmv (c : Bool) (a : U × Fin P.dim) :
          ((Matrix.of fun a₁ a' => P.aliceU ⟨r, hr⟩ (a₁, c) (a', cPrev)) *
              aliceOp P r hr' h' u) a w =
            (P.aliceU ⟨r, hr⟩ *ᵥ vvec) (a, c) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, vvec]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single cPrev]
        · simp
        · intro c' _ hc'; simp [hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hU' : (P.aliceU ⟨r, hr⟩)ᴴ * P.aliceU ⟨r, hr⟩ = 1 :=
        (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (P.aliceU_unitary ⟨r, hr⟩)
      have hre := sum_norm_sq_mulVec_of_conjTranspose_mul (P.aliceU ⟨r, hr⟩) hU' vvec
      conv at hre => lhs; rw [Fintype.sum_prod_type]
      conv at hre => rhs; rw [Fintype.sum_prod_type]
      trans ∑ c : Bool, ∑ a : U × Fin P.dim, ‖(P.aliceU ⟨r, hr⟩ *ᵥ vvec) (a, c)‖ ^ 2
      · exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
          congrArg (fun x => ‖x‖ ^ 2) (hmv c a)
      rw [Finset.sum_comm, hre]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single cPrev]
      · simp [vvec]
      · intro c' _ hc'; simp [vvec, hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hbt : bobTurns (r + 1) = bobTurns r + 1 := by unfold bobTurns; omega
      rw [hbt, pow_succ', ← ih hr', Finset.mul_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp [snocEquiv_symm_apply, aliceOp, hpar, two_mul]

/-- Symmetric column-norm identity for Bob's operators: `∑_h ‖B_h e_w‖² = 2^{aliceTurns r}`. -/
private theorem sum_norm_sq_bobOp_col (v : V) (w : Fin P.dim) :
    ∀ (r : ℕ) (hr : r ≤ t),
      ∑ h : BitString r, ∑ b : V × Fin P.dim, ‖bobOp P r hr h v b w‖ ^ 2 =
        (2 : ℝ) ^ (aliceTurns r) := by
  intro r
  induction r with
  | zero =>
    intro hr
    rw [show aliceTurns 0 = 0 by rfl]
    simp only [pow_zero, bobOp, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    rw [Finset.sum_eq_single (v, w)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ r ih =>
    intro hr
    have hr' : r ≤ t := Nat.le_of_succ_le hr
    rw [← Fintype.sum_equiv (snocEquiv r).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    by_cases hpar : r % 2 = 0
    · have hat : aliceTurns (r + 1) = aliceTurns r + 1 := by unfold aliceTurns; omega
      rw [hat, pow_succ', ← ih hr', Finset.mul_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp [snocEquiv_symm_apply, bobOp, hpar, two_mul]
    · have hat : aliceTurns (r + 1) = aliceTurns r := by unfold aliceTurns; omega
      rw [hat, ← ih hr']
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [snocEquiv_symm_apply, bobOp, hpar, ↓reduceIte, Fin.init_snoc, Fin.snoc_last]
      let cPrev := lastBit r h'
      let vvec : Bool × (V × Fin P.dim) → ℂ :=
        fun (c', b') => if c' = cPrev then bobOp P r hr' h' v b' w else 0
      have hmv (c : Bool) (b : V × Fin P.dim) :
          ((Matrix.of fun b₁ b' => P.bobU ⟨r, hr⟩ (c, b₁) (cPrev, b')) *
              bobOp P r hr' h' v) b w =
            (P.bobU ⟨r, hr⟩ *ᵥ vvec) (c, b) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, vvec]
        conv_rhs => rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single cPrev]
        · simp
        · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hU' : (P.bobU ⟨r, hr⟩)ᴴ * P.bobU ⟨r, hr⟩ = 1 :=
        (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (P.bobU_unitary ⟨r, hr⟩)
      have hre := sum_norm_sq_mulVec_of_conjTranspose_mul (P.bobU ⟨r, hr⟩) hU' vvec
      conv at hre => lhs; rw [Fintype.sum_prod_type]
      conv at hre => rhs; rw [Fintype.sum_prod_type]
      trans ∑ c : Bool, ∑ b : V × Fin P.dim, ‖(P.bobU ⟨r, hr⟩ *ᵥ vvec) (c, b)‖ ^ 2
      · exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
          congrArg (fun x => ‖x‖ ^ 2) (hmv c b)
      rw [hre, Finset.sum_eq_single cPrev]
      · simp [vvec]
      · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [vvec, hc']
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Complex vector-matrix bilinear bound: for any real rectangular matrix `Ψ` and vector families
`φ : U → κ → ℂ`, `χ : V → κ → ℂ`,
`|∑ u v, Ψ u v * (∑ k, conj (φ u k) * χ v k).re| ≤
‖Ψ‖ * √(∑ u, ∑ k, ‖φ u k‖²) * √(∑ v, ∑ k, ‖χ v k‖²)`. -/
private theorem abs_sum_mul_re_inner_rect_le {U' V' κ : Type*} [Fintype U'] [Fintype V']
    [DecidableEq V'] [Fintype κ] (Ψ : Matrix U' V' ℝ) (φ : U' → κ → ℂ) (χ : V' → κ → ℂ) :
    |∑ u : U', ∑ v : V', Ψ u v * (∑ k : κ, starRingEnd ℂ (φ u k) * χ v k).re| ≤
      ‖Ψ‖ * √(∑ u : U', ∑ k : κ, ‖φ u k‖ ^ 2) * √(∑ v : V', ∑ k : κ, ‖χ v k‖ ^ 2) := by
  let coordA (u : U') (p : κ × Bool) : ℝ := if p.2 then (φ u p.1).im else (φ u p.1).re
  let coordB (v : V') (p : κ × Bool) : ℝ := if p.2 then (χ v p.1).im else (χ v p.1).re
  have hre (u : U') (v : V') :
      (∑ k : κ, starRingEnd ℂ (φ u k) * χ v k).re = ∑ p : κ × Bool, coordA u p * coordB v p := by
    rw [Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Fintype.sum_bool, coordA, coordB,
      ↓reduceIte, Bool.false_eq_true]
    ring
  have hnormA : ∑ p : κ × Bool, ∑ u : U', coordA u p ^ 2 = ∑ u : U', ∑ k : κ, ‖φ u k‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fintype.sum_bool, coordA, ↓reduceIte, Bool.false_eq_true,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hnormB : ∑ p : κ × Bool, ∑ v : V', coordB v p ^ 2 = ∑ v : V', ∑ k : κ, ‖χ v k‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fintype.sum_bool, coordB, ↓reduceIte, Bool.false_eq_true,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hrew : (∑ u : U', ∑ v : V', Ψ u v * (∑ k : κ, starRingEnd ℂ (φ u k) * χ v k).re) =
      ∑ p : κ × Bool, ∑ u : U', ∑ v : V', coordA u p * Ψ u v * coordB v p := by
    simp_rw [hre, Finset.mul_sum]
    conv_lhs => enter [2, u]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew]
  calc |∑ p : κ × Bool, ∑ u : U', ∑ v : V', coordA u p * Ψ u v * coordB v p|
      ≤ ∑ p : κ × Bool, |∑ u : U', ∑ v : V', coordA u p * Ψ u v * coordB v p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : κ × Bool, ‖Ψ‖ * √(∑ u : U', coordA u p ^ 2) * √(∑ v : V', coordB v p ^ 2) :=
        Finset.sum_le_sum fun p _ => Matrix.abs_sum_mul_le_l2_opNorm Ψ (fun u => coordA u p)
          (fun v => coordB v p)
    _ = ‖Ψ‖ * ∑ p : κ × Bool, √(∑ u : U', coordA u p ^ 2) * √(∑ v : V', coordB v p ^ 2) := by
        simp only [mul_assoc, ← Finset.mul_sum]
    _ ≤ ‖Ψ‖ * (√(∑ p : κ × Bool, ∑ u : U', coordA u p ^ 2) *
          √(∑ p : κ × Bool, ∑ v : V', coordB v p ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ
          (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (norm_nonneg _)
    _ = ‖Ψ‖ * √(∑ u : U', ∑ k : κ, ‖φ u k‖ ^ 2) * √(∑ v : V', ∑ k : κ, ‖χ v k‖ ^ 2) := by
        rw [hnormA, hnormB, mul_assoc]

/-- **Core protocol-level generalized discrepancy bound**: for any `t`-round entangled quantum
protocol `P` and any real matrix `Ψ : Matrix U V ℝ`,
`|∑ u v, Ψ u v * P.negProb u v| ≤ 2^t * ‖Ψ‖ * √(|U| * |V|)`. -/
theorem abs_sum_mul_negProb_le (Ψ : Matrix U V ℝ) :
    |∑ u : U, ∑ v : V, Ψ u v * P.negProb u v| ≤
      (2 : ℝ) ^ t * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by
  let H1 := {h : BitString t // lastBit t h = true}
  have hsub_sum {β : Type} [AddCommMonoid β] (f : BitString t → β) :
      (∑ h : H1, f h.1) = ∑ h : BitString t with lastBit t h = true, f h := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter fun h : BitString t => lastBit t h = true) f]
    exact Fintype.sum_equiv
      { toFun := fun h => ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
        invFun := fun h => ⟨h.1, (Finset.mem_filter.mp h.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      _ _ (fun _ => rfl)
  let κ := H1 × H1 × Fin P.dim × Fin P.dim
  let φ (u : U) : κ → ℂ := fun (h, h', w₁, w₂) =>
    ((aliceOp P t le_rfl h'.1 u)ᴴ * aliceOp P t le_rfl h.1 u) w₁ w₂ * P.ent w₂
  let χ (v : V) : κ → ℂ := fun (h, h', w₁, w₂) =>
    ((bobOp P t le_rfl h.1 v)ᴴ * bobOp P t le_rfl h'.1 v) w₂ w₁ * P.ent w₁
  have hneg (u : U) (v : V) :
      P.negProb u v = (∑ k : κ, starRingEnd ℂ (φ u k) * χ v k).re := by
    have hC : ((P.negProb u v : ℝ) : ℂ) = ∑ k : κ, starRingEnd ℂ (φ u k) * χ v k := by
      have hterm (a : U × Fin P.dim) (b : V × Fin P.dim) :
          ((‖P.finalState u v (a, true, b)‖ : ℂ) ^ 2) =
            starRingEnd ℂ (P.finalState u v (a, true, b)) * P.finalState u v (a, true, b) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [negProb_eq_sum]
      push_cast
      simp_rw [hterm, finalState_eq, stateAfter_eq_sum_ops P u v t le_rfl]
      have hsubC (a : U × Fin P.dim) (b : V × Fin P.dim) :
          (∑ h : BitString t with lastBit t h = true,
            ∑ w : Fin P.dim, P.ent w * aliceOp P t le_rfl h u a w * bobOp P t le_rfl h v b w) =
          ∑ h : H1, ∑ w : Fin P.dim,
            P.ent w * aliceOp P t le_rfl h.1 u a w * bobOp P t le_rfl h.1 v b w :=
        (hsub_sum fun h => ∑ w : Fin P.dim,
          P.ent w * aliceOp P t le_rfl h u a w * bobOp P t le_rfl h v b w).symm
      simp_rw [hsubC]
      calc ∑ a : U × Fin P.dim, ∑ b : V × Fin P.dim,
            starRingEnd ℂ (∑ h : H1, ∑ w : Fin P.dim,
              P.ent w * aliceOp P t le_rfl h.1 u a w * bobOp P t le_rfl h.1 v b w) *
            (∑ h' : H1, ∑ w' : Fin P.dim,
              P.ent w' * aliceOp P t le_rfl h'.1 u a w' * bobOp P t le_rfl h'.1 v b w')
          = ∑ h : H1, ∑ h' : H1, ∑ w' : Fin P.dim, ∑ w : Fin P.dim,
              starRingEnd ℂ (P.ent w) * P.ent w' *
                (∑ a : U × Fin P.dim, starRingEnd ℂ (aliceOp P t le_rfl h.1 u a w) *
                  aliceOp P t le_rfl h'.1 u a w') *
                (∑ b : V × Fin P.dim, starRingEnd ℂ (bobOp P t le_rfl h.1 v b w) *
                  bobOp P t le_rfl h'.1 v b w') := by
            have hinner (a : U × Fin P.dim) (b : V × Fin P.dim) :
                starRingEnd ℂ (∑ h : H1, ∑ w : Fin P.dim,
                  P.ent w * aliceOp P t le_rfl h.1 u a w * bobOp P t le_rfl h.1 v b w) *
                (∑ h' : H1, ∑ w' : Fin P.dim,
                  P.ent w' * aliceOp P t le_rfl h'.1 u a w' * bobOp P t le_rfl h'.1 v b w') =
                ∑ h : H1, ∑ h' : H1, ∑ w' : Fin P.dim, ∑ w : Fin P.dim,
                  starRingEnd ℂ (P.ent w) * P.ent w' *
                    (starRingEnd ℂ (aliceOp P t le_rfl h.1 u a w) *
                      aliceOp P t le_rfl h'.1 u a w') *
                    (starRingEnd ℂ (bobOp P t le_rfl h.1 v b w) *
                      bobOp P t le_rfl h'.1 v b w') := by
              simp only [map_sum, map_mul]
              simp_rw [Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun h' _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun w _ => by ring
            simp_rw [hinner]
            rw [Finset.sum_comm]
            conv_lhs => enter [2, b]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_comm]
            conv_lhs => enter [2, b]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h' _ => ?_
            rw [Finset.sum_comm]
            conv_lhs => enter [2, b]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w' _ => ?_
            rw [Finset.sum_comm]
            conv_lhs => enter [2, b]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            conv_rhs =>
              rw [Finset.mul_sum]
              enter [2, b]
              rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
        _ = ∑ k : κ, starRingEnd ℂ (φ u k) * χ v k := by
            conv_rhs => simp only [κ, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ =>
              Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun w _ => ?_
            simp only [φ, χ, map_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Complex.star_def, map_sum, starRingEnd_self_apply]
            have hA : (∑ a : U × Fin P.dim,
                aliceOp P t le_rfl h'.1 u a w' * starRingEnd ℂ (aliceOp P t le_rfl h.1 u a w)) =
                ∑ a : U × Fin P.dim,
                  starRingEnd ℂ (aliceOp P t le_rfl h.1 u a w) * aliceOp P t le_rfl h'.1 u a w' :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
            rw [hA]; ring
    exact (congrArg Complex.re hC).trans rfl
  have hφ_bound (u : U) : ∑ k : κ, ‖φ u k‖ ^ 2 ≤ (4 : ℝ) ^ (bobTurns t) := by
    simp only [κ, Fintype.sum_prod_type, φ, norm_mul, mul_pow]
    calc ∑ h : H1, ∑ h' : H1, ∑ w₁ : Fin P.dim, ∑ w₂ : Fin P.dim,
          ‖((aliceOp P t le_rfl h'.1 u)ᴴ * aliceOp P t le_rfl h.1 u) w₁ w₂‖ ^ 2 * ‖P.ent w₂‖ ^ 2
        = ∑ w₂ : Fin P.dim, ‖P.ent w₂‖ ^ 2 *
            ∑ h : H1, ∑ h' : H1, ∑ w₁ : Fin P.dim,
              ‖((aliceOp P t le_rfl h'.1 u)ᴴ *ᵥ
                fun a => aliceOp P t le_rfl h.1 u a w₂) w₁‖ ^ 2 := by
          have hrew : ∀ (h h' : H1) (w₁ w₂ : Fin P.dim),
              ((aliceOp P t le_rfl h'.1 u)ᴴ * aliceOp P t le_rfl h.1 u) w₁ w₂ =
                ((aliceOp P t le_rfl h'.1 u)ᴴ *ᵥ fun a => aliceOp P t le_rfl h.1 u a w₂) w₁ :=
            fun _ _ _ _ => rfl
          simp_rw [hrew]
          conv_lhs => enter [2, h, 2, h']; rw [Finset.sum_comm]
          conv_lhs => enter [2, h]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₁ _ => mul_comm _ _
      _ ≤ ∑ w₂ : Fin P.dim, ‖P.ent w₂‖ ^ 2 *
            ∑ h : H1, (2 : ℝ) ^ (bobTurns t) *
              ∑ a : U × Fin P.dim, ‖aliceOp P t le_rfl h.1 u a w₂‖ ^ 2 := by
          refine Finset.sum_le_sum fun w₂ _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (sq_nonneg _)
          rw [hsub_sum fun h' => ∑ w₁ : Fin P.dim,
            ‖((aliceOp P t le_rfl h' u)ᴴ *ᵥ fun a => aliceOp P t le_rfl h.1 u a w₂) w₁‖ ^ 2]
          exact sum_norm_sq_aliceOp_conjTranspose P u t le_rfl true _
      _ ≤ ∑ w₂ : Fin P.dim, ‖P.ent w₂‖ ^ 2 *
            ((2 : ℝ) ^ (bobTurns t) * (2 : ℝ) ^ (bobTurns t)) := by
          refine Finset.sum_le_sum fun w₂ _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsub_sum fun h => ∑ a : U × Fin P.dim, ‖aliceOp P t le_rfl h u a w₂‖ ^ 2,
            ← sum_norm_sq_aliceOp_col P u w₂ t le_rfl]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = (4 : ℝ) ^ (bobTurns t) := by
          rw [← Finset.sum_mul, P.ent_norm, one_mul, ← mul_pow]
          norm_num
  have hχ_bound (v : V) : ∑ k : κ, ‖χ v k‖ ^ 2 ≤ (4 : ℝ) ^ (aliceTurns t) := by
    simp only [κ, Fintype.sum_prod_type, χ, norm_mul, mul_pow]
    calc ∑ h : H1, ∑ h' : H1, ∑ w₁ : Fin P.dim, ∑ w₂ : Fin P.dim,
          ‖((bobOp P t le_rfl h.1 v)ᴴ * bobOp P t le_rfl h'.1 v) w₂ w₁‖ ^ 2 * ‖P.ent w₁‖ ^ 2
        = ∑ w₁ : Fin P.dim, ‖P.ent w₁‖ ^ 2 *
            ∑ h' : H1, ∑ h : H1, ∑ w₂ : Fin P.dim,
              ‖((bobOp P t le_rfl h.1 v)ᴴ *ᵥ fun b => bobOp P t le_rfl h'.1 v b w₁) w₂‖ ^ 2 := by
          have hrew : ∀ (h h' : H1) (w₁ w₂ : Fin P.dim),
              ((bobOp P t le_rfl h.1 v)ᴴ * bobOp P t le_rfl h'.1 v) w₂ w₁ =
                ((bobOp P t le_rfl h.1 v)ᴴ *ᵥ fun b => bobOp P t le_rfl h'.1 v b w₁) w₂ :=
            fun _ _ _ _ => rfl
          simp_rw [hrew]
          rw [Finset.sum_comm]
          conv_lhs => enter [2, h']; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => mul_comm _ _
      _ ≤ ∑ w₁ : Fin P.dim, ‖P.ent w₁‖ ^ 2 *
            ∑ h' : H1, (2 : ℝ) ^ (aliceTurns t) *
              ∑ b : V × Fin P.dim, ‖bobOp P t le_rfl h'.1 v b w₁‖ ^ 2 := by
          refine Finset.sum_le_sum fun w₁ _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h' _ => ?_) (sq_nonneg _)
          rw [hsub_sum fun h => ∑ w₂ : Fin P.dim,
            ‖((bobOp P t le_rfl h v)ᴴ *ᵥ fun b => bobOp P t le_rfl h'.1 v b w₁) w₂‖ ^ 2]
          exact sum_norm_sq_bobOp_conjTranspose P v t le_rfl true _
      _ ≤ ∑ w₁ : Fin P.dim, ‖P.ent w₁‖ ^ 2 *
            ((2 : ℝ) ^ (aliceTurns t) * (2 : ℝ) ^ (aliceTurns t)) := by
          refine Finset.sum_le_sum fun w₁ _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsub_sum fun h' => ∑ b : V × Fin P.dim, ‖bobOp P t le_rfl h' v b w₁‖ ^ 2,
            ← sum_norm_sq_bobOp_col P v w₁ t le_rfl]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = (4 : ℝ) ^ (aliceTurns t) := by
          rw [← Finset.sum_mul, P.ent_norm, one_mul, ← mul_pow]
          norm_num
  simp_rw [hneg]
  have h1 := abs_sum_mul_re_inner_rect_le Ψ φ χ
  have hU : ∑ u : U, ∑ k : κ, ‖φ u k‖ ^ 2 ≤ (Fintype.card U : ℝ) * (4 : ℝ) ^ (bobTurns t) := by
    calc ∑ u : U, ∑ k : κ, ‖φ u k‖ ^ 2
        ≤ ∑ _u : U, (4 : ℝ) ^ (bobTurns t) := Finset.sum_le_sum fun u _ => hφ_bound u
      _ = (Fintype.card U : ℝ) * (4 : ℝ) ^ (bobTurns t) := by simp
  have hV : ∑ v : V, ∑ k : κ, ‖χ v k‖ ^ 2 ≤ (Fintype.card V : ℝ) * (4 : ℝ) ^ (aliceTurns t) := by
    calc ∑ v : V, ∑ k : κ, ‖χ v k‖ ^ 2
        ≤ ∑ _v : V, (4 : ℝ) ^ (aliceTurns t) := Finset.sum_le_sum fun v _ => hχ_bound v
      _ = (Fintype.card V : ℝ) * (4 : ℝ) ^ (aliceTurns t) := by simp
  have hsqrt4 (m : ℕ) : √((4 : ℝ) ^ m) = (2 : ℝ) ^ m := by
    rw [show (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.sqrt_sq (by positivity)]
  calc |∑ u : U, ∑ v : V, Ψ u v * (∑ k : κ, starRingEnd ℂ (φ u k) * χ v k).re|
      ≤ ‖Ψ‖ * √(∑ u : U, ∑ k : κ, ‖φ u k‖ ^ 2) * √(∑ v : V, ∑ k : κ, ‖χ v k‖ ^ 2) := h1
    _ ≤ ‖Ψ‖ * √((Fintype.card U : ℝ) * (4 : ℝ) ^ (bobTurns t)) *
          √((Fintype.card V : ℝ) * (4 : ℝ) ^ (aliceTurns t)) := by
        gcongr
    _ = ‖Ψ‖ * (√(Fintype.card U : ℝ) * (2 : ℝ) ^ (bobTurns t)) *
          (√(Fintype.card V : ℝ) * (2 : ℝ) ^ (aliceTurns t)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
          hsqrt4, hsqrt4]
    _ = ((2 : ℝ) ^ (aliceTurns t) * (2 : ℝ) ^ (bobTurns t)) * ‖Ψ‖ *
          (√(Fintype.card U : ℝ) * √(Fintype.card V : ℝ)) := by ring
    _ = (2 : ℝ) ^ t * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by
        rw [← pow_add, aliceTurns_add_bobTurns, Real.sqrt_mul (Nat.cast_nonneg _)]

end GeneralizedDiscrepancy

/-- **Theorem 2.6 (`thm:discrepancy_bound`, [She11, Theorem 2.8], multiplicative form)**:
for any finite `U, V`, `{±1}`-valued `F : U → V → ℝ`, real matrix `Ψ : Matrix U V ℝ`, and
`ε ≥ 0`, every `t`-round entangled quantum protocol computing `F` with error `ε` satisfies
`⟨F, Ψ⟩ - 2 ε ‖Ψ‖₁ ≤ 3 · 2^t · ‖Ψ‖ · √(|U| · |V|)`. -/
theorem discrepancy_bound_mul {F : U → V → ℝ} (hF : ∀ u v, F u v = 1 ∨ F u v = -1)
    (Ψ : Matrix U V ℝ) {ε : ℝ} {t : ℕ} {P : QuantumProtocol U V t} (hP : P.Computes F ε) :
    innerProd (Function.uncurry F) (Function.uncurry Ψ) -
        2 * ε * l1Norm (Function.uncurry Ψ) ≤
      3 * (2 : ℝ) ^ t * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by
  have hEF : innerProd (Function.uncurry F) (Function.uncurry Ψ) -
      2 * ε * l1Norm (Function.uncurry Ψ) ≤
      ∑ u : U, ∑ v : V, (1 - 2 * P.negProb u v) * Ψ u v := by
    have hdiff : innerProd (Function.uncurry F) (Function.uncurry Ψ) -
        (∑ u : U, ∑ v : V, (1 - 2 * P.negProb u v) * Ψ u v) ≤
        2 * ε * l1Norm (Function.uncurry Ψ) := by
      rw [innerProd_eq_sum, l1Norm_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have herr := hP.abs_expected_sub_le hF u v
      have hfactor : Function.uncurry F (u, v) * Function.uncurry Ψ (u, v) -
          (1 - 2 * P.negProb u v) * Ψ u v = (F u v - (1 - 2 * P.negProb u v)) * Ψ u v := by
        simp [Function.uncurry]; ring
      rw [hfactor]
      calc (F u v - (1 - 2 * P.negProb u v)) * Ψ u v
          ≤ |(F u v - (1 - 2 * P.negProb u v)) * Ψ u v| := le_abs_self _
        _ = |(1 - 2 * P.negProb u v) - F u v| * |Ψ u v| := by rw [abs_mul, abs_sub_comm]
        _ ≤ (2 * ε) * |Function.uncurry Ψ (u, v)| :=
            mul_le_mul_of_nonneg_right herr (abs_nonneg _)
    linarith
  have hE_abs : |∑ u : U, ∑ v : V, (1 - 2 * P.negProb u v) * Ψ u v| ≤
      3 * (2 : ℝ) ^ t * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by
    have hsplit : (∑ u : U, ∑ v : V, (1 - 2 * P.negProb u v) * Ψ u v) =
        (∑ u : U, ∑ v : V, Ψ u v) - 2 * (∑ u : U, ∑ v : V, Ψ u v * P.negProb u v) := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have hJ : |∑ u : U, ∑ v : V, Ψ u v| ≤
        ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by
      have h := Matrix.abs_sum_sum_le_l2_opNorm Ψ Finset.univ Finset.univ
      simpa only [Finset.card_univ, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)] using h
    have hPbound := abs_sum_mul_negProb_le P Ψ
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have hnn : 0 ≤ ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by positivity
    rw [hsplit]
    calc |(∑ u : U, ∑ v : V, Ψ u v) - 2 * (∑ u : U, ∑ v : V, Ψ u v * P.negProb u v)|
        ≤ |∑ u : U, ∑ v : V, Ψ u v| + |2 * (∑ u : U, ∑ v : V, Ψ u v * P.negProb u v)| :=
          abs_sub _ _
      _ = |∑ u : U, ∑ v : V, Ψ u v| + 2 * |∑ u : U, ∑ v : V, Ψ u v * P.negProb u v| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) +
          2 * ((2 : ℝ) ^ t * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ))) :=
          add_le_add hJ (mul_le_mul_of_nonneg_left hPbound (by norm_num))
      _ ≤ 3 * (2 : ℝ) ^ t * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) := by
          nlinarith
  exact hEF.trans ((le_abs_self _).trans hE_abs)

/-- **Theorem 2.6 (`thm:discrepancy_bound`, [She11, Theorem 2.8], logarithmic form)**:
for any finite `U, V`, `{±1}`-valued `F : U → V → ℝ`, real matrix `Ψ : Matrix U V ℝ`, and
`ε ≥ 0`, whenever `‖Ψ‖ √(|U| · |V|) > 0` and `⟨F, Ψ⟩ - 2 ε ‖Ψ‖₁ > 0`,
`Q^*_ε(F) ≥ log₂ ((⟨F, Ψ⟩ - 2 ε ‖Ψ‖₁) / (3 ‖Ψ‖ √(|U| · |V|)))`. -/
theorem discrepancy_bound {F : U → V → ℝ} (hF : ∀ u v, F u v = 1 ∨ F u v = -1)
    (Ψ : Matrix U V ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hden : 0 < 3 * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)))
    (hnum : 0 < innerProd (Function.uncurry F) (Function.uncurry Ψ) -
      2 * ε * l1Norm (Function.uncurry Ψ)) :
    Real.logb 2 ((innerProd (Function.uncurry F) (Function.uncurry Ψ) -
      2 * ε * l1Norm (Function.uncurry Ψ)) /
      (3 * ‖Ψ‖ * √((Fintype.card U : ℝ) * (Fintype.card V : ℝ)))) ≤
      (entangledQCC F ε : ℝ) := by
  obtain ⟨P, hP⟩ := exists_quantumProtocol_eq_entangledQCC (F := F) hε
  have hmul := discrepancy_bound_mul hF Ψ hP
  rw [Real.logb_le_iff_le_rpow (by norm_num) (div_pos hnum hden), Real.rpow_natCast,
    div_le_iff₀ hden]
  linarith

end QuantumProtocol

end Papers.arxiv_2511_17227
