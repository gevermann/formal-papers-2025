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

public import Papers.arxiv_2507_04015.BalancingCompose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Completeness of the Balanced Composition Protocol (`composeBalanceROT`)

Proves completeness of `composeBalanceROT W P₁ P₂` (part of Lemma 1.2, `main.tex:235-265`):
whenever `W` is a `z`-complete coin-flipping protocol and `P₁, P₂` are complete ROT protocols,
the composed protocol `composeBalanceROT W P₁ P₂` is a complete ROT protocol.

## Main results

* `composeBalanceROT_complete`: `IsCFComplete z W → IsROTComplete P₁ → IsROTComplete P₂ →`
  `IsROTComplete (composeBalanceROT W P₁ P₂)`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Completeness of `composeBalanceROT` -/

/-- Exact dilated amplitude of `W.finalState` on coin outcomes `(ca, cb)`. -/
private noncomputable def dilAmp (W : CFProtocol) (ca cb : Option Bool)
    (wa : W.A) (wm : W.M) (wb : W.B) : ℂ :=
  ∑ wa' : W.A, ∑ wb' : W.B,
    povmDilationUnitary W.measA none (wa, ca) (wa', none) *
    povmDilationUnitary W.measB none (wb, cb) (wb', none) *
    W.finalState.ofLp (wa', wm, wb')

private theorem sum_dilAmp_norm_sq (W : CFProtocol) (ca cb : Option Bool) :
    (∑ wa : W.A, ∑ wm : W.M, ∑ wb : W.B, ‖dilAmp W ca cb wa wm wb‖ ^ 2) =
      W.honestProb ca cb := by
  have hre : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hre, ← Complex.re_sum]
  rw [W.honestProb_eq, jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
  congr 1
  have hfactor : ∀ wa wm wb,
      dilAmp W ca cb wa wm wb =
        ∑ wb' : W.B, povmDilationUnitary W.measB none (wb, cb) (wb', none) *
          (∑ wa' : W.A, povmDilationUnitary W.measA none (wa, ca) (wa', none) *
            W.finalState.ofLp (wa', wm, wb')) := by
    intro wa wm wb
    dsimp only [dilAmp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun wb' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun wa' _ => by ring
  simp_rw [hfactor]
  have hstepB : ∀ wa wm,
      (∑ wb : W.B,
        (∑ wb' : W.B, povmDilationUnitary W.measB none (wb, cb) (wb', none) *
          (∑ wa' : W.A, povmDilationUnitary W.measA none (wa, ca) (wa', none) *
            W.finalState.ofLp (wa', wm, wb'))) *
        star (∑ wb' : W.B, povmDilationUnitary W.measB none (wb, cb) (wb', none) *
          (∑ wa' : W.A, povmDilationUnitary W.measA none (wa, ca) (wa', none) *
            W.finalState.ofLp (wa', wm, wb')))) =
      ∑ wb₁ : W.B, ∑ wb₂ : W.B, W.measB.effect cb wb₂ wb₁ *
        ((∑ wa' : W.A, povmDilationUnitary W.measA none (wa, ca) (wa', none) *
            W.finalState.ofLp (wa', wm, wb₁)) *
          star (∑ wa' : W.A, povmDilationUnitary W.measA none (wa, ca) (wa', none) *
            W.finalState.ofLp (wa', wm, wb₂))) :=
    fun wa wm => sum_povmDilation_mul_star W.measB none cb _ _
  simp_rw [hstepB]
  rw [Finset.sum_comm]
  have hstepA : ∀ wm : W.M,
      (∑ wa : W.A, ∑ wb₁ : W.B, ∑ wb₂ : W.B, W.measB.effect cb wb₂ wb₁ *
        ((∑ wa' : W.A, povmDilationUnitary W.measA none (wa, ca) (wa', none) *
            W.finalState.ofLp (wa', wm, wb₁)) *
          star (∑ wa' : W.A, povmDilationUnitary W.measA none (wa, ca) (wa', none) *
            W.finalState.ofLp (wa', wm, wb₂)))) =
      ∑ wb₁ : W.B, ∑ wb₂ : W.B, W.measB.effect cb wb₂ wb₁ *
        ∑ wa₁ : W.A, ∑ wa₂ : W.A, W.measA.effect ca wa₂ wa₁ *
          (W.finalState.ofLp (wa₁, wm, wb₁) * star (W.finalState.ofLp (wa₂, wm, wb₂))) := by
    intro wm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun wb₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun wb₂ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact sum_povmDilation_mul_star W.measA none ca
      (fun wa' => W.finalState.ofLp (wa', wm, wb₁))
      (fun wa' => W.finalState.ofLp (wa', wm, wb₂))
  simp_rw [hstepA]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, pureState_apply]
  have hcol : ∀ wa₂ wm₂ wb₂ wa₁,
      (∑ wm₁ : W.M, ∑ wb₁ : W.B,
        W.measA.effect ca wa₂ wa₁ *
          ((if wm₂ = wm₁ then (1 : ℂ) else 0) * W.measB.effect cb wb₂ wb₁) *
          (W.finalState.ofLp (wa₁, wm₁, wb₁) * star (W.finalState.ofLp (wa₂, wm₂, wb₂)))) =
      ∑ wb₁ : W.B, W.measA.effect ca wa₂ wa₁ * W.measB.effect cb wb₂ wb₁ *
        (W.finalState.ofLp (wa₁, wm₂, wb₁) * star (W.finalState.ofLp (wa₂, wm₂, wb₂))) := by
    intro wa₂ wm₂ wb₂ wa₁
    rw [Finset.sum_eq_single wm₂]
    · simp
    · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hcol, Finset.mul_sum]
  let e : (W.M × W.B × W.B × W.A × W.A) ≃ (W.A × W.M × W.B × W.A × W.B) :=
    { toFun := fun ⟨wm, wb₁, wb₂, wa₁, wa₂⟩ => ⟨wa₂, wm, wb₂, wa₁, wb₁⟩
      invFun := fun ⟨wa₂, wm, wb₂, wa₁, wb₁⟩ => ⟨wm, wb₁, wb₂, wa₁, wa₂⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrew := e.sum_comp (fun q : W.A × W.M × W.B × W.A × W.B =>
    W.measA.effect ca q.1 q.2.2.2.1 * W.measB.effect cb q.2.2.1 q.2.2.2.2 *
      (W.finalState.ofLp (q.2.2.2.1, q.2.1, q.2.2.2.2) *
        star (W.finalState.ofLp (q.1, q.2.1, q.2.2.1))))
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] at hrew
  rw [← hrew]
  refine Finset.sum_congr rfl fun wm _ => Finset.sum_congr rfl fun wb₁ _ =>
    Finset.sum_congr rfl fun wb₂ _ => Finset.sum_congr rfl fun wa₁ _ =>
    Finset.sum_congr rfl fun wa₂ _ => by ring

private theorem dilAmp_eq_zero_of_ne {z : ℝ} {W : CFProtocol} (hW : IsCFComplete z W)
    {ca cb : Option Bool} (h1 : ¬(ca = some false ∧ cb = some false))
    (h2 : ¬(ca = some true ∧ cb = some true)) (wa : W.A) (wm : W.M) (wb : W.B) :
    dilAmp W ca cb wa wm wb = 0 := by
  have hprob0 : W.honestProb ca cb = 0 := by
    have hsum := W.sum_honestProb
    have hsplit : (∑ a : Option Bool, ∑ b : Option Bool, W.honestProb a b) =
        W.honestProb (some false) (some false) + W.honestProb (some true) (some true) +
        ∑ p ∈ (Finset.univ : Finset (Option Bool × Option Bool)).filter
          (fun p => p ≠ (some false, some false) ∧ p ≠ (some true, some true)),
          W.honestProb p.1 p.2 := by
      rw [← Fintype.sum_prod_type']
      have hdisj : Disjoint
          ({(some false, some false), (some true, some true)} : Finset (Option Bool × Option Bool))
          (Finset.univ.filter
            (fun p => p ≠ (some false, some false) ∧ p ≠ (some true, some true))) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp2
        rcases hp1 with rfl | rfl <;> simp at hp2
      have huniv : (Finset.univ : Finset (Option Bool × Option Bool)) =
          {(some false, some false), (some true, some true)} ∪
          Finset.univ.filter
            (fun p => p ≠ (some false, some false) ∧ p ≠ (some true, some true)) := by
        ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
        tauto
      conv_lhs => rw [huniv]
      rw [Finset.sum_union hdisj, Finset.sum_pair (by decide)]
    rw [hsplit, hW.1, hW.2] at hsum
    have hrem0 : ∑ p ∈ (Finset.univ : Finset (Option Bool × Option Bool)).filter
        (fun p => p ≠ (some false, some false) ∧ p ≠ (some true, some true)),
        W.honestProb p.1 p.2 = 0 := by linarith
    have hmem : (ca, cb) ∈ (Finset.univ : Finset (Option Bool × Option Bool)).filter
        (fun p => p ≠ (some false, some false) ∧ p ≠ (some true, some true)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq]
      exact ⟨h1, h2⟩
    have hle := Finset.single_le_sum
      (f := fun p : Option Bool × Option Bool => W.honestProb p.1 p.2)
      (fun p _ => W.honestProb_nonneg p.1 p.2) hmem
    linarith [W.honestProb_nonneg ca cb]
  have hsq_sum := sum_dilAmp_norm_sq W ca cb
  rw [hprob0] at hsq_sum
  have hle1 : ‖dilAmp W ca cb wa wm wb‖ ^ 2 ≤
      ∑ wb' : W.B, ‖dilAmp W ca cb wa wm wb'‖ ^ 2 :=
    Finset.single_le_sum (f := fun wb' => ‖dilAmp W ca cb wa wm wb'‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ wb)
  have hle2 : (∑ wb' : W.B, ‖dilAmp W ca cb wa wm wb'‖ ^ 2) ≤
      ∑ wm' : W.M, ∑ wb' : W.B, ‖dilAmp W ca cb wa wm' wb'‖ ^ 2 :=
    Finset.single_le_sum (f := fun wm' => ∑ wb' : W.B, ‖dilAmp W ca cb wa wm' wb'‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ wm)
  have hle3 : (∑ wm' : W.M, ∑ wb' : W.B, ‖dilAmp W ca cb wa wm' wb'‖ ^ 2) ≤
      ∑ wa' : W.A, ∑ wm' : W.M, ∑ wb' : W.B, ‖dilAmp W ca cb wa' wm' wb'‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun wa' => ∑ wm' : W.M, ∑ wb' : W.B, ‖dilAmp W ca cb wa' wm' wb'‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ wa)
  have h0 : ‖dilAmp W ca cb wa wm wb‖ ^ 2 = 0 := by linarith [sq_nonneg ‖dilAmp W ca cb wa wm wb‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- Honest measurement trace decomposition for the final state of `composeBalanceROT`. -/
private theorem balComplete_trace {z : ℝ} {W : CFProtocol} {P₁ P₂ : ROTProtocol}
    (hW : IsCFComplete z W) (o : Option Bool) (y : Bool) :
    (((balMeasA W P₁ P₂).effect o ⊗ₖ
          ((1 : Matrix (BalM W P₁ P₂) (BalM W P₁ P₂) ℂ) ⊗ₖ (balMeasB W P₁ P₂).effect y)) *
          pureState (WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
            match p.1.cA, p.2.2.cB with
            | some false, some false =>
                dilAmp W (some false) (some false) p.1.wA p.2.1.wM p.2.2.wB *
                P₁.finalState.ofLp (p.1.a1, p.2.1.m1, p.2.2.b1) *
                P₂.initA.ofLp p.1.a2 * P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                P₂.initM.ofLp p.2.1.m2 * P₂.initB.ofLp p.2.2.b2
            | some true, some true =>
                dilAmp W (some true) (some true) p.1.wA p.2.1.wM p.2.2.wB *
                P₁.initA.ofLp p.1.a1 *
                P₂.finalState.ofLp (p.1.a2, p.2.1.m2, p.2.2.b2) *
                P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                P₁.initM.ofLp p.2.1.m1 * P₁.initB.ofLp p.2.2.b1
            | _, _ => 0)).trace =
        (z : ℂ) * ((P₁.measA.effect o ⊗ₖ ((1 : Matrix P₁.M P₁.M ℂ) ⊗ₖ P₁.measB.effect y)) *
          pureState P₁.finalState).trace +
        ((1 - z : ℝ) : ℂ) *
          ((P₂.measA.effect o ⊗ₖ ((1 : Matrix P₂.M P₂.M ℂ) ⊗ₖ P₂.measB.effect y)) *
          pureState P₂.finalState).trace := by
  let Q := composeBalanceROT W P₁ P₂
  have hnorm_sum : ∀ {ι : Type} [Fintype ι] (u : EuclideanSpace ℂ ι),
      ‖u‖ = 1 → (∑ x : ι, u.ofLp x * star (u.ofLp x)) = 1 := by
    intro ι _ u hu
    have hsq : ∑ x : ι, ‖u.ofLp x‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
    have hterm : ∀ x : ι, u.ofLp x * star (u.ofLp x) = ((‖u.ofLp x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
  have hprob_eq : ∀ (P : ROTProtocol),
      ((P.measA.effect o ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ P.measB.effect y)) *
        pureState P.finalState).trace =
      ∑ a₁ : P.A, ∑ a₂ : P.A, ∑ m : P.M, ∑ b₁ : P.B, ∑ b₂ : P.B,
        P.measA.effect o a₁ a₂ * P.measB.effect y b₁ b₂ *
          (P.finalState.ofLp (a₂, m, b₂) * star (P.finalState.ofLp (a₁, m, b₁))) := by
    intro P
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, pureState_apply]
    have hc : ∀ a₁ m₁ b₁ a₂,
        (∑ m₂ : P.M, ∑ b₂ : P.B,
          P.measA.effect o a₁ a₂ * ((if m₁ = m₂ then (1 : ℂ) else 0) * P.measB.effect y b₁ b₂) *
            (P.finalState.ofLp (a₂, m₂, b₂) * star (P.finalState.ofLp (a₁, m₁, b₁)))) =
        ∑ b₂ : P.B, P.measA.effect o a₁ a₂ * P.measB.effect y b₁ b₂ *
          (P.finalState.ofLp (a₂, m₁, b₂) * star (P.finalState.ofLp (a₁, m₁, b₁))) := by
      intro a₁ m₁ b₁ a₂
      rw [Finset.sum_eq_single m₁]
      · simp
      · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hc]
    let e : (P.A × P.M × P.B × P.A × P.B) ≃ (P.A × P.A × P.M × P.B × P.B) :=
      { toFun := fun ⟨a₁, m, b₁, a₂, b₂⟩ => ⟨a₁, a₂, m, b₁, b₂⟩
        invFun := fun ⟨a₁, a₂, m, b₁, b₂⟩ => ⟨a₁, m, b₁, a₂, b₂⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrew := e.symm.sum_comp (fun q : P.A × P.M × P.B × P.A × P.B =>
      P.measA.effect o q.1 q.2.2.2.1 * P.measB.effect y q.2.2.1 q.2.2.2.2 *
        (P.finalState.ofLp (q.2.2.2.1, q.2.1, q.2.2.2.2) *
          star (P.finalState.ofLp (q.1, q.2.1, q.2.2.1))))
    simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_symm_mk] using hrew.symm
  have htr : (((balMeasA W P₁ P₂).effect o ⊗ₖ
        ((1 : Matrix (BalM W P₁ P₂) (BalM W P₁ P₂) ℂ) ⊗ₖ (balMeasB W P₁ P₂).effect y)) *
        pureState (WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
          match p.1.cA, p.2.2.cB with
          | some false, some false =>
              dilAmp W (some false) (some false) p.1.wA p.2.1.wM p.2.2.wB *
              P₁.finalState.ofLp (p.1.a1, p.2.1.m1, p.2.2.b1) *
              P₂.initA.ofLp p.1.a2 * P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
              P₂.initM.ofLp p.2.1.m2 * P₂.initB.ofLp p.2.2.b2
          | some true, some true =>
              dilAmp W (some true) (some true) p.1.wA p.2.1.wM p.2.2.wB *
              P₁.initA.ofLp p.1.a1 *
              P₂.finalState.ofLp (p.1.a2, p.2.1.m2, p.2.2.b2) *
              P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
              P₁.initM.ofLp p.2.1.m1 * P₁.initB.ofLp p.2.2.b1
          | _, _ => 0)).trace =
      (z : ℂ) * ((P₁.measA.effect o ⊗ₖ ((1 : Matrix P₁.M P₁.M ℂ) ⊗ₖ P₁.measB.effect y)) *
        pureState P₁.finalState).trace +
      ((1 - z : ℝ) : ℂ) *
        ((P₂.measA.effect o ⊗ₖ ((1 : Matrix P₂.M P₂.M ℂ) ⊗ₖ P₂.measB.effect y)) *
        pureState P₂.finalState).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, pureState_apply]
    have hcollapseM : ∀ (a₁ : BalA W P₁ P₂) (m₁ : BalM W P₁ P₂) (b₁ : BalB W P₁ P₂)
        (a₂ : BalA W P₁ P₂) (F : BalM W P₁ P₂ → BalB W P₁ P₂ → ℂ),
        (∑ m₂ : BalM W P₁ P₂, ∑ b₂ : BalB W P₁ P₂,
          Q.measA.effect o a₁ a₂ *
            ((if m₁ = m₂ then (1 : ℂ) else 0) * Q.measB.effect y b₁ b₂) * F m₂ b₂) =
        ∑ b₂ : BalB W P₁ P₂,
          Q.measA.effect o a₁ a₂ * Q.measB.effect y b₁ b₂ * F m₁ b₂ := by
      intro a₁ m₁ b₁ a₂ F
      rw [Finset.sum_eq_single m₁]
      · simp
      · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    refine Eq.trans (Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun m₁ _ =>
      Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₂ _ =>
        hcollapseM a₁ m₁ b₁ a₂ _) ?_
    -- Expand `a₁, m₁, b₁, a₂, b₂` and collapse diagonal factors in `balMeasA` and `balMeasB`
    have hterm_ab : ∀ (a₁ : BalA W P₁ P₂) (m₁ : BalM W P₁ P₂) (b₁ : BalB W P₁ P₂),
        (∑ a₂ : BalA W P₁ P₂, ∑ b₂ : BalB W P₁ P₂,
          Q.measA.effect o a₁ a₂ * Q.measB.effect y b₁ b₂ *
            ((match a₂.cA, b₂.cB with
              | some false, some false =>
                  dilAmp W (some false) (some false) a₂.wA m₁.wM b₂.wB *
                  P₁.finalState.ofLp (a₂.a1, m₁.m1, b₂.b1) *
                  P₂.initA.ofLp a₂.a2 * P₁.initM.ofLp a₂.m1A * P₂.initM.ofLp a₂.m2A *
                  P₂.initM.ofLp m₁.m2 * P₂.initB.ofLp b₂.b2
              | some true, some true =>
                  dilAmp W (some true) (some true) a₂.wA m₁.wM b₂.wB *
                  P₁.initA.ofLp a₂.a1 *
                  P₂.finalState.ofLp (a₂.a2, m₁.m2, b₂.b2) *
                  P₁.initM.ofLp a₂.m1A * P₂.initM.ofLp a₂.m2A *
                  P₁.initM.ofLp m₁.m1 * P₁.initB.ofLp b₂.b1
              | _, _ => 0) *
            star (match a₁.cA, b₁.cB with
              | some false, some false =>
                  dilAmp W (some false) (some false) a₁.wA m₁.wM b₁.wB *
                  P₁.finalState.ofLp (a₁.a1, m₁.m1, b₁.b1) *
                  P₂.initA.ofLp a₁.a2 * P₁.initM.ofLp a₁.m1A * P₂.initM.ofLp a₁.m2A *
                  P₂.initM.ofLp m₁.m2 * P₂.initB.ofLp b₁.b2
              | some true, some true =>
                  dilAmp W (some true) (some true) a₁.wA m₁.wM b₁.wB *
                  P₁.initA.ofLp a₁.a1 *
                  P₂.finalState.ofLp (a₁.a2, m₁.m2, b₁.b2) *
                  P₁.initM.ofLp a₁.m1A * P₂.initM.ofLp a₁.m2A *
                  P₁.initM.ofLp m₁.m1 * P₁.initB.ofLp b₁.b1
              | _, _ => 0))) =
        match a₁.cA, b₁.cB with
        | some false, some false =>
            (dilAmp W (some false) (some false) a₁.wA m₁.wM b₁.wB *
              star (dilAmp W (some false) (some false) a₁.wA m₁.wM b₁.wB)) *
            (P₂.initA.ofLp a₁.a2 * star (P₂.initA.ofLp a₁.a2)) *
            (P₁.initM.ofLp a₁.m1A * star (P₁.initM.ofLp a₁.m1A)) *
            (P₂.initM.ofLp a₁.m2A * star (P₂.initM.ofLp a₁.m2A)) *
            (P₂.initM.ofLp m₁.m2 * star (P₂.initM.ofLp m₁.m2)) *
            (P₂.initB.ofLp b₁.b2 * star (P₂.initB.ofLp b₁.b2)) *
            ∑ a₁₂ : P₁.A, ∑ b₁₂ : P₁.B,
              P₁.measA.effect o a₁.a1 a₁₂ * P₁.measB.effect y b₁.b1 b₁₂ *
              (P₁.finalState.ofLp (a₁₂, m₁.m1, b₁₂) * star (P₁.finalState.ofLp (a₁.a1, m₁.m1,
                b₁.b1)))
        | some true, some true =>
            (dilAmp W (some true) (some true) a₁.wA m₁.wM b₁.wB *
              star (dilAmp W (some true) (some true) a₁.wA m₁.wM b₁.wB)) *
            (P₁.initA.ofLp a₁.a1 * star (P₁.initA.ofLp a₁.a1)) *
            (P₁.initM.ofLp a₁.m1A * star (P₁.initM.ofLp a₁.m1A)) *
            (P₂.initM.ofLp a₁.m2A * star (P₂.initM.ofLp a₁.m2A)) *
            (P₁.initM.ofLp m₁.m1 * star (P₁.initM.ofLp m₁.m1)) *
            (P₁.initB.ofLp b₁.b1 * star (P₁.initB.ofLp b₁.b1)) *
            ∑ a₂₂ : P₂.A, ∑ b₂₂ : P₂.B,
              P₂.measA.effect o a₁.a2 a₂₂ * P₂.measB.effect y b₁.b2 b₂₂ *
              (P₂.finalState.ofLp (a₂₂, m₁.m2, b₂₂) * star (P₂.finalState.ofLp (a₁.a2, m₁.m2,
                b₁.b2)))
        | _, _ => 0 := by
      intro a₁ m₁ b₁
      cases hca : a₁.cA with
      | none => simp
      | some c1 =>
        cases hcb : b₁.cB with
        | none => simp
        | some c2 =>
          cases c1 <;> cases c2
          · -- `(some false, some false)`
            rw [sum_balA]
            rw [Finset.sum_eq_single a₁.wA]
            · rw [Finset.sum_eq_single (some false : Option Bool)]
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a₁₂ _ => ?_
                rw [Finset.sum_eq_single a₁.a2]
                · rw [Finset.sum_eq_single a₁.m1A]
                  · rw [Finset.sum_eq_single a₁.m2A]
                    · rw [sum_balB, Finset.sum_eq_single b₁.wB]
                      · rw [Finset.sum_eq_single (some false : Option Bool)]
                        · rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl fun b₁₂ _ => ?_
                          rw [Finset.sum_eq_single b₁.b2]
                          · simp only [Q, composeBalanceROT_measA, composeBalanceROT_measB,
                                  balMeasA_effect_apply, balMeasB_effect_apply,
                              hca, hcb, and_self, ↓reduceIte, mul_one, star_mul]
                            ring
                          · intro z _ hne
                            simp [Q, composeBalanceROT_measA, composeBalanceROT_measB,
                                    balMeasB_effect_apply, hcb, Ne.symm hne]
                          · intro hm; exact absurd (Finset.mem_univ _) hm
                        · intro z _ hne
                          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                            simp [Q, composeBalanceROT_measA, composeBalanceROT_measB,
                                    balMeasB_effect_apply, hcb, Ne.symm hne]
                        · intro hm; exact absurd (Finset.mem_univ _) hm
                      · intro z _ hne
                        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                          Finset.sum_eq_zero fun _ _ => by
                            simp [Q, composeBalanceROT_measB, balMeasB_effect_apply, Ne.symm hne]
                      · intro hm; exact absurd (Finset.mem_univ _) hm
                    · intro z _ hne
                      exact Finset.sum_eq_zero fun _ _ => by
                        simp [Q, composeBalanceROT_measA, balMeasA_effect_apply, Ne.symm hne]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro z _ hne
                    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                      simp [Q, composeBalanceROT_measA, balMeasA_effect_apply,
                              Ne.symm hne]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro z _ hne
                  exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                    Finset.sum_eq_zero fun _ _ => by
                      simp [Q, composeBalanceROT_measA, balMeasA_effect_apply,
                              hca, Ne.symm hne]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro z _ hne
                exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                    Finset.sum_eq_zero fun _ _ => by
                      simp [Q, composeBalanceROT_measA, balMeasA_effect_apply,
                              hca, Ne.symm hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro z _ hne
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                    simp [Q, composeBalanceROT_measA, balMeasA_effect_apply, Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp
          · simp
          · -- `(some true, some true)`
            dsimp only
            rw [sum_balA]
            rw [Finset.sum_eq_single a₁.wA]
            · rw [Finset.sum_eq_single (some true : Option Bool)]
              · rw [Finset.sum_eq_single a₁.a1]
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a₂₂ _ => ?_
                  rw [Finset.sum_eq_single a₁.m1A]
                  · rw [Finset.sum_eq_single a₁.m2A]
                    · rw [sum_balB, Finset.sum_eq_single b₁.wB]
                      · rw [Finset.sum_eq_single (some true : Option Bool)]
                        · rw [Finset.sum_eq_single b₁.b1]
                          · rw [Finset.mul_sum]
                            refine Finset.sum_congr rfl fun b₂₂ _ => ?_
                            simp only [Q, composeBalanceROT_measA, composeBalanceROT_measB,
                                    balMeasA_effect_apply, balMeasB_effect_apply,
                              hca, hcb, and_self, ↓reduceIte, one_mul, star_mul]
                            ring
                          · intro z _ hne
                            exact Finset.sum_eq_zero fun _ _ => by
                              simp [Q, composeBalanceROT_measA, composeBalanceROT_measB,
                                      balMeasB_effect_apply, hcb, Ne.symm hne]
                          · intro hm; exact absurd (Finset.mem_univ _) hm
                        · intro z _ hne
                          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                            simp [Q, composeBalanceROT_measA, composeBalanceROT_measB,
                                    balMeasB_effect_apply, hcb, Ne.symm hne]
                        · intro hm; exact absurd (Finset.mem_univ _) hm
                      · intro z _ hne
                        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                          Finset.sum_eq_zero fun _ _ => by
                            simp [Q, composeBalanceROT_measB, balMeasB_effect_apply, Ne.symm hne]
                      · intro hm; exact absurd (Finset.mem_univ _) hm
                    · intro z _ hne
                      exact Finset.sum_eq_zero fun _ _ => by
                        simp [Q, composeBalanceROT_measA, balMeasA_effect_apply, Ne.symm hne]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro z _ hne
                    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                      simp [Q, composeBalanceROT_measA, balMeasA_effect_apply,
                              Ne.symm hne]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro z _ hne
                  exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                      simp [Q, composeBalanceROT_measA, balMeasA_effect_apply,
                              hca, Ne.symm hne]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro z _ hne
                exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                    Finset.sum_eq_zero fun _ _ => by
                      simp [Q, composeBalanceROT_measA, balMeasA_effect_apply,
                              hca, Ne.symm hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro z _ hne
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                    simp [Q, composeBalanceROT_measA, balMeasA_effect_apply, Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
    refine Eq.trans (Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun m₁ _ =>
      Finset.sum_congr rfl fun b₁ _ => hterm_ab a₁ m₁ b₁) ?_
    -- Sum over `a₁, m₁, b₁` and split by `(ca, cb)`
    rw [sum_balA]
    refine Eq.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      (sum_balM _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => sum_balB _)) ?_
    -- Pull `ca` to the outside by summing `Option Bool` directly inside each `wa`
    have hdil_sum : ∀ (ca cb : Option Bool),
        (∑ wa : W.A, ∑ wm : W.M, ∑ wb : W.B,
          dilAmp W ca cb wa wm wb * star (dilAmp W ca cb wa wm wb)) =
        (W.honestProb ca cb : ℂ) := by
      intro ca cb
      have h1 : ∀ wa wm wb,
          dilAmp W ca cb wa wm wb * star (dilAmp W ca cb wa wm wb) =
            ((‖dilAmp W ca cb wa wm wb‖ ^ 2 : ℝ) : ℂ) := fun wa wm wb => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h1, ← Complex.ofReal_sum, sum_dilAmp_norm_sq W ca cb]
    have hsplit_ca : ∀ wa : W.A,
        (∑ ca : Option Bool, ∑ a₁ : P₁.A, ∑ a₂ : P₂.A, ∑ m1A : P₁.M, ∑ m2A : P₂.M,
          ∑ wm : W.M, ∑ m₁ : P₁.M, ∑ m₂ : P₂.M,
          ∑ wb : W.B, ∑ cb : Option Bool, ∑ b₁ : P₁.B, ∑ b₂ : P₂.B,
            match ca, cb with
            | some false, some false =>
                (dilAmp W (some false) (some false) wa wm wb *
                  star (dilAmp W (some false) (some false) wa wm wb)) *
                (P₂.initA.ofLp a₂ * star (P₂.initA.ofLp a₂)) *
                (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
                (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
                (P₂.initM.ofLp m₂ * star (P₂.initM.ofLp m₂)) *
                (P₂.initB.ofLp b₂ * star (P₂.initB.ofLp b₂)) *
                ∑ a₁₂ : P₁.A, ∑ b₁₂ : P₁.B, P₁.measA.effect o a₁ a₁₂ * P₁.measB.effect y b₁ b₁₂ *
                  (P₁.finalState.ofLp (a₁₂, m₁, b₁₂) * star (P₁.finalState.ofLp (a₁, m₁, b₁)))
            | some true, some true =>
                (dilAmp W (some true) (some true) wa wm wb *
                  star (dilAmp W (some true) (some true) wa wm wb)) *
                (P₁.initA.ofLp a₁ * star (P₁.initA.ofLp a₁)) *
                (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
                (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
                (P₁.initM.ofLp m₁ * star (P₁.initM.ofLp m₁)) *
                (P₁.initB.ofLp b₁ * star (P₁.initB.ofLp b₁)) *
                ∑ a₂₂ : P₂.A, ∑ b₂₂ : P₂.B, P₂.measA.effect o a₂ a₂₂ * P₂.measB.effect y b₂ b₂₂ *
                  (P₂.finalState.ofLp (a₂₂, m₂, b₂₂) * star (P₂.finalState.ofLp (a₂, m₂, b₂)))
            | _, _ => 0) =
        (∑ wm : W.M, ∑ wb : W.B,
          dilAmp W (some false) (some false) wa wm wb *
            star (dilAmp W (some false) (some false) wa wm wb)) *
          ((P₁.measA.effect o ⊗ₖ ((1 : Matrix P₁.M P₁.M ℂ) ⊗ₖ P₁.measB.effect y)) *
            pureState P₁.finalState).trace +
        (∑ wm : W.M, ∑ wb : W.B,
          dilAmp W (some true) (some true) wa wm wb *
            star (dilAmp W (some true) (some true) wa wm wb)) *
          ((P₂.measA.effect o ⊗ₖ ((1 : Matrix P₂.M P₂.M ℂ) ⊗ₖ P₂.measB.effect y)) *
            pureState P₂.finalState).trace := by
      intro wa
      rw [Fintype.sum_option, Fintype.sum_bool]
      have hnone : (∑ a₁ : P₁.A, ∑ a₂ : P₂.A, ∑ m1A : P₁.M, ∑ m2A : P₂.M,
          ∑ wm : W.M, ∑ m₁ : P₁.M, ∑ m₂ : P₂.M,
          ∑ wb : W.B, ∑ cb : Option Bool, ∑ b₁ : P₁.B, ∑ b₂ : P₂.B, (0 : ℂ)) = 0 := by simp
      rw [hnone, zero_add, add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · -- `ca = some false`
        have hcb_col : ∀ a₁ a₂ m1A m2A wm m₁ m₂ wb,
            (∑ cb : Option Bool, ∑ b₁ : P₁.B, ∑ b₂ : P₂.B,
              match (some false : Option Bool), cb with
              | some false, some false =>
                  (dilAmp W (some false) (some false) wa wm wb *
                    star (dilAmp W (some false) (some false) wa wm wb)) *
                  (P₂.initA.ofLp a₂ * star (P₂.initA.ofLp a₂)) *
                  (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
                  (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
                  (P₂.initM.ofLp m₂ * star (P₂.initM.ofLp m₂)) *
                  (P₂.initB.ofLp b₂ * star (P₂.initB.ofLp b₂)) *
                  ∑ a₁₂ : P₁.A, ∑ b₁₂ : P₁.B,
                    P₁.measA.effect o a₁ a₁₂ * P₁.measB.effect y b₁ b₁₂ *
                    (P₁.finalState.ofLp (a₁₂, m₁, b₁₂) * star (P₁.finalState.ofLp (a₁, m₁, b₁)))
              | _, _ => 0) =
            (dilAmp W (some false) (some false) wa wm wb *
              star (dilAmp W (some false) (some false) wa wm wb)) *
            (P₂.initA.ofLp a₂ * star (P₂.initA.ofLp a₂)) *
            (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
            (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
            (P₂.initM.ofLp m₂ * star (P₂.initM.ofLp m₂)) *
            ∑ b₁ : P₁.B, ∑ a₁₂ : P₁.A, ∑ b₁₂ : P₁.B,
              P₁.measA.effect o a₁ a₁₂ * P₁.measB.effect y b₁ b₁₂ *
                (P₁.finalState.ofLp (a₁₂, m₁, b₁₂) * star (P₁.finalState.ofLp (a₁, m₁, b₁))) := by
          intro a₁ a₂ m1A m2A wm m₁ m₂ wb
          rw [Fintype.sum_option, Fintype.sum_bool]
          simp only [Finset.sum_const_zero, zero_add]
          have hfact : ∀ b₁ : P₁.B,
              (∑ b₂ : P₂.B,
                (dilAmp W (some false) (some false) wa wm wb *
                  star (dilAmp W (some false) (some false) wa wm wb)) *
                (P₂.initA.ofLp a₂ * star (P₂.initA.ofLp a₂)) *
                (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
                (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
                (P₂.initM.ofLp m₂ * star (P₂.initM.ofLp m₂)) *
                (P₂.initB.ofLp b₂ * star (P₂.initB.ofLp b₂)) *
                ∑ a₁₂ : P₁.A, ∑ b₁₂ : P₁.B, P₁.measA.effect o a₁ a₁₂ * P₁.measB.effect y b₁ b₁₂ *
                  (P₁.finalState.ofLp (a₁₂, m₁, b₁₂) * star (P₁.finalState.ofLp (a₁, m₁, b₁)))) =
              (dilAmp W (some false) (some false) wa wm wb *
                star (dilAmp W (some false) (some false) wa wm wb)) *
              (P₂.initA.ofLp a₂ * star (P₂.initA.ofLp a₂)) *
              (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
              (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
              (P₂.initM.ofLp m₂ * star (P₂.initM.ofLp m₂)) *
              (∑ a₁₂ : P₁.A, ∑ b₁₂ : P₁.B, P₁.measA.effect o a₁ a₁₂ * P₁.measB.effect y b₁ b₁₂ *
                (P₁.finalState.ofLp (a₁₂, m₁, b₁₂) * star (P₁.finalState.ofLp (a₁, m₁,
                  b₁)))) := by
            intro b₁
            have hre : ∀ b₂ : P₂.B,
                (dilAmp W (some false) (some false) wa wm wb *
                  star (dilAmp W (some false) (some false) wa wm wb)) *
                (P₂.initA.ofLp a₂ * star (P₂.initA.ofLp a₂)) *
                (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
                (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
                (P₂.initM.ofLp m₂ * star (P₂.initM.ofLp m₂)) *
                (P₂.initB.ofLp b₂ * star (P₂.initB.ofLp b₂)) *
                (∑ a₁₂ : P₁.A, ∑ b₁₂ : P₁.B, P₁.measA.effect o a₁ a₁₂ * P₁.measB.effect y b₁ b₁₂ *
                  (P₁.finalState.ofLp (a₁₂, m₁, b₁₂) * star (P₁.finalState.ofLp (a₁, m₁, b₁)))) =
                (P₂.initB.ofLp b₂ * star (P₂.initB.ofLp b₂)) *
                ((dilAmp W (some false) (some false) wa wm wb *
                  star (dilAmp W (some false) (some false) wa wm wb)) *
                (P₂.initA.ofLp a₂ * star (P₂.initA.ofLp a₂)) *
                (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
                (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
                (P₂.initM.ofLp m₂ * star (P₂.initM.ofLp m₂)) *
                (∑ a₁₂ : P₁.A, ∑ b₁₂ : P₁.B, P₁.measA.effect o a₁ a₁₂ * P₁.measB.effect y b₁ b₁₂ *
                  (P₁.finalState.ofLp (a₁₂, m₁, b₁₂) * star (P₁.finalState.ofLp (a₁, m₁,
                    b₁))))) :=
              fun _ => by ring
            simp_rw [hre, ← Finset.sum_mul, hnorm_sum P₂.initB P₂.initB_norm, one_mul]
          simp_rw [hfact, ← Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
          Finset.sum_congr rfl fun m1A _ => Finset.sum_congr rfl fun m2A _ =>
          Finset.sum_congr rfl fun wm _ => Finset.sum_congr rfl fun m₁ _ =>
          Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun wb _ =>
            hcb_col a₁ a₂ m1A m2A wm m₁ m₂ wb) ?_
        rw [hprob_eq P₁]
        let D1 (wm : W.M) (wb : W.B) : ℂ :=
          dilAmp W (some false) (some false) wa wm wb *
            star (dilAmp W (some false) (some false) wa wm wb)
        let S1 (a₁ : P₁.A) (m₁ : P₁.M) : ℂ :=
          ∑ b₁ : P₁.B, ∑ a₁₂ : P₁.A, ∑ b₁₂ : P₁.B,
            P₁.measA.effect o a₁ a₁₂ * P₁.measB.effect y b₁ b₁₂ *
              (P₁.finalState.ofLp (a₁₂, m₁, b₁₂) * star (P₁.finalState.ofLp (a₁, m₁, b₁)))
        trans (∑ a₁ : P₁.A, ∑ a₂ : P₂.A, ∑ m1A : P₁.M, ∑ m2A : P₂.M,
            ∑ wm : W.M, ∑ m₁ : P₁.M, ∑ m₂ : P₂.M, ∑ wb : W.B,
              (P₂.initA.ofLp a₂ * star (P₂.initA.ofLp a₂)) *
              ((P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
              ((P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
              ((P₂.initM.ofLp m₂ * star (P₂.initM.ofLp m₂)) *
              (D1 wm wb * S1 a₁ m₁)))))
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_mul, hnorm_sum P₂.initM P₂.initM_norm,
          hnorm_sum P₁.initM P₁.initM_norm, hnorm_sum P₂.initA P₂.initA_norm, one_mul]
        have hpull :
            (∑ a₁ : P₁.A, ∑ wm : W.M, ∑ m₁ : P₁.M, (∑ wb : W.B, D1 wm wb) * S1 a₁ m₁) =
            (∑ wm : W.M, ∑ wb : W.B, D1 wm wb) * (∑ a₁ : P₁.A, ∑ m₁ : P₁.M, S1 a₁ m₁) := by
          have h1 : ∀ a₁ : P₁.A,
              (∑ wm : W.M, ∑ m₁ : P₁.M, (∑ wb : W.B, D1 wm wb) * S1 a₁ m₁) =
              (∑ wm : W.M, ∑ wb : W.B, D1 wm wb) * ∑ m₁ : P₁.M, S1 a₁ m₁ := fun a₁ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          simp_rw [h1, ← Finset.mul_sum]
        refine Eq.trans hpull ?_
        congr 1
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        dsimp only [S1]
        calc (∑ m₁ : P₁.M, ∑ b₁ : P₁.B, ∑ a₁₂ : P₁.A, ∑ b₁₂ : P₁.B,
                P₁.measA.effect o a₁ a₁₂ * P₁.measB.effect y b₁ b₁₂ *
                  (P₁.finalState.ofLp (a₁₂, m₁, b₁₂) * star (P₁.finalState.ofLp (a₁, m₁, b₁))))
            = ∑ m₁ : P₁.M, ∑ a₁₂ : P₁.A, ∑ b₁ : P₁.B, ∑ b₁₂ : P₁.B,
                P₁.measA.effect o a₁ a₁₂ * P₁.measB.effect y b₁ b₁₂ *
                  (P₁.finalState.ofLp (a₁₂, m₁, b₁₂) * star (P₁.finalState.ofLp (a₁, m₁, b₁))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      · -- `ca = some true`
        have hcb_col : ∀ a₁ a₂ m1A m2A wm m₁ m₂ wb,
            (∑ cb : Option Bool, ∑ b₁ : P₁.B, ∑ b₂ : P₂.B,
              match (some true : Option Bool), cb with
              | some true, some true =>
                  (dilAmp W (some true) (some true) wa wm wb *
                    star (dilAmp W (some true) (some true) wa wm wb)) *
                  (P₁.initA.ofLp a₁ * star (P₁.initA.ofLp a₁)) *
                  (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
                  (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
                  (P₁.initM.ofLp m₁ * star (P₁.initM.ofLp m₁)) *
                  (P₁.initB.ofLp b₁ * star (P₁.initB.ofLp b₁)) *
                  ∑ a₂₂ : P₂.A, ∑ b₂₂ : P₂.B,
                    P₂.measA.effect o a₂ a₂₂ * P₂.measB.effect y b₂ b₂₂ *
                    (P₂.finalState.ofLp (a₂₂, m₂, b₂₂) * star (P₂.finalState.ofLp (a₂, m₂, b₂)))
              | _, _ => 0) =
            (dilAmp W (some true) (some true) wa wm wb *
              star (dilAmp W (some true) (some true) wa wm wb)) *
            (P₁.initA.ofLp a₁ * star (P₁.initA.ofLp a₁)) *
            (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
            (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
            (P₁.initM.ofLp m₁ * star (P₁.initM.ofLp m₁)) *
            ∑ b₂ : P₂.B, ∑ a₂₂ : P₂.A, ∑ b₂₂ : P₂.B,
              P₂.measA.effect o a₂ a₂₂ * P₂.measB.effect y b₂ b₂₂ *
                (P₂.finalState.ofLp (a₂₂, m₂, b₂₂) * star (P₂.finalState.ofLp (a₂, m₂, b₂))) := by
          intro a₁ a₂ m1A m2A wm m₁ m₂ wb
          rw [Fintype.sum_option, Fintype.sum_bool]
          simp only [Finset.sum_const_zero, zero_add, add_zero]
          rw [Finset.sum_comm]
          have hfact : ∀ b₂ : P₂.B,
              (∑ b₁ : P₁.B,
                (dilAmp W (some true) (some true) wa wm wb *
                  star (dilAmp W (some true) (some true) wa wm wb)) *
                (P₁.initA.ofLp a₁ * star (P₁.initA.ofLp a₁)) *
                (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
                (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
                (P₁.initM.ofLp m₁ * star (P₁.initM.ofLp m₁)) *
                (P₁.initB.ofLp b₁ * star (P₁.initB.ofLp b₁)) *
                ∑ a₂₂ : P₂.A, ∑ b₂₂ : P₂.B, P₂.measA.effect o a₂ a₂₂ * P₂.measB.effect y b₂ b₂₂ *
                  (P₂.finalState.ofLp (a₂₂, m₂, b₂₂) * star (P₂.finalState.ofLp (a₂, m₂, b₂)))) =
              (dilAmp W (some true) (some true) wa wm wb *
                star (dilAmp W (some true) (some true) wa wm wb)) *
              (P₁.initA.ofLp a₁ * star (P₁.initA.ofLp a₁)) *
              (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
              (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
              (P₁.initM.ofLp m₁ * star (P₁.initM.ofLp m₁)) *
              (∑ a₂₂ : P₂.A, ∑ b₂₂ : P₂.B, P₂.measA.effect o a₂ a₂₂ * P₂.measB.effect y b₂ b₂₂ *
                (P₂.finalState.ofLp (a₂₂, m₂, b₂₂) * star (P₂.finalState.ofLp (a₂, m₂,
                  b₂)))) := by
            intro b₂
            have hre : ∀ b₁ : P₁.B,
                (dilAmp W (some true) (some true) wa wm wb *
                  star (dilAmp W (some true) (some true) wa wm wb)) *
                (P₁.initA.ofLp a₁ * star (P₁.initA.ofLp a₁)) *
                (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
                (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
                (P₁.initM.ofLp m₁ * star (P₁.initM.ofLp m₁)) *
                (P₁.initB.ofLp b₁ * star (P₁.initB.ofLp b₁)) *
                (∑ a₂₂ : P₂.A, ∑ b₂₂ : P₂.B, P₂.measA.effect o a₂ a₂₂ * P₂.measB.effect y b₂ b₂₂ *
                  (P₂.finalState.ofLp (a₂₂, m₂, b₂₂) * star (P₂.finalState.ofLp (a₂, m₂, b₂)))) =
                (P₁.initB.ofLp b₁ * star (P₁.initB.ofLp b₁)) *
                ((dilAmp W (some true) (some true) wa wm wb *
                  star (dilAmp W (some true) (some true) wa wm wb)) *
                (P₁.initA.ofLp a₁ * star (P₁.initA.ofLp a₁)) *
                (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
                (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
                (P₁.initM.ofLp m₁ * star (P₁.initM.ofLp m₁)) *
                (∑ a₂₂ : P₂.A, ∑ b₂₂ : P₂.B, P₂.measA.effect o a₂ a₂₂ * P₂.measB.effect y b₂ b₂₂ *
                  (P₂.finalState.ofLp (a₂₂, m₂, b₂₂) * star (P₂.finalState.ofLp (a₂, m₂,
                    b₂))))) :=
              fun _ => by ring
            simp_rw [hre, ← Finset.sum_mul, hnorm_sum P₁.initB P₁.initB_norm, one_mul]
          simp_rw [hfact, ← Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
          Finset.sum_congr rfl fun m1A _ => Finset.sum_congr rfl fun m2A _ =>
          Finset.sum_congr rfl fun wm _ => Finset.sum_congr rfl fun m₁ _ =>
          Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun wb _ =>
            hcb_col a₁ a₂ m1A m2A wm m₁ m₂ wb) ?_
        rw [hprob_eq P₂]
        let D2 (wm : W.M) (wb : W.B) : ℂ :=
          dilAmp W (some true) (some true) wa wm wb *
            star (dilAmp W (some true) (some true) wa wm wb)
        let S2 (a₂ : P₂.A) (m₂ : P₂.M) : ℂ :=
          ∑ b₂ : P₂.B, ∑ a₂₂ : P₂.A, ∑ b₂₂ : P₂.B,
            P₂.measA.effect o a₂ a₂₂ * P₂.measB.effect y b₂ b₂₂ *
              (P₂.finalState.ofLp (a₂₂, m₂, b₂₂) * star (P₂.finalState.ofLp (a₂, m₂, b₂)))
        trans (∑ a₁ : P₁.A, ∑ a₂ : P₂.A, ∑ m1A : P₁.M, ∑ m2A : P₂.M,
            ∑ wm : W.M, ∑ m₁ : P₁.M, ∑ m₂ : P₂.M, ∑ wb : W.B,
              (P₁.initA.ofLp a₁ * star (P₁.initA.ofLp a₁)) *
              ((P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
              ((P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
              ((P₁.initM.ofLp m₁ * star (P₁.initM.ofLp m₁)) *
              (D2 wm wb * S2 a₂ m₂)))))
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_mul, hnorm_sum P₁.initM P₁.initM_norm,
          hnorm_sum P₂.initM P₂.initM_norm, hnorm_sum P₁.initA P₁.initA_norm, one_mul]
        have hpull :
            (∑ a₂ : P₂.A, ∑ wm : W.M, ∑ m₂ : P₂.M, (∑ wb : W.B, D2 wm wb) * S2 a₂ m₂) =
            (∑ wm : W.M, ∑ wb : W.B, D2 wm wb) * (∑ a₂ : P₂.A, ∑ m₂ : P₂.M, S2 a₂ m₂) := by
          have h1 : ∀ a₂ : P₂.A,
              (∑ wm : W.M, ∑ m₂ : P₂.M, (∑ wb : W.B, D2 wm wb) * S2 a₂ m₂) =
              (∑ wm : W.M, ∑ wb : W.B, D2 wm wb) * ∑ m₂ : P₂.M, S2 a₂ m₂ := fun a₂ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          simp_rw [h1, ← Finset.mul_sum]
        refine Eq.trans hpull ?_
        congr 1
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        dsimp only [S2]
        calc (∑ m₂ : P₂.M, ∑ b₂ : P₂.B, ∑ a₂₂ : P₂.A, ∑ b₂₂ : P₂.B,
                P₂.measA.effect o a₂ a₂₂ * P₂.measB.effect y b₂ b₂₂ *
                  (P₂.finalState.ofLp (a₂₂, m₂, b₂₂) * star (P₂.finalState.ofLp (a₂, m₂, b₂))))
            = ∑ m₂ : P₂.M, ∑ a₂₂ : P₂.A, ∑ b₂ : P₂.B, ∑ b₂₂ : P₂.B,
                P₂.measA.effect o a₂ a₂₂ * P₂.measB.effect y b₂ b₂₂ *
                  (P₂.finalState.ofLp (a₂₂, m₂, b₂₂) * star (P₂.finalState.ofLp (a₂, m₂, b₂))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    refine Eq.trans (Finset.sum_congr rfl fun wa _ => hsplit_ca wa) ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hdil_sum, hdil_sum,
      hW.1, hW.2]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, pureState_apply]
  exact htr

/-- Completeness of `composeBalanceROT W P₁ P₂`: whenever `W` is `z`-complete and `P₁, P₂` are
complete ROT protocols, `composeBalanceROT W P₁ P₂` is a complete ROT protocol. -/
theorem composeBalanceROT_complete {z : ℝ} {W : CFProtocol} {P₁ P₂ : ROTProtocol}
    (hW : IsCFComplete z W) (hP₁ : IsROTComplete P₁) (hP₂ : IsROTComplete P₂) :
    IsROTComplete (composeBalanceROT W P₁ P₂) := by
  let Q := composeBalanceROT W P₁ P₂
  let R := balRounds W P₁ P₂
  let init := prodState (balInitA W P₁ P₂) (prodState (balInitM W P₁ P₂) (balInitB W P₁ P₂))
  -- Phase 1 (`0 .. W.rounds`): runs `W` on `(wA, wM, wB)` leaving other registers in initial state
  have hphase1 : ∀ (k : ℕ) (hk : k ≤ W.rounds),
      runRounds k (fun i => balUnitaryA W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => balUnitaryB W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init =
      WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
        (runRounds k (fun i => W.unitaryA ⟨i.1, by omega⟩) (fun i => W.unitaryB ⟨i.1, by omega⟩)
          W.initState).ofLp (p.1.wA, p.2.1.wM, p.2.2.wB) *
        (basisKet (none : Option Bool)).ofLp p.1.cA *
        (basisKet (none : Option Bool)).ofLp p.2.2.cB *
        P₁.initA.ofLp p.1.a1 * P₂.initA.ofLp p.1.a2 *
        P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
        P₁.initM.ofLp p.2.1.m1 * P₂.initM.ofLp p.2.1.m2 *
        P₁.initB.ofLp p.2.2.b1 * P₂.initB.ofLp p.2.2.b2 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [runRounds_zero, runRounds_zero]
      ext ⟨a, m, b⟩
      simp only [init, prodState_apply, balInitA_apply, balInitM_apply, balInitB_apply,
        TwoPartyProtocol.initState_eq]
      ring
    | succ k ih =>
      intro hk
      rw [runRounds_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hlt : k < W.rounds := by omega
      have hA : balUnitaryA W P₁ P₂ ⟨k, by dsimp only [balRounds_eq]; omega⟩ =
          @embedUnitary _ _ _ (Classical.decEq _) (equivAW W P₁ P₂) (W.unitaryA ⟨k, hlt⟩) := by
        rw [balUnitaryA_eq]; simp [hlt]
      have hB : balUnitaryB W P₁ P₂ ⟨k, by dsimp only [balRounds_eq]; omega⟩ =
          @embedUnitary _ _ _ (Classical.decEq _) (equivBW W P₁ P₂) (W.unitaryB ⟨k, hlt⟩) := by
        rw [balUnitaryB_eq]; simp [hlt]
      rw [hA, hB]
      ext ⟨a, m, b⟩
      rw [@applyMat_liftB_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
      simp_rw [@applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
      rw [runRounds_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [applyMat_liftB_apply]
      simp_rw [applyMat_liftA_apply]
      simp only [equivAW_apply, equivAW_symm_apply, equivBW_apply, equivBW_symm_apply,
        Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun wm' _ => Finset.sum_congr rfl fun wb' _ => ?_
      have hmul : ∀ (U S c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : ℂ),
          U * S * c1 * c2 * c3 * c4 * c5 * c6 * c7 * c8 * c9 * c10 =
            U * (S * (c1 * c2 * c3 * c4 * c5 * c6 * c7 * c8 * c9 * c10)) :=
        fun _ _ _ _ _ _ _ _ _ _ _ _ => by ring
      rw [hmul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun wa' _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun wm'' _ => by ring
  -- Phase 2 (round `W.rounds`): coherent Naimark POVM dilations on Alice and Bob
  have hphase2 :
      runRounds (W.rounds + 1)
        (fun i => balUnitaryA W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => balUnitaryB W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init =
      WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
        dilAmp W p.1.cA p.2.2.cB p.1.wA p.2.1.wM p.2.2.wB *
        P₁.initA.ofLp p.1.a1 * P₂.initA.ofLp p.1.a2 *
        P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
        P₁.initM.ofLp p.2.1.m1 * P₂.initM.ofLp p.2.1.m2 *
        P₁.initB.ofLp p.2.2.b1 * P₂.initB.ofLp p.2.2.b2 := by
    rw [runRounds_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hphase1 W.rounds le_rfl]
    have hA : balUnitaryA W P₁ P₂ ⟨W.rounds, by dsimp only [balRounds_eq]; omega⟩ =
        @embedUnitary _ _ _ (Classical.decEq _) (equivADil W P₁ P₂)
          (povmDilationUnitary W.measA none) := by
      rw [balUnitaryA_eq]; simp
    have hB : balUnitaryB W P₁ P₂ ⟨W.rounds, by dsimp only [balRounds_eq]; omega⟩ =
        @embedUnitary _ _ _ (Classical.decEq _) (equivBDil W P₁ P₂)
          (povmDilationUnitary W.measB none) := by
      rw [balUnitaryB_eq]; simp
    rw [hA, hB]
    ext ⟨a, m, b⟩
    rw [@applyMat_liftB_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
    simp_rw [@applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
    simp only [equivADil_apply, equivADil_symm_apply, equivBDil_apply, equivBDil_symm_apply,
      Fintype.sum_prod_type]
    have hWfin : runRounds W.rounds (fun i => W.unitaryA ⟨i.1, i.2⟩)
        (fun i => W.unitaryB ⟨i.1, i.2⟩) W.initState = W.finalState := by
      rw [W.finalState_eq]
    simp_rw [hWfin]
    have hcollapseB : ∀ wb' : W.B,
        (∑ cb' : Option Bool,
          povmDilationUnitary W.measB none (b.wB, b.cB) (wb', cb') *
            ∑ wa' : W.A, ∑ ca' : Option Bool,
              povmDilationUnitary W.measA none (a.wA, a.cA) (wa', ca') *
                (W.finalState.ofLp (wa', m.wM, wb') *
                  (basisKet (none : Option Bool)).ofLp ca' *
                  (basisKet (none : Option Bool)).ofLp cb' *
                  P₁.initA.ofLp a.a1 * P₂.initA.ofLp a.a2 *
                  P₁.initM.ofLp a.m1A * P₂.initM.ofLp a.m2A *
                  P₁.initM.ofLp m.m1 * P₂.initM.ofLp m.m2 *
                  P₁.initB.ofLp b.b1 * P₂.initB.ofLp b.b2)) =
        povmDilationUnitary W.measB none (b.wB, b.cB) (wb', none) *
          ∑ wa' : W.A, povmDilationUnitary W.measA none (a.wA, a.cA) (wa', none) *
            (W.finalState.ofLp (wa', m.wM, wb') *
              P₁.initA.ofLp a.a1 * P₂.initA.ofLp a.a2 *
              P₁.initM.ofLp a.m1A * P₂.initM.ofLp a.m2A *
              P₁.initM.ofLp m.m1 * P₂.initM.ofLp m.m2 *
              P₁.initB.ofLp b.b1 * P₂.initB.ofLp b.b2) := by
      intro wb'
      rw [Finset.sum_eq_single (none : Option Bool)]
      · congr 1
        refine Finset.sum_congr rfl fun wa' _ => ?_
        rw [Finset.sum_eq_single (none : Option Bool)]
        · simp [basisKet_apply]
        · intro z _ hne; simp [basisKet_apply, hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hne
        have h0 : (basisKet (none : Option Bool)).ofLp z = 0 := by simp [basisKet_apply, hne]
        simp [h0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hcollapseB]
    dsimp only [dilAmp]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun wa' _ => Finset.sum_congr rfl fun wb' _ => by ring
  -- Phase 3 & 4 (`t ≤ max P₁.rounds P₂.rounds`): exact subprotocol states on matching coin outcomes
  let st1 (t : ℕ) : EuclideanSpace ℂ (P₁.A × (P₁.M × P₁.B)) :=
    let j := t - (max P₁.rounds P₂.rounds - P₁.rounds)
    if hj : j ≤ P₁.rounds then
      runRounds j (fun i => P₁.unitaryA ⟨i.1, by omega⟩)
        (fun i => P₁.unitaryB ⟨i.1, by omega⟩) P₁.initState
    else P₁.initState
  let st2 (t : ℕ) : EuclideanSpace ℂ (P₂.A × (P₂.M × P₂.B)) :=
    let k := t - (max P₁.rounds P₂.rounds - P₂.rounds)
    if hk : k ≤ P₂.rounds then
      runRounds k (fun i => P₂.unitaryA ⟨i.1, by omega⟩)
        (fun i => P₂.unitaryB ⟨i.1, by omega⟩) P₂.initState
    else P₂.initState
  have hphase3 : ∀ (t : ℕ) (ht : t ≤ max P₁.rounds P₂.rounds),
      runRounds (W.rounds + 1 + t)
        (fun i => balUnitaryA W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => balUnitaryB W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init =
      WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
        match p.1.cA, p.2.2.cB with
        | some false, some false =>
            dilAmp W (some false) (some false) p.1.wA p.2.1.wM p.2.2.wB *
            (st1 t).ofLp (p.1.a1, p.2.1.m1, p.2.2.b1) *
            P₂.initA.ofLp p.1.a2 * P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
            P₂.initM.ofLp p.2.1.m2 * P₂.initB.ofLp p.2.2.b2
        | some true, some true =>
            dilAmp W (some true) (some true) p.1.wA p.2.1.wM p.2.2.wB *
            P₁.initA.ofLp p.1.a1 *
            (st2 t).ofLp (p.1.a2, p.2.1.m2, p.2.2.b2) *
            P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
            P₁.initM.ofLp p.2.1.m1 * P₁.initB.ofLp p.2.2.b1
        | _, _ => 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [runRounds_cast (Nat.add_zero (W.rounds + 1))]
      have hst10 : st1 0 = P₁.initState := by
        dsimp only [st1]
        simp only [Nat.zero_sub, Nat.zero_le, ↓reduceDIte]
        rw [runRounds_cast (Nat.zero_sub _), runRounds_zero]
      have hst20 : st2 0 = P₂.initState := by
        dsimp only [st2]
        simp only [Nat.zero_sub, Nat.zero_le, ↓reduceDIte]
        rw [runRounds_cast (Nat.zero_sub _), runRounds_zero]
      have h2eq : runRounds (W.rounds + 1)
          (fun i => balUnitaryA W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
          (fun i => balUnitaryB W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init =
        runRounds (W.rounds + 1)
          (fun i => balUnitaryA W P₁ P₂ ⟨(i.cast (Nat.add_zero _).symm).1,
            by dsimp only [balRounds_eq]; omega⟩)
          (fun i => balUnitaryB W P₁ P₂ ⟨(i.cast (Nat.add_zero _).symm).1,
            by dsimp only [balRounds_eq]; omega⟩) init := rfl
      rw [← h2eq, hphase2]
      ext ⟨a, m, b⟩
      dsimp only
      cases hca : a.cA with
      | none =>
        have h0 := dilAmp_eq_zero_of_ne hW (ca := none) (cb := b.cB) (by simp) (by simp)
          a.wA m.wM b.wB
        simp [h0]
      | some c1 =>
        cases hcb : b.cB with
        | none =>
          have h0 := dilAmp_eq_zero_of_ne hW (ca := some c1) (cb := none) (by simp) (by simp)
            a.wA m.wM b.wB
          simp [h0]
        | some c2 =>
          cases c1 <;> cases c2
          · simp only [hst10, TwoPartyProtocol.initState_eq, prodState_apply]; ring
          · have h0 := dilAmp_eq_zero_of_ne hW (ca := some false) (cb := some true)
              (by simp) (by simp) a.wA m.wM b.wB
            simp [h0]
          · have h0 := dilAmp_eq_zero_of_ne hW (ca := some true) (cb := some false)
              (by simp) (by simp) a.wA m.wM b.wB
            simp [h0]
          · simp only [hst20, TwoPartyProtocol.initState_eq, prodState_apply]; ring
    | succ t ih =>
      intro ht
      rw [runRounds_cast (Nat.add_assoc (W.rounds + 1) t 1).symm, runRounds_succ]
      have hih := ih (by omega)
      have hrec : runRounds (W.rounds + 1 + t)
          (fun i => balUnitaryA W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
          (fun i => balUnitaryB W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init =
        runRounds (W.rounds + 1 + t)
          (fun i => balUnitaryA W P₁ P₂
            ⟨((i.castSucc).cast (Nat.add_assoc (W.rounds + 1) t 1).symm).1,
              by dsimp only [balRounds_eq]; simp only [Fin.val_cast, Fin.val_castSucc]; omega⟩)
          (fun i => balUnitaryB W P₁ P₂
            ⟨((i.castSucc).cast (Nat.add_assoc (W.rounds + 1) t 1).symm).1,
              by dsimp only [balRounds_eq]; simp only [Fin.val_cast, Fin.val_castSucc]; omega⟩)
          init := rfl
      rw [← hrec, hih]
      set r := W.rounds + 1 + t
      have hr_gt : ¬ r < W.rounds := by omega
      have hr_ne : r ≠ W.rounds := by omega
      have hr_lt : r < balRounds W P₁ P₂ := by dsimp only [balRounds_eq, r]; omega
      have hA : balUnitaryA W P₁ P₂ ⟨r, hr_lt⟩ =
          balStepA1 W P₁ P₂ r * balStepA2 W P₁ P₂ r := by
        rw [balUnitaryA_eq]; simp [hr_gt, hr_ne]
      have hB : balUnitaryB W P₁ P₂ ⟨r, hr_lt⟩ =
          balStepB1 W P₁ P₂ r * balStepB2 W P₁ P₂ r := by
        rw [balUnitaryB_eq]; simp [hr_gt, hr_ne]
      dsimp only
      have hidx : ((Fin.last (W.rounds + 1 + t)).cast (Nat.add_assoc (W.rounds + 1) t 1).symm).1 =
          r := rfl
      rw [show (⟨((Fin.last (W.rounds + 1 + t)).cast (Nat.add_assoc (W.rounds + 1) t 1).symm).1,
            _⟩ : Fin (balRounds W P₁ P₂)) = ⟨r, hr_lt⟩ from Fin.ext hidx]
      rw [hA, hB, liftA_mul, liftB_mul, applyMat_mul, applyMat_mul]
      -- Evaluate `balStepA2` then `balStepA1` then `balStepB2` then `balStepB1`
      let ψt : EuclideanSpace ℂ (BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂)) :=
        WithLp.toLp 2 fun p =>
          match p.1.cA, p.2.2.cB with
          | some false, some false =>
              dilAmp W (some false) (some false) p.1.wA p.2.1.wM p.2.2.wB *
              (st1 t).ofLp (p.1.a1, p.2.1.m1, p.2.2.b1) *
              P₂.initA.ofLp p.1.a2 * P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
              P₂.initM.ofLp p.2.1.m2 * P₂.initB.ofLp p.2.2.b2
          | some true, some true =>
              dilAmp W (some true) (some true) p.1.wA p.2.1.wM p.2.2.wB *
              P₁.initA.ofLp p.1.a1 *
              (st2 t).ofLp (p.1.a2, p.2.1.m2, p.2.2.b2) *
              P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
              P₁.initM.ofLp p.2.1.m1 * P₁.initB.ofLp p.2.2.b1
          | _, _ => 0
      -- Step A2: acts only when `cA = some true` and `balStart2 ≤ r`
      let st2A : EuclideanSpace ℂ (P₂.A × (P₂.M × P₂.B)) :=
        if h2 : balStart2 W P₁ P₂ ≤ r then
          applyMat (liftA (P₂.unitaryA ⟨r - balStart2 W P₁ P₂, by
            dsimp only [balStart2_eq, r] at h2 ⊢; omega⟩)) (st2 t)
        else st2 t
      have hA2 : applyMat (liftA (balStepA2 W P₁ P₂ r)) ψt =
          WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
            match p.1.cA, p.2.2.cB with
            | some false, some false =>
                dilAmp W (some false) (some false) p.1.wA p.2.1.wM p.2.2.wB *
                (st1 t).ofLp (p.1.a1, p.2.1.m1, p.2.2.b1) *
                P₂.initA.ofLp p.1.a2 * P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                P₂.initM.ofLp p.2.1.m2 * P₂.initB.ofLp p.2.2.b2
            | some true, some true =>
                dilAmp W (some true) (some true) p.1.wA p.2.1.wM p.2.2.wB *
                P₁.initA.ofLp p.1.a1 *
                st2A.ofLp (p.1.a2, p.2.1.m2, p.2.2.b2) *
                P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                P₁.initM.ofLp p.2.1.m1 * P₁.initB.ofLp p.2.2.b1
            | _, _ => 0 := by
        rw [balStepA2_eq]
        have hr_lt : r < balRounds W P₁ P₂ := by dsimp only [balRounds_eq, r]; omega
        by_cases h2 : balStart2 W P₁ P₂ ≤ r
        · simp only [h2, hr_lt, and_self, ↓reduceDIte]
          have hswap : ∀ ψ : EuclideanSpace ℂ (BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂)),
              (r - balStart2 W P₁ P₂ = 0) →
              ψ = ψt →
              applyMat (liftA (ctrlEmbed (equivASwap2 W P₁ P₂) (fun g => g.1 = some true)
                (swapUnitary P₂.M))) ψ = ψt := by
            intro ψ hk0 rfl
            have hst2_init : st2 t = P₂.initState := by
              have h0 : t - (max P₁.rounds P₂.rounds - P₂.rounds) = 0 := by
                dsimp only [balStart2_eq, r] at hk0; omega
              have hle : t - (max P₁.rounds P₂.rounds - P₂.rounds) ≤ P₂.rounds := by omega
              dsimp only [st2]
              simp only [hle, ↓reduceDIte]
              rw [runRounds_cast h0, runRounds_zero]
            ext ⟨a, m, b⟩
            rw [applyMat_liftA_ctrlEmbed]
            simp only [equivASwap2_apply, equivASwap2_symm_apply]
            by_cases hca : a.cA = some true
            · simp only [hca, ↓reduceIte]
              cases hcb : b.cB with
              | none =>
                simp [ψt, hca, hcb]
              | some cb' =>
                cases cb' with
                | false => simp [ψt, hca, hcb]
                | true =>
                  rw [Fintype.sum_prod_type, Finset.sum_eq_single m.m2]
                  · rw [Finset.sum_eq_single a.m2A]
                    · simp only [swapUnitary_apply, and_self, ↓reduceIte, one_mul,
                        ψt, hca, hcb, hst2_init, TwoPartyProtocol.initState_eq, prodState_apply]
                      ring
                    · intro z _ hne; simp [swapUnitary_apply, Ne.symm hne]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro z _ hne
                    exact Finset.sum_eq_zero fun _ _ => by simp [swapUnitary_apply, Ne.symm hne]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
            · simp only [hca, ↓reduceIte]
          have happly : ∀ (k : Fin P₂.rounds),
              k = ⟨r - balStart2 W P₁ P₂, by dsimp only [balStart2_eq, r] at h2 ⊢; omega⟩ →
              applyMat (liftA (ctrlEmbed (equivAP2 W P₁ P₂) (fun g => g.1 = some true)
                (P₂.unitaryA k))) ψt =
              WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
                match p.1.cA, p.2.2.cB with
                | some false, some false =>
                    dilAmp W (some false) (some false) p.1.wA p.2.1.wM p.2.2.wB *
                    (st1 t).ofLp (p.1.a1, p.2.1.m1, p.2.2.b1) *
                    P₂.initA.ofLp p.1.a2 * P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                    P₂.initM.ofLp p.2.1.m2 * P₂.initB.ofLp p.2.2.b2
                | some true, some true =>
                    dilAmp W (some true) (some true) p.1.wA p.2.1.wM p.2.2.wB *
                    P₁.initA.ofLp p.1.a1 *
                    st2A.ofLp (p.1.a2, p.2.1.m2, p.2.2.b2) *
                    P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                    P₁.initM.ofLp p.2.1.m1 * P₁.initB.ofLp p.2.2.b1
                | _, _ => 0 := by
            intro k hk
            ext ⟨a, m, b⟩
            rw [applyMat_liftA_ctrlEmbed]
            simp only [equivAP2_apply, equivAP2_symm_apply]
            by_cases hca : a.cA = some true
            · simp only [hca, ↓reduceIte]
              cases hcb : b.cB with
              | none => simp [ψt, hcb]
              | some cb' =>
                cases cb' with
                | false => simp [ψt, hcb]
                | true =>
                  simp only [st2A, h2, ↓reduceDIte, applyMat_liftA_apply, Fintype.sum_prod_type,
                    ψt, hcb, hk]
                  have hmul : ∀ (c1 c2 S c3 c4 c5 c6 : ℂ),
                      c1 * c2 * S * c3 * c4 * c5 * c6 = (c1 * c2 * c3 * c4 * c5 * c6) * S :=
                    fun _ _ _ _ _ _ _ => by ring
                  rw [hmul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a₂' _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun m₂' _ => by ring
            · simp only [hca, ↓reduceIte]
              cases hca' : a.cA with
              | none => simp [ψt, hca']
              | some ca' =>
                cases ca' with
                | false =>
                  cases hcb : b.cB with
                  | none => simp [ψt, hca', hcb]
                  | some cb' => cases cb' <;> simp [ψt, hca', hcb]
                | true => exact absurd hca' hca
          split_ifs with hk0
          · rw [liftA_mul, applyMat_mul, hswap ψt hk0 rfl]
            exact happly _ rfl
          · exact happly _ rfl
        · simp only [h2, false_and, ↓reduceDIte, liftA_one, applyMat_one, st2A]; rfl
      -- Step A1: acts only when `cA = some false` and `balStart1 ≤ r`
      let st1A : EuclideanSpace ℂ (P₁.A × (P₁.M × P₁.B)) :=
        if h1 : balStart1 W P₁ P₂ ≤ r then
          applyMat (liftA (P₁.unitaryA ⟨r - balStart1 W P₁ P₂, by
            dsimp only [balStart1_eq, r] at h1 ⊢; omega⟩)) (st1 t)
        else st1 t
      have hA1 : applyMat (liftA (balStepA1 W P₁ P₂ r))
            (applyMat (liftA (balStepA2 W P₁ P₂ r)) ψt) =
          WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
            match p.1.cA, p.2.2.cB with
            | some false, some false =>
                dilAmp W (some false) (some false) p.1.wA p.2.1.wM p.2.2.wB *
                st1A.ofLp (p.1.a1, p.2.1.m1, p.2.2.b1) *
                P₂.initA.ofLp p.1.a2 * P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                P₂.initM.ofLp p.2.1.m2 * P₂.initB.ofLp p.2.2.b2
            | some true, some true =>
                dilAmp W (some true) (some true) p.1.wA p.2.1.wM p.2.2.wB *
                P₁.initA.ofLp p.1.a1 *
                st2A.ofLp (p.1.a2, p.2.1.m2, p.2.2.b2) *
                P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                P₁.initM.ofLp p.2.1.m1 * P₁.initB.ofLp p.2.2.b1
            | _, _ => 0 := by
        rw [hA2]
        rw [balStepA1_eq]
        have hr_lt : r < balRounds W P₁ P₂ := by dsimp only [balRounds_eq, r]; omega
        by_cases h1 : balStart1 W P₁ P₂ ≤ r
        · simp only [h1, hr_lt, and_self, ↓reduceDIte]
          let ψmid : EuclideanSpace ℂ (BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂)) :=
            WithLp.toLp 2 fun p =>
              match p.1.cA, p.2.2.cB with
              | some false, some false =>
                  dilAmp W (some false) (some false) p.1.wA p.2.1.wM p.2.2.wB *
                  (st1 t).ofLp (p.1.a1, p.2.1.m1, p.2.2.b1) *
                  P₂.initA.ofLp p.1.a2 * P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                  P₂.initM.ofLp p.2.1.m2 * P₂.initB.ofLp p.2.2.b2
              | some true, some true =>
                  dilAmp W (some true) (some true) p.1.wA p.2.1.wM p.2.2.wB *
                  P₁.initA.ofLp p.1.a1 *
                  st2A.ofLp (p.1.a2, p.2.1.m2, p.2.2.b2) *
                  P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                  P₁.initM.ofLp p.2.1.m1 * P₁.initB.ofLp p.2.2.b1
              | _, _ => 0
          have hswap : (r - balStart1 W P₁ P₂ = 0) →
              applyMat (liftA (ctrlEmbed (equivASwap1 W P₁ P₂) (fun g => g.1 = some false)
                (swapUnitary P₁.M))) ψmid = ψmid := by
            intro hj0
            have hst1_init : st1 t = P₁.initState := by
              have h0 : t - (max P₁.rounds P₂.rounds - P₁.rounds) = 0 := by
                dsimp only [balStart1_eq, r] at hj0; omega
              have hle : t - (max P₁.rounds P₂.rounds - P₁.rounds) ≤ P₁.rounds := by omega
              dsimp only [st1]
              simp only [hle, ↓reduceDIte]
              rw [runRounds_cast h0, runRounds_zero]
            ext ⟨a, m, b⟩
            rw [applyMat_liftA_ctrlEmbed]
            simp only [equivASwap1_apply, equivASwap1_symm_apply]
            by_cases hca : a.cA = some false
            · simp only [hca, ↓reduceIte]
              cases hcb : b.cB with
              | none => simp [ψmid, hca, hcb]
              | some cb' =>
                cases cb' with
                | true => simp [ψmid, hca, hcb]
                | false =>
                  rw [Fintype.sum_prod_type, Finset.sum_eq_single m.m1]
                  · rw [Finset.sum_eq_single a.m1A]
                    · simp only [swapUnitary_apply, and_self, ↓reduceIte, one_mul,
                        ψmid, hca, hcb, hst1_init, TwoPartyProtocol.initState_eq, prodState_apply]
                      ring
                    · intro z _ hne; simp [swapUnitary_apply, Ne.symm hne]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro z _ hne
                    exact Finset.sum_eq_zero fun _ _ => by simp [swapUnitary_apply, Ne.symm hne]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
            · simp only [hca, ↓reduceIte]
          have happly : ∀ (j : Fin P₁.rounds),
              j = ⟨r - balStart1 W P₁ P₂, by dsimp only [balStart1_eq, r] at h1 ⊢; omega⟩ →
              applyMat (liftA (ctrlEmbed (equivAP1 W P₁ P₂) (fun g => g.1 = some false)
                (P₁.unitaryA j))) ψmid =
              WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
                match p.1.cA, p.2.2.cB with
                | some false, some false =>
                    dilAmp W (some false) (some false) p.1.wA p.2.1.wM p.2.2.wB *
                    st1A.ofLp (p.1.a1, p.2.1.m1, p.2.2.b1) *
                    P₂.initA.ofLp p.1.a2 * P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                    P₂.initM.ofLp p.2.1.m2 * P₂.initB.ofLp p.2.2.b2
                | some true, some true =>
                    dilAmp W (some true) (some true) p.1.wA p.2.1.wM p.2.2.wB *
                    P₁.initA.ofLp p.1.a1 *
                    st2A.ofLp (p.1.a2, p.2.1.m2, p.2.2.b2) *
                    P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                    P₁.initM.ofLp p.2.1.m1 * P₁.initB.ofLp p.2.2.b1
                | _, _ => 0 := by
            intro j hj
            ext ⟨a, m, b⟩
            rw [applyMat_liftA_ctrlEmbed]
            simp only [equivAP1_apply, equivAP1_symm_apply]
            by_cases hca : a.cA = some false
            · simp only [hca, ↓reduceIte]
              cases hcb : b.cB with
              | none => simp [ψmid, hcb]
              | some cb' =>
                cases cb' with
                | true => simp [ψmid, hcb]
                | false =>
                  simp only [st1A, h1, ↓reduceDIte, applyMat_liftA_apply, Fintype.sum_prod_type,
                    ψmid, hcb, hj]
                  have hmul : ∀ (c1 S c2 c3 c4 c5 c6 : ℂ),
                      c1 * S * c2 * c3 * c4 * c5 * c6 = (c1 * c2 * c3 * c4 * c5 * c6) * S :=
                    fun _ _ _ _ _ _ _ => by ring
                  rw [hmul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a₁' _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun m₁' _ => by ring
            · simp only [hca, ↓reduceIte]
              cases hca' : a.cA with
              | none => simp [ψmid, hca']
              | some ca' =>
                cases ca' with
                | true =>
                  cases hcb : b.cB with
                  | none => simp [ψmid, hca', hcb]
                  | some cb' => cases cb' <;> simp [ψmid, hca', hcb]
                | false => exact absurd hca' hca
          split_ifs with hj0
          · rw [liftA_mul, applyMat_mul, hswap hj0]
            exact happly _ rfl
          · exact happly _ rfl
        · simp only [h1, false_and, ↓reduceDIte, liftA_one, applyMat_one, st1A]
      -- Step B2: acts only when `cB = some true` and `balStart2 ≤ r`
      have hst2_succ : (if h2 : balStart2 W P₁ P₂ ≤ r then
            applyMat (liftB (P₂.unitaryB ⟨r - balStart2 W P₁ P₂, by
              dsimp only [balStart2_eq, r] at h2 ⊢; omega⟩)) st2A
          else st2A) = st2 (t + 1) := by
        dsimp only [st2A, st2]
        by_cases h2 : balStart2 W P₁ P₂ ≤ r
        · have hk1 : t + 1 - (max P₁.rounds P₂.rounds - P₂.rounds) =
              (r - balStart2 W P₁ P₂) + 1 := by dsimp only [balStart2_eq, r] at h2 ⊢; omega
          have hk0 : t - (max P₁.rounds P₂.rounds - P₂.rounds) =
              r - balStart2 W P₁ P₂ := by dsimp only [balStart2_eq, r] at h2 ⊢; omega
          have hle1 : t + 1 - (max P₁.rounds P₂.rounds - P₂.rounds) ≤ P₂.rounds := by omega
          have hle0 : t - (max P₁.rounds P₂.rounds - P₂.rounds) ≤ P₂.rounds := by omega
          simp only [h2, hle1, hle0, ↓reduceDIte]
          rw [runRounds_cast hk1, runRounds_succ, runRounds_cast hk0]
          rfl
        · have h0 : t + 1 - (max P₁.rounds P₂.rounds - P₂.rounds) = 0 := by
            dsimp only [balStart2_eq, r] at h2; omega
          have h0' : t - (max P₁.rounds P₂.rounds - P₂.rounds) = 0 := by omega
          have hle1 : t + 1 - (max P₁.rounds P₂.rounds - P₂.rounds) ≤ P₂.rounds := by omega
          have hle0 : t - (max P₁.rounds P₂.rounds - P₂.rounds) ≤ P₂.rounds := by omega
          simp only [h2, hle1, hle0, ↓reduceDIte]
          rw [runRounds_cast h0, runRounds_cast h0', runRounds_zero, runRounds_zero]
      have hst1_succ : (if h1 : balStart1 W P₁ P₂ ≤ r then
            applyMat (liftB (P₁.unitaryB ⟨r - balStart1 W P₁ P₂, by
              dsimp only [balStart1_eq, r] at h1 ⊢; omega⟩)) st1A
          else st1A) = st1 (t + 1) := by
        dsimp only [st1A, st1]
        by_cases h1 : balStart1 W P₁ P₂ ≤ r
        · have hj1 : t + 1 - (max P₁.rounds P₂.rounds - P₁.rounds) =
              (r - balStart1 W P₁ P₂) + 1 := by dsimp only [balStart1_eq, r] at h1 ⊢; omega
          have hj0 : t - (max P₁.rounds P₂.rounds - P₁.rounds) =
              r - balStart1 W P₁ P₂ := by dsimp only [balStart1_eq, r] at h1 ⊢; omega
          have hle1 : t + 1 - (max P₁.rounds P₂.rounds - P₁.rounds) ≤ P₁.rounds := by omega
          have hle0 : t - (max P₁.rounds P₂.rounds - P₁.rounds) ≤ P₁.rounds := by omega
          simp only [h1, hle1, hle0, ↓reduceDIte]
          rw [runRounds_cast hj1, runRounds_succ, runRounds_cast hj0]
          rfl
        · have h0 : t + 1 - (max P₁.rounds P₂.rounds - P₁.rounds) = 0 := by
            dsimp only [balStart1_eq, r] at h1; omega
          have h0' : t - (max P₁.rounds P₂.rounds - P₁.rounds) = 0 := by omega
          have hle1 : t + 1 - (max P₁.rounds P₂.rounds - P₁.rounds) ≤ P₁.rounds := by omega
          have hle0 : t - (max P₁.rounds P₂.rounds - P₁.rounds) ≤ P₁.rounds := by omega
          simp only [h1, hle1, hle0, ↓reduceDIte]
          rw [runRounds_cast h0, runRounds_cast h0', runRounds_zero, runRounds_zero]
      rw [hA1]
      have hB2 : applyMat (liftB (balStepB2 W P₁ P₂ r))
          (WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
            match p.1.cA, p.2.2.cB with
            | some false, some false =>
                dilAmp W (some false) (some false) p.1.wA p.2.1.wM p.2.2.wB *
                st1A.ofLp (p.1.a1, p.2.1.m1, p.2.2.b1) *
                P₂.initA.ofLp p.1.a2 * P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                P₂.initM.ofLp p.2.1.m2 * P₂.initB.ofLp p.2.2.b2
            | some true, some true =>
                dilAmp W (some true) (some true) p.1.wA p.2.1.wM p.2.2.wB *
                P₁.initA.ofLp p.1.a1 *
                st2A.ofLp (p.1.a2, p.2.1.m2, p.2.2.b2) *
                P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                P₁.initM.ofLp p.2.1.m1 * P₁.initB.ofLp p.2.2.b1
            | _, _ => 0) =
          WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
            match p.1.cA, p.2.2.cB with
            | some false, some false =>
                dilAmp W (some false) (some false) p.1.wA p.2.1.wM p.2.2.wB *
                st1A.ofLp (p.1.a1, p.2.1.m1, p.2.2.b1) *
                P₂.initA.ofLp p.1.a2 * P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                P₂.initM.ofLp p.2.1.m2 * P₂.initB.ofLp p.2.2.b2
            | some true, some true =>
                dilAmp W (some true) (some true) p.1.wA p.2.1.wM p.2.2.wB *
                P₁.initA.ofLp p.1.a1 *
                (st2 (t + 1)).ofLp (p.1.a2, p.2.1.m2, p.2.2.b2) *
                P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
                P₁.initM.ofLp p.2.1.m1 * P₁.initB.ofLp p.2.2.b1
            | _, _ => 0 := by
        rw [balStepB2_eq]
        have hr_lt : r < balRounds W P₁ P₂ := by dsimp only [balRounds_eq, r]; omega
        by_cases h2 : balStart2 W P₁ P₂ ≤ r
        · simp only [h2, hr_lt, and_self, ↓reduceDIte]
          ext ⟨a, m, b⟩
          rw [applyMat_liftB_ctrlEmbed]
          simp only [equivBP2_apply, equivBP2_symm_apply]
          by_cases hcb : b.cB = some true
          · simp only [hcb, ↓reduceIte]
            cases hca : a.cA with
            | none => simp
            | some ca' =>
              cases ca' with
              | false => simp
              | true =>
                rw [← hst2_succ]
                simp only [h2, ↓reduceDIte, applyMat_liftB_apply, Fintype.sum_prod_type]
                have hmul : ∀ (c1 c2 S c3 c4 c5 c6 : ℂ),
                    c1 * c2 * S * c3 * c4 * c5 * c6 = (c1 * c2 * c3 * c4 * c5 * c6) * S :=
                  fun _ _ _ _ _ _ _ => by ring
                rw [hmul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m₂' _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b₂' _ => by ring
          · simp only [hcb, ↓reduceIte]
            cases hcb' : b.cB with
            | none => cases hca : a.cA <;> simp
            | some cb' =>
              cases cb' with
              | false =>
                cases hca : a.cA with
                | none => simp
                | some ca' => cases ca' <;> simp
              | true => exact absurd hcb' hcb
        · simp only [h2, false_and, ↓reduceDIte, liftB_one, applyMat_one]
          rw [← hst2_succ]; simp [h2]
      rw [hB2]
      rw [balStepB1_eq]
      have hr_lt : r < balRounds W P₁ P₂ := by dsimp only [balRounds_eq, r]; omega
      by_cases h1 : balStart1 W P₁ P₂ ≤ r
      · simp only [h1, hr_lt, and_self, ↓reduceDIte]
        ext ⟨a, m, b⟩
        rw [applyMat_liftB_ctrlEmbed]
        simp only [equivBP1_apply, equivBP1_symm_apply]
        by_cases hcb : b.cB = some false
        · simp only [hcb, ↓reduceIte]
          cases hca : a.cA with
          | none => simp
          | some ca' =>
            cases ca' with
            | true => simp
            | false =>
              rw [← hst1_succ]
              simp only [h1, ↓reduceDIte, applyMat_liftB_apply, Fintype.sum_prod_type]
              have hmul : ∀ (c1 S c2 c3 c4 c5 c6 : ℂ),
                  c1 * S * c2 * c3 * c4 * c5 * c6 = (c1 * c2 * c3 * c4 * c5 * c6) * S :=
                fun _ _ _ _ _ _ _ => by ring
              rw [hmul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m₁' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b₁' _ => by ring
        · simp only [hcb, ↓reduceIte]
          cases hcb' : b.cB with
          | none => cases hca : a.cA <;> simp
          | some cb' =>
            cases cb' with
            | true =>
              cases hca : a.cA with
              | none => simp
              | some ca' => cases ca' <;> simp
            | false => exact absurd hcb' hcb
      · simp only [h1, false_and, ↓reduceDIte, liftB_one, applyMat_one]
        rw [← hst1_succ]; simp [h1]
  -- Evaluate `Q.finalState` and compute `Q.honestProb o y = z * P₁.honestProb o y + (1 - z) *
  -- P₂.honestProb o y`
  have hfin : Q.finalState =
      WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
        match p.1.cA, p.2.2.cB with
        | some false, some false =>
            dilAmp W (some false) (some false) p.1.wA p.2.1.wM p.2.2.wB *
            P₁.finalState.ofLp (p.1.a1, p.2.1.m1, p.2.2.b1) *
            P₂.initA.ofLp p.1.a2 * P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
            P₂.initM.ofLp p.2.1.m2 * P₂.initB.ofLp p.2.2.b2
        | some true, some true =>
            dilAmp W (some true) (some true) p.1.wA p.2.1.wM p.2.2.wB *
            P₁.initA.ofLp p.1.a1 *
            P₂.finalState.ofLp (p.1.a2, p.2.1.m2, p.2.2.b2) *
            P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A *
            P₁.initM.ofLp p.2.1.m1 * P₁.initB.ofLp p.2.2.b1
        | _, _ => 0 := by
    have h1 := hphase3 (max P₁.rounds P₂.rounds) le_rfl
    have hst1_fin : st1 (max P₁.rounds P₂.rounds) = P₁.finalState := by
      have heq : max P₁.rounds P₂.rounds - (max P₁.rounds P₂.rounds - P₁.rounds) = P₁.rounds := by
        omega
      dsimp only [st1]
      simp only [le_of_eq heq, ↓reduceDIte]
      rw [runRounds_cast heq, P₁.finalState_eq]; rfl
    have hst2_fin : st2 (max P₁.rounds P₂.rounds) = P₂.finalState := by
      have heq : max P₁.rounds P₂.rounds - (max P₁.rounds P₂.rounds - P₂.rounds) = P₂.rounds := by
        omega
      dsimp only [st2]
      simp only [le_of_eq heq, ↓reduceDIte]
      rw [runRounds_cast heq, P₂.finalState_eq]; rfl
    rw [hst1_fin, hst2_fin] at h1
    rw [Q.finalState_eq, Q.initState_eq]
    exact h1
  have hhonest : ∀ (o : Option Bool) (y : Bool),
      Q.honestProb o y = z * P₁.honestProb o y + (1 - z) * P₂.honestProb o y := by
    intro o y
    rw [Q.honestProb_eq, jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect, hfin]
    have htr := balComplete_trace (P₁ := P₁) (P₂ := P₂) hW o y
    have htr_re := congrArg Complex.re htr
    rw [Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero] at htr_re
    rw [P₁.honestProb_eq, P₂.honestProb_eq, jointProb_eq_densityProb, jointProb_eq_densityProb,
      POVM.densityProb, POVM.densityProb, jointPOVM_effect, jointPOVM_effect]
    exact htr_re
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rw [hhonest (some y) y, hP₁.1 y, hP₂.1 y]; ring
  · rw [hhonest none y, hP₁.2 y, hP₂.2 y]; ring

end Papers.arxiv_2507_04015
