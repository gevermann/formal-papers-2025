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
import Papers.arxiv_2507_04015.BalancingBobBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dishonest-Bob Security of the Balanced Composition Protocol (`composeBalanceROT`)

Proves the dishonest-Bob upper bound for `composeBalanceROT W P₁ P₂` (part of Lemma 1.2,
`lemma:balancing`, `main.tex:235-265`): assuming `P_B^*(P₁) ≤ P_B^*(P₂)`,
`P_B^*(composeBalanceROT W P₁ P₂) ≤ (1 - P_{B,1}(W)) P_B^*(P₁) + P_{B,1}(W) P_B^*(P₂)`.

## Main results

* `composeBalanceROT_bobCheatingProb_le`: dishonest-Bob upper bound on `composeBalanceROT`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Main Dishonest-Bob Security Bound on `composeBalanceROT` -/

/-- Dishonest-Bob upper bound on `composeBalanceROT W P₁ P₂`: whenever `P_B^*(P₁) ≤ P_B^*(P₂)`,
dishonest Bob's optimal success probability satisfies
`P_B^*(composeBalanceROT W P₁ P₂) ≤ (1 - P_{B,1}(W)) P_B^*(P₁) + P_{B,1}(W) P_B^*(P₂)`. -/
theorem composeBalanceROT_bobCheatingProb_le {W : CFProtocol} {P₁ P₂ : ROTProtocol}
    (hB : rotBobCheatingProb P₁ ≤ rotBobCheatingProb P₂) :
    rotBobCheatingProb (composeBalanceROT W P₁ P₂) ≤
      (1 - cfBobCheatingProb W true) * rotBobCheatingProb P₁ +
        cfBobCheatingProb W true * rotBobCheatingProb P₂ := by
  refine rotBobCheatingProb_le fun S => ?_
  let Q := composeBalanceROT W P₁ P₂
  let Anc := Fin (S.ancDim + 1)
  let R := balRounds W P₁ P₂
  let R_sub := max P₁.rounds P₂.rounds
  let init := prodState (balInitA W P₁ P₂) (prodState (balInitM W P₁ P₂) S.initB)
  let uB_S (r : Fin (balRounds W P₁ P₂)) : Matrix (BalM W P₁ P₂ × Anc) (BalM W P₁ P₂ × Anc) ℂ :=
    S.unitaryB r
  have huB_S : ∀ r, uB_S r ∈ unitaryGroup (BalM W P₁ P₂ × Anc) ℂ := fun r => S.unitaryB_mem r
  -- 1. Build truncated cheating-Bob strategy `S_W : CheatingBob W Unit` for Phase 1
  let eBW : (W.M × ((P₁.M × P₂.M) × Anc)) ≃ (BalM W P₁ P₂ × Anc) :=
    { toFun := fun p => (⟨p.1, p.2.1.1, p.2.1.2⟩, p.2.2)
      invFun := fun q => (q.1.wM, ((q.1.m1, q.1.m2), q.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let initB_W : EuclideanSpace ℂ ((P₁.M × P₂.M) × Anc) :=
    prodState (prodState P₁.initM P₂.initM) S.initB
  have hinitB_W : ‖initB_W‖ = 1 := by
    simp [initB_W, norm_prodState, P₁.initM_norm, P₂.initM_norm, S.initB_norm]
  let uB_W (r : Fin W.rounds) :
      Matrix (W.M × ((P₁.M × P₂.M) × Anc)) (W.M × ((P₁.M × P₂.M) × Anc)) ℂ :=
    (uB_S ⟨r.1, by dsimp only [balRounds_eq]; omega⟩).reindex eBW.symm eBW.symm
  have huB_W : ∀ r, uB_W r ∈ unitaryGroup (W.M × ((P₁.M × P₂.M) × Anc)) ℂ :=
    fun r => reindex_mem_unitaryGroup _ (huB_S _)
  let S_W : CheatingBob W Unit :=
    CheatingBob.ofFintype W ((P₁.M × P₂.M) × Anc) initB_W hinitB_W uB_W huB_W (POVM.const ())
  let ψ_W := runRounds W.rounds W.unitaryA uB_W (prodState W.initA (prodState W.initM initB_W))
  -- Phase 1 invariant: Alice's `cA, a₁, a₂, m₁A, m₂A` stay in their initial product state
  have hphase1 : ∀ (k : ℕ) (hk : k ≤ W.rounds),
      runRounds k
        (fun i => balUnitaryA W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => uB_S ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init =
      WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × Anc) =>
        (runRounds k (fun i => W.unitaryA ⟨i.1, by omega⟩) (fun i => uB_W ⟨i.1, by omega⟩)
          (prodState W.initA (prodState W.initM initB_W))).ofLp
            (p.1.wA, p.2.1.wM, ((p.2.1.m1, p.2.1.m2), p.2.2)) *
        (basisKet (none : Option Bool)).ofLp p.1.cA *
        P₁.initA.ofLp p.1.a1 * P₂.initA.ofLp p.1.a2 *
        P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [runRounds_zero, runRounds_zero]
      ext ⟨a, m, b'⟩
      simp only [init, initB_W, prodState_apply, balInitA_apply, balInitM_apply]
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
      rw [hA]
      ext ⟨a, m, b'⟩
      rw [applyMat_liftB_apply]
      simp_rw [@applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
      rw [runRounds_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [applyMat_liftB_apply]
      simp_rw [applyMat_liftA_apply]
      simp only [equivAW_apply, equivAW_symm_apply,
        Fintype.sum_prod_type]
      rw [sum_balM]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun wm' _ => Finset.sum_congr rfl fun m₁' _ =>
        Finset.sum_congr rfl fun m₂' _ => Finset.sum_congr rfl fun b'' _ => ?_
      have hmul : ∀ (U S c1 c2 c3 c4 c5 : ℂ),
          U * S * c1 * c2 * c3 * c4 * c5 = U * (S * (c1 * c2 * c3 * c4 * c5)) :=
        fun _ _ _ _ _ _ _ => by ring
      rw [hmul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun wa' _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun wm'' _ => ?_
      simp only [uB_W, reindex_apply, submatrix_apply, eBW, Equiv.symm_symm, Equiv.coe_fn_mk]
      ring
  -- 2. Phase 2 (round `W.rounds`): Alice runs `povmDilationUnitary W.measA none`, then Bob runs
  -- `UmidB := uB_S W.rounds`
  let UmidB := uB_S ⟨W.rounds, by dsimp only [balRounds_eq]; omega⟩
  have hUmidB_u : UmidB ∈ unitaryGroup (BalM W P₁ P₂ × Anc) ℂ := huB_S _
  let χ₁ (wa : W.A) (ca : Option Bool) : EuclideanSpace ℂ (BalM W P₁ P₂ × Anc) :=
    WithLp.toLp 2 fun p =>
      ∑ wa' : W.A, povmDilationUnitary W.measA none (wa, ca) (wa', none) *
        ψ_W.ofLp (wa', p.1.wM, ((p.1.m1, p.1.m2), p.2))
  let χ₂ (wa : W.A) (ca : Option Bool) : EuclideanSpace ℂ (BalM W P₁ P₂ × Anc) :=
    applyMat UmidB (χ₁ wa ca)
  have hphase2 :
      runRounds (W.rounds + 1)
        (fun i => balUnitaryA W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => uB_S ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init =
      WithLp.toLp 2 fun p : BalA W P₁ P₂ × (BalM W P₁ P₂ × Anc) =>
        (χ₂ p.1.wA p.1.cA).ofLp p.2 *
          P₁.initA.ofLp p.1.a1 * P₂.initA.ofLp p.1.a2 *
          P₁.initM.ofLp p.1.m1A * P₂.initM.ofLp p.1.m2A := by
    rw [runRounds_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hphase1 W.rounds le_rfl]
    have hA : balUnitaryA W P₁ P₂ ⟨W.rounds, by dsimp only [balRounds_eq]; omega⟩ =
        @embedUnitary _ _ _ (Classical.decEq _) (equivADil W P₁ P₂)
          (povmDilationUnitary W.measA none) := by
      rw [balUnitaryA_eq]; simp
    rw [hA]
    ext ⟨a, m, b'⟩
    rw [applyMat_liftB_apply]
    simp_rw [@applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
    simp only [equivADil_apply, equivADil_symm_apply,
      Fintype.sum_prod_type]
    have hcol : ∀ (m' : BalM W P₁ P₂) (b'' : Anc),
        (∑ wa' : W.A, ∑ ca' : Option Bool,
          povmDilationUnitary W.measA none (a.wA, a.cA) (wa', ca') *
            (ψ_W.ofLp (wa', m'.wM, ((m'.m1, m'.m2), b'')) *
              (basisKet (none : Option Bool)).ofLp ca' *
              P₁.initA.ofLp a.a1 * P₂.initA.ofLp a.a2 *
              P₁.initM.ofLp a.m1A * P₂.initM.ofLp a.m2A)) =
        (χ₁ a.wA a.cA).ofLp (m', b'') *
          P₁.initA.ofLp a.a1 * P₂.initA.ofLp a.a2 *
          P₁.initM.ofLp a.m1A * P₂.initM.ofLp a.m2A := by
      intro m' b''
      dsimp only [χ₁]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun wa' _ => ?_
      rw [Finset.sum_eq_single (none : Option Bool)]
      · simp only [basisKet_apply, ↓reduceIte, mul_one]; ring
      · intro z _ hne
        have h0 : (basisKet (none : Option Bool)).ofLp z = 0 := by simp [basisKet_apply, hne]
        simp [h0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    dsimp only [χ₂, applyMat_apply, mulVec, dotProduct]
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b'' _ => ?_
    rw [hcol]
    ring
  -- Branch probabilities `q wa ca = ‖χ₂ wa ca‖^2 = ‖χ₁ wa ca‖^2`
  let q (wa : W.A) (ca : Option Bool) : ℝ := ‖χ₂ wa ca‖ ^ 2
  have hq_nn : ∀ wa ca, 0 ≤ q wa ca := fun _ _ => sq_nonneg _
  have hq_eq1 : ∀ wa ca, q wa ca = ‖χ₁ wa ca‖ ^ 2 := fun wa ca => by
    dsimp only [q, χ₂]; rw [norm_applyMat hUmidB_u]
  have hq_sum : (∑ ca : Option Bool, ∑ wa : W.A, q wa ca) = 1 := by
    have hnorm2 : ‖runRounds (W.rounds + 1)
        (fun i => balUnitaryA W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => uB_S ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init‖ =
        1 := by
      rw [norm_runRounds _ _ _ (fun i => balUnitaryA_mem W P₁ P₂ _) (fun i => huB_S _)]
      simp [init, norm_prodState, balInitA_norm, balInitM_norm, S.initB_norm]
    have hsq : ‖runRounds (W.rounds + 1)
        (fun i => balUnitaryA W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => uB_S ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init‖ ^ 2 =
        1 := by
      rw [hnorm2, one_pow]
    rw [hphase2, EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fintype.sum_prod_type] at hsq
    rw [sum_balA] at hsq
    have hnsq : ∀ {ι : Type} [Fintype ι] (u : EuclideanSpace ℂ ι), ‖u‖ = 1 →
        ∑ x : ι, ‖u.ofLp x‖ ^ 2 = 1 := fun u hu => by rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
    have hA1 := hnsq P₁.initA P₁.initA_norm
    have hA2 := hnsq P₂.initA P₂.initA_norm
    have hM1 := hnsq P₁.initM P₁.initM_norm
    have hM2 := hnsq P₂.initM P₂.initM_norm
    have hsimp : (∑ wa : W.A, ∑ ca : Option Bool, ∑ a₁ : P₁.A, ∑ a₂ : P₂.A,
          ∑ m1A : P₁.M, ∑ m2A : P₂.M, ∑ m : BalM W P₁ P₂, ∑ b' : Anc,
            ‖(χ₂ wa ca).ofLp (m, b') * P₁.initA.ofLp a₁ * P₂.initA.ofLp a₂ *
              P₁.initM.ofLp m1A * P₂.initM.ofLp m2A‖ ^ 2) =
        ∑ ca : Option Bool, ∑ wa : W.A, q wa ca := by
      have hterm : ∀ wa ca a₁ a₂ m1A m2A m b',
          ‖(χ₂ wa ca).ofLp (m, b') * P₁.initA.ofLp a₁ * P₂.initA.ofLp a₂ *
              P₁.initM.ofLp m1A * P₂.initM.ofLp m2A‖ ^ 2 =
          ‖P₁.initA.ofLp a₁‖ ^ 2 * ‖P₂.initA.ofLp a₂‖ ^ 2 *
            ‖P₁.initM.ofLp m1A‖ ^ 2 * ‖P₂.initM.ofLp m2A‖ ^ 2 *
            ‖(χ₂ wa ca).ofLp (m, b')‖ ^ 2 := by
        intro wa ca a₁ a₂ m1A m2A m b'
        simp only [norm_mul, mul_pow]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hqdef : ∀ wa ca, (∑ m : BalM W P₁ P₂, ∑ b' : Anc, ‖(χ₂ wa ca).ofLp (m, b')‖ ^ 2) =
          q wa ca := fun wa ca => by
        simp only [q, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [hqdef, ← Finset.sum_mul, ← Finset.mul_sum, hM2, mul_one, ← Finset.mul_sum,
        hM1, mul_one, ← Finset.mul_sum, hA2, mul_one, hA1, one_mul]
      exact Finset.sum_comm
    rw [← hsimp, hsq]
  have hq1_le : (∑ wa : W.A, q wa (some true)) ≤ cfBobCheatingProb W true := by
    have heq : (∑ wa : W.A, q wa (some true)) = W.bobCheatAliceMarg S_W (some true) := by
      have hmarg : W.bobCheatAliceMarg S_W (some true) =
          (W.measA.effect (some true) * partialTraceRight (pureState ψ_W)).trace.re := by
        rw [W.bobCheatAliceMarg_eq]
        dsimp only [S_W]
        simp_rw [W.bobCheatProb_ofFintype]
        exact sum_jointProb_right W.measA (POVM.const ()) ψ_W (some true)
      rw [hmarg]
      have htr_W : (W.measA.effect (some true) * partialTraceRight (pureState ψ_W)).trace =
          ∑ m : BalM W P₁ P₂, ∑ b' : Anc, ∑ wa₁ : W.A, ∑ wa₂ : W.A,
            W.measA.effect (some true) wa₂ wa₁ *
              (ψ_W.ofLp (wa₁, m.wM, ((m.m1, m.m2), b')) *
                star (ψ_W.ofLp (wa₂, m.wM, ((m.m1, m.m2), b')))) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight_apply,
          Fintype.sum_prod_type, pureState_apply]
        simp_rw [sum_balM, Finset.mul_sum]
        let e5 : (W.A × W.A × W.M × P₁.M × P₂.M × Anc) ≃
            (W.M × P₁.M × P₂.M × Anc × W.A × W.A) :=
          { toFun := fun ⟨wa₂, wa₁, wm, m₁, m₂, b'⟩ => ⟨wm, m₁, m₂, b', wa₁, wa₂⟩
            invFun := fun ⟨wm, m₁, m₂, b', wa₁, wa₂⟩ => ⟨wa₂, wa₁, wm, m₁, m₂, b'⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hrew := e5.sum_comp (fun q : W.M × P₁.M × P₂.M × Anc × W.A × W.A =>
          W.measA.effect (some true) q.2.2.2.2.2 q.2.2.2.2.1 *
            (ψ_W.ofLp (q.2.2.2.2.1, q.1, ((q.2.1, q.2.2.1), q.2.2.2.1)) *
              star (ψ_W.ofLp (q.2.2.2.2.2, q.1, ((q.2.1, q.2.2.1), q.2.2.2.1)))))
        simpa only [Fintype.sum_prod_type, e5, Equiv.coe_fn_mk] using hrew
      rw [htr_W]
      simp_rw [hq_eq1, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hsw2 : (∑ m : BalM W P₁ P₂, ∑ wa : W.A, ∑ b' : Anc,
            ‖(χ₁ wa (some true)).ofLp (m, b')‖ ^ 2) =
          ∑ m : BalM W P₁ P₂, ∑ b' : Anc, ∑ wa : W.A,
            ‖(χ₁ wa (some true)).ofLp (m, b')‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hsw2]
      have hterm : ∀ (m : BalM W P₁ P₂) (b' : Anc),
          (∑ wa : W.A, ‖(χ₁ wa (some true)).ofLp (m, b')‖ ^ 2) =
          (∑ wa₁ : W.A, ∑ wa₂ : W.A, W.measA.effect (some true) wa₂ wa₁ *
            (ψ_W.ofLp (wa₁, m.wM, ((m.m1, m.m2), b')) *
              star (ψ_W.ofLp (wa₂, m.wM, ((m.m1, m.m2), b'))))).re := fun m b' =>
        sum_povmDilation_norm_sq W.measA none (some true)
          (fun wa' => ψ_W.ofLp (wa', m.wM, ((m.m1, m.m2), b')))
      simp_rw [hterm, ← Complex.re_sum]
    rw [heq]
    exact bobCheatAliceMarg_le_cfBobCheatingProb W S_W true
  -- 3. Phase 3 & 4 branch evolution: block-diagonal in `(wa, ca)`
  let uB_sub (j : Fin R_sub) : Matrix (BalM W P₁ P₂ × Anc) (BalM W P₁ P₂ × Anc) ℂ :=
    uB_S ⟨W.rounds + 1 + j.1, by dsimp only [balRounds_eq]; omega⟩
  have huB_sub : ∀ j, uB_sub j ∈ unitaryGroup (BalM W P₁ P₂ × Anc) ℂ := fun j => huB_S _
  let brState (wa : W.A) (ca : Option Bool) (t : ℕ) (ht : t ≤ R_sub) :
      EuclideanSpace ℂ (BobSubA P₁ P₂ × (BalM W P₁ P₂ × Anc)) :=
    bobBranchState W P₁ P₂ (χ₂ wa ca) uB_sub ca t ht
  have hphase3 : ∀ (t : ℕ) (ht : t ≤ R_sub)
      (wa : W.A) (ca : Option Bool) (a₁ : P₁.A) (a₂ : P₂.A) (m1A : P₁.M) (m2A : P₂.M)
      (m : BalM W P₁ P₂) (b' : Anc),
      (runRounds (W.rounds + 1 + t)
        (fun i => balUnitaryA W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => uB_S ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init).ofLp
          (⟨wa, ca, a₁, a₂, m1A, m2A⟩, m, b') =
      (brState wa ca t ht).ofLp (((a₁, m1A), (a₂, m2A)), m, b') := by
    intro t
    induction t with
    | zero =>
      intro ht wa ca a₁ a₂ m1A m2A m b'
      dsimp only [brState, bobBranchState_eq]
      rw [runRounds_cast (Nat.add_zero (W.rounds + 1)), runRounds_zero]
      have h2eq : runRounds (W.rounds + 1)
          (fun i => balUnitaryA W P₁ P₂ ⟨(i.cast (Nat.add_zero _).symm).1,
            by dsimp only [balRounds_eq]; simp only [Fin.val_cast]; omega⟩)
          (fun i => uB_S ⟨(i.cast (Nat.add_zero _).symm).1,
            by dsimp only [balRounds_eq]; simp only [Fin.val_cast]; omega⟩) init =
        runRounds (W.rounds + 1)
          (fun i => balUnitaryA W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
          (fun i => uB_S ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init :=
        rfl
      rw [h2eq, hphase2]
    | succ t ih =>
      intro ht wa ca a₁ a₂ m1A m2A m b'
      dsimp only [brState, bobBranchState_eq]
      rw [runRounds_cast (Nat.add_assoc (W.rounds + 1) t 1).symm, runRounds_succ, runRounds_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      set r := W.rounds + 1 + t
      have hr_gt : ¬ r < W.rounds := by omega
      have hr_ne : r ≠ W.rounds := by omega
      have hr_lt : r < balRounds W P₁ P₂ := by dsimp only [balRounds_eq, r, R_sub]; omega
      have hA : balUnitaryA W P₁ P₂ ⟨r, hr_lt⟩ = balStepA1 W P₁ P₂ r * balStepA2 W P₁ P₂ r := by
        rw [balUnitaryA_eq]; simp [hr_gt, hr_ne]
      have hidx : ((Fin.last (W.rounds + 1 + t)).cast (Nat.add_assoc (W.rounds + 1) t 1).symm).1 =
          r := rfl
      rw [show (⟨((Fin.last (W.rounds + 1 + t)).cast (Nat.add_assoc (W.rounds + 1) t 1).symm).1,
            _⟩ : Fin (balRounds W P₁ P₂)) = ⟨r, hr_lt⟩ from Fin.ext hidx]
      rw [hA, applyMat_liftB_apply, applyMat_liftB_apply]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b'' _ => ?_
      congr 1
      rw [liftA_mul, applyMat_mul]
      have hrec : ∀ a₁₀ a₂₀ m1A₀ m2A₀ m₀,
          (runRounds (W.rounds + 1 + t)
            (fun i => balUnitaryA W P₁ P₂
              ⟨((i.castSucc).cast (Nat.add_assoc (W.rounds + 1) t 1).symm).1,
                by dsimp only [balRounds_eq]; simp only [Fin.val_cast, Fin.val_castSucc]; omega⟩)
            (fun i => uB_S
              ⟨((i.castSucc).cast (Nat.add_assoc (W.rounds + 1) t 1).symm).1,
                by dsimp only [balRounds_eq]; simp only [Fin.val_cast, Fin.val_castSucc]; omega⟩)
            init).ofLp (⟨wa, ca, a₁₀, a₂₀, m1A₀, m2A₀⟩, m₀, b'') =
          (brState wa ca t (by omega)).ofLp (((a₁₀, m1A₀), (a₂₀, m2A₀)), m₀, b'') :=
        fun a₁₀ a₂₀ m1A₀ m2A₀ m₀ => ih (by omega) wa ca a₁₀ a₂₀ m1A₀ m2A₀ m₀ b''
      cases ca with
      | none =>
        have hA1 : ∀ ψ : EuclideanSpace ℂ (BalA W P₁ P₂ × (BalM W P₁ P₂ × Anc)),
            (applyMat (liftA (balStepA1 W P₁ P₂ r)) ψ).ofLp
              (⟨wa, none, a₁, a₂, m1A, m2A⟩, m', b'') =
            ψ.ofLp (⟨wa, none, a₁, a₂, m1A, m2A⟩, m', b'') := by
          intro ψ; rw [balStepA1_eq]; dsimp only; split_ifs with h1 h0
          · rw [liftA_mul, applyMat_mul, applyMat_liftA_ctrlEmbed]
            simp only [equivAP1_apply, reduceCtorEq,
              ↓reduceIte]
            rw [applyMat_liftA_ctrlEmbed]; simp [equivASwap1_apply]
          · rw [applyMat_liftA_ctrlEmbed]; simp [equivAP1_apply]
          · rw [liftA_one, applyMat_one]
        have hA2 : ∀ ψ : EuclideanSpace ℂ (BalA W P₁ P₂ × (BalM W P₁ P₂ × Anc)),
            (applyMat (liftA (balStepA2 W P₁ P₂ r)) ψ).ofLp
              (⟨wa, none, a₁, a₂, m1A, m2A⟩, m', b'') =
            ψ.ofLp (⟨wa, none, a₁, a₂, m1A, m2A⟩, m', b'') := by
          intro ψ; rw [balStepA2_eq]; dsimp only; split_ifs with h2 h0
          · rw [liftA_mul, applyMat_mul, applyMat_liftA_ctrlEmbed]
            simp only [equivAP2_apply, reduceCtorEq,
              ↓reduceIte]
            rw [applyMat_liftA_ctrlEmbed]; simp [equivASwap2_apply]
          · rw [applyMat_liftA_ctrlEmbed]; simp [equivAP2_apply]
          · rw [liftA_one, applyMat_one]
        rw [hA1, hA2, hrec]
        dsimp only [bobSliceA_some_false, bobSliceA_some_true, bobSliceA_none]; rw [liftA_one,
          applyMat_one]; rfl
      | some c =>
        cases c with
        | false =>
          have hA2 : ∀ ψ : EuclideanSpace ℂ (BalA W P₁ P₂ × (BalM W P₁ P₂ × Anc)),
              ∀ a₁₀ m1A₀ m₀,
              (applyMat (liftA (balStepA2 W P₁ P₂ r)) ψ).ofLp
                (⟨wa, some false, a₁₀, a₂, m1A₀, m2A⟩, m₀, b'') =
              ψ.ofLp (⟨wa, some false, a₁₀, a₂, m1A₀, m2A⟩, m₀, b'') := by
            intro ψ a₁₀ m1A₀ m₀; rw [balStepA2_eq]; dsimp only; split_ifs with h2 h0
            · rw [liftA_mul, applyMat_mul, applyMat_liftA_ctrlEmbed]
              simp only [equivAP2_apply, Option.some.injEq,
                Bool.false_eq_true,
                ↓reduceIte]
              rw [applyMat_liftA_ctrlEmbed]; simp [equivASwap2_apply]
            · rw [applyMat_liftA_ctrlEmbed]; simp [equivAP2_apply]
            · rw [liftA_one, applyMat_one]
          rw [balStepA1_eq]; dsimp only [bobSliceA_some_false, bobSliceA_some_true, bobSliceA_none]
          by_cases h1 : balStart1 W P₁ P₂ ≤ r
          · have h1_s : balStart1 W P₁ P₂ ≤ W.rounds + 1 + t := h1
            simp only [h1, h1_s, hr_lt, and_self, ↓reduceDIte]
            split_ifs with h0
            · rw [liftA_mul, applyMat_mul, liftA_mul, applyMat_mul,
                applyMat_liftA_ctrlEmbed,
                @applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
              simp only [equivAP1_apply, equivAP1_symm_apply, bobSliceEquiv1_apply,
                bobSliceEquiv1_symm_apply,
                ↓reduceIte, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a₁' _ => Finset.sum_congr rfl fun m₁' _ => ?_
              congr 1
              rw [applyMat_liftA_ctrlEmbed,
                @applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
              simp only [equivASwap1_apply, equivASwap1_symm_apply, bobSliceSwap1_apply,
                bobSliceSwap1_symm_apply,
                ↓reduceIte, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun m1A' _ => Finset.sum_congr rfl fun m₁'' _ => ?_
              congr 1; rw [hA2, hrec]; rfl
            · rw [applyMat_liftA_ctrlEmbed,
                @applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
              simp only [equivAP1_apply, equivAP1_symm_apply, bobSliceEquiv1_apply,
                bobSliceEquiv1_symm_apply,
                ↓reduceIte, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a₁' _ => Finset.sum_congr rfl fun m₁' _ => ?_
              congr 1; rw [hA2, hrec]; rfl
          · have h1_s : ¬ balStart1 W P₁ P₂ ≤ W.rounds + 1 + t := h1
            simp only [h1, h1_s, false_and, ↓reduceDIte, liftA_one, applyMat_one]
            rw [hA2, hrec]; rfl
        | true =>
          have hA1 : ∀ ψ : EuclideanSpace ℂ (BalA W P₁ P₂ × (BalM W P₁ P₂ × Anc)),
              (applyMat (liftA (balStepA1 W P₁ P₂ r)) ψ).ofLp
                (⟨wa, some true, a₁, a₂, m1A, m2A⟩, m', b'') =
              ψ.ofLp (⟨wa, some true, a₁, a₂, m1A, m2A⟩, m', b'') := by
            intro ψ; rw [balStepA1_eq]; dsimp only; split_ifs with h1 h0
            · rw [liftA_mul, applyMat_mul, applyMat_liftA_ctrlEmbed]
              simp only [equivAP1_apply, Option.some.injEq,
                Bool.true_eq_false,
                ↓reduceIte]
              rw [applyMat_liftA_ctrlEmbed]; simp [equivASwap1_apply]
            · rw [applyMat_liftA_ctrlEmbed]; simp [equivAP1_apply]
            · rw [liftA_one, applyMat_one]
          rw [hA1]
          rw [balStepA2_eq]; dsimp only [bobSliceA_some_false, bobSliceA_some_true, bobSliceA_none]
          by_cases h2 : balStart2 W P₁ P₂ ≤ r
          · have h2_s : balStart2 W P₁ P₂ ≤ W.rounds + 1 + t := h2
            simp only [h2, h2_s, hr_lt, and_self, ↓reduceDIte]
            split_ifs with h0
            · rw [liftA_mul, applyMat_mul, liftA_mul, applyMat_mul,
                applyMat_liftA_ctrlEmbed,
                @applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
              simp only [equivAP2_apply, equivAP2_symm_apply, bobSliceEquiv2_apply,
                bobSliceEquiv2_symm_apply,
                ↓reduceIte, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a₂' _ => Finset.sum_congr rfl fun m₂' _ => ?_
              congr 1
              rw [applyMat_liftA_ctrlEmbed,
                @applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
              simp only [equivASwap2_apply, equivASwap2_symm_apply, bobSliceSwap2_apply,
                bobSliceSwap2_symm_apply,
                ↓reduceIte, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun m2A' _ => Finset.sum_congr rfl fun m₂'' _ => ?_
              congr 1; exact hrec a₁ a₂' m1A m2A' ⟨m'.wM, m'.m1, m₂''⟩
            · rw [applyMat_liftA_ctrlEmbed,
                @applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
              simp only [equivAP2_apply, equivAP2_symm_apply, bobSliceEquiv2_apply,
                bobSliceEquiv2_symm_apply,
                ↓reduceIte, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a₂' _ => Finset.sum_congr rfl fun m₂' _ => ?_
              congr 1; exact hrec a₁ a₂' m1A m2A ⟨m'.wM, m'.m1, m₂'⟩
          · have h2_s : ¬ balStart2 W P₁ P₂ ≤ W.rounds + 1 + t := h2
            simp only [h2, h2_s, false_and, ↓reduceDIte, liftA_one, applyMat_one]
            exact hrec a₁ a₂ m1A m2A m'
  -- 4. Decompose `rotBobSuccessProb Q S` over `(ca, wa)`
  let branchC (wa : W.A) (ca : Option Bool) (a : Option Bool) (b : Bool) : ℂ :=
    match ca with
    | some false =>
        ∑ a₁₁ : P₁.A, ∑ a₁₂ : P₁.A, ∑ m1A : P₁.M, ∑ a₂ : P₂.A, ∑ m2A : P₂.M,
          ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
            P₁.measA.effect a a₁₁ a₁₂ * S.measB.effect b b₁ b₂ *
              ((brState wa (some false) R_sub le_rfl).ofLp (((a₁₂, m1A), (a₂, m2A)), m, b₂) *
                star ((brState wa (some false) R_sub le_rfl).ofLp
                  (((a₁₁, m1A), (a₂, m2A)), m, b₁)))
    | some true =>
        ∑ a₁ : P₁.A, ∑ m1A : P₁.M, ∑ a₂₁ : P₂.A, ∑ a₂₂ : P₂.A, ∑ m2A : P₂.M,
          ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
            P₂.measA.effect a a₂₁ a₂₂ * S.measB.effect b b₁ b₂ *
              ((brState wa (some true) R_sub le_rfl).ofLp (((a₁, m1A), (a₂₂, m2A)), m, b₂) *
                star ((brState wa (some true) R_sub le_rfl).ofLp
                  (((a₁, m1A), (a₂₁, m2A)), m, b₁)))
    | none =>
        ∑ x : BobSubA P₁ P₂, ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
          abortAliceWeight a * S.measB.effect b b₁ b₂ *
            ((brState wa none R_sub le_rfl).ofLp (x, m, b₂) *
              star ((brState wa none R_sub le_rfl).ofLp (x, m, b₁)))
  let branchProb (wa : W.A) (ca : Option Bool) (a : Option Bool) (b : Bool) : ℝ :=
    (branchC wa ca a b).re
  have hdecomp : ∀ (a : Option Bool) (b : Bool),
      Q.bobCheatProb S a b = ∑ ca : Option Bool, ∑ wa : W.A, branchProb wa ca a b := by
    intro a b
    rw [Q.bobCheatProb_eq, jointProb_eq_sum_re]
    simp_rw [branchProb, ← Complex.re_sum]
    congr 1
    have hfin_eq : ∀ (wa : W.A) (ca : Option Bool) (a₁ : P₁.A) (a₂ : P₂.A) (m1A : P₁.M)
        (m2A : P₂.M) (m : BalM W P₁ P₂) (b' : Anc),
        (Q.bobCheatState S).ofLp ((⟨wa, ca, a₁, a₂, m1A, m2A⟩ : BalA W P₁ P₂), m, b') =
          (brState wa ca R_sub le_rfl).ofLp (((a₁, m1A), (a₂, m2A)), m, b') := by
      intro wa ca a₁ a₂ m1A m2A m b'
      rw [Q.bobCheatState_eq]
      exact hphase3 R_sub le_rfl wa ca a₁ a₂ m1A m2A m b'
    change (∑ a₁ : BalA W P₁ P₂, ∑ a₂ : BalA W P₁ P₂, ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
      (balMeasA W P₁ P₂).effect a a₁ a₂ * S.measB.effect b b₁ b₂ *
        ((Q.bobCheatState S).ofLp (a₂, m, b₂) * star ((Q.bobCheatState S).ofLp (a₁, m, b₁)))) = _
    rw [sum_balA, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ca _ => Finset.sum_congr rfl fun wa _ => ?_
    have hcol_out :
        (∑ a₁₁ : P₁.A, ∑ a₂₁ : P₂.A, ∑ m1A₁ : P₁.M, ∑ m2A₁ : P₂.M,
          ∑ a₂ : BalA W P₁ P₂, ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
            (balMeasA W P₁ P₂).effect a ⟨wa, ca, a₁₁, a₂₁, m1A₁, m2A₁⟩ a₂ *
              S.measB.effect b b₁ b₂ *
              ((Q.bobCheatState S).ofLp (a₂, m, b₂) *
                star ((Q.bobCheatState S).ofLp (⟨wa, ca, a₁₁, a₂₁, m1A₁, m2A₁⟩, m, b₁)))) =
        ∑ a₁₁ : P₁.A, ∑ a₂₁ : P₂.A, ∑ m1A₁ : P₁.M, ∑ m2A₁ : P₂.M,
          ∑ a₁₂ : P₁.A, ∑ a₂₂ : P₂.A, ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
            (balMeasA W P₁ P₂).effect a ⟨wa, ca, a₁₁, a₂₁, m1A₁, m2A₁⟩
                ⟨wa, ca, a₁₂, a₂₂, m1A₁, m2A₁⟩ * S.measB.effect b b₁ b₂ *
              ((brState wa ca R_sub le_rfl).ofLp (((a₁₂, m1A₁), (a₂₂, m2A₁)), m, b₂) *
                star ((brState wa ca R_sub le_rfl).ofLp (((a₁₁, m1A₁), (a₂₁, m2A₁)), m, b₁))) := by
      refine Finset.sum_congr rfl fun a₁₁ _ => Finset.sum_congr rfl fun a₂₁ _ =>
        Finset.sum_congr rfl fun m1A₁ _ => Finset.sum_congr rfl fun m2A₁ _ => ?_
      rw [sum_balA, Finset.sum_eq_single wa]
      · rw [Finset.sum_eq_single ca]
        · refine Finset.sum_congr rfl fun a₁₂ _ => Finset.sum_congr rfl fun a₂₂ _ => ?_
          rw [Finset.sum_eq_single m1A₁]
          · rw [Finset.sum_eq_single m2A₁]
            · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b₁ _ =>
                Finset.sum_congr rfl fun b₂ _ => ?_
              rw [hfin_eq wa ca a₁₂ a₂₂ m1A₁ m2A₁ m b₂, hfin_eq wa ca a₁₁ a₂₁ m1A₁ m2A₁ m b₁]
            · intro z _ hne
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [balMeasA_effect_apply, Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro z _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                simp [balMeasA_effect_apply, Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro z _ hne
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [balMeasA_effect_apply, Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [balMeasA_effect_apply, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hcol_out]
    cases ca with
    | none =>
      have hcol : ∀ a₁₁ a₂₁ m1A₁ m2A₁,
          (∑ a₁₂ : P₁.A, ∑ a₂₂ : P₂.A, ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
            (balMeasA W P₁ P₂).effect a ⟨wa, none, a₁₁, a₂₁, m1A₁, m2A₁⟩
                ⟨wa, none, a₁₂, a₂₂, m1A₁, m2A₁⟩ * S.measB.effect b b₁ b₂ *
              ((brState wa none R_sub le_rfl).ofLp (((a₁₂, m1A₁), (a₂₂, m2A₁)), m, b₂) *
                star ((brState wa none R_sub le_rfl).ofLp (((a₁₁, m1A₁), (a₂₁, m2A₁)), m, b₁)))) =
          ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
            abortAliceWeight a * S.measB.effect b b₁ b₂ *
              ((brState wa none R_sub le_rfl).ofLp (((a₁₁, m1A₁), (a₂₁, m2A₁)), m, b₂) *
                star ((brState wa none R_sub le_rfl).ofLp (((a₁₁, m1A₁), (a₂₁, m2A₁)), m,
                  b₁))) := by
        intro a₁₁ a₂₁ m1A₁ m2A₁
        rw [Finset.sum_eq_single a₁₁]
        · rw [Finset.sum_eq_single a₂₁]
          · simp [balMeasA_effect_apply]
          · intro z _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [balMeasA_effect_apply, Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro z _ hne
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
              simp [balMeasA_effect_apply, Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hcol]
      let eN : (P₁.A × P₂.A × P₁.M × P₂.M) ≃ BobSubA P₁ P₂ :=
        { toFun := fun ⟨a₁, a₂, m1A, m2A⟩ => ((a₁, m1A), (a₂, m2A))
          invFun := fun x => ⟨x.1.1, x.2.1, x.1.2, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let fN : BobSubA P₁ P₂ → ℂ := fun x => ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
        abortAliceWeight a * S.measB.effect b b₁ b₂ *
          ((brState wa none R_sub le_rfl).ofLp (x, m, b₂) *
            star ((brState wa none R_sub le_rfl).ofLp (x, m, b₁)))
      change (∑ a₁, ∑ a₂, ∑ m1A, ∑ m2A, fN ((a₁, m1A), (a₂, m2A))) = ∑ x : BobSubA P₁ P₂, fN x
      rw [← eN.sum_comp fN]
      simp only [Fintype.sum_prod_type, eN, Equiv.coe_fn_mk]
    | some c =>
      cases c with
      | false =>
        have hcol : ∀ a₁₁ a₂₁ m1A₁ m2A₁,
            (∑ a₁₂ : P₁.A, ∑ a₂₂ : P₂.A, ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
              (balMeasA W P₁ P₂).effect a ⟨wa, some false, a₁₁, a₂₁, m1A₁, m2A₁⟩
                  ⟨wa, some false, a₁₂, a₂₂, m1A₁, m2A₁⟩ * S.measB.effect b b₁ b₂ *
                ((brState wa (some false) R_sub le_rfl).ofLp (((a₁₂, m1A₁), (a₂₂, m2A₁)), m, b₂) *
                  star ((brState wa (some false) R_sub le_rfl).ofLp
                    (((a₁₁, m1A₁), (a₂₁, m2A₁)), m, b₁)))) =
            ∑ a₁₂ : P₁.A, ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
              P₁.measA.effect a a₁₁ a₁₂ * S.measB.effect b b₁ b₂ *
                ((brState wa (some false) R_sub le_rfl).ofLp (((a₁₂, m1A₁), (a₂₁, m2A₁)), m, b₂) *
                  star ((brState wa (some false) R_sub le_rfl).ofLp
                    (((a₁₁, m1A₁), (a₂₁, m2A₁)), m, b₁))) := by
          intro a₁₁ a₂₁ m1A₁ m2A₁
          refine Finset.sum_congr rfl fun a₁₂ _ => ?_
          rw [Finset.sum_eq_single a₂₁]
          · simp [balMeasA_effect_apply]
          · intro z _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [balMeasA_effect_apply, Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hcol]
        let eF : (P₁.A × P₂.A × P₁.M × P₂.M × P₁.A) ≃ (P₁.A × P₁.A × P₁.M × P₂.A × P₂.M) :=
          { toFun := fun ⟨a₁₁, a₂, m1A, m2A, a₁₂⟩ => ⟨a₁₁, a₁₂, m1A, a₂, m2A⟩
            invFun := fun ⟨a₁₁, a₁₂, m1A, a₂, m2A⟩ => ⟨a₁₁, a₂, m1A, m2A, a₁₂⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let fF : P₁.A → P₂.A → P₁.M → P₂.M → P₁.A → ℂ := fun a₁₁ a₂ m1A m2A a₁₂ =>
          ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
            P₁.measA.effect a a₁₁ a₁₂ * S.measB.effect b b₁ b₂ *
              ((brState wa (some false) R_sub le_rfl).ofLp (((a₁₂, m1A), (a₂, m2A)), m, b₂) *
                star ((brState wa (some false) R_sub le_rfl).ofLp
                  (((a₁₁, m1A), (a₂, m2A)), m, b₁)))
        have hrew := eF.symm.sum_comp (fun p : P₁.A × P₂.A × P₁.M × P₂.M × P₁.A =>
          fF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
        simp only [Fintype.sum_prod_type, eF, Equiv.coe_fn_symm_mk] at hrew
        exact hrew.symm
      | true =>
        have hcol : ∀ a₁₁ a₂₁ m1A₁ m2A₁,
            (∑ a₁₂ : P₁.A, ∑ a₂₂ : P₂.A, ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
              (balMeasA W P₁ P₂).effect a ⟨wa, some true, a₁₁, a₂₁, m1A₁, m2A₁⟩
                  ⟨wa, some true, a₁₂, a₂₂, m1A₁, m2A₁⟩ * S.measB.effect b b₁ b₂ *
                ((brState wa (some true) R_sub le_rfl).ofLp (((a₁₂, m1A₁), (a₂₂, m2A₁)), m, b₂) *
                  star ((brState wa (some true) R_sub le_rfl).ofLp
                    (((a₁₁, m1A₁), (a₂₁, m2A₁)), m, b₁)))) =
            ∑ a₂₂ : P₂.A, ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
              P₂.measA.effect a a₂₁ a₂₂ * S.measB.effect b b₁ b₂ *
                ((brState wa (some true) R_sub le_rfl).ofLp (((a₁₁, m1A₁), (a₂₂, m2A₁)), m, b₂) *
                  star ((brState wa (some true) R_sub le_rfl).ofLp
                    (((a₁₁, m1A₁), (a₂₁, m2A₁)), m, b₁))) := by
          intro a₁₁ a₂₁ m1A₁ m2A₁
          rw [Finset.sum_eq_single a₁₁]
          · simp [balMeasA_effect_apply]
          · intro z _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                simp [balMeasA_effect_apply, Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hcol]
        let eT : (P₁.A × P₂.A × P₁.M × P₂.M × P₂.A) ≃ (P₁.A × P₁.M × P₂.A × P₂.A × P₂.M) :=
          { toFun := fun ⟨a₁, a₂₁, m1A, m2A, a₂₂⟩ => ⟨a₁, m1A, a₂₁, a₂₂, m2A⟩
            invFun := fun ⟨a₁, m1A, a₂₁, a₂₂, m2A⟩ => ⟨a₁, a₂₁, m1A, m2A, a₂₂⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let fT : P₁.A → P₂.A → P₁.M → P₂.M → P₂.A → ℂ := fun a₁ a₂₁ m1A m2A a₂₂ =>
          ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
            P₂.measA.effect a a₂₁ a₂₂ * S.measB.effect b b₁ b₂ *
              ((brState wa (some true) R_sub le_rfl).ofLp (((a₁, m1A), (a₂₂, m2A)), m, b₂) *
                star ((brState wa (some true) R_sub le_rfl).ofLp
                  (((a₁, m1A), (a₂₁, m2A)), m, b₁)))
        have hrew := eT.symm.sum_comp (fun p : P₁.A × P₂.A × P₁.M × P₂.M × P₂.A =>
          fT p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
        simp only [Fintype.sum_prod_type, eT, Equiv.coe_fn_symm_mk] at hrew
        exact hrew.symm
  -- 5. Bound each branch: `none`, `some false`, `some true`
  have hbr_none : ∀ wa : W.A,
      (∑ a : Option Bool, branchProb wa none a (assertBit a)) ≤
        q wa none * rotBobCheatingProb P₁ := by
    intro wa
    have hsum_eff : S.measB.effect true + S.measB.effect false = 1 := by
      have := S.measB.sum_effect; rwa [Fintype.sum_bool] at this
    have hnorm_br : ‖brState wa none R_sub le_rfl‖ ^ 2 = q wa none := by
      dsimp only [brState, bobBranchState_eq, bobSliceA_some_false, bobSliceA_some_true,
        bobSliceA_none]
      rw [norm_runRounds _ _ _ (fun _ => Submonoid.one_mem _) (fun _ => huB_sub _),
        EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_prod_type, sum_bobSubA]
      simp only [Fintype.sum_prod_type]
      have hterm : ∀ (a₁ : P₁.A) (m1A : P₁.M) (a₂ : P₂.A) (m2A : P₂.M) (m : BalM W P₁ P₂)
          (b' : Anc),
          ‖(χ₂ wa none).ofLp (m, b') * P₁.initA.ofLp a₁ * P₂.initA.ofLp a₂ *
              P₁.initM.ofLp m1A * P₂.initM.ofLp m2A‖ ^ 2 =
          ‖P₁.initA.ofLp a₁‖ ^ 2 * ‖P₁.initM.ofLp m1A‖ ^ 2 *
            ‖P₂.initA.ofLp a₂‖ ^ 2 * ‖P₂.initM.ofLp m2A‖ ^ 2 *
            ‖(χ₂ wa none).ofLp (m, b')‖ ^ 2 := by
        intro a₁ m1A a₂ m2A m b'; simp only [norm_mul, mul_pow]; ring
      have hnsq : ∀ {ι : Type} [Fintype ι] (u : EuclideanSpace ℂ ι), ‖u‖ = 1 →
          ∑ x : ι, ‖u.ofLp x‖ ^ 2 = 1 :=
            fun u hu => by rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
      have hA1 := hnsq P₁.initA P₁.initA_norm
      have hA2 := hnsq P₂.initA P₂.initA_norm
      have hM1 := hnsq P₁.initM P₁.initM_norm
      have hM2 := hnsq P₂.initM P₂.initM_norm
      have hqdef : (∑ m : BalM W P₁ P₂, ∑ b' : Anc, ‖(χ₂ wa none).ofLp (m, b')‖ ^ 2) =
          q wa none := by
        simp only [q, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [hterm, ← Finset.mul_sum, hqdef, ← Finset.sum_mul, ← Finset.mul_sum, hM2, mul_one,
        ← Finset.mul_sum, hA2, mul_one, ← Finset.mul_sum, hM1, mul_one, hA1, one_mul]
    have hval : (∑ a : Option Bool, branchProb wa none a (assertBit a)) = (1 / 2) * q wa none := by
      rw [Fintype.sum_option, Fintype.sum_bool]
      dsimp only [branchProb, branchC, assertBit_some, assertBit_none, abortAliceWeight_some_false,
        abortAliceWeight_some_true, abortAliceWeight_none]
      simp only [zero_mul, Finset.sum_const_zero, Complex.zero_re, zero_add]
      rw [← Complex.add_re]
      have hcomb : (∑ x : BobSubA P₁ P₂, ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
            (2⁻¹ : ℂ) * S.measB.effect true b₁ b₂ *
              ((brState wa none R_sub le_rfl).ofLp (x, m, b₂) *
                star ((brState wa none R_sub le_rfl).ofLp (x, m, b₁)))) +
          (∑ x : BobSubA P₁ P₂, ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
            (2⁻¹ : ℂ) * S.measB.effect false b₁ b₂ *
              ((brState wa none R_sub le_rfl).ofLp (x, m, b₂) *
                star ((brState wa none R_sub le_rfl).ofLp (x, m, b₁)))) =
          (2⁻¹ : ℂ) * ((‖brState wa none R_sub le_rfl‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [← Finset.sum_add_distrib]
        have hstep : ∀ x m b₁ b₂,
            (2⁻¹ : ℂ) * S.measB.effect true b₁ b₂ *
                ((brState wa none R_sub le_rfl).ofLp (x, m, b₂) *
                  star ((brState wa none R_sub le_rfl).ofLp (x, m, b₁))) +
              (2⁻¹ : ℂ) * S.measB.effect false b₁ b₂ *
                ((brState wa none R_sub le_rfl).ofLp (x, m, b₂) *
                  star ((brState wa none R_sub le_rfl).ofLp (x, m, b₁))) =
            (2⁻¹ : ℂ) * ((S.measB.effect true + S.measB.effect false) b₁ b₂ *
              ((brState wa none R_sub le_rfl).ofLp (x, m, b₂) *
                star ((brState wa none R_sub le_rfl).ofLp (x, m, b₁)))) :=
          fun _ _ _ _ => by simp only [Matrix.add_apply]; ring
        simp_rw [hstep, hsum_eff, Matrix.one_apply, ← Finset.mul_sum]
        congr 1
        have hcol : ∀ x m b₁,
            (∑ b₂ : Anc, (if b₁ = b₂ then (1 : ℂ) else 0) *
              ((brState wa none R_sub le_rfl).ofLp (x, m, b₂) *
                star ((brState wa none R_sub le_rfl).ofLp (x, m, b₁)))) =
            ((‖(brState wa none R_sub le_rfl).ofLp (x, m, b₁)‖ ^ 2 : ℝ) : ℂ) := by
          intro x m b₁
          rw [Finset.sum_eq_single b₁]
          · simp only [↓reduceIte, one_mul, Complex.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
          · intro z _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hcol, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Complex.ofReal_sum]
      rw [hcomb, hnorm_br, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
    rw [hval]
    have hP1_ge : (1 / 2 : ℝ) ≤ rotBobCheatingProb P₁ := rotBobCheatingProb_ge_half P₁
    nlinarith [hq_nn wa none]
  have hbr_false : ∀ wa : W.A,
      (∑ a : Option Bool, branchProb wa (some false) a (assertBit a)) ≤
        q wa (some false) * rotBobCheatingProb P₁ := fun wa =>
    bobBranchFalse_le W P₁ P₂ (χ₂ wa (some false)) uB_sub huB_sub S.measB
  have hbr_true : ∀ wa : W.A,
      (∑ a : Option Bool, branchProb wa (some true) a (assertBit a)) ≤
        q wa (some true) * rotBobCheatingProb P₂ := fun wa =>
    bobBranchTrue_le W P₁ P₂ (χ₂ wa (some true)) uB_sub huB_sub S.measB
  -- 6. Combine the three branches with `q1 ≤ cfBobCheatingProb W true` and `P_B1 ≤ P_B2`
  rw [rotBobSuccessProb_eq]
  change (∑ a : Option Bool, Q.bobCheatProb S a (assertBit a)) ≤ _
  simp_rw [hdecomp]
  rw [Finset.sum_comm]
  have hswB : ∀ ca : Option Bool,
      (∑ a : Option Bool, ∑ wa : W.A, branchProb wa ca a (assertBit a)) =
      ∑ wa : W.A, ∑ a : Option Bool, branchProb wa ca a (assertBit a) := fun _ => Finset.sum_comm
  simp_rw [hswB]
  rw [Fintype.sum_option, Fintype.sum_bool]
  have hsumN : (∑ wa : W.A, ∑ a : Option Bool, branchProb wa none a (assertBit a)) ≤
      (∑ wa : W.A, q wa none) * rotBobCheatingProb P₁ := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun wa _ => hbr_none wa
  have hsumF : (∑ wa : W.A, ∑ a : Option Bool, branchProb wa (some false) a (assertBit a)) ≤
      (∑ wa : W.A, q wa (some false)) * rotBobCheatingProb P₁ := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun wa _ => hbr_false wa
  have hsumT : (∑ wa : W.A, ∑ a : Option Bool, branchProb wa (some true) a (assertBit a)) ≤
      (∑ wa : W.A, q wa (some true)) * rotBobCheatingProb P₂ := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun wa _ => hbr_true wa
  rw [Fintype.sum_option, Fintype.sum_bool] at hq_sum
  have hmul : (∑ wa : W.A, q wa (some true)) *
        (rotBobCheatingProb P₂ - rotBobCheatingProb P₁) ≤
      cfBobCheatingProb W true * (rotBobCheatingProb P₂ - rotBobCheatingProb P₁) :=
    mul_le_mul_of_nonneg_right hq1_le (sub_nonneg.mpr hB)
  calc (∑ wa : W.A, ∑ a : Option Bool, branchProb wa none a (assertBit a)) +
        ((∑ wa : W.A, ∑ a : Option Bool, branchProb wa (some true) a (assertBit a)) +
          (∑ wa : W.A, ∑ a : Option Bool, branchProb wa (some false) a (assertBit a)))
      ≤ (∑ wa : W.A, q wa none) * rotBobCheatingProb P₁ +
        ((∑ wa : W.A, q wa (some true)) * rotBobCheatingProb P₂ +
          (∑ wa : W.A, q wa (some false)) * rotBobCheatingProb P₁) := by linarith
    _ = ((∑ wa : W.A, q wa none) + ((∑ wa : W.A, q wa (some true)) +
          (∑ wa : W.A, q wa (some false)))) * rotBobCheatingProb P₁ +
        (∑ wa : W.A, q wa (some true)) *
          (rotBobCheatingProb P₂ - rotBobCheatingProb P₁) := by ring
    _ = rotBobCheatingProb P₁ +
        (∑ wa : W.A, q wa (some true)) *
          (rotBobCheatingProb P₂ - rotBobCheatingProb P₁) := by rw [hq_sum, one_mul]
    _ ≤ rotBobCheatingProb P₁ +
        cfBobCheatingProb W true * (rotBobCheatingProb P₂ - rotBobCheatingProb P₁) := by linarith
    _ = (1 - cfBobCheatingProb W true) * rotBobCheatingProb P₁ +
        cfBobCheatingProb W true * rotBobCheatingProb P₂ := by ring

end Papers.arxiv_2507_04015
