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

public import Papers.arxiv_2507_04015.KitaevSDP
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed

/-!
# Strong Duality for Kitaev's SDP and Kitaev's Coin-Flipping Lower Bound (Proposition A.3)

Establishes strong duality for Kitaev's cheating-Alice and cheating-Bob semidefinite programs via
Uhlmann purification equivalence (`exists_liftA_unitary_of_partialTraceLeft_eq`,
`exists_liftB_unitary_of_partialTraceRight_eq`), trace-conservation compactness, and
finite-dimensional Hahn–Banach separation (`geometric_hahn_banach_closed_point`), and deduces
Kitaev's coin-flipping lower bound `P_{A,d} * P_{B,d} ≥ 1/2` (Proposition A.3, `thm:KitaevLB`,
`main.tex:673-679`).

## Main results

* `exists_kitaevDualAlice_lt`: strong duality for cheating Alice.
* `exists_kitaevDualBob_lt`: strong duality for cheating Bob.
* `kitaev_lower_bound_general`: general `z`-complete Kitaev product lower bound.
* `kitaev_lower_bound`: Proposition A.3 (`1 / 2 ≤ P_{A,d} * P_{B,d}` for balanced coin flipping).
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.Elementwise

/-- Strong duality for cheating Alice: for any `OutB` outcome `b` and any `ε > 0`, there exists a
Kitaev dual certificate `D` with `D.obj < sSup_S P.aliceCheatBobMarg S b + ε`. -/
theorem exists_kitaevDualAlice_lt {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    (P : TwoPartyProtocol OutA OutB) (b : OutB) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : KitaevDualAlice P (P.measB.effect b),
      D.obj < sSup { p : ℝ | ∃ S : CheatingAlice P Unit, p = P.aliceCheatBobMarg S b } + ε := by
  let optA : ℝ := sSup { p : ℝ | ∃ S : CheatingAlice P Unit, p = P.aliceCheatBobMarg S b }
  have hbdd : BddAbove { p : ℝ | ∃ S : CheatingAlice P Unit, p = P.aliceCheatBobMarg S b } :=
    ⟨1, by rintro p ⟨S, rfl⟩; exact P.aliceCheatBobMarg_le_one S b⟩
  by_cases hR : P.rounds = 0
  · let Z : Fin (P.rounds + 1) → Matrix P.B P.B ℂ := fun _ => P.measB.effect b
    let D : KitaevDualAlice P (P.measB.effect b) :=
      { Z := Z
        posSemidef := fun _ => P.measB.posSemidef b
        final_ge := by simp [Z, PosSemidef.zero]
        step_ge := fun i => absurd i.2 (by omega) }
    refine ⟨D, ?_⟩
    let S0 := CheatingAlice.honestWithPOVM P (POVM.const ())
    have hS0 : P.aliceCheatBobMarg S0 b = D.obj := by
      have hmarg : P.aliceCheatBobMarg S0 b =
          (((1 : Matrix P.M P.M ℂ) ⊗ₖ P.measB.effect b) *
            partialTraceLeft (pureState (P.aliceCheatState S0))).trace.re := by
        rw [P.aliceCheatBobMarg_eq]; simp_rw [P.aliceCheatProb_eq]
        exact sum_jointProb_left S0.measA P.measB (P.aliceCheatState S0) b
      have hst : P.aliceCheatState S0 = prodState S0.initA (prodState P.initM P.initB) := by
        rw [P.aliceCheatState_eq, runRounds_cast hR, runRounds_zero]
      rw [hmarg, hst, trace_one_kronecker_mul,
        partialTraceLeft_pureState_prodState S0.initA S0.initA_norm,
        partialTraceLeft_pureState_prodState P.initM P.initM_norm]
      rfl
    have hle : D.obj ≤ optA := hS0 ▸ le_csSup hbdd ⟨S0, rfl⟩
    linarith
  · have hRpos : 0 < P.rounds := Nat.pos_of_ne_zero hR
    have hM_nonempty : Nonempty P.M := by
      by_contra h
      have : IsEmpty P.M := not_nonempty_iff.mp h
      have h0 : ‖P.initM‖ = 0 := by rw [show P.initM = 0 from Subsingleton.elim _ _]; simp
      linarith [P.initM_norm]
    let R := P.rounds
    let Φ : (Fin R → Matrix (P.M × P.B) (P.M × P.B) ℂ) → (Fin R → Matrix P.B P.B ℂ) :=
      fun τ k =>
        if hk : k.1 = 0 then partialTraceLeft (τ k)
        else partialTraceLeft (τ k) -
          partialTraceLeft (P.unitaryB ⟨k.1 - 1, by omega⟩ *
            τ ⟨k.1 - 1, by omega⟩ * (P.unitaryB ⟨k.1 - 1, by omega⟩)ᴴ)
    let c : (Fin R → Matrix (P.M × P.B) (P.M × P.B) ℂ) → ℝ := fun τ =>
      (((1 : Matrix P.M P.M ℂ) ⊗ₖ P.measB.effect b) *
        (P.unitaryB ⟨R - 1, Nat.sub_lt hRpos Nat.one_pos⟩ *
          τ ⟨R - 1, Nat.sub_lt hRpos Nat.one_pos⟩ *
          (P.unitaryB ⟨R - 1, Nat.sub_lt hRpos Nat.one_pos⟩)ᴴ)).trace.re
    let target : Fin R → Matrix P.B P.B ℂ := fun k =>
      if k.1 = 0 then pureState P.initB else 0
    have hprimal : ∀ τ : Fin R → Matrix (P.M × P.B) (P.M × P.B) ℂ,
        (∀ k, (τ k).PosSemidef) → Φ τ = target → c τ ≤ optA := by
      intro τ hτ_psd hΦ
      let A' := P.M × P.B
      let φ' : Fin R → EuclideanSpace ℂ (A' × (P.M × P.B)) :=
        fun k => psdPurificationLeft (τ k)
      have hφ'_pt : ∀ k, partialTraceLeft (pureState (φ' k)) = τ k := fun k =>
        partialTraceLeft_psdPurificationLeft (hτ_psd k)
      have hA'_ne : Nonempty A' := by
        have hB_ne : Nonempty P.B := by
          by_contra h; have : IsEmpty P.B := not_nonempty_iff.mp h
          have : ‖P.initB‖ = 0 := by rw [show P.initB = 0 from Subsingleton.elim _ _]; simp
          linarith [P.initB_norm]
        exact ⟨(Classical.arbitrary P.M, Classical.arbitrary P.B)⟩
      let initA' : EuclideanSpace ℂ A' := EuclideanSpace.single (Classical.arbitrary A') 1
      have hinitA'_norm : ‖initA'‖ = 1 := by simp [initA']
      have hexU : ∀ k : Fin R, ∃ U ∈ unitaryGroup (A' × P.M) ℂ,
          applyMat (liftA U)
            (if hk : k.1 = 0 then prodState initA' (prodState P.initM P.initB)
             else applyMat (liftB (P.unitaryB ⟨k.1 - 1, by omega⟩))
               (φ' ⟨k.1 - 1, by omega⟩)) = φ' k := by
        intro ⟨k, hk⟩
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceDIte]
          apply exists_liftA_unitary_of_partialTraceLeft_eq
          rw [partialTraceLeft_pureState_prodState initA' hinitA'_norm,
            partialTraceLeft_pureState_prodState P.initM P.initM_norm, hφ'_pt]
          have h0 := congrFun hΦ ⟨0, hk⟩
          simp only [Φ, target, ↓reduceDIte, ↓reduceIte] at h0
          exact h0.symm
        · simp only [hk0, ↓reduceDIte]
          apply exists_liftA_unitary_of_partialTraceLeft_eq
          rw [partialTraceLeft_applyMat_liftB, hφ'_pt, hφ'_pt]
          have h1 := congrFun hΦ ⟨k, hk⟩
          simp only [Φ, target, hk0, ↓reduceDIte, ↓reduceIte] at h1
          exact (sub_eq_zero.mp h1).symm
      let uA' : Fin R → Matrix (A' × P.M) (A' × P.M) ℂ := fun k => Classical.choose (hexU k)
      have huA'_mem : ∀ k, uA' k ∈ unitaryGroup (A' × P.M) ℂ := fun k =>
        (Classical.choose_spec (hexU k)).1
      have huA'_eq : ∀ k, applyMat (liftA (uA' k))
          (if hk : k.1 = 0 then prodState initA' (prodState P.initM P.initB)
           else applyMat (liftB (P.unitaryB ⟨k.1 - 1, by omega⟩))
             (φ' ⟨k.1 - 1, by omega⟩)) = φ' k := fun k =>
        (Classical.choose_spec (hexU k)).2
      let S := CheatingAlice.ofFintype P A' initA' hinitA'_norm uA' huA'_mem (POVM.const ())
      have hrun : ∀ (k : ℕ) (hk : k ≤ R) (hk0 : 0 < k),
          runRounds k (fun i => uA' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
            (fun i => P.unitaryB ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
            (prodState initA' (prodState P.initM P.initB)) =
          applyMat (liftB (P.unitaryB ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.one_pos) hk⟩))
            (φ' ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.one_pos) hk⟩) := by
        intro k
        induction k with
        | zero => intro _ hk0; exact absurd hk0 (Nat.lt_irrefl 0)
        | succ k ih =>
          intro hk _
          rw [runRounds_succ]
          by_cases hk0 : k = 0
          · subst hk0
            rw [runRounds_zero]
            have h0 := huA'_eq ⟨0, hk⟩
            simp only [↓reduceDIte] at h0
            change applyMat (liftB (P.unitaryB ⟨0, hk⟩)) (applyMat (liftA (uA' ⟨0, hk⟩)) _) = _
            rw [h0]
          · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
            have hprev := ih (Nat.le_of_succ_le hk) hkpos
            have h1 := huA'_eq ⟨k, hk⟩
            simp only [hk0, ↓reduceDIte] at h1
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [hprev, h1]
            rfl
      have hmarg : P.aliceCheatBobMarg S b = c τ := by
        rw [P.aliceCheatBobMarg_eq, Fintype.sum_unique]
        have hS_prob := P.aliceCheatProb_ofFintype A' initA' hinitA'_norm uA' huA'_mem
          (POVM.const ()) () b
        rw [show S = CheatingAlice.ofFintype P A' initA' hinitA'_norm uA' huA'_mem (POVM.const ())
          from rfl, hS_prob]
        have hleft := sum_jointProb_left (POVM.const ()) P.measB
          (runRounds R uA' P.unitaryB (prodState initA' (prodState P.initM P.initB))) b
        rw [Fintype.sum_unique] at hleft
        rw [hleft, hrun R le_rfl hRpos, partialTraceLeft_applyMat_liftB, hφ'_pt]
      exact hmarg ▸ le_csSup hbdd ⟨S, rfl⟩
    let K : Set (ℝ × (Fin R → Matrix P.B P.B ℂ)) :=
      { p | ∃ τ : Fin R → Matrix (P.M × P.B) (P.M × P.B) ℂ,
          (∀ k, (τ k).PosSemidef) ∧ p.1 ≤ c τ ∧ Φ τ = p.2 }
    have : FirstCountableTopology (Matrix P.B P.B ℂ) :=
      inferInstanceAs (FirstCountableTopology (P.B → P.B → ℂ))
    have : LocallyConvexSpace ℝ (Matrix P.B P.B ℂ) := Pi.locallyConvexSpace
    have hK_conv : Convex ℝ K := by
      rintro ⟨t₁, y₁⟩ ⟨τ₁, hτ₁, ht₁, hy₁⟩ ⟨t₂, y₂⟩ ⟨τ₂, hτ₂, ht₂, hy₂⟩ a b ha hb _
      refine ⟨fun k => (a : ℂ) • τ₁ k + (b : ℂ) • τ₂ k, fun k => ?_, ?_, ?_⟩
      · exact ((hτ₁ k).smul (Complex.nonneg_iff.mpr ⟨ha, rfl⟩)).add
          ((hτ₂ k).smul (Complex.nonneg_iff.mpr ⟨hb, rfl⟩))
      · have hc_lin : c (fun k => (a : ℂ) • τ₁ k + (b : ℂ) • τ₂ k) = a * c τ₁ + b * c τ₂ := by
          simp only [c, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            trace_add, trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
        rw [hc_lin]; simp only [Prod.fst_add, Prod.smul_mk, smul_eq_mul]; nlinarith
      · ext k b₁ b₂
        have hlin : ∀ X Y : Matrix (P.M × P.B) (P.M × P.B) ℂ,
            partialTraceLeft ((a : ℂ) • X + (b : ℂ) • Y) =
            (a : ℂ) • partialTraceLeft X + (b : ℂ) • partialTraceLeft Y := fun X Y => by
          ext x y; simp [partialTraceLeft_apply, Finset.sum_add_distrib, Finset.mul_sum]
        by_cases hk : k.1 = 0
        · have hy₁' := congrFun (congrFun (congrFun hy₁ k) b₁) b₂
          have hy₂' := congrFun (congrFun (congrFun hy₂ k) b₁) b₂
          simp only [Φ, hk, ↓reduceDIte] at hy₁' hy₂' ⊢
          rw [hlin]
          simp only [Matrix.add_apply, Matrix.smul_apply, Prod.snd_add, Prod.smul_mk,
            Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
          rw [hy₁', hy₂']
        · have hy₁' := congrFun (congrFun (congrFun hy₁ k) b₁) b₂
          have hy₂' := congrFun (congrFun (congrFun hy₂ k) b₁) b₂
          simp only [Φ, hk, ↓reduceDIte] at hy₁' hy₂' ⊢
          rw [hlin, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, hlin]
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Prod.snd_add,
            Prod.smul_mk, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
            at hy₁' hy₂' ⊢
          rw [← hy₁', ← hy₂']; ring
    have hK_closed : IsClosed K := by
      rw [← isSeqClosed_iff_isClosed]
      intro u p hu htend
      choose τ hτ_psd hτ_c hτ_Φ using hu
      have htr_bdd : ∀ k : Fin R, ∃ C : ℝ, ∀ n, (τ n k).trace.re ≤ C := by
        intro ⟨k, hk⟩
        induction k with
        | zero =>
          have h0 : Tendsto (fun n => ((Φ (τ n)) ⟨0, hk⟩).trace.re) atTop
              (𝓝 ((p.2 ⟨0, hk⟩).trace.re)) := by
            have hcont : Continuous (fun q : ℝ × (Fin R → Matrix P.B P.B ℂ) =>
                (q.2 ⟨0, hk⟩).trace.re) := by
              simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
            simpa [Function.comp_def, hτ_Φ] using (hcont.tendsto p).comp htend
          rcases h0.isBoundedUnder_le with ⟨C, hC⟩
          rw [Filter.eventually_map, Filter.eventually_atTop] at hC
          rcases hC with ⟨N₀, hN₀⟩
          refine ⟨max C ((Finset.range (N₀ + 1)).sup'
              ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
              (fun n => (τ n ⟨0, hk⟩).trace.re)), fun n => ?_⟩
          by_cases hn : N₀ ≤ n
          · have hle := hN₀ n hn
            simp only [Φ, ↓reduceDIte, trace_partialTraceLeft] at hle
            exact hle.trans (le_max_left _ _)
          · exact (Finset.le_sup' (f := fun n => (τ n ⟨0, hk⟩).trace.re)
              (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
        | succ k ih =>
          have hk0 : k < R := Nat.lt_of_succ_lt hk
          rcases ih hk0 with ⟨Cprev, hCprev⟩
          have h1 : Tendsto (fun n => ((Φ (τ n)) ⟨k + 1, hk⟩).trace.re) atTop
              (𝓝 ((p.2 ⟨k + 1, hk⟩).trace.re)) := by
            have hcont : Continuous (fun q : ℝ × (Fin R → Matrix P.B P.B ℂ) =>
                (q.2 ⟨k + 1, hk⟩).trace.re) := by
              simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
            simpa [Function.comp_def, hτ_Φ] using (hcont.tendsto p).comp htend
          rcases h1.isBoundedUnder_le with ⟨C1, hC1⟩
          rw [Filter.eventually_map, Filter.eventually_atTop] at hC1
          rcases hC1 with ⟨N₀, hN₀⟩
          refine ⟨max (C1 + Cprev) ((Finset.range (N₀ + 1)).sup'
              ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
              (fun n => (τ n ⟨k + 1, hk⟩).trace.re)), fun n => ?_⟩
          by_cases hn : N₀ ≤ n
          · have hle := hN₀ n hn
            simp only [Φ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, trace_sub,
              Complex.sub_re, trace_partialTraceLeft] at hle
            have hcyc : (P.unitaryB ⟨k, hk0⟩ * τ n ⟨k, hk0⟩ * (P.unitaryB ⟨k, hk0⟩)ᴴ).trace =
                (τ n ⟨k, hk0⟩).trace := by
              rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
                Matrix.mem_unitaryGroup_iff'.mp (P.unitaryB_mem ⟨k, hk0⟩), Matrix.one_mul]
            rw [hcyc] at hle
            have := hCprev n
            linarith [le_max_left (C1 + Cprev) ((Finset.range (N₀ + 1)).sup'
              ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
              (fun n => (τ n ⟨k + 1, hk⟩).trace.re))]
          · exact (Finset.le_sup' (f := fun n => (τ n ⟨k + 1, hk⟩).trace.re)
              (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
      choose Ck hCk using htr_bdd
      let C : ℝ := max 0 (∑ k : Fin R, max 0 (Ck k))
      have hmem : ∀ n, τ n ∈ Metric.closedBall
          (0 : Fin R → Matrix (P.M × P.B) (P.M × P.B) ℂ) C := by
        intro n
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left _ _)]
        intro k
        have htr_nn : 0 ≤ (τ n k).trace.re := by
          have h := trace_mul_posSemidef_re_nonneg_sdp (hτ_psd n k) PosSemidef.one
          rwa [Matrix.mul_one] at h
        have hnorm : ‖τ n k‖ ≤ (τ n k).trace.re := by
          rw [Matrix.norm_le_iff htr_nn]
          exact posSemidef_entry_norm_le_trace_re (hτ_psd n k)
        refine hnorm.trans ((hCk k n).trans ?_)
        exact (le_max_right 0 (Ck k)).trans ((Finset.single_le_sum (fun j _ => le_max_left 0 (Ck j))
          (Finset.mem_univ k)).trans (le_max_right _ _))
      rcases (isCompact_closedBall _ C).tendsto_subseq hmem with
        ⟨τ_lim, _, φsub, hφ_mono, hτ_tend⟩
      refine ⟨τ_lim, fun k => ?_, ?_, ?_⟩
      · exact isClosed_posSemidef_sdp.mem_of_tendsto
          (((continuous_apply k).tendsto τ_lim).comp hτ_tend)
          (Filter.Eventually.of_forall fun n => hτ_psd (φsub n) k)
      · have hc_cont : Continuous c := by
          simp only [c, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
        exact le_of_tendsto_of_tendsto
          ((continuous_fst.tendsto p).comp (htend.comp hφ_mono.tendsto_atTop))
          ((hc_cont.tendsto τ_lim).comp hτ_tend)
          (Filter.Eventually.of_forall fun n => hτ_c (φsub n))
      · have hΦ_cont : Continuous Φ := by
          refine continuous_pi fun k => continuous_pi fun b₁ => continuous_pi fun b₂ => ?_
          by_cases hk : k.1 = 0
          · simp only [Φ, hk, ↓reduceDIte, partialTraceLeft_apply]; fun_prop
          · simp only [Φ, hk, ↓reduceDIte, Matrix.sub_apply, partialTraceLeft_apply,
              Matrix.mul_apply]
            fun_prop
        have h1 : Tendsto (fun n => Φ (τ (φsub n))) atTop (𝓝 (Φ τ_lim)) :=
          (hΦ_cont.tendsto τ_lim).comp hτ_tend
        have h2 : Tendsto (fun n => (u (φsub n)).2) atTop (𝓝 p.2) :=
          (continuous_snd.tendsto p).comp (htend.comp hφ_mono.tendsto_atTop)
        simp_rw [← hτ_Φ] at h2
        exact tendsto_nhds_unique h1 h2
    have hnotmem : (optA + ε, target) ∉ K := by
      rintro ⟨τ, hτ_psd, hle, hΦ⟩
      have := hprimal τ hτ_psd hΦ
      linarith
    rcases geometric_hahn_banach_closed_point hK_conv hK_closed hnotmem with ⟨f, u, hfu_lt, hu_lt⟩
    have hcone : ∀ q ∈ K, f q ≤ 0 := by
      rintro ⟨t, y⟩ ⟨τ, hτ_psd, ht, hy⟩
      by_contra hpos
      push Not at hpos
      have hscale : ∀ r : ℝ, 0 ≤ r → (r * t, r • y) ∈ K := by
        intro r hr
        refine ⟨fun k => (r : ℂ) • τ k,
          fun k => (hτ_psd k).smul (Complex.nonneg_iff.mpr ⟨hr, rfl⟩), ?_, ?_⟩
        · have : c (fun k => (r : ℂ) • τ k) = r * c τ := by
            simp only [c, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
              Complex.re_ofReal_mul]
          rw [this]; exact mul_le_mul_of_nonneg_left ht hr
        · ext k b₁ b₂
          have hlin : ∀ X : Matrix (P.M × P.B) (P.M × P.B) ℂ,
              partialTraceLeft ((r : ℂ) • X) = (r : ℂ) • partialTraceLeft X := fun X => by
            ext x y; simp [partialTraceLeft_apply, Finset.mul_sum]
          by_cases hk : k.1 = 0
          · have hy' := congrFun (congrFun (congrFun hy k) b₁) b₂
            simp only [Φ, hk, ↓reduceDIte] at hy' ⊢
            rw [hlin]
            simp only [Matrix.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← hy']
          · have hy' := congrFun (congrFun (congrFun hy k) b₁) b₂
            simp only [Φ, hk, ↓reduceDIte] at hy' ⊢
            rw [hlin, Matrix.mul_smul, Matrix.smul_mul, hlin]
            simp only [Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply,
              Complex.real_smul, smul_eq_mul] at hy' ⊢
            rw [← hy']; ring
      let r : ℝ := max 1 ((|u| + 1) / f (t, y))
      have hlt := hfu_lt (r * t, r • y) (hscale r (le_trans zero_le_one (le_max_left _ _)))
      have hfr : f (r * t, r • y) = r * f (t, y) := by
        simpa [Prod.smul_mk, smul_eq_mul] using map_smul f r (t, y)
      rw [hfr] at hlt
      have hge : |u| + 1 ≤ r * f (t, y) := by
        have := mul_le_mul_of_nonneg_right (le_max_right 1 ((|u| + 1) / f (t, y))) (le_of_lt hpos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
      linarith [le_abs_self u]
    have h0_mem : (0, (0 : Fin R → Matrix P.B P.B ℂ)) ∈ K := by
      refine ⟨fun _ => 0, fun _ => PosSemidef.zero, by simp [c], ?_⟩
      ext k b₁ b₂; by_cases hk : k.1 = 0 <;> simp [Φ, hk, partialTraceLeft_apply]
    have hpos_target : 0 < f (optA + ε, target) := by
      have h0 := hfu_lt _ h0_mem
      rw [show ((0 : ℝ), (0 : Fin R → Matrix P.B P.B ℂ)) = 0 from rfl, map_zero] at h0
      linarith
    let α : ℝ := f (1, 0)
    have hα_pos : 0 < α := by
      let ψ_triv : ∀ k : ℕ, k < R → EuclideanSpace ℂ (P.M × P.B) :=
        Nat.rec (fun _ => prodState P.initM P.initB)
          (fun k ih hk => applyMat (P.unitaryB ⟨k, Nat.lt_of_succ_lt hk⟩)
            (ih (Nat.lt_of_succ_lt hk)))
      have hψ_succ : ∀ k (hk : k + 1 < R), ψ_triv (k + 1) hk =
          applyMat (P.unitaryB ⟨k, Nat.lt_of_succ_lt hk⟩) (ψ_triv k (Nat.lt_of_succ_lt hk)) :=
        fun _ _ => rfl
      let τ_triv : Fin R → Matrix (P.M × P.B) (P.M × P.B) ℂ :=
        fun k => pureState (ψ_triv k.1 k.2)
      have hΦ_triv : Φ τ_triv = target := by
        ext ⟨k, hk⟩ b₁ b₂
        cases k with
        | zero =>
          simp only [Φ, target, ↓reduceDIte, ↓reduceIte, τ_triv]
          change (partialTraceLeft (pureState (prodState P.initM P.initB))) b₁ b₂ = _
          rw [partialTraceLeft_pureState_prodState P.initM P.initM_norm]
        | succ k =>
          simp only [Φ, target, Nat.succ_ne_zero, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel,
            τ_triv]
          rw [hψ_succ k hk, pureState_applyMat_sdp, sub_self, Matrix.zero_apply]
      have h1 := hcone (c τ_triv, target)
        ⟨τ_triv, fun _ => posSemidef_pureState _, le_rfl, hΦ_triv⟩
      have hpr := hprimal τ_triv (fun _ => posSemidef_pureState _) hΦ_triv
      have hdiff : f (optA + ε, target) - f (c τ_triv, target) = (optA + ε - c τ_triv) * α := by
        rw [← map_sub]
        have heq : (optA + ε, target) - (c τ_triv, target) =
            (optA + ε - c τ_triv) • ((1 : ℝ), (0 : Fin R → Matrix P.B P.B ℂ)) := by
          ext <;> simp
        rw [heq, map_smul, smul_eq_mul]
      nlinarith
    have hexY : ∀ k : Fin R, ∃ Y : Matrix P.B P.B ℂ, Y.IsHermitian ∧
        ∀ X : Matrix P.B P.B ℂ, X.IsHermitian →
          -f (0, Pi.single k X) / α = (Y * X).trace.re := by
      intro k
      let Lk : (Matrix P.B P.B ℂ) →ₗ[ℝ] ℝ :=
        { toFun := fun X => -f (0, Pi.single k X) / α
          map_add' := fun X Y => by
            have heq : ((0 : ℝ), (Pi.single k (X + Y) : Fin R → Matrix P.B P.B ℂ)) =
                ((0 : ℝ), Pi.single k X) + ((0 : ℝ), Pi.single k Y) := by
              refine Prod.ext (by simp) ?_; simp [Pi.single_add]
            rw [heq, map_add]; ring
          map_smul' := fun r X => by
            have heq : ((0 : ℝ), (Pi.single k (r • X) : Fin R → Matrix P.B P.B ℂ)) =
                r • ((0 : ℝ), Pi.single k X) := by
              refine Prod.ext (by simp) ?_; simp [Pi.single_smul]
            rw [heq, map_smul]; simp; ring }
      rcases exists_matrix_re_trace_eq Lk with ⟨M, hM⟩
      refine ⟨(2⁻¹ : ℂ) • (M + Mᴴ), ?_, fun X hX => ?_⟩
      · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
          add_comm]; simp
      · rw [← hermitian_re_trace_symmetrize M X hX]; exact hM X
    let Y : Fin R → Matrix P.B P.B ℂ := fun k => Classical.choose (hexY k)
    have hY_herm : ∀ k, (Y k).IsHermitian := fun k => (Classical.choose_spec (hexY k)).1
    have hY_eq : ∀ k (X : Matrix P.B P.B ℂ), X.IsHermitian →
        -f (0, Pi.single k X) / α = (Y k * X).trace.re := fun k =>
      (Classical.choose_spec (hexY k)).2
    have hf_decomp : ∀ (t : ℝ) (y : Fin R → Matrix P.B P.B ℂ), (∀ k, (y k).IsHermitian) →
        f (t, y) / α = t - ∑ k : Fin R, (Y k * y k).trace.re := by
      intro t y hy
      have hdecomp : (t, y) = t • ((1 : ℝ), (0 : Fin R → Matrix P.B P.B ℂ)) +
          ∑ k : Fin R, ((0 : ℝ), Pi.single k (y k)) := by
        refine Prod.ext (by simp [Prod.fst_sum]) (funext fun k => ?_)
        simp only [Prod.snd_add, Prod.smul_mk, Prod.snd_sum, Pi.add_apply, smul_zero,
          Pi.zero_apply, zero_add, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [hdecomp, map_add, map_smul, map_sum, smul_eq_mul, add_div,
        mul_div_cancel_right₀ _ (ne_of_gt hα_pos), Finset.sum_div,
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [← hY_eq k (y k) (hy k)]; ring
    let Z : Fin (R + 1) → Matrix P.B P.B ℂ := fun k =>
      if hk : k.1 < R then Y ⟨k.1, hk⟩ else P.measB.effect b
    have hZ_herm : ∀ k, (Z k).IsHermitian := fun k => by
      dsimp only [Z]; split_ifs
      · exact hY_herm _
      · exact (P.measB.posSemidef b).1
    have hZ_step : ∀ i : Fin R,
        (((1 : Matrix P.M P.M ℂ) ⊗ₖ Z i.castSucc) -
          (P.unitaryB i)ᴴ * ((1 : Matrix P.M P.M ℂ) ⊗ₖ Z i.succ) * P.unitaryB i).PosSemidef := by
      intro ⟨i, hi⟩
      have hH : (((1 : Matrix P.M P.M ℂ) ⊗ₖ Z ⟨i, Nat.lt_succ_of_lt hi⟩) -
          (P.unitaryB ⟨i, hi⟩)ᴴ *
            ((1 : Matrix P.M P.M ℂ) ⊗ₖ Z ⟨i + 1, Nat.succ_lt_succ hi⟩) *
            P.unitaryB ⟨i, hi⟩).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_kronecker, conjTranspose_one,
          (hZ_herm _).eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          conjTranspose_kronecker, conjTranspose_one, (hZ_herm _).eq, Matrix.mul_assoc]
      refine posSemidef_of_forall_trace_mul_re_nonneg hH fun X hX => ?_
      let τX : Fin R → Matrix (P.M × P.B) (P.M × P.B) ℂ := Pi.single ⟨i, hi⟩ X
      have hτX_psd : ∀ k, (τX k).PosSemidef := fun k => by
        by_cases hk : k = ⟨i, hi⟩
        · subst hk; simpa [τX] using hX
        · simpa [τX, Pi.single_eq_of_ne hk] using PosSemidef.zero
      have hΦ_herm : ∀ k, (Φ τX k).IsHermitian := fun k => by
        by_cases hk : k.1 = 0
        · simp only [Φ, hk, ↓reduceDIte]; exact (posSemidef_partialTraceLeft (hτX_psd k)).1
        · simp only [Φ, hk, ↓reduceDIte]
          exact ((posSemidef_partialTraceLeft (hτX_psd k)).1).sub
            ((posSemidef_partialTraceLeft ((hτX_psd _).mul_mul_conjTranspose_same _)).1)
      have hle0 : f (c τX, Φ τX) / α ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hcone _ ⟨τX, hτX_psd, le_rfl, rfl⟩) (le_of_lt hα_pos)
      rw [hf_decomp _ _ hΦ_herm] at hle0
      have hpt0 : partialTraceLeft (0 : Matrix (P.M × P.B) (P.M × P.B) ℂ) = 0 := by
        ext x y; simp [partialTraceLeft_apply]
      have hsum_eval : ∑ k : Fin R, (Y k * Φ τX k).trace.re =
          (Y ⟨i, hi⟩ * partialTraceLeft X).trace.re -
          (if hi1 : i + 1 < R then
            (Y ⟨i + 1, hi1⟩ *
              partialTraceLeft (P.unitaryB ⟨i, hi⟩ * X * (P.unitaryB ⟨i, hi⟩)ᴴ)).trace.re
           else 0) := by
        have hterm : ∀ k : Fin R, (Y k * Φ τX k).trace.re =
            (if k = ⟨i, hi⟩ then (Y ⟨i, hi⟩ * partialTraceLeft X).trace.re else 0) -
            (if hk : k.1 = i + 1 then
              (Y k * partialTraceLeft (P.unitaryB ⟨i, hi⟩ * X * (P.unitaryB ⟨i, hi⟩)ᴴ)).trace.re
             else 0) := by
          intro ⟨k, hk⟩
          by_cases hk0 : k = 0
          · subst hk0
            have hne1 : ¬ (0 = i + 1) := by omega
            simp only [Φ, ↓reduceDIte, hne1, sub_zero]
            by_cases hi0 : (⟨0, hk⟩ : Fin R) = ⟨i, hi⟩
            · simp [hi0, τX]
            · simp [hi0, τX, hpt0]
          · simp only [Φ, hk0, ↓reduceDIte, Matrix.mul_sub, trace_sub, Complex.sub_re]
            congr 1
            · by_cases hki : (⟨k, hk⟩ : Fin R) = ⟨i, hi⟩
              · simp [hki, τX]
              · simp [hki, τX, hpt0]
            · by_cases hki1 : k = i + 1
              · simp only [hki1, ↓reduceDIte]
                have hsub : (⟨i + 1 - 1, by omega⟩ : Fin R) = ⟨i, hi⟩ :=
                  Fin.ext (Nat.add_sub_cancel i 1)
                rw [hsub]
                simp only [τX, Pi.single_eq_same]
              · have hne : (⟨k - 1, by omega⟩ : Fin R) ≠ ⟨i, hi⟩ := fun heq =>
                  hki1 (by have := congrArg Fin.val heq; dsimp at this; omega)
                simp [hki1, τX, Pi.single_eq_of_ne hne, hpt0]
        simp_rw [hterm, Finset.sum_sub_distrib]
        congr 1
        · simp
        · by_cases hi1 : i + 1 < R
          · simp only [hi1, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨i + 1, hi1⟩]
            · simp
            · intro ⟨k, hk⟩ _ hne; simp [show k ≠ i + 1 from fun h => hne (Fin.ext h)]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [hi1, ↓reduceDIte]
            refine Finset.sum_eq_zero fun ⟨k, hk⟩ _ => by simp [show k ≠ i + 1 by omega]
      rw [Matrix.sub_mul, trace_sub, Complex.sub_re, trace_one_kronecker_mul]
      have hcyc2 : (((P.unitaryB ⟨i, hi⟩)ᴴ *
            ((1 : Matrix P.M P.M ℂ) ⊗ₖ Z (⟨i, hi⟩ : Fin R).succ) *
            P.unitaryB ⟨i, hi⟩) * X).trace =
          (Z (⟨i, hi⟩ : Fin R).succ *
            partialTraceLeft (P.unitaryB ⟨i, hi⟩ * X * (P.unitaryB ⟨i, hi⟩)ᴴ)).trace := by
        rw [← trace_one_kronecker_mul, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [hcyc2]
      by_cases hi1 : i + 1 < R
      · have hc0 : c τX = 0 := by
          have hne : (⟨R - 1, Nat.sub_lt hRpos Nat.one_pos⟩ : Fin R) ≠ ⟨i, hi⟩ := fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega
          simp [c, τX, Pi.single_eq_of_ne hne]
        rw [hsum_eval, hc0] at hle0
        simp only [hi1, ↓reduceDIte] at hle0
        simp only [Z, Fin.val_castSucc, Fin.val_succ, hi, hi1, ↓reduceDIte]
        linarith
      · have hi_last : i = R - 1 := by omega
        have hc_eq : c τX =
            (P.measB.effect b *
              partialTraceLeft (P.unitaryB ⟨i, hi⟩ * X * (P.unitaryB ⟨i, hi⟩)ᴴ)).trace.re := by
          have heq : (⟨R - 1, Nat.sub_lt hRpos Nat.one_pos⟩ : Fin R) = ⟨i, hi⟩ :=
            Fin.ext hi_last.symm
          simp only [c, heq, τX, Pi.single_eq_same, trace_one_kronecker_mul]
        rw [hsum_eval, hc_eq] at hle0
        simp only [hi1, ↓reduceDIte] at hle0
        simp only [Z, Fin.val_castSucc, Fin.val_succ, hi, hi1, ↓reduceDIte]
        linarith
    have hZ_psd : ∀ k : Fin (R + 1), (Z k).PosSemidef := by
      have hdown : ∀ (d : ℕ) (hd : d ≤ R), (Z ⟨R - d, by omega⟩).PosSemidef := by
        intro d
        induction d with
        | zero =>
          intro _; simp only [Nat.sub_zero, Z, lt_irrefl, ↓reduceDIte]
          exact P.measB.posSemidef b
        | succ d ih =>
          intro hd
          have hprev := ih (Nat.le_of_succ_le hd)
          have hlt : R - (d + 1) < R := by omega
          have hstep := hZ_step ⟨R - (d + 1), hlt⟩
          have hsucc_eq : (⟨R - (d + 1) + 1, by omega⟩ : Fin (R + 1)) = ⟨R - d, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [show (⟨R - (d + 1), hlt⟩ : Fin R).succ = ⟨R - d, by omega⟩ from hsucc_eq] at hstep
          have hconj : ((P.unitaryB ⟨R - (d + 1), hlt⟩)ᴴ *
              ((1 : Matrix P.M P.M ℂ) ⊗ₖ Z ⟨R - d, by omega⟩) *
              P.unitaryB ⟨R - (d + 1), hlt⟩).PosSemidef :=
            (PosSemidef.one.kronecker hprev).conjTranspose_mul_mul_same _
          exact posSemidef_of_one_kronecker (posSemidef_sub_ge_zero hstep hconj)
      intro ⟨k, hk⟩
      have heq : (⟨k, hk⟩ : Fin (R + 1)) = ⟨R - (R - k), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hdown (R - k) (by omega)
    let D : KitaevDualAlice P (P.measB.effect b) :=
      { Z := Z
        posSemidef := hZ_psd
        final_ge := by
          simp only [Z, Fin.val_last, show ¬ (P.rounds < R) by omega, ↓reduceDIte, sub_self]
          exact PosSemidef.zero
        step_ge := hZ_step }
    refine ⟨D, ?_⟩
    have htarget_herm : ∀ k, (target k).IsHermitian := fun k => by
      by_cases hk : k.1 = 0
      · simp [target, hk, (posSemidef_pureState P.initB).1]
      · simp [target, hk, PosSemidef.zero.1]
    have hgt : 0 < f (optA + ε, target) / α := div_pos hpos_target hα_pos
    rw [hf_decomp _ _ htarget_herm] at hgt
    have hsum_t : ∑ k : Fin R, (Y k * target k).trace.re = D.obj := by
      have h0R : 0 < R := hRpos
      rw [Finset.sum_eq_single ⟨0, hRpos⟩]
      · simp only [target, ↓reduceIte, KitaevDualAlice.obj_eq, D, Z, Fin.val_zero, h0R, ↓reduceDIte]
      · intro ⟨k, hk⟩ _ hne; simp [target, show k ≠ 0 from fun h => hne (Fin.ext h)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_t] at hgt
    linarith

/-- Strong duality for cheating Bob: for any `OutA` outcome `a` and any `ε > 0`, there exists a
Kitaev dual certificate `D` with `D.obj < sSup_S P.bobCheatAliceMarg S a + ε`. -/
theorem exists_kitaevDualBob_lt {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    (P : TwoPartyProtocol OutA OutB) (a : OutA) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : KitaevDualBob P (P.measA.effect a),
      D.obj < sSup { p : ℝ | ∃ S : CheatingBob P Unit, p = P.bobCheatAliceMarg S a } + ε := by
  let optB : ℝ := sSup { p : ℝ | ∃ S : CheatingBob P Unit, p = P.bobCheatAliceMarg S a }
  have hbdd : BddAbove { p : ℝ | ∃ S : CheatingBob P Unit, p = P.bobCheatAliceMarg S a } :=
    ⟨1, by rintro p ⟨S, rfl⟩; exact P.bobCheatAliceMarg_le_one S a⟩
  by_cases hR : P.rounds = 0
  · let D : KitaevDualBob P (P.measA.effect a) :=
      { W := fun k => absurd k.2 (by omega)
        posSemidef := fun k => absurd k.2 (by omega)
        final_ge := fun h => absurd h (by omega)
        step_ge := fun _ hi => absurd hi (by omega) }
    refine ⟨D, ?_⟩
    let S0 := CheatingBob.honestWithPOVM P (POVM.const ())
    have hS0 : P.bobCheatAliceMarg S0 a = D.obj := by
      have hmarg : P.bobCheatAliceMarg S0 a =
          (P.measA.effect a * partialTraceRight (pureState (P.bobCheatState S0))).trace.re := by
        rw [P.bobCheatAliceMarg_eq]; simp_rw [P.bobCheatProb_eq]
        exact sum_jointProb_right P.measA S0.measB (P.bobCheatState S0) a
      have hst : P.bobCheatState S0 = prodState P.initA (prodState P.initM S0.initB) := by
        rw [P.bobCheatState_eq, runRounds_cast hR, runRounds_zero]
      rw [hmarg, hst, partialTraceRight_pureState_prodState P.initA (prodState P.initM S0.initB)
        (by rw [norm_prodState, P.initM_norm, S0.initB_norm, mul_one])]
      dsimp only [KitaevDualBob.obj_eq]
      simp only [show ¬ (0 < P.rounds) by omega, ↓reduceDIte]
    have hle : D.obj ≤ optB := hS0 ▸ le_csSup hbdd ⟨S0, rfl⟩
    linarith
  · have hRpos : 0 < P.rounds := Nat.pos_of_ne_zero hR
    let R := P.rounds
    let v₀ : EuclideanSpace ℂ (P.A × P.M) :=
      applyMat (P.unitaryA ⟨0, hRpos⟩) (prodState P.initA P.initM)
    by_cases hR1 : R = 1
    · let D : KitaevDualBob P (P.measA.effect a) :=
        { W := fun _ => P.measA.effect a
          posSemidef := fun _ => P.measA.posSemidef a
          final_ge := fun _ => by simp [PosSemidef.zero]
          step_ge := fun _ hi => absurd hi (by omega) }
      refine ⟨D, ?_⟩
      let S0 := CheatingBob.honestWithPOVM P (POVM.const ())
      have hS0 : P.bobCheatAliceMarg S0 a = D.obj := by
        have hmarg : P.bobCheatAliceMarg S0 a =
            (P.measA.effect a * partialTraceRight (pureState (P.bobCheatState S0))).trace.re := by
          rw [P.bobCheatAliceMarg_eq]; simp_rw [P.bobCheatProb_eq]
          exact sum_jointProb_right P.measA S0.measB (P.bobCheatState S0) a
        have hst : P.bobCheatState S0 =
            applyMat (liftB (S0.unitaryB ⟨0, hRpos⟩))
              (applyMat (liftA (P.unitaryA ⟨0, hRpos⟩))
                (prodState P.initA (prodState P.initM S0.initB))) := by
          rw [P.bobCheatState_eq, runRounds_cast hR1, runRounds_succ, runRounds_zero]; rfl
        rw [hmarg, hst, partialTraceRight_applyMat_liftB _ (S0.unitaryB_mem _),
          ← partialTraceRight_partialTraceRight_assoc]
        have hassoc : assocState (applyMat (liftA (P.unitaryA ⟨0, hRpos⟩))
            (prodState P.initA (prodState P.initM S0.initB))) =
            prodState v₀ S0.initB := by
          ext ⟨⟨x, y⟩, b⟩
          simp only [assocState_apply, applyMat_apply, liftA_apply, prodState_apply,
            mulVec, dotProduct, Fintype.sum_prod_type, v₀]
          have h1 : ∀ a' : P.A, ∀ m' : P.M,
              (∑ b' : Fin (S0.ancDim + 1),
                (if b = b' then P.unitaryA ⟨0, hRpos⟩ (x, y) (a', m') else 0) *
                  (P.initA.ofLp a' * (P.initM.ofLp m' * S0.initB.ofLp b'))) =
              P.unitaryA ⟨0, hRpos⟩ (x, y) (a', m') * (P.initA.ofLp a' * P.initM.ofLp m') *
                S0.initB.ofLp b := by
            intro a' m'; rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte]; ring
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [h1, ← Finset.sum_mul]
        rw [hassoc, partialTraceRight_pureState_prodState v₀ S0.initB S0.initB_norm,
          ← trace_kronecker_one_mul_sdp]
        dsimp only [KitaevDualBob.obj_eq]
        simp only [hRpos, ↓reduceDIte]
        rfl
      have hle : D.obj ≤ optB := hS0 ▸ le_csSup hbdd ⟨S0, rfl⟩
      linarith
    · let m := R - 1
      have hm_pos : 0 < m := by omega
      have hM_nonempty : Nonempty P.M := by
        by_contra h; have : IsEmpty P.M := not_nonempty_iff.mp h
        have : ‖P.initM‖ = 0 := by rw [show P.initM = 0 from Subsingleton.elim _ _]; simp
        linarith [P.initM_norm]
      let Φ : (Fin m → Matrix (P.A × P.M) (P.A × P.M) ℂ) → (Fin m → Matrix P.A P.A ℂ) :=
        fun τ k =>
          if hk : k.1 = 0 then partialTraceRight (τ k)
          else partialTraceRight (τ k) -
            partialTraceRight (P.unitaryA ⟨k.1, by omega⟩ *
              τ ⟨k.1 - 1, by omega⟩ * (P.unitaryA ⟨k.1, by omega⟩)ᴴ)
      let c : (Fin m → Matrix (P.A × P.M) (P.A × P.M) ℂ) → ℝ := fun τ =>
        ((P.measA.effect a ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
          (P.unitaryA ⟨m, by omega⟩ * τ ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ *
            (P.unitaryA ⟨m, by omega⟩)ᴴ)).trace.re
      let target : Fin m → Matrix P.A P.A ℂ := fun k =>
        if k.1 = 0 then partialTraceRight (pureState v₀) else 0
      have hprimal : ∀ τ : Fin m → Matrix (P.A × P.M) (P.A × P.M) ℂ,
          (∀ k, (τ k).PosSemidef) → Φ τ = target → c τ ≤ optB := by
        intro τ hτ_psd hΦ
        let B' := P.A × P.M
        have hB'_ne : Nonempty B' := by
          have hA_ne : Nonempty P.A := by
            by_contra h; have : IsEmpty P.A := not_nonempty_iff.mp h
            have : ‖P.initA‖ = 0 := by rw [show P.initA = 0 from Subsingleton.elim _ _]; simp
            linarith [P.initA_norm]
          exact ⟨(Classical.arbitrary P.A, Classical.arbitrary P.M)⟩
        let initB' : EuclideanSpace ℂ B' := EuclideanSpace.single (Classical.arbitrary B') 1
        have hinitB'_norm : ‖initB'‖ = 1 := by simp [initB']
        let φ : Fin m → EuclideanSpace ℂ (P.A × (P.M × B')) := fun k =>
          WithLp.toLp 2 fun p => (psdPurificationRight (τ k)).ofLp ((p.1, p.2.1), p.2.2)
        have hφ_pt : ∀ k, partialTraceRight (pureState (assocState (φ k))) = τ k := fun k => by
          have heq : assocState (φ k) = psdPurificationRight (τ k) := by
            ext ⟨⟨x, y⟩, z⟩; rw [assocState_apply]
          rw [heq]; exact partialTraceRight_psdPurificationRight (hτ_psd k)
        have hexU : ∀ k : Fin m, ∃ U ∈ unitaryGroup (P.M × B') ℂ,
            applyMat (liftB U)
              (if hk : k.1 = 0 then
                applyMat (liftA (P.unitaryA ⟨0, hRpos⟩))
                  (prodState P.initA (prodState P.initM initB'))
               else
                applyMat (liftA (P.unitaryA ⟨k.1, by omega⟩))
                  (φ ⟨k.1 - 1, by omega⟩)) = φ k := by
          intro ⟨k, hk⟩
          by_cases hk0 : k = 0
          · subst hk0; simp only [↓reduceDIte]
            apply exists_liftB_unitary_of_partialTraceRight_eq
            conv_lhs => rw [← partialTraceRight_partialTraceRight_assoc]
            conv_rhs => rw [← partialTraceRight_partialTraceRight_assoc]
            rw [hφ_pt]
            have hassoc : assocState (applyMat (liftA (P.unitaryA ⟨0, hRpos⟩))
                (prodState P.initA (prodState P.initM initB'))) = prodState v₀ initB' := by
              ext ⟨⟨x, y⟩, z⟩
              simp only [assocState_apply, applyMat_apply, liftA_apply, prodState_apply,
                mulVec, dotProduct, Fintype.sum_prod_type, v₀]
              have h1 : ∀ a' : P.A, ∀ m' : P.M,
                  (∑ b' : B', (if z = b' then P.unitaryA ⟨0, hRpos⟩ (x, y) (a', m') else 0) *
                    (P.initA.ofLp a' * (P.initM.ofLp m' * initB'.ofLp b'))) =
                  P.unitaryA ⟨0, hRpos⟩ (x, y) (a', m') * (P.initA.ofLp a' * P.initM.ofLp m') *
                    initB'.ofLp z := by
                intro a' m'; rw [Finset.sum_eq_single z]
                · simp only [↓reduceIte]; ring
                · intro b' _ hb'; simp [Ne.symm hb']
                · intro hm; exact absurd (Finset.mem_univ _) hm
              simp_rw [h1, ← Finset.sum_mul]
            rw [hassoc, partialTraceRight_pureState_prodState v₀ initB' hinitB'_norm]
            have h0 := congrFun hΦ ⟨0, hk⟩
            simp only [Φ, target, ↓reduceDIte, ↓reduceIte] at h0
            exact h0.symm
          · simp only [hk0, ↓reduceDIte]
            apply exists_liftB_unitary_of_partialTraceRight_eq
            conv_lhs => rw [← partialTraceRight_partialTraceRight_assoc]
            conv_rhs => rw [← partialTraceRight_partialTraceRight_assoc]
            rw [partialTraceRight_assocState_applyMat_liftA, hφ_pt, hφ_pt]
            have h1 := congrFun hΦ ⟨k, hk⟩
            simp only [Φ, target, hk0, ↓reduceDIte, ↓reduceIte] at h1
            exact (sub_eq_zero.mp h1).symm
        let uB' : Fin R → Matrix (P.M × B') (P.M × B') ℂ := fun k =>
          if hk : k.1 < m then Classical.choose (hexU ⟨k.1, hk⟩) else 1
        have huB'_mem : ∀ k, uB' k ∈ unitaryGroup (P.M × B') ℂ := fun k => by
          by_cases hk : k.1 < m <;> simp only [uB', hk, ↓reduceDIte]
          · exact (Classical.choose_spec (hexU ⟨k.1, hk⟩)).1
          · exact one_mem _
        have hrun : ∀ (k : ℕ) (hk : k ≤ m) (hk0 : 0 < k),
            runRounds k (fun i => P.unitaryA ⟨i.1, by omega⟩)
              (fun i => uB' ⟨i.1, by omega⟩)
              (prodState P.initA (prodState P.initM initB')) =
            φ ⟨k - 1, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _ hk0; exact absurd hk0 (Nat.lt_irrefl 0)
          | succ k ih =>
            intro hk _
            rw [runRounds_succ]
            have hlt : k < m := hk
            have hu : uB' ⟨k, by omega⟩ = Classical.choose (hexU ⟨k, hlt⟩) := by
              simp only [uB', hlt, ↓reduceDIte]
            have hspec := (Classical.choose_spec (hexU ⟨k, hlt⟩)).2
            by_cases hk0 : k = 0
            · subst hk0
              rw [runRounds_zero]
              simp only [↓reduceDIte] at hspec
              simp only [Fin.val_last]
              rw [hu]; exact hspec
            · have hprev := ih (Nat.le_of_succ_le hk) (Nat.pos_of_ne_zero hk0)
              simp only [hk0, ↓reduceDIte] at hspec
              simp only [Fin.val_castSucc, Fin.val_last]
              rw [hu, hprev]
              have hrhs : φ ⟨k, hlt⟩ = φ ⟨k + 1 - 1, by omega⟩ :=
                congrArg φ (Fin.ext (Nat.add_sub_cancel k 1).symm)
              rw [← hrhs]
              convert hspec
              simp only [hk0, ↓reduceDIte]
        let S := CheatingBob.ofFintype P B' initB' hinitB'_norm uB' huB'_mem (POVM.const ())
        have hmarg : P.bobCheatAliceMarg S a = c τ := by
          rw [P.bobCheatAliceMarg_eq, Fintype.sum_unique]
          have hS_prob := P.bobCheatProb_ofFintype B' initB' hinitB'_norm uB' huB'_mem
            (POVM.const ()) a ()
          rw [show S = CheatingBob.ofFintype P B' initB' hinitB'_norm uB' huB'_mem (POVM.const ())
            from rfl, hS_prob]
          have hright := sum_jointProb_right P.measA (POVM.const ())
            (runRounds R P.unitaryA uB' (prodState P.initA (prodState P.initM initB'))) a
          rw [Fintype.sum_unique] at hright
          rw [hright]
          have hlast_run : runRounds R P.unitaryA uB'
              (prodState P.initA (prodState P.initM initB')) =
              applyMat (liftB (uB' ⟨m, by omega⟩))
                (applyMat (liftA (P.unitaryA ⟨m, by omega⟩))
                  (φ ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩)) := by
            have hsucc : R = m + 1 := by omega
            rw [runRounds_cast hsucc, runRounds_succ]
            have hpre := hrun m le_rfl hm_pos
            exact congrArg (fun x => applyMat (liftB (uB' ⟨m, by omega⟩))
              (applyMat (liftA (P.unitaryA ⟨m, by omega⟩)) x)) hpre
          rw [hlast_run, partialTraceRight_applyMat_liftB _ (huB'_mem _),
            ← partialTraceRight_partialTraceRight_assoc,
            partialTraceRight_assocState_applyMat_liftA, hφ_pt, ← trace_kronecker_one_mul_sdp]
        exact hmarg ▸ le_csSup hbdd ⟨S, rfl⟩
      let K : Set (ℝ × (Fin m → Matrix P.A P.A ℂ)) :=
        { p | ∃ τ : Fin m → Matrix (P.A × P.M) (P.A × P.M) ℂ,
            (∀ k, (τ k).PosSemidef) ∧ p.1 ≤ c τ ∧ Φ τ = p.2 }
      have : FirstCountableTopology (Matrix P.A P.A ℂ) :=
        inferInstanceAs (FirstCountableTopology (P.A → P.A → ℂ))
      have : LocallyConvexSpace ℝ (Matrix P.A P.A ℂ) := Pi.locallyConvexSpace
      have hK_conv : Convex ℝ K := by
        rintro ⟨t₁, y₁⟩ ⟨τ₁, hτ₁, ht₁, hy₁⟩ ⟨t₂, y₂⟩ ⟨τ₂, hτ₂, ht₂, hy₂⟩ r₁ r₂ hr₁ hr₂ _
        refine ⟨fun k => (r₁ : ℂ) • τ₁ k + (r₂ : ℂ) • τ₂ k, fun k => ?_, ?_, ?_⟩
        · exact ((hτ₁ k).smul (Complex.nonneg_iff.mpr ⟨hr₁, rfl⟩)).add
            ((hτ₂ k).smul (Complex.nonneg_iff.mpr ⟨hr₂, rfl⟩))
        · have hc_lin : c (fun k => (r₁ : ℂ) • τ₁ k + (r₂ : ℂ) • τ₂ k) =
              r₁ * c τ₁ + r₂ * c τ₂ := by
            simp only [c, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              trace_add, trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
          rw [hc_lin]; simp only [Prod.fst_add, Prod.smul_mk, smul_eq_mul]; nlinarith
        · ext k a₁ a₂
          have hlin : ∀ X Y : Matrix (P.A × P.M) (P.A × P.M) ℂ,
              partialTraceRight ((r₁ : ℂ) • X + (r₂ : ℂ) • Y) =
              (r₁ : ℂ) • partialTraceRight X + (r₂ : ℂ) • partialTraceRight Y := fun X Y => by
            ext x y; simp [partialTraceRight_apply, Finset.sum_add_distrib, Finset.mul_sum]
          by_cases hk : k.1 = 0
          · have hy₁' := congrFun (congrFun (congrFun hy₁ k) a₁) a₂
            have hy₂' := congrFun (congrFun (congrFun hy₂ k) a₁) a₂
            simp only [Φ, hk, ↓reduceDIte] at hy₁' hy₂' ⊢
            rw [hlin]
            simp only [Matrix.add_apply, Matrix.smul_apply, Prod.snd_add, Prod.smul_mk,
              Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
            rw [hy₁', hy₂']
          · have hy₁' := congrFun (congrFun (congrFun hy₁ k) a₁) a₂
            have hy₂' := congrFun (congrFun (congrFun hy₂ k) a₁) a₂
            simp only [Φ, hk, ↓reduceDIte] at hy₁' hy₂' ⊢
            rw [hlin, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.smul_mul, hlin]
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Prod.snd_add,
              Prod.smul_mk, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
              at hy₁' hy₂' ⊢
            rw [← hy₁', ← hy₂']; ring
      have hK_closed : IsClosed K := by
        rw [← isSeqClosed_iff_isClosed]
        intro u p hu htend
        choose τ hτ_psd hτ_c hτ_Φ using hu
        have htr_bdd : ∀ k : Fin m, ∃ C : ℝ, ∀ n, (τ n k).trace.re ≤ C := by
          intro ⟨k, hk⟩
          induction k with
          | zero =>
            have h0 : Tendsto (fun n => ((Φ (τ n)) ⟨0, hk⟩).trace.re) atTop
                (𝓝 ((p.2 ⟨0, hk⟩).trace.re)) := by
              have hcont : Continuous (fun q : ℝ × (Fin m → Matrix P.A P.A ℂ) =>
                  (q.2 ⟨0, hk⟩).trace.re) := by
                simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
              simpa [Function.comp_def, hτ_Φ] using (hcont.tendsto p).comp htend
            rcases h0.isBoundedUnder_le with ⟨C, hC⟩
            rw [Filter.eventually_map, Filter.eventually_atTop] at hC
            rcases hC with ⟨N₀, hN₀⟩
            refine ⟨max C ((Finset.range (N₀ + 1)).sup'
                ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
                (fun n => (τ n ⟨0, hk⟩).trace.re)), fun n => ?_⟩
            by_cases hn : N₀ ≤ n
            · have hle := hN₀ n hn
              simp only [Φ, ↓reduceDIte, trace_partialTraceRight] at hle
              exact hle.trans (le_max_left _ _)
            · exact (Finset.le_sup' (f := fun n => (τ n ⟨0, hk⟩).trace.re)
                (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
          | succ k ih =>
            have hk0 : k < m := Nat.lt_of_succ_lt hk
            rcases ih hk0 with ⟨Cprev, hCprev⟩
            have h1 : Tendsto (fun n => ((Φ (τ n)) ⟨k + 1, hk⟩).trace.re) atTop
                (𝓝 ((p.2 ⟨k + 1, hk⟩).trace.re)) := by
              have hcont : Continuous (fun q : ℝ × (Fin m → Matrix P.A P.A ℂ) =>
                  (q.2 ⟨k + 1, hk⟩).trace.re) := by
                simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
              simpa [Function.comp_def, hτ_Φ] using (hcont.tendsto p).comp htend
            rcases h1.isBoundedUnder_le with ⟨C1, hC1⟩
            rw [Filter.eventually_map, Filter.eventually_atTop] at hC1
            rcases hC1 with ⟨N₀, hN₀⟩
            refine ⟨max (C1 + Cprev) ((Finset.range (N₀ + 1)).sup'
                ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
                (fun n => (τ n ⟨k + 1, hk⟩).trace.re)), fun n => ?_⟩
            by_cases hn : N₀ ≤ n
            · have hle := hN₀ n hn
              simp only [Φ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, trace_sub,
                Complex.sub_re, trace_partialTraceRight] at hle
              have hcyc : (P.unitaryA ⟨k + 1, by omega⟩ * τ n ⟨k, hk0⟩ *
                  (P.unitaryA ⟨k + 1, by omega⟩)ᴴ).trace = (τ n ⟨k, hk0⟩).trace := by
                rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
                  Matrix.mem_unitaryGroup_iff'.mp (P.unitaryA_mem ⟨k + 1, by omega⟩),
                  Matrix.one_mul]
              rw [hcyc] at hle
              have := hCprev n
              linarith [le_max_left (C1 + Cprev) ((Finset.range (N₀ + 1)).sup'
                ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
                (fun n => (τ n ⟨k + 1, hk⟩).trace.re))]
            · exact (Finset.le_sup' (f := fun n => (τ n ⟨k + 1, hk⟩).trace.re)
                (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
        choose Ck hCk using htr_bdd
        let C : ℝ := max 0 (∑ k : Fin m, max 0 (Ck k))
        have hmem : ∀ n, τ n ∈ Metric.closedBall
            (0 : Fin m → Matrix (P.A × P.M) (P.A × P.M) ℂ) C := by
          intro n
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left _ _)]
          intro k
          have htr_nn : 0 ≤ (τ n k).trace.re := by
            have h := trace_mul_posSemidef_re_nonneg_sdp (hτ_psd n k) PosSemidef.one
            rwa [Matrix.mul_one] at h
          have hnorm : ‖τ n k‖ ≤ (τ n k).trace.re := by
            rw [Matrix.norm_le_iff htr_nn]
            exact posSemidef_entry_norm_le_trace_re (hτ_psd n k)
          refine hnorm.trans ((hCk k n).trans ?_)
          exact (le_max_right 0 (Ck k)).trans
            ((Finset.single_le_sum (fun j _ => le_max_left 0 (Ck j))
              (Finset.mem_univ k)).trans (le_max_right _ _))
        rcases (isCompact_closedBall _ C).tendsto_subseq hmem with
          ⟨τ_lim, _, φsub, hφ_mono, hτ_tend⟩
        refine ⟨τ_lim, fun k => ?_, ?_, ?_⟩
        · exact isClosed_posSemidef_sdp.mem_of_tendsto
            (((continuous_apply k).tendsto τ_lim).comp hτ_tend)
            (Filter.Eventually.of_forall fun n => hτ_psd (φsub n) k)
        · have hc_cont : Continuous c := by
            simp only [c, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
          exact le_of_tendsto_of_tendsto
            ((continuous_fst.tendsto p).comp (htend.comp hφ_mono.tendsto_atTop))
            ((hc_cont.tendsto τ_lim).comp hτ_tend)
            (Filter.Eventually.of_forall fun n => hτ_c (φsub n))
        · have hΦ_cont : Continuous Φ := by
            refine continuous_pi fun k => continuous_pi fun a₁ => continuous_pi fun a₂ => ?_
            by_cases hk : k.1 = 0
            · simp only [Φ, hk, ↓reduceDIte, partialTraceRight_apply]; fun_prop
            · simp only [Φ, hk, ↓reduceDIte, Matrix.sub_apply, partialTraceRight_apply,
                Matrix.mul_apply]
              fun_prop
          have h1 : Tendsto (fun n => Φ (τ (φsub n))) atTop (𝓝 (Φ τ_lim)) :=
            (hΦ_cont.tendsto τ_lim).comp hτ_tend
          have h2 : Tendsto (fun n => (u (φsub n)).2) atTop (𝓝 p.2) :=
            (continuous_snd.tendsto p).comp (htend.comp hφ_mono.tendsto_atTop)
          simp_rw [← hτ_Φ] at h2
          exact tendsto_nhds_unique h1 h2
      have hnotmem : (optB + ε, target) ∉ K := by
        rintro ⟨τ, hτ_psd, hle, hΦ⟩
        have := hprimal τ hτ_psd hΦ; linarith
      rcases geometric_hahn_banach_closed_point hK_conv hK_closed hnotmem with ⟨f, u, hfu_lt, hu_lt⟩
      have hcone : ∀ q ∈ K, f q ≤ 0 := by
        rintro ⟨t, y⟩ ⟨τ, hτ_psd, ht, hy⟩
        by_contra hpos; push Not at hpos
        have hscale : ∀ r : ℝ, 0 ≤ r → (r * t, r • y) ∈ K := by
          intro r hr
          refine ⟨fun k => (r : ℂ) • τ k,
            fun k => (hτ_psd k).smul (Complex.nonneg_iff.mpr ⟨hr, rfl⟩), ?_, ?_⟩
          · have : c (fun k => (r : ℂ) • τ k) = r * c τ := by
              simp only [c, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
                Complex.re_ofReal_mul]
            rw [this]; exact mul_le_mul_of_nonneg_left ht hr
          · ext k a₁ a₂
            have hlin : ∀ X : Matrix (P.A × P.M) (P.A × P.M) ℂ,
                partialTraceRight ((r : ℂ) • X) = (r : ℂ) • partialTraceRight X := fun X => by
              ext x y; simp [partialTraceRight_apply, Finset.mul_sum]
            by_cases hk : k.1 = 0
            · have hy' := congrFun (congrFun (congrFun hy k) a₁) a₂
              simp only [Φ, hk, ↓reduceDIte] at hy' ⊢
              rw [hlin]
              simp only [Matrix.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← hy']
            · have hy' := congrFun (congrFun (congrFun hy k) a₁) a₂
              simp only [Φ, hk, ↓reduceDIte] at hy' ⊢
              rw [hlin, Matrix.mul_smul, Matrix.smul_mul, hlin]
              simp only [Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply,
                Complex.real_smul, smul_eq_mul] at hy' ⊢
              rw [← hy']; ring
        let r : ℝ := max 1 ((|u| + 1) / f (t, y))
        have hlt := hfu_lt (r * t, r • y) (hscale r (le_trans zero_le_one (le_max_left _ _)))
        have hfr : f (r * t, r • y) = r * f (t, y) := by
          simpa [Prod.smul_mk, smul_eq_mul] using map_smul f r (t, y)
        rw [hfr] at hlt
        have hge : |u| + 1 ≤ r * f (t, y) := by
          have hr2 : (|u| + 1) / f (t, y) ≤ r := le_max_right _ _
          have := mul_le_mul_of_nonneg_right hr2 (le_of_lt hpos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
        linarith [le_abs_self u]
      have h0_mem : (0, (0 : Fin m → Matrix P.A P.A ℂ)) ∈ K := by
        refine ⟨fun _ => 0, fun _ => PosSemidef.zero, by simp [c], ?_⟩
        ext k a₁ a₂; by_cases hk : k.1 = 0 <;> simp [Φ, hk, partialTraceRight_apply]
      have hpos_target : 0 < f (optB + ε, target) := by
        have h0 := hfu_lt _ h0_mem
        rw [show ((0 : ℝ), (0 : Fin m → Matrix P.A P.A ℂ)) = 0 from rfl, map_zero] at h0
        linarith
      let α : ℝ := f (1, 0)
      have hα_pos : 0 < α := by
        let ψ_triv : ∀ k : ℕ, k < m → EuclideanSpace ℂ (P.A × P.M) :=
          Nat.rec (fun _ => v₀)
            (fun k ih hk => applyMat (P.unitaryA ⟨k + 1, by omega⟩) (ih (Nat.lt_of_succ_lt hk)))
        have hψ_succ : ∀ k (hk : k + 1 < m), ψ_triv (k + 1) hk =
            applyMat (P.unitaryA ⟨k + 1, by omega⟩) (ψ_triv k (Nat.lt_of_succ_lt hk)) :=
          fun _ _ => rfl
        let τ_triv : Fin m → Matrix (P.A × P.M) (P.A × P.M) ℂ :=
          fun k => pureState (ψ_triv k.1 k.2)
        have hΦ_triv : Φ τ_triv = target := by
          ext ⟨k, hk⟩ a₁ a₂
          cases k with
          | zero => simp [Φ, target, τ_triv, ψ_triv]
          | succ k =>
            simp only [Φ, target, Nat.succ_ne_zero, ↓reduceDIte, ↓reduceIte, τ_triv,
              Nat.add_sub_cancel]
            rw [hψ_succ k hk, pureState_applyMat_sdp, sub_self, Matrix.zero_apply]
        have h1 := hcone (c τ_triv, target)
          ⟨τ_triv, fun _ => posSemidef_pureState _, le_rfl, hΦ_triv⟩
        have hpr := hprimal τ_triv (fun _ => posSemidef_pureState _) hΦ_triv
        have hdiff : f (optB + ε, target) - f (c τ_triv, target) = (optB + ε - c τ_triv) * α := by
          rw [← map_sub]
          have heq : (optB + ε, target) - (c τ_triv, target) =
              (optB + ε - c τ_triv) • ((1 : ℝ), (0 : Fin m → Matrix P.A P.A ℂ)) := by
            ext <;> simp
          rw [heq, map_smul, smul_eq_mul]
        nlinarith
      have hexY : ∀ k : Fin m, ∃ Y : Matrix P.A P.A ℂ, Y.IsHermitian ∧
          ∀ X : Matrix P.A P.A ℂ, X.IsHermitian →
            -f (0, Pi.single k X) / α = (Y * X).trace.re := by
        intro k
        let Lk : (Matrix P.A P.A ℂ) →ₗ[ℝ] ℝ :=
          { toFun := fun X => -f (0, Pi.single k X) / α
            map_add' := fun X Y => by
              have heq : ((0 : ℝ), (Pi.single k (X + Y) : Fin m → Matrix P.A P.A ℂ)) =
                  ((0 : ℝ), Pi.single k X) + ((0 : ℝ), Pi.single k Y) := by
                refine Prod.ext (by simp) ?_; simp [Pi.single_add]
              rw [heq, map_add]; ring
            map_smul' := fun r X => by
              have heq : ((0 : ℝ), (Pi.single k (r • X) : Fin m → Matrix P.A P.A ℂ)) =
                  r • ((0 : ℝ), Pi.single k X) := by
                refine Prod.ext (by simp) ?_; simp [Pi.single_smul]
              rw [heq, map_smul]; simp; ring }
        rcases exists_matrix_re_trace_eq Lk with ⟨M, hM⟩
        refine ⟨(2⁻¹ : ℂ) • (M + Mᴴ), ?_, fun X hX => ?_⟩
        · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add,
            conjTranspose_conjTranspose, add_comm]; simp
        · rw [← hermitian_re_trace_symmetrize M X hX]; exact hM X
      let Y : Fin m → Matrix P.A P.A ℂ := fun k => Classical.choose (hexY k)
      have hY_herm : ∀ k, (Y k).IsHermitian := fun k => (Classical.choose_spec (hexY k)).1
      have hY_eq : ∀ k (X : Matrix P.A P.A ℂ), X.IsHermitian →
          -f (0, Pi.single k X) / α = (Y k * X).trace.re := fun k =>
        (Classical.choose_spec (hexY k)).2
      have hf_decomp : ∀ (t : ℝ) (y : Fin m → Matrix P.A P.A ℂ), (∀ k, (y k).IsHermitian) →
          f (t, y) / α = t - ∑ k : Fin m, (Y k * y k).trace.re := by
        intro t y hy
        have hdecomp : (t, y) = t • ((1 : ℝ), (0 : Fin m → Matrix P.A P.A ℂ)) +
            ∑ k : Fin m, ((0 : ℝ), Pi.single k (y k)) := by
          refine Prod.ext (by simp [Prod.fst_sum]) (funext fun k => ?_)
          simp only [Prod.snd_add, Prod.smul_mk, Prod.snd_sum, Pi.add_apply, smul_zero,
            Pi.zero_apply, zero_add, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        rw [hdecomp, map_add, map_smul, map_sum, smul_eq_mul, add_div,
          mul_div_cancel_right₀ _ (ne_of_gt hα_pos), Finset.sum_div,
          sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [← hY_eq k (y k) (hy k)]; ring
      let W : Fin R → Matrix P.A P.A ℂ := fun k =>
        if hk : k.1 < m then Y ⟨k.1, hk⟩ else P.measA.effect a
      have hW_herm : ∀ k, (W k).IsHermitian := fun k => by
        dsimp only [W]; split_ifs
        · exact hY_herm _
        · exact (P.measA.posSemidef a).1
      have hW_step : ∀ (i : ℕ) (hi : i + 1 < R),
          ((W ⟨i, Nat.lt_of_succ_lt hi⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) -
            (P.unitaryA ⟨i + 1, hi⟩)ᴴ *
              (W ⟨i + 1, hi⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
              P.unitaryA ⟨i + 1, hi⟩).PosSemidef := by
        intro i hi
        have him : i < m := by omega
        have hH : ((W ⟨i, Nat.lt_of_succ_lt hi⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) -
            (P.unitaryA ⟨i + 1, hi⟩)ᴴ *
              (W ⟨i + 1, hi⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
              P.unitaryA ⟨i + 1, hi⟩).IsHermitian := by
          rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_kronecker, conjTranspose_one,
            (hW_herm _).eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
            conjTranspose_kronecker, conjTranspose_one, (hW_herm _).eq, Matrix.mul_assoc]
        refine posSemidef_of_forall_trace_mul_re_nonneg hH fun X hX => ?_
        let τX : Fin m → Matrix (P.A × P.M) (P.A × P.M) ℂ := Pi.single ⟨i, him⟩ X
        have hτX_psd : ∀ k, (τX k).PosSemidef := fun k => by
          by_cases hk : k = ⟨i, him⟩
          · subst hk; simpa [τX] using hX
          · simpa [τX, Pi.single_eq_of_ne hk] using PosSemidef.zero
        have hΦ_herm : ∀ k, (Φ τX k).IsHermitian := fun k => by
          by_cases hk : k.1 = 0
          · simp only [Φ, hk, ↓reduceDIte]; exact (posSemidef_partialTraceRight (hτX_psd k)).1
          · simp only [Φ, hk, ↓reduceDIte]
            exact ((posSemidef_partialTraceRight (hτX_psd k)).1).sub
              ((posSemidef_partialTraceRight ((hτX_psd _).mul_mul_conjTranspose_same _)).1)
        have hle0 : f (c τX, Φ τX) / α ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (hcone _ ⟨τX, hτX_psd, le_rfl, rfl⟩) (le_of_lt hα_pos)
        rw [hf_decomp _ _ hΦ_herm] at hle0
        have hpt0 : partialTraceRight (0 : Matrix (P.A × P.M) (P.A × P.M) ℂ) = 0 := by
          ext x y; simp [partialTraceRight_apply]
        have hsum_eval : ∑ k : Fin m, (Y k * Φ τX k).trace.re =
            (Y ⟨i, him⟩ * partialTraceRight X).trace.re -
            (if hi1 : i + 1 < m then
              (Y ⟨i + 1, hi1⟩ *
                partialTraceRight (P.unitaryA ⟨i + 1, hi⟩ * X *
                  (P.unitaryA ⟨i + 1, hi⟩)ᴴ)).trace.re
             else 0) := by
          have hterm : ∀ k : Fin m, (Y k * Φ τX k).trace.re =
              (if k = ⟨i, him⟩ then (Y ⟨i, him⟩ * partialTraceRight X).trace.re else 0) -
              (if hk : k.1 = i + 1 then
                (Y k *
                  partialTraceRight (P.unitaryA ⟨i + 1, hi⟩ * X *
                    (P.unitaryA ⟨i + 1, hi⟩)ᴴ)).trace.re
               else 0) := by
            intro ⟨k, hk⟩
            by_cases hk0 : k = 0
            · subst hk0
              have hne1 : ¬ (0 = i + 1) := by omega
              simp only [Φ, ↓reduceDIte, hne1, sub_zero]
              by_cases hi0 : (⟨0, hk⟩ : Fin m) = ⟨i, him⟩
              · simp [hi0, τX]
              · simp [hi0, τX, hpt0]
            · simp only [Φ, hk0, ↓reduceDIte, Matrix.mul_sub, trace_sub, Complex.sub_re]
              congr 1
              · by_cases hki : (⟨k, hk⟩ : Fin m) = ⟨i, him⟩
                · simp [hki, τX]
                · simp [hki, τX, hpt0]
              · by_cases hki1 : k = i + 1
                · simp only [hki1, ↓reduceDIte]
                  have hsub : (⟨i + 1 - 1, by omega⟩ : Fin m) = ⟨i, him⟩ :=
                    Fin.ext (Nat.add_sub_cancel i 1)
                  rw [hsub]
                  simp only [τX, Pi.single_eq_same]
                · have hne : (⟨k - 1, by omega⟩ : Fin m) ≠ ⟨i, him⟩ := fun heq =>
                    hki1 (by have := congrArg Fin.val heq; dsimp at this; omega)
                  simp [hki1, τX, Pi.single_eq_of_ne hne, hpt0]
          simp_rw [hterm, Finset.sum_sub_distrib]
          congr 1
          · simp
          · by_cases hi1 : i + 1 < m
            · simp only [hi1, ↓reduceDIte]
              rw [Finset.sum_eq_single ⟨i + 1, hi1⟩]
              · simp
              · intro ⟨k, hk⟩ _ hne; simp [show k ≠ i + 1 from fun h => hne (Fin.ext h)]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · simp only [hi1, ↓reduceDIte]
              refine Finset.sum_eq_zero fun ⟨k, hk⟩ _ => by simp [show k ≠ i + 1 by omega]
        rw [Matrix.sub_mul, trace_sub, Complex.sub_re, trace_kronecker_one_mul_sdp]
        have hcyc2 : (((P.unitaryA ⟨i + 1, hi⟩)ᴴ *
              (W ⟨i + 1, hi⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
              P.unitaryA ⟨i + 1, hi⟩) * X).trace =
            (W ⟨i + 1, hi⟩ *
              partialTraceRight (P.unitaryA ⟨i + 1, hi⟩ * X *
                (P.unitaryA ⟨i + 1, hi⟩)ᴴ)).trace := by
          rw [← trace_kronecker_one_mul_sdp, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
          simp only [Matrix.mul_assoc]
        rw [hcyc2]
        by_cases hi1 : i + 1 < m
        · have hc0 : c τX = 0 := by
            have hne : (⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ : Fin m) ≠ ⟨i, him⟩ := fun heq => by
              have hval := congrArg Fin.val heq; dsimp at hval; omega
            simp [c, τX, Pi.single_eq_of_ne hne]
          rw [hsum_eval, hc0] at hle0
          simp only [hi1, ↓reduceDIte] at hle0
          simp only [W, him, hi1, ↓reduceDIte]
          linarith
        · have hi_last : i = m - 1 := by omega
          have h1eq : (⟨i + 1, hi⟩ : Fin R) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          have hc_eq : c τX =
              (P.measA.effect a *
                partialTraceRight (P.unitaryA ⟨i + 1, hi⟩ * X *
                  (P.unitaryA ⟨i + 1, hi⟩)ᴴ)).trace.re := by
            have heq : (⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ : Fin m) = ⟨i, him⟩ :=
              Fin.ext hi_last.symm
            simp only [c, heq, h1eq, τX, Pi.single_eq_same, trace_kronecker_one_mul_sdp]
          rw [hsum_eval, hc_eq] at hle0
          simp only [hi1, ↓reduceDIte] at hle0
          simp only [W, him, hi1, ↓reduceDIte]
          linarith
      have hW_psd : ∀ k : Fin R, (W k).PosSemidef := by
        have hdown : ∀ (d : ℕ) (hd : d ≤ m), (W ⟨m - d, by omega⟩).PosSemidef := by
          intro d
          induction d with
          | zero =>
            intro _; simp only [Nat.sub_zero, W, lt_irrefl, ↓reduceDIte]
            exact P.measA.posSemidef a
          | succ d ih =>
            intro hd
            have hprev := ih (Nat.le_of_succ_le hd)
            have hlt : m - (d + 1) + 1 < R := by omega
            have hstep := hW_step (m - (d + 1)) hlt
            have hsucc_eq : (⟨m - (d + 1) + 1, hlt⟩ : Fin R) = ⟨m - d, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hsucc_eq] at hstep
            have hconj : ((P.unitaryA ⟨m - d, by omega⟩)ᴴ *
                (W ⟨m - d, by omega⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
                P.unitaryA ⟨m - d, by omega⟩).PosSemidef :=
              (hprev.kronecker PosSemidef.one).conjTranspose_mul_mul_same _
            exact posSemidef_of_kronecker_one (posSemidef_sub_ge_zero hstep hconj)
        intro ⟨k, hk⟩
        have heq : (⟨k, hk⟩ : Fin R) = ⟨m - (m - k), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hdown (m - k) (by omega)
      let D : KitaevDualBob P (P.measA.effect a) :=
        { W := W
          posSemidef := hW_psd
          final_ge := fun _ => by
            simp only [W, m, show ¬ (P.rounds - 1 < R - 1) by omega, ↓reduceDIte, sub_self]
            exact PosSemidef.zero
          step_ge := hW_step }
      refine ⟨D, ?_⟩
      have htarget_herm : ∀ k, (target k).IsHermitian := fun k => by
        by_cases hk : k.1 = 0
        · simp [target, hk, (posSemidef_partialTraceRight (posSemidef_pureState v₀)).1]
        · simp [target, hk, PosSemidef.zero.1]
      have hgt : 0 < f (optB + ε, target) / α := div_pos hpos_target hα_pos
      rw [hf_decomp _ _ htarget_herm] at hgt
      have hsum_t : ∑ k : Fin m, (Y k * target k).trace.re = D.obj := by
        rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
        · simp only [target, ↓reduceIte, KitaevDualBob.obj_eq, D, hRpos, ↓reduceDIte, W, hm_pos,
            trace_kronecker_one_mul_sdp, v₀]
        · intro ⟨k, hk⟩ _ hne; simp [target, show k ≠ 0 from fun h => hne (Fin.ext h)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum_t] at hgt
      linarith

/-! ### Proposition A.3: Kitaev's Lower Bound for Coin Flipping (`main.tex:673-679`) -/

/-- General Kitaev product lower bound for any `z`-complete coin flipping protocol:
`(if d then 1 - z else z) ≤ cfAliceCheatingProb P d * cfBobCheatingProb P d`. -/
theorem kitaev_lower_bound_general {z : ℝ} (P : CFProtocol) (hP : IsCFComplete z P) (d : Bool) :
    (if d then 1 - z else z) ≤ cfAliceCheatingProb P d * cfBobCheatingProb P d := by
  have hprob : P.honestProb (some d) (some d) = if d then 1 - z else z := by
    cases d
    · exact hP.1
    · exact hP.2
  rw [← hprob]
  by_contra hlt
  push Not at hlt
  set δ := P.honestProb (some d) (some d) - cfAliceCheatingProb P d * cfBobCheatingProb P d
  have hδ : 0 < δ := by linarith
  let ε : ℝ := min 1 (δ / (2 * (cfAliceCheatingProb P d + cfBobCheatingProb P d + 2)))
  have hA_nn : 0 ≤ cfAliceCheatingProb P d := by
    have h0 := P.aliceCheatBobMarg_nonneg (CheatingAlice.honestWithPOVM P (POVM.const ())) (some d)
    exact h0.trans (aliceCheatBobMarg_le_cfAliceCheatingProb P _ d)
  have hB_nn : 0 ≤ cfBobCheatingProb P d := by
    have h0 := P.bobCheatAliceMarg_nonneg (CheatingBob.honestWithPOVM P (POVM.const ())) (some d)
    exact h0.trans (bobCheatAliceMarg_le_cfBobCheatingProb P _ d)
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε * (cfAliceCheatingProb P d + cfBobCheatingProb P d + 2) ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * (cfAliceCheatingProb P d + cfBobCheatingProb P d + 2)) :=
      min_le_right _ _
    have hden : 0 < 2 * (cfAliceCheatingProb P d + cfBobCheatingProb P d + 2) := by linarith
    have h2 := (le_div_iff₀ hden).mp h1
    linarith
  rcases exists_kitaevDualAlice_lt P (some d) ε hε_pos with ⟨D_A, hDA⟩
  rcases exists_kitaevDualBob_lt P (some d) ε hε_pos with ⟨D_B, hDB⟩
  have hsupA : sSup { p : ℝ | ∃ S : CheatingAlice P Unit, p = P.aliceCheatBobMarg S (some d) } =
      cfAliceCheatingProb P d := by
    have hne : { p : ℝ | ∃ S : CheatingAlice P Unit,
        p = P.aliceCheatBobMarg S (some d) }.Nonempty :=
      ⟨_, CheatingAlice.honestWithPOVM P (POVM.const ()), rfl⟩
    exact le_antisymm
      (csSup_le hne fun p ⟨S, hp⟩ => hp ▸ aliceCheatBobMarg_le_cfAliceCheatingProb P S d)
      (cfAliceCheatingProb_le fun S => le_csSup (cfAliceCheatingProb_bddAbove P d) ⟨S, rfl⟩)
  have hsupB : sSup { p : ℝ | ∃ S : CheatingBob P Unit, p = P.bobCheatAliceMarg S (some d) } =
      cfBobCheatingProb P d := by
    have hne : { p : ℝ | ∃ S : CheatingBob P Unit,
        p = P.bobCheatAliceMarg S (some d) }.Nonempty :=
      ⟨_, CheatingBob.honestWithPOVM P (POVM.const ()), rfl⟩
    exact le_antisymm
      (csSup_le hne fun p ⟨S, hp⟩ => hp ▸ bobCheatAliceMarg_le_cfBobCheatingProb P S d)
      (cfBobCheatingProb_le fun S => le_csSup (cfBobCheatingProb_bddAbove P d) ⟨S, rfl⟩)
  rw [hsupA] at hDA
  rw [hsupB] at hDB
  have hprod := honestProb_le_dualObj_mul P (some d) (some d) D_A D_B
  have hDA_nn : 0 ≤ D_A.obj :=
    trace_mul_posSemidef_re_nonneg_sdp (D_A.posSemidef 0) (posSemidef_pureState P.initB)
  have hDB_nn : 0 ≤ D_B.obj := by
    dsimp only [KitaevDualBob.obj_eq]
    split_ifs with hR
    · exact trace_mul_posSemidef_re_nonneg_sdp ((D_B.posSemidef ⟨0, hR⟩).kronecker PosSemidef.one)
        (posSemidef_pureState _)
    · exact trace_mul_posSemidef_re_nonneg_sdp (P.measA.posSemidef (some d))
        (posSemidef_pureState P.initA)
  have hbound : D_A.obj * D_B.obj ≤
      (cfAliceCheatingProb P d + ε) * (cfBobCheatingProb P d + ε) :=
    mul_le_mul (le_of_lt hDA) (le_of_lt hDB) hDB_nn (by linarith)
  have hexpand : (cfAliceCheatingProb P d + ε) * (cfBobCheatingProb P d + ε) ≤
      cfAliceCheatingProb P d * cfBobCheatingProb P d + δ / 2 := by
    nlinarith
  linarith

/-- Proposition A.3 (`thm:KitaevLB`, `main.tex:673-679`): Kitaev's lower bound for balanced
quantum coin flipping: `P_{A,d} * P_{B,d} ≥ 1/2` for each outcome `d ∈ {0, 1}`. -/
theorem kitaev_lower_bound (P : CFProtocol) (hP : IsBalancedCFComplete P) (d : Bool) :
    1 / 2 ≤ cfAliceCheatingProb P d * cfBobCheatingProb P d := by
  have h := kitaev_lower_bound_general P hP d
  cases d
  · simpa using h
  · simp only [↓reduceIte] at h; linarith

end Papers.arxiv_2507_04015
