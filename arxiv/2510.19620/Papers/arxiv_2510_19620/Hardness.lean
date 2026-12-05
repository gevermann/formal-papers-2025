module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Becker, Fabian Frank, "On Minimal
   Achievable Quotas in Multiwinner Voting", arXiv:2510.19620, https://arxiv.org/abs/2510.19620.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19620.VertexCoverGadget

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness and NP-Completeness of Existence Problems (Theorem 5.2)

This module formalizes Theorem 5.2 (`theorem:JR_hardness`, `arxiv_v2.tex:617-624, 1545-1630`) of
Becker and Frank (`arXiv:2510.19620`):
- `alphaJRProblem_mem_NP` and `alphaEJRPlusProblem_mem_NP`: NP membership for every `α : ℚ`.
- `theorem_jr_hardness`: for every constant rational `α ∈ (0, 1)`, `AlphaJRProblem α`,
  `AlphaEJRProblem α`, and `AlphaEJRPlusProblem α` are NP-hard via a polynomial-time reduction
  from `Cslib.Complexity.VertexCover`.
- `theorem_alphaJRProblem_npComplete` and `theorem_alphaEJRPlusProblem_npComplete`:
  NP-completeness of `AlphaJRProblem α` and `AlphaEJRPlusProblem α` for all `α ∈ (0, 1) ∩ ℚ`.
- `section5_existence_nonvacuity_witness`: unconditional non-degenerate witness for Section 5
  existence problems and the binary ILP (`IsJRILPSolution`).
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting
open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity
open scoped BigOperators

/-! ### NP membership of `AlphaJRProblem` and `AlphaEJRPlusProblem` -/

private theorem count_true_ofFn_fin {n : ℕ} (W : Finset (Fin n)) :
    (List.ofFn (fun c : Fin n ↦ decide (c ∈ W))).count true = W.card := by
  have h1 : ∀ l : List Bool,
      l.count true = (List.range l.length).countP (fun j ↦ l.getD j false) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.count_cons, List.countP_cons,
        List.countP_map]
      simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ, ih]
      cases a <;> simp [Nat.add_comm]
  rw [h1, List.length_ofFn, ← card_filter_fin_eq_countP_range]
  congr 1; ext c
  simp [List.getD_eq_getElem?_getD]

private theorem toCommittee_ofFn_fin {x : EncodedElection} (W : Finset (Fin x.numCandidates)) :
    (⟨x, List.ofFn (fun c : Fin x.numCandidates ↦ decide (c ∈ W))⟩ :
      EncodedElectionCommittee).toCommittee = W := by
  ext c
  rw [mem_toCommittee_iff]
  simp [List.getD_eq_getElem?_getD]

private theorem satisfiesAlphaEJRPlus_univ_local {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq C] (E : ApprovalElection V C) (α : ℝ) :
    E.SatisfiesAlphaEJRPlus α Finset.univ := by
  rw [ApprovalElection.satisfiesAlphaEJRPlus_iff]
  rintro ⟨c, _, _, hcW, _⟩
  exact hcW (Finset.mem_univ c)

/-- `AlphaJRProblem α ∈ NP` for every rational `α` (follows from Proposition 5.1). -/
theorem alphaJRProblem_mem_NP (α : ℚ) :
    AlphaJRProblem α ∈ NP encEncodedElection := by
  by_cases hα : 0 < α
  · let V : EncodedElection × List Bool → Bool := fun p ↦
      let y : EncodedElectionCommittee := ⟨p.1, p.2.take p.1.numCandidates⟩
      y.wellFormedBool && decide (computeAlphaJR y < α)
    refine mem_NP.mpr ⟨Polynomial.X, V, ?_, ?_⟩
    · have htake : ComputableInPolyTime
          (fun p : EncodedElection × List Bool ↦ p.2.take p.1.numCandidates)
          (encPair encEncodedElection encBits) encBits :=
        bitsTakeWithInput (snd _ _) (encEncodedElection_numCandidates_polyTime (fst _ _))
      have hy : ComputableInPolyTime
          (fun p : EncodedElection × List Bool ↦
            (⟨p.1, p.2.take p.1.numCandidates⟩ : EncodedElectionCommittee))
          (encPair encEncodedElection encBits) encEncodedElectionCommittee :=
        encEncodedElectionCommittee_mk_polyTime (fst _ _) htake
      exact bool_and' (computableInPolyTime_wellFormedCommittee.comp hy)
        (rat_lt' (computableInPolyTime_computeAlphaJR.comp hy) (const α))
    · refine IsVerifier.of_padding (fun x w _ hV ↦ ?_) (fun x hx ↦ ?_)
      · dsimp only [V] at hV
        simp only [Bool.and_eq_true, decide_eq_true_eq,
          EncodedElectionCommittee.wellFormedBool_eq_true_iff] at hV
        rcases hV with ⟨hy, hlt⟩
        rw [mem_alphaJRProblem_iff]
        refine ⟨hy.election_wf,
          (⟨x, w.take x.numCandidates⟩ : EncodedElectionCommittee).toCommittee,
          EncodedElectionCommittee.card_toCommittee _ hy, ?_⟩
        have hpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
        rw [(x.toElection hy.election_wf).satisfiesAlphaJR_iff_gt_alphaValueJRRat hpos,
          ← (computeAlphaJR_eq ⟨x, w.take x.numCandidates⟩ hy).1]
        exact_mod_cast hlt
      · rw [mem_alphaJRProblem_iff] at hx
        rcases hx with ⟨hwf, W, hWcard, hsat⟩
        let u : List Bool := List.ofFn (fun c : Fin x.numCandidates ↦ decide (c ∈ W))
        refine ⟨u, ?_, fun pad ↦ ?_⟩
        · simp only [Polynomial.eval_X, u, List.length_ofFn]
          exact length_encEncodedElection_ge_numCandidates x
        · have htake : (u ++ List.replicate pad false).take x.numCandidates = u := by
            rw [List.take_append_of_le_length (by simp [u]), List.take_of_length_le (by simp [u])]
          dsimp only [V]
          rw [htake]
          have hywf : (⟨x, u⟩ : EncodedElectionCommittee).WellFormed := by
            rw [EncodedElectionCommittee.wellFormed_iff]
            exact ⟨hwf, by simp [u], by rw [count_true_ofFn_fin, hWcard]⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq,
            EncodedElectionCommittee.wellFormedBool_eq_true_iff]
          refine ⟨hywf, ?_⟩
          have hpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
          rw [(computeAlphaJR_eq ⟨x, u⟩ hywf).1, toCommittee_ofFn_fin]
          have hlt := ((x.toElection hwf).satisfiesAlphaJR_iff_gt_alphaValueJRRat hpos).mp hsat
          exact_mod_cast hlt
  · refine mem_NP.mpr ⟨Polynomial.X, fun _ ↦ false, const false, ?_⟩
    refine IsVerifier.of_padding (fun _ _ _ h ↦ by cases h) (fun x hx ↦ ?_)
    rw [mem_alphaJRProblem_iff] at hx
    rcases hx with ⟨hwf, W, _, hsat⟩
    have hle : (α : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hα)
    exact ((x.toElection hwf).not_satisfiesAlphaJR_zero W (hsat.mono hle)).elim

/-- `AlphaEJRPlusProblem α ∈ NP` for every rational `α` (follows from Proposition 5.5). -/
theorem alphaEJRPlusProblem_mem_NP (α : ℚ) :
    AlphaEJRPlusProblem α ∈ NP encEncodedElection := by
  by_cases hα : 0 < α
  · let V : EncodedElection × List Bool → Bool := fun p ↦
      let y : EncodedElectionCommittee := ⟨p.1, p.2.take p.1.numCandidates⟩
      y.wellFormedBool && decide (computeAlphaEJRPlus y < α)
    refine mem_NP.mpr ⟨Polynomial.X, V, ?_, ?_⟩
    · have htake : ComputableInPolyTime
          (fun p : EncodedElection × List Bool ↦ p.2.take p.1.numCandidates)
          (encPair encEncodedElection encBits) encBits :=
        bitsTakeWithInput (snd _ _) (encEncodedElection_numCandidates_polyTime (fst _ _))
      have hy : ComputableInPolyTime
          (fun p : EncodedElection × List Bool ↦
            (⟨p.1, p.2.take p.1.numCandidates⟩ : EncodedElectionCommittee))
          (encPair encEncodedElection encBits) encEncodedElectionCommittee :=
        encEncodedElectionCommittee_mk_polyTime (fst _ _) htake
      exact bool_and' (computableInPolyTime_wellFormedCommittee.comp hy)
        (rat_lt' (computableInPolyTime_computeAlphaEJRPlus.comp hy) (const α))
    · refine IsVerifier.of_padding (fun x w _ hV ↦ ?_) (fun x hx ↦ ?_)
      · dsimp only [V] at hV
        simp only [Bool.and_eq_true, decide_eq_true_eq,
          EncodedElectionCommittee.wellFormedBool_eq_true_iff] at hV
        rcases hV with ⟨hy, hlt⟩
        rw [mem_alphaEJRPlusProblem_iff]
        refine ⟨hy.election_wf,
          (⟨x, w.take x.numCandidates⟩ : EncodedElectionCommittee).toCommittee,
          EncodedElectionCommittee.card_toCommittee _ hy, ?_⟩
        have hpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
        rw [(x.toElection hy.election_wf).satisfiesAlphaEJRPlus_iff_gt_alphaValueEJRPlusRat hpos,
          ← (computeAlphaEJRPlus_eq ⟨x, w.take x.numCandidates⟩ hy).1]
        exact_mod_cast hlt
      · rw [mem_alphaEJRPlusProblem_iff] at hx
        rcases hx with ⟨hwf, W, hWcard, hsat⟩
        let u : List Bool := List.ofFn (fun c : Fin x.numCandidates ↦ decide (c ∈ W))
        refine ⟨u, ?_, fun pad ↦ ?_⟩
        · simp only [Polynomial.eval_X, u, List.length_ofFn]
          exact length_encEncodedElection_ge_numCandidates x
        · have htake : (u ++ List.replicate pad false).take x.numCandidates = u := by
            rw [List.take_append_of_le_length (by simp [u]), List.take_of_length_le (by simp [u])]
          dsimp only [V]
          rw [htake]
          have hywf : (⟨x, u⟩ : EncodedElectionCommittee).WellFormed := by
            rw [EncodedElectionCommittee.wellFormed_iff]
            exact ⟨hwf, by simp [u], by rw [count_true_ofFn_fin, hWcard]⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq,
            EncodedElectionCommittee.wellFormedBool_eq_true_iff]
          refine ⟨hywf, ?_⟩
          have hpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
          rw [(computeAlphaEJRPlus_eq ⟨x, u⟩ hywf).1, toCommittee_ofFn_fin]
          have hlt :=
            ((x.toElection hwf).satisfiesAlphaEJRPlus_iff_gt_alphaValueEJRPlusRat hpos).mp hsat
          exact_mod_cast hlt
  · -- When `α ≤ 0`, `α`-EJR+ is satisfiable iff `x.WellFormed ∧ x.k = x.numCandidates`.
    refine mem_NP.mpr ⟨Polynomial.X,
      fun p ↦ p.1.wellFormedBool && decide (p.1.k = p.1.numCandidates), ?_, ?_⟩
    · exact bool_and' (computableInPolyTime_wellFormedElection.comp (fst _ _))
        (decide_eq' (encEncodedElection_k_polyTime (fst _ _))
          (unary_to_binary.comp (encEncodedElection_numCandidates_polyTime (fst _ _))))
    · refine IsVerifier.of_padding (fun x _ _ hV ↦ ?_) (fun x hx ↦ ?_)
      · simp only [Bool.and_eq_true, decide_eq_true_eq,
          EncodedElection.wellFormedBool_eq_true_iff] at hV
        rcases hV with ⟨hwf, hkm⟩
        rw [mem_alphaEJRPlusProblem_iff]
        exact ⟨hwf, Finset.univ, by simp [hkm],
          satisfiesAlphaEJRPlus_univ_local (x.toElection hwf) (α : ℝ)⟩
      · rw [mem_alphaEJRPlusProblem_iff] at hx
        rcases hx with ⟨hwf, W, hWcard, hsat⟩
        refine ⟨[], by simp, fun _ ↦ ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq,
          EncodedElection.wellFormedBool_eq_true_iff]
        refine ⟨hwf, ?_⟩
        by_contra hne
        have hlt : W.card < Fintype.card (Fin x.numCandidates) := by
          rw [hWcard, Fintype.card_fin]; have := hwf.k_le; omega
        have h0 := hsat.mono (by exact_mod_cast (not_lt.mp hα) : (α : ℝ) ≤ 0)
        exact (x.toElection hwf).not_satisfiesAlphaEJRPlus_zero_of_lt hlt h0

/-! ### Theorem 5.2: Polynomial-time reduction from `VertexCover` -/

/-- Constant YES election `(m = 1, n = 1, k = 1, A_0 = {0})`. -/
def constYesElection : EncodedElection :=
  ⟨1, [[true]], 1⟩

/-- Constant NO election for `α = a / b` with `2 ≤ a`, `a + 2 ≤ b`:
`m = b + 1`, `k = b`, `n = b + 1` voters each approving a unique candidate. -/
def constNoElection (b : ℕ) : EncodedElection :=
  ⟨b + 1, (List.range (b + 1)).map (fun i ↦ (List.range (b + 1)).map (fun j ↦ decide (j = i))), b⟩

private theorem constYesElection_mem (α : ℚ) (hα : 0 < α) :
    constYesElection ∈ AlphaJRProblem α ∧
    constYesElection ∈ AlphaEJRProblem α ∧
    constYesElection ∈ AlphaEJRPlusProblem α := by
  have hwf : constYesElection.WellFormed := by
    rw [EncodedElection.wellFormed_iff]
    refine ⟨by simp [constYesElection], by simp [constYesElection], by simp [constYesElection],
      fun b hb ↦ by
        simp only [constYesElection, List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb; rfl⟩
  have hpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hEP : (constYesElection.toElection hwf).SatisfiesAlphaEJRPlus (α : ℝ) Finset.univ :=
    satisfiesAlphaEJRPlus_univ_local _ _
  have hEJR : (constYesElection.toElection hwf).SatisfiesAlphaEJR (α : ℝ) Finset.univ :=
    (constYesElection.toElection hwf).satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus (Or.inl hpos) hEP
  have hJR : (constYesElection.toElection hwf).SatisfiesAlphaJR (α : ℝ) Finset.univ :=
    (constYesElection.toElection hwf).satisfiesAlphaJR_of_satisfiesAlphaEJR hEJR
  have hcard_yes : (Finset.univ : Finset (Fin constYesElection.numCandidates)).card =
      constYesElection.k := by
    rw [Finset.card_univ, Fintype.card_fin]; rfl
  exact ⟨(mem_alphaJRProblem_iff _ _).mpr ⟨hwf, Finset.univ, hcard_yes, hJR⟩,
    (mem_alphaEJRProblem_iff _ _).mpr ⟨hwf, Finset.univ, hcard_yes, hEJR⟩,
    (mem_alphaEJRPlusProblem_iff _ _).mpr ⟨hwf, Finset.univ, hcard_yes, hEP⟩⟩

private theorem constNoElection_not_mem (α : ℚ) (a b : ℕ) (ha : 2 ≤ a) (hab : a + 2 ≤ b)
    (hαeq : (α : ℝ) = (a : ℝ) / (b : ℝ)) :
    constNoElection b ∉ AlphaJRProblem α ∧
    constNoElection b ∉ AlphaEJRProblem α ∧
    constNoElection b ∉ AlphaEJRPlusProblem α := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hαpos : (0 : ℝ) < (α : ℝ) := by rw [hαeq]; exact div_pos ha_pos hb_pos
  have hnotJR : constNoElection b ∉ AlphaJRProblem α := by
    rw [mem_alphaJRProblem_iff]
    rintro ⟨hwf, W, hWcard, hsat⟩
    have hlt : W.card < Fintype.card (Fin (constNoElection b).numCandidates) := by
      rw [Fintype.card_fin]
      change W.card = b at hWcard
      change W.card < b + 1
      omega
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hv₀_lt : c₀.val < (constNoElection b).ballots.length := by
      simpa [constNoElection] using c₀.isLt
    let v₀ : Fin (constNoElection b).ballots.length := ⟨c₀.val, hv₀_lt⟩
    have hA_eq : ((constNoElection b).toElection hwf).approvals v₀ = {c₀} := by
      ext c
      rw [mem_toElection_approvals_iff]
      have hbal : (constNoElection b).ballots =
          (List.range (b + 1)).map (fun i ↦
            (List.range (b + 1)).map (fun j ↦ decide (j = i))) := rfl
      have hv0_val : v₀.val = c₀.val := rfl
      have hc₀_lt : c₀.val < b + 1 := c₀.isLt
      have hc_lt : c.val < b + 1 := c.isLt
      rw [hv0_val, hbal, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hc₀_lt, Option.map_some, Option.getD_some,
        List.getElem?_map, List.getElem?_range hc_lt, Option.map_some, Option.getD_some]
      simp [Fin.ext_iff]
    have hdisj : ((constNoElection b).toElection hwf).approvals v₀ ∩ W = ∅ := by
      rw [hA_eq]; ext c
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; exact hc₀
    have hcoh : ((constNoElection b).toElection hwf).IsAlphaCohesive (α : ℝ) 1 {v₀} := by
      rw [ApprovalElection.isAlphaCohesive_iff]
      refine ⟨le_rfl, by rw [(constNoElection b).toElection_size hwf]; change 1 ≤ b; omega, ?_, ?_⟩
      · simp only [Finset.card_singleton, Nat.cast_one, mul_one,
          EncodedElection.toElection_size, Fintype.card_fin]
        rw [hαeq]
        have hlen : ((constNoElection b).ballots.length : ℝ) = (b : ℝ) + 1 := by
          simp [constNoElection]
        have hk : ((constNoElection b).k : ℝ) = (b : ℝ) := rfl
        rw [hlen, hk]
        have hprod : (a : ℝ) * ((b : ℝ) + 1) ≤ (b : ℝ) * (b : ℝ) := by
          have : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hab
          nlinarith
        rw [div_mul_div_comm, div_le_one (mul_pos hb_pos hb_pos)]
        exact hprod
      · refine Finset.card_pos.mpr ⟨c₀, ?_⟩
        rw [((constNoElection b).toElection hwf).mem_commonApprovals_iff]
        intro v hv; rw [Finset.mem_singleton.mp hv, hA_eq]; exact Finset.mem_singleton_self _
    rw [ApprovalElection.satisfiesAlphaJR_iff] at hsat
    obtain ⟨v, hv, hge⟩ := hsat {v₀} hcoh
    rw [Finset.mem_singleton.mp hv, hdisj, Finset.card_empty] at hge
    omega
  refine ⟨hnotJR, fun h ↦ hnotJR ?_, fun h ↦ hnotJR ?_⟩
  · rw [mem_alphaEJRProblem_iff] at h
    rcases h with ⟨hwf, W, hWcard, hsat⟩
    exact (mem_alphaJRProblem_iff _ _).mpr
      ⟨hwf, W, hWcard,
        ((constNoElection b).toElection hwf).satisfiesAlphaJR_of_satisfiesAlphaEJR hsat⟩
  · rw [mem_alphaEJRPlusProblem_iff] at h
    rcases h with ⟨hwf, W, hWcard, hsat⟩
    have hEJR := ((constNoElection b).toElection hwf).satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus
      (Or.inl hαpos) hsat
    exact (mem_alphaJRProblem_iff _ _).mpr
      ⟨hwf, W, hWcard,
        ((constNoElection b).toElection hwf).satisfiesAlphaJR_of_satisfiesAlphaEJR hEJR⟩

/-- Polynomial-time reduction from `VertexCover` to `Alpha{JR,EJR,EJRPlus}Problem α`
for fixed rational `α ∈ (0, 1)` (Theorem 5.2, `arxiv_v2.tex:617-624, 1545-1630`). -/
def vcToElection (α : ℚ) (x : VertexCoverInstance) : EncodedElection :=
  let a := 2 * α.num.toNat
  let b := 2 * α.den
  let V := x.graph.distinctVertices
  let p := V.length
  let E_edges := (VertexCover.declaredEdges x.graph).filter (fun e ↦ decide (e.1 ≠ e.2))
  if decide (x.k = 0) then
    if E_edges.isEmpty then constYesElection else constNoElection b
  else if decide (p < x.k) then
    constNoElection b
  else
    vcMainGadget a b x.graph (min p x.k)

private theorem computableInPolyTime_vcToElection (α : ℚ) :
    ComputableInPolyTime (vcToElection α) encVertexCoverInstance encEncodedElection := by
  unfold vcToElection
  set a := 2 * α.num.toNat
  set b := 2 * α.den
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph)
      encVertexCoverInstance encGraph := encVertexCoverInstance_graph_polyTime id'
  have hK : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.k)
      encVertexCoverInstance encNat := encVertexCoverInstance_k_polyTime id'
  have hV : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices)
      encVertexCoverInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hP : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := (length_list encNat).comp hV
  have hE : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (VertexCover.declaredEdges x.graph).filter (fun e ↦ decide (e.1 ≠ e.2)))
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
    refine (filter (test := fun e : ℕ × ℕ ↦ decide (e.1 ≠ e.2)) ?_).comp
      (VertexCover.computableInPolyTime_declaredEdges.comp hG)
    exact decide_not (decide_eq' (fst encNat encNat) (snd encNat encNat))
  have hMain : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        vcMainGadget a b x.graph (min x.graph.distinctVertices.length x.k))
      encVertexCoverInstance encEncodedElection :=
    computableInPolyTime_vcMainGadget a b
  refine ite' (decide_eq' hK (const 0))
    (ite' ((listIsEmpty' (encPair encNat encNat)).comp hE) (const constYesElection)
      (const (constNoElection b)))
    (ite' (binary_lt' (unary_to_binary.comp hP) hK) (const (constNoElection b)) hMain)

/-- Theorem 5.2 (`theorem:JR_hardness`, `arxiv_v2.tex:617-624, 1545-1630`):
for every constant rational `α ∈ (0, 1)`, `AlphaJRProblem α`, `AlphaEJRProblem α`, and
`AlphaEJRPlusProblem α` are all NP-hard. -/
theorem theorem_jr_hardness (α : ℚ) (hα0 : 0 < α) (hα1 : α < 1) :
    NPHard encEncodedElection (AlphaJRProblem α) ∧
    NPHard encEncodedElection (AlphaEJRProblem α) ∧
    NPHard encEncodedElection (AlphaEJRPlusProblem α) := by
  have ha : 2 ≤ 2 * α.num.toNat := by
    have := Rat.num_pos.mpr hα0; omega
  have hab : 2 * α.num.toNat + 2 ≤ 2 * α.den := by
    have hlt : α.num < (α.den : ℤ) := by
      have hq : (α.num : ℚ) / (α.den : ℚ) < 1 := by rwa [Rat.num_div_den]
      have hden : (0 : ℚ) < (α.den : ℚ) := Nat.cast_pos.mpr α.den_pos
      exact_mod_cast (div_lt_one hden).mp hq
    omega
  have hαeq : (α : ℝ) = ((2 * α.num.toNat : ℕ) : ℝ) / ((2 * α.den : ℕ) : ℝ) := by
    have hnum : (α.num.toNat : ℤ) = α.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hα0))
    have hq : α = (α.num.toNat : ℚ) / (α.den : ℚ) := by
      calc α = (α.num : ℚ) / (α.den : ℚ) := (Rat.num_div_den α).symm
        _ = (α.num.toNat : ℚ) / (α.den : ℚ) := by rw [← hnum]; rfl
    have hr : (α : ℝ) = (α.num.toNat : ℝ) / (α.den : ℝ) := by
      have h' : (α : ℝ) = ((α.num.toNat : ℚ) / (α.den : ℚ) : ℝ) := by exact_mod_cast hq
      simpa using h'
    rw [hr]
    have hden_ne : (α.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt α.den_pos)
    push_cast; field_simp [hden_ne]
  have hmem_iff : ∀ x : VertexCoverInstance,
      (x ∈ VertexCover ↔ vcToElection α x ∈ AlphaJRProblem α) ∧
      (x ∈ VertexCover ↔ vcToElection α x ∈ AlphaEJRProblem α) ∧
      (x ∈ VertexCover ↔ vcToElection α x ∈ AlphaEJRPlusProblem α) := by
    intro x
    unfold vcToElection; dsimp only
    set E_edges := (VertexCover.declaredEdges x.graph).filter (fun e ↦ decide (e.1 ≠ e.2))
    by_cases hk0 : x.k = 0
    · simp only [hk0, ↓reduceIte, decide_true]
      by_cases hemp : E_edges.isEmpty = true
      · simp only [hemp, ↓reduceIte]
        have hvc : x ∈ VertexCover := by
          rw [mem_VertexCover_iff]
          refine ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun u hu v hv hadj ↦ ?_,
            by simp [hk0]⟩
          rw [Graph.toSimpleGraph_adj] at hadj
          rcases hadj with ⟨hne, he | he⟩
          · have hm : (u, v) ∈ E_edges :=
              List.mem_filter.mpr ⟨VertexCover.mem_declaredEdges.mpr ⟨he, hu, hv⟩,
                by simpa using hne⟩
            rw [List.isEmpty_iff] at hemp; rw [hemp] at hm; cases hm
          · have hm : (v, u) ∈ E_edges :=
              List.mem_filter.mpr ⟨VertexCover.mem_declaredEdges.mpr ⟨he, hv, hu⟩,
                by simpa using hne.symm⟩
            rw [List.isEmpty_iff] at hemp; rw [hemp] at hm; cases hm
        have hyes := constYesElection_mem α hα0
        exact ⟨⟨fun _ ↦ hyes.1, fun _ ↦ hvc⟩, ⟨fun _ ↦ hyes.2.1, fun _ ↦ hvc⟩,
          ⟨fun _ ↦ hyes.2.2, fun _ ↦ hvc⟩⟩
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        have hnotvc : x ∉ VertexCover := by
          rw [mem_VertexCover_iff]
          rintro ⟨S, _, hcov, hcard⟩
          rw [hk0, Finset.card_eq_zero] at hcard; subst hcard
          obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil E_edges
            (fun h ↦ hemp (List.isEmpty_iff.mpr h))
          have hf := List.mem_filter.mp he
          have hd := VertexCover.mem_declaredEdges.mp hf.1
          have hne_e : e.1 ≠ e.2 := by simpa using hf.2
          rcases hcov e.1 hd.2.1 e.2 hd.2.2 (Graph.toSimpleGraph_adj.mpr ⟨hne_e, Or.inl hd.1⟩)
            with h | h <;> exact Finset.notMem_empty _ h
        have hno := constNoElection_not_mem α _ _ ha hab hαeq
        exact ⟨⟨fun h ↦ (hnotvc h).elim, fun h ↦ (hno.1 h).elim⟩,
          ⟨fun h ↦ (hnotvc h).elim, fun h ↦ (hno.2.1 h).elim⟩,
          ⟨fun h ↦ (hnotvc h).elim, fun h ↦ (hno.2.2 h).elim⟩⟩
    · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hpk : x.graph.distinctVertices.length < x.k
      · simp only [hpk, decide_true, ↓reduceIte]
        have hnotvc : x ∉ VertexCover := by
          rw [mem_VertexCover_iff_exists_card_le, ← Graph.length_distinctVertices]; omega
        have hno := constNoElection_not_mem α _ _ ha hab hαeq
        exact ⟨⟨fun h ↦ (hnotvc h).elim, fun h ↦ (hno.1 h).elim⟩,
          ⟨fun h ↦ (hnotvc h).elim, fun h ↦ (hno.2.1 h).elim⟩,
          ⟨fun h ↦ (hnotvc h).elim, fun h ↦ (hno.2.2 h).elim⟩⟩
      · simp only [hpk, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hr1 : 1 ≤ x.k := by omega
        have hrp : x.k ≤ x.graph.distinctVertices.length := by omega
        rw [Nat.min_eq_right hrp]
        rcases vcMainGadget_equivalence α (2 * α.num.toNat) (2 * α.den) x.graph x.k
          ha hab hαeq hr1 hrp with ⟨hJR_eq, hEJR_eq, hEP_eq⟩
        have hwf := vcMainGadget_wellFormed (2 * α.num.toNat) (2 * α.den) x.graph x.k
          ha hab hr1 hrp
        have hJR_EJR : vcMainGadget (2 * α.num.toNat) (2 * α.den) x.graph x.k ∈ AlphaJRProblem α ↔
            vcMainGadget (2 * α.num.toNat) (2 * α.den) x.graph x.k ∈ AlphaEJRProblem α := by
          rw [mem_alphaJRProblem_iff, mem_alphaEJRProblem_iff]
          exact ⟨fun ⟨_, W, hW, hs⟩ ↦ ⟨hwf, W, hW, (hEJR_eq W).mp hs⟩,
            fun ⟨_, W, hW, hs⟩ ↦ ⟨hwf, W, hW, (hEJR_eq W).mpr hs⟩⟩
        have hJR_EP : vcMainGadget (2 * α.num.toNat) (2 * α.den) x.graph x.k ∈ AlphaJRProblem α ↔
            vcMainGadget (2 * α.num.toNat) (2 * α.den) x.graph x.k ∈ AlphaEJRPlusProblem α := by
          rw [mem_alphaJRProblem_iff, mem_alphaEJRPlusProblem_iff]
          exact ⟨fun ⟨_, W, hW, hs⟩ ↦ ⟨hwf, W, hW, (hEP_eq W).mp hs⟩,
            fun ⟨_, W, hW, hs⟩ ↦ ⟨hwf, W, hW, (hEP_eq W).mpr hs⟩⟩
        have hvc_eq : x ∈ VertexCover ↔ (⟨x.graph, x.k⟩ : VertexCoverInstance) ∈ VertexCover := by
          cases x; rfl
        rw [hvc_eq]
        exact ⟨hJR_eq, hJR_eq.trans hJR_EJR, hJR_eq.trans hJR_EP⟩
  have hcomp := computableInPolyTime_vcToElection α
  exact ⟨VertexCover_npHard.trans
      (polyTimeReducible_iff_manyOneReducibleBy.mpr ⟨vcToElection α, hcomp,
        fun x ↦ (hmem_iff x).1⟩),
    VertexCover_npHard.trans
      (polyTimeReducible_iff_manyOneReducibleBy.mpr ⟨vcToElection α, hcomp,
        fun x ↦ (hmem_iff x).2.1⟩),
    VertexCover_npHard.trans
      (polyTimeReducible_iff_manyOneReducibleBy.mpr ⟨vcToElection α, hcomp,
        fun x ↦ (hmem_iff x).2.2⟩)⟩

/-- Corollary of Theorem 5.2 and Proposition 5.1 (`arxiv_v2.tex:621`):
`AlphaJRProblem α` is NP-complete for every constant rational `α ∈ (0, 1)`. -/
theorem theorem_alphaJRProblem_npComplete (α : ℚ) (hα0 : 0 < α) (hα1 : α < 1) :
    NPComplete encEncodedElection (AlphaJRProblem α) :=
  ⟨alphaJRProblem_mem_NP α, (theorem_jr_hardness α hα0 hα1).1⟩

/-- Corollary of Theorem 5.2 and Proposition 5.5 (`arxiv_v2.tex:621`):
`AlphaEJRPlusProblem α` is NP-complete for every constant rational `α ∈ (0, 1)`. -/
theorem theorem_alphaEJRPlusProblem_npComplete (α : ℚ) (hα0 : 0 < α) (hα1 : α < 1) :
    NPComplete encEncodedElection (AlphaEJRPlusProblem α) :=
  ⟨alphaEJRPlusProblem_mem_NP α, (theorem_jr_hardness α hα0 hα1).2.2⟩

/-! ### Non-degenerate joint-hypothesis witness for Section 5 existence problems and ILP -/

/-- Unconditional non-degenerate witness (`m = 3, n = 3, k = 2`) showing `AlphaJRProblem`,
`AlphaEJRProblem`, `AlphaEJRPlusProblem`, and `IsJRILPSolution` are simultaneously inhabited by
nontrivial multi-voter, multi-candidate instances. -/
theorem section5_existence_nonvacuity_witness :
    let x : EncodedElection :=
      ⟨3, [[true, true, false], [false, true, true], [true, false, true]], 2⟩
    ∃ hx : x.WellFormed,
      x ∈ AlphaJRProblem (3 / 4) ∧
      x ∈ AlphaEJRProblem (3 / 4) ∧
      x ∈ AlphaEJRPlusProblem (3 / 4) ∧
      ∃ (xv : Fin 3 → ℤ) (yv : Fin 3 → ℤ),
        IsJRILPSolution (x.toElection hx) (3 / 4 : ℝ) xv yv := by
  let x : EncodedElection :=
    ⟨3, [[true, true, false], [false, true, true], [true, false, true]], 2⟩
  have hx : x.WellFormed := by
    rw [EncodedElection.wellFormed_iff]
    refine ⟨by simp [x], by simp [x], by simp [x], fun b hb ↦ ?_⟩
    simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> rfl
  let W : Finset (Fin 3) := {0, 1}
  have hWcard : W.card = 2 := by decide
  have hsatEP : (x.toElection hx).SatisfiesAlphaEJRPlus (3 / 4 : ℝ) W := by
    rw [ApprovalElection.satisfiesAlphaEJRPlus_iff]
    rintro ⟨c, S, ℓ, hcW, hℓ1, hℓ2, hScard, hcS, hSlt⟩
    have hc2 : c = 2 := by fin_cases c <;> first | rfl | simp [W] at hcW
    subst hc2
    have hcov0 : ((x.toElection hx).approvals 0 ∩ W).card = 2 := by
      have : (x.toElection hx).approvals 0 ∩ W = {0, 1} := by
        ext j; rw [Finset.mem_inter, mem_toElection_approvals_iff]; fin_cases j <;> simp [W, x]
      rw [this]; decide
    have hcov1 : ((x.toElection hx).approvals 1 ∩ W).card = 1 := by
      have : (x.toElection hx).approvals 1 ∩ W = {1} := by
        ext j; rw [Finset.mem_inter, mem_toElection_approvals_iff]; fin_cases j <;> simp [W, x]
      rw [this]; decide
    have hcov2 : ((x.toElection hx).approvals 2 ∩ W).card = 1 := by
      have : (x.toElection hx).approvals 2 ∩ W = {0} := by
        ext j; rw [Finset.mem_inter, mem_toElection_approvals_iff]; fin_cases j <;> simp [W, x]
      rw [this]; decide
    have hEsize : (x.toElection hx).size = 2 := x.toElection_size hx
    have hblen : (x.ballots.length : ℝ) = 3 := by norm_num [x]
    rw [hEsize] at hℓ2
    rw [hEsize, Fintype.card_fin, hblen] at hScard
    have hsub : S ⊆ (x.toElection hx).activeSupporters W ℓ 2 := fun v hv ↦
      (x.toElection hx).mem_activeSupporters_iff.mpr
        ⟨((x.toElection hx).mem_commonApprovals_iff.mp hcS) v hv, hSlt v hv⟩
    have hle_S : (S.card : ℝ) ≤ (((x.toElection hx).activeSupporters W ℓ 2).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    interval_cases ℓ
    · have hemp : (x.toElection hx).activeSupporters W 1 2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hlt := ((x.toElection hx).mem_activeSupporters_iff.mp hv).2
        fin_cases v
        · change ((x.toElection hx).approvals 0 ∩ W).card < 1 at hlt; omega
        · change ((x.toElection hx).approvals 1 ∩ W).card < 1 at hlt; omega
        · change ((x.toElection hx).approvals 2 ∩ W).card < 1 at hlt; omega
      rw [hemp, Finset.card_empty, Nat.cast_zero] at hle_S
      norm_num at hScard; linarith
    · have hle_2 : ((x.toElection hx).activeSupporters W 2 2).card ≤ 2 := by
        have hsub2 : (x.toElection hx).activeSupporters W 2 2 ⊆ {1, 2} := by
          intro v hv
          have hlt := ((x.toElection hx).mem_activeSupporters_iff.mp hv).2
          fin_cases v
          · change ((x.toElection hx).approvals 0 ∩ W).card < 2 at hlt; omega
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
        exact (Finset.card_le_card hsub2).trans (by decide)
      have hle_2r : (((x.toElection hx).activeSupporters W 2 2).card : ℝ) ≤ 2 := by
        exact_mod_cast hle_2
      norm_num at hScard; linarith
  have hsatEJR : (x.toElection hx).SatisfiesAlphaEJR (3 / 4 : ℝ) W :=
    (x.toElection hx).satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus (Or.inl (by norm_num)) hsatEP
  have hsatJR : (x.toElection hx).SatisfiesAlphaJR (3 / 4 : ℝ) W :=
    (x.toElection hx).satisfiesAlphaJR_of_satisfiesAlphaEJR hsatEJR
  have hWcard' : W.card = (x.toElection hx).size := by rw [x.toElection_size hx]; exact hWcard
  have hILP : ∃ (xv : Fin 3 → ℤ) (yv : Fin 3 → ℤ),
      IsJRILPSolution (x.toElection hx) (3 / 4 : ℝ) xv yv :=
    (theorem_ilp_correctness (x.toElection hx) (3 / 4 : ℝ)).mpr ⟨W, hWcard', hsatJR⟩
  exact ⟨hx, (mem_alphaJRProblem_iff _ _).mpr ⟨hx, W, hWcard, by simpa using hsatJR⟩,
    (mem_alphaEJRProblem_iff _ _).mpr ⟨hx, W, hWcard, by simpa using hsatEJR⟩,
    (mem_alphaEJRPlusProblem_iff _ _).mpr ⟨hx, W, hWcard, by simpa using hsatEP⟩, hILP⟩

end Papers.arxiv_2510_19620
