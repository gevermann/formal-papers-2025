module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Venkatesan Guruswami,
   Xuandi Ren, "PCP-free APX-Hardness of Nearest Codeword and Minimum Distance",
   arXiv:2503.11131, https://arxiv.org/abs/2503.11131. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11131.BaseMDPPolyTime
public import Papers.arxiv_2503_11131.QuadEqHardness
public import Papers.arxiv_2503_11131.TensorPolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PCP-free APX-Hardness and Quasi-NP-Hardness of MDP, NCP, and RNC (`arXiv:2503.11131`)

This module combines the CircuitSAT-to-quadratic-equations reduction (`QuadEqHardness`), the
`ε`-balanced code rank-1 testing base reduction (`BaseMDPReduction`, `BaseMDPPolyTime`), and
executable Kronecker tensoring + distinguished-coordinate MDP-to-NCP Karp reduction
(`TensorPolyTime`) to establish all main hardness theorems of `arXiv:2503.11131`:

## Main results

- **Proposition `dist:mdp` (`main.tex:373-381`, Appendix B)**:
  - `distGapMDP_npHard`: NP-hardness of `DistGapMDP F c` for every finite field `F` and `c > 1`.
  - `distQuasiGapMDP_quasiNPHard`: Quasi-NP-hardness of `DistQuasiGapMDP F ε` for every `ε > 0`.
- **Theorem `thm:mdp` (`main.tex:125-136`, Section 4)**:
  - `gapMDP_npHard`: NP-hardness of `GapMDP F c` for every finite field `F` and `c > 1`.
  - `quasiGapMDP_quasiNPHard`: Quasi-NP-hardness of `QuasiGapMDP F ε` for every `ε > 0`.
  - `not_exists_polyTime_approxMDP_of_P_ne_NP`,
    `not_exists_polyTime_quasiApproxMDP_of_NP_not_subset_QP`: direct inapproximability corollaries
    ruling out polynomial-time `ApproximatesMDP` algorithms under `P ≠ NP` and `NP ⊈ QP`.
- **Theorem `thm:ncp` (`main.tex:138-145`, Section 5)**:
  - `gapNCP_npHard`: NP-hardness of `GapNCP F c` for every finite field `F` and `c > 1`.
  - `quasiGapNCP_quasiNPHard`: Quasi-NP-hardness of `QuasiGapNCP F ε` for every `ε > 0`.
  - `not_exists_polyTime_approxNCP_of_P_ne_NP`,
    `not_exists_polyTime_quasiApproxNCP_of_NP_not_subset_QP`: direct inapproximability corollaries
    ruling out polynomial-time `ApproximatesNCP` algorithms under `P ≠ NP` and `NP ⊈ QP`.
- **Remark 14 (`main.tex:403-410`)**:
  - `gapRNC_base_npHard`: NP-hardness of `GapRNC F ρ (baseGapFactor F)` for every `ρ > 1`.
  - `exactRNC_npHard`: NP-hardness of exact `RNC^(1 + ε)` (`GapRNC F (1 + ε) 1`) for every `ε > 0`.
-/

public section

namespace Papers.arxiv_2503_11131

open Cslib.Complexity Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime

/-! ### Private encoding helpers and tensoring lemmas -/

private theorem computableInPolyTime_ncpInstance_dim {F : Type} [Finite F] :
    ComputableInPolyTime (NCPInstance.dim (F := F)) (encNCPInstance F) encUnary :=
  (fst encUnary (encPair (encList (encFinite F)) (encList (encList (encFinite F))))).comp
    (of_eq (f := fun n : NCPInstance F => (n.dim, (n.shift, n.basis)))
      fun n => (encNCPInstance_apply n).symm)

private theorem computableInPolyTime_gapNCPInstance_ncp {F : Type} [Finite F] :
    ComputableInPolyTime (GapNCPInstance.ncp (F := F)) (encGapNCP F) (encNCPInstance F) :=
  (fst (encNCPInstance F) encNat).comp
    (of_eq (f := fun g : GapNCPInstance F => (g.ncp, g.threshold))
      fun g => (encGapNCP_apply g).symm)

private theorem computableInPolyTime_gapNCPInstance_threshold {F : Type} [Finite F] :
    ComputableInPolyTime (GapNCPInstance.threshold (F := F)) (encGapNCP F) encNat :=
  (snd (encNCPInstance F) encNat).comp
    (of_eq (f := fun g : GapNCPInstance F => (g.ncp, g.threshold))
      fun g => (encGapNCP_apply g).symm)

private theorem basis_length_le_dim {F : Type} [Field F] {V : MDPInstance F}
    (hV : V.IsWellFormed) : V.basis.length ≤ V.dim := by
  have hli := ((MDPInstance.isWellFormed_iff V).1 hV).2
  have hcard := hli.fintype_card_le_finrank
  simpa [Fintype.card_fin, Module.finrank_fin_fun] using hcard

private theorem basis_length_pos_of_nontrivial {F : Type} [Field F] {V : MDPInstance F}
    (hV : V.IsNontrivial) : 1 ≤ V.basis.length := by
  rw [MDPInstance.isNontrivial_iff] at hV
  by_contra h0
  have hlen0 : V.basis.length = 0 := by omega
  apply hV.2
  rw [MDPInstance.toSubspace_eq, Submodule.span_eq_bot]
  rintro _ ⟨i, rfl⟩
  exact absurd i.isLt (by omega)

private theorem tensorPowMDP_nontrivial {F : Type} [Field F] {V : MDPInstance F}
    (hV : V.IsNontrivial) (t : ℕ) : (tensorPowMDP V t).IsNontrivial := by
  have hwf := (MDPInstance.isNontrivial_iff V).1 hV
  obtain ⟨_, hblen, hwf_t, _⟩ := tensorPowMDP_spec hwf.1 t
  rw [MDPInstance.isNontrivial_iff]
  refine ⟨hwf_t, (Submodule.ne_bot_iff _).2 ?_⟩
  have hpos : 0 < (tensorPowMDP V t).basis.length := by
    rw [hblen]
    exact pow_pos (basis_length_pos_of_nontrivial hV) t
  refine ⟨(tensorPowMDP V t).basisVec ⟨0, hpos⟩,
    by rw [MDPInstance.toSubspace_eq]; exact Submodule.subset_span ⟨⟨0, hpos⟩, rfl⟩,
    ((MDPInstance.isWellFormed_iff _).1 hwf_t).2.ne_zero ⟨0, hpos⟩⟩

private theorem hammingMinDist_eq_sInf_hammingNorm {F : Type} [Field F] [DecidableEq F]
    {n : ℕ} {S : Submodule F (Fin n → F)} (hne : S ≠ ⊥) :
    Set.hammingMinDist (S : Set (Fin n → F)) =
      sInf {k : ℕ | ∃ x ∈ S, x ≠ 0 ∧ hammingNorm x = k} := by
  have hne_set : {k : ℕ | ∃ x ∈ S, x ≠ 0 ∧ hammingNorm x = k}.Nonempty := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
    exact ⟨hammingNorm x, x, hx, hx0, rfl⟩
  apply le_antisymm
  · exact le_csInf hne_set (by
      rintro k ⟨x, hx, hx0, rfl⟩
      exact Set.hammingMinDist_le_hammingNorm S.zero_mem hx hx0)
  · exact (Set.le_hammingMinDist_iff_hammingNorm (E := S.toAddSubgroup)
      (fun h => hne (Submodule.toAddSubgroup_injective h))).2 fun x hx hx0 =>
      Nat.sInf_le ⟨x, hx, hx0, rfl⟩

/-- Constant-factor gap amplification via `t`-fold tensoring on `DistGapMDP`. -/
private theorem tensorPowGap_mapsTo {F : Type} [Field F] [DecidableEq F]
    {γ₀ c : ℝ} (hγ₀ : 1 ≤ γ₀) (hc : 1 ≤ c) {t : ℕ} (ht : 1 ≤ t) (hpow : c ≤ γ₀ ^ t) :
    Set.MapsTo
      (fun g : GapMDPInstance F => GapMDPInstance.mk (tensorPowMDP g.mdp t) (g.threshold ^ t))
      (DistGapMDP F γ₀ hγ₀).yes (DistGapMDP F c hc).yes ∧
    Set.MapsTo
      (fun g : GapMDPInstance F => GapMDPInstance.mk (tensorPowMDP g.mdp t) (g.threshold ^ t))
      (DistGapMDP F γ₀ hγ₀).no (DistGapMDP F c hc).no := by
  constructor
  · intro g hg
    rw [distGapMDP_eq, mem_distGapMDPWithFactor_yes] at hg ⊢
    obtain ⟨hnt, hpos, v, hv_mem, hv0, hv_le, hv_last⟩ := hg
    have hwf := ((MDPInstance.isNontrivial_iff _).1 hnt).1
    obtain ⟨hpos_t, y, hy_mem, hy0, hy_le, hy_last⟩ :=
      tensorPowMDP_yes_distinguished hwf hpos hv_mem hv0 hv_le hv_last t
    exact ⟨tensorPowMDP_nontrivial hnt t, hpos_t, y, hy_mem, hy0, hy_le, hy_last⟩
  · intro g hg
    rw [distGapMDP_eq, mem_distGapMDPWithFactor_no] at hg ⊢
    obtain ⟨hnt, hpos, hno⟩ := hg
    have hwf := ((MDPInstance.isNontrivial_iff _).1 hnt).1
    have hne_bot := ((MDPInstance.isNontrivial_iff _).1 hnt).2
    obtain ⟨hdim_t, _, _, _⟩ := tensorPowMDP_spec hwf t
    have hpos_t : 0 < (tensorPowMDP g.mdp t).dim := hdim_t ▸ pow_pos hpos t
    refine ⟨tensorPowMDP_nontrivial hnt t, hpos_t, fun y hy hy0 => ?_⟩
    -- Obtain minimum distance lower bound on `g.mdp.toSubspace`
    have hd_gt : γ₀ * (g.threshold : ℝ) <
        (Set.hammingMinDist (g.mdp.toSubspace : Set (Fin g.mdp.dim → F)) : ℝ) := by
      have hne_set : {k : ℕ | ∃ x ∈ g.mdp.toSubspace, x ≠ 0 ∧ hammingNorm x = k}.Nonempty := by
        obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne_bot
        exact ⟨hammingNorm x, x, hx, hx0, rfl⟩
      obtain ⟨x, hx, hx0, hx_eq⟩ := Nat.sInf_mem hne_set
      rw [hammingMinDist_eq_sInf_hammingNorm hne_bot, ← hx_eq]
      exact hno x hx hx0
    have hpow_lt : (γ₀ * (g.threshold : ℝ)) ^ t <
        ((Set.hammingMinDist (g.mdp.toSubspace : Set (Fin g.mdp.dim → F)) : ℝ)) ^ t :=
      pow_lt_pow_left₀ hd_gt (by positivity) (by omega)
    have hmin_t := tensorPowMDP_hammingMinDist hwf t
    have hy_ge : Set.hammingMinDist ((tensorPowMDP g.mdp t).toSubspace :
          Set (Fin (tensorPowMDP g.mdp t).dim → F)) ≤ hammingNorm y :=
      Set.hammingMinDist_le_hammingNorm (tensorPowMDP g.mdp t).toSubspace.zero_mem hy hy0
    have hy_geR : ((Set.hammingMinDist (g.mdp.toSubspace : Set (Fin g.mdp.dim → F)) : ℝ)) ^ t ≤
        (hammingNorm y : ℝ) := by
      have h1 : (Set.hammingMinDist (g.mdp.toSubspace : Set (Fin g.mdp.dim → F))) ^ t ≤
          hammingNorm y := hmin_t ▸ hy_ge
      exact_mod_cast h1
    have hct : c * ((g.threshold ^ t : ℕ) : ℝ) ≤ (γ₀ * (g.threshold : ℝ)) ^ t := by
      rw [Nat.cast_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right hpow (pow_nonneg (Nat.cast_nonneg _) t)
    linarith

/-! ### Constant-factor NP-hardness of DistGapMDP, GapMDP, and GapNCP -/

/-- **Proposition `dist:mdp` (constant-factor part)** (`main.tex:373-381`, Appendix B):
for every finite field `F` and every constant `c > 1`, `DistGapMDP F c` is NP-hard. -/
theorem distGapMDP_npHard (F : Type) [Field F] [Finite F] [DecidableEq F]
    {c : ℝ} (hc : 1 < c) :
    PromiseProblem.NPHard (encGapMDP F) (DistGapMDP F c hc.le) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hbase_red := polyTimeReducible_distHomQuadEq_baseDistGapMDP F
  have hbase_hard : PromiseProblem.NPHard (encGapMDP F)
      (DistGapMDP F (baseGapFactor F) (one_lt_baseGapFactor F).le) :=
    (distHomQuadEq_npHard F).trans hbase_red
  set δ : ℝ := 2 / (3 * (Fintype.card F : ℝ) + 1)
  have hδ_pos : 0 < δ := by
    have hq : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    exact div_pos (by norm_num) (by linarith)
  set t : ℕ := Nat.ceil (c / δ) + 1
  have ht1 : 1 ≤ t := Nat.le_add_left 1 _
  have hpow : c ≤ (baseGapFactor F) ^ t := by
    have hbern := one_add_mul_le_pow (a := δ) (by linarith) t
    have hceil : c / δ ≤ (t : ℝ) := by
      have h1 : c / δ ≤ (Nat.ceil (c / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (c / δ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have hmul : c ≤ (t : ℝ) * δ := by
      have := mul_le_mul_of_nonneg_right hceil hδ_pos.le
      rwa [div_mul_cancel₀ _ hδ_pos.ne'] at this
    rw [baseGapFactor_eq]
    dsimp only [δ] at hbern hmul
    linarith
  have hmaps := tensorPowGap_mapsTo (F := F) (one_lt_baseGapFactor F).le hc.le ht1 hpow
  have hcomp : ComputableInPolyTime
      (fun g : GapMDPInstance F => GapMDPInstance.mk (tensorPowMDP g.mdp t) (g.threshold ^ t))
      (encGapMDP F) (encGapMDP F) :=
    computableInPolyTime_gapMDPInstance_mk
      ((computableInPolyTime_tensorPowMDP F t).comp computableInPolyTime_gapMDPInstance_mdp)
      (binary_pow' computableInPolyTime_gapMDPInstance_threshold (const t))
  exact hbase_hard.trans ⟨_, hcomp, hmaps.1, hmaps.2⟩

/-- **Theorem `thm:mdp` (constant-factor part)** (`main.tex:125-136`, Section 4):
for every finite field `F` and every constant `c > 1`, `GapMDP F c` is NP-hard. -/
theorem gapMDP_npHard (F : Type) [Field F] [Finite F] [DecidableEq F]
    {c : ℝ} (hc : 1 < c) :
    PromiseProblem.NPHard (encGapMDP F) (GapMDP F c hc.le) :=
  (distGapMDP_npHard F hc).trans
    ⟨id, ComputableInPolyTime.id',
      fun _ h => by
        rw [distGapMDP_eq, mem_distGapMDPWithFactor_yes] at h
        rw [gapMDP_eq, mem_gapMDPWithFactor_yes]
        obtain ⟨hnt, _, v, hv, hv0, hv_le, _⟩ := h
        exact ⟨hnt, v, hv, hv0, hv_le⟩,
      fun _ h => by
        rw [distGapMDP_eq, mem_distGapMDPWithFactor_no] at h
        rw [gapMDP_eq, mem_gapMDPWithFactor_no]
        exact ⟨h.1, h.2.2⟩⟩

/-- **Theorem `thm:ncp` (constant-factor part)** (`main.tex:138-145`, Section 5):
for every finite field `F` and every constant `c > 1`, `GapNCP F c` is NP-hard via the
distinguished-coordinate Karp reduction `distMdpToNcp`. -/
theorem gapNCP_npHard (F : Type) [Field F] [Finite F] [DecidableEq F]
    {c : ℝ} (hc : 1 < c) :
    PromiseProblem.NPHard (encGapNCP F) (GapNCP F c hc.le) := by
  rw [gapNCP_eq]
  have h := distGapMDP_npHard F hc
  rw [distGapMDP_eq] at h
  exact h.trans (polyTimeReducible_distGapMDP_gapNCP F (fun _ => c) (fun _ => hc.le))

/-! ### Remark 14: NP-hardness of Relatively Near Codeword (`RNC^(1 + ε)`) -/

/-- Canonical constant-size NO instance `⟨⟨2, [1, 0], [[1, 1]]⟩, 0⟩` of `GapRNC F ρ c` for every
field `F`, every `ρ > 0`, and every `c ≥ 1`. -/
private abbrev canonicalRNCNo (F : Type) [Zero F] [One F] : GapNCPInstance F :=
  ⟨⟨2, [1, 0], [[1, 1]]⟩, 0⟩

private lemma canonicalRNCNo_mem_no (F : Type) [Field F] [DecidableEq F]
    {ρ c : ℝ} (hρ : 0 < ρ) (hc : 1 ≤ c) :
    canonicalRNCNo F ∈ (GapRNC F ρ c hc).no := by
  have hwf : (canonicalRNCNo F).ncp.IsWellFormed := by
    rw [NCPInstance.isWellFormed_iff]
    refine ⟨rfl, fun v hv => by simp at hv; simp [hv], ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h0' : g 0 = 0 := by simpa [NCPInstance.basisVec_apply] using h0
    fin_cases i
    exact h0'
  have hne : (canonicalRNCNo F).ncp.toDirection ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).2 ⟨(canonicalRNCNo F).ncp.basisVec 0, ?_, ?_⟩
    · rw [NCPInstance.toDirection_eq]; exact Submodule.subset_span ⟨0, rfl⟩
    · intro h0
      have := congrFun h0 0
      simp [NCPInstance.basisVec_apply] at this
  have hd_pos : 1 ≤ Set.hammingMinDist
      ((canonicalRNCNo F).ncp.toDirection : Set (Fin (canonicalRNCNo F).ncp.dim → F)) := by
    refine (Set.le_hammingMinDist_iff_hammingNorm
      (E := (canonicalRNCNo F).ncp.toDirection.toAddSubgroup)
      (fun h => hne (Submodule.toAddSubgroup_injective h))).2 fun x _ hx0 => ?_
    exact hammingNorm_pos_iff.2 hx0
  rw [mem_gapRNC_no]
  refine ⟨hwf, hne, ?_, fun y hy => ?_⟩
  · have hdR : (1 : ℝ) ≤ (Set.hammingMinDist
        ((canonicalRNCNo F).ncp.toDirection : Set (Fin (canonicalRNCNo F).ncp.dim → F)) : ℝ) := by
      exact_mod_cast hd_pos
    simp only [canonicalRNCNo, Nat.cast_zero]
    nlinarith
  · have hy0 : y ≠ 0 := by
      rw [NCPInstance.mem_toAffineSubspace_iff] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      rw [NCPInstance.toDirection_eq] at hw
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hw
      intro hzero
      have h0 := congrFun hzero 0
      have h1 := congrFun hzero 1
      have h0' : (1 : F) + a 0 = 0 := by
        simpa [← ha, NCPInstance.shiftVec_apply, NCPInstance.basisVec_apply] using h0
      have h1' : a 0 = 0 := by
        simpa [← ha, NCPInstance.shiftVec_apply, NCPInstance.basisVec_apply] using h1
      rw [h1', add_zero] at h0'
      exact one_ne_zero h0'
    have hpos : 1 ≤ hammingNorm y := hammingNorm_pos_iff.2 hy0
    have hposR : (1 : ℝ) ≤ (hammingNorm y : ℝ) := by exact_mod_cast hpos
    simp only [canonicalRNCNo, Nat.cast_zero]
    linarith

/-- Polynomial-time reduction from `CircuitSAT` to `GapRNC F ρ (baseGapFactor F)`
(`main.tex:403-410`): runs `distMdpToNcp` on the base MDP instance when a nonzero-last basis vector
exists, and outputs the canonical constant NO instance `canonicalRNCNo F` otherwise. -/
noncomputable def circuitToBaseRNC (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (c : Σ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) :
    GapNCPInstance F :=
  let g := quadEqToBaseDistMDP F (circuitToQuadEq F c)
  if (g.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0)).isSome then
    distMdpToNcp g
  else
    canonicalRNCNo F

/-- **Remark 14 (`main.tex:403-410`, gap version of `RNC^(1 + ε)`)**:
for every finite field `F` and every `ρ > 1`, `GapRNC F ρ (baseGapFactor F)` is NP-hard. -/
theorem gapRNC_base_npHard (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ρ : ℝ} (hρ : 1 < ρ) :
    PromiseProblem.NPHard (encGapNCP F)
      (GapRNC F ρ (baseGapFactor F) (one_lt_baseGapFactor F).le) := by
  have hcomp : ComputableInPolyTime (circuitToBaseRNC F) (encCircuit 1) (encGapNCP F) := by
    let encVec := encList (encFinite F)
    have hg : ComputableInPolyTime
        (fun c : Σ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1 =>
          quadEqToBaseDistMDP F (circuitToQuadEq F c))
        (encCircuit 1) (encGapMDP F) :=
      (computableInPolyTime_quadEqToBaseDistMDP F).comp (computableInPolyTime_circuitToQuadEq F)
    have hN := computableInPolyTime_mdpInstance_dim.comp
      (computableInPolyTime_gapMDPInstance_mdp.comp hg)
    have hB := computableInPolyTime_mdpInstance_basis.comp
      (computableInPolyTime_gapMDPInstance_mdp.comp hg)
    have hlast := unary_sub.comp (hN.prod (const 1))
    have hne0 : ComputableInPolyTime (fun a : F => decide (a ≠ 0)) (encFinite F) encBool :=
      of_finite _
    have hpred : ComputableInPolyTime
        (fun p : (Σ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) ×
            (List F × ℕ) =>
          decide (p.2.1.getD ((quadEqToBaseDistMDP F (circuitToQuadEq F p.1)).mdp.dim - 1) 0 ≠ 0))
        (encPair (encCircuit 1) (encPair encVec encUnary)) encBool :=
      hne0.comp (listGetDWithInput (snd (encCircuit 1) (encPair encVec encUnary)).fst'
        (hlast.comp (fst (encCircuit 1) (encPair encVec encUnary))) (0 : F))
    have hfind : ComputableInPolyTime
        (fun c : Σ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1 =>
          (quadEqToBaseDistMDP F (circuitToQuadEq F c)).mdp.basis.zipIdx.find? fun q =>
            decide (q.1.getD ((quadEqToBaseDistMDP F (circuitToQuadEq F c)).mdp.dim - 1) 0 ≠ 0))
        (encCircuit 1) (encOption (encPair encVec encUnary)) :=
      findWithInput ((zipIdx encVec).comp hB) hpred
    unfold circuitToBaseRNC
    exact (optionIsSome hfind).ite ((computableInPolyTime_distMdpToNcp F).comp hg)
      (const (canonicalRNCNo F))
  refine (PromiseProblem.npHard_ofSet_iff.mpr CircuitSAT_npHard).trans ⟨circuitToBaseRNC F, hcomp,
    fun c hc => ?_, fun c hc => ?_⟩
  · -- Completeness
    set sys := circuitToQuadEq F c
    set g := quadEqToBaseDistMDP F sys
    have hg_yes : g ∈ (DistGapMDP F (baseGapFactor F) (one_lt_baseGapFactor F).le).yes :=
      quadEqToBaseDistMDP_yes F (circuitToQuadEq_yes hc)
    rw [distGapMDP_eq] at hg_yes
    have hnt := (mem_distGapMDPWithFactor_yes.1 hg_yes).1
    have hwf := ((MDPInstance.isNontrivial_iff _).1 hnt).1
    have hpos : 0 < g.mdp.dim :=
      Nat.lt_of_lt_of_le (by decide) (quadEqToBaseDistMDP_dim_ge F sys)
    have hbranch := distMdpToNcp_branch g hpos hwf
    have hsys_pos : 0 < sys.numVars := by
      have := mem_distHomQuadEqPromise_yes.1 (circuitToQuadEq_yes (F := F) hc); exact this.1
    have hzspec := quadEqToBaseDistMDP_zero_last_spec F hsys_pos
      (fun x hx0 hsat => circuitToQuadEq_last_ne_zero hx0 hsat)
    cases hfind : g.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0) with
    | none =>
      rw [hfind] at hbranch
      obtain ⟨_, _, v, hv_sub, _, _, hv_last⟩ := mem_distGapMDPWithFactor_yes.1 hg_yes
      have h0 := hbranch.1 v hv_sub
      rw [hv_last] at h0
      exact absurd h0 one_ne_zero
    | some p =>
      rw [hfind] at hbranch
      have hcr : circuitToBaseRNC F c = distMdpToNcp g := by
        change (if (g.mdp.basis.zipIdx.find? fun p =>
          decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0)).isSome then distMdpToNcp g else
            canonicalRNCNo F) = distMdpToNcp g
        rw [hfind]; rfl
      rw [hcr, mem_gapRNC_yes]
      have hncp_yes := (distMdpToNcp_mapsTo (F := F) (fun _ => baseGapFactor F)
        (fun _ => (one_lt_baseGapFactor F).le)).1 hg_yes
      rw [mem_gapNCPWithFactor_yes] at hncp_yes
      have hdir_ne : (distMdpToNcp g).ncp.toDirection ≠ ⊥ := by
        obtain ⟨w, hw_sub, hw0, hw_last⟩ := hzspec.1
        refine (Submodule.ne_bot_iff _).2 ⟨w ∘ finCongr (distMdpToNcp_dim_threshold g).1,
          (hbranch.2.1 w).2 ⟨hw_sub, hw_last⟩, fun h0 => hw0 ?_⟩
        ext k
        have := congrFun h0 ((finCongr (distMdpToNcp_dim_threshold g).1).symm k)
        simpa using this
      have hdir_gt : (g.threshold : ℝ) <
          ρ * (Set.hammingMinDist ((distMdpToNcp g).ncp.toDirection :
            Set (Fin (distMdpToNcp g).ncp.dim → F)) : ℝ) := by
        have hlt_all : ∀ w ∈ (distMdpToNcp g).ncp.toDirection, w ≠ 0 →
            g.threshold < hammingNorm w := by
          intro w hw hw0
          let w' : Fin g.mdp.dim → F := w ∘ (finCongr (distMdpToNcp_dim_threshold g).1).symm
          have hw'_eq : w' ∘ finCongr (distMdpToNcp_dim_threshold g).1 = w := by ext k; simp [w']
          have hmem := (hbranch.2.1 w').1 (hw'_eq.symm ▸ hw)
          have hw'0 : w' ≠ 0 := fun h0 => hw0 (by rw [← hw'_eq, h0]; rfl)
          have hgt := hzspec.2 w' hmem.1 hw'0 hmem.2
          have hnorm : hammingNorm w' = hammingNorm w := by
            rw [← hw'_eq]
            simp only [hammingNorm]
            refine Finset.card_bij (fun i _ => (finCongr (distMdpToNcp_dim_threshold g).1).symm i)
              (fun i hi => by
                rw [Finset.mem_filter] at hi ⊢
                exact ⟨Finset.mem_univ _,
                  by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi.2⟩)
              (fun _ _ _ _ h => (finCongr _).symm.injective h)
              (fun j hj => ⟨finCongr _ j, by
                rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.2⟩,
                Equiv.symm_apply_apply _ _⟩)
          have h1 : (g.threshold : ℝ) < (hammingNorm w : ℝ) := by
            rw [← hnorm]
            have hbf := one_lt_baseGapFactor F
            have hth0 : (0 : ℝ) ≤ (g.threshold : ℝ) := Nat.cast_nonneg _
            nlinarith
          exact_mod_cast h1
        have hd_ge : g.threshold + 1 ≤ Set.hammingMinDist ((distMdpToNcp g).ncp.toDirection :
            Set (Fin (distMdpToNcp g).ncp.dim → F)) := by
          refine (Set.le_hammingMinDist_iff_hammingNorm
            (E := (distMdpToNcp g).ncp.toDirection.toAddSubgroup)
            (fun h => hdir_ne (Submodule.toAddSubgroup_injective h))).2 fun w hw hw0 => ?_
          exact hlt_all w hw hw0
        have hdR : (g.threshold : ℝ) + 1 ≤ (Set.hammingMinDist ((distMdpToNcp g).ncp.toDirection :
            Set (Fin (distMdpToNcp g).ncp.dim → F)) : ℝ) := by exact_mod_cast hd_ge
        have hth0 : (0 : ℝ) ≤ (g.threshold : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact ⟨hncp_yes.1, hdir_ne, (distMdpToNcp_dim_threshold g).2 ▸ hdir_gt, hncp_yes.2⟩
  · -- Soundness
    set sys := circuitToQuadEq F c
    set g := quadEqToBaseDistMDP F sys
    have hg_no : g ∈ (DistGapMDP F (baseGapFactor F) (one_lt_baseGapFactor F).le).no :=
      quadEqToBaseDistMDP_no F (circuitToQuadEq_no hc)
    rw [distGapMDP_eq] at hg_no
    have hnt := (mem_distGapMDPWithFactor_no.1 hg_no).1
    have hwf := ((MDPInstance.isNontrivial_iff _).1 hnt).1
    have hpos : 0 < g.mdp.dim :=
      Nat.lt_of_lt_of_le (by decide) (quadEqToBaseDistMDP_dim_ge F sys)
    have hbranch := distMdpToNcp_branch g hpos hwf
    have hsys_pos : 0 < sys.numVars := by
      have := mem_distHomQuadEqPromise_no.1 (circuitToQuadEq_no (F := F) hc); exact this.1
    have hzspec := quadEqToBaseDistMDP_zero_last_spec F hsys_pos
      (fun x hx0 hsat => circuitToQuadEq_last_ne_zero hx0 hsat)
    cases hfind : g.mdp.basis.zipIdx.find? fun p => decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0) with
    | none =>
      have hcr : circuitToBaseRNC F c = canonicalRNCNo F := by
        change (if (g.mdp.basis.zipIdx.find? fun p =>
          decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0)).isSome then distMdpToNcp g else
            canonicalRNCNo F) = canonicalRNCNo F
        rw [hfind]; rfl
      rw [hcr]
      exact canonicalRNCNo_mem_no F (by linarith) (one_lt_baseGapFactor F).le
    | some p =>
      rw [hfind] at hbranch
      have hcr : circuitToBaseRNC F c = distMdpToNcp g := by
        change (if (g.mdp.basis.zipIdx.find? fun p =>
          decide (p.1.getD (g.mdp.dim - 1) 0 ≠ 0)).isSome then distMdpToNcp g else
            canonicalRNCNo F) = distMdpToNcp g
        rw [hfind]; rfl
      rw [hcr, mem_gapRNC_no]
      have hncp_no := (distMdpToNcp_mapsTo (F := F) (fun _ => baseGapFactor F)
        (fun _ => (one_lt_baseGapFactor F).le)).2 hg_no
      rw [mem_gapNCPWithFactor_no] at hncp_no
      have hdir_ne : (distMdpToNcp g).ncp.toDirection ≠ ⊥ := by
        obtain ⟨w, hw_sub, hw0, hw_last⟩ := hzspec.1
        refine (Submodule.ne_bot_iff _).2 ⟨w ∘ finCongr (distMdpToNcp_dim_threshold g).1,
          (hbranch.2.1 w).2 ⟨hw_sub, hw_last⟩, fun h0 => hw0 ?_⟩
        ext k
        have := congrFun h0 ((finCongr (distMdpToNcp_dim_threshold g).1).symm k)
        simpa using this
      have hdir_gt : (g.threshold : ℝ) <
          ρ * (Set.hammingMinDist ((distMdpToNcp g).ncp.toDirection :
            Set (Fin (distMdpToNcp g).ncp.dim → F)) : ℝ) := by
        have hlt_all : ∀ w ∈ (distMdpToNcp g).ncp.toDirection, w ≠ 0 →
            g.threshold < hammingNorm w := by
          intro w hw hw0
          let w' : Fin g.mdp.dim → F := w ∘ (finCongr (distMdpToNcp_dim_threshold g).1).symm
          have hw'_eq : w' ∘ finCongr (distMdpToNcp_dim_threshold g).1 = w := by ext k; simp [w']
          have hmem := (hbranch.2.1 w').1 (hw'_eq.symm ▸ hw)
          have hw'0 : w' ≠ 0 := fun h0 => hw0 (by rw [← hw'_eq, h0]; rfl)
          have hgt := hzspec.2 w' hmem.1 hw'0 hmem.2
          have hnorm : hammingNorm w' = hammingNorm w := by
            rw [← hw'_eq]
            simp only [hammingNorm]
            refine Finset.card_bij (fun i _ => (finCongr (distMdpToNcp_dim_threshold g).1).symm i)
              (fun i hi => by
                rw [Finset.mem_filter] at hi ⊢
                exact ⟨Finset.mem_univ _,
                  by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi.2⟩)
              (fun _ _ _ _ h => (finCongr _).symm.injective h)
              (fun j hj => ⟨finCongr _ j, by
                rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.2⟩,
                Equiv.symm_apply_apply _ _⟩)
          have h1 : (g.threshold : ℝ) < (hammingNorm w : ℝ) := by
            rw [← hnorm]
            have hbf := one_lt_baseGapFactor F
            have hth0 : (0 : ℝ) ≤ (g.threshold : ℝ) := Nat.cast_nonneg _
            nlinarith
          exact_mod_cast h1
        have hd_ge : g.threshold + 1 ≤ Set.hammingMinDist ((distMdpToNcp g).ncp.toDirection :
            Set (Fin (distMdpToNcp g).ncp.dim → F)) := by
          refine (Set.le_hammingMinDist_iff_hammingNorm
            (E := (distMdpToNcp g).ncp.toDirection.toAddSubgroup)
            (fun h => hdir_ne (Submodule.toAddSubgroup_injective h))).2 fun w hw hw0 => ?_
          exact hlt_all w hw hw0
        have hdR : (g.threshold : ℝ) + 1 ≤ (Set.hammingMinDist ((distMdpToNcp g).ncp.toDirection :
            Set (Fin (distMdpToNcp g).ncp.dim → F)) : ℝ) := by exact_mod_cast hd_ge
        have hth0 : (0 : ℝ) ≤ (g.threshold : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact ⟨hncp_no.1, hdir_ne, (distMdpToNcp_dim_threshold g).2 ▸ hdir_gt, hncp_no.2⟩

/-- **Remark 14 (`main.tex:403-410`, exact `RNC^(1 + ε)`)**:
for every finite field `F` and every `ε > 0`, exact `RNC^(1 + ε)` (`GapRNC F (1 + ε) 1`) is
NP-hard. -/
theorem exactRNC_npHard (F : Type) [Field F] [Finite F] [DecidableEq F]
    {ε : ℝ} (hε : 0 < ε) :
    PromiseProblem.NPHard (encGapNCP F) (GapRNC F (1 + ε) 1 le_rfl) := by
  let _ : Fintype F := Fintype.ofFinite F
  exact (gapRNC_base_npHard F (by linarith : 1 < 1 + ε)).mono
    (fun _ h => by
      rw [mem_gapRNC_yes] at h ⊢
      exact h)
    (fun x hx => by
      rw [mem_gapRNC_no] at hx ⊢
      refine ⟨hx.1, hx.2.1, hx.2.2.1, fun v hv => ?_⟩
      have hgt := hx.2.2.2 v hv
      have hbf := one_lt_baseGapFactor F
      have hth0 : (0 : ℝ) ≤ (x.threshold : ℝ) := Nat.cast_nonneg _
      nlinarith)

/-! ### Master quasipolynomial tensoring and Quasi-NP-hardness -/

private lemma log_poly_le' (c d L : ℕ) :
    Nat.log 2 (c * (L + 1) ^ d) + 1 ≤ (Nat.log 2 c + d + 2) * (Nat.log 2 L + 1) := by
  have h1 : c * (L + 1) ^ d < 2 ^ (Nat.log 2 c + 1 + d * (Nat.log 2 L + 1)) := by
    have hc : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by omega) c
    have hL : L + 1 ≤ 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
    have hLd : (L + 1) ^ d ≤ 2 ^ (d * (Nat.log 2 L + 1)) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hL d
    rw [pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega) _))
      (Nat.mul_le_mul_left _ hLd)
  have hlog : Nat.log 2 (c * (L + 1) ^ d) < Nat.log 2 c + 1 + d * (Nat.log 2 L + 1) := by
    rcases Nat.eq_zero_or_pos (c * (L + 1) ^ d) with h0 | hpos
    · rw [h0, Nat.log_zero_right]; omega
    · exact (Nat.log_lt_iff_lt_pow (by omega) (Nat.ne_of_gt hpos)).2 h1
  have hle : Nat.log 2 c + 1 + d * (Nat.log 2 L + 1) ≤
      (Nat.log 2 c + d + 2) * (Nat.log 2 L + 1) := by
    have : 1 ≤ Nat.log 2 L + 1 := Nat.succ_pos _
    nlinarith
  omega

/-- **Master quasipolynomial tensoring theorem**: for any gap function `γ : ℕ → ℝ` bounded by
`γ n ≤ 2 ^ (C * (log₂ n + 1) ^ α)` for `n ≥ 2` with `0 ≤ α < 1`,
`DistGapMDPWithFactor F γ hγ` is `QuasiNPHard`. -/
theorem distGapMDPWithFactor_quasiNPHard_of_rpow_bound (F : Type) [Field F] [Finite F]
    [DecidableEq F] {γ : ℕ → ℝ} {hγ : ∀ n, 1 ≤ γ n} {α C : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hbound : ∀ n : ℕ, 2 ≤ n → γ n ≤ (2 : ℝ) ^ (C * (Real.logb 2 (n : ℝ) + 1) ^ α)) :
    QuasiNPHard (encGapMDP F) (DistGapMDPWithFactor F γ hγ) := by
  let _ : Fintype F := Fintype.ofFinite F
  set q := Fintype.card F
  set B : ℕ := 3 * q + 1
  have hbase_B : (2 : ℝ) ≤ (baseGapFactor F) ^ B := by
    have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hδ : (0 : ℝ) < 2 / (3 * (q : ℝ) + 1) := div_pos (by norm_num) (by linarith)
    have hbern := one_add_mul_le_pow (a := 2 / (3 * (q : ℝ) + 1)) (by linarith) B
    have hmul : (B : ℝ) * (2 / (3 * (q : ℝ) + 1)) = 2 := by
      have hB_eq : (B : ℝ) = 3 * (q : ℝ) + 1 := by exact_mod_cast rfl
      rw [hB_eq]; field_simp
    rw [baseGapFactor_eq]
    linarith
  set δ : ℝ := 1 - α
  have hδ_pos : 0 < δ := by linarith
  set A : ℕ := Nat.ceil (α / δ) + 1
  have hA1 : 1 ≤ A := Nat.le_add_left 1 _
  have hA_ineq : (A + 1 : ℝ) * α ≤ (A : ℝ) := by
    have h1 : α / δ ≤ (A : ℝ) := by
      have := Nat.le_ceil (α / δ)
      have h2 : (Nat.ceil (α / δ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have h2 : α ≤ (A : ℝ) * δ := by
      have := mul_le_mul_of_nonneg_right h1 hδ_pos.le
      rwa [div_mul_cancel₀ _ hδ_pos.ne'] at this
    dsimp only [δ] at h2
    linarith
  set M : ℕ := Nat.ceil (1 / δ) + 1
  have hM_ineq : (1 : ℝ) ≤ (M : ℝ) * δ := by
    have h1 : 1 / δ ≤ (M : ℝ) := by
      have := Nat.le_ceil (1 / δ)
      have h2 : (Nat.ceil (1 / δ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have := mul_le_mul_of_nonneg_right h1 hδ_pos.le
    rwa [div_mul_cancel₀ _ hδ_pos.ne'] at this
  set K₀ : ℕ := Nat.ceil C + 1
  have hCK : C ≤ (K₀ : ℝ) := by
    have := Nat.le_ceil C
    have h2 : (Nat.ceil C : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  set C₀ : ℕ := (K₀ * (2 * B + 1) + 1) ^ M
  have hC₀1 : 1 ≤ C₀ := Nat.one_le_pow _ _ (by omega)
  have hC₀_ineq : (K₀ : ℝ) * ((2 * B : ℝ) * (C₀ : ℝ)) ^ α ≤ (C₀ : ℝ) := by
    have hbase1 : (1 : ℝ) ≤ (K₀ * (2 * B + 1) + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
    have hC0_pos : (0 : ℝ) < (C₀ : ℝ) := by exact_mod_cast (by omega : 0 < C₀)
    have hC0_rpow : (K₀ * (2 * B + 1) + 1 : ℝ) ≤ (C₀ : ℝ) ^ δ := by
      have h1 : ((C₀ : ℝ)) ^ δ = ((K₀ * (2 * B + 1) + 1 : ℝ) ^ (M : ℝ)) ^ δ := by
        simp only [C₀, Nat.cast_pow, Real.rpow_natCast]; push_cast; rfl
      rw [h1, ← Real.rpow_mul (by linarith)]
      have h2 := Real.rpow_le_rpow_of_exponent_le hbase1 hM_ineq
      simpa only [Real.rpow_one] using h2
    have h2B : (2 * B : ℝ) ^ α ≤ (2 * B + 1 : ℝ) := by
      have h1 : (2 * B : ℝ) ≤ (2 * B + 1 : ℝ) := by linarith
      have h2 : (1 : ℝ) ≤ (2 * B + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * B + 1)
      calc (2 * B : ℝ) ^ α ≤ (2 * B + 1 : ℝ) ^ α :=
            Real.rpow_le_rpow (by positivity) h1 hα0
        _ ≤ (2 * B + 1 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 hα1.le
        _ = (2 * B + 1 : ℝ) := Real.rpow_one _
    have hK0_nonneg : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg _
    have hKC : (K₀ : ℝ) * (2 * B : ℝ) ^ α ≤ (C₀ : ℝ) ^ δ := by
      have hstep : (K₀ : ℝ) * (2 * B : ℝ) ^ α ≤ (K₀ : ℝ) * (2 * B + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left h2B hK0_nonneg
      have hstep2 : (K₀ : ℝ) * (2 * B + 1 : ℝ) ≤ (K₀ * (2 * B + 1) + 1 : ℝ) := by
        linarith
      linarith
    rw [Real.mul_rpow (by positivity) hC0_pos.le, ← mul_assoc]
    calc (K₀ : ℝ) * (2 * B : ℝ) ^ α * (C₀ : ℝ) ^ α
        ≤ (C₀ : ℝ) ^ δ * (C₀ : ℝ) ^ α := mul_le_mul_of_nonneg_right hKC (by positivity)
      _ = (C₀ : ℝ) ^ (δ + α) := (Real.rpow_add hC0_pos δ α).symm
      _ = (C₀ : ℝ) := by rw [show δ + α = 1 by dsimp only [δ]; ring, Real.rpow_one]
  -- Define base map, exponent `t`, unary padding exponent `ν`, and padded map `fPad`
  let base (c : Σ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) :
      GapMDPInstance F := quadEqToBaseDistMDP F (circuitToQuadEq F c)
  let tFn (c : Σ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) : ℕ :=
    B * C₀ * (Nat.log 2 (base c).mdp.dim + 1) ^ A
  let νFn (c : Σ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) : ℕ :=
    tFn c * (Nat.log 2 (base c).mdp.dim + 1)
  let fPad (p : (Σ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) × ℕ) :
      GapMDPInstance F :=
    ⟨tensorPowMDPBudget (base p.1).mdp (tFn p.1) p.2, (base p.1).threshold ^ (tFn p.1)⟩
  -- Poly-time proofs for `base`, `tFn`, `νFn`, and `fPad`
  have hbase_pt : ComputableInPolyTime base (encCircuit 1) (encGapMDP F) :=
    (computableInPolyTime_quadEqToBaseDistMDP F).comp (computableInPolyTime_circuitToQuadEq F)
  have hdim_pt : ComputableInPolyTime (fun c => (base c).mdp.dim) (encCircuit 1) encUnary :=
    computableInPolyTime_mdpInstance_dim.comp
      (computableInPolyTime_gapMDPInstance_mdp.comp hbase_pt)
  have hL_pt : ComputableInPolyTime (fun c => Nat.log 2 (base c).mdp.dim + 1)
      (encCircuit 1) encUnary :=
    unary_add.comp ((unary_log_two.comp hdim_pt).prod (const 1))
  have ht_pt : ComputableInPolyTime tFn (encCircuit 1) encUnary :=
    unary_mul.comp ((const (B * C₀)).prod ((unary_pow A).comp hL_pt))
  have hν_pt : ComputableInPolyTime νFn (encCircuit 1) encUnary :=
    unary_mul.comp (ht_pt.prod hL_pt)
  have hfPad_pt : ComputableInPolyTime fPad (encPair (encCircuit 1) encUnary) (encGapMDP F) := by
    have hmdp : ComputableInPolyTime (fun p => (base p.1).mdp)
        (encPair (encCircuit 1) encUnary) (encMDPInstance F) :=
      (computableInPolyTime_gapMDPInstance_mdp.comp hbase_pt).comp (fst (encCircuit 1) encUnary)
    have ht' : ComputableInPolyTime (fun p => tFn p.1)
        (encPair (encCircuit 1) encUnary) encUnary :=
      ht_pt.comp (fst (encCircuit 1) encUnary)
    have hth : ComputableInPolyTime (fun p => (base p.1).threshold)
        (encPair (encCircuit 1) encUnary) encNat :=
      (computableInPolyTime_gapMDPInstance_threshold.comp hbase_pt).comp
        (fst (encCircuit 1) encUnary)
    exact computableInPolyTime_gapMDPInstance_mk
      ((computableInPolyTime_tensorPowMDPBudget F).comp
        ((hmdp.prod ht').prod (snd (encCircuit 1) encUnary)))
      (binary_pow' hth ht')
  -- Apply `exists_computableInO_pad` and bound `νFn c` by `O((log₂ |enc c| + 1) ^ (A + 1))`
  obtain ⟨Cp, Dp, hpadO⟩ := hfPad_pt.exists_computableInO_pad hν_pt
  obtain ⟨cN, dN, hdim_le⟩ := hdim_pt.polyBounded_length.exists_le
  set K := Nat.log 2 cN + dN + 2
  set D' := Dp * (B * C₀ * K ^ (A + 1)) + Dp
  set E' := A + 1
  have hO : ComputableInO (fun c => fPad (c, 2 ^ νFn c)) (encCircuit 1) (encGapMDP F)
      (fun c => Cp * 2 ^ (D' * (Nat.log 2 (encCircuit 1 c).length + 1) ^ E'))
      (fun c => Cp * 2 ^ (D' * (Nat.log 2 (encCircuit 1 c).length + 1) ^ E')) := by
    have hmono (c : Σ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) :
        Cp * 2 ^ (Dp * νFn c) * ((encCircuit 1 c).length + 1) ^ Dp ≤
          Cp * 2 ^ (D' * (Nat.log 2 (encCircuit 1 c).length + 1) ^ E') := by
      set nL := (encCircuit 1 c).length
      have hdim_bound : (base c).mdp.dim ≤ cN * (nL + 1) ^ dN := by
        simpa [encUnary_apply] using hdim_le c
      have hL_bound : Nat.log 2 (base c).mdp.dim + 1 ≤ K * (Nat.log 2 nL + 1) :=
        (Nat.add_le_add_right (Nat.log_mono_right hdim_bound) 1).trans (log_poly_le' cN dN nL)
      have hν_eq : νFn c = B * C₀ * (Nat.log 2 (base c).mdp.dim + 1) ^ E' := by
        dsimp only [νFn, tFn, E']; rw [pow_succ]; ring
      have hν_bound : νFn c ≤ (B * C₀ * K ^ E') * (Nat.log 2 nL + 1) ^ E' := by
        rw [hν_eq]
        calc B * C₀ * (Nat.log 2 (base c).mdp.dim + 1) ^ E'
            ≤ B * C₀ * (K * (Nat.log 2 nL + 1)) ^ E' :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_bound E')
          _ = (B * C₀ * K ^ E') * (Nat.log 2 nL + 1) ^ E' := by rw [Nat.mul_pow]; ring
      have hpoly_bound : (nL + 1) ^ Dp ≤ 2 ^ (Dp * (Nat.log 2 nL + 1) ^ E') := by
        have h1 : nL + 1 ≤ 2 ^ (Nat.log 2 nL + 1) := Nat.lt_pow_succ_log_self (by omega) nL
        have h2 : (nL + 1) ^ Dp ≤ 2 ^ (Dp * (Nat.log 2 nL + 1)) := by
          rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h1 Dp
        refine h2.trans (Nat.pow_le_pow_right (by omega) ?_)
        exact Nat.mul_le_mul_left Dp (Nat.le_self_pow (by omega) _)
      calc Cp * 2 ^ (Dp * νFn c) * (nL + 1) ^ Dp
          ≤ Cp * 2 ^ (Dp * ((B * C₀ * K ^ E') * (Nat.log 2 nL + 1) ^ E')) *
              2 ^ (Dp * (Nat.log 2 nL + 1) ^ E') :=
            Nat.mul_le_mul
              (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_right (by omega)
                (Nat.mul_le_mul_left Dp hν_bound)))
              hpoly_bound
        _ = Cp * 2 ^ (D' * (Nat.log 2 nL + 1) ^ E') := by
            rw [mul_assoc, ← pow_add]
            congr 2
            dsimp only [D']
            ring
    exact hpadO.mono_le hmono hmono
  -- Verify budget sufficiency: `fPad (c, 2 ^ νFn c) = ⟨tensorPowMDP (base c).mdp (tFn c), _⟩`
  have hf_eq (c : Σ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) :
      fPad (c, 2 ^ νFn c) =
        ⟨tensorPowMDP (base c).mdp (tFn c), (base c).threshold ^ (tFn c)⟩ := by
    have hnt := quadEqToBaseDistMDP_nontrivial F (circuitToQuadEq F c)
    have hwf := ((MDPInstance.isNontrivial_iff _).1 hnt).1
    have hdim2 : 2 ≤ (base c).mdp.dim := quadEqToBaseDistMDP_dim_ge F (circuitToQuadEq F c)
    have hdim_lt : (base c).mdp.dim ≤ 2 ^ (Nat.log 2 (base c).mdp.dim + 1) :=
      (Nat.lt_pow_succ_log_self (by omega) _).le
    have hpow_dim : (base c).mdp.dim ^ (tFn c) ≤ 2 ^ νFn c := by
      have h1 : 2 ^ νFn c = (2 ^ (Nat.log 2 (base c).mdp.dim + 1)) ^ (tFn c) := by
        dsimp only [νFn]
        rw [mul_comm, pow_mul]
      rw [h1]
      exact Nat.pow_le_pow_left hdim_lt (tFn c)
    have hpow_bas : (base c).mdp.basis.length ^ (tFn c) ≤ 2 ^ νFn c :=
      (Nat.pow_le_pow_left (basis_length_le_dim hwf) _).trans hpow_dim
    dsimp only [fPad]
    congr 1
    exact tensorPowMDPBudget_eq_tensorPowMDP hwf (Nat.le_of_succ_le hdim2)
      (basis_length_pos_of_nontrivial hnt) hpow_dim hpow_bas
  -- Verify gap bound: `γ ((base c).mdp.dim ^ tFn c) ≤ (baseGapFactor F) ^ tFn c`
  have hgap_bound (c : Σ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) :
      γ ((base c).mdp.dim ^ (tFn c)) ≤ (baseGapFactor F) ^ (tFn c) := by
    set N₀ := (base c).mdp.dim
    set L := Nat.log 2 N₀ + 1
    set t := tFn c
    have hN0_ge : 2 ≤ N₀ := quadEqToBaseDistMDP_dim_ge F (circuitToQuadEq F c)
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have ht1 : 1 ≤ t := by
      dsimp only [t, tFn]
      exact Nat.mul_pos (Nat.mul_pos (by omega) hC₀1) (pow_pos hL1 A)
    have hNt_ge : 2 ≤ N₀ ^ t := le_trans hN0_ge (Nat.le_self_pow (by omega) N₀)
    have hlogN0 : Real.logb 2 (N₀ : ℝ) ≤ (L : ℝ) := by
      have hlt : (N₀ : ℝ) ≤ (2 : ℝ) ^ L := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by omega) N₀).le
      calc Real.logb 2 (N₀ : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ L) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < N₀)) hlt
        _ = (L : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hlog_Nt : Real.logb 2 ((N₀ ^ t : ℕ) : ℝ) + 1 ≤
        (2 * B : ℝ) * (C₀ : ℝ) * (L : ℝ) ^ (A + 1) := by
      rw [Nat.cast_pow, Real.logb_pow]
      have ht_eq : (t : ℝ) = (B : ℝ) * (C₀ : ℝ) * (L : ℝ) ^ A := by
        dsimp only [t, tFn, L]; push_cast; rfl
      have h1 : (t : ℝ) * Real.logb 2 (N₀ : ℝ) ≤ (t : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_left hlogN0 (Nat.cast_nonneg _)
      have h2 : (1 : ℝ) ≤ (t : ℝ) * (L : ℝ) := by
        have : (1 : ℕ) ≤ t * L := Nat.mul_pos ht1 hL1
        exact_mod_cast this
      calc (t : ℝ) * Real.logb 2 (N₀ : ℝ) + 1 ≤ (t : ℝ) * (L : ℝ) + (t : ℝ) * (L : ℝ) := by linarith
        _ = (2 * B : ℝ) * (C₀ : ℝ) * (L : ℝ) ^ (A + 1) := by rw [ht_eq, pow_succ]; ring
    have hexp_le : C * (Real.logb 2 ((N₀ ^ t : ℕ) : ℝ) + 1) ^ α ≤ (C₀ : ℝ) * (L : ℝ) ^ A := by
      have hlog_nn : 0 ≤ Real.logb 2 ((N₀ ^ t : ℕ) : ℝ) + 1 := by
        have : (0 : ℝ) ≤ Real.logb 2 ((N₀ ^ t : ℕ) : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N₀ ^ t))
        linarith
      have hpow_mono := Real.rpow_le_rpow hlog_nn hlog_Nt hα0
      have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      have hLA : ((L : ℝ) ^ (A + 1)) ^ α ≤ (L : ℝ) ^ A := by
        rw [← Real.rpow_natCast (L : ℝ) (A + 1), ← Real.rpow_mul (by linarith),
          ← Real.rpow_natCast (L : ℝ) A]
        have hcast : ((A + 1 : ℕ) : ℝ) * α ≤ (A : ℝ) := by
          push_cast; exact hA_ineq
        exact Real.rpow_le_rpow_of_exponent_le hL_ge1 hcast
      calc C * (Real.logb 2 ((N₀ ^ t : ℕ) : ℝ) + 1) ^ α
          ≤ (K₀ : ℝ) * ((2 * B : ℝ) * (C₀ : ℝ) * (L : ℝ) ^ (A + 1)) ^ α :=
            mul_le_mul hCK hpow_mono (by positivity) (Nat.cast_nonneg _)
        _ = ((K₀ : ℝ) * ((2 * B : ℝ) * (C₀ : ℝ)) ^ α) * ((L : ℝ) ^ (A + 1)) ^ α := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
        _ ≤ (C₀ : ℝ) * (L : ℝ) ^ A :=
            mul_le_mul hC₀_ineq hLA (by positivity) (Nat.cast_nonneg _)
    calc γ (N₀ ^ t)
        ≤ (2 : ℝ) ^ (C * (Real.logb 2 ((N₀ ^ t : ℕ) : ℝ) + 1) ^ α) := hbound (N₀ ^ t) hNt_ge
      _ ≤ (2 : ℝ) ^ ((C₀ : ℝ) * (L : ℝ) ^ A) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (2 : ℝ) ^ (C₀ * L ^ A) := by
          rw [show (C₀ : ℝ) * (L : ℝ) ^ A = ((C₀ * L ^ A : ℕ) : ℝ) by push_cast; rfl,
            Real.rpow_natCast]
      _ ≤ ((baseGapFactor F) ^ B) ^ (C₀ * L ^ A) :=
          pow_le_pow_left₀ (by norm_num) hbase_B _
      _ = (baseGapFactor F) ^ t := by
          rw [← pow_mul]; congr 1; dsimp only [t, tFn]; ring
  -- Assemble the `QuasiPolyReducible` witness from `CircuitSAT`
  refine quasiNPHard_of_npHard CircuitSAT_npHard (quasiPolyReducible_iff.2
    ⟨fun c => fPad (c, 2 ^ νFn c), Cp, D', E', hO, fun c hc => ?_, fun c hc => ?_⟩)
  · dsimp only
    rw [hf_eq c]
    have hg_yes := quadEqToBaseDistMDP_yes F (circuitToQuadEq_yes hc)
    have hmaps := tensorPowGap_mapsTo (F := F) (t := tFn c) (one_lt_baseGapFactor F).le
      (one_le_pow₀ (one_lt_baseGapFactor F).le) (by
        dsimp only [tFn]
        exact Nat.mul_pos (Nat.mul_pos (by omega) hC₀1) (pow_pos (Nat.succ_pos _) A)) le_rfl
    have hyes := hmaps.1 hg_yes
    rw [distGapMDP_eq, mem_distGapMDPWithFactor_yes] at hyes
    rw [mem_distGapMDPWithFactor_yes]
    exact hyes
  · dsimp only
    rw [hf_eq c]
    have hg_no := quadEqToBaseDistMDP_no F (circuitToQuadEq_no hc)
    have hnt := quadEqToBaseDistMDP_nontrivial F (circuitToQuadEq F c)
    have hwf := ((MDPInstance.isNontrivial_iff _).1 hnt).1
    have hdim_t := (tensorPowMDP_spec hwf (tFn c)).1
    have hmaps := tensorPowGap_mapsTo (F := F) (t := tFn c) (one_lt_baseGapFactor F).le
      (one_le_pow₀ (one_lt_baseGapFactor F).le) (by
        dsimp only [tFn]
        exact Nat.mul_pos (Nat.mul_pos (by omega) hC₀1) (pow_pos (Nat.succ_pos _) A)) le_rfl
    have hno := hmaps.2 hg_no
    rw [distGapMDP_eq, mem_distGapMDPWithFactor_no] at hno
    rw [mem_distGapMDPWithFactor_no]
    refine ⟨hno.1, hno.2.1, fun v hv hv0 => ?_⟩
    have hgt := hno.2.2 v hv hv0
    have hγ_le : γ (tensorPowMDP (base c).mdp (tFn c)).dim ≤ (baseGapFactor F) ^ (tFn c) := by
      rw [hdim_t]; exact hgap_bound c
    have hth_nn : (0 : ℝ) ≤ (((base c).threshold ^ (tFn c) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

private lemma quasiFactor_le_two_of_one_le {ε : ℝ} (hε1 : 1 ≤ ε) (n : ℕ) :
    quasiFactor ε n ≤ 2 := by
  rw [quasiFactor_eq]
  have hexp : (Real.logb 2 (n : ℝ)) ^ (1 - ε) ≤ 1 := by
    rcases lt_or_ge n 2 with hn2 | hn2
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · simp only [Nat.cast_zero, Real.logb_zero]
        by_cases h0 : 1 - ε = 0
        · rw [h0, Real.rpow_zero]
        · rw [Real.zero_rpow h0]; norm_num
      · simp only [Nat.cast_one, Real.logb_one]
        by_cases h0 : 1 - ε = 0
        · rw [h0, Real.rpow_zero]
        · rw [Real.zero_rpow h0]; norm_num
    · have hlog1 : 1 ≤ Real.logb 2 (n : ℝ) := by
        have hle : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hle
      exact Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by linarith)
  calc (2 : ℝ) ^ ((Real.logb 2 (n : ℝ)) ^ (1 - ε))
      ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = 2 := Real.rpow_one 2

/-- **Proposition `dist:mdp` (quasipolynomial part)** (`main.tex:373-381`, Appendix B):
for every finite field `F` and every constant `ε > 0`, `DistQuasiGapMDP F ε` is Quasi-NP-hard. -/
theorem distQuasiGapMDP_quasiNPHard (F : Type) [Field F] [Finite F] [DecidableEq F]
    {ε : ℝ} (hε : 0 < ε) :
    QuasiNPHard (encGapMDP F) (DistQuasiGapMDP F ε) := by
  by_cases hε1 : 1 ≤ ε
  · -- When `ε ≥ 1`, `quasiFactor ε n ≤ 2` for all `n`, so constant-factor hardness suffices.
    have h2 : QuasiNPHard (encGapMDP F) (DistGapMDP F 2 (by norm_num)) := by
      rw [quasiNPHard_iff]
      intro α encA A hA
      have hpoly := distGapMDP_npHard F (show (1 : ℝ) < 2 by norm_num) encA A hA
      exact (QuasiPolyReducible.comp_polyLeft hpoly (quasiPolyReducible_iff.2
        ⟨id, 1, 1, 1,
          (ComputableInO.of_eq (f := id) (encIn := encGapMDP F) (encMid := encGapMDP F)
            fun _ => rfl).mono_le
            (fun a => by
              have h1 : (encGapMDP F a).length ≤ 2 ^ (Nat.log 2 (encGapMDP F a).length + 1) :=
                (Nat.lt_pow_succ_log_self (by omega) _).le
              simpa using h1)
            (fun a => by
              have h1 : (encGapMDP F a).length ≤ 2 ^ (Nat.log 2 (encGapMDP F a).length + 1) :=
                (Nat.lt_pow_succ_log_self (by omega) _).le
              simpa using h1),
          Set.mapsTo_id _, Set.mapsTo_id _⟩))
    refine h2.trans_poly ⟨id, ComputableInPolyTime.id',
      fun _ h => by
        rw [distGapMDP_eq, mem_distGapMDPWithFactor_yes] at h
        rw [distQuasiGapMDP_eq, mem_distGapMDPWithFactor_yes]
        exact h,
      fun x hx => by
        rw [distGapMDP_eq, mem_distGapMDPWithFactor_no] at hx
        rw [distQuasiGapMDP_eq, mem_distGapMDPWithFactor_no]
        refine ⟨hx.1, hx.2.1, fun v hv hv0 => ?_⟩
        have hgt := hx.2.2 v hv hv0
        have hq2 : quasiFactor ε x.mdp.dim ≤ 2 := quasiFactor_le_two_of_one_le hε1 x.mdp.dim
        have hth : (0 : ℝ) ≤ (x.threshold : ℝ) := Nat.cast_nonneg _
        dsimp only [id]
        nlinarith⟩
  · push Not at hε1
    rw [distQuasiGapMDP_eq]
    refine distGapMDPWithFactor_quasiNPHard_of_rpow_bound F (α := 1 - ε) (C := 1)
      (by linarith) (by linarith) fun n hn => ?_
    rw [quasiFactor_eq, one_mul]
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow hlog_nn (by linarith) (by linarith))

/-- **Theorem `thm:mdp` (quasipolynomial part)** (`main.tex:125-136`, Section 4):
for every finite field `F` and every constant `ε > 0`, `QuasiGapMDP F ε` is Quasi-NP-hard. -/
theorem quasiGapMDP_quasiNPHard (F : Type) [Field F] [Finite F] [DecidableEq F]
    {ε : ℝ} (hε : 0 < ε) :
    QuasiNPHard (encGapMDP F) (QuasiGapMDP F ε) :=
  (distQuasiGapMDP_quasiNPHard F hε).trans_poly
    ⟨id, ComputableInPolyTime.id',
      fun _ h => by
        rw [distQuasiGapMDP_eq, mem_distGapMDPWithFactor_yes] at h
        rw [quasiGapMDP_eq, mem_gapMDPWithFactor_yes]
        obtain ⟨hnt, _, v, hv, hv0, hv_le, _⟩ := h
        exact ⟨hnt, v, hv, hv0, hv_le⟩,
      fun _ h => by
        rw [distQuasiGapMDP_eq, mem_distGapMDPWithFactor_no] at h
        rw [quasiGapMDP_eq, mem_gapMDPWithFactor_no]
        exact ⟨h.1, h.2.2⟩⟩

/-- **Theorem `thm:ncp` (quasipolynomial part)** (`main.tex:138-145`, Section 5):
for every finite field `F` and every constant `ε > 0`, `QuasiGapNCP F ε` is Quasi-NP-hard via the
distinguished-coordinate Karp reduction `distMdpToNcp`. -/
theorem quasiGapNCP_quasiNPHard (F : Type) [Field F] [Finite F] [DecidableEq F]
    {ε : ℝ} (hε : 0 < ε) :
    QuasiNPHard (encGapNCP F) (QuasiGapNCP F ε) := by
  rw [quasiGapNCP_eq]
  have h := distQuasiGapMDP_quasiNPHard F hε
  rw [distQuasiGapMDP_eq] at h
  exact h.trans_poly
    (polyTimeReducible_distGapMDP_gapNCP F (quasiFactor ε) (one_le_quasiFactor ε))

/-! ### Direct polynomial-time approximation-algorithm corollaries -/

private theorem mem_PromiseP_gapMDPWithFactor_of_approx {F : Type} [Field F] [Finite F]
    [DecidableEq F] {γ : ℕ → ℝ} {B : ℕ → ℕ} {alg : MDPInstance F → ℕ}
    (halg : ComputableInPolyTime alg (encMDPInstance F) encNat)
    (hB : ComputableInPolyTime B encUnary encNat)
    (hB1 : ∀ n, 1 ≤ B n)
    (happrox : ApproximatesMDP F γ alg)
    (hγB : ∀ n, γ n ≤ (B n : ℝ)) :
    GapMDPWithFactor F (fun n => (B n : ℝ)) (fun n => by exact_mod_cast hB1 n) ∈
      PromiseP (encGapMDP F) := by
  rw [mem_PromiseP_iff]
  let dec (g : GapMDPInstance F) : Bool := decide (alg g.mdp < B g.mdp.dim * g.threshold + 1)
  have hdec : ComputableInPolyTime dec (encGapMDP F) encBool :=
    binary_lt' (halg.comp computableInPolyTime_gapMDPInstance_mdp)
      (binary_add'
        (binary_mul.comp
          ((hB.comp (computableInPolyTime_mdpInstance_dim.comp
            computableInPolyTime_gapMDPInstance_mdp)).prod
            computableInPolyTime_gapMDPInstance_threshold))
        (const 1))
  refine ⟨dec, hdec, fun g hg => ?_, fun g hg => ?_⟩
  · rw [mem_gapMDPWithFactor_yes] at hg
    obtain ⟨hnt, v, hv, hv0, hv_le⟩ := hg
    have hmin_le : Set.hammingMinDist (g.mdp.toSubspace : Set (Fin g.mdp.dim → F)) ≤ g.threshold :=
      (Set.hammingMinDist_le_hammingNorm g.mdp.toSubspace.zero_mem hv hv0).trans hv_le
    have hab := (approximatesMDP_iff.1 happrox) g.mdp hnt
    have hleR : (alg g.mdp : ℝ) ≤ (B g.mdp.dim : ℝ) * (g.threshold : ℝ) := by
      calc (alg g.mdp : ℝ) ≤ γ g.mdp.dim * (Set.hammingMinDist
              (g.mdp.toSubspace : Set (Fin g.mdp.dim → F)) : ℝ) := hab.2
        _ ≤ (B g.mdp.dim : ℝ) * (g.threshold : ℝ) :=
            mul_le_mul (hγB _) (by exact_mod_cast hmin_le) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hle : alg g.mdp ≤ B g.mdp.dim * g.threshold := by exact_mod_cast hleR
    exact decide_eq_true (Nat.lt_succ_of_le hle)
  · rw [mem_gapMDPWithFactor_no] at hg
    obtain ⟨hnt, hno⟩ := hg
    have hne_bot := ((MDPInstance.isNontrivial_iff _).1 hnt).2
    have hmin_gt : (B g.mdp.dim : ℝ) * (g.threshold : ℝ) <
        (Set.hammingMinDist (g.mdp.toSubspace : Set (Fin g.mdp.dim → F)) : ℝ) := by
      have hne_set : {k : ℕ | ∃ x ∈ g.mdp.toSubspace, x ≠ 0 ∧ hammingNorm x = k}.Nonempty := by
        obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne_bot
        exact ⟨hammingNorm x, x, hx, hx0, rfl⟩
      obtain ⟨x, hx, hx0, hx_eq⟩ := Nat.sInf_mem hne_set
      rw [hammingMinDist_eq_sInf_hammingNorm hne_bot, ← hx_eq]
      exact hno x hx hx0
    have hab := (approximatesMDP_iff.1 happrox) g.mdp hnt
    have hgtR : (B g.mdp.dim : ℝ) * (g.threshold : ℝ) < (alg g.mdp : ℝ) :=
      lt_of_lt_of_le hmin_gt (by exact_mod_cast hab.1)
    have hgt : B g.mdp.dim * g.threshold < alg g.mdp := by exact_mod_cast hgtR
    exact decide_eq_false (by omega)

private theorem mem_PromiseP_gapNCPWithFactor_of_approx {F : Type} [Field F] [Finite F]
    [DecidableEq F] {γ : ℕ → ℝ} {B : ℕ → ℕ} {alg : NCPInstance F → ℕ}
    (halg : ComputableInPolyTime alg (encNCPInstance F) encNat)
    (hB : ComputableInPolyTime B encUnary encNat)
    (hB1 : ∀ n, 1 ≤ B n)
    (happrox : ApproximatesNCP F γ alg)
    (hγB : ∀ n, γ n ≤ (B n : ℝ)) :
    GapNCPWithFactor F (fun n => (B n : ℝ)) (fun n => by exact_mod_cast hB1 n) ∈
      PromiseP (encGapNCP F) := by
  rw [mem_PromiseP_iff]
  let dec (g : GapNCPInstance F) : Bool := decide (alg g.ncp < B g.ncp.dim * g.threshold + 1)
  have hdec : ComputableInPolyTime dec (encGapNCP F) encBool :=
    binary_lt' (halg.comp computableInPolyTime_gapNCPInstance_ncp)
      (binary_add'
        (binary_mul.comp
          ((hB.comp (computableInPolyTime_ncpInstance_dim.comp
            computableInPolyTime_gapNCPInstance_ncp)).prod
            computableInPolyTime_gapNCPInstance_threshold))
        (const 1))
  refine ⟨dec, hdec, fun g hg => ?_, fun g hg => ?_⟩
  · rw [mem_gapNCPWithFactor_yes] at hg
    obtain ⟨hwf, v, hv, hv_le⟩ := hg
    have hmin_le : sInf {k : ℕ | ∃ u ∈ g.ncp.toAffineSubspace, hammingNorm u = k} ≤ g.threshold :=
      (Nat.sInf_le (s := {k : ℕ | ∃ u ∈ g.ncp.toAffineSubspace, hammingNorm u = k})
        ⟨v, hv, rfl⟩).trans hv_le
    have hab := (approximatesNCP_iff.1 happrox) g.ncp hwf
    have hleR : (alg g.ncp : ℝ) ≤ (B g.ncp.dim : ℝ) * (g.threshold : ℝ) := by
      calc (alg g.ncp : ℝ) ≤ γ g.ncp.dim *
              ((sInf {k : ℕ | ∃ u ∈ g.ncp.toAffineSubspace, hammingNorm u = k} : ℕ) : ℝ) := hab.2
        _ ≤ (B g.ncp.dim : ℝ) * (g.threshold : ℝ) :=
            mul_le_mul (hγB _) (by exact_mod_cast hmin_le) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hle : alg g.ncp ≤ B g.ncp.dim * g.threshold := by exact_mod_cast hleR
    exact decide_eq_true (Nat.lt_succ_of_le hle)
  · rw [mem_gapNCPWithFactor_no] at hg
    obtain ⟨hwf, hno⟩ := hg
    have hne_set : {k : ℕ | ∃ u ∈ g.ncp.toAffineSubspace, hammingNorm u = k}.Nonempty :=
      ⟨hammingNorm g.ncp.shiftVec, g.ncp.shiftVec,
        (NCPInstance.mem_toAffineSubspace_iff _ _).2 ⟨0, Submodule.zero_mem _, by simp⟩, rfl⟩
    obtain ⟨u, hu, hu_eq⟩ := Nat.sInf_mem hne_set
    have hmin_gt : (B g.ncp.dim : ℝ) * (g.threshold : ℝ) <
        ((sInf {k : ℕ | ∃ v ∈ g.ncp.toAffineSubspace, hammingNorm v = k} : ℕ) : ℝ) := by
      rw [← hu_eq]; exact hno u hu
    have hab := (approximatesNCP_iff.1 happrox) g.ncp hwf
    have hgtR : (B g.ncp.dim : ℝ) * (g.threshold : ℝ) < (alg g.ncp : ℝ) :=
      lt_of_lt_of_le hmin_gt (by exact_mod_cast hab.1)
    have hgt : B g.ncp.dim * g.threshold < alg g.ncp := by exact_mod_cast hgtR
    exact decide_eq_false (by omega)

/-- **Direct constant-factor inapproximability of MDP (`main.tex:125-136`)**:
assuming `P ≠ NP`, for every finite field `F` and every constant `c : ℝ`, there is no
polynomial-time algorithm that approximates MDP within factor `c`. -/
theorem not_exists_polyTime_approxMDP_of_P_ne_NP (F : Type) [Field F] [Finite F] [DecidableEq F]
    (c : ℝ) {α : Type} {enc : α ↪ List Bool} (hPneNP : P enc ≠ NP enc) :
    ¬ ∃ alg : MDPInstance F → ℕ,
      ComputableInPolyTime alg (encMDPInstance F) encNat ∧ ApproximatesMDP F (fun _ => c) alg := by
  rintro ⟨alg, halg, happrox⟩
  set m : ℕ := max 2 (Nat.ceil c)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hmR : 1 < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hcm : c ≤ (m : ℝ) := (Nat.le_ceil c).trans (by exact_mod_cast le_max_right 2 _)
  have hmem := mem_PromiseP_gapMDPWithFactor_of_approx halg (const m) (fun _ => by omega)
    happrox (fun _ => hcm)
  rw [← gapMDP_eq (m : ℝ) hmR.le] at hmem
  exact (gapMDP_npHard F hmR).notMem_PromiseP hPneNP hmem

/-- **Direct constant-factor inapproximability of NCP (`main.tex:138-145`)**:
assuming `P ≠ NP`, for every finite field `F` and every constant `c : ℝ`, there is no
polynomial-time algorithm that approximates NCP within factor `c`. -/
theorem not_exists_polyTime_approxNCP_of_P_ne_NP (F : Type) [Field F] [Finite F] [DecidableEq F]
    (c : ℝ) {α : Type} {enc : α ↪ List Bool} (hPneNP : P enc ≠ NP enc) :
    ¬ ∃ alg : NCPInstance F → ℕ,
      ComputableInPolyTime alg (encNCPInstance F) encNat ∧ ApproximatesNCP F (fun _ => c) alg := by
  rintro ⟨alg, halg, happrox⟩
  set m : ℕ := max 2 (Nat.ceil c)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hmR : 1 < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hcm : c ≤ (m : ℝ) := (Nat.le_ceil c).trans (by exact_mod_cast le_max_right 2 _)
  have hmem := mem_PromiseP_gapNCPWithFactor_of_approx halg (const m) (fun _ => by omega)
    happrox (fun _ => hcm)
  rw [← gapNCP_eq (m : ℝ) hmR.le] at hmem
  exact (gapNCP_npHard F hmR).notMem_PromiseP hPneNP hmem

/-- Polynomial-time computable integer upper envelope `B(n) = 2 ^ e(n)` sandwiching `quasiFactor ε`
between `quasiFactor ε n ≤ B(n) ≤ 2 ^ (2 * (log₂ n + 1) ^ (r / p))` with `1 - ε < r / p < 1`. -/
private theorem exists_polyTime_quasiEnvelope {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (B : ℕ → ℕ) (α : ℝ),
      ComputableInPolyTime B encUnary encNat ∧
      (∀ n, 1 ≤ B n) ∧
      0 ≤ α ∧ α < 1 ∧
      (∀ n, quasiFactor ε n ≤ (B n : ℝ)) ∧
      (∀ n, 2 ≤ n → (B n : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) * (Real.logb 2 (n : ℝ) + 1) ^ α)) := by
  set p : ℕ := Nat.ceil (4 / ε) + 1
  have hp_pos : 1 ≤ p := Nat.le_add_left 1 _
  have hpR : (4 / ε) < (p : ℝ) := by
    have h1 := Nat.le_ceil (4 / ε)
    have h2 : (Nat.ceil (4 / ε) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    linarith
  have hp_gt0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h1_lt : (1 : ℝ) < (ε / 4) * (p : ℝ) := by
    have := mul_lt_mul_of_pos_left hpR (show (0 : ℝ) < ε / 4 by linarith)
    have hsimp : (ε / 4) * (4 / ε) = 1 := by field_simp
    linarith
  set r : ℕ := Nat.floor ((1 - 3 * ε / 4) * (p : ℝ)) + 1
  have hr_ge : (1 - ε) * (p : ℝ) < (r : ℝ) := by
    have h1 : (1 - 3 * ε / 4) * (p : ℝ) < (r : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - 3 * ε / 4) * (p : ℝ))
      exact_mod_cast this
    have h2 : (1 - ε) * (p : ℝ) ≤ (1 - 3 * ε / 4) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hp_gt0.le
    linarith
  have hr_le : (r : ℝ) < (1 - ε / 2) * (p : ℝ) := by
    have hnn : 0 ≤ (1 - 3 * ε / 4) * (p : ℝ) := by
      have : 0 ≤ 1 - 3 * ε / 4 := by linarith
      exact mul_nonneg this hp_gt0.le
    have h1 : (Nat.floor ((1 - 3 * ε / 4) * (p : ℝ)) : ℝ) ≤ (1 - 3 * ε / 4) * (p : ℝ) :=
      Nat.floor_le hnn
    have h2 : (r : ℝ) = (Nat.floor ((1 - 3 * ε / 4) * (p : ℝ)) : ℝ) + 1 := by
      dsimp only [r]; push_cast; rfl
    linarith
  have hr_le_p : r ≤ p := by
    have hlt : (r : ℝ) < (p : ℝ) := by nlinarith
    exact le_of_lt (by exact_mod_cast hlt)
  set α : ℝ := (r : ℝ) / (p : ℝ)
  have hα_ge : 1 - ε ≤ α := by
    dsimp only [α]; rw [le_div_iff₀ hp_gt0]; linarith
  have hα0 : 0 ≤ α := by linarith
  have hα1 : α < 1 := by
    dsimp only [α]; rw [div_lt_one hp_gt0]; nlinarith
  -- Define `L n = Nat.log 2 (max 2 n) + 1` and `e n = least k ≤ L n with L n ^ r ≤ k ^ p`
  let L (n : ℕ) : ℕ := Nat.log 2 (max 2 n) + 1
  let e (n : ℕ) : ℕ :=
    ((List.range (L n + 1)).find? fun k => decide ((L n) ^ r ≤ k ^ p)).getD (L n)
  let B (n : ℕ) : ℕ := 2 ^ e n
  have hL_pt : ComputableInPolyTime L encUnary encUnary :=
    unary_add.comp ((unary_log_two.comp (unary_max.comp ((const 2).prod id'))).prod (const 1))
  have he_pt : ComputableInPolyTime e encUnary encUnary := by
    have hfind : ComputableInPolyTime
        (fun n => (List.range (L n + 1)).find? fun k => decide ((L n) ^ r ≤ k ^ p))
        encUnary (encOption encUnary) := by
      refine findWithInput (range.comp (unary_add.comp (hL_pt.prod (const 1)))) ?_
      have hLr : ComputableInPolyTime (fun q : ℕ × ℕ => (L q.1) ^ r)
          (encPair encUnary encUnary) encUnary :=
        (unary_pow r).comp (hL_pt.comp (fst encUnary encUnary))
      have hkp : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 ^ p)
          (encPair encUnary encUnary) encUnary :=
        (unary_pow p).comp (snd encUnary encUnary)
      exact unary_le.comp (hLr.prod hkp)
    exact optionGetDWithInput hfind hL_pt
  have hB_pt : ComputableInPolyTime B encUnary encNat := binary_two_pow.comp he_pt
  refine ⟨B, α, hB_pt, fun _ => Nat.one_le_two_pow, hα0, hα1, fun n => ?_, fun n hn => ?_⟩
  · -- Lower bound: `quasiFactor ε n ≤ 2 ^ e n`
    have hL_ge2 : 2 ≤ L n := by
      dsimp only [L]
      have : 1 ≤ Nat.log 2 (max 2 n) :=
        (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (le_max_left 2 n)
      omega
    have hsat_L : (L n) ^ r ≤ (L n) ^ p := Nat.pow_le_pow_right (by omega) hr_le_p
    have he_sat : (L n) ^ r ≤ (e n) ^ p := by
      dsimp only [e]
      cases h : (List.range (L n + 1)).find? fun k => decide ((L n) ^ r ≤ k ^ p) with
      | none => simpa using hsat_L
      | some k =>
        simpa using List.find?_some h
    have hlog_le_L : Real.logb 2 ((max 2 n : ℕ) : ℝ) ≤ (L n : ℝ) := by
      have hlt : ((max 2 n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L n) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by omega) (max 2 n)).le
      calc Real.logb 2 ((max 2 n : ℕ) : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (L n)) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < max 2 n)) hlt
        _ = (L n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hL_rpow_le_e : (L n : ℝ) ^ α ≤ (e n : ℝ) := by
      have he_satR : ((L n : ℝ) ^ r) ≤ ((e n : ℝ) ^ p) := by exact_mod_cast he_sat
      have h1 : ((L n : ℝ) ^ r) ^ ((1 : ℝ) / (p : ℝ)) ≤ ((e n : ℝ) ^ p) ^ ((1 : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow (by positivity) he_satR (by positivity)
      rw [← Real.rpow_natCast (L n : ℝ) r, ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_natCast (e n : ℝ) p, ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
      have hp_cancel : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp
      rw [hp_cancel, Real.rpow_one] at h1
      have hα_eq : (r : ℝ) * (1 / (p : ℝ)) = α := by dsimp only [α]; ring
      rwa [hα_eq] at h1
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := by
      rcases lt_or_ge n 2 with hn2 | hn2
      · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
        · simp
        · simp
      · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog_n_le_L : Real.logb 2 (n : ℝ) ≤ (L n : ℝ) := by
      rcases lt_or_ge n 2 with hn2 | hn2
      · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
        · simp only [Nat.cast_zero, Real.logb_zero]; positivity
        · simp only [Nat.cast_one, Real.logb_one]; positivity
      · have hmax : max 2 n = n := Nat.max_eq_right hn2
        simpa [hmax] using hlog_le_L
    have hL_ge1 : (1 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast (by omega : 1 ≤ L n)
    have hexp_le : (Real.logb 2 (n : ℝ)) ^ (1 - ε) ≤ (e n : ℝ) := by
      calc (Real.logb 2 (n : ℝ)) ^ (1 - ε)
          ≤ (L n : ℝ) ^ (1 - ε) := Real.rpow_le_rpow hlog_nn hlog_n_le_L (by linarith)
        _ ≤ (L n : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hL_ge1 hα_ge
        _ ≤ (e n : ℝ) := hL_rpow_le_e
    rw [quasiFactor_eq]
    dsimp only [B]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  · -- Upper bound: for `n ≥ 2`, `2 ^ e n ≤ 2 ^ (2 * (log₂ n + 1) ^ α)`
    have hL_ge2 : 2 ≤ L n := by
      dsimp only [L]
      have : 1 ≤ Nat.log 2 (max 2 n) :=
        (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (le_max_left 2 n)
      omega
    have hsat_L : (L n) ^ r ≤ (L n) ^ p := Nat.pow_le_pow_right (by omega) hr_le_p
    have he_min : e n ≤ L n ∧ (e n = 0 ∨ (e n - 1) ^ p < (L n) ^ r) := by
      dsimp only [e]
      cases h : (List.range (L n + 1)).find? fun k => decide ((L n) ^ r ≤ k ^ p) with
      | none =>
        have hfalse := List.find?_eq_none.1 h (L n) (List.mem_range.2 (Nat.lt_succ_self _))
        exact absurd (decide_eq_true hsat_L) hfalse
      | some k =>
        simp only [Option.getD_some]
        have hk_mem := List.mem_range.1 (List.mem_of_find?_eq_some h)
        refine ⟨by omega, ?_⟩
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · right
          -- Since `k` is the first element of `List.range (L n + 1)` passing the predicate,
          -- `k - 1` precedes `k` and fails the predicate.
          have hbef : ∀ m < k, decide ((L n) ^ r ≤ m ^ p) = false := by
            intro m hm
            have hprefix : List.range (L n + 1) =
                List.range k ++ List.range' k (L n + 1 - k) := by
              apply List.ext_getElem (by simp; omega)
              intro i hi _
              by_cases hik : i < k
              · rw [List.getElem_append_left (by simp; omega), List.getElem_range,
                  List.getElem_range]
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_range, List.getElem_range, List.getElem_range']
                omega
            rw [hprefix, List.find?_append] at h
            cases hleft : (List.range k).find? fun j => decide ((L n) ^ r ≤ j ^ p) with
            | none => exact Bool.eq_false_iff.2 (List.find?_eq_none.1 hleft m (List.mem_range.2 hm))
            | some j =>
              rw [hleft, Option.some_or] at h
              have hjk : j = k := Option.some.inj h
              have hj_lt : j < k := List.mem_range.1 (List.mem_of_find?_eq_some hleft)
              omega
          have hf := hbef (k - 1) (by omega)
          exact Nat.lt_of_not_le (of_decide_eq_false hf)
    have he_le : (e n : ℝ) ≤ (L n : ℝ) ^ α + 1 := by
      rcases he_min.2 with h0 | hlt
      · rw [h0, Nat.cast_zero]; positivity
      · have hltR : ((e n - 1 : ℕ) : ℝ) ^ p < (L n : ℝ) ^ r := by exact_mod_cast hlt
        have h1 : (((e n - 1 : ℕ) : ℝ) ^ p) ^ ((1 : ℝ) / (p : ℝ)) ≤
            ((L n : ℝ) ^ r) ^ ((1 : ℝ) / (p : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hltR.le (by positivity)
        rw [← Real.rpow_natCast _ p, ← Real.rpow_mul (Nat.cast_nonneg _),
          ← Real.rpow_natCast (L n : ℝ) r, ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
        have hp_cancel : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp
        have hα_eq : (r : ℝ) * (1 / (p : ℝ)) = α := by dsimp only [α]; ring
        rw [hp_cancel, Real.rpow_one, hα_eq] at h1
        have he1 : 1 ≤ e n := by
          by_contra h0
          have : e n = 0 := by omega
          have hsat0 : (L n) ^ r ≤ (0 : ℕ) ^ p := by
            dsimp only [e] at this ⊢
            cases h : (List.range (L n + 1)).find? fun k => decide ((L n) ^ r ≤ k ^ p) with
            | none => rw [h] at this; simp [L] at this
            | some k =>
              rw [h, Option.getD_some] at this; subst this
              simpa using List.find?_some h
          have : (0 : ℕ) ^ p = 0 := zero_pow (by omega)
          have hposL : 0 < (L n) ^ r := pow_pos (by omega) r
          omega
        rw [Nat.cast_sub he1, Nat.cast_one] at h1
        linarith
    have hL_le_log : (L n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
      have hmax : max 2 n = n := Nat.max_eq_right hn
      have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        calc (Nat.log 2 n : ℝ) = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 n) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          _ ≤ Real.logb 2 (n : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
      dsimp only [L]
      rw [hmax, Nat.cast_add, Nat.cast_one]
      linarith
    have hL_ge1 : (1 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast (by omega : 1 ≤ L n)
    have hL_rpow_ge1 : (1 : ℝ) ≤ (L n : ℝ) ^ α := Real.one_le_rpow hL_ge1 hα0
    have hexp_ub : (e n : ℝ) ≤ 2 * (Real.logb 2 (n : ℝ) + 1) ^ α := by
      calc (e n : ℝ) ≤ (L n : ℝ) ^ α + 1 := he_le
        _ ≤ (L n : ℝ) ^ α + (L n : ℝ) ^ α := by linarith
        _ = 2 * (L n : ℝ) ^ α := by ring
        _ ≤ 2 * (Real.logb 2 (n : ℝ) + 1) ^ α :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hL_le_log hα0) (by norm_num)
    dsimp only [B]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ub

private theorem P_subset_QP {α : Type} (enc : α ↪ List Bool) : P enc ⊆ QP enc := by
  intro A hA
  obtain ⟨f, hf, hiff⟩ := mem_P.1 hA
  obtain ⟨T, S, hT, hS, hfO⟩ := hf.exists_computableInO
  obtain ⟨cT, dT, hTle⟩ := hT.exists_le
  obtain ⟨cS, dS, hSle⟩ := hS.exists_le
  set c := max cT cS + 1
  set d := max dT dS
  have hAeq : A = {a | f a = true} := Set.ext hiff
  have hmem : A ∈ DTIME enc (fun n => c * (n + 1) ^ d) := by
    rw [hAeq]
    refine setOf_mem_DTIME_of_computableInO
      (hfO.mono_le (T' := fun a => c * ((enc a).length + 1) ^ d)
        (S' := fun a => c * ((enc a).length + 1) ^ d) ?_ ?_)
      (fun _ => le_rfl)
    · intro a
      exact (hTle a).trans (Nat.mul_le_mul (le_trans (le_max_left _ _) (Nat.le_succ _))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    · intro a
      exact (hSle a).trans (Nat.mul_le_mul (le_trans (le_max_right _ _) (Nat.le_succ _))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
  rw [mem_QP_iff]
  refine ⟨d + 1, DTIME_mono_of_eventually_le ?_ hmem⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (c + d + 2), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (pow_pos (by omega) _) hn)
  have hlog : c + d + 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) hn0).2 hn
  have hL : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hc : c ≤ 2 ^ (Nat.log 2 n + 1) := le_trans (by omega) Nat.lt_two_pow_self.le
  calc c * (n + 1) ^ d
      ≤ 2 ^ (Nat.log 2 n + 1) * (2 ^ (Nat.log 2 n + 1)) ^ d :=
        Nat.mul_le_mul hc (Nat.pow_le_pow_left hL d)
    _ = 2 ^ ((d + 1) * (Nat.log 2 n + 1)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ ((Nat.log 2 n + 1) ^ (d + 1)) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have h1 : d + 1 ≤ (Nat.log 2 n + 1) ^ d := by
          rcases Nat.eq_zero_or_pos d with hd0 | hd
          · rw [hd0]; simp
          · exact le_trans (by omega) (Nat.le_self_pow (by omega) _)
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ h1

/-- **Direct quasipolynomial inapproximability of MDP (`main.tex:125-136`)**:
assuming `NP ⊈ QP`, for every finite field `F` and every constant `ε > 0`, there is no
polynomial-time algorithm that approximates MDP within factor `2 ^ (log₂ N) ^ (1 - ε)`. -/
theorem not_exists_polyTime_quasiApproxMDP_of_NP_not_subset_QP (F : Type) [Field F] [Finite F]
    [DecidableEq F] {ε : ℝ} (hε : 0 < ε) {α : Type} {enc : α ↪ List Bool}
    (hNP : ¬ NP enc ⊆ QP enc) :
    ¬ ∃ alg : MDPInstance F → ℕ,
      ComputableInPolyTime alg (encMDPInstance F) encNat ∧
      ApproximatesMDP F (quasiFactor ε) alg := by
  rintro ⟨alg, halg, happrox⟩
  by_cases hε1 : 1 ≤ ε
  · have hq2 : ∀ n, quasiFactor ε n ≤ ((2 : ℕ) : ℝ) := fun n => by
      simpa using quasiFactor_le_two_of_one_le hε1 n
    have hmem := mem_PromiseP_gapMDPWithFactor_of_approx halg (const 2) (fun _ => by omega)
      happrox hq2
    have hmem2 : GapMDP F 2 (by norm_num) ∈ PromiseP (encGapMDP F) := by
      rw [gapMDP_eq]
      convert hmem using 2
    have hNPsubP : NP enc ⊆ P enc :=
      (gapMDP_npHard F (show (1 : ℝ) < 2 by norm_num)).NP_subset_P_of_mem_PromiseP hmem2 enc
    exact hNP (hNPsubP.trans (P_subset_QP enc))
  · push Not at hε1
    obtain ⟨B, αB, hB_pt, hB1, hα0, hα1, hγB, hB_ub⟩ := exists_polyTime_quasiEnvelope hε hε1
    have hmem := mem_PromiseP_gapMDPWithFactor_of_approx halg hB_pt hB1 happrox hγB
    have hhard : QuasiNPHard (encGapMDP F)
        (GapMDPWithFactor F (fun n => (B n : ℝ)) (fun n => by exact_mod_cast hB1 n)) :=
      (distGapMDPWithFactor_quasiNPHard_of_rpow_bound F (hγ := fun n => by exact_mod_cast hB1 n)
          hα0 hα1 hB_ub).trans_poly
        ⟨id, ComputableInPolyTime.id',
          fun _ h => by
            rw [mem_distGapMDPWithFactor_yes] at h
            rw [mem_gapMDPWithFactor_yes]
            obtain ⟨hnt, _, v, hv, hv0, hv_le, _⟩ := h
            exact ⟨hnt, v, hv, hv0, hv_le⟩,
          fun _ h => by
            rw [mem_distGapMDPWithFactor_no] at h
            rw [mem_gapMDPWithFactor_no]
            exact ⟨h.1, h.2.2⟩⟩
    exact hhard.notMem_PromiseP hNP hmem

/-- **Direct quasipolynomial inapproximability of NCP (`main.tex:138-145`)**:
assuming `NP ⊈ QP`, for every finite field `F` and every constant `ε > 0`, there is no
polynomial-time algorithm that approximates NCP within factor `2 ^ (log₂ N) ^ (1 - ε)`. -/
theorem not_exists_polyTime_quasiApproxNCP_of_NP_not_subset_QP (F : Type) [Field F] [Finite F]
    [DecidableEq F] {ε : ℝ} (hε : 0 < ε) {α : Type} {enc : α ↪ List Bool}
    (hNP : ¬ NP enc ⊆ QP enc) :
    ¬ ∃ alg : NCPInstance F → ℕ,
      ComputableInPolyTime alg (encNCPInstance F) encNat ∧
      ApproximatesNCP F (quasiFactor ε) alg := by
  rintro ⟨alg, halg, happrox⟩
  by_cases hε1 : 1 ≤ ε
  · have hq2 : ∀ n, quasiFactor ε n ≤ ((2 : ℕ) : ℝ) := fun n => by
      simpa using quasiFactor_le_two_of_one_le hε1 n
    have hmem := mem_PromiseP_gapNCPWithFactor_of_approx halg (const 2) (fun _ => by omega)
      happrox hq2
    have hmem2 : GapNCP F 2 (by norm_num) ∈ PromiseP (encGapNCP F) := by
      rw [gapNCP_eq]
      convert hmem using 2
    have hNPsubP : NP enc ⊆ P enc :=
      (gapNCP_npHard F (show (1 : ℝ) < 2 by norm_num)).NP_subset_P_of_mem_PromiseP hmem2 enc
    exact hNP (hNPsubP.trans (P_subset_QP enc))
  · push Not at hε1
    obtain ⟨B, αB, hB_pt, hB1, hα0, hα1, hγB, hB_ub⟩ := exists_polyTime_quasiEnvelope hε hε1
    have hmem := mem_PromiseP_gapNCPWithFactor_of_approx halg hB_pt hB1 happrox hγB
    have hhard : QuasiNPHard (encGapNCP F)
        (GapNCPWithFactor F (fun n => (B n : ℝ)) (fun n => by exact_mod_cast hB1 n)) :=
      (distGapMDPWithFactor_quasiNPHard_of_rpow_bound F (hγ := fun n => by exact_mod_cast hB1 n)
          hα0 hα1 hB_ub).trans_poly
        (polyTimeReducible_distGapMDP_gapNCP F (fun n => (B n : ℝ))
          (fun n => by exact_mod_cast hB1 n))
    exact hhard.notMem_PromiseP hNP hmem

end Papers.arxiv_2503_11131
