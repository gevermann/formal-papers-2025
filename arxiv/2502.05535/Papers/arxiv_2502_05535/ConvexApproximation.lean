module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Juhwan Lee,
   Jungwoo Lee, Jung-Bin Kim, Wonjae Shin, H. Vincent Poor, "Rate-Matching Framework for
   RSMA-Enabled Multibeam LEO Satellite Communications", arXiv:2502.05535 (v1),
   https://arxiv.org/abs/2502.05535v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05535/README.md.
-/

public import Papers.arxiv_2502_05535.SignalAndRates
public import Papers.arxiv_2502_05535.QuadOverLinAndSOC
public import Papers.arxiv_2502_05535.OptimizationProblems

/-!
# Convex SCA Subproblem, Soundness, and Iterate Persistence for RSMA Rate Matching

This module formalizes the successive convex approximation (SCA) subproblem `P₅`, its convexity,
its inner-approximation soundness relative to the nonconvex auxiliary rate-matching problem `P₄`,
and iterate persistence across SCA iterations for rate-splitting multiple access (RSMA) multibeam
low-Earth-orbit (LEO) satellite communications:

1. **SCA decision-variable vector space (`SCAVariables`)**: bundles the RSMA precoding matrix
   `P = [p_c, p_1, ..., p_K]`, common-rate shares `C_k`, private-rate slacks `α_{p,k}`, and
   common/private SINR slacks `a_{c,k}`, `b_{p,k}` into a real vector space (`AddCommGroup` and
   `Module ℝ`).
2. **Convexity of `P₅` (`convexOn_scaObjective`, `convex_feasibleSetP5`)**: proves global
   convexity of the regularized rate-matching and transmit-power objective `scaObjective` for
   `0 ≤ η ≤ 1`, and convexity of the linearized quadratic-over-linear and second-order cone (SOC)
   feasible set `feasibleSetP5` for arbitrary reference points and channel parameters.
3. **Inner-approximation soundness (`P₅ ⊆ P₄`)**: proves strict positivity propagation of the
   SINR slacks (`commonSinrSlack_pos_of_isFeasibleP5`, `privSinrSlack_pos_of_isFeasibleP5`),
   feasibility inclusion `isFeasibleP4Vars_of_isFeasibleP5` (and its equivalence with
   `OptimizationProblems.IsFeasibleP4`), and achievable ergodic GMI rate bounds
   (`sum_commonShare_le_commonRate_of_isFeasibleP5`,
   `privRateSlack_le_privateRate_of_isFeasibleP5`).
4. **Iterate persistence / self-feasibility (`isFeasibleP5_self_of_p4Vars`, `isFeasibleP5_self`)**:
   proves that every positive-SINR feasible point of `P₄` — and in particular every feasible
   solution `x` of `P₅` around a positive-SINR reference iterate — is feasible for the next SCA
   subproblem centered at `x`.

## Main declarations

* `Papers.arxiv_2502_05535.SCAVariables`: decision-variable structure
  `(precoder, commonShare, privRateSlack, commonSinrSlack, privSinrSlack)` with real vector space
  instances.
* `Papers.arxiv_2502_05535.scaObjective`, `Papers.arxiv_2502_05535.scaObjective_def`,
  `Papers.arxiv_2502_05535.scaObjective_nonneg`,
  `Papers.arxiv_2502_05535.convexOn_scaObjective`: regularized rate-matching and total-power
  objective and its global convexity for `0 ≤ η ≤ 1`.
* `Papers.arxiv_2502_05535.IsFeasibleP5`, `Papers.arxiv_2502_05535.isFeasibleP5_def`,
  `Papers.arxiv_2502_05535.isFeasibleP5_iff`, `Papers.arxiv_2502_05535.feasibleSetP5`,
  `Papers.arxiv_2502_05535.feasibleSetP5_def`, `Papers.arxiv_2502_05535.mem_feasibleSetP5_iff`,
  `Papers.arxiv_2502_05535.convex_feasibleSetP5`: feasibility predicate and convex feasible set
  of the SCA subproblem `P₅`.
* `Papers.arxiv_2502_05535.IsFeasibleP4Vars`, `Papers.arxiv_2502_05535.isFeasibleP4Vars_def`,
  `Papers.arxiv_2502_05535.isFeasibleP4Vars_iff`,
  `Papers.arxiv_2502_05535.isFeasibleP4Vars_iff_isFeasibleP4`,
  `Papers.arxiv_2502_05535.feasibleSetP4Vars`,
  `Papers.arxiv_2502_05535.feasibleSetP4Vars_def`,
  `Papers.arxiv_2502_05535.mem_feasibleSetP4Vars_iff`: feasibility predicate and feasible set of
  the auxiliary problem `P₄` on `SCAVariables`.
* `Papers.arxiv_2502_05535.commonSinrSlack_pos_of_isFeasibleP5`,
  `Papers.arxiv_2502_05535.privSinrSlack_pos_of_isFeasibleP5`,
  `Papers.arxiv_2502_05535.isFeasibleP4Vars_of_isFeasibleP5`,
  `Papers.arxiv_2502_05535.feasibleSetP5_subset_feasibleSetP4Vars`,
  `Papers.arxiv_2502_05535.sum_commonShare_le_commonRate_of_isFeasibleP5`,
  `Papers.arxiv_2502_05535.privRateSlack_le_privateRate_of_isFeasibleP5`,
  `Papers.arxiv_2502_05535.totalUserRate_le_of_isFeasibleP5`: inner-approximation soundness and
  rate decodability guarantees.
* `Papers.arxiv_2502_05535.isFeasibleP5_self_of_p4Vars`,
  `Papers.arxiv_2502_05535.isFeasibleP5_self`,
  `Papers.arxiv_2502_05535.mem_feasibleSetP5_self`: iterate persistence across SCA steps.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2502.05535v1`, Section III,
`\subsection{Proposed RSMA-Based Rate-Matching Framework}`, lines 714–906):

* Problem `P₄` (`Eq. (23)`, `\label{PF4CST1}`–`\label{PF4CST5}`): `IsFeasibleP4Vars`,
  `feasibleSetP4Vars`, `isFeasibleP4Vars_iff_isFeasibleP4`.
* Linearized SINR and SOC rate constraints and Problem `P₅` (`Eq. (32)`, lines 839–862):
  `SCAVariables`, `scaObjective`, `IsFeasibleP5`, `feasibleSetP5`, `convexOn_scaObjective`,
  `convex_feasibleSetP5`, `isFeasibleP4Vars_of_isFeasibleP5`.
* `Remark 4` (`\textbf{(Convergence analysis)}`, line 903): `isFeasibleP5_self_of_p4Vars`,
  `isFeasibleP5_self`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_05535

/-! ### SCA Decision-Variable Real Vector Space -/

/-- Decision-variable vector `x = (P, c, α_p, a_c, b_p)` for the RSMA rate-matching successive
convex approximation framework. -/
@[ext]
structure SCAVariables (ι κ : Type*) where
  /-- RSMA precoding matrix `P = [p_c, p_1, ..., p_K]`. -/
  precoder : RSMAPrecoder ι κ
  /-- Common-rate portions `C_k` allocated to each user `k : κ`. -/
  commonShare : κ → ℝ
  /-- Private-rate slack variables `α_{p,k}` for each user `k : κ`. -/
  privRateSlack : κ → ℝ
  /-- Common-stream SINR slack variables `a_{c,k}` for each user `k : κ`. -/
  commonSinrSlack : κ → ℝ
  /-- Private-stream SINR slack variables `b_{p,k}` for each user `k : κ`. -/
  privSinrSlack : κ → ℝ

namespace SCAVariables

section Algebraic

variable {ι κ : Type*}

/-- Zero decision-variable vector in `SCAVariables ι κ`. -/
instance instZero : Zero (SCAVariables ι κ) :=
  ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- Entrywise addition on `SCAVariables ι κ`. -/
instance instAdd : Add (SCAVariables ι κ) :=
  ⟨fun x y ↦
    ⟨x.precoder + y.precoder, x.commonShare + y.commonShare, x.privRateSlack + y.privRateSlack,
      x.commonSinrSlack + y.commonSinrSlack, x.privSinrSlack + y.privSinrSlack⟩⟩

/-- Entrywise negation on `SCAVariables ι κ`. -/
instance instNeg : Neg (SCAVariables ι κ) :=
  ⟨fun x ↦
    ⟨-x.precoder, -x.commonShare, -x.privRateSlack, -x.commonSinrSlack, -x.privSinrSlack⟩⟩

/-- Entrywise subtraction on `SCAVariables ι κ`. -/
instance instSub : Sub (SCAVariables ι κ) :=
  ⟨fun x y ↦
    ⟨x.precoder - y.precoder, x.commonShare - y.commonShare, x.privRateSlack - y.privRateSlack,
      x.commonSinrSlack - y.commonSinrSlack, x.privSinrSlack - y.privSinrSlack⟩⟩

/-- Natural-number scalar multiplication on `SCAVariables ι κ`. -/
noncomputable instance instSMulNat : SMul ℕ (SCAVariables ι κ) :=
  ⟨fun n x ↦
    ⟨n • x.precoder, n • x.commonShare, n • x.privRateSlack,
      n • x.commonSinrSlack, n • x.privSinrSlack⟩⟩

/-- Integer scalar multiplication on `SCAVariables ι κ`. -/
noncomputable instance instSMulInt : SMul ℤ (SCAVariables ι κ) :=
  ⟨fun z x ↦
    ⟨z • x.precoder, z • x.commonShare, z • x.privRateSlack,
      z • x.commonSinrSlack, z • x.privSinrSlack⟩⟩

/-- Real scalar multiplication on `SCAVariables ι κ`. -/
noncomputable instance instSMulReal : SMul ℝ (SCAVariables ι κ) :=
  ⟨fun r x ↦
    ⟨r • x.precoder, r • x.commonShare, r • x.privRateSlack,
      r • x.commonSinrSlack, r • x.privSinrSlack⟩⟩

/-- Precoder component of `0 : SCAVariables ι κ`. -/
@[simp, grind =]
theorem zero_precoder : (0 : SCAVariables ι κ).precoder = 0 :=
  rfl

/-- Common-share component of `0 : SCAVariables ι κ`. -/
@[simp, grind =]
theorem zero_commonShare : (0 : SCAVariables ι κ).commonShare = 0 :=
  rfl

/-- Private-rate slack component of `0 : SCAVariables ι κ`. -/
@[simp, grind =]
theorem zero_privRateSlack : (0 : SCAVariables ι κ).privRateSlack = 0 :=
  rfl

/-- Common-SINR slack component of `0 : SCAVariables ι κ`. -/
@[simp, grind =]
theorem zero_commonSinrSlack : (0 : SCAVariables ι κ).commonSinrSlack = 0 :=
  rfl

/-- Private-SINR slack component of `0 : SCAVariables ι κ`. -/
@[simp, grind =]
theorem zero_privSinrSlack : (0 : SCAVariables ι κ).privSinrSlack = 0 :=
  rfl

/-- Precoder component of `x + y`. -/
@[simp, grind =]
theorem add_precoder (x y : SCAVariables ι κ) :
    (x + y).precoder = x.precoder + y.precoder :=
  rfl

/-- Common-share component of `x + y`. -/
@[simp, grind =]
theorem add_commonShare (x y : SCAVariables ι κ) :
    (x + y).commonShare = x.commonShare + y.commonShare :=
  rfl

/-- Private-rate slack component of `x + y`. -/
@[simp, grind =]
theorem add_privRateSlack (x y : SCAVariables ι κ) :
    (x + y).privRateSlack = x.privRateSlack + y.privRateSlack :=
  rfl

/-- Common-SINR slack component of `x + y`. -/
@[simp, grind =]
theorem add_commonSinrSlack (x y : SCAVariables ι κ) :
    (x + y).commonSinrSlack = x.commonSinrSlack + y.commonSinrSlack :=
  rfl

/-- Private-SINR slack component of `x + y`. -/
@[simp, grind =]
theorem add_privSinrSlack (x y : SCAVariables ι κ) :
    (x + y).privSinrSlack = x.privSinrSlack + y.privSinrSlack :=
  rfl

/-- Precoder component of `-x`. -/
@[simp, grind =]
theorem neg_precoder (x : SCAVariables ι κ) : (-x).precoder = -x.precoder :=
  rfl

/-- Common-share component of `-x`. -/
@[simp, grind =]
theorem neg_commonShare (x : SCAVariables ι κ) : (-x).commonShare = -x.commonShare :=
  rfl

/-- Private-rate slack component of `-x`. -/
@[simp, grind =]
theorem neg_privRateSlack (x : SCAVariables ι κ) : (-x).privRateSlack = -x.privRateSlack :=
  rfl

/-- Common-SINR slack component of `-x`. -/
@[simp, grind =]
theorem neg_commonSinrSlack (x : SCAVariables ι κ) :
    (-x).commonSinrSlack = -x.commonSinrSlack :=
  rfl

/-- Private-SINR slack component of `-x`. -/
@[simp, grind =]
theorem neg_privSinrSlack (x : SCAVariables ι κ) : (-x).privSinrSlack = -x.privSinrSlack :=
  rfl

/-- Precoder component of `x - y`. -/
@[simp, grind =]
theorem sub_precoder (x y : SCAVariables ι κ) :
    (x - y).precoder = x.precoder - y.precoder :=
  rfl

/-- Common-share component of `x - y`. -/
@[simp, grind =]
theorem sub_commonShare (x y : SCAVariables ι κ) :
    (x - y).commonShare = x.commonShare - y.commonShare :=
  rfl

/-- Private-rate slack component of `x - y`. -/
@[simp, grind =]
theorem sub_privRateSlack (x y : SCAVariables ι κ) :
    (x - y).privRateSlack = x.privRateSlack - y.privRateSlack :=
  rfl

/-- Common-SINR slack component of `x - y`. -/
@[simp, grind =]
theorem sub_commonSinrSlack (x y : SCAVariables ι κ) :
    (x - y).commonSinrSlack = x.commonSinrSlack - y.commonSinrSlack :=
  rfl

/-- Private-SINR slack component of `x - y`. -/
@[simp, grind =]
theorem sub_privSinrSlack (x y : SCAVariables ι κ) :
    (x - y).privSinrSlack = x.privSinrSlack - y.privSinrSlack :=
  rfl

/-- Precoder component of `n • x` for `n : ℕ`. -/
@[simp, grind =]
theorem nsmul_precoder (n : ℕ) (x : SCAVariables ι κ) : (n • x).precoder = n • x.precoder :=
  rfl

/-- Common-share component of `n • x` for `n : ℕ`. -/
@[simp, grind =]
theorem nsmul_commonShare (n : ℕ) (x : SCAVariables ι κ) :
    (n • x).commonShare = n • x.commonShare :=
  rfl

/-- Private-rate slack component of `n • x` for `n : ℕ`. -/
@[simp, grind =]
theorem nsmul_privRateSlack (n : ℕ) (x : SCAVariables ι κ) :
    (n • x).privRateSlack = n • x.privRateSlack :=
  rfl

/-- Common-SINR slack component of `n • x` for `n : ℕ`. -/
@[simp, grind =]
theorem nsmul_commonSinrSlack (n : ℕ) (x : SCAVariables ι κ) :
    (n • x).commonSinrSlack = n • x.commonSinrSlack :=
  rfl

/-- Private-SINR slack component of `n • x` for `n : ℕ`. -/
@[simp, grind =]
theorem nsmul_privSinrSlack (n : ℕ) (x : SCAVariables ι κ) :
    (n • x).privSinrSlack = n • x.privSinrSlack :=
  rfl

/-- Precoder component of `z • x` for `z : ℤ`. -/
@[simp, grind =]
theorem zsmul_precoder (z : ℤ) (x : SCAVariables ι κ) : (z • x).precoder = z • x.precoder :=
  rfl

/-- Common-share component of `z • x` for `z : ℤ`. -/
@[simp, grind =]
theorem zsmul_commonShare (z : ℤ) (x : SCAVariables ι κ) :
    (z • x).commonShare = z • x.commonShare :=
  rfl

/-- Private-rate slack component of `z • x` for `z : ℤ`. -/
@[simp, grind =]
theorem zsmul_privRateSlack (z : ℤ) (x : SCAVariables ι κ) :
    (z • x).privRateSlack = z • x.privRateSlack :=
  rfl

/-- Common-SINR slack component of `z • x` for `z : ℤ`. -/
@[simp, grind =]
theorem zsmul_commonSinrSlack (z : ℤ) (x : SCAVariables ι κ) :
    (z • x).commonSinrSlack = z • x.commonSinrSlack :=
  rfl

/-- Private-SINR slack component of `z • x` for `z : ℤ`. -/
@[simp, grind =]
theorem zsmul_privSinrSlack (z : ℤ) (x : SCAVariables ι κ) :
    (z • x).privSinrSlack = z • x.privSinrSlack :=
  rfl

/-- Precoder component of `r • x` for `r : ℝ`. -/
@[simp, grind =]
theorem smul_precoder (r : ℝ) (x : SCAVariables ι κ) : (r • x).precoder = r • x.precoder :=
  rfl

/-- Common-share component of `r • x` for `r : ℝ`. -/
@[simp, grind =]
theorem smul_commonShare (r : ℝ) (x : SCAVariables ι κ) :
    (r • x).commonShare = r • x.commonShare :=
  rfl

/-- Private-rate slack component of `r • x` for `r : ℝ`. -/
@[simp, grind =]
theorem smul_privRateSlack (r : ℝ) (x : SCAVariables ι κ) :
    (r • x).privRateSlack = r • x.privRateSlack :=
  rfl

/-- Common-SINR slack component of `r • x` for `r : ℝ`. -/
@[simp, grind =]
theorem smul_commonSinrSlack (r : ℝ) (x : SCAVariables ι κ) :
    (r • x).commonSinrSlack = r • x.commonSinrSlack :=
  rfl

/-- Private-SINR slack component of `r • x` for `r : ℝ`. -/
@[simp, grind =]
theorem smul_privSinrSlack (r : ℝ) (x : SCAVariables ι κ) :
    (r • x).privSinrSlack = r • x.privSinrSlack :=
  rfl

/-- Additive commutative group structure on `SCAVariables ι κ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (SCAVariables ι κ) where
  add_assoc x y z := SCAVariables.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := SCAVariables.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero x := SCAVariables.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero x := SCAVariables.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
    (zero_nsmul _)
  nsmul_succ n x := SCAVariables.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
    (succ_nsmul _ _) (succ_nsmul _ _)
  neg_add_cancel x := SCAVariables.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := SCAVariables.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul := (· • ·)
  zsmul_zero' x := SCAVariables.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
    (zero_zsmul _)
  zsmul_succ' n x := SCAVariables.ext (by simp [add_smul, add_comm])
    (by simp [add_smul, add_comm]) (by simp [add_smul, add_comm])
    (by simp [add_smul, add_comm]) (by simp [add_smul, add_comm])
  zsmul_neg' n x := SCAVariables.ext (by simp [← neg_smul, Int.negSucc_eq])
    (by ext k; simp [Int.negSucc_eq]; ring) (by ext k; simp [Int.negSucc_eq]; ring)
    (by ext k; simp [Int.negSucc_eq]; ring) (by ext k; simp [Int.negSucc_eq]; ring)
  add_comm x y := SCAVariables.ext (add_comm x.precoder y.precoder)
    (add_comm x.commonShare y.commonShare) (add_comm x.privRateSlack y.privRateSlack)
    (add_comm x.commonSinrSlack y.commonSinrSlack) (add_comm x.privSinrSlack y.privSinrSlack)

/-- Real vector space structure on `SCAVariables ι κ`. -/
noncomputable instance instModuleReal : Module ℝ (SCAVariables ι κ) where
  one_smul x := SCAVariables.ext (one_smul ℝ x.precoder) (one_smul ℝ x.commonShare)
    (one_smul ℝ x.privRateSlack) (one_smul ℝ x.commonSinrSlack) (one_smul ℝ x.privSinrSlack)
  mul_smul r s x := SCAVariables.ext (mul_smul r s x.precoder) (mul_smul r s x.commonShare)
    (mul_smul r s x.privRateSlack) (mul_smul r s x.commonSinrSlack)
    (mul_smul r s x.privSinrSlack)
  smul_zero r := SCAVariables.ext (smul_zero r) (smul_zero r) (smul_zero r) (smul_zero r)
    (smul_zero r)
  smul_add r x y := SCAVariables.ext (smul_add r x.precoder y.precoder)
    (smul_add r x.commonShare y.commonShare) (smul_add r x.privRateSlack y.privRateSlack)
    (smul_add r x.commonSinrSlack y.commonSinrSlack)
    (smul_add r x.privSinrSlack y.privSinrSlack)
  add_smul r s x := SCAVariables.ext (add_smul r s x.precoder) (add_smul r s x.commonShare)
    (add_smul r s x.privRateSlack) (add_smul r s x.commonSinrSlack)
    (add_smul r s x.privSinrSlack)
  zero_smul x := SCAVariables.ext (zero_smul ℝ x.precoder) (zero_smul ℝ x.commonShare)
    (zero_smul ℝ x.privRateSlack) (zero_smul ℝ x.commonSinrSlack) (zero_smul ℝ x.privSinrSlack)

end Algebraic

end SCAVariables

/-! ### SCA Objective, Subproblem `P₅`, and Auxiliary Problem `P₄` -/

/-- Regularized rate-matching and total-power objective function of the SCA subproblem `P₅`
(`Eq. (32)`):
`η * ∑ j, (rTarget j - (x.commonShare j + x.privRateSlack j)) ^ 2 + (1 - η) * ‖x.precoder‖ ^ 2`.
-/
noncomputable def scaObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rTarget : κ → ℝ) (η : ℝ) (x : SCAVariables ι κ) : ℝ :=
  η * ∑ j : κ, (rTarget j - (x.commonShare j + x.privRateSlack j)) ^ 2 +
    (1 - η) * ‖x.precoder‖ ^ 2

/-- Definitional unfolding lemma for `scaObjective`. -/
theorem scaObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rTarget : κ → ℝ) (η : ℝ) (x : SCAVariables ι κ) :
    scaObjective rTarget η x =
      η * ∑ j : κ, (rTarget j - (x.commonShare j + x.privRateSlack j)) ^ 2 +
        (1 - η) * ‖x.precoder‖ ^ 2 :=
  rfl

/-- Evaluation of `scaObjective` at zero target demands. -/
@[simp, grind =]
theorem scaObjective_zero_target {ι κ : Type*} [Fintype ι] [Fintype κ]
    (η : ℝ) (x : SCAVariables ι κ) :
    scaObjective (0 : κ → ℝ) η x =
      η * ∑ j : κ, (x.commonShare j + x.privRateSlack j) ^ 2 + (1 - η) * ‖x.precoder‖ ^ 2 := by
  simp only [scaObjective_def, Pi.zero_apply, zero_sub, even_two, Even.neg_pow]

/-- Evaluation of `scaObjective` at pure power-minimization weight `η = 0`. -/
@[simp, grind =]
theorem scaObjective_zero_weight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rTarget : κ → ℝ) (x : SCAVariables ι κ) :
    scaObjective rTarget 0 x = ‖x.precoder‖ ^ 2 := by
  simp [scaObjective_def]

/-- Evaluation of `scaObjective` at pure rate-matching weight `η = 1`. -/
@[simp, grind =]
theorem scaObjective_one_weight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rTarget : κ → ℝ) (x : SCAVariables ι κ) :
    scaObjective rTarget 1 x =
      ∑ j : κ, (rTarget j - (x.commonShare j + x.privRateSlack j)) ^ 2 := by
  simp [scaObjective_def]

/-- Evaluation of `scaObjective` at the zero decision-variable vector. -/
@[simp, grind =]
theorem scaObjective_zero_vars {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rTarget : κ → ℝ) (η : ℝ) :
    scaObjective rTarget η (0 : SCAVariables ι κ) = η * ∑ j : κ, rTarget j ^ 2 := by
  simp [scaObjective_def]

/-- Nonnegativity of `scaObjective` for `0 ≤ η ≤ 1`. -/
theorem scaObjective_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rTarget : κ → ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (x : SCAVariables ι κ) :
    0 ≤ scaObjective rTarget η x := by
  rw [scaObjective_def]
  have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  positivity

/-- Agreement between `scaObjective` and `regObjective` on unpacked `SCAVariables`. -/
theorem scaObjective_eq_regObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rTarget : κ → ℝ) (η : ℝ) (x : SCAVariables ι κ) :
    scaObjective rTarget η x =
      regObjective rTarget η x.precoder x.commonShare x.privRateSlack :=
  rfl

/-- Feasibility predicate for the convex SCA rate-matching subproblem `P₅` (`Eq. (32)`)
linearized around reference iterate `ref`. -/
noncomputable def IsFeasibleP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (ref x : SCAVariables ι κ) : Prop :=
  (∀ k : κ, 0 ≤ x.commonShare k) ∧
    (∀ m : ι, perFeedPower x.precoder m ≤ Pt / Fintype.card ι) ∧
    (∀ k : κ, 0 ≤ x.commonSinrSlack k ∧ 0 ≤ x.privSinrSlack k ∧ 0 ≤ x.privRateSlack k) ∧
    (∀ k : κ, commonInterference (hHat k) δfb δce x.precoder + σnSq ≤
      quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) ref.precoder.common
        (ref.commonSinrSlack k) x.precoder.common (x.commonSinrSlack k)) ∧
    (∀ k : κ, privateInterference (hHat k) δfb δce k x.precoder + σnSq ≤
      quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) (ref.precoder.priv k)
        (ref.privSinrSlack k) (x.precoder.priv k) (x.privSinrSlack k)) ∧
    (∀ k : κ, IsSOCRateBound (ref.commonSinrSlack k) (x.commonSinrSlack k)
      ((∑ j : κ, x.commonShare j) * Real.log 2)) ∧
    (∀ k : κ, IsSOCRateBound (ref.privSinrSlack k) (x.privSinrSlack k)
      (x.privRateSlack k * Real.log 2))

/-- Definitional unfolding lemma for `IsFeasibleP5`. -/
theorem isFeasibleP5_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (ref x : SCAVariables ι κ) :
    IsFeasibleP5 hHat δfb δce σnSq Pt ref x =
      ((∀ k : κ, 0 ≤ x.commonShare k) ∧
        (∀ m : ι, perFeedPower x.precoder m ≤ Pt / Fintype.card ι) ∧
        (∀ k : κ, 0 ≤ x.commonSinrSlack k ∧ 0 ≤ x.privSinrSlack k ∧ 0 ≤ x.privRateSlack k) ∧
        (∀ k : κ, commonInterference (hHat k) δfb δce x.precoder + σnSq ≤
          quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) ref.precoder.common
            (ref.commonSinrSlack k) x.precoder.common (x.commonSinrSlack k)) ∧
        (∀ k : κ, privateInterference (hHat k) δfb δce k x.precoder + σnSq ≤
          quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) (ref.precoder.priv k)
            (ref.privSinrSlack k) (x.precoder.priv k) (x.privSinrSlack k)) ∧
        (∀ k : κ, IsSOCRateBound (ref.commonSinrSlack k) (x.commonSinrSlack k)
          ((∑ j : κ, x.commonShare j) * Real.log 2)) ∧
        (∀ k : κ, IsSOCRateBound (ref.privSinrSlack k) (x.privSinrSlack k)
          (x.privRateSlack k * Real.log 2))) :=
  rfl

/-- Characterization of `IsFeasibleP5` in terms of its seven constraint families. -/
@[simp, grind =]
theorem isFeasibleP5_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (ref x : SCAVariables ι κ) :
    IsFeasibleP5 hHat δfb δce σnSq Pt ref x ↔
      (∀ k : κ, 0 ≤ x.commonShare k) ∧
        (∀ m : ι, perFeedPower x.precoder m ≤ Pt / Fintype.card ι) ∧
        (∀ k : κ, 0 ≤ x.commonSinrSlack k ∧ 0 ≤ x.privSinrSlack k ∧ 0 ≤ x.privRateSlack k) ∧
        (∀ k : κ, commonInterference (hHat k) δfb δce x.precoder + σnSq ≤
          quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) ref.precoder.common
            (ref.commonSinrSlack k) x.precoder.common (x.commonSinrSlack k)) ∧
        (∀ k : κ, privateInterference (hHat k) δfb δce k x.precoder + σnSq ≤
          quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) (ref.precoder.priv k)
            (ref.privSinrSlack k) (x.precoder.priv k) (x.privSinrSlack k)) ∧
        (∀ k : κ, IsSOCRateBound (ref.commonSinrSlack k) (x.commonSinrSlack k)
          ((∑ j : κ, x.commonShare j) * Real.log 2)) ∧
        (∀ k : κ, IsSOCRateBound (ref.privSinrSlack k) (x.privSinrSlack k)
          (x.privRateSlack k * Real.log 2)) :=
  Iff.rfl

/-- Feasible set `{x | IsFeasibleP5 hHat δfb δce σnSq Pt ref x}` of the convex SCA subproblem
`P₅` around reference iterate `ref`. -/
def feasibleSetP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (ref : SCAVariables ι κ) : Set (SCAVariables ι κ) :=
  {x | IsFeasibleP5 hHat δfb δce σnSq Pt ref x}

/-- Definitional unfolding lemma for `feasibleSetP5`. -/
theorem feasibleSetP5_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (ref : SCAVariables ι κ) :
    feasibleSetP5 hHat δfb δce σnSq Pt ref = {x | IsFeasibleP5 hHat δfb δce σnSq Pt ref x} :=
  rfl

/-- Membership characterization for `feasibleSetP5`. -/
@[simp, grind =]
theorem mem_feasibleSetP5_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (ref x : SCAVariables ι κ) :
    x ∈ feasibleSetP5 hHat δfb δce σnSq Pt ref ↔ IsFeasibleP5 hHat δfb δce σnSq Pt ref x :=
  Iff.rfl

/-- Feasibility predicate for the auxiliary nonconvex rate-matching problem `P₄` (`Eq. (23)`)
bundled over `SCAVariables ι κ`. -/
noncomputable def IsFeasibleP4Vars {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (x : SCAVariables ι κ) : Prop :=
  (∀ k : κ, 0 ≤ x.commonShare k) ∧
    (∀ m : ι, perFeedPower x.precoder m ≤ Pt / Fintype.card ι) ∧
    (∀ k : κ, 0 ≤ x.commonSinrSlack k ∧ 0 ≤ x.privSinrSlack k ∧ 0 ≤ x.privRateSlack k) ∧
    (∀ k : κ, ∑ j : κ, x.commonShare j ≤ Real.logb 2 (1 + x.commonSinrSlack k)) ∧
    (∀ k : κ, x.commonSinrSlack k ≤
      quadForm (effectiveFeedbackMatrix (hHat k) δfb) x.precoder.common /
        (commonInterference (hHat k) δfb δce x.precoder + σnSq)) ∧
    (∀ k : κ, x.privRateSlack k ≤ Real.logb 2 (1 + x.privSinrSlack k)) ∧
    (∀ k : κ, x.privSinrSlack k ≤
      quadForm (effectiveFeedbackMatrix (hHat k) δfb) (x.precoder.priv k) /
        (privateInterference (hHat k) δfb δce k x.precoder + σnSq))

/-- Definitional unfolding lemma for `IsFeasibleP4Vars`. -/
theorem isFeasibleP4Vars_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (x : SCAVariables ι κ) :
    IsFeasibleP4Vars hHat δfb δce σnSq Pt x =
      ((∀ k : κ, 0 ≤ x.commonShare k) ∧
        (∀ m : ι, perFeedPower x.precoder m ≤ Pt / Fintype.card ι) ∧
        (∀ k : κ, 0 ≤ x.commonSinrSlack k ∧ 0 ≤ x.privSinrSlack k ∧ 0 ≤ x.privRateSlack k) ∧
        (∀ k : κ, ∑ j : κ, x.commonShare j ≤ Real.logb 2 (1 + x.commonSinrSlack k)) ∧
        (∀ k : κ, x.commonSinrSlack k ≤
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) x.precoder.common /
            (commonInterference (hHat k) δfb δce x.precoder + σnSq)) ∧
        (∀ k : κ, x.privRateSlack k ≤ Real.logb 2 (1 + x.privSinrSlack k)) ∧
        (∀ k : κ, x.privSinrSlack k ≤
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) (x.precoder.priv k) /
            (privateInterference (hHat k) δfb δce k x.precoder + σnSq))) :=
  rfl

/-- Characterization of `IsFeasibleP4Vars` in terms of its seven constraint families. -/
@[simp, grind =]
theorem isFeasibleP4Vars_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (x : SCAVariables ι κ) :
    IsFeasibleP4Vars hHat δfb δce σnSq Pt x ↔
      (∀ k : κ, 0 ≤ x.commonShare k) ∧
        (∀ m : ι, perFeedPower x.precoder m ≤ Pt / Fintype.card ι) ∧
        (∀ k : κ, 0 ≤ x.commonSinrSlack k ∧ 0 ≤ x.privSinrSlack k ∧ 0 ≤ x.privRateSlack k) ∧
        (∀ k : κ, ∑ j : κ, x.commonShare j ≤ Real.logb 2 (1 + x.commonSinrSlack k)) ∧
        (∀ k : κ, x.commonSinrSlack k ≤
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) x.precoder.common /
            (commonInterference (hHat k) δfb δce x.precoder + σnSq)) ∧
        (∀ k : κ, x.privRateSlack k ≤ Real.logb 2 (1 + x.privSinrSlack k)) ∧
        (∀ k : κ, x.privSinrSlack k ≤
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) (x.precoder.priv k) /
            (privateInterference (hHat k) δfb δce k x.precoder + σnSq)) :=
  Iff.rfl

/-- Equivalence between `IsFeasibleP4Vars` on `SCAVariables` and `IsFeasibleP4` on unpacked
variables. -/
theorem isFeasibleP4Vars_iff_isFeasibleP4 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (x : SCAVariables ι κ) :
    IsFeasibleP4Vars hHat δfb δce σnSq Pt x ↔
      IsFeasibleP4 hHat δfb δce σnSq Pt x.precoder x.commonShare x.privRateSlack
        x.commonSinrSlack x.privSinrSlack := by
  simp only [isFeasibleP4Vars_iff, isFeasibleP4_iff, forall_and]
  tauto

/-- Feasible set `{x | IsFeasibleP4Vars hHat δfb δce σnSq Pt x}` of the auxiliary nonconvex
rate-matching problem `P₄`. -/
def feasibleSetP4Vars {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) : Set (SCAVariables ι κ) :=
  {x | IsFeasibleP4Vars hHat δfb δce σnSq Pt x}

/-- Definitional unfolding lemma for `feasibleSetP4Vars`. -/
theorem feasibleSetP4Vars_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ) :
    feasibleSetP4Vars hHat δfb δce σnSq Pt = {x | IsFeasibleP4Vars hHat δfb δce σnSq Pt x} :=
  rfl

/-- Membership characterization for `feasibleSetP4Vars`. -/
@[simp, grind =]
theorem mem_feasibleSetP4Vars_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (x : SCAVariables ι κ) :
    x ∈ feasibleSetP4Vars hHat δfb δce σnSq Pt ↔ IsFeasibleP4Vars hHat δfb δce σnSq Pt x :=
  Iff.rfl

/-! ### Convexity of `P₅` Feasible Set and Objective -/

private lemma convexOn_norm_sq_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have ha_eq : a * (a + b) = a := by rw [hab, mul_one]
  have hb_eq : b * (a + b) = b := by rw [hab, mul_one]
  have hid :
      (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * (‖x‖ - ‖y‖) ^ 2 := by
    calc
      (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 - a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
      _ = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * (‖x‖ - ‖y‖) ^ 2 := by rw [ha_eq, hb_eq]
  have hnonneg : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
  simp only [smul_eq_mul]
  linarith

private lemma convexOn_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨convex_univ, fun _ _ _ _ _ _ _ ↦ ?_⟩
    simp [smul_eq_mul]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def commonPrecoderLM {ι κ : Type*} :
    SCAVariables ι κ →ₗ[ℝ] EuclideanSpace ℂ ι where
  toFun x := x.precoder.common
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def privPrecoderLM {ι κ : Type*} (k : κ) :
    SCAVariables ι κ →ₗ[ℝ] EuclideanSpace ℂ ι where
  toFun x := x.precoder.priv k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def commonPrecoderEntryLM {ι κ : Type*} (m : ι) :
    SCAVariables ι κ →ₗ[ℝ] ℂ where
  toFun x := x.precoder.common.ofLp m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def privPrecoderEntryLM {ι κ : Type*} (k : κ) (m : ι) :
    SCAVariables ι κ →ₗ[ℝ] ℂ where
  toFun x := (x.precoder.priv k).ofLp m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def commonShareLM {ι κ : Type*} (k : κ) :
    SCAVariables ι κ →ₗ[ℝ] ℝ where
  toFun x := x.commonShare k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def privRateSlackLM {ι κ : Type*} (k : κ) :
    SCAVariables ι κ →ₗ[ℝ] ℝ where
  toFun x := x.privRateSlack k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def commonSinrSlackLM {ι κ : Type*} (k : κ) :
    SCAVariables ι κ →ₗ[ℝ] ℝ where
  toFun x := x.commonSinrSlack k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def privSinrSlackLM {ι κ : Type*} (k : κ) :
    SCAVariables ι κ →ₗ[ℝ] ℝ where
  toFun x := x.privSinrSlack k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def quadOverLinTaylorLM {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (p₀ : EuclideanSpace ℂ ι) (a₀ : ℝ) : (EuclideanSpace ℂ ι × ℝ) →ₗ[ℝ] ℝ where
  toFun q := quadOverLinTaylor M p₀ a₀ q.1 q.2
  map_add' q₁ q₂ := by
    rw [quadOverLinTaylor_def, quadOverLinTaylor_def, quadOverLinTaylor_def]
    have hvec : (q₁.1 + q₂.1).ofLp = q₁.1.ofLp + q₂.1.ofLp := rfl
    rw [Prod.fst_add, Prod.snd_add, hvec, Matrix.mulVec_add, dotProduct_add, Complex.add_re]
    ring
  map_smul' r q := by
    rw [quadOverLinTaylor_def, quadOverLinTaylor_def]
    have hvec : (r • q.1).ofLp = (r : ℂ) • q.1.ofLp := by
      ext i
      simp [Complex.real_smul]
    rw [Prod.smul_fst, Prod.smul_snd, hvec, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul]
    ring

private noncomputable def commonSOCLM {ι κ : Type*} [Fintype κ] (k : κ) :
    SCAVariables ι κ →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x.commonSinrSlack k, (∑ j : κ, x.commonShare j) * Real.log 2)
  map_add' x y := by
    ext
    · rfl
    · simp only [Prod.snd_add, SCAVariables.add_commonShare, Pi.add_apply,
        Finset.sum_add_distrib]
      ring
  map_smul' r x := by
    ext
    · simp [smul_eq_mul]
    · simp only [Prod.smul_snd, SCAVariables.smul_commonShare, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, RingHom.id_apply]
      ring

private noncomputable def privSOCLM {ι κ : Type*} (k : κ) :
    SCAVariables ι κ →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x.privSinrSlack k, x.privRateSlack k * Real.log 2)
  map_add' x y := by
    ext
    · rfl
    · simp only [Prod.snd_add, SCAVariables.add_privRateSlack, Pi.add_apply]
      ring
  map_smul' r x := by
    ext
    · simp [smul_eq_mul]
    · simp only [Prod.smul_snd, SCAVariables.smul_privRateSlack, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      ring

private lemma convexOn_perFeedPower {ι κ : Type*} [Fintype κ] (m : ι) :
    ConvexOn ℝ Set.univ (fun x : SCAVariables ι κ ↦ perFeedPower x.precoder m) := by
  have hfn :
      (fun x : SCAVariables ι κ ↦ perFeedPower x.precoder m) =
        fun x ↦ ‖commonPrecoderEntryLM m x‖ ^ 2 + ∑ k : κ, ‖privPrecoderEntryLM k m x‖ ^ 2 := by
    ext x
    rw [perFeedPower_def]
    rfl
  rw [hfn]
  refine (convexOn_norm_sq_real.comp_linearMap (commonPrecoderEntryLM m)).add ?_
  exact convexOn_finset_sum Finset.univ _ fun k _ ↦
    convexOn_norm_sq_real.comp_linearMap (privPrecoderEntryLM k m)

private lemma convexOn_commonInterference {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : SCAVariables ι κ ↦ commonInterference hHat δfb δce x.precoder) := by
  have hfn :
      (fun x : SCAVariables ι κ ↦ commonInterference hHat δfb δce x.precoder) =
        fun x ↦
          quadForm (effectiveSelfInterfMatrix hHat δfb δce) (commonPrecoderLM x) +
            ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) (privPrecoderLM j x) +
            ∑ j : κ, quadForm (effectiveFeedbackMatrix hHat δfb) (privPrecoderLM j x) := by
    ext x
    rw [commonInterference_def]
    rfl
  rw [hfn]
  have hself := convexOn_quadForm (posSemidef_effectiveSelfInterfMatrix hHat δfb δce)
  have hfb := convexOn_quadForm (posSemidef_effectiveFeedbackMatrix hHat δfb)
  refine ((hself.comp_linearMap commonPrecoderLM).add
    (convexOn_finset_sum Finset.univ _ fun j _ ↦ hself.comp_linearMap (privPrecoderLM j))).add
    (convexOn_finset_sum Finset.univ _ fun j _ ↦ hfb.comp_linearMap (privPrecoderLM j))

private lemma convexOn_privateInterference {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) :
    ConvexOn ℝ Set.univ
      (fun x : SCAVariables ι κ ↦ privateInterference hHat δfb δce k x.precoder) := by
  have hfn :
      (fun x : SCAVariables ι κ ↦ privateInterference hHat δfb δce k x.precoder) =
        fun x ↦
          quadForm (effectiveSelfInterfMatrix hHat δfb δce) (commonPrecoderLM x) +
            ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) (privPrecoderLM j x) +
            ∑ j ∈ Finset.univ.erase k,
              quadForm (effectiveFeedbackMatrix hHat δfb) (privPrecoderLM j x) := by
    ext x
    rw [privateInterference_def]
    rfl
  rw [hfn]
  have hself := convexOn_quadForm (posSemidef_effectiveSelfInterfMatrix hHat δfb δce)
  have hfb := convexOn_quadForm (posSemidef_effectiveFeedbackMatrix hHat δfb)
  refine ((hself.comp_linearMap commonPrecoderLM).add
    (convexOn_finset_sum Finset.univ _ fun j _ ↦ hself.comp_linearMap (privPrecoderLM j))).add
    (convexOn_finset_sum (Finset.univ.erase k) _ fun j _ ↦
      hfb.comp_linearMap (privPrecoderLM j))

private lemma convex_sub_linear_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (L : E →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {x : E | f x + c ≤ L x} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hconv : f (a • x + b • y) ≤ a * f x + b * f y :=
    hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hlin : L (a • x + b • y) = a * L x + b * L y := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : a * (f x + c) ≤ a * L x := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * (f y + c) ≤ b * L y := mul_le_mul_of_nonneg_left hy hb
  have hc : (a + b) * c = c := by rw [hab, one_mul]
  linarith

/-- Convexity of the feasible set `feasibleSetP5 hHat δfb δce σnSq Pt ref` of the SCA subproblem
`P₅` for arbitrary channel estimates, phase-error parameters, noise variance, power budget, and
reference iterate `ref`. -/
theorem convex_feasibleSetP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (ref : SCAVariables ι κ) :
    Convex ℝ (feasibleSetP5 hHat δfb δce σnSq Pt ref) := by
  have hset :
      feasibleSetP5 hHat δfb δce σnSq Pt ref =
        (⋂ k : κ, {x : SCAVariables ι κ | 0 ≤ x.commonShare k}) ∩
        (⋂ m : ι, {x : SCAVariables ι κ | perFeedPower x.precoder m ≤ Pt / Fintype.card ι}) ∩
        (⋂ k : κ,
          {x : SCAVariables ι κ | 0 ≤ x.commonSinrSlack k} ∩
          {x : SCAVariables ι κ | 0 ≤ x.privSinrSlack k} ∩
          {x : SCAVariables ι κ | 0 ≤ x.privRateSlack k}) ∩
        (⋂ k : κ, {x : SCAVariables ι κ |
          commonInterference (hHat k) δfb δce x.precoder + σnSq ≤
            quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) ref.precoder.common
              (ref.commonSinrSlack k) x.precoder.common (x.commonSinrSlack k)}) ∩
        (⋂ k : κ, {x : SCAVariables ι κ |
          privateInterference (hHat k) δfb δce k x.precoder + σnSq ≤
            quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) (ref.precoder.priv k)
              (ref.privSinrSlack k) (x.precoder.priv k) (x.privSinrSlack k)}) ∩
        (⋂ k : κ, {x : SCAVariables ι κ |
          IsSOCRateBound (ref.commonSinrSlack k) (x.commonSinrSlack k)
            ((∑ j : κ, x.commonShare j) * Real.log 2)}) ∩
        (⋂ k : κ, {x : SCAVariables ι κ |
          IsSOCRateBound (ref.privSinrSlack k) (x.privSinrSlack k)
            (x.privRateSlack k * Real.log 2)}) := by
    ext x
    simp only [mem_feasibleSetP5_iff, isFeasibleP5_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, and_assoc]
  rw [hset]
  refine Convex.inter (Convex.inter (Convex.inter (Convex.inter (Convex.inter
    (Convex.inter ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact convex_iInter fun k ↦ (convex_Ici (0 : ℝ)).linear_preimage (commonShareLM k)
  · refine convex_iInter fun m ↦ ?_
    simpa only [Set.mem_univ, true_and] using
      (convexOn_perFeedPower m).convex_le (Pt / Fintype.card ι)
  · refine convex_iInter fun k ↦ Convex.inter (Convex.inter ?_ ?_) ?_
    · exact (convex_Ici (0 : ℝ)).linear_preimage (commonSinrSlackLM k)
    · exact (convex_Ici (0 : ℝ)).linear_preimage (privSinrSlackLM k)
    · exact (convex_Ici (0 : ℝ)).linear_preimage (privRateSlackLM k)
  · refine convex_iInter fun k ↦
      convex_sub_linear_le (convexOn_commonInterference (hHat k) δfb δce)
        ((quadOverLinTaylorLM (effectiveFeedbackMatrix (hHat k) δfb) ref.precoder.common
          (ref.commonSinrSlack k)).comp (commonPrecoderLM.prod (commonSinrSlackLM k))) σnSq
  · refine convex_iInter fun k ↦
      convex_sub_linear_le (convexOn_privateInterference (hHat k) δfb δce k)
        ((quadOverLinTaylorLM (effectiveFeedbackMatrix (hHat k) δfb) (ref.precoder.priv k)
          (ref.privSinrSlack k)).comp ((privPrecoderLM k).prod (privSinrSlackLM k))) σnSq
  · exact convex_iInter fun k ↦
      (convex_isSOCRateBound_set (ref.commonSinrSlack k)).linear_preimage (commonSOCLM k)
  · exact convex_iInter fun k ↦
      (convex_isSOCRateBound_set (ref.privSinrSlack k)).linear_preimage (privSOCLM k)

/-- Global convexity of the SCA objective `scaObjective rTarget η` on `SCAVariables ι κ` for any
regularization weight `0 ≤ η ≤ 1`. -/
theorem convexOn_scaObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rTarget : κ → ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ConvexOn ℝ Set.univ (scaObjective (ι := ι) rTarget η) := by
  let L : κ → (SCAVariables ι κ →ₗ[ℝ] ℝ) := fun j ↦ -(commonShareLM j + privRateSlackLM j)
  have hfn :
      scaObjective rTarget η =
        fun x : SCAVariables ι κ ↦
          η * ∑ j : κ, ‖L j x + rTarget j‖ ^ 2 + (1 - η) * ‖x.precoder‖ ^ 2 := by
    ext x
    rw [scaObjective_def]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [L, LinearMap.neg_apply, LinearMap.add_apply, commonShareLM, privRateSlackLM,
      LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
    ring
  rw [hfn]
  have hrate :
      ConvexOn ℝ Set.univ
        (fun x : SCAVariables ι κ ↦ ∑ j : κ, ‖L j x + rTarget j‖ ^ 2) := by
    refine convexOn_finset_sum Finset.univ _ fun j _ ↦ ?_
    let A : SCAVariables ι κ →ᵃ[ℝ] ℝ :=
      { toFun := fun x ↦ L j x + rTarget j
        linear := L j
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, map_add]
          ring }
    exact convexOn_norm_sq_real.comp_affineMap A
  have hpow : ConvexOn ℝ Set.univ (fun x : SCAVariables ι κ ↦ ‖x.precoder‖ ^ 2) := by
    have hpeq :
        (fun x : SCAVariables ι κ ↦ ‖x.precoder‖ ^ 2) =
          fun x ↦ ∑ m : ι, perFeedPower x.precoder m := by
      ext x
      exact (sum_perFeedPower_eq_norm_sq x.precoder).symm
    rw [hpeq]
    exact convexOn_finset_sum Finset.univ _ fun m _ ↦ convexOn_perFeedPower m
  exact (hrate.smul hη0).add (hpow.smul (sub_nonneg.mpr hη1))

/-! ### Inner-Approximation Soundness (`P₅ ⊆ P₄`) -/

/-- Strict positivity of `x.commonSinrSlack k` enforced by `IsFeasibleP5` whenever
`0 < ref.commonSinrSlack k`. -/
theorem commonSinrSlack_pos_of_isFeasibleP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    {ref x : SCAVariables ι κ} {k : κ} (href : 0 < ref.commonSinrSlack k)
    (hx : IsFeasibleP5 hHat δfb δce σnSq Pt ref x) :
    0 < x.commonSinrSlack k := by
  rcases (isFeasibleP5_iff hHat δfb δce σnSq Pt ref x).mp hx with
    ⟨_, _, hslack, _, _, hsoc, _⟩
  exact pos_of_isSOCRateBound href (hslack k).1 (hsoc k)

/-- Strict positivity of `x.privSinrSlack k` enforced by `IsFeasibleP5` whenever
`0 < ref.privSinrSlack k`. -/
theorem privSinrSlack_pos_of_isFeasibleP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    {ref x : SCAVariables ι κ} {k : κ} (href : 0 < ref.privSinrSlack k)
    (hx : IsFeasibleP5 hHat δfb δce σnSq Pt ref x) :
    0 < x.privSinrSlack k := by
  rcases (isFeasibleP5_iff hHat δfb δce σnSq Pt ref x).mp hx with
    ⟨_, _, hslack, _, _, _, hsoc⟩
  exact pos_of_isSOCRateBound href (hslack k).2.1 (hsoc k)

private lemma logb_two_ge_of_isSOCRateBound {a₀ a rate : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 ≤ a)
    (hsoc : IsSOCRateBound a₀ a (rate * Real.log 2)) :
    rate ≤ Real.logb 2 (1 + a) := by
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
  exact log_ge_of_isSOCRateBound ha₀ ha hsoc

/-- Inner-approximation soundness: every feasible solution `x` of the convex SCA subproblem `P₅`
around a reference iterate `ref` with strictly positive SINR slacks satisfies all constraints of the
nonconvex auxiliary problem `P₄` when `0 < σnSq`. -/
theorem isFeasibleP4Vars_of_isFeasibleP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {ref x : SCAVariables ι κ}
    (hcomm_ref : ∀ k : κ, 0 < ref.commonSinrSlack k)
    (hpriv_ref : ∀ k : κ, 0 < ref.privSinrSlack k)
    (hx : IsFeasibleP5 hHat δfb δce σnSq Pt ref x) :
    IsFeasibleP4Vars hHat δfb δce σnSq Pt x := by
  rcases (isFeasibleP5_iff hHat δfb δce σnSq Pt ref x).mp hx with
    ⟨hshare, hpow, hslack, hcommSinr, hprivSinr, hcommSOC, hprivSOC⟩
  refine (isFeasibleP4Vars_iff hHat δfb δce σnSq Pt x).mpr
    ⟨hshare, hpow, hslack, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · exact logb_two_ge_of_isSOCRateBound (hcomm_ref k).le (hslack k).1 (hcommSOC k)
  · refine le_quadForm_div_of_quadOverLinTaylor_ge
      (posSemidef_effectiveFeedbackMatrix (hHat k) δfb) (hcomm_ref k) (hslack k).1 ?_
      (hcommSinr k)
    exact add_pos_of_nonneg_of_pos (commonInterference_nonneg (hHat k) δfb δce x.precoder) hσ
  · exact logb_two_ge_of_isSOCRateBound (hpriv_ref k).le (hslack k).2.1 (hprivSOC k)
  · refine le_quadForm_div_of_quadOverLinTaylor_ge
      (posSemidef_effectiveFeedbackMatrix (hHat k) δfb) (hpriv_ref k) (hslack k).2.1 ?_
      (hprivSinr k)
    exact add_pos_of_nonneg_of_pos (privateInterference_nonneg (hHat k) δfb δce k x.precoder) hσ

/-- Feasible-set inclusion `feasibleSetP5 ⊆ feasibleSetP4Vars` when `0 < σnSq` and the reference
iterate has strictly positive SINR slacks. -/
theorem feasibleSetP5_subset_feasibleSetP4Vars {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {ref : SCAVariables ι κ}
    (hcomm_ref : ∀ k : κ, 0 < ref.commonSinrSlack k)
    (hpriv_ref : ∀ k : κ, 0 < ref.privSinrSlack k) :
    feasibleSetP5 hHat δfb δce σnSq Pt ref ⊆ feasibleSetP4Vars hHat δfb δce σnSq Pt :=
  fun _ hx ↦ isFeasibleP4Vars_of_isFeasibleP5 hσ hcomm_ref hpriv_ref hx

/-- Any feasible point of `P₄` satisfies the common-stream decodability rate inequality
`∑ j, x.commonShare j ≤ commonRate (hHat k) δfb δce σnSq x.precoder`. -/
theorem sum_commonShare_le_commonRate_of_isFeasibleP4Vars {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι}
    {δfb δce σnSq Pt : ℝ} {x : SCAVariables ι κ}
    (hx : IsFeasibleP4Vars hHat δfb δce σnSq Pt x) (k : κ) :
    ∑ j : κ, x.commonShare j ≤ commonRate (hHat k) δfb δce σnSq x.precoder := by
  rcases (isFeasibleP4Vars_iff hHat δfb δce σnSq Pt x).mp hx with
    ⟨_, _, hslack, hcommRate, hcommSinr, _, _⟩
  rw [commonRate_def]
  have h1a : 0 < 1 + x.commonSinrSlack k := by linarith [(hslack k).1]
  have hlog :
      Real.logb 2 (1 + x.commonSinrSlack k) ≤
        Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix (hHat k) δfb) x.precoder.common /
          (commonInterference (hHat k) δfb δce x.precoder + σnSq)) :=
    Real.logb_le_logb_of_le one_lt_two h1a (by linarith [hcommSinr k])
  exact (hcommRate k).trans hlog

/-- Any feasible point of `P₄` satisfies the private-stream rate lower bound
`x.privRateSlack k ≤ privateRate (hHat k) δfb δce k σnSq x.precoder`. -/
theorem privRateSlack_le_privateRate_of_isFeasibleP4Vars {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι}
    {δfb δce σnSq Pt : ℝ} {x : SCAVariables ι κ}
    (hx : IsFeasibleP4Vars hHat δfb δce σnSq Pt x) (k : κ) :
    x.privRateSlack k ≤ privateRate (hHat k) δfb δce k σnSq x.precoder := by
  rcases (isFeasibleP4Vars_iff hHat δfb δce σnSq Pt x).mp hx with
    ⟨_, _, hslack, _, _, hprivRate, hprivSinr⟩
  rw [privateRate_def]
  have h1b : 0 < 1 + x.privSinrSlack k := by linarith [(hslack k).2.1]
  have hlog :
      Real.logb 2 (1 + x.privSinrSlack k) ≤
        Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix (hHat k) δfb) (x.precoder.priv k) /
          (privateInterference (hHat k) δfb δce k x.precoder + σnSq)) :=
    Real.logb_le_logb_of_le one_lt_two h1b (by linarith [hprivSinr k])
  exact (hprivRate k).trans hlog

/-- Any feasible point `x` of `P₅` around a positive-SINR reference iterate satisfies the
common-stream decodability rate bound
`∑ j, x.commonShare j ≤ commonRate (hHat k) δfb δce σnSq x.precoder`. -/
theorem sum_commonShare_le_commonRate_of_isFeasibleP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {ref x : SCAVariables ι κ}
    (hcomm_ref : ∀ k : κ, 0 < ref.commonSinrSlack k)
    (hpriv_ref : ∀ k : κ, 0 < ref.privSinrSlack k)
    (hx : IsFeasibleP5 hHat δfb δce σnSq Pt ref x) (k : κ) :
    ∑ j : κ, x.commonShare j ≤ commonRate (hHat k) δfb δce σnSq x.precoder :=
  sum_commonShare_le_commonRate_of_isFeasibleP4Vars
    (isFeasibleP4Vars_of_isFeasibleP5 hσ hcomm_ref hpriv_ref hx) k

/-- Any feasible point `x` of `P₅` around a positive-SINR reference iterate satisfies the
private-stream rate bound `x.privRateSlack k ≤ privateRate (hHat k) δfb δce k σnSq x.precoder`.
-/
theorem privRateSlack_le_privateRate_of_isFeasibleP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {ref x : SCAVariables ι κ}
    (hcomm_ref : ∀ k : κ, 0 < ref.commonSinrSlack k)
    (hpriv_ref : ∀ k : κ, 0 < ref.privSinrSlack k)
    (hx : IsFeasibleP5 hHat δfb δce σnSq Pt ref x) (k : κ) :
    x.privRateSlack k ≤ privateRate (hHat k) δfb δce k σnSq x.precoder :=
  privRateSlack_le_privateRate_of_isFeasibleP4Vars
    (isFeasibleP4Vars_of_isFeasibleP5 hσ hcomm_ref hpriv_ref hx) k

/-- Any feasible point `x` of `P₅` around a positive-SINR reference iterate achieves total rate
surrogate `x.privRateSlack k + x.commonShare k` bounded above by the true ergodic total rate
`totalUserRate (privateRate (hHat k) δfb δce k σnSq x.precoder) (x.commonShare k)`. -/
theorem totalUserRate_le_of_isFeasibleP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {ref x : SCAVariables ι κ}
    (hcomm_ref : ∀ k : κ, 0 < ref.commonSinrSlack k)
    (hpriv_ref : ∀ k : κ, 0 < ref.privSinrSlack k)
    (hx : IsFeasibleP5 hHat δfb δce σnSq Pt ref x) (k : κ) :
    totalUserRate (x.privRateSlack k) (x.commonShare k) ≤
      totalUserRate (privateRate (hHat k) δfb δce k σnSq x.precoder) (x.commonShare k) := by
  rw [totalUserRate_def, totalUserRate_def]
  exact add_le_add_left
    (privRateSlack_le_privateRate_of_isFeasibleP5 hσ hcomm_ref hpriv_ref hx k) _

/-! ### Iterate Persistence / Self-Feasibility -/

private lemma isSOCRateBound_of_rate_le {a₀ a r₁ r₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 ≤ a)
    (hr : r₁ ≤ r₂) (hsoc : IsSOCRateBound a₀ a r₂) :
    IsSOCRateBound a₀ a r₁ := by
  rw [isSOCRateBound_iff_mul_ge ha₀ ha] at hsoc ⊢
  refine ⟨by linarith [hsoc.1], ?_⟩
  have hmul : a * (socV a₀ - r₂) ≤ a * (socV a₀ - r₁) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  exact hsoc.2.trans hmul

private lemma denom_le_quadOverLinTaylor_self {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (p : EuclideanSpace ℂ ι) {a denom : ℝ} (ha : 0 < a) (hdenom : 0 < denom)
    (hle : a ≤ quadForm M p / denom) :
    denom ≤ quadOverLinTaylor M p a p a := by
  rw [quadOverLinTaylor_self M p ha.ne', le_div_iff₀' ha]
  exact (le_div_iff₀ hdenom).mp hle

/-- Iterate persistence from `P₄`: any feasible point `x` of `P₄` with strictly positive SINR
slacks (`0 < x.commonSinrSlack k` and `0 < x.privSinrSlack k`) is feasible for the convex SCA
subproblem `P₅` centered at `x` itself. -/
theorem isFeasibleP5_self_of_p4Vars {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {x : SCAVariables ι κ}
    (hcomm : ∀ k : κ, 0 < x.commonSinrSlack k)
    (hpriv : ∀ k : κ, 0 < x.privSinrSlack k)
    (hx : IsFeasibleP4Vars hHat δfb δce σnSq Pt x) :
    IsFeasibleP5 hHat δfb δce σnSq Pt x x := by
  rcases (isFeasibleP4Vars_iff hHat δfb δce σnSq Pt x).mp hx with
    ⟨hshare, hpow, hslack, hcommRate, hcommSinr, hprivRate, hprivSinr⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine (isFeasibleP5_iff hHat δfb δce σnSq Pt x x).mpr
    ⟨hshare, hpow, hslack, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · refine denom_le_quadOverLinTaylor_self (effectiveFeedbackMatrix (hHat k) δfb)
      x.precoder.common (hcomm k) ?_ (hcommSinr k)
    exact add_pos_of_nonneg_of_pos (commonInterference_nonneg (hHat k) δfb δce x.precoder) hσ
  · refine denom_le_quadOverLinTaylor_self (effectiveFeedbackMatrix (hHat k) δfb)
      (x.precoder.priv k) (hpriv k) ?_ (hprivSinr k)
    exact add_pos_of_nonneg_of_pos (privateInterference_nonneg (hHat k) δfb δce k x.precoder) hσ
  · have hrate : (∑ j : κ, x.commonShare j) * Real.log 2 ≤ Real.log (1 + x.commonSinrSlack k) :=
      (le_div_iff₀ hlog2).mp (by simpa only [Real.logb] using hcommRate k)
    exact isSOCRateBound_of_rate_le (hslack k).1 (hslack k).1 hrate
      (isSOCRateBound_self (hslack k).1)
  · have hrate : x.privRateSlack k * Real.log 2 ≤ Real.log (1 + x.privSinrSlack k) :=
      (le_div_iff₀ hlog2).mp (by simpa only [Real.logb] using hprivRate k)
    exact isSOCRateBound_of_rate_le (hslack k).2.1 (hslack k).2.1 hrate
      (isSOCRateBound_self (hslack k).2.1)

/-- Iterate persistence across SCA iterations: if `0 < σnSq`, `ref` has strictly positive SINR
slacks, and `x` is feasible for `P₅` around `ref`, then `x` is also feasible for the next SCA
subproblem `P₅` centered at `x` itself. -/
theorem isFeasibleP5_self {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {ref x : SCAVariables ι κ}
    (hcomm_ref : ∀ k : κ, 0 < ref.commonSinrSlack k)
    (hpriv_ref : ∀ k : κ, 0 < ref.privSinrSlack k)
    (hx : IsFeasibleP5 hHat δfb δce σnSq Pt ref x) :
    IsFeasibleP5 hHat δfb δce σnSq Pt x x :=
  isFeasibleP5_self_of_p4Vars hσ
    (fun k ↦ commonSinrSlack_pos_of_isFeasibleP5 (hcomm_ref k) hx)
    (fun k ↦ privSinrSlack_pos_of_isFeasibleP5 (hpriv_ref k) hx)
    (isFeasibleP4Vars_of_isFeasibleP5 hσ hcomm_ref hpriv_ref hx)

/-- Set-membership form of iterate persistence across SCA iterations: if `0 < σnSq` and `ref` has
strictly positive SINR slacks, then every `x ∈ feasibleSetP5 hHat δfb δce σnSq Pt ref` satisfies
`x ∈ feasibleSetP5 hHat δfb δce σnSq Pt x`. -/
theorem mem_feasibleSetP5_self {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {ref x : SCAVariables ι κ}
    (hcomm_ref : ∀ k : κ, 0 < ref.commonSinrSlack k)
    (hpriv_ref : ∀ k : κ, 0 < ref.privSinrSlack k)
    (hx : x ∈ feasibleSetP5 hHat δfb δce σnSq Pt ref) :
    x ∈ feasibleSetP5 hHat δfb δce σnSq Pt x :=
  isFeasibleP5_self hσ hcomm_ref hpriv_ref hx

end Papers.arxiv_2502_05535
