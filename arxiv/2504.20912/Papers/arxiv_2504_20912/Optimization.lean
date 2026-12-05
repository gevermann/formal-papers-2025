module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmehdi Illi, Ahmad Bazzi, Marwa Qaraqe,
   Ali Ghrayeb, "On the Secrecy-Sensing Optimization of RIS-assisted Full-Duplex Integrated
   Sensing and Communication Network", arXiv:2504.20912 (v1), https://arxiv.org/abs/2504.20912.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.Analysis.Convex.Mul
public import Papers.arxiv_2504_20912.Metrics

import Mathlib.Analysis.Convex.Function
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Secrecy-Sensing Optimization Formulations, MMSE Combiners, and SCA Convexification

Formalizes Section III-A (optimization problems $P_1$ and $P_2$ and their epigraph/SINR-threshold
relationship), Section III-B.1 (optimal MMSE receive combiners $\mathbf{r}_k^{(\mathrm{opt})}$
and closed-form optimal uplink SINR), and Section III-B.2 (fractional-to-linear reformulation
$P_3$, first-order Taylor SCA surrogate, Theorem 1 convexity of $f_k$, and iterative convex
subproblem $P_4^{(n)}$) of Elmehdi Illi, Ahmad Bazzi, Marwa Qaraqe, and Ali Ghrayeb,
*On the Secrecy-Sensing Optimization of RIS-assisted Full-Duplex Integrated Sensing and
Communication Network* (`arXiv:2504.20912v1`).

## Main declarations

- `Papers.«arxiv-2504.20912».minTargetSensingPower`, `Papers.«arxiv-2504.20912».IsFeasibleP1`,
  `Papers.«arxiv-2504.20912».IsFeasibleP2`,
  `Papers.«arxiv-2504.20912».epigraph_minTargetSensingPower_iff`,
  `Papers.«arxiv-2504.20912».isFeasibleP2_imp_isFeasibleP1`:
  initial max-min secrecy-sensing problem $P_1$, SINR-threshold epigraph problem $P_2$, and proof
  that every $P_2$-feasible point satisfies $P_1$'s secrecy and power constraints with
  $\min_l P_s^{(l)} \ge \alpha$.
- `Papers.«arxiv-2504.20912».optReceiveCombiner`, `Papers.«arxiv-2504.20912».optUlBsSINR`,
  `Papers.«arxiv-2504.20912».ulBsSINR_le_optUlBsSINR`,
  `Papers.«arxiv-2504.20912».ulBsSINR_optReceiveCombiner`,
  `Papers.«arxiv-2504.20912».echoSINR_rankOne_le_opt`,
  `Papers.«arxiv-2504.20912».echoSINR_rankOne_optFilter_isEigenvector`:
  Rayleigh-quotient optimality of $\mathbf{r}_k^{(\mathrm{opt})} = \mathbf{D}_k^{-1}
  \mathbf{h}_{V_k B}$ (`\label{uopt}`, `\label{snrbsopt}`) and rank-one radar echo filter
  $\mathbf{f}_l^{(\mathrm{opt})} = \mathbf{R}_l^{-1}\widetilde{\mathbf{h}}_{E_l B}$
  (lines 760–762).
- `Papers.«arxiv-2504.20912».IsFeasibleP3`,
  `Papers.«arxiv-2504.20912».exists_isFeasibleP2_iff_isFeasibleP3`,
  `Papers.«arxiv-2504.20912».scaTaylorLowerBound`,
  `Papers.«arxiv-2504.20912».scaSurrogateFn`, `Papers.«arxiv-2504.20912».convexOn_scaSurrogateFn`:
  problem $P_3$ (`\label{P3}`), exact equivalence with $P_2$ over receive combiners, first-order
  matrix-inverse Taylor lower bound (`\label{approxtaylor}`), SCA function $f_k$ (`\label{C3d}`),
  and Theorem 1 proving joint convexity of $f_k$ on $\{p_k > 0\} \times \prod_j
  \mathbb{C}^{N_t \times N_t} \times \mathbb{C}^{N_t \times N_t}$.
- `Papers.«arxiv-2504.20912».scaTaylorLowerBound_le_invQuad`,
  `Papers.«arxiv-2504.20912».scaSurrogateFn_nonpos_imp_optUlBsSINR_ge`,
  `Papers.«arxiv-2504.20912».IsFeasibleP4`:
  exact Loewner proof that the Taylor tangent minorizes $\mathbf{h}^H \mathbf{D}_k^{-1}\mathbf{h}$,
  hence the convex sublevel constraint $f_k \le 0$ inner-approximates (implies) `(C3)` of $P_3$,
  together with `scaSurrogateFn_superlevel_counterexample` witnessing the reversed sign in
  `\label{C3d}` / `\label{C3dd}`.

## Source correspondence

- `Paper_VF.tex` `\label{P1}`–`\label{secineq}` (lines 821–927): `minTargetSensingPower`,
  `IsFeasibleP1`, `IsFeasibleP2`, `epigraph_minTargetSensingPower_iff`,
  `dlSecrecyCapacity_ge_of_sinr_bounds`, `ulSecrecyCapacity_ge_of_sinr_bounds`,
  `isFeasibleP2_imp_isFeasibleP1`.
- `Paper_VF.tex` `\label{uopt}`–`\label{snrbsopt}` (lines 949–977) and lines 757–762:
  `optReceiveCombiner`, `optUlBsSINR`, `ulBsSINR_le_optUlBsSINR`,
  `ulBsSINR_optReceiveCombiner`, `echoSINR_rankOne_le_opt`,
  `echoSINR_rankOne_optFilter_isEigenvector`.
- `Paper_VF.tex` `\label{P3}`–`\label{P4m}` and Theorem 1 (lines 1010–1144):
  `IsFeasibleP3`, `exists_isFeasibleP2_iff_isFeasibleP3`, `p3_omitted_sensing_bound_unbounded`,
  `scaTaylorLowerBound`, `scaSurrogateFn`, `convexOn_scaSurrogateFn`,
  `scaTaylorLowerBound_le_invQuad`, `scaSurrogateFn_nonpos_imp_optUlBsSINR_ge`,
  `scaSurrogateFn_superlevel_counterexample`, `IsFeasibleP4`, `isFeasibleP4_imp_isFeasibleP3`.
-/

public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2504_20912

/-! ### Optimization Problems $P_1$ and $P_2$ and Secrecy-Threshold Reduction -/

/-- Worst-case (minimum) target-plane sensing power $\min_{l=1,\dots,L} P_s^{(l)}$ forming the
max-min objective of problem $P_1$ (`\label{P1}`). -/
noncomputable def minTargetSensingPower {ιT ιE : Type*} [Fintype ιT] [Fintype ιE] [Nonempty ιE]
    (HBE : ιE → Matrix ιT ιT ℂ) (Cs : Matrix ιT ιT ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun l : ιE ↦ targetSensingPower HBE Cs l

lemma minTargetSensingPower_def {ιT ιE : Type*} [Fintype ιT] [Fintype ιE] [Nonempty ιE]
    (HBE : ιE → Matrix ιT ιT ℂ) (Cs : Matrix ιT ιT ℂ) :
    minTargetSensingPower HBE Cs =
      Finset.univ.inf' Finset.univ_nonempty fun l : ιE ↦ targetSensingPower HBE Cs l := by
  rfl

/-- Epigraph reformulation equivalence: $\alpha \le \min_l P_s^{(l)}$ if and only if
$P_s^{(l)} \ge \alpha$ for every target $l \in \{1, \dots, L\}$ (`\label{C5b}`). -/
theorem epigraph_minTargetSensingPower_iff {ιT ιE : Type*} [Fintype ιT] [Fintype ιE] [Nonempty ιE]
    (HBE : ιE → Matrix ιT ιT ℂ) (Cs : Matrix ιT ιT ℂ) (α : ℝ) :
    α ≤ minTargetSensingPower HBE Cs ↔ ∀ l : ιE, α ≤ targetSensingPower HBE Cs l := by
  rw [minTargetSensingPower_def, Finset.le_inf'_iff]
  simp

/-- Two-way BS-RIS-target-RIS-BS echo channel $\mathbf{H}_{BEB}$ assembled from the
RIS-assisted forward and backward target links. -/
noncomputable def assembledEchoChannel {ιR ιRx ιT ιE : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιE] [DecidableEq ιE]
    (HRB : Matrix ιRx ιR ℂ) (hER : ιE → ιR → ℂ) (hRE : ιE → ιR → ℂ)
    (HBR : Matrix ιR ιT ℂ) (ρ : ιE → ℝ) (q : ιR → ℂ) : Matrix ιRx ιT ℂ :=
  totalEchoChannel
    (Matrix.of fun rx l ↦ normUlTargetChannel HRB q (hER l) rx)
    ρ
    (Matrix.of fun l t ↦ normDlTargetChannel (hRE l) q HBR t)

lemma assembledEchoChannel_def {ιR ιRx ιT ιE : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιE] [DecidableEq ιE]
    (HRB : Matrix ιRx ιR ℂ) (hER : ιE → ιR → ℂ) (hRE : ιE → ιR → ℂ)
    (HBR : Matrix ιR ιT ℂ) (ρ : ιE → ℝ) (q : ιR → ℂ) :
    assembledEchoChannel HRB hER hRE HBR ρ q =
      totalEchoChannel
        (Matrix.of fun rx l ↦ normUlTargetChannel HRB q (hER l) rx)
        ρ
        (Matrix.of fun l t ↦ normDlTargetChannel (hRE l) q HBR t) := by
  rfl

/-- Feasibility predicate for problem $P_1$ (`\label{P1}`,
equations `\label{C1a}`–`\label{C7a}`). -/
def IsFeasibleP1 {ιR ιRx ιT ιDL ιUL ιE : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιDL] [DecidableEq ιDL] [Nonempty ιDL]
    [Fintype ιUL] [DecidableEq ιUL] [Nonempty ιUL]
    [Fintype ιE] [DecidableEq ιE] [Nonempty ιE]
    (LBRU : ιDL → ℝ) (hRU : ιDL → ιR → ℂ)
    (LBRE : ιE → ℝ) (hRE : ιE → ιR → ℂ)
    (HBR : Matrix ιR ιT ℂ) (LVB : ιUL → ℝ) (HRB : Matrix ιRx ιR ℂ) (hVR : ιUL → ιR → ℂ)
    (hER : ιE → ιR → ℂ) (ρ : ιE → ℝ) (HBBDL : Matrix ιRx ιT ℂ) (LBRB : ℝ)
    (hVU : ιUL → ιR → ιDL → ℂ) (hVE : ιUL → ιR → ιE → ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σUSq σESq σBSq : ℝ)
    (CDLmin CULmin Pmax : ℝ)
    (r : ιUL → ιRx → ℂ) (p : ιUL → ℝ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ)
    (q : ιR → ℂ) : Prop :=
  let HBU := fun j ↦ outerRow (dlCascadedChannel (LBRU j) (hRU j) q HBR)
  let HBE := fun l ↦ outerRow (dlCascadedChannel (LBRE l) (hRE l) q HBR)
  let Cs := txSignalCov W Cz
  CDLmin ≤ dlSecrecyCapacity
      (fun j ↦ dlUserSINR HBU W Cz p (fun k j' ↦ dotProduct q (hVU k · j')) σUSq j)
      (fun l j ↦ dlEveSINR HBE W Cz p (fun k l' ↦ dotProduct q (hVE k · l')) σESq l j) ∧
    CULmin ≤ ulSecrecyCapacity
      (fun k ↦ ulBsSINR (fun k' ↦ ulCascadedChannel (LVB k') HRB q (hVR k'))
        (assembledEchoChannel HRB hER hRE HBR ρ q) (siChannel HBBDL LBRB HRB q HBR)
        ξSI Rc σBSq p Cs (r k) k)
      (fun l k ↦ ulEveSINR HBE p (fun k' l' ↦ dotProduct q (hVE k' · l')) Cs σESq l k) ∧
    (Cs.trace).re + (∑ k : ιUL, p k) ≤ Pmax ∧
    (∀ k, 0 ≤ p k) ∧
    (∀ j, (W j).PosSemidef) ∧ Cz.PosSemidef ∧
    (∀ j, (W j).rank = 1) ∧
    IsUnitModulusPhase q

lemma isFeasibleP1_def {ιR ιRx ιT ιDL ιUL ιE : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιDL] [DecidableEq ιDL] [Nonempty ιDL]
    [Fintype ιUL] [DecidableEq ιUL] [Nonempty ιUL]
    [Fintype ιE] [DecidableEq ιE] [Nonempty ιE]
    (LBRU : ιDL → ℝ) (hRU : ιDL → ιR → ℂ)
    (LBRE : ιE → ℝ) (hRE : ιE → ιR → ℂ)
    (HBR : Matrix ιR ιT ℂ) (LVB : ιUL → ℝ) (HRB : Matrix ιRx ιR ℂ) (hVR : ιUL → ιR → ℂ)
    (hER : ιE → ιR → ℂ) (ρ : ιE → ℝ) (HBBDL : Matrix ιRx ιT ℂ) (LBRB : ℝ)
    (hVU : ιUL → ιR → ιDL → ℂ) (hVE : ιUL → ιR → ιE → ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σUSq σESq σBSq : ℝ)
    (CDLmin CULmin Pmax : ℝ)
    (r : ιUL → ιRx → ℂ) (p : ιUL → ℝ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ)
    (q : ιR → ℂ) :
    IsFeasibleP1 LBRU hRU LBRE hRE HBR LVB HRB hVR hER ρ HBBDL LBRB hVU hVE
      ξSI Rc σUSq σESq σBSq CDLmin CULmin Pmax r p W Cz q =
      let HBU := fun j ↦ outerRow (dlCascadedChannel (LBRU j) (hRU j) q HBR)
      let HBE := fun l ↦ outerRow (dlCascadedChannel (LBRE l) (hRE l) q HBR)
      let Cs := txSignalCov W Cz
      (CDLmin ≤ dlSecrecyCapacity
          (fun j ↦ dlUserSINR HBU W Cz p (fun k j' ↦ dotProduct q (hVU k · j')) σUSq j)
          (fun l j ↦ dlEveSINR HBE W Cz p (fun k l' ↦ dotProduct q (hVE k · l')) σESq l j) ∧
        CULmin ≤ ulSecrecyCapacity
          (fun k ↦ ulBsSINR (fun k' ↦ ulCascadedChannel (LVB k') HRB q (hVR k'))
            (assembledEchoChannel HRB hER hRE HBR ρ q) (siChannel HBBDL LBRB HRB q HBR)
            ξSI Rc σBSq p Cs (r k) k)
          (fun l k ↦ ulEveSINR HBE p (fun k' l' ↦ dotProduct q (hVE k' · l')) Cs σESq l k) ∧
        (Cs.trace).re + (∑ k : ιUL, p k) ≤ Pmax ∧
        (∀ k, 0 ≤ p k) ∧
        (∀ j, (W j).PosSemidef) ∧ Cz.PosSemidef ∧
        (∀ j, (W j).rank = 1) ∧
        IsUnitModulusPhase q) := by
  rfl

/-- Feasibility predicate for problem $P_2$ (`\label{P2}`, equations `\label{C1b}`–`\label{C5b}`
plus `\label{C3a}`–`\label{C7a}`). -/
def IsFeasibleP2 {ιR ιRx ιT ιDL ιUL ιE : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    [Fintype ιE] [DecidableEq ιE]
    (LBRU : ιDL → ℝ) (hRU : ιDL → ιR → ℂ)
    (LBRE : ιE → ℝ) (hRE : ιE → ιR → ℂ)
    (HBR : Matrix ιR ιT ℂ) (LVB : ιUL → ℝ) (HRB : Matrix ιRx ιR ℂ) (hVR : ιUL → ιR → ℂ)
    (hER : ιE → ιR → ℂ) (ρ : ιE → ℝ) (HBBDL : Matrix ιRx ιT ℂ) (LBRB : ℝ)
    (hVU : ιUL → ιR → ιDL → ℂ) (hVE : ιUL → ιR → ιE → ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σUSq σESq σBSq : ℝ)
    (γUDLmin γEDLmax γBmin γEULmax Pmax : ℝ)
    (r : ιUL → ιRx → ℂ) (p : ιUL → ℝ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ)
    (q : ιR → ℂ) (α : ℝ) : Prop :=
  let HBU := fun j ↦ outerRow (dlCascadedChannel (LBRU j) (hRU j) q HBR)
  let HBE := fun l ↦ outerRow (dlCascadedChannel (LBRE l) (hRE l) q HBR)
  let Cs := txSignalCov W Cz
  (∀ j, γUDLmin ≤ dlUserSINR HBU W Cz p (fun k j' ↦ dotProduct q (hVU k · j')) σUSq j) ∧
    (∀ j l, dlEveSINR HBE W Cz p (fun k l' ↦ dotProduct q (hVE k · l')) σESq l j ≤ γEDLmax) ∧
    (∀ k, γBmin ≤ ulBsSINR (fun k' ↦ ulCascadedChannel (LVB k') HRB q (hVR k'))
      (assembledEchoChannel HRB hER hRE HBR ρ q) (siChannel HBBDL LBRB HRB q HBR)
      ξSI Rc σBSq p Cs (r k) k) ∧
    (∀ k l, ulEveSINR HBE p (fun k' l' ↦ dotProduct q (hVE k' · l')) Cs σESq l k ≤ γEULmax) ∧
    (∀ l, α ≤ targetSensingPower HBE Cs l) ∧
    (Cs.trace).re + (∑ k : ιUL, p k) ≤ Pmax ∧
    (∀ k, 0 ≤ p k) ∧
    (∀ j, (W j).PosSemidef) ∧ Cz.PosSemidef ∧
    (∀ j, (W j).rank = 1) ∧
    IsUnitModulusPhase q

lemma isFeasibleP2_def {ιR ιRx ιT ιDL ιUL ιE : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    [Fintype ιE] [DecidableEq ιE]
    (LBRU : ιDL → ℝ) (hRU : ιDL → ιR → ℂ)
    (LBRE : ιE → ℝ) (hRE : ιE → ιR → ℂ)
    (HBR : Matrix ιR ιT ℂ) (LVB : ιUL → ℝ) (HRB : Matrix ιRx ιR ℂ) (hVR : ιUL → ιR → ℂ)
    (hER : ιE → ιR → ℂ) (ρ : ιE → ℝ) (HBBDL : Matrix ιRx ιT ℂ) (LBRB : ℝ)
    (hVU : ιUL → ιR → ιDL → ℂ) (hVE : ιUL → ιR → ιE → ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σUSq σESq σBSq : ℝ)
    (γUDLmin γEDLmax γBmin γEULmax Pmax : ℝ)
    (r : ιUL → ιRx → ℂ) (p : ιUL → ℝ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ)
    (q : ιR → ℂ) (α : ℝ) :
    IsFeasibleP2 LBRU hRU LBRE hRE HBR LVB HRB hVR hER ρ HBBDL LBRB hVU hVE
      ξSI Rc σUSq σESq σBSq γUDLmin γEDLmax γBmin γEULmax Pmax r p W Cz q α =
      let HBU := fun j ↦ outerRow (dlCascadedChannel (LBRU j) (hRU j) q HBR)
      let HBE := fun l ↦ outerRow (dlCascadedChannel (LBRE l) (hRE l) q HBR)
      let Cs := txSignalCov W Cz
      ((∀ j, γUDLmin ≤ dlUserSINR HBU W Cz p (fun k j' ↦ dotProduct q (hVU k · j')) σUSq j) ∧
        (∀ j l, dlEveSINR HBE W Cz p (fun k l' ↦ dotProduct q (hVE k · l')) σESq l j ≤ γEDLmax) ∧
        (∀ k, γBmin ≤ ulBsSINR (fun k' ↦ ulCascadedChannel (LVB k') HRB q (hVR k'))
          (assembledEchoChannel HRB hER hRE HBR ρ q) (siChannel HBBDL LBRB HRB q HBR)
          ξSI Rc σBSq p Cs (r k) k) ∧
        (∀ k l, ulEveSINR HBE p (fun k' l' ↦ dotProduct q (hVE k' · l')) Cs σESq l k ≤ γEULmax) ∧
        (∀ l, α ≤ targetSensingPower HBE Cs l) ∧
        (Cs.trace).re + (∑ k : ιUL, p k) ≤ Pmax ∧
        (∀ k, 0 ≤ p k) ∧
        (∀ j, (W j).PosSemidef) ∧ Cz.PosSemidef ∧
        (∀ j, (W j).rank = 1) ∧
        IsUnitModulusPhase q) := by
  rfl

/-- Downlink SINR-threshold bound (`\label{secineq}`): if
$\gamma_{U_j} \ge \gamma_{U,\mathrm{DL}}^{(\min)}$ and
$0 \le \gamma_{E_l, \mathrm{DL}}^{(j)} \le \gamma_{E,\mathrm{DL}}^{(\max)}$ for all $j, l$, then
$C_{s,\mathrm{DL}} \ge \log_2(1 + \gamma_{U,\mathrm{DL}}^{(\min)}) -
\log_2(1 + \gamma_{E,\mathrm{DL}}^{(\max)})$. -/
theorem dlSecrecyCapacity_ge_of_sinr_bounds {ιDL ιE : Type*} [Fintype ιDL] [Nonempty ιDL]
    [Fintype ιE] [Nonempty ιE]
    {γU : ιDL → ℝ} {γEDL : ιE → ιDL → ℝ} {γUDLmin γEDLmax : ℝ}
    (hγUmin : 0 ≤ γUDLmin)
    (hU : ∀ j, γUDLmin ≤ γU j)
    (hE0 : ∀ l j, 0 ≤ γEDL l j)
    (hE : ∀ j l, γEDL l j ≤ γEDLmax) :
    shannonCap γUDLmin - shannonCap γEDLmax ≤ dlSecrecyCapacity γU γEDL := by
  rw [dlSecrecyCapacity_def, Finset.le_inf'_iff]
  rintro ⟨j, l⟩ _
  have h1 : shannonCap γUDLmin ≤ shannonCap (γU j) := shannonCap_mono (by linarith) (hU j)
  have h2 : shannonCap (γEDL l j) ≤ shannonCap γEDLmax :=
    shannonCap_mono (by linarith [hE0 l j]) (hE j l)
  rw [secrecyRate_def]
  exact le_trans (by linarith) (le_max_right 0 _)

/-- Uplink SINR-threshold bound: if $\gamma_{B, k} \ge \gamma_B^{(\min)}$ and
$0 \le \gamma_{E_l, \mathrm{UL}}^{(k)} \le \gamma_{E, \mathrm{UL}}^{(\max)}$ for all $k, l$, then
$C_{s,\mathrm{UL}} \ge \log_2(1 + \gamma_B^{(\min)}) -
\log_2(1 + \gamma_{E,\mathrm{UL}}^{(\max)})$. -/
theorem ulSecrecyCapacity_ge_of_sinr_bounds {ιUL ιE : Type*} [Fintype ιUL] [Nonempty ιUL]
    [Fintype ιE] [Nonempty ιE]
    {γB : ιUL → ℝ} {γEUL : ιE → ιUL → ℝ} {γBmin γEULmax : ℝ}
    (hγBmin : 0 ≤ γBmin)
    (hB : ∀ k, γBmin ≤ γB k)
    (hE0 : ∀ l k, 0 ≤ γEUL l k)
    (hE : ∀ k l, γEUL l k ≤ γEULmax) :
    shannonCap γBmin - shannonCap γEULmax ≤ ulSecrecyCapacity γB γEUL := by
  rw [ulSecrecyCapacity_def, ← dlSecrecyCapacity_def]
  exact dlSecrecyCapacity_ge_of_sinr_bounds hγBmin hB hE0 hE

/-- Every feasible solution of $P_2$ satisfies all constraints of $P_1$ for threshold secrecy
targets $C_{\mathrm{DL}}^{(\min)} = C_{U,\mathrm{DL}}^{(\min)} - C_{E,\mathrm{DL}}^{(\max)}$ and
$C_{\mathrm{UL}}^{(\min)} = C_B^{(\min)} - C_{E,\mathrm{UL}}^{(\max)}$, with worst-case target
sensing power at least $\alpha$. -/
theorem isFeasibleP2_imp_isFeasibleP1 {ιR ιRx ιT ιDL ιUL ιE : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιDL] [DecidableEq ιDL] [Nonempty ιDL]
    [Fintype ιUL] [DecidableEq ιUL] [Nonempty ιUL]
    [Fintype ιE] [DecidableEq ιE] [Nonempty ιE]
    (LBRU : ιDL → ℝ) (hRU : ιDL → ιR → ℂ)
    (LBRE : ιE → ℝ) (hRE : ιE → ιR → ℂ)
    (HBR : Matrix ιR ιT ℂ) (LVB : ιUL → ℝ) (HRB : Matrix ιRx ιR ℂ) (hVR : ιUL → ιR → ℂ)
    (hER : ιE → ιR → ℂ) (ρ : ιE → ℝ) (HBBDL : Matrix ιRx ιT ℂ) (LBRB : ℝ)
    (hVU : ιUL → ιR → ιDL → ℂ) (hVE : ιUL → ιR → ιE → ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) {σUSq σESq σBSq : ℝ} (hσE : 0 < σESq)
    {γUDLmin γEDLmax γBmin γEULmax Pmax : ℝ}
    (hγU : 0 ≤ γUDLmin) (hγB : 0 ≤ γBmin)
    {r : ιUL → ιRx → ℂ} {p : ιUL → ℝ} {W : ιDL → Matrix ιT ιT ℂ} {Cz : Matrix ιT ιT ℂ}
    {q : ιR → ℂ} {α : ℝ}
    (hf : IsFeasibleP2 LBRU hRU LBRE hRE HBR LVB HRB hVR hER ρ HBBDL LBRB hVU hVE
      ξSI Rc σUSq σESq σBSq γUDLmin γEDLmax γBmin γEULmax Pmax r p W Cz q α) :
    IsFeasibleP1 LBRU hRU LBRE hRE HBR LVB HRB hVR hER ρ HBBDL LBRB hVU hVE
      ξSI Rc σUSq σESq σBSq
      (shannonCap γUDLmin - shannonCap γEDLmax)
      (shannonCap γBmin - shannonCap γEULmax) Pmax r p W Cz q ∧
      α ≤ minTargetSensingPower
        (fun l ↦ outerRow (dlCascadedChannel (LBRE l) (hRE l) q HBR))
        (txSignalCov W Cz) := by
  rcases hf with ⟨hC1, hC2, hC3, hC4, hC5, hPmax, hp, hW, hCz, hrank, hq⟩
  set HBE : ιE → Matrix ιT ιT ℂ :=
    fun l ↦ outerRow (dlCascadedChannel (LBRE l) (hRE l) q HBR)
  set hVEq : ιUL → ιE → ℂ := fun k l ↦ dotProduct q (fun n ↦ hVE k n l)
  set Cs : Matrix ιT ιT ℂ := txSignalCov W Cz
  have hHBE : ∀ l, (HBE l).PosSemidef := fun l ↦ posSemidef_outerRow _
  have hCs : Cs.PosSemidef := posSemidef_txSignalCov hW hCz
  have hEDL_nonneg : ∀ l j, 0 ≤ dlEveSINR HBE W Cz p hVEq σESq l j := fun l j ↦ by
    rw [dlEveSINR_def]
    exact div_nonneg ((hHBE l).hermTraceInner_nonneg (hW j))
      (dlInterferencePlusNoise_pos (hHBE l) hW hCz hp _ hσE j).le
  have hEUL_nonneg : ∀ l k, 0 ≤ ulEveSINR HBE p hVEq Cs σESq l k := fun l k ↦ by
    rw [ulEveSINR_def]
    exact div_nonneg (mul_nonneg (hp k) (sq_nonneg _))
      (ulEveInterferencePlusNoise_pos (hHBE l) hp _ hCs hσE k).le
  refine ⟨⟨?_, ?_, hPmax, hp, hW, hCz, hrank, hq⟩,
    (epigraph_minTargetSensingPower_iff HBE Cs α).mpr hC5⟩
  · exact dlSecrecyCapacity_ge_of_sinr_bounds hγU hC1 hEDL_nonneg hC2
  · exact ulSecrecyCapacity_ge_of_sinr_bounds hγB hC3 hEUL_nonneg hC4

/-! ### Section III-B.1: Optimal MMSE Receive Combiner and Rayleigh Quotient Maximization -/

/-- Optimal BS receive combining vector
$\mathbf{r}_k^{(\mathrm{opt})} = \mathbf{D}_k^{-1}(\mathbf{p}, \mathbf{C}_s) \mathbf{h}_{V_k B}$
(equation `\label{uopt}`). -/
noncomputable def optReceiveCombiner {ιRx : Type*} [Fintype ιRx] [DecidableEq ιRx]
    (Dk : Matrix ιRx ιRx ℂ) (hVkB : ιRx → ℂ) : ιRx → ℂ :=
  Matrix.mulVec Dk⁻¹ hVkB

lemma optReceiveCombiner_def {ιRx : Type*} [Fintype ιRx] [DecidableEq ιRx]
    (Dk : Matrix ιRx ιRx ℂ) (hVkB : ιRx → ℂ) :
    optReceiveCombiner Dk hVkB = Matrix.mulVec Dk⁻¹ hVkB := by
  rfl

/-- Optimal BS uplink SINR
$\gamma_{B,k}^{(\mathrm{opt})} = p_k \mathbf{h}_{V_k B}^H
\mathbf{D}_k^{-1}(\mathbf{p}, \mathbf{C}_s) \mathbf{h}_{V_k B}$ (equation `\label{snrbsopt}`). -/
noncomputable def optUlBsSINR {ιRx : Type*} [Fintype ιRx] [DecidableEq ιRx]
    (pk : ℝ) (Dk : Matrix ιRx ιRx ℂ) (hVkB : ιRx → ℂ) : ℝ :=
  pk * hermQuadForm Dk⁻¹ hVkB

lemma optUlBsSINR_def {ιRx : Type*} [Fintype ιRx] [DecidableEq ιRx]
    (pk : ℝ) (Dk : Matrix ιRx ιRx ℂ) (hVkB : ιRx → ℂ) :
    optUlBsSINR pk Dk hVkB = pk * hermQuadForm Dk⁻¹ hVkB := by
  rfl

private lemma posDef_mulVec_inv {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.PosDef) (v : n → ℂ) :
    Matrix.mulVec D (Matrix.mulVec D⁻¹ v) = v := by
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D hdet, Matrix.one_mulVec]

private lemma hermQuadForm_posDef_mulVec_inv {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.PosDef) (h : n → ℂ) :
    hermQuadForm D (Matrix.mulVec D⁻¹ h) = hermQuadForm D⁻¹ h := by
  rw [hermQuadForm_def, hermQuadForm_def, posDef_mulVec_inv hD h,
    Matrix.star_mulVec, hD.inv.isHermitian, Matrix.dotProduct_mulVec]

private lemma dotProduct_star_mulVec_inv {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.PosDef) (h : n → ℂ) :
    dotProduct (star (Matrix.mulVec D⁻¹ h)) h = (hermQuadForm D⁻¹ h : ℂ) := by
  have hsym : dotProduct (star (Matrix.mulVec D⁻¹ h)) h =
      dotProduct (star h) (Matrix.mulVec D⁻¹ h) := by
    rw [Matrix.star_mulVec, hD.inv.isHermitian, Matrix.dotProduct_mulVec]
  have him : (dotProduct (star h) (Matrix.mulVec D⁻¹ h)).im = 0 := by
    by_cases hh : h = 0
    · subst hh; simp
    · have hp := hD.inv.dotProduct_mulVec_pos hh
      rw [Complex.pos_iff] at hp
      exact hp.2.symm
  rw [hsym, hermQuadForm_def]
  exact (Complex.re_add_im _).symm.trans (by simp [him])

/-- Generalized Cauchy–Schwarz / Rayleigh-quotient upper bound for positive definite Hermitian
matrices: for any $\mathbf{D} \succ 0$ and vectors $\mathbf{h}, \mathbf{r} \in \mathbb{C}^n$,
$|\mathbf{r}^H \mathbf{h}|^2 \le (\mathbf{r}^H \mathbf{D} \mathbf{r})
(\mathbf{h}^H \mathbf{D}^{-1} \mathbf{h})$. -/
theorem norm_dotProduct_sq_le_hermQuadForm_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.PosDef) (h r : n → ℂ) :
    ‖dotProduct (star r) h‖ ^ 2 ≤ hermQuadForm D r * hermQuadForm D⁻¹ h := by
  by_cases hh : h = 0
  · subst hh
    simp
  have hDinv : D⁻¹.PosDef := hD.inv
  have hden_pos : 0 < hermQuadForm D⁻¹ h := hermQuadForm_pos_of_posDef hDinv hh
  set v : n → ℂ := Matrix.mulVec D⁻¹ h
  have hDv : Matrix.mulVec D v = h := posDef_mulVec_inv hD h
  set z : ℂ := dotProduct (star r) h
  set q : ℝ := hermQuadForm D⁻¹ h
  set α : ℂ := star z / (q : ℂ)
  have hquad_nonneg : 0 ≤ hermQuadForm D (r - α • v) :=
    hermQuadForm_nonneg_of_posSemidef hD.posSemidef (r - α • v)
  have hexpand : hermQuadForm D (r - α • v) = hermQuadForm D r - ‖z‖ ^ 2 / q := by
    rw [hermQuadForm_def]
    have hmul : Matrix.mulVec D (r - α • v) = Matrix.mulVec D r - α • h := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hDv]
    have hrv : dotProduct (star v) (Matrix.mulVec D r) = star z := by
      have hvec : star v ᵥ* D = star h := by
        calc
          star v ᵥ* D = star v ᵥ* Dᴴ := by rw [hD.isHermitian]
          _ = star (D *ᵥ v) := by
                ext j
                simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
                  mul_comm]
          _ = star h := by rw [hDv]
      rw [Matrix.dotProduct_mulVec, hvec]
      simp [z, dotProduct, mul_comm]
    have hvh : dotProduct (star v) h = (q : ℂ) := dotProduct_star_mulVec_inv hD h
    have hcalc : dotProduct (star (r - α • v)) (Matrix.mulVec D (r - α • v)) =
        dotProduct (star r) (Matrix.mulVec D r) - ((‖z‖ ^ 2 / q : ℝ) : ℂ) := by
      rw [hmul, star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hrv, hvh]
      have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
      have hzconj : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]
      change star r ⬝ᵥ D *ᵥ r - α * z - (star α * star z - star α * (α * ↑q)) =
        star r ⬝ᵥ D *ᵥ r - ↑(‖z‖ ^ 2 / q)
      have hα_star : star α = z / (q : ℂ) := by
        simp [α, star_div₀]
      rw [hα_star]
      dsimp only [α]
      rw [Complex.ofReal_div, hzconj]
      field_simp [hq0]
      ring
    rw [hcalc, Complex.sub_re, Complex.ofReal_re, ← hermQuadForm_def]
  rw [hexpand] at hquad_nonneg
  have hdiv : ‖z‖ ^ 2 / q ≤ hermQuadForm D r := by linarith
  exact (div_le_iff₀ hden_pos).mp hdiv

/-- Exact attainment of the optimal BS uplink SINR (`\label{snrbsopt}`) at
$\mathbf{r}_k^{(\mathrm{opt})} = \mathbf{D}_k^{-1} \mathbf{h}_{V_k B}$ whenever
$\mathbf{h}_{V_k B} \neq 0$. -/
theorem ulBsSINR_optReceiveCombiner {ιRx ιT ιUL : Type*} [Fintype ιRx] [DecidableEq ιRx]
    [Fintype ιT] [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    {ξSI : ℝ} (hξ : 0 ≤ ξSI) {Rc : Matrix ιRx ιRx ℂ} (hRc : Rc.PosSemidef)
    {σBSq : ℝ} (hσ : 0 < σBSq) {p : ιUL → ℝ} (hp : ∀ k', 0 ≤ p k')
    {Cs : Matrix ιT ιT ℂ} (hCs : Cs.PosSemidef) (k : ιUL) (hh : hVB k ≠ 0) :
    let Dk := ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k
    ulBsSINR hVB HBEB HBB ξSI Rc σBSq p Cs (optReceiveCombiner Dk (hVB k)) k =
      optUlBsSINR (p k) Dk (hVB k) := by
  intro Dk
  have hD : Dk.PosDef := posDef_ulInterferenceCov hVB HBEB HBB hξ hRc hσ hp hCs k
  have hDinv : Dk⁻¹.PosDef := hD.inv
  rw [ulBsSINR_def, optUlBsSINR_def, optReceiveCombiner_def, hermQuadForm_outerCol]
  have hden_eq : hermQuadForm Dk (Matrix.mulVec Dk⁻¹ (hVB k)) = hermQuadForm Dk⁻¹ (hVB k) :=
    hermQuadForm_posDef_mulVec_inv hD (hVB k)
  have hdot_eq : dotProduct (star (Matrix.mulVec Dk⁻¹ (hVB k))) (hVB k) =
      (hermQuadForm Dk⁻¹ (hVB k) : ℂ) :=
    dotProduct_star_mulVec_inv hD (hVB k)
  have hpos : 0 < hermQuadForm Dk⁻¹ (hVB k) := hermQuadForm_pos_of_posDef hDinv hh
  rw [hden_eq, hdot_eq, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  field_simp [hpos.ne']

/-- Optimality of $\gamma_{B,k}^{(\mathrm{opt})}$ over all receive combining vectors
$\mathbf{r}_k \in \mathbb{C}^{N_r}$ (equations `\label{uopt}` and `\label{snrbsopt}`). -/
theorem ulBsSINR_le_optUlBsSINR {ιRx ιT ιUL : Type*} [Fintype ιRx] [DecidableEq ιRx]
    [Fintype ιT] [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    {ξSI : ℝ} (hξ : 0 ≤ ξSI) {Rc : Matrix ιRx ιRx ℂ} (hRc : Rc.PosSemidef)
    {σBSq : ℝ} (hσ : 0 < σBSq) {p : ιUL → ℝ} (hp : ∀ k', 0 ≤ p k')
    {Cs : Matrix ιT ιT ℂ} (hCs : Cs.PosSemidef) (k : ιUL) (r : ιRx → ℂ) :
    ulBsSINR hVB HBEB HBB ξSI Rc σBSq p Cs r k ≤
      optUlBsSINR (p k) (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k) (hVB k) := by
  set Dk := ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k
  have hD : Dk.PosDef := posDef_ulInterferenceCov hVB HBEB HBB hξ hRc hσ hp hCs k
  by_cases hr : r = 0
  · subst hr
    simp only [ulBsSINR_def, hermQuadForm_zero_right, mul_zero, zero_div, optUlBsSINR_def]
    exact mul_nonneg (hp k) (hermQuadForm_nonneg_of_posSemidef hD.inv.posSemidef (hVB k))
  · rw [ulBsSINR_def, optUlBsSINR_def, hermQuadForm_outerCol]
    have hden_pos : 0 < hermQuadForm Dk r := hermQuadForm_pos_of_posDef hD hr
    rw [div_le_iff₀ hden_pos]
    have hcs := norm_dotProduct_sq_le_hermQuadForm_mul_inv hD (hVB k) r
    nlinarith [hp k]

/-- Rank-one radar echo filter optimality (lines 757–762): for
$\mathbf{H}_{BE_l B} = \rho_l \widetilde{\mathbf{h}}_{E_l B} \widetilde{\mathbf{h}}_{BE_l}$ and
$\mathbf{R}_l \succ 0$, the matched-whitening filter
$\mathbf{f}_l^{(\mathrm{opt})} = \mathbf{R}_l^{-1}\widetilde{\mathbf{h}}_{E_l B}$ (an eigenvector of
$\mathbf{R}_l^{-1} \mathbf{H}_{BE_l B} \mathbf{C}_s \mathbf{H}_{BE_l B}^H$ for its unique nonzero
eigenvalue) maximizes `echoSINR` over all receive filters $\mathbf{f}_l$. -/
theorem echoSINR_rankOne_le_opt {ιRx ιT : Type*} [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    (ρl : ℝ) (hElB : ιRx → ℂ) (hBElNorm : ιT → ℂ)
    {Cs : Matrix ιT ιT ℂ} (hCs : Cs.PosSemidef) {Rl : Matrix ιRx ιRx ℂ} (hRl : Rl.PosDef)
    (hhElB : hElB ≠ 0) (fl : ιRx → ℂ) :
    echoSINR (targetEchoChannel ρl hElB hBElNorm) Cs Rl fl ≤
      echoSINR (targetEchoChannel ρl hElB hBElNorm) Cs Rl (optReceiveCombiner Rl hElB) := by
  have h1 := echoSINR_eq_proportional_targetSensingPower ρl zero_lt_one hElB hBElNorm Cs Rl fl
  have h2 := echoSINR_eq_proportional_targetSensingPower ρl zero_lt_one hElB hBElNorm Cs Rl
    (optReceiveCombiner Rl hElB)
  dsimp only at h1 h2
  rw [Real.sqrt_one, one_smul, one_mul] at h1 h2
  rw [h1, h2]
  have htr_nonneg : 0 ≤ ρl ^ 2 * Matrix.hermTraceInner (outerRow hBElNorm) Cs :=
    mul_nonneg (sq_nonneg ρl) ((posSemidef_outerRow _).hermTraceInner_nonneg hCs)
  have hRlinv : Rl⁻¹.PosDef := hRl.inv
  have hden_opt : hermQuadForm Rl (optReceiveCombiner Rl hElB) = hermQuadForm Rl⁻¹ hElB :=
    hermQuadForm_posDef_mulVec_inv hRl hElB
  have hnum_opt : hermQuadForm (outerCol hElB) (optReceiveCombiner Rl hElB) =
      (hermQuadForm Rl⁻¹ hElB) ^ 2 := by
    rw [hermQuadForm_outerCol, optReceiveCombiner_def, dotProduct_star_mulVec_inv hRl hElB]
    have hpos : 0 < hermQuadForm Rl⁻¹ hElB := hermQuadForm_pos_of_posDef hRlinv hhElB
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hpos_inv : 0 < hermQuadForm Rl⁻¹ hElB := hermQuadForm_pos_of_posDef hRlinv hhElB
  have hrhs : (ρl ^ 2 * Matrix.hermTraceInner (outerRow hBElNorm) Cs *
      hermQuadForm (outerCol hElB) (optReceiveCombiner Rl hElB)) /
      hermQuadForm Rl (optReceiveCombiner Rl hElB) =
      ρl ^ 2 * Matrix.hermTraceInner (outerRow hBElNorm) Cs * hermQuadForm Rl⁻¹ hElB := by
    rw [hnum_opt, hden_opt]
    field_simp [hpos_inv.ne']
  rw [hrhs]
  by_cases hfl : fl = 0
  · subst hfl
    simp only [hermQuadForm_zero_right, mul_zero, zero_div]
    exact mul_nonneg htr_nonneg hpos_inv.le
  · have hden_fl : 0 < hermQuadForm Rl fl := hermQuadForm_pos_of_posDef hRl hfl
    rw [div_le_iff₀ hden_fl, hermQuadForm_outerCol]
    have hcs := norm_dotProduct_sq_le_hermQuadForm_mul_inv hRl hElB fl
    nlinarith

/-- Explicit principal-eigenvector identity for the optimal radar echo filter (equation at lines
760–762): $\mathbf{f}_l^{(\mathrm{opt})} = \mathbf{R}_l^{-1} \widetilde{\mathbf{h}}_{E_l B}$ is an
eigenvector of $\mathbf{R}_l^{-1} \mathbf{H}_{BE_l B} \mathbf{C}_s \mathbf{H}_{BE_l B}^H$ with
eigenvalue $\rho_l^2 \mathrm{Tr}[(\widetilde{\mathbf{h}}_{BE_l}^H \widetilde{\mathbf{h}}_{BE_l})
\mathbf{C}_s] (\widetilde{\mathbf{h}}_{E_l B}^H \mathbf{R}_l^{-1} \widetilde{\mathbf{h}}_{E_l B})$
equal to the maximal echo SINR. -/
theorem echoSINR_rankOne_optFilter_isEigenvector {ιRx ιT : Type*}
    [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    (ρl : ℝ) (hElB : ιRx → ℂ) (hBElNorm : ιT → ℂ)
    {Cs : Matrix ιT ιT ℂ} (hCs : Cs.PosSemidef) {Rl : Matrix ιRx ιRx ℂ} (hRl : Rl.PosDef) :
    let HBElB := targetEchoChannel ρl hElB hBElNorm
    let flOpt := optReceiveCombiner Rl hElB
    let eigval : ℝ :=
      ρl ^ 2 * Matrix.hermTraceInner (outerRow hBElNorm) Cs * hermQuadForm Rl⁻¹ hElB
    Matrix.mulVec (Rl⁻¹ * (HBElB * Cs * HBElBᴴ)) flOpt = (eigval : ℂ) • flOpt := by
  intro HBElB flOpt eigval
  have htr_im : (dotProduct hBElNorm (Matrix.mulVec Cs (star hBElNorm))).im = 0 := by
    have h := hCs.dotProduct_mulVec_nonneg (star hBElNorm)
    rw [star_star, Complex.nonneg_iff] at h
    exact h.2.symm
  have htr_eq : dotProduct hBElNorm (Matrix.mulVec Cs (star hBElNorm)) =
      (Matrix.hermTraceInner (outerRow hBElNorm) Cs : ℂ) := by
    rw [hermTraceInner_outerRow_left]
    exact (Complex.re_add_im _).symm.trans (by simp [htr_im])
  have hH_adj : Matrix.mulVec HBElBᴴ flOpt =
      ((ρl : ℂ) * (hermQuadForm Rl⁻¹ hElB : ℂ)) • star hBElNorm := by
    have h1 : Matrix.mulVec HBElBᴴ flOpt =
        ((ρl : ℂ) * dotProduct (star hElB) flOpt) • star hBElNorm := by
      ext t
      simp only [HBElB, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        targetEchoChannel_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
        RCLike.star_def, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have h2 : dotProduct (star hElB) flOpt = (hermQuadForm Rl⁻¹ hElB : ℂ) := by
      have hst := dotProduct_star_mulVec_inv hRl hElB
      have hconj : star (dotProduct (star flOpt) hElB) = dotProduct (star hElB) flOpt := by
        simp [dotProduct, mul_comm]
      rw [← hconj]
      dsimp only [flOpt]
      rw [optReceiveCombiner_def, hst, RCLike.star_def, Complex.conj_ofReal]
    rw [h1, h2]
  have hHBElB_mul : Matrix.mulVec HBElB (Matrix.mulVec Cs (star hBElNorm)) =
      ((ρl : ℂ) * (Matrix.hermTraceInner (outerRow hBElNorm) Cs : ℂ)) • hElB := by
    ext r
    have hsum : ∑ t : ιT, hBElNorm t * Matrix.mulVec Cs (star hBElNorm) t =
        dotProduct hBElNorm (Matrix.mulVec Cs (star hBElNorm)) := rfl
    simp only [HBElB, Matrix.mulVec, dotProduct, targetEchoChannel_apply, Pi.smul_apply,
      smul_eq_mul]
    calc
      ∑ t : ιT, (ρl : ℂ) * (hElB r * hBElNorm t) * (Cs *ᵥ star hBElNorm) t
          = (ρl : ℂ) * hElB r * ∑ t : ιT, hBElNorm t * (Cs *ᵥ star hBElNorm) t := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = (ρl : ℂ) * (Matrix.hermTraceInner (outerRow hBElNorm) Cs : ℂ) * hElB r := by
              rw [hsum, htr_eq]
              ring
  calc
    Matrix.mulVec (Rl⁻¹ * (HBElB * Cs * HBElBᴴ)) flOpt
        = Matrix.mulVec Rl⁻¹
            (Matrix.mulVec HBElB (Matrix.mulVec Cs (Matrix.mulVec HBElBᴴ flOpt))) := by
            rw [Matrix.mul_assoc HBElB Cs HBElBᴴ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              ← Matrix.mulVec_mulVec]
    _ = ((eigval : ℝ) : ℂ) • flOpt := by
          rw [hH_adj, Matrix.mulVec_smul, Matrix.mulVec_smul, hHBElB_mul, smul_smul,
            Matrix.mulVec_smul]
          dsimp only [flOpt, eigval]
          rw [optReceiveCombiner_def]
          congr 1
          push_cast
          ring

/-! ### Section III-B.2: Reformulation $P_3$, Taylor SCA Surrogate, Theorem 1, and $P_4^{(n)}$ -/

/-- Feasibility predicate for problem $P_3$ (`\label{P3}`, retaining the sensing constraint
`targetSensingPower HBE Cs l ≥ α` from `\label{C5b}`). -/
def IsFeasibleP3 {ιRx ιT ιDL ιUL ιE : Type*}
    [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    (HBU : ιDL → Matrix ιT ιT ℂ) (HBE : ιE → Matrix ιT ιT ℂ)
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    (hVUq : ιUL → ιDL → ℂ) (hVEq : ιUL → ιE → ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σUSq σESq σBSq : ℝ)
    (γUDLmin γEDLmax γBmin γEULmax Pmax : ℝ)
    (p : ιUL → ℝ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ) (α : ℝ) : Prop :=
  let Cs : Matrix ιT ιT ℂ := txSignalCov W Cz
  (∀ j, 0 ≤ Matrix.hermTraceInner (HBU j) (W j) -
      γUDLmin * dlInterferencePlusNoise (HBU j) W Cz p (fun k ↦ hVUq k j) σUSq j) ∧
    (∀ j l, Matrix.hermTraceInner (HBE l) (W j) -
      γEDLmax * dlInterferencePlusNoise (HBE l) W Cz p (fun k ↦ hVEq k l) σESq j ≤ 0) ∧
    (∀ k, γBmin ≤ optUlBsSINR (p k) (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k) (hVB k)) ∧
    (∀ k l, p k * ‖hVEq k l‖ ^ 2 -
      γEULmax * ulEveInterferencePlusNoise (HBE l) p (fun k' ↦ hVEq k' l) Cs σESq k ≤ 0) ∧
    (∀ l, α ≤ targetSensingPower HBE Cs l) ∧
    (Cs.trace).re + (∑ k : ιUL, p k) ≤ Pmax ∧
    (∀ k, 0 ≤ p k) ∧
    (∀ j, (W j).PosSemidef) ∧ Cz.PosSemidef ∧
    (∀ j, (W j).rank = 1)

lemma isFeasibleP3_def {ιRx ιT ιDL ιUL ιE : Type*}
    [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    (HBU : ιDL → Matrix ιT ιT ℂ) (HBE : ιE → Matrix ιT ιT ℂ)
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    (hVUq : ιUL → ιDL → ℂ) (hVEq : ιUL → ιE → ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σUSq σESq σBSq : ℝ)
    (γUDLmin γEDLmax γBmin γEULmax Pmax : ℝ)
    (p : ιUL → ℝ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ) (α : ℝ) :
    IsFeasibleP3 HBU HBE hVB HBEB HBB hVUq hVEq ξSI Rc σUSq σESq σBSq
      γUDLmin γEDLmax γBmin γEULmax Pmax p W Cz α =
      let Cs : Matrix ιT ιT ℂ := txSignalCov W Cz
      ((∀ j, 0 ≤ Matrix.hermTraceInner (HBU j) (W j) -
          γUDLmin * dlInterferencePlusNoise (HBU j) W Cz p (fun k ↦ hVUq k j) σUSq j) ∧
        (∀ j l, Matrix.hermTraceInner (HBE l) (W j) -
          γEDLmax * dlInterferencePlusNoise (HBE l) W Cz p (fun k ↦ hVEq k l) σESq j ≤ 0) ∧
        (∀ k, γBmin ≤ optUlBsSINR (p k)
          (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k) (hVB k)) ∧
        (∀ k l, p k * ‖hVEq k l‖ ^ 2 -
          γEULmax * ulEveInterferencePlusNoise (HBE l) p (fun k' ↦ hVEq k' l) Cs σESq k ≤ 0) ∧
        (∀ l, α ≤ targetSensingPower HBE Cs l) ∧
        (Cs.trace).re + (∑ k : ιUL, p k) ≤ Pmax ∧
        (∀ k, 0 ≤ p k) ∧
        (∀ j, (W j).PosSemidef) ∧ Cz.PosSemidef ∧
        (∀ j, (W j).rank = 1)) := by
  rfl

/-- Exact equivalence between problem $P_2$ (maximized over BS receive combiners
$\{\mathbf{r}_k\}_{k=1}^K$) and problem $P_3$ (`\label{P3}`) for fixed unit-modulus RIS phases $q$
under physical noise-positivity and nonzero uplink channels (or $\gamma_B^{(\min)} \le 0$). -/
theorem exists_isFeasibleP2_iff_isFeasibleP3 {ιR ιRx ιT ιDL ιUL ιE : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    [Fintype ιE] [DecidableEq ιE]
    (LBRU : ιDL → ℝ) (hRU : ιDL → ιR → ℂ)
    (LBRE : ιE → ℝ) (hRE : ιE → ιR → ℂ)
    (HBR : Matrix ιR ιT ℂ) (LVB : ιUL → ℝ) (HRB : Matrix ιRx ιR ℂ) (hVR : ιUL → ιR → ℂ)
    (hER : ιE → ιR → ℂ) (ρ : ιE → ℝ) (HBBDL : Matrix ιRx ιT ℂ) (LBRB : ℝ)
    (hVU : ιUL → ιR → ιDL → ℂ) (hVE : ιUL → ιR → ιE → ℂ)
    {ξSI : ℝ} (hξ : 0 ≤ ξSI) {Rc : Matrix ιRx ιRx ℂ} (hRc : Rc.PosSemidef)
    {σUSq σESq σBSq : ℝ} (hσU : 0 < σUSq) (hσE : 0 < σESq) (hσB : 0 < σBSq)
    (γUDLmin γEDLmax γBmin γEULmax Pmax : ℝ)
    {q : ιR → ℂ} (hq : IsUnitModulusPhase q)
    (hhVB : ∀ k, ulCascadedChannel (LVB k) HRB q (hVR k) ≠ 0)
    (p : ιUL → ℝ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ) (α : ℝ) :
    let HBU : ιDL → Matrix ιT ιT ℂ :=
      fun j ↦ outerRow (dlCascadedChannel (LBRU j) (hRU j) q HBR)
    let HBE : ιE → Matrix ιT ιT ℂ :=
      fun l ↦ outerRow (dlCascadedChannel (LBRE l) (hRE l) q HBR)
    let hVB : ιUL → ιRx → ℂ := fun k ↦ ulCascadedChannel (LVB k) HRB q (hVR k)
    let HBEB : Matrix ιRx ιT ℂ := assembledEchoChannel HRB hER hRE HBR ρ q
    let HBB : Matrix ιRx ιT ℂ := siChannel HBBDL LBRB HRB q HBR
    let hVUq : ιUL → ιDL → ℂ := fun k j ↦ dotProduct q (fun n ↦ hVU k n j)
    let hVEq : ιUL → ιE → ℂ := fun k l ↦ dotProduct q (fun n ↦ hVE k n l)
    (∃ r : ιUL → ιRx → ℂ,
      IsFeasibleP2 LBRU hRU LBRE hRE HBR LVB HRB hVR hER ρ HBBDL LBRB hVU hVE
        ξSI Rc σUSq σESq σBSq γUDLmin γEDLmax γBmin γEULmax Pmax r p W Cz q α) ↔
      IsFeasibleP3 HBU HBE hVB HBEB HBB hVUq hVEq ξSI Rc σUSq σESq σBSq
        γUDLmin γEDLmax γBmin γEULmax Pmax p W Cz α := by
  intro HBU HBE hVB HBEB HBB hVUq hVEq
  set Cs : Matrix ιT ιT ℂ := txSignalCov W Cz
  have hHBU : ∀ j, (HBU j).PosSemidef := fun _ ↦ posSemidef_outerRow _
  have hHBE : ∀ l, (HBE l).PosSemidef := fun _ ↦ posSemidef_outerRow _
  constructor
  · rintro ⟨r, hC1, hC2, hC3, hC4, hC5, hPmax, hp, hW, hCz, hrank, _⟩
    have hCs : Cs.PosSemidef := posSemidef_txSignalCov hW hCz
    refine ⟨?_, ?_, ?_, ?_, hC5, hPmax, hp, hW, hCz, hrank⟩
    · intro j
      have hden : 0 < dlInterferencePlusNoise (HBU j) W Cz p (fun k ↦ hVUq k j) σUSq j :=
        dlInterferencePlusNoise_pos (hHBU j) hW hCz hp _ hσU j
      have hj := hC1 j
      rw [dlUserSINR_def, le_div_iff₀ hden] at hj
      linarith
    · intro j l
      have hden : 0 < dlInterferencePlusNoise (HBE l) W Cz p (fun k ↦ hVEq k l) σESq j :=
        dlInterferencePlusNoise_pos (hHBE l) hW hCz hp _ hσE j
      have hjl := hC2 j l
      rw [dlEveSINR_def, div_le_iff₀ hden] at hjl
      linarith
    · intro k
      exact le_trans (hC3 k)
        (ulBsSINR_le_optUlBsSINR hVB HBEB HBB hξ hRc hσB hp hCs k (r k))
    · intro k l
      have hden : 0 < ulEveInterferencePlusNoise (HBE l) p (fun k' ↦ hVEq k' l) Cs σESq k :=
        ulEveInterferencePlusNoise_pos (hHBE l) hp _ hCs hσE k
      have hkl := hC4 k l
      rw [ulEveSINR_def, div_le_iff₀ hden] at hkl
      linarith
  · rintro ⟨hC1, hC2, hC3, hC4, hC5, hPmax, hp, hW, hCz, hrank⟩
    have hCs : Cs.PosSemidef := posSemidef_txSignalCov hW hCz
    let rOpt : ιUL → ιRx → ℂ :=
      fun k ↦ optReceiveCombiner (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k) (hVB k)
    refine ⟨rOpt, ?_, ?_, ?_, ?_, hC5, hPmax, hp, hW, hCz, hrank, hq⟩
    · intro j
      have hden : 0 < dlInterferencePlusNoise (HBU j) W Cz p (fun k ↦ hVUq k j) σUSq j :=
        dlInterferencePlusNoise_pos (hHBU j) hW hCz hp _ hσU j
      rw [dlUserSINR_def, le_div_iff₀ hden]
      linarith [hC1 j]
    · intro j l
      have hden : 0 < dlInterferencePlusNoise (HBE l) W Cz p (fun k ↦ hVEq k l) σESq j :=
        dlInterferencePlusNoise_pos (hHBE l) hW hCz hp _ hσE j
      rw [dlEveSINR_def, div_le_iff₀ hden]
      linarith [hC2 j l]
    · intro k
      have heq := ulBsSINR_optReceiveCombiner hVB HBEB HBB hξ hRc hσB hp hCs k (hhVB k)
      dsimp only [rOpt]
      rw [heq]
      exact hC3 k
    · intro k l
      have hden : 0 < ulEveInterferencePlusNoise (HBE l) p (fun k' ↦ hVEq k' l) Cs σESq k :=
        ulEveInterferencePlusNoise_pos (hHBE l) hp _ hCs hσE k
      rw [ulEveSINR_def, div_le_iff₀ hden]
      linarith [hC4 k l]

/-- Witness confirming why the omitted epigraph constraint $P_s^{(l)} \ge \alpha$ (`\label{C5b}`)
must be retained in problem $P_3$ (`\label{P3}`, lines 1011–1038): without $P_s^{(l)} \ge \alpha$,
the remaining constraints of `\label{P3}` do not reference $\alpha$, so any feasible transmit tuple
$(\mathbf{p}, \mathbf{W}, \mathbf{C}_z)$ satisfies those constraints for arbitrarily large $\alpha
\in \mathbb{R}$, making $\max \alpha = +\infty$ even while the true sensing power $P_s^{(l)}$ is
bounded by $P_{\max}$. -/
theorem p3_omitted_sensing_bound_unbounded :
    let H : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let hVB : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let H0 : Matrix (Fin 1) (Fin 1) ℂ := 0
    let h0 : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 0
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let W : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let Cz : Matrix (Fin 1) (Fin 1) ℂ := 0
    targetSensingPower H (txSignalCov W Cz) 0 = 1 ∧
      ∀ M : ℝ, ∃ α : ℝ, M < α ∧
        ((∀ j, 0 ≤ Matrix.hermTraceInner (H j) (W j) -
            (1 / 2 : ℝ) * dlInterferencePlusNoise (H j) W Cz p (fun k ↦ h0 k j) 1 j) ∧
          (∀ j l, Matrix.hermTraceInner (H l) (W j) -
            2 * dlInterferencePlusNoise (H l) W Cz p (fun k ↦ h0 k l) 1 j ≤ 0) ∧
          (∀ k, (1 / 2 : ℝ) ≤ optUlBsSINR (p k)
            (ulInterferenceCov hVB H0 H0 0 H0 1 p (txSignalCov W Cz) k) (hVB k)) ∧
          (∀ k l, p k * ‖h0 k l‖ ^ 2 -
            1 * ulEveInterferencePlusNoise (H l) p (fun k' ↦ h0 k' l) (txSignalCov W Cz) 1 k ≤ 0) ∧
          ((txSignalCov W Cz).trace).re + (∑ k : Fin 1, p k) ≤ 2 ∧
          (∀ k, 0 ≤ p k) ∧ (∀ j, (W j).PosSemidef) ∧ Cz.PosSemidef ∧
          (∀ j, (W j).rank = 1)) := by
  dsimp only
  have htr11 : Matrix.hermTraceInner (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 = 1 := by
    simp [Matrix.hermTraceInner_def, Matrix.trace]
  have htr10 : Matrix.hermTraceInner (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 = 0 := by simp
  have hCs : txSignalCov (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 = 1 := by
    simp [txSignalCov_def]
  have hUl : ulInterferenceCov (fun _ _ : Fin 1 ↦ (1 : ℂ))
      (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 0 1 (fun _ : Fin 1 ↦ (1 : ℝ)) 1 0 = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [ulInterferenceCov_def]
  refine ⟨by simp [targetSensingPower_def, hCs, htr11], fun M ↦ ⟨M + 1, by linarith, ?_⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Matrix.PosSemidef.zero, ?_⟩
  · intro j; fin_cases j
    simp [dlInterferencePlusNoise_def, htr11, htr10]
    norm_num
  · intro j l; fin_cases j; fin_cases l
    simp [dlInterferencePlusNoise_def, htr11, htr10]
  · intro k; fin_cases k
    change (1 / 2 : ℝ) ≤ optUlBsSINR 1
      (ulInterferenceCov (fun _ _ : Fin 1 ↦ 1) 0 0 0 0 1 (fun _ ↦ 1)
        (txSignalCov (fun _ ↦ 1) 0) 0) (fun _ ↦ 1)
    rw [hCs, hUl, optUlBsSINR_def, inv_one]
    simp [hermQuadForm_def, dotProduct, Matrix.mulVec]
    norm_num
  · intro k l; fin_cases k; fin_cases l
    simp [ulEveInterferencePlusNoise_def, hCs, htr11]
  · simp [hCs, Matrix.trace]
    norm_num
  · intro k; norm_num
  · intro j; exact Matrix.PosSemidef.one
  · intro j
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) = outerCol (fun _ : Fin 1 ↦ (1 : ℂ)) := by
      ext a b; fin_cases a; fin_cases b; simp [outerCol_apply]
    rw [h1]
    apply rank_outerCol_eq_one
    intro h0
    have h00 : (1 : ℂ) = 0 := congrFun h0 0
    norm_num at h00

/-- First-order Taylor tangent approximation of $\mathbf{h}^H \mathbf{D}^{-1} \mathbf{h}$ around a
reference positive-definite matrix $\mathbf{D}_0 = \mathbf{D}_k^{(n)}$ (`\label{approxtaylor}`):
$2 \mathbf{h}^H \mathbf{D}_0^{-1} \mathbf{h} -
\mathbf{h}^H \mathbf{D}_0^{-1} \mathbf{D} \mathbf{D}_0^{-1} \mathbf{h}$. -/
noncomputable def scaTaylorLowerBound {ιRx : Type*} [Fintype ιRx] [DecidableEq ιRx]
    (D₀ D : Matrix ιRx ιRx ℂ) (h : ιRx → ℂ) : ℝ :=
  2 * hermQuadForm D₀⁻¹ h - hermQuadForm D (Matrix.mulVec D₀⁻¹ h)

lemma scaTaylorLowerBound_def {ιRx : Type*} [Fintype ιRx] [DecidableEq ιRx]
    (D₀ D : Matrix ιRx ιRx ℂ) (h : ιRx → ℂ) :
    scaTaylorLowerBound D₀ D h =
      2 * hermQuadForm D₀⁻¹ h - hermQuadForm D (Matrix.mulVec D₀⁻¹ h) := by
  rfl

/-- Equivalence between `scaTaylorLowerBound` and the unexpanded Taylor form in
`\label{approxtaylor}`:
$\mathbf{h}^H \mathbf{D}_0^{-1}\mathbf{h} -
\mathbf{h}^H \mathbf{D}_0^{-1}(\mathbf{D} - \mathbf{D}_0)\mathbf{D}_0^{-1}\mathbf{h}$. -/
theorem scaTaylorLowerBound_eq_taylor {ιRx : Type*} [Fintype ιRx] [DecidableEq ιRx]
    {D₀ : Matrix ιRx ιRx ℂ} (hD₀ : D₀.PosDef) (D : Matrix ιRx ιRx ℂ) (h : ιRx → ℂ) :
    scaTaylorLowerBound D₀ D h =
      hermQuadForm D₀⁻¹ h - hermQuadForm (D - D₀) (Matrix.mulVec D₀⁻¹ h) := by
  have hself : hermQuadForm D₀ (Matrix.mulVec D₀⁻¹ h) = hermQuadForm D₀⁻¹ h :=
    hermQuadForm_posDef_mulVec_inv hD₀ h
  have hsub : hermQuadForm (D - D₀) (Matrix.mulVec D₀⁻¹ h) =
      hermQuadForm D (Matrix.mulVec D₀⁻¹ h) - hermQuadForm D₀ (Matrix.mulVec D₀⁻¹ h) := by
    rw [hermQuadForm_def, hermQuadForm_def, hermQuadForm_def, Matrix.sub_mulVec, dotProduct_sub,
      Complex.sub_re]
  rw [scaTaylorLowerBound_def, hsub, hself]
  ring

/-- Global minorization property of the first-order matrix-inverse Taylor expansion: for any
positive definite matrices $\mathbf{D}_0, \mathbf{D} \succ 0$ and vector $\mathbf{h}$,
$2 \mathbf{h}^H \mathbf{D}_0^{-1}\mathbf{h} -
\mathbf{h}^H \mathbf{D}_0^{-1}\mathbf{D}\mathbf{D}_0^{-1}\mathbf{h} \le
\mathbf{h}^H \mathbf{D}^{-1}\mathbf{h}$, with equality at $\mathbf{D} = \mathbf{D}_0$. -/
theorem scaTaylorLowerBound_le_invQuad {ιRx : Type*} [Fintype ιRx] [DecidableEq ιRx]
    {D₀ D : Matrix ιRx ιRx ℂ} (hD₀ : D₀.PosDef) (hD : D.PosDef) (h : ιRx → ℂ) :
    scaTaylorLowerBound D₀ D h ≤ hermQuadForm D⁻¹ h := by
  set u : ιRx → ℂ := Matrix.mulVec D⁻¹ h
  set v : ιRx → ℂ := Matrix.mulVec D₀⁻¹ h
  have hnonneg : 0 ≤ hermQuadForm D (u - v) :=
    hermQuadForm_nonneg_of_posSemidef hD.posSemidef (u - v)
  have hDu : Matrix.mulVec D u = h := posDef_mulVec_inv hD h
  have huDu : dotProduct (star u) (Matrix.mulVec D u) = dotProduct (star h) u := by
    rw [hDu, Matrix.star_mulVec, hD.inv.isHermitian, Matrix.dotProduct_mulVec]
  have hvDu : dotProduct (star v) (Matrix.mulVec D u) = dotProduct (star h) v := by
    rw [hDu, Matrix.star_mulVec, hD₀.inv.isHermitian, Matrix.dotProduct_mulVec]
  have huDv : dotProduct (star u) (Matrix.mulVec D v) = star (dotProduct (star h) v) := by
    have hvec : star u ᵥ* D = star h := by
      calc
        star u ᵥ* D = star u ᵥ* Dᴴ := by rw [hD.isHermitian]
        _ = star (D *ᵥ u) := by
              ext j
              simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
                mul_comm]
        _ = star h := by rw [hDu]
    rw [Matrix.dotProduct_mulVec, hvec]
    by_cases hh : h = 0
    · subst hh; simp [v]
    · have hp := hD₀.inv.dotProduct_mulVec_pos hh
      rw [Complex.pos_iff] at hp
      rw [RCLike.star_def]
      exact (Complex.conj_eq_iff_im.mpr hp.2.symm).symm
  have hexp : hermQuadForm D (u - v) =
      hermQuadForm D⁻¹ h - 2 * hermQuadForm D₀⁻¹ h + hermQuadForm D v := by
    rw [hermQuadForm_def, Matrix.mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, huDu, hvDu, huDv]
    have hre : (star (dotProduct (star h) v)).re = (dotProduct (star h) v).re :=
      Complex.conj_re _
    have hu_re : (dotProduct (star h) u).re = hermQuadForm D⁻¹ h := (hermQuadForm_def _ _).symm
    have hv_re : (dotProduct (star h) v).re = hermQuadForm D₀⁻¹ h := (hermQuadForm_def _ _).symm
    have hDv_re : (dotProduct (star v) (Matrix.mulVec D v)).re = hermQuadForm D v :=
      (hermQuadForm_def _ _).symm
    simp only [Complex.sub_re, hre, hu_re, hv_re, hDv_re]
    ring
  rw [scaTaylorLowerBound_def]
  linarith

/-- Tightness of `scaTaylorLowerBound` at the expansion point $\mathbf{D} = \mathbf{D}_0$. -/
@[simp]
theorem scaTaylorLowerBound_self {ιRx : Type*} [Fintype ιRx] [DecidableEq ιRx]
    {D₀ : Matrix ιRx ιRx ℂ} (hD₀ : D₀.PosDef) (h : ιRx → ℂ) :
    scaTaylorLowerBound D₀ D₀ h = hermQuadForm D₀⁻¹ h := by
  rw [scaTaylorLowerBound_eq_taylor hD₀ D₀ h, sub_self, hermQuadForm_zero_left, sub_zero]

/-- SCA surrogate function $f_k(\mathbf{p}, \{\mathbf{W}_j\}, \mathbf{C}_z)$ from equation
`\label{C3d}`:
$$f_k(\mathbf{p}, \mathbf{W}, \mathbf{C}_z) =
\frac{\gamma_B^{(\min)}}{p_k} - 2 \mathbf{h}_{V_k B}^H [\mathbf{D}_k^{(n)}]^{-1} \mathbf{h}_{V_k B}
+ \mathbf{h}_{V_k B}^H [\mathbf{D}_k^{(n)}]^{-1} \mathbf{D}_k(\mathbf{p}, \mathbf{C}_s)
[\mathbf{D}_k^{(n)}]^{-1} \mathbf{h}_{V_k B}.$$ -/
noncomputable def scaSurrogateFn {ιRx ιT ιDL ιUL : Type*}
    [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT] [Fintype ιDL] [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σBSq γBmin : ℝ)
    (D₀ : Matrix ιRx ιRx ℂ) (k : ιUL)
    (x : (ιUL → ℝ) × (ιDL → Matrix ιT ιT ℂ) × Matrix ιT ιT ℂ) : ℝ :=
  γBmin / x.1 k - scaTaylorLowerBound D₀
    (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq x.1 (txSignalCov x.2.1 x.2.2) k) (hVB k)

lemma scaSurrogateFn_def {ιRx ιT ιDL ιUL : Type*}
    [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT] [Fintype ιDL] [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σBSq γBmin : ℝ)
    (D₀ : Matrix ιRx ιRx ℂ) (k : ιUL)
    (x : (ιUL → ℝ) × (ιDL → Matrix ιT ιT ℂ) × Matrix ιT ιT ℂ) :
    scaSurrogateFn hVB HBEB HBB ξSI Rc σBSq γBmin D₀ k x =
      γBmin / x.1 k - 2 * hermQuadForm D₀⁻¹ (hVB k) +
        hermQuadForm
          (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq x.1 (txSignalCov x.2.1 x.2.2) k)
          (Matrix.mulVec D₀⁻¹ (hVB k)) := by
  rw [scaSurrogateFn, scaTaylorLowerBound_def]
  ring

private lemma real_linear_hermQuadForm_ulInterferenceCov {ιRx ιT ιDL ιUL : Type*}
    [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT] [Fintype ιDL] [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ) (v : ιRx → ℂ) (k : ιUL) :
    ∃ (L : ((ιUL → ℝ) × (ιDL → Matrix ιT ιT ℂ) × Matrix ιT ιT ℂ) →ₗ[ℝ] ℝ) (c₀ : ℝ),
      ∀ x, hermQuadForm
        (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq x.1 (txSignalCov x.2.1 x.2.2) k) v =
        L x + c₀ := by
  let L : ((ιUL → ℝ) × (ιDL → Matrix ιT ιT ℂ) × Matrix ιT ιT ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        (∑ k' ∈ Finset.univ.erase k, x.1 k' * hermQuadForm (outerCol (hVB k')) v) +
          hermQuadForm (HBEB * txSignalCov x.2.1 x.2.2 * HBEBᴴ) v +
          ξSI * hermQuadForm (HBB * txSignalCov x.2.1 x.2.2 * HBBᴴ) v
      map_add' := fun x y ↦ by
        have hCs : txSignalCov (x + y).2.1 (x + y).2.2 =
            txSignalCov x.2.1 x.2.2 + txSignalCov y.2.1 y.2.2 := by
          simp only [Prod.fst_add, Prod.snd_add, txSignalCov_def, Pi.add_apply,
            Finset.sum_add_distrib]
          abel
        have hsum_add : (∑ k' ∈ Finset.univ.erase k,
            (x + y).1 k' * hermQuadForm (outerCol (hVB k')) v) =
            (∑ k' ∈ Finset.univ.erase k, x.1 k' * hermQuadForm (outerCol (hVB k')) v) +
              (∑ k' ∈ Finset.univ.erase k, y.1 k' * hermQuadForm (outerCol (hVB k')) v) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k' _ ↦ by simp [add_mul]
        rw [hsum_add, hCs]
        simp only [Matrix.mul_add, Matrix.add_mul, hermQuadForm_add_left]
        ring
      map_smul' := fun r x ↦ by
        have hCs : txSignalCov (r • x).2.1 (r • x).2.2 = r • txSignalCov x.2.1 x.2.2 := by
          simp only [Prod.smul_fst, Prod.smul_snd, txSignalCov_def, Pi.smul_apply,
            Finset.smul_sum, smul_add]
        have hsum_smul : (∑ k' ∈ Finset.univ.erase k,
            (r • x).1 k' * hermQuadForm (outerCol (hVB k')) v) =
            r * ∑ k' ∈ Finset.univ.erase k, x.1 k' * hermQuadForm (outerCol (hVB k')) v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k' _ ↦ by simp [mul_assoc]
        rw [hsum_smul, hCs]
        simp only [Matrix.mul_smul, Matrix.smul_mul, hermQuadForm_smul_left, RingHom.id_apply,
          smul_eq_mul]
        ring }
  refine ⟨L, hermQuadForm (Rc + σBSq • (1 : Matrix ιRx ιRx ℂ)) v, fun x ↦ ?_⟩
  rw [ulInterferenceCov_def]
  have hsum : hermQuadForm (∑ k' ∈ Finset.univ.erase k, x.1 k' • outerCol (hVB k')) v =
      ∑ k' ∈ Finset.univ.erase k, x.1 k' * hermQuadForm (outerCol (hVB k')) v := by
    induction (Finset.univ.erase k) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hermQuadForm_add_left, hermQuadForm_smul_left, ih]
  calc
    hermQuadForm ((∑ k' ∈ Finset.univ.erase k, x.1 k' • outerCol (hVB k')) +
        HBEB * txSignalCov x.2.1 x.2.2 * HBEBᴴ +
        ξSI • (HBB * txSignalCov x.2.1 x.2.2 * HBBᴴ) + Rc +
        σBSq • (1 : Matrix ιRx ιRx ℂ)) v
        = hermQuadForm (∑ k' ∈ Finset.univ.erase k, x.1 k' • outerCol (hVB k')) v +
            hermQuadForm (HBEB * txSignalCov x.2.1 x.2.2 * HBEBᴴ) v +
            ξSI * hermQuadForm (HBB * txSignalCov x.2.1 x.2.2 * HBBᴴ) v +
            hermQuadForm (Rc + σBSq • (1 : Matrix ιRx ιRx ℂ)) v := by
          simp only [add_assoc, hermQuadForm_add_left, hermQuadForm_smul_left]
    _ = L x + hermQuadForm (Rc + σBSq • (1 : Matrix ιRx ιRx ℂ)) v := by
          rw [hsum]
          rfl

/-- **Theorem 1 (`\label{C3d}` convexity, `Paper_VF.tex` lines 1083–1127)**:
For $\gamma_B^{(\min)} \ge 0$, the SCA surrogate function
$f_k(\mathbf{p}, \{\mathbf{W}_j\}_{j=1}^J, \mathbf{C}_z)$ in equation `\label{C3d}` is jointly
convex in $(\mathbf{p}, \{\mathbf{W}_j\}_{j=1}^J, \mathbf{C}_z)$ on the domain
$\{(\mathbf{p}, \mathbf{W}, \mathbf{C}_z) : p_k > 0\}$. -/
theorem convexOn_scaSurrogateFn {ιRx ιT ιDL ιUL : Type*}
    [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT] [Fintype ιDL] [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ) {γBmin : ℝ} (hγ : 0 ≤ γBmin)
    (D₀ : Matrix ιRx ιRx ℂ) (k : ιUL) :
    ConvexOn ℝ
      {x : (ιUL → ℝ) × (ιDL → Matrix ιT ιT ℂ) × Matrix ιT ιT ℂ | 0 < x.1 k}
      (scaSurrogateFn hVB HBEB HBB ξSI Rc σBSq γBmin D₀ k) := by
  let S : Set ((ιUL → ℝ) × (ιDL → Matrix ιT ιT ℂ) × Matrix ιT ιT ℂ) := {x | 0 < x.1 k}
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.1 k := hx
    have hy' : 0 < y.1 k := hy
    change 0 < a * x.1 k + b * y.1 k
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢
      subst hab
      linarith
    · have h1 : 0 < a * x.1 k := mul_pos ha' hx'
      have h2 : 0 ≤ b * y.1 k := mul_nonneg hb hy'.le
      linarith
  have hinv_1d : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ γBmin * (t ^ (-1 : ℤ))) :=
    (convexOn_zpow (-1 : ℤ)).smul hγ
  have hdiv_conv : ConvexOn ℝ S (fun x ↦ γBmin / x.1 k) := by
    refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : x.1 k ∈ Set.Ioi (0 : ℝ) := hx
    have hy' : y.1 k ∈ Set.Ioi (0 : ℝ) := hy
    have hstep := hinv_1d.2 hx' hy' ha hb hab
    simpa [div_eq_mul_inv, zpow_neg_one] using hstep
  obtain ⟨L, c₀, hL⟩ := real_linear_hermQuadForm_ulInterferenceCov (ιDL := ιDL)
    hVB HBEB HBB ξSI Rc σBSq (Matrix.mulVec D₀⁻¹ (hVB k)) k
  have haff_conv : ConvexOn ℝ S
      (fun x ↦ -2 * hermQuadForm D₀⁻¹ (hVB k) + L x + c₀) := by
    have hLconv : ConvexOn ℝ S L := L.convexOn hS
    have hconst : ConvexOn ℝ S (fun _ ↦ -2 * hermQuadForm D₀⁻¹ (hVB k) + c₀) :=
      convexOn_const _ hS
    refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := hLconv.2 hx hy ha hb hab
    have h2 := hconst.2 hx hy ha hb hab
    dsimp only at h1 h2 ⊢
    simp only [smul_eq_mul] at h1 h2 ⊢
    linarith
  have hsum := hdiv_conv.add haff_conv
  refine hsum.congr fun x _ ↦ ?_
  rw [scaSurrogateFn_def, hL x]
  dsimp only [Pi.add_apply]
  ring

/-- Soundness of the convex sublevel constraint $f_k(\mathbf{p}, \mathbf{W}, \mathbf{C}_z) \le 0$:
whenever $p_k > 0$, $\mathbf{D}_0 \succ 0$, and $\mathbf{D}_k(\mathbf{p}, \mathbf{C}_s) \succ 0$,
satisfying $f_k(\mathbf{p}, \mathbf{W}, \mathbf{C}_z) \le 0$ guarantees the true non-convex uplink
SINR constraint $\gamma_{B,k}^{(\mathrm{opt})} \ge \gamma_B^{(\min)}$ (`\label{C3c}`). -/
theorem scaSurrogateFn_nonpos_imp_optUlBsSINR_ge {ιRx ιT ιDL ιUL : Type*}
    [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT] [Fintype ιDL] [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    {ξSI : ℝ} (hξ : 0 ≤ ξSI) {Rc : Matrix ιRx ιRx ℂ} (hRc : Rc.PosSemidef)
    {σBSq : ℝ} (hσ : 0 < σBSq) (γBmin : ℝ)
    {D₀ : Matrix ιRx ιRx ℂ} (hD₀ : D₀.PosDef) (k : ιUL)
    {p : ιUL → ℝ} (hp : ∀ k', 0 ≤ p k') (hpk : 0 < p k)
    {W : ιDL → Matrix ιT ιT ℂ} (hW : ∀ j, (W j).PosSemidef)
    {Cz : Matrix ιT ιT ℂ} (hCz : Cz.PosSemidef)
    (hsca : scaSurrogateFn hVB HBEB HBB ξSI Rc σBSq γBmin D₀ k (p, W, Cz) ≤ 0) :
    γBmin ≤ optUlBsSINR (p k)
      (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p (txSignalCov W Cz) k) (hVB k) := by
  set Cs := txSignalCov W Cz
  set Dk := ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k
  have hD : Dk.PosDef :=
    posDef_ulInterferenceCov hVB HBEB HBB hξ hRc hσ hp (posSemidef_txSignalCov hW hCz) k
  have hminor : scaTaylorLowerBound D₀ Dk (hVB k) ≤ hermQuadForm Dk⁻¹ (hVB k) :=
    scaTaylorLowerBound_le_invQuad hD₀ hD (hVB k)
  rw [scaSurrogateFn] at hsca
  have hdiv : γBmin / p k ≤ scaTaylorLowerBound D₀ Dk (hVB k) := by linarith
  have hle : γBmin / p k ≤ hermQuadForm Dk⁻¹ (hVB k) := le_trans hdiv hminor
  rw [optUlBsSINR_def]
  have hm := (div_le_iff₀ hpk).mp hle
  linarith

/-- Genuine-carrier counterexample witnessing the reversed inequality direction in `Paper_VF.tex`
equations `\label{C3d}` (line 1080) and `\label{C3dd}` (line 1140): on a 1-antenna full-duplex BS
with $J = K = 1$, $h_{V_1 B} = 1$, $\mathbf{H}_{BEB} = \mathbf{H}_{BB} = 0$,
$\xi_{\mathrm{SI}} = 0$, $\mathbf{R}_c = 0$, $\sigma_{n,B}^2 = 1$, $\gamma_B^{(\min)} = 2$, and
$\mathbf{D}_1^{(n)} = 1$, setting $p_1 = 1/2 > 0$, $\mathbf{W}_1 = 0$, $\mathbf{C}_z = 0$ yields
$f_1 = 3 \ge 0$, yet the true uplink SINR is $\gamma_{B,1}^{(\mathrm{opt})} = 1/2 < 2 =
\gamma_B^{(\min)}$. -/
theorem scaSurrogateFn_superlevel_counterexample :
    let hVB : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let H0 : Matrix (Fin 1) (Fin 1) ℂ := 0
    let p : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let W : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
    let Cz : Matrix (Fin 1) (Fin 1) ℂ := 0
    let D₀ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let γBmin : ℝ := 2
    0 < p 0 ∧ D₀.PosDef ∧
      0 ≤ scaSurrogateFn hVB H0 H0 0 H0 1 γBmin D₀ 0 (p, W, Cz) ∧
      optUlBsSINR (p 0) (ulInterferenceCov hVB H0 H0 0 H0 1 p (txSignalCov W Cz) 0) (hVB 0) <
        γBmin := by
  dsimp only
  have hD0 : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef := Matrix.PosDef.one
  have hUl : ulInterferenceCov (fun _ _ : Fin 1 ↦ (1 : ℂ))
      (0 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ) 0
      (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
      (txSignalCov (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ))
        (0 : Matrix (Fin 1) (Fin 1) ℂ)) 0 = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [ulInterferenceCov_def, txSignalCov_def]
  have hquad1 : hermQuadForm (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ : Fin 1 ↦ (1 : ℂ)) = 1 := by
    simp [hermQuadForm_def, dotProduct, Matrix.mulVec]
  have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = 1 := inv_one
  have hmv1 : Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ : Fin 1 ↦ (1 : ℂ)) =
      fun _ ↦ 1 := Matrix.one_mulVec _
  refine ⟨by norm_num, hD0, ?_, ?_⟩
  · rw [scaSurrogateFn_def, hUl, hinv1, hmv1, hquad1]
    norm_num
  · rw [optUlBsSINR_def, hUl, hinv1, hquad1]
    norm_num

/-- Convex SDP-relaxed iterative subproblem $P_4^{(n)}$ (`\label{P4m}`), using the convex sublevel
constraint $f_k(\mathbf{p}, \mathbf{W}, \mathbf{C}_z) \le 0$ and rank relaxation on
$\{\mathbf{W}_j\}_{j=1}^J$ as solved by the convex solver at step $n$ of Algorithm 1. -/
def IsFeasibleP4 {ιRx ιT ιDL ιUL ιE : Type*}
    [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    (HBU : ιDL → Matrix ιT ιT ℂ) (HBE : ιE → Matrix ιT ιT ℂ)
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    (hVUq : ιUL → ιDL → ℂ) (hVEq : ιUL → ιE → ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σUSq σESq σBSq : ℝ)
    (γUDLmin γEDLmax γBmin γEULmax Pmax : ℝ)
    (Dprev : ιUL → Matrix ιRx ιRx ℂ)
    (p : ιUL → ℝ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ) (α : ℝ) : Prop :=
  let Cs : Matrix ιT ιT ℂ := txSignalCov W Cz
  (∀ k, 0 < p k) ∧
    (∀ k, scaSurrogateFn hVB HBEB HBB ξSI Rc σBSq γBmin (Dprev k) k (p, W, Cz) ≤ 0) ∧
    (∀ j, 0 ≤ Matrix.hermTraceInner (HBU j) (W j) -
      γUDLmin * dlInterferencePlusNoise (HBU j) W Cz p (fun k ↦ hVUq k j) σUSq j) ∧
    (∀ j l, Matrix.hermTraceInner (HBE l) (W j) -
      γEDLmax * dlInterferencePlusNoise (HBE l) W Cz p (fun k ↦ hVEq k l) σESq j ≤ 0) ∧
    (∀ k l, p k * ‖hVEq k l‖ ^ 2 -
      γEULmax * ulEveInterferencePlusNoise (HBE l) p (fun k' ↦ hVEq k' l) Cs σESq k ≤ 0) ∧
    (∀ l, α ≤ targetSensingPower HBE Cs l) ∧
    (Cs.trace).re + (∑ k : ιUL, p k) ≤ Pmax ∧
    (∀ j, (W j).PosSemidef) ∧ Cz.PosSemidef

lemma isFeasibleP4_def {ιRx ιT ιDL ιUL ιE : Type*}
    [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    (HBU : ιDL → Matrix ιT ιT ℂ) (HBE : ιE → Matrix ιT ιT ℂ)
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    (hVUq : ιUL → ιDL → ℂ) (hVEq : ιUL → ιE → ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σUSq σESq σBSq : ℝ)
    (γUDLmin γEDLmax γBmin γEULmax Pmax : ℝ)
    (Dprev : ιUL → Matrix ιRx ιRx ℂ)
    (p : ιUL → ℝ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ) (α : ℝ) :
    IsFeasibleP4 HBU HBE hVB HBEB HBB hVUq hVEq ξSI Rc σUSq σESq σBSq
      γUDLmin γEDLmax γBmin γEULmax Pmax Dprev p W Cz α =
      let Cs : Matrix ιT ιT ℂ := txSignalCov W Cz
      ((∀ k, 0 < p k) ∧
        (∀ k, scaSurrogateFn hVB HBEB HBB ξSI Rc σBSq γBmin (Dprev k) k (p, W, Cz) ≤ 0) ∧
        (∀ j, 0 ≤ Matrix.hermTraceInner (HBU j) (W j) -
          γUDLmin * dlInterferencePlusNoise (HBU j) W Cz p (fun k ↦ hVUq k j) σUSq j) ∧
        (∀ j l, Matrix.hermTraceInner (HBE l) (W j) -
          γEDLmax * dlInterferencePlusNoise (HBE l) W Cz p (fun k ↦ hVEq k l) σESq j ≤ 0) ∧
        (∀ k l, p k * ‖hVEq k l‖ ^ 2 -
          γEULmax * ulEveInterferencePlusNoise (HBE l) p (fun k' ↦ hVEq k' l) Cs σESq k ≤ 0) ∧
        (∀ l, α ≤ targetSensingPower HBE Cs l) ∧
        (Cs.trace).re + (∑ k : ιUL, p k) ≤ Pmax ∧
        (∀ j, (W j).PosSemidef) ∧ Cz.PosSemidef) := by
  rfl

/-- Every feasible iterate of $P_4^{(n)}$ whose beamformers $\{\mathbf{W}_j\}$ have unit rank is
feasible for the non-convex problem $P_3$. -/
theorem isFeasibleP4_imp_isFeasibleP3 {ιRx ιT ιDL ιUL ιE : Type*}
    [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL] [DecidableEq ιUL]
    (HBU : ιDL → Matrix ιT ιT ℂ) (HBE : ιE → Matrix ιT ιT ℂ)
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    (hVUq : ιUL → ιDL → ℂ) (hVEq : ιUL → ιE → ℂ)
    {ξSI : ℝ} (hξ : 0 ≤ ξSI) {Rc : Matrix ιRx ιRx ℂ} (hRc : Rc.PosSemidef)
    (σUSq σESq : ℝ) {σBSq : ℝ} (hσB : 0 < σBSq)
    (γUDLmin γEDLmax γBmin γEULmax Pmax : ℝ)
    {Dprev : ιUL → Matrix ιRx ιRx ℂ} (hDprev : ∀ k, (Dprev k).PosDef)
    {p : ιUL → ℝ} {W : ιDL → Matrix ιT ιT ℂ} {Cz : Matrix ιT ιT ℂ} {α : ℝ}
    (hf : IsFeasibleP4 HBU HBE hVB HBEB HBB hVUq hVEq ξSI Rc σUSq σESq σBSq
      γUDLmin γEDLmax γBmin γEULmax Pmax Dprev p W Cz α)
    (hrank : ∀ j, (W j).rank = 1) :
    IsFeasibleP3 HBU HBE hVB HBEB HBB hVUq hVEq ξSI Rc σUSq σESq σBSq
      γUDLmin γEDLmax γBmin γEULmax Pmax p W Cz α := by
  rcases hf with ⟨hp_pos, hsca, hC1, hC2, hC4, hC5, hPmax, hW, hCz⟩
  have hp : ∀ k, 0 ≤ p k := fun k ↦ (hp_pos k).le
  refine ⟨hC1, hC2, ?_, hC4, hC5, hPmax, hp, hW, hCz, hrank⟩
  intro k
  exact scaSurrogateFn_nonpos_imp_optUlBsSINR_ge hVB HBEB HBB hξ hRc hσB γBmin (hDprev k) k
    hp (hp_pos k) hW hCz (hsca k)

end Papers.arxiv_2504_20912
