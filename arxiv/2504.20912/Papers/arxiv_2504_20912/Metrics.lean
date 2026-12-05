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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2504_20912.ChannelModel

import Mathlib.Analysis.Matrix.PosDef

/-!
# Communication SINRs, Physical-Layer Secrecy Capacities, and Radar Sensing Metrics

Formalizes Section II-A (SINR expressions), Section II-B (secrecy evaluation metrics), Section II-C
(radar sensing model), and Remarks 1–4 of Elmehdi Illi, Ahmad Bazzi, Marwa Qaraqe, and Ali Ghrayeb,
*On the Secrecy-Sensing Optimization of RIS-assisted Full-Duplex Integrated Sensing and
Communication Network* (`arXiv:2504.20912v1`).

## Main declarations

- `Papers.«arxiv-2504.20912».dlUserSINR`, `Papers.«arxiv-2504.20912».dlEveSINR`,
  `Papers.«arxiv-2504.20912».ulInterferenceCov`, `Papers.«arxiv-2504.20912».ulBsSINR`,
  `Papers.«arxiv-2504.20912».ulEveSINR`:
  downlink and uplink legitimate/wiretap signal-to-interference-plus-noise ratios.
- `Papers.«arxiv-2504.20912».posDef_ulInterferenceCov`:
  positive definiteness of the BS uplink interference-plus-noise covariance $\mathbf{D}_k \succ 0$.
- `Papers.«arxiv-2504.20912».shannonCap`, `Papers.«arxiv-2504.20912».secrecyRate`,
  `Papers.«arxiv-2504.20912».dlSecrecyCapacity`, `Papers.«arxiv-2504.20912».ulSecrecyCapacity`:
  Shannon link capacity $\log_2(1 + \gamma)$, link secrecy rate $[C_L - C_E]^+$, and worst-case
  downlink/uplink secrecy capacities.
- `Papers.«arxiv-2504.20912».risLookChannel`, `Papers.«arxiv-2504.20912».risBeampattern`,
  `Papers.«arxiv-2504.20912».targetSensingPower`,
  `Papers.«arxiv-2504.20912».echoInterferenceCov`, `Papers.«arxiv-2504.20912».echoSINR`:
  RIS look-direction beampattern, target-plane sensing power $P_s^{(l)}$, echo interference
  covariance $\mathbf{R}_l$, and radar echo SINR $\gamma_{\mathrm{echo}}^{(l)}$.
- `Papers.«arxiv-2504.20912».collinear_dl_secrecyRate_eq_zero`,
  `Papers.«arxiv-2504.20912».exists_ris_angular_separability`,
  `Papers.«arxiv-2504.20912».risBeampattern_twoDim_eq`,
  `Papers.«arxiv-2504.20912».an_degrades_eve_and_boosts_sensing`,
  `Papers.«arxiv-2504.20912».echoSINR_eq_proportional_targetSensingPower`:
  formalized statements of Remarks 1, 2, 3, and 4.

## Source correspondence

- `Paper_VF.tex` `\label{snruj}`–`\label{snreveul}` and `\label{Dh}` (lines 480–607, 963–970):
  `dlUserSINR`, `dlEveSINR`, `ulInterferenceCov`, `ulBsSINR`, `ulEveSINR`.
- `Paper_VF.tex` Remark 1 `\label{rkdirectlink}` (lines 609–619):
  `collinear_dl_secrecyRate_eq_zero` and `exists_ris_angular_separability`.
- `Paper_VF.tex` `\label{Csdl}`–`\label{cculeve}` (lines 637–661):
  `shannonCap`, `secrecyRate`, `dlSecrecyCapacity`, `ulSecrecyCapacity`.
- `Paper_VF.tex` `\label{beampattern}`–`\label{snrecho2}` (lines 677–788):
  `risLookChannel`, `risBeampattern`, `risBeampattern_eq_trace`, `risBeampattern_twoDim_eq`
  (Remark 2), `an_degrades_eve_and_boosts_sensing` (Remark 3), `targetSensingPower`,
  `echoInterferenceCov`, `echoSINR`, `echoSINR_eq_proportional_targetSensingPower` (Remark 4).
-/

public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2504_20912

/-! ### Downlink and Uplink SINR Expressions -/

/-- Downlink interference-plus-noise power at node $Z$ when decoding downlink stream $j$:
$\sum_{j' \neq j} \mathrm{Tr}[\mathbf{H}_{BZ}\mathbf{W}_{j'}] +
\mathrm{Tr}[\mathbf{H}_{BZ}\mathbf{C}_z] + \sum_{k=1}^K p_k |h_{V_k Z}|^2 + \sigma_{n,Z}^2$. -/
noncomputable def dlInterferencePlusNoise {ιT ιDL ιUL : Type*} [Fintype ιT] [Fintype ιDL]
    [DecidableEq ιDL] [Fintype ιUL]
    (HBZ : Matrix ιT ιT ℂ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ)
    (p : ιUL → ℝ) (hVZ : ιUL → ℂ) (σSq : ℝ) (j : ιDL) : ℝ :=
  (∑ j' ∈ Finset.univ.erase j, Matrix.hermTraceInner HBZ (W j')) +
    Matrix.hermTraceInner HBZ Cz +
    (∑ k : ιUL, p k * ‖hVZ k‖ ^ 2) + σSq

lemma dlInterferencePlusNoise_def {ιT ιDL ιUL : Type*} [Fintype ιT] [Fintype ιDL]
    [DecidableEq ιDL] [Fintype ιUL]
    (HBZ : Matrix ιT ιT ℂ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ)
    (p : ιUL → ℝ) (hVZ : ιUL → ℂ) (σSq : ℝ) (j : ιDL) :
    dlInterferencePlusNoise HBZ W Cz p hVZ σSq j =
      (∑ j' ∈ Finset.univ.erase j, Matrix.hermTraceInner HBZ (W j')) +
        Matrix.hermTraceInner HBZ Cz +
        (∑ k : ιUL, p k * ‖hVZ k‖ ^ 2) + σSq := by
  rfl

/-- Strict positivity of `dlInterferencePlusNoise` when $\mathbf{H}_{BZ} \succeq 0$,
$\mathbf{W}_{j'} \succeq 0$, $\mathbf{C}_z \succeq 0$, $p_k \ge 0$, and $\sigma_{n,Z}^2 > 0$. -/
theorem dlInterferencePlusNoise_pos {ιT ιDL ιUL : Type*} [Fintype ιT] [Fintype ιDL]
    [DecidableEq ιDL] [Fintype ιUL]
    {HBZ : Matrix ιT ιT ℂ} {W : ιDL → Matrix ιT ιT ℂ} {Cz : Matrix ιT ιT ℂ}
    {p : ιUL → ℝ} (hHBZ : HBZ.PosSemidef) (hW : ∀ j', (W j').PosSemidef) (hCz : Cz.PosSemidef)
    (hp : ∀ k, 0 ≤ p k) (hVZ : ιUL → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (j : ιDL) :
    0 < dlInterferencePlusNoise HBZ W Cz p hVZ σSq j := by
  rw [dlInterferencePlusNoise_def]
  have h1 : 0 ≤ ∑ j' ∈ Finset.univ.erase j, Matrix.hermTraceInner HBZ (W j') :=
    Finset.sum_nonneg fun j' _ ↦ hHBZ.hermTraceInner_nonneg (hW j')
  have h2 : 0 ≤ Matrix.hermTraceInner HBZ Cz := hHBZ.hermTraceInner_nonneg hCz
  have h3 : 0 ≤ ∑ k : ιUL, p k * ‖hVZ k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (sq_nonneg _)
  linarith

/-- Received downlink SINR $\gamma_{U_j}$ at legitimate user $U_j$ (equation `\label{snruj}`). -/
noncomputable def dlUserSINR {ιT ιDL ιUL : Type*} [Fintype ιT] [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL]
    (HBU : ιDL → Matrix ιT ιT ℂ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ)
    (p : ιUL → ℝ) (hVU : ιUL → ιDL → ℂ) (σUSq : ℝ) (j : ιDL) : ℝ :=
  Matrix.hermTraceInner (HBU j) (W j) /
    dlInterferencePlusNoise (HBU j) W Cz p (fun k ↦ hVU k j) σUSq j

lemma dlUserSINR_def {ιT ιDL ιUL : Type*} [Fintype ιT] [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL]
    (HBU : ιDL → Matrix ιT ιT ℂ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ)
    (p : ιUL → ℝ) (hVU : ιUL → ιDL → ℂ) (σUSq : ℝ) (j : ιDL) :
    dlUserSINR HBU W Cz p hVU σUSq j =
      Matrix.hermTraceInner (HBU j) (W j) /
        dlInterferencePlusNoise (HBU j) W Cz p (fun k ↦ hVU k j) σUSq j := by
  rfl

/-- Received downlink SINR $\gamma_{E_l, \mathrm{DL}}^{(j)}$ at eavesdropper $E_l$ for decoding
downlink user $j$'s signal (equation `\label{snrevedl}`). -/
noncomputable def dlEveSINR {ιT ιDL ιUL ιE : Type*} [Fintype ιT] [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL]
    (HBE : ιE → Matrix ιT ιT ℂ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ)
    (p : ιUL → ℝ) (hVE : ιUL → ιE → ℂ) (σESq : ℝ) (l : ιE) (j : ιDL) : ℝ :=
  Matrix.hermTraceInner (HBE l) (W j) /
    dlInterferencePlusNoise (HBE l) W Cz p (fun k ↦ hVE k l) σESq j

lemma dlEveSINR_def {ιT ιDL ιUL ιE : Type*} [Fintype ιT] [Fintype ιDL] [DecidableEq ιDL]
    [Fintype ιUL]
    (HBE : ιE → Matrix ιT ιT ℂ) (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ)
    (p : ιUL → ℝ) (hVE : ιUL → ιE → ℂ) (σESq : ℝ) (l : ιE) (j : ιDL) :
    dlEveSINR HBE W Cz p hVE σESq l j =
      Matrix.hermTraceInner (HBE l) (W j) /
        dlInterferencePlusNoise (HBE l) W Cz p (fun k ↦ hVE k l) σESq j := by
  rfl

/-- Uplink interference-plus-noise covariance matrix at the BS for decoding user $k$:
$\mathbf{D}_k(\mathbf{p}, \mathbf{C}_s) = \sum_{k' \neq k} p_{k'} \mathbf{h}_{V_{k'} B}
\mathbf{h}_{V_{k'} B}^H + \mathbf{H}_{BEB}\mathbf{C}_s\mathbf{H}_{BEB}^H +
\xi_{\mathrm{SI}}\mathbf{H}_{BB}\mathbf{C}_s\mathbf{H}_{BB}^H + \mathbf{R}_c +
\sigma_{n,B}^2 \mathbf{I}_{N_r}$ (equations `\label{snrbs}` and `\label{Dh}`). -/
noncomputable def ulInterferenceCov {ιRx ιT ιUL : Type*} [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ) (ξSI : ℝ)
    (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ) (p : ιUL → ℝ) (Cs : Matrix ιT ιT ℂ) (k : ιUL) :
    Matrix ιRx ιRx ℂ :=
  (∑ k' ∈ Finset.univ.erase k, p k' • outerCol (hVB k')) +
    HBEB * Cs * HBEBᴴ + ξSI • (HBB * Cs * HBBᴴ) + Rc + σBSq • (1 : Matrix ιRx ιRx ℂ)

lemma ulInterferenceCov_def {ιRx ιT ιUL : Type*} [DecidableEq ιRx] [Fintype ιT] [Fintype ιUL]
    [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ) (ξSI : ℝ)
    (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ) (p : ιUL → ℝ) (Cs : Matrix ιT ιT ℂ) (k : ιUL) :
    ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k =
      (∑ k' ∈ Finset.univ.erase k, p k' • outerCol (hVB k')) +
        HBEB * Cs * HBEBᴴ + ξSI • (HBB * Cs * HBBᴴ) + Rc + σBSq • (1 : Matrix ιRx ιRx ℂ) := by
  rfl

/-- Positive definiteness of $\mathbf{D}_k(\mathbf{p}, \mathbf{C}_s)$ whenever $p_{k'} \ge 0$,
$\mathbf{C}_s \succeq 0$, $\xi_{\mathrm{SI}} \ge 0$, $\mathbf{R}_c \succeq 0$, and
$\sigma_{n,B}^2 > 0$. -/
theorem posDef_ulInterferenceCov {ιRx ιT ιUL : Type*} [Finite ιRx] [DecidableEq ιRx]
    [Fintype ιT] [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ)
    {ξSI : ℝ} (hξ : 0 ≤ ξSI) {Rc : Matrix ιRx ιRx ℂ} (hRc : Rc.PosSemidef)
    {σBSq : ℝ} (hσ : 0 < σBSq) {p : ιUL → ℝ} (hp : ∀ k', 0 ≤ p k')
    {Cs : Matrix ιT ιT ℂ} (hCs : Cs.PosSemidef) (k : ιUL) :
    (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k).PosDef := by
  rw [ulInterferenceCov_def]
  have hsum : (∑ k' ∈ Finset.univ.erase k, p k' • outerCol (hVB k')).PosSemidef :=
    Matrix.posSemidef_sum _ fun k' _ ↦ (posSemidef_outerCol (hVB k')).smul (hp k')
  have hecho : (HBEB * Cs * HBEBᴴ).PosSemidef := posSemidef_mul_conjTranspose HBEB hCs
  have hsi : (ξSI • (HBB * Cs * HBBᴴ)).PosSemidef :=
    (posSemidef_mul_conjTranspose HBB hCs).smul hξ
  have hpsd : ((∑ k' ∈ Finset.univ.erase k, p k' • outerCol (hVB k')) +
      HBEB * Cs * HBEBᴴ + ξSI • (HBB * Cs * HBBᴴ) + Rc).PosSemidef :=
    ((hsum.add hecho).add hsi).add hRc
  have hid : (σBSq • (1 : Matrix ιRx ιRx ℂ)).PosDef := Matrix.PosDef.one.smul hσ
  exact hid.posSemidef_add hpsd

/-- Received uplink SINR $\gamma_{B, k}$ at the BS for decoding user $k$'s signal with receive
combining vector $\mathbf{r}_k$ (equation `\label{snrbs}`). -/
noncomputable def ulBsSINR {ιRx ιT ιUL : Type*} [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ) (ξSI : ℝ)
    (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ) (p : ιUL → ℝ) (Cs : Matrix ιT ιT ℂ)
    (r : ιRx → ℂ) (k : ιUL) : ℝ :=
  (p k * hermQuadForm (outerCol (hVB k)) r) /
    hermQuadForm (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k) r

lemma ulBsSINR_def {ιRx ιT ιUL : Type*} [Fintype ιRx] [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιUL] [DecidableEq ιUL]
    (hVB : ιUL → ιRx → ℂ) (HBEB HBB : Matrix ιRx ιT ℂ) (ξSI : ℝ)
    (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ) (p : ιUL → ℝ) (Cs : Matrix ιT ιT ℂ)
    (r : ιRx → ℂ) (k : ιUL) :
    ulBsSINR hVB HBEB HBB ξSI Rc σBSq p Cs r k =
      (p k * hermQuadForm (outerCol (hVB k)) r) /
        hermQuadForm (ulInterferenceCov hVB HBEB HBB ξSI Rc σBSq p Cs k) r := by
  rfl

/-- Uplink interference-plus-noise power at eavesdropper $E_l$ when decoding uplink user $k$:
$\sum_{k' \neq k} p_{k'} |h_{V_{k'} E_l}|^2 + \mathrm{Tr}[\mathbf{H}_{BE_l}\mathbf{C}_s] +
\sigma_{n,E}^2$. -/
noncomputable def ulEveInterferencePlusNoise {ιT ιUL : Type*} [Fintype ιT] [Fintype ιUL]
    [DecidableEq ιUL]
    (HBEl : Matrix ιT ιT ℂ) (p : ιUL → ℝ) (hVEl : ιUL → ℂ) (Cs : Matrix ιT ιT ℂ)
    (σESq : ℝ) (k : ιUL) : ℝ :=
  (∑ k' ∈ Finset.univ.erase k, p k' * ‖hVEl k'‖ ^ 2) +
    Matrix.hermTraceInner HBEl Cs + σESq

lemma ulEveInterferencePlusNoise_def {ιT ιUL : Type*} [Fintype ιT] [Fintype ιUL]
    [DecidableEq ιUL]
    (HBEl : Matrix ιT ιT ℂ) (p : ιUL → ℝ) (hVEl : ιUL → ℂ) (Cs : Matrix ιT ιT ℂ)
    (σESq : ℝ) (k : ιUL) :
    ulEveInterferencePlusNoise HBEl p hVEl Cs σESq k =
      (∑ k' ∈ Finset.univ.erase k, p k' * ‖hVEl k'‖ ^ 2) +
        Matrix.hermTraceInner HBEl Cs + σESq := by
  rfl

/-- Strict positivity of `ulEveInterferencePlusNoise` under physical non-negativity and
$\sigma_{n,E}^2 > 0$. -/
theorem ulEveInterferencePlusNoise_pos {ιT ιUL : Type*} [Fintype ιT] [Fintype ιUL]
    [DecidableEq ιUL]
    {HBEl : Matrix ιT ιT ℂ} (hHBEl : HBEl.PosSemidef) {p : ιUL → ℝ} (hp : ∀ k', 0 ≤ p k')
    (hVEl : ιUL → ℂ) {Cs : Matrix ιT ιT ℂ} (hCs : Cs.PosSemidef) {σESq : ℝ} (hσ : 0 < σESq)
    (k : ιUL) :
    0 < ulEveInterferencePlusNoise HBEl p hVEl Cs σESq k := by
  rw [ulEveInterferencePlusNoise_def]
  have h1 : 0 ≤ ∑ k' ∈ Finset.univ.erase k, p k' * ‖hVEl k'‖ ^ 2 :=
    Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hp k') (sq_nonneg _)
  have h2 : 0 ≤ Matrix.hermTraceInner HBEl Cs := hHBEl.hermTraceInner_nonneg hCs
  linarith

/-- Received uplink SINR $\gamma_{E_l, \mathrm{UL}}^{(k)}$ at eavesdropper $E_l$ for decoding
uplink user $k$'s signal (equation `\label{snreveul}`). -/
noncomputable def ulEveSINR {ιT ιUL ιE : Type*} [Fintype ιT] [Fintype ιUL] [DecidableEq ιUL]
    (HBE : ιE → Matrix ιT ιT ℂ) (p : ιUL → ℝ) (hVE : ιUL → ιE → ℂ) (Cs : Matrix ιT ιT ℂ)
    (σESq : ℝ) (l : ιE) (k : ιUL) : ℝ :=
  (p k * ‖hVE k l‖ ^ 2) /
    ulEveInterferencePlusNoise (HBE l) p (fun k' ↦ hVE k' l) Cs σESq k

lemma ulEveSINR_def {ιT ιUL ιE : Type*} [Fintype ιT] [Fintype ιUL] [DecidableEq ιUL]
    (HBE : ιE → Matrix ιT ιT ℂ) (p : ιUL → ℝ) (hVE : ιUL → ιE → ℂ) (Cs : Matrix ιT ιT ℂ)
    (σESq : ℝ) (l : ιE) (k : ιUL) :
    ulEveSINR HBE p hVE Cs σESq l k =
      (p k * ‖hVE k l‖ ^ 2) /
        ulEveInterferencePlusNoise (HBE l) p (fun k' ↦ hVE k' l) Cs σESq k := by
  rfl

/-! ### Physical-Layer Secrecy Evaluation Metrics and Remark 1 -/

/-- Shannon link capacity $C(\gamma) = \log_2(1 + \gamma)$ in bps/Hz. -/
noncomputable def shannonCap (γ : ℝ) : ℝ :=
  Real.logb 2 (1 + γ)

lemma shannonCap_def (γ : ℝ) : shannonCap γ = Real.logb 2 (1 + γ) := by
  rfl

@[simp]
lemma shannonCap_zero : shannonCap 0 = 0 := by
  simp [shannonCap_def]

/-- Monotonicity of `shannonCap` on $(-1, \infty)$ (in particular for all non-negative SINRs). -/
theorem shannonCap_mono {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hle : γ₁ ≤ γ₂) :
    shannonCap γ₁ ≤ shannonCap γ₂ := by
  rw [shannonCap_def, shannonCap_def]
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Non-negative part $[C_L - C_E]^+ = \max(0, C_L - C_E)$ defining the wiretap secrecy rate. -/
noncomputable def secrecyRate (γL γE : ℝ) : ℝ :=
  max 0 (shannonCap γL - shannonCap γE)

lemma secrecyRate_def (γL γE : ℝ) :
    secrecyRate γL γE = max 0 (shannonCap γL - shannonCap γE) := by
  rfl

theorem secrecyRate_nonneg (γL γE : ℝ) : 0 ≤ secrecyRate γL γE :=
  le_max_left 0 _

/-- Worst-case downlink secrecy capacity
$C_{s, \mathrm{DL}} = \min_{j, l} [C_{U_j} - C_{E_l, \mathrm{DL}}^{(j)}]^+$
(equation `\label{Csdl}`). -/
noncomputable def dlSecrecyCapacity {ιDL ιE : Type*} [Fintype ιDL] [Nonempty ιDL]
    [Fintype ιE] [Nonempty ιE] (γU : ιDL → ℝ) (γEDL : ιE → ιDL → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : ιDL × ιE ↦ secrecyRate (γU p.1) (γEDL p.2 p.1)

lemma dlSecrecyCapacity_def {ιDL ιE : Type*} [Fintype ιDL] [Nonempty ιDL]
    [Fintype ιE] [Nonempty ιE] (γU : ιDL → ℝ) (γEDL : ιE → ιDL → ℝ) :
    dlSecrecyCapacity γU γEDL =
      Finset.univ.inf' Finset.univ_nonempty
        fun p : ιDL × ιE ↦ secrecyRate (γU p.1) (γEDL p.2 p.1) := by
  rfl

/-- Worst-case uplink secrecy capacity
$C_{s, \mathrm{UL}} = \min_{k, l} [C_{V_k} - C_{E_l, \mathrm{UL}}^{(k)}]^+$
(equation `\label{Csul}`). -/
noncomputable def ulSecrecyCapacity {ιUL ιE : Type*} [Fintype ιUL] [Nonempty ιUL]
    [Fintype ιE] [Nonempty ιE] (γB : ιUL → ℝ) (γEUL : ιE → ιUL → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : ιUL × ιE ↦ secrecyRate (γB p.1) (γEUL p.2 p.1)

lemma ulSecrecyCapacity_def {ιUL ιE : Type*} [Fintype ιUL] [Nonempty ιUL]
    [Fintype ιE] [Nonempty ιE] (γB : ιUL → ℝ) (γEUL : ιE → ιUL → ℝ) :
    ulSecrecyCapacity γB γEUL =
      Finset.univ.inf' Finset.univ_nonempty
        fun p : ιUL × ιE ↦ secrecyRate (γB p.1) (γEUL p.2 p.1) := by
  rfl

/-- **Remark 1 (Collinear direct-link insecurity without RIS, `\label{rkdirectlink}`)**:
When a legitimate downlink user $U_j$ and an eavesdropper $E_l$ have collinear (identical) channel
outer products $\mathbf{H}_{BE_l} = \mathbf{H}_{BU_j}$ and the eavesdropper experiences no greater
cross-link interference plus noise than $U_j$, every choice of BS transmit covariance matrices
$\{\mathbf{W}_{j'}\}$ and artificial noise covariance $\mathbf{C}_z \succeq 0$ yields
$\gamma_{U_j} \le \gamma_{E_l, \mathrm{DL}}^{(j)}$ and hence zero secrecy rate
$[C_{U_j} - C_{E_l, \mathrm{DL}}^{(j)}]^+ = 0$. -/
theorem collinear_dl_secrecyRate_eq_zero {ιT ιDL ιUL ιE : Type*} [Fintype ιT] [Fintype ιDL]
    [DecidableEq ιDL] [Fintype ιUL]
    {HBU : ιDL → Matrix ιT ιT ℂ} {HBE : ιE → Matrix ιT ιT ℂ}
    {W : ιDL → Matrix ιT ιT ℂ} {Cz : Matrix ιT ιT ℂ} {p : ιUL → ℝ}
    {hVU : ιUL → ιDL → ℂ} {hVE : ιUL → ιE → ℂ} {σUSq σESq : ℝ}
    {j : ιDL} {l : ιE}
    (hcol : HBE l = HBU j)
    (hH : (HBU j).PosSemidef) (hW : ∀ j', (W j').PosSemidef) (hCz : Cz.PosSemidef)
    (hp : ∀ k, 0 ≤ p k) (hσE : 0 < σESq)
    (hnoise : ∑ k : ιUL, p k * ‖hVE k l‖ ^ 2 + σESq ≤ ∑ k : ιUL, p k * ‖hVU k j‖ ^ 2 + σUSq) :
    secrecyRate (dlUserSINR HBU W Cz p hVU σUSq j) (dlEveSINR HBE W Cz p hVE σESq l j) = 0 := by
  have hdenE : 0 < dlInterferencePlusNoise (HBU j) W Cz p (fun k ↦ hVE k l) σESq j :=
    dlInterferencePlusNoise_pos hH hW hCz hp _ hσE j
  have hdenLE : dlInterferencePlusNoise (HBU j) W Cz p (fun k ↦ hVE k l) σESq j ≤
      dlInterferencePlusNoise (HBU j) W Cz p (fun k ↦ hVU k j) σUSq j := by
    rw [dlInterferencePlusNoise_def, dlInterferencePlusNoise_def]
    linarith
  have hnum : 0 ≤ Matrix.hermTraceInner (HBU j) (W j) := hH.hermTraceInner_nonneg (hW j)
  have hsinr : dlUserSINR HBU W Cz p hVU σUSq j ≤ dlEveSINR HBE W Cz p hVE σESq l j := by
    rw [dlUserSINR_def, dlEveSINR_def, hcol]
    exact div_le_div_of_nonneg_left hnum hdenE hdenLE
  have hγU_nonneg : 0 ≤ dlUserSINR HBU W Cz p hVU σUSq j :=
    div_nonneg hnum (lt_of_lt_of_le hdenE hdenLE).le
  have hcap : shannonCap (dlUserSINR HBU W Cz p hVU σUSq j) ≤
      shannonCap (dlEveSINR HBE W Cz p hVE σESq l j) :=
    shannonCap_mono (by linarith) hsinr
  rw [secrecyRate_def, max_eq_left_iff]
  linarith

/-- **Remark 1 (RIS angular separability under aligned BS direct links, `\label{rkdirectlink}`)**:
Even when a legitimate user and an eavesdropper share identical direct BS channel matrices
$\mathbf{H}_{BU_1}^{(\mathrm{dir})} = \mathbf{H}_{BE_1}^{(\mathrm{dir})}$ (so the direct-only
benchmark has zero secrecy rate by `collinear_dl_secrecyRate_eq_zero`), adding a 2-element
unit-modulus RIS reflection path seeing $U_1$ and $E_1$ at distinct angles strictly separates the
composite channels and achieves strictly positive downlink secrecy rate while beamforming artificial
noise exclusively toward $E_1$. -/
theorem exists_ris_angular_separability :
    ∃ (hDir : Fin 2 → ℂ) (hRU hRE q : Fin 2 → ℂ) (HBR : Matrix (Fin 2) (Fin 2) ℂ)
      (W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) (Cz : Matrix (Fin 2) (Fin 2) ℂ),
      let Hdir : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ outerRow hDir
      let HBU : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
        fun _ ↦ outerRow (hDir + dlCascadedChannel 1 hRU q HBR)
      let HBE : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
        fun _ ↦ outerRow (hDir + dlCascadedChannel 1 hRE q HBR)
      IsUnitModulusPhase q ∧ (∀ j, (W j).PosSemidef) ∧ Cz.PosSemidef ∧
        secrecyRate (dlUserSINR Hdir W Cz (fun _ : Fin 1 ↦ 0) (fun _ _ ↦ 0) 1 0)
          (dlEveSINR Hdir W Cz (fun _ : Fin 1 ↦ 0) (fun _ _ ↦ 0) 1 0 0) = 0 ∧
        0 < secrecyRate (dlUserSINR HBU W Cz (fun _ : Fin 1 ↦ 0) (fun _ _ ↦ 0) 1 0)
          (dlEveSINR HBE W Cz (fun _ : Fin 1 ↦ 0) (fun _ _ ↦ 0) 1 0 0) := by
  let hDir : Fin 2 → ℂ := ![1, 1]
  let hRU : Fin 2 → ℂ := ![1, -1]
  let hRE : Fin 2 → ℂ := ![-1, 1]
  let q : Fin 2 → ℂ := ![1, 1]
  let HBR : Matrix (Fin 2) (Fin 2) ℂ := 1
  let wVec : Fin 2 → ℂ := ![1, 0]
  let zVec : Fin 2 → ℂ := ![0, 1]
  let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ outerCol wVec
  let Cz : Matrix (Fin 2) (Fin 2) ℂ := outerCol zVec
  refine ⟨hDir, hRU, hRE, q, HBR, W, Cz, ?_, ?_, posSemidef_outerCol zVec, ?_, ?_⟩
  · rw [isUnitModulusPhase_iff]
    intro n; fin_cases n <;> simp [q]
  · intro j; fin_cases j; exact posSemidef_outerCol wVec
  · exact collinear_dl_secrecyRate_eq_zero rfl (posSemidef_outerRow _)
      (fun _ ↦ posSemidef_outerCol wVec) (posSemidef_outerCol zVec)
      (fun _ ↦ le_rfl) zero_lt_one le_rfl
  · have hsumU : hDir + dlCascadedChannel 1 hRU q HBR = ![(2 : ℂ), 0] := by
      ext m; fin_cases m <;> norm_num [hDir, hRU, q, HBR]
    have hsumE : hDir + dlCascadedChannel 1 hRE q HBR = ![(0 : ℂ), 2] := by
      ext m; fin_cases m <;> norm_num [hDir, hRE, q, HBR]
    have htrUU : Matrix.hermTraceInner (outerRow ![(2 : ℂ), 0]) (outerCol wVec) = 4 := by
      rw [hermTraceInner_outerRow_left]
      simp [wVec, outerCol_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have htrUZ : Matrix.hermTraceInner (outerRow ![(2 : ℂ), 0]) (outerCol zVec) = 0 := by
      rw [hermTraceInner_outerRow_left]
      simp [zVec, outerCol_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have htrEU : Matrix.hermTraceInner (outerRow ![(0 : ℂ), 2]) (outerCol wVec) = 0 := by
      rw [hermTraceInner_outerRow_left]
      simp [wVec, outerCol_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have htrEZ : Matrix.hermTraceInner (outerRow ![(0 : ℂ), 2]) (outerCol zVec) = 4 := by
      rw [hermTraceInner_outerRow_left]
      simp [zVec, outerCol_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hsinrU : dlUserSINR (fun _ : Fin 1 ↦ outerRow (hDir + dlCascadedChannel 1 hRU q HBR))
        W Cz (fun _ : Fin 1 ↦ 0) (fun _ _ ↦ 0) 1 0 = 4 := by
      simp [dlUserSINR_def, dlInterferencePlusNoise_def, W, Cz, hsumU, htrUU, htrUZ]
    have hsinrE : dlEveSINR (fun _ : Fin 1 ↦ outerRow (hDir + dlCascadedChannel 1 hRE q HBR))
        W Cz (fun _ : Fin 1 ↦ 0) (fun _ _ ↦ 0) 1 0 0 = 0 := by
      simp [dlEveSINR_def, dlInterferencePlusNoise_def, W, Cz, hsumE, htrEU, htrEZ]
    rw [hsinrU, hsinrE, secrecyRate_def, shannonCap_zero, sub_zero]
    have hpos : 0 < shannonCap 4 := by
      rw [shannonCap_def]
      exact (Real.logb_pos_iff (b := 2) (by norm_num) (by norm_num)).mpr (by norm_num)
    exact lt_of_lt_of_le hpos (le_max_right 0 _)

/-! ### Radar Sensing Model and Remarks 2–4 -/

/-- Cascaded BS-RIS look-direction channel row vector
$\mathbf{h}_B(\varphi_0, \theta_0) = \mathbf{a}_R(\theta_0, \varphi_0) \mathbf{\Phi}
\mathbf{H}_{BR}$ (equations `\label{hb}` and `\label{hr}`). -/
noncomputable def risLookChannel {ιT : Type*} (Δr wavelength : ℝ) (NV NH : ℕ)
    (q : Fin NV × Fin NH → ℂ) (HBR : Matrix (Fin NV × Fin NH) ιT ℂ) (φ₀ θ₀ : ℝ) : ιT → ℂ :=
  Matrix.vecMul (risSteering θ₀ φ₀ Δr wavelength NV NH) (risPhaseMatrix q * HBR)

lemma risLookChannel_def {ιT : Type*} (Δr wavelength : ℝ) (NV NH : ℕ)
    (q : Fin NV × Fin NH → ℂ) (HBR : Matrix (Fin NV × Fin NH) ιT ℂ) (φ₀ θ₀ : ℝ) :
    risLookChannel Δr wavelength NV NH q HBR φ₀ θ₀ =
      Matrix.vecMul (risSteering θ₀ φ₀ Δr wavelength NV NH) (risPhaseMatrix q * HBR) := by
  rfl

/-- RIS reflected sensing beampattern
$P_B(\varphi_0, \theta_0) = \mathbf{h}_B(\varphi_0, \theta_0) \mathbf{C}_s
\mathbf{h}_B^H(\varphi_0, \theta_0)$ (equation `\label{beampattern}`). -/
noncomputable def risBeampattern {ιT : Type*} [Fintype ιT]
    (Δr wavelength : ℝ) (NV NH : ℕ) (q : Fin NV × Fin NH → ℂ)
    (HBR : Matrix (Fin NV × Fin NH) ιT ℂ) (Cs : Matrix ιT ιT ℂ) (φ₀ θ₀ : ℝ) : ℝ :=
  (dotProduct (risLookChannel Δr wavelength NV NH q HBR φ₀ θ₀)
    (Matrix.mulVec Cs (star (risLookChannel Δr wavelength NV NH q HBR φ₀ θ₀)))).re

lemma risBeampattern_def {ιT : Type*} [Fintype ιT]
    (Δr wavelength : ℝ) (NV NH : ℕ) (q : Fin NV × Fin NH → ℂ)
    (HBR : Matrix (Fin NV × Fin NH) ιT ℂ) (Cs : Matrix ιT ιT ℂ) (φ₀ θ₀ : ℝ) :
    risBeampattern Δr wavelength NV NH q HBR Cs φ₀ θ₀ =
      (dotProduct (risLookChannel Δr wavelength NV NH q HBR φ₀ θ₀)
        (Matrix.mulVec Cs (star (risLookChannel Δr wavelength NV NH q HBR φ₀ θ₀)))).re := by
  rfl

/-- Trace representation of the RIS beampattern:
$P_B(\varphi_0, \theta_0) = \mathrm{Tr}[\mathbf{H}_B(\varphi_0, \theta_0)\mathbf{C}_s]$ where
$\mathbf{H}_B(\varphi_0, \theta_0) = \mathbf{h}_B^H(\varphi_0, \theta_0)
\mathbf{h}_B(\varphi_0, \theta_0)$ (equation `\label{beampattern2}`). -/
theorem risBeampattern_eq_trace {ιT : Type*} [Fintype ιT]
    (Δr wavelength : ℝ) (NV NH : ℕ) (q : Fin NV × Fin NH → ℂ)
    (HBR : Matrix (Fin NV × Fin NH) ιT ℂ) (Cs : Matrix ιT ιT ℂ) (φ₀ θ₀ : ℝ) :
    risBeampattern Δr wavelength NV NH q HBR Cs φ₀ θ₀ =
      Matrix.hermTraceInner (outerRow (risLookChannel Δr wavelength NV NH q HBR φ₀ θ₀)) Cs := by
  rw [risBeampattern_def, hermTraceInner_outerRow_left]

/-- **Remark 2 (Two-dimensional azimuth beamforming specialization)**:
In the horizontal plane ($\theta_0 = 0$), the vertical array response is identically $1$, so the
two-dimensional azimuth beampattern $P_B(\varphi_0) := P_B(\varphi_0, 0)$ depends solely on the
azimuth look angle $\varphi_0$. -/
noncomputable def risAzimuthBeampattern {ιT : Type*} [Fintype ιT]
    (Δr wavelength : ℝ) (NV NH : ℕ) (q : Fin NV × Fin NH → ℂ)
    (HBR : Matrix (Fin NV × Fin NH) ιT ℂ) (Cs : Matrix ιT ιT ℂ) (φ₀ : ℝ) : ℝ :=
  risBeampattern Δr wavelength NV NH q HBR Cs φ₀ 0

theorem risBeampattern_twoDim_eq {ιT : Type*} [Fintype ιT]
    (Δr wavelength : ℝ) (NV NH : ℕ) (q : Fin NV × Fin NH → ℂ)
    (HBR : Matrix (Fin NV × Fin NH) ιT ℂ) (Cs : Matrix ιT ιT ℂ) (φ₀ : ℝ) :
    risBeampattern Δr wavelength NV NH q HBR Cs φ₀ 0 =
      risAzimuthBeampattern Δr wavelength NV NH q HBR Cs φ₀ ∧
      ∀ p : Fin NV × Fin NH,
        risSteering 0 φ₀ Δr wavelength NV NH p = ulaSteering 0 φ₀ Δr wavelength NH p.2 := by
  refine ⟨rfl, fun p ↦ ?_⟩
  simp [risSteering_def]

/-- Total received sensing signal power $P_s^{(l)} = \mathrm{Tr}[\mathbf{H}_{BE_l}\mathbf{C}_s]$
at target $l$'s plane (equation `\label{senspw}`). -/
def targetSensingPower {ιT ιE : Type*} [Fintype ιT]
    (HBE : ιE → Matrix ιT ιT ℂ) (Cs : Matrix ιT ιT ℂ) (l : ιE) : ℝ :=
  Matrix.hermTraceInner (HBE l) Cs

lemma targetSensingPower_def {ιT ιE : Type*} [Fintype ιT]
    (HBE : ιE → Matrix ιT ιT ℂ) (Cs : Matrix ιT ιT ℂ) (l : ιE) :
    targetSensingPower HBE Cs l = Matrix.hermTraceInner (HBE l) Cs := by
  rfl

/-- **Remark 3 (Dual role of artificial noise)**:
Adding a positive-semidefinite artificial-noise covariance increment $\Delta\mathbf{C}_z \succeq 0$
simultaneously (1) decreases or maintains every eavesdropper's downlink and uplink channel
capacities $C_{E_l, \mathrm{DL}}^{(j)}$ and $C_{E_l, \mathrm{UL}}^{(k)}$, and (2) increases or
maintains both the RIS beampattern $P_B(\varphi_0, \theta_0)$ and the target sensing power
$P_s^{(l)}$. -/
theorem an_degrades_eve_and_boosts_sensing {ιT ιDL ιUL ιE : Type*}
    [Fintype ιT] [Fintype ιDL] [DecidableEq ιDL] [Fintype ιUL] [DecidableEq ιUL]
    {HBE : ιE → Matrix ιT ιT ℂ} (hHBE : ∀ l, (HBE l).PosSemidef)
    {W : ιDL → Matrix ιT ιT ℂ} (hW : ∀ j, (W j).PosSemidef)
    {Cz ΔCz : Matrix ιT ιT ℂ} (hCz : Cz.PosSemidef) (hΔCz : ΔCz.PosSemidef)
    {p : ιUL → ℝ} (hp : ∀ k, 0 ≤ p k) (hVE : ιUL → ιE → ℂ)
    {σESq : ℝ} (hσE : 0 < σESq)
    (Δr wavelength : ℝ) (NV NH : ℕ) (q : Fin NV × Fin NH → ℂ)
    (HBR : Matrix (Fin NV × Fin NH) ιT ℂ) (φ₀ θ₀ : ℝ) (l : ιE) (j : ιDL) (k : ιUL) :
    shannonCap (dlEveSINR HBE W (Cz + ΔCz) p hVE σESq l j) ≤
        shannonCap (dlEveSINR HBE W Cz p hVE σESq l j) ∧
      shannonCap (ulEveSINR HBE p hVE (txSignalCov W (Cz + ΔCz)) σESq l k) ≤
        shannonCap (ulEveSINR HBE p hVE (txSignalCov W Cz) σESq l k) ∧
      risBeampattern Δr wavelength NV NH q HBR (txSignalCov W Cz) φ₀ θ₀ ≤
        risBeampattern Δr wavelength NV NH q HBR (txSignalCov W (Cz + ΔCz)) φ₀ θ₀ ∧
      targetSensingPower HBE (txSignalCov W Cz) l ≤
        targetSensingPower HBE (txSignalCov W (Cz + ΔCz)) l := by
  have hCs : (txSignalCov W Cz).PosSemidef := posSemidef_txSignalCov hW hCz
  have hCs_add : txSignalCov W (Cz + ΔCz) = txSignalCov W Cz + ΔCz := by
    rw [txSignalCov_def, txSignalCov_def, add_right_comm]
  have htr_nonneg : 0 ≤ Matrix.hermTraceInner (HBE l) ΔCz :=
    (hHBE l).hermTraceInner_nonneg hΔCz
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hden₁ : 0 < dlInterferencePlusNoise (HBE l) W Cz p (fun k' ↦ hVE k' l) σESq j :=
      dlInterferencePlusNoise_pos (hHBE l) hW hCz hp _ hσE j
    have hden_le : dlInterferencePlusNoise (HBE l) W Cz p (fun k' ↦ hVE k' l) σESq j ≤
        dlInterferencePlusNoise (HBE l) W (Cz + ΔCz) p (fun k' ↦ hVE k' l) σESq j := by
      simp only [dlInterferencePlusNoise_def, Matrix.hermTraceInner_add_right]
      linarith
    have hnum : 0 ≤ Matrix.hermTraceInner (HBE l) (W j) := (hHBE l).hermTraceInner_nonneg (hW j)
    have hsinr_le : dlEveSINR HBE W (Cz + ΔCz) p hVE σESq l j ≤
        dlEveSINR HBE W Cz p hVE σESq l j :=
      div_le_div_of_nonneg_left hnum hden₁ hden_le
    have hsinr_nonneg : 0 ≤ dlEveSINR HBE W (Cz + ΔCz) p hVE σESq l j :=
      div_nonneg hnum (lt_of_lt_of_le hden₁ hden_le).le
    exact shannonCap_mono (by linarith) hsinr_le
  · have hden₁ : 0 < ulEveInterferencePlusNoise (HBE l) p (fun k' ↦ hVE k' l)
        (txSignalCov W Cz) σESq k :=
      ulEveInterferencePlusNoise_pos (hHBE l) hp _ hCs hσE k
    have hden_le : ulEveInterferencePlusNoise (HBE l) p (fun k' ↦ hVE k' l)
        (txSignalCov W Cz) σESq k ≤
        ulEveInterferencePlusNoise (HBE l) p (fun k' ↦ hVE k' l)
          (txSignalCov W (Cz + ΔCz)) σESq k := by
      rw [hCs_add]
      simp only [ulEveInterferencePlusNoise_def, Matrix.hermTraceInner_add_right]
      linarith
    have hnum : 0 ≤ p k * ‖hVE k l‖ ^ 2 := mul_nonneg (hp k) (sq_nonneg _)
    have hsinr_le : ulEveSINR HBE p hVE (txSignalCov W (Cz + ΔCz)) σESq l k ≤
        ulEveSINR HBE p hVE (txSignalCov W Cz) σESq l k :=
      div_le_div_of_nonneg_left hnum hden₁ hden_le
    have hsinr_nonneg : 0 ≤ ulEveSINR HBE p hVE (txSignalCov W (Cz + ΔCz)) σESq l k :=
      div_nonneg hnum (lt_of_lt_of_le hden₁ hden_le).le
    exact shannonCap_mono (by linarith) hsinr_le
  · rw [risBeampattern_eq_trace, risBeampattern_eq_trace, hCs_add, Matrix.hermTraceInner_add_right]
    have hbp : 0 ≤ Matrix.hermTraceInner
        (outerRow (risLookChannel Δr wavelength NV NH q HBR φ₀ θ₀)) ΔCz :=
      (posSemidef_outerRow _).hermTraceInner_nonneg hΔCz
    linarith
  · rw [targetSensingPower_def, targetSensingPower_def, hCs_add, Matrix.hermTraceInner_add_right]
    linarith

/-- Radar echo interference-plus-noise covariance matrix for detecting target $l$:
$\mathbf{R}_l = \sum_{k=1}^K p_k \mathbf{h}_{V_k B}\mathbf{h}_{V_k B}^H +
\sum_{m \neq l} \mathbf{H}_{BE_m B}\mathbf{C}_s\mathbf{H}_{BE_m B}^H +
\xi_{\mathrm{SI}}\mathbf{H}_{BB}\mathbf{C}_s\mathbf{H}_{BB}^H + \mathbf{R}_c +
\sigma_{n,B}^2 \mathbf{I}_{N_r}$ (lines 750–756). -/
noncomputable def echoInterferenceCov {ιRx ιT ιUL ιE : Type*} [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιUL] [Fintype ιE] [DecidableEq ιE]
    (hVB : ιUL → ιRx → ℂ) (HBElB : ιE → Matrix ιRx ιT ℂ) (HBB : Matrix ιRx ιT ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ) (p : ιUL → ℝ) (Cs : Matrix ιT ιT ℂ)
    (l : ιE) : Matrix ιRx ιRx ℂ :=
  (∑ k : ιUL, p k • outerCol (hVB k)) +
    (∑ m ∈ Finset.univ.erase l, HBElB m * Cs * (HBElB m)ᴴ) +
    ξSI • (HBB * Cs * HBBᴴ) + Rc + σBSq • (1 : Matrix ιRx ιRx ℂ)

lemma echoInterferenceCov_def {ιRx ιT ιUL ιE : Type*} [DecidableEq ιRx] [Fintype ιT]
    [Fintype ιUL] [Fintype ιE] [DecidableEq ιE]
    (hVB : ιUL → ιRx → ℂ) (HBElB : ιE → Matrix ιRx ιT ℂ) (HBB : Matrix ιRx ιT ℂ)
    (ξSI : ℝ) (Rc : Matrix ιRx ιRx ℂ) (σBSq : ℝ) (p : ιUL → ℝ) (Cs : Matrix ιT ιT ℂ)
    (l : ιE) :
    echoInterferenceCov hVB HBElB HBB ξSI Rc σBSq p Cs l =
      (∑ k : ιUL, p k • outerCol (hVB k)) +
        (∑ m ∈ Finset.univ.erase l, HBElB m * Cs * (HBElB m)ᴴ) +
        ξSI • (HBB * Cs * HBBᴴ) + Rc + σBSq • (1 : Matrix ιRx ιRx ℂ) := by
  rfl

/-- Positive definiteness of $\mathbf{R}_l$ under physical non-negativity and
$\sigma_{n,B}^2 > 0$. -/
theorem posDef_echoInterferenceCov {ιRx ιT ιUL ιE : Type*} [Finite ιRx] [DecidableEq ιRx]
    [Fintype ιT] [Fintype ιUL] [Fintype ιE] [DecidableEq ιE]
    (hVB : ιUL → ιRx → ℂ) (HBElB : ιE → Matrix ιRx ιT ℂ) (HBB : Matrix ιRx ιT ℂ)
    {ξSI : ℝ} (hξ : 0 ≤ ξSI) {Rc : Matrix ιRx ιRx ℂ} (hRc : Rc.PosSemidef)
    {σBSq : ℝ} (hσ : 0 < σBSq) {p : ιUL → ℝ} (hp : ∀ k, 0 ≤ p k)
    {Cs : Matrix ιT ιT ℂ} (hCs : Cs.PosSemidef) (l : ιE) :
    (echoInterferenceCov hVB HBElB HBB ξSI Rc σBSq p Cs l).PosDef := by
  rw [echoInterferenceCov_def]
  have h1 : (∑ k : ιUL, p k • outerCol (hVB k)).PosSemidef :=
    Matrix.posSemidef_sum _ fun k _ ↦ (posSemidef_outerCol (hVB k)).smul (hp k)
  have h2 : (∑ m ∈ Finset.univ.erase l, HBElB m * Cs * (HBElB m)ᴴ).PosSemidef :=
    Matrix.posSemidef_sum _ fun m _ ↦ posSemidef_mul_conjTranspose (HBElB m) hCs
  have h3 : (ξSI • (HBB * Cs * HBBᴴ)).PosSemidef :=
    (posSemidef_mul_conjTranspose HBB hCs).smul hξ
  have hpsd : ((∑ k : ιUL, p k • outerCol (hVB k)) +
      (∑ m ∈ Finset.univ.erase l, HBElB m * Cs * (HBElB m)ᴴ) +
      ξSI • (HBB * Cs * HBBᴴ) + Rc).PosSemidef :=
    ((h1.add h2).add h3).add hRc
  exact (Matrix.PosDef.one.smul hσ).posSemidef_add hpsd

/-- Radar echo SINR $\gamma_{\mathrm{echo}}^{(l)} =
\frac{\mathbf{f}_l^H \mathbf{H}_{BE_l B} \mathbf{C}_s \mathbf{H}_{BE_l B}^H \mathbf{f}_l}
{\mathbf{f}_l^H \mathbf{R}_l \mathbf{f}_l}$ for detecting target $l$ with receive filter
$\mathbf{f}_l$ (equation `\label{snrecho1}`). -/
noncomputable def echoSINR {ιRx ιT : Type*} [Fintype ιRx] [Fintype ιT]
    (HBElB : Matrix ιRx ιT ℂ) (Cs : Matrix ιT ιT ℂ) (Rl : Matrix ιRx ιRx ℂ)
    (fl : ιRx → ℂ) : ℝ :=
  hermQuadForm (HBElB * Cs * HBElBᴴ) fl / hermQuadForm Rl fl

lemma echoSINR_def {ιRx ιT : Type*} [Fintype ιRx] [Fintype ιT]
    (HBElB : Matrix ιRx ιT ℂ) (Cs : Matrix ιT ιT ℂ) (Rl : Matrix ιRx ιRx ℂ)
    (fl : ιRx → ℂ) :
    echoSINR HBElB Cs Rl fl = hermQuadForm (HBElB * Cs * HBElBᴴ) fl / hermQuadForm Rl fl := by
  rfl

/-- **Remark 4 (Exact proportionality of echo SINR to target sensing power, `\label{snrecho2}`)**:
For the two-way target echo channel
$\mathbf{H}_{BE_l B} = \rho_l \widetilde{\mathbf{h}}_{E_l B} \widetilde{\mathbf{h}}_{BE_l}$ and
$\mathbf{h}_{BE_l} = \sqrt{\mathcal{L}_{BRE_l}}\widetilde{\mathbf{h}}_{BE_l}$ with
$\mathcal{L}_{BRE_l} > 0$, the radar echo SINR satisfies
$$\gamma_{\mathrm{echo}}^{(l)} =
\frac{\rho_l^2 \, \mathrm{Tr}[\mathbf{H}_{BE_l}\mathbf{C}_s] \,
(\mathbf{f}_l^H \widetilde{\mathbf{h}}_{E_l B}\widetilde{\mathbf{h}}_{E_l B}^H \mathbf{f}_l)}
{\mathcal{L}_{BRE_l} \, (\mathbf{f}_l^H \mathbf{R}_l \mathbf{f}_l)},$$
with $\rho_l^2$ correcting the missing square on $\rho_l$ in `\label{snrecho2}`. -/
theorem echoSINR_eq_proportional_targetSensingPower {ιRx ιT : Type*} [Fintype ιRx] [Fintype ιT]
    (ρl : ℝ) {LBREl : ℝ} (hL : 0 < LBREl) (hElB : ιRx → ℂ) (hBElNorm : ιT → ℂ)
    (Cs : Matrix ιT ιT ℂ) (Rl : Matrix ιRx ιRx ℂ) (fl : ιRx → ℂ) :
    let hBEl : ιT → ℂ := Real.sqrt LBREl • hBElNorm
    let HBEl : Matrix ιT ιT ℂ := outerRow hBEl
    echoSINR (targetEchoChannel ρl hElB hBElNorm) Cs Rl fl =
      (ρl ^ 2 * Matrix.hermTraceInner HBEl Cs * hermQuadForm (outerCol hElB) fl) /
        (LBREl * hermQuadForm Rl fl) := by
  intro hBEl HBEl
  rw [echoSINR_def]
  have hH_vec : Matrix.mulVec (targetEchoChannel ρl hElB hBElNorm)ᴴ fl =
      ((ρl : ℂ) * dotProduct (star hElB) fl) • star hBElNorm := by
    ext t
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, targetEchoChannel_apply,
      Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hnum_quad : hermQuadForm
      (targetEchoChannel ρl hElB hBElNorm * Cs * (targetEchoChannel ρl hElB hBElNorm)ᴴ) fl =
      ρl ^ 2 * hermQuadForm (outerCol hElB) fl * Matrix.hermTraceInner (outerRow hBElNorm) Cs := by
    rw [hermQuadForm_mul_conjTranspose, hH_vec, hermQuadForm_def]
    set α : ℂ := (ρl : ℂ) * dotProduct (star hElB) fl
    have hsmul : star (α • star hBElNorm) ⬝ᵥ Matrix.mulVec Cs (α • star hBElNorm) =
        (‖α‖ ^ 2 : ℝ) * (hBElNorm ⬝ᵥ Matrix.mulVec Cs (star hBElNorm)) := by
      simp only [star_smul, star_star, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      calc
        α * (star α * (hBElNorm ⬝ᵥ Matrix.mulVec Cs (star hBElNorm)))
            = (α * star α) * (hBElNorm ⬝ᵥ Matrix.mulVec Cs (star hBElNorm)) := by ring
        _ = (‖α‖ ^ 2 : ℝ) * (hBElNorm ⬝ᵥ Matrix.mulVec Cs (star hBElNorm)) := by
              rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsmul, Complex.re_ofReal_mul, ← hermTraceInner_outerRow_left]
    have hnormα : ‖α‖ ^ 2 = ρl ^ 2 * hermQuadForm (outerCol hElB) fl := by
      rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, hermQuadForm_outerCol]
      have hdot : ‖dotProduct (star hElB) fl‖ = ‖dotProduct (star fl) hElB‖ := by
        have hst : star (dotProduct (star fl) hElB) = dotProduct (star hElB) fl := by
          simp [dotProduct, mul_comm]
        rw [← hst, norm_star]
      rw [hdot]
    rw [hnormα]
  have hHBEl : Matrix.hermTraceInner HBEl Cs =
      LBREl * Matrix.hermTraceInner (outerRow hBElNorm) Cs := by
    dsimp [HBEl, hBEl]
    rw [outerRow_smul, Matrix.hermTraceInner_smul_left, Real.sq_sqrt hL.le]
  rw [hnum_quad, hHBEl]
  have hLne : LBREl ≠ 0 := hL.ne'
  field_simp [hLne]

/-- Counterexample witnessing the missing square on $\rho_l$ in `Paper_VF.tex` equation
`\label{snrecho2}` (lines 765–782): on a genuine positive-definite 1-antenna radar instance with
$\rho_l = 2$, $\mathcal{L}_{BRE_l} = 1$, $\widetilde{h}_{E_l B} = \widetilde{h}_{BE_l} = 1$,
$\mathbf{C}_s = 1$, $\mathbf{R}_l = 1$, and $f_l = 1$, the actual echo SINR equals $4$, whereas the
displayed formula with $\rho_l^1$ evaluates to $2 \neq 4$. -/
theorem echoSINR_linear_rho_counterexample :
    let ρl : ℝ := 2
    let LBREl : ℝ := 1
    let hElB : Fin 1 → ℂ := fun _ ↦ 1
    let hBElNorm : Fin 1 → ℂ := fun _ ↦ 1
    let Cs : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Rl : Matrix (Fin 1) (Fin 1) ℂ := 1
    let fl : Fin 1 → ℂ := fun _ ↦ 1
    let HBEl : Matrix (Fin 1) (Fin 1) ℂ := outerRow ((Real.sqrt LBREl : ℂ) • hBElNorm)
    0 < ρl ∧ 0 < LBREl ∧ Cs.PosDef ∧ Rl.PosDef ∧ fl ≠ 0 ∧
      echoSINR (targetEchoChannel ρl hElB hBElNorm) Cs Rl fl = 4 ∧
      (ρl * Matrix.hermTraceInner HBEl Cs * hermQuadForm (outerCol hElB) fl) /
        (LBREl * hermQuadForm Rl fl) = 2 ∧
      echoSINR (targetEchoChannel ρl hElB hBElNorm) Cs Rl fl ≠
        (ρl * Matrix.hermTraceInner HBEl Cs * hermQuadForm (outerCol hElB) fl) /
          (LBREl * hermQuadForm Rl fl) := by
  dsimp only
  have hfl : (fun _ : Fin 1 ↦ (1 : ℂ)) ≠ 0 := by
    intro h
    have h0 : (1 : ℂ) = 0 := congrFun h 0
    norm_num at h0
  have hecho : echoSINR (targetEchoChannel 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)) 1 1
      (fun _ : Fin 1 ↦ 1) = 4 := by
    rw [echoSINR_eq_proportional_targetSensingPower 2 zero_lt_one]
    simp [Matrix.hermTraceInner_def, outerRow_def, outerCol_def, hermQuadForm_def,
      Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
    norm_num
  have hlin : ((2 : ℝ) *
      Matrix.hermTraceInner (outerRow ((Real.sqrt 1 : ℂ) • fun _ : Fin 1 ↦ (1 : ℂ))) 1 *
      hermQuadForm (outerCol (fun _ : Fin 1 ↦ (1 : ℂ))) (fun _ : Fin 1 ↦ 1)) /
      ((1 : ℝ) * hermQuadForm (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ : Fin 1 ↦ 1)) = 2 := by
    simp [Matrix.hermTraceInner_def, outerRow_def, outerCol_def, hermQuadForm_def,
      Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  refine ⟨by norm_num, zero_lt_one, Matrix.PosDef.one, Matrix.PosDef.one, hfl, hecho, hlin, ?_⟩
  rw [hecho, hlin]
  norm_num

end Papers.arxiv_2504_20912
