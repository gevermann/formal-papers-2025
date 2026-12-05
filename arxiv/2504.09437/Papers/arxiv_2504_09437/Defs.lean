module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Amiriara, Mahtab Mirmohseni, Rahim
   Tafazolli, "PLS-Assisted Offloading for Edge Computing-Enabled Post-Quantum Security in
   Resource-Constrained Devices", arXiv:2504.09437, https://arxiv.org/abs/2504.09437. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model and Core Definitions for `arXiv:2504.09437`

This module formalizes the system parameters, latency models, physical-layer security (PLS)
secrecy-rate models under deterministic eavesdropper channel-state information (CSI) uncertainty,
and the joint optimization problems `(P)`, `(P.1)`, and `(P.2)` from Section II of Hamid Amiriara,
Mahtab Mirmohseni, and Rahim Tafazolli, *PLS-Assisted Offloading for Edge Computing-Enabled
Post-Quantum Security in Resource-Constrained Devices* (`arXiv:2504.09437`, `main.tex:131-241`).

## Main definitions

* `Papers.arxiv_2504_09437.SystemParams`: Positive physical and network parameters for `K`
  resource-constrained devices (RCDs), a post-quantum edge server (PQES), and an eavesdropper
  (EVE).
* `Papers.arxiv_2504_09437.localLatency`, `transmissionLatency`, `offloadingLatency`,
  `totalLatency`, `totalLatencyUB`: Latency definitions from equations `(1)`–`(4)` and `(8)`
  (`main.tex:143-162, 219`).
* `Papers.arxiv_2504_09437.rcdRate`, `eveRate`, `eveRateUB`, `secrecyRateOver`, `secrecyRateLB`:
  Data rates and worst-case / conservative secrecy rates from equations `(5)`–`(7)` and `(9)`–`(10)`
  (`main.tex:180-193, 223-232`).
* `Papers.arxiv_2504_09437.IsPFeasibleOver`, `IsP1FeasibleOver`, `IsP2Feasible`: Feasible sets
  for problems `(P)`, `(P.1)`, and `(P.2)` (`main.tex:199-240`).
* `Papers.arxiv_2504_09437.optValPOver`, `optValP1Over`, `optValP2`: Optimal objective values.

## Main results

* Positivity and nonnegativity API lemmas for channel gains, SINR denominators, data rates,
  secrecy rates, and latencies.
* Nonemptiness of the feasible sets via the full local computing (`\alpha = 0`) configuration.
-/

public section

namespace Papers.arxiv_2504_09437

open scoped BigOperators

/-- System parameters for the PLS-assisted edge computing post-quantum security model
(Section II of `arXiv:2504.09437`, `main.tex:131-206`).

We retain distinct positive noise variances `noiseRcd` (`\sigma_{\mathrm{RCD}}^2`, `main.tex:186`)
and `noiseEve` (`\sigma_{\mathrm{EVE}}^2`, `main.tex:190`), which specialize to the common noise
variance `\sigma^2` used in `main.tex:229, 264, 276, 362` when `noiseRcd = noiseEve`. -/
@[ext]
structure SystemParams (K : ℕ) where
  /-- Data size `d_k` (in bits) of the cryptographic task for the `k`-th RCD (`main.tex:140`). -/
  dataSize : Fin K → ℝ
  /-- CPU cycles per bit `c_k` required by the `k`-th RCD's PQC algorithm (`main.tex:140`). -/
  cyclesPerBit : Fin K → ℝ
  /-- Local computing capacity `f_0` (CPU cycles/s) of each RCD (`main.tex:142`). -/
  localCap : ℝ
  /-- Available communication bandwidth `B` (`main.tex:153`). -/
  bandwidth : ℝ
  /-- Channel gain `h_k` from the `k`-th RCD to the PQES (`main.tex:165`). -/
  pqesGain : Fin K → ℝ
  /-- Estimated channel gain `\tilde{g}_k` from the `k`-th RCD to EVE (`main.tex:165`). -/
  estEveGain : Fin K → ℝ
  /-- Maximum EVE CSI estimation error `\epsilon ≥ 0` (`main.tex:165`). -/
  maxError : ℝ
  /-- Additive white Gaussian noise variance `\sigma_{\mathrm{RCD}}^2` (`main.tex:186, 193`). -/
  noiseRcd : ℝ
  /-- Additive white Gaussian noise variance `\sigma_{\mathrm{EVE}}^2` (`main.tex:190, 193`). -/
  noiseEve : ℝ
  /-- Total computing capacity `f^{\mathrm{Tot}}` of the PQES (`main.tex:206`). -/
  totalCap : ℝ
  /-- Maximum transmit power `p^{\mathrm{Max}}` for each RCD (`main.tex:206`). -/
  maxPower : ℝ
  /-- Positivity of task data sizes `d_k > 0`. -/
  dataSize_pos : ∀ k, 0 < dataSize k
  /-- Positivity of CPU cycles per bit `c_k > 0`. -/
  cyclesPerBit_pos : ∀ k, 0 < cyclesPerBit k
  /-- Positivity of local computing capacity `f_0 > 0`. -/
  localCap_pos : 0 < localCap
  /-- Positivity of communication bandwidth `B > 0`. -/
  bandwidth_pos : 0 < bandwidth
  /-- Nonnegativity of RCD-to-PQES channel gains `h_k ≥ 0`. -/
  pqesGain_nonneg : ∀ k, 0 ≤ pqesGain k
  /-- Nonnegativity of the CSI uncertainty radius `\epsilon ≥ 0`. -/
  maxError_nonneg : 0 ≤ maxError
  /-- Nonnegativity of worst-case EVE channel gains: `\epsilon ≤ \tilde{g}_k`. -/
  maxError_le_estEveGain : ∀ k, maxError ≤ estEveGain k
  /-- Positivity of noise variance `\sigma_{\mathrm{RCD}}^2 > 0`. -/
  noiseRcd_pos : 0 < noiseRcd
  /-- Positivity of noise variance `\sigma_{\mathrm{EVE}}^2 > 0`. -/
  noiseEve_pos : 0 < noiseEve
  /-- Positivity of total PQES computing capacity `f^{\mathrm{Tot}} > 0`. -/
  totalCap_pos : 0 < totalCap
  /-- Positivity of maximum transmit power `p^{\mathrm{Max}} > 0`. -/
  maxPower_pos : 0 < maxPower

variable {K : ℕ}

/-- Binary offloading mode constraint `\alpha_k \in \{0, 1\}` for all `k \in \mathcal{K}`
(`eq:P_binary`, `main.tex:203`). -/
@[expose]
def IsBinary (α : Fin K → ℝ) : Prop :=
  ∀ k, α k = 0 ∨ α k = 1

/-- The set of offloading RCDs `\mathcal{K}_{\mathrm{Off}} = \{k \mid \alpha_k = 1\}`
(`main.tex:136`). -/
@[expose]
noncomputable def offloadingSet (α : Fin K → ℝ) : Finset (Fin K) :=
  by classical exact Finset.univ.filter fun k ↦ α k = 1

/-- The set of non-offloading (friendly-jamming) RCDs
`\mathcal{K}_{\mathrm{Non-off}} = \{k \mid \alpha_k = 0\}` (`main.tex:136`). -/
@[expose]
noncomputable def nonOffloadingSet (α : Fin K → ℝ) : Finset (Fin K) :=
  by classical exact Finset.univ.filter fun k ↦ α k = 0

/-- Membership in `offloadingSet α`. -/
theorem mem_offloadingSet {α : Fin K → ℝ} {k : Fin K} :
    k ∈ offloadingSet α ↔ α k = 1 := by
  classical
  simp [offloadingSet]

/-- Membership in `nonOffloadingSet α`. -/
theorem mem_nonOffloadingSet {α : Fin K → ℝ} {k : Fin K} :
    k ∈ nonOffloadingSet α ↔ α k = 0 := by
  classical
  simp [nonOffloadingSet]

/-- For binary `α`, every RCD is either offloading or non-offloading. -/
theorem mem_offloadingSet_or_nonOffloadingSet {α : Fin K → ℝ} (hα : IsBinary α) (k : Fin K) :
    k ∈ offloadingSet α ∨ k ∈ nonOffloadingSet α := by
  rcases hα k with h0 | h1
  · exact Or.inr (mem_nonOffloadingSet.mpr h0)
  · exact Or.inl (mem_offloadingSet.mpr h1)

/-- `offloadingSet α` and `nonOffloadingSet α` are disjoint. -/
theorem disjoint_offloadingSet_nonOffloadingSet (α : Fin K → ℝ) :
    Disjoint (offloadingSet α) (nonOffloadingSet α) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk0
  rw [mem_offloadingSet] at hk1
  rw [mem_nonOffloadingSet] at hk0
  linarith

/-- For binary `α`, the offloading and non-offloading sets partition `Fin K`. -/
theorem offloadingSet_union_nonOffloadingSet {α : Fin K → ℝ} (hα : IsBinary α) :
    offloadingSet α ∪ nonOffloadingSet α = Finset.univ := by
  ext k
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  exact mem_offloadingSet_or_nonOffloadingSet hα k

/-- For binary `α`, `∑ k, α k * x k` equals the sum over `offloadingSet α`. -/
theorem sum_binary_mul {α : Fin K → ℝ} (hα : IsBinary α) (x : Fin K → ℝ) :
    ∑ k, α k * x k = ∑ k ∈ offloadingSet α, x k := by
  classical
  calc
    ∑ k, α k * x k = ∑ k ∈ offloadingSet α, α k * x k +
        ∑ k ∈ nonOffloadingSet α, α k * x k := by
      rw [← Finset.sum_union (disjoint_offloadingSet_nonOffloadingSet α),
        offloadingSet_union_nonOffloadingSet hα]
    _ = ∑ k ∈ offloadingSet α, x k + 0 := by
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [mem_offloadingSet.mp hk, one_mul]
      · refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [mem_nonOffloadingSet.mp hk, zero_mul]
    _ = ∑ k ∈ offloadingSet α, x k := add_zero _

/-- Best-case EVE channel gain `g_k^+ = \tilde{g}_k + \epsilon` (`main.tex:232`). -/
@[expose]
def gPlus (sys : SystemParams K) (k : Fin K) : ℝ :=
  sys.estEveGain k + sys.maxError

/-- Worst-case EVE channel gain `g_k^- = \tilde{g}_k - \epsilon` (`main.tex:232`). -/
@[expose]
def gMinus (sys : SystemParams K) (k : Fin K) : ℝ :=
  sys.estEveGain k - sys.maxError

/-- Estimated EVE channel gains are nonnegative (`0 ≤ \tilde{g}_k`). -/
theorem estEveGain_nonneg (sys : SystemParams K) (k : Fin K) : 0 ≤ sys.estEveGain k :=
  le_trans sys.maxError_nonneg (sys.maxError_le_estEveGain k)

/-- Worst-case EVE channel gains are nonnegative (`0 ≤ g_k^-`). -/
theorem gMinus_nonneg (sys : SystemParams K) (k : Fin K) : 0 ≤ gMinus sys k :=
  sub_nonneg.mpr (sys.maxError_le_estEveGain k)

/-- Best-case EVE channel gains are nonnegative (`0 ≤ g_k^+`). -/
theorem gPlus_nonneg (sys : SystemParams K) (k : Fin K) : 0 ≤ gPlus sys k :=
  add_nonneg (estEveGain_nonneg sys k) sys.maxError_nonneg

/-- `g_k^- ≤ g_k^+`. -/
theorem gMinus_le_gPlus (sys : SystemParams K) (k : Fin K) : gMinus sys k ≤ gPlus sys k := by
  dsimp only [gMinus, gPlus]
  linarith [sys.maxError_nonneg]

/-- Deterministic bounded CSI uncertainty box `\{\Delta \mid \forall j, |\Delta_j| ≤ \epsilon\}`
(`main.tex:165`). -/
@[expose]
def uncertaintyBox (eps : ℝ) : Set (Fin K → ℝ) :=
  {Δ | ∀ j, |Δ j| ≤ eps}

/-- Single-coordinate CSI uncertainty set
`\{\Delta \mid |\Delta_k| ≤ \epsilon \wedge \forall j \ne k, \Delta_j = 0\}`
(literal coordinatewise reading of `main.tex:181`). -/
@[expose]
def singleCoordBox (k : Fin K) (eps : ℝ) : Set (Fin K → ℝ) :=
  {Δ | |Δ k| ≤ eps ∧ ∀ j, j ≠ k → Δ j = 0}

/-- Zero perturbation lies in `uncertaintyBox eps` for `0 ≤ eps`. -/
theorem zero_mem_uncertaintyBox {eps : ℝ} (heps : 0 ≤ eps) :
    (0 : Fin K → ℝ) ∈ uncertaintyBox eps := by
  intro j
  simpa using heps

/-- Zero perturbation lies in `singleCoordBox k eps` for `0 ≤ eps`. -/
theorem zero_mem_singleCoordBox (k : Fin K) {eps : ℝ} (heps : 0 ≤ eps) :
    (0 : Fin K → ℝ) ∈ singleCoordBox k eps :=
  ⟨by simpa using heps, fun _ _ ↦ rfl⟩

/-- `singleCoordBox k eps` is a subset of `uncertaintyBox eps` for `0 ≤ eps`. -/
theorem singleCoordBox_subset_uncertaintyBox (k : Fin K) {eps : ℝ} (heps : 0 ≤ eps) :
    singleCoordBox k eps ⊆ uncertaintyBox eps := by
  intro Δ hΔ j
  by_cases hjk : j = k
  · subst hjk
    exact hΔ.1
  · rw [hΔ.2 j hjk, abs_zero]
    exact heps

/-- For any perturbation `Δ ∈ uncertaintyBox sys.maxError`, the perturbed EVE channel gain lies in
`[g_k^-, g_k^+]`. -/
theorem gMinus_le_perturbed_and_le_gPlus (sys : SystemParams K) {Δ : Fin K → ℝ}
    (hΔ : Δ ∈ uncertaintyBox sys.maxError) (j : Fin K) :
    gMinus sys j ≤ sys.estEveGain j + Δ j ∧ sys.estEveGain j + Δ j ≤ gPlus sys j := by
  have habs := abs_le.mp (hΔ j)
  dsimp only [gMinus, gPlus]
  constructor <;> linarith

/-- Local computing latency `T_k^{\mathrm{Loc}} = d_k c_k / f_0`
(`eq:local_latency`, `main.tex:144`). -/
@[expose]
noncomputable def localLatency (sys : SystemParams K) (k : Fin K) : ℝ :=
  sys.dataSize k * sys.cyclesPerBit k / sys.localCap

/-- Transmission latency `T_k^{\mathrm{Tra}} = d_k / (B \cdot SR_k)`
(`eq:transmission_latency`, `main.tex:150`). -/
@[expose]
noncomputable def transmissionLatency (sys : SystemParams K) (sr : ℝ) (k : Fin K) : ℝ :=
  sys.dataSize k / (sys.bandwidth * sr)

/-- PQES offloading computing latency `T_k^{\mathrm{Off}} = d_k c_k / f_k`
(`eq:offloading_latency`, `main.tex:155`). -/
@[expose]
noncomputable def offloadingLatency (sys : SystemParams K) (f : Fin K → ℝ) (k : Fin K) : ℝ :=
  sys.dataSize k * sys.cyclesPerBit k / f k

/-- Local computing latency is strictly positive. -/
theorem localLatency_pos (sys : SystemParams K) (k : Fin K) : 0 < localLatency sys k := by
  dsimp only [localLatency]
  exact div_pos (mul_pos (sys.dataSize_pos k) (sys.cyclesPerBit_pos k)) sys.localCap_pos

/-- Local computing latency is nonnegative. -/
theorem localLatency_nonneg (sys : SystemParams K) (k : Fin K) : 0 ≤ localLatency sys k :=
  le_of_lt (localLatency_pos sys k)

/-- Transmission latency is strictly positive when `0 < sr`. -/
theorem transmissionLatency_pos (sys : SystemParams K) {sr : ℝ} (hsr : 0 < sr) (k : Fin K) :
    0 < transmissionLatency sys sr k := by
  dsimp only [transmissionLatency]
  exact div_pos (sys.dataSize_pos k) (mul_pos sys.bandwidth_pos hsr)

/-- Offloading computing latency is strictly positive when `0 < f k`. -/
theorem offloadingLatency_pos (sys : SystemParams K) {f : Fin K → ℝ} {k : Fin K} (hf : 0 < f k) :
    0 < offloadingLatency sys f k := by
  dsimp only [offloadingLatency]
  exact div_pos (mul_pos (sys.dataSize_pos k) (sys.cyclesPerBit_pos k)) hf

/-- Congruence of `localLatency` under equal data size, cycles per bit, and local capacity. -/
theorem localLatency_congr {sys₁ sys₂ : SystemParams K} {k : Fin K}
    (hd : sys₁.dataSize k = sys₂.dataSize k) (hc : sys₁.cyclesPerBit k = sys₂.cyclesPerBit k)
    (hf0 : sys₁.localCap = sys₂.localCap) :
    localLatency sys₁ k = localLatency sys₂ k := by
  dsimp only [localLatency]
  rw [hd, hc, hf0]

/-- Monotonicity of `localLatency` with respect to task data size `d_k`. -/
theorem localLatency_mono_dataSize {sys₁ sys₂ : SystemParams K} {k : Fin K}
    (hd : sys₁.dataSize k ≤ sys₂.dataSize k) (hc : sys₁.cyclesPerBit k = sys₂.cyclesPerBit k)
    (hf0 : sys₁.localCap = sys₂.localCap) :
    localLatency sys₁ k ≤ localLatency sys₂ k := by
  dsimp only [localLatency]
  rw [hc, hf0]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (le_of_lt (sys₂.cyclesPerBit_pos k)))
    (le_of_lt sys₂.localCap_pos)

/-- Antitonicity of `transmissionLatency` in the secrecy rate `sr > 0`. -/
theorem transmissionLatency_anti (sys : SystemParams K) {sr₁ sr₂ : ℝ} (hsr₁ : 0 < sr₁)
    (hle : sr₁ ≤ sr₂) (k : Fin K) :
    transmissionLatency sys sr₂ k ≤ transmissionLatency sys sr₁ k := by
  dsimp only [transmissionLatency]
  exact div_le_div_of_nonneg_left (le_of_lt (sys.dataSize_pos k))
    (mul_pos sys.bandwidth_pos hsr₁)
    (mul_le_mul_of_nonneg_left hle (le_of_lt sys.bandwidth_pos))

/-- Congruence of `transmissionLatency` under equal data size, bandwidth, and secrecy rate. -/
theorem transmissionLatency_congr {sys₁ sys₂ : SystemParams K} {sr₁ sr₂ : ℝ} {k : Fin K}
    (hd : sys₁.dataSize k = sys₂.dataSize k) (hB : sys₁.bandwidth = sys₂.bandwidth)
    (hsr : sr₁ = sr₂) :
    transmissionLatency sys₁ sr₁ k = transmissionLatency sys₂ sr₂ k := by
  dsimp only [transmissionLatency]
  rw [hd, hB, hsr]

/-- Monotonicity of `transmissionLatency` with respect to task data size `d_k`. -/
theorem transmissionLatency_mono_dataSize {sys₁ sys₂ : SystemParams K} {sr : ℝ} {k : Fin K}
    (hd : sys₁.dataSize k ≤ sys₂.dataSize k) (hB : sys₁.bandwidth = sys₂.bandwidth)
    (hsr : 0 < sr) :
    transmissionLatency sys₁ sr k ≤ transmissionLatency sys₂ sr k := by
  dsimp only [transmissionLatency]
  rw [hB]
  exact div_le_div_of_nonneg_right hd (le_of_lt (mul_pos sys₂.bandwidth_pos hsr))

/-- Equivalence between a transmission-latency upper bound and a secrecy-rate lower bound. -/
theorem transmissionLatency_le_iff (sys : SystemParams K) {sr t : ℝ} (hsr : 0 < sr) (ht : 0 < t)
    (k : Fin K) :
    transmissionLatency sys sr k ≤ t ↔ sys.dataSize k / (sys.bandwidth * t) ≤ sr := by
  dsimp only [transmissionLatency]
  rw [div_le_iff₀ (mul_pos sys.bandwidth_pos hsr), div_le_iff₀ (mul_pos sys.bandwidth_pos ht)]
  constructor <;> intro h <;> nlinarith

/-- Multiplicative inverse form `T_k^{\mathrm{Off}} = (d_k c_k) f_k⁻¹`. -/
theorem offloadingLatency_eq_mul_inv (sys : SystemParams K) (f : Fin K → ℝ) (k : Fin K) :
    offloadingLatency sys f k = (sys.dataSize k * sys.cyclesPerBit k) * (f k)⁻¹ := by
  dsimp only [offloadingLatency]
  exact div_eq_mul_inv _ _

/-- Congruence of `offloadingLatency` at a single device `k`. -/
theorem offloadingLatency_congr_at {sys₁ sys₂ : SystemParams K} {f₁ f₂ : Fin K → ℝ} {k : Fin K}
    (hd : sys₁.dataSize k = sys₂.dataSize k) (hc : sys₁.cyclesPerBit k = sys₂.cyclesPerBit k)
    (hf : f₁ k = f₂ k) :
    offloadingLatency sys₁ f₁ k = offloadingLatency sys₂ f₂ k := by
  dsimp only [offloadingLatency]
  rw [hd, hc, hf]

/-- Monotonicity of `offloadingLatency` with respect to task data size `d_k`. -/
theorem offloadingLatency_mono_dataSize {sys₁ sys₂ : SystemParams K} {f : Fin K → ℝ} {k : Fin K}
    (hd : sys₁.dataSize k ≤ sys₂.dataSize k) (hc : sys₁.cyclesPerBit k = sys₂.cyclesPerBit k)
    (hf : 0 < f k) :
    offloadingLatency sys₁ f k ≤ offloadingLatency sys₂ f k := by
  dsimp only [offloadingLatency]
  rw [hc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (le_of_lt (sys₂.cyclesPerBit_pos k))) (le_of_lt hf)

/-- Interference-plus-noise denominator for the RCD-to-PQES link:
`\sum_{j \ne k} p_j h_j + \sigma_{\mathrm{RCD}}^2`. -/
@[expose]
def rcdInterfNoise (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, p j * sys.pqesGain j + sys.noiseRcd

/-- Total signal-plus-interference-plus-noise at the PQES:
`\sum_{i \in \mathcal{K}} p_i h_i + \sigma_{\mathrm{RCD}}^2`. -/
@[expose]
def rcdTotalPower (sys : SystemParams K) (p : Fin K → ℝ) : ℝ :=
  ∑ i, p i * sys.pqesGain i + sys.noiseRcd

/-- Positivity of `rcdInterfNoise` for nonnegative transmit powers. -/
theorem rcdInterfNoise_pos (sys : SystemParams K) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (k : Fin K) : 0 < rcdInterfNoise sys p k := by
  dsimp only [rcdInterfNoise]
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, p j * sys.pqesGain j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (sys.pqesGain_nonneg j)
  linarith [sys.noiseRcd_pos]

/-- Positivity of `rcdTotalPower` for nonnegative transmit powers. -/
theorem rcdTotalPower_pos (sys : SystemParams K) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j) :
    0 < rcdTotalPower sys p := by
  dsimp only [rcdTotalPower]
  have hsum : 0 ≤ ∑ i, p i * sys.pqesGain i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (sys.pqesGain_nonneg i)
  linarith [sys.noiseRcd_pos]

/-- `rcdTotalPower` splits as `p k * h k + rcdInterfNoise sys p k`. -/
theorem rcdTotalPower_eq_add_interfNoise (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) :
    rcdTotalPower sys p = p k * sys.pqesGain k + rcdInterfNoise sys p k := by
  dsimp only [rcdTotalPower, rcdInterfNoise]
  rw [← add_assoc, Finset.add_sum_erase Finset.univ (fun i ↦ p i * sys.pqesGain i)
    (Finset.mem_univ k)]

/-- Indicator-sum representation of `rcdInterfNoise`. -/
theorem rcdInterfNoise_eq_sum_ite (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) :
    rcdInterfNoise sys p k =
      ∑ i, p i * (if i = k then 0 else sys.pqesGain i) + sys.noiseRcd := by
  dsimp only [rcdInterfNoise]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ
    (fun i ↦ p i * if i = k then 0 else sys.pqesGain i) (Finset.mem_univ k)]
  simp only [↓reduceIte, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : j ≠ k := Finset.ne_of_mem_erase hj
  simp only [hne, ↓reduceIte]

/-- Difference of `rcdInterfNoise` between two transmit power vectors. -/
theorem rcdInterfNoise_sub (sys : SystemParams K) (p q : Fin K → ℝ) (k : Fin K) :
    rcdInterfNoise sys p k - rcdInterfNoise sys q k =
      ∑ i ∈ Finset.univ.erase k, (p i - q i) * sys.pqesGain i := by
  dsimp only [rcdInterfNoise]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- In an interference-free regime (`h_j = 0` for all `j ≠ k`), `rcdInterfNoise` equals
`sys.noiseRcd`. -/
theorem rcdInterfNoise_eq_noise_of_zero_interf (sys : SystemParams K) (p : Fin K → ℝ) {k : Fin K}
    (h0 : ∀ j, j ≠ k → sys.pqesGain j = 0) :
    rcdInterfNoise sys p k = sys.noiseRcd := by
  dsimp only [rcdInterfNoise]
  have hsum : ∑ j ∈ Finset.univ.erase k, p j * sys.pqesGain j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [h0 j (Finset.ne_of_mem_erase hj), mul_zero]
  rw [hsum, zero_add]

/-- In an interference-free regime (`h_j = 0` for all `j ≠ k`), `rcdTotalPower` reduces to
`p k * h_k + \sigma_{\mathrm{RCD}}^2`. -/
theorem rcdTotalPower_eq_single_add_noise (sys : SystemParams K) (p : Fin K → ℝ) {k : Fin K}
    (h0 : ∀ j, j ≠ k → sys.pqesGain j = 0) :
    rcdTotalPower sys p = p k * sys.pqesGain k + sys.noiseRcd := by
  rw [rcdTotalPower_eq_add_interfNoise sys p k, rcdInterfNoise_eq_noise_of_zero_interf sys p h0]

/-- Data transmission rate `R_k^{\mathrm{RCD}}` from the `k`-th RCD to the PQES
(`eq:RCD_rate`, `main.tex:186`). -/
@[expose]
noncomputable def rcdRate (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + p k * sys.pqesGain k / rcdInterfNoise sys p k)

/-- Ratio representation of `rcdRate` for nonnegative transmit powers. -/
theorem rcdRate_eq_logb_div (sys : SystemParams K) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (k : Fin K) :
    rcdRate sys p k = Real.logb 2 (rcdTotalPower sys p / rcdInterfNoise sys p k) := by
  dsimp only [rcdRate]
  have hden : rcdInterfNoise sys p k ≠ 0 := ne_of_gt (rcdInterfNoise_pos sys hp k)
  rw [rcdTotalPower_eq_add_interfNoise sys p k, add_div, div_self hden, add_comm]

/-- Logarithmic difference representation of `rcdRate` for nonnegative transmit powers. -/
theorem rcdRate_eq_logb_sub (sys : SystemParams K) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (k : Fin K) :
    rcdRate sys p k = Real.logb 2 (rcdTotalPower sys p) - Real.logb 2 (rcdInterfNoise sys p k) := by
  rw [rcdRate_eq_logb_div sys hp k,
    Real.logb_div (ne_of_gt (rcdTotalPower_pos sys hp)) (ne_of_gt (rcdInterfNoise_pos sys hp k))]

/-- `rcdRate` is nonnegative for nonnegative transmit powers. -/
theorem rcdRate_nonneg (sys : SystemParams K) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    0 ≤ rcdRate sys p k := by
  dsimp only [rcdRate]
  apply Real.logb_nonneg (by norm_num)
  have hden : 0 < rcdInterfNoise sys p k := rcdInterfNoise_pos sys hp k
  have hnum : 0 ≤ p k * sys.pqesGain k := mul_nonneg (hp k) (sys.pqesGain_nonneg k)
  linarith [div_nonneg hnum (le_of_lt hden)]

/-- Eavesdropper achievable wiretap rate `R_k^{\mathrm{EVE}}` for a realized channel gain vector
`g` (`eq:EVE_rate`, `main.tex:190`). -/
@[expose]
noncomputable def eveRate (sys : SystemParams K) (p g : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + p k * g k / (∑ j ∈ Finset.univ.erase k, p j * g j + sys.noiseEve))

/-- `eveRate` is nonnegative when powers and EVE channel gains are nonnegative. -/
theorem eveRate_nonneg (sys : SystemParams K) {p g : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hg : ∀ j, 0 ≤ g j) (k : Fin K) : 0 ≤ eveRate sys p g k := by
  dsimp only [eveRate]
  apply Real.logb_nonneg (by norm_num)
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, p j * g j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hg j)
  have hden : 0 < ∑ j ∈ Finset.univ.erase k, p j * g j + sys.noiseEve := by
    linarith [sys.noiseEve_pos]
  have hnum : 0 ≤ p k * g k := mul_nonneg (hp k) (hg k)
  linarith [div_nonneg hnum (le_of_lt hden)]

/-- Eavesdropper rate at channel perturbation `\Delta`, i.e., `g_j = \tilde{g}_j + \Delta_j`
(`main.tex:165, 190`). -/
@[expose]
noncomputable def eveRateAt (sys : SystemParams K) (p Δ : Fin K → ℝ) (k : Fin K) : ℝ :=
  eveRate sys p (fun j ↦ sys.estEveGain j + Δ j) k

/-- Monotonicity of `eveRate` in the realized EVE channel gains: increasing `g k` and decreasing
interfering gains `g j` (`j ≠ k`) increases `R_k^{\mathrm{EVE}}`. -/
theorem eveRate_mono (sys : SystemParams K) {p g₁ g₂ : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hg₁ : ∀ j, 0 ≤ g₁ j) (hg₂ : ∀ j, 0 ≤ g₂ j) {k : Fin K}
    (hk : g₁ k ≤ g₂ k) (hne : ∀ j, j ≠ k → g₂ j ≤ g₁ j) :
    eveRate sys p g₁ k ≤ eveRate sys p g₂ k := by
  dsimp only [eveRate]
  have hden_le : ∑ j ∈ Finset.univ.erase k, p j * g₂ j + sys.noiseEve ≤
      ∑ j ∈ Finset.univ.erase k, p j * g₁ j + sys.noiseEve := by
    linarith [Finset.sum_le_sum fun j (hj : j ∈ Finset.univ.erase k) ↦
      mul_le_mul_of_nonneg_left (hne j (Finset.ne_of_mem_erase hj)) (hp j)]
  have hden₂_pos : 0 < ∑ j ∈ Finset.univ.erase k, p j * g₂ j + sys.noiseEve := by
    have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, p j * g₂ j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hg₂ j)
    linarith [sys.noiseEve_pos]
  have hden₁_pos : 0 < ∑ j ∈ Finset.univ.erase k, p j * g₁ j + sys.noiseEve :=
    lt_of_lt_of_le hden₂_pos hden_le
  have hnum₁_nonneg : 0 ≤ p k * g₁ k := mul_nonneg (hp k) (hg₁ k)
  have hnum_le : p k * g₁ k ≤ p k * g₂ k := mul_le_mul_of_nonneg_left hk (hp k)
  have hfrac_le :
      p k * g₁ k / (∑ j ∈ Finset.univ.erase k, p j * g₁ j + sys.noiseEve) ≤
      p k * g₂ k / (∑ j ∈ Finset.univ.erase k, p j * g₂ j + sys.noiseEve) :=
    div_le_div₀ (mul_nonneg (hp k) (hg₂ k)) hnum_le hden₂_pos hden_le
  have harg_pos :
      0 < 1 + p k * g₁ k / (∑ j ∈ Finset.univ.erase k, p j * g₁ j + sys.noiseEve) := by
    linarith [div_nonneg hnum₁_nonneg (le_of_lt hden₁_pos)]
  exact Real.logb_le_logb_of_le (by norm_num) harg_pos (by linarith)

/-- Congruence of `eveRateAt` with `eveRate` under pointwise agreement of realized gains. -/
theorem eveRateAt_congr (sys : SystemParams K) {p Δ g : Fin K → ℝ} {k : Fin K}
    (hg : ∀ j, sys.estEveGain j + Δ j = g j) :
    eveRateAt sys p Δ k = eveRate sys p g k := by
  dsimp only [eveRateAt]
  congr 1
  ext j
  exact hg j

/-- Worst-case EVE interference-plus-noise denominator
`\sum_{j \ne k} p_j g_j^- + \sigma_{\mathrm{EVE}}^2` (`main.tex:229`). -/
@[expose]
def eveUBInterfNoise (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, p j * gMinus sys j + sys.noiseEve

/-- Worst-case EVE signal-plus-interference-plus-noise
`p_k g_k^+ + \sum_{j \ne k} p_j g_j^- + \sigma_{\mathrm{EVE}}^2` (`main.tex:276`). -/
@[expose]
def eveUBTotalPower (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  p k * gPlus sys k + eveUBInterfNoise sys p k

/-- Positivity of `eveUBInterfNoise` for nonnegative transmit powers. -/
theorem eveUBInterfNoise_pos (sys : SystemParams K) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (k : Fin K) : 0 < eveUBInterfNoise sys p k := by
  dsimp only [eveUBInterfNoise]
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, p j * gMinus sys j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (gMinus_nonneg sys j)
  linarith [sys.noiseEve_pos]

/-- Positivity of `eveUBTotalPower` for nonnegative transmit powers. -/
theorem eveUBTotalPower_pos (sys : SystemParams K) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (k : Fin K) : 0 < eveUBTotalPower sys p k := by
  dsimp only [eveUBTotalPower]
  have h1 : 0 ≤ p k * gPlus sys k := mul_nonneg (hp k) (gPlus_nonneg sys k)
  linarith [eveUBInterfNoise_pos sys hp k]

/-- Indicator-sum representation of `eveUBInterfNoise`. -/
theorem eveUBInterfNoise_eq_sum_ite (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) :
    eveUBInterfNoise sys p k =
      ∑ i, p i * (if i = k then 0 else gMinus sys i) + sys.noiseEve := by
  dsimp only [eveUBInterfNoise]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ
    (fun i ↦ p i * if i = k then 0 else gMinus sys i) (Finset.mem_univ k)]
  simp only [↓reduceIte, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : j ≠ k := Finset.ne_of_mem_erase hj
  simp only [hne, ↓reduceIte]

/-- Indicator-sum representation of `eveUBTotalPower`. -/
theorem eveUBTotalPower_eq_sum_ite (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) :
    eveUBTotalPower sys p k =
      ∑ i, p i * (if i = k then gPlus sys k else gMinus sys i) + sys.noiseEve := by
  dsimp only [eveUBTotalPower, eveUBInterfNoise]
  rw [← Finset.add_sum_erase Finset.univ
    (fun i ↦ p i * if i = k then gPlus sys k else gMinus sys i) (Finset.mem_univ k)]
  simp only [↓reduceIte, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i ≠ k := Finset.ne_of_mem_erase hi
  simp only [hne, ↓reduceIte]

/-- Expanded CSI-uncertainty indicator-sum expression for `eveUBInterfNoise`. -/
theorem eveUBInterfNoise_eq_sum_estEveGain (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) :
    eveUBInterfNoise sys p k =
      ∑ i, p i * (if i = k then 0 else sys.estEveGain i - sys.maxError) + sys.noiseEve :=
  eveUBInterfNoise_eq_sum_ite sys p k

/-- Expanded CSI-uncertainty expression for `eveUBTotalPower`. -/
theorem eveUBTotalPower_eq_sum_estEveGain (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) :
    eveUBTotalPower sys p k =
      p k * (sys.estEveGain k + sys.maxError) +
        ∑ i ∈ Finset.univ.erase k, p i * (sys.estEveGain i - sys.maxError) + sys.noiseEve := by
  dsimp only [eveUBTotalPower, eveUBInterfNoise, gPlus, gMinus]
  ring

/-- Difference of `eveUBTotalPower` between two transmit power vectors. -/
theorem eveUBTotalPower_sub (sys : SystemParams K) (p q : Fin K → ℝ) (k : Fin K) :
    eveUBTotalPower sys p k - eveUBTotalPower sys q k =
      (p k - q k) * gPlus sys k + ∑ i ∈ Finset.univ.erase k, (p i - q i) * gMinus sys i := by
  dsimp only [eveUBTotalPower, eveUBInterfNoise]
  have hsub : (∑ i ∈ Finset.univ.erase k, p i * gMinus sys i) -
      (∑ i ∈ Finset.univ.erase k, q i * gMinus sys i) =
      ∑ i ∈ Finset.univ.erase k, (p i - q i) * gMinus sys i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

/-- In an eavesdropper-free regime (`\tilde{g}_j = 0`, `\epsilon = 0`), `gPlus` vanishes. -/
theorem gPlus_eq_zero_of_zero_eve (sys : SystemParams K) {k : Fin K}
    (hg : sys.estEveGain k = 0) (heps : sys.maxError = 0) : gPlus sys k = 0 := by
  dsimp only [gPlus]
  rw [hg, heps, add_zero]

/-- In an eavesdropper-free regime (`\tilde{g}_j = 0`, `\epsilon = 0`), `gMinus` vanishes. -/
theorem gMinus_eq_zero_of_zero_eve (sys : SystemParams K) {k : Fin K}
    (hg : sys.estEveGain k = 0) (heps : sys.maxError = 0) : gMinus sys k = 0 := by
  dsimp only [gMinus]
  rw [hg, heps, sub_zero]

/-- In an eavesdropper-free regime, `eveUBInterfNoise` reduces to `sys.noiseEve`. -/
theorem eveUBInterfNoise_eq_noise_of_zero_eve (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K)
    (hg : ∀ j, sys.estEveGain j = 0) (heps : sys.maxError = 0) :
    eveUBInterfNoise sys p k = sys.noiseEve := by
  dsimp only [eveUBInterfNoise]
  have hsum : ∑ j ∈ Finset.univ.erase k, p j * gMinus sys j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [gMinus_eq_zero_of_zero_eve sys (hg j) heps, mul_zero]
  rw [hsum, zero_add]

/-- In an eavesdropper-free regime, `eveUBTotalPower` reduces to `sys.noiseEve`. -/
theorem eveUBTotalPower_eq_noise_of_zero_eve (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K)
    (hg : ∀ j, sys.estEveGain j = 0) (heps : sys.maxError = 0) :
    eveUBTotalPower sys p k = sys.noiseEve := by
  dsimp only [eveUBTotalPower]
  rw [gPlus_eq_zero_of_zero_eve sys (hg k) heps, mul_zero, zero_add,
    eveUBInterfNoise_eq_noise_of_zero_eve sys p k hg heps]

/-- Conservative upper bound `R_k^{\mathrm{EVE},\mathrm{UB}}` on EVE's achievable rate
(`eq:UR_EVE`, `main.tex:229`). -/
@[expose]
noncomputable def eveRateUB (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + p k * gPlus sys k / eveUBInterfNoise sys p k)

/-- `eveRateUB` equals `eveRate` evaluated at the extremal gain vector
`(g_k^+, g_{j \ne k}^-)`. -/
theorem eveRateUB_eq_eveRate (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) :
    eveRateUB sys p k =
      eveRate sys p (fun j ↦ if j = k then gPlus sys k else gMinus sys j) k := by
  dsimp only [eveRateUB, eveRate, eveUBInterfNoise]
  have hsum :
      ∑ j ∈ Finset.univ.erase k, p j * (if j = k then gPlus sys k else gMinus sys j) =
      ∑ j ∈ Finset.univ.erase k, p j * gMinus sys j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ k := Finset.ne_of_mem_erase hj
    simp only [hne, ↓reduceIte]
  simp only [↓reduceIte, hsum]

/-- Ratio representation of `eveRateUB` for nonnegative transmit powers. -/
theorem eveRateUB_eq_logb_div (sys : SystemParams K) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (k : Fin K) :
    eveRateUB sys p k = Real.logb 2 (eveUBTotalPower sys p k / eveUBInterfNoise sys p k) := by
  dsimp only [eveRateUB, eveUBTotalPower]
  have hden : eveUBInterfNoise sys p k ≠ 0 := ne_of_gt (eveUBInterfNoise_pos sys hp k)
  rw [add_div, div_self hden, add_comm]

/-- Logarithmic difference representation of `eveRateUB` for nonnegative transmit powers. -/
theorem eveRateUB_eq_logb_sub (sys : SystemParams K) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (k : Fin K) :
    eveRateUB sys p k =
      Real.logb 2 (eveUBTotalPower sys p k) - Real.logb 2 (eveUBInterfNoise sys p k) := by
  rw [eveRateUB_eq_logb_div sys hp k,
    Real.logb_div (ne_of_gt (eveUBTotalPower_pos sys hp k))
      (ne_of_gt (eveUBInterfNoise_pos sys hp k))]

/-- `eveRateUB` vanishes whenever `g_k^+ = 0` (i.e., `\tilde{g}_k = 0` and `\epsilon = 0`). -/
theorem eveRateUB_eq_zero_of_zero_eve (sys : SystemParams K) (p : Fin K → ℝ) {k : Fin K}
    (hg : sys.estEveGain k = 0) (heps : sys.maxError = 0) : eveRateUB sys p k = 0 := by
  dsimp only [eveRateUB]
  rw [gPlus_eq_zero_of_zero_eve sys hg heps]
  simp

/-- `eveRateUB` is nonnegative for nonnegative transmit powers. -/
theorem eveRateUB_nonneg (sys : SystemParams K) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    0 ≤ eveRateUB sys p k := by
  dsimp only [eveRateUB]
  apply Real.logb_nonneg (by norm_num)
  have hden : 0 < eveUBInterfNoise sys p k := eveUBInterfNoise_pos sys hp k
  have hnum : 0 ≤ p k * gPlus sys k := mul_nonneg (hp k) (gPlus_nonneg sys k)
  linarith [div_nonneg hnum (le_of_lt hden)]

/-- Worst-case EVE wiretap rate over a channel-uncertainty set `U \subseteq [-\epsilon, \epsilon]^K`
(`main.tex:181`). -/
@[expose]
noncomputable def worstCaseEveRateOver (sys : SystemParams K) (U : Set (Fin K → ℝ))
    (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  sSup ((fun Δ ↦ eveRateAt sys p Δ k) '' U)

/-- Worst-case EVE wiretap rate over the full uncertainty box `[-\epsilon, \epsilon]^K`. -/
@[expose]
noncomputable def worstCaseEveRate (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  worstCaseEveRateOver sys (uncertaintyBox sys.maxError) p k

/-- Worst-case secrecy rate `SR_k = [R_k^{\mathrm{RCD}} - \sup_{\Delta \in U} R_k^{\mathrm{EVE}}]^+`
(`eq:secrecy_rate`, `main.tex:181`). -/
@[expose]
noncomputable def secrecyRateOver (sys : SystemParams K) (U : Set (Fin K → ℝ))
    (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  max 0 (rcdRate sys p k - worstCaseEveRateOver sys U p k)

/-- Worst-case secrecy rate over the full uncertainty box `[-\epsilon, \epsilon]^K`. -/
@[expose]
noncomputable def secrecyRate (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  secrecyRateOver sys (uncertaintyBox sys.maxError) p k

/-- Conservative secrecy rate lower bound
`SR_k^{\mathrm{LB}} = [R_k^{\mathrm{RCD}} - R_k^{\mathrm{EVE},\mathrm{UB}}]^+`
(`eq:LSR_def`, `main.tex:224`). -/
@[expose]
noncomputable def secrecyRateLB (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  max 0 (rcdRate sys p k - eveRateUB sys p k)

/-- `secrecyRateOver` is nonnegative. -/
theorem secrecyRateOver_nonneg (sys : SystemParams K) (U : Set (Fin K → ℝ))
    (p : Fin K → ℝ) (k : Fin K) : 0 ≤ secrecyRateOver sys U p k :=
  le_max_left _ _

/-- `secrecyRateLB` is nonnegative. -/
theorem secrecyRateLB_nonneg (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) :
    0 ≤ secrecyRateLB sys p k :=
  le_max_left _ _

/-- Upper bound for `worstCaseEveRateOver` from a pointwise bound over a nonempty set `U`. -/
theorem worstCaseEveRateOver_le_of_forall (sys : SystemParams K) {U : Set (Fin K → ℝ)}
    {p : Fin K → ℝ} {k : Fin K} {b : ℝ} (hU : U.Nonempty)
    (hb : ∀ Δ ∈ U, eveRateAt sys p Δ k ≤ b) :
    worstCaseEveRateOver sys U p k ≤ b := by
  dsimp only [worstCaseEveRateOver]
  refine csSup_le (hU.image _) ?_
  rintro _ ⟨Δ, hΔ, rfl⟩
  exact hb Δ hΔ

/-- Monotonicity comparing `secrecyRateLB` and `secrecyRateOver` from an EVE-rate bound. -/
theorem secrecyRateLB_le_secrecyRateOver_of_le (sys : SystemParams K) {U : Set (Fin K → ℝ)}
    {p : Fin K → ℝ} {k : Fin K} (hle : worstCaseEveRateOver sys U p k ≤ eveRateUB sys p k) :
    secrecyRateLB sys p k ≤ secrecyRateOver sys U p k := by
  dsimp only [secrecyRateLB, secrecyRateOver]
  exact max_le_max_left 0 (sub_le_sub_left hle _)

/-- Equality of `secrecyRate` and `secrecyRateLB` when the worst-case EVE rate equals
`eveRateUB`. -/
theorem secrecyRate_eq_secrecyRateLB_of_eq (sys : SystemParams K) {p : Fin K → ℝ} {k : Fin K}
    (heq : worstCaseEveRateOver sys (uncertaintyBox sys.maxError) p k = eveRateUB sys p k) :
    secrecyRate sys p k = secrecyRateLB sys p k := by
  dsimp only [secrecyRate, secrecyRateOver, secrecyRateLB]
  rw [heq]

/-- When `0 < secrecyRateLB sys p k`, the positive-part clamp is inactive and
`secrecyRateLB sys p k = rcdRate sys p k - eveRateUB sys p k`. -/
theorem secrecyRateLB_eq_of_pos (sys : SystemParams K) {p : Fin K → ℝ} {k : Fin K}
    (hpos : 0 < secrecyRateLB sys p k) :
    secrecyRateLB sys p k = rcdRate sys p k - eveRateUB sys p k := by
  dsimp only [secrecyRateLB] at hpos ⊢
  rcases max_choice (0 : ℝ) (rcdRate sys p k - eveRateUB sys p k) with hmax | hmax
  · linarith
  · exact hmax

/-- Strict positivity of `secrecyRateLB` when `eveRateUB < rcdRate`. -/
theorem secrecyRateLB_pos_of_lt (sys : SystemParams K) {p : Fin K → ℝ} {k : Fin K}
    (hlt : eveRateUB sys p k < rcdRate sys p k) :
    0 < secrecyRateLB sys p k := by
  dsimp only [secrecyRateLB]
  exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_right _ _)

/-- Exact difference `secrecyRateLB = rcdRate - eveRateUB` whenever `eveRateUB ≤ rcdRate`. -/
theorem secrecyRateLB_eq_sub_of_le (sys : SystemParams K) {p : Fin K → ℝ} {k : Fin K}
    (hle : eveRateUB sys p k ≤ rcdRate sys p k) :
    secrecyRateLB sys p k = rcdRate sys p k - eveRateUB sys p k := by
  dsimp only [secrecyRateLB]
  exact max_eq_right (sub_nonneg.mpr hle)

/-- When `eveRateUB = 0` and transmit powers are nonnegative, `secrecyRateLB` equals `rcdRate`. -/
theorem secrecyRateLB_eq_rcdRate_of_eveRateUB_eq_zero (sys : SystemParams K) {p : Fin K → ℝ}
    (hp : ∀ j, 0 ≤ p j) {k : Fin K} (h0 : eveRateUB sys p k = 0) :
    secrecyRateLB sys p k = rcdRate sys p k := by
  dsimp only [secrecyRateLB]
  rw [h0, sub_zero]
  exact max_eq_right (rcdRate_nonneg sys hp k)

/-- `secrecyRateLB` is bounded above by `rcdRate` for nonnegative transmit powers. -/
theorem secrecyRateLB_le_rcdRate (sys : SystemParams K) {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (k : Fin K) : secrecyRateLB sys p k ≤ rcdRate sys p k := by
  dsimp only [secrecyRateLB]
  exact max_le (rcdRate_nonneg sys hp k) (sub_le_self _ (eveRateUB_nonneg sys hp k))

/-- Congruence of `secrecyRateLB` under identical channel and noise parameters. -/
theorem secrecyRateLB_congr {sys₁ sys₂ : SystemParams K} {p : Fin K → ℝ} {k : Fin K}
    (hh : sys₁.pqesGain = sys₂.pqesGain) (hg : sys₁.estEveGain = sys₂.estEveGain)
    (heps : sys₁.maxError = sys₂.maxError) (hnR : sys₁.noiseRcd = sys₂.noiseRcd)
    (hnE : sys₁.noiseEve = sys₂.noiseEve) :
    secrecyRateLB sys₁ p k = secrecyRateLB sys₂ p k := by
  dsimp only [secrecyRateLB, rcdRate, rcdInterfNoise, eveRateUB, eveUBInterfNoise, gPlus, gMinus]
  rw [hh, hg, heps, hnR, hnE]

/-- Total latency `T_k^{\mathrm{Tot}}` for the `k`-th RCD under uncertainty set `U`
(`eq:total_latency`, `main.tex:160`). -/
@[expose]
noncomputable def totalLatencyOver (sys : SystemParams K) (U : Set (Fin K → ℝ))
    (p f α : Fin K → ℝ) (k : Fin K) : ℝ :=
  (1 - α k) * localLatency sys k +
    α k * (transmissionLatency sys (secrecyRateOver sys U p k) k + offloadingLatency sys f k)

/-- Total latency `T_k^{\mathrm{Tot}}` under the full uncertainty box `[-\epsilon, \epsilon]^K`. -/
@[expose]
noncomputable def totalLatency (sys : SystemParams K) (p f α : Fin K → ℝ) (k : Fin K) : ℝ :=
  totalLatencyOver sys (uncertaintyBox sys.maxError) p f α k

/-- Conservative latency upper bound `T_k^{\mathrm{Tot},\mathrm{UB}}`
(`eq:total_latency_upperbound`, `main.tex:219`). -/
@[expose]
noncomputable def totalLatencyUB (sys : SystemParams K) (p f α : Fin K → ℝ) (k : Fin K) : ℝ :=
  (1 - α k) * localLatency sys k +
    α k * (transmissionLatency sys (secrecyRateLB sys p k) k + offloadingLatency sys f k)

/-- When `\alpha_k = 0`, `totalLatencyOver` reduces to `localLatency`. -/
theorem totalLatencyOver_of_zero (sys : SystemParams K) (U : Set (Fin K → ℝ))
    (p f α : Fin K → ℝ) {k : Fin K} (hα : α k = 0) :
    totalLatencyOver sys U p f α k = localLatency sys k := by
  dsimp only [totalLatencyOver]
  rw [hα]
  ring

/-- When `\alpha_k = 1`, `totalLatencyOver` equals transmission plus offloading latency. -/
theorem totalLatencyOver_of_one (sys : SystemParams K) (U : Set (Fin K → ℝ))
    (p f α : Fin K → ℝ) {k : Fin K} (hα : α k = 1) :
    totalLatencyOver sys U p f α k =
      transmissionLatency sys (secrecyRateOver sys U p k) k + offloadingLatency sys f k := by
  dsimp only [totalLatencyOver]
  rw [hα]
  ring

/-- When `\alpha_k = 0`, `totalLatencyUB` reduces to `localLatency`. -/
theorem totalLatencyUB_of_zero (sys : SystemParams K) (p f α : Fin K → ℝ) {k : Fin K}
    (hα : α k = 0) : totalLatencyUB sys p f α k = localLatency sys k := by
  dsimp only [totalLatencyUB]
  rw [hα]
  ring

/-- When `\alpha_k = 1`, `totalLatencyUB` equals conservative transmission plus offloading
latency. -/
theorem totalLatencyUB_of_one (sys : SystemParams K) (p f α : Fin K → ℝ) {k : Fin K}
    (hα : α k = 1) :
    totalLatencyUB sys p f α k =
      transmissionLatency sys (secrecyRateLB sys p k) k + offloadingLatency sys f k := by
  dsimp only [totalLatencyUB]
  rw [hα]
  ring

/-- Equality of `totalLatency` and `totalLatencyUB` when the worst-case secrecy rate equals
`secrecyRateLB`. -/
theorem totalLatency_eq_totalLatencyUB_of_secrecy_eq (sys : SystemParams K)
    (p f α : Fin K → ℝ) {k : Fin K}
    (heq : secrecyRateOver sys (uncertaintyBox sys.maxError) p k = secrecyRateLB sys p k) :
    totalLatency sys p f α k = totalLatencyUB sys p f α k := by
  dsimp only [totalLatency, totalLatencyOver, totalLatencyUB]
  rw [heq]

/-- Congruence of `totalLatencyUB` under identical latency and channel parameters. -/
theorem totalLatencyUB_congr {sys₁ sys₂ : SystemParams K} {p f α : Fin K → ℝ} {k : Fin K}
    (hd : sys₁.dataSize k = sys₂.dataSize k) (hc : sys₁.cyclesPerBit k = sys₂.cyclesPerBit k)
    (hf0 : sys₁.localCap = sys₂.localCap) (hB : sys₁.bandwidth = sys₂.bandwidth)
    (hsr : secrecyRateLB sys₁ p k = secrecyRateLB sys₂ p k) :
    totalLatencyUB sys₁ p f α k = totalLatencyUB sys₂ p f α k := by
  dsimp only [totalLatencyUB]
  rw [localLatency_congr hd hc hf0, transmissionLatency_congr hd hB hsr,
    offloadingLatency_congr_at hd hc rfl]

/-- System-wide total latency `\sum_{k \in \mathcal{K}} T_k^{\mathrm{Tot}}` under per-user
uncertainty sets `U` (`eq:P_obj`, `main.tex:200`). -/
@[expose]
noncomputable def systemLatencyOver (sys : SystemParams K) (U : Fin K → Set (Fin K → ℝ))
    (p f α : Fin K → ℝ) : ℝ :=
  ∑ k, totalLatencyOver sys (U k) p f α k

/-- System-wide total latency under the full uncertainty box `[-\epsilon, \epsilon]^K`. -/
@[expose]
noncomputable def systemLatency (sys : SystemParams K) (p f α : Fin K → ℝ) : ℝ :=
  ∑ k, totalLatency sys p f α k

/-- System-wide conservative latency upper bound
`\sum_{k \in \mathcal{K}} T_k^{\mathrm{Tot},\mathrm{UB}}`. -/
@[expose]
noncomputable def systemLatencyUB (sys : SystemParams K) (p f α : Fin K → ℝ) : ℝ :=
  ∑ k, totalLatencyUB sys p f α k

/-- Partition of `systemLatencyUB` into non-offloading local latency, offloading transmission
latency, and offloading computing latency for any binary mode vector `α`. -/
theorem systemLatencyUB_eq_sum_offloading_add_nonOffloading (sys : SystemParams K)
    (p f : Fin K → ℝ) {α : Fin K → ℝ} (hbin : IsBinary α) :
    systemLatencyUB sys p f α =
      (∑ k ∈ nonOffloadingSet α, localLatency sys k) +
      (∑ k ∈ offloadingSet α, transmissionLatency sys (secrecyRateLB sys p k) k) +
      ∑ k ∈ offloadingSet α, offloadingLatency sys f k := by
  dsimp only [systemLatencyUB]
  rw [← offloadingSet_union_nonOffloadingSet hbin,
    Finset.sum_union (disjoint_offloadingSet_nonOffloadingSet α)]
  have h1 : ∑ k ∈ offloadingSet α, totalLatencyUB sys p f α k =
      ∑ k ∈ offloadingSet α, (transmissionLatency sys (secrecyRateLB sys p k) k +
        offloadingLatency sys f k) :=
    Finset.sum_congr rfl fun k hk ↦ totalLatencyUB_of_one sys p f α (mem_offloadingSet.mp hk)
  have h2 : ∑ k ∈ nonOffloadingSet α, totalLatencyUB sys p f α k =
      ∑ k ∈ nonOffloadingSet α, localLatency sys k :=
    Finset.sum_congr rfl fun k hk ↦
      totalLatencyUB_of_zero sys p f α (mem_nonOffloadingSet.mp hk)
  rw [h1, h2, Finset.sum_add_distrib]
  ring

/-- Feasibility for problem `(P)` (`eq:P_obj`–`eq:P_binary`, `main.tex:199-205`) under per-user
uncertainty sets `U`, including physical nonnegativity of transmit power and strict positivity
of `f_k` and `SR_k` for offloading RCDs so `T_k^{\mathrm{Tra}}` and `T_k^{\mathrm{Off}}` are
well-defined without division by zero. -/
structure IsPFeasibleOver (sys : SystemParams K) (U : Fin K → Set (Fin K → ℝ))
    (p f α : Fin K → ℝ) : Prop where
  /-- Nonnegativity of transmit powers `0 ≤ p_k`. -/
  power_nonneg : ∀ k, 0 ≤ p k
  /-- Maximum transmit power constraint `p_k ≤ p^{\mathrm{Max}}` (`eq:power_constraint`). -/
  power_le_max : ∀ k, p k ≤ sys.maxPower
  /-- PQES computing capacity constraint `\sum_k \alpha_k f_k ≤ f^{\mathrm{Tot}}`
  (`eq:P_comp_cap`). -/
  comp_cap : ∑ k, α k * f k ≤ sys.totalCap
  /-- Binary offloading mode constraint `\alpha_k \in \{0, 1\}` (`eq:P_binary`). -/
  binary : IsBinary α
  /-- Strictly positive PQES allocation for offloading RCDs. -/
  alloc_pos : ∀ k, α k = 1 → 0 < f k
  /-- Strictly positive secrecy rate for offloading RCDs so transmission latency is finite. -/
  secrecy_pos : ∀ k, α k = 1 → 0 < secrecyRateOver sys (U k) p k

/-- Feasibility for problem `(P)` under the full CSI uncertainty box `[-\epsilon, \epsilon]^K`. -/
abbrev IsPFeasible (sys : SystemParams K) (p f α : Fin K → ℝ) : Prop :=
  IsPFeasibleOver sys (fun _ ↦ uncertaintyBox sys.maxError) p f α

/-- Feasibility for the epigraph reformulation `(P.1)` (`eq:P1_obj`–`eq:auxiliary`,
`main.tex:210-214`) under per-user uncertainty sets `U`. -/
structure IsP1FeasibleOver (sys : SystemParams K) (U : Fin K → Set (Fin K → ℝ))
    (p f α tTh : Fin K → ℝ) : Prop where
  /-- Underlying `(P)` constraints (`eq:P_comp_cap`, `eq:power_constraint`, `eq:P_binary`). -/
  base : IsPFeasibleOver sys U p f α
  /-- Epigraph latency constraint `T_k^{\mathrm{Tot}} ≤ t_k^{\mathrm{Th}}` (`eq:auxiliary`). -/
  latency_le : ∀ k, totalLatencyOver sys (U k) p f α k ≤ tTh k

/-- Feasibility for `(P.1)` under the full CSI uncertainty box. -/
abbrev IsP1Feasible (sys : SystemParams K) (p f α tTh : Fin K → ℝ) : Prop :=
  IsP1FeasibleOver sys (fun _ ↦ uncertaintyBox sys.maxError) p f α tTh

/-- Feasibility for the conservative robust reformulation `(P.2)` (`eq:P2_obj`–`eq:P1_auxiliary`,
`main.tex:236-239`). -/
structure IsP2Feasible (sys : SystemParams K) (p f α tTh : Fin K → ℝ) : Prop where
  /-- Nonnegativity of transmit powers `0 ≤ p_k`. -/
  power_nonneg : ∀ k, 0 ≤ p k
  /-- Maximum transmit power constraint `p_k ≤ p^{\mathrm{Max}}` (`eq:power_constraint`). -/
  power_le_max : ∀ k, p k ≤ sys.maxPower
  /-- PQES computing capacity constraint `\sum_k \alpha_k f_k ≤ f^{\mathrm{Tot}}`
  (`eq:P_comp_cap`). -/
  comp_cap : ∑ k, α k * f k ≤ sys.totalCap
  /-- Binary offloading mode constraint `\alpha_k \in \{0, 1\}` (`eq:P_binary`). -/
  binary : IsBinary α
  /-- Strictly positive PQES allocation for offloading RCDs. -/
  alloc_pos : ∀ k, α k = 1 → 0 < f k
  /-- Strictly positive conservative secrecy rate lower bound for offloading RCDs. -/
  secrecyLB_pos : ∀ k, α k = 1 → 0 < secrecyRateLB sys p k
  /-- Conservative epigraph latency constraint `T_k^{\mathrm{Tot},\mathrm{UB}} ≤ t_k^{\mathrm{Th}}`
  (`eq:P1_auxiliary`). -/
  latencyUB_le : ∀ k, totalLatencyUB sys p f α k ≤ tTh k

/-- Every `(P)`-feasible configuration has strictly positive per-user latency
(hence nonnegative). -/
theorem totalLatencyOver_pos_of_feasible {sys : SystemParams K} {U : Fin K → Set (Fin K → ℝ)}
    {p f α : Fin K → ℝ} (h : IsPFeasibleOver sys U p f α) (k : Fin K) :
    0 < totalLatencyOver sys (U k) p f α k := by
  rcases h.binary k with h0 | h1
  · rw [totalLatencyOver_of_zero sys (U k) p f α h0]
    exact localLatency_pos sys k
  · rw [totalLatencyOver_of_one sys (U k) p f α h1]
    exact add_pos (transmissionLatency_pos sys (h.secrecy_pos k h1) k)
      (offloadingLatency_pos sys (h.alloc_pos k h1))

/-- Every `(P)`-feasible configuration has nonnegative system-wide latency. -/
theorem systemLatencyOver_nonneg_of_feasible {sys : SystemParams K} {U : Fin K → Set (Fin K → ℝ)}
    {p f α : Fin K → ℝ} (h : IsPFeasibleOver sys U p f α) :
    0 ≤ systemLatencyOver sys U p f α :=
  Finset.sum_nonneg fun k _ ↦ le_of_lt (totalLatencyOver_pos_of_feasible h k)

/-- Every `(P.2)`-feasible configuration has strictly positive conservative per-user latency. -/
theorem totalLatencyUB_pos_of_feasible {sys : SystemParams K} {p f α tTh : Fin K → ℝ}
    (h : IsP2Feasible sys p f α tTh) (k : Fin K) :
    0 < totalLatencyUB sys p f α k := by
  rcases h.binary k with h0 | h1
  · rw [totalLatencyUB_of_zero sys p f α h0]
    exact localLatency_pos sys k
  · rw [totalLatencyUB_of_one sys p f α h1]
    exact add_pos (transmissionLatency_pos sys (h.secrecyLB_pos k h1) k)
      (offloadingLatency_pos sys (h.alloc_pos k h1))

/-- Every `(P.2)`-feasible configuration has nonnegative objective `\sum_k t_k^{\mathrm{Th}}`. -/
theorem sum_tTh_nonneg_of_p2Feasible {sys : SystemParams K} {p f α tTh : Fin K → ℝ}
    (h : IsP2Feasible sys p f α tTh) : 0 ≤ ∑ k, tTh k :=
  Finset.sum_nonneg fun k _ ↦
    le_trans (le_of_lt (totalLatencyUB_pos_of_feasible h k)) (h.latencyUB_le k)

/-- Every `(P.1)`-feasible configuration has nonnegative objective `\sum_k t_k^{\mathrm{Th}}`. -/
theorem sum_tTh_nonneg_of_p1Feasible {sys : SystemParams K} {U : Fin K → Set (Fin K → ℝ)}
    {p f α tTh : Fin K → ℝ} (h : IsP1FeasibleOver sys U p f α tTh) : 0 ≤ ∑ k, tTh k :=
  Finset.sum_nonneg fun k _ ↦
    le_trans (le_of_lt (totalLatencyOver_pos_of_feasible h.base k)) (h.latency_le k)

/-- Full local computing (`\alpha = 0`, `p = 0`) is always feasible for `(P)`. -/
theorem fullLocal_pFeasibleOver (sys : SystemParams K) (U : Fin K → Set (Fin K → ℝ))
    (f : Fin K → ℝ) : IsPFeasibleOver sys U 0 f 0 where
  power_nonneg _ := le_rfl
  power_le_max _ := le_of_lt sys.maxPower_pos
  comp_cap := by simp [le_of_lt sys.totalCap_pos]
  binary _ := Or.inl rfl
  alloc_pos _ h := by norm_num at h
  secrecy_pos _ h := by norm_num at h

/-- Full local computing is always feasible for `(P.2)`. -/
theorem fullLocal_p2Feasible (sys : SystemParams K) (f : Fin K → ℝ) :
    IsP2Feasible sys 0 f 0 (localLatency sys) where
  power_nonneg _ := le_rfl
  power_le_max _ := le_of_lt sys.maxPower_pos
  comp_cap := by simp [le_of_lt sys.totalCap_pos]
  binary _ := Or.inl rfl
  alloc_pos _ h := by norm_num at h
  secrecyLB_pos _ h := by norm_num at h
  latencyUB_le k := by rw [totalLatencyUB_of_zero sys 0 f 0 rfl]

/-- Optimal objective value of problem `(P)` under uncertainty sets `U`. -/
@[expose]
noncomputable def optValPOver (sys : SystemParams K) (U : Fin K → Set (Fin K → ℝ)) : ℝ :=
  sInf {v : ℝ | ∃ p f α, IsPFeasibleOver sys U p f α ∧ v = systemLatencyOver sys U p f α}

/-- Optimal objective value of problem `(P)` under the full CSI uncertainty box. -/
noncomputable abbrev optValP (sys : SystemParams K) : ℝ :=
  optValPOver sys (fun _ ↦ uncertaintyBox sys.maxError)

/-- Optimal objective value of problem `(P.1)` under uncertainty sets `U`. -/
@[expose]
noncomputable def optValP1Over (sys : SystemParams K) (U : Fin K → Set (Fin K → ℝ)) : ℝ :=
  sInf {v : ℝ | ∃ p f α tTh, IsP1FeasibleOver sys U p f α tTh ∧ v = ∑ k, tTh k}

/-- Optimal objective value of problem `(P.1)` under the full CSI uncertainty box. -/
noncomputable abbrev optValP1 (sys : SystemParams K) : ℝ :=
  optValP1Over sys (fun _ ↦ uncertaintyBox sys.maxError)

/-- Optimal objective value of the conservative reformulation `(P.2)`. -/
@[expose]
noncomputable def optValP2 (sys : SystemParams K) : ℝ :=
  sInf {v : ℝ | ∃ p f α tTh, IsP2Feasible sys p f α tTh ∧ v = ∑ k, tTh k}

/-- The objective value set of `(P)` is nonempty and bounded below by `0`. -/
theorem pObjSet_nonempty_bddBelow (sys : SystemParams K) (U : Fin K → Set (Fin K → ℝ)) :
    {v : ℝ | ∃ p f α, IsPFeasibleOver sys U p f α ∧
      v = systemLatencyOver sys U p f α}.Nonempty ∧
    BddBelow {v : ℝ | ∃ p f α, IsPFeasibleOver sys U p f α ∧
      v = systemLatencyOver sys U p f α} := by
  refine ⟨⟨systemLatencyOver sys U 0 0 0, 0, 0, 0, fullLocal_pFeasibleOver sys U 0, rfl⟩,
    ⟨0, ?_⟩⟩
  rintro v ⟨p, f, α, hfeas, rfl⟩
  exact systemLatencyOver_nonneg_of_feasible hfeas

/-- The objective value set of `(P.1)` is nonempty and bounded below by `0`. -/
theorem p1ObjSet_nonempty_bddBelow (sys : SystemParams K) (U : Fin K → Set (Fin K → ℝ)) :
    {v : ℝ | ∃ p f α tTh, IsP1FeasibleOver sys U p f α tTh ∧ v = ∑ k, tTh k}.Nonempty ∧
    BddBelow {v : ℝ | ∃ p f α tTh, IsP1FeasibleOver sys U p f α tTh ∧ v = ∑ k, tTh k} := by
  refine ⟨⟨∑ k, localLatency sys k, 0, 0, 0, localLatency sys,
    ⟨fullLocal_pFeasibleOver sys U 0, fun k ↦ by
      rw [totalLatencyOver_of_zero sys (U k) 0 0 0 rfl]⟩, rfl⟩, ⟨0, ?_⟩⟩
  rintro v ⟨p, f, α, tTh, hfeas, rfl⟩
  exact sum_tTh_nonneg_of_p1Feasible hfeas

/-- The objective value set of `(P.2)` is nonempty and bounded below by `0`. -/
theorem p2ObjSet_nonempty_bddBelow (sys : SystemParams K) :
    {v : ℝ | ∃ p f α tTh, IsP2Feasible sys p f α tTh ∧ v = ∑ k, tTh k}.Nonempty ∧
    BddBelow {v : ℝ | ∃ p f α tTh, IsP2Feasible sys p f α tTh ∧ v = ∑ k, tTh k} := by
  refine ⟨⟨∑ k, localLatency sys k, 0, 0, 0, localLatency sys,
    fullLocal_p2Feasible sys 0, rfl⟩, ⟨0, ?_⟩⟩
  rintro v ⟨p, f, α, tTh, hfeas, rfl⟩
  exact sum_tTh_nonneg_of_p2Feasible hfeas

/-- `optValPOver` is nonnegative. -/
theorem optValPOver_nonneg (sys : SystemParams K) (U : Fin K → Set (Fin K → ℝ)) :
    0 ≤ optValPOver sys U := by
  refine le_csInf (pObjSet_nonempty_bddBelow sys U).1 ?_
  rintro v ⟨p, f, α, hfeas, rfl⟩
  exact systemLatencyOver_nonneg_of_feasible hfeas

/-- `optValP2` is nonnegative. -/
theorem optValP2_nonneg (sys : SystemParams K) : 0 ≤ optValP2 sys := by
  refine le_csInf (p2ObjSet_nonempty_bddBelow sys).1 ?_
  rintro v ⟨p, f, α, tTh, hfeas, rfl⟩
  exact sum_tTh_nonneg_of_p2Feasible hfeas

/-- Equality of `optValP1` and `optValP2` whenever `(P.1)` and `(P.2)` have identical feasible
sets. -/
theorem optValP1_eq_optValP2_of_iff (sys : SystemParams K)
    (hiff : ∀ p f α tTh, IsP2Feasible sys p f α tTh ↔ IsP1Feasible sys p f α tTh) :
    optValP1 sys = optValP2 sys := by
  dsimp only [optValP1, optValP1Over, optValP2]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, f, α, tTh, h, rfl⟩
    exact ⟨p, f, α, tTh, (hiff p f α tTh).mpr h, rfl⟩
  · rintro ⟨p, f, α, tTh, h, rfl⟩
    exact ⟨p, f, α, tTh, (hiff p f α tTh).mp h, rfl⟩

end Papers.arxiv_2504_09437
