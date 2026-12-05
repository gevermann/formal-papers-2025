module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Negar Neda, Austin Ebel,
   Nandan Kumar Jha, Brandon Reagen, "Network and Compiler Optimizations for Efficient Linear
   Algebra Kernels in Private Transformer Inference", arXiv:2512.11135,
   https://arxiv.org/abs/2512.11135. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer-Operation Roofline Model for FHE Primitives

Formalizes Section 5 (`main.tex:416-450`, Figure 6) of Garimella, Neda, Ebel, Jha, and Reagen,
*Network and Compiler Optimizations for Efficient Linear Algebra Kernels in Private Transformer
Inference* (`arXiv:2512.11135`):

- **Hardware roofline ceiling (`RooflineHardware`, `peakComputeGOPS`, `ridgePoint`,
  `attainablePerf`)**: peak compute as core frequency times active cores (`main.tex:445`), ridge
  point `I_ridge = P_peak / B_peak`, and attainable ceiling `min (B_peak * I) P_peak`
  (`main.tex:437-439`).
- **Memory-bound vs. compute-bound regimes**: proves exact characterization of the sloped
  memory-bound region (`attainablePerf_of_memoryBound`), invariance of the memory-bound ceiling
  under compute scaling (`memoryBound_invariant_under_compute_scaling`), direct compute-scaling
  benefit in the compute-bound region (`computeBound_benefits_from_compute`), and the latency
  lower bound (`measuredPerf_le_attainablePerf`, `latency_ge_roofline_bound`).
- **RNS ciphertext addition intensity (`rnsAdd_arithmeticIntensity`)**: proves that limb-parallel
  modular additions across `2 * (ℓ + 1) * N` 64-bit coefficients have arithmetic intensity
  `opsPerCoeff / 24` ops/byte (`main.tex:445`).
- **Paper hardware configuration (`openfhe_setup_memory_bound`)**: verifies that on the paper's
  `48`-core `2.4 GHz` configuration (`P_peak = 115.2 GOPS/s`, `main.tex:441, 445`), arithmetic
  intensity `0.1` ops/byte (`main.tex:133, 153`) lies strictly inside the memory-bound regime for
  every DRAM bandwidth `B < 1152 GB/s`.
-/

public section

namespace Papers.arxiv_2512_11135

/-! ### Section 5.1–5.2: Integer-Operation Roofline Hardware Model -/

/-- Processor parameters for the integer-operation FHE roofline model (`main.tex:437-445`):
core frequency (GHz), active core count, and peak DRAM bandwidth (GB/s). -/
@[ext] structure RooflineHardware where
  /-- Maximum core clock frequency in GHz (e.g. `2.4` in `main.tex:441`). -/
  coreFreqGHz : ℝ
  /-- Number of active CPU cores (e.g. `48` in `main.tex:441`). -/
  activeCores : ℝ
  /-- Peak DRAM memory bandwidth in GB/s (`main.tex:437, 439`). -/
  peakBandwidthGBs : ℝ
  /-- Core frequency is strictly positive. -/
  hFreq : 0 < coreFreqGHz
  /-- Active core count is strictly positive. -/
  hCores : 0 < activeCores
  /-- Peak DRAM bandwidth is strictly positive. -/
  hBW : 0 < peakBandwidthGBs

/-- Peak attainable integer-operation throughput in GOPS/s, calculated as the product of CPU
frequency and active core count (`main.tex:445`). -/
@[expose] def peakComputeGOPS (hw : RooflineHardware) : ℝ :=
  hw.coreFreqGHz * hw.activeCores

/-- Arithmetic intensity (64-bit integer operations per byte of DRAM traffic,
`main.tex:437, 441`). -/
@[expose] noncomputable def arithmeticIntensity (intOps dramBytes : ℝ) : ℝ :=
  intOps / dramBytes

/-- Measured performance in GOPS/s (`intOps / latencySec`, `main.tex:445`). -/
@[expose] noncomputable def measuredPerf (intOps latencySec : ℝ) : ℝ :=
  intOps / latencySec

/-- Ridge point (elbow) arithmetic intensity `P_peak / B_peak` separating the memory-bound and
compute-bound regions (`main.tex:439`). -/
@[expose] noncomputable def ridgePoint (hw : RooflineHardware) : ℝ :=
  peakComputeGOPS hw / hw.peakBandwidthGBs

/-- Roofline attainable performance ceiling `min (B_peak * I) P_peak` (`main.tex:439`). -/
@[expose] def attainablePerf (hw : RooflineHardware) (intensity : ℝ) : ℝ :=
  min (hw.peakBandwidthGBs * intensity) (peakComputeGOPS hw)

/-- Predicate characterizing the memory-bound region `I ≤ I_ridge` (`main.tex:439`). -/
@[expose] def IsMemoryBound (hw : RooflineHardware) (intensity : ℝ) : Prop :=
  intensity ≤ ridgePoint hw

/-- Predicate characterizing the compute-bound region `I_ridge ≤ I` (`main.tex:439`). -/
@[expose] def IsComputeBound (hw : RooflineHardware) (intensity : ℝ) : Prop :=
  ridgePoint hw ≤ intensity

/-- Peak compute throughput is strictly positive. -/
theorem peakComputeGOPS_pos (hw : RooflineHardware) : 0 < peakComputeGOPS hw :=
  mul_pos hw.hFreq hw.hCores

/-- The ridge point is strictly positive. -/
theorem ridgePoint_pos (hw : RooflineHardware) : 0 < ridgePoint hw :=
  div_pos (peakComputeGOPS_pos hw) hw.hBW

/-- In the memory-bound region (`I ≤ I_ridge`), attainable performance equals the sloped
bandwidth line `B_peak * I` (`main.tex:439`). -/
theorem attainablePerf_of_memoryBound (hw : RooflineHardware) {I : ℝ}
    (hmem : IsMemoryBound hw I) :
    attainablePerf hw I = hw.peakBandwidthGBs * I := by
  unfold attainablePerf IsMemoryBound ridgePoint at *
  have hle : hw.peakBandwidthGBs * I ≤ peakComputeGOPS hw := by
    have hmul := mul_le_mul_of_nonneg_left hmem (le_of_lt hw.hBW)
    rwa [mul_div_cancel₀ _ (ne_of_gt hw.hBW)] at hmul
  exact min_eq_left hle

/-- In the compute-bound region (`I_ridge ≤ I`), attainable performance saturates at the
horizontal peak compute ceiling `P_peak` (`main.tex:439`). -/
theorem attainablePerf_of_computeBound (hw : RooflineHardware) {I : ℝ}
    (hcomp : IsComputeBound hw I) :
    attainablePerf hw I = peakComputeGOPS hw := by
  unfold attainablePerf IsComputeBound ridgePoint at *
  have hge : peakComputeGOPS hw ≤ hw.peakBandwidthGBs * I := by
    have hmul := mul_le_mul_of_nonneg_left hcomp (le_of_lt hw.hBW)
    rwa [mul_div_cancel₀ _ (ne_of_gt hw.hBW)] at hmul
  exact min_eq_right hge

/-- At the ridge point (elbow), the bandwidth ceiling meets peak compute throughput
(`main.tex:439`). -/
theorem attainablePerf_at_ridgePoint (hw : RooflineHardware) :
    attainablePerf hw (ridgePoint hw) = peakComputeGOPS hw ∧
      hw.peakBandwidthGBs * ridgePoint hw = peakComputeGOPS hw := by
  have hmul : hw.peakBandwidthGBs * ridgePoint hw = peakComputeGOPS hw := by
    unfold ridgePoint
    exact mul_div_cancel₀ _ (ne_of_gt hw.hBW)
  refine ⟨?_, hmul⟩
  unfold attainablePerf
  rw [hmul, min_self]

/-- Attainable performance is monotone in arithmetic intensity. -/
theorem attainablePerf_mono (hw : RooflineHardware) {I₁ I₂ : ℝ} (h : I₁ ≤ I₂) :
    attainablePerf hw I₁ ≤ attainablePerf hw I₂ := by
  unfold attainablePerf
  exact min_le_min_right _ (mul_le_mul_of_nonneg_left h (le_of_lt hw.hBW))

/-- Strictly increasing arithmetic intensity strictly increases attainable performance throughout
the memory-bound region. -/
theorem attainablePerf_strictMono_memoryBound (hw : RooflineHardware) {I₁ I₂ : ℝ}
    (hlt : I₁ < I₂) (hmem : IsMemoryBound hw I₂) :
    attainablePerf hw I₁ < attainablePerf hw I₂ := by
  rw [attainablePerf_of_memoryBound hw (le_trans (le_of_lt hlt) hmem),
    attainablePerf_of_memoryBound hw hmem]
  exact mul_lt_mul_of_pos_left hlt hw.hBW

/-- Compute-scaling invariance in the memory-bound regime (`main.tex:437`): increasing peak
compute without increasing DRAM bandwidth yields zero increase in attainable performance for any
memory-bound kernel. -/
theorem memoryBound_invariant_under_compute_scaling (hw hw' : RooflineHardware)
    (hBW : hw'.peakBandwidthGBs = hw.peakBandwidthGBs)
    (hComp : peakComputeGOPS hw ≤ peakComputeGOPS hw')
    {I : ℝ} (hmem : IsMemoryBound hw I) :
    attainablePerf hw' I = attainablePerf hw I := by
  have hmem' : IsMemoryBound hw' I := by
    unfold IsMemoryBound ridgePoint at *
    rw [hBW]
    exact le_trans hmem (div_le_div_of_nonneg_right hComp (le_of_lt hw.hBW))
  rw [attainablePerf_of_memoryBound hw' hmem', attainablePerf_of_memoryBound hw hmem, hBW]

/-- Compute-scaling benefit in the compute-bound regime (`main.tex:437`): for any kernel that
remains compute-bound on an upgraded processor, strictly higher peak compute yields strictly
higher attainable performance. -/
theorem computeBound_benefits_from_compute (hw hw' : RooflineHardware)
    (hBW : hw'.peakBandwidthGBs = hw.peakBandwidthGBs)
    (hComp : peakComputeGOPS hw < peakComputeGOPS hw')
    {I : ℝ} (hcomp' : IsComputeBound hw' I) :
    attainablePerf hw I < attainablePerf hw' I := by
  have hcomp : IsComputeBound hw I := by
    unfold IsComputeBound ridgePoint at *
    rw [hBW] at hcomp'
    exact le_trans (div_le_div_of_nonneg_right (le_of_lt hComp) (le_of_lt hw.hBW)) hcomp'
  rw [attainablePerf_of_computeBound hw hcomp, attainablePerf_of_computeBound hw' hcomp']
  exact hComp

/-- Roofline upper bound on measured performance (`main.tex:439, 445`): any execution with
nonnegative work `W ≥ 0`, positive DRAM traffic `D > 0`, and positive latency `T > 0` obeying
the hardware compute bound `W / T ≤ P_peak` and bandwidth bound `D / T ≤ B_peak` satisfies
`W / T ≤ attainablePerf hw (W / D)`. -/
theorem measuredPerf_le_attainablePerf (hw : RooflineHardware) {W D T : ℝ}
    (hW : 0 ≤ W) (hD : 0 < D) (hT : 0 < T)
    (hP : measuredPerf W T ≤ peakComputeGOPS hw)
    (hB : D / T ≤ hw.peakBandwidthGBs) :
    measuredPerf W T ≤ attainablePerf hw (arithmeticIntensity W D) := by
  unfold attainablePerf measuredPerf arithmeticIntensity at *
  refine le_min ?_ hP
  have hDne : D ≠ 0 := ne_of_gt hD
  have hTne : T ≠ 0 := ne_of_gt hT
  have hmul : W / T = (D / T) * (W / D) := by field_simp [hDne, hTne]
  rw [hmul]
  exact mul_le_mul_of_nonneg_right hB (div_nonneg hW (le_of_lt hD))

/-- Equivalent roofline lower bound on kernel latency (`main.tex:439`):
`T ≥ max (W / P_peak) (D / B_peak)`. -/
theorem latency_ge_roofline_bound (hw : RooflineHardware) {W D T : ℝ}
    (hT : 0 < T)
    (hP : measuredPerf W T ≤ peakComputeGOPS hw)
    (hB : D / T ≤ hw.peakBandwidthGBs) :
    max (W / peakComputeGOPS hw) (D / hw.peakBandwidthGBs) ≤ T := by
  unfold measuredPerf at hP
  refine max_le ?_ ?_
  · rw [div_le_iff₀ (peakComputeGOPS_pos hw)]
    have h1 : W ≤ peakComputeGOPS hw * T := (div_le_iff₀ hT).mp hP
    linarith
  · rw [div_le_iff₀ hw.hBW]
    have h2 : D ≤ hw.peakBandwidthGBs * T := (div_le_iff₀ hT).mp hB
    linarith

/-! ### Section 5.3: RNS Limb Arithmetic Intensity and OpenFHE Configuration Witness -/

/-- Number of 64-bit limb words stored in one CKKS ciphertext at multiplicative level `ℓ`
(`ℓ + 1` limbs, `2` polynomials of degree `N`, `main.tex:173, 200, 445`). -/
@[expose] def rnsCiphertextWords (ℓ N : ℕ) : ℕ :=
  2 * (ℓ + 1) * N

/-- Minimum DRAM traffic (bytes) for ciphertext-ciphertext addition streaming 2 input ciphertexts
and writing 1 output ciphertext with 8-byte (64-bit) coefficients (`main.tex:441, 445`). -/
@[expose] def rnsAddDramBytes (ℓ N : ℕ) : ℕ :=
  3 * 8 * rnsCiphertextWords ℓ N

/-- Total 64-bit integer operations for ciphertext-ciphertext addition performing `opsPerCoeff`
integer operations per modular coefficient addition (`main.tex:441, 445`). -/
@[expose] def rnsAddIntOps (opsPerCoeff ℓ N : ℕ) : ℕ :=
  opsPerCoeff * rnsCiphertextWords ℓ N

/-- Ideal streaming arithmetic intensity of RNS ciphertext-ciphertext addition (`main.tex:445`):
for every multiplicative level `ℓ` and ring degree `N > 0`, the ratio of integer ops to minimum
DRAM traffic equals `opsPerCoeff / 24` ops/byte. -/
theorem rnsAdd_arithmeticIntensity (opsPerCoeff ℓ : ℕ) {N : ℕ} (hN : 0 < N) :
    arithmeticIntensity (rnsAddIntOps opsPerCoeff ℓ N : ℝ) (rnsAddDramBytes ℓ N : ℝ) =
      (opsPerCoeff : ℝ) / 24 := by
  unfold arithmeticIntensity rnsAddIntOps rnsAddDramBytes rnsCiphertextWords
  have hwords : (2 * ((ℓ : ℝ) + 1) * (N : ℝ)) ≠ 0 := by positivity
  push_cast
  field_simp [hwords]

/-- Paper's OpenFHE roofline configuration (`main.tex:133, 153, 441, 445`): on `48` cores at
`2.4 GHz`, peak compute is `115.2 GOPS/s`, and any FHE primitive with arithmetic intensity
`0.1` ops/byte is strictly memory-bound for every DRAM bandwidth `B < 1152 GB/s`. -/
theorem openfhe_setup_memory_bound {B : ℝ} (hBpos : 0 < B) (hBlt : B < 1152) :
    let hw : RooflineHardware :=
      { coreFreqGHz := 2.4
        activeCores := 48
        peakBandwidthGBs := B
        hFreq := by norm_num
        hCores := by norm_num
        hBW := hBpos }
    peakComputeGOPS hw = 115.2 ∧
      (0.1 : ℝ) < ridgePoint hw ∧
      IsMemoryBound hw 0.1 ∧
      attainablePerf hw 0.1 = 0.1 * B := by
  intro hw
  have hpeak : peakComputeGOPS hw = 115.2 := by
    unfold peakComputeGOPS
    dsimp [hw]
    norm_num
  have hridge : (0.1 : ℝ) < ridgePoint hw := by
    unfold ridgePoint
    rw [hpeak]
    dsimp [hw]
    rw [lt_div_iff₀ hBpos]
    linarith
  refine ⟨hpeak, hridge, le_of_lt hridge, ?_⟩
  rw [attainablePerf_of_memoryBound hw (le_of_lt hridge)]
  dsimp [hw]
  ring

/-- Non-degenerate concrete witness of `openfhe_setup_memory_bound` at `B = 100 GB/s`:
`ridgePoint = 1.152`, `attainablePerf 0.1 = 10 GOPS/s < 115.2 GOPS/s`. -/
theorem roofline_nonvacuity_witness :
    ∃ hw : RooflineHardware,
      peakComputeGOPS hw = 115.2 ∧
      ridgePoint hw = 1.152 ∧
      IsMemoryBound hw 0.1 ∧
      attainablePerf hw 0.1 = 10 ∧
      attainablePerf hw 0.1 < peakComputeGOPS hw := by
  let hw : RooflineHardware :=
    { coreFreqGHz := 2.4
      activeCores := 48
      peakBandwidthGBs := 100
      hFreq := by norm_num
      hCores := by norm_num
      hBW := by norm_num }
  have h := openfhe_setup_memory_bound (B := 100) (by norm_num) (by norm_num)
  refine ⟨hw, h.1, ?_, h.2.2.1, ?_, ?_⟩
  · unfold ridgePoint
    rw [h.1]
    dsimp [hw]
    norm_num
  · rw [h.2.2.2]
    norm_num
  · rw [h.2.2.2, h.1]
    norm_num

end Papers.arxiv_2512_11135
