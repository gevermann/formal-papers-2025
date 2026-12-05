module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15025.LOCCCircuit

/-!
# Deferred-Measurement Unitary Dilation for LOCC Circuits (`arXiv:2504.15025`)

This module proves that the polynomial-size unitary circuit `C.deferredGates` constructed from an
`LOCCCircuit` implements `C.apply ρ` identically upon tracing out the ancilla, trash,
communication, and measurement-record registers (`LOCCCircuit.deferred_partialTrace_eq_apply`).
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

section LOCCDeferred

private theorem mul_cnotCopy_apply {N : ℕ} (src dst k : ℕ) (hdisj : src + k ≤ dst)
    (hN : dst + k ≤ N) (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool) :
    ((Circuit.matrix (Circuit.ofCodes N (cnotCopy src dst k))).1 * M) y x =
      M (xorBlock src dst k hdisj hN y) x := by
  rw [Matrix.mul_apply]
  simp_rw [matrix_ofCodes_cnotCopy_apply src dst k hdisj hN]
  rw [Finset.sum_eq_single (xorBlock src dst k hdisj hN y)]
  · rw [xorBlock_involutive]; simp
  · intro z _ hne
    have : y ≠ xorBlock src dst k hdisj hN z := fun h =>
      hne (by rw [h, xorBlock_involutive])
    simp [this]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem mul_mapWires_apply {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool) :
    ((Circuit.matrix (C.mapWires e)).1 * M) y x =
      ∑ w : Fin m → Bool, (Circuit.matrix C).1 (y ∘ e) w * M (glue e w y) x := by
  rw [Matrix.mul_apply]
  have hterm : ∀ z : Fin N → Bool,
      (Circuit.matrix (C.mapWires e)).1 y z * M z x =
        if AgreeOff e z y then (Circuit.matrix C).1 (y ∘ e) (z ∘ e) * M z x else 0 := by
    intro z
    rw [Circuit.matrix_mapWires]
    by_cases h : AgreeOff e z y
    · simp [h, h.symm]
    · have h' : ¬AgreeOff e y z := fun h1 => h h1.symm
      simp [h, h']
  simp_rw [hterm]
  rw [sum_agreeOff e y fun z => (Circuit.matrix C).1 (y ∘ e) (z ∘ e) * M z x]
  refine Finset.sum_congr rfl fun w _ => by rw [glue_comp]

/-- Entry-level deferred-measurement invariant: after `r` rounds of `C.deferredPrefix`, the
transition amplitude from an ancilla-zero initial state `x₀` to `y` vanishes unless `C` holds
the latest Bob message `lastCommBit r t` and all future environment wires `E_{≥ r}` are `0`, in
which case it factors as `transcriptKrausA r t * transcriptKrausB r t`. -/
private theorem LOCCCircuit.matrix_deferredPrefix_apply {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) (r : ℕ) (hr : r ≤ C.rounds)
    (y x₀ : Fin C.deferredWidth → Bool)
    (hx₀ : ∀ w : Fin C.deferredWidth, nA + nB ≤ w → x₀ w = false) :
    (Circuit.matrix (Circuit.ofCodes C.deferredWidth (C.deferredPrefix r hr)) : Matrix _ _ ℂ) y x₀ =
      if C.extractComm y = lastCommBit r (C.extractTranscript r hr y) ∧
          (∀ w : Fin C.deferredWidth,
            nA + nB + C.tA + C.tB + C.c + 2 * r * C.c ≤ w → y w = false)
      then
        C.transcriptKrausA r hr (C.extractTranscript r hr y) (C.extractAA y)
            (bitAppend (fun i : Fin nA => x₀ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
              (fun _ => false)) *
          C.transcriptKrausB r hr (C.extractTranscript r hr y) (C.extractBB y)
            (bitAppend (fun i : Fin nB => x₀ ⟨nA + i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
              (fun _ => false))
      else 0 := by
  let baseC := nA + nB + C.tA + C.tB
  let baseE := baseC + C.c
  have hAA_x0 : C.extractAA x₀ =
      bitAppend (fun i : Fin nA => x₀ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
        (fun _ => false) := by
    funext j
    simp only [LOCCCircuit.extractAA_apply, LOCCCircuit.aliceEmb_apply, LOCCCircuit.aliceWireFn_eq,
      bitAppend_apply]
    split_ifs with h1 h2
    · rfl
    · exact hx₀ _ (by dsimp; omega)
    · exact absurd j.2 h2
  have hBB_x0 : C.extractBB x₀ =
      bitAppend (fun i : Fin nB => x₀ ⟨nA + i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
        (fun _ => false) := by
    funext j
    simp only [LOCCCircuit.extractBB_apply, LOCCCircuit.bobEmb_apply, LOCCCircuit.bobWireFn_eq,
      bitAppend_apply]
    split_ifs with h1 h2
    · rfl
    · exact hx₀ _ (by dsimp; omega)
    · exact absurd j.2 h2
  have hcompA : ∀ (z : Fin C.deferredWidth → Bool),
      z ∘ C.aliceEmb = bitAppend (C.extractAA z) (C.extractComm z) := by
    intro z; funext j
    simp only [Function.comp_apply, bitAppend_apply, LOCCCircuit.extractAA_apply,
      LOCCCircuit.extractComm_apply, LOCCCircuit.aliceEmb_apply, LOCCCircuit.aliceWireFn_eq]
    by_cases h1 : (j : ℕ) < nA
    · have h2 : (j : ℕ) < nA + C.tA := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
    · by_cases h2 : (j : ℕ) < nA + C.tA
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  have hcompB : ∀ (z : Fin C.deferredWidth → Bool),
      z ∘ C.bobEmb = bitAppend (C.extractBB z) (C.extractComm z) := by
    intro z; funext j
    simp only [Function.comp_apply, bitAppend_apply, LOCCCircuit.extractBB_apply,
      LOCCCircuit.extractComm_apply, LOCCCircuit.bobEmb_apply, LOCCCircuit.bobWireFn_eq]
    by_cases h1 : (j : ℕ) < nB
    · have h2 : (j : ℕ) < nB + C.tB := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
    · by_cases h2 : (j : ℕ) < nB + C.tB
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  induction r generalizing y with
  | zero =>
    simp only [LOCCCircuit.deferredPrefix_zero, Circuit.ofCodes_nil, Circuit.matrix_nil,
      OneMemClass.coe_one, Matrix.one_apply, LOCCCircuit.transcriptKrausA_zero,
      LOCCCircuit.transcriptKrausB_zero, lastCommBit_zero, Nat.mul_zero, Nat.zero_mul, add_zero]
    rw [← hAA_x0, ← hBB_x0]
    by_cases hyx : y = x₀
    · subst hyx
      have hcomm : C.extractComm y = fun _ => false :=
        funext fun j => hx₀ _ (by dsimp; omega)
      have henv : ∀ w : Fin C.deferredWidth, nA + nB + C.tA + C.tB + C.c ≤ w → y w = false :=
        fun w hw => hx₀ w (by omega)
      have hboth : C.extractComm y = (fun _ => false) ∧
          ∀ w : Fin C.deferredWidth, nA + nB + C.tA + C.tB + C.c ≤ w → y w = false :=
        ⟨hcomm, henv⟩
      rw [ite_eq_left rfl, ite_eq_left hboth]
      simp
    · rw [ite_eq_right hyx]
      by_cases hcond : C.extractComm y = (fun _ => false) ∧
          ∀ w : Fin C.deferredWidth, nA + nB + C.tA + C.tB + C.c ≤ w → y w = false
      · rw [ite_eq_left hcond]
        by_cases hAB : C.extractAA y = C.extractAA x₀ ∧ C.extractBB y = C.extractBB x₀
        · exfalso; apply hyx; funext w
          by_cases h1 : (w : ℕ) < nA
          · have hA := congrFun hAB.1 ⟨w, by omega⟩
            simpa [LOCCCircuit.extractAA_apply, LOCCCircuit.aliceEmb_apply,
              LOCCCircuit.aliceWireFn_eq, h1] using hA
          · by_cases h2 : (w : ℕ) < nA + nB
            · have hB := congrFun hAB.2 ⟨w - nA, by omega⟩
              have hlt : (w : ℕ) - nA < nB := by omega
              have hidx : (⟨nA + ((w : ℕ) - nA), by have := C.deferredWidth_eq; omega⟩ :
                  Fin C.deferredWidth) = w := Fin.ext (by dsimp; omega)
              simpa [LOCCCircuit.extractBB_apply, LOCCCircuit.bobEmb_apply,
                LOCCCircuit.bobWireFn_eq, hlt, hidx] using hB
            · by_cases h3 : (w : ℕ) < nA + nB + C.tA
              · have hA := congrFun hAB.1 ⟨w - nB, by omega⟩
                have hn1 : ¬((w : ℕ) - nB < nA) := by omega
                have hlt : (w : ℕ) - nB < nA + C.tA := by omega
                have hidx : (⟨nB + ((w : ℕ) - nB), by have := C.deferredWidth_eq; omega⟩ :
                    Fin C.deferredWidth) = w := Fin.ext (by dsimp; omega)
                simpa [LOCCCircuit.extractAA_apply, LOCCCircuit.aliceEmb_apply,
                  LOCCCircuit.aliceWireFn_eq, hn1, hlt, hidx] using hA
              · by_cases h4 : (w : ℕ) < baseC
                · have hB := congrFun hAB.2 ⟨w - (nA + C.tA), by dsimp [baseC] at h4; omega⟩
                  have hn1 : ¬((w : ℕ) - (nA + C.tA) < nB) := by omega
                  have hlt : (w : ℕ) - (nA + C.tA) < nB + C.tB := by dsimp [baseC] at h4; omega
                  have hidx : (⟨nA + C.tA + ((w : ℕ) - (nA + C.tA)),
                      by have := C.deferredWidth_eq; omega⟩ : Fin C.deferredWidth) = w :=
                    Fin.ext (by dsimp; omega)
                  simpa [LOCCCircuit.extractBB_apply, LOCCCircuit.bobEmb_apply,
                    LOCCCircuit.bobWireFn_eq, hn1, hlt, hidx] using hB
                · by_cases h5 : (w : ℕ) < baseE
                  · have hC := congrFun hcond.1
                      ⟨w - baseC, by dsimp [baseE, baseC] at h4 h5 ⊢; omega⟩
                    have hidx : (⟨baseC + ((w : ℕ) - baseC),
                        by have := C.deferredWidth_eq; omega⟩ : Fin C.deferredWidth) = w :=
                      Fin.ext (by dsimp [baseC]; omega)
                    rw [LOCCCircuit.extractComm_apply, hidx] at hC
                    rw [hC, hx₀ w (by omega)]
                  · rw [hcond.2 w (by dsimp [baseE, baseC] at h5 ⊢; omega), hx₀ w (by omega)]
        · rcases not_and_or.mp hAB with hneA | hneB
          · simp [hneA]
          · simp [hneB]
      · rw [ite_eq_right hcond]
  | succ k ih =>
    have hdkA : baseC + C.c ≤ baseE + 2 * k * C.c := by dsimp [baseE]; omega
    have hNkA : baseE + 2 * k * C.c + C.c ≤ C.deferredWidth := by
      rw [LOCCCircuit.deferredWidth_eq]; dsimp [baseE, baseC]
      have : (2 * k + 1) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
      linarith
    have hdkB : baseC + C.c ≤ baseE + (2 * k + 1) * C.c := by dsimp [baseE]; omega
    have hNkB : baseE + (2 * k + 1) * C.c + C.c ≤ C.deferredWidth := by
      rw [LOCCCircuit.deferredWidth_eq]; dsimp [baseE, baseC]
      have : (2 * k + 2) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
      linarith
    rw [LOCCCircuit.deferredPrefix_succ, Circuit.ofCodes_append, Circuit.ofCodes_append,
      Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.matrix_append, Circuit.matrix_append,
      Circuit.matrix_append, Circuit.matrix_append, MulMemClass.coe_mul, MulMemClass.coe_mul,
      MulMemClass.coe_mul, MulMemClass.coe_mul]
    rw [Circuit.ofCodes_map_remap C.aliceEmb (fun _ => rfl) (C.wfA ⟨k, by omega⟩),
      Circuit.ofCodes_map_remap C.bobEmb (fun _ => rfl) (C.wfB ⟨k, by omega⟩)]
    rw [mul_cnotCopy_apply baseC (baseE + (2 * k + 1) * C.c) C.c hdkB hNkB]
    let y₁ := xorBlock baseC (baseE + (2 * k + 1) * C.c) C.c hdkB hNkB y
    rw [mul_mapWires_apply C.bobEmb]
    have hB_sum : ∀ wB : Fin (nB + C.tB + C.c) → Bool,
        ((Circuit.matrix (Circuit.ofCodes C.deferredWidth
            (cnotCopy baseC (baseE + 2 * k * C.c) C.c))).1 *
          ((Circuit.matrix ((Circuit.ofCodes (nA + C.tA + C.c) (C.gatesA ⟨k, by omega⟩)).mapWires
              C.aliceEmb)).1 *
            (Circuit.matrix (Circuit.ofCodes C.deferredWidth
              (C.deferredPrefix k (by omega)))).1)) (glue C.bobEmb wB y₁) x₀ =
        ∑ wA : Fin (nA + C.tA + C.c) → Bool,
          (Circuit.matrix (Circuit.ofCodes (nA + C.tA + C.c) (C.gatesA ⟨k, by omega⟩))).1
            ((xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA (glue C.bobEmb wB y₁)) ∘
              C.aliceEmb) wA *
          (Circuit.matrix (Circuit.ofCodes C.deferredWidth (C.deferredPrefix k (by omega)))).1
            (glue C.aliceEmb wA
              (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA (glue C.bobEmb wB y₁))) x₀ := by
      intro wB
      rw [mul_cnotCopy_apply baseC (baseE + 2 * k * C.c) C.c hdkA hNkA,
        mul_mapWires_apply C.aliceEmb]
    conv_lhs =>
      arg 2; ext wB
      rw [hB_sum wB]
    rw [Fintype.sum_equiv (bitAppendEquiv (nB + C.tB) C.c).symm _
      (fun q : (Fin (nB + C.tB) → Bool) × (Fin C.c → Bool) =>
        (Circuit.matrix (Circuit.ofCodes (nB + C.tB + C.c) (C.gatesB ⟨k, by omega⟩))).1
            (y₁ ∘ C.bobEmb) (bitAppend q.1 q.2) *
          ∑ wA : Fin (nA + C.tA + C.c) → Bool,
            (Circuit.matrix (Circuit.ofCodes (nA + C.tA + C.c) (C.gatesA ⟨k, by omega⟩))).1
              ((xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
                (glue C.bobEmb (bitAppend q.1 q.2) y₁)) ∘ C.aliceEmb) wA *
            (Circuit.matrix (Circuit.ofCodes C.deferredWidth (C.deferredPrefix k (by omega)))).1
              (glue C.aliceEmb wA
                (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
                  (glue C.bobEmb (bitAppend q.1 q.2) y₁))) x₀)
      (fun wB => by
        have hba : bitAppend ((bitAppendEquiv (nB + C.tB) C.c).symm wB).1
            ((bitAppendEquiv (nB + C.tB) C.c).symm wB).2 = wB :=
          (bitAppendEquiv (nB + C.tB) C.c).apply_symm_apply wB
        rw [hba]),
      Fintype.sum_prod_type]
    have hinner_split : ∀ (bPrev : Fin (nB + C.tB) → Bool) (yC₁ : Fin C.c → Bool),
        (Circuit.matrix (Circuit.ofCodes (nB + C.tB + C.c) (C.gatesB ⟨k, by omega⟩))).1
            (y₁ ∘ C.bobEmb) (bitAppend bPrev yC₁) *
          ∑ wA : Fin (nA + C.tA + C.c) → Bool,
            (Circuit.matrix (Circuit.ofCodes (nA + C.tA + C.c) (C.gatesA ⟨k, by omega⟩))).1
              ((xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
                (glue C.bobEmb (bitAppend bPrev yC₁) y₁)) ∘ C.aliceEmb) wA *
            (Circuit.matrix (Circuit.ofCodes C.deferredWidth (C.deferredPrefix k (by omega)))).1
              (glue C.aliceEmb wA
                (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
                  (glue C.bobEmb (bitAppend bPrev yC₁) y₁))) x₀ =
        (Circuit.matrix (Circuit.ofCodes (nB + C.tB + C.c) (C.gatesB ⟨k, by omega⟩))).1
            (bitAppend (C.extractBB y) (C.extractComm y)) (bitAppend bPrev yC₁) *
          ∑ aPrev : Fin (nA + C.tA) → Bool, ∑ yC₀ : Fin C.c → Bool,
            (Circuit.matrix (Circuit.ofCodes (nA + C.tA + C.c) (C.gatesA ⟨k, by omega⟩))).1
              (bitAppend (C.extractAA y) yC₁) (bitAppend aPrev yC₀) *
            (Circuit.matrix (Circuit.ofCodes C.deferredWidth (C.deferredPrefix k (by omega)))).1
              (glue C.aliceEmb (bitAppend aPrev yC₀)
                (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
                  (glue C.bobEmb (bitAppend bPrev yC₁) y₁))) x₀ := by
      intro bPrev yC₁
      have hy1_bob : y₁ ∘ C.bobEmb = bitAppend (C.extractBB y) (C.extractComm y) := by
        rw [hcompB]
        have hBB1 : C.extractBB y₁ = C.extractBB y := by
          funext j
          simp only [LOCCCircuit.extractBB_apply, y₁, xorBlock_apply, LOCCCircuit.bobEmb_apply_val,
            LOCCCircuit.bobWireFn_eq]
          split_ifs <;> first | rfl | (dsimp [baseE, baseC] at *; omega)
        have hC1 : C.extractComm y₁ = C.extractComm y := by
          funext j
          simp only [LOCCCircuit.extractComm_apply, y₁, xorBlock_apply]
          have hnot : ¬(baseE + (2 * k + 1) * C.c ≤ nA + nB + C.tA + C.tB + (j : ℕ) ∧
              nA + nB + C.tA + C.tB + (j : ℕ) < baseE + (2 * k + 1) * C.c + C.c) := by
            dsimp [baseE, baseC]; omega
          simp [hnot]
        rw [hBB1, hC1]
      have hz1_alice : (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
          (glue C.bobEmb (bitAppend bPrev yC₁) y₁)) ∘ C.aliceEmb =
          bitAppend (C.extractAA y) yC₁ := by
        rw [hcompA]
        have hAAz : C.extractAA (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
            (glue C.bobEmb (bitAppend bPrev yC₁) y₁)) = C.extractAA y := by
          funext j
          simp only [LOCCCircuit.extractAA_apply, xorBlock_apply]
          have hlt_baseC : (C.aliceEmb ⟨j, by omega⟩ : ℕ) < baseC := by
            simp only [LOCCCircuit.aliceEmb_apply_val, LOCCCircuit.aliceWireFn_eq]
            split_ifs <;> dsimp [baseC] <;> omega
          have hnotA : ¬(baseE + 2 * k * C.c ≤ (C.aliceEmb ⟨j, by omega⟩ : ℕ) ∧
              (C.aliceEmb ⟨j, by omega⟩ : ℕ) < baseE + 2 * k * C.c + C.c) := by
            dsimp [baseE]; omega
          simp only [hnotA, ↓reduceDIte]
          have hnotB : ∀ l : Fin (nB + C.tB + C.c), C.bobEmb l ≠ C.aliceEmb ⟨j, by omega⟩ := by
            intro l hl
            have hv := congrArg Fin.val hl
            simp only [LOCCCircuit.bobEmb_apply_val, LOCCCircuit.aliceEmb_apply_val,
              LOCCCircuit.bobWireFn_eq, LOCCCircuit.aliceWireFn_eq] at hv
            split_ifs at hv <;> omega
          rw [glue_of_not _ _ _ hnotB]
          simp only [y₁, xorBlock_apply]
          have hnotB2 : ¬(baseE + (2 * k + 1) * C.c ≤ (C.aliceEmb ⟨j, by omega⟩ : ℕ) ∧
              (C.aliceEmb ⟨j, by omega⟩ : ℕ) < baseE + (2 * k + 1) * C.c + C.c) := by
            dsimp [baseE]; omega
          simp [hnotB2]
        have hCz : C.extractComm (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
            (glue C.bobEmb (bitAppend bPrev yC₁) y₁)) = yC₁ := by
          funext j
          simp only [LOCCCircuit.extractComm_apply, xorBlock_apply]
          have hnotA : ¬(baseE + 2 * k * C.c ≤ nA + nB + C.tA + C.tB + (j : ℕ) ∧
              nA + nB + C.tA + C.tB + (j : ℕ) < baseE + 2 * k * C.c + C.c) := by
            dsimp [baseE, baseC]; omega
          simp only [hnotA, ↓reduceDIte]
          have hbob : (⟨nA + nB + C.tA + C.tB + j,
              by rw [LOCCCircuit.deferredWidth_eq]; omega⟩ :
              Fin C.deferredWidth) = C.bobEmb ⟨nB + C.tB + j, by omega⟩ := by
            ext
            simp only [LOCCCircuit.bobEmb_apply_val, LOCCCircuit.bobWireFn_eq]
            have h1 : ¬(nB + C.tB + (j : ℕ) < nB) := by omega
            have h2 : ¬(nB + C.tB + (j : ℕ) < nB + C.tB) := by omega
            simp only [h1, h2, ↓reduceIte]
            omega
          rw [hbob, glue_apply_emb, bitAppend_right]
        rw [hAAz, hCz]
      rw [hy1_bob, hz1_alice,
        Fintype.sum_equiv (bitAppendEquiv (nA + C.tA) C.c).symm _
          (fun q : (Fin (nA + C.tA) → Bool) × (Fin C.c → Bool) =>
            (Circuit.matrix (Circuit.ofCodes (nA + C.tA + C.c) (C.gatesA ⟨k, by omega⟩))).1
              (bitAppend (C.extractAA y) yC₁) (bitAppend q.1 q.2) *
            (Circuit.matrix (Circuit.ofCodes C.deferredWidth (C.deferredPrefix k (by omega)))).1
              (glue C.aliceEmb (bitAppend q.1 q.2)
                (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
                  (glue C.bobEmb (bitAppend bPrev yC₁) y₁))) x₀)
          (fun wA => by
            have hba : bitAppend ((bitAppendEquiv (nA + C.tA) C.c).symm wA).1
                ((bitAppendEquiv (nA + C.tA) C.c).symm wA).2 = wA :=
              (bitAppendEquiv (nA + C.tA) C.c).apply_symm_apply wA
            rw [hba]),
        Fintype.sum_prod_type]
    conv_lhs =>
      rw [Finset.sum_congr rfl fun bPrev _ => Finset.sum_congr rfl fun yC₁ _ =>
        hinner_split bPrev yC₁]
    -- Apply inductive hypothesis to the inner `U_k` factor
    let tInit : LOCCTranscript k C.c := fun j => C.extractTranscript (k + 1) hr y ⟨j, by omega⟩
    let yAk : Fin C.c → Bool := (C.extractTranscript (k + 1) hr y ⟨k, Nat.lt_succ_self k⟩).1
    let yBk : Fin C.c → Bool := (C.extractTranscript (k + 1) hr y ⟨k, Nat.lt_succ_self k⟩).2
    have hu_props : ∀ (bPrev : Fin (nB + C.tB) → Bool) (yC₁ : Fin C.c → Bool)
        (aPrev : Fin (nA + C.tA) → Bool) (yC₀ : Fin C.c → Bool),
        let u := glue C.aliceEmb (bitAppend aPrev yC₀)
          (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
            (glue C.bobEmb (bitAppend bPrev yC₁) y₁))
        C.extractAA u = aPrev ∧ C.extractBB u = bPrev ∧ C.extractComm u = yC₀ ∧
        C.extractTranscript k (by omega) u = tInit ∧
        ((∀ w : Fin C.deferredWidth, baseE + 2 * k * C.c ≤ w → u w = false) ↔
          (yC₁ = yAk ∧ C.extractComm y = yBk ∧
            ∀ w : Fin C.deferredWidth, baseE + 2 * (k + 1) * C.c ≤ w → y w = false)) := by
      intro bPrev yC₁ aPrev yC₀
      dsimp only
      set u := glue C.aliceEmb (bitAppend aPrev yC₀)
        (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
          (glue C.bobEmb (bitAppend bPrev yC₁) y₁))
      have hnotA_env : ∀ w : Fin C.deferredWidth, baseE ≤ w → ∀ l, C.aliceEmb l ≠ w := by
        intro w hw l hl
        have hv := congrArg Fin.val hl
        simp only [LOCCCircuit.aliceEmb_apply_val, LOCCCircuit.aliceWireFn_eq] at hv
        split_ifs at hv <;> dsimp [baseE, baseC] at hw <;> omega
      have hnotB_env : ∀ w : Fin C.deferredWidth, baseE ≤ w → ∀ l, C.bobEmb l ≠ w := by
        intro w hw l hl
        have hv := congrArg Fin.val hl
        simp only [LOCCCircuit.bobEmb_apply_val, LOCCCircuit.bobWireFn_eq] at hv
        split_ifs at hv <;> dsimp [baseE, baseC] at hw <;> omega
      have huAA : C.extractAA u = aPrev := by
        funext j; simp only [LOCCCircuit.extractAA_apply, u, glue_apply_emb, bitAppend_left]
      have huBB : C.extractBB u = bPrev := by
        funext j
        simp only [LOCCCircuit.extractBB_apply, u]
        have hnotA : ∀ l, C.aliceEmb l ≠ C.bobEmb ⟨j, by omega⟩ := by
          intro l hl
          have hv := congrArg Fin.val hl
          simp only [LOCCCircuit.aliceEmb_apply_val, LOCCCircuit.bobEmb_apply_val,
            LOCCCircuit.aliceWireFn_eq, LOCCCircuit.bobWireFn_eq] at hv
          split_ifs at hv <;> omega
        rw [glue_of_not _ _ _ hnotA]
        simp only [xorBlock_apply]
        have hlt : (C.bobEmb ⟨j, by omega⟩ : ℕ) < baseC := by
          simp only [LOCCCircuit.bobEmb_apply_val, LOCCCircuit.bobWireFn_eq]
          split_ifs <;> dsimp [baseC] <;> omega
        have hnotX : ¬(baseE + 2 * k * C.c ≤ (C.bobEmb ⟨j, by omega⟩ : ℕ) ∧
            (C.bobEmb ⟨j, by omega⟩ : ℕ) < baseE + 2 * k * C.c + C.c) := by dsimp [baseE]; omega
        simp only [hnotX, ↓reduceDIte, glue_apply_emb, bitAppend_left]
      have huC : C.extractComm u = yC₀ := by
        funext j
        simp only [LOCCCircuit.extractComm_apply, u]
        have hal : (⟨baseC + j, by rw [LOCCCircuit.deferredWidth_eq]; dsimp [baseC]; omega⟩ :
            Fin C.deferredWidth) = C.aliceEmb ⟨nA + C.tA + j, by omega⟩ := by
          ext
          simp only [LOCCCircuit.aliceEmb_apply_val, LOCCCircuit.aliceWireFn_eq]
          have h1 : ¬(nA + C.tA + (j : ℕ) < nA) := by omega
          have h2 : ¬(nA + C.tA + (j : ℕ) < nA + C.tA) := by omega
          simp only [h1, h2, ↓reduceIte, baseC]; omega
        rw [hal, glue_apply_emb, bitAppend_right]
      have hu_lt_2k : ∀ (w : Fin C.deferredWidth), baseE ≤ w → (w : ℕ) < baseE + 2 * k * C.c →
          u w = y w := by
        intro w hw1 hw2
        simp only [u]
        rw [glue_of_not _ _ _ (hnotA_env w hw1)]
        simp only [xorBlock_apply]
        have hnxA : ¬(baseE + 2 * k * C.c ≤ (w : ℕ) ∧ (w : ℕ) < baseE + 2 * k * C.c + C.c) := by
          omega
        simp only [hnxA, ↓reduceDIte]
        rw [glue_of_not _ _ _ (hnotB_env w hw1)]
        simp only [y₁, xorBlock_apply]
        have hnxB : ¬(baseE + (2 * k + 1) * C.c ≤ (w : ℕ) ∧
            (w : ℕ) < baseE + (2 * k + 1) * C.c + C.c) := by
          have : 2 * k * C.c ≤ (2 * k + 1) * C.c := Nat.mul_le_mul_right C.c (by omega)
          omega
        simp [hnxB]
      have huT : C.extractTranscript k (by omega) u = tInit := by
        funext i
        ext j
        · refine hu_lt_2k _ (by dsimp [baseE, baseC]; omega) ?_
          dsimp [baseE, baseC]
          have : (2 * (i : ℕ) + 1) * C.c ≤ 2 * k * C.c := Nat.mul_le_mul_right C.c (by omega)
          linarith [j.2]
        · refine hu_lt_2k _ (by dsimp [baseE, baseC]; omega) ?_
          dsimp [baseE, baseC]
          have : (2 * (i : ℕ) + 2) * C.c ≤ 2 * k * C.c := Nat.mul_le_mul_right C.c (by omega)
          linarith [j.2]
      have hmul1 : (2 * k + 1) * C.c = 2 * k * C.c + C.c := by ring
      have hmul2 : 2 * (k + 1) * C.c = 2 * k * C.c + 2 * C.c := by ring
      have hu_EA : ∀ j : Fin C.c,
          u ⟨baseE + 2 * k * C.c + j, by
            rw [LOCCCircuit.deferredWidth_eq]; dsimp [baseE, baseC]
            have : (2 * k + 1) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
            linarith [j.2]⟩ = (yAk j ^^ yC₁ j) := by
        intro j
        set w : Fin C.deferredWidth := ⟨baseE + 2 * k * C.c + j, by
          rw [LOCCCircuit.deferredWidth_eq]; dsimp [baseE, baseC]
          have : (2 * k + 1) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
          linarith [j.2]⟩
        simp only [u]
        rw [glue_of_not _ _ _ (hnotA_env w (by dsimp [w]; omega))]
        simp only [xorBlock_apply]
        have hxA : baseE + 2 * k * C.c ≤ (w : ℕ) ∧ (w : ℕ) < baseE + 2 * k * C.c + C.c := by
          dsimp [w]; omega
        simp only [hxA, and_self, ↓reduceDIte]
        have hw_gl : glue C.bobEmb (bitAppend bPrev yC₁) y₁ w = yAk j := by
          rw [glue_of_not _ _ _ (hnotB_env w (by dsimp [w]; omega))]
          simp only [y₁, xorBlock_apply]
          have hnxB : ¬(baseE + (2 * k + 1) * C.c ≤ (w : ℕ) ∧
              (w : ℕ) < baseE + (2 * k + 1) * C.c + C.c) := by
            dsimp [w]; omega
          simp only [hnxB, ↓reduceDIte]
          rfl
        have hsrc_gl : glue C.bobEmb (bitAppend bPrev yC₁) y₁
            ⟨baseC + ((w : ℕ) - (baseE + 2 * k * C.c)), by omega⟩ = yC₁ j := by
          have hbob : (⟨baseC + ((w : ℕ) - (baseE + 2 * k * C.c)), by omega⟩ :
              Fin C.deferredWidth) = C.bobEmb ⟨nB + C.tB + j, by omega⟩ := by
            ext
            simp only [LOCCCircuit.bobEmb_apply_val, LOCCCircuit.bobWireFn_eq, w]
            have h1 : ¬(nB + C.tB + (j : ℕ) < nB) := by omega
            have h2 : ¬(nB + C.tB + (j : ℕ) < nB + C.tB) := by omega
            simp only [h1, h2, ↓reduceIte, baseC]; omega
          rw [hbob, glue_apply_emb, bitAppend_right]
        rw [hw_gl, hsrc_gl]
      have hu_EB : ∀ j : Fin C.c,
          u ⟨baseE + (2 * k + 1) * C.c + j, by
            rw [LOCCCircuit.deferredWidth_eq]; dsimp [baseE, baseC]
            have : (2 * k + 2) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
            linarith [j.2]⟩ = (yBk j ^^ C.extractComm y j) := by
        intro j
        set w : Fin C.deferredWidth := ⟨baseE + (2 * k + 1) * C.c + j, by
          rw [LOCCCircuit.deferredWidth_eq]; dsimp [baseE, baseC]
          have : (2 * k + 2) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
          linarith [j.2]⟩
        simp only [u]
        rw [glue_of_not _ _ _ (hnotA_env w (by dsimp [w]; omega))]
        simp only [xorBlock_apply]
        have hnxA : ¬(baseE + 2 * k * C.c ≤ (w : ℕ) ∧ (w : ℕ) < baseE + 2 * k * C.c + C.c) := by
          dsimp [w]; omega
        simp only [hnxA, ↓reduceDIte]
        rw [glue_of_not _ _ _ (hnotB_env w (by dsimp [w]; omega))]
        simp only [y₁, xorBlock_apply]
        have hxB : baseE + (2 * k + 1) * C.c ≤ (w : ℕ) ∧
            (w : ℕ) < baseE + (2 * k + 1) * C.c + C.c := by dsimp [w]; omega
        simp only [hxB, and_self, ↓reduceDIte]
        have hsrc : (⟨baseC + ((w : ℕ) - (baseE + (2 * k + 1) * C.c)), by omega⟩ :
            Fin C.deferredWidth) =
            ⟨baseC + j, by rw [LOCCCircuit.deferredWidth_eq]; dsimp [baseC]; omega⟩ := by
          ext; dsimp [w]; omega
        rw [hsrc]; rfl
      have hu_hi : ∀ w : Fin C.deferredWidth, baseE + 2 * (k + 1) * C.c ≤ w → u w = y w := by
        intro w hw
        have hwE : baseE ≤ (w : ℕ) := by omega
        simp only [u]
        rw [glue_of_not _ _ _ (hnotA_env w hwE)]
        simp only [xorBlock_apply]
        have hnxA : ¬(baseE + 2 * k * C.c ≤ (w : ℕ) ∧ (w : ℕ) < baseE + 2 * k * C.c + C.c) := by
          omega
        simp only [hnxA, ↓reduceDIte]
        rw [glue_of_not _ _ _ (hnotB_env w hwE)]
        simp only [y₁, xorBlock_apply]
        have hnxB : ¬(baseE + (2 * k + 1) * C.c ≤ (w : ℕ) ∧
            (w : ℕ) < baseE + (2 * k + 1) * C.c + C.c) := by omega
        simp [hnxB]
      refine ⟨huAA, huBB, huC, huT, ?_⟩
      constructor
      · intro hall
        refine ⟨funext fun j => ?_, funext fun j => ?_, fun w hw => ?_⟩
        · have h0 := hall ⟨baseE + 2 * k * C.c + j, by
            rw [LOCCCircuit.deferredWidth_eq]; dsimp [baseE, baseC]
            have : (2 * k + 1) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
            linarith [j.2]⟩ (by dsimp; omega)
          rw [hu_EA j] at h0
          cases hy1 : yAk j <;> cases hy2 : yC₁ j
          · rfl
          · rw [hy1, hy2] at h0; exact absurd h0 (by decide)
          · rw [hy1, hy2] at h0; exact absurd h0 (by decide)
          · rfl
        · have h0 := hall ⟨baseE + (2 * k + 1) * C.c + j, by
            rw [LOCCCircuit.deferredWidth_eq]; dsimp [baseE, baseC]
            have : (2 * k + 2) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
            linarith [j.2]⟩ (by dsimp; omega)
          rw [hu_EB j] at h0
          cases hy1 : yBk j <;> cases hy2 : C.extractComm y j
          · rfl
          · rw [hy1, hy2] at h0; exact absurd h0 (by decide)
          · rw [hy1, hy2] at h0; exact absurd h0 (by decide)
          · rfl
        · rw [← hu_hi w hw]; exact hall w (by omega)
      · rintro ⟨rfl, hcomm, hhi⟩ w hw
        by_cases h1 : (w : ℕ) < baseE + (2 * k + 1) * C.c
        · have hj : (w : ℕ) - (baseE + 2 * k * C.c) < C.c := by omega
          have hw_eq : w = ⟨baseE + 2 * k * C.c + ((w : ℕ) - (baseE + 2 * k * C.c)), by
              have hW := C.deferredWidth_eq; dsimp [baseE, baseC]
              have : (2 * k + 1) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
              linarith⟩ := Fin.ext (by dsimp; omega)
          rw [hw_eq, hu_EA ⟨(w : ℕ) - (baseE + 2 * k * C.c), hj⟩, Bool.xor_self]
        · by_cases h2 : (w : ℕ) < baseE + 2 * (k + 1) * C.c
          · have hj : (w : ℕ) - (baseE + (2 * k + 1) * C.c) < C.c := by omega
            have hw_eq : w = ⟨baseE + (2 * k + 1) * C.c + ((w : ℕ) - (baseE + (2 * k + 1) * C.c)),
                by
                  have hW := C.deferredWidth_eq; dsimp [baseE, baseC]
                  have : (2 * k + 2) * C.c ≤ 2 * C.rounds * C.c :=
                    Nat.mul_le_mul_right C.c (by omega)
                  linarith⟩ := Fin.ext (by dsimp; omega)
            rw [hw_eq, hu_EB ⟨(w : ℕ) - (baseE + (2 * k + 1) * C.c), hj⟩, hcomm, Bool.xor_self]
          · rw [hu_hi w (by omega), hhi w (by omega)]
    have hinner_eval : ∀ (bPrev : Fin (nB + C.tB) → Bool) (yC₁ : Fin C.c → Bool)
        (aPrev : Fin (nA + C.tA) → Bool) (yC₀ : Fin C.c → Bool),
        (Circuit.matrix (Circuit.ofCodes C.deferredWidth (C.deferredPrefix k (by omega)))).1
          (glue C.aliceEmb (bitAppend aPrev yC₀)
            (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
              (glue C.bobEmb (bitAppend bPrev yC₁) y₁))) x₀ =
        if yC₀ = lastCommBit k tInit ∧ yC₁ = yAk ∧ C.extractComm y = yBk ∧
            (∀ w : Fin C.deferredWidth,
              nA + nB + C.tA + C.tB + C.c + 2 * (k + 1) * C.c ≤ w → y w = false)
        then
          C.transcriptKrausA k (by omega) tInit aPrev
              (bitAppend (fun i : Fin nA => x₀ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
                (fun _ => false)) *
            C.transcriptKrausB k (by omega) tInit bPrev
              (bitAppend (fun i : Fin nB =>
                x₀ ⟨nA + i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
                (fun _ => false))
        else 0 := by
      intro bPrev yC₁ aPrev yC₀
      obtain ⟨huAA, huBB, huC, huT, huEnv⟩ := hu_props bPrev yC₁ aPrev yC₀
      rw [ih (by omega) _ hAA_x0 hBB_x0]
      rw [huAA, huBB, huC, huT]
      by_cases hcond : yC₀ = lastCommBit k tInit ∧ yC₁ = yAk ∧ C.extractComm y = yBk ∧
          (∀ w : Fin C.deferredWidth,
            nA + nB + C.tA + C.tB + C.c + 2 * (k + 1) * C.c ≤ w → y w = false)
      · have h1 : yC₀ = lastCommBit k tInit ∧
            (∀ w : Fin C.deferredWidth, nA + nB + C.tA + C.tB + C.c + 2 * k * C.c ≤ w →
              glue C.aliceEmb (bitAppend aPrev yC₀)
                (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
                  (glue C.bobEmb (bitAppend bPrev yC₁) y₁)) w = false) :=
          ⟨hcond.1, huEnv.mpr hcond.2⟩
        rw [ite_eq_left h1, ite_eq_left hcond]
      · have h1 : ¬(yC₀ = lastCommBit k tInit ∧
            (∀ w : Fin C.deferredWidth, nA + nB + C.tA + C.tB + C.c + 2 * k * C.c ≤ w →
              glue C.aliceEmb (bitAppend aPrev yC₀)
                (xorBlock baseC (baseE + 2 * k * C.c) C.c hdkA hNkA
                  (glue C.bobEmb (bitAppend bPrev yC₁) y₁)) w = false)) := fun h =>
          hcond ⟨h.1, huEnv.mp h.2⟩
        rw [ite_eq_right h1, ite_eq_right hcond]
    conv_lhs =>
      rw [Finset.sum_congr rfl fun bPrev _ => Finset.sum_congr rfl fun yC₁ _ =>
        congrArg _ (Finset.sum_congr rfl fun aPrev _ => Finset.sum_congr rfl fun yC₀ _ =>
          congrArg _ (hinner_eval bPrev yC₁ aPrev yC₀))]
    have hlast_eq : lastCommBit (k + 1) (C.extractTranscript (k + 1) hr y) = yBk := rfl
    rw [hlast_eq]
    by_cases hgoal : C.extractComm y = yBk ∧
        (∀ w : Fin C.deferredWidth,
          nA + nB + C.tA + C.tB + C.c + 2 * (k + 1) * C.c ≤ w → y w = false)
    · rw [ite_eq_left hgoal]
      -- Collapse `yC₁` to `yAk` and `yC₀` to `lastCommBit k tInit`
      have hcoll : ∀ bPrev : Fin (nB + C.tB) → Bool,
          ∑ yC₁ : Fin C.c → Bool,
            (Circuit.matrix (Circuit.ofCodes (nB + C.tB + C.c) (C.gatesB ⟨k, by omega⟩))).1
                (bitAppend (C.extractBB y) (C.extractComm y)) (bitAppend bPrev yC₁) *
              ∑ aPrev : Fin (nA + C.tA) → Bool, ∑ yC₀ : Fin C.c → Bool,
                (Circuit.matrix (Circuit.ofCodes (nA + C.tA + C.c) (C.gatesA ⟨k, by omega⟩))).1
                  (bitAppend (C.extractAA y) yC₁) (bitAppend aPrev yC₀) *
                (if yC₀ = lastCommBit k tInit ∧ yC₁ = yAk ∧ C.extractComm y = yBk ∧
                    (∀ w : Fin C.deferredWidth,
                      nA + nB + C.tA + C.tB + C.c + 2 * (k + 1) * C.c ≤ w → y w = false) then
                  C.transcriptKrausA k (by omega) tInit aPrev
                    (bitAppend (fun i : Fin nA =>
                      x₀ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩) (fun _ => false)) *
                  C.transcriptKrausB k (by omega) tInit bPrev
                    (bitAppend (fun i : Fin nB =>
                      x₀ ⟨nA + i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩) (fun _ => false))
                else 0) =
          (C.bobKraus ⟨k, by omega⟩ yAk yBk (C.extractBB y) bPrev *
            C.transcriptKrausB k (by omega) tInit bPrev
              (bitAppend (fun i : Fin nB =>
                x₀ ⟨nA + i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
                (fun _ => false))) *
          (∑ aPrev : Fin (nA + C.tA) → Bool,
            C.aliceKraus ⟨k, by omega⟩ (lastCommBit k tInit) yAk (C.extractAA y) aPrev *
              C.transcriptKrausA k (by omega) tInit aPrev
                (bitAppend (fun i : Fin nA => x₀ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
                  (fun _ => false))) := by
        intro bPrev
        rw [Finset.sum_eq_single yAk]
        · rw [hgoal.1]
          have hA_col : ∀ aPrev : Fin (nA + C.tA) → Bool,
              ∑ yC₀ : Fin C.c → Bool,
                (Circuit.matrix (Circuit.ofCodes (nA + C.tA + C.c) (C.gatesA ⟨k, by omega⟩))).1
                  (bitAppend (C.extractAA y) yAk) (bitAppend aPrev yC₀) *
                (if yC₀ = lastCommBit k tInit ∧ yAk = yAk ∧ yBk = yBk ∧
                    (∀ w : Fin C.deferredWidth,
                      nA + nB + C.tA + C.tB + C.c + 2 * (k + 1) * C.c ≤ w → y w = false) then
                  C.transcriptKrausA k (by omega) tInit aPrev
                    (bitAppend (fun i : Fin nA =>
                      x₀ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩) (fun _ => false)) *
                  C.transcriptKrausB k (by omega) tInit bPrev
                    (bitAppend (fun i : Fin nB =>
                      x₀ ⟨nA + i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩) (fun _ => false))
                else 0) =
              C.aliceKraus ⟨k, by omega⟩ (lastCommBit k tInit) yAk (C.extractAA y) aPrev *
                (C.transcriptKrausA k (by omega) tInit aPrev
                  (bitAppend (fun i : Fin nA => x₀ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
                    (fun _ => false)) *
                C.transcriptKrausB k (by omega) tInit bPrev
                  (bitAppend (fun i : Fin nB =>
                    x₀ ⟨nA + i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
                    (fun _ => false))) := by
            intro aPrev
            rw [Finset.sum_eq_single (lastCommBit k tInit)]
            · have hall_t : lastCommBit k tInit = lastCommBit k tInit ∧ yAk = yAk ∧ yBk = yBk ∧
                  (∀ w : Fin C.deferredWidth,
                    nA + nB + C.tA + C.tB + C.c + 2 * (k + 1) * C.c ≤ w → y w = false) :=
                ⟨rfl, rfl, rfl, hgoal.2⟩
              rw [ite_eq_left hall_t]
              rfl
            · intro yC₀ _ hne
              have hnf : ¬(yC₀ = lastCommBit k tInit ∧ yAk = yAk ∧ yBk = yBk ∧
                  (∀ w : Fin C.deferredWidth,
                    nA + nB + C.tA + C.tB + C.c + 2 * (k + 1) * C.c ≤ w → y w = false)) :=
                fun h => hne h.1
              rw [ite_eq_right hnf, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [Finset.sum_congr rfl fun aPrev _ => hA_col aPrev]
          change C.bobKraus ⟨k, by omega⟩ yAk yBk (C.extractBB y) bPrev * _ = _
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun aPrev _ => by ring
        · intro yC₁ _ hne
          have h0 : ∑ aPrev : Fin (nA + C.tA) → Bool, ∑ yC₀ : Fin C.c → Bool,
                (Circuit.matrix (Circuit.ofCodes (nA + C.tA + C.c) (C.gatesA ⟨k, by omega⟩))).1
                  (bitAppend (C.extractAA y) yC₁) (bitAppend aPrev yC₀) *
                (if yC₀ = lastCommBit k tInit ∧ yC₁ = yAk ∧ C.extractComm y = yBk ∧
                    (∀ w : Fin C.deferredWidth,
                      nA + nB + C.tA + C.tB + C.c + 2 * (k + 1) * C.c ≤ w → y w = false) then
                  C.transcriptKrausA k (by omega) tInit aPrev
                    (bitAppend (fun i : Fin nA =>
                      x₀ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩) (fun _ => false)) *
                  C.transcriptKrausB k (by omega) tInit bPrev
                    (bitAppend (fun i : Fin nB =>
                      x₀ ⟨nA + i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩) (fun _ => false))
                else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
              rw [ite_eq_right (fun h => hne h.2.1), mul_zero]
          rw [h0, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [Finset.sum_congr rfl fun bPrev _ => hcoll bPrev, ← Finset.sum_mul, mul_comm (∑ bPrev, _)]
      simp only [LOCCCircuit.transcriptKrausA_succ, LOCCCircuit.transcriptKrausB_succ,
        Matrix.mul_apply]
      rfl
    · rw [ite_eq_right hgoal]
      refine Finset.sum_eq_zero fun bPrev _ => Finset.sum_eq_zero fun yC₁ _ => ?_
      have h0 : ∑ aPrev : Fin (nA + C.tA) → Bool, ∑ yC₀ : Fin C.c → Bool,
            (Circuit.matrix (Circuit.ofCodes (nA + C.tA + C.c) (C.gatesA ⟨k, by omega⟩))).1
              (bitAppend (C.extractAA y) yC₁) (bitAppend aPrev yC₀) *
            (if yC₀ = lastCommBit k tInit ∧ yC₁ = yAk ∧ C.extractComm y = yBk ∧
                (∀ w : Fin C.deferredWidth,
                  nA + nB + C.tA + C.tB + C.c + 2 * (k + 1) * C.c ≤ w → y w = false) then
              C.transcriptKrausA k (by omega) tInit aPrev
                (bitAppend (fun i : Fin nA => x₀ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
                  (fun _ => false)) *
              C.transcriptKrausB k (by omega) tInit bPrev
                (bitAppend (fun i : Fin nB =>
                  x₀ ⟨nA + i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩) (fun _ => false))
            else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right (fun h => hgoal h.2.2), mul_zero]
      rw [h0, mul_zero]

/-- Pad a bipartite state `ρ` on `(Fin nA → Bool) × (Fin nB → Bool)` with `|0⟩⟨0|` on ancilla
wires `nA + nB .. C.deferredWidth - 1`. -/
@[expose] def LOCCCircuit.padInputState {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) :
    Matrix (Fin C.deferredWidth → Bool) (Fin C.deferredWidth → Bool) ℂ :=
  Matrix.of fun x₁ x₂ =>
    if (∀ w : Fin C.deferredWidth, nA + nB ≤ w → x₁ w = false) ∧
        (∀ w : Fin C.deferredWidth, nA + nB ≤ w → x₂ w = false) then
      ρ (fun i : Fin nA => x₁ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩,
          fun j : Fin nB => x₁ ⟨nA + j, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
        (fun i : Fin nA => x₂ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩,
          fun j : Fin nB => x₂ ⟨nA + j, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
    else 0

theorem LOCCCircuit.padInputState_apply {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ)
    (x₁ x₂ : Fin C.deferredWidth → Bool) :
    C.padInputState ρ x₁ x₂ =
      if (∀ w : Fin C.deferredWidth, nA + nB ≤ w → x₁ w = false) ∧
          (∀ w : Fin C.deferredWidth, nA + nB ≤ w → x₂ w = false) then
        ρ (fun i : Fin nA => x₁ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩,
            fun j : Fin nB => x₁ ⟨nA + j, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
          (fun i : Fin nA => x₂ ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩,
            fun j : Fin nB => x₂ ⟨nA + j, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
      else 0 := by
  rfl

/-- Trash register type of `C.deferredWidth`: `(A_trash, B_trash, C, E_transcript)`. -/
abbrev LOCCCircuit.TrashState {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB) :=
  (Fin (nA + C.tA - outA) → Bool) × (Fin (nB + C.tB - outB) → Bool) ×
    (Fin C.c → Bool) × LOCCTranscript C.rounds C.c

/-- Decompose a deferred-measurement basis state into `(outA, outB)` and `C.TrashState`. -/
@[expose] def LOCCCircuit.deferredOutputEquiv {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) :
    (Fin C.deferredWidth → Bool) ≃ ((Fin outA → Bool) × (Fin outB → Bool)) × C.TrashState where
  toFun y :=
    ((fun i : Fin outA => C.extractAA y ⟨i, by have := C.houtA; omega⟩,
      fun j : Fin outB => C.extractBB y ⟨j, by have := C.houtB; omega⟩),
     (fun i : Fin (nA + C.tA - outA) => C.extractAA y ⟨outA + i, by have := C.houtA; omega⟩,
      fun j : Fin (nB + C.tB - outB) => C.extractBB y ⟨outB + j, by have := C.houtB; omega⟩,
      C.extractComm y,
      C.extractTranscript C.rounds le_rfl y))
  invFun p w :=
    let aOut := p.1.1
    let bOut := p.1.2
    let aTr := p.2.1
    let bTr := p.2.2.1
    let comm := p.2.2.2.1
    let tr := p.2.2.2.2
    let baseC := nA + nB + C.tA + C.tB
    let baseE := baseC + C.c
    let getAA (j : ℕ) (hj : j < nA + C.tA) : Bool :=
      if h : j < outA then aOut ⟨j, h⟩ else aTr ⟨j - outA, by have := C.houtA; omega⟩
    let getBB (j : ℕ) (hj : j < nB + C.tB) : Bool :=
      if h : j < outB then bOut ⟨j, h⟩ else bTr ⟨j - outB, by have := C.houtB; omega⟩
    if h1 : (w : ℕ) < nA then getAA w (by omega)
    else if h2 : (w : ℕ) < nA + nB then getBB (w - nA) (by omega)
    else if h3 : (w : ℕ) < nA + nB + C.tA then getAA (w - nB) (by omega)
    else if h4 : (w : ℕ) < baseC then getBB (w - (nA + C.tA)) (by dsimp [baseC] at h4; omega)
    else if h5 : (w : ℕ) < baseE then comm ⟨w - baseC, by dsimp [baseE, baseC] at h4 h5 ⊢; omega⟩
    else
      if hC : C.c = 0 then false
      else
        let off := (w : ℕ) - baseE
        let blk := off / C.c
        let bit := off % C.c
        have hblk : blk < 2 * C.rounds := by
          have hw := w.2
          have hW := C.deferredWidth_eq
          dsimp [baseE, baseC] at h4 h5 ⊢
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
        have hbit : bit < C.c := Nat.mod_lt _ (Nat.pos_of_ne_zero hC)
        if blk % 2 = 0 then (tr ⟨blk / 2, by omega⟩).1 ⟨bit, hbit⟩
        else (tr ⟨blk / 2, by omega⟩).2 ⟨bit, hbit⟩
  left_inv y := by
    funext w
    dsimp only
    by_cases h1 : (w : ℕ) < nA
    · simp only [h1, ↓reduceDIte]
      by_cases ho : (w : ℕ) < outA
      · simp only [ho, ↓reduceDIte, LOCCCircuit.extractAA_apply, LOCCCircuit.aliceEmb_apply,
          LOCCCircuit.aliceWireFn_eq, h1, ↓reduceIte]
      · simp only [ho, ↓reduceDIte, LOCCCircuit.extractAA_apply, LOCCCircuit.aliceEmb_apply,
          LOCCCircuit.aliceWireFn_eq]
        have hadd : outA + ((w : ℕ) - outA) = w := by omega
        simp only [hadd, h1, ↓reduceIte]
    · by_cases h2 : (w : ℕ) < nA + nB
      · simp only [h1, h2, ↓reduceDIte]
        by_cases ho : (w : ℕ) - nA < outB
        · simp only [ho, ↓reduceDIte, LOCCCircuit.extractBB_apply, LOCCCircuit.bobEmb_apply,
            LOCCCircuit.bobWireFn_eq]
          have hlt : (w : ℕ) - nA < nB := by omega
          simp only [hlt, ↓reduceIte]
          exact congrArg y (Fin.ext (by dsimp; omega))
        · simp only [ho, ↓reduceDIte, LOCCCircuit.extractBB_apply, LOCCCircuit.bobEmb_apply,
            LOCCCircuit.bobWireFn_eq]
          have hlt : outB + ((w : ℕ) - nA - outB) < nB := by omega
          simp only [hlt, ↓reduceIte]
          exact congrArg y (Fin.ext (by dsimp; omega))
      · by_cases h3 : (w : ℕ) < nA + nB + C.tA
        · simp only [h1, h2, h3, ↓reduceDIte]
          by_cases ho : (w : ℕ) - nB < outA
          · simp only [ho, ↓reduceDIte, LOCCCircuit.extractAA_apply, LOCCCircuit.aliceEmb_apply,
              LOCCCircuit.aliceWireFn_eq]
            have hn1 : ¬((w : ℕ) - nB < nA) := by omega
            have hlt : (w : ℕ) - nB < nA + C.tA := by omega
            simp only [hn1, hlt, ↓reduceIte]
            exact congrArg y (Fin.ext (by dsimp; omega))
          · simp only [ho, ↓reduceDIte, LOCCCircuit.extractAA_apply, LOCCCircuit.aliceEmb_apply,
              LOCCCircuit.aliceWireFn_eq]
            have hadd : outA + ((w : ℕ) - nB - outA) = (w : ℕ) - nB := by omega
            have hn1 : ¬((w : ℕ) - nB < nA) := by omega
            have hlt : (w : ℕ) - nB < nA + C.tA := by omega
            simp only [hadd, hn1, hlt, ↓reduceIte]
            exact congrArg y (Fin.ext (by dsimp; omega))
        · by_cases h4 : (w : ℕ) < nA + nB + C.tA + C.tB
          · simp only [h1, h2, h3, h4, ↓reduceDIte]
            by_cases ho : (w : ℕ) - (nA + C.tA) < outB
            · simp only [ho, ↓reduceDIte, LOCCCircuit.extractBB_apply, LOCCCircuit.bobEmb_apply,
                LOCCCircuit.bobWireFn_eq]
              have hn1 : ¬((w : ℕ) - (nA + C.tA) < nB) := by omega
              have hlt : (w : ℕ) - (nA + C.tA) < nB + C.tB := by omega
              simp only [hn1, hlt, ↓reduceIte]
              exact congrArg y (Fin.ext (by dsimp; omega))
            · simp only [ho, ↓reduceDIte, LOCCCircuit.extractBB_apply, LOCCCircuit.bobEmb_apply,
                LOCCCircuit.bobWireFn_eq]
              have hadd : outB + ((w : ℕ) - (nA + C.tA) - outB) = (w : ℕ) - (nA + C.tA) := by
                omega
              have hn1 : ¬((w : ℕ) - (nA + C.tA) < nB) := by omega
              have hlt : (w : ℕ) - (nA + C.tA) < nB + C.tB := by omega
              simp only [hadd, hn1, hlt, ↓reduceIte]
              exact congrArg y (Fin.ext (by dsimp; omega))
          · by_cases h5 : (w : ℕ) < nA + nB + C.tA + C.tB + C.c
            · simp only [h1, h2, h3, h4, h5, ↓reduceDIte, LOCCCircuit.extractComm_apply]
              exact congrArg y (Fin.ext (by dsimp; omega))
            · simp only [h1, h2, h3, h4, h5, ↓reduceDIte]
              have hC : C.c ≠ 0 := by
                intro hc0
                have hw := w.2
                have hW := C.deferredWidth_eq
                simp only [hc0, mul_zero, add_zero] at hW h5
                omega
              simp only [hC, ↓reduceDIte]
              have hdm : ((w : ℕ) - (nA + nB + C.tA + C.tB + C.c)) / C.c * C.c +
                  ((w : ℕ) - (nA + nB + C.tA + C.tB + C.c)) % C.c =
                  (w : ℕ) - (nA + nB + C.tA + C.tB + C.c) := by
                simpa [mul_comm] using
                  Nat.div_add_mod ((w : ℕ) - (nA + nB + C.tA + C.tB + C.c)) C.c
              by_cases hev : ((w : ℕ) - (nA + nB + C.tA + C.tB + C.c)) / C.c % 2 = 0
              · simp only [hev, ↓reduceIte, LOCCCircuit.extractTranscript_apply]
                refine congrArg y (Fin.ext (by
                  dsimp only
                  have h2 : 2 * (((w : ℕ) - (nA + nB + C.tA + C.tB + C.c)) / C.c / 2) =
                      ((w : ℕ) - (nA + nB + C.tA + C.tB + C.c)) / C.c := by omega
                  rw [h2]; omega))
              · simp only [hev, ↓reduceIte, LOCCCircuit.extractTranscript_apply]
                refine congrArg y (Fin.ext (by
                  dsimp only
                  have h2 : 2 * (((w : ℕ) - (nA + nB + C.tA + C.tB + C.c)) / C.c / 2) + 1 =
                      ((w : ℕ) - (nA + nB + C.tA + C.tB + C.c)) / C.c := by omega
                  rw [h2]; omega))
  right_inv p := by
    rcases p with ⟨⟨aOut, bOut⟩, ⟨aTr, bTr, comm, tr⟩⟩
    ext i j
    · simp only [LOCCCircuit.extractAA_apply, LOCCCircuit.aliceEmb_apply,
        LOCCCircuit.aliceWireFn_eq]
      by_cases h1 : (i : ℕ) < nA
      · simp [h1, i.2]
      · have hlt : (i : ℕ) < nA + C.tA := by have := C.houtA; omega
        have hn1 : ¬(nB + (i : ℕ) < nA) := by omega
        have hn2 : ¬(nB + (i : ℕ) < nA + nB) := by omega
        have h3 : nB + (i : ℕ) < nA + nB + C.tA := by omega
        simp only [h1, hlt, ↓reduceIte, hn1, hn2, h3, ↓reduceDIte]
        have hsub : nB + (i : ℕ) - nB = i := by omega
        simp [hsub, i.2]
    · simp only [LOCCCircuit.extractBB_apply, LOCCCircuit.bobEmb_apply, LOCCCircuit.bobWireFn_eq]
      by_cases h1 : (i : ℕ) < nB
      · have hn1 : ¬(nA + (i : ℕ) < nA) := by omega
        have h2 : nA + (i : ℕ) < nA + nB := by omega
        simp only [h1, ↓reduceIte, hn1, h2, ↓reduceDIte]
        have hsub : nA + (i : ℕ) - nA = i := by omega
        simp [hsub, i.2]
      · have hlt : (i : ℕ) < nB + C.tB := by have := C.houtB; omega
        have hn1 : ¬(nA + C.tA + (i : ℕ) < nA) := by omega
        have hn2 : ¬(nA + C.tA + (i : ℕ) < nA + nB) := by omega
        have hn3 : ¬(nA + C.tA + (i : ℕ) < nA + nB + C.tA) := by omega
        have h4 : nA + C.tA + (i : ℕ) < nA + nB + C.tA + C.tB := by omega
        simp only [h1, hlt, ↓reduceIte, hn1, hn2, hn3, h4, ↓reduceDIte]
        have hsub : nA + C.tA + (i : ℕ) - (nA + C.tA) = i := by omega
        simp [hsub, i.2]
    · simp only [LOCCCircuit.extractAA_apply, LOCCCircuit.aliceEmb_apply,
        LOCCCircuit.aliceWireFn_eq]
      by_cases h1 : outA + (i : ℕ) < nA
      · have hno : ¬(outA + (i : ℕ) < outA) := by omega
        simp only [h1, ↓reduceIte, hno, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hlt : outA + (i : ℕ) < nA + C.tA := by have := C.houtA; omega
        have hn1 : ¬(nB + (outA + (i : ℕ)) < nA) := by omega
        have hn2 : ¬(nB + (outA + (i : ℕ)) < nA + nB) := by omega
        have h3 : nB + (outA + (i : ℕ)) < nA + nB + C.tA := by omega
        have hno : ¬(nB + (outA + (i : ℕ)) - nB < outA) := by omega
        simp only [h1, hlt, ↓reduceIte, hn1, hn2, h3, hno, ↓reduceDIte]
        congr 1; ext; dsimp; omega
    · simp only [LOCCCircuit.extractBB_apply, LOCCCircuit.bobEmb_apply, LOCCCircuit.bobWireFn_eq]
      by_cases h1 : outB + (i : ℕ) < nB
      · have hn1 : ¬(nA + (outB + (i : ℕ)) < nA) := by omega
        have h2 : nA + (outB + (i : ℕ)) < nA + nB := by omega
        have hno : ¬(nA + (outB + (i : ℕ)) - nA < outB) := by omega
        simp only [h1, ↓reduceIte, hn1, h2, hno, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hlt : outB + (i : ℕ) < nB + C.tB := by have := C.houtB; omega
        have hn1 : ¬(nA + C.tA + (outB + (i : ℕ)) < nA) := by omega
        have hn2 : ¬(nA + C.tA + (outB + (i : ℕ)) < nA + nB) := by omega
        have hn3 : ¬(nA + C.tA + (outB + (i : ℕ)) < nA + nB + C.tA) := by omega
        have h4 : nA + C.tA + (outB + (i : ℕ)) < nA + nB + C.tA + C.tB := by omega
        have hno : ¬(nA + C.tA + (outB + (i : ℕ)) - (nA + C.tA) < outB) := by omega
        simp only [h1, hlt, ↓reduceIte, hn1, hn2, hn3, h4, hno, ↓reduceDIte]
        congr 1; ext; dsimp; omega
    · simp only [LOCCCircuit.extractComm_apply]
      have hn1 : ¬(nA + nB + C.tA + C.tB + (i : ℕ) < nA) := by omega
      have hn2 : ¬(nA + nB + C.tA + C.tB + (i : ℕ) < nA + nB) := by omega
      have hn3 : ¬(nA + nB + C.tA + C.tB + (i : ℕ) < nA + nB + C.tA) := by omega
      have hn4 : ¬(nA + nB + C.tA + C.tB + (i : ℕ) < nA + nB + C.tA + C.tB) := by omega
      have h5 : nA + nB + C.tA + C.tB + (i : ℕ) < nA + nB + C.tA + C.tB + C.c := by omega
      simp only [hn1, hn2, hn3, hn4, h5, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    · simp only [LOCCCircuit.extractTranscript_apply]
      have hC : C.c ≠ 0 := by have := j.2; omega
      have hsub : nA + nB + C.tA + C.tB + C.c + 2 * (i : ℕ) * C.c + (j : ℕ) -
          (nA + nB + C.tA + C.tB + C.c) = 2 * (i : ℕ) * C.c + (j : ℕ) := by omega
      have hdiv : (2 * (i : ℕ) * C.c + (j : ℕ)) / C.c = 2 * (i : ℕ) := by
        rw [mul_comm (2 * (i : ℕ)) C.c, Nat.mul_add_div (Nat.pos_of_ne_zero hC),
          Nat.div_eq_of_lt j.2, add_zero]
      have hmod : (2 * (i : ℕ) * C.c + (j : ℕ)) % C.c = j := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
      have hn1 : ¬(nA + nB + C.tA + C.tB + C.c + 2 * (i : ℕ) * C.c + (j : ℕ) < nA) := by omega
      have hn2 : ¬(nA + nB + C.tA + C.tB + C.c + 2 * (i : ℕ) * C.c + (j : ℕ) < nA + nB) := by omega
      have hn3 : ¬(nA + nB + C.tA + C.tB + C.c + 2 * (i : ℕ) * C.c + (j : ℕ) <
          nA + nB + C.tA) := by omega
      have hn4 : ¬(nA + nB + C.tA + C.tB + C.c + 2 * (i : ℕ) * C.c + (j : ℕ) <
          nA + nB + C.tA + C.tB) := by omega
      have hn5 : ¬(nA + nB + C.tA + C.tB + C.c + 2 * (i : ℕ) * C.c + (j : ℕ) <
          nA + nB + C.tA + C.tB + C.c) := by omega
      simp only [hn1, hn2, hn3, hn4, hn5, hC, ↓reduceDIte, hsub, hdiv, hmod, Nat.mul_mod_right,
        ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2), Fin.eta]
    · simp only [LOCCCircuit.extractTranscript_apply]
      have hC : C.c ≠ 0 := by have := j.2; omega
      have hsub : nA + nB + C.tA + C.tB + C.c + (2 * (i : ℕ) + 1) * C.c + (j : ℕ) -
          (nA + nB + C.tA + C.tB + C.c) = (2 * (i : ℕ) + 1) * C.c + (j : ℕ) := by omega
      have hdiv : ((2 * (i : ℕ) + 1) * C.c + (j : ℕ)) / C.c = 2 * (i : ℕ) + 1 := by
        rw [mul_comm (2 * (i : ℕ) + 1) C.c, Nat.mul_add_div (Nat.pos_of_ne_zero hC),
          Nat.div_eq_of_lt j.2, add_zero]
      have hmod : ((2 * (i : ℕ) + 1) * C.c + (j : ℕ)) % C.c = j := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
      have hn1 : ¬(nA + nB + C.tA + C.tB + C.c + (2 * (i : ℕ) + 1) * C.c + (j : ℕ) < nA) := by
        omega
      have hn2 : ¬(nA + nB + C.tA + C.tB + C.c + (2 * (i : ℕ) + 1) * C.c + (j : ℕ) < nA + nB) := by
        omega
      have hn3 : ¬(nA + nB + C.tA + C.tB + C.c + (2 * (i : ℕ) + 1) * C.c + (j : ℕ) <
          nA + nB + C.tA) := by omega
      have hn4 : ¬(nA + nB + C.tA + C.tB + C.c + (2 * (i : ℕ) + 1) * C.c + (j : ℕ) <
          nA + nB + C.tA + C.tB) := by omega
      have hn5 : ¬(nA + nB + C.tA + C.tB + C.c + (2 * (i : ℕ) + 1) * C.c + (j : ℕ) <
          nA + nB + C.tA + C.tB + C.c) := by omega
      have hodd : (2 * (i : ℕ) + 1) % 2 ≠ 0 := by omega
      have hhalf : (2 * (i : ℕ) + 1) / 2 = i := by omega
      simp only [hn1, hn2, hn3, hn4, hn5, hC, ↓reduceDIte, hsub, hdiv, hmod, hodd, ↓reduceIte,
        hhalf, Fin.eta]

/-- Non-output wires of `C.deferredOutputEquiv.symm` depend only on the trash state. -/
theorem LOCCCircuit.deferredOutputEquiv_symm_eq_of_ne_output {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) (a₁ a₂ : Fin outA → Bool) (b₁ b₂ : Fin outB → Bool)
    (tr : C.TrashState) (w : Fin C.deferredWidth)
    (hwA : ∀ i : Fin outA, (w : ℕ) ≠ C.aliceWireFn i)
    (hwB : ∀ j : Fin outB, (w : ℕ) ≠ C.bobWireFn j) :
    C.deferredOutputEquiv.symm ((a₁, b₁), tr) w =
      C.deferredOutputEquiv.symm ((a₂, b₂), tr) w := by
  dsimp only [LOCCCircuit.deferredOutputEquiv, Equiv.coe_fn_symm_mk]
  by_cases h1 : (w : ℕ) < nA
  · have hge : ¬((w : ℕ) < outA) := fun hlt => by
      have h := hwA ⟨w, hlt⟩; rw [LOCCCircuit.aliceWireFn_eq, ite_eq_left h1] at h; exact h rfl
    simp only [h1, hge, ↓reduceDIte]
  · by_cases h2 : (w : ℕ) < nA + nB
    · have hge : ¬((w : ℕ) - nA < outB) := fun hlt => by
        have h := hwB ⟨w - nA, hlt⟩
        rw [LOCCCircuit.bobWireFn_eq, ite_eq_left (show (w : ℕ) - nA < nB by omega)] at h
        dsimp only at h; omega
      simp only [h1, h2, hge, ↓reduceDIte]
    · by_cases h3 : (w : ℕ) < nA + nB + C.tA
      · have hge : ¬((w : ℕ) - nB < outA) := fun hlt => by
          have h := hwA ⟨w - nB, hlt⟩
          rw [LOCCCircuit.aliceWireFn_eq, ite_eq_right (show ¬((w : ℕ) - nB < nA) by omega),
            ite_eq_left (show (w : ℕ) - nB < nA + C.tA by omega)] at h
          dsimp only at h; omega
        simp only [h1, h2, h3, hge, ↓reduceDIte]
      · by_cases h4 : (w : ℕ) < nA + nB + C.tA + C.tB
        · have hge : ¬((w : ℕ) - (nA + C.tA) < outB) := fun hlt => by
            have h := hwB ⟨w - (nA + C.tA), hlt⟩
            rw [LOCCCircuit.bobWireFn_eq,
              ite_eq_right (show ¬((w : ℕ) - (nA + C.tA) < nB) by omega),
              ite_eq_left (show (w : ℕ) - (nA + C.tA) < nB + C.tB by omega)] at h
            dsimp only at h; omega
          simp only [h1, h2, h3, h4, hge, ↓reduceDIte]
        · simp only [h1, h2, h3, h4, ↓reduceDIte]

/-- **Deferred-measurement theorem for LOCC circuits**: running the unitary circuit
`C.deferredGates` on `ρ ⊗ |0⟩⟨0|_{A'B'CE}` and tracing out `C.TrashState` yields `C.apply ρ`
identically. -/
theorem LOCCCircuit.deferred_partialTrace_eq_apply {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) :
    let U : Matrix (Fin C.deferredWidth → Bool) (Fin C.deferredWidth → Bool) ℂ :=
      Circuit.matrix (Circuit.ofCodes C.deferredWidth C.deferredGates)
    Cslib.Quantum.partialTraceRight
      (Matrix.reindex C.deferredOutputEquiv C.deferredOutputEquiv (U * C.padInputState ρ * Uᴴ)) =
      C.apply ρ := by
  intro U
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [Cslib.Quantum.partialTraceRight_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hpad_sum : ∀ (y₁ y₂ : Fin C.deferredWidth → Bool),
      (U * C.padInputState ρ * Uᴴ) y₁ y₂ =
        ∑ p₁ : (Fin nA → Bool) × (Fin nB → Bool),
          ∑ p₂ : (Fin nA → Bool) × (Fin nB → Bool),
            U y₁ (bitAppend (bitAppend p₁.1 p₁.2) (fun _ : Fin (C.deferredWidth - (nA + nB)) =>
                false) ∘ Fin.cast (by rw [LOCCCircuit.deferredWidth_eq]; omega)) *
              ρ p₁ p₂ *
              star (U y₂ (bitAppend (bitAppend p₂.1 p₂.2)
                (fun _ : Fin (C.deferredWidth - (nA + nB)) => false) ∘
                  Fin.cast (by rw [LOCCCircuit.deferredWidth_eq]; omega))) := by
    intro y₁ y₂
    let emb : (Fin nA → Bool) × (Fin nB → Bool) → (Fin C.deferredWidth → Bool) := fun p =>
      bitAppend (bitAppend p.1 p.2) (fun _ : Fin (C.deferredWidth - (nA + nB)) => false) ∘
        Fin.cast (by rw [LOCCCircuit.deferredWidth_eq]; omega)
    have hemb_zero : ∀ p (w : Fin C.deferredWidth), nA + nB ≤ (w : ℕ) → emb p w = false := by
      intro p w hw
      simp only [emb, Function.comp_apply, bitAppend_apply]
      have hnot : ¬((w : ℕ) < nA + nB) := by omega
      simp [hnot]
    have hemb_A : ∀ p (i : Fin nA),
        emb p ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩ = p.1 i := by
      intro p i
      simp only [emb, Function.comp_apply, Fin.cast_mk, bitAppend_apply]
      have h1 : (i : ℕ) < nA + nB := by omega
      simp [h1, i.2]
    have hemb_B : ∀ p (j : Fin nB),
        emb p ⟨nA + j, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩ = p.2 j := by
      intro p j
      simp only [emb, Function.comp_apply, Fin.cast_mk, bitAppend_apply]
      have h1 : nA + (j : ℕ) < nA + nB := by omega
      have h2 : ¬(nA + (j : ℕ) < nA) := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))
    have hemb_inj : Function.Injective emb := by
      intro p₁ p₂ h
      ext i
      · rw [← hemb_A p₁ i, ← hemb_A p₂ i, h]
      · rw [← hemb_B p₁ i, ← hemb_B p₂ i, h]
    have hproj : ∀ x : Fin C.deferredWidth → Bool,
        (∀ w : Fin C.deferredWidth, nA + nB ≤ w → x w = false) →
        emb (fun i : Fin nA => x ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩,
          fun j : Fin nB => x ⟨nA + j, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩) = x := by
      intro x hx
      funext w
      by_cases h1 : (w : ℕ) < nA
      · simpa using hemb_A _ ⟨w, h1⟩
      · by_cases h2 : (w : ℕ) < nA + nB
        · have hidx : (⟨nA + ((w : ℕ) - nA), by have := C.deferredWidth_eq; omega⟩ :
              Fin C.deferredWidth) = w := Fin.ext (by dsimp; omega)
          have hB := hemb_B (fun i : Fin nA => x ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩,
            fun j : Fin nB => x ⟨nA + j, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩)
            ⟨w - nA, by omega⟩
          simpa [hidx] using hB
        · rw [hemb_zero _ w (by omega), hx w (by omega)]
    simp only [Matrix.mul_apply, conjTranspose_apply, LOCCCircuit.padInputState, of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    -- Restrict outer sum over `x₁` and inner sum over `x₂` to `range emb`
    have hsum_restrict : ∀ f : (Fin C.deferredWidth → Bool) → ℂ,
        (∀ x, ¬(∀ w : Fin C.deferredWidth, nA + nB ≤ w → x w = false) → f x = 0) →
        ∑ x : Fin C.deferredWidth → Bool, f x =
          ∑ p : (Fin nA → Bool) × (Fin nB → Bool), f (emb p) := by
      intro f hf
      rw [← Finset.sum_image (f := f) (g := emb) (fun a _ b _ h => hemb_inj h)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hni => hf x fun hx => hni ?_
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hproj x hx⟩
    rw [hsum_restrict]
    · refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [hsum_restrict]
      · refine Finset.sum_congr rfl fun p₂ _ => ?_
        have hzero : (∀ w : Fin C.deferredWidth, nA + nB ≤ w → emb p₁ w = false) ∧
            (∀ w : Fin C.deferredWidth, nA + nB ≤ w → emb p₂ w = false) :=
          ⟨hemb_zero p₁, hemb_zero p₂⟩
        rw [ite_eq_left hzero]
        simp only [hemb_A, hemb_B]
        rfl
      · intro x₂ hx₂
        simp [hx₂]
    · intro x₁ hx₁
      exact Finset.sum_eq_zero fun x₂ _ => by simp [hx₁]
  -- Evaluate `C.apply ρ` using `roundsMap_apply_eq_transcript`
  rw [LOCCCircuit.apply_eq_toLOCCMap, LOCCCircuit.toLOCCMap_apply,
    C.roundsMap_apply_eq_transcript C.rounds le_rfl]
  simp only [Nat.sub_self, LOCCCircuit.roundsMap_zero_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]
  -- Reorder sums on LHS to match `∑ tr, ∑ aTr, ∑ bTr, ∑ comm`
  have hrhs_reidx : ∀ (tr : LOCCTranscript C.rounds C.c),
      ∑ aTr : Fin (nA + C.tA - outA) → Bool,
        ∑ bTr : Fin (nB + C.tB - outB) → Bool,
          ((discardTrashKraus C.houtA aTr ⊗ₖ discardTrashKraus C.houtB bTr) *
            ((C.transcriptKrausA C.rounds le_rfl tr ⊗ₖ C.transcriptKrausB C.rounds le_rfl tr) *
              ((attachZeroMatrix nA C.tA ⊗ₖ attachZeroMatrix nB C.tB) * ρ *
                (attachZeroMatrix nA C.tA ⊗ₖ attachZeroMatrix nB C.tB)ᴴ) *
              (C.transcriptKrausA C.rounds le_rfl tr ⊗ₖ C.transcriptKrausB C.rounds le_rfl tr)ᴴ) *
            (discardTrashKraus C.houtA aTr ⊗ₖ discardTrashKraus C.houtB bTr)ᴴ)
            (a₁, b₁) (a₂, b₂) =
      ∑ aTr : Fin (nA + C.tA - outA) → Bool,
        ∑ bTr : Fin (nB + C.tB - outB) → Bool,
          ∑ p₁ : (Fin nA → Bool) × (Fin nB → Bool),
            ∑ p₂ : (Fin nA → Bool) × (Fin nB → Bool),
              (C.transcriptKrausA C.rounds le_rfl tr
                  (bitAppend a₁ aTr ∘ Fin.cast (by have := C.houtA; omega))
                  (bitAppend p₁.1 (fun _ => false)) *
                C.transcriptKrausB C.rounds le_rfl tr
                  (bitAppend b₁ bTr ∘ Fin.cast (by have := C.houtB; omega))
                  (bitAppend p₁.2 (fun _ => false))) *
              ρ p₁ p₂ *
              star (C.transcriptKrausA C.rounds le_rfl tr
                  (bitAppend a₂ aTr ∘ Fin.cast (by have := C.houtA; omega))
                  (bitAppend p₂.1 (fun _ => false)) *
                C.transcriptKrausB C.rounds le_rfl tr
                  (bitAppend b₂ bTr ∘ Fin.cast (by have := C.houtB; omega))
                  (bitAppend p₂.2 (fun _ => false))) := by
    intro tr
    refine Finset.sum_congr rfl fun aTr _ => Finset.sum_congr rfl fun bTr _ => ?_
    -- Evaluate single `(aTr, bTr)` entry directly
    have hmul_entry : ∀ (K : Matrix ((Fin (nA + C.tA) → Bool) × (Fin (nB + C.tB) → Bool))
          ((Fin nA → Bool) × (Fin nB → Bool)) ℂ),
        ((discardTrashKraus C.houtA aTr ⊗ₖ discardTrashKraus C.houtB bTr) *
          (K * ρ * Kᴴ) *
          (discardTrashKraus C.houtA aTr ⊗ₖ discardTrashKraus C.houtB bTr)ᴴ) (a₁, b₁) (a₂, b₂) =
        ∑ p₁ : (Fin nA → Bool) × (Fin nB → Bool),
          ∑ p₂ : (Fin nA → Bool) × (Fin nB → Bool),
            K (bitAppend a₁ aTr ∘ Fin.cast (by have := C.houtA; omega),
                bitAppend b₁ bTr ∘ Fin.cast (by have := C.houtB; omega)) p₁ *
              ρ p₁ p₂ *
              star (K (bitAppend a₂ aTr ∘ Fin.cast (by have := C.houtA; omega),
                bitAppend b₂ bTr ∘ Fin.cast (by have := C.houtB; omega)) p₂) := by
      intro K
      let vA1 : Fin (nA + C.tA) → Bool := bitAppend a₁ aTr ∘ Fin.cast (by have := C.houtA; omega)
      let vB1 : Fin (nB + C.tB) → Bool := bitAppend b₁ bTr ∘ Fin.cast (by have := C.houtB; omega)
      let vA2 : Fin (nA + C.tA) → Bool := bitAppend a₂ aTr ∘ Fin.cast (by have := C.houtA; omega)
      let vB2 : Fin (nB + C.tB) → Bool := bitAppend b₂ bTr ∘ Fin.cast (by have := C.houtB; omega)
      have hDT : ∀ {w out : ℕ} (h : out ≤ w) (u : Fin out → Bool) (t : Fin (w - out) → Bool)
          (x : Fin w → Bool),
          discardTrashKraus h t u x =
            if x = bitAppend u t ∘ Fin.cast (by omega) then 1 else 0 := by
        intro w out h u t x
        simp only [discardTrashKraus_apply]
        have hiff : ((∀ i : Fin out, x ⟨i, by omega⟩ = u i) ∧
            (∀ j : Fin (w - out), x ⟨out + j, by omega⟩ = t j)) ↔
            x = bitAppend u t ∘ Fin.cast (by omega) := by
          constructor
          · rintro ⟨h1, h2⟩; funext i
            simp only [Function.comp_apply, bitAppend_apply, Fin.val_cast]
            by_cases hi : (i : ℕ) < out
            · simpa [hi] using h1 ⟨i, hi⟩
            · simp only [hi, ↓reduceDIte]
              have heq : (⟨out + ((i : ℕ) - out), by omega⟩ : Fin w) = i :=
                Fin.ext (by dsimp; omega)
              simpa [heq] using h2 ⟨(i : ℕ) - out, by omega⟩
          · rintro rfl
            refine ⟨fun i => ?_, fun j => ?_⟩
            · simp [bitAppend_apply, i.2]
            · simp only [Function.comp_apply, Fin.cast_mk, bitAppend_apply]
              have hnot : ¬(out + (j : ℕ) < out) := by omega
              simp only [hnot, ↓reduceDIte]
              exact congrArg t (Fin.ext (by dsimp; omega))
        simp [hiff]
      simp only [Matrix.mul_apply, kroneckerMap_apply, conjTranspose_apply, hDT]
      rw [Finset.sum_eq_single (vA2, vB2)]
      · rw [Finset.sum_eq_single (vA1, vB1)]
        · simp only [vA1, vB1, vA2, vB2, ↓reduceIte, mul_one, one_mul, star_one, Finset.sum_mul]
          rw [Finset.sum_comm]
        · rintro ⟨xA, xB⟩ _ hne
          by_cases hA : xA = vA1
          · have hB : xB ≠ vB1 := fun hb => hne (Prod.ext hA hb)
            simp [vA1, vB1, hA, hB]
          · simp [vA1, hA]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rintro ⟨xA, xB⟩ _ hne
        by_cases hA : xA = vA2
        · have hB : xB ≠ vB2 := fun hb => hne (Prod.ext hA hb)
          simp [vA2, vB2, hA, hB]
        · simp [vA2, hA]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hK_prod :
        (C.transcriptKrausA C.rounds le_rfl tr ⊗ₖ C.transcriptKrausB C.rounds le_rfl tr) *
          ((attachZeroMatrix nA C.tA ⊗ₖ attachZeroMatrix nB C.tB) * ρ *
            (attachZeroMatrix nA C.tA ⊗ₖ attachZeroMatrix nB C.tB)ᴴ) *
          (C.transcriptKrausA C.rounds le_rfl tr ⊗ₖ C.transcriptKrausB C.rounds le_rfl tr)ᴴ =
        ((C.transcriptKrausA C.rounds le_rfl tr * attachZeroMatrix nA C.tA) ⊗ₖ
            (C.transcriptKrausB C.rounds le_rfl tr * attachZeroMatrix nB C.tB)) * ρ *
          ((C.transcriptKrausA C.rounds le_rfl tr * attachZeroMatrix nA C.tA) ⊗ₖ
            (C.transcriptKrausB C.rounds le_rfl tr * attachZeroMatrix nB C.tB))ᴴ := by
      have h1 : (C.transcriptKrausA C.rounds le_rfl tr * attachZeroMatrix nA C.tA) ⊗ₖ
            (C.transcriptKrausB C.rounds le_rfl tr * attachZeroMatrix nB C.tB) =
          (C.transcriptKrausA C.rounds le_rfl tr ⊗ₖ C.transcriptKrausB C.rounds le_rfl tr) *
            (attachZeroMatrix nA C.tA ⊗ₖ attachZeroMatrix nB C.tB) :=
        (kronecker_mul _ _ _ _).symm
      rw [h1, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hK_prod, hmul_entry]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    have hKA_att : ∀ (M : Matrix (Fin (nA + C.tA) → Bool) (Fin (nA + C.tA) → Bool) ℂ) x y,
        (M * attachZeroMatrix nA C.tA) x y = M x (bitAppend y (fun _ => false)) := by
      intro M x y
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (bitAppend y (fun _ => false))]
      · simp [attachZeroMatrix_apply]
      · intro z _ hne; simp [attachZeroMatrix_apply, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hKB_att : ∀ (M : Matrix (Fin (nB + C.tB) → Bool) (Fin (nB + C.tB) → Bool) ℂ) x y,
        (M * attachZeroMatrix nB C.tB) x y = M x (bitAppend y (fun _ => false)) := by
      intro M x y
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (bitAppend y (fun _ => false))]
      · simp [attachZeroMatrix_apply]
      · intro z _ hne; simp [attachZeroMatrix_apply, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp only [kroneckerMap_apply, hKA_att, hKB_att]
  -- Now evaluate LHS via `hpad_sum` and `matrix_deferredPrefix_apply`
  have hlhs_eval : ∀ (aTr : Fin (nA + C.tA - outA) → Bool) (bTr : Fin (nB + C.tB - outB) → Bool)
      (comm : Fin C.c → Bool) (tr : LOCCTranscript C.rounds C.c),
      (U * C.padInputState ρ * Uᴴ)
          (C.deferredOutputEquiv.symm ((a₁, b₁), (aTr, bTr, comm, tr)))
          (C.deferredOutputEquiv.symm ((a₂, b₂), (aTr, bTr, comm, tr))) =
        if comm = lastCommBit C.rounds tr then
          ∑ p₁ : (Fin nA → Bool) × (Fin nB → Bool),
            ∑ p₂ : (Fin nA → Bool) × (Fin nB → Bool),
              (C.transcriptKrausA C.rounds le_rfl tr
                  (bitAppend a₁ aTr ∘ Fin.cast (by have := C.houtA; omega))
                  (bitAppend p₁.1 (fun _ => false)) *
                C.transcriptKrausB C.rounds le_rfl tr
                  (bitAppend b₁ bTr ∘ Fin.cast (by have := C.houtB; omega))
                  (bitAppend p₁.2 (fun _ => false))) *
              ρ p₁ p₂ *
              star (C.transcriptKrausA C.rounds le_rfl tr
                  (bitAppend a₂ aTr ∘ Fin.cast (by have := C.houtA; omega))
                  (bitAppend p₂.1 (fun _ => false)) *
                C.transcriptKrausB C.rounds le_rfl tr
                  (bitAppend b₂ bTr ∘ Fin.cast (by have := C.houtB; omega))
                  (bitAppend p₂.2 (fun _ => false)))
        else 0 := by
    intro aTr bTr comm tr
    rw [hpad_sum]
    have hprops : ∀ (aO : Fin outA → Bool) (bO : Fin outB → Bool),
        let y := C.deferredOutputEquiv.symm ((aO, bO), (aTr, bTr, comm, tr))
        C.extractAA y = (bitAppend aO aTr ∘ Fin.cast (by have := C.houtA; omega)) ∧
        C.extractBB y = (bitAppend bO bTr ∘ Fin.cast (by have := C.houtB; omega)) ∧
        C.extractComm y = comm ∧
        C.extractTranscript C.rounds le_rfl y = tr := by
      intro aO bO
      have hrt := C.deferredOutputEquiv.apply_symm_apply ((aO, bO), (aTr, bTr, comm, tr))
      have h1 : ∀ i : Fin outA,
          C.extractAA (C.deferredOutputEquiv.symm ((aO, bO), (aTr, bTr, comm, tr)))
            ⟨i, by have := C.houtA; omega⟩ = aO i :=
        fun i => congrFun (congrArg (fun q => q.1.1) hrt) i
      have h2 : ∀ j : Fin outB,
          C.extractBB (C.deferredOutputEquiv.symm ((aO, bO), (aTr, bTr, comm, tr)))
            ⟨j, by have := C.houtB; omega⟩ = bO j :=
        fun j => congrFun (congrArg (fun q => q.1.2) hrt) j
      have h3 : ∀ i : Fin (nA + C.tA - outA),
          C.extractAA (C.deferredOutputEquiv.symm ((aO, bO), (aTr, bTr, comm, tr)))
            ⟨outA + i, by have := C.houtA; omega⟩ = aTr i :=
        fun i => congrFun (congrArg (fun q => q.2.1) hrt) i
      have h4 : ∀ j : Fin (nB + C.tB - outB),
          C.extractBB (C.deferredOutputEquiv.symm ((aO, bO), (aTr, bTr, comm, tr)))
            ⟨outB + j, by have := C.houtB; omega⟩ = bTr j :=
        fun j => congrFun (congrArg (fun q => q.2.2.1) hrt) j
      have h5 : C.extractComm (C.deferredOutputEquiv.symm ((aO, bO), (aTr, bTr, comm, tr))) =
          comm := congrArg (fun q => q.2.2.2.1) hrt
      have h6 : C.extractTranscript C.rounds le_rfl
          (C.deferredOutputEquiv.symm ((aO, bO), (aTr, bTr, comm, tr))) = tr :=
        congrArg (fun q => q.2.2.2.2) hrt
      refine ⟨funext fun i => ?_, funext fun j => ?_, h5, h6⟩
      · simp only [Function.comp_apply, bitAppend_apply, Fin.val_cast]
        by_cases hi : (i : ℕ) < outA
        · simpa [hi] using h1 ⟨i, hi⟩
        · simp only [hi, ↓reduceDIte]
          have heq : (⟨outA + ((i : ℕ) - outA), by have := C.houtA; omega⟩ : Fin (nA + C.tA)) =
              i := Fin.ext (by dsimp; omega)
          simpa [heq] using h3 ⟨(i : ℕ) - outA, by have := C.houtA; omega⟩
      · simp only [Function.comp_apply, bitAppend_apply, Fin.val_cast]
        by_cases hj : (j : ℕ) < outB
        · simpa [hj] using h2 ⟨j, hj⟩
        · simp only [hj, ↓reduceDIte]
          have heq : (⟨outB + ((j : ℕ) - outB), by have := C.houtB; omega⟩ : Fin (nB + C.tB)) =
              j := Fin.ext (by dsimp; omega)
          simpa [heq] using h4 ⟨(j : ℕ) - outB, by have := C.houtB; omega⟩
    obtain ⟨hAA1, hBB1, hC1, hT1⟩ := hprops a₁ b₁
    obtain ⟨hAA2, hBB2, hC2, hT2⟩ := hprops a₂ b₂
    have hvac : ∀ (y : Fin C.deferredWidth → Bool) (w : Fin C.deferredWidth),
        nA + nB + C.tA + C.tB + C.c + 2 * C.rounds * C.c ≤ w → y w = false := by
      intro y w hw; have := C.deferredWidth_eq; have := w.2; omega
    have hUeval : ∀ (aO : Fin outA → Bool) (bO : Fin outB → Bool)
        (p : (Fin nA → Bool) × (Fin nB → Bool)),
        U (C.deferredOutputEquiv.symm ((aO, bO), (aTr, bTr, comm, tr)))
          (bitAppend (bitAppend p.1 p.2) (fun _ : Fin (C.deferredWidth - (nA + nB)) => false) ∘
            Fin.cast (by rw [LOCCCircuit.deferredWidth_eq]; omega)) =
        if comm = lastCommBit C.rounds tr then
          C.transcriptKrausA C.rounds le_rfl tr
              (bitAppend aO aTr ∘ Fin.cast (by have := C.houtA; omega))
              (bitAppend p.1 (fun _ => false)) *
            C.transcriptKrausB C.rounds le_rfl tr
              (bitAppend bO bTr ∘ Fin.cast (by have := C.houtB; omega))
              (bitAppend p.2 (fun _ => false))
        else 0 := by
      intro aO bO p
      obtain ⟨hAA, hBB, hC, hT⟩ := hprops aO bO
      have hx0 : ∀ w : Fin C.deferredWidth, nA + nB ≤ (w : ℕ) →
          (bitAppend (bitAppend p.1 p.2) (fun _ : Fin (C.deferredWidth - (nA + nB)) => false) ∘
            Fin.cast (by rw [LOCCCircuit.deferredWidth_eq]; omega)) w = false := by
        intro w hw
        simp only [Function.comp_apply, bitAppend_apply, Fin.val_cast]
        have hnot : ¬((w : ℕ) < nA + nB) := by omega
        simp [hnot]
      have hU := C.matrix_deferredPrefix_apply C.rounds le_rfl
        (C.deferredOutputEquiv.symm ((aO, bO), (aTr, bTr, comm, tr))) _ hx0
      dsimp only [U]; rw [LOCCCircuit.deferredGates_eq]
      rw [hU, hAA, hBB, hC, hT]
      have hW : nA + nB ≤ C.deferredWidth := by rw [LOCCCircuit.deferredWidth_eq]; omega
      have hA_eq : (fun i : Fin nA =>
          (bitAppend (bitAppend p.1 p.2) (fun _ : Fin (C.deferredWidth - (nA + nB)) => false) ∘
            Fin.cast (by omega : C.deferredWidth = (nA + nB) + (C.deferredWidth - (nA + nB))))
            ⟨i, by omega⟩) = p.1 := by
        funext i; simp only [Function.comp_apply, bitAppend_apply, Fin.val_cast]
        have h1 : (i : ℕ) < nA + nB := by omega
        simp [h1, i.2]
      have hB_eq : (fun j : Fin nB =>
          (bitAppend (bitAppend p.1 p.2) (fun _ : Fin (C.deferredWidth - (nA + nB)) => false) ∘
            Fin.cast (by omega : C.deferredWidth = (nA + nB) + (C.deferredWidth - (nA + nB))))
            ⟨nA + j, by omega⟩) = p.2 := by
        funext j; simp only [Function.comp_apply, bitAppend_apply, Fin.val_cast]
        have h1 : nA + (j : ℕ) < nA + nB := by omega
        have h2 : ¬(nA + (j : ℕ) < nA) := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact congrArg p.2 (Fin.ext (by dsimp; omega))
      rw [hA_eq, hB_eq]
      by_cases hc : comm = lastCommBit C.rounds tr
      · rw [ite_eq_left ⟨hc, hvac _⟩, ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc h.1), ite_eq_right hc]
    conv_lhs =>
      rw [Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by
        rw [hUeval a₁ b₁ p₁, hUeval a₂ b₂ p₂]]
    by_cases hc : comm = lastCommBit C.rounds tr
    · rw [ite_eq_left hc]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
      rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc]
      exact Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => by
        rw [ite_eq_right hc, zero_mul, zero_mul]
  -- Collapse the `comm` sum and reorder `(aTr, bTr, tr)` to `(tr, aTr, bTr)`
  have hcoll_comm : ∀ (aTr : Fin (nA + C.tA - outA) → Bool) (bTr : Fin (nB + C.tB - outB) → Bool),
      ∑ comm : Fin C.c → Bool, ∑ tr : LOCCTranscript C.rounds C.c,
        (if comm = lastCommBit C.rounds tr then
          ∑ p₁ : (Fin nA → Bool) × (Fin nB → Bool),
            ∑ p₂ : (Fin nA → Bool) × (Fin nB → Bool),
              (C.transcriptKrausA C.rounds le_rfl tr
                  (bitAppend a₁ aTr ∘ Fin.cast (by have := C.houtA; omega))
                  (bitAppend p₁.1 (fun _ => false)) *
                C.transcriptKrausB C.rounds le_rfl tr
                  (bitAppend b₁ bTr ∘ Fin.cast (by have := C.houtB; omega))
                  (bitAppend p₁.2 (fun _ => false))) *
              ρ p₁ p₂ *
              star (C.transcriptKrausA C.rounds le_rfl tr
                  (bitAppend a₂ aTr ∘ Fin.cast (by have := C.houtA; omega))
                  (bitAppend p₂.1 (fun _ => false)) *
                C.transcriptKrausB C.rounds le_rfl tr
                  (bitAppend b₂ bTr ∘ Fin.cast (by have := C.houtB; omega))
                  (bitAppend p₂.2 (fun _ => false)))
        else 0) =
      ∑ tr : LOCCTranscript C.rounds C.c,
        ∑ p₁ : (Fin nA → Bool) × (Fin nB → Bool),
          ∑ p₂ : (Fin nA → Bool) × (Fin nB → Bool),
            (C.transcriptKrausA C.rounds le_rfl tr
                (bitAppend a₁ aTr ∘ Fin.cast (by have := C.houtA; omega))
                (bitAppend p₁.1 (fun _ => false)) *
              C.transcriptKrausB C.rounds le_rfl tr
                (bitAppend b₁ bTr ∘ Fin.cast (by have := C.houtB; omega))
                (bitAppend p₁.2 (fun _ => false))) *
            ρ p₁ p₂ *
            star (C.transcriptKrausA C.rounds le_rfl tr
                (bitAppend a₂ aTr ∘ Fin.cast (by have := C.houtA; omega))
                (bitAppend p₂.1 (fun _ => false)) *
              C.transcriptKrausB C.rounds le_rfl tr
                (bitAppend b₂ bTr ∘ Fin.cast (by have := C.houtB; omega))
                (bitAppend p₂.2 (fun _ => false))) := by
    intro aTr bTr
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tr _ => ?_
    rw [Finset.sum_eq_single (lastCommBit C.rounds tr)]
    · simp
    · intro comm _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  calc
    ∑ aTr : Fin (nA + C.tA - outA) → Bool, ∑ bTr : Fin (nB + C.tB - outB) → Bool,
        ∑ comm : Fin C.c → Bool, ∑ tr : LOCCTranscript C.rounds C.c,
          (U * C.padInputState ρ * Uᴴ)
            (C.deferredOutputEquiv.symm ((a₁, b₁), (aTr, bTr, comm, tr)))
            (C.deferredOutputEquiv.symm ((a₂, b₂), (aTr, bTr, comm, tr)))
      = ∑ aTr : Fin (nA + C.tA - outA) → Bool, ∑ bTr : Fin (nB + C.tB - outB) → Bool,
          ∑ tr : LOCCTranscript C.rounds C.c,
            ∑ p₁ : (Fin nA → Bool) × (Fin nB → Bool),
              ∑ p₂ : (Fin nA → Bool) × (Fin nB → Bool),
                (C.transcriptKrausA C.rounds le_rfl tr
                    (bitAppend a₁ aTr ∘ Fin.cast (by have := C.houtA; omega))
                    (bitAppend p₁.1 (fun _ => false)) *
                  C.transcriptKrausB C.rounds le_rfl tr
                    (bitAppend b₁ bTr ∘ Fin.cast (by have := C.houtB; omega))
                    (bitAppend p₁.2 (fun _ => false))) *
                ρ p₁ p₂ *
                star (C.transcriptKrausA C.rounds le_rfl tr
                    (bitAppend a₂ aTr ∘ Fin.cast (by have := C.houtA; omega))
                    (bitAppend p₂.1 (fun _ => false)) *
                  C.transcriptKrausB C.rounds le_rfl tr
                    (bitAppend b₂ bTr ∘ Fin.cast (by have := C.houtB; omega))
                    (bitAppend p₂.2 (fun _ => false))) := by
        refine Finset.sum_congr rfl fun aTr _ => Finset.sum_congr rfl fun bTr _ => ?_
        rw [← hcoll_comm aTr bTr]
        exact Finset.sum_congr rfl fun comm _ => Finset.sum_congr rfl fun tr _ =>
          hlhs_eval aTr bTr comm tr
    _ = ∑ tr : LOCCTranscript C.rounds C.c,
          ∑ aTr : Fin (nA + C.tA - outA) → Bool, ∑ bTr : Fin (nB + C.tB - outB) → Bool,
            ∑ p₁ : (Fin nA → Bool) × (Fin nB → Bool),
              ∑ p₂ : (Fin nA → Bool) × (Fin nB → Bool),
                (C.transcriptKrausA C.rounds le_rfl tr
                    (bitAppend a₁ aTr ∘ Fin.cast (by have := C.houtA; omega))
                    (bitAppend p₁.1 (fun _ => false)) *
                  C.transcriptKrausB C.rounds le_rfl tr
                    (bitAppend b₁ bTr ∘ Fin.cast (by have := C.houtB; omega))
                    (bitAppend p₁.2 (fun _ => false))) *
                ρ p₁ p₂ *
                star (C.transcriptKrausA C.rounds le_rfl tr
                    (bitAppend a₂ aTr ∘ Fin.cast (by have := C.houtA; omega))
                    (bitAppend p₂.1 (fun _ => false)) *
                  C.transcriptKrausB C.rounds le_rfl tr
                    (bitAppend b₂ bTr ∘ Fin.cast (by have := C.houtB; omega))
                    (bitAppend p₂.2 (fun _ => false))) := by
        conv_lhs =>
          arg 2; ext aTr
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = _ := (Finset.sum_congr rfl fun tr _ => hrhs_reidx tr).symm


end LOCCDeferred

end Papers.arxiv_2504_15025
