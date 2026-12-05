module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.BH08Verifier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 5: Exponential Density of Quantum Hard Instances for `SAT` (BH08)

This module formalizes **Theorem 5** of Buhrman–Galke–Meichanetzidis (`arXiv:2510.01953`),
following Buhrman–Hitchcock (2008):
1. Class inclusions and separations (`BQP_subset_QCMAPoly`,
   `not_NP_subset_BQP_of_not_coNP_subset_QCMAPoly`, and
   `UNSAT_not_mem_QCMAPoly_of_not_coNP_subset_QCMAPoly`).
2. Construction and correctness of the `QCMA/poly` verifier from any small-hard-set
   cover given by `bh08_greedy_cover` (`bh08_greedy_cover_verifier`).
3. **Theorem 5** (`bh08_sat_hard_density_of_not_coNP_subset_QCMAPoly`,
   `bh08_sat_hard_density_seq_of_not_coNP_subset_QCMAPoly`, `theorem5`): assuming
   `coNP ⊈ QCMA/poly`, there is `δ > 0` (`δ = 1 / 32`) such that for every polytime-computable
   unary bound `t` and fixed bias `ε₀ > 0`, for infinitely many length thresholds `n`, at least
   `2 ^ (n ^ δ)` strings `x` of length `≤ n` satisfy `⌈|x|^δ⌉ ≤ Qic^t_{ε₀}(x : SAT)`.
4. Explicit ground non-vacuity witnesses (`theorem5_ground_witness`).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM GateCode Finset

/-! ### Section 1: `BQP ⊆ QCMA/poly`, `NP ⊆ BQP → coNP ⊆ QCMA/poly`, and `UNSAT` Completeness -/

/-- `BQP ⊆ QCMA/poly` for any instance encoding `enc`. -/
theorem BQP_subset_QCMAPoly {α : Type} (enc : α ↪ List Bool) :
    BQP enc ⊆ QCMAPoly enc := by
  intro A ⟨F, hF⟩
  refine ⟨0, 0, fun _ => [], F, fun n => by simp, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · refine ⟨[], by simp, ?_⟩
    simpa using (hF a).1 ha
  · intro w hw
    have hnil : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    subst hnil
    simpa using (hF a).2 ha

/-- `coNP ⊈ QCMA/poly` is at least as strong as `NP ⊈ BQP`: if `NP ⊆ BQP` on binary strings,
then `coNP ⊆ QCMA/poly` on binary strings. -/
theorem not_NP_subset_BQP_of_not_coNP_subset_QCMAPoly
    (hcoNP : ¬ coNP encBits ⊆ QCMAPoly encBits) : ¬ NP encBits ⊆ BQP encBits := by
  intro hNP
  apply hcoNP
  intro A hA
  have hAc_BQP : Aᶜ ∈ BQP encBits := hNP (mem_coNP.mp hA)
  have hA_BQP : A ∈ BQP encBits := by simpa [compl_compl] using compl_mem_BQP hAc_BQP
  exact BQP_subset_QCMAPoly encBits hA_BQP

private lemma polynomial_nat_mono (p : Polynomial ℕ) : Monotone (fun n => p.eval n) := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp₁ hp₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

private lemma unTot_eq_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (hf_ge : ∀ n, n ≤ f n)
    (n : ℕ) :
    ((List.range (f n + 1)).filter fun k => decide (f k = f n)).headD 0 = n := by
  have hn_lt : n < f n + 1 := Nat.lt_succ_of_le (hf_ge n)
  set xs := (List.range (f n + 1)).filter fun k => decide (f k = f n)
  have hmem : ∀ k, k ∈ xs ↔ k = n := fun k => by
    simp only [xs, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => hf.injective h.2, fun h => by subst h; exact ⟨hn_lt, rfl⟩⟩
  have hnd : xs.Nodup := List.nodup_range.filter _
  have hxs : xs = [n] := by
    cases h : xs with
    | nil => exact absurd ((hmem n).mpr rfl) (by simp [h])
    | cons a l =>
      have ha : a = n := (hmem a).mp (by simp [h])
      rcases ha with rfl
      have hl : l = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro b hb
        have hbm : b = a := (hmem b).mp (by simp [h, hb])
        rw [h] at hnd
        exact (List.nodup_cons.mp hnd).1 (hbm ▸ hb)
      rcases hl with rfl
      rfl
  change xs.headD 0 = n
  rw [hxs]
  rfl

private theorem isClassical_bitWriterStep' {N inLen outLen outStart blkStart j : ℕ}
    (hj : j < outLen) (hblk : outStart + outLen ≤ blkStart) (hin : inLen ≤ outStart)
    {c : List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hN : blkStart + (2 * inLen + 1 + outLen + c.1.length + 1) ≤ N) :
    IsClassical N (bitWriterStep inLen outLen outStart blkStart j c) := by
  set S := 2 * inLen + 1 + outLen
  set Z := S + c.1.length
  set selNot := (List.range j).map fun r => (false, blkStart + 2 * inLen + 1 + r, [])
  have hfr : IsClassical N (NPVerifier.frameCodes inLen 0 blkStart) :=
    NPVerifier.isClassical_frameCodes (by omega) (by omega)
  have hsel : IsClassical N selNot := by
    intro g hg
    obtain ⟨r, hr, rfl⟩ := by
      simpa only [selNot, List.mem_map, List.mem_range, @eq_comm GateCode _ g] using hg
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  have hrev_in : IsClassical (Z + 1) (Reversible.codes S Z c.1) :=
    Reversible.isClassical_codes (by omega) (by omega)
  have hrev : IsClassical N ((Reversible.codes S Z c.1).map (shift blkStart)) := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hrev_in g₀ hg₀).1, (hrev_in g₀ hg₀).2.shift (by omega)⟩
  have hfwd : IsClassical N
      (NPVerifier.frameCodes inLen 0 blkStart ++ selNot ++
        (Reversible.codes S Z c.1).map (shift blkStart)) :=
    IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hfr, hsel⟩, hrev⟩
  have hcnot : IsClassical N
      [(false, outStart + j, [blkStart + Reversible.outQubit Z (c.2.getD 0 0)])] := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    have hout_le : Reversible.outQubit Z (c.2.getD 0 0) ≤ Z := min_le_left _ _
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp; omega
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> omega
  exact IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hfwd, hcnot⟩, hfwd.reverse⟩

private theorem isClassical_polyMultiBitWriterCodes' {N inLen outLen outStart blkStart : ℕ}
    (hblk : outStart + outLen ≤ blkStart) (hin : inLen ≤ outStart)
    {c : List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hN : blkStart + (2 * inLen + 1 + outLen + c.1.length + 1) ≤ N) :
    IsClassical N (polyMultiBitWriterCodes inLen outLen outStart blkStart c) :=
  IsClassical.flatMap fun _ hj =>
    isClassical_bitWriterStep' (List.mem_range.mp hj) hblk hin hN

private theorem polyMultiBitWriterCodes_no_touch_lt {inLen outLen outStart blkStart j : ℕ}
    (hblk : outStart ≤ blkStart)
    {c : List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    {g : GateCode} (hg : g ∈ bitWriterStep inLen outLen outStart blkStart j c) :
    outStart ≤ g.target := by
  rw [bitWriterStep_eq, List.mem_append, List.mem_append, List.mem_singleton,
    List.mem_reverse] at hg
  have hfwd_ge : ∀ g₀ ∈ NPVerifier.frameCodes inLen 0 blkStart ++
      ((List.range j).map fun r => (false, blkStart + 2 * inLen + 1 + r, [])) ++
      (Reversible.codes (2 * inLen + 1 + outLen)
        (2 * inLen + 1 + outLen + c.1.length) c.1).map (shift blkStart),
      outStart ≤ g₀.target := by
    intro g₀ hg₀
    simp only [List.mem_append, NPVerifier.mem_frameCodes, List.mem_map] at hg₀
    rcases hg₀ with ((⟨i, _, rfl | rfl⟩ | ⟨j', hj', _⟩) | ⟨r, _, rfl⟩) | ⟨g₁, _, rfl⟩
    · simp only [GateCode.target]; omega
    · simp only [GateCode.target]; omega
    · simp at hj'
    · simp only [GateCode.target]; omega
    · simp only [shift, GateCode.target]; omega
  rcases hg with (hg | rfl) | hg
  · exact hfwd_ge g hg
  · simp only [GateCode.target]; omega
  · exact hfwd_ge g hg

private theorem readBit_classicalRun_polyMultiBitWriterCodes_lt
    {N inLen outLen outStart blkStart : ℕ} (hblk : outStart ≤ blkStart)
    {c : List (Circuits.Boolean.Op × List ℕ) × List ℕ} {X : Fin N → Bool} {q : ℕ}
    (hq : q < outStart) :
    readBit (classicalRun (polyMultiBitWriterCodes inLen outLen outStart blkStart c) X) q =
      readBit X q := by
  refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
  obtain ⟨j, _, hgj⟩ := List.mem_flatMap.mp hg
  have hge := polyMultiBitWriterCodes_no_touch_lt hblk hgj
  omega

/-- If `UNSAT ∈ QCMA/poly` (with `encCNF`), then `coNP ⊆ QCMA/poly` (with `encBits`) via
Cook–Levin padding reduction preserving polynomial advice and witness lengths. -/
theorem UNSAT_not_mem_QCMAPoly_of_not_coNP_subset_QCMAPoly
    (hcoNP : ¬ coNP encBits ⊆ QCMAPoly encBits) :
    UNSAT ∉ QCMAPoly encCNF := by
  intro hU
  apply hcoNP
  intro A hA
  obtain ⟨p, q, adv, V, hAdvLen, hV⟩ := hU
  obtain ⟨r, hr_poly, hr_iff⟩ := CookLevin.SAT_npHard encBits Aᶜ (mem_coNP.mp hA)
  have hr_iff_unsat : ∀ x : List Bool, x ∈ A ↔ r x ∈ UNSAT := fun x => by
    have hx := hr_iff x
    rw [Set.mem_compl_iff] at hx
    rw [mem_UNSAT, ← mem_SAT]
    tauto
  obtain ⟨c_r, d_r, hcr⟩ := hr_poly.polyBounded_length.exists_le
  let M : ℕ → ℕ := fun n => c_r * (n + 1) ^ d_r + 231
  have hM_poly : ComputableInPolyTime M encUnary encUnary :=
    ((ComputableInPolyTime.const c_r).unary_mul'
      ((ComputableInPolyTime.unary_pow d_r).comp
        (ComputableInPolyTime.id'.unary_add' (.const 1)))).unary_add' (.const 231)
  let mPoly : Polynomial ℕ :=
    Polynomial.C c_r * (Polynomial.X + Polynomial.C 1) ^ d_r + Polynomial.C 231
  have hmPoly_eval : ∀ n, mPoly.eval n = M n := fun n => by
    simp [mPoly, M]
  let q' : Polynomial ℕ := q.comp mPoly
  let p' : Polynomial ℕ := p.comp mPoly
  have hq'_eval : ∀ n, q'.eval n = q.eval (M n) := fun n => by
    simp [q', Polynomial.eval_comp, hmPoly_eval]
  have hp'_eval : ∀ n, p'.eval n = p.eval (M n) := fun n => by
    simp [p', Polynomial.eval_comp, hmPoly_eval]
  let adv' : ℕ → List Bool := fun n => adv (M n)
  have hAdvLen' : ∀ n, (adv' n).length = q'.eval n := fun n => by
    dsimp [adv']
    rw [hq'_eval, hAdvLen (M n)]
  let rPad : List Bool → CNF ℕ := fun x => padCNFTo (r x) (M x.length)
  have hrPad_poly : ComputableInPolyTime rPad encBits encCNF :=
    computableInPolyTime_padCNFTo hr_poly
      (hM_poly.comp ComputableInPolyTime.length_bits)
  have hrPad_len : ∀ x, (encCNF (rPad x)).length = M x.length := fun x =>
    length_encCNF_padCNFTo (by dsimp [M]; exact Nat.add_le_add_right (hcr x) 231)
  have hrPad_iff : ∀ x, x ∈ A ↔ rPad x ∈ UNSAT := fun x => by
    rw [hr_iff_unsat x, mem_UNSAT, mem_UNSAT, ← mem_SAT, ← mem_SAT, mem_SAT_padCNFTo_iff]
  let evalBit : List Bool × List Bool → Bool := fun pr =>
    (encCNF (rPad pr.1)).getD (pr.2.count true) false
  have heval_poly : ComputableInPolyTime evalBit (encPair encBits encBits) encBool := by
    have hcnf_bits : ComputableInPolyTime (fun pr : List Bool × List Bool => encCNF (rPad pr.1))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.encoding_comp (hrPad_poly.comp (.fst _ _))
    have hcnt : ComputableInPolyTime (fun pr : List Bool × List Bool => pr.2.count true)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.bitsCountWithInput (.snd _ _) (.const true)
    exact ComputableInPolyTime.bitsGetDWithInput hcnf_bits hcnt false
  obtain ⟨circuits, hcirc_code, hcirc_correct⟩ := CircuitValue.exists_uniformCircuits heval_poly
  let tot : ℕ → ℕ := fun n => n + q'.eval n + p'.eval n
  have htot_strict : StrictMono tot := fun a b hab => by
    have h1 := polynomial_nat_mono q' hab.le
    have h2 := polynomial_nat_mono p' hab.le
    dsimp only at h1 h2
    dsimp only [tot]
    omega
  have htot_ge : ∀ n, n ≤ tot n := fun n => by dsimp [tot]; omega
  let unTot : ℕ → ℕ := fun N =>
    ((List.range (N + 1)).filter fun k => decide (tot k = N)).headD 0
  have hunTot_tot : ∀ n, unTot (tot n) = n := fun n => unTot_eq_of_strictMono htot_strict htot_ge n
  have htot_poly : ComputableInPolyTime tot encUnary encUnary := by
    have hq_poly : ComputableInPolyTime (fun n => q'.eval n) encUnary encUnary :=
      ComputableInPolyTime.unary_eval q'
    have hp_poly : ComputableInPolyTime (fun n => p'.eval n) encUnary encUnary :=
      ComputableInPolyTime.unary_eval p'
    exact (ComputableInPolyTime.id'.unary_add' hq_poly).unary_add' hp_poly
  have hunTot_poly : ComputableInPolyTime unTot encUnary encUnary := by
    have hrng := ComputableInPolyTime.range.comp (ComputableInPolyTime.id'.unary_add' (.const 1))
    have hfilt : ComputableInPolyTime
        (fun N : ℕ => (List.range (N + 1)).filter fun k => decide (tot k = N))
        encUnary (encList encUnary) :=
      ComputableInPolyTime.filterWithInput hrng
        ((htot_poly.comp (.snd _ _)).decide_eq' (.fst _ _))
    exact (ComputableInPolyTime.headD 0).comp hfilt
  let inLenOf : ℕ → ℕ := fun N => unTot N
  let qpLenOf : ℕ → ℕ := fun N => q'.eval (unTot N) + p'.eval (unTot N)
  let outLenOf : ℕ → ℕ := fun N => M (unTot N)
  let vArgOf : ℕ → ℕ := fun N => outLenOf N + qpLenOf N
  let outStartOf : ℕ → ℕ := fun N => max N (inLenOf N + qpLenOf N)
  let blkStartOf : ℕ → ℕ := fun N => outStartOf N + outLenOf N
  let circOf : ℕ → List (Circuits.Boolean.Op × List ℕ) × List ℕ := fun N =>
    (circuits (2 * inLenOf N + 1 + outLenOf N)).code
  let simStartOf : ℕ → ℕ := fun N =>
    blkStartOf N + (2 * inLenOf N + 1 + outLenOf N + (circOf N).1.length + 1)
  let totalW : ℕ → ℕ := fun N => simStartOf N + V.width (vArgOf N)
  have hqpLen_poly : ComputableInPolyTime qpLenOf encUnary encUnary := by
    have hq_poly : ComputableInPolyTime (fun n => q'.eval n) encUnary encUnary :=
      ComputableInPolyTime.unary_eval q'
    have hp_poly : ComputableInPolyTime (fun n => p'.eval n) encUnary encUnary :=
      ComputableInPolyTime.unary_eval p'
    exact (hq_poly.comp hunTot_poly).unary_add' (hp_poly.comp hunTot_poly)
  have houtLen_poly : ComputableInPolyTime outLenOf encUnary encUnary := hM_poly.comp hunTot_poly
  have hvArg_poly : ComputableInPolyTime vArgOf encUnary encUnary :=
    houtLen_poly.unary_add' hqpLen_poly
  have houtStart_poly : ComputableInPolyTime outStartOf encUnary encUnary := by
    have hsum := hunTot_poly.unary_add' hqpLen_poly
    have hlt := ComputableInPolyTime.unary_lt.comp (ComputableInPolyTime.id'.prod hsum)
    exact (ComputableInPolyTime.ite' hlt hsum .id').of_enc_eq fun N => by
      dsimp only [outStartOf, inLenOf]
      by_cases h : N < unTot N + qpLenOf N
      · simp [h, max_eq_right h.le]
      · simp [h, max_eq_left (Nat.le_of_not_lt h)]
  have hblkStart_poly : ComputableInPolyTime blkStartOf encUnary encUnary :=
    houtStart_poly.unary_add' houtLen_poly
  have harg_poly : ComputableInPolyTime (fun N => 2 * inLenOf N + 1 + outLenOf N)
      encUnary encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul' hunTot_poly).unary_add' (.const 1)).unary_add'
      houtLen_poly
  have hc_poly : ComputableInPolyTime circOf encUnary Circuits.Boolean.encCode :=
    hcirc_code.comp harg_poly
  have hsimStart_poly : ComputableInPolyTime simStartOf encUnary encUnary :=
    hblkStart_poly.unary_add'
      ((harg_poly.unary_add' ((ComputableInPolyTime.length_list _).comp hc_poly.fst')).unary_add'
        (.const 1))
  let G : UniformCircuitFamily := {
    width := totalW
    gates N :=
      polyMultiBitWriterCodes (inLenOf N) (outLenOf N) (outStartOf N) (blkStartOf N) (circOf N) ++
        copyRangeCodes (outStartOf N) (simStartOf N) (outLenOf N) ++
        copyRangeCodes (inLenOf N) (simStartOf N + outLenOf N) (qpLenOf N) ++
        ((V.gates (vArgOf N)).map (shift (simStartOf N)) ++ swapCodes (simStartOf N))
    computableInPolyTime_width := hsimStart_poly.unary_add'
      (V.computableInPolyTime_width.comp hvArg_poly)
    computableInPolyTime_gates := by
      have hw := computableInPolyTime_polyMultiBitWriterCodes (enc := encUnary)
        hunTot_poly houtLen_poly houtStart_poly hblkStart_poly hc_poly
      have hcp1 := computableInPolyTime_copyRangeCodes houtStart_poly hsimStart_poly houtLen_poly
      have hcp2 := computableInPolyTime_copyRangeCodes hunTot_poly
        (hsimStart_poly.unary_add' houtLen_poly) hqpLen_poly
      have hV_g := V.computableInPolyTime_gates.comp hvArg_poly
      have hshift : ComputableInPolyTime (fun pr : ℕ × GateCode => shift pr.1 pr.2)
          (encPair encUnary encGateCode) encGateCode := by
        unfold shift; fun_prop
      have hmap := ComputableInPolyTime.mapWithInput
        (f := fun (N : ℕ) (g : GateCode) => shift (simStartOf N) g) hV_g
        (hshift.comp ((hsimStart_poly.comp (.fst encUnary encGateCode)).prod
          (.snd encUnary encGateCode)))
      have hswap : ComputableInPolyTime (fun N => swapCodes (simStartOf N))
          encUnary (encList encGateCode) := by
        have h0 : ComputableInPolyTime (fun N => ((false, 0, [simStartOf N]) : GateCode))
            encUnary encGateCode :=
          (ComputableInPolyTime.const false).prod
            ((ComputableInPolyTime.const 0).prod (hsimStart_poly.cons' (.const [])))
        have h1 : ComputableInPolyTime (fun N => ((false, simStartOf N, [0]) : GateCode))
            encUnary encGateCode :=
          (ComputableInPolyTime.const false).prod
            (hsimStart_poly.prod (.const [0]))
        exact (h0.cons' (h1.cons' (h0.cons' (.const [])))).of_enc_eq fun N => by
          simp [swapCodes, swapWireCodes]
      exact (((hw.listAppend' hcp1).listAppend' hcp2).listAppend'
        (hmap.listAppend' hswap)).of_enc_eq fun _ => congrArg (encList encGateCode)
          (by simp only [List.append_assoc]; rfl)
    le_width N :=
      (le_max_left N _ : N ≤ outStartOf N).trans
        ((Nat.le_add_right _ _ : outStartOf N ≤ blkStartOf N).trans
          ((Nat.le_add_right _ _ : blkStartOf N ≤ simStartOf N).trans
            (Nat.le_add_right _ _)))
    width_pos N := Nat.add_pos_right _ (V.width_pos (vArgOf N))
    wellFormed N g hg := by
      have hVle := V.le_width (vArgOf N)
      have h_in_out : inLenOf N ≤ outStartOf N :=
        le_trans (Nat.le_add_right _ _) (le_max_right _ _)
      have h_in_qp : inLenOf N + qpLenOf N ≤ outStartOf N := le_max_right _ _
      have h_out_sim : outStartOf N + outLenOf N ≤ simStartOf N :=
        Nat.le_add_right (blkStartOf N) _
      have h_blk_total : blkStartOf N +
          (2 * inLenOf N + 1 + outLenOf N + (circOf N).1.length + 1) ≤ totalW N :=
        Nat.le_add_right (simStartOf N) _
      have h_out_total : outStartOf N + outLenOf N ≤ totalW N :=
        h_out_sim.trans (Nat.le_add_right (simStartOf N) _)
      have h_sim_le : simStartOf N + outLenOf N + qpLenOf N ≤ totalW N := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left hVle (simStartOf N)
      have h_sim_out_total : simStartOf N + outLenOf N ≤ totalW N :=
        (Nat.le_add_right _ (qpLenOf N)).trans h_sim_le
      have h_in_sim_out : inLenOf N + qpLenOf N ≤ simStartOf N + outLenOf N :=
        h_in_qp.trans ((Nat.le_add_right (outStartOf N) (outLenOf N)).trans
          (h_out_sim.trans (Nat.le_add_right (simStartOf N) (outLenOf N))))
      have h_in_total : inLenOf N + qpLenOf N ≤ totalW N :=
        h_in_sim_out.trans h_sim_out_total
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · exact (isClassical_polyMultiBitWriterCodes' (N := totalW N) (inLen := inLenOf N)
              (outLen := outLenOf N) (outStart := outStartOf N) (blkStart := blkStartOf N)
              le_rfl h_in_out h_blk_total g hg).2
          · exact (isClassical_copyRangeCodes (N := totalW N) (src := outStartOf N)
              (dst := simStartOf N) (len := outLenOf N)
              (Or.inl h_out_sim) h_out_total h_sim_out_total g hg).2
        · exact (isClassical_copyRangeCodes (N := totalW N) (src := inLenOf N)
            (dst := simStartOf N + outLenOf N) (len := qpLenOf N)
            (Or.inl h_in_sim_out) h_in_total h_sim_le g hg).2
      · rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
          exact (V.wellFormed (vArgOf N) g₀ hg₀).shift le_rfl
        · exact (isClassical_swapCodes (N := totalW N) (a := simStartOf N)
            (Nat.add_pos_right _ (Nat.succ_pos _))
            (Nat.lt_add_of_pos_right (V.width_pos (vArgOf N))) g hg).2
  }
  refine ⟨p', q', adv', G, hAdvLen', fun x => ?_⟩
  have hcheck : ∀ w : List Bool, w.length = p'.eval (encBits x).length →
      G.acceptProb (encBits x ++ adv' (encBits x).length ++ w) =
        V.acceptProb (encCNF (rPad x) ++ adv (M x.length) ++ w) := by
    intro w hw
    set z := encBits x ++ adv' (encBits x).length ++ w
    set n := x.length
    have hxn : (encBits x).length = n := by simp [n]
    have hzn : z.length = tot n := by
      simp only [z, List.length_append, hxn, hAdvLen' n, hw, tot]
    have hn_unTot : unTot z.length = n := hzn ▸ hunTot_tot n
    have hinLen_eq : inLenOf z.length = n := hn_unTot
    have houtLen_eq : outLenOf z.length = M n := by dsimp [outLenOf]; rw [hn_unTot]
    have hqpLen_eq : qpLenOf z.length = q'.eval n + p'.eval n := by dsimp [qpLenOf]; rw [hn_unTot]
    have houtStart_eq : outStartOf z.length = z.length := by
      dsimp [outStartOf]
      rw [hinLen_eq, hqpLen_eq, hzn]
      exact max_eq_left (by dsimp [tot]; omega)
    have hvArg_eq : vArgOf z.length = (encCNF (rPad x) ++ adv (M n) ++ w).length := by
      simp only [List.length_append, hrPad_len x, hAdvLen (M n), hw, hxn, hp'_eval n]
      dsimp [vArgOf, outLenOf, qpLenOf]
      rw [hn_unTot, hq'_eval n, hp'_eval n]
      ring
    set N := z.length
    set simS := simStartOf N
    set pre := polyMultiBitWriterCodes (inLenOf N) (outLenOf N) (outStartOf N) (blkStartOf N)
      (circOf N) ++ copyRangeCodes (outStartOf N) simS (outLenOf N) ++
      copyRangeCodes (inLenOf N) (simS + outLenOf N) (qpLenOf N)
    dsimp only [UniformCircuitFamily.acceptProb, G, Quantum.acceptProb]
    rw [Circuit.run, Circuit.run, ← hvArg_eq]
    have hVle := V.le_width (vArgOf N)
    have h_in_out : inLenOf N ≤ outStartOf N :=
      le_trans (Nat.le_add_right _ _) (le_max_right _ _)
    have h_in_qp : inLenOf N + qpLenOf N ≤ outStartOf N := le_max_right _ _
    have h_out_sim : outStartOf N + outLenOf N ≤ simS :=
      Nat.le_add_right (blkStartOf N) _
    have h_blk_total : blkStartOf N +
        (2 * inLenOf N + 1 + outLenOf N + (circOf N).1.length + 1) ≤ totalW N :=
      Nat.le_add_right simS _
    have h_out_total : outStartOf N + outLenOf N ≤ totalW N :=
      h_out_sim.trans (Nat.le_add_right simS _)
    have h_sim_le : simS + outLenOf N + qpLenOf N ≤ totalW N := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left hVle simS
    have h_sim_out_total : simS + outLenOf N ≤ totalW N :=
      (Nat.le_add_right _ (qpLenOf N)).trans h_sim_le
    have h_in_qp_sim : inLenOf N + qpLenOf N ≤ simS :=
      h_in_qp.trans ((Nat.le_add_right (outStartOf N) (outLenOf N)).trans h_out_sim)
    have h_in_sim_out : inLenOf N + qpLenOf N ≤ simS + outLenOf N :=
      h_in_qp_sim.trans (Nat.le_add_right simS (outLenOf N))
    have h_in_total : inLenOf N + qpLenOf N ≤ totalW N :=
      h_in_sim_out.trans h_sim_out_total
    have h_N_le_total : z.length ≤ totalW N :=
      (le_max_left N _ : N ≤ outStartOf N).trans
        ((Nat.le_add_right _ _ : outStartOf N ≤ blkStartOf N).trans
          ((Nat.le_add_right _ _ : blkStartOf N ≤ simS).trans
            (Nat.le_add_right _ _)))
    have hpre : IsClassical (totalW N) pre := by
      refine IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩
      · exact isClassical_polyMultiBitWriterCodes' (N := totalW N) (inLen := inLenOf N)
          (outLen := outLenOf N) (outStart := outStartOf N) (blkStart := blkStartOf N)
          le_rfl h_in_out h_blk_total
      · exact isClassical_copyRangeCodes (N := totalW N) (src := outStartOf N) (dst := simS)
          (len := outLenOf N) (Or.inl h_out_sim) h_out_total h_sim_out_total
      · exact isClassical_copyRangeCodes (N := totalW N) (src := inLenOf N)
          (dst := simS + outLenOf N) (len := qpLenOf N)
          (Or.inl h_in_sim_out) h_in_total h_sim_le
    have hmps := measureProb_prep_shift_swap (N := totalW N) (w := V.width (vArgOf N))
      (o := simS) hpre (V.wellFormed (vArgOf N))
      (Nat.add_pos_right _ (Nat.succ_pos _)) (V.width_pos (vArgOf N)) le_rfl
      (inputState (totalW N) z)
    rw [hmps]
    congr 3
    funext idx
    have hidx_lt : simS + idx.1 < totalW N := Nat.add_lt_add_left idx.2 simS
    have hbe_idx : (blockEmb simS le_rfl idx : Fin (totalW N)) = ⟨simS + idx.1, hidx_lt⟩ := by
      ext; rw [blockEmb_apply_val]; dsimp; exact Nat.add_comm _ _
    rw [Function.comp_apply, hbe_idx, ← readBit_of_lt (classicalRun pre (inputState (totalW N) z))
      hidx_lt]
    dsimp only [pre]
    rw [classicalRun_append, classicalRun_append]
    set X0 := inputState (totalW N) z
    set Y1 := classicalRun (polyMultiBitWriterCodes (inLenOf N) (outLenOf N) (outStartOf N)
      (blkStartOf N) (circOf N)) X0
    have hwr := readBit_classicalRun_polyMultiBitWriterCodes (N := totalW N) (inLen := inLenOf N)
      (outLen := outLenOf N) (outStart := outStartOf N) (blkStart := blkStartOf N) (c := circOf N)
      le_rfl h_in_out h_blk_total
      (x := x) hinLen_eq.symm
      (fun i hi => by
        have hi_n : i < n := hinLen_eq ▸ hi
        rw [readBit_inputState h_N_le_total i,
          List.getD_append _ _ _ _ (by
            simp only [List.length_append, hxn]
            exact Nat.lt_of_lt_of_le hi_n (Nat.le_add_right _ _)),
          List.getD_append _ _ _ _ (by rw [hxn]; exact hi_n)]
        rfl)
      (fun q hq => by rw [houtStart_eq] at hq; exact readBit_inputState_of_le hq)
    rcases hwr with ⟨_, hwr_out, hwr_hi⟩
    have hY1_lt : ∀ q < outStartOf N, readBit Y1 q = readBit X0 q := fun q hq =>
      readBit_classicalRun_polyMultiBitWriterCodes_lt
        (Nat.le_add_right (outStartOf N) (outLenOf N)) hq
    have hcp1_r := readBit_classicalRun_copyRangeCodes (N := totalW N) (src := outStartOf N)
      (dst := simS) (len := outLenOf N)
      (Or.inl h_out_sim) h_out_total h_sim_out_total Y1 (fun i hi => hwr_hi _
        ((Nat.le_add_right (blkStartOf N) _ : blkStartOf N ≤ simS).trans (Nat.le_add_right simS i)))
    set Y2 := classicalRun (copyRangeCodes (outStartOf N) simS (outLenOf N)) Y1
    have hcp2_r := readBit_classicalRun_copyRangeCodes (N := totalW N) (src := inLenOf N)
      (dst := simS + outLenOf N) (len := qpLenOf N)
      (Or.inl h_in_sim_out) h_in_total h_sim_le Y2 (fun i hi => by
        dsimp only [Y2]
        rw [hcp1_r.2 (simS + outLenOf N + i) (fun j hj => by
          simpa only [Nat.add_assoc] using Nat.ne_of_gt
            (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj (Nat.le_add_right (outLenOf N) i)) simS)),
          hwr_hi (simS + outLenOf N + i)
            ((Nat.le_add_right (blkStartOf N) _ : blkStartOf N ≤ simS).trans
              ((Nat.le_add_right simS (outLenOf N)).trans (Nat.le_add_right _ i)))])
    set inp := encCNF (rPad x) ++ adv (M n) ++ w
    by_cases h1 : idx.1 < M n
    · have h1' : idx.1 < outLenOf N := houtLen_eq ▸ h1
      rw [hcp2_r.2 (simS + idx.1) (fun j hj => Nat.ne_of_lt
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1' simS) (Nat.le_add_right _ j))),
        show simS + idx.1 = simS + idx.1 from rfl, hcp1_r.1 idx.1 h1', hwr_out idx.1 h1']
      have heval_bit : Circuits.Boolean.evalOutput
          (encPair encBits encBits (x, bitSelector (outLenOf N) idx.1)) (circOf N).1
          ((circOf N).2.getD 0 0) = (encCNF (rPad x)).getD idx.1 false := by
        have hlenS : (encPair encBits encBits (x, bitSelector (outLenOf N) idx.1)).length =
            2 * inLenOf N + 1 + outLenOf N := by
          simp [encPair_apply, encBits_apply, length_frame, length_bitSelector h1'.le,
            hinLen_eq, n]
        have hcount : (bitSelector (outLenOf N) idx.1).count true = idx.1 :=
          count_true_bitSelector (outLenOf N) idx.1
        have hce' := hcirc_correct (x, bitSelector (outLenOf N) idx.1)
        rw [Circuits.Circuit.eval_eq_evalOutput] at hce'
        have hlist : List.ofFn (fun i : Fin
            (encPair encBits encBits (x, bitSelector (outLenOf N) idx.1)).length =>
              (encPair encBits encBits (x, bitSelector (outLenOf N) idx.1))[i]) =
            encPair encBits encBits (x, bitSelector (outLenOf N) idx.1) :=
          List.ext_getElem (by simp) fun j _ _ => by simp
        rw [hlist] at hce'
        have hswap_len : ∀ (k : ℕ) (hk : k = 2 * inLenOf N + 1 + outLenOf N),
            Circuits.Boolean.evalOutput
              (encPair encBits encBits (x, bitSelector (outLenOf N) idx.1))
              (circuits k).code.1 ((circuits k).outputs 0).toNat =
            Circuits.Boolean.evalOutput
              (encPair encBits encBits (x, bitSelector (outLenOf N) idx.1))
              (circOf N).1 ((circOf N).2.getD 0 0) := by
          rintro k rfl
          simp [circOf, Circuits.Circuit.code]
        rw [hswap_len _ hlenS] at hce'
        simpa [evalBit, hcount] using hce'
      rw [heval_bit]
      dsimp only [Quantum.inputState, inp]
      rw [List.getD_append _ _ _ _ (by
          rw [List.length_append, hrPad_len x]
          exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)),
        List.getD_append _ _ _ _ (by rw [hrPad_len x]; exact h1)]
    · by_cases h2 : idx.1 < M n + qpLenOf N
      · have hidx_eq : simS + idx.1 = simS + outLenOf N + (idx.1 - M n) := by
          rw [houtLen_eq]; omega
        have hsub_lt : idx.1 - M n < qpLenOf N := by omega
        rw [hidx_eq, hcp2_r.1 (idx.1 - M n) hsub_lt]
        dsimp only [Y2]
        rw [hcp1_r.2 (inLenOf N + (idx.1 - M n)) (fun j hj => Nat.ne_of_lt
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsub_lt _)
            (h_in_qp_sim.trans (Nat.le_add_right _ j))))]
        rw [hY1_lt (inLenOf N + (idx.1 - M n))
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsub_lt _) h_in_qp)]
        rw [readBit_inputState h_N_le_total (inLenOf N + (idx.1 - M n))]
        have hz_tail : z.getD (inLenOf N + (idx.1 - M n)) false =
            (adv' n ++ w).getD (idx.1 - M n) false := by
          rw [hinLen_eq]
          dsimp only [z]
          rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp [n])]
          simp [n]
        have hinp_tail : (inputState (V.width (vArgOf N)) inp) idx =
            (adv (M n) ++ w).getD (idx.1 - M n) false := by
          dsimp only [Quantum.inputState, inp]
          have h_idx_ge : (encCNF (rPad x)).length ≤ idx.1 := by
            rw [hrPad_len x]; exact Nat.le_of_not_lt h1
          rw [List.append_assoc,
            List.getD_append_right (encCNF (rPad x)) (adv (M n) ++ w) false idx.1 h_idx_ge,
            hrPad_len x]
        rw [hz_tail, hinp_tail]
      · rw [hcp2_r.2 (simS + idx.1) (fun j hj => by
          simpa only [Nat.add_assoc] using Nat.ne_of_gt (Nat.add_lt_add_left
            (houtLen_eq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (M n)) (Nat.le_of_not_lt h2))
            simS))]
        dsimp only [Y2]
        rw [hcp1_r.2 (simS + idx.1) (fun j hj => Nat.ne_of_gt (Nat.add_lt_add_left
          (Nat.lt_of_lt_of_le (houtLen_eq ▸ hj) (Nat.le_of_not_lt h1)) simS))]
        rw [hwr_hi (simS + idx.1) ((Nat.le_add_right (blkStartOf N) _ : blkStartOf N ≤ simS).trans
          (Nat.le_add_right simS _))]
        dsimp only [Quantum.inputState, inp]
        have hinp_len : inp.length = M n + qpLenOf N := by
          simp only [inp, List.length_append, hrPad_len x, hAdvLen (M n), hw, hxn, hp'_eval n,
            hqpLen_eq, hq'_eval n]
          dsimp only [n]
          ring
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (hinp_len ▸ Nat.le_of_not_lt h2)]
        rfl
  refine ⟨fun hx => ?_, fun hx w hw => ?_⟩
  · obtain ⟨w, hw, hacc⟩ := (hV (rPad x)).1 ((hrPad_iff x).mp hx)
    have hw' : w.length = p'.eval (encBits x).length := by
      rw [encBits_apply, hp'_eval, ← hrPad_len x]
      exact hw
    refine ⟨w, hw', ?_⟩
    rw [hcheck w hw', ← hrPad_len x]
    exact hacc
  · rw [hcheck w hw, ← hrPad_len x]
    exact (hV (rPad x)).2 (mt (hrPad_iff x).mpr hx) w
      (by rwa [encBits_apply, hp'_eval, ← hrPad_len x] at hw)


/-! ### Section 2: BH08 Exponential Density of Quantum Hard Instances for `SAT` (Theorem 5) -/

/-- The finite set of bitstrings of length at most `n` having fixed-gap quantum instance
complexity for `SAT` at least `⌈|x| ^ δ⌉`. -/
@[expose] noncomputable def satHardSetLe (t : ℕ → ℕ) (ε₀ δ : ℝ) (n : ℕ) : Finset (List Bool) :=
  by
    classical
    exact (allBitsLe n).toFinset.filter fun x =>
      (Nat.ceil ((x.length : ℝ) ^ δ) : ℕ∞) ≤ QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ x

theorem mem_satHardSetLe {t : ℕ → ℕ} {ε₀ δ : ℝ} {n : ℕ} {x : List Bool} :
    x ∈ satHardSetLe t ε₀ δ n ↔
      x.length ≤ n ∧
        (Nat.ceil ((x.length : ℝ) ^ δ) : ℕ∞) ≤ QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ x := by
  unfold satHardSetLe
  rw [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun ⟨hx, hq⟩ => ⟨mem_allBitsLe_length hx, hq⟩,
    fun ⟨hx, hq⟩ => ⟨mem_allBitsLe_of_length_le hx, hq⟩⟩

theorem satHardSetLe_real_lower {t : ℕ → ℕ} {ε₀ δ : ℝ} {n : ℕ} {x : List Bool}
    (hx : x ∈ satHardSetLe t ε₀ δ n) {k : ℕ}
    (hk : QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ x ≤ k) :
    (x.length : ℝ) ^ δ ≤ k :=
  Nat.ceil_le.mp (Nat.cast_le.mp ((mem_satHardSetLe.mp hx).2.trans hk))

private lemma bh08_padLen_bounds {m : ℕ} (hm : 256 ≤ m) :
    let n := bh08PadLen m
    let B := Nat.floor ((n : ℝ) ^ (1 / 16 : ℝ))
    B + 4 ≤ m ∧
      (Nat.ceil ((n : ℝ) ^ (1 / 32 : ℝ)) : ℕ) ≤ B ∧
      (2 : ℝ) ^ ((n : ℝ) ^ (1 / 32 : ℝ)) ≤ (2 ^ B : ℕ) := by
  intro n B
  have hm4 : 252 ≤ m - 4 := by omega
  have hm1 : m + 1 ≤ 2 * (m - 4) := by omega
  have hpow4 : (m + 1) ^ 4 ≤ 16 * (m - 4) ^ 4 := by
    calc (m + 1) ^ 4 ≤ (2 * (m - 4)) ^ 4 := Nat.pow_le_pow_left hm1 4
      _ = 16 * (m - 4) ^ 4 := by ring
  have h512 : 512 ≤ (m - 4) ^ 4 := by
    have h252 : 512 ≤ 252 ^ 4 := by norm_num
    exact h252.trans (Nat.pow_le_pow_left hm4 4)
  have hmul : 2049 ≤ (m - 4) ^ 12 := by
    have h252 : 2049 ≤ 252 ^ 12 := by norm_num
    exact h252.trans (Nat.pow_le_pow_left hm4 12)
  have hn_le16 : n ≤ (m - 4) ^ 16 := by
    calc n = 128 * (m + 1) ^ 4 + 512 := rfl
      _ ≤ 128 * (16 * (m - 4) ^ 4) + (m - 4) ^ 4 := by omega
      _ = 2049 * (m - 4) ^ 4 := by ring
      _ ≤ (m - 4) ^ 12 * (m - 4) ^ 4 := Nat.mul_le_mul_right _ hmul
      _ = (m - 4) ^ 16 := by rw [← Nat.pow_add]
  have hn_r16 : (n : ℝ) ≤ ((m - 4 : ℕ) : ℝ) ^ (16 : ℝ) := by
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hn_le16
  have hrpow16 : (n : ℝ) ^ (1 / 16 : ℝ) ≤ ((m - 4 : ℕ) : ℝ) := by
    calc (n : ℝ) ^ (1 / 16 : ℝ) ≤ (((m - 4 : ℕ) : ℝ) ^ (16 : ℝ)) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hn_r16 (by norm_num)
      _ = ((m - 4 : ℕ) : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]
          norm_num
  have hB_le : B ≤ m - 4 := Nat.floor_le_of_le (by exact_mod_cast hrpow16)
  have h2_32 : 2 ^ 32 ≤ n := by
    have h256 : 2 ^ 8 ≤ m + 1 := by omega
    have hp4 : (2 ^ 8) ^ 4 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_left h256 4
    have : 2 ^ 32 ≤ (m + 1) ^ 4 := by simpa using hp4
    dsimp only [n]; rw [bh08PadLen_eq]
    omega
  set u : ℝ := (n : ℝ) ^ (1 / 32 : ℝ)
  have hu_ge2 : 2 ≤ u := by
    have hr32 : (2 : ℝ) ^ (32 : ℝ) ≤ (n : ℝ) := by
      rw [show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast h2_32
    calc (2 : ℝ) = ((2 : ℝ) ^ (32 : ℝ)) ^ (1 / 32 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ u := Real.rpow_le_rpow (by positivity) hr32 (by norm_num)
  have hu_sq : u ^ 2 = (n : ℝ) ^ (1 / 16 : ℝ) := by
    calc u ^ 2 = u ^ (2 : ℝ) := (Real.rpow_natCast u 2).symm
      _ = (n : ℝ) ^ ((1 / 32 : ℝ) * 2) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (n : ℝ) ^ (1 / 16 : ℝ) := by norm_num
  have hu_lt_B : u < (B : ℝ) := by
    have h1 : u + 1 ≤ u ^ 2 := by
      have hu2 : 0 ≤ (u - 2) * (u + 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [hu2, hu_ge2]
    have h2 : u ^ 2 < (B : ℝ) + 1 := hu_sq ▸ Nat.lt_floor_add_one _
    linarith
  have hpow_le : (2 : ℝ) ^ u ≤ (2 ^ B : ℕ) := by
    calc (2 : ℝ) ^ u ≤ (2 : ℝ) ^ (B : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hu_lt_B.le
      _ = (2 ^ B : ℕ) := by rw [Real.rpow_natCast]; norm_cast
  exact ⟨by omega, Nat.ceil_le.mpr hu_lt_B.le, hpow_le⟩

/-- **Theorem 5** (density bound, threshold form): if `coNP ⊈ QCMA/poly`, then there is `δ > 0`
(`δ = 1 / 32`) such that for every polytime-computable unary bound `t`, fixed bias `ε₀ > 0`, and
threshold `N₀`, there exists `n ≥ N₀` with `2^(n^δ) ≤ |(satHardSetLe t ε₀ δ n)|`. -/
theorem bh08_sat_hard_density_of_not_coNP_subset_QCMAPoly
    (hcoNP : ¬ coNP encBits ⊆ QCMAPoly encBits) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {t : ℕ → ℕ}, ComputableInPolyTime t encUnary encUnary →
        ∀ {ε₀ : ℝ}, 0 < ε₀ → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
          (2 : ℝ) ^ ((n : ℝ) ^ δ) ≤ ((satHardSetLe t ε₀ δ n).card : ℝ) := by
  refine ⟨1 / 32, by norm_num, @fun t ht_comp ε₀ hε₀ N₀ => ?_⟩
  by_contra! hlt
  have hU_not : UNSAT ∉ QCMAPoly encCNF := UNSAT_not_mem_QCMAPoly_of_not_coNP_subset_QCMAPoly hcoNP
  let δ₀ : ℝ := min ε₀ (1 / 2)
  have hδ0 : 0 < δ₀ := lt_min hε₀ (by norm_num)
  have hδ1 : δ₀ ≤ 1 / 2 := min_le_right _ _
  let m₀ : ℕ := max N₀ 256
  refine hU_not (bh08_greedy_cover_verifier (m₀ := m₀) ht_comp hδ0 hδ1 fun m hm => ?_)
  have hm256 : 256 ≤ m := (le_max_right N₀ 256).trans hm
  obtain ⟨hBm, hceil_le, hpow_le⟩ := bh08_padLen_bounds hm256
  set n := bh08PadLen m
  set B := Nat.floor ((n : ℝ) ^ (1 / 16 : ℝ))
  have hm_le_n : m ≤ n := by
    calc m ≤ m + 1 := Nat.le_succ m
      _ ≤ (m + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
      _ ≤ n := by dsimp [n]; rw [bh08PadLen_eq]; omega
  have hn_ge_N0 : N₀ ≤ n := (le_max_left N₀ 256).trans (hm.trans hm_le_n)
  let H := satHardSetLe t ε₀ (1 / 32) n
  have hH_card_lt : H.card < 2 ^ B := by
    have h1 : ((H.card : ℕ) : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ (1 / 32 : ℝ)) := hlt n hn_ge_N0
    have h2 : ((H.card : ℕ) : ℝ) < ((2 ^ B : ℕ) : ℝ) := h1.trans_le hpow_le
    exact_mod_cast h2
  have hH_sub : ∀ φ : CNF ℕ, (encCNF φ).length = n → encCNF φ ∉ H →
      QicTimeBoundedWithGap (encCNF '' SAT) t δ₀ (encCNF φ) ≤ B := by
    intro φ hlen hmem
    have hnot_le : ¬ (Nat.ceil ((n : ℝ) ^ (1 / 32 : ℝ)) : ℕ∞) ≤
        QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ) := by
      intro hq
      exact hmem (mem_satHardSetLe.mpr ⟨hlen.le, by simpa [hlen] using hq⟩)
    have hlt_ceil : QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ) <
        (Nat.ceil ((n : ℝ) ^ (1 / 32 : ℝ)) : ℕ∞) := lt_of_not_ge hnot_le
    have hle_B : QicTimeBoundedWithGap (encCNF '' SAT) t ε₀ (encCNF φ) ≤ B :=
      hlt_ceil.le.trans (Nat.cast_le.mpr hceil_le)
    exact (QicTimeBoundedWithGap_mono_eps hδ0.le (min_le_left _ _) (encCNF φ)).trans hle_B
  obtain ⟨progs, leftover, hlen, hprogs, hleft, hcov⟩ :=
    bh08_greedy_cover hBm hδ0 H hH_sub hH_card_lt
  exact ⟨progs, leftover, hlen,
    fun P hP => ⟨(mem_allEnumBitsLe.mp (hprogs P hP).1).trans (by omega), (hprogs P hP).2⟩,
    hleft, hcov⟩

/-- **Theorem 5** (infinite `StrictMono` sequence form): assuming `coNP ⊈ QCMA/poly`, there is
`δ > 0` (`δ = 1 / 32`) such that for every polytime-computable unary bound `t` and fixed bias
`ε₀ > 0`, there is a strictly increasing sequence `ns : ℕ → ℕ` of length bounds at which
`satHardSetLe t ε₀ δ (ns k)` has cardinality at least `2 ^ ((ns k) ^ δ)`. -/
theorem bh08_sat_hard_density_seq_of_not_coNP_subset_QCMAPoly
    (hcoNP : ¬ coNP encBits ⊆ QCMAPoly encBits) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {t : ℕ → ℕ}, ComputableInPolyTime t encUnary encUnary →
        ∀ {ε₀ : ℝ}, 0 < ε₀ →
          ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ k : ℕ,
            (2 : ℝ) ^ ((ns k : ℝ) ^ δ) ≤ ((satHardSetLe t ε₀ δ (ns k)).card : ℝ) := by
  obtain ⟨δ, hδ, hstep⟩ := bh08_sat_hard_density_of_not_coNP_subset_QCMAPoly hcoNP
  refine ⟨δ, hδ, @fun t ht ε₀ hε₀ => ?_⟩
  choose F hF_ge hF_card using fun N₀ => hstep ht hε₀ N₀
  let seq : ℕ → ℕ := Nat.rec (F 1) fun _ cur => F (cur + 1)
  refine ⟨seq, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hF_ge (seq k + 1))
  · cases k with
    | zero => exact hF_card 1
    | succ k => exact hF_card (seq k + 1)

/-- **Theorem 5**: Under `coNP ⊈ QCMA/poly` (which is implied by and stronger than `NP ⊈ BQP`,
`not_NP_subset_BQP_of_not_coNP_subset_QCMAPoly`), there is `δ > 0` such that for every polynomial
time bound `t` (polytime-computable in unary) and fixed bias `ε₀ > 0`, infinitely many length
bounds `n` satisfy `2^(n^δ) ≤ |(satHardSetLe t ε₀ δ n)|` (and
`2^⌊n^δ⌋ ≤ |(satHardSetLe t ε₀ δ n)|`).
-/
theorem theorem5 (hcoNP : ¬ coNP encBits ⊆ QCMAPoly encBits) :
    (¬ NP encBits ⊆ BQP encBits) ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ {t : ℕ → ℕ}, ComputableInPolyTime t encUnary encUnary →
          ∀ {ε₀ : ℝ}, 0 < ε₀ →
            ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ k : ℕ,
              (2 : ℝ) ^ ((ns k : ℝ) ^ δ) ≤ ((satHardSetLe t ε₀ δ (ns k)).card : ℝ) ∧
              2 ^ Nat.floor ((ns k : ℝ) ^ δ) ≤ (satHardSetLe t ε₀ δ (ns k)).card := by
  refine ⟨not_NP_subset_BQP_of_not_coNP_subset_QCMAPoly hcoNP, ?_⟩
  obtain ⟨δ, hδ, hseq⟩ := bh08_sat_hard_density_seq_of_not_coNP_subset_QCMAPoly hcoNP
  refine ⟨δ, hδ, @fun t ht ε₀ hε₀ => ?_⟩
  obtain ⟨ns, hmono, hcard⟩ := hseq ht hε₀
  refine ⟨ns, hmono, fun k => ⟨hcard k, ?_⟩⟩
  have hfl : (2 : ℝ) ^ (Nat.floor ((ns k : ℝ) ^ δ) : ℝ) ≤ (2 : ℝ) ^ ((ns k : ℝ) ^ δ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
  have hle : ((2 ^ Nat.floor ((ns k : ℝ) ^ δ) : ℕ) : ℝ) ≤
      ((satHardSetLe t ε₀ δ (ns k)).card : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast]
    exact hfl.trans (hcard k)
  exact_mod_cast hle

/-- Ground non-vacuity witness for **Theorem 5**: verifies concrete arithmetic thresholds for
`bh08PadLen 256` together with membership in `SAT`, `UNSAT`, and `allBitsLe 1`. -/
theorem theorem5_ground_witness :
    ([[(0, true)]] : CNF ℕ) ∈ SAT ∧
      ([[(0, true)], [(0, false)]] : CNF ℕ) ∈ UNSAT ∧
      ([false] : List Bool) ∈ (allBitsLe 1).toFinset ∧
      Nat.floor ((bh08PadLen 256 : ℝ) ^ (1 / 16 : ℝ)) + 4 ≤ 256 ∧
      (2 : ℝ) ^ ((bh08PadLen 256 : ℝ) ^ (1 / 32 : ℝ)) ≤
        (2 ^ Nat.floor ((bh08PadLen 256 : ℝ) ^ (1 / 16 : ℝ)) : ℕ) := by
  obtain ⟨hB, _, hp⟩ := bh08_padLen_bounds (m := 256) le_rfl
  refine ⟨⟨fun _ => true, rfl⟩, ?_, List.mem_toFinset.mpr (mem_allBitsLe_of_length_le le_rfl),
    hB, hp⟩
  rw [mem_UNSAT]
  rintro ⟨σ, hσ⟩
  cases hσ0 : σ 0 <;> simp [hσ0] at hσ

end Papers.arxiv_2510_01953
